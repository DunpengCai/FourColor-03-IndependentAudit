"""Validate the complete declaration export against Lean's endpoint transcript."""

import json
import re
import sys
from pathlib import Path

CERTIFICATE = re.compile(r"FourColor\.Reducibility\.Cf\d{3}")
EXPECTED_CERTIFICATES = {f"FourColor.Reducibility.Cf{i:03}" for i in range(1, 634)}
REDUCIBILITY = "FourColor.reducibility_holds"
MAP = "FourColor.RealPlane.four_color"
GRAPH = "FourColorStudy.fourColorGraph"
INDEPENDENT = "FourColorAudit.fourColor_independent"
GLOBAL_ROOTS = {REDUCIBILITY, MAP, GRAPH, INDEPENDENT, "FourColorStudy.fourColorMap"}
CONDITIONAL_ROOTS = {
    "FourColorAudit.planar_iff_baseline",
    "FourColorAudit.fourColor_iff_baseline",
    "FourColorAudit.fourColor_of_map",
    "FourColorStudy.graphFourColorStatement_of_mapFourColor",
}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def read_nodes(path, roots):
    nodes = {}
    edges = 0
    closed = False
    with path.open(encoding="utf-8") as stream:
        header = json.loads(next(stream))
        require(header == {"event": "header", "schema": 1, "importLevel": "private", "roots": roots},
                "Invalid dependency graph header")
        for line in stream:
            row = json.loads(line)
            require(not closed, "Unexpected row after dependency end marker")
            if row["event"] == "end":
                require(row["declarations"] == len(nodes) and row["edges"] == edges,
                        "Dependency graph totals differ from footer")
                closed = True
                continue
            require(row["event"] == "declaration" and bool(row["module"]) and bool(row["kind"]),
                    f"Invalid declaration row {row}")
            name = row["name"]
            require(name and name not in nodes and isinstance(row["references"], list),
                    f"Invalid or duplicate declaration {name}")
            require(len(row["references"]) == len(set(row["references"])),
                    f"Duplicate references for {name}")
            edges += len(row["references"])
            nodes[name] = row
    require(closed and nodes, "Missing dependency graph or end marker")
    for node in nodes.values():
        require(all(reference in nodes for reference in node["references"]),
                f"Unresolved reference from {node['name']}")
    return nodes, edges


def closure(nodes, root):
    pending = [root]
    visited = set()
    certificates = set()
    axioms = set()
    while pending:
        name = pending.pop()
        if name in visited:
            continue
        visited.add(name)
        node = nodes[name]
        if CERTIFICATE.fullmatch(node["module"]):
            certificates.add(node["module"])
        if node["kind"] == "axiom":
            axioms.add(name)
        pending.extend(node["references"])
    return visited, certificates, axioms


def main(log_dir, manifest_path):
    logs = Path(log_dir)
    manifest = json.loads(Path(manifest_path).read_text(encoding="utf-8"))
    audit = json.loads((logs / "endpoint-axioms.json").read_text(encoding="utf-8"))
    require(audit["status"] == "pass", "Endpoint audit failed")
    roots = manifest["theorems"] + manifest["specification"]
    nodes, edges = read_nodes(logs / "proof-dependencies.ndjson", [item["name"] for item in roots])
    for item in roots:
        require(item["name"] in nodes and nodes[item["name"]]["module"] == item["module"],
                f"Missing declaration or unexpected module for {item['name']}")

    summaries = []
    require([item["name"] for item in audit["theorems"]] == [item["name"] for item in manifest["theorems"]],
            "Endpoint transcript theorem list differs from manifest")
    for item in audit["theorems"]:
        name = item["name"]
        visited, certificates, axioms = closure(nodes, name)
        require(axioms == set(item["axioms"]), f"Graph axiom leaves differ from Lean's transcript for {name}")
        if name in GLOBAL_ROOTS:
            require(REDUCIBILITY in visited and certificates == EXPECTED_CERTIFICATES,
                    f"Missing reducibility or certificate proof closure for {name}")
        if name in CONDITIONAL_ROOTS:
            require(not certificates and MAP not in visited,
                    f"Geometric or conditional statement unexpectedly uses the closed map theorem: {name}")
        if name == INDEPENDENT:
            require(GRAPH in visited and MAP in visited, "Independent theorem must reach both proof endpoints")
        summaries.append({
            "name": name, "declarations": len(visited), "axioms": sorted(axioms),
            "certificateModules": len(certificates), "reachesReducibility": REDUCIBILITY in visited,
            "reachesMap": MAP in visited, "reachesGraph": GRAPH in visited,
        })
    summary = {
        "schema": 1, "status": "pass", "closures": summaries, "nodes": len(nodes), "edges": edges
    }
    (logs / "dependency-summary.json").write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
    print(f"DEPENDENCY_GRAPH_PASS declarations={len(nodes)} edges={edges}")


if __name__ == "__main__":
    main(*sys.argv[1:])
