# Reproducibility Guide

## 1. Clean-Room Lean 4 Build & Axiom Check
```bash
git clone https://github.com/VyMath/hypergraph-alon-tarsi-charp.git
cd hypergraph-alon-tarsi-charp/lean
lake exe cache get
lake build
lake env lean --stdin << 'LEAN'
import Solution
#print axioms HypergraphAlonTarsi.unbounded_simple_ed1_charP
#print axioms HypergraphAlonTarsi.unbounded_simple_ed1_fullyUnbalanced_charP
#print axioms HypergraphAlonTarsi.completeSimple_char2_disproof_all_n
#print axioms HypergraphAlonTarsi.simple_alonTarsi_le_of_cardV_le_three
#print axioms HypergraphAlonTarsi.Hps_edgeDensity_eq_one
#print axioms HypergraphAlonTarsi.not_simpleConjecture4_charP
#print axioms HypergraphAlonTarsi.not_simpleConjecture28_charP
#print axioms HypergraphAlonTarsi.theorem2_universal_simple_disproof
#print axioms HypergraphAlonTarsi.theorem3_completeSimple_disproof_all_n
#print axioms HypergraphAlonTarsi.no_simple_counterexample_cardV_le_three
#print axioms HypergraphAlonTarsi.no_counterexample_small_V_or_E
LEAN
```

## 2. Palomar Comparator Verification (Linux with `bwrap`, `nanoda_bin`, and `con-ron`)
```bash
cd lean
prefix=$(lean --print-prefix)
config=$(mktemp /tmp/palomar-comparator.XXXXXX.json)
python3 - comparator.json "$config" "$prefix" << 'PY'
import json, pathlib, sys
src, dst, prefix = sys.argv[1:]
cfg = json.loads(pathlib.Path(src).read_text(encoding="utf-8"))
assert "external_kernels" not in cfg
cfg.pop("enable_nanoda", None)
cfg["external_kernels"] = {
    "nanoda": [f"{prefix}/bin/nanoda_bin"],
    "con-ron": [f"{prefix}/bin/con-ron"],
}
pathlib.Path(dst).write_text(json.dumps(cfg, indent=2) + "\n", encoding="utf-8")
PY
lake comparator --config "$config" --json
rm -f "$config"
```

## 3. Symbolic Python Verification & Regression Suite
```bash
cd ../scripts
python3 verify_all.py
```

## 4. Checksum Verification
```bash
cd ..
sha256sum -c SHA256SUMS
```
