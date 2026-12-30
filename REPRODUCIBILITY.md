# Reproducibility Guide

## 1. Clean-Room Lean 4 Build & Axiom Check
```bash
git clone https://github.com/VyMath/hypergraph-alon-tarsi-charp.git
cd hypergraph-alon-tarsi-charp/lean
lake exe cache get
lake build MathProof.HypergraphAlonTarsi
lake env lean --stdin << 'LEAN'
import MathProof.HypergraphAlonTarsi
#print axioms HypergraphAlonTarsi.not_simpleConjecture4_charP
#print axioms HypergraphAlonTarsi.not_simpleConjecture28_charP
#print axioms HypergraphAlonTarsi.theorem2_universal_simple_disproof
#print axioms HypergraphAlonTarsi.theorem3_completeSimple_disproof_all_n
#print axioms HypergraphAlonTarsi.no_simple_counterexample_cardV_le_three
#print axioms HypergraphAlonTarsi.no_counterexample_small_V_or_E
LEAN
```

## 2. Symbolic Python Verification Suite
```bash
cd ../scripts
python3 verify_all.py
```

## 3. Checksum Verification
```bash
cd ..
sha256sum -c SHA256SUMS
```
