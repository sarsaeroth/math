# Scripts

Python 3 with `networkx` and `python-sat`. Plane graphs come from [plantri](https://users.cecs.anu.edu.au/~bdm/plantri/) (not included; build it and put the `plantri` binary in this directory). The scripts import one another, so run them from this directory. Each one tests a stated claim of the preprint; none is part of a proof except the finite checks of Lemma 6.2, which are also formalized in Lean.

| Path | Contents |
|---|---|
| `audit_nt.py`, `run_rest.sh` | Exhaustive audit of the Roy–Hariharasubramanian list on all 2-connected near-triangulations (`plantri -Pc2m2 n`). Also defines the SAT word-representability test `is_wr_compact`, used by every other script. |
| `figparse.py`, `figgraphs.py`, `families.py`, `build_patterns.py`, `roy_figure_graphs.json`, `patterns_n13.json` | Reconstruction of the Roy–Hariharasubramanian figure from the PDF's vector data, and the 24 patterns with ≤ 13 vertices |
| `validate_compact.py`, `bruteforce_check.py`, `compare.py` | Cross-validation of the SAT encodings |
| `minimal_nonwr_planar.py`, `out9/` | Minimal non-word-representable planar graphs with n ≤ 9 |
| `four_triangles.py`, `quad4.py`, `analyse4.py`, `analyse_obs.py`, `sun_circ.py`, `sun_corollary_check.py` | Planar graphs with four triangles: minimal obstructions (n ≤ 11), quadrangulations with four triangles, the 3-sun circulation |
| `good_colour_test.py`, `height4_test.py`, `height4_k4free.py`, `height_analyse.py` | Good colourings versus word-representability; height-4 failures (Section 4) |
| `tw_family.py`, `tw_struct.py`, `havel.py`, `colour_orient.py`, `moser_base.py`, `verify_tw_proof.py`, `patch_test.py`, `verify_patch_lemma.py`, `verify_face_tame.py` | Construction of Thomas–Walls graphs, quasi-edges and patches; mechanical checks of Lemmas 5.2–5.6 |
| `five_tri_test.py`, `five_tri_obs.py`, `mixed_core_check.py` | Planar graphs with five triangles (Section 6) |
| `lemmaF_local.py`, `lemmaF_tip.py`, `lemmaF_k4base.py`, `lemmaF_k4tip.py`, `lemmaF_check.py`, `singleton_flex.py` | Lemma 6.2: exhaustive local models, tip chords, the two K4-based graphs in all embeddings, and an end-to-end SAT cross-check |
| `cert.py` | Parity certificate (Theorem 2.3), charge rank, depth |
| `gen_lemmaF.py`, `gen_lemmaF_k4.py`, `gen_sun.py`, `sunclauses.py` | Generators of the kernel-checked Lean data files (`LemmaFDiamond`, `LemmaFQuasi`, `LemmaFTip`, `LemmaFK4`, the 3-sun clauses) |
| `conjP.py`, `test_min.py`, `test_atlas.py`, `test_misc.py`, `analyse_bad.py`, `analyse_rank.py`, `analyse_gen.py` | Coverage of the parity certificate and the eleven exceptions at n = 10 (Section 7) |
| `fansun.py`, `fansun_depth_explicit.py`, `fansun_explicit.py`, `fansun_orient.py`, `fansun_height.py`, `fansun_height2.py`, `tight_check.py`, `height.py`, `height_small.py`, `tipchord_check.py` | Fan-sun graphs G_j and H_j (Section 3), heights, tight cycles, an independent check of the tip-chord colouring |
| `four/`, `audit/`, `cert_data/` | Result files: JSON outputs and logs (the `*_partial_killed.log` files are runs that were stopped early) |

Heavy runs (n ≥ 12) were run inside `systemd-run --user --scope -p MemoryMax=…`, as in `run_rest.sh`.
