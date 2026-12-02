# Word-representable planar graphs: circulation functionals and graphs with few triangles

Preprint, LaTeX source, Lean 4 formalization, and computation scripts.

| Path | Contents |
|---|---|
| `preprint.pdf` | Preprint |
| `preprint/` | LaTeX source (main file, section files, bibliography) |
| `lean/` | Lean 4 + Mathlib formalization (Lake project, library `WordRepresentable`; all `.lean` files flat in `lean/`) |
| `scripts/` | Exhaustive searches and checks (plantri + SAT), with result files; see `scripts/README.md` |

## Results

- **Circulation functionals (Theorem 2.2).** A graph is word-representable iff its cycle lattice carries an integer functional θ with θ(C) ≡ |C| (mod 2), |θ(C)| ≤ |C| − 2 on clique cycles and |θ(C)| ≤ |C| − 4 on all other cycles. Every 4-cycle not spanning a K4 must get value 0, which gives a linear-algebra *parity certificate* of non-representability (Theorem 2.3). It covers odd wheels, all 3-sun configurations, and every non-word-representable near-triangulation with ≤ 13 vertices.
- **At most four triangles (Theorem 5.1).** A planar graph with ≤ 4 triangles is word-representable ⇔ it has a good 4-colouring ⇔ it contains no 3-sun quadrangulation (K4 with a vertex replaced by a quadrangulated hexagonal disk) ⇔ it is 3-colourable or its triangles do not form a 3-sun. Recognition is linear-time (Corollary 5.9).
- **Five triangles (Theorem 6.1).** The same characterization holds for planar graphs with five triangles whose 4-critical subgraphs have only four.
- **Limits (Theorems 3.1, 3.2).** The fan-sun graphs G_j are K4-free, planar and not word-representable, yet satisfy every constraint from cycles of length ≤ j + 2, so no bounded-length characterization exists. Deleting one vertex gives word-representable graphs that need semi-transitive height ≥ ⌊j/2⌋ + 2.
- **Algorithm (Proposition 2.6).** Word-representability is decidable in time n^O(r), where r is the rank of the cycle lattice modulo the 4-cycles.
- **Audit.** The Roy–Hariharasubramanian characterization of near-triangulations holds for all 5,453,199 near-triangulations with ≤ 13 vertices.

## Formalized results

Lean 4 + Mathlib (`v4.37.0-rc1`); namespace `WRPlanar`. There is no `sorry`, no `native_decide` and no new axiom; finite checks use `decide +kernel`. `lean/Axioms.lean` prints the axioms of all 96 main theorems, each `[propext, Classical.choice, Quot.sound]` or a subset. Word-representability enters through semi-transitive orientations (`IsSemiTransitivelyOrientable`, `Defs.lean`); the Halldórsson–Kitaev–Pyatkin equivalence is cited, not formalized. File paths are relative to `lean/`.

| Paper statement | Lean name | File |
|---|---|---|
| Lemma 2.1 (cycle bounds), the "only if" direction: in a semi-transitive orientation a closed walk of length `k` has circulation `≡ k (mod 2)`, at most `k − 2` in absolute value, and at most `k − 4` if two of its vertices are non-adjacent; non-clique 4-cycles have circulation 0 | `abs_walkCirc_le`, `abs_walkCirc_le_nonclique`, `walkCirc_parity`, `walkCirc_fourCycle` (plus `IsSemiTransitive.flip`, `walkCirc_flip`; induced case `walkCirc_inducedFourCycle`) | `CycleBound.lean`, `FourCycle.lean` |
| Theorem 2.2 (circulation functionals), necessity only: circulation is a homomorphism on integer 1-chains (`θ = chainCircHom D`) that agrees with walk circulation; with Lemma 2.1 it satisfies (a) and (b) | `chainCircHom`, `chainCirc_walkChain`, `chainCirc_fourCycle_sum` | `Circulation.lean`, `ParityCert.lean` |
| Theorem 2.3 (parity certificate): if `m · W` (`m ≠ 0`, `W` an odd closed walk) is a ℤ-combination of non-clique 4-cycles, then G is not word-representable | `not_semiTransitivelyOrientable_of_parity` (abstract core `not_semiTransitivelyOrientable_of_zsmul`) | `ParityCert.lean` |
| Corollary 2.4 (3-sun configurations): the hexagon is a ℤ-combination of non-clique 4-cycles ⇒ not WR; no inducedness or triangle count needed | `not_semiTransitivelyOrientable_of_threeSun_chain`, `not_semiTransitivelyOrientable_of_sunHex_nonClique`, `walkChain_diamonds`; earlier induced-cycle forms `walkCirc_sunHex`, `not_semiTransitivelyOrientable_of_sunHex_combination`; the 7-vertex example `sunQuad_not_semiTransitivelyOrientable` | `ParityCert.lean`, `SunLemma.lean`, `Circulation.lean`, `Example.lean` |
| Proposition 2.5 (odd wheels `W_k`, `k ≥ 5` odd, are not WR) | `wheel_not_semiTransitivelyOrientable` | `ParityCert.lean` |
| Theorem 3.1 (fan-sun graphs `G_j` are not WR, all `j ≥ 1`) | `fanSunGraph_not_semiTransitivelyOrientable`; abstract configuration form `fanSun_not_semiTransitivelyOrientable`; linear algebra `fanSun_algebra` | `FanSun.lean` |
| Theorem 3.2 (`H_j = G_j − r₀`), lower bound for all `j ≥ 1`: every semi-transitive orientation has a directed path on `⌊j/2⌋ + 2` distinct vertices | `heightGraph_path`; abstract form `heightH_path`; the outer face is tight, `\|circ O\| = j − 1` (`heightH_outer_tight`); tight-cycle lemma `exists_path_of_tight`; `H_j` is `G_j` minus `r₀` (`heightGraph_eq_fanSun_minus_r0`) | `HeightH.lean` |
| Lemma 4.1 (a proper good 4-colouring gives a semi-transitive orientation) | `colourOrder_semiTransitive`, `isSemiTransitivelyOrientable_of_goodColouring` (basic facts on good colourings: `isGood_iff_noRainbow`, `IsGoodColouring.mono`, `isGood_of_avoids`, `noRainbow_iff_cycPat`) | `ColourOrder.lean`, `GoodBasics.lean` |
| Lemma 5.2 (diamond expansion) | `oreK4_lemmaB` | `OreK4.lean` |
| Lemma 5.3 (quasi-edge) | `quasiEdge_lemmaC`, `quasiEdge_lemmaC'`, `quasiEdge_cycle_old`, `h0Colour_proper`; on the `K₄` base `tw1K4_good`, `havelH1_good`, `havelH1_semiTransitive` | `QuasiEdge.lean`, `HavelH1.lean` |
| Lemma 5.4 (patches, abstract) | `patch_lemmaD` | `Patch.lean` |
| Lemma 5.5 (free tip) | `patch_lemmaD'` | `Patch.lean` |
| Lemma 5.6 (face-tame colourings): the Moser spindle instances only, i.e. a face-tame proper good colouring and the colouring used for Theorem 5.1, and K₄-freeness | `moser_tame`, `moser_thm2`, `moser_K4Free` | `Moser.lean` |
| Lemma 5.7 (triangle arrangement), combinatorial core: a 3-sun's edge-sharing relation contains `K_{1,3}`; matchings and isolated vertices have none; the patch, diamond and quasi-edge steps only delete sharing edges | `sun_hasClaw`, `not_hasClaw_of_matching`, `not_hasClaw_of_isolated`, `sharing_mono_of_fresh`, `patch_not_hasClaw`, `diamond_step`, `isolated_of_fresh` | `TriangleSharing.lean` |
| Proposition 5.8 (face extension, abstract): from the face hypotheses (`FaceData`), a proper colouring good on the core is good on G | `faceExtension_good`, `faceExtension_K4Free`, `semiTransitive_of_faceExtension`, `semiTransitive_of_threeColouring`, `cycle_common_nbr` | `FaceExtension.lean` |
| Theorem 6.1, obstruction direction: at most five triangles and a 3-sun frame whose hexagon is a combination of 4-cycles ⇒ not WR | `prop5_not_semiTransitivelyOrientable` (with `IsSunFrame.toSunHex`, `atMostOneExtra_of_encard`, `inducedFourCycle_of_atMostOne`) | `Prop5.lean` |
| Theorem 6.1, case (d): apex extension. With (H2′) and (F2), the extended colouring is good. Case (e) is `faceExtension_good` with core `K + c₁c₃` | `apexExtension_good`, `apex_cycle`, `semiTransitive_of_apexExtension`, `apexExtension_K4Free` | `ApexExtension.lean` |
| Lemma 6.2 (adapted colourings), local cases: diamond-expansion and quasi-edge models, all admissible base colourings and all placements (d) with (F1, F2) and (e) with (E); tip-created chords | `LemmaF.lemmaF_diamond`, `LemmaF.lemmaF_quasiEdge`, `LemmaF.lemmaF_tip`, `LemmaF.tipCfg_complete` | `LemmaF.lean`, `LemmaFDiamond.lean`, `LemmaFQuasi.lean`, `LemmaFTip.lean` |
| Lemma 6.2, `K₄`-based graphs (`𝒯₁` on `K₄`, and Havel's `H₁`), in all six embeddings. Each face list is a spherical face system. Every placement (d) and every valid placement (e) has a proper, good, face-tame colouring with (F1, F2), resp. (E) | `LemmaFK4.lemmaF_tw1K4`, `LemmaFK4.lemmaF_havelH1` (the graphs are `tw1K4`, `havelH1`: `tw1G_iso`, `h1G_iso`; goodness on `K + c₁c₃` via `good_withChord`) | `LemmaFK4.lean`, `LemmaFK4Defs.lean` |

| File | Role |
|---|---|
| `Defs.lean` | Orientations, acyclicity, shortcut-freeness, semi-transitivity; circulation of closed walks |
| `FourCycle.lean`, `SunLemma.lean`, `Circulation.lean`, `Example.lean` | Circulation of 4-cycles and 3-sun hexagons; chain circulation; the 7-vertex 3-sun quadrangulation |
| `CycleBound.lean` | Lemma 2.1 (necessity): parity and the two circulation bounds |
| `ParityCert.lean` | Theorem 2.3, Corollary 2.4, Proposition 2.5 |
| `FanSun.lean`, `HeightH.lean` | Theorems 3.1 and 3.2 (the families `G_j`, `H_j`) |
| `ColourOrder.lean`, `GoodBasics.lean` | Good colourings and Lemma 4.1 |
| `OreK4.lean`, `QuasiEdge.lean`, `HavelH1.lean`, `Patch.lean` | Lemmas 5.2–5.5 (construction steps of the four-triangle classes) |
| `Moser.lean`, `TriangleSharing.lean`, `FaceExtension.lean` | Lemma 5.6 (Moser spindle), Lemma 5.7 core, Proposition 5.8 |
| `Prop5.lean`, `ApexExtension.lean` | Theorem 6.1: obstruction direction and the apex extension |
| `LemmaF.lean`, `LemmaFDiamond.lean`, `LemmaFQuasi.lean`, `LemmaFTip.lean` | Lemma 6.2, local models (generated data, kernel-checked) |
| `LemmaFK4Defs.lean`, `LemmaFK4.lean` | Lemma 6.2, `K₄`-based graphs in all six embeddings (`LemmaFK4.lean` is generated data, kernel-checked) |
| `Axioms.lean` | `#print axioms` for every main theorem |

## Not formalized

- **The Halldórsson–Kitaev–Pyatkin equivalence** between word-representability and semi-transitive orientability is not formalized. Every result is stated for semi-transitive orientations.
- **The "if" direction of Lemma 2.1, and the sufficiency half of Theorem 2.2** are not formalized. Sufficiency needs two ingredients:
  - extending `(θ − 𝟙)/2` from `Z₁(G)` to ℤ^E, using that `Z₁` is a direct summand;
  - feasibility of integer difference constraints (no negative cycle implies potentials exist).

  Neither is available in Mathlib.
- **The positive half of Theorem 3.2** is not formalized: that `H_j` is planar, `K₄`-free and word-representable, and the computed heights. **Theorem 3.1's depth `j + 3`** is not formalized either.
- **Planarity and embeddings** are not formalized: plane embeddings, faces, the Jordan curve theorem, and the boundary identity of quadrangulated disks (a hypothesis of Corollary 2.4 and of Theorem 6.1's obstruction). The theorems of Gimbel–Thomassen, Grünbaum–Aksenov, Aksenov and Borodin et al. enter Proposition 5.8 and the apex extension only as hypotheses. Theorems 5.1 and 6.1 are not stated as single theorems about planar graphs.
- **Lemma 5.6 in general** (only the Moser spindle is covered), the **induction over the construction classes in Lemma 5.7**, and the **persistence and patch-transfer steps of Lemma 6.2** are not formalized.
- **That the six face lists are all the plane embeddings** of the two `K₄`-based graphs is not formalized. Lean certifies only that each list is a genus-0 face system. These lists are the networkx embedding and its gadget flips, as in `scripts/lemmaF_k4base.py`.
- **The computations in the paper** are not formalized: the parity-certificate statistics, the exhaustive searches, and the Roy–Hariharasubramanian audit.

## Building

Requires [elan](https://github.com/leanprover/elan). The toolchain (`v4.37.0-rc1`) and Mathlib revision are pinned.

```sh
cd lean
lake exe cache get        # download prebuilt Mathlib
lake build
lake env lean Axioms.lean # print axioms of all theorems
```

The preprint builds with `latexmk -pdf preprint.tex` in `preprint/`.
