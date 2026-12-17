# Lean `v4.34.1` Build, Reversibility & Axiom Verification Report

**Repository & Verification Contact:**
Michael Devine | mike@circumjovial.com | https://circumjovial.com

**Toolchain:** `leanprover/lean4:v4.34.1` | **Mathlib:** `d13f23b723b8a846827a245b89c10fc7d3f11612`

---

## 1. Source comparison for v2

**The v2 Lean build and axiom checks are pending.** The [v1 verification report](https://github.com/MichaelDevine/Alpoge-Anonymous-Claude/blob/881e04b4c67c0803e4ea4724781e1896173fb4ba/verification/VERIFICATION_REPORT.md) records the earlier successful builds for all 15 projects and checks of all 56 proof entries. Those entries used only `propext`, `Classical.choice` and `Quot.sound`.

For v2, the source comparison reversed the project and module paths, 282,317 identifier mappings, 134 derived spellings and the recorded indentation adjustments. For every file the recovered bytes matched the source in the [upstream distribution](https://math.mit.edu/~drew/alpoge-anon-claude/index.html).

| Source files | Project copies | Comparison |
| --- | ---: | --- |
| Public statements | 53 | All 41 distinct statements were byte-identical before reversal. |
| Definition bridges | 10 | Exact recovery |
| Proof entries | 56 | Exact recovery |
| Library modules | 100,345 | Exact recovery |
| Root modules | 17 | Exact recovery |
| **Total** | **100,481** | **All matched** |

No proof or tactic patches were applied. The [layout record](../metadata/build_adjustments_manifest.json) covers 76 lines in 54 files. Of these lines, 68 retained their alignment with an inline `by` item and eight retained their alignment with a structure field. The other 100,427 files needed no indentation changes.

The SHA-256 of the v2 Lean file manifest is `dd05edfbdbb044d7d6505a80fa03455945bd97bbe85e81decc0aa650f268f9f9`. Each line contains the lowercase SHA-256 of the file, two spaces, its repository-relative path with forward slashes and a newline. The lines are sorted by path. This comparison checks source recovery. A fresh build is still needed to check how Lean elaborates the new names.

## 2. Complete 56-Entry Wrapper & Public Statement Inventory (`41` Public Statements)

| # | Workspace (Upstream) | Wrapper Module | Public Statement Group | v2 Entry Declaration | Target Type (from Wrapper) |
|---:|:---|:---|:---|:---|:---|
| 1 | `bombieri-lang-shafarevich-torsion` (`project-01`) | `Statements.BombieriLangConjectureProvedB` | `Statements.BombieriLangConjecture` | `BombieriLangConjectureProofB.aux_sym_8590` | `BombieriLangConjecture.LangVojtaFiniteness` |
| 2 | `bombieri-lang-shafarevich-torsion` (`project-01`) | `Statements.LangSilvermanConjectureProved` | `Statements.LangSilvermanConjecture` | `LangSilvermanConjectureProof.aux_sym_8590` | `LangSilvermanConjecture.Statement` |
| 3 | `bombieri-lang-shafarevich-torsion` (`project-01`) | `Statements.ShafarevichVarietiesProvedA` | `Statements.ShafarevichVarieties` | `AuxNs1792.aux_sym_8590` | `ShafarevichVarieties.Hypersurfaces` |
| 4 | `bombieri-lang-shafarevich-torsion` (`project-01`) | `Statements.ShafarevichVarietiesProvedB` | `Statements.ShafarevichVarieties` | `ShafarevichVarietiesProofB.aux_sym_8590` | `ShafarevichVarieties.Varieties` |
| 5 | `bombieri-lang-shafarevich-torsion` (`project-01`) | `Statements.SzpiroConjectureSharpProvedF` | `Statements.SzpiroConjectureSharp` | `AuxNs5593.aux_sym_8590` | `SzpiroConjectureSharp.OverField` |
| 6 | `bombieri-lang-shafarevich-torsion` (`project-01`) | `Statements.TorsionConjectureProved` | `Statements.TorsionConjecture` | `TorsionConjectureProof.aux_sym_8590` | `TorsionConjecture.Statement` |
| 7 | `bogomolov-miyaoka-yau-effective-faltings` (`project-02`) | `Statements.AbcInequalityRelativeProvedB` | `Statements.AbcInequalityRelative` | `AbcInequalityRelativeProofB.aux_sym_8590` | `AbcInequalityRelative.AllDegrees` |
| 8 | `bogomolov-miyaoka-yau-effective-faltings` (`project-02`) | `Statements.BogomolovMiyaokaYauProved` | `Statements.BogomolovMiyaokaYau` | `BogomolovMiyaokaYauProof.aux_sym_8590` | `BogomolovMiyaokaYau.Statement` |
| 9 | `bogomolov-miyaoka-yau-effective-faltings` (`project-02`) | `Statements.EffectiveFaltingsProved` | `Statements.EffectiveFaltings` | `FieldBoundsProof.aux_sym_8590` | `EffectiveFaltings.Statement` |
| 10 | `bogomolov-miyaoka-yau-effective-faltings` (`project-02`) | `Statements.EffectiveShafarevichProved` | `Statements.EffectiveShafarevich` | `AuxNs5189.aux_sym_8590` | `EffectiveShafarevich.Statement` |
| 11 | `bogomolov-miyaoka-yau-effective-faltings` (`project-02`) | `Statements.SharpMordellConjectureProved` | `Statements.SharpMordellConjecture` | `SharpMordellConjectureProof.aux_sym_8590` | `SharpMordellConjecture.Statement` |
| 12 | `erdos-szemeredi-skolem-effective-mordell` (`project-03`) | `Statements.EffectiveMordellProved` | `Statements.EffectiveMordell` | `EffectiveMordellProof.aux_sym_8590` | `EffectiveMordell.Statement` |
| 13 | `erdos-szemeredi-skolem-effective-mordell` (`project-03`) | `Statements.EffectiveMordellSharpProvedA` | `Statements.EffectiveMordellSharp` | `EffectiveMordellSharpProofA.aux_sym_8590` | `EffectiveMordellSharp.Special` |
| 14 | `erdos-szemeredi-skolem-effective-mordell` (`project-03`) | `Statements.EffectiveRidoutProved` | `Statements.EffectiveRidout` | `AuxNs6224.aux_sym_8590` | `EffectiveRidout.Statement` |
| 15 | `erdos-szemeredi-skolem-effective-mordell` (`project-03`) | `Statements.ErdosSzemerediProved` | `Statements.ErdosSzemeredi` | `AuxNs4189.aux_sym_8590` | `ErdosSzemeredi.Statement` |
| 16 | `erdos-szemeredi-skolem-effective-mordell` (`project-03`) | `Statements.FueterPolyaExplicitProved` | `Statements.FueterPolyaExplicit` | `AuxNs1975.aux_sym_8590` | `FueterPolyaExplicit.Statement` |
| 17 | `erdos-szemeredi-skolem-effective-mordell` (`project-03`) | `Statements.HeightConjectureProved` | `Statements.HeightConjecture` | `AuxNs3030.aux_sym_8590` | `HeightConjecture.Statement` |
| 18 | `erdos-szemeredi-skolem-effective-mordell` (`project-03`) | `Statements.SkolemPositivityProved` | `Statements.SkolemPositivity` | `SkolemPositivityProof.aux_sym_8590` | `SkolemPositivity.Statement` |
| 19 | `erdos-szemeredi-skolem-effective-mordell` (`project-03`) | `Statements.SkolemProblemProved` | `Statements.SkolemProblem` | `AuxNs1209.aux_sym_8590` | `SkolemProblem.Statement` |
| 20 | `erdos-szemeredi-skolem-effective-mordell` (`project-03`) | `Statements.UniformMordellCountSharpProvedC` | `Statements.UniformMordellCountSharp` | `UniformMordellCountSharpProofC.aux_sym_8590` | `UniformMordellCountSharp.Count` |
| 21 | `uniform-bombieri-lang-hypersurfaces` (`project-04`) | `Statements.BombieriLangHeightsProvedA` | `Statements.BombieriLangHeights` | `BombieriLangHeightsProofA.aux_sym_8590` | `BombieriLangHeights.FromEquations` |
| 22 | `uniform-bombieri-lang-hypersurfaces` (`project-04`) | `Statements.BombieriLangHypersurfaceProved` | `Statements.BombieriLangHypersurface` | `BombieriLangHypersurfaceProof.aux_sym_8590` | `BombieriLangHypersurface.Statement` |
| 23 | `uniform-bombieri-lang-hypersurfaces` (`project-04`) | `Statements.SerreUniformityQuestionProvedWB` | `Statements.SerreUniformityQuestion` | `AuxNs5413.aux_sym_8590` | `SerreUniformityQuestion.StrongUniformity` |
| 24 | `uniform-bombieri-lang-hypersurfaces` (`project-04`) | `Statements.UniformBombieriLangProved` | `Statements.UniformBombieriLang` | `AuxNs5770.aux_sym_8590` | `UniformBombieriLang.Statement` |
| 25 | `effective-faltings-cosets-bombieri-lang` (`project-05`) | `Statements.BombieriLangConjectureProvedA` | `Statements.BombieriLangConjecture` | `BombieriLangConjectureProofA.aux_sym_8590` | `BombieriLangConjecture.BombieriLangBound` |
| 26 | `effective-faltings-cosets-bombieri-lang` (`project-05`) | `Statements.BombieriLangHeightsProvedC` | `Statements.BombieriLangHeights` | `BombieriLangHeightsProofC.aux_sym_8590` | `BombieriLangHeights.WithForms` |
| 27 | `effective-faltings-cosets-bombieri-lang` (`project-05`) | `Statements.EffectiveFaltingsCosetsProved` | `Statements.EffectiveFaltingsCosets` | `EffectiveFaltingsCosetsProof.aux_sym_8590` | `EffectiveFaltingsCosets.Statement` |
| 28 | `effective-faltings-cosets-bombieri-lang` (`project-05`) | `Statements.FueterPolyaConjectureProvedB` | `Statements.FueterPolyaConjecture` | `FueterPolyaConjectureProofB.aux_sym_8590` | `FueterPolyaConjecture.RationalCase` |
| 29 | `effective-faltings-cosets-bombieri-lang` (`project-05`) | `Statements.SzpiroConjectureProvedA` | `Statements.SzpiroConjecture` | `AuxNs2535.aux_sym_8590` | `SzpiroConjecture.OverField ∧ SzpiroConjecture.ConstantComputable` |
| 30 | `vojta-conjecture-serre-uniformity` (`project-06`) | `Statements.EffectiveMordellSharpProvedB` | `Statements.EffectiveMordellSharp` | `EffectiveMordellSharpProofB.aux_sym_8590` | `EffectiveMordellSharp.AllDegrees` |
| 31 | `vojta-conjecture-serre-uniformity` (`project-06`) | `Statements.SerreUniformityQuestionProvedWA` | `Statements.SerreUniformityQuestion` | `SerreUniformityQuestionProofWA.aux_sym_8590` | `SerreUniformityQuestion.LargeImageAbove (2 ^ 2 ^ 2 ^ 20)` |
| 32 | `vojta-conjecture-serre-uniformity` (`project-06`) | `Statements.VojtaConjectureProved` | `Statements.VojtaConjecture` | `AuxNs6567.aux_sym_8590` | `VojtaConjecture.Statement` |
| 33 | `polynomial-values-fueter-polya` (`project-07`) | `Statements.FueterPolyaConjectureProvedA` | `Statements.FueterPolyaConjecture` | `AuxNs6694.aux_sym_8590` | `FueterPolyaConjecture.IntegerStatement` |
| 34 | `polynomial-values-fueter-polya` (`project-07`) | `Statements.PolynomialValuesProvedA` | `Statements.PolynomialValues` | `PolynomialValuesProofA.aux_sym_8590` | `PolynomialValues.FewValues` |
| 35 | `polynomial-values-fueter-polya` (`project-07`) | `Statements.PolynomialValuesProvedB` | `Statements.PolynomialValues` | `PolynomialValuesProofB.aux_sym_8590` | `PolynomialValues.Sectors` |
| 36 | `polynomial-values-fueter-polya` (`project-07`) | `Statements.SerreUniformityQuestionProvedWD` | `Statements.SerreUniformityQuestion` | `AuxNs772.aux_sym_8590` | `SerreUniformityQuestion.SerreUniformityRatAbove (2 ^ 2 ^ 161)` |
| 37 | `uniform-mordell-count-serre-uniformity` (`project-08`) | `Statements.SerreUniformityQuestionProvedWC` | `Statements.SerreUniformityQuestion` | `AuxNs2108.aux_sym_8590` | `SerreUniformityQuestion.SerreUniformity` |
| 38 | `uniform-mordell-count-serre-uniformity` (`project-08`) | `Statements.UniformMordellCountProved` | `Statements.UniformMordellCount` | `UniformMordellCountProof.aux_sym_8590` | `UniformMordellCount.Statement` |
| 39 | `uniform-mordell-count-serre-uniformity` (`project-08`) | `Statements.UniformMordellCountSharpProvedM` | `Statements.UniformMordellCountSharp` | `UniformMordellCountSharpProofM.aux_sym_8590` | `UniformMordellCountSharp.Model` |
| 40 | `bombieri-lang-explicit-heights` (`project-09`) | `Statements.BombieriLangHeightsProvedD` | `Statements.BombieriLangHeights` | `BombieriLangHeightsProofD.aux_sym_8590` | `BombieriLangHeights.ExplicitlyComputed` |
| 41 | `szpiro-conjecture-rationals` (`project-10`) | `Statements.SzpiroConjectureProvedB` | `Statements.SzpiroConjecture` | `AuxNs2248.aux_sym_8590` | `SzpiroConjecture.OverRationals` |
| 42 | `szpiro-conjecture-rationals` (`project-10`) | `Statements.SzpiroConjectureSharpProvedQ` | `Statements.SzpiroConjectureSharp` | `AuxNs2756.aux_sym_8590` | `SzpiroConjectureSharp.OverRationals` |
| 43 | `abc-rationals-effective-roth-subspace` (`project-11`) | `Statements.AbcInequalityRationalsProved` | `Statements.AbcInequalityRationals` | `AuxNs1015.aux_sym_8590` | `AbcInequalityRationals.Statement` |
| 44 | `abc-rationals-effective-roth-subspace` (`project-11`) | `Statements.ClassGroupsAndFieldsProved` | `Statements.ClassGroupsAndFields` | `AuxNs1807.aux_sym_8590` | `ClassGroupsAndFields.Statement` |
| 45 | `abc-rationals-effective-roth-subspace` (`project-11`) | `Statements.EffectiveRothProved` | `Statements.EffectiveRoth` | `AuxNs2551.aux_sym_8590` | `EffectiveRoth.Statement` |
| 46 | `abc-rationals-effective-roth-subspace` (`project-11`) | `Statements.EffectiveSubspaceProved` | `Statements.EffectiveSubspace` | `AuxNs3997.aux_sym_8590` | `EffectiveSubspace.Statement` |
| 47 | `abc-rationals-effective-roth-subspace` (`project-11`) | `Statements.MordellPlaneCurvesProved` | `Statements.MordellPlaneCurves` | `AuxNs2864.aux_sym_8590` | `MordellPlaneCurves.Statement` |
| 48 | `four-term-s-unit-equation` (`project-12`) | `Statements.FourTermEquationProvedA` | `Statements.FourTermEquation` | `FourTermEquationProofA.aux_sym_8590` | `FourTermEquation.Bound` |
| 49 | `abc-number-fields-and-relative-abc` (`project-13`) | `Statements.AbcInequalityFieldsProved` | `Statements.AbcInequalityFields` | `FieldBoundsProof.aux_sym_8590` | `AbcInequalityFields.Statement` |
| 50 | `abc-number-fields-and-relative-abc` (`project-13`) | `Statements.AbcInequalityRelativeProvedA` | `Statements.AbcInequalityRelative` | `AbcInequalityRelativeProofA.aux_sym_8590` | `AbcInequalityRelative.RelativeForm` |
| 51 | `extended-riemann-artin-dedekind-zeros` (`project-zeros`) | `Statements.ArtinHolomorphyProved` | `Statements.ArtinHolomorphy` | `artinHolomorphy_proved` | `ArtinHolomorphy.Statement` |
| 52 | `extended-riemann-artin-dedekind-zeros` (`project-zeros`) | `Statements.DedekindConjectureProvedC` | `Statements.DedekindConjecture` | `DedekindConjectureProofC.aux_sym_8590` | `DedekindConjecture.Quotient` |
| 53 | `extended-riemann-artin-dedekind-zeros` (`project-zeros`) | `Statements.DedekindConjectureProvedE` | `Statements.DedekindConjecture` | `DedekindConjectureProofE.aux_sym_8590` | `DedekindConjecture.Compositum` |
| 54 | `extended-riemann-artin-dedekind-zeros` (`project-zeros`) | `Statements.ExtendedRiemannHypothesisProvedB` | `Statements.ExtendedRiemannHypothesis` | `ExtendedRiemannHypothesisProofB.aux_sym_8590` | `ExtendedRiemannHypothesis.Statement` |
| 55 | `zilber-pink-conjecture-and-heights` (`project-zilber-pink`) | `Statements.ZilberPinkConjectureProvedC` | `Statements.ZilberPinkConjecture` | `AuxNs1040.aux_sym_8590` | `ZilberPinkConjecture.Statement` |
| 56 | `zilber-pink-conjecture-and-heights` (`project-zilber-pink`) | `Statements.ZilberPinkHeightsProvedC` | `Statements.ZilberPinkHeights` | `AuxNs1986.aux_sym_8590` | `ZilberPinkHeights.Statement` |

---

## 3. Reproducing Kernel & Axiom Checks (`v4.34.1`)

```bash
cd Arithmetic/extended-riemann-artin-dedekind-zeros
lake exe cache get
lake build
lake env leanchecker --fresh Statements.ExtendedRiemannHypothesisProvedB

lake env lean --stdin <<'EOF'
import Statements.ExtendedRiemannHypothesisProvedB
#print axioms ExtendedRiemannHypothesisProofB.aux_sym_8590
EOF
```
