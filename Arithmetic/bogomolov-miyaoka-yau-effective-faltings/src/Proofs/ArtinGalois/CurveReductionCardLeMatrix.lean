module
public import Proofs.CoreArithmetic.CurveReductionCoreArithmeticNs3446Part2
public import Proofs.CoreArithmetic.CoreArithmeticNs3170CoreArithmeticLe

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module AbcStatement Polynomial IntermediateField ArtinGaloisNs1868.V ArtinGaloisNs2170
open Arithmetic2.V.EffectiveForm
open scoped Polynomial.Bivariate

namespace Arithmetic2.CurveReduction

variable {G : ℕ → ℕ} {s : ArtinGaloisNs502} {b : ℕ}

theorem ArtinGaloisNs1850.card_le_of_matrix_lem_2 (hG : CoreArithmeticNs3170 G) (hs : s.CoreArithmeticNs3446 b) (Λ : Set (ArtinGaloisNs1850 s)) : Nat.card Λ ≤ jump G b := by
  have hs₀ : s.CoreArithmeticNs3446 (G^[0] b) := hs
  have hD : Nat.card (Fin (coreArithmeticDef_1262 s.σ.g 4)) ≤ G^[6] b :=
    hG.card_le_lem_784 (core_arithmetic_le_lem_6530 hG (i := 2) (hG.core_arithmetic_le_lem_78 2 hs.model.genus) (hG.combinatorics_graph_le_lem_30 (i := 0) (by norm_num)))
  have hL : Nat.card s.CoreArithmeticStruct60 ≤ G^[4] b := hs₀.card_le_lem_1110 hG
  have hE : Nat.card (CoreArithmeticStruct444 s.σ.g → Fin s.coreArithmeticDef_822) ≤ G^[12] b := hs₀.card_le_lem_660 hG
  have hN : Nat.card (Fin (s.logSumDef_4 + 1)) ≤ G^[21] b := hG.card_le_lem_784 (hG.combinatorics_graph_le_lem_26 (hs₀.card_le_lem_1214 hG))
  have h_eq_hyp_8652 : Nat.card (Fin (coreArithmeticDef_1262 s.σ.g 4) → s.CoreArithmeticStruct60) ≤ G^[7] b :=
    hG.card_le_lem_160 hD (hG.up hL (by norm_num))
  have h_card_hyp_118 : Nat.card (Fin (coreArithmeticDef_1262 s.σ.g 4) → CoreArithmeticStruct444 s.σ.g → Fin s.coreArithmeticDef_822) ≤ G^[13] b :=
    hG.card_le_lem_160 (hG.up hD (by norm_num)) hE
  have h_card_hyp_68 : Nat.card (Fin (coreArithmeticDef_1262 s.σ.g 4) → Fin (coreArithmeticDef_1262 s.σ.g 4) → CoreArithmeticStruct444 s.σ.g → Fin s.coreArithmeticDef_822) ≤
      G^[14] b :=
    hG.card_le_lem_160 (hG.up hD (by norm_num)) h_card_hyp_118
  have h_card_hyp_106 : Nat.card (Fin (coreArithmeticDef_1262 s.σ.g 4) → Fin (s.logSumDef_4 + 1)) ≤ G^[22] b :=
    hG.card_le_lem_160 (hG.up hD (by norm_num)) hN
  have hB : ∀ {j : ℕ}, Nat.card Bool ≤ G^[j + 1] b := hG.card_le_lem_1230
  have h_eq_hyp_1172 := hG.card_le_lem_482 (hB (j := 26)) <| hG.card_le_lem_482 (hB (j := 25)) <|
    hG.card_le_lem_482 (hG.up (hG.card_le_lem_168 hL) (j := 25) (by norm_num)) <|
    hG.card_le_lem_482 (hG.up h_eq_hyp_8652 (j := 24) (by norm_num)) <| hG.card_le_lem_482 (hG.up h_card_hyp_118 (j := 23) (by norm_num)) <|
    hG.card_le_lem_482 (hG.up h_card_hyp_68 (j := 22) (by norm_num)) h_card_hyp_106
  have hinj : Function.Injective
      (fun t : ArtinGaloisNs1850 s => (t.infinite, t.good, t.lines, t.line, t.polynomialRingsDef_1234, t.deriv_supp_norm_eq_zero_lem, t.index)) := fun t t' h => by
    simp only [Prod.mk.injEq] at h
    obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := h
    exact ArtinGaloisNs1850.ext h₁ h₂ h₃ h₄ h₅ h₆ h₇
  exact hG.core_arithmetic_le_lem_386 (n := 28) (by norm_num) (hG.card_le_lem (· ∈ Λ) (hG.card_le_of_inj_lem hinj h_eq_hyp_1172))

theorem ArtinGaloisNs1850.artin_galois_prop_lem_2352 (hG : CoreArithmeticNs3170 G) (hs : s.CoreArithmeticNs3446 b) (Λ : Set (ArtinGaloisNs1850 s)) {A : ℕ} (hA : A ≤ b)
    (pivot : Fin (coreArithmeticDef_1262 s.σ.g 4)) : (ArtinGaloisNs1850.combinatoricsGraphDef Λ A pivot).CoreArithmeticNs3446 (jump G b) := by
  have hs₀ : s.CoreArithmeticNs3446 (G^[0] b) := hs
  exact ⟨hG.core_arithmetic_le_lem_386 (n := 0) (by norm_num) hA, fun f l =>
    hG.core_arithmetic_le_lem_386 (n := 20) (by norm_num) ((Fin.is_le (f.1.index l)).trans (hs₀.card_le_lem_1214 hG))⟩

variable {R : ℕ}

theorem ArtinGaloisNs520.card_le_lem_244 (hG : CoreArithmeticNs3170 G) (hs : s.CoreArithmeticNs3446 b) (τ : ArtinGaloisNs520 s R) : Nat.card τ.2.1 ≤ jump G b :=
  hG.core_arithmetic_le_lem_386 (n := 1) (by norm_num)
    (hG.card_le_lem (· ∈ τ.2.1) (hG.card_le_lem_482 (i := 0) hs.model.artin_galois_iff_of_mvpoly_poly_lem_72 hs.model.artin_galois_iff_of_mvpoly_poly_lem_72))

theorem ArtinGaloisNs520.card_abs_prod_le_lem_4 (hG : CoreArithmeticNs3170 G) (hs : s.CoreArithmeticNs3446 b) (hR : R ≤ b) (τ : ArtinGaloisNs520 s R) :
    Nat.card τ.2.2 ≤ jump G b := by
  have hs₀ : s.CoreArithmeticNs3446 (G^[0] b) := hs
  have hr : Nat.card (Fin s.β.r) ≤ G^[0] b := hG.card_le_lem_784 hs.branch.values
  have hR₁ : Nat.card (Fin (R + 1)) ≤ G^[1] b := hG.card_le_lem_784 (hG.combinatorics_graph_le_lem_26 (i := 0) hR)
  have h_step_hyp_24002 : Nat.card (Fin s.β.r → Fin (R + 1)) ≤ G^[2] b := hG.card_le_lem_160 (hG.up hr (by norm_num)) hR₁
  have h_card_hyp_168 : Nat.card (Fin s.β.r → Fin s.β.r → Fin (R + 1)) ≤ G^[3] b :=
    hG.card_le_lem_160 (hG.up hr (by norm_num)) h_step_hyp_24002
  have h_card_hyp_134 : Nat.card (WittSubspaceStruct288 s.β.r R) ≤ G^[6] b :=
    hG.card_le_lem_482 (hG.card_le_lem_1230 (i := 4)) <|
      hG.card_le_lem_482 (hG.card_le_lem_168 (hs₀.card_le_lem_1058 hG)) (hG.card_le_lem_482 h_card_hyp_168 h_card_hyp_168)
  exact hG.core_arithmetic_le_lem_386 (n := 6) (by norm_num) (hG.card_le_lem (· ∈ τ.2.2) h_card_hyp_134)

theorem ArtinGaloisNs520.artin_galois_prop_lem_2352 (hG : CoreArithmeticNs3170 G) (hs : s.CoreArithmeticNs3446 b) (hR : R ≤ b) (τ : ArtinGaloisNs520 s R) {A : ℕ} (hA : A ≤ b)
    {root : Fin s.β.r} (hτ : τ.ConvexMeasureAlgebraNs root) : (τ.combinatoricsGraphDef A root hτ).CoreArithmeticNs3446 (jump G b) := by
  have hs₀ : s.CoreArithmeticNs3446 (G^[0] b) := hs
  have cardDef_78 : ∀ x : Fin (R + 1), (x : ℕ) ≤ jump G b := fun x =>
    hG.core_arithmetic_le_lem_386 (n := 0) (by norm_num) ((Fin.is_le x).trans hR)
  exact ⟨hG.core_arithmetic_le_lem_386 (n := 0) (by norm_num) hA, hG.core_arithmetic_le_lem_386 (n := 5) (by norm_num) (hs₀.core_arithmetic_le_lem_5576 hG),
    fun f k l => cardDef_78 (f.1.2.2.1 k l), fun f k l => cardDef_78 (f.1.2.2.2 k l)⟩

end Arithmetic2.CurveReduction
