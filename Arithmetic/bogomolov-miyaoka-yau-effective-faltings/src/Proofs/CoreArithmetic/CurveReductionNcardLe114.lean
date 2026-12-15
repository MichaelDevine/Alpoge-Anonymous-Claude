module
public import Proofs.CoreArithmetic.CurveReductionCoreArithmeticLePart7
public import Proofs.CombinatoricsGraph.CurveReductionSetsNcardSumLe

@[expose] public section

noncomputable section

open Arithmetic2.V.EffectiveForm Polynomial
open scoped Polynomial.Bivariate

namespace Arithmetic2.CurveReduction

variable {R : Type} [CommRing R] {ν : IsSubadditiveTensorNorm R} {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) {i b : ℕ} {s : ArtinGaloisNs502} {ψ φ : Type}
include hG

theorem CoreArithmeticNs704.CoreArithmeticNs3446.ncard_le_lem_114 {t : CoreArithmeticNs704 (CoreArithmeticStruct444 s.σ.g) s.coreArithmeticDef_822 R}
    (ht : t.CoreArithmeticNs3446 ν (G^[i] b)) (hs : s.CoreArithmeticNs3446 (G^[i] b)) : t.coeffDef_2.encard ≤ (G^[i + 15] b : ℕ) := by
  have hκ : Nat.card (CoreArithmeticStruct444 s.σ.g) ≤ G^[i + 12] b := hG.up (card_le_lem_760 hG hs.model.genus) (by omega)
  have hχ : (⋃ c, coeffDef_48 (t.χ c)).encard ≤ (G^[i + 13] b : ℕ) :=
    hG.ncard_le_of_card_lem_10 hκ fun c => hG.ncard_le_lem_58 (ν.ncard_le_lem_10 hG (ht.eqn c)) (by omega)
  have hτ : (⋃ γ, mvpolyPolyDef_422 (t.τ γ)).encard ≤ (G^[i + 13] b : ℕ) :=
    hG.ncard_le_of_card_lem_10 (ArtinGaloisNs502.CoreArithmeticNs3446.card_le_lem_660 hG hs) fun γ =>
      hG.ncard_le_lem_58 (ν.ncard_le_lem_112 hG (ht.trace γ)) (by omega)
  exact hG.ncard_le_lem_58 (hG.ncard_le_lem_2 hχ hτ) (by omega)

theorem CoreArithmeticNs3828.CoreArithmeticNs3446.ncard_le_lem_80 {t : CoreArithmeticNs3828 s φ R} (ht : t.CoreArithmeticNs3446 ν (G^[i] b))
    (hs : s.CoreArithmeticNs3446 (G^[i] b)) (c : CoreArithmeticStruct222 s φ) (u : CoreArithmeticNs1012 s R) (f : φ) :
    (t.core_arithmetic_le_lem_12 c u f).encard ≤ (G^[i + 18] b : ℕ) := by
  have hL : Nat.card s.CoreArithmeticStruct60 ≤ G^[i + 16] b := hG.up (ArtinGaloisNs502.CoreArithmeticNs3446.card_le_lem_1110 hG hs) (by omega)
  have hU : (⋃ η ∈ c.lines f, (t.table f η).coeffDef_2).encard ≤ (G^[i + 17] b : ℕ) :=
    hG.ncard_le_of_card_lem hL _ fun η =>
      hG.ncard_le_lem_58 (CoreArithmeticNs704.CoreArithmeticNs3446.ncard_le_lem_114 hG (ht.table f η) hs) (by omega)
  exact hG.ncard_le_lem _ hU

theorem CoreArithmeticNs244.CoreArithmeticNs3446.ncard_le_lem_80 {P : CoreArithmeticNs244 R} {u : CoreArithmeticNs1012 s R} (hP : P.CoreArithmeticNs3446 ν (G^[i] b))
    (hu : u.CoreArithmeticNs3446 ν (G^[i] b)) (hs : s.CoreArithmeticNs3446 (G^[i] b)) (A : s.σ.Γ) {e : ℕ} (he : e ≤ G^[i] b) :
    (P.core_arithmetic_le_lem_12 u A e).encard ≤ (G^[i + 36] b : ℕ) := by
  have hE := CoreArithmeticNs1012.CoreArithmeticNs3446.core_arithmetic_le_lem_858 hG hu hs A
  have hN := ν.witt_subspace_eq_of_mvpoly_poly_lem.artin_galois_le_of_nat_deg_lem hG (i := i + 2) (CoreArithmeticNs244.CoreArithmeticNs3446.core_arithmetic_le_lem_282 hG hP) (hG.up he (by omega))
  have hB : Nat.card (CoreArithmeticStruct508 s.σ.g) ≤ G^[i + 23] b := hG.up (card_le_lem_1050 hG hs.model.genus) (by omega)
  have hI : (⋃ k, coeffDef_48 (u.coreArithmeticDef_472 A (s.basis k) %ₘ u.mvpolyPolyDef_636 A)).encard ≤ (G^[i + 24] b : ℕ) :=
    hG.ncard_le_of_card_lem_10 hB fun k =>
      ν.ncard_le_lem_10 hG (ν.witt_subspace_eq_of_mvpoly_poly_lem.combinatorics_graph_le_lem_2078 hG (CoreArithmeticNs1012.CoreArithmeticNs3446.core_arithmetic_le_lem_1674 hG hu hs A (s.basis k)) hE)
  have h₁ := ν.ncard_le_lem_10 hG hE
  have h₂ := hG.ncard_le_lem_2 h₁ (hG.ncard_le_lem_58 (ν.ncard_le_lem_10 hG hP.num) (by omega))
  have h₃ := hG.ncard_le_lem_2 h₂ (hG.ncard_le_lem_58 (ν.ncard_le_lem_10 hG hP.den) (by omega))
  have h₄ := hG.ncard_le_lem_2 h₃ (hG.ncard_le_lem_58 (ν.ncard_le_lem_10 hG hP.prop_fld_1980) (by omega))
  have h₅ := hG.ncard_le_lem_2 h₄ (hG.ncard_le_lem_58 (ν.ncard_le_lem_10 hG hP.prop_fld_684) (by omega))
  have h₆ := hG.ncard_le_lem_2 h₅ (hG.ncard_le_lem_58 (ν.ncard_le_lem_112 hG hP.poly) (by omega))
  have h₇ := hG.ncard_le_lem_2 h₆ (hG.ncard_le_lem_58 (ν.ncard_le_lem_112 hG hP.inverse) (by omega))
  have h₈ := hG.ncard_le_lem_2 h₇ (hG.ncard_le_lem_58 (ν.ncard_le_lem_112 hG hN) (by omega))
  have h₉ := hG.ncard_le_lem_2 (hG.ncard_le_lem_58 h₈ (by omega)) hI
  exact hG.ncard_le_lem_58 (hG.ncard_le_lem _ h₉) (by omega)

theorem CoreArithmeticNs970.CoreArithmeticNs3446.ncard_le_lem_80 {t : CoreArithmeticNs970 s φ R} (ht : t.CoreArithmeticNs3446 ν (G^[i] b))
    (hs : s.CoreArithmeticNs3446 (G^[i] b)) (c : CoreArithmeticNs3926 s φ) (f : φ) : (t.core_arithmetic_le_lem_12 c f).encard ≤ (G^[i + 40] b : ℕ) := by
  have hd : Nat.card (Fin (coreArithmeticDef_1262 s.σ.g 4)) ≤ G^[i + 18] b :=
    hG.card_le_lem_784 (hG.up (core_arithmetic_le_lem_6530 hG (i := i + 2) (hG.up hs.model.genus (by omega))
      (hG.combinatorics_graph_le_lem_30 (by norm_num))) (by omega))
  have h₁ := hG.ncard_le_lem_2 (CoreArithmeticNs3828.CoreArithmeticNs3446.ncard_le_lem_80 hG ht.classes hs c.toCoreArithmeticStruct222 t.base f)
    (hG.ncard_le_lem_76 hd (t.θ f))
  have h₂ := hG.ncard_le_lem_2 h₁ (hG.ncard_le_lem_58 (hG.ncard_le_lem_76 hd (t.M f)) (by omega))
  exact hG.ncard_le_lem_58 h₂ (by omega)

theorem CoreArithmeticNs2456.CoreArithmeticNs3446.ncard_le_lem_80 {t : CoreArithmeticNs2456 s ψ φ R} (ht : t.CoreArithmeticNs3446 ν (G^[i] b))
    (hs : s.CoreArithmeticNs3446 (G^[i] b)) {c : CoreArithmeticNs2900 s ψ φ} (hc : c.CoreArithmeticNs3446 (G^[i] b)) (f : ψ ⊕ φ) :
    (t.core_arithmetic_le_lem_12 c f).encard ≤ (G^[i + 40] b : ℕ) := by
  rcases f with f | f
  · exact hG.ncard_le_lem_58 (CoreArithmeticNs244.CoreArithmeticNs3446.ncard_le_lem_80 hG (ht.pair f) ht.base hs (c.first f) hc.power) (by omega)
  · have hr : Nat.card (Fin s.β.r) ≤ G^[i] b := hG.card_le_lem_784 hs.branch.values
    have hq : Nat.card (CoreArithmeticNs2110 (Fin s.β.r)) ≤ G^[i + 18] b :=
      hG.up (ArtinGaloisNs502.CoreArithmeticNs3446.card_le_lem_1058 hG hs) (by omega)
    have h_eq_hyp_2206 : Nat.card (Fin s.β.r × Fin s.β.r) ≤ G^[i + 19] b := hG.up (hG.card_le_lem_482 hr hr) (by omega)
    have h₁ := hG.ncard_le_lem_2 (CoreArithmeticNs3828.CoreArithmeticNs3446.ncard_le_lem_80 hG ht.classes hs c.toCoreArithmeticStruct222 t.base f)
      (hG.ncard_le_of_card_lem_2 hq t.base.artin_galois_eq_lem_56 (c.val_fld_848 f))
    have h₂ := hG.ncard_le_lem_2 h₁ (hG.ncard_le_lem_76 h_eq_hyp_2206 fun mvpolyPolyAbsDef_78 => t.part f mvpolyPolyAbsDef_78.1 mvpolyPolyAbsDef_78.2)
    have h₃ := hG.ncard_le_lem_2 h₂ (hG.ncard_le_lem_58 (hG.ncard_le_lem_76 h_eq_hyp_2206 fun mvpolyPolyAbsDef_78 => t.prop_fld_1516 f mvpolyPolyAbsDef_78.1 mvpolyPolyAbsDef_78.2) (by omega))
    exact hG.ncard_le_lem_58 (hG.ncard_le_lem (t.small c f) h₃) (by omega)

end Arithmetic2.CurveReduction
