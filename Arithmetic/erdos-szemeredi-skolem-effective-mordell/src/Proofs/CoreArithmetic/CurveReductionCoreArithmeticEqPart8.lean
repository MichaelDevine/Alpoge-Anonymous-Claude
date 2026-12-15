module
public import Proofs.CoreArithmetic.CurveReductionCoreArithmeticEqPart7

@[expose] public section

noncomputable section

open Arithmetic2.V.EffectiveForm Polynomial
open scoped Polynomial.Bivariate

namespace Arithmetic2.CurveReduction

variable {S : Type} [CommRing S] {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) {i b : ℕ} {s : ArtinGaloisNs502} {ψ φ : Type} [Finite ψ] [Finite φ]
include hG

theorem CoreArithmeticNs244.CoreArithmeticNs3446.core_arithmetic_eq_of_ncard_lem {t : CoreArithmeticNs244 S} (ht : t.CoreArithmeticNs3446 (coreArithmeticDef_2662 S) (G^[i] b)) :
    ∃ Z : Set S, Z.encard ≤ (G^[i + 20] b : ℕ) ∧
      ∀ (R : Type) [CommRing R] (ν : IsSubadditiveTensorNorm R) (ρ : R →+* S), ν.CombinatoricsGraphValuesNs ρ Z →
        ∃ t₀ : CoreArithmeticNs244 R, t₀.schemesCurvesDef_528 ρ = t ∧ t₀.CoreArithmeticNs3446 ν (G^[i + 5] b) := by
  refine ⟨coeffDef_48 t.num ∪ coeffDef_48 t.den ∪ coeffDef_48 t.prop_fld_1980 ∪ coeffDef_48 t.prop_fld_684 ∪
    mvpolyPolyDef_422 t.n ∪ mvpolyPolyDef_422 t.prop_fld_1234 ∪ mvpolyPolyDef_422 t.a ∪ coeffDef_48 t.χ ∪ {t.lcInv}, ?_, fun R _ ν ρ h => ?_⟩
  · have hu {j : ℕ} {Z W : Set S} (IsConvexMeasureExistsPred82 : Z.encard ≤ (G^[j] b : ℕ)) (hW : W.encard ≤ (G^[i + 5] b : ℕ))
        (hj : i + 5 ≤ j) : (Z ∪ W).encard ≤ (G^[j + 1] b : ℕ) :=
      hG.ncard_le_lem_2 IsConvexMeasureExistsPred82 (hG.ncard_le_lem_58 hW hj)
    have h₂ {q : S[X][Y]} (hq : (coreArithmeticDef_2662 S).CombinatoricsGraphNs350.size q ≤ G^[i] b) :
        (coeffDef_48 q).encard ≤ (G^[i + 5] b : ℕ) := (coreArithmeticDef_2662 S).ncard_le_lem_10 hG hq
    have h₁ {q : S[X]} (hq : (coreArithmeticDef_2662 S).witt_subspace_eq_of_mvpoly_poly_lem.size q ≤ G^[i] b) :
        (mvpolyPolyDef_422 q).encard ≤ (G^[i + 5] b : ℕ) := hG.ncard_le_lem_58 ((coreArithmeticDef_2662 S).ncard_le_lem_112 hG hq) (by omega)
    have hl : ({t.lcInv} : Set S).encard ≤ (G^[i + 5] b : ℕ) :=
      hG.ncard_le_lem_58 (hG.card_ncard_le_lem_6 (i := i) t.lcInv) (by omega)
    exact hG.ncard_le_lem_58 (hu (hu (hu (hu (hu (hu (hu (hu (h₂ ht.num) (h₂ ht.den) le_rfl) (h₂ ht.prop_fld_1980)
      (by omega)) (h₂ ht.prop_fld_684) (by omega)) (h₁ ht.poly) (by omega)) (h₁ ht.prop_fld_1234) (by omega))
      (h₁ ht.inverse) (by omega)) (h₂ ht.eqn) (by omega)) hl (by omega)) (by omega)
  · obtain ⟨num, hnum, h_eq_hyp_6874⟩ := (h.mono fun x hx => by simp [hx]).core_arithmetic_mem_lem_204 hG ht.num
    obtain ⟨den, hden, h_eq_hyp_8974⟩ := (h.mono fun x hx => by simp [hx]).core_arithmetic_mem_lem_204 hG ht.den
    obtain ⟨pc, hpc, h_step_hyp_43190⟩ := (h.mono fun x hx => by simp [hx]).core_arithmetic_mem_lem_204 hG ht.prop_fld_1980
    obtain ⟨cont_eq_lem_72, hwc, h_step_hyp_38492⟩ := (h.mono fun x hx => by simp [hx]).core_arithmetic_mem_lem_204 hG ht.prop_fld_684
    obtain ⟨n, hn, hns⟩ := (h.mono fun x hx => by simp [hx]).witt_poly_coeff_eq_lem_2 hG ht.poly
    obtain ⟨w, hw, hws⟩ := (h.mono fun x hx => by simp [hx]).witt_poly_coeff_eq_lem_2 hG ht.prop_fld_1234
    obtain ⟨a, ha, convex_measure_prop_lem_1812⟩ := (h.mono fun x hx => by simp [hx]).witt_poly_coeff_eq_lem_2 hG ht.inverse
    obtain ⟨χ, hχ, hχs⟩ := (h.mono fun x hx => by simp [hx]).core_arithmetic_mem_lem_204 hG ht.eqn
    obtain ⟨l, hl, hls⟩ := h.lin_indep_matrix_det_exists_lem hG (i := i) (z := t.lcInv) (by simp)
    refine ⟨⟨num, den, pc, cont_eq_lem_72, n, w, t.prop_fld_352, a, χ, l⟩, ?_,
      ⟨h_eq_hyp_6874, h_eq_hyp_8974, h_step_hyp_43190, h_step_hyp_38492, hns, hws, hG.up ht.prop_fld_352 (by omega), convex_measure_prop_lem_1812, hχs, hls⟩⟩
    cases t
    simp only [CoreArithmeticNs244.schemesCurvesDef_528, hnum, hden, hpc, hwc, hn, hw, ha, hχ, hl]

theorem CoreArithmeticNs2456.CoreArithmeticNs3446.core_arithmetic_eq_of_ncard_lem {t : CoreArithmeticNs2456 s ψ φ S} (ht : t.CoreArithmeticNs3446 (coreArithmeticDef_2662 S) (G^[i] b))
    (hs : s.CoreArithmeticNs3446 (G^[i] b)) (hψ : Nat.card ψ ≤ G^[i] b) (hφ : Nat.card φ ≤ G^[i] b) :
    ∃ Z : Set S, Z.encard ≤ (G^[i + 40] b : ℕ) ∧
      ∀ (R : Type) [CommRing R] (ν : IsSubadditiveTensorNorm R) (ρ : R →+* S), ν.CombinatoricsGraphValuesNs ρ Z →
        ∃ t₀ : CoreArithmeticNs2456 s ψ φ R, t₀.schemesCurvesDef_528 ρ = t ∧ t₀.CoreArithmeticNs3446 ν (G^[i + 5] b) := by
  obtain ⟨MvpolyPolyStruct30, h_le_hyp_776, hb⟩ := CoreArithmeticNs1012.CoreArithmeticNs3446.core_arithmetic_eq_of_ncard_lem hG ht.base hs
  obtain ⟨MatrixLinearNs332, hZc, hc⟩ := CoreArithmeticNs3828.CoreArithmeticNs3446.core_arithmetic_eq_of_ncard_lem hG ht.classes hs hφ
  choose ZilberPinkHolds h_eq_hyp_3170 hP using fun f => CoreArithmeticNs244.CoreArithmeticNs3446.core_arithmetic_eq_of_ncard_lem hG (ht.pair f)
  refine ⟨MvpolyPolyStruct30 ∪ MatrixLinearNs332 ∪ (⋃ f, ZilberPinkHolds f) ∪ Set.range (fun x : φ × Fin s.β.r × Fin s.β.r => t.part x.1 x.2.1 x.2.2) ∪
    Set.range (fun x : φ × Fin s.β.r × Fin s.β.r => t.prop_fld_1516 x.1 x.2.1 x.2.2), ?_, fun R _ ν ρ h => ?_⟩
  · have hr : Nat.card (Fin s.β.r) ≤ G^[i] b := hG.card_le_lem_784 hs.branch.values
    have hx : Nat.card (φ × Fin s.β.r × Fin s.β.r) ≤ G^[i + 32] b :=
      hG.up (hG.card_le_lem_482 (hG.up hφ (by omega)) (hG.card_le_lem_482 hr hr)) (by omega)
    have hU : (⋃ f, ZilberPinkHolds f).encard ≤ (G^[i + 31] b : ℕ) :=
      hG.ncard_le_lem_58 (hG.ncard_le_of_card_lem_10 (hG.up hψ (by omega)) h_eq_hyp_3170) (by omega)
    have h₁ := hG.ncard_le_lem_2 (hG.ncard_le_lem_2 h_le_hyp_776 hZc) hU
    have h₂ := hG.ncard_le_lem_2 h₁ (hG.ncard_le_lem_76 hx fun x => t.part x.1 x.2.1 x.2.2)
    exact hG.ncard_le_lem_58 (hG.ncard_le_lem_2 h₂
      (hG.ncard_le_lem_76 (hG.up hx (by omega)) fun x => t.prop_fld_1516 x.1 x.2.1 x.2.2)) (by omega)
  · obtain ⟨b₀, hb₀, h_step_hyp_58326⟩ := hb R ν ρ (h.mono fun x hx => Or.inl (Or.inl (Or.inl (Or.inl hx))))
    obtain ⟨c₀, hc₀, h_step_hyp_47194⟩ := hc R ν ρ (h.mono fun x hx => Or.inl (Or.inl (Or.inl (Or.inr hx))))
    choose P₀ hP₀ h_step_hyp_31574 using fun f =>
      hP f R ν ρ (h.mono fun x hx => Or.inl (Or.inl (Or.inr (Set.mem_iUnion.2 ⟨f, hx⟩))))
    choose u hu hus using fun f k l =>
      h.lin_indep_matrix_det_exists_lem hG (i := i) (Set.mem_union_left _ (Set.mem_union_right _ ⟨(f, k, l), rfl⟩))
    choose v core_arithmetic_eq_lem_15176 hvs using fun f k l => h.lin_indep_matrix_det_exists_lem hG (i := i) (Set.mem_union_right _ ⟨(f, k, l), rfl⟩)
    refine ⟨⟨b₀, c₀, P₀, u, v⟩, ?_, ⟨h_step_hyp_58326, h_step_hyp_47194, h_step_hyp_31574, hus, hvs⟩⟩
    cases t
    simp only [CoreArithmeticNs2456.schemesCurvesDef_528, hb₀, hc₀, hP₀, hu, core_arithmetic_eq_lem_15176]

end Arithmetic2.CurveReduction
