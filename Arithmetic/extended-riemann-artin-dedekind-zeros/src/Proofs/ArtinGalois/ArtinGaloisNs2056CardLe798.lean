module

public import Proofs.ArtinGalois.SchemesCurvesNs564Sqrt2
public import Proofs.CoreArithmetic.CoreArithmeticUnitPart110
public import Proofs.ArtinGalois.SchemesCurvesNs564Star
public import Proofs.ArtinGalois.SchemesCurvesNs564IdealNormIdeal
public import Proofs.CoreArithmetic.CoreArithmeticNs2344AbsLe872
public import Proofs.ArtinGalois.SchemesCurvesNs564ArtinGaloisStruct138
public import Proofs.ConvexMeasure.QuantitativeLogExpGalois
public import Proofs.ArtinGalois.SchemesCurvesNs564ArtinGaloisLePart15
public import Proofs.ConvexMeasure.ConvexMeasureNs288DisjointLe12
public import Proofs.ArtinGalois.ArtinGaloisNs3140ArtinGaloisLePart3
public import Proofs.ArtinGalois.ArtinGaloisNs2056CoreArithmeticEq
public import Proofs.ArtinGalois.ArtinGaloisNs1242ArtinGalois1516
public import Proofs.ArtinGalois.ArtinGaloisNs1242ArtinGaloisEq

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs2056
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
theorem card_le_lem_798 (hH : Quantitative.IsExpGaloisExistsPred L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r₁ r₂ : ℕ) (F F' : ℕ → ArtinGaloisNs950 L) (t : ι → ℕ × ℕ) (x y : ι)
      (i j Q : ℕ) (q : ι → ℕ) [∀ z, NeZero (q z)] (X : ∀ z, towerBound → convexMeasureDef_696 E.w.D (q z))
      (τ τ' : L ≃ₐ[ℚ] L) (j₁ j₂ : ℕ),
      (Fintype.card ι : ℝ) ≤ E.Z ^ κ → 1 ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n → ((r₁ + r₂ : ℕ) : ℝ) ≤ E.Z ^ 3 →
      E.CoreArithmeticNs114 m r₁ F → E.CoreArithmeticNs114 m r₂ F' → E.IsArtinGaloisNeZeroPred16 (F r₁) (F' r₂) → x ≠ y → t x = (i + 1, j + 1) →
      t y = (i, j) → (∀ z, (t z).1 ≤ r₁ ∧ (t z).2 ≤ r₂) → (∃ e, Q = E.P ^ e) → E.SchemesCurvesNs40 m (r₁ + r₂) Q →
      E.SchemesCurvesNs40 m (r₁ + r₂) (Q * E.Υ ^ 2) → E.SchemesCurvesNs40 m (r₁ + r₂) (Q * E.Υ ^ 4) → q x = Q * E.Υ ^ 2 → (∀ z, z ≠ x → q z = Q) →
      (∀ z, ConvexMeasureNs1540 E.w E.sc m (q z)) → E.IsArtinGaloisPropPred54 X → j₁ < E.CoreArithmeticNs2718 → j₂ < E.CoreArithmeticNs2718 →
      F (i + 1) = Function.update (F i) τ (Function.update (F i τ) j₁ (F i τ j₁ + 1)) →
      F' (j + 1) = Function.update (F' j) τ' (Function.update (F' j τ') j₂ (F' j τ' j₂ + 1)) →
      RingHom.ker (E.p.1.ι.comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ)) =
        RingHom.ker (E.p.1.ι.comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ')) →
    tensorLiouvilleDef_126 (E.S.zmodZmodDef (E.artinGaloisDef_332 (fun z => E.IsSubmoduleIffPred (F' (t z).2)) q (Function.update X x (E.w.zmodDef_188 1 (X x) fun o => (1 : 𝓞 L) * E.w.artinGaloisDef_1058 1 (X y) o)))) (E.S.CoreArithmeticNs2796 (X x)) ≤ sumDef_566 m (E.IsSubmoduleIffPred (F' j)) + (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨k', c₁, hC⟩ := ArtinGaloisNs1242.card_le_lem_1158 (L := L) κ k
  obtain ⟨c₂, h_step_hyp_58062⟩ := artin_galois_le_lem_3648 (L := L) hH k'
  obtain ⟨c₃, hN⟩ := core_arithmetic_eq_lem_8050 (L := L) hH κ 0
  obtain ⟨c₄, hA⟩ := ArtinGaloisNs3140.artin_galois_prop_lem_2050 (L := L)
  refine ⟨max (max c₁ c₂) (max c₃ c₄), ?_⟩
  intro E hE ι _ _ m r₁ r₂ F F' t x y i j Q q _ X τ τ' j₁ j₂ hι hm1 h_mem_hyp_2948 hmn hr hch h_eq_hyp_3726 core_arithmetic_prop_lem_2528 hxy htx h_step_hyp_46168 hle hQ
    hS hS2 val_fld_1558 h_ideal_hyp_46 hqz hadm matrix_eq_zero_lem_168 hj₁ hj₂ hFi h_le_hyp_7938 det_exists_lem_30
  have h_step_hyp_23638 : E.ConvexMeasureSitesNs2 c₁ := hE.mono ((le_max_left _ _).trans (le_max_left _ _))
  have h_step_hyp_29610 : E.ConvexMeasureSitesNs2 c₂ := hE.mono ((le_max_right _ _).trans (le_max_left _ _))
  have h_eq_hyp_5152 : E.ConvexMeasureSitesNs2 c₃ := hE.mono ((le_max_left _ _).trans (le_max_right _ _))
  have h_ne_zero_hyp_986 : E.ConvexMeasureSitesNs2 c₄ := hE.mono ((le_max_right _ _).trans (le_max_right _ _))
  have h_abs_le_hyp_118 := (hN E h_eq_hyp_5152 m r₁ r₂ F F' t x y i j Q q X τ τ' j₁ j₂ hι hm1 h_mem_hyp_2948 hmn hr hch h_eq_hyp_3726 core_arithmetic_prop_lem_2528 hxy htx h_step_hyp_46168 hle hQ
    hS hS2 val_fld_1558 h_ideal_hyp_46 hqz hadm matrix_eq_zero_lem_168 hj₁ hj₂ hFi h_le_hyp_7938 det_exists_lem_30).2.2.2.2.1
  obtain ⟨e, rfl⟩ := hQ
  have : NeZero E.P := ⟨E.p.1.P.prop.ne_zero⟩
  have hyx : y ≠ x := hxy.symm
  have hP : 1 < E.P := by
    have := E.core_arithmetic_le_lem_6742
    show 1 < (E.p.1.P : ℕ)
    omega
  have core_arithmetic_eq_of_has_deriv_lem_2 : r₁ + r₂ ≤ e := by
    by_contra hc
    push_neg at hc
    have h1 : E.P ^ e < E.P ^ (r₁ + r₂) := Nat.pow_lt_pow_right hP hc
    have h2 : E.P ^ (r₁ + r₂) ≤ E.P ^ (r₁ + r₂) * E.Υ ^ 2 :=
      Nat.le_mul_of_pos_right _ (pow_pos (Nat.pos_of_ne_zero (NeZero.ne E.Υ)) 2)
    exact lt_irrefl _ (lt_of_lt_of_le h1 (h2.trans hS.2.1))
  have hchain : ∀ l, l ≤ r₂ → E.Chain2 m l (F' l) := fun l hl =>
    ⟨F', ⟨h_eq_hyp_3726.1, fun i' hi' => h_eq_hyp_3726.2.1 i' (by omega), fun i' hi' => h_eq_hyp_3726.2.2 i' (by omega)⟩, rfl⟩
  have h_mem_hyp_2456 : ∀ l, l ≤ r₂ → E.ArtinGaloisNs1166 m (r₁ + r₂) (E.Z ^ k')⁻¹ (E.IsSubmoduleIffPred (F' l)) := fun l hl =>
    ArtinGaloisNs1166.mono le_rfl (by omega) le_rfl (h_step_hyp_58062 E h_step_hyp_29610 m l (F' l) hm1 h_mem_hyp_2948 hmn
      ((Nat.cast_le.2 (by omega : l ≤ r₁ + r₂)).trans hr) (hchain l hl))
  have h_eq_hyp_5914 : ∀ l, l ≤ r₂ → ∀ n, ConvexMeasureNs1540 E.w E.sc m n → E.ArtinGaloisNs1154 m (E.IsSubmoduleIffPred (F' l)) n := fun l hl n hn =>
    ⟨hm1, hmn, h_mem_hyp_2948, ConvexMeasureNs288.convex_measure_eq_lem_7096 E (hchain l hl), hn⟩
  have hj1 : j + 1 ≤ r₂ := by
    have := (hle x).2
    rw [htx] at this
    exact this
  have hAx : ConvexMeasureNs1540 E.w E.sc m (E.P ^ e * E.Υ ^ 2) := by
    rw [← h_ideal_hyp_46]
    exact hadm x
  have h_step_hyp_49166 : ConvexMeasureNs1540 E.w E.sc m (E.P ^ e) := by
    rw [← hqz y hyx]
    exact hadm y
  have val_fld_5760 : ConvexMeasureNs1540 E.w E.sc m (E.P ^ e * E.Υ ^ 4) := hA E h_ne_zero_hyp_986 m (r₁ + r₂) _ hm1 h_mem_hyp_2948 hmn hr val_fld_1558
  have h_step_hyp_14164 : ∀ z, E.ArtinGaloisNs1154 m (E.IsSubmoduleIffPred (F' (t z).2)) (q z) := fun z => h_eq_hyp_5914 _ (hle z).2 _ (hadm z)
  have key := ArtinGaloisNs1242.artin_galois_ne_lem_48 E hxy (fun z => E.IsSubmoduleIffPred (F' (t z).2)) m q X
    (Function.update X x (E.w.zmodDef_188 1 (X x) fun o => (1 : 𝓞 L) * E.w.artinGaloisDef_1058 1 (X y) o)) h_ideal_hyp_46 hqz matrix_eq_zero_lem_168 h_step_hyp_14164
    (by
      rw [Function.update_self]
      exact ArtinGaloisNs1242.artin_galois_eq_lem_8448 E (X x) (X y))
    (fun z hz => Function.update_of_ne hz _ _)
  rw [key, ArtinGaloisNs1242.artin_galois_eq_lem_9942 E h_ideal_hyp_46 (X x)]
  rw [ArtinGaloisNs1242.artin_galois_eq_lem_9942 E h_ideal_hyp_46 (X x)] at h_abs_le_hyp_118
  have hax : (t x).2 = j + 1 := by rw [htx]
  have hay : (t y).2 = j := by rw [h_step_hyp_46168]
  simp only [hax, hay]
  have hs : ∀ τ₀ k₀ μ, E.IsSubmoduleIffPred (F' j) τ₀ k₀ μ ≤ E.IsSubmoduleIffPred (F' (j + 1)) τ₀ k₀ μ := fun τ₀ k₀ μ =>
    ArtinGaloisNs1242.mono_eventually_lem_4 E (fun τ₁ j₃ => by
      rw [h_le_hyp_7938]
      by_cases h1 : τ₁ = τ'
      · subst h1
        simp only [Function.update_self, Function.update_apply]
        split_ifs with h2 <;> (try subst h2) <;> omega
      · rw [Function.update_of_ne h1]) τ₀ k₀ μ
  have hfin := hC E h_step_hyp_23638 m (r₁ + r₂) e (E.IsSubmoduleIffPred (F' j)) (E.IsSubmoduleIffPred (F' (j + 1))) (fun z => E.IsSubmoduleIffPred (F' (t z.1).2))
    (ArtinGaloisNs1242.artinGaloisDef_1516 h_ideal_hyp_46 (X x)) (ArtinGaloisNs1242.artinGaloisDef_1516 (hqz y hxy.symm) (X y))
    (fun z => ArtinGaloisNs1242.artinGaloisDef_1516 (hqz z.1 z.2.1) (X z.1))
    (le_trans (Nat.cast_le.2 (Fintype.card_le_of_injective _ Subtype.val_injective)) hι) hr core_arithmetic_eq_of_has_deriv_lem_2 hs
    (h_eq_hyp_5914 j (by omega) _ h_step_hyp_49166) (h_eq_hyp_5914 j (by omega) _ hAx) (h_eq_hyp_5914 (j + 1) hj1 _ hAx) (h_eq_hyp_5914 (j + 1) hj1 _ val_fld_5760)
    (fun z => h_eq_hyp_5914 _ (hle z.1).2 _ (by
      rw [← hqz z.1 z.2.1]
      exact hadm z.1))
    (h_mem_hyp_2456 j (by omega)) (h_mem_hyp_2456 (j + 1) hj1) (fun z => h_mem_hyp_2456 _ (hle z.1).2) hS val_fld_1558
    (ArtinGaloisNs1242.convex_measure_eq_lem_2132 E hxy q X h_ideal_hyp_46 hqz matrix_eq_zero_lem_168) h_abs_le_hyp_118
  convert hfin using 5

end ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs2056

end
