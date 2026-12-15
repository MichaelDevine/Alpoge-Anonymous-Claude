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
public import Proofs.ArtinGalois.ArtinGaloisNs1242ArtinGalois1516
public import Proofs.ArtinGalois.ArtinGaloisNs1766ArtinGaloisEq
public import Proofs.ArtinGalois.ArtinGaloisNs2262ConvexMeasureLe

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs616
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
theorem ideal_exists_lem (hH : Quantitative.IsExpGaloisExistsPred L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c →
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
      ¬ RingHom.ker (E.p.1.ι.comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ)) =
        RingHom.ker (E.p.1.ι.comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ')) →
    tensorLiouvilleDef_126 (E.S.zmodZmodDef (E.artinGaloisDef_332 (fun z => E.IsSubmoduleIffPred (F (t z).1)) q X)) (E.S.zmodZmodDef (E.artinGaloisDef_332 (fun z => E.IsSubmoduleIffPred (F' (t z).2)) q (Function.update X x (E.w.zmodDef_188 1 (X x) fun o => (1 : 𝓞 L) * E.w.artinGaloisDef_1058 1 (X y) o)))) ≤
      tensorLiouvilleDef_126 (E.S.zmodZmodDef (E.artinGaloisDef_332 (fun z => E.IsSubmoduleIffPred (F (t z).1)) q X)) (E.S.zmodZmodDef (E.artinGaloisDef_332 (IsArtinGaloisExistsPred22 (fun z => E.IsSubmoduleIffPred (F' (t z).2)) x y) q X)) + (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨k', c₁, hC⟩ := ArtinGaloisNs2262.matrix_linear_prop_of_matrix_lem (L := L) κ k
  obtain ⟨c₂, h_step_hyp_58062⟩ := artin_galois_le_lem_3648 (L := L) hH k'
  obtain ⟨c₄, hA⟩ := ArtinGaloisNs3140.artin_galois_prop_lem_2050 (L := L)
  refine ⟨max (max c₁ c₂) c₄, ?_⟩
  intro E hE ι _ _ m r₁ r₂ F F' t x y i j Q q _ X τ τ' j₁ j₂ hι hm1 h_mem_hyp_2948 hmn hr hch h_eq_hyp_3726 _ hxy htx h_step_hyp_46168 hle hQ
    hS hS2 val_fld_1558 h_ideal_hyp_46 hqz hadm matrix_eq_zero_lem_168 _ _ _ h_le_hyp_7938 _
  have h_step_hyp_23638 : E.ConvexMeasureSitesNs2 c₁ := hE.mono ((le_max_left _ _).trans (le_max_left _ _))
  have h_step_hyp_29610 : E.ConvexMeasureSitesNs2 c₂ := hE.mono ((le_max_right _ _).trans (le_max_left _ _))
  have h_ne_zero_hyp_986 : E.ConvexMeasureSitesNs2 c₄ := hE.mono (le_max_right _ _)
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
  have h_le_hyp_3836 : ∀ l, l ≤ r₁ → E.Chain2 m l (F l) := fun l hl =>
    ⟨F, ⟨hch.1, fun i' hi' => hch.2.1 i' (by omega), fun i' hi' => hch.2.2 i' (by omega)⟩, rfl⟩
  have h_le_hyp_13688 : ∀ l, l ≤ r₂ → E.Chain2 m l (F' l) := fun l hl =>
    ⟨F', ⟨h_eq_hyp_3726.1, fun i' hi' => h_eq_hyp_3726.2.1 i' (by omega), fun i' hi' => h_eq_hyp_3726.2.2 i' (by omega)⟩, rfl⟩
  have h_le_hyp_13806 : ∀ l, l ≤ r₁ → E.ArtinGaloisNs1166 m (r₁ + r₂) (E.Z ^ k')⁻¹ (E.IsSubmoduleIffPred (F l)) := fun l hl =>
    ArtinGaloisNs1166.mono le_rfl (by omega) le_rfl (h_step_hyp_58062 E h_step_hyp_29610 m l (F l) hm1 h_mem_hyp_2948 hmn
      ((Nat.cast_le.2 (by omega : l ≤ r₁ + r₂)).trans hr) (h_le_hyp_3836 l hl))
  have h_le_hyp_11300 : ∀ l, l ≤ r₂ → E.ArtinGaloisNs1166 m (r₁ + r₂) (E.Z ^ k')⁻¹ (E.IsSubmoduleIffPred (F' l)) := fun l hl =>
    ArtinGaloisNs1166.mono le_rfl (by omega) le_rfl (h_step_hyp_58062 E h_step_hyp_29610 m l (F' l) hm1 h_mem_hyp_2948 hmn
      ((Nat.cast_le.2 (by omega : l ≤ r₁ + r₂)).trans hr) (h_le_hyp_13688 l hl))
  have h_le_hyp_2130 : ∀ l, l ≤ r₁ → ∀ n, ConvexMeasureNs1540 E.w E.sc m n → E.ArtinGaloisNs1154 m (E.IsSubmoduleIffPred (F l)) n := fun l hl n hn =>
    ⟨hm1, hmn, h_mem_hyp_2948, ConvexMeasureNs288.convex_measure_eq_lem_7096 E (h_le_hyp_3836 l hl), hn⟩
  have h_le_hyp_422 : ∀ l, l ≤ r₂ → ∀ n, ConvexMeasureNs1540 E.w E.sc m n → E.ArtinGaloisNs1154 m (E.IsSubmoduleIffPred (F' l)) n := fun l hl n hn =>
    ⟨hm1, hmn, h_mem_hyp_2948, ConvexMeasureNs288.convex_measure_eq_lem_7096 E (h_le_hyp_13688 l hl), hn⟩
  have hAx : ConvexMeasureNs1540 E.w E.sc m (E.P ^ e * E.Υ ^ 2) := by
    rw [← h_ideal_hyp_46]
    exact hadm x
  have h_step_hyp_49166 : ConvexMeasureNs1540 E.w E.sc m (E.P ^ e) := by
    rw [← hqz y hyx]
    exact hadm y
  have h_step_hyp_17798 : ∀ z : ArtinGaloisStruct138 x y, ConvexMeasureNs1540 E.w E.sc m (E.P ^ e) := fun z => by
    rw [← hqz z.1 z.2.1]
    exact hadm z.1
  have val_fld_5760 : ConvexMeasureNs1540 E.w E.sc m (E.P ^ e * E.Υ ^ 4) := hA E h_ne_zero_hyp_986 m (r₁ + r₂) _ hm1 h_mem_hyp_2948 hmn hr val_fld_1558
  have h_step_hyp_21388 : ∀ z, E.ArtinGaloisNs1154 m (E.IsSubmoduleIffPred (F (t z).1)) (q z) := fun z => h_le_hyp_2130 _ (hle z).1 _ (hadm z)
  have h_step_hyp_9982 : ∀ z, E.ArtinGaloisNs1154 m (E.IsSubmoduleIffPred (F' (t z).2)) (q z) := fun z => h_le_hyp_422 _ (hle z).2 _ (hadm z)
  have h_step_hyp_33032 : ∀ z, E.ArtinGaloisNs1154 m (IsArtinGaloisExistsPred22 (fun z => E.IsSubmoduleIffPred (F' (t z).2)) x y z) (q z) := by
    intro z
    simp only [IsArtinGaloisExistsPred22]
    split_ifs
    · exact h_le_hyp_422 _ (hle y).2 _ (hadm z)
    · exact h_le_hyp_422 _ (hle x).2 _ (hadm z)
    · exact h_le_hyp_422 _ (hle z).2 _ (hadm z)
  have artin_galois_eq_lem_6348 := ArtinGaloisNs1766.artin_galois_eq_lem_2178 E hxy (fun z => E.IsSubmoduleIffPred (F (t z).1)) m q X h_ideal_hyp_46 hqz matrix_eq_zero_lem_168 h_step_hyp_21388
  have core_arithmetic_eq_of_matrix_lem_356 := ArtinGaloisNs1242.artin_galois_ne_lem_48 E hxy (fun z => E.IsSubmoduleIffPred (F' (t z).2)) m q X
    (Function.update X x (E.w.zmodDef_188 1 (X x) fun o => (1 : 𝓞 L) * E.w.artinGaloisDef_1058 1 (X y) o)) h_ideal_hyp_46 hqz matrix_eq_zero_lem_168 h_step_hyp_9982
    (by
      rw [Function.update_self]
      exact ArtinGaloisNs1242.artin_galois_eq_lem_8448 E (X x) (X y))
    (fun z hz => Function.update_of_ne hz _ _)
  have h_le_hyp_918 := ArtinGaloisNs1766.artin_galois_eq_lem_2178 E hxy (IsArtinGaloisExistsPred22 (fun z => E.IsSubmoduleIffPred (F' (t z).2)) x y) m q X h_ideal_hyp_46 hqz matrix_eq_zero_lem_168
    h_step_hyp_33032
  have hsx : IsArtinGaloisExistsPred22 (fun z => E.IsSubmoduleIffPred (F' (t z).2)) x y x = E.IsSubmoduleIffPred (F' (t y).2) := by simp [IsArtinGaloisExistsPred22]
  have hsy : IsArtinGaloisExistsPred22 (fun z => E.IsSubmoduleIffPred (F' (t z).2)) x y y = E.IsSubmoduleIffPred (F' (t x).2) := by simp [IsArtinGaloisExistsPred22, hyx]
  have log_height_finrank_log_le_lem_8 : (fun z : ArtinGaloisStruct138 x y => IsArtinGaloisExistsPred22 (fun z => E.IsSubmoduleIffPred (F' (t z).2)) x y z.1) =
      fun z => E.IsSubmoduleIffPred (F' (t z.1).2) := by
    funext z
    simp [IsArtinGaloisExistsPred22, z.2.1, z.2.2]
  rw [hsx, hsy, log_height_finrank_log_le_lem_8] at h_le_hyp_918
  rw [artin_galois_eq_lem_6348, core_arithmetic_eq_of_matrix_lem_356, h_le_hyp_918]
  beta_reduce
  have hax : (t x).2 = j + 1 := by rw [htx]
  have hay : (t y).2 = j := by rw [h_step_hyp_46168]
  have hs : ∀ τ₀ k₀ μ, E.IsSubmoduleIffPred (F' (t y).2) τ₀ k₀ μ ≤ E.IsSubmoduleIffPred (F' (t x).2) τ₀ k₀ μ := by
    rw [hax, hay]
    exact fun τ₀ k₀ μ => ArtinGaloisNs1242.mono_eventually_lem_4 E (fun τ₁ j₃ => by
      rw [h_le_hyp_7938]
      by_cases h1 : τ₁ = τ'
      · subst h1
        simp only [Function.update_self, Function.update_apply]
        split_ifs with h2 <;> (try subst h2) <;> omega
      · rw [Function.update_of_ne h1]) τ₀ k₀ μ
  have hfin := hC E h_step_hyp_23638 m (r₁ + r₂) e (E.IsSubmoduleIffPred (F (t x).1)) (E.IsSubmoduleIffPred (F (t y).1)) (E.IsSubmoduleIffPred (F' (t x).2))
    (E.IsSubmoduleIffPred (F' (t y).2)) (fun z => E.IsSubmoduleIffPred (F (t z.1).1)) (fun z => E.IsSubmoduleIffPred (F' (t z.1).2)) (ArtinGaloisNs1242.artinGaloisDef_1516 h_ideal_hyp_46 (X x))
    (ArtinGaloisNs1242.artinGaloisDef_1516 (hqz y hxy.symm) (X y)) (fun z => ArtinGaloisNs1242.artinGaloisDef_1516 (hqz z.1 z.2.1) (X z.1))
    (le_trans (Nat.cast_le.2 (Fintype.card_le_of_injective _ Subtype.val_injective)) hι) hr core_arithmetic_eq_of_has_deriv_lem_2 hs
    (h_le_hyp_2130 _ (hle x).1 _ hAx) (h_le_hyp_2130 _ (hle y).1 _ h_step_hyp_49166) (h_le_hyp_2130 _ (hle y).1 _ val_fld_5760)
    (h_le_hyp_422 _ (hle y).2 _ h_step_hyp_49166) (h_le_hyp_422 _ (hle y).2 _ hAx) (h_le_hyp_422 _ (hle x).2 _ h_step_hyp_49166)
    (h_le_hyp_422 _ (hle x).2 _ hAx) (h_le_hyp_422 _ (hle x).2 _ val_fld_5760)
    (fun z => h_le_hyp_2130 _ (hle z.1).1 _ (h_step_hyp_17798 z)) (fun z => h_le_hyp_422 _ (hle z.1).2 _ (h_step_hyp_17798 z))
    (h_le_hyp_13806 _ (hle x).1) (h_le_hyp_13806 _ (hle y).1) (h_le_hyp_11300 _ (hle y).2) (h_le_hyp_11300 _ (hle x).2)
    (fun z => h_le_hyp_13806 _ (hle z.1).1) (fun z => h_le_hyp_11300 _ (hle z.1).2) hS hS2 val_fld_1558
    (ArtinGaloisNs1242.convex_measure_eq_lem_2132 E hxy q X h_ideal_hyp_46 hqz matrix_eq_zero_lem_168)
  exact hfin

end ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs616

end
