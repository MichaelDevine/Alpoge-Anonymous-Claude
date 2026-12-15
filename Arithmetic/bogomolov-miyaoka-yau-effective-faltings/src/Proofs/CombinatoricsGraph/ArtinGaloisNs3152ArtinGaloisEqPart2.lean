import Proofs.CoreArithmetic.ArtinGaloisNs3152CountSumMem402
import Proofs.MatrixLinear.CoreArithmeticNs3662ArtinGaloisEq

namespace Arithmetic2.CoreArithmeticNs3662.ArtinGaloisNs3152

open Module
open scoped NNReal Classical

private theorem artin_galois_eq_zero_lem_6 {k F : Type} [Field k] [Field F] [Algebra k F] [MatrixLinearNs232 k F] (cl : LinearRecurrenceNs64)
    (P : Place k F) : P.val 0 = 0 := (P.matrix_linear_iff_lem_4 cl (Or.inl rfl)).2 (Or.inl rfl)

private theorem combinatorics_graph_ne_zero_lem_260 {k F : Type} [Field k] [Field F] [Algebra k F] [MatrixLinearNs232 k F]
    {P : Place k F} {a : F} (h : P.nat_deg_exists_lem a ≠ 0) : a ≠ 0 := by
  rintro rfl
  exact h P.artin_galois_eq_zero_lem_4

theorem combinatorics_graph_eq_lem_2788 : IsAbelianHeightsEqPred346 := by
  intro cl hK hC hS h_step_hyp_7896 _ hL L Ω F _ _ _ _ _ _ b S V hb hV X B f β hT hβ
  have K := hK L Ω F b S V hb hV
  have CoreArithmeticNs812 := hC L Ω F b S V hb hV f hT.full
  obtain ⟨a, polynomial_rings_eq_lem_5442, huniq⟩ := h_step_hyp_7896 L Ω F b S V hb hV X B f β hT hβ
  obtain ⟨abs_eq_lem_1206, hsum⟩ := hL L Ω F b S V hb hV X B f β a hT hβ polynomial_rings_eq_lem_5442 huniq
  have ht : X.x - algebraMap Ω F a ≠ 0 := fun h => by
    have := X.hD
    rw [sub_eq_zero.1 h] at this
    simp at this
  obtain ⟨T, mem⟩ : ∃ T : Finset S.CoreArithmeticNs3758, ∀ γ, γ ∈ T ↔ V.CoreArithmeticNs3992 Ω f β γ := ⟨_, fun γ => (CoreArithmeticNs812.fin β).mem_toFinset⟩
  have hnb : V.absDef Ω f β = T.card := by
    rw [CoreArithmeticNs3360.absDef, ← Set.ncard_coe_finset]
    congr 1
    exact Set.ext fun γ => (mem γ).symm
  have slope : ∀ g, g ≠ 0 → ∑ᶠ (x) (_ : V.ConvexMeasureGenNs b f β x), x.nat_deg_exists_lem g = ∑ γ ∈ T, V.idealIdealDef Ω γ g := fun g hg => by
    rw [hS L Ω F b S V hb hV f β g hT.full hβ hg, sum_mem_lem_402 _ _ T fun y h _ => (mem y).2 h,
      Finset.filter_true_of_mem fun y hy => (mem y).1 hy]
  have h_mem_hyp_3552 : β ∈ T := (mem β).2 (core_arithmetic_eq_lem_23088 V hβ)
  have hpos : 0 < T.card := Finset.card_pos.2 ⟨β, h_mem_hyp_3552⟩
  have none : {y | V.ConvexMeasureGenNs b f β y ∧ y.nat_deg_exists_lem (X.x - algebraMap Ω F a) ≠ 0}.ncard = 0 →
      (∀ y, V.ConvexMeasureGenNs b f β y → y.nat_deg_exists_lem (X.x - algebraMap Ω F a) = 0) ∧ ∑ γ ∈ T, V.idealIdealDef Ω γ (X.x - algebraMap Ω F a) = 0 := by
    intro h
    rw [Set.ncard_eq_zero (abs_sum_ne_zero_lem_6 cl _ ht), Set.eq_empty_iff_forall_notMem] at h
    have h' : ∀ y, V.ConvexMeasureGenNs b f β y → y.nat_deg_exists_lem (X.x - algebraMap Ω F a) = 0 := fun y hy => by
      by_contra h0
      exact h y ⟨hy, h0⟩
    refine ⟨h', ?_⟩
    rw [← slope _ ht, sum_mem_lem_402 _ _ ∅ fun y h h0 => absurd (h' y h) h0]
    simp
  have single : T.card = 1 → T = {β} := fun h => by
    obtain ⟨γ, rfl⟩ := Finset.card_eq_one.1 h
    rw [Finset.mem_singleton.1 h_mem_hyp_3552]
  rw [hsum, hnb]
  constructor
  · by_contra h
    have := (none (by omega)).2
    rw [single (by omega), Finset.sum_singleton] at this
    exact polynomial_rings_eq_lem_5442 β (core_arithmetic_eq_lem_23088 V hβ) this
  intro h
  by_cases h1 : T.card = 1
  · exact Or.inl fun γ hγ => by simpa [single h1] using (mem γ).2 hγ
  obtain ⟨h_step_hyp_30152, witt_subspace_eq_zero_lem_174⟩ := none (by omega)
  obtain ⟨β', coeff_ne_zero_of_val_lem, rfl⟩ : ∃ β', β' ≠ β ∧ T = {β, β'} := by
    obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.1 (by omega : T.card = 2)
    rcases Finset.mem_insert.1 h_mem_hyp_3552 with rfl | h
    · exact ⟨y, hxy.symm, rfl⟩
    · obtain rfl := Finset.mem_singleton.1 h
      exact ⟨x, hxy, Finset.pair_comm _ _⟩
  have g1 := core_arithmetic_eq_lem_23088 (Ω := Ω) V hβ
  have g2 := (mem β').1 (by simp)
  rw [Finset.sum_pair coeff_ne_zero_of_val_lem.symm] at witt_subspace_eq_zero_lem_174
  refine Or.inr ⟨β', coeff_ne_zero_of_val_lem, fun γ => by rw [← mem]; simp, ?_, a, h_step_hyp_30152, fun heq => ?_⟩
  · rw [abs_eq_lem_1206 β g1, abs_eq_lem_1206 β' g2]
    omega
  obtain ⟨c, hc⟩ := K.scale β.1 _ ht
  have hc' : V.v β'.1 (c • (X.x - algebraMap Ω F a)) = 1 := by rw [K.smul, ← heq, ← K.smul, hc]
  have hc0 : c ≠ 0 := by
    rintro rfl
    simp at hc
  have key : ∀ γ : S.CoreArithmeticNs3758, V.v γ.1 (c • (X.x - algebraMap Ω F a)) = 1 → V.idealIdealDef Ω γ (X.x - algebraMap Ω F a) ≠ 0 →
      c • (X.x - algebraMap Ω F a) - 1 ≠ 0 ∧
        V.idealIdealDef Ω γ (c • (X.x - algebraMap Ω F a) - 1) = min (V.idealIdealDef Ω γ (X.x - algebraMap Ω F a)) 0 := by
    intro γ h hs
    rw [K.matrix_linear_eq_of_ideal_lem_72 γ _ c h] at hs ⊢
    have e := K.sub γ.1 _ 1 h.le (by simp)
    rw [K.one] at e
    have h0 : V.red γ.1 (c • (X.x - algebraMap Ω F a) - 1) ≠ 0 := fun h0 => by
      rw [sub_eq_zero.1 (e.symm.trans h0)] at hs
      exact hs (γ.2.artin_galois_eq_zero_lem_10 cl.val_eq_lem_308)
    have h1 := (hV.core_arithmetic_iff_lem_1046 (hV.core_arithmetic_le_lem_5036 h.le (by simp))).2 h0
    refine ⟨fun h => by simp [h] at h1, ?_⟩
    rw [K.matrix_linear_eq_of_ideal_lem_72 γ _ 1 (by rwa [one_smul]), one_smul, e, sub_eq_add_neg,
      γ.2.core_arithmetic_eq_lem_3168 cl (combinatorics_graph_ne_zero_lem_260 hs) (by simp) (by rwa [γ.2.matrix_linear_eq_zero_lem_22 cl.val_eq_lem_308]),
      γ.2.matrix_linear_eq_zero_lem_22 cl.val_eq_lem_308]
  obtain ⟨linear_recurrence_eq_lem_476, linear_recurrence_eq_lem_486⟩ := key β hc (polynomial_rings_eq_lem_5442 β g1)
  have linear_recurrence_eq_lem_500 := (key β' hc' (polynomial_rings_eq_lem_5442 β' g2)).2
  have linear_recurrence_eq_lem_320 := core_arithmetic_le_lem_6458 cl (V.ConvexMeasureGenNs b f β) linear_recurrence_eq_lem_476 fun y hy => y.matrix_linear_eq_lem_4472 cl.val_eq_lem_308 cl.artinGaloisDef_482
    (Or.inr (by rw [Algebra.smul_def, y.matrix_linear_eq_lem_1704 cl.val_eq_lem_308 cl.val_fld_270 hc0, h_step_hyp_30152 y hy]))
    (Or.inr (y.artin_galois_eq_zero_lem_10 cl.val_eq_lem_308).ge)
  rw [slope _ linear_recurrence_eq_lem_476, Finset.sum_pair coeff_ne_zero_of_val_lem.symm, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500] at linear_recurrence_eq_lem_320
  have := polynomial_rings_eq_lem_5442 β g1
  omega

end Arithmetic2.CoreArithmeticNs3662.ArtinGaloisNs3152
