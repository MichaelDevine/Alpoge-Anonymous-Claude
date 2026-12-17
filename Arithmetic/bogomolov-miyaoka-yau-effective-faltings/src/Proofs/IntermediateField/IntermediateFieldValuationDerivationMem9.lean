import Proofs.IntermediateField.IntermediateFieldValuationNnreal
import Proofs.IntermediateField.IntermediateFieldValuationMatrix21

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxNs36

open Module AuxNs6291 IntermediateField
open scoped NNReal Classical Matrix

namespace aux_sym_8382

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F]

theorem aux_lem_19815 {t : Ω}
    (hA : ∀ p q : aux_sym_3292 L t → Prop, AuxNs1717 p → AuxNs1717 q → AuxNs1717 fun b => p b ∧ q b)
    {J : Type} (s : Finset J) (p : J → aux_sym_3292 L t → Prop) (hp : ∀ j ∈ s, AuxNs1717 (p j)) :
    AuxNs1717 fun b => ∀ j ∈ s, p j b := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_ne_zero, fun b _ j hj => by simp at hj⟩
  | @insert j s hj ih =>
    obtain ⟨a, ha, h⟩ := hA _ _ (hp j (Finset.mem_insert_self j s))
      (ih fun j' hj' => hp j' (Finset.mem_insert_of_mem hj'))
    refine ⟨a, ha, fun b hb j' hj' => ?_⟩
    rcases Finset.mem_insert.1 hj' with rfl | hj'
    · exact (h b hb).1
    · exact (h b hb).2 j' hj'

theorem aux_lem_364 (X : Frame Ω F) (c : Ω) : X.x ≠ algebraMap Ω F c := by
  intro hc
  have h := X.hD
  rw [hc, Derivation.map_algebraMap] at h
  exact zero_ne_one h

theorem alg_hom_of_valuation_nnreal_lem_4 (b : Valuation Ω ℝ≥0) (w : Valuation F ℝ≥0) (c : Ω) :
    ¬AuxNs4021 b w (algebraMap Ω F c) := by
  intro h
  have h' := (h c).2
  rw [sub_self, map_zero] at h'
  exact (zero_lt_one.trans_le (le_max_left 1 (b c))).ne' h'.symm

theorem aux_lem_150 (X : Frame Ω F) : LinearIndependent Ω ![(1 : F), X.x] := by
  rw [LinearIndependent.pair_iff]
  intro s u aux_sym_10045
  by_cases hu : u = 0
  · subst hu
    simp only [Algebra.smul_def, map_zero, zero_mul, add_zero, mul_one] at aux_sym_10045
    exact ⟨(map_eq_zero_iff _ (algebraMap Ω F).injective).1 aux_sym_10045, rfl⟩
  · exfalso
    apply aux_lem_364 X (-(s / u))
    have hu' : algebraMap Ω F u ≠ 0 := (map_ne_zero _).2 hu
    simp only [Algebra.smul_def, mul_one] at aux_sym_10045
    rw [map_neg, map_div₀]
    field_simp
    linear_combination aux_sym_10045

theorem aux_eq_lem_16420 (f : Fin 2 → ℝ≥0) : Finset.univ.sup f = f 0 ⊔ f 1 := by
  rw [Fin.univ_succ]
  simp

theorem of_valuation_nnreal_lem_10 (b : Valuation Ω ℝ≥0) (w : Valuation F ℝ≥0) (x : F)
    (h : AuxNs3290 b w ![(1 : F), x]) : AuxNs4021 b w x := by
  intro c
  have h1 := h ![c, 0]
  have h2 := h ![-c, 1]
  rw [aux_eq_lem_16420] at h1 h2
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Algebra.smul_def,
    mul_one, map_zero, zero_mul, add_zero, map_neg, map_one, one_mul, Valuation.map_neg] at h1 h2
  refine ⟨by simpa using h1, ?_⟩
  rw [sub_eq_neg_add, h2, sup_comm]

end aux_sym_8382

theorem aux_sym_8382 : auxDef_7726 := by
  intro k h_step_16159 h_step_51027 L Ω F _ _ _ _ _ _ t h X Φ
  classical
  have hA := (k.aux_sym_5298 h).both
  set B : Finset Ω := insert 0 (insert 1 (X.K.support.image fun y => y.val X.x)) with h_step_18648
  have h_step_49132 : ((0 : Ω), (1 : Ω)) ∈ B.offDiag := by
    simp [B, Finset.mem_offDiag]
  have h_step_3820 : B.offDiag.Nonempty := ⟨_, h_step_49132⟩
  have h_step_5122 : ∀ y : aux_sym_9762 Ω F, y.aux_decl_218 0 X.x → X.K y ≠ 0 → y.val X.x ∈ B := fun y _ hy => by
    simp only [B, Finset.mem_insert, Finset.mem_image, Finsupp.mem_support_iff]
    exact Or.inr (Or.inr ⟨y, hy, rfl⟩)
  have aux_sym_10493 := k.fld_1635 L Ω F t h X.x B
  have hon : AuxNs1717 fun b : aux_sym_3292 L t => ∀ u ∈ Φ, ∀ w, AuxNs4021 b.1 w u → AuxNs4021 b.1 w X.x := by
    refine aux_sym_8382.aux_lem_19815 hA Φ (fun u b => ∀ w, AuxNs4021 b.1 w u → AuxNs4021 b.1 w X.x)
      fun u _ => ?_
    by_cases hu : ∃ c, u = algebraMap Ω F c
    · obtain ⟨c, rfl⟩ := hu
      exact ⟨1, one_ne_zero, fun b _ w hw => absurd hw (aux_sym_8382.alg_hom_of_valuation_nnreal_lem_4 _ _ c)⟩
    · obtain ⟨a, ha, hh⟩ := h_step_16159 L Ω F t h u 2 ![1, X.x] (fun c hc => hu ⟨c, hc⟩) (aux_sym_8382.aux_lem_150 X)
      exact ⟨a, ha, fun b hb w hw => aux_sym_8382.of_valuation_nnreal_lem_10 _ _ _ (hh b hb w hw)⟩
  obtain ⟨a, ha, hh⟩ := hA _ _ aux_sym_10493 hon
  refine ⟨a, ha, fun b hb => ?_⟩
  obtain ⟨hfl, hgu⟩ := hh b hb
  obtain ⟨S, M, hM, aux_sym_6589, aux_sym_10268⟩ := k.tree L Ω F b.1 (k.aux_lem_516 h b) X B h_step_3820 h_step_5122
  have h_step_20501 : ∀ w, AuxNs4021 b.1 w X.x ↔ ∃ i, M.v i = w := fun w => by
    rw [aux_sym_6589 w]
    constructor
    · intro hw
      exact ⟨_, h_step_49132, (hfl _ h_step_49132 w).2 hw⟩
    · rintro ⟨π, hπ, hw⟩
      exact (hfl π hπ w).1 hw
  have hno : ∀ β : S.aux_sym_10325, S.aux_sym_2786 β = β := by
    intro β
    by_contra aux_sym_8036
    have hβ : β ∈ S.aux_decl_114 := by simp [AuxNs5357.aux_decl_114, aux_sym_8036]
    obtain ⟨c, hc⟩ := aux_sym_10268 β hβ
    have g1 := ((h_step_20501 _).2 ⟨β.1, rfl⟩ c).2
    have g2 := ((h_step_20501 _).2 ⟨(S.aux_sym_2786 β).1, rfl⟩ c).2
    exact hc (g1.trans g2.symm)
  have hconn : S.AuxNs4271 := k.connect L Ω F b.1 (k.aux_lem_516 h b) X S M hM
  have hsub : Subsingleton S.ι := ⟨fun i j => by
    have hi := hconn {i} ⟨i, rfl⟩ fun β hβ => by rw [hno β]; exact hβ
    have hj : j ∈ ({i} : Set S.ι) := by rw [hi]; trivial
    exact (Set.mem_singleton_iff.1 hj).symm⟩
  refine ⟨S, M, hM, fun u hu β => ?_, hsub, h_step_20501⟩
  exact h_step_51027 L Ω F t h X b S M hM.pre u (fun w hw => (h_step_20501 w).1 (hgu u hu w hw)) β

end aux_sym_5167.AuxNs6225.AuxNs36
