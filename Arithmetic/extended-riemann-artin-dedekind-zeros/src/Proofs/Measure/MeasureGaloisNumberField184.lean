module

public import Proofs.Measure.MeasureGaloisNumberFieldInjective2
public import Proofs.Measure.MeasureGaloisNumberFieldEqZero25

@[expose] public section

noncomputable section
open MeasureTheory Polynomial
open scoped BigOperators NumberField NNReal ENNReal

namespace aux_sym_10207.AuxNs214.aux_sym_7961

open aux_sym_4249 aux_sym_9833 aux_sym_9833.Field aux_sym_10020
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : AuxStruct6 L)

namespace MeasureGaloisNs29

theorem of_nnreal_lem_326 {y : h.W.M.F} (hy : h.AuxNs1526 y) (A : ℝ≥0) : h.AuxNs1526 (y.aux_decl_133 A) := by
  refine ⟨((hy.1.insert ⊥).insert ⊤).subset ?_, fun a => ?_⟩
  · rintro _ ⟨a, rfl⟩
    rw [aux_sym_6440.aux_sym_7525]
    split_ifs
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ ⟨a, rfl⟩)
    · exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
  · rw [aux_sym_6440.aux_sym_7525]
    split_ifs
    · exact AuxStruct26.AuxNs457.top _
    · exact hy.2 a
    · exact AuxStruct26.AuxNs457.bot _

theorem aux_lem_18671 : h.AuxNs1526 (0 : h.W.M.F) := by
  refine ⟨((Set.finite_singleton ⊥).insert ⊤).subset ?_, fun a => ?_⟩
  · rintro _ ⟨a, rfl⟩
    rw [aux_sym_6440.aux_sym_8603]
    split_ifs
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ rfl
  · rw [aux_sym_6440.aux_sym_8603]
    split_ifs
    · exact AuxStruct26.AuxNs457.top _
    · exact AuxStruct26.AuxNs457.bot _

theorem aux_lem_5019 {k : ℕ} (z : Fin k → h.W.M.F) (hf : ∀ v, h.AuxNs1526 (z v)) (b : ℕ) : h.W.AuxNs457 (aux_decl_228 h z b) :=
  GaloisNumberFieldNs33.aux_lem_5748 h.toExt _ fun p => (hf p.1).2 _

theorem aux_sym_505 : 0 ≤ h.W.M.aux_sym_127 := by
  have h1 : aux_sym_3844.aux_sym_6360 (⊥ : h.W.M.Sub Unit) ≤ aux_sym_3844.aux_sym_6360 (⊤ : h.W.M.Sub Unit) := aux_sym_3844.aux_sym_4351.monotone bot_le
  rw [aux_sym_3844.aux_eq_zero_lem_1398] at h1
  exact h1

theorem card_le_lem_208 {ι : Type} [Fintype ι] (S T : h.W.M.Sub ι) :
    aux_sym_3844.aux_sym_6360 S - aux_sym_3844.aux_sym_6360 (S ⊓ T) ≤ Fintype.card ι * h.W.M.aux_sym_127 := by
  have h0 : aux_sym_3844.aux_sym_6360 (⊥ : h.W.M.Sub ι) ≤ aux_sym_3844.aux_sym_6360 (S ⊓ T) := aux_sym_3844.aux_sym_4351.monotone bot_le
  have h1 : aux_sym_3844.aux_sym_6360 S ≤ aux_sym_3844.aux_sym_6360 (⊤ : h.W.M.Sub ι) := aux_sym_3844.aux_sym_4351.monotone le_top
  rw [aux_sym_3844.aux_eq_zero_lem_1398] at h0
  rw [aux_sym_3844.aux_eq_lem_930] at h1
  linarith

end MeasureGaloisNs29

open MeasureGaloisNs29 in
theorem aux_le_lem_8187 (k H : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (E : h.AuxNs4061 k), E.H ≤ H → E.aux_sym_10349 (0, 1) →
    ∀ z : Fin k → h.W.M.F, (∀ v, h.AuxNs1526 (z v)) → -C ≤ aux_decl_102 h E (nnrealDef_59 h z 1) 1 := by
  obtain ⟨C₁, hC₁, aux_sym_5024⟩ := log_le_lem_228 h k H
  set K : ℝ := (Fintype.card (Fin k × Fin (2 * 1)) : ℝ) * h.W.M.aux_sym_127 with hK
  have hK0 : 0 ≤ K := mul_nonneg (Nat.cast_nonneg _) (aux_sym_505 h)
  have aux_sym_7560 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  refine ⟨C₁ * (2 * K) + C₁ * Real.log 2, add_nonneg (mul_nonneg hC₁ (by linarith)) (mul_nonneg hC₁ aux_sym_7560), ?_⟩
  intro E hE h₀ z hz
  have aux_sym_1439 : ∀ v, h.AuxNs1526 (nnrealDef_59 h z 1 v) := fun v => of_nnreal_lem_326 h (hz v) _
  have h3 := aux_sym_5024 E hE h₀ 1 le_rfl (nnrealDef_59 h z 1) (fun _ => (0 : h.W.M.F)) (aux_lem_5019 h _ aux_sym_1439 1)
    (aux_lem_5019 h _ (fun _ => aux_lem_18671 h) 1)
  rw [MeasureGaloisNs77.aux_eq_zero_lem_632 h E h₀] at h3
  have hA := card_le_lem_208 h (aux_decl_228 h (nnrealDef_59 h z 1) 1) (aux_decl_228 h (fun _ => (0 : h.W.M.F)) 1)
  have hB := card_le_lem_208 h (aux_decl_228 h (fun _ => (0 : h.W.M.F)) 1) (aux_decl_228 h (nnrealDef_59 h z 1) 1)
  rw [inf_comm] at hB
  simp only [Nat.cast_one, mul_one] at h3
  have hsum : C₁ * ((aux_sym_3844.aux_sym_6360 (aux_decl_228 h (nnrealDef_59 h z 1) 1) - aux_sym_3844.aux_sym_6360 (aux_decl_228 h (nnrealDef_59 h z 1) 1 ⊓ aux_decl_228 h (fun _ => (0 : h.W.M.F)) 1)) +
      (aux_sym_3844.aux_sym_6360 (aux_decl_228 h (fun _ => (0 : h.W.M.F)) 1) -
        aux_sym_3844.aux_sym_6360 (aux_decl_228 h (nnrealDef_59 h z 1) 1 ⊓ aux_decl_228 h (fun _ => (0 : h.W.M.F)) 1))) ≤ C₁ * (2 * K) :=
    mul_le_mul_of_nonneg_left (by rw [hK]; linarith) hC₁
  linarith

end aux_sym_10207.AuxNs214.aux_sym_7961
