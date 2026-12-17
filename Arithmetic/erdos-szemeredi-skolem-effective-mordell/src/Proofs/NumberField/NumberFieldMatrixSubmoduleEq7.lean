module
public import Proofs.NumberField.NumberFieldFinsetCard2
public import Proofs.NumberField.NumberFieldMatrixDetLe12
public import Proofs.NumberField.NumberFieldPlaceValuation9

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_3096
open aux_sym_5167.V.aux_sym_7037 NumberField aux_sym_4157

variable {F : Type} [Field F] [NumberField F] {K : Type} [Field K] [Algebra F K] {J : ℝ} {α : Type} [Fintype α]
  {e : α → K} {m : ℕ} {G : ℕ → ℕ} {i b : ℕ}

private theorem eq_of_lin_indep_sum_lem {L V : Type} [Field L] [AddCommGroup V] [Module L V] {M : ℕ} {β : Fin M → V}
    (hβ : LinearIndependent L β) {y z : Fin M → L}
    (h : ∑ j, y j • β j = ∑ j, z j • β j) : y = z := by
  have := Fintype.linearIndependent_iff.mp hβ (y - z) (by simp [sub_smul, Finset.sum_sub_distrib, h])
  exact funext fun j => sub_eq_zero.mp (this j)

private theorem sum_le_of_card_prod_lem (hG : aux_sym_8606 G) (hα : Nat.card α ≤ G^[i] b) (hm : m ≤ G^[i] b) {M : ℕ}
    {β : Fin M → K} {T : (Fin m → α) → Fin M → F} (hT : ∀ τ j, ht (T τ j) ≤ J)
    (h_step_39840 : ∀ τ, ∏ l, e (τ l) = ∑ j, T τ j • β j) {w : K} (hw : AuxNs5010 F J e m (G^[i] b) w) :
    ∃ y : Fin M → F, (∀ j, (auxDef_6454 F J).size (y j) ≤ G^[i + 3] b) ∧ w = ∑ j, y j • β j := by
  obtain ⟨c, hc, rfl⟩ := hw
  refine ⟨fun j => ∑ τ, c τ * T τ j, fun j => ?_, ?_⟩
  · have hcard : (Finset.univ : Finset (Fin m → α)).card ≤ G^[i + 2] b :=
      hG.up (hG.finset_card_le_lem_81 (hG.card_le_lem_67 (hG.card_le_lem_283 hm) hα)) (by omega)
    refine (auxDef_6454 F J).aux_lem_504 hG hcard fun τ _ => (auxDef_6454 F J).aux_sym_351 hG (hG.up (hc τ) (by omega)) ?_
    have aux_sym_9572 : (auxDef_6454 F J).size (T τ j) ≤ 1 :=
      aux_iff_lem_399.mpr (by rw [Nat.cast_one, one_mul]; exact (hT τ j).trans (le_max_right 1 J))
    exact aux_sym_9572.trans hG.aux_sym_95
  · simp only [h_step_39840, Finset.smul_sum, Finset.sum_smul, smul_smul]
    exact Finset.sum_comm

theorem AuxNs5886.sum_le_of_submodule_card_lem (hG : aux_sym_8606 G) (he : AuxNs5886 F m e J) (hα : Nat.card α ≤ G^[i] b)
    (hm : m ≤ G^[i] b) {ι : Type*} [Fintype ι] (hι : Nat.card ι ≤ G^[i] b) {u : ι → K} {w : K}
    (hu : ∀ a, AuxNs5010 F J e m (G^[i] b) (u a)) (hw : AuxNs5010 F J e m (G^[i] b) w)
    (h : w ∈ Submodule.span F (Set.range u)) :
    ∃ c : ι → F, (∀ a, (auxDef_6454 F J).size (c a) ≤ G^[i + 10] b) ∧ w = ∑ a, c a • u a := by
  classical
  obtain ⟨M, β, hβ, hT⟩ := he
  choose T h_step_24761 h_step_39840 using hT
  choose y hy h_step_42552 using fun a => sum_le_of_card_prod_lem hG hα hm h_step_24761 h_step_39840 (hu a)
  obtain ⟨z, hz, hzeq⟩ := sum_le_of_card_prod_lem hG hα hm h_step_24761 h_step_39840 hw
  set A : Matrix (Fin M) ι F := Matrix.of fun j a => y a j
  have h_step_1139 : ∀ d : ι → F, ∑ a, d a • u a = ∑ j, (A.mulVec d) j • β j := by
    intro d
    simp only [h_step_42552, Finset.smul_sum, smul_smul, Matrix.mulVec, dotProduct, Finset.sum_smul, A, Matrix.of_apply]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a _ => by rw [mul_comm]
  obtain ⟨d, hd⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp h
  have h_step_42394 : ∃ c, A.mulVec c = z := ⟨d, eq_of_lin_indep_sum_lem hβ (by rw [← h_step_1139 d, hd, hzeq])⟩
  obtain ⟨c, hc, h_step_54585⟩ := le_of_matrix_card_lem_3 hG (i := i + 3) (A := A)
    (hG.up hι (by omega)) (fun k l => hy l k) hz h_step_42394
  refine ⟨c, fun a => hG.up (hc a) (by omega), ?_⟩
  rw [h_step_1139, h_step_54585, ← hzeq]

end aux_sym_5167.aux_sym_3096
