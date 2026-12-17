import Proofs.General.AuxLemmas735

noncomputable section

namespace aux_sym_5167.AuxNs4944

open aux_sym_5167.AuxNs4562

namespace AuxNs3479

variable {L K : Type} [Field L] [Field K] [Algebra L K]

theorem aux_decl_49 {n : ℕ} {D' : Fin n → Derivation L K K} {z : Fin n → K} (h : AuxNs1177 D' z)
    (E : Derivation L K K) (w : K) : E w = ∑ l, D' l w * E (z l) := by
  have := congrArg E.liftKaehlerDifferential (h.2 w)
  simpa [map_sum, Derivation.liftKaehlerDifferential_comp_D, smul_eq_mul] using this

theorem aux_sym_4906 {n : ℕ} {D' : Fin n → Derivation L K K} {z : Fin n → K} (h : AuxNs1177 D' z)
    (D : Fin n → Derivation L K K) (v : Fin n → K) : aux_sym_14 D v = aux_sym_14 D z * aux_sym_14 D' v := by
  unfold aux_sym_14
  rw [← Matrix.det_mul]
  congr 1
  ext a i
  simp only [Matrix.of_apply, Matrix.mul_apply]
  rw [aux_decl_49 h (D a) (v i)]
  exact Finset.sum_congr rfl fun l _ => mul_comm _ _

theorem of_derivation_lem_136 {p : ℕ} (D : Fin (p + 1) → Derivation L K K) (r : K) (y : Fin p → K) :
    aux_sym_14 D (Fin.cons r y) =
      ∑ k : Fin (p + 1), (-1) ^ (k : ℕ) * D k r * aux_sym_14 (D ∘ k.succAbove) y := by
  unfold aux_sym_14
  rw [Matrix.det_succ_column_zero]
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 2

theorem sum_eq_of_derivation_lem_29 {p t : ℕ} (D : Fin (p + 1) → Derivation L K K) (c : Fin t → K)
    (y : Fin t → Fin p → K) (r : K) :
    derivationSumDef_15 D c y r = ∑ k : Fin (p + 1),
      (-1) ^ (k : ℕ) * D k r * ∑ a, c a * aux_sym_14 (D ∘ k.succAbove) (y a) := by
  unfold derivationSumDef_15
  simp_rw [of_derivation_lem_136, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun a _ => by ring

end AuxNs3479

theorem AuxNs3479 : auxDef_7527 := by
  intro h_step_54047 L K _ _ _ _ p t D c y r
  refine ⟨fun t' c' y' hf => ?_, fun D' z hD => ⟨?_, ?_, ?_⟩⟩
  · rw [aux_sym_5167.AuxNs4944.AuxNs3479.sum_eq_of_derivation_lem_29, aux_sym_5167.AuxNs4944.AuxNs3479.sum_eq_of_derivation_lem_29]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [((h_step_54047 L K p).2 t t' c y c' y').1 hf (D ∘ k.succAbove)]
  · have hz : ∀ l, derivationSumDef_15 D' c y (z l) =
        (-1) ^ (l : ℕ) * ∑ a, c a * aux_sym_14 (D' ∘ l.succAbove) (y a) := by
      intro l
      rw [aux_sym_5167.AuxNs4944.AuxNs3479.sum_eq_of_derivation_lem_29, Finset.sum_eq_single l]
      · simp [hD.1 l l]
      · intro k _ hk
        simp [hD.1 k l, hk]
      · intro h; exact absurd (Finset.mem_univ l) h
    rw [aux_sym_5167.AuxNs4944.AuxNs3479.sum_eq_of_derivation_lem_29]
    simp_rw [hz]
    exact Finset.sum_congr rfl fun l _ => by ring
  · unfold derivationSumDef_15
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [aux_sym_5167.AuxNs4944.AuxNs3479.aux_sym_4906 hD D (Fin.cons r (y a))]
    ring
  · unfold aux_decl_205
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [aux_sym_5167.AuxNs4944.AuxNs3479.aux_sym_4906 hD D (Fin.cons (c a) (y a))]

end aux_sym_5167.AuxNs4944
