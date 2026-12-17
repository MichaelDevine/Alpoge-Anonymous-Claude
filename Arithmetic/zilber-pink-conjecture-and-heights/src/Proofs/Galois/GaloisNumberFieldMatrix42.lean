module
public import Proofs.Galois.GaloisNumberFieldEnnrealEq2
public import Proofs.NumberField.NumberFieldMatrixAlgHomEq3
public import Proofs.Matrix.MatrixSubmoduleLog5
public import Proofs.Measure.MeasureMatrixDetLe7
public import Proofs.Measure.MeasureMatrixDetEq11
public import Proofs.Measure.MeasureMatrixEventuallyMem2
public import Proofs.Matrix.MatrixDetSubmoduleEq23
public import Proofs.Galois.GaloisNumberFieldSubmoduleEq4
public import Proofs.Galois.GaloisNumberFieldMatrixEq22

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped BigOperators NumberField ENNReal
namespace aux_sym_9833.Field
open aux_sym_4249

section Cut
variable {R O : Type} [CommRing R] [CommRing O] [Module R O] {D : Type} [Fintype D] [DecidableEq D]
  (b : Module.Basis D R O) (κ κ' : Type) [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ']

theorem aux_lem_3172 : aux_decl_305 b ((aux_sym_2340 κ κ').map (Int.castRingHom O)) =
    ((aux_sym_2340 (κ × D) (κ' × D)).map (Int.castRingHom R)).submatrix id (Equiv.sumProdDistrib κ κ' D) := by
  ext ⟨k, a⟩ ⟨j, c⟩
  rcases j with j | j
  · by_cases hk : j = k <;> by_cases hc : c = a <;> simp [aux_decl_305, aux_sym_2340, hk, hc, Finsupp.single_apply]
  · simp [aux_decl_305, aux_sym_2340]

theorem aux_lem_21585 : aux_decl_305 b ((aux_sym_2340 κ κ').map (Int.castRingHom O)) =
    (aux_sym_2340 (κ × D) (κ' × D)).map (Int.castRingHom R) * aux_sym_2775 R (Equiv.sumProdDistrib κ κ' D) := by
  rw [aux_lem_3172]
  ext x y
  simp [Matrix.mul_apply, aux_sym_2775]

theorem aux_lem_5264 : aux_decl_305 b ((aux_sym_8832 κ κ').map (Int.castRingHom O)) =
    aux_sym_2775 R (Equiv.sumProdDistrib κ κ' D).symm * (aux_sym_8832 (κ × D) (κ' × D)).map (Int.castRingHom R) := by
  ext ⟨j, a⟩ ⟨k, c⟩
  rw [Matrix.mul_apply, Finset.sum_eq_single (Sum.inr (k, c))]
  · rcases j with j | j
    · simp [aux_decl_305, aux_sym_8832, aux_sym_2775]
    · by_cases hk : j = k <;> by_cases hc : c = a <;>
        simp [aux_decl_305, aux_sym_8832, aux_sym_2775, hk, hc, Finsupp.single_apply, @eq_comm _ k]
  · intro m _ hm
    simp [aux_sym_8832, hm]
  · simp

end Cut

namespace Ext
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L) {κ κ' : Type} [Fintype κ]
  [Fintype κ'] [DecidableEq κ] [DecidableEq κ']

theorem card_lt_lem_26 : (0 : ℝ) < Fintype.card h.D := by
  haveI : Nonempty h.D := h.b.index_nonempty
  exact_mod_cast Fintype.card_pos

theorem log_card_eq_lem_14 (n : ℕ) :
    aux_sym_9945 (n * Fintype.card h.D) = Fintype.card h.D * (aux_sym_9945 n + n * Real.log (Fintype.card h.D)) := by
  have hd := h.card_lt_lem_26
  unfold aux_sym_9945
  push_cast
  rcases Nat.eq_zero_or_pos n with hn | hn
  · simp [hn]
  · have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [show (2 : ℝ) * (n * Fintype.card h.D) = (2 * n) * Fintype.card h.D by ring,
      Real.log_mul (by positivity) hd.ne']
    ring

theorem eq_of_matrix_lem_188 {m n : Type} (t : Matrix m n (𝓞 L)) : aux_decl_305 h.b (toF t) = aux_sym_9362 ℚ (aux_decl_305 h.ω t) :=
  eq_of_matrix_lem_641 h.ω h.b h.b_eq t

theorem aux_eq_lem_4372 (U : h.A.M.Sub κ) (hU : h.A.AuxNs457 U) : h.auxDef_6549 (h.ext κ U) = h.deg.deg U := by
  have hd := h.card_lt_lem_26
  unfold auxDef_6549
  rw [h.aux_sym_2495, h.deg.sum_eq_lem_175 (fun _ => hU), Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp

theorem aux_eq_zero_lem_958 : h.auxDef_6549 (⊤ : h.W.M.Sub κ) = 0 := by
  unfold auxDef_6549
  rw [map_top, h.deg.aux_eq_zero_lem_858, zero_div]

theorem aux_eq_zero_lem_1971 : h.auxDef_6549 (⊥ : h.W.M.Sub κ) = 0 := by
  unfold auxDef_6549
  rw [map_bot, h.deg.aux_lem_32774, zero_div]

theorem sum_eq_lem_453 (U : κ → h.W.M.Sub Unit) (hU : ∀ j, h.W.AuxNs457 (U j)) :
    h.auxDef_6549 (aux_sym_10033.aux_sym_3244 U) = ∑ j, h.auxDef_6549 (U j) :=
  GaloisNumberFieldNs33.sum_eq_lem_453 h U hU

theorem log_card_le_lem_98 (S : h.W.M.Sub (κ ⊕ κ')) (hS : h.W.AuxNs457 S) :
    h.auxDef_6549 S + h.A.aux_sym_358 (aux_decl_305 h.ω (toAuxStruct4 (aux_sym_2340 κ κ'))) (h.e (κ ⊕ κ') S) / Fintype.card h.D -
        Fintype.card (κ ⊕ κ') * Real.log 2 ≤
      h.auxDef_6549 (S.aux_sym_254 ((aux_sym_8832 κ κ').map (Int.castRingHom L))) +
        h.auxDef_6549 (S.map ((aux_sym_2340 κ κ').map (Int.castRingHom L))) := by
  have hd := h.card_lt_lem_26
  have hw := h.aux_sym_10175 S hS
  have hpq : ∀ {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] (f : α ≃ β),
      aux_sym_2775 ℚ f * aux_sym_2775 ℚ f.symm = 1 := by
    intro α β _ _ _ _ f
    ext k k'
    simp only [Matrix.mul_apply, aux_sym_2775, Matrix.one_apply, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single (f.symm k')]
    · simp [eq_comm]
    · intro i _ hi
      have : f.symm k' ≠ i := fun e => hi e.symm
      simp [Equiv.symm_apply_eq, this, show ¬ k' = f i from fun e => hi (by rw [e]; simp)]
    · simp
  set σ := Equiv.sumProdDistrib κ κ' h.D
  set T : h.A.M.Sub (κ × h.D ⊕ κ' × h.D) := aux_sym_279.aux_decl_290 σ (h.e (κ ⊕ κ') S) with h_step_53689
  have hT : h.A.AuxNs457 T := aux_sym_279.of_matrix_lem_316 _ hw
  have key := h.deg.cut T hT
  have e1 : h.deg.deg T = h.deg.deg (h.e (κ ⊕ κ') S) := h.deg.reindex σ _ hw
  have h_step_13241 : T = (h.e (κ ⊕ κ') S).aux_sym_254 (aux_sym_2775 ℚ σ.symm) :=
    AuxStruct26.Sub.eq_of_matrix_lem_882 (hpq σ) (by simpa using hpq σ.symm) _
  have e2 : h.A.aux_sym_358 (aux_sym_2340 (κ × h.D) (κ' × h.D)) T = h.A.aux_sym_358 (aux_decl_305 h.ω (toAuxStruct4 (aux_sym_2340 κ κ'))) (h.e (κ ⊕ κ') S) := by
    rw [aux_lem_3172 h.ω κ κ', ← AuxNs5466.eq_of_matrix_lem_182 σ (Equiv.refl _)]
    congr 1
    ext x y
    simp [Matrix.submatrix_apply, σ]
  have aux_sym_7858 : h.e κ' (S.aux_sym_254 ((aux_sym_8832 κ κ').map (Int.castRingHom L))) = aux_sym_279.flat T := by
    rw [h.matrix_fld_15, aux_lem_5264 h.b κ κ', h_step_13241]
    show _ = AuxStruct26.Sub.aux_sym_254 (aux_sym_9362 ℚ (aux_sym_8832 (κ × h.D) (κ' × h.D))) (AuxStruct26.Sub.aux_sym_254 (aux_sym_2775 ℚ σ.symm) _)
    rw [AuxStruct26.Sub.aux_eq_lem_255]
    rfl
  have aux_sym_755 : h.e κ (S.map ((aux_sym_2340 κ κ').map (Int.castRingHom L))) = aux_sym_279.aux_sym_8652 T := by
    rw [h.e_map, aux_lem_21585 h.b κ κ', h_step_53689]
    show _ = AuxStruct26.Sub.map (aux_sym_9362 ℚ (aux_sym_2340 (κ × h.D) (κ' × h.D))) (AuxStruct26.Sub.map (aux_sym_2775 ℚ σ) _)
    rw [AuxStruct26.Sub.aux_eq_lem_195]
    rfl
  rw [e1, e2] at key
  simp only [Fintype.card_sum, Fintype.card_prod] at key ⊢
  unfold auxDef_6549
  rw [aux_sym_7858, aux_sym_755]
  rw [show ((Fintype.card κ + Fintype.card κ' : ℕ) : ℝ) * Real.log 2 =
    ((Fintype.card κ * Fintype.card h.D + Fintype.card κ' * Fintype.card h.D : ℕ) : ℝ) * Real.log 2 /
      Fintype.card h.D by push_cast; field_simp]
  rw [← add_div, ← sub_div, ← add_div, div_le_div_iff_of_pos_right hd]
  exact key

theorem log_card_le_of_matrix_lem_2 (S : h.W.M.Sub κ) (hS : h.W.AuxNs457 S) (t : Matrix κ' κ (𝓞 L)) {N : ℝ} (hN : 0 < N)
    (ht : matrixDef_16 (aux_decl_305 h.b (toF t)) N) :
    h.auxDef_6549 S - h.auxDef_6549 (S ⊓ (⊥ : h.W.M.Sub κ').aux_sym_254 (toF t)) - h.auxDef_6549 (S.map (toF t)) +
        h.A.aux_sym_358 (aux_decl_305 h.ω t) (h.e κ S) / Fintype.card h.D ≤
      aux_sym_3844.aux_sym_6360 (S.map (toF t)) * Real.log N + 2 * aux_sym_9945 (Fintype.card κ + Fintype.card κ') +
        2 * (Fintype.card κ + Fintype.card κ') * Real.log (Fintype.card h.D) := by
  have hd := h.card_lt_lem_26
  have hw := h.aux_sym_10175 S hS
  have e1 : h.e κ (S ⊓ (⊥ : h.W.M.Sub κ').aux_sym_254 (toF t)) =
      h.e κ S ⊓ AuxStruct26.Sub.aux_sym_254 (aux_sym_9362 ℚ (aux_decl_305 h.ω t)) ⊥ := by
    rw [map_inf, h.matrix_fld_15, map_bot, h.eq_of_matrix_lem_188]
  have e2 : h.e κ' (S.map (toF t)) = AuxStruct26.Sub.map (aux_sym_9362 ℚ (aux_decl_305 h.ω t)) (h.e κ S) := by
    rw [h.e_map, h.eq_of_matrix_lem_188]
  have key := h.deg.log_card_le_of_matrix_lem_17 hw hN ht
  rw [h.eq_of_matrix_lem_188 t, h.deg.eq_of_matrix_lem_790 hw] at key
  unfold AuxNs273.aux_sym_10069 at key
  simp only [aux_sym_279.aux_sym_4418, aux_sym_279.aux_decl_255] at key
  rw [← e1, ← e2, h.card_fld_10, Fintype.card_prod, Fintype.card_prod, ← add_mul, h.log_card_eq_lem_14] at key
  unfold auxDef_6549
  rw [div_sub_div_same, div_sub_div_same, ← add_div, div_le_iff₀ hd]
  refine key.trans (le_of_eq (by push_cast; ring))

theorem log_card_le_lem_39 (S S' : h.W.M.Sub κ) (hS : h.W.AuxNs457 S) (hS' : h.W.AuxNs457 S') :
    h.auxDef_6549 S + h.auxDef_6549 S' +
        (∑' ℓ : Nat.Primes, Real.log ℓ * h.A.auxDef_9267 ℓ (h.e κ S) (h.e κ S')) / Fintype.card h.D -
        4 * Fintype.card κ ≤
      h.auxDef_6549 (S ⊔ S') + h.auxDef_6549 (S ⊓ S') := by
  have hd := h.card_lt_lem_26
  have key := h.deg.aux_lem_171 (h.aux_sym_10175 S hS) (h.aux_sym_10175 S' hS')
  rw [← map_sup, ← map_inf, Fintype.card_prod] at key
  push_cast at key
  unfold auxDef_6549
  have aux_sym_4918 := div_le_div_of_nonneg_right key hd.le
  calc _ = (h.deg.deg (h.e κ S) + h.deg.deg (h.e κ S') +
        ∑' ℓ : Nat.Primes, Real.log ℓ * h.A.auxDef_9267 ℓ (h.e κ S) (h.e κ S') -
          4 * (Fintype.card κ * Fintype.card h.D)) / Fintype.card h.D := by
        rw [eq_div_iff hd.ne']
        simp only [sub_mul, add_mul, div_mul_cancel₀ _ hd.ne']
        ring
    _ ≤ _ := aux_sym_4918
    _ = _ := by rw [add_div]

theorem log_card_le_of_matrix_lem_3 (AuxStruct291 : h.W.M.Sub κ') (h_step_20551 : h.W.AuxNs457 AuxStruct291) (t : Matrix κ' κ (𝓞 L)) {N : ℝ} (hN : 1 ≤ N)
    (ht : matrixDef_16 (aux_decl_305 h.b (toF t)) N) :
    h.auxDef_6549 AuxStruct291 - (Fintype.card κ' * Real.log N + 3 * aux_sym_9945 (Fintype.card κ + 2 * Fintype.card κ') +
        3 * (Fintype.card κ + 2 * Fintype.card κ') * Real.log (Fintype.card h.D)) ≤
      h.auxDef_6549 (AuxStruct291.aux_sym_254 (toF t)) := by
  have hd := h.card_lt_lem_26
  have hw := h.aux_sym_10175 AuxStruct291 h_step_20551
  have ht' : matrixDef_16 (aux_sym_9362 ℚ (aux_decl_305 h.ω t)) N := by rw [← h.eq_of_matrix_lem_188]; exact ht
  have hc : h.e κ (AuxStruct291.aux_sym_254 (toF t)) = (h.e κ' AuxStruct291).aux_sym_254 (aux_sym_9362 ℚ (aux_decl_305 h.ω t)) := by
    rw [h.matrix_fld_15, h.eq_of_matrix_lem_188]
  have h_step_5657 := h.deg.nonpos _ (aux_sym_279.of_matrix_lem_316 (aux_sym_9362 ℚ (AuxNs6798.aux_decl_172 (aux_decl_305 h.ω t)))
    (aux_sym_279.aux_lem_33532 (aux_sym_279.aux_sym_5968 (A := h.A) (ι := κ × h.D)) hw))
  have hm : aux_sym_9945 (Fintype.card κ * Fintype.card h.D + 2 * (Fintype.card κ' * Fintype.card h.D)) =
      Fintype.card h.D * (aux_sym_9945 (Fintype.card κ + 2 * Fintype.card κ') +
        (Fintype.card κ + 2 * Fintype.card κ' : ℕ) * Real.log (Fintype.card h.D)) := by
    rw [show Fintype.card κ * Fintype.card h.D + 2 * (Fintype.card κ' * Fintype.card h.D) =
      (Fintype.card κ + 2 * Fintype.card κ') * Fintype.card h.D by ring, h.log_card_eq_lem_14]
  have key := AuxNs6798.log_card_le_of_finset_lem_25 (t := aux_decl_305 h.ω t) (d := h.deg) (ν := aux_sym_279.AuxNs3.triv h.A) hw hN ht' ∅
    (Finset.disjoint_empty_left _)
  simp only [h.deg.aux_eq_lem_12969, AuxNs6798.aux_sym_2476, Finset.sum_empty, aux_sym_279.aux_sym_4418, aux_sym_279.aux_decl_764,
    Fintype.card_prod] at key h_step_5657
  rw [hm] at key
  push_cast at key
  unfold auxDef_6549
  rw [hc, le_div_iff₀ hd, sub_mul, div_mul_cancel₀ _ hd.ne']
  nlinarith [key, h_step_5657]

theorem log_card_le_of_matrix_lem_18 (AuxStruct291 : h.W.M.Sub κ') (h_step_20551 : h.W.AuxNs457 AuxStruct291) (t : Matrix κ' κ (𝓞 L)) {N : ℝ}
    (hN : 1 ≤ N) (ht : matrixDef_16 (aux_decl_305 h.b (toF t)) N) (s : Finset Nat.Primes) :
    (∑ ℓ ∈ s, Real.log ℓ * h.A.aux_sym_9836 ℓ (AuxNs6798.aux_decl_172 (aux_decl_305 h.ω t)) (AuxStruct26.Sub.aux_sym_6126 ⊤ (h.e κ' AuxStruct291))) /
        Fintype.card h.D ≤
      -h.auxDef_6549 AuxStruct291 + (Fintype.card κ' * Real.log N + 3 * aux_sym_9945 (Fintype.card κ + 2 * Fintype.card κ') +
        3 * (Fintype.card κ + 2 * Fintype.card κ') * Real.log (Fintype.card h.D)) := by
  have hd := h.card_lt_lem_26
  have hw := h.aux_sym_10175 AuxStruct291 h_step_20551
  have ht' : matrixDef_16 (aux_sym_9362 ℚ (aux_decl_305 h.ω t)) N := by rw [← h.eq_of_matrix_lem_188]; exact ht
  have hc : h.e κ (AuxStruct291.aux_sym_254 (toF t)) = (h.e κ' AuxStruct291).aux_sym_254 (aux_sym_9362 ℚ (aux_decl_305 h.ω t)) := by
    rw [h.matrix_fld_15, h.eq_of_matrix_lem_188]
  have h_step_5657 := h.deg.nonpos _ (aux_sym_279.of_matrix_lem_316 (aux_sym_9362 ℚ (AuxNs6798.aux_decl_172 (aux_decl_305 h.ω t)))
    (aux_sym_279.aux_lem_33532 (aux_sym_279.aux_sym_5968 (A := h.A) (ι := κ × h.D)) hw))
  have hm : aux_sym_9945 (Fintype.card κ * Fintype.card h.D + 2 * (Fintype.card κ' * Fintype.card h.D)) =
      Fintype.card h.D * (aux_sym_9945 (Fintype.card κ + 2 * Fintype.card κ') +
        (Fintype.card κ + 2 * Fintype.card κ' : ℕ) * Real.log (Fintype.card h.D)) := by
    rw [show Fintype.card κ * Fintype.card h.D + 2 * (Fintype.card κ' * Fintype.card h.D) =
      (Fintype.card κ + 2 * Fintype.card κ') * Fintype.card h.D by ring, h.log_card_eq_lem_14]
  have h_step_19795 := h.deg.nonpos _ (aux_sym_279.of_matrix_lem_107 (aux_sym_9362 ℚ (aux_decl_305 h.ω t)) hw)
  have key := AuxNs6798.log_card_le_of_finset_lem_25 (t := aux_decl_305 h.ω t) (d := h.deg) (ν := aux_sym_279.AuxNs3.triv h.A) hw hN ht' s
    (Finset.disjoint_empty_right _)
  simp only [h.deg.aux_eq_lem_12969, AuxNs6798.aux_sym_2476, aux_sym_279.aux_sym_4418, aux_sym_279.aux_decl_764, Fintype.card_prod] at key h_step_5657
  rw [hm] at key
  push_cast at key
  unfold auxDef_6549
  rw [div_le_iff₀ hd, add_mul, neg_mul, div_mul_cancel₀ _ hd.ne']
  nlinarith [key, h_step_5657, h_step_19795]

end Ext

namespace AuxStruct6
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : AuxStruct6 L) {κ : Type} [Fintype κ]
  [DecidableEq κ]

theorem card_sum_le_of_finset_lem (S S' : h.W.M.Sub κ) (hS : h.W.AuxNs457 S) (hS' : h.W.AuxNs457 S') (s : Finset (aux_sym_360 L)) :
    h.auxDef_6549 S + h.auxDef_6549 S' + ∑ p ∈ s, h.logCardDef_9 p * ((h.aux_sym_7739 p).auxDef_9267 S S').toReal - 4 * Fintype.card κ ≤
      h.auxDef_6549 (S ⊔ S') + h.auxDef_6549 (S ⊓ S') := by
  have aux_sym_5336 := h.toExt.log_card_le_lem_39 S S' hS hS'
  have aux_sym_5555 := GaloisNumberFieldNs82.log_card_le_of_finset_lem_34 h S S' hS hS' s
  linarith

end AuxStruct6

end aux_sym_9833.Field
