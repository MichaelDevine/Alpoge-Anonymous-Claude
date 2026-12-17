import Proofs.NumberField.NumberFieldPlaceDerivation2
import Proofs.Derivation.DerivationMvpolyMatrixLe3

noncomputable section
namespace aux_sym_5167.V.AuxNs1303
open MvPolynomial Matrix
open aux_sym_5167.aux_sym_10678.AuxNs6472 (aux_sym_270)
open Fintype (card)

namespace AuxNs5309

theorem aeval_eq_of_derivation_lem_3 {ι K : Type} [Fintype ι] [Field K] [CharZero K] (d : Derivation ℚ K K)
    (g : ι → K) (Q : MvPolynomial ι ℤ) : d (aeval g Q) = ∑ l, aeval g (pderiv l Q) * d (g l) := by
  classical
  induction Q using MvPolynomial.induction_on with
  | C n => simp
  | add p q hp hq => simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p i hp =>
    have hx : ∀ l, aeval g (pderiv l (p * X i)) =
        (if i = l then aeval g p else 0) + g i * aeval g (pderiv l p) := by
      intro l
      rw [Derivation.leibniz, pderiv_X, Pi.single_apply]
      split_ifs with h <;> simp [smul_eq_mul]
    simp only [hx, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
    rw [map_mul, aeval_X, Derivation.leibniz, hp, smul_eq_mul, smul_eq_mul, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun x _ => by ring

theorem mvpoly_aeval_eq_zero_of_derivation_lem_2 {K F ι : Type} [Field K] [CharZero K] [Field F] [Fintype ι]
    (z : aux_sym_5167.V.AuxStruct13 K F) (d : Derivation ℚ K K) (g : ι → K) (hg : ∀ l, g l ∈ z.A)
    (aux_sym_4448 : ∀ l, d (g l) ∈ z.A) (Q : MvPolynomial ι ℤ) (hQ : aeval g Q = 0) :
    ∑ l, z.val (d (g l)) * aeval (z.val ∘ g) (pderiv l Q) = 0 := by
  have hmem : ∀ l, d (g l) * aeval g (pderiv l Q) ∈ z.A := fun l =>
    z.A.mul_mem (aux_sym_4448 l) (aux_sym_10227 z g hg _).1
  calc ∑ l, z.val (d (g l)) * aeval (z.val ∘ g) (pderiv l Q)
      = ∑ l, z.val (d (g l) * aeval g (pderiv l Q)) := Finset.sum_congr rfl fun l _ => by
        rw [aux_lem_585 z (aux_sym_4448 l) (aux_sym_10227 z g hg _).1, (aux_sym_10227 z g hg _).2]
    _ = z.val (∑ l, d (g l) * aeval g (pderiv l Q)) := (sum_lem_4 z _ _ fun l _ => hmem l).2.symm
    _ = 0 := by
        rw [show ∑ l, d (g l) * aeval g (pderiv l Q) = d (aeval g Q) by
          rw [aeval_eq_of_derivation_lem_3]; exact Finset.sum_congr rfl fun l _ => mul_comm _ _, hQ, map_zero,
          aux_sym_290]

theorem sum_eq_of_matrix_lem_48 {m n F : Type} [Fintype n] [Field F] (N : Matrix m n F) (c : n → F) :
    N *ᵥ c = ∑ j, c j • N.col j := by
  ext i
  simp [Matrix.mulVec, dotProduct, Finset.sum_apply, Matrix.col_apply, mul_comm]
theorem eq_of_mvpoly_aeval_lem_2 {σ ν F : Type} [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Field F]
    {ρ : ν → MvPolynomial (σ ⊕ ν) ℤ} {x : σ ⊕ ν → F} {V : Matrix σ (σ ⊕ ν) F}
    (hT : aux_sym_5167.V.aux_sym_7037.AuxNs332 ρ x V) (r : σ ⊕ ν → F)
    (hr : ∀ i, ∑ l, r l * aeval x (pderiv l (ρ i)) = 0) (l : σ ⊕ ν) :
    r l = ∑ t, r (.inl t) * V t l := by
  obtain ⟨-, aux_sym_6395, hV, aux_sym_5181⟩ := hT
  set w : σ ⊕ ν → F := fun l => r l - ∑ t, r (.inl t) * V t l with hw
  have hwl : ∀ t, w (.inl t) = 0 := by
    intro t
    simp [hw, hV]
  have h_step_54908 : ∀ i, ∑ l, w l * aeval x (pderiv l (ρ i)) = 0 := by
    intro i
    have h2 : ∑ l, (∑ t, r (.inl t) * V t l) * aeval x (pderiv l (ρ i)) = 0 := by
      simp_rw [Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm]
      simp [← Finset.mul_sum, aux_sym_5181]
    simp only [hw, sub_mul, Finset.sum_sub_distrib, hr i, h2, sub_zero]
  have hwr : (fun j => w (.inr j)) = 0 := by
    apply Matrix.eq_zero_of_mulVec_eq_zero aux_sym_6395
    ext i
    have h := h_step_54908 i
    rw [Fintype.sum_sum_type] at h
    simp only [hwl, zero_mul, Finset.sum_const_zero, zero_add] at h
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply]
    rw [← h]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  have h0 : w l = 0 := by
    cases l with
    | inl t => exact hwl t
    | inr j => exact congrFun hwr j
  exact sub_eq_zero.mp h0

theorem aux_lem_6728 {m σ ν F : Type} [Fintype m] [Fintype σ] [DecidableEq σ] [Fintype ν] [Field F]
    {n : ℕ} (W : Matrix m σ F) (V : Matrix σ (σ ⊕ ν) F) (e : Fin n ↪ σ)
    (hV : ∀ s t, V s (.inl t) = if s = t then 1 else 0) (hrank : W.rank = n)
    (hind : LinearIndependent F (W.submatrix id e).col) :
    ∃ A : Matrix (Fin n) (σ ⊕ ν) F, W * V = W.submatrix id e * A ∧ A = A.submatrix id .inl * V ∧
      A.submatrix id (.inl ∘ e) = 1 := by
  classical
  have h_step_26873 : Submodule.span F (Set.range (W.submatrix id e).col) =
      Submodule.span F (Set.range W.col) := by
    apply Submodule.eq_of_le_of_finrank_eq
    · apply Submodule.span_mono
      rintro _ ⟨j, rfl⟩
      exact ⟨e j, rfl⟩
    · rw [finrank_span_eq_card hind, Fintype.card_fin, ← Matrix.rank_eq_finrank_span_cols, hrank]
  have hcol : ∀ b, ∃ c : Fin n → F, W.submatrix id e *ᵥ c = W.col b := by
    intro b
    have hb : W.col b ∈ Submodule.span F (Set.range (W.submatrix id e).col) :=
      h_step_26873 ▸ Submodule.subset_span ⟨b, rfl⟩
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp hb
    exact ⟨c, by rw [sum_eq_of_matrix_lem_48, hc]⟩
  choose c hc using hcol
  have hinj : ∀ u v : Fin n → F, W.submatrix id e *ᵥ u = W.submatrix id e *ᵥ v → u = v := by
    intro u v huv
    have h0 : ∑ j, (u - v) j • (W.submatrix id e).col j = 0 := by
      rw [← sum_eq_of_matrix_lem_48, Matrix.mulVec_sub, huv, sub_self]
    funext j
    exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hind _ h0 j)
  have hce : ∀ j, c (e j) = Pi.single j 1 := by
    intro j
    apply hinj
    rw [hc]
    ext i
    simp [Matrix.mulVec, dotProduct, Pi.single_apply, Matrix.col_apply]
  let C : Matrix (Fin n) σ F := Matrix.of fun k b => c b k
  have h_step_24534 : W = W.submatrix id e * C := by
    ext i b
    have h := congrFun (hc b) i
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, C, Matrix.col_apply] using h.symm
  have h_step_6417 : (C * V).submatrix id .inl = C := by
    ext k b
    simp [Matrix.mul_apply, hV]
  refine ⟨C * V, ?_, by rw [h_step_6417], ?_⟩
  · conv_lhs => rw [h_step_24534]
    rw [Matrix.mul_assoc]
  · ext k j
    simp [Matrix.mul_apply, hV, C, hce, Pi.single_apply, Matrix.one_apply]

end AuxNs5309
open AuxNs5309 in
theorem aux_sym_9808 : AuxNs5309 := by
  intro h_step_3579 h_step_8352 h_step_29959 F σ ν _ _ _ _ _ _ 𝒢 a X L ρ ξ V h_step_41950 hσ hξ hρ hT
  classical
  obtain ⟨-, h_step_40667, hsum, -, -, aux_sym_2511, -⟩ := h_step_3579 F 𝒢 a X L
  have hX : 2 ≤ X := h_step_41950.2.2.1
  have h_step_53935 : 𝒢.AuxNs1374 a X L 2 := 𝒢.aux_lem_20275 (by norm_num) h_step_41950
  have h_step_32532 : 𝒢.AuxNs1374 a X (L + aux_sym_4185 a 2) 2 := by
    refine ⟨h_step_41950.1, h_step_41950.2.1.trans (Nat.le_add_right _ _), hX, fun H hH hs => h_step_41950.2.2.2 H hH ?_⟩
    refine aux_lem_30828 (by omega) le_rfl (aux_sym_7553 ?_) hs
    have : 2 * aux_sym_4185 a 2 ≤ aux_sym_4185 a 3 := aux_le_lem_4508 a 2
    omega
  have h_step_24382 : ∀ k i, 𝒢.aux_sym_8954 X L (𝒢.D k (𝒢.T i)) := (h_step_40667 hX).1.2
  have h_step_14463 : ∀ k l, 𝒢.aux_sym_8954 X (L + aux_sym_4185 a 2) (𝒢.D k (ξ l)) := fun k l =>
    aux_sym_2511 (ξ l) (𝒢.D k) h_step_53935 (hξ l) (h_step_24382 k)
  let col : σ → Fin 𝒢.s → 𝒢.K := fun b k => 𝒢.D k (ξ (.inl b))
  obtain ⟨S, h_step_18136, h_step_39238⟩ := exists_maximal_linearIndepOn 𝒢.K col
  let eqv : Fin (card S) ≃ S := (Fintype.equivFin S).symm
  let e : Fin (card S) ↪ σ := ⟨fun j => (eqv j : σ), fun j k h => eqv.injective (Subtype.ext h)⟩
  have hrange : Set.range e = S := by
    ext b
    constructor
    · rintro ⟨j, rfl⟩
      exact (eqv j).2
    · intro hb
      refine ⟨eqv.symm ⟨b, hb⟩, ?_⟩
      show ((eqv (eqv.symm ⟨b, hb⟩) : S) : σ) = b
      simp
  have hind : LinearIndependent 𝒢.K (col ∘ e) := h_step_18136.comp eqv eqv.injective
  have h_step_16811 : ∀ b, col b ∈ Submodule.span 𝒢.K (Set.range (col ∘ e)) := by
    intro b
    rw [Set.range_comp, hrange]
    by_cases hb : b ∈ S
    · exact Submodule.subset_span ⟨b, hb, rfl⟩
    · obtain ⟨c, hc, hmem⟩ := h_step_39238 b hb
      exact (Submodule.smul_mem_iff _ hc).mp hmem
  have hy : AlgebraicIndependent ℚ (ξ ∘ .inl ∘ e) := ((h_step_29959 F 𝒢 _ (ξ ∘ .inl ∘ e)).1).mpr hind
  let M : Matrix (Fin 𝒢.s) σ 𝒢.K := Matrix.of fun k b => col b k
  have h_step_33214 : M.rank = card S := by
    rw [Matrix.rank_eq_finrank_span_cols]
    have h : Submodule.span 𝒢.K (Set.range M.col) = Submodule.span 𝒢.K (Set.range (col ∘ e)) :=
      le_antisymm (Submodule.span_le.mpr (by rintro _ ⟨b, rfl⟩; exact h_step_16811 b))
        (Submodule.span_mono (Set.range_comp_subset_range _ _))
    rw [h, finrank_span_eq_card hind, Fintype.card_fin]
  have h_step_29047 : (M.submatrix id e).rank = card S := by
    rw [Matrix.rank_eq_finrank_span_cols]
    exact (finrank_span_eq_card hind).trans (Fintype.card_fin _)
  obtain ⟨hrk, -, -⟩ := h_step_8352 F 𝒢 a X (L + aux_sym_4185 a 2) h_step_32532
  have hcard : card (Fin (card S)) ≤ a := by
    rw [Fintype.card_fin]
    exact (Fintype.card_subtype_le _).trans hσ
  set R := 𝒢.aux_sym_6674 𝒢.D ξ with h_step_40938
  have h_step_39620 : (R.submatrix id .inl).rank = card S := by
    exact (hrk _ _ M hσ fun k b => h_step_14463 k (.inl b)).trans h_step_33214
  have h_step_30803 : ((R.submatrix id .inl).submatrix id e).rank = card S := by
    exact (hrk _ _ (M.submatrix id e) hcard fun k j => h_step_14463 k (.inl (e j))).trans h_step_29047
  have h_step_55014 : LinearIndependent F ((R.submatrix id .inl).submatrix id e).col := by
    rw [linearIndependent_iff_card_eq_finrank_span, Fintype.card_fin, Set.finrank,
      ← Matrix.rank_eq_finrank_span_cols, h_step_30803]
  have h_step_48133 : R = R.submatrix id .inl * V := by
    ext k l
    rw [Matrix.mul_apply]
    exact eq_of_mvpoly_aeval_lem_2 hT (R k) (fun i => mvpoly_aeval_eq_zero_of_derivation_lem_2 𝒢.z (𝒢.D k) ξ
      (fun l => (hξ l).1) (fun l => (h_step_14463 k l).1) (ρ i) (hρ i)) l
  obtain ⟨A, hfac, h_step_1720, h_step_10671⟩ := aux_lem_6728 (R.submatrix id .inl) V e hT.2.2.1 h_step_39620 h_step_55014
  have hP : ∀ i, ∃ Q : MvPolynomial (Option (Fin (card S))) ℤ, i ∉ Set.range e →
      aux_sym_270 X (size (L + aux_sym_4185 a 2)) Q ∧
      aeval (fun o : Option (Fin (card S)) => o.elim (ξ (.inl i)) (ξ ∘ .inl ∘ e)) Q = 0 ∧
      aeval (fun o : Option (Fin (card S)) => 𝒢.z.val (o.elim (ξ (.inl i)) (ξ ∘ .inl ∘ e)))
        (pderiv none Q) ≠ 0 := by
    intro i
    by_cases hi : i ∈ Set.range e
    · exact ⟨0, fun h => (h hi).elim⟩
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun 𝒢.K).mp (h_step_16811 i)
    have aux_sym_4200 : ∀ (d : Derivation ℚ 𝒢.K 𝒢.K) g, d g = ∑ k, d (𝒢.T k) * 𝒢.D k g := by
      intro d g
      conv_lhs => rw [hsum d]
      simp
    have h_step_36023 : ∀ k, 𝒢.D k (ξ (.inl i)) = ∑ j, c j * 𝒢.D k (ξ (.inl (e j))) := by
      intro k
      have h := congrFun hc k
      simpa [col, Finset.sum_apply] using h.symm
    have hd : ∀ d : Derivation ℚ 𝒢.K 𝒢.K, (∀ j, d ((ξ ∘ .inl ∘ e) j) = 0) → d (ξ (.inl i)) = 0 := by
      intro d hdj
      rw [aux_sym_4200 d]
      simp_rw [h_step_36023, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun j _ => ?_
      have h := hdj j
      simp only [Function.comp_apply] at h
      rw [aux_sym_4200 d] at h
      rw [show ∑ k, d (𝒢.T k) * (c j * 𝒢.D k (ξ (.inl (e j)))) =
          c j * ∑ k, d (𝒢.T k) * 𝒢.D k (ξ (.inl (e j))) by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring, h, mul_zero]
    obtain ⟨Q, hQs, h_step_17208, h_step_17269⟩ := (h_step_29959 F 𝒢 _ (ξ ∘ .inl ∘ e)).2 a X L (ξ (.inl i)) h_step_53935 hy
      (fun j => hξ (.inl (e j))) (hξ _) hd
    exact ⟨Q, fun _ => ⟨hQs, h_step_17208, h_step_17269⟩⟩
  choose P hP using hP
  refine ⟨card S, e, P, A, (R.submatrix id .inl).submatrix id e, hy, h_step_48133.trans hfac, h_step_30803, h_step_1720,
    h_step_10671, ?_⟩
  intro i hi c x
  obtain ⟨hQs, h_step_17208, h_step_17269⟩ := hP i hi
  let g : Option (Fin (card S)) → 𝒢.K := fun o => ξ (c o)
  have hg : g = fun o => o.elim (ξ (.inl i)) (ξ ∘ .inl ∘ e) := by
    funext o
    cases o <;> rfl
  have hgA : ∀ o, g o ∈ 𝒢.z.A := fun o => (hξ (c o)).1
  have hg0 : aeval g (P i) = 0 := by rw [hg]; exact h_step_17208
  have hxc : x ∘ c = 𝒢.z.val ∘ g := rfl
  refine ⟨hQs, ?_, ?_, ?_⟩
  · rw [hxc, ← (aux_sym_10227 𝒢.z g hgA (P i)).2, hg0, aux_sym_290]
  · rw [hxc, hg]
    exact h_step_17269
  · intro k
    have hw : (R.submatrix id .inl).submatrix id e *ᵥ
        (fun k => ∑ o, aeval (x ∘ c) (pderiv o (P i)) * A k (c o)) = 0 := by
      funext k'
      have h0 := mvpoly_aeval_eq_zero_of_derivation_lem_2 𝒢.z (𝒢.D k') g hgA (fun o => (h_step_14463 k' (c o)).1) (P i) hg0
      have hR' : ∀ o, 𝒢.z.val (𝒢.D k' (g o)) =
          ∑ k, (R.submatrix id .inl).submatrix id e k' k * A k (c o) := by
        intro o
        rw [← Matrix.mul_apply, ← hfac, ← h_step_48133, h_step_40938]
        rfl
      simp only [hR', Finset.sum_mul] at h0
      rw [Finset.sum_comm] at h0
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
      rw [hxc]
      refine (Finset.sum_congr rfl fun k _ => ?_).trans h0
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun o _ => by ring
    exact Fintype.linearIndependent_iff.mp h_step_55014 _ (by rw [← sum_eq_of_matrix_lem_48]; exact hw) k

end aux_sym_5167.V.AuxNs1303
