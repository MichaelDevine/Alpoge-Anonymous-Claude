import Proofs.Matrix.MatrixLinearMapSubringMem
import Proofs.MvPolynomial.MvpolyMatrixLinearMapEq5

namespace AuxNs4304

open AuxNs2092.K AuxNs2092.K.aux_sym_6445 Matrix aux_sym_1701

variable {h k r : ℕ} {W : Matrix (Fin h) (Fin h) ℂ} {κ : ℂ} {R : Subring ℂ} {z : V (Fin h)}

theorem complex_card_eq_lem_5 (hW : aux_sym_4990 W) (r₀ : r ≠ 0) : ∃ c : aux_sym_6119 (Fin h) r → ℚ, ∀ (J : Type) [Fintype J],
    Fintype.card J = 2 * r → ∀ (A β : J → V (Fin h)) B δ, ∑ j, A j = r • B → ∑ j, β j = r • δ →
      (r : ℂ) ^ h * ∏ j, aux_sym_79 1 (β j) (aux_sym_4578 W) (A j) =
        ∑ b, ex (c b) * ex ((-r : ℤ) * sym (aux_sym_283 b) δ) * ∏ j, aux_sym_79 1 (β j - δ + aux_sym_283 b) (aux_sym_4578 W) (A j - B) := by
  obtain ⟨c, hc⟩ := (aux_lem_20576 hW r₀).aux_sym_9317
  have dense : DenseRange (aux_sym_152 : aux_sym_9092 (Fin h) → V (Fin h)) :=
    (DenseRange.piMap fun _ => Rat.denseRange_cast).prodMap (DenseRange.piMap fun _ => Rat.denseRange_cast)
  have cont := hW.aux_sym_5811.continuous_lem_6
  have real (a : Fin (2 * r) → V (Fin h)) : (r : ℂ) ^ h * ∏ i, aux_sym_4578 W (a i - (r : ℝ)⁻¹ • ∑ j, a j) =
      ∑ b, ex (c b + sym (aux_sym_283 b) (∑ j, a j)) * ∏ i, aux_sym_4578 W (a i + aux_sym_283 b) := by
    refine (DenseRange.piMap fun _ => dense).induction_on a (isClosed_eq (by fun_prop) (by
      unfold ex sym
      fun_prop)) fun a => ?_
    let ρ := AddMonoidHom.mk' (aux_sym_152 : aux_sym_9092 (Fin h) → V (Fin h)) aux_eq_lem_8864
    have sum : aux_sym_152 (∑ j, a j) = ∑ j, aux_sym_152 (a j) := map_sum ρ _ _
    have sub (u v) : aux_sym_152 (u - v) = aux_sym_152 u - aux_sym_152 v := map_sub ρ u v
    have form (u v : aux_sym_9092 (Fin h)) : ((aux_sym_4960 u v : ℚ) : ℂ) = sym (aux_sym_152 u) (aux_sym_152 v) := by rw [aux_sym_6777, Complex.ofReal_ratCast]
    simpa only [Fintype.card_fin, sub, aux_eq_lem_10400, sum, aux_eq_lem_8864, aux_sym_5661, Rat.cast_add, form, Rat.cast_inv,
      Rat.cast_natCast, Pi.map_apply] using hc a
  refine ⟨c, fun J _ aux_sym_5952 A β B δ hA hδ => ?_⟩
  let q := (Fintype.equivFinOfCardEq aux_sym_5952).symm
  have s₁ (A : J → V (Fin h)) (B) (h : ∑ j, A j = r • B) : ∑ j, (A j - B) = -(r • B) := by
    rw [Finset.sum_sub_distrib, h, Finset.sum_const, Finset.card_univ, aux_sym_5952]
    module
  have s₂ : ∑ j, (A j - B + (β j - δ)) = (r : ℝ) • -(B + δ) := by
    rw [Finset.sum_add_distrib, s₁ A B hA, s₁ β δ hδ]
    module
  have e := real fun i => A (q i) - B + (β (q i) - δ)
  rw [q.sum_comp fun j => A j - B + (β j - δ), s₂, inv_smul_smul₀ (Nat.cast_ne_zero.2 r₀),
    q.prod_comp fun j => aux_sym_4578 W (A j - B + (β j - δ) - -(B + δ))] at e
  simp only [fun b => q.prod_comp fun j => aux_sym_4578 W (A j - B + (β j - δ) + aux_sym_283 (m := r) b),
    show ∀ j, A j - B + (β j - δ) - -(B + δ) = A j + β j from fun j => by abel] at e
  simp only [aux_sym_79, Finset.prod_mul_distrib, ← sum_prod_eq_of_complex_lem, ← add_assoc]
  rw [mul_left_comm, e, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← mul_assoc, ← mul_assoc, ← aux_lem_32162, ← aux_lem_32162, ← aux_lem_32162]
  congr 2
  let σ := LinearMap.mk₂ ℝ (sym : V (Fin h) → _) aux_eq_lem_12285 (fun t a b => aux_eq_lem_6377 a b t) aux_eq_lem_11325
    fun t a b => aux_eq_lem_9227 a b t
  have : ∑ j, σ (β j) (A j) + σ (aux_sym_283 b) ((r : ℝ) • -(B + δ)) = -r * σ (aux_sym_283 b) δ + ∑ j, σ (β j - δ + aux_sym_283 b) (A j - B) := by
    simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, ← map_sum, ← LinearMap.sum_apply, hA, hδ, map_neg, map_nsmul, map_smul,
      LinearMap.smul_apply, Finset.sum_const, Finset.card_univ, aux_sym_5952]
    simp only [nsmul_eq_mul, smul_eq_mul]
    push_cast
    ring
  replace := congrArg Complex.ofReal this
  simp only [σ, LinearMap.mk₂_apply] at this
  push_cast at this ⊢
  simp only [one_mul]
  linear_combination this

noncomputable def auxDef_4896 (h k : ℕ) : (Fin h → ℤ) × (Fin h → ℤ) →+ V (Fin h) :=
  .mk' (aux_decl_185 k) fun a b => by rw [aux_decl_185, aux_lem_8507, smul_add, aux_decl_185, aux_decl_185]

theorem aux_eq_lem_7079 (k₀ : k ≠ 0) (l : (Fin h → ℤ) × (Fin h → ℤ)) : aux_decl_185 (r * k) (k • l) = aux_decl_185 r l := by
  rw [aux_decl_185, ← natCast_zsmul, aux_eq_lem_10001, smul_smul, Nat.cast_mul, mul_inv, Int.cast_natCast,
    inv_mul_cancel_right₀ (Nat.cast_ne_zero.2 k₀), aux_decl_185]

theorem aux_eq_lem_8282 (l) : complexDef_335 W κ k (-z) l = complexDef_335 W κ k z (-l) := by
  rw [complexDef_335, complexDef_335, show aux_decl_185 k (-l) = -aux_decl_185 k l from map_neg (auxDef_4896 h k) l, aux_sym_79, aux_sym_79,
    ← aux_eq_lem_15567, neg_add, neg_neg, aux_eq_lem_2536, aux_eq_lem_16444, aux_eq_lem_16444, neg_neg, aux_eq_lem_2536]

namespace AuxNs154

theorem aux_eq_lem_7 (b : AuxNs154 r W κ R) (r₀ : r ≠ 0) (k₀ : k ≠ 0) (l) :
    ∃ p, ∃ u ∈ R, u * complexDef_335 W κ (r * k) 0 (l + k • p) = 1 := by
  obtain ⟨p, u, hu, e⟩ := b.aux_lem_47 (x := aux_decl_185 (r * k) l) (aux_lem_30127 (aux_lem_4014 l) (mul_ne_zero r₀ k₀))
  refine ⟨p, u, hu, ?_⟩
  rw [complexDef_335, show aux_decl_185 _ (l + k • p) = aux_decl_185 _ l + aux_decl_185 _ (k • p) from map_add (auxDef_4896 h _) _ _,
    aux_eq_lem_7079 k₀, aux_sym_79, aux_eq_zero_lem_719, zero_add]
  simpa [aux_eq_lem_5043] using e

theorem complex_sum_mem_lem (b : AuxNs154 r W κ R) (hW : aux_sym_4990 W) (r₀ : r ≠ 0) (k₀ : k ≠ 0) {n : ℕ} (m : Fin n → ℕ)
    (A : Fin n → V (Fin h)) (l : Fin n → _) (B d) (hm : ∑ i, m i = 2 * r) (hA : ∑ i, m i • A i = r • B)
    (hl : ∑ i, m i • l i = r • d) : ∃ u : aux_sym_6119 (Fin h) r → ℂ, (∀ c, u c ∈ R) ∧
      ∏ i, complexDef_335 W κ (r * k) (A i) (l i) ^ m i =
        ∑ c, u c * ∏ i, complexDef_335 W κ (r * k) (A i - B) (l i - d + k • up c) ^ m i := by
  obtain ⟨c, hc⟩ := complex_card_eq_lem_5 hW r₀
  let t := auxDef_4896 h (r * k)
  have e := hc (Σ i, Fin (m i)) (by simpa using hm) (A ·.1) (fun j => t (l j.1)) B (t d)
    (by simpa only [Fintype.sum_sigma, Finset.sum_const, Finset.card_univ, Fintype.card_fin] using hA)
    (by simpa only [Fintype.sum_sigma, Finset.sum_const, Finset.card_univ, Fintype.card_fin, map_sum, map_nsmul]
      using congrArg t hl)
  have point (c : aux_sym_6119 (Fin h) r) (i) : aux_decl_185 (r * k) (l i - d + k • up c) = t (l i) - t d + aux_sym_283 c := by
    rw [aux_sym_10726, ← map_sub, ← aux_decl_185, ← show t (k • up c) = _ from aux_eq_lem_7079 k₀ _, ← map_add]
    rfl
  refine ⟨_, fun a => mul_mem (pow_mem b.1 h) (mul_mem (b.2.1 (c a)) (b.aux_mem_lem_353 (aux_lem_7882 a)
    (aux_lem_30127 (aux_lem_4014 d) (mul_ne_zero r₀ k₀)) (-r))), ?_⟩
  simp only [Fintype.prod_sigma, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at e
  simp only [complexDef_335, mul_pow, Finset.prod_mul_distrib, point, mul_left_comm _ (∏ i, κ ^ m i),
    mul_assoc (_⁻¹ ^ h), ← Finset.mul_sum]
  rw [inv_pow]
  exact congrArg _ ((eq_inv_mul_iff_mul_eq₀ (pow_ne_zero h (Nat.cast_ne_zero.2 r₀))).2 e)

end AuxNs154

end AuxNs4304
