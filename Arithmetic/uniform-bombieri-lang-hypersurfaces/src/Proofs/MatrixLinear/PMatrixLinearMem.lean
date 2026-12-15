import Mathlib
set_option autoImplicit false

noncomputable section
namespace UniformPoints2.MatrixLinearNs2014.P
open IntermediateField Set Module
variable {k N : Type} [Field k] [Field N] [Algebra k N] {n : ℕ}
theorem matrix_linear_mem_lem_676 {z : Fin n → N} (hz : IsTranscendenceBasis k z) (S : Set N) (al : ∀ a : N, IsAlgebraic (adjoin k S) a) : ∃ y : Fin n → N, IsTranscendenceBasis k y ∧ ∀ i, y i ∈ S := by
  have : Algebra.IsAlgebraic (Algebra.adjoin k S) N := ⟨fun a => isAlgebraic_adjoin_iff.1 (al a)⟩
  obtain ⟨t, s, h⟩ := exists_isTranscendenceBasis_subset (R := k) S
  obtain ⟨e⟩ := Cardinal.eq.1 (hz.cardinalMk_eq h)
  exact ⟨_, (isTranscendenceBasis_equiv e).2 h, fun i => s (e i).2⟩
variable {R : ℕ → Submodule k N} (mu : ∀ a b, R a * R b ≤ R (a + b))
include mu
theorem submodule_abs_ne_zero_lem {t f : N} {w m : ℕ} (ht : t ∈ R w) (hf : f ∈ R m) (e : ℕ) : t * f ^ e ∈ R (w + m * e) := by
  induction e with
  | zero => simpa using ht
  | succ e ih => rw [pow_succ, ← mul_assoc, Nat.mul_succ, ← add_assoc]; exact mu _ _ (Submodule.mul_mem_mul ih hf)
theorem card_le_of_mvpoly_poly_lem_20 (K : IntermediateField k N) {d m w : ℕ} (ν : Basis (Fin d) K N) {g g' : Fin n → N} (i : AlgebraicIndependent k fun a => g a / g' a) (injDef_44 : ∀ a, g a / g' a ∈ K)
    (hg : ∀ a, g a ∈ R m ∧ g' a ∈ R m) {θ c : N} (core_arithmetic_exists_lem_50 : θ ≠ 0) (c0 : c ≠ 0) (hθ : ∀ l, θ * ν l ∈ R w) (j : ℕ) {V : Submodule k N} (fg : V.FG) (hV : ∀ x ∈ R (w + n * (m * j)), c * x ∈ V) :
    (j + 1) ^ n * d ≤ finrank k V := by
  have matrixLinearDef_936 : ∀ a, g' a ≠ 0 := fun a z => i.ne_zero a (by simp [z])
  have l1 : LinearIndependent k fun α : Fin n → Fin (j + 1) => ∏ a, (⟨_, injDef_44 a⟩ : K) ^ (α a : ℕ) := .of_comp K.val.toLinearMap (by
    convert ((MvPolynomial.basisMonomials (Fin n) k).linearIndependent.comp (fun α : Fin n → Fin (j + 1) => Finsupp.equivFunOnFinite.symm fun a => (α a : ℕ))
      fun α β e => funext fun a => Fin.ext (congrFun (Finsupp.equivFunOnFinite.symm.injective e) a)).map' (MvPolynomial.aeval fun a => g a / g' a).toLinearMap (LinearMap.ker_eq_bot.2 i) using 1
    funext α
    simp [MvPolynomial.aeval_monomial, Finsupp.prod_fintype])
  have sqrtNormIntegralDef := (linearIndependent_smul l1 ν.linearIndependent).map' (LinearMap.mulLeft k (c * (θ * ∏ a, g' a ^ j)))
    (LinearMap.ker_eq_bot.2 (mul_right_injective₀ (mul_ne_zero c0 (mul_ne_zero core_arithmetic_exists_lem_50 (Finset.prod_ne_zero_iff.2 fun a _ => pow_ne_zero _ (matrixLinearDef_936 a))))))
  have polynomial_rings_mem_lem_312 : ∀ (α : Fin n → Fin (j + 1)) l (s : Finset (Fin n)), θ * ν l * ∏ a ∈ s, g' a ^ j * (g a / g' a) ^ (α a : ℕ) ∈ R (w + s.card * (m * j)) := fun α l s => by
    induction s using Finset.induction_on with
    | empty => simpa using hθ l
    | insert a s h ih =>
      obtain ⟨r, e⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt_succ (α a).2)
      have := submodule_abs_ne_zero_lem mu (submodule_abs_ne_zero_lem mu ih (hg a).1 (α a)) (hg a).2 r
      rw [add_assoc, ← mul_add, ← e, add_assoc, ← Nat.succ_mul] at this
      rw [Finset.prod_insert h, Finset.card_insert_of_notMem h, show g' a ^ j = g' a ^ r * g' a ^ (α a : ℕ) by rw [← pow_add, add_comm, ← e], mul_assoc (g' a ^ r), ← mul_pow, mul_div_cancel₀ _ (matrixLinearDef_936 a)]
      convert this using 1
      ring
  have := Module.Finite.iff_fg.2 fg
  simpa using (LinearIndependent.of_comp (v := fun p : (Fin n → Fin (j + 1)) × Fin d => (⟨_, hV _ (by simpa only [Finset.card_univ, Fintype.card_fin] using polynomial_rings_mem_lem_312 p.1 p.2 Finset.univ)⟩ : V)) V.subtype (by
    convert sqrtNormIntegralDef using 1
    funext p
    simp [Finset.prod_mul_distrib, Algebra.smul_def]
    exact .inl (by ring))).fintype_card_le_finrank
omit mu in
theorem abelian_heights_le_lem_14 {j d m : ℕ} {v : ℝ} (d0 : 0 < d) (h : (((j + 1) ^ n * d : ℕ) : ℝ) ≤ v * (j + n * (m * j) : ℕ) ^ n) : (d : ℝ) ≤ ((n * m + 1) ^ n : ℕ) * v := by
  have v0 : 0 ≤ v := (pos_of_mul_pos_left ((Nat.cast_pos.2 (by positivity)).trans_le h) (by positivity)).le
  have : ((j + n * (m * j) : ℕ) : ℝ) ^ n ≤ ((j + 1) * (n * m + 1)) ^ n := pow_le_pow_left₀ (by positivity) (by push_cast; nlinarith [show (0 : ℝ) ≤ n * m by positivity]) n
  refine le_of_mul_le_mul_left ?_ (show (0 : ℝ) < (j + 1) ^ n by positivity)
  have := h.trans (mul_le_mul_of_nonneg_left this v0)
  rw [mul_pow] at this
  push_cast at this ⊢
  linarith
end UniformPoints2.MatrixLinearNs2014.P
