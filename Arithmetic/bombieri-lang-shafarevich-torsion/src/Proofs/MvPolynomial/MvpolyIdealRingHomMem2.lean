import Proofs.Measure.MeasureIntegrableIntegral

open MvPolynomial

namespace aux_sym_4033.aux_sym_8701
namespace aux_sym_10
theorem aux_lem_26 {n : ℕ} {G : Fin n → MvPolynomial (Fin n) ℂ} (h : ∀ x : Fin n → ℂ, (∀ i, eval x (G i) = 0) → x = 0) (i : Fin n) :
    ∃ N : ℕ, (X i : MvPolynomial (Fin n) ℂ) ^ N ∈ Ideal.span (Set.range G) :=
  (vanishingIdeal_zeroLocus_eq_radical (K := ℂ) (Ideal.span (Set.range G))).le fun x m => by
    rw [aeval_X, h x fun j => m _ (Ideal.subset_span ⟨j, rfl⟩), Pi.zero_apply]
theorem aux_decl_178 {n : ℕ} {G : Fin n → MvPolynomial (Fin n) ℂ} (h : ∀ x : Fin n → ℂ, (∀ i, eval x (G i) = 0) → x = 0) {k : Type} [Field k]
    (f : MvPolynomial (Fin n) ℂ →+* k) (z : ∀ i, f (G i) = 0) (i : Fin n) : f (X i) = 0 := by
  obtain ⟨N, m⟩ := aux_lem_26 h i
  exact pow_eq_zero_iff'.1 ((map_pow f _ N).symm.trans ((Ideal.span_le.2 (Set.range_subset_iff.2 z) : _ ≤ RingHom.ker f) m)) |>.1
theorem aux_decl_153 {n d : ℕ} {F : MvPolynomial (Fin n) ℂ} (d1 : 1 ≤ d) (h : F.IsHomogeneous d) {x : Fin n → ℂ} (z : ∀ i, eval x (pderiv i F) = 0) : eval x F = 0 := by
  have e := congrArg (eval x) h.sum_X_mul_pderiv
  simp only [map_sum, map_mul, z, mul_zero, Finset.sum_const_zero, map_nsmul, nsmul_eq_mul, map_natCast] at e
  exact (mul_eq_zero.1 e.symm).resolve_left (Nat.cast_ne_zero.2 (by omega))
end aux_sym_10

theorem aux_lem_12428 : auxDef_12058 := fun _ _ _ d1 h => ⟨⟨fun s x z => s ℂ (RingHom.id ℂ) x (aux_sym_10.aux_decl_153 d1 h z) z, fun s _ _ φ x _ z =>
  _root_.funext fun i => (eval₂_X φ x i).symm.trans (aux_sym_10.aux_decl_178 s (eval₂Hom φ x) z i)⟩, aux_sym_10.aux_lem_26⟩

end aux_sym_4033.aux_sym_8701
