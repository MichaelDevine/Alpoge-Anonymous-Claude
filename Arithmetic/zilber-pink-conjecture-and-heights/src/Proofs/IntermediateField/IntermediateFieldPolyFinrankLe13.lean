import Proofs.IntermediateField.IntermediateFieldNumberFieldPoly99
import Proofs.IntermediateField.IntermediateFieldMvpolyPoly154

set_option autoImplicit false
namespace aux_sym_4729.K.AuxNs4807
open Module IntermediateField

theorem aux_sym_1792 (aux_sym_1298 : ringHomComplexNormDef) {R : ℕ} (aux_sym_7269 : 4 ≤ R) : ∃ c, AuxNs34 R 20 c ∧ ∀ (σ τ : Type) [Fintype σ] [Fintype τ] (x : σ → ℂ) (z : τ → ℂ) k η,
    Fintype.card σ ≤ R → Fintype.card τ ≤ R → aux_sym_4240 k η x → aux_sym_9152 ℂ R x z → ∀ c' ≥ c, ∃ k', k ≤ k' ∧ finrank ℚ k' ≤ c' * finrank ℚ k ∧
      aux_sym_4240 k' (c' * (η + 1)) z := by
  obtain ⟨-, d, aux_sym_1319, -⟩ := aux_sym_216 aux_sym_1298 aux_sym_7269 (aux_lem_8175 R).toFinset fun z => (aux_lem_8175 R).mem_toFinset.1
  obtain ⟨K, d, f, m⟩ : ∃ K : IntermediateField ℚ ℂ, AuxNs34 R 6 (finrank ℚ K) ∧ FiniteDimensional ℚ K ∧ ∀ z, aux_sym_1701 R z → z ∈ K :=
    ⟨_, d, aux_sym_1319.to_finiteDimensional, fun z a => subset_adjoin _ _ ((aux_lem_8175 R).mem_toFinset.2 a)⟩
  have r : AuxNs34 R 0 R := ⟨aux_sym_7269, le_rfl⟩
  have t : AuxNs34 R 0 2 := r.aux_decl_157 (by omega)
  have o := r.add (t.aux_decl_157 one_le_two)
  have aux_sym_10678 : 1 ≤ (R + 1) ^ (R + 1) * (R.factorial * (R + 1)) := Nat.succ_le_of_lt (by positivity)
  refine ⟨_, (((d.mul (r.pow r)).add ((t.mul ((o.pow o).mul (r.aux_sym_111.mul o))).pow r)).add (r.mul r)).mono (by omega),
    fun σ τ _ _ x z k η n n' ⟨_, aux_sym_5940, s, s0, hs⟩ aux_sym_638 c l => ?_⟩
  have e1 : 1 ≤ Real.exp η ^ R := one_le_pow₀ (Real.one_le_exp aux_sym_5940)
  obtain ⟨k', a, b, g, s', s1, w⟩ := aux_decl_388 (k := k ⊔ K) (h := ((R + 1) ^ (R + 1) * (R.factorial * (R + 1)) : ℕ) * Real.exp η ^ R) (by omega) n'
    (one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.2 aux_sym_10678) e1) z fun j => by
      obtain ⟨P, ⟨p, q⟩, e, u, e'⟩ := aux_sym_638 (j, ())
      obtain ⟨Q, aux_sym_1323, aux_sym_1492, aux_sym_4257⟩ := aux_sym_3790 (ι := σ × Unit) (k := k ⊔ K) (h := (R.factorial * (R + 1) : ℕ)) (P := P) p (r := R.factorial)
        (v := fun i => x i.1) (fun i => ⟨mul_mem ((k ⊔ K).natCast_mem _) ((le_sup_right : K ≤ k ⊔ K) (m _ (q i))), (aux_sym_1298 R _ (q i)).2.2.2.2.1, fun θ => by
          rw [map_mul, map_natCast, norm_mul, Complex.norm_natCast, Nat.cast_mul, Nat.cast_succ]
          exact mul_le_mul_of_nonneg_left (aux_sym_1298 R _ ((aux_sym_1298 R _ (q i)).2.2.2.1 θ)).1 (Nat.cast_nonneg _)⟩)
        (mul_one s ▸ AuxNs677.mono (hs none) le_sup_left le_rfl) fun i => AuxNs677.mono (hs (some i.1)) le_sup_left le_rfl
      refine ⟨Q, fun y => mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.2 R.factorial_ne_zero) (pow_ne_zero R s0)) e'
        ((aux_sym_4257 u).symm.trans (by rw [y, Polynomial.eval_zero])), aux_sym_1323, fun i => (aux_sym_1492 i).mono le_rfl ?_, (aux_sym_4257 _).trans (mul_eq_zero_of_right _ e)⟩
      rw [← mul_assoc, ← Nat.cast_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Nat.mul_le_mul_right _ ((aux_decl_429 (ι := σ × Unit ⊕ Unit) p).trans
        (Nat.pow_le_pow_right R.succ_pos (by simpa using n))))) (zero_le_one.trans e1)
  refine ⟨k', le_sup_left.trans a, g.trans ((Nat.mul_le_mul_right _ (finrank_sup_le k K)).trans ?_), b, by positivity, s', s1,
    fun i => (w i).mono le_rfl ?_⟩
  · rw [mul_assoc, mul_comm]; exact Nat.mul_le_mul_right _ (by omega)
  · generalize (R + 1) ^ (R + 1) * (R.factorial * (R + 1)) = N at l
    rw [← mul_assoc, mul_pow, ← pow_mul, ← Real.exp_nat_mul, mul_add, mul_one, add_comm, Real.exp_add]
    refine mul_le_mul (le_trans ?_ ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp c)))
      (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (by omega)) aux_sym_5940)) (Real.exp_pos _).le (Real.exp_pos _).le
    exact_mod_cast (by omega : (2 * N) ^ R ≤ c)

theorem aux_lem_5462 (aux_sym_1298 : ringHomComplexNormDef) : finrankDef_7 := fun σ τ _ _ R x z k η aux_sym_7269 n n' h r =>
  have aux_sym_7269 : 65536 ≤ R := aux_sym_7269
  (aux_sym_1792 aux_sym_1298 (R := R) (by omega)).elim fun _ c => c.2 σ τ x z k η n n' h r _ (c.1.fin (by omega))

end aux_sym_4729.K.AuxNs4807
