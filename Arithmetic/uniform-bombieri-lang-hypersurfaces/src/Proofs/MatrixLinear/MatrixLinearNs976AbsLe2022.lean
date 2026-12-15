import Proofs.PolynomialRings.UniformBoundsMatrixLinearNs556

set_option autoImplicit false
noncomputable section
namespace UniformBounds.MatrixLinearNs976
open Set ArtinGaloisNs3042

theorem abs_le_lem_2022 (m μ : ℕ) : m ⌈/⌉ μ ≤ m := by
  rcases μ.eq_zero_or_pos with rfl | h
  · simp
  · exact (ceilDiv_le_iff_le_mul h).2 (Nat.le_mul_of_pos_left m h)

theorem abs_eq_zero_lem_198 (m m' μ : ℕ) : (m + m') ⌈/⌉ μ ≤ m ⌈/⌉ μ + m' ⌈/⌉ μ := by
  rcases μ.eq_zero_or_pos with rfl | h
  · simp
  · rw [ceilDiv_le_iff_le_mul h, mul_add]
    exact add_le_add ((ceilDiv_le_iff_le_mul h).1 le_rfl) ((ceilDiv_le_iff_le_mul h).1 le_rfl)

theorem abs_exists_lem_128 (m : ℕ) {μ μ' : ℕ} (h : μ' = 0 ∨ 0 < μ ∧ μ ≤ μ') : m ⌈/⌉ μ' ≤ m ⌈/⌉ μ := by
  rcases h with rfl | ⟨p, q⟩
  · simp
  · exact (ceilDiv_le_iff_le_mul (p.trans_le q)).2 (((ceilDiv_le_iff_le_mul p).1 le_rfl).trans (Nat.mul_le_mul_right _ q))

variable {k K σ : Type} [Field k] [Field K] [Algebra k K] [Fintype σ] [DecidableEq σ] {O : ValuationSubring K}

theorem matrix_linear_exists_lem_1330 (h : IsDiscreteValuationRing O) : ∃ π, MatrixLinearNs1134 O π := by
  obtain ⟨π, p⟩ := IsDiscreteValuationRing.exists_irreducible O
  refine ⟨π, fun z => p.ne_zero (Subtype.ext z), (O.valuation_lt_one_iff π).1 p.not_isUnit, fun a l => ?_⟩
  obtain ⟨c, e⟩ := Ideal.mem_span_singleton.1 (p.maximalIdeal_eq.le ((O.valuation_lt_one_iff ⟨a, (O.valuation_le_one_iff a).1 l.le⟩).2 l))
  rw [show a = π * c from congrArg Subtype.val e, map_mul]
  exact mul_le_of_le_one_right' (O.valuation_le_one c)

theorem matrix_linear_prop_lem_40 {D : σ → Derivation k K K} {m a b : ℕ} {g π : K} {γ : O.ValueGroup} (u : MatrixLinearNs1134 O π) (h : ArtinGaloisNs1958 D O m (g * π ^ a) γ) (l : a ≤ b) :
    ArtinGaloisNs1958 D O m (g * π ^ b) γ := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le l
  rw [pow_add, ← mul_assoc, mul_comm]
  exact h.smul (mul_le_of_le_one_left' ((map_pow _ _ _).trans_le (pow_le_one' u.2.1.le c)))

theorem matrix_linear_eq_lem_10120 : UniformBounds.IsSubmoduleIffPred4 := by
  intro k K _ _ _ _ _ σ _ _ z D _ μ m w
  refine ⟨⟨⨅ (O) (o : MatrixLinearRingNs4 k O) (π) (_ : MatrixLinearNs1134 O π), (submoduleDef_152 D m (w O) k o.2).comap (LinearMap.mulRight k (π ^ (m - m ⌈/⌉ μ O))), fun g => ?_⟩,
    fun g h O o π u => matrix_linear_prop_lem_40 u (a := 0) (by simpa using h O o) (Nat.zero_le _), fun g h => ⟨fun m' w' g' h' O o π u => ?_,
      fun w' μ' q O o π u => (matrix_linear_prop_lem_40 u (h O o π u) (Nat.sub_le_sub_left (abs_exists_lem_128 m (q O).2) m)).mono (q O).1, fun n x q O o => ?_⟩⟩
  · simp only [Submodule.mem_iInf]
    rfl
  · have := (h O o π u).mul (h' O o π u)
    rw [mul_mul_mul_comm, ← pow_add] at this
    have a := abs_le_lem_2022 m (μ O)
    have b := abs_le_lem_2022 m' (μ O)
    have c := abs_eq_zero_lem_198 m m' (μ O)
    exact matrix_linear_prop_lem_40 u this (by omega)
  · obtain ⟨π, u⟩ := matrix_linear_exists_lem_1330 o.1
    by_cases c : ∀ i, x i ∈ O
    · have := h O o π u
      rw [q O o c, ceilDiv_one, Nat.sub_self, pow_zero, mul_one] at this
      exact this.mono (le_mul_of_one_le_right' (one_le_pow_of_one_le' (artin_galois_le_lem_100 x O) m))
    · obtain ⟨i, c⟩ := not_forall.1 c
      have l := not_le.1 (mt (O.valuation_le_one_iff _).1 c)
      have r := inv_le_of_inv_le₀ (one_pos.trans l) ((map_inv₀ _ _).symm.trans_le (u.2.2 (x i)⁻¹ ((map_inv₀ _ _).trans_lt (inv_lt_one_of_one_lt₀ l))))
      have := (matrix_linear_prop_lem_40 u (h O o π u) (Nat.sub_le _ _)).smul (g' := π⁻¹ ^ m) (γ' := w O * ht x O ^ m) (by
        rw [map_pow, map_inv₀, mul_comm]
        exact mul_le_mul' le_rfl (pow_le_pow_left' (r.trans (val_le_lem_190 x O i)) m))
      rwa [mul_left_comm, ← mul_pow, inv_mul_cancel₀ u.1, one_pow, mul_one] at this

end UniformBounds.MatrixLinearNs976
