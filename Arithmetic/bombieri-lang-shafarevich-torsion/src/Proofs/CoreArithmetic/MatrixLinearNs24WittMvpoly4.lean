module
public import Proofs.MatrixLinear.MatrixLinearNs24LinIndepStruct12

@[expose] public section

namespace Arithmetic2.AbelianHeights.MatrixLinearNs24

variable {p g n n' : ℕ} {ι B S R K : Type} [CommRing B] [CommRing S] [CommRing R] [CommRing K]
  [Algebra B S] [Algebra R K]

private def wittMvpolyDef_4 (p : ℕ) (𝒟 : SchemesCurvesNs262 g n n' ι B S R K) (ε : R) (δ' : S → K)
    (b : Fin g) (v : S) : K :=
  algebraMap R K ε * 𝒟.red v ^ (p - 1) * 𝒟.field b (𝒟.red v) + 𝒟.field b (δ' v)

private theorem core_arithmetic_prop_of_prime_lem_68 [hp : Fact p.Prime] [CharP K p] (h_step_hyp_55576 : IsPrimeEqPred136)
    (𝒟 : SchemesCurvesNs262 g n n' ι B S R K) {ε : R} {δ' : S → K}
    (prop_fld_1140 : CoreArithmeticNs1076 p 𝒟.red (algebraMap R K ε) δ') (b : Fin g) :
    CoreArithmeticNs1076 p 𝒟.red 0 (wittMvpolyDef_4 p 𝒟 ε δ' b) := by
  obtain ⟨q, hq⟩ := Nat.exists_eq_succ_of_ne_zero hp.out.ne_zero
  refine ⟨fun v w => ?_, fun v w => ?_⟩
  · have hc := h_step_hyp_55576 p hp.out R K (𝒟.field b) (𝒟.red v) (𝒟.red w)
    simp only [wittMvpolyDef_4, map_add, prop_fld_1140.map_add, map_sub, Derivation.leibniz,
      Derivation.map_algebraMap, smul_eq_mul, hc]
    ring
  · have deriv_coeff_nat_deg_le_lem_6 : ∀ z : K, 𝒟.field b (z ^ p) = 0 := fun z => by
      rw [Derivation.leibniz_pow, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul]
    simp only [wittMvpolyDef_4, map_mul, prop_fld_1140.map_mul, map_add, Derivation.leibniz, deriv_coeff_nat_deg_le_lem_6,
      smul_eq_mul]
    rw [hq, Nat.succ_sub_one, Nat.succ_eq_add_one]
    ring

private theorem core_arithmetic_eq_zero_lem_516 (𝒟 : SchemesCurvesNs262 g n n' ι B S R K) {ε : R} {δ : B → R}
    {δ' : S → K} (prop_fld_1140 : ∀ b, δ' (algebraMap B S b) = algebraMap R K (δ b)) (b : Fin g)
    (x : B) : wittMvpolyDef_4 p 𝒟 ε δ' b (algebraMap B S x) = 0 := by
  simp [wittMvpolyDef_4, 𝒟.artin_galois_eq_lem_5758, prop_fld_1140]

private theorem core_arithmetic_mem_lem_1232 (𝒟 : SchemesCurvesNs262 g n n' ι B S R K) {ε : R} {δ : B → R}
    {δ' : S → K} (prop_fld_1140 : 𝒟.ConvexMeasureNs256 p ε δ δ') (b : Fin g) (c : ι) {v : S}
    (core_arithmetic_eq_lem_15176 : v ∈ 𝒟.matrixLinearDef_612 c) : 𝒟.pole c ^ n' * wittMvpolyDef_4 p 𝒟 ε δ' b v ∈ 𝒟.artin_galois_eq_lem_7100 c := by
  have hx := 𝒟.prop_fld_2044 c v core_arithmetic_eq_lem_15176
  rw [wittMvpolyDef_4, mul_add]
  exact add_mem (mul_mem (pow_mem (𝒟.polynomial_rings_mem_lem_22 c) _) (mul_mem (mul_mem
    (Subalgebra.algebraMap_mem _ ε) (pow_mem hx _)) (𝒟.prop_fld_2400 b c _ hx)))
    (𝒟.schemes_curves_mem_lem_346 b c (prop_fld_1140.prop_fld_748 c v core_arithmetic_eq_lem_15176))

theorem core_arithmetic_mem_lem_1180 : IsMatrixLinearEqPred430 := by
  intro h_step_hyp_55576 matrix_linear_eq_lem_5150 p _ g n n' ι B S R K _ _ _ _ _ _ _ 𝒟 ε δ δ' prop_fld_1140
  choose γ hγ h_sum_hyp_218 using fun b => matrix_linear_eq_lem_5150 p g n n' ι B S R K K 𝒟 𝒟.red
    (wittMvpolyDef_4 p 𝒟 ε δ' b) (core_arithmetic_prop_of_prime_lem_68 h_step_hyp_55576 𝒟 prop_fld_1140.val_fld_4858 b)
    (core_arithmetic_eq_zero_lem_516 𝒟 prop_fld_1140.map_algebraMap b)
  have hmem : ∀ a b, γ b a ∈ 𝒟.submoduleDef_2 n' := fun a b c => by
    obtain ⟨m, u, v, huv, hsum⟩ := 𝒟.dual c a
    rw [h_sum_hyp_218 b a m u v hsum, Finset.mul_sum]
    refine Subalgebra.sum_mem _ fun i _ => ?_
    rw [mul_left_comm]
    exact mul_mem (pow_mem (𝒟.prop_fld_2044 c _ (huv i).1) p)
      (core_arithmetic_mem_lem_1232 𝒟 prop_fld_1140 b c (huv i).2)
  refine ⟨fun a => ⟨fun b => γ b a, fun b _ => hmem a b⟩, δ', prop_fld_1140, fun v b => ?_⟩
  refine (hγ b v).trans (Finset.sum_congr rfl fun a _ => ?_)
  rw [𝒟.prop_fld_162]

end Arithmetic2.AbelianHeights.MatrixLinearNs24
