import Proofs.PolynomialRings.PolynomialRingsNs948MvpolyPolyInj
import Proofs.PolynomialRings.PolynomialRingsNs948MvpolyPolyEq

open Arithmetic2.Hyperbolic Arithmetic2.V.SchemeSetting MvPolynomial

namespace Arithmetic2.Hyperbolic.PolynomialRingsNs948

variable {k K F : Type} [Field k] [CharZero k] [Field K] [Algebra k K] {m : ℕ} {ξ : Fin (m + 1) → K}
  [Algebra (MvPolynomial (Fin (m + 1)) k) K] [Field F] [Algebra (MvPolynomial (Fin (m + 1)) k) F]
  [IsFractionRing (MvPolynomial (Fin (m + 1)) k) F] [Algebra F K]
  [IsScalarTower (MvPolynomial (Fin (m + 1)) k) F K] [FiniteDimensional F K]

omit [CharZero k] [Algebra k K] [IsFractionRing (MvPolynomial (Fin (m + 1)) k) F]
  [FiniteDimensional F K] in
theorem mvpoly_poly_eq_lem_116 (q : MvPolynomial (Fin (m + 1)) k) (w : K) :
    Algebra.trace F K (algebraMap (MvPolynomial (Fin (m + 1)) k) K q * w) =
      algebraMap (MvPolynomial (Fin (m + 1)) k) F q * Algebra.trace F K w := by
  rw [IsScalarTower.algebraMap_apply (MvPolynomial (Fin (m + 1)) k) F K, ← Algebra.smul_def,
    LinearMap.map_smul, smul_eq_mul]

theorem matrix_linear_prop_of_mvpoly_poly_lem_532 (h_step_hyp_8570 : MvpolyPolyIrredStruct2) (hξ : AlgebraicIndependent k ξ)
    (hφ : ∀ p, algebraMap (MvPolynomial (Fin (m + 1)) k) K p = aeval ξ p)
    {ι : Type} [Fintype ι] (bv : ι → K) (Δ : MvPolynomial (Fin (m + 1)) k) (hΔ : Δ ≠ 0)
    (h_sum_hyp_218 : ∀ z : K, (∀ a, Algebra.trace F K (z * bv a) ∈
      (algebraMap (MvPolynomial (Fin (m + 1)) k) F).range) →
        IsIntegral (MvPolynomial (Fin (m + 1)) k)
          (algebraMap (MvPolynomial (Fin (m + 1)) k) K Δ * z))
    {C0 : ℕ} (val_fld_5594 : ∀ a, CoreArithmeticNs2390 k ξ C0 (bv a)) (Y : ArtinGaloisNs80 k K) (h : MvPolynomial (Fin (m + 1)) k)
    (infPlaceFinPlaceDiscrDef : h ≠ 0) (hhx : ∀ b, IsIntegral (MvPolynomial (Fin (m + 1)) k)
      (algebraMap (MvPolynomial (Fin (m + 1)) k) K h * Y.x b))
    {E j i r : ℕ} (s : Fin r → K) (h0 : ∀ t, AbelianHeightsNs520 k Y.x ξ E j t → t = 0)
    (matrixLinearDef_1242 : LinearIndependent k s) (hs : ∀ a, AbelianHeightsNs520 k Y.x ξ E (j + i) (s a)) :
    r ≤ Fintype.card ι * (i * (j + i + C0 + 1) ^ m) := by
  classical
  have : Infinite k := Infinite.of_injective _ Nat.cast_injective
  have hinj := mvpoly_poly_inj_prop_lem_12 hξ hφ
  have h_inj_hyp_332 := IsFractionRing.injective (MvPolynomial (Fin (m + 1)) k) F
  obtain ⟨a, ha⟩ := mvpoly_poly_dvd_lem_22 (mul_ne_zero hΔ infPlaceFinPlaceDiscrDef)
  have combinatorics_graph_ne_zero_lem_98 : Prime (X 0 - C a : MvPolynomial (Fin (m + 1)) k) := mvpoly_poly_prime_prop_lem_2 a
  have hlg : ¬ (X 0 - C a) ∣ Δ * h ^ E := by
    intro hd
    rcases combinatorics_graph_ne_zero_lem_98.dvd_or_dvd hd with h1 | h1
    · exact ha (dvd_mul_of_dvd_left h1 _)
    · exact ha (dvd_mul_of_dvd_right (combinatorics_graph_ne_zero_lem_98.dvd_of_dvd_pow h1) _)
  have matrix_linear_mem_lem_1702 : ∀ w, CoreArithmeticNs2390 k ξ (j + i) w → ∀ e, ∃ p : MvPolynomial (Fin (m + 1)) k,
      p.totalDegree ≤ j + i + C0 ∧ Algebra.trace F K (w * bv e) =
        algebraMap (MvPolynomial (Fin (m + 1)) k) F p :=
    fun w hw e => mvpoly_poly_tot_deg_le_lem_72 h_step_hyp_8570 hξ hφ (hw.mul (val_fld_5594 e))
  choose p hpdeg hp using fun α => matrix_linear_mem_lem_1702 (s α) (AbelianHeightsNs520.matrix_linear_prop_of_mvpoly_poly_lem_2 Y (hs α))
  let v : Fin r → (ι × (Fin i × (Fin m → Fin (j + i + C0 + 1))) → k) :=
    fun α measurableDef_2 => mvpolyPolyDef_216 a i (j + i + C0) (p α measurableDef_2.1) measurableDef_2.2
  by_contra hr
  rw [not_le] at hr
  have hnot : ¬ LinearIndependent k v := by
    intro core_arithmetic_eq_lem_15176
    have := core_arithmetic_eq_lem_15176.fintype_card_le_finrank
    simp only [Fintype.card_fin, Module.finrank_fintype_fun_eq_card, Fintype.card_prod,
      Fintype.card_fun] at this
    omega
  obtain ⟨c, hc, α0, hα0⟩ := Fintype.not_linearIndependent_iff.1 hnot
  have hzs : AbelianHeightsNs520 k Y.x ξ E (j + i) (∑ α, algebraMap k K (c α) * s α) :=
    AbelianHeightsNs520.sum_prop_lem_120 c s hs
  have h_step_hyp_21172 : ∑ α, algebraMap k K (c α) * s α ≠ 0 := by
    intro hz
    have := Fintype.linearIndependent_iff.1 matrixLinearDef_1242 c (by simpa [Algebra.smul_def] using hz)
    exact hα0 (this α0)
  choose core_arithmetic_eq_zero_lem_70 h_step_hyp_34766 hpz using matrix_linear_mem_lem_1702 _ (AbelianHeightsNs520.matrix_linear_prop_of_mvpoly_poly_lem_2 Y hzs)
  have h_step_hyp_53510 : ∀ c : k, algebraMap k K c = algebraMap (MvPolynomial (Fin (m + 1)) k) K (C c) :=
    fun c => by rw [hφ, aeval_C]
  have h_step_hyp_15544 : ∀ e, core_arithmetic_eq_zero_lem_70 e = ∑ α, C (c α) * p α e := by
    intro e
    apply h_inj_hyp_332
    rw [← hpz e, map_sum, Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [RingHom.map_mul (algebraMap _ F), ← hp α e, h_step_hyp_53510, mul_assoc, mvpoly_poly_eq_lem_116]
  have polynomial_rings_le_of_mvpoly_poly_lem_152 : ∀ e, mvpolyPolyDef_216 a i (j + i + C0) (core_arithmetic_eq_zero_lem_70 e) = 0 := by
    intro e
    funext t
    have := congrFun hc (e, t)
    rw [h_step_hyp_15544 e, map_sum]
    simpa [v, C_mul', map_smul] using this
  have hdvd : ∀ e, (X 0 - C a) ^ i ∣ core_arithmetic_eq_zero_lem_70 e := fun e => mvpoly_poly_dvd_lem_12 (h_step_hyp_34766 e) (polynomial_rings_le_of_mvpoly_poly_lem_152 e)
  choose q hq using hdvd
  have h_ne_zero_hyp_608 : algebraMap (MvPolynomial (Fin (m + 1)) k) K (X 0 - C a) ≠ 0 :=
    (map_ne_zero_iff _ hinj).2 combinatorics_graph_ne_zero_lem_98.ne_zero
  set z := ∑ α, algebraMap k K (c α) * s α with h_step_hyp_18292
  set u := (algebraMap (MvPolynomial (Fin (m + 1)) k) K (X 0 - C a) ^ i)⁻¹ * z with h_step_hyp_27284
  have hzu : z = algebraMap (MvPolynomial (Fin (m + 1)) k) K (X 0 - C a) ^ i * u := by
    rw [h_step_hyp_27284, mul_inv_cancel_left₀ (pow_ne_zero _ h_ne_zero_hyp_608)]
  have h_step_hyp_52116 : IsIntegral (MvPolynomial (Fin (m + 1)) k)
      (algebraMap (MvPolynomial (Fin (m + 1)) k) K Δ * u) := by
    apply h_sum_hyp_218
    intro e
    refine ⟨q e, ?_⟩
    have h1 := hpz e
    rw [hq e, RingHom.map_mul (algebraMap _ F), hzu, mul_assoc, ← map_pow (algebraMap _ K),
      mvpoly_poly_eq_lem_116] at h1
    exact (mul_left_cancel₀ ((map_ne_zero_iff _ h_inj_hyp_332).2 (pow_ne_zero _ combinatorics_graph_ne_zero_lem_98.ne_zero)) h1).symm
  have hus : AbelianHeightsNs520 k Y.x ξ E j u := by
    intro b
    change CoreArithmeticNs2390 k ξ j _
    refine polynomial_rings_prop_of_mvpoly_poly_lem_480 (F := F) h_step_hyp_8570 hξ hφ combinatorics_graph_ne_zero_lem_98 (mvpoly_poly_tot_deg_eq_lem_2 a) hlg (i := i) ?_ ?_
    · have := hzs b
      rw [hzu, mul_assoc] at this
      exact this
    · have : algebraMap (MvPolynomial (Fin (m + 1)) k) K (Δ * h ^ E) * (u * Y.x b ^ E) =
          (algebraMap (MvPolynomial (Fin (m + 1)) k) K Δ * u) *
            (algebraMap (MvPolynomial (Fin (m + 1)) k) K h * Y.x b) ^ E := by
        rw [map_mul, map_pow]
        ring
      rw [this]
      exact h_step_hyp_52116.mul ((hhx b).pow E)
  apply h_step_hyp_21172
  rw [hzu, h0 u hus, mul_zero]

end Arithmetic2.Hyperbolic.PolynomialRingsNs948
