import Proofs.WittSubspace.MatrixLinearNs2012ArtinGaloisNs134

noncomputable section
namespace Arithmetic2.CoreArithmeticNs50.MatrixLinearNs2012
open ArtinGaloisNs1868.V WithZero SmoothCurve SmoothCurve.AbelianHeightsStateNs SmoothCurve.SchemesCurvesNs12 SchemesCurvesNs522
open scoped Classical

namespace CoreArithmeticNs2074
variable {K L : Type} [Field K] [Field L] [Algebra K L] [IsAlgClosed K] [CoreArithmeticNs2252 K L] (x : CoreArithmeticNs226 K L)

theorem polynomial_rings_eq_of_mvpoly_poly_lem_644 {f : L} (h : x.1 f ≤ 1) (n : ℕ) : x.ev (f ^ n) = x.ev f ^ n := by
  obtain ⟨φ, e⟩ := x.mvpoly_poly_submodule_exists_lem_20
  exact (e (⟨f, h⟩ ^ n)).symm.trans ((map_pow φ _ n).trans (congrArg (· ^ n) (e ⟨f, h⟩)))

theorem core_arithmetic_le_lem_4930 {d : Derivation K L L} (d0 : d ≠ 0) {τ u : L} (hτ : x.nat_deg_exists_lem τ = 1) (hu : x.nat_deg_exists_lem u = 1) :
    x.1 (d τ / d u) ≤ 1 ∧ x.ev (d τ / d u) = x.ev (τ / u) := by
  obtain ⟨u0, norm_sum_le_lem_4⟩ := schemes_curves_ne_zero_lem_108 x hu
  obtain ⟨du, h_step_hyp_51568⟩ := schemes_curves_ne_zero_lem_194 d0 x hu
  have abelianHeightsDef_260 : x.1 (τ / u) ≤ 1 := by
    rw [map_div₀, (schemes_curves_ne_zero_lem_108 x hτ).2, norm_sum_le_lem_4]
    exact div_self_le_one _
  have e : d τ / d u = τ / u + u * (d (τ / u) / d u) := by
    have : d τ = d (τ / u * u) := by rw [div_mul_cancel₀ _ u0]
    rw [this, Derivation.leibniz, smul_eq_mul, smul_eq_mul, add_div, mul_div_cancel_right₀ _ du, mul_div_assoc]
  have s : x.1 (u * (d (τ / u) / d u)) < 1 := by
    rw [map_mul]
    refine mul_lt_one_of_lt_of_le ((x.val_lt_lem_2 u0).1 (by omega)) ?_
    rw [map_div₀, div_le_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 du)), h_step_hyp_51568]
    exact schemes_curves_le_lem_428 d x abelianHeightsDef_260
  rw [e, x.matrix_linear_eq_lem_3936 abelianHeightsDef_260 s.le, (x.artin_galois_iff_lem_356 s.le).2 s, add_zero]
  exact ⟨x.1.map_add_le abelianHeightsDef_260 s.le, rfl⟩

theorem core_arithmetic_eq_of_log_prime_lem {n : ℕ} {A : Fin n → L} {a : Fin n → K} (h : IsPrimeExistsPred196 x.1.valuationSubring A a) {i : Fin n}
    (hi : ∀ i', x.1.valuationSubring.valuation (A i') ≤ x.1.valuationSubring.valuation (A i)) :
    ∃ μ, x.1 (μ * A i) = 1 ∧ ∀ i', x.1 (μ * A i') ≤ 1 ∧ x.ev (μ * A i') = a i' := by
  obtain ⟨a0, μ, hμ⟩ := h
  have q := x.1.isEquiv_valuation_valuationSubring
  have k : ∀ i', x.1 (μ * A i') ≤ 1 ∧ x.ev (μ * A i') = a i' := fun i' =>
    have := q.lt_one_iff_lt_one.2 (hμ i')
    ⟨artin_galois_le_lem_1170 x this, x.mvpoly_poly_eq_lem_994 this⟩
  obtain ⟨i', h'⟩ := Function.ne_iff.1 a0
  refine ⟨μ, le_antisymm (k i).1 ?_, k⟩
  have : 1 ≤ x.1 (μ * A i') := not_lt.1 fun c => h' ((k i').2.symm.trans ((x.artin_galois_iff_lem_356 c.le).2 c))
  refine this.trans ?_
  rw [map_mul, map_mul]
  exact mul_le_mul' le_rfl ((q _ _).2 (hi i'))

end CoreArithmeticNs2074
open CoreArithmeticNs2074

theorem core_arithmetic_eq_lem_25600 (_h : WittSubspaceStruct318) : MatrixLinearNs2012.IsValExistsPred62 := by
  intro K L _ _ _ _ _ _ Φ d S x τ a b hτ ⟨t0, i₀, j₀, hi, hj, e⟩ mvpoly_poly_tot_deg_exists_lem_18 IsCoreArithmeticEqPred2272
  obtain ⟨μ, μ1, hμ⟩ := core_arithmetic_eq_of_log_prime_lem x mvpoly_poly_tot_deg_exists_lem_18 hi
  obtain ⟨ν, val_fld_3136, hν⟩ := core_arithmetic_eq_of_log_prime_lem x IsCoreArithmeticEqPred2272 hj
  have d0 : d ≠ 0 := fun c => t0 (by simp [c])
  have h_lt_hyp_206 : ν ≠ 0 := fun c => by simp [c] at val_fld_3136
  rw [← map_pow, ← map_mul] at e
  have e' := x.1.isEquiv_valuation_valuationSubring.eq_iff.2 e
  have one : x.1 (d τ ^ Φ.k * μ / ν) = 1 := by
    have : x.1 (d τ ^ Φ.k * μ / ν) * x.1 (ν * S.B j₀) = 1 := by
      rw [← map_mul, ← mul_assoc, div_mul_cancel₀ _ h_lt_hyp_206, mul_right_comm, map_mul, ← e', ← map_mul, mul_comm, μ1]
    rwa [val_fld_3136, mul_one] at this
  refine ⟨x.ev (d τ ^ Φ.k * μ / ν), fun c => ((x.artin_galois_iff_lem_356 one.le).1 c).ne one, ?_⟩
  rintro u β hu ⟨i, a0, submoduleDef_50⟩
  refine ⟨i, fun j => ⟨_, (submoduleDef_50 j).2, ?_⟩⟩
  obtain ⟨r, coreArithmeticDef_1504⟩ := core_arithmetic_le_lem_4930 x d0 hτ hu
  have du := (schemes_curves_ne_zero_lem_194 d0 x hu).1
  have p1 : x.1 (d u ^ Φ.k * S.B j / S.A i * (μ * S.A i)) ≤ 1 := by
    rw [map_mul]; exact mul_le_one' (submoduleDef_50 j).1 (hμ i).1
  have p2 : x.1 ((d τ / d u) ^ Φ.k) ≤ 1 := by rw [map_pow]; exact pow_le_one' r _
  rw [← (hν j).2, ← (hμ i).2, ← coreArithmeticDef_1504, ← polynomial_rings_eq_of_mvpoly_poly_lem_644 x r, ← x.matrix_linear_prop_lem_644 one.le (hν j).1, ← x.matrix_linear_prop_lem_644 (submoduleDef_50 j).1 (hμ i).1,
    ← x.matrix_linear_prop_lem_644 p1 p2]
  congr 1
  rw [div_pow]
  field_simp

end Arithmetic2.CoreArithmeticNs50.MatrixLinearNs2012
