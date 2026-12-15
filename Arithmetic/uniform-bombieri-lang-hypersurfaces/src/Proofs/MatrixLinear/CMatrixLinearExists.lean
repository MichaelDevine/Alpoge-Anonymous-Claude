import Proofs.PolynomialRings.CSubmoduleAbs18
import Proofs.ArtinGalois.CArtinGaloisSurj
import Proofs.CoreArithmetic.CCoreArithmetic2272
set_option autoImplicit false

namespace UniformPoints2.CoreArithmeticNs1170.C
open Set UniformBounds.MatrixLinearNs176.CoreArithmeticNs24
open UniformBounds (ht tensor_liouville_le_lem_2)
open MatrixLinearNs2160.MatrixLinearNs718.J (IsDerivExistsPred14)
theorem matrix_linear_exists_lem_760 (lim : UniformBounds.CombinatoricsGraphNs804) (hres : UniformBounds.CoreArithmeticNs1856) (val_iff_lem_404 : UniformBounds.IsMatrixLinearExistsPred654) (val_abs_ne_zero_lem_4 : UniformBounds.IsMatrixLinearExistsPred558) (val_exists_lem_172 : UniformBounds.IsCardValIffPred) : UniformPoints2.C.IsSubmoduleValAbsExistsPred := by
  intro L S σ τ _ _ _ _ _ _ _ _ O φ u i E ε w Δ mvpoly_poly_ideal_mem_lem_34 lo cs f val_iff_lem_160 un hw f' 𝒱 I Θ y h F ι _ _ _ x matrix_linear_eq_lem_8260 uy core_arithmetic_exists_lem_50 hF
  obtain ⟨t, measurableDef_2⟩ : ∃ t : ∀ U : ValuationSubring L, U.ValueGroup, t = ht fun i => (x i : L) := ⟨_, rfl⟩
  have t0 : ∀ U, 0 < t U := fun U => measurableDef_2 ▸ one_pos.trans_le (le_max_left _ _)
  have core_arithmetic_eq_lem_9912 : ∀ (U : ValuationSubring L) j, U.valuation (x j : L) ≤ t U ^ 1 := fun U j => by
    rw [pow_one, measurableDef_2]
    exact le_max_of_le_right (Finset.le_sup (f := fun i => U.valuation (x i : L)) (Finset.mem_univ j))
  rw [← measurableDef_2]
  have core_arithmetic_le_lem_1694 : 1 < I.valuation y := by
    have := uy.2.1
    rwa [map_inv₀, inv_lt_one₀ ((Valuation.pos_iff _).2 (mt inv_eq_zero.2 uy.1))] at this
  have h_ne_zero_hyp_1596 : Θ ≠ 0 := fun e => core_arithmetic_exists_lem_50 ((congrArg φ (Subtype.ext ((congrArg (u i * ·) e).trans (mul_zero _)))).trans (map_zero φ))
  refine ⟨fun c d => ⟨⟨⟨tensor_liouville_le_lem_2 φ {g | (∀ U ∈ 𝒱, U.valuation g ≤ t U ^ d) ∧ I.valuation g ≤ I.valuation y ^ c * t I ^ d}, ?_⟩, 0,
    ⟨fun U _ => (map_zero _).trans_le zero_le, (map_zero _).trans_le zero_le⟩, map_zero φ⟩, ?_⟩,
    ⟨⟨⟨1, ⟨fun U _ => ((map_one _).trans (pow_zero _).symm).le, ((map_one _).trans (by rw [pow_zero, pow_zero, mul_one])).le⟩, map_one φ⟩,
      ⟨1, ⟨fun U _ => ((map_one _).trans (pow_zero _).symm).le, (map_one _).trans_le (core_arithmetic_le_lem_1694.le.trans_eq (by rw [pow_one, pow_zero, mul_one]))⟩, map_one φ⟩,
      fun j => ⟨x j, ⟨fun U _ => core_arithmetic_eq_lem_9912 U j, (core_arithmetic_eq_lem_9912 I j).trans_eq (by rw [pow_zero, one_mul])⟩, rfl⟩⟩, fun c d c' d' => Submodule.mul_le.2 ?_, ?_⟩,
    fun _ _ => rfl⟩
  · rintro _ _ ⟨a, p, rfl⟩ ⟨b, q, rfl⟩
    exact ⟨a + b, ⟨fun U m => U.valuation.map_add_le (p.1 U m) (q.1 U m), I.valuation.map_add_le p.2 q.2⟩, map_add φ a b⟩
  · rintro a _ ⟨b, q, rfl⟩
    obtain ⟨a', o, e⟩ := hF ⟨a, rfl⟩
    have s : ∀ U ∈ insert I 𝒱, U.valuation ((a' : L) * b) ≤ U.valuation (b : L) := fun U m => by
      rw [map_mul]
      exact mul_le_of_le_one_left' ((U.valuation_le_one_iff _).2 (o U m))
    exact ⟨a' * b, ⟨fun U m => (s U (.inr m)).trans (q.1 U m), (s I (.inl rfl)).trans q.2⟩, by rw [map_mul, e, Algebra.smul_def]⟩
  · rintro _ ⟨a, p, rfl⟩ _ ⟨b, q, rfl⟩
    exact ⟨a * b, ⟨fun U m => (map_mul U.valuation (a : L) b).trans_le ((mul_le_mul' (p.1 U m) (q.1 U m)).trans_eq (pow_add _ _ _).symm),
      (map_mul I.valuation (a : L) b).trans_le ((mul_le_mul' p.2 q.2).trans_eq (by rw [pow_add, pow_add, mul_mul_mul_comm]))⟩, map_mul φ a b⟩
  rintro v P g n r c c' d ideal_zmod_eventually_lem n0 combinatoricsGraphDef_88 γ hγ ⟨a, p, matrix_linear_eq_lem_13958⟩ ⟨b, q, artin_galois_le_lem_2990⟩
  obtain ⟨e1, e2, matrix_linear_eq_lem_9940⟩ := mvpoly_poly_exists_of_ideal_prime_lem (v := v) (fun i e => ideal_zmod_eventually_lem (Matrix.det_eq_zero_of_column_eq_zero i fun a => (congrArg (Δ a) e).trans (map_zero _)))
    γ g (MvPolynomial.aeval v P) (IsDerivExistsPred14 Δ v) core_arithmetic_exists_lem_50 r
  have sumDef_248 : ConvexMeasureNs1340 φ (u i * Θ) (φ ⟨_, h⟩) := ⟨h, rfl⟩
  have IsCoreArithmeticEqPred2272 : ConvexMeasureNs1340 φ (b : L) _ := ⟨b.2, artin_galois_le_lem_2990⟩
  obtain ⟨m, hm, am⟩ := artin_galois_prop_of_surj_lem_6 val_abs_ne_zero_lem_4 val_exists_lem_172 lim hres ε mvpoly_poly_ideal_mem_lem_34 lo cs f val_iff_lem_160 un hw f' (A := g / ∏ i, v i) (g := a) (η := b * Θ) ideal_zmod_eventually_lem n0 combinatoricsGraphDef_88 hγ
    (by rw [e1]; exact ⟨a.2, matrix_linear_eq_lem_13958⟩) (by rw [e1, ← e2, mul_left_comm]; exact IsCoreArithmeticEqPred2272.mul sumDef_248)
  have core_arithmetic_eq_lem_13686 := core_arithmetic_prop_lem_2272 lo hm sumDef_248 core_arithmetic_exists_lem_50
  rw [mul_div_mul_left _ _ un.1, matrix_linear_eq_lem_9940] at core_arithmetic_eq_lem_13686
  have artinGaloisDef_232 := matrix_linear_eq_lem_8260 I (.inl rfl)
  refine ⟨⟨_, core_arithmetic_eq_lem_13686.1⟩, ⟨fun U k => ?_, mvpoly_poly_eq_lem_1986 val_exists_lem_172 f artinGaloisDef_232.1 h_ne_zero_hyp_1596 artinGaloisDef_232.2 (am I artinGaloisDef_232.1) (mul_pos (pow_pos (one_pos.trans core_arithmetic_le_lem_1694) _) (pow_pos (t0 I) _)).ne'
    (lt_of_le_of_lt p.2 ?_)⟩, core_arithmetic_eq_lem_13686.2⟩
  · have wittSubspaceDef_592 := matrix_linear_eq_lem_8260 U (.inr k)
    exact polynomial_rings_eq_lem_4406 val_exists_lem_172 f wittSubspaceDef_592.1 h_ne_zero_hyp_1596 wittSubspaceDef_592.2 (am U wittSubspaceDef_592.1) val_iff_lem_404 n0 (pow_pos (t0 U) d).ne' ((p.1 U k).trans_eq (pow_mul' _ _ _)) ((q.1 U k).trans_eq (pow_mul' _ _ _))
  · rw [mul_pow, ← pow_mul', ← pow_mul']
    exact mul_lt_mul_of_pos_right (pow_lt_pow_right₀ core_arithmetic_le_lem_1694 (Nat.mul_lt_mul_of_pos_left c.lt_succ_self n0)) (pow_pos (t0 I) _)
end UniformPoints2.CoreArithmeticNs1170.C
