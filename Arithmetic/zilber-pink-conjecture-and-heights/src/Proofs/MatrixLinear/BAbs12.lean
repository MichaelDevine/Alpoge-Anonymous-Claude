import Proofs.LinearRecurrence.BAbsLe986
import Proofs.MatrixLinear.MatrixLinearNs2860ArtinGalois98

set_option autoImplicit false
noncomputable section
namespace PureShimura.ArtinGaloisNs896.B
open Matrix NumberField Module L CoreArithmeticNs2568.CombinatoricsGraphNs184
open PolynomialRingsNs1684 (ArtinGaloisNs2550 matrixMatrixDef_106 CoreArithmeticNs3878 ConvexMeasureSitesNs)
open E (AlgClosureLoc10 MatrixLinearNs2246 core_arithmetic_eq_lem_218 PolynomialRingsMapsNs)
open PolynomialRingsNs606 hiding CoreArithmeticNs226 GeneralPosition ConvexMeasureNs1308
open CoreArithmeticNs2568 (Val MatrixLinearNs2280 CoreArithmeticNs226 polynomialRingsDef_1212)
open CoreArithmeticNs3740 (polynomial_rings_eq_of_matrix_lem_166)
open Filter Topology
variable {n l : ℕ} [Fact l.Prime]
theorem absDef_12 {f : ℕ → ℚ_[l]} {x : ℚ_[l]} (h : ∀ j, ‖x - f j‖ ≤ ‖(l : ℚ_[l])‖ ^ j) : Tendsto f atTop (𝓝 x) :=
  tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (fun j => (norm_sub_rev _ _).trans_le (h j))
    (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) Padic.norm_p_lt_one))
theorem lin_indep_iff_of_mvpoly_poly_lem {T : ℕ → CoreArithmeticNs1920 n ℚ_[l]} {X} (h : ∀ j, ArtinGaloisNs2372 (‖(l : ℚ_[l])‖ ^ j) (X - T j)) : Tendsto T atTop (𝓝 X) :=
  tendsto_pi_nhds.2 fun a => tendsto_pi_nhds.2 fun b => absDef_12 fun j => h j a b
theorem tendsto_norm_eq_lem_2 {T : ℕ → CoreArithmeticNs1920 n ℚ_[l]} (h : ∀ i j, i ≤ j → ArtinGaloisNs2372 (‖(l : ℚ_[l])‖ ^ i) (T i - T j)) : ∃ W, ∀ i, ArtinGaloisNs2372 (‖(l : ℚ_[l])‖ ^ i) (W - T i) := by
  choose W t using fun a b => cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric (f := fun i => T i a b) _ 1 Padic.norm_p_lt_one
    fun i => by rw [dist_eq_norm, one_mul]; exact h i _ i.le_succ a b)
  exact ⟨W, fun i a b => le_of_tendsto ((t a b).sub_const _).norm (eventually_atTop.2 ⟨i, fun j e => (norm_sub_rev _ _).trans_le (h i j e a b)⟩)⟩
theorem core_arithmetic_le_lem_4662 : IsPrimeExistsPred94 := fun D C k y R σ p v r₀ γ c E e x w 𝔱 δ₀ δ core_arithmetic_ne_zero_lem_70 mk abs_exists_lem_148 l _ o => by
  have co := (Nat.coprime_primes Fact.out v.hp.1).2 o
  have lv : ∀ j, ConvexMeasureSitesNs p (3 * l ^ j) := fun j => ⟨mul_pos three_pos (pow_pos (Fact.out : l.Prime).pos j), dvd_mul_right _ _,
    ((Nat.coprime_primes Nat.prime_three v.hp.1).2 core_arithmetic_ne_zero_lem_70.ne).mul_left (co.pow_left j)⟩
  have matrixLinearDef_216 : ∀ j, ‖((3 * l ^ j : ℕ) : ℚ_[l])‖ ≤ ‖(l : ℚ_[l])‖ ^ j := fun j => (norm_le_lem_882 (dvd_mul_left _ _)).trans_eq (by simp)
  let φ : CoreArithmeticNs1920 D.n ℤ →+* CoreArithmeticNs1920 D.n ℚ_[l] := (Rat.castHom _).mapMatrix.comp (Int.castRingHom ℚ).mapMatrix
  have bi : ∀ A, MatrixLinearNs2280 (polynomialRingsDef_1212 l) 1 (φ A) := fun A i j => (congrArg norm (Rat.cast_intCast _)).trans_le (Padic.norm_int_le_one _)
  have cg : ∀ M M', ConvexMeasureSitesNs p M → ConvexMeasureSitesNs p M' → M ∣ M' → MatrixLinearNs2280 (polynomialRingsDef_1212 l) ‖(M : ℚ_[l])‖ (φ (w M).1 - φ (w M').1) := fun M M' a b d =>
    (matrix_zmod_iff_lem_18 a.1).1 ((abs_exists_lem_148.core_arithmetic_ne_zero_lem_468 M a).2 M' b d) l
  have c1 := fun i j (h : i ≤ j) => matrix_eq_lem_2668 (cg _ _ (lv i) (lv j) (mul_dvd_mul_left 3 (pow_dvd_pow l h))) (matrixLinearDef_216 i)
  obtain ⟨W, hW⟩ := tendsto_norm_eq_lem_2 c1
  obtain ⟨W', hW'⟩ := tendsto_norm_eq_lem_2 (T := fun j => φ (w (3 * l ^ j))⁻¹.1) fun i j h => by
    have := ((bi (w (3 * l ^ i))⁻¹.1).mul (matrix_eq_lem_1926 (c1 i j h)) one_pos.le (by positivity)).mul (bi (w (3 * l ^ j))⁻¹.1) (by positivity) one_pos.le
    rwa [one_mul, mul_one, neg_sub, mul_sub, sub_mul, mul_assoc, ← map_mul, ← map_mul φ _ (w _).1, Units.mul_inv, Units.inv_mul, map_one,
      mul_one, one_mul] at this
  have a := lin_indep_iff_of_mvpoly_poly_lem hW
  have g : Tendsto (fun j => φ (γ (3 * l ^ j))) atTop (𝓝 (R.ϱ l σ)) := lin_indep_iff_of_mvpoly_poly_lem fun j => matrix_eq_lem_2668 (v := polynomialRingsDef_1212 l) ((R.lim σ γ mk l).2 _ (lv j).1) (matrixLinearDef_216 j)
  have i : W * W' = 1 := tendsto_nhds_unique (a.mul (lin_indep_iff_of_mvpoly_poly_lem hW')) (tendsto_const_nhds.congr fun j => by rw [← map_mul, Units.mul_inv, map_one])
  have b : ∀ {W : CoreArithmeticNs1920 D.n ℚ_[l]} {A}, ArtinGaloisNs2372 (‖(l : ℚ_[l])‖ ^ 0) (W - φ A) → ArtinGaloisNs2372 1 W := fun {W A} h =>
    sub_add_cancel W (φ A) ▸ MatrixLinearNs2280.add (v := polynomialRingsDef_1212 l) h (bi A)
  have q := fun j => submodule_iff_lem_66.1 (norm_iff_of_prime_lem_8 ((core_arithmetic_iff_lem_334 three_pos dvd_rfl).1 ⟨_, (abs_exists_lem_148.core_arithmetic_ne_zero_lem_468 _ (lv j)).1, rfl⟩).1 l)
  have mv : ∀ {T : ℕ → CoreArithmeticNs1920 D.n ℚ_[l]} {X} (z : IsPolynomialRingsEqPred490 D.n ℚ_[l]), Tendsto T atTop (𝓝 X) → Tendsto (fun j => T j *ᵥ z) atTop (𝓝 (X *ᵥ z)) :=
    fun z h => ((continuous_id.matrix_mulVec continuous_const).tendsto _).comp h
  refine ⟨W, fun M m => ?_, ⟨⟨.of_mul_eq_one _ i, fun z => tendsto_nhds_unique (a.mul_const _) (((((matrixDef_478 D.L ℚ_[l]).continuous_of_finiteDimensional.tendsto
    _).comp (mv z a)).mul a).congr fun j => ((q j).1 z).symm)⟩, b (hW 0), inv_eq_right_inv i ▸ b (hW' 0)⟩, fun ω h => tendsto_nhds_unique
      (a.mul_const _) ((a.const_mul _).congr fun j => (q j).2 _ (sum_eq_lem_1688 (Rat.castHom ℚ_[l]) h)), sub_eq_zero.1 (tendsto_nhds_unique
        ((a.mul_const _).sub ((g.pow _).mul a)) (lin_indep_iff_of_mvpoly_poly_lem fun j => ?_)), fun z h => CoreArithmeticNs2568.MatrixLinearNs2860.submodule_le_lem_224 (K := ℚ_[l]) (P := ((R.ϱ l σ).mulVecLin ∘ₗ
          W.mulVecLin).eqLocus W.mulVecLin) (fun z h => ?_) (Submodule.subset_span ⟨z, h, rfl⟩)⟩
  · have u := lv (M.factorization l)
    have u' : ConvexMeasureSitesNs p (3 * l ^ M.factorization l * M) := ⟨mul_pos u.1 m.1, m.2.1.mul_left _, u.2.2.mul_left m.2.2⟩
    have s : ‖(l : ℚ_[l])‖ ^ M.factorization l = ‖(M : ℚ_[l])‖ := by rw [val_norm_lt_lem_2 m.1, Padic.norm_p, inv_pow]
    have := (MatrixLinearNs2280.add (v := polynomialRingsDef_1212 l) (s ▸ hW _) (matrix_eq_lem_2668 (cg _ _ u u' (dvd_mul_right _ _)) ((matrixLinearDef_216 _).trans_eq s))).add
      (matrix_eq_lem_1926 (cg _ _ m u' (dvd_mul_left _ _)))
    rwa [sub_add_sub_cancel, neg_sub, sub_add_sub_cancel] at this
  · obtain ⟨s, A, h⟩ := abs_exists_lem_148.frob.2.2.2.2.2.2.2 _ (lv j)
    have := matrix_eq_lem_1926 (matrix_eq_lem_2668 (norm_prop_of_prime_coprime_lem ⟨s, A, (congrArg _ (add_sub_cancel_right _ 1)).trans h⟩ co) (matrixLinearDef_216 j))
    rw [core_arithmetic_eq_lem_6274, add_sub_cancel_right, ← RingHom.mapMatrix_apply, map_sub, map_mul, map_pow] at this
    rw [zero_sub, ← map_pow φ, ← map_mul φ]
    exact this
  · refine (mulVec_mulVec _ _ _).trans (sub_eq_zero.1 (tendsto_nhds_unique ((mv _ (g.mul a)).sub (mv _ a))
      (tendsto_pi_nhds.2 fun s => absDef_12 fun j => le_trans (le_of_eq ?_) ((CoreArithmeticNs2568.MatrixLinearNs2860.polynomial_rings_dvd_of_mvpoly_poly_lem (abs_exists_lem_148.fix _ (lv j) z h s)).trans (matrixLinearDef_216 j)))))
    rw [Pi.zero_apply, zero_sub, norm_neg, ← map_mul, mulVec_mulVec]
    simp [φ, mulVec, dotProduct, CoreArithmeticNs2568.MatrixLinearNs2860.artinGaloisDef_98]
end PureShimura.ArtinGaloisNs896.B
