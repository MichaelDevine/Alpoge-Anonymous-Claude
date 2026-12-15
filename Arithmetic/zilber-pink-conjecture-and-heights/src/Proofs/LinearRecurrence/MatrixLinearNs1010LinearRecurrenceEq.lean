import Proofs.MatrixLinear.MPolynomialRingsEq
import Proofs.MatrixLinear.MatrixLinearNs1010MvpolyPolyCard

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura.MatrixLinearNs1010
open Matrix Polynomial PureShimura.CoreArithmeticNs1734 PureShimura.CoreArithmeticNs1734.K PureShimura.CoreArithmeticNs1734.H Complex
open CoreArithmeticNs3762 (ArtinGaloisNs3002 mvpoly_poly_eq_lem_4 coeff_deg_sum_mem_lem CoreArithmeticNs226)
variable {D : PolynomialRingsNs280} {c : IsPolynomialRingsEqPred490 D.n ℝ} {𝔱 : MatrixLinearNs1520 D.n} {δ : CoreArithmeticNs1920 D.n ℚ}
theorem linear_recurrence_eq_lem_860 {ℱ : ℕ → ℕ} (diffOnDiffProdDef : PureShimuraBounds.PolynomialRingsNs712 ℱ) (artinGaloisDef_260 : TensorLiouvilleNs180.IsDetSeparableNormNeZeroPred2) (sp : PureShimuraBounds.MatrixLinearNs1292.IsLinIndepExistsPred20 ℱ) (cont_eq_zero_lem : PureShimuraBounds.MatrixLinearNs1292.IsTendstoEventuallyPred2 ℱ) (sep : PureShimuraBounds.MatrixLinearNs1292.IsPolyCoeffNatDegNeZeroPred8 ℱ) : PureShimuraBounds.M.IsArtinGaloisExistsPred476 (PureShimuraBounds.IsCombinatoricsGraphLePred60 ℱ) := fun D c 𝔱 R combinatoricsGraphDef_40 => by
  classical
  have b := combinatoricsGraphDef_40.2.1
  have := diffOnDiffProdDef.complex_analytic_eq_lem_4 combinatoricsGraphDef_40.1.1
  have := combinatoricsGraphDef_40.1.2.1.1
  obtain ⟨δ₀, ⟨⟨h1, h2, h3⟩, -, s, -⟩, sq, t, P, hP⟩ := sep D 𝔱 c R ⟨combinatoricsGraphDef_40.1.1, combinatoricsGraphDef_40.1.2.1⟩ (combinatoricsGraphDef_40.matrix_linear_eq_lem_1684 sp).2.2.1 ⟨b.1, fun a =>
    (b.2.1 a).trans (forall₂_congr fun a' _ => by rw [L.matrix_eq_lem_1910, neg_eq_zero])⟩
  have f₀ := matrix_linear_eq_zero_lem_1428 b.1.2.2 h3
  have mvpoly_poly_coeff_le_lem_128 := b.1.1
  have i := mul_nonsing_inv _ h2.isUnit
  have h4 := (artinGaloisDef_260 D c b.1.1 δ₀⁻¹ (L.MatrixLinearNs2814.core_arithmetic_eq_lem_90 h1.1 i) (isUnit_nonsing_inv_det _ h2.isUnit).ne_zero (matrix_linear_eq_zero_lem_1428 b.1.2.2 fun a m => by
    rw [← h3 a m, mulVec_mulVec, mul_eq_one_comm.1 i, one_mulVec, h3 a m])).1.2.2
  have al : ∀ b ∈ combinatorics_graph_eq_zero_of_mvpoly_poly_lem δ₀, PureShimuraBounds.PolynomialRingsNs410 (ℱ (ℱ R)) b := fun b m => by
    have e : Polynomial.aeval b δ₀.charpoly = 0 := aeval_eq_zero_of_dvd_aeval_eq_zero δ₀.minpoly_dvd_charpoly (linear_recurrence_iff_lem_60.1 m)
    rw [aeval_def, ← eval_map, ← Matrix.charpoly_map, eval_charpoly] at e
    obtain ⟨x, x0, e⟩ := exists_mulVec_eq_zero_iff.2 e
    refine (cont_eq_zero_lem _ (Fin D.n) (show 65536 ≤ ℱ R by omega) ((Fintype.card_fin _).trans_le (by omega))).2 (δ₀.map (algebraMap ℚ ℂ)) b x
      (fun i j => PureShimuraBounds.M.poly_coeff_nat_deg_eq_lem (sq i j)) x0 ?_
    rw [sub_mulVec, sub_eq_zero] at e
    rw [← e]; ext; simp [mulVec_diagonal]
  have hN : ∀ p (v : CoreArithmeticNs226 p), p.Prime → ¬ p ∣ Nat.factorial (ℱ (ℱ (ℱ R))) → ∀ t ∈ combinatorics_graph_eq_zero_of_mvpoly_poly_lem δ₀ ∪ Finset.image₂ (fun x y => (x - y)⁻¹) (combinatorics_graph_eq_zero_of_mvpoly_poly_lem δ₀) (combinatorics_graph_eq_zero_of_mvpoly_poly_lem δ₀), t ∈ v.V :=
    fun p v hp n => have l := not_le.1 (mt hp.dvd_factorial.2 n)
      Finset.forall_mem_union.2 ⟨fun t m => PureShimuraBounds.M.prime_le_lem_86 (PureShimuraBounds.M.matrix_linear_mem_lem_848 (al t m)) hp v, Finset.forall_mem_image₂.2 fun x m y m' =>
        PureShimuraBounds.M.prime_le_lem_86 (PureShimuraBounds.M.matrix_linear_mem_lem_848 (PureShimuraBounds.PolynomialRingsNs274.poly_coeff_nat_deg_ne_zero_lem (diffOnDiffProdDef.matrix_linear_le_lem_990 (al x m) (al y m')))) hp v⟩
  have := diffOnDiffProdDef.computable_abs_exists_lem (ℱ (ℱ (ℱ R))) le_rfl
  refine ⟨Nat.factorial (ℱ (ℱ (ℱ R))), δ₀, by omega, ⟨Nat.factorial_pos _, h1, δ₀⁻¹, h4, mul_eq_one_comm.1 i, i, fun k l => ⟨PureShimuraBounds.M.combinatorics_graph_eq_lem_1642 (sq k l).up,
    PureShimuraBounds.M.combinatorics_graph_eq_lem_1642 (diffOnDiffProdDef.cont_measurable_matrix_eq_lem sq (mul_eq_one_comm.1 i) ((Fintype.card_fin _).trans_le (by omega)) (by omega) l k).up⟩⟩, f₀,
    fun p v m δ hp n ⟨⟨j, u⟩, core_arithmetic_eq_lem_20322, _, wittMvpolyPolyDef_84⟩ => ⟨matrix_linear_eq_zero_lem_1428 b.1.2.2 core_arithmetic_eq_lem_20322, fun σ E k f q => ?_⟩⟩
  obtain ⟨hS, hD⟩ := Finset.forall_mem_union.1 (hN p v hp n)
  obtain ⟨Q, rfl⟩ := t δ ⟨u.2.1, (isUnit_det_of_right_inverse (core_arithmetic_eq_lem_13728 u)).ne_zero, core_arithmetic_eq_lem_20322⟩
  have cm : ∀ t ∈ v.V, C t ∈ (mapRingHom v.V.subtype).range := fun t m => ⟨C ⟨t, m⟩, map_C _⟩
  have : ∀ r : ℂ → ℂ, ∃ R : v.V[X], R.map v.V.subtype = Lagrange.interpolate (combinatorics_graph_eq_zero_of_mvpoly_poly_lem δ₀) id fun b => if r b ∈ v.V then r b else 0 :=
    fun r => show _ ∈ (mapRingHom v.V.subtype).range from Lagrange.interpolate_apply (combinatorics_graph_eq_zero_of_mvpoly_poly_lem δ₀) id _ ▸ sum_mem fun x m =>
      mul_mem (cm _ (by split_ifs <;> simp [*])) (prod_mem fun y m' => have := Finset.mem_of_mem_erase m'
        mul_mem (cm _ (Finset.forall_mem_image₂.1 hD x m y this)) (sub_mem ⟨X, map_X _⟩ (cm _ (hS y this))))
  choose R hR using fun w : Fin 3 => this fun b => p * aeval b Q / p ^ (2 - w : ℕ)
  have it : ∀ R : v.V[X], v.V.subtype.mapMatrix (aeval k R) * E = E * aeval (coeff_deg_sum_mem_lem δ₀) (R.map v.V.subtype) := fun R => by
    induction R using Polynomial.induction_on with
    | C a => ext; simp [algebraMap_eq_diagonal, diagonal_map, mul_comm]
    | add _ _ a a' => simp only [map_add, Polynomial.map_add, Matrix.add_mul, Matrix.mul_add, a, a']
    | monomial j a h =>
      rw [pow_succ', mul_left_comm, map_mul, map_mul, Polynomial.map_mul, map_mul (aeval (coeff_deg_sum_mem_lem δ₀)), Matrix.mul_assoc, h, map_X, aeval_X, aeval_X,
        ← Matrix.mul_assoc, ← Matrix.mul_assoc, q]
      rfl
  refine ⟨of fun a a' => aeval k (R (σ.w a)) a a', show (p : ℂ) • (E * coeff_deg_sum_mem_lem _) = v.V.subtype.mapMatrix (_ * _) * E from mulVec_injective
    (funext ((linear_recurrence_eq_of_separable_lem_2 s).ext (f := mulVecLin _) (f' := mulVecLin _) fun b m z e => funext fun a => ?_))⟩
  have p0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
  have e1 : coeff_deg_sum_mem_lem (aeval δ₀ Q) *ᵥ z = _ := linear_recurrence_eq_lem_100 e Q
  have e2 := congrFun (congrArg (· *ᵥ z) (it (R (σ.w a)))) a
  simp only [← mulVec_mulVec, linear_recurrence_eq_lem_52 (A := coeff_deg_sum_mem_lem δ₀) e, hR, coe_aeval_eq_eval, mulVec_smul, Pi.smul_apply, smul_eq_mul,
    show eval b _ = _ from Lagrange.eval_interpolate_at_node _ (Set.injOn_id _) m] at e2
  rw [mulVecLin_apply, mulVecLin_apply, smul_mulVec, ← mulVec_mulVec, e1, mulVec_smul, map_mul,
    RingHom.mapMatrix_apply, diagonal_map (map_zero _)]
  erw [← mulVec_mulVec, ← mulVec_mulVec, mulVec_diagonal]
  refine Eq.trans ?_ (congrArg (_ * ·) e2).symm
  by_cases n : (E *ᵥ z) a = 0
  · simp [n]
  obtain ⟨κ, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩ := tensorLiouvilleDef_24 mvpoly_poly_coeff_le_lem_128 f (hP ▸ linear_recurrence_eq_lem_52 (A := coeff_deg_sum_mem_lem δ₀) e P) n
  have := wittMvpolyPolyDef_84 z κ _ (fun q => n (by rw [q, mulVec_zero]; rfl)) (by
    rw [L.matrix_linear_eq_zero_lem_1314, smul_mulVec, ← linear_recurrence_eq_lem_486, mul_smul, ← linear_recurrence_eq_lem_52 (A := coeff_deg_sum_mem_lem δ₀) e P, ← hP]; rfl) e1
  have v0 := (Valuation.pos_iff v.V.valuation).2 p0
  have w := (σ.w a).2
  rw [if_pos ((v.V.valuation_le_one_iff _).1 (by
    rw [map_div₀, map_mul, map_pow, this, ← zpow_one_add₀ v0.ne', ← zpow_natCast, ← zpow_sub₀ v0.ne']
    exact zpow_le_one₀ v0 v.lt.le (by omega)))]
  simp only [Pi.smul_apply, smul_eq_mul, map_pow, map_natCast]
  field_simp
end PureShimura.MatrixLinearNs1010
