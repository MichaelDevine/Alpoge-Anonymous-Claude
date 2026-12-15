import Proofs.PolynomialRings.PolynomialRingsNs1194AbelianHeightsEq
import Proofs.CoreArithmetic.PolynomialRingsNs736MatrixLe198
import Proofs.PolynomialRings.MatrixLinearNs1644MatrixLinearLe
import Proofs.MatrixLinear.MatrixLinearNs2118PolyEqMvpoly
import Proofs.CoreArithmetic.PMatrixLinearLe

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace PureShimuraBounds.PolynomialRingsNs1194
open Matrix MvPolynomial PureShimura PureShimura.PolynomialRingsNs280 PolynomialRingsNs120 Filter Topology K

open Finsupp in
theorem polynomial_rings_prop_of_mvpoly_poly_lem_966 {σ : Type} {b c R : ℕ} {ζ : ℂ}
    (q : ∀ z : ℂ, PolynomialRingsNs410 b z → ∃ q : Polynomial ℚ, q.natDegree ≤ c ∧ (∀ i, PolynomialRingsNs410 c (q.coeff i)) ∧ Polynomial.aeval ζ q = z)
    (l : c + b ≤ R) (l' : c.factorial * c ≤ R) {G : MvPolynomial σ ℂ} (h : PolynomialRingsNs8 b G) : PolynomialRingsNs1074 ![ζ] R ((c.factorial : ℂ) • G) := by
  choose Q witt_subspace_eq_lem_336 core_arithmetic_exists_lem_182 matrix_linear_ne_zero_lem_334 using fun m => q _ (h.2 m)
  choose w abelianHeightsDef_260 complexAnalyticDef_38 using fun t : (σ →₀ ℕ) × ℕ => MatrixLinearNs1644.mvpoly_poly_card_le_lem_2 CoreArithmeticNs186.norm_le_lem_130 (core_arithmetic_exists_lem_182 t.1 t.2)
  refine ⟨∑ t ∈ G.support ×ˢ Finset.range (c + 1), monomial (Finsupp.single (.inl 0) t.2 + mapDomain .inr t.1) (w t),
    MatrixLinearNs1644.card_sum_prod_exists_lem (fun t t' e => ?_) (fun t u => ?_) fun t => (abelianHeightsDef_260 t).trans (Nat.cast_le.2 l'), ?_⟩
  · have n : ∀ m : σ →₀ ℕ, mapDomain Sum.inr m (.inl (0 : Fin 1)) = 0 := fun m => mapDomain_notin_range _ _ (by simp)
    have e2 : t.2 = t'.2 := by simpa [n] using DFunLike.congr_fun e (.inl 0)
    simp only [e2, add_right_inj] at e
    exact Prod.ext (mapDomain_injective Sum.inr_injective e) e2
  · rw [sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), sum_single_index rfl, sum_mapDomain_index_inj Sum.inr_injective]
    exact (add_le_add (Finset.mem_range_succ_iff.1 (Finset.mem_product.1 u).2)
      ((le_totalDegree (Finset.mem_product.1 u).1).trans h.1)).trans l
  rw [map_sum, Finset.sum_product]
  refine ((congrArg _ G.as_sum).trans Finset.smul_sum).trans (Finset.sum_congr rfl fun m _ => ?_)
  rw [smul_monomial, ← matrix_linear_ne_zero_lem_334 m, Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le (witt_subspace_eq_lem_336 m)), Finset.smul_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [aeval_monomial, prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _), prod_single_index (by exact pow_zero _),
    prod_mapDomain_index_inj Sum.inr_injective, eq_intCast, ← map_intCast (C : ℂ →+* MvPolynomial σ ℂ), complexAnalyticDef_38, monomial_eq,
    smul_eq_mul, Rat.smul_def, ← mul_assoc, C_mul, C_pow, mul_assoc]
  rfl
theorem polynomial_rings_eq_lem_6702 : IsMvpolyPolyExistsPred136 := fun R B => by
  obtain ⟨-, -, ζ, z, -, -, q, -⟩ := CoreArithmeticNs186.polynomialRingsDef_528 R {z | PolynomialRingsNs410 R z} B fun _ h => h
  have k := fun r (P : MvPolynomial (Fin r) ℂ) => polynomial_rings_prop_of_mvpoly_poly_lem_966 (G := P) q (ArtinGaloisNs2270.ad B le_rfl (ArtinGaloisNs2270.IsIdealAbsExistsPred le_rfl)) (R := A 2 R) (by
    obtain ⟨c, e⟩ := Nat.exists_eq_add_of_le' (ArtinGaloisNs2270.IsAbelianHeightsLePred24 (j := 1) B (by decide : 2 ≤ 65536))
    refine le_trans ?_ (ArtinGaloisNs2270.tensorPower B le_rfl le_rfl)
    rw [e, pow_succ]
    refine Nat.mul_le_mul_right _ ?_
    clear e
    induction c with
    | zero => decide
    | succ c h => rw [Nat.factorial_succ, pow_succ']; exact Nat.mul_le_mul_left _ (h.trans (Nat.pow_le_pow_left (by omega) _)))
  refine ⟨ζ, _, z, Nat.factorial_pos _, ArtinGaloisNs2270.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 B le_rfl, k, fun r S d p m p' e => d () p () p' (fun P Q u v => ?_) m⟩
  have f := fun {P} => MatrixLinearNs1644.coeff_tot_deg_eq_of_mvpoly_poly_lem_12 (K := ℂ) (P := P) (f := (Prod.fst : Fin r × Unit → _)) (le_trans (by decide) B) Prod.fst_injective
  have := e _ (abelian_heights_eq_lem_1156 (polynomial_rings_eq_lem_4628 (k r _ (f u)) (k r _ (f v))) (ArtinGaloisNs2270.ad B le_rfl le_rfl))
  simp only [map_sub, smul_eval, eval_rename, sub_eq_zero, mul_right_inj' (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _) : (_ : ℂ) ≠ 0)] at this
  exact this

theorem artin_galois_eq_lem_2930 (F S) : core_arithmetic_eq_lem_23200 F S := fun g nm D M R sd l b lb y ⟨cm, ay⟩ => by
  replace sd := PolynomialRingsNs736.matrix_linear_le_lem_2262 sd lb
  replace l : ConvexMeasureSitesNs M b := ⟨l.1, l.2.1, l.2.2.trans lb⟩
  have z : submoduleMatrixMatrixDef_2 (0 : CoreArithmeticNs1920 D.n ℚ) = 0 := Matrix.map_zero _ Rat.cast_zero
  have d := nm.matrixLinearDef_1292 D D 0 y M M b sd sd l l (fun _ _ => MatrixLinearNs1644.poly_coeff_eq_of_abs_lem (n := 0) (l.1.trans_le l.2.2) zero_le_one Int.cast_zero.symm) ay
    ⟨fun x => by simp, ⟨by rw [z, Matrix.mul_zero], cm.2⟩, fun x _ => by rw [z, zero_mulVec, zero_add]; exact cm.1⟩
  simp only [z, zero_mulVec, zero_add] at d
  have r := (nm.nm D M b sd l).r
  have B : ContainsSpecialLinear (F b) := sd.1.trans (J.core_arithmetic_le_lem_8 g b)
  have n := ((S.C D).base M l.1 l.2.1).1.model.ne y cm.1
  obtain ⟨i, i0⟩ := Function.ne_iff.1 n
  generalize (S.C D).θ M = θ at *
  have := CoreArithmeticNs186.core_arithmetic_eq_lem_8224.coreArithmeticDef_2880 B
  have : CoreArithmeticNs1070 (coreArithmeticDef_2880 B) ((S.C D).r M) 0 := ⟨r⟩
  have := (CoreArithmeticNs2824.convexMeasureDef_16 (s := coreArithmeticDef_2880 B) d).comp
  have e : IsArtinGaloisEqPred1512 (A 9 (F b)) fun x : V _ => x i = 1 ∧ ∃ a, IsPolynomialRingsExistsPred280 D.X θ (fun _ => θ y) (a, x) := polynomial_rings_mem_lem_620 (coreArithmeticDef_2880 B) 9
  refine ⟨n, _, inv_ne_zero i0, fun j => PolynomialRingsNs274.polynomial_rings_le_lem_1476 (((PolynomialRingsNs736.ncard_abs_exists_lem_6 (ArtinGaloisNs2270.matrix_linear_mem_of_mvpoly_poly_lem_134 B) (absDef (coreArithmeticDef_2880 B) _ 9) e (x := (θ y i)⁻¹ • θ y)
    ⟨inv_mul_cancel₀ i0, _, y, cm.1, 1, _, one_ne_zero, inv_ne_zero i0, rfl⟩).2 ((Set.countable_singleton ((θ y i)⁻¹ • θ y)).mono ?_)).1 (j, ()))
    (ArtinGaloisNs2270.core_arithmetic_le_lem_2860.trans_le (ArtinGaloisNs2270.core_arithmetic_le_lem_4370 g (by decide)))⟩
  rintro _ ⟨u, _, _, -, _, t, -, -, ⟨⟩⟩
  exact congrArg (· • θ y) (eq_inv_of_mul_eq_one_left u)

variable {D : PolynomialRingsNs280} {M k r : ℕ} {θ : IsPolynomialRingsEqPred490 D.n ℝ → V r}
theorem deriv_mem_lem_42 (lv : PureShimura.F.CanonicalHeights) (h : MatrixLinearNs826.ComplexAnalyticNs18 M k θ) : AbelianHeightsNs16.ConvexMeasureNs1494 D M θ k := ⟨h.2.1, fun j f => ⟨h.2.2.2.2 j f, fun ⟨P, p, e⟩ =>
  ⟨((h.1.choose_spec.1.full.choose_spec.2 j f).2 ⟨P, p, e⟩).1, fun γ a y u => by
    rw [e _ ((((lv D M).1 γ).1 a).1.2.le ⟨y, u, rfl⟩), e y u, pow_mul, ← OptimalSubvarieties.artin_galois_eq_zero_of_mvpoly_poly_lem_26 p]
    exact congrArg (eval · P) (_root_.funext fun i => (h.2.2.1 i).2 γ a y u)⟩⟩⟩
theorem deriv_eq_lem_210 (c : ComplexAnalyticNs6.ComplexAnalyticNs30 D) {f y} (m : D.ComplexAnalyticNs154 f) (u : y ∈ D.X) (p) :
    W.matrix_eq_lem_36 D (c.B.col p) f y = fderiv ℂ (fun v => f (c.pt v)) (c.cd y) (Pi.single p 1) := by
  obtain ⟨a, -, e⟩ := c.bij.2 y u
  have i : Set.InjOn (D.co D.y₀) D.X := fun x v x' v' q => (c.bij.2 x v).2.1.symm.trans ((congrArg c.pt (c.op.2.2.2.1
    ((c.bij.2 x v).2.2.trans (q.trans (c.bij.2 x' v').2.2.symm)))).trans (c.bij.2 x' v').2.1)
  rw [← (((CombinatoricsGraphNs1064.P.polynomial_rings_iff_lem_422 c).1 m).differentiableAt (c.op.1.mem_nhds a)).lineDeriv_eq_fderiv]
  refine EventuallyEq.deriv_eq (((show Tendsto (fun s : ℂ => c.cd y + s • (Pi.single p 1 : Fin c.N → ℂ)) (𝓝 0) (𝓝 (c.cd y)) from
    Continuous.tendsto' (by fun_prop) _ _ (by simp)).eventually (c.op.1.mem_nhds a)).mono fun s v => congrArg f ?_)
  obtain ⟨x, w⟩ := c.bij.1 _ v
  rw [← i.leftInvOn_invFunOn x, ← (c.bij.2 _ x).2.2, w, mulVec_add, mulVec_smul, mulVec_single_one, e]
theorem polynomial_rings_eq_lem_4204 (lv : PureShimura.F.CanonicalHeights) (wz : MatrixLinearNs806.IsMatrixLinearExistsPred20) (F S) : IsPolynomialRingsEqPred1306 F S := fun g nm wo coeff_sum_mem_lem_80 va D M R sd l c k linear_recurrence_eq_lem_486 bs => by
  have b := ((S.C D).base M l.1 l.2.1).1
  have e : c.N = W.deriv_eq_zero_lem D := (wz D M _ _ _ l.1 l.2.1 b c _ CombinatoricsGraphNs1064.P.mvpoly_poly_coeff_le_lem_62).1.trans PureShimura.MatrixLinearNs1676.MatrixLinearNs2118.norm_exists_lem_92
  have r := J.core_arithmetic_le_lem_8 g
  have h := fun β => wo D R (coeff_sum_mem_lem_80 D R sd).1 (coeff_sum_mem_lem_80 D R sd).2 (F (F R)) ((r _).trans (r _)) M k _ _ β ⟨l.1, l.2.1, l.2.2.trans ((r _).trans (r _))⟩
    ((ArtinGaloisNs2270.ad (j := 8) (sd.1.trans (r R)) (ArtinGaloisNs2270.IsIdealAbsExistsPred (linear_recurrence_eq_lem_486.trans (r R))) (ArtinGaloisNs2270.IsIdealAbsExistsPred (nm.nm D M R sd l).r)).trans (g.le _)) ⟨bs.2.2.2.1, deriv_mem_lem_42 lv bs⟩
    fun x u => va D M R sd l x (((r _).trans (r _)).trans u)
  have p := fun i y u => deriv_eq_lem_210 c (y := y) (b.artin_galois_prop_lem_1672 i).1 u
  obtain ⟨N, B, Ω, pt, cd, op, h1, h2, h3, h4⟩ := c
  obtain rfl : N = W.deriv_eq_zero_lem D := e
  obtain ⟨t, P, t0, q⟩ := h B.col ⟨mulVec_injective_iff.1 op.2.2.2.1, fun i => congrArg (·.col i) op.2.2.2.2⟩
  refine ⟨t, P, t0, fun I => ⟨(q I).1, fun m => PolynomialRingsNs274.polynomial_rings_le_lem_1476 ((q I).2.1 m) ?_, fun y u => Eq.trans (congrArg (fun A => det A ^ k)
    (congrArg of (_root_.funext fun j => congrArg _ (_root_.funext fun i => (p (I j) y u i).symm)))) ((q I).2.2 y u)⟩⟩
  exact ((J.core_arithmetic_eq_lem_8354 g).mono (J.abs_le_of_mono_lem_12 g (a := 2) (b := 99) (by decide) R)).trans (J.abs_le_of_mono_lem_12 (J.core_arithmetic_eq_lem_8354 g) (a := 2) (b := 99) (by decide) R)

end PureShimuraBounds.PolynomialRingsNs1194
