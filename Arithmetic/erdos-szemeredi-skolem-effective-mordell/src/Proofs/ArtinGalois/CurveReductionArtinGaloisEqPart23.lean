module
public import Proofs.ArtinGalois.CurveReductionAlgebraArtinGaloisNs2758

@[expose] public section

noncomputable section

open ArtinGaloisNs1868.V ArtinGaloisNs2170 Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace Arithmetic2.CurveReduction

variable {k L : Type} [Field k] [Field L] [Algebra k L]
variable {x y : L} {G : k[X][Y]}

private theorem artin_galois_eq_lem_2492 (x : L) (p : k[X]) :
    algebraMap k⟮x⟯ L (aeval (AdjoinSimple.gen k x) p) = aeval x p := by
  rw [← aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen]

theorem artin_galois_eq_lem_234 (x y : L) (u : k[X][Y]) :
    aeval y (u.map (aeval (AdjoinSimple.gen k x) : k[X] →ₐ[k] k⟮x⟯).toRingHom) = aevalAeval x y u := by
  induction u using Polynomial.induction_on' with
  | add p q hp hq => rw [Polynomial.map_add, map_add, map_add, hp, hq]
  | monomial n a =>
    rw [Polynomial.map_monomial, aeval_monomial, ← C_mul_X_pow_eq_monomial, map_mul, map_pow,
      aevalAeval_C, aevalAeval_Y]
    exact congrArg (· * y ^ n) (artin_galois_eq_lem_2492 x a)

private theorem combinatorics_graph_prop_of_poly_coeff_lem (hG : G.Monic) (h0 : aevalAeval x y G = 0) :
    IsIntegral k⟮x⟯ y := by
  refine ⟨G.map (aeval (AdjoinSimple.gen k x) : k[X] →ₐ[k] k⟮x⟯).toRingHom, hG.map _, ?_⟩
  rw [← aeval_def, artin_galois_eq_lem_234]
  exact h0

private theorem finrank_nat_deg_abs_lt_lem (htop : adjoin k {x, y} = ⊤) : k⟮x⟯⟮y⟯ = ⊤ :=
  restrictScalars_injective k <| by
    rw [adjoin_simple_adjoin_simple, restrictScalars_top]
    exact htop

private theorem nat_deg_le_of_finrank_lem (hi : IsIntegral k⟮x⟯ y) (htop : adjoin k {x, y} = ⊤) :
    (minpoly k⟮x⟯ y).natDegree = finrank k⟮x⟯ L := by
  rw [← adjoin.finrank hi, finrank_nat_deg_abs_lt_lem htop, finrank_top']

private theorem separable_iff_lem (htop : adjoin k {x, y} = ⊤) :
    Algebra.IsSeparable k⟮x⟯ L ↔ IsSeparable k⟮x⟯ y := by
  rw [← isSeparable_adjoin_simple_iff_isSeparable,
    AlgEquiv.Algebra.isSeparable_iff ((equivOfEq (finrank_nat_deg_abs_lt_lem htop)).trans topEquiv)]

theorem ArtinGaloisNs1122.matrix_linear_eq_lem_48 (h : ArtinGaloisNs1122 x y G) : FiniteDimensional k⟮x⟯ L :=
  have := adjoin.finiteDimensional (combinatorics_graph_prop_of_poly_coeff_lem h.monic h.aeval_eq_zero)
  Module.Finite.equiv
    ((equivOfEq (finrank_nat_deg_abs_lt_lem h.artin_galois_eq_lem_5068)).trans topEquiv).toLinearEquiv

theorem ArtinGaloisNs1122.nat_deg_lt_lem (h : ArtinGaloisNs1122 x y G) : 0 < G.natDegree := by
  have := h.matrix_linear_eq_lem_48
  rw [h.natDegree_eq]
  exact Module.finrank_pos

theorem ArtinGaloisNs1122.artin_galois_eq_lem_5842 (h : ArtinGaloisNs1122 x y G) : k⟮x⟯⟮y⟯ = ⊤ :=
  finrank_nat_deg_abs_lt_lem h.artin_galois_eq_lem_5068

theorem ArtinGaloisNs1122.matrix_linear_eq_of_lin_indep_nat_deg_lem (h : ArtinGaloisNs1122 x y G) :
    minpoly k⟮x⟯ y = G.map (aeval (AdjoinSimple.gen k x) : k[X] →ₐ[k] k⟮x⟯).toRingHom := by
  have hi := combinatorics_graph_prop_of_poly_coeff_lem h.monic h.aeval_eq_zero
  refine (eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hi) (h.monic.map _)
    (minpoly.dvd _ _ ?_) ?_).symm
  · rw [artin_galois_eq_lem_234]
    exact h.aeval_eq_zero
  · rw [h.monic.natDegree_map, h.natDegree_eq, nat_deg_le_of_finrank_lem hi h.artin_galois_eq_lem_5068]

theorem ArtinGaloisNs1122.combinatorics_graph_prop_of_finrank_sum_lem (h : ArtinGaloisNs1122 x y G) :
    ∃ pb : PowerBasis k⟮x⟯ L, pb.gen = y ∧ pb.dim = G.natDegree := by
  refine ⟨(adjoin.powerBasis (combinatorics_graph_prop_of_poly_coeff_lem h.monic h.aeval_eq_zero)).map
    ((equivOfEq h.artin_galois_eq_lem_5842).trans topEquiv), ?_, ?_⟩
  · simp
  · rw [PowerBasis.map_dim, adjoin.powerBasis_dim, h.matrix_linear_eq_of_lin_indep_nat_deg_lem, h.monic.natDegree_map]

theorem ArtinGaloisNs1122.artin_galois_eq_zero_of_deg_nat_deg_lem_2 (h : ArtinGaloisNs1122 x y G) {u : k[X][Y]}
    (hu : u.degree < G.natDegree) (h0 : aevalAeval x y u = 0) : u = 0 := by
  have hinj : Function.Injective (aeval (AdjoinSimple.gen k x) : k[X] →ₐ[k] k⟮x⟯) := by
    refine Function.Injective.of_comp (f := algebraMap k⟮x⟯ L) ?_
    convert transcendental_iff_injective.1 h.transcendental using 1
    ext p
    exact artin_galois_eq_lem_2492 x p
  have hm : u.map (aeval (AdjoinSimple.gen k x) : k[X] →ₐ[k] k⟮x⟯).toRingHom = 0 := by
    by_contra coeff_ne_zero_of_val_lem
    have h1 := minpoly.degree_le_of_ne_zero k⟮x⟯ y coeff_ne_zero_of_val_lem (by rw [artin_galois_eq_lem_234]; exact h0)
    rw [h.matrix_linear_eq_of_lin_indep_nat_deg_lem, degree_map_eq_of_injective hinj, degree_map_eq_of_injective hinj] at h1
    exact absurd ((degree_eq_natDegree h.monic.ne_zero).symm.trans_le h1) (not_le.2 hu)
  exact Polynomial.map_injective _ hinj (by rw [hm, Polynomial.map_zero])

theorem ArtinGaloisNs1122.polynomial_rings_iff_lem_186 (h : ArtinGaloisNs1122 x y G) {u : k[X][Y]} :
    aevalAeval x y u = 0 ↔ G ∣ u := by
  refine ⟨fun h0 => (modByMonic_eq_zero_iff_dvd h.monic).1 (h.artin_galois_eq_zero_of_deg_nat_deg_lem_2 ?_ ?_), ?_⟩
  · exact (degree_modByMonic_lt u h.monic).trans_eq (degree_eq_natDegree h.monic.ne_zero)
  · have := congrArg (aevalAeval x y) (modByMonic_add_div u G)
    rwa [map_add, map_mul, h.aeval_eq_zero, zero_mul, add_zero, h0] at this
  · rintro ⟨w, rfl⟩
    rw [map_mul, h.aeval_eq_zero, zero_mul]

theorem ArtinGaloisNs1122.convex_measure_mem_lem_14 {G' : k[X][Y]} (h : ArtinGaloisNs1122 x y G) (h' : ArtinGaloisNs1122 x y G') :
    G = G' :=
  eq_of_monic_of_associated h.monic h'.monic <| associated_of_dvd_dvd
    (h.polynomial_rings_iff_lem_186.1 h'.aeval_eq_zero) (h'.polynomial_rings_iff_lem_186.1 h.aeval_eq_zero)

theorem artin_galois_prop_of_irred_lem_2 (hx : Transcendental k x) (hG : G.Monic)
    (h0 : aevalAeval x y G = 0) (htop : adjoin k {x, y} = ⊤)
    (hirr : Irreducible (G.map (algebraMap k[X] (RatFunc k)))) : ArtinGaloisNs1122 x y G := by
  have mvpoly_poly_coeff_eq_lem_106 : G.map (aeval (AdjoinSimple.gen k x) : k[X] →ₐ[k] k⟮x⟯).toRingHom =
      mapEquiv (RatFunc.algEquivOfTranscendental x hx).toRingEquiv
        (G.map (algebraMap k[X] (RatFunc k))) := by
    rw [mapEquiv_apply, Polynomial.map_map]
    congr 1
    refine RingHom.ext fun p => ?_
    simp
  have hi : Irreducible (G.map (aeval (AdjoinSimple.gen k x) : k[X] →ₐ[k] k⟮x⟯).toRingHom) := by
    rw [mvpoly_poly_coeff_eq_lem_106]
    exact (MulEquiv.irreducible_iff (mapEquiv _).toMulEquiv).2 hirr
  have hm := minpoly.eq_of_irreducible_of_monic hi (by rw [artin_galois_eq_lem_234]; exact h0) (hG.map _)
  refine ⟨hx, hG, h0, htop, ?_⟩
  rw [← nat_deg_le_of_finrank_lem (combinatorics_graph_prop_of_poly_coeff_lem hG h0) htop, ← hm, hG.natDegree_map]

theorem ArtinGaloisNs1122.deriv_iff_lem_8 (h : ArtinGaloisNs1122 x y G) :
    aevalAeval x y (derivative G) ≠ 0 ↔ IsDerivCoeffExistsPred2 k x := by
  have hi := combinatorics_graph_prop_of_poly_coeff_lem h.monic h.aeval_eq_zero
  rw [IsDerivCoeffExistsPred2, and_iff_right h.transcendental, separable_iff_lem h.artin_galois_eq_lem_5068,
    ← artin_galois_eq_lem_234, ← derivative_map, ← h.matrix_linear_eq_of_lin_indep_nat_deg_lem]
  refine ⟨fun hd => (separable_iff_derivative_ne_zero (minpoly.irreducible hi)).2 ?_,
    fun hs => hs.aeval_derivative_ne_zero (minpoly.aeval _ _)⟩
  rintro hz
  exact hd (by rw [hz, map_zero])

theorem artin_galois_prop_of_finrank_lem_14 (hx : Transcendental k x) (htop : adjoin k {x, y} = ⊤)
    (hn : (finrank k⟮x⟯ L : k) ≠ 0) : IsDerivCoeffExistsPred2 k x := by
  have hpos : 0 < finrank k⟮x⟯ L := Nat.pos_of_ne_zero (by rintro h; simp [h] at hn)
  have := Module.finite_of_finrank_pos hpos
  have hi : IsIntegral k⟮x⟯ y := .of_finite k⟮x⟯ y
  have IsPolyCoeffNatDegLePred6 := nat_deg_le_of_finrank_lem hi htop
  refine ⟨hx, (separable_iff_lem htop).2 <|
    (separable_iff_derivative_ne_zero (minpoly.irreducible hi)).2 fun hd => hn ?_⟩
  rw [← IsPolyCoeffNatDegLePred6] at hpos ⊢
  have := congrArg (coeff · ((minpoly k⟮x⟯ y).natDegree - 1)) hd
  simp only [coeff_derivative, Nat.sub_add_cancel hpos, (minpoly.monic hi).coeff_natDegree, one_mul,
    coeff_zero] at this
  rw [Nat.cast_pred hpos, sub_add_cancel, ← map_natCast (algebraMap k k⟮x⟯)] at this
  exact (map_eq_zero_iff _ (algebraMap k k⟮x⟯).injective).1 this

private theorem artin_galois_eq_lem_3202 (x y : L) (u : k[X][Y]) :
    u.eval₂ (aeval x).toRingHom y = aevalAeval x y u := by
  induction u using Polynomial.induction_on' with
  | add p q hp hq => rw [eval₂_add, map_add, hp, hq]
  | monomial n a =>
    rw [eval₂_monomial, ← C_mul_X_pow_eq_monomial, map_mul, map_pow, aevalAeval_C, aevalAeval_Y]
    rfl

private theorem artin_galois_eq_zero_lem_432 (P : CoreArithmeticNs226 k L) (a : k) : P.1 (algebraMap k L a) ≤ 1 := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  · exact (P.2.2 a ha).le

private theorem val_le_of_mvpoly_poly_lem_2 (P : CoreArithmeticNs226 k L) (hx : P.1 x ≤ 1) (p : k[X]) :
    P.1 (aeval x p) ≤ 1 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact P.1.map_add_le hp hq
  | monomial n c =>
    rw [aeval_monomial, map_mul, map_pow]
    exact mul_le_one' (artin_galois_eq_zero_lem_432 P c) (pow_le_one' hx n)

theorem artin_galois_le_lem_358 (P : CoreArithmeticNs226 k L) (hx : P.1 x ≤ 1) (hy : P.1 y ≤ 1) (u : k[X][Y]) :
    P.1 (aevalAeval x y u) ≤ 1 := by
  induction u using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact P.1.map_add_le hp hq
  | monomial n p =>
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, aevalAeval_C, aevalAeval_Y, map_mul, map_pow]
    exact mul_le_one' (val_le_of_mvpoly_poly_lem_2 P hx p) (pow_le_one' hy n)

theorem artin_galois_le_lem_34 (P : CoreArithmeticNs226 k L) (hG : G.Monic) (h0 : aevalAeval x y G = 0)
    (hx : P.1 x ≤ 1) : P.1 y ≤ 1 := by
  let f := (aeval x).toRingHom.codRestrict P.1.integer fun p => val_le_of_mvpoly_poly_lem_2 P hx p
  have hf : (algebraMap P.1.integer L).comp f = (aeval x).toRingHom := RingHom.ext fun _ => rfl
  refine (Valuation.integer.integers P.1).mem_of_integral ⟨G.map f, hG.map f, ?_⟩
  rw [eval₂_map, hf, artin_galois_eq_lem_3202]
  exact h0

private theorem artin_galois_lt_lem_602 (P : CoreArithmeticNs226 k L) {z w : L} {a b : k}
    (hz : P.1 (z - algebraMap k L a) < 1) (hw : P.1 (w - algebraMap k L b) < 1) :
    P.1 (z * w - algebraMap k L (a * b)) < 1 := by
  have e : z * w - algebraMap k L (a * b) = (z - algebraMap k L a) * (w - algebraMap k L b) +
      algebraMap k L a * (w - algebraMap k L b) + algebraMap k L b * (z - algebraMap k L a) := by
    rw [map_mul]
    ring
  rw [e]
  refine P.1.map_add_lt (P.1.map_add_lt ?_ ?_) ?_ <;> rw [map_mul]
  · exact (mul_le_of_le_one_left' hz.le).trans_lt hw
  · exact (mul_le_of_le_one_left' (artin_galois_eq_zero_lem_432 P a)).trans_lt hw
  · exact (mul_le_of_le_one_left' (artin_galois_eq_zero_lem_432 P b)).trans_lt hz

private theorem artin_galois_lt_lem_306 (P : CoreArithmeticNs226 k L) {z : L} {a : k}
    (hz : P.1 (z - algebraMap k L a) < 1) (n : ℕ) : P.1 (z ^ n - algebraMap k L (a ^ n)) < 1 := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, pow_succ]; exact artin_galois_lt_lem_602 P ih hz

theorem artin_galois_lt_lem_728 (P : CoreArithmeticNs226 k L) {a b : k} (hx : P.1 (x - algebraMap k L a) < 1)
    (hy : P.1 (y - algebraMap k L b) < 1) (u : k[X][Y]) :
    P.1 (aevalAeval x y u - algebraMap k L (u.evalEval a b)) < 1 := by
  have hX : ∀ p : k[X], P.1 (aeval x p - algebraMap k L (p.eval a)) < 1 := fun p => by
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add, eval_add, map_add, add_sub_add_comm]; exact P.1.map_add_lt hp hq
    | monomial n c =>
      rw [aeval_monomial, eval_monomial]
      exact artin_galois_lt_lem_602 P (by simp) (artin_galois_lt_lem_306 P hx n)
  induction u using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, evalEval_add, map_add, add_sub_add_comm]
    exact P.1.map_add_lt hp hq
  | monomial n p =>
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, aevalAeval_C, aevalAeval_Y, evalEval_mul,
      evalEval_pow, evalEval_C, evalEval_X]
    exact artin_galois_lt_lem_602 P (hX p) (artin_galois_lt_lem_306 P hy n)

end Arithmetic2.CurveReduction
