import Proofs.CoreArithmetic.CoreArithmeticNs50CoreArithmeticStruct452

noncomputable section
namespace Arithmetic2.CoreArithmeticNs50.ArtinGaloisNs1330
open ArtinGaloisNs1868.V IsLocalRing Polynomial IntermediateField Module
open scoped Classical Polynomial.Bivariate

section
variable {A B B' : Type} [CommRing A] [CommRing B] [CommRing B']

def polynomial_rings_eq_of_mvpoly_poly_lem_288 (f : A →+* B) (x y : B) : A[X][Y] →+* B := eval₂RingHom (eval₂RingHom f x) y

theorem artin_galois_eq_lem_3204 (g : B →+* B') (f : A →+* B) (x y : B) (G : A[X][Y]) :
    g (polynomial_rings_eq_of_mvpoly_poly_lem_288 f x y G) = polynomial_rings_eq_of_mvpoly_poly_lem_288 (g.comp f) (g x) (g y) G := by
  have : g.comp (polynomial_rings_eq_of_mvpoly_poly_lem_288 f x y) = polynomial_rings_eq_of_mvpoly_poly_lem_288 (g.comp f) (g x) (g y) := by ext <;> simp [polynomial_rings_eq_of_mvpoly_poly_lem_288]
  exact congr($this G)

theorem artin_galois_eq_lem_6408 (g : B →+* B') (f : A →+* B) (x y : B') (G : A[X][Y]) :
    polynomial_rings_eq_of_mvpoly_poly_lem_288 g x y (G.map (mapRingHom f)) = polynomial_rings_eq_of_mvpoly_poly_lem_288 (g.comp f) x y G := by
  have : (polynomial_rings_eq_of_mvpoly_poly_lem_288 g x y).comp (mapRingHom (mapRingHom f)) = polynomial_rings_eq_of_mvpoly_poly_lem_288 (g.comp f) x y := by ext <;> simp [polynomial_rings_eq_of_mvpoly_poly_lem_288]
  exact congr($this G)

theorem artin_galois_eq_lem_5584 [Algebra A B] (x y : B) (G : A[X][Y]) : aevalAeval x y G = polynomial_rings_eq_of_mvpoly_poly_lem_288 (algebraMap A B) x y G := by
  have : (aevalAeval x y : A[X][Y] →ₐ[A] B).toRingHom = polynomial_rings_eq_of_mvpoly_poly_lem_288 (algebraMap A B) x y := by ext <;> simp [polynomial_rings_eq_of_mvpoly_poly_lem_288]
  exact congr($this G)

theorem artin_galois_eq_lem_2608 [Algebra B B'] (f : A →+* B) (x y : B') (G : A[X][Y]) :
    aevalAeval x y (G.map (mapRingHom f)) = polynomial_rings_eq_of_mvpoly_poly_lem_288 ((algebraMap B B').comp f) x y G := by rw [artin_galois_eq_lem_5584, artin_galois_eq_lem_6408]

theorem artin_galois_eq_lem_5316 [Algebra A B] (x y : B) (G : A[X][Y]) :
    aevalAeval x y G = (G.map (aeval x : A[X] →ₐ[A] B).toRingHom).eval y := by
  rw [artin_galois_eq_lem_5584, eval_map]; rfl

theorem artin_galois_mem_lem_1020 (f : A →+* B) (S : Subring B) {x y : B} (hf : ∀ a, f a ∈ S) (hx : x ∈ S) (hy : y ∈ S) (G : A[X][Y]) :
    polynomial_rings_eq_of_mvpoly_poly_lem_288 f x y G ∈ S := by
  have := artin_galois_eq_lem_3204 S.subtype (f.codRestrict S hf) ⟨x, hx⟩ ⟨y, hy⟩ G
  exact (congrArg (· ∈ S) this).mp (Subtype.property _)

theorem convex_measure_prop_lem_20 (S : Subring A) (G : A[X][Y]) (h : ∀ i j, (G.coeff i).coeff j ∈ S) :
    ∃ G' : S[X][Y], G'.map (mapRingHom S.subtype) = G := by
  refine (mem_lifts G).1 ((lifts_iff_coeff_lifts G).2 fun i => ?_)
  exact (mem_lifts _).1 ((lifts_iff_coeff_lifts _).2 fun j => ⟨⟨_, h i j⟩, rfl⟩)

def derivCoeffDef_4 (G : A[X][Y]) : A[X][Y] := G.sum fun n a => monomial n (derivative a)

theorem poly_deriv_supp_eq_lem (G : A[X][Y]) (n : ℕ) : (derivCoeffDef_4 G).coeff n = derivative (G.coeff n) := by
  simp only [derivCoeffDef_4, sum, finsetSum_coeff, coeff_monomial, Finset.sum_ite_eq', Polynomial.mem_support_iff]
  split_ifs with h
  · rfl
  · rw [not_not.1 h, derivative_zero]

theorem deriv_eq_lem_648 (f : A →+* B) (G : A[X][Y]) : derivCoeffDef_4 (G.map (mapRingHom f)) = (derivCoeffDef_4 G).map (mapRingHom f) := by
  ext1 n; simp [poly_deriv_supp_eq_lem, derivative_map]

theorem coeff_eq_lem_902 (G H : A[X][Y]) : derivCoeffDef_4 (G * H) = derivCoeffDef_4 G * H + G * derivCoeffDef_4 H := by
  ext1 n; simp [poly_deriv_supp_eq_lem, coeff_mul, Finset.sum_add_distrib]

theorem artin_galois_eq_lem_7852 (G H : A[X][Y]) : derivCoeffDef_4 (G + H) = derivCoeffDef_4 G + derivCoeffDef_4 H := by ext1 n; simp [poly_deriv_supp_eq_lem]

theorem deriv_eq_lem_814 (G H : A[X][Y]) : derivCoeffDef_4 (G - H) = derivCoeffDef_4 G - derivCoeffDef_4 H := by ext1 n; simp [poly_deriv_supp_eq_lem]

theorem deriv_coeff_eq_zero_lem_24 (p : A[X]) : derivCoeffDef_4 (C p) = C (derivative p) := by
  ext1 n; simp only [poly_deriv_supp_eq_lem, coeff_C]; split_ifs <;> simp

theorem coeff_ne_zero_lem_30 : derivCoeffDef_4 (Y : A[X][Y]) = 0 := by
  ext1 n; simp only [poly_deriv_supp_eq_lem, coeff_X]; split_ifs <;> simp

end

theorem linear_recurrence_mem_of_coeff_val_lem {F : Type} [Field F] (U : ValuationSubring F) {p : F[X]} {z : F} (h0 : p ≠ 0) (h : ∀ i, p.coeff i ∈ U)
    (hl : p.leadingCoeff⁻¹ ∈ U) (hz : p.eval z = 0) : z ∈ U := by
  have m := monic_mul_leadingCoeff_inv h0
  obtain ⟨q, e, -, hq⟩ := lifts_and_degree_eq_and_monic (f := algebraMap U F)
    ((lifts_iff_coeff_lifts _).2 fun i => ⟨⟨_, mul_mem (h i) hl⟩, by simp⟩) m
  obtain ⟨w, rfl⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral (R := U) (K := F) (x := z)
    ⟨q, hq, by rw [← eval_map, e]; simp [hz]⟩
  exact w.2

variable {K L : Type} [Field K] [Field L] [Algebra K L] {x y : L}

theorem artin_galois_eq_lem_9018 (G : K[X][Y]) : mvpoly_poly_tot_deg_le_lem G = derivCoeffDef_4 G := rfl

def toMatrixLinearNs42 (x : L) : K[X] →+* K⟮x⟯ := (aeval (AdjoinSimple.gen K x)).toRingHom

theorem inj_eq_lem_506 (p : K[X]) : algebraMap K⟮x⟯ L (toMatrixLinearNs42 x p) = aeval x p :=
  (aeval_algebraMap_apply L (AdjoinSimple.gen K x) p).symm

theorem inj_eq_lem_490 (h : Transcendental K x) : Function.Injective (toMatrixLinearNs42 (K := K) x) := fun a b e =>
  transcendental_iff_injective.1 h (by rw [← inj_eq_lem_506, ← inj_eq_lem_506, e])

theorem artin_galois_eq_lem_4588 (G : K[X][Y]) : aeval y (G.map (toMatrixLinearNs42 x)) = aevalAeval x y G := by
  rw [artin_galois_eq_lem_5316, aeval_def, eval₂_map, eval_map]
  congr 1
  exact RingHom.ext inj_eq_lem_506

theorem polynomial_rings_eq_lem_2556 (h : K⟮x, y⟯ = ⊤) : K⟮x⟯⟮y⟯ = ⊤ :=
  restrictScalars_injective K (by rw [adjoin_simple_adjoin_simple, h, restrictScalars_top])

theorem finrank_le_lem (top : K⟮x, y⟯ = ⊤) (tr : Transcendental K x) {p : K[X][Y]} (h0 : p ≠ 0)
    (h : aevalAeval x y p = 0) : finrank K⟮x⟯ L ≤ p.natDegree := by
  have n : p.map (toMatrixLinearNs42 x) ≠ 0 := (Polynomial.map_ne_zero_iff (inj_eq_lem_490 tr)).2 h0
  have r : aeval y (p.map (toMatrixLinearNs42 x)) = 0 := by rw [artin_galois_eq_lem_4588, h]
  have i : IsIntegral K⟮x⟯ y := IsAlgebraic.isIntegral ⟨_, n, r⟩
  rw [← finrank_top', ← polynomial_rings_eq_lem_2556 top, adjoin.finrank i, ← natDegree_map_eq_of_injective (inj_eq_lem_490 tr) p]
  exact natDegree_le_natDegree (minpoly.degree_le_of_ne_zero _ _ n r)

theorem artin_galois_dvd_of_finrank_nat_deg_lem (top : K⟮x, y⟯ = ⊤) (tr : Transcendental K x) {G p : K[X][Y]} (m : G.Monic)
    (hd : G.natDegree = finrank K⟮x⟯ L) (hG : aevalAeval x y G = 0) (h : aevalAeval x y p = 0) : G ∣ p := by
  rw [← modByMonic_eq_zero_iff_dvd m]
  by_contra n
  have r : aevalAeval x y (p %ₘ G) = 0 := by
    rw [modByMonic_eq_sub_mul_div, map_sub, map_mul, h, hG]; simp
  exact (natDegree_lt_natDegree n (degree_modByMonic_lt p m)).not_ge (hd ▸ finrank_le_lem top tr n r)

theorem mvpoly_poly_tot_deg_ne_zero_lem_24 [IsAlgClosed K] [CoreArithmeticNs2252 K L] (tr : Transcendental K x) (y : L) :
    ∃ H : K[X][Y], H ≠ 0 ∧ aevalAeval x y H = 0 := by
  obtain ⟨_, _, _, _, e⟩ := artin_galois_exists_lem_874 tr
  have := separable_exists_lem_6 tr
  obtain ⟨H, h0, h⟩ := (IsFractionRing.isAlgebraic_iff K[X] K⟮x⟯ L).2 (Algebra.IsAlgebraic.isAlgebraic y)
  refine ⟨H, h0, ?_⟩
  rw [artin_galois_eq_lem_5316, eval_map, ← h, aeval_def]
  congr 1
  exact RingHom.ext fun p => (e p).symm

theorem core_arithmetic_ne_zero_lem_692 [IsAlgClosed K] [CoreArithmeticNs2252 K L] (tr : Transcendental K x) (Q : CoreArithmeticNs226 K L) (hx : Q.1 x ≤ 1) (hy : Q.1 y ≤ 1) :
    ∃ w, Q.1 w = 1 ∧ ∀ P : CoreArithmeticNs226 K L, P.1 x ≤ 1 → P.1 w ≤ 1 ∧ P.1 (w * y) ≤ 1 := by
  rcases eq_or_ne y 0 with rfl | sumDef_200
  · exact ⟨1, by simp⟩
  obtain ⟨o, ho⟩ := prime_spectrum_ideal_prop_lem (k := K) (t := x⁻¹) (fun c => tr (IsAlgebraic.inv_iff.1 c)) 0
  have ho' : 1 < o.1 x := by
    rw [map_zero, sub_zero, map_inv₀, inv_lt_one₀ ((Valuation.pos_iff _).2 (artin_galois_ne_zero_lem_768 tr))] at ho; exact ho
  obtain ⟨N, -, hN⟩ := matrix_linear_exists_of_deg_lem_2 (k := K) (F := L)
  set D : CoreArithmeticNs1746 K L := (N + (val_iff_lem_160 K y)⁻.degree) • IsConvexMeasureExistsPred2 o - (val_iff_lem_160 K y)⁻
  have hD : ∀ P : CoreArithmeticNs226 K L, P.1 x ≤ 1 → D P = - (P.nat_deg_exists_lem y)⁻ := fun P hP => by
    have : o ≠ P := fun e => ho'.not_ge (e ▸ hP)
    simp [D, this, negPart_def, supp_eq_lem_4]
  obtain ⟨w, hw, e⟩ := hN D (by simp [D]) Q
  refine ⟨w, by rw [e, hD Q hx, negPart_eq_zero.2 ((Q.val_eq_zero_lem_16 y).2 hy)]; rfl, fun P hP => ?_⟩
  have := artin_galois_iff_lem_392.1 hw P
  rw [hD P hP] at this
  refine ⟨this.trans ?_, ?_⟩
  · rw [← WithZero.exp_zero, WithZero.exp_le_exp]; simp
  · rw [map_mul, P.sum_eq_zero_lem_206 sumDef_200]
    refine (mul_le_mul_left this _).trans ?_
    rw [← WithZero.exp_add, ← WithZero.exp_zero, WithZero.exp_le_exp, negPart_def]
    omega

variable {W : ValuationSubring K} (V : Comp2 L W)

theorem artin_galois_eq_of_zmod_lem_24 (hx : x ∈ V.V) (hy : y ∈ V.V) (G : W[X][Y]) : aevalAeval x y (G.map (mapRingHom W.subtype)) ∈ V.V ∧
    V.zmodZmodDef (aevalAeval x y (G.map (mapRingHom W.subtype))) =
      aevalAeval (V.zmodZmodDef x) (V.zmodZmodDef y) (G.map (mapRingHom (residue W))) := by
  have e : aevalAeval x y (G.map (mapRingHom W.subtype)) = (polynomial_rings_eq_of_mvpoly_poly_lem_288 V.IsTensorLiouvilleEqPred10 ⟨x, hx⟩ ⟨y, hy⟩ G : V.V) := by
    rw [artin_galois_eq_lem_2608]; exact (artin_galois_eq_lem_3204 V.V.subtype V.IsTensorLiouvilleEqPred10 ⟨x, hx⟩ ⟨y, hy⟩ G).symm
  rw [e, V.core_arithmetic_eq_zero_lem_1006, artin_galois_eq_lem_3204, artin_galois_eq_lem_2608, V.core_arithmetic_eq_zero_lem_240 hx, V.core_arithmetic_eq_zero_lem_240 hy]
  exact ⟨Subtype.property _, rfl⟩

theorem artin_galois_eq_of_coeff_lem_22 (G : K[X][Y]) (h : ∀ i j, (G.coeff i).coeff j ∈ W) :
    ∃ G' : W[X][Y], G'.map (mapRingHom W.subtype) = G := convex_measure_prop_lem_20 W.toSubring G h

theorem artin_galois_mem_lem_720 {R : Subring K} {S : Subring L} (hc : ∀ a ∈ R, algebraMap K L a ∈ S) (hx : x ∈ S) (hy : y ∈ S)
    {G : K[X][Y]} (h : ∀ i j, (G.coeff i).coeff j ∈ R) : aevalAeval x y G ∈ S := by
  obtain ⟨G, rfl⟩ := convex_measure_prop_lem_20 R G h
  rw [artin_galois_eq_lem_2608]
  exact artin_galois_mem_lem_1020 _ S (fun a : R => hc a a.2) hx hy G

theorem val_le_lem_2 (P : CoreArithmeticNs226 K L) (hx : P.1 x ≤ 1) (hy : P.1 y ≤ 1) (G : K[X][Y]) : P.1 (aevalAeval x y G) ≤ 1 :=
  artin_galois_mem_lem_720 (R := ⊤) (S := P.1.valuationSubring.toSubring) (fun a _ => abs_le_lem_1042 P a) hx hy fun _ _ => trivial

theorem deriv_sum_eq_of_mvpoly_poly_lem_4 (a b : K) (p : K[X][Y]) :
    ∃ (c : K) (H H' : K[X][Y]), p = C (C c) + C (X - C a) * H + (Y - C (C b)) * H' := by
  obtain ⟨H', e'⟩ := X_sub_C_dvd_sub_C_eval (p := p) (a := C b)
  obtain ⟨H, e⟩ := X_sub_C_dvd_sub_C_eval (p := p.eval (C b)) (a := a)
  refine ⟨(p.eval (C b)).eval a, C H, H', ?_⟩
  rw [← e', ← C_mul, ← e, C_sub]; ring

theorem artin_galois_le_lem_1992 {R : Subring K} {U : ValuationSubring L} (hc : ∀ a ∈ R, algebraMap K L a ∈ U) (hx : x ∈ U) :
    tendsto_eq_lem_112 R x ≤ U.toSubring := fun y hy => by
  have le : gen R {x} ≤ U.toSubring := ideal_eventually_lem.2 ⟨hc, Set.singleton_subset_iff.2 hx⟩
  obtain ⟨p, m, hp⟩ := core_arithmetic_iff_lem_894.1 hy
  have m' := m.map (gen R {x}).subtype
  refine linear_recurrence_mem_of_coeff_val_lem U m'.ne_zero (fun i => ?_) (by rw [m'.leadingCoeff, inv_one]; exact one_mem _) (by rwa [eval_map])
  rw [coeff_map]; exact le (Subtype.property _)

theorem artin_galois_le_lem_1586 {R : Subring K} : gen R {x} ≤ tendsto_eq_lem_112 R x := fun y hy =>
  core_arithmetic_iff_lem_894.2 (isIntegral_algebraMap (x := (⟨y, hy⟩ : gen R {x})))

end Arithmetic2.CoreArithmeticNs50.ArtinGaloisNs1330
