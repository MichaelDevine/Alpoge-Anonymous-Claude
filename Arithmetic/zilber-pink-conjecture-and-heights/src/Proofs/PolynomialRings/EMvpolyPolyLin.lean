import Proofs.CombinatoricsGraph.CombinatoricsGraphNs228DetMatrixSum
import Proofs.ComplexAnalytic.ComplexAnalyticNs158PolynomialRingsNs2168
import Proofs.PolynomialRings.MatrixLinearNs1156MatrixLinearExists

set_option autoImplicit false
noncomputable section
namespace PureShimura.ArtinGaloisNs2080.E
open Matrix MvPolynomial PureShimura.PolynomialRingsNs280 PureShimura.H
open MatrixLinearNs2372.CurveReduction (IsCoeffNatDegMvpolyLePred mvpolyPolyDef_146)
open PureShimura.CombinatoricsGraphNs1064.P (CoreArithmeticNs3660)

section
variable {κ S A : Type} [Fintype κ] [CommRing S] [CommRing A] (Φ Ψ : MvPolynomial κ S →+* A) {e : A}
  (hC : Φ.comp C = Ψ.comp C) (hX : ∀ i, Φ (.X i) = e * Ψ (.X i))
include hC hX
theorem mvpoly_poly_lin_indep_le_lem {P : MvPolynomial κ S} {n : ℕ} (h : P.IsHomogeneous n) : Φ P = e ^ n * Ψ P := by
  rw [map_mvPolynomial_eq_eval₂ Φ, map_mvPolynomial_eq_eval₂ Ψ, eval₂_eq', eval₂_eq', Finset.mul_sum, hC]
  refine Finset.sum_congr rfl fun d hd => ?_
  have := h (mem_support_iff.1 hd)
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)] at this
  simp only [hX, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, show ∑ i, d i = n by simpa using this]
  ring
theorem log_height_finrank_le_lem {j : ℕ} {p : Polynomial (MvPolynomial κ S)} (h : IsMvpolyPolyExistsPred160 j p) (y : A) :
    p.eval₂ Φ (e ^ j * y) = e ^ (j * p.natDegree) * p.eval₂ Ψ y := by
  rw [Polynomial.eval₂_eq_sum_range, Polynomial.eval₂_eq_sum_range, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  obtain ⟨m, l⟩ := Nat.exists_eq_add_of_le (Finset.mem_range_succ_iff.1 hi)
  rw [mvpoly_poly_lin_indep_le_lem Φ Ψ hC hX (h i), l, Nat.add_sub_cancel_left]
  ring
end

theorem top {ι : Type} [Fintype ι] {P : MvPolynomial ι ℂ} (p0 : P ≠ 0) : ∃ (n : ℕ) (Q : MvPolynomial ι ℂ), Q ≠ 0 ∧
    Q.IsHomogeneous n ∧ ∀ y : ι → ℂ, (∀ s, eval (fun o => s * y o) P = 0) → eval y Q = 0 := by
  obtain ⟨n, a, b⟩ := Finset.exists_ne_zero_of_sum_ne_zero (P.sum_homogeneousComponent.trans_ne p0)
  refine ⟨n, _, b, homogeneousComponent_isHomogeneous n P, fun y h => ?_⟩
  have : ∑ i ∈ Finset.range (P.totalDegree + 1), Polynomial.monomial i (eval y (homogeneousComponent i P)) = 0 :=
    Polynomial.funext fun s => (map_sum (Polynomial.evalRingHom s) _ _).trans (by
      rw [Polynomial.eval_zero, ← h s, ← congrArg (eval fun o => s * y o) P.sum_homogeneousComponent, map_sum]
      exact Finset.sum_congr rfl fun i _ => (Polynomial.eval_monomial.trans (mul_comm _ _)).trans
        (MatrixLinearNs2372.PolynomialRingsNs244.artin_galois_le_of_mvpoly_poly_lem_74 (homogeneousComponent_isHomogeneous i P) (RingHom.id ℂ) s y).symm)
  simpa [Polynomial.coeff_monomial, Finset.mem_range_succ_iff.1 a] using congrArg (·.coeff n) this

def PolynomialRingsNs1770 (f : ℕ → ℕ) : Prop := ∃ c, ∀ q, f q ≤ (q + 2) ^ c
theorem PolynomialRingsNs1770.c (a : ℕ) : PolynomialRingsNs1770 fun _ => a := ⟨a, fun _ => (Nat.lt_pow_self (by omega)).le⟩
theorem PolynomialRingsNs1770.polynomial_rings_eq_lem_6 : PolynomialRingsNs1770 fun q => q := ⟨1, fun q => by simp⟩
variable {f g : ℕ → ℕ}
theorem PolynomialRingsNs1770.mul (h : PolynomialRingsNs1770 f) (h' : PolynomialRingsNs1770 g) : PolynomialRingsNs1770 fun q => f q * g q :=
  let ⟨a, h⟩ := h; let ⟨b, h'⟩ := h'; ⟨a + b, fun q => (Nat.mul_le_mul (h q) (h' q)).trans_eq (pow_add _ _ _).symm⟩
theorem PolynomialRingsNs1770.pow (h : PolynomialRingsNs1770 f) (k : ℕ) : PolynomialRingsNs1770 fun q => f q ^ k :=
  let ⟨a, h⟩ := h; ⟨a * k, fun q => (Nat.pow_le_pow_left (h q) k).trans_eq (pow_mul _ _ _).symm⟩
theorem PolynomialRingsNs1770.add (h : PolynomialRingsNs1770 f) (h' : PolynomialRingsNs1770 g) : PolynomialRingsNs1770 fun q => f q + g q :=
  let ⟨a, h⟩ := h
  let ⟨b, h'⟩ := h'
  ⟨a + 1 + (b + 1), fun q => by
    have k : ∀ a, (q + 2) ^ a ≤ (q + 2) ^ (a + 1) ∧ 2 ≤ (q + 2) ^ (a + 1) := fun a =>
      ⟨Nat.pow_le_pow_right (by omega) a.le_succ, le_trans (by omega) (Nat.le_self_pow a.succ_ne_zero _)⟩
    exact (add_le_add ((h q).trans (k a).1) ((h' q).trans (k b).1)).trans
      ((Nat.add_le_mul (k a).2 (k b).2).trans_eq (pow_add _ _ _).symm)⟩

theorem ExpStruct28 : IsPolynomialRingsEqPred182 := fun ch _ core_arithmetic_le_lem_6338 matrixLinearDef_510 h_step_hyp_5834 cn mvpoly_poly_eq_lem_92 poly_deriv_ne_zero_lem_10 cos sym mvpoly_poly_le_lem_86 matrixDetDef_42 D C c k wt ζ z y convexMeasureDef_860 cm => by
  classical
  obtain ⟨A, _, _, R, τ, e, K, c₀, t, dom, loc, e0, fd, MatrixLinearSizeNs, tt, ⟨I, hI⟩, sz⟩ := matrixDetDef_42 D C c k wt ζ z y convexMeasureDef_860 cm
  replace mvpoly_poly_le_lem_86 := fun q α (h : complexAnalyticDef_62 D q α) => mvpoly_poly_le_lem_86 D C c k wt α h.1.1
  obtain ⟨j, hj⟩ : ∃ j, (c.N + 1) * k + 1 = j := ⟨_, rfl⟩
  simp only [hj] at sz mvpoly_poly_le_lem_86 ⊢
  generalize matrix_det_ne_zero_of_lin_indep_lem_4 C c k = β at sz mvpoly_poly_le_lem_86 ⊢
  have polynomial_rings_iff_lem_218 : ∀ i, D.ArtinGaloisNs1316 3 (k * 1) (mvpolyPolyDef_720 C i) := fun i => (wt.2 1 _).2 ⟨.X i, isHomogeneous_X _ i, fun x _ => (eval_X (f := C.θ 3 x) i).symm⟩
  let ev : IsPolynomialRingsEqPred490 D.n ℝ → CoreArithmeticNs3660 D →+* ℂ := fun x => (Pi.evalRingHom (fun _ => ℂ) x).comp (CoreArithmeticNs3660 D).val.toRingHom
  have absMeasurableDef : ∀ {κ : Type} (u : κ → Fin (C.r 3)) x, (ev x).comp (aeval (t ∘ u) : MvPolynomial κ ℂ →ₐ[ℂ] _).toRingHom =
      eval fun o => C.θ 3 x (u o) := fun u x => ringHom_ext (fun a => (congrArg (ev x) (aeval_C _ a)).trans (eval_C a).symm)
    fun o => (congrArg (ev x) (aeval_X _ o)).trans ((congrFun (tt _) x).trans (eval_X (f := fun o => C.θ 3 x (u o)) o).symm)
  have hC : ∀ {κ : Type} (u : κ → Fin (C.r 3)), ((aeval fun o => e * τ (t (u o))).toRingHom.comp MvPolynomial.C : ℂ →+* A) =
      (τ.toRingHom.comp (aeval (t ∘ u)).toRingHom).comp MvPolynomial.C := fun u => RingHom.ext fun a => by simp
  have hX : ∀ {κ : Type} (u : κ → Fin (C.r 3)) i, (aeval (R := ℂ) fun o => e * τ (t (u o))).toRingHom (.X i) =
      e * (τ.toRingHom.comp (aeval (R := ℂ) (t ∘ u)).toRingHom) (.X i) := fun u i => by simp
  obtain ⟨c₁, ord⟩ := mvpoly_poly_eq_lem_92 A _ R dom loc _ _ I hI fun a => by
    obtain ⟨P, p0, v⟩ := MatrixLinearNs806.ComplexAnalyticNs158.rel h_step_hyp_5834 matrixLinearDef_510 three_pos dvd_rfl (CombinatoricsGraphNs1064.FinitelyGeneratedOfDegree.polynomial_rings_eq_lem_2998 ch core_arithmetic_le_lem_6338 c)
      (G := fun o => mvpolyPolyDef_720 C (o.elim a I)) fun o => polynomial_rings_iff_lem_218 _
    obtain ⟨n, Q, q0, h, w⟩ := top p0
    exact ⟨n, Q, q0, h, (mvpoly_poly_lin_indep_le_lem _ _ (hC (Option.elim · a I)) (hX _) h).trans (mul_eq_zero_of_right _ ((MatrixLinearSizeNs _).2 fun x m =>
      (DFunLike.congr_fun (absMeasurableDef (Option.elim · a I) x) Q).trans (w _ (v x m))))⟩
  obtain ⟨c₂, poly_deriv_ne_zero_lem_10⟩ := poly_deriv_ne_zero_lem_10 K (C.r 3) fd
  have g1 := (((PolynomialRingsNs1770.c 3).mul (PolynomialRingsNs1770.polynomial_rings_eq_lem_6.pow 3)).pow (D.n ^ 2)).mul (.c (Fintype.card (MatrixLinearNs1568 C c)))
  have g2 := (PolynomialRingsNs1770.c c₁).mul (((PolynomialRingsNs1770.c j).mul ((PolynomialRingsNs1770.c c₂).mul g1)).mul g1)
  refine ((((g2.add (((g2.add .polynomial_rings_eq_lem_6).add (.c 2)).pow c₀)).add (.c j)).add g1).add (.c 2)).pow c₂ |>.imp fun c₃ num q q0 => ?_
  obtain ⟨T, t1, t2, matrix_linear_le_lem_2088⟩ := cos D q q0
  let b : ∀ α, complexAnalyticDef_62 D q α → MatrixLinearNs1568 C c → CoreArithmeticNs3660 D := fun α h a => ⟨z • β α a, (CoreArithmeticNs3660 D).smul_mem (mvpoly_poly_le_lem_86 q α h a).1 z⟩
  obtain ⟨S, s0, idealDef_180⟩ : ∃ S : Finset (D.X → ℂ), S.card ≤ (3 * q ^ 3) ^ D.n ^ 2 * Fintype.card (MatrixLinearNs1568 C c) ∧
      ∀ f, f ∈ S ↔ ∃ α h a, f = D.X.restrict (b α h a).1 := by
    refine ⟨(T ×ˢ Finset.univ).image fun p => D.X.restrict (z • β p.1 p.2), Finset.card_image_le.trans
      ((Finset.card_product _ _).trans_le (Nat.mul_le_mul_right _ t1)), fun f => Finset.mem_image.trans
        ⟨fun ⟨p, a, e⟩ => ⟨p.1, t2 _ (Finset.mem_product.1 a).1, p.2, e.symm⟩, ?_⟩⟩
    rintro ⟨_, h, a, rfl⟩
    obtain ⟨s, m, δ, g, rfl⟩ := (matrix_linear_le_lem_2088 _ h).1
    exact ⟨(s, a), by simpa using m, funext fun x => congrArg (z • ·) ((mvpoly_poly_le_lem_86 q s (t2 s m) a).2 δ g x x.2).1.symm⟩
  replace num := num q
  beta_reduce at num
  generalize (3 * q ^ 3) ^ D.n ^ 2 * Fintype.card (MatrixLinearNs1568 C c) = d at num s0
  have sl : ∀ α h a γ g, ∀ x ∈ D.X, CombinatoricsGraphNs1064.idealIdealDef D γ (k * j) (b α h a).1 x = (b _ ((matrix_linear_le_lem_2088 α h).2 γ g) a).1 x := fun α h a γ g x m =>
    (mul_div_assoc _ _ _).trans (congrArg (z * ·) ((mvpoly_poly_le_lem_86 q α h a).2 γ g x m).2.symm)
  obtain ⟨p, p1, p2, core_arithmetic_ne_zero_lem_70, matrix_linear_le_lem_512⟩ := sym D 3 k j _ _ S wt fun f m =>
    let ⟨α, h, a, e⟩ := (idealDef_180 f).1 m
    ⟨_, (b α h a).2, e, fun γ g => (idealDef_180 _).2 ⟨_, (matrix_linear_le_lem_2088 α h).2 γ g, a, funext fun x => sl α h a γ g x x.2⟩⟩
  obtain ⟨n, p', n0, s1, s2, witt_subspace_eq_lem_2272, witt_subspace_eq_lem_3180⟩ := poly_deriv_ne_zero_lem_10 A _ R ({g // complexAnalyticDef_62 D q g ∧ matrix_linear_eq_lem_120 D g y = y} × MatrixLinearNs1568 C c) _
    (fun f => e ^ j * τ (b _ f.1.2.1 f.2)) j _ (c₁ * (j * (c₂ * d) * d)) _ p ((sz q _ q0).imp fun _ h => ⟨h.1, h.2.1, fun a m => h.2.2 a
      (m.imp_right fun ⟨f, w⟩ => ⟨⟨_, _, _, f.1.2.1.1, f.1.2.2, rfl⟩, w⟩)⟩) p1 (p2.trans_le s0) core_arithmetic_ne_zero_lem_70 fun f =>
    (log_height_finrank_le_lem _ _ (hC id) (hX id) core_arithmetic_ne_zero_lem_70 _).trans (mul_eq_zero_of_right _ ((Polynomial.hom_eval₂ p _ τ.toRingHom _).symm.trans
      ((MatrixLinearSizeNs _).2 fun x m => (Polynomial.hom_eval₂ p _ (ev x) _).trans ((congrArg (p.eval₂ · _) (absMeasurableDef id x)).trans
        ((matrix_linear_le_lem_512 ⟨x, m⟩ _).trans (Finset.prod_eq_zero ((idealDef_180 _).2 ⟨_, f.1.2.1, f.2, rfl⟩) (sub_self _)))))))
  refine ⟨n, p', n0, ⟨s1.1, s1.2.1.trans num, fun i => (s1.2.2 i).mono num (pow_le_pow_right₀ one_le_two num)⟩,
    witt_subspace_eq_lem_2272, fun g h fx a x₀ m₀ => by_contra fun ne => ?_⟩
  let F : CoreArithmeticNs3660 D → CoreArithmeticNs3660 D := fun f => p'.eval₂ (eval₂Hom (Int.castRingHom _) t) (n * f)
  have IsArtinGaloisLtPred82 : ∀ f x, (F f).1 x = p'.eval₂ (mvpolyPolyDef_146 (C.θ 3 x)) (n * f.1 x) := fun f x => (Polynomial.hom_eval₂ p' _ (ev x) _).trans
    (congrArg₂ p'.eval₂ (ringHom_ext' (RingHom.ext_int _ _) fun i => (congrArg (ev x) (eval₂Hom_X' _ _ i)).trans
      ((congrFun (tt i) x).trans (aeval_X _ i).symm)) (by rw [map_mul, map_natCast]; rfl))
  obtain ⟨S', witt_subspace_le_lem_560, h_step_hyp_48616⟩ : ∃ S' : Finset (D.X → ℂ), S'.card ≤ S.card ∧
      ∀ f, f ∈ S' ↔ f ≠ 0 ∧ ∃ α h a, f = D.X.restrict (F (b α h a)).1 :=
    ⟨(S.image fun f (x : D.X) => p'.eval₂ (mvpolyPolyDef_146 (C.θ 3 x)) (n * f x)).erase 0, Finset.card_erase_le.trans Finset.card_image_le,
      fun f => Finset.mem_erase.trans (and_congr_right' (Finset.mem_image.trans ⟨fun ⟨u, m, e⟩ =>
        let ⟨α, h, a, k⟩ := (idealDef_180 u).1 m; ⟨α, h, a, e.symm.trans (k ▸ funext fun x => (IsArtinGaloisLtPred82 _ _).symm)⟩,
        fun ⟨α, h, a, e⟩ => ⟨_, (idealDef_180 _).2 ⟨α, h, a, rfl⟩, (e.trans (funext fun x => IsArtinGaloisLtPred82 _ _)).symm⟩⟩))⟩
  obtain ⟨P, -, BinaryPolynomial, MatrixLinearNs1854, CoreArithmeticNs1156⟩ := sym D 3 k (j * p'.natDegree) _ _ S' wt fun f m => by
    obtain ⟨linear_recurrence_eq_lem_96, α, h, a, rfl⟩ := (h_step_hyp_48616 f).1 m
    refine ⟨_, (F _).2, rfl, fun γ g => ?_⟩
    have J : ∀ x ∈ D.X, D.detDef_26 (CombinatoricsGraphNs1064.IsAbsPropPred2 D γ) x ≠ 0 := fun x m => (CombinatoricsGraphNs1064.P.schemesCurvesDef_654 cn (MatrixLinearNs806.MatrixLinearNs1156.polynomial_rings_eq_lem_90 g) m).1
    refine (h_step_hyp_48616 _).2 ⟨fun k => linear_recurrence_eq_lem_96 (funext fun x => ?_), _, (matrix_linear_le_lem_2088 α h).2 γ g, a, funext fun x => ?_⟩
    · obtain ⟨w, m, e⟩ := (MatrixLinearNs806.MatrixLinearNs1156.polynomial_rings_eq_lem_90 g).2.ge x.2
      exact (congrArg _ e.symm).trans ((div_eq_zero_iff.1 (congrFun k ⟨w, m⟩)).resolve_right (pow_ne_zero _ (J w m)))
    refine (div_eq_iff (pow_ne_zero _ (J x x.2))).2 ?_
    change _ = (F (b (α * submoduleDef_162 γ) ((matrix_linear_le_lem_2088 α h).2 γ g) a)).1 x * _
    rw [IsArtinGaloisLtPred82, IsArtinGaloisLtPred82, (div_eq_iff (pow_ne_zero _ (J x x.2))).1 (sl α h a γ g x x.2), pow_mul, pow_mul _ k,
      ← mul_assoc, mul_comm, mul_comm (p'.eval₂ _ _)]
    exact log_height_finrank_le_lem _ _ (RingHom.ext_int _ _) (fun i => by simpa [mvpolyPolyDef_146, mvpolyPolyDef_720, CombinatoricsGraphNs1064.IsAbsPropPred2] using (polynomial_rings_iff_lem_218 i).2 γ g x x.2) witt_subspace_eq_lem_2272 _
  choose! G hG using fun f (m : f ∈ S') => show ∃ G : CoreArithmeticNs3660 D, f = D.X.restrict G.1 from let ⟨_, _, _, e⟩ := ((h_step_hyp_48616 f).1 m).2; ⟨_, e⟩
  have m := (h_step_hyp_48616 _).2 ⟨fun k => ne ((IsArtinGaloisLtPred82 _ _).symm.trans (congrFun k ⟨x₀, m₀⟩)), g, h, a, rfl⟩
  have core_arithmetic_eq_lem_17194 : ∀ f f' : CoreArithmeticNs3660 D, (∀ x ∈ D.X, f.1 x = f'.1 x) → τ f = τ f' := fun f f' h =>
    sub_eq_zero.1 ((map_sub τ _ _).symm.trans ((MatrixLinearSizeNs _).2 fun x m => sub_eq_zero.2 (h x m)))
  have E : aeval (fun i => e * τ (t i)) (P.coeff 0) = ∏ f ∈ S', e ^ (j * p'.natDegree) * -τ (G f) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, ← pow_mul, ← BinaryPolynomial]
    refine (mvpoly_poly_lin_indep_le_lem _ _ (hC id) (hX id) (MatrixLinearNs1854 0)).trans (congrArg _ ((core_arithmetic_eq_lem_17194 _ (∏ f ∈ S', -G f) fun x m => ?_).trans (by simp)))
    refine (DFunLike.congr_fun (absMeasurableDef id x) _).trans ((Polynomial.eval₂_at_zero _).symm.trans ((CoreArithmeticNs1156 ⟨x, m⟩ 0).trans
      (.trans (Finset.prod_congr rfl fun f a => ?_) (map_prod (ev x) _ _).symm)))
    exact (zero_sub _).trans (congrArg _ (congrFun (hG f a) _))
  have fl : R.Flat _ (p'.eval₂ (eval₂Hom (Int.castRingHom A) fun o => e * τ (t o)) (n * (e ^ j * τ (b g h a)))) := witt_subspace_eq_lem_3180 (⟨g, h, fx⟩, a)
  rw [mul_left_comm (n : A), log_height_finrank_le_lem (eval₂Hom (Int.castRingHom A) fun o => e * τ (t o))
      (τ.toRingHom.comp (eval₂Hom (Int.castRingHom _) t)) (e := e) (RingHom.ext_int _ _) (by simp) witt_subspace_eq_lem_2272,
    show p'.eval₂ (τ.toRingHom.comp (eval₂Hom (Int.castRingHom _) t)) (n * τ (b g h a)) = τ (F (b g h a)) from
      .symm ((Polynomial.hom_eval₂ p' _ τ.toRingHom _).trans (by rw [map_mul, map_natCast]; rfl)),
    core_arithmetic_eq_lem_17194 (F (b g h a)) (G (D.X.restrict (F (b g h a)).1)) fun x k => congrFun (hG _ m) ⟨x, k⟩] at fl
  obtain ⟨f, f1, f2⟩ := Finset.prod_eq_zero_iff.1 (E.symm.trans (ord _ _ (MatrixLinearNs1854 0) fun w l => by
    rw [E, ← Finset.mul_prod_erase _ _ m, mul_neg, neg_mul_comm]
    exact CombinatoricsGraphNs228.combinatorics_graph_eq_lem_798 fl _ w (l.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul_left _ s2)
      (BinaryPolynomial.trans_le (witt_subspace_le_lem_560.trans s0)))))))
  exact ((h_step_hyp_48616 f).1 f1).1 ((hG f f1).trans (funext fun x => (MatrixLinearSizeNs _).1 (neg_eq_zero.1
    ((mul_eq_zero.1 f2).resolve_left (pow_ne_zero _ e0))) x x.2))

end PureShimura.ArtinGaloisNs2080.E
