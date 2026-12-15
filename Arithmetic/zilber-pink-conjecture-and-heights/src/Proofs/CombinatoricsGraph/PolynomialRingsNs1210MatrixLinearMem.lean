import Proofs.CoreArithmetic.PolynomialRingsNs1210IntegralLt6

set_option autoImplicit false
noncomputable section
namespace PureShimura.PolynomialRingsNs526.PolynomialRingsNs1210
open PureShimura.CoreArithmeticNs3762 ArtinGaloisNs530 Subring
open ArtinGaloisNs1350 (CombinatoricsGraphNs618 ArtinGaloisNs300 Is)
open ArtinGaloisNs1350.CombinatoricsGraphNs618 (inj_eq_lem_352 matrix_linear_eq_lem_8470 artin_galois_eq_lem_146 artin_galois_exists_lem_764 artin_galois_eq_lem_12 zmod_eq_lem_358 tot_deg_le_of_mvpoly_poly_lem_204 artin_galois_eq_lem_2514 matrix_linear_mem_lem_526 coeff_eq_lem_306 artin_galois_eq_lem_9866 artin_galois_eq_lem_9130 finrank_inj_card_eq_lem polynomial_rings_eq_of_mvpoly_poly_lem_898 SchemesCurvesNs450)
open MatrixLinearNs2048 (Val)
open ConvexMeasureNs1604 (ConvexMeasureCellNs8)
variable {D : PolynomialRingsNs280} {C : D.LinearRecurrenceNs6} {s : WittSubspaceNs8} {K : CoreArithmeticNs2402} {T : CombinatoricsGraphNs618} {o : ArtinGaloisNs300 T D} {m : T.MatrixLinearNs1644} {ε : m.κ ≃ Fin (C.r 3)} {W : ArtinGaloisNs530 D C s K}
  {ψ : W.F ≃+* T.F} {f f' z : T.R} {j j' M : ℕ} {g : T.G} {x : T.X} {a b : W.F} {i : Fin (C.r 3)} {e : T.R →+* W.F}
  {V : ValuationSubring ℂ} {A : Subgroup T.G} {y : IsPolynomialRingsEqPred490 D.n ℝ}

theorem matrix_linear_mem_lem_2062 (o : ArtinGaloisNs300 T D) (x : T.X) : o.pr x ∈ D.X := o.im.1 ▸ ⟨x, rfl⟩
theorem core_arithmetic_exists_lem_454 (o : ArtinGaloisNs300 T D) (k : y ∈ D.X) : ∃ x, o.pr x = y := ⟨_, (o.sc y k).1⟩
theorem polynomial_rings_exists_lem_664 (o : ArtinGaloisNs300 T D) (c : ℂˣ) (x : T.X) : o.pr (c • x) = o.pr x := ((o.im.2 _ _).2 ⟨c, rfl⟩).symm
theorem polynomial_rings_exists_lem_338 {k : m.κ} (o : ArtinGaloisNs300 T D) (n : T.ev x (m.z k) ≠ 0) : ∃ x', o.pr x' = o.pr x ∧ T.ev x' (m.z k) = 1 :=
  ⟨(Units.mk0 _ n)⁻¹ • x, polynomial_rings_exists_lem_664 o _ _, by rw [ArtinGaloisNs1350.CombinatoricsGraphNs618.MatrixLinearNs1644.schemes_curves_eq_lem_1672]; simp [n]⟩
variable (t : CoreArithmeticNs1994 o m ε W ψ)
include t
theorem combinatorics_graph_prop_lem_726 {c : ℂ} (d : T.PolynomialRingsNs64 j f) (d' : T.PolynomialRingsNs64 j f') (n : T.ev x f' ≠ 0) (u : T.φ (ψ a) * T.ι f' = T.ι f)
    (v : c * T.ev x f' = T.ev x f) : W.PolynomialRingsNs1928 (o.pr x) a c := (t.ev _ _ _).2 ⟨j, f, core_arithmetic_exists_lem_1114 _, f', core_arithmetic_exists_lem_1114 _, d, d', n, u, v⟩
theorem mvpoly_poly_abs_eq_lem_20 : ∃ c : ℂ, ∀ y ∈ D.X, c ≠ 0 ∧ ∀ l, T.ev (o.sec y) (m.z (ε.symm l)) = c * C.θ 3 y l :=
  let ⟨c, h⟩ := t.is.2.1.2
  ⟨c, fun y k => ⟨let ⟨i, n⟩ := m.prod_ne_zero_lem_6 (o.sec y); left_ne_zero_of_mul (h y k i ▸ n), fun l => by rw [h y k, ε.apply_symm_apply]⟩⟩
theorem matrix_linear_prop_of_mvpoly_poly_lem_16 (x : T.X) : ∃ c : ℂ, c ≠ 0 ∧ ∀ l, T.ev x (m.z (ε.symm l)) = c * C.θ 3 (o.pr x) l := by
  obtain ⟨c, h⟩ := mvpoly_poly_abs_eq_lem_20 t
  obtain ⟨u, r⟩ := (o.im.2 _ _).1 (o.sc _ (matrix_linear_mem_lem_2062 o x)).1
  have h := h _ (matrix_linear_mem_lem_2062 o x)
  exact ⟨u * c, mul_ne_zero u.ne_zero h.1, fun l => by rw [mul_assoc, ← h.2, ← ArtinGaloisNs1350.CombinatoricsGraphNs618.MatrixLinearNs1644.schemes_curves_eq_lem_1672, ← r]⟩
theorem polynomial_rings_iff_lem_328 : T.ev x (m.z (ε.symm i)) ≠ 0 ↔ C.θ 3 (o.pr x) i ≠ 0 := let ⟨_, n, h⟩ := matrix_linear_prop_of_mvpoly_poly_lem_16 t x; by simp [h, n]
theorem mvpoly_poly_coeff_eq_lem_62 (h : CoreArithmeticNs578 ψ (m.z (ε.symm i)) e) (n : T.ev x (m.z (ε.symm i)) ≠ 0) (d : T.PolynomialRingsNs64 j f) :
    W.PolynomialRingsNs1928 (o.pr x) (e f) (T.ev x f / T.ev x (m.z (ε.symm i)) ^ j) :=
  combinatorics_graph_prop_lem_726 t d (core_arithmetic_ne_zero_lem_506 (m.matrix_linear_mem_lem_1776 _) j) (by rw [map_pow]; exact pow_ne_zero _ n) ((congrArg _ (map_pow T.ι _ j)).trans ((h.iff d).2 rfl))
    (by rw [map_pow, div_mul_cancel₀ _ (pow_ne_zero _ n)])
theorem combinatorics_graph_eq_lem_1768 (h : CoreArithmeticNs578 ψ (m.z (ε.symm i)) e) (n : T.ev x (m.z (ε.symm i)) = 1) (f : T.R) : W.PolynomialRingsNs1928 (o.pr x) (e f) (T.ev x f) := by
  obtain ⟨N, c, u, rfl⟩ := T.matrixLinearDef_1292 f
  rw [map_sum, map_sum]
  exact sum_eq_lem_2100 (matrix_linear_mem_lem_2062 o x) _ fun j _ => by simpa only [n, one_pow, div_one] using mvpoly_poly_coeff_eq_lem_62 t h (n.trans_ne one_ne_zero) (u j)
theorem combinatorics_graph_ne_zero_lem_314 (n : W.ζ 1 i ≠ 0) (u : ∀ l, W.f i l ∈ W.L (o.pr x)) : T.ev x (m.z (ε.symm i)) ≠ 0 := by
  obtain ⟨k, r⟩ := m.prod_ne_zero_lem_6 x
  obtain ⟨j, p, -, q, -, -, -, q0, w, -⟩ := (t.ev x _ _).1 (matrix_linear_eq_lem_6814 (matrix_linear_mem_lem_2062 o x) ⟨_, u (ε k)⟩)
  rw [artin_galois_prop_of_ideal_lem_22 t, ε.symm_apply_apply, div_mul_eq_mul_div, div_eq_iff (core_arithmetic_ne_zero_lem_582 ((polynomial_rings_iff_lem_164 t).1 n)), ← map_mul, ← map_mul] at w
  have := mul_ne_zero r q0
  rw [← map_mul, inj_eq_lem_352 w, map_mul] at this
  exact right_ne_zero_of_mul this
theorem combinatorics_graph_eq_lem_5964 {c : ℂ} (u : W.PolynomialRingsNs1928 (o.pr (g • x)) a c) : W.PolynomialRingsNs1928 (o.pr x) (W.π (o.mat g) a) c := by
  obtain ⟨j, p, -, q, -, dp, dq, q0, w, r⟩ := (t.ev _ _ _).1 u
  exact combinatorics_graph_prop_lem_726 t (artin_galois_eq_lem_2514 dp) (artin_galois_eq_lem_2514 dq) (by rwa [artin_galois_eq_lem_146, inv_inv]) (core_arithmetic_eq_lem_6128 t w g) (by rwa [artin_galois_eq_lem_146, artin_galois_eq_lem_146, inv_inv])
theorem combinatorics_graph_eq_lem_44 (g : T.G) (a : W.F) : W.π (o.mat g⁻¹) (W.π (o.mat g) a) = a := by
  obtain ⟨j, p, q, -, -, q0, w⟩ := mvpoly_poly_exists_lem_126 (ψ a)
  have := core_arithmetic_eq_lem_6128 t (core_arithmetic_eq_lem_6128 t w g) g⁻¹
  rw [inv_inv, artin_galois_eq_lem_12, artin_galois_eq_lem_12, ← w] at this
  exact inj ψ (mul_right_cancel₀ (core_arithmetic_ne_zero_lem_582 q0) this)
theorem polynomial_rings_prop_of_mvpoly_poly_lem_412 {T₀ : Finset (Fin (C.r 3))} (k : T₀ ∈ C.𝒯 3) (i : Fin (C.r 3)) {S X : Type} [CommRing S] [CommRing X] (ι : S →+* T.R)
    (n : Function.Injective ι) (y : m.κ → S) (r : ∀ k, ι (y k) = m.z k) (p : S →+* X)
    (u : ∀ l, l = i ∨ l ∈ T₀ → IsUnit (p (y (ε.symm l)))) : ∃ c ∈ m.χ, ∀ k ∈ c.support, IsUnit (p (y k)) := by
  classical
  obtain ⟨a, E, h1, h2, h3⟩ := t.is.1.prodDef_104
  have v : ∀ l, l = i ∨ l ∈ T₀ → IsUnit (p (y (E.symm fun _ => l))) := fun l q => by
    have : y (ε.symm l) * y (ε.symm l) ^ (a + 1) = y (E.symm fun _ => l) * ∏ j, y (ε.symm (E (ε.symm l) j)) := n (polynomial_rings_eq_of_mvpoly_poly_lem_898 fun x => by
      obtain ⟨c, -, w⟩ := matrix_linear_prop_of_mvpoly_poly_lem_16 t x
      obtain ⟨b, w'⟩ := h1 x
      rw [matrix_linear_ne_zero_lem_240] at w'
      simp only [map_mul, map_pow, map_prod, r]
      rw [w' (E.symm _)]
      nth_rw 1 [w']
      simp only [w, E.apply_symm_apply, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      ring)
    have q := (u l q).mul ((u l q).pow (a + 1))
    rw [← map_pow, ← map_mul, this, map_mul] at q
    exact isUnit_of_mul_isUnit_left q
  refine ⟨(T₀.val.map (E.symm fun _ => ·) + .replicate (m.e - T₀.card) (E.symm fun _ => i)).toFinsupp, (h3 _).2 ⟨?_, T₀, k, fun l q =>
    ⟨E.symm fun _ => l, by simp [q, funext_iff], 0, by simp⟩⟩, fun l q => ?_⟩
  · exact (Multiset.toFinsupp_sum_eq _).trans (by simp [h2 _ k])
  · rw [Multiset.toFinsupp_support, Multiset.mem_toFinset, Multiset.mem_add, Multiset.mem_map, Multiset.mem_replicate] at q
    obtain ⟨l, q, rfl⟩ | ⟨-, rfl⟩ := q
    exacts [v l (.inr q), v i (.inl rfl)]
theorem abs_exists_lem_148 : W.PolynomialRingsNs1332 o m ε.symm := fun x τ c => by
  let S := (nonZeroDivisors ℂ).comap (T.ev x)
  have hS : S ≤ nonZeroDivisors T.R := fun _ k => mem_nonZeroDivisors_of_ne_zero (polynomial_rings_ne_zero_lem_326 (nonZeroDivisors.ne_zero k))
  have u : ∀ r : S, IsUnit (τ.toRingHom r) := fun r =>
    MvPowerSeries.isUnit_iff_constantCoeff.2 ((c r).symm ▸ (nonZeroDivisors.ne_zero r.2).isUnit)
  have v := fun a : W.L (o.pr x) => (t.ev x _ _).1 (matrix_linear_eq_lem_6814 (matrix_linear_mem_lem_2062 o x) a)
  let k := ((T.φ.comp ψ.toRingHom).comp (W.L (o.pr x)).subtype).codRestrict (Localization.subalgebra.ofField T.Ω S hS) fun a =>
    let ⟨_, p, _, q, _, _, _, q0, w, _⟩ := v a
    ⟨p, q, mem_nonZeroDivisors_of_ne_zero q0, (eq_mul_inv_iff_mul_eq₀ (core_arithmetic_ne_zero_lem_582 (polynomial_rings_ne_zero_lem_326 q0))).2 w⟩
  have key : ∀ (a : W.L (o.pr x)) p q, T.φ (ψ a) * T.ι q = T.ι p → IsLocalization.lift u (k a) * τ q = τ p := fun a p q w => by
    have := congrArg (IsLocalization.lift u) (Subtype.ext w : k a * algebraMap _ _ q = algebraMap _ _ p)
    rwa [map_mul, IsLocalization.lift_eq, IsLocalization.lift_eq] at this
  refine ⟨(IsLocalization.lift u).comp k, fun a => ?_, fun i n => ⟨(polynomial_rings_iff_lem_328 t).2 n, fun β l a r => key a _ _ ?_⟩⟩
  · obtain ⟨_, p, _, q, _, _, _, q0, w, r⟩ := v a
    have := congrArg MvPowerSeries.constantCoeff (key a p q w)
    rw [map_mul, c, c, ← r] at this
    exact mul_right_cancel₀ q0 this
  · rw [r, matrix_linear_mem_lem_1776 t, div_mul_cancel₀ _ (core_arithmetic_ne_zero_lem_582 (polynomial_rings_ne_zero_lem_326 ((polynomial_rings_iff_lem_328 t).2 n)))]
theorem den (E : Finset W.F) : ∃ y ∈ D.X, ∀ a ∈ E, ∃ z, W.PolynomialRingsNs1928 y a z ∧ (z = 0 → a = 0) := by
  classical
  choose j p q dp dq q0 w using fun a => mvpoly_poly_exists_lem_126 (ψ a)
  have p0 : ∀ a, p a = 0 → a = 0 := fun a u => by simpa [u, q0] using w a
  obtain ⟨x, n⟩ := not_forall.1 (mt finrank_inj_card_eq_lem (Finset.prod_ne_zero_iff.2 fun a (k : a ∈ E.erase 0) =>
    mul_ne_zero (mt (p0 a) (Finset.ne_of_mem_erase k)) (q0 a)))
  rw [map_prod] at n
  refine ⟨_, matrix_linear_mem_lem_2062 o x, fun a k => ?_⟩
  rcases eq_or_ne a 0 with rfl | u
  · exact ⟨0, polynomial_rings_iff_lem_318 (matrix_linear_mem_lem_2062 o x), fun _ => rfl⟩
  have := Finset.prod_ne_zero_iff.1 n a (Finset.mem_erase.2 ⟨u, k⟩)
  rw [map_mul, mul_ne_zero_iff] at this
  exact ⟨_, combinatorics_graph_prop_lem_726 t (dp a) (dq a) this.2 (w a) (div_mul_cancel₀ _ this.2), fun r => (div_ne_zero this.1 this.2 r).elim⟩
theorem norm_integral_eq_of_measurable_lem (i) : W.B ⊤ 3 i ≤ W.Z ⊤ i := fun a u => by
  by_cases n : W.ζ 1 i = 0
  · have v : IsIntegral AlgebraicNumbers a := isIntegral_trans (A := integralClosure AlgebraicNumbers W.F) a (matrix_linear_prop_lem_234 (schemes_curves_le_lem_160 (S := (integralClosure AlgebraicNumbers W.F).toSubring)
      (abelian_heights_le_lem_778 fun c _ => isIntegral_algebraMap) fun l => by simp [ArtinGaloisNs530.f, n]) u.2)
    obtain ⟨c, rfl⟩ := minpoly.mem_range_of_degree_eq_one AlgebraicNumbers a (IsAlgClosed.degree_eq_one_of_irreducible _ (minpoly.irreducible v))
    exact le_sup_left (a := IsAbelianHeightsLePred24 _ _) (matrix_linear_mem_lem_932 trivial)
  obtain ⟨e, h⟩ := expDef_4 t n
  obtain ⟨j, f, p, -, rfl⟩ := core_arithmetic_exists_lem_332 (V := ⊤) t h val_le_lem_48 t.is.1.core_arithmetic_eq_of_matrix_lem_476 u
  exact core_arithmetic_mem_lem_244 (V := ⊤) t h f (m.submodule_ne_zero_lem_26 (m.val_exists_lem_148.1 p).1)
omit t
theorem polynomial_rings_le_lem_12 : CombinatoricsGraphNs6 := fun D C s K T o m ε W ψ _ _ _ t => by
  refine ⟨fun y k => ?_, den t, fun d α h y k a z => ?_, fun d α h i l => ?_, fun d α d' β h h' => ?_, fun a => ?_, fun y k i => ?_,
    fun M i η v c n ⟨T₀, k, u⟩ => ?_, fun M i η y y' v n p p' => ?_, fun γ h y k u => ?_, norm_integral_eq_of_measurable_lem t, abs_exists_lem_148 t⟩
  · obtain ⟨x, rfl⟩ := core_arithmetic_exists_lem_454 o k
    refine ⟨fun c => combinatorics_graph_prop_lem_726 t (matrix_linear_mem_lem_526 c) polynomial_rings_lt_lem_178 (by simp) (by rw [t.cs, map_one, mul_one]) (by simp), fun a n => ?_⟩
    obtain ⟨j, p, -, q, -, dp, dq, q0, w, r⟩ := (t.ev x _ _).1 (matrix_linear_eq_lem_6814 k a)
    have p0 : T.ev x p ≠ 0 := r ▸ mul_ne_zero n q0
    exact (combinatorics_graph_prop_lem_726 t dq dp p0 (by rw [map_inv₀, map_inv₀, ← w, inv_mul_cancel_left₀ (left_ne_zero_of_mul (w ▸ core_arithmetic_ne_zero_lem_582 (polynomial_rings_ne_zero_lem_326 p0)))])
      (div_mul_cancel₀ _ p0)).convex_measure_mem_lem_12
  · obtain ⟨x, rfl⟩ := core_arithmetic_exists_lem_454 o k
    obtain ⟨g, rfl⟩ := core_arithmetic_exists_lem_514 o h
    rw [← o.eqv]
    exact ⟨fun u => combinatorics_graph_eq_lem_44 t g a ▸ combinatorics_graph_eq_lem_5964 t ((inv_smul_smul g x).symm ▸ u), combinatorics_graph_eq_lem_5964 t⟩
  · obtain ⟨g, rfl⟩ := core_arithmetic_exists_lem_514 o h
    have q : ∀ {e}, CoreArithmeticNs578 ψ (m.z (ε.symm i)) e → e (T.ρ g⁻¹ (m.z (ε.symm l))) = W.ζ (o.mat g) l / W.ζ 1 i := fun h =>
      inj ψ (by rw [h.2 1 _ (artin_galois_eq_lem_2514 (m.matrix_linear_mem_lem_1776 _)), matrix_linear_mem_lem_1776 t, pow_one])
    refine ⟨?_, fun y k => ?_⟩
    · by_cases n : W.ζ 1 i = 0
      · rw [n, div_zero]; exact zero_mem _
      obtain ⟨e, h⟩ := expDef_4 t n
      exact q h ▸ convex_measure_le_lem_2940 (V := ⊤) t h (m.artin_galois_mem_lem_254 _)
    obtain ⟨c, r⟩ := mvpoly_poly_abs_eq_lem_20 t
    obtain ⟨u, v, w⟩ := (o.sc y k).2 g
    refine ⟨fun n => u.ne_zero (by rw [w, n, zero_pow T.kpos.ne']), fun n => ?_⟩
    have n' := ((r y k).2 i).trans_ne (mul_ne_zero (r y k).1 n)
    obtain ⟨e, h'⟩ := expDef_4 t ((polynomial_rings_iff_lem_164 t).2 (polynomial_rings_ne_zero_lem_326 n'))
    have a := mvpoly_poly_coeff_eq_lem_62 t h' n' (artin_galois_eq_lem_2514 (g := g⁻¹) (m.matrix_linear_mem_lem_1776 (ε.symm l)))
    have b := mvpoly_poly_coeff_eq_lem_62 t h' n' (m.matrix_linear_mem_lem_1776 (ε.symm l))
    have r' := (r _ (core_arithmetic_mem_lem_966 h k)).2 l
    rw [v, ArtinGaloisNs1350.CombinatoricsGraphNs618.MatrixLinearNs1644.schemes_curves_eq_lem_1672, mul_comm, ← eq_div_iff u.ne_zero] at r'
    rw [q h', artin_galois_eq_lem_146, inv_inv, r', div_div] at a
    rw [core_arithmetic_mem_lem_562 t h', (r y k).2 l] at b
    rw [(o.sc y k).1, (r y k).2 i, pow_one] at a b
    rw [mul_left_comm] at a
    rw [mul_div_mul_left _ _ (r y k).1] at a b
    exact ⟨by rwa [t.is.2.2, ← w], b⟩
  · obtain ⟨g, rfl⟩ := core_arithmetic_exists_lem_514 o h
    obtain ⟨g', rfl⟩ := core_arithmetic_exists_lem_514 o h'
    refine ⟨fun i l => inj ψ ?_, fun γ k => funext fun l => inj ψ (mul_right_cancel₀ (core_arithmetic_ne_zero_lem_582 T.val_fld_3136.1) ?_)⟩
    · rw [← map_mul, submoduleDef_176 t, t.pi, matrix_linear_mem_lem_1776 t, map_div₀, matrix_linear_eq_lem_8470, matrix_linear_eq_lem_8470, mul_inv_rev, artin_galois_exists_lem_764]; rfl
    · obtain ⟨c, u, w⟩ := matrix_linear_prop_lem_2062 t.is.1.core_arithmetic_eq_of_matrix_lem_476 k
      rw [← w, ← map_mul, t.matrixDef_896, t.matrixDef_896, mul_inv_rev, artin_galois_exists_lem_764, m.core_arithmetic_mem_lem_118 _ _ (inv_mem u)]
  · obtain ⟨j, p, q, -, -, q0, w⟩ := mvpoly_poly_exists_lem_126 (ψ a)
    obtain ⟨A, v, r⟩ := m.polynomial_rings_lt_lem_186 ![p, q]
    obtain ⟨M, n, u⟩ := (o.op A).1 v.op
    refine ⟨3 * M, ⟨by positivity, dvd_mul_right _ _⟩, schemes_curves_le_lem_42 (dvd_mul_left _ _) (schemes_curves_iff_lem_6.2 fun γ k => ?_)⟩
    obtain ⟨g, c⟩ := core_arithmetic_exists_lem_514 o (matrix_linear_mem_lem_924 k)
    have := core_arithmetic_eq_lem_6128 t w g
    rw [show T.ρ g⁻¹ p = p from r 0 _ (inv_mem (u g γ k c)), show T.ρ g⁻¹ q = q from r 1 _ (inv_mem (u g γ k c)), ← w, c] at this
    exact inj ψ (mul_right_cancel₀ (core_arithmetic_ne_zero_lem_582 q0) this)
  · obtain ⟨x, rfl⟩ := core_arithmetic_exists_lem_454 o k
    rw [← polynomial_rings_iff_lem_328 t]
    refine ⟨fun n => ⟨(polynomial_rings_iff_lem_164 t).2 (polynomial_rings_ne_zero_lem_326 n), fun a u => ?_⟩, fun n => combinatorics_graph_ne_zero_lem_314 t n.1 fun l => n.2 (schemes_curves_le_lem_326 (schemes_curves_le_lem_324 l))⟩
    obtain ⟨e, h⟩ := expDef_4 t ((polynomial_rings_iff_lem_164 t).2 (polynomial_rings_ne_zero_lem_326 n))
    obtain ⟨j, f, -, q, rfl⟩ := core_arithmetic_exists_lem_1198 (V := ⊤) t h u
    exact (mvpoly_poly_coeff_eq_lem_62 t h n q).convex_measure_mem_lem_12
  · obtain ⟨e, h⟩ := expDef_4 t n
    obtain ⟨A, L⟩ := matrix_abs_exists_lem_16 o M
    have l := core_arithmetic_eq_lem_20876 t.is.1 v L
    let p : SchemesCurvesNs450 A →+* ℂ := η.comp (e.restrict _ _ fun f r => core_arithmetic_exists_lem_606 (V := ⊤) t h v L f (ArtinGaloisNs1350.CombinatoricsGraphNs618.MatrixLinearNs1644.artin_galois_mem_lem_678 r))
    let y : m.κ → SchemesCurvesNs450 A := fun k => ⟨_, fun g r => m.core_arithmetic_mem_lem_118 k g (l.le r)⟩
    have p1 : p (y (ε.symm i)) = 1 := (congrArg η (Subtype.ext (h.mvpoly_poly_eq_lem (m.matrix_linear_mem_lem_1776 _)))).trans η.map_one
    obtain ⟨x, r⟩ := m.artin_galois_eq_of_prime_lem_122 (SchemesCurvesNs450 A).val ⟨p, fun b => c _ b (core_arithmetic_eq_lem_6890 t h b)⟩ l.op (·.2) (fun b w => (congrArg p (Subtype.ext w)).trans p.map_zero)
      y (fun _ => rfl) ((polynomial_rings_prop_of_mvpoly_poly_lem_412 t k i (SchemesCurvesNs450 A).val.toRingHom Subtype.val_injective y (fun _ => rfl) p fun l q => q.elim
        (fun q => q ▸ p1 ▸ isUnit_one) fun q => (u l q _ (core_arithmetic_mem_lem_562 t h l)).isUnit).imp fun _ => And.imp_right fun w k q => (w k q).ne_zero)
    refine ⟨o.pr x, fun ⟨a, w⟩ => ?_⟩
    obtain ⟨j, f, q, -, rfl⟩ := core_arithmetic_exists_lem_332 (V := ⊤) t h v L w
    exact (r ⟨f, (m.val_exists_lem_148.1 q).1⟩ : η _ = T.ev x f).symm ▸ combinatorics_graph_eq_lem_1768 t h ((r (y _)).symm.trans p1) f
  · obtain ⟨e, h⟩ := expDef_4 t n
    obtain ⟨A, L⟩ := matrix_abs_exists_lem_16 o M
    have l := core_arithmetic_eq_lem_20876 t.is.1 v L
    have b := core_arithmetic_exists_lem_606 (V := ⊤) t h v L
    have q : ∀ {y}, W.ArtinGaloisNs1088 y η → ∃ x, o.pr x = y ∧ ∀ f r, T.ev x f = η ⟨_, b f r⟩ := fun p => by
      obtain ⟨x, rfl⟩ := core_arithmetic_exists_lem_454 o p.convex_measure_mem_lem_12
      obtain ⟨x', r, w⟩ := polynomial_rings_exists_lem_338 o (combinatorics_graph_ne_zero_lem_314 t n fun k => p.le (core_arithmetic_mem_lem_562 t h k ▸ b _ (m.artin_galois_le_lem_568 l.le (m.core_arithmetic_mem_lem_880 _ _))))
      exact ⟨x', r, fun f u => (r ▸ combinatorics_graph_eq_lem_1768 t h w f).matrix_linear_eq_of_mvpoly_poly_lem_8 (p ⟨_, b f u⟩)⟩
    obtain ⟨x, rfl, r⟩ := q p
    obtain ⟨x', rfl, r'⟩ := q p'
    obtain ⟨g, u, rfl⟩ := m.sep A l.op l.le x x' fun f k => (r' f (ArtinGaloisNs1350.CombinatoricsGraphNs618.MatrixLinearNs1644.artin_galois_mem_lem_678 k)).trans (r f (ArtinGaloisNs1350.CombinatoricsGraphNs618.MatrixLinearNs1644.artin_galois_mem_lem_678 k)).symm
    obtain ⟨γ, w, c⟩ := (matrix_iff_lem_96 L).1 u
    exact ⟨γ, w, by rw [o.eqv, c, core_arithmetic_eq_lem_4192]⟩
  · obtain ⟨x, rfl⟩ := core_arithmetic_exists_lem_454 o k
    obtain ⟨g, r, w⟩ := matrix_linear_prop_lem_2062 t.is.1.core_arithmetic_eq_of_matrix_lem_476 h
    obtain ⟨c, q⟩ := (o.im.2 x (g • x)).1 (by rw [o.eqv, w, core_arithmetic_eq_lem_4192, u])
    rw [m.free g r x c q, map_one, ← matrix_eq_lem_350] at w
    exact Units.ext (matrix_eq_lem_362 w).symm

end PureShimura.PolynomialRingsNs526.PolynomialRingsNs1210
