import Proofs.ArtinGalois.PSumLe1482

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura.SchemesCurvesNs.P
open MvPowerSeries PureShimura.ArtinGaloisNs1350
open PureShimura.ArtinGaloisNs1350.CombinatoricsGraphNs618 hiding X ext

theorem core_arithmetic_prop_of_tendsto_lem_2 {Ω σ : Type} [Field Ω] [CharZero Ω] {K L : Subfield Ω} {w : ValuationSubring Ω} {N : ℕ} {π : Ω} (d : PolynomialRingsLemmasNs K L N)
    (h : ArtinGaloisNs1148 K w π) {Θ : Ω →+* MvPowerSeries σ Ω} (c0 : ∀ y, constantCoeff (Θ y) = y) (cs : Θ π = C π)
    (k : ∀ μ, ∀ a ∈ K, a ∈ w → coeff μ (Θ a) ∈ w) (e : ∀ y ∈ L, y ∈ w → ∃ a ∈ K, w.valuation (y - a) ≤ w.valuation π)
    (μ : σ →₀ ℕ) : ∀ y ∈ L, y ∈ w → coeff μ (Θ y) ∈ w := by
  induction μ using WellFoundedLT.induction with
  | ind μ ih =>
    obtain rfl | core_arithmetic_ne_zero_lem_264 := eq_or_ne μ 0
    · exact fun y _ b => by rwa [coeff_zero_eq_constantCoeff_apply, c0]
    obtain ⟨n, hn⟩ := core_arithmetic_eq_lem_244 Ω K L w π N d h (.mk' (fun y => coeff μ (Θ y)) fun x y => by simp only [map_add])
      (fun a x b y z u => coeff_eq_lem_396 c0 w.toSubring core_arithmetic_ne_zero_lem_264 (fun ν l => ih ν l a x z) fun ν l => ih ν l b y u) (k μ)
    induction n with
    | zero => simpa using hn
    | succ n ih' =>
      refine ih' fun y a b => ?_
      obtain ⟨c, c1, c2⟩ := e y a b
      have := add_mem (mul_mem (pow_mem (val_ne_zero_lem_46 h.2.2.1) n) (k μ c c1 (sub_sub_cancel y c ▸ sub_mem b (val_ne_zero_lem_46 (c2.trans_lt h.2.2.1)))))
        (hn _ (div_mem (sub_mem a (d.1 c1)) (d.1 h.1)) (val_iff_lem_160 c2))
      rwa [pow_succ, mul_assoc, ← mul_add, AddMonoidHom.mk'_apply, ← coeff_C_mul, ← cs, ← map_mul, mul_div_cancel₀ _ h.2.1,
        ← map_add, ← map_add, add_sub_cancel] at this

variable {T : CombinatoricsGraphNs618} {m m' : T.MatrixLinearNs1644} {V : ValuationSubring ℂ} {p : ℕ} {w : ValuationSubring T.Ω} {Φ : T.R ≃ₐ[AlgebraicNumbers] T.R}
theorem combinatorics_graph_eq_lem_804 (h : ∀ i, IsIntegral (m'.A V ⊤) (Φ (m.z i))) {f : T.R} (a : f ∈ m.A V ⊤) : IsIntegral (m'.A V ⊤) (Φ f) :=
  m.core_arithmetic_le_lem_2526 (S := (integralClosure (m'.A V ⊤) T.R).toSubring.comap (Φ : T.R →+* T.R)) (fun c k => show IsIntegral _ (Φ _) by
    rw [Φ.commutes]; exact isIntegral_algebraMap (x := (⟨_, m'.matrix_linear_mem_lem_932 k⟩ : m'.A V ⊤))) h a

theorem matrixDef_8 (matrixDef_726 : cardSumZmodDef) (le : CoreArithmeticNs2850) : LinIndepAbsStruct := by
  intro T m m' V p s g Φ ⟨⟨_, G, G', _⟩, ⟨b, _⟩, _⟩ int f hf H x I τ ⟨h, ⟨c, hc, u⟩, t⟩ h' μ
  obtain ⟨Θ, θ⟩ := mvpolyPolyDef_720 T m V p G c hc I (coeff_ne_zero_of_val_lem u).2
  obtain ⟨N, g₀, e, -⟩ := θ.reg f μ
  obtain ⟨j, hj⟩ := ((matrixDef_726 T m' V p G').2.1 (Φ.symm g₀)).1
  obtain ⟨M, hM⟩ := ((matrixDef_726 T m' V p G').2.1 _).2.2 (combinatorics_graph_eq_lem_804 int (combinatorics_graph_mem_lem_292 G c I))
  have := m'.matrix_linear_mem_lem_264 (T.ev (s • g • x) : T.R →+* ℂ) V (m'.artin_galois_mem_lem_456 h'.1) (((matrixDef_726 T m' V p G').2.1
    (Φ.symm (complexAnalyticDef_2 m c I ^ (M * j) * g₀))).2.1 fun w' u' => by
      by_cases q : w'.valuation (T.ι (Φ.symm (m.z (I 0)))) < 1
      · have := mul_mem (pow_mem (val_iff_lem_160 ((map_pow _ _ M).trans_le (hM w' u' (by
          rw [complexAnalyticDef_2, mul_left_comm, map_mul, map_mul]
          exact small q (u'.int (combinatorics_graph_eq_lem_804 int (mul_mem (m.matrix_linear_mem_lem_1684 V c) (schemes_curves_mem_lem_16 G I)))))))) j) (u'.int hj)
        simp only [map_mul, map_pow, map_natCast, div_pow, ← mul_assoc, pow_mul] at this ⊢
        rwa [div_mul_cancel₀ _ (pow_ne_zero j (Nat.cast_ne_zero.2 G.1.ne_zero))] at this
      obtain ⟨v, IsProdLePred14, matrixLinearDef_900⟩ := H (matrixLinearDef_962 Φ.symm w') ((artin_galois_mem_lem_528 (Φ := Φ.symm) (w := w')).symm ▸ u')
        ⟨_, (witt_subspace_le_of_fin_place_ideal_lem_2 (val_iff_lem_326.2 (u'.int (int _)))).eq_of_not_lt (mt val_iff_lem_276.1 q)⟩
      rw [← val_iff_lem_326, map_mul, ← e]
      generalize matrixLinearDef_962 Φ.symm w' = w at v IsProdLePred14 matrixLinearDef_900
      have hw := fun n => (v ⟨_, pow_mem (combinatorics_graph_mem_lem_292 G c I) n⟩).1
      obtain ⟨K, π, ⟨⟨d, q⟩, matrixLinearDef_900⟩, artinGaloisDef_710⟩ := le.1 T V p _ G.1 (matrixLinearDef_1624 G) (artin_galois_eq_lem_1716 (le.2 T m V p G _ (val_lt_lem_216 (m' := m') g) (submoduleDef_176 m' Φ) (by
        rintro _ ⟨i, rfl⟩ γ q; exact core_arithmetic_eq_lem_25726 b q (m'.core_arithmetic_mem_lem_118 i)) (Set.finite_range _)) matrixLinearDef_900) 1 _ _ fun _ => hf
      refine mul_mem (hw _) (mul_mem (hw _) (core_arithmetic_prop_of_tendsto_lem_2 d (q w v).1 θ.c0 (θ.cs π) (fun ν y core_arithmetic_le_lem_1694 y2 => ?_) matrixLinearDef_900 μ _ (artinGaloisDef_710 0) IsProdLePred14))
      have artin_galois_eq_lem_276 : ∀ ν (a : m.A V ⊤), coeff ν (Θ (T.ι a.1)) ∈ w := fun ν a => by
        obtain ⟨N, g, e, q⟩ := θ.reg a ν
        exact polynomial_rings_eq_lem_18 (a := T.ι (complexAnalyticDef_2 m c I ^ N)) (by
          rw [map_pow, map_pow, v.tensor_liouville_prop_lem_2 (a := ⟨_, combinatorics_graph_mem_lem_292 G c I⟩) fun n => (val_lt_lem_210 h.1 n).ne u, one_pow]) (e ▸ (v ⟨g, q a.2⟩).1)
      obtain ⟨a, a', mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := (q w v).2 y core_arithmetic_le_lem_1694 y2
      induction ν using WellFoundedLT.induction with
      | ind ν ih =>
        obtain rfl | h_lt_hyp_206 := eq_or_ne ν 0
        · rwa [coeff_zero_eq_constantCoeff_apply, θ.c0]
        have := coeff_eq_lem_396 θ.c0 w.toSubring h_lt_hyp_206 ih fun ν _ => artin_galois_eq_lem_276 ν a'
        rw [polynomial_rings_eq_lem_4406] at this
        exact polynomial_rings_eq_lem_18 (v.tensor_liouville_prop_lem_2 mvpoly_poly_eq_lem_1986) (sub_sub_cancel _ (T.ι a'.1 * _) ▸ sub_mem (sub_mem (artin_galois_eq_lem_276 ν a) (mul_mem y2 (artin_galois_eq_lem_276 ν a'))) this))
  rw [RingHom.coe_coe, ← b, Φ.apply_symm_apply, map_mul, ← coeff_eq_lem_238 G hc (coeff_ne_zero_of_val_lem u).1 θ t _ _ _ _ e, ← mul_assoc] at this
  exact polynomial_rings_eq_lem_18 (by simp [u]) this

end PureShimura.SchemesCurvesNs.P
namespace PureShimura.SchemesCurvesNs.P
open Polynomial PureShimura.ArtinGaloisNs1350
open PureShimura.ArtinGaloisNs1350.CombinatoricsGraphNs618 hiding X ext
variable {T : CombinatoricsGraphNs618} {m : T.MatrixLinearNs1644} {V : ValuationSubring ℂ} {p : ℕ} {κ : Type} [Field κ] {r : m.A V ⊤ →+* κ} {a : m.A V ⊤} {j l : ℕ} {y y' : κ}
theorem coeff_eq_lem_384 (r : m.A V ⊤ →+* κ) : ∃ γ : m.A V ⊤ →+* κ[X], ∀ a n, (γ a).coeff n = r ⟨_, m.coeff_mem_lem_6 a.2 n⟩ := by
  have i := map_injective (m.A V ⊤).subtype Subtype.val_injective
  choose P e using fun a : m.A V ⊤ => (lifts_iff_coeff_lifts (f := (m.A V ⊤).subtype) (T.artinGaloisDef_1432 a.1)).2 fun n => ⟨⟨_, m.coeff_mem_lem_6 a.2 n⟩, rfl⟩
  replace e : ∀ a, (P a).map (m.A V ⊤).subtype = T.artinGaloisDef_1432 a.1 := e
  exact ⟨(mapRingHom r).comp ⟨⟨⟨P, i (by simp [e])⟩, fun a b => i (by simp [e])⟩, i (by simp [e]), fun a b => i (by simp [e])⟩,
    fun a n => (coeff_map _ n).trans (congrArg r (Subtype.ext ((coeff_map _ n).symm.trans (congrArg (·.coeff n) (e a)))))⟩
def SumStruct2 (r : m.A V ⊤ →+* κ) : m.A V ⊤ →+* κ[X] := (coeff_eq_lem_384 r).choose
theorem coeff_eq_lem_520 (a : m.A V ⊤) (n : ℕ) : (SumStruct2 r a).coeff n = r ⟨_, m.coeff_mem_lem_6 a.2 n⟩ := (coeff_eq_lem_384 r).choose_spec a n
theorem poly_coeff_mem_lem_2 (h : T.PolynomialRingsNs64 j a.1) : SumStruct2 r a = monomial j (r a) := Polynomial.ext fun n => by
  rw [coeff_eq_lem_520, coeff_monomial, ← map_zero r, ← apply_ite r]
  exact congrArg r (Subtype.ext (by rw [apply_ite Subtype.val]; exact (congrArg (·.coeff n) (artin_galois_eq_lem_9866 h)).trans coeff_monomial))
theorem combinatorics_graph_eq_lem_770 {S : Type} [Ring S] {f g : m.A V ⊤ →+* S} (c : ∀ a, a.1 ∈ T.IsAbelianHeightsLePred24 V ⊤ → f a = g a) (z : ∀ i, f (zmodZmodDef_140 m V i) = g (zmodZmodDef_140 m V i))
    (a : m.A V ⊤) : f a = g a := by
  obtain ⟨b, h, e⟩ := m.core_arithmetic_le_lem_2526 (S := (f.eqLocus g).map (m.A V ⊤).subtype) (fun b k => ⟨⟨_, m.matrix_linear_mem_lem_932 k⟩, c _ ⟨b, ⟨k, trivial⟩, rfl⟩, rfl⟩)
    (fun i => ⟨_, z i, rfl⟩) a.2
  exact (Subtype.ext e : b = a) ▸ h
theorem convex_measure_eq_zero_lem_658 (h : a.1 ∈ T.IsAbelianHeightsLePred24 V ⊤) : T.PolynomialRingsNs64 0 a.1 := h.elim fun c e => e.2 ▸ matrix_linear_mem_lem_526 c
theorem combinatorics_graph_eq_lem_6178 (a : m.A V ⊤) : (SumStruct2 r a).eval 1 = r a := combinatorics_graph_eq_lem_770 (f := (evalRingHom 1).comp (SumStruct2 r))
  (fun a h => by simp [poly_coeff_mem_lem_2 (convex_measure_eq_zero_lem_658 h)]) (fun i => by simp [poly_coeff_mem_lem_2 (a := zmodZmodDef_140 m V i) (m.matrix_linear_mem_lem_1776 i)]) a
variable (R : ConvexMeasureNs1340 r)
include R
theorem combinatorics_graph_le_lem_148 {a b : m.A V ⊤} (h : r a = r b) : SumStruct2 r a = SumStruct2 r b := by
  have : m.coreArithmeticDef_62 V ⊤ ≤ RingHom.ker (SumStruct2 r) := Ideal.span_le.2 fun a ⟨c, l, e⟩ => show SumStruct2 r a = 0 by
    rw [poly_coeff_mem_lem_2 (e ▸ matrix_linear_mem_lem_526 c), (R.1 a).2 (MatrixLinearNs1644.ideal_coeff_mem_of_val_lem l a e), map_zero]
  exact sub_eq_zero.1 ((map_sub _ _ _).symm.trans (this ((R.1 _).1 (by rw [map_sub, h, sub_self]))))
theorem combinatorics_graph_iff_lem_396 : idealDerivDef_2 r j y ↔ ∀ a a', y * r a' = r a → SumStruct2 r a = monomial j y * SumStruct2 r a' := by
  refine ⟨fun ⟨d, b, b', h1, h2, h3, h4⟩ a a' e => mul_left_cancel₀ (a := monomial d (r b')) (by simpa) ?_, fun h => ?_⟩
  · rw [← mul_assoc, monomial_mul_monomial, mul_comm _ y, h4, ← poly_coeff_mem_lem_2 h1, ← poly_coeff_mem_lem_2 h2, ← map_mul, ← map_mul]
    exact combinatorics_graph_le_lem_148 R (by rw [map_mul, map_mul, ← e, ← h4]; ring)
  · obtain ⟨a, a', z, e⟩ := mvpoly_poly_exists_lem_126 R y
    obtain ⟨d, k⟩ := not_forall.1 (mt Polynomial.ext (show SumStruct2 r a' ≠ 0 from fun q => z (by rw [← combinatorics_graph_eq_lem_6178, q, eval_zero])))
    exact ⟨d, ⟨_, m.coeff_mem_lem_6 a.2 (d + j)⟩, ⟨_, m.coeff_mem_lem_6 a'.2 d⟩, coeff_eq_lem_306 _ _, coeff_eq_lem_306 _ _, coeff_eq_lem_520 (r := r) a' d ▸ k, by
      rw [← coeff_eq_lem_520, ← coeff_eq_lem_520, h a a' e, coeff_monomial_mul]⟩
theorem combinatorics_graph_exists_lem_498 {a a'} (z : r a' ≠ 0) (e : y * r a' = r a) (h : SumStruct2 r a = monomial j y * SumStruct2 r a') : idealDerivDef_2 r j y :=
  (combinatorics_graph_iff_lem_396 R).2 fun b b' e' => mul_left_cancel₀ (show SumStruct2 r a' ≠ 0 from fun q => z (by rw [← combinatorics_graph_eq_lem_6178, q, eval_zero])) (by
    rw [← mul_assoc, mul_comm (SumStruct2 r a') (monomial j y), ← h, ← map_mul, ← map_mul]
    exact combinatorics_graph_le_lem_148 R (by rw [map_mul, map_mul, ← e, ← e']; ring))
theorem polynomial_rings_iff_lem_164 (G : ArtinGaloisNs636 m V p) : ∃ i, r (zmodZmodDef_140 m V i) ≠ 0 := by
  obtain ⟨_, _, _, -, g⟩ := G.2
  obtain ⟨x, h⟩ := g.polynomial_rings_prop_of_mvpoly_poly_lem_412
  exact (val_exists_lem_138 h).imp fun i e z => (val_lt_lem_210 h.1 ((R.1 _).1 z)).ne e
theorem combinatorics_graph_prop_of_sum_lem_76 (G : ArtinGaloisNs636 m V p) {N : ℕ} (c : ℕ → m.A V ⊤) (h : ∀ i, T.PolynomialRingsNs64 (N - i) (c i).1) (z : ∃ i ≤ N, r (c i) ≠ 0)
    (e : ∑ i ∈ Finset.range (N + 1), r (c i) * y ^ i = 0) : idealDerivDef_2 r 1 y := by
  classical
  obtain ⟨i, hi⟩ := polynomial_rings_iff_lem_164 R G
  have : Infinite κ := .of_injective (fun n : ℕ => r (zmodZmodDef_140 m V i ^ n)) fun a b e => by
    have := congrArg natDegree (combinatorics_graph_le_lem_148 R e)
    simpa [poly_coeff_mem_lem_2 (a := zmodZmodDef_140 m V i) (m.matrix_linear_mem_lem_1776 i), hi] using this
  obtain ⟨a, a', z', q⟩ := mvpoly_poly_exists_lem_126 R y
  have CoreArithmeticNs3418 : (∑ i ∈ Finset.range (N + 1), monomial i (r (c i))) ≠ 0 := z.elim fun i k n => k.2 (by
    simpa [coeff_monomial, k.1] using congrArg (·.coeff i) n)
  have k := combinatorics_graph_le_lem_148 R (a := ∑ i ∈ Finset.range (N + 1), c i * a ^ i * a' ^ (N - i)) (b := 0) (by
    rw [map_zero, ← zero_mul (r a' ^ N), ← e, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i k => ?_
    rw [map_mul, map_mul, map_pow, map_pow, ← q, mul_pow, mul_assoc, mul_assoc, mul_assoc, pow_mul_pow_sub _ (Finset.mem_range_succ_iff.1 k)])
  have v0 : X * SumStruct2 r a' ≠ 0 := mul_ne_zero X_ne_zero fun q => z' (by rw [← combinatorics_graph_eq_lem_6178, q, eval_zero])
  obtain ⟨ρ, -, t⟩ := Finset.prod_eq_zero_iff.1 ((mul_eq_zero.1 (Polynomial.funext (q := 0) (p := X * SumStruct2 r a' *
    ∏ ρ ∈ (∑ i ∈ Finset.range (N + 1), monomial i (r (c i))).roots.toFinset, (SumStruct2 r a - C ρ * (X * SumStruct2 r a'))) fun t => by
      rw [eval_mul, eval_zero, mul_eq_zero, or_iff_not_imp_left, eval_prod]
      refine fun n => Finset.prod_eq_zero (i := (SumStruct2 r a).eval t / (X * SumStruct2 r a').eval t) (Multiset.mem_toFinset.2
        ((mem_roots CoreArithmeticNs3418).2 (mul_right_cancel₀ (pow_ne_zero N n) (.trans ?_ ((congrArg (eval t) k).trans (by simp))))))
        (by rw [eval_sub, eval_C_mul, div_mul_cancel₀ _ n, sub_self])
      rw [map_sum, eval_finsetSum, eval_finsetSum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i k => ?_
      rw [← pow_mul_pow_sub _ (Finset.mem_range_succ_iff.1 k), eval_monomial, mul_assoc, ← mul_assoc (_ ^ i), ← mul_pow,
        div_mul_cancel₀ _ n]
      simp [poly_coeff_mem_lem_2 (h i)]
      ring)).resolve_left v0)
  rw [sub_eq_zero] at t
  obtain rfl : y = ρ := mul_right_cancel₀ z' (q.trans (by simpa [combinatorics_graph_eq_lem_6178] using congrArg (eval 1) t))
  exact combinatorics_graph_exists_lem_498 R z' q (by rw [t, ← mul_assoc, C_mul_X_eq_monomial])

end PureShimura.SchemesCurvesNs.P
