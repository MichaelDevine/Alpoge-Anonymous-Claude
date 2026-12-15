import Proofs.CoreArithmetic.SchemesCurvesNs650ArtinGaloisEq

set_option autoImplicit false
noncomputable section
namespace PureShimura.PolynomialRingsNs526.SchemesCurvesNs650
open Matrix PureShimura.CoreArithmeticNs3762 ArtinGaloisNs530 IsLocalRing Filter Topology
open MatrixLinearNs2048 (IsConvexMeasureExistsPred152)
theorem witt_subspace_eq_zero_lem_8 {p : ℕ} {A : Type} [CommRing A] (c : CoreArithmeticNs782 p A) {r : A} (h : ∀ n : ℕ, (p : A) ^ n ∣ r) : r = 0 :=
  IsHausdorff.haus c.toIsHausdorff r fun n => by
    simpa [SModEq.zero, Ideal.span_singleton_pow, Ideal.mem_span_singleton] using h n
theorem zmod_eq_of_measurable_lem (supp_coeff_eq_lem_16 : IsMatrixExistsPred16) {p : ℕ} [Fact p.Prime] (v : CoreArithmeticNs226 p) (V : CoreArithmeticNs782 p v.V) {A : Type} [CommRing A] (c : CoreArithmeticNs782 p A) {z : ℂ}
    (a : IsAlgebraic ℚ z) (k : z ∈ artinGaloisDef_584 v) : ∃ (m : ℕ) (r : A), ∀ x : A →+* v.V, (x r : ℂ) = p ^ m * z := by
  have hp : p.Prime := Fact.out
  have p0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
  obtain ⟨m, o⟩ : ∃ m : ℕ, (p : ℂ) ^ m * z ∈ v.V := by
    obtain ⟨n, n0, i⟩ := ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).2 a).exists_integral_multiple
    obtain ⟨w, e⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral (R := v.V) i.tower_top
    obtain ⟨m, n', c, rfl⟩ := WfDvdMonoid.max_power_factor n0 (Nat.prime_iff_prime_int.1 hp).irreducible
    obtain ⟨s, t, q⟩ := (Nat.prime_iff_prime_int.1 hp).irreducible.coprime_iff_not_dvd.2 c
    obtain ⟨u, u1⟩ := ((residue_ne_zero_iff_isUnit (n' : v.V)).1 fun y => by
      simpa [val_eq_zero_lem_4, y, -map_intCast, -map_natCast] using congrArg (fun t : ℤ => residue v.V t) q).exists_right_inv
    have core_arithmetic_eq_lem_20322 : (n' : ℂ) * u = 1 := congrArg Subtype.val u1
    rw [zsmul_eq_mul] at e
    push_cast at e
    exact ⟨m, (by linear_combination (u : ℂ) * e + (p ^ m * z) * core_arithmetic_eq_lem_20322 : algebraMap v.V ℂ w * u = p ^ m * z) ▸ (w * u).2⟩
  have st : ∀ n : ℕ, ∃ t : ℤ, ((p : ℂ) ^ m * z - t) / p ^ n ∈ v.V := fun n => by
    induction n with
    | zero => exact ⟨0, by simpa using o⟩
    | succ n ih =>
      obtain ⟨t, w⟩ := ih
      obtain ⟨t', w'⟩ := (supp_coeff_eq_lem_16 p v.V hp v.lt).1 _ w (mem_algebraicClosure_iff.1 (div_mem (sub_mem (mul_mem (pow_mem (natCast_mem _ p) m)
        (mem_algebraicClosure_iff.2 a)) (intCast_mem _ t)) (pow_mem (natCast_mem _ p) n))) fun σ u => by
          simp [show σ z = z from Subring.mem_iInf.1 (Subring.mem_iInf.1 k σ) u]
      exact ⟨t + p ^ n * t', by convert w' using 1; push_cast; field_simp; ring⟩
  choose t ht using st
  have d : ∀ n, (p : v.V) ^ n ∣ ⟨_, o⟩ - t n := fun n => ⟨⟨_, ht n⟩, Subtype.ext (mul_div_cancel₀ _ (pow_ne_zero n p0)).symm⟩
  have mvpoly_poly_tot_deg_le_lem_236 : ∀ (n : ℕ) (b : ℤ), (p : v.V) ^ n ∣ b → (p : ℤ) ^ n ∣ b := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      rintro b ⟨w, e⟩
      obtain ⟨b, rfl⟩ := ih b ⟨_, e.trans (by rw [pow_succ, mul_assoc])⟩
      rw [Int.cast_mul, Int.cast_pow, Int.cast_natCast, pow_succ, mul_assoc] at e
      refine pow_succ (p : ℤ) n ▸ mul_dvd_mul_left _ (by_contra fun y => ?_)
      obtain ⟨s, t, q⟩ := (Nat.prime_iff_prime_int.1 hp).irreducible.coprime_iff_not_dvd.2 y
      simpa [val_eq_zero_lem_4, mul_left_cancel₀ (pow_ne_zero n (Nat.cast_ne_zero.2 hp.ne_zero)) e, -map_intCast, -map_natCast] using
        congrArg (fun t : ℤ => residue v.V t) q
  obtain ⟨r, hr⟩ := IsPrecomplete.prec c.toIsPrecomplete (f := fun n => (t n : A)) fun {i j} l => by
    simpa [SModEq.sub_mem, Ideal.span_singleton_pow, Ideal.mem_span_singleton] using map_dvd (Int.castRingHom A)
      (mvpoly_poly_tot_deg_le_lem_236 i (t i - t j) (by simpa using dvd_sub ((pow_dvd_pow _ l).trans (d j)) (d i)))
  refine ⟨m, r, fun x => congrArg Subtype.val (sub_eq_zero.1 (witt_subspace_eq_zero_lem_8 V (r := ⟨_, o⟩ - x r) fun n => ?_)).symm⟩
  have : (p : A) ^ n ∣ t n - r := by simpa [SModEq.sub_mem, Ideal.span_singleton_pow, Ideal.mem_span_singleton] using hr n
  simpa using dvd_add (d n) (by simpa using map_dvd x this : (p : v.V) ^ n ∣ t n - x r)

theorem IsAbsExistsPred10 (cl : IsMatrixLinearEqPred1916) (supp_coeff_eq_lem_16 : IsMatrixExistsPred16) (absDef_436 : IsMatrixLinearIffPred150) : IsMatrixLinearEventuallyPred20 := by
  intro D C s K W l H N A p _ v V M R _ δ a ι h
  have p0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have s1 : ∀ r, ¬ (p : a.R) ∣ r → ∃ x y E, a.ArtinGaloisNs2186 x y E ∧ IsUnit (x r) := fun r n => by
    obtain ⟨r₀, w, o⟩ := h.cp.2.2.1 r
    obtain ⟨x, y, t, u⟩ := (absDef_436 D C s K W l H N A p v V M R δ).2.2.2 R (.id R) δ.matrixLinearDef_1292 r₀ fun ⟨w', e⟩ =>
      n ⟨w + ι w', by rw [mul_add, ← o, e, map_mul, map_natCast, sub_add_cancel]⟩
    obtain ⟨x, rfl, -⟩ := ((cl p _ _ _ Fact.out δ.matrixLinearDef_1292).2 _ ι h.cp).2.2.2.2.1 _ x V.pr.2.2.1
    refine ⟨x, y, _, (h.on _ _ _).2 ⟨t, rfl⟩, (residue_ne_zero_iff_isUnit _).1 ?_⟩
    rw [eq_add_of_sub_eq o, map_add, map_add, map_mul, map_mul, map_natCast x, val_eq_zero_lem_4, zero_mul, zero_add]
    exact (residue_ne_zero_iff_isUnit _).2 u
  have s2 : ∀ r, (∀ x y E, a.ArtinGaloisNs2186 x y E → x r = 0) → r = 0 := fun r z => witt_subspace_eq_zero_lem_8 a.tendsto_eq_lem_400 fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      obtain ⟨r, rfl⟩ := ih
      refine pow_succ (p : a.R) n ▸ mul_dvd_mul_left _ (by_contra fun y => ?_)
      obtain ⟨x, y, E, o, u⟩ := s1 r y
      simpa [u.ne_zero, (Fact.out : p.Prime).ne_zero] using z x y E o
  have pt : ∀ x y E, a.ArtinGaloisNs2186 x y E → W.ArtinGaloisNs1088 y (polynomialRingsDef_562 v ((x.comp ι).comp δ.φ)) := fun x y E o => ((h.on _ _ _).1 o).1.tensor_liouville_le_lem_2 δ.primeDef_224.le
  refine ⟨s1, s2, fun f₀ e => ?_, ?_⟩
  · have c : SchemesCurvesNs6 a (W.i δ.j) fun l => ι (δ.φ (f₀ l)) := fun x y E o => have t := pt x y E o
      ⟨A.complex_analytic_eq_lem_4 t, fun l => (t _).matrix_linear_eq_of_mvpoly_poly_lem_8 (e l ▸ A.schemes_curves_le_lem_308 t.convex_measure_mem_lem_12 (A.complex_analytic_eq_lem_4 t).2.1 l)⟩
    refine ⟨c, fun i f c' l => sub_eq_zero.1 (s2 _ fun x y E o => Subtype.ext ?_)⟩
    have := (c' x y E o).1.2.1
    rw [map_sub, map_mul]
    change (x (f l) : ℂ) * x _ - x _ = 0
    rw [(c' x y E o).2, (c x y E o).2, (c x y E o).2]
    field_simp
    ring
  let PolynomialRingsNs756 := fun (b : W.F) (r : Localization.Away (p : a.R)) => ∀ x y E (z : Localization.Away (p : a.R) →+* ℂ), a.ArtinGaloisNs2186 x y E →
    z.comp (algebraMap _ _) = polynomialRingsDef_562 v x → W.PolynomialRingsNs1928 y b (z r)
  have un : ∀ {b r r'}, PolynomialRingsNs756 b r → PolynomialRingsNs756 b r' → r = r' := fun {b r r'} q q' => by
    obtain ⟨n, w, e⟩ := IsLocalization.Away.surj (p : a.R) (r - r')
    rw [s2 w fun x y E o => Subtype.ext (by
      have u := IsLocalization.Away.lift_comp (S := Localization.Away (p : a.R)) (p : a.R) (g := polynomialRingsDef_562 v x) (by simpa using p0)
      refine (DFunLike.congr_fun u w).symm.trans ?_
      rw [RingHom.comp_apply, ← e, map_mul, map_sub, (q x y E _ o u).matrix_linear_eq_of_mvpoly_poly_lem_8 (q' x y E _ o u), sub_self, zero_mul]
      rfl), map_zero] at e
    exact sub_eq_zero.1 (((IsLocalization.Away.algebraMap_isUnit (p : a.R)).pow n).mul_left_eq_zero.1 e)
  have r1 : PolynomialRingsNs756 1 1 := fun x y E z o _ => (map_one z).symm ▸ witt_subspace_eq_lem_1190 (pt x y E o).convex_measure_mem_lem_12
  have abelianHeightsDef_526 : PolynomialRingsNs756 0 0 := fun x y E z o _ => (map_zero z).symm ▸ polynomial_rings_iff_lem_318 (pt x y E o).convex_measure_mem_lem_12
  have core_arithmetic_eq_lem_13686 : ∀ {b b' r r'}, PolynomialRingsNs756 b r → PolynomialRingsNs756 b' r' → PolynomialRingsNs756 (b * b') (r * r') := fun q q' x y E z o u =>
    (map_mul z _ _).symm ▸ (q x y E z o u).mul (q' x y E z o u)
  have mvpoly_poly_tot_deg_exists_lem_18 : ∀ {b b' r r'}, PolynomialRingsNs756 b r → PolynomialRingsNs756 b' r' → PolynomialRingsNs756 (b + b') (r + r') := fun q q' x y E z o u =>
    (map_add z _ _).symm ▸ (q x y E z o u).add (q' x y E z o u)
  have matrixLinearDef_666 : ∀ b : W.S δ.j, PolynomialRingsNs756 b (algebraMap a.R _ (ι (δ.φ b))) := fun b x y E z o u =>
    (congrArg (W.PolynomialRingsNs1928 y b) (DFunLike.congr_fun u _)).mpr (pt x y E o b)
  choose κ hκ using show W.S δ.j ⊔ IsAbelianHeightsLePred24 W.F (artinGaloisDef_584 v) ≤
    { carrier := {b | ∃ r, PolynomialRingsNs756 b r}
      one_mem' := ⟨_, r1⟩
      zero_mem' := ⟨_, abelianHeightsDef_526⟩
      neg_mem' := fun ⟨r, q⟩ => ⟨-r, fun x y E z o u => (map_neg z _).symm ▸ (q x y E z o u).mvpoly_poly_eq_lem_14⟩
      mul_mem' := fun ⟨_, q⟩ ⟨_, q'⟩ => ⟨_, core_arithmetic_eq_lem_13686 q q'⟩
      add_mem' := fun ⟨_, q⟩ ⟨_, q'⟩ => ⟨_, mvpoly_poly_tot_deg_exists_lem_18 q q'⟩ } from sup_le (fun b u => ⟨_, matrixLinearDef_666 ⟨b, u⟩⟩) (abelian_heights_le_lem_778 fun c u => by
    obtain ⟨m, r, e⟩ := zmod_eq_of_measurable_lem supp_coeff_eq_lem_16 v V.pr.2.2.1 a.tendsto_eq_lem_400 (mem_algebraicClosure_iff.1 c.2) u
    obtain ⟨w, e'⟩ := ((IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (p : a.R)) (p : a.R)).pow m).exists_right_inv
    refine ⟨algebraMap a.R _ r * w, fun x y E z o q => (congrArg (W.PolynomialRingsNs1928 y _) ?_).mpr (A.polynomial_rings_iff_lem_382 (pt x y E o).convex_measure_mem_lem_12 c)⟩
    have := congrArg z e'
    rw [map_mul, map_pow, map_natCast, map_natCast, map_one] at this
    rw [map_mul, show z (algebraMap a.R _ r) = _ from (DFunLike.congr_fun q r).trans (e x), mul_right_comm, this, one_mul])
  exact ⟨⟨⟨⟨fun b => κ b.2, un (hκ _) r1⟩, fun b b' => un (hκ _) (core_arithmetic_eq_lem_13686 (hκ b.2) (hκ b'.2))⟩, un (hκ _) abelianHeightsDef_526,
    fun b b' => un (hκ _) (mvpoly_poly_tot_deg_exists_lem_18 (hκ b.2) (hκ b'.2))⟩, RingHom.ext fun b => un (hκ _) (matrixLinearDef_666 b), fun x y E z o u b => hκ b.2 x y E z o u⟩

theorem combinatoricsGraphDef_290 (de : IsAnalyticDerivExistsPred) (complexAnalyticDef_58 : IsMatrixIffPred16) (cl : IsMatrixLinearEqPred1916) (im : DiffStruct) (co : IsConvexMeasureExistsPred152) (polynomialRingsDef_692 : IsMatrixLinearEventuallyPred20) : PolynomialRingsNs2338 := by
  classical
  rintro D C s K W l H N A p _ v V 𝒢 - M a ⟨R, _, δ, ι, h⟩
  obtain ⟨d, a₀, b⟩ := ArtinGaloisStruct12 δ de co A
  have inj := ((cl p _ _ _ Fact.out δ.matrixLinearDef_1292).2 _ ι h.cp).1
  refine ⟨_, _, ((polynomialRingsDef_692 D C s K W l H N A p v V M R δ a ι h).2.2.1 (fun l => ⟨_, A.schemes_curves_mem_lem_286 l⟩) fun _ => rfl).1, ⟨ι.range, fun _ => ⟨_, rfl⟩,
    fun j => ⟨⟨_, (h.t j).1.symm⟩, fun c => ⟨_, (congrFun (b.convex_measure_prop_lem_1812 h j).1 c).symm⟩⟩, fun r => (h.cp.2.2.1 r).elim fun r₀ u =>
      ⟨_, ⟨r₀, rfl⟩, u⟩, fun x y E w o ar polynomial_rings_lt_lem_158 => ?_⟩, fun g u => ?_⟩
  · obtain ⟨t, rfl⟩ := (h.on _ _ _).1 o
    obtain ⟨ε, e⟩ := A.abs_ne_zero_of_mvpoly_poly_lem_22 δ.j y _ w (t.tensor_liouville_le_lem_2 δ.primeDef_224.le) ar polynomial_rings_lt_lem_158
    obtain ⟨ξ, x0, e'⟩ := im _ _ δ.φ ε (polynomialRingsDef_562 v (x.comp ι)) (ArtinGaloisNs2300.measurableDef_2 complexAnalyticDef_58 A δ).1 ((t.tensor_liouville_le_lem_2 δ.primeDef_224.le).matrix_linear_eq_of_mvpoly_poly_lem_8 (polynomial_rings_lt_lem_158 ▸ e.self_of_nhds.1))
      (e.mono fun _ q => q.2.1)
    have k : ∀ z r, Function.extend ι (ξ z) (polynomialRingsDef_562 v x) (ι r) = ξ z r := fun z => inj.extend_apply _ _
    refine ⟨fun z => Function.extend ι (ξ z) (polynomialRingsDef_562 v x), fun z => δ.g.map (ξ z) * W.E δ.j (w z), fun r => ?_, by
      beta_reduce; rw [x0, polynomial_rings_lt_lem_158], ?_⟩
    · by_cases m : ∃ r₀, ι r₀ = r
      · obtain ⟨r₀, rfl⟩ := m
        exact (k 0 r₀).trans (DFunLike.congr_fun x0 r₀)
      · exact Function.extend_apply' _ _ _ m
    filter_upwards [e, e', e'.eventually_nhds] with z ⟨t₁, _, t₂⟩ ⟨q, polynomial_rings_prop_lem_664⟩ q'
    obtain ⟨c1, c2⟩ := b.ch (ξ z) (.mk' (fun r => deriv (ξ · r) z) fun r r' => by
      simp only [map_add]; exact deriv_add (polynomial_rings_prop_lem_664 r) (polynomial_rings_prop_lem_664 r')) fun r r' => by
      simp only [AddMonoidHom.mk'_apply, map_mul]; exact (deriv_mul (polynomial_rings_prop_lem_664 r) (polynomial_rings_prop_lem_664 r')).trans (add_comm _ _)
    simp only [AddMonoidHom.mk'_apply] at c1 c2
    simp only [fun j => (h.t j).1, fun j => (b.convex_measure_prop_lem_1812 h j).1, Function.comp_apply, k]
    refine ⟨((A.fr δ.j _ _ t₁).2.1 _ (q ▸ core_arithmetic_exists_lem_2 _ δ.iso)).1, fun j => (DFunLike.congr_fun q _).trans ((t₁ _).matrix_linear_eq_of_mvpoly_poly_lem_8
      (A.schemes_curves_le_lem_308 t₁.convex_measure_mem_lem_12 (A.complex_analytic_ne_zero_lem_72 t₁.convex_measure_mem_lem_12 t₁.le) j)), ?_, fun i j => ?_⟩
    · rintro _ ⟨r, rfl⟩
      simp only [fun j => (b.convex_measure_prop_lem_1812 h j).2, k]
      refine ⟨fun j => ⟨_, rfl⟩, c1 r ▸ (polynomial_rings_prop_lem_664 r).hasDerivAt, ?_⟩
      rintro _ ⟨r', rfl⟩
      simp only [← map_add, ← map_mul, k, and_self]
    · have de : ∀ r, deriv (ε · r) z = deriv (ξ · (δ.φ r)) z := fun r =>
        Filter.EventuallyEq.deriv_eq (q'.mono fun _ u => (DFunLike.congr_fun u.1 r).symm)
      simp only [de, ← q] at t₂
      rw [← Matrix.mul_assoc]
      have matrix_linear_eq_lem_12938 := congrArg (· * W.E δ.j (w z)) c2
      beta_reduce at matrix_linear_eq_lem_12938
      rw [Matrix.add_mul, Matrix.mul_assoc] at matrix_linear_eq_lem_12938
      exact (HasDerivAt.fun_sum (u := Finset.univ) fun n _ => (polynomial_rings_prop_lem_664 (δ.g i n)).hasDerivAt.mul (t₂ n j)).congr_deriv
        (Finset.sum_add_distrib.trans (congrFun₂ matrix_linear_eq_lem_12938 i j))
  · obtain ⟨n, c, f, e⟩ := V.norm_le_of_abs_lem_20 M δ.j g δ.primeDef_224.val_lt_lem_294.1 δ.core_arithmetic_eq_of_prime_lem_4 u
    let T : Subring W.F :=
      { carrier := {b | ∃ (J : Type) (_ : Fintype J) (c : J → v.V) (r : J → a.R), ∀ x y E, a.ArtinGaloisNs2186 x y E →
          W.PolynomialRingsNs1928 y b (∑ i, c i * x (r i) : v.V)}
        one_mem' := ⟨Unit, inferInstance, 1, 1, fun x y E o => by simpa using witt_subspace_eq_lem_1190 ((h.on _ _ _).1 o).1.convex_measure_mem_lem_12⟩
        zero_mem' := ⟨Unit, inferInstance, 0, 0, fun x y E o => by simpa using polynomial_rings_iff_lem_318 ((h.on _ _ _).1 o).1.convex_measure_mem_lem_12⟩
        neg_mem' := fun ⟨J, _, c, r, q⟩ => ⟨J, inferInstance, -c, r, fun x y E o => by simpa using (q x y E o).mvpoly_poly_eq_lem_14⟩
        mul_mem' := fun ⟨J, _, c, r, q⟩ ⟨J', _, c', r', q'⟩ => ⟨J × J', inferInstance, fun i => c i.1 * c' i.2, fun i => r i.1 * r' i.2,
          fun x y E o => by
            simp only [map_mul, mul_mul_mul_comm (c _) (c' _), Fintype.sum_prod_type, ← Finset.sum_mul_sum]
            exact (q x y E o).mul (q' x y E o)⟩
        add_mem' := fun ⟨J, _, c, r, q⟩ ⟨J', _, c', r', q'⟩ => ⟨J ⊕ J', inferInstance, Sum.elim c c', Sum.elim r r', fun x y E o => by
          rw [Fintype.sum_sum_type]; exact (q x y E o).add (q' x y E o)⟩ }
    have l1 : δ.S ≤ T := fun b m => ⟨Unit, inferInstance, 1, fun _ => ι (δ.lam ⟨b, m⟩), fun x y E o => by
      simpa using ((h.on _ _ _).1 o).1 ⟨b, m⟩⟩
    choose J _ c' r q using sup_le (δ.primeDef_224.le.trans l1) (δ.primeDef_224.full.trans (sup_le l1 (abelian_heights_le_lem_778 fun c m => ⟨Unit, inferInstance,
      fun _ => ⟨_, m⟩, 1, fun x y E o => by simpa using A.polynomial_rings_iff_lem_382 ((h.on _ _ _).1 o).1.convex_measure_mem_lem_12 c⟩)))
    let k := (Fintype.equivFin (Σ i, J (f i).2)).symm
    refine ⟨_, fun i => c (k i).1 * c' _ (k i).2, fun i => r _ (k i).2, fun x y E o => ?_⟩
    have t := artin_galois_eq_of_prime_lem_122 ((h.on _ _ _).1 o).1.convex_measure_mem_lem_12 fun b m => (q m x y E o).convex_measure_mem_lem_12
    rw [e y _ t, k.sum_comp fun i => c i.1 * c' _ i.2 * x (r _ i.2), Fintype.sum_sigma]
    simp only [mul_assoc, ← Finset.mul_sum, fun i => (t (f i)).matrix_linear_eq_of_mvpoly_poly_lem_8 (q (f i).2 x y E o)]
    exact (map_sum v.V.subtype (fun i => c i * ∑ j, c' (f i).2 j * x (r (f i).2 j)) _).symm

end PureShimura.PolynomialRingsNs526.SchemesCurvesNs650
