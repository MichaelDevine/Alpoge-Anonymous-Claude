import Proofs.SchemesCurves.SchemesCurvesNs650MatrixSumEq
import Proofs.SchemesCurves.PolynomialRingsNs526SchemesCurves280

set_option autoImplicit false
noncomputable section
namespace PureShimura.PolynomialRingsNs526.SchemesCurvesNs650
open Matrix PureShimura.CoreArithmeticNs3762 ArtinGaloisNs530 IsLocalRing
open MatrixLinearNs2048 (IsConvexMeasureExistsPred152)
variable {D : PolynomialRingsNs280} {C : D.LinearRecurrenceNs6} {s : WittSubspaceNs8} {K : CoreArithmeticNs2402} {W : ArtinGaloisNs530 D C s K} {l N p M : ℕ} {H : PolynomialRingsNs1684.ArtinGaloisNs1828 s.N l} {v : CoreArithmeticNs226 p}
  {y y' : IsPolynomialRingsEqPred490 D.n ℝ} {a b : W.F}
theorem artin_galois_eq_lem_202 {z z' : v.V} : residue v.V z = residue v.V z' ↔ v.V.valuation (z - z' : ℂ) < 1 := by
  rw [← sub_eq_zero, ← map_sub, residue_eq_zero_iff, v.V.valuation_lt_one_iff]; rfl
theorem val_eq_zero_lem_4 : residue v.V p = 0 := (residue_eq_zero_iff _).2 ((v.V.valuation_lt_one_iff _).2 v.lt)
variable (W v) in
def ArtinGaloisNs2082 (m : y ∈ D.X) (m' : y' ∈ D.X) : Subring W.F where
  carrier := {a | ∃ z z' : v.V, W.PolynomialRingsNs1928 y a z ∧ W.PolynomialRingsNs1928 y' a z' ∧ residue v.V z = residue v.V z'}
  one_mem' := ⟨1, 1, witt_subspace_eq_lem_1190 m, witt_subspace_eq_lem_1190 m', rfl⟩
  zero_mem' := ⟨0, 0, polynomial_rings_iff_lem_318 m, polynomial_rings_iff_lem_318 m', rfl⟩
  neg_mem' := fun ⟨z, z', a, b, c⟩ => ⟨-z, -z', a.mvpoly_poly_eq_lem_14, b.mvpoly_poly_eq_lem_14, by rw [map_neg, map_neg, c]⟩
  mul_mem' := fun ⟨z, z', a, b, c⟩ ⟨w, w', a', b', c'⟩ => ⟨z * w, z' * w', a.mul a', b.mul b', by rw [map_mul, map_mul, c, c']⟩
  add_mem' := fun ⟨z, z', a, b, c⟩ ⟨w, w', a', b', c'⟩ => ⟨z + w, z' + w', a.add a', b.add b', by rw [map_add, map_add, c, c']⟩
theorem core_arithmetic_exists_of_coprime_lem_14 {F : Type} [Field F] {U : Subring F} {x : F} (i : IsIntegral U x) (m : x⁻¹ ∈ U) : x ∈ U := by
  rcases eq_or_ne x 0 with rfl | x0
  · exact zero_mem _
  obtain ⟨f, mvpolyPolyDef_182, z⟩ := i
  rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, mvpolyPolyDef_182.coeff_natDegree, map_one, one_mul, add_eq_zero_iff_neg_eq] at z
  refine (congrArg (· ∈ U) (mul_right_cancel₀ (pow_ne_zero f.natDegree x0) ?_)).mpr (neg_mem (sum_mem (t := Finset.range f.natDegree)
    fun i _ => mul_mem (f.coeff i).2 (pow_mem m (f.natDegree - (i + 1)))))
  rw [neg_mul, Finset.sum_mul]
  refine (congrArg (x * ·) z.symm).trans ?_
  beta_reduce
  rw [mul_neg, Finset.mul_sum]
  refine congrArg _ (Finset.sum_congr rfl fun i a => ?_)
  rw [inv_pow, pow_sub₀ _ x0 (Finset.mem_range.1 a), mul_inv, inv_inv, mul_assoc, mul_right_comm, inv_mul_cancel₀ (pow_ne_zero _ x0),
    one_mul, pow_succ', mul_left_comm]
  rfl
variable (A : W.SchemesCurvesNs726 H N) {m : y ∈ D.X} {m' : y' ∈ D.X}
include A
theorem core_arithmetic_mem_lem_1158 (h : a ∈ ArtinGaloisNs2082 W v m m') (n : a ≠ 0) (i : a⁻¹ ∈ W.MatrixLinearNs1510 y v.V.toSubring) : a⁻¹ ∈ ArtinGaloisNs2082 W v m m' := by
  obtain ⟨z, z', e, e', c⟩ := h
  obtain ⟨w, u, f⟩ := (schemes_curves_iff_lem_132 m).1 i
  have o : z * ⟨w, u⟩ = 1 := Subtype.ext ((e.mul f).matrix_linear_eq_of_mvpoly_poly_lem_8 ((mul_inv_cancel₀ n).symm ▸ witt_subspace_eq_lem_1190 m))
  have r := (residue_ne_zero_iff_isUnit z).2 (.of_mul_eq_one _ o)
  obtain ⟨w', o'⟩ := ((residue_ne_zero_iff_isUnit z').1 (c ▸ r)).exists_right_inv
  have o₁ : (z' : ℂ) * w' = 1 := congrArg Subtype.val o'
  exact ⟨⟨w, u⟩, w', f, eq_inv_of_mul_eq_one_right o₁ ▸ A.core_arithmetic_eq_lem_90 e' (left_ne_zero_of_mul_eq_one o₁),
    mul_left_cancel₀ r (by rw [← map_mul, o, c, ← map_mul, o'])⟩
theorem core_arithmetic_le_lem_4710 : IsAbelianHeightsLePred24 W.F v.V.toSubring ≤ ArtinGaloisNs2082 W v m m' := abelian_heights_le_lem_778 fun c u => ⟨⟨_, u⟩, ⟨_, u⟩, A.polynomial_rings_iff_lem_382 m c, A.polynomial_rings_iff_lem_382 m' c, rfl⟩
theorem core_arithmetic_le_lem_5878 (V : W.PolynomialRingsNs172 N v) {j S} (L : W.IsSumExistsPred v.V M j S) {ε : S →+* v.V} (t : W.ArtinGaloisNs1088 y (polynomialRingsDef_562 v ε)) (h : IsMultiplicativeSpectrumPoint v C M 0 y y') :
    S ≤ ArtinGaloisNs2082 W v m m' := by
  obtain ⟨i, c, c', q⟩ := h
  obtain ⟨lv, sl, h, h1, h0, h2, h3⟩ := L.val_lt_lem_294
  have c₀ := A.complex_analytic_eq_lem_4 (ε := ε.comp (Subring.inclusion L.le)) (t.tensor_liouville_le_lem_2 L.le)
  have core_arithmetic_eq_of_matrix_lem_184 := ((A.reg y m i).1 c.2.1).1
  have k : W.B v.V.toSubring M i ≤ ArtinGaloisNs2082 W v m m' := fun b u => by
    obtain ⟨g, g1, g2⟩ := V.norm_le_of_abs_lem_10 M i lv b u
    refine ⟨⟨_, g1.1 y c⟩, ⟨_, g1.1 y' c'⟩, g2 y m c.2.1, g2 y' m' c'.2.1, artin_galois_eq_lem_202.2 (q g (by simpa using g1) fun γ w x n z => ?_)⟩
    have e := A.schemes_curves_mem_lem_206 w.1 u.1 (g2 x n z)
    have f := (((A.val 1 _ (matrix_linear_mem_lem_924 w.1) i i).2 x n).2 z).1
    rw [A.schemes_curves_eq_lem_1784 (core_arithmetic_le_lem_6248 lv.2 w.1), div_self core_arithmetic_eq_of_matrix_lem_184, core_arithmetic_eq_lem_4192] at f
    exact (g2 _ e.1 fun o => by simpa [o] using f.matrix_linear_eq_of_mvpoly_poly_lem_8 (witt_subspace_eq_lem_1190 n)).matrix_linear_eq_of_mvpoly_poly_lem_8 e
  have fb := A.schemes_curves_exists_lem_230 lv.2 (schemes_curves_le_lem_324 (O := v.V.toSubring) (i := i) (W.i j))
  have linear_recurrence_eq_lem_96 : W.f i (W.i j) ≠ 0 := div_ne_zero (A.prod_ne_zero_lem_6 j) core_arithmetic_eq_of_matrix_lem_184
  have k₀ : W.B v.V.toSubring M (W.i j) ≤ ArtinGaloisNs2082 W v m m' := fun b u => schemes_curves_ne_zero_lem_34 fb linear_recurrence_eq_lem_96 k (core_arithmetic_mem_lem_1158 A (k fb) linear_recurrence_eq_lem_96 ((schemes_curves_iff_lem_132 m).2
    ⟨_, c₀.2.2.1 i, (congrArg (W.PolynomialRingsNs1928 y · _) (inv_div (W.ζ 1 (W.i j)) (W.ζ 1 i))).mpr (A.schemes_curves_le_lem_308 m c₀.2.1 i)⟩)) ((polynomial_rings_prop_of_matrix_det_lem_6 u.2 i).imp fun n w => ⟨mul_mem (pow_mem fb.1 n) u.1, w⟩)
  have hb : h ∈ W.B v.V.toSubring M (W.i j) := ⟨h1, (h3 1 (one_mem _)).elim fun n w => .of_pow n.succ_pos (mul_one (h ^ (n + 1)) ▸ w :)⟩
  have polynomial_rings_eq_lem_1228 : ArtinGaloisNs2082 W v m m' ≤ W.MatrixLinearNs1510 y v.V.toSubring := fun _ ⟨z, _, e, _⟩ => (schemes_curves_iff_lem_132 m).2 ⟨_, z.2, e⟩
  exact fun b u => schemes_curves_ne_zero_lem_34 hb h0 k₀ (core_arithmetic_mem_lem_1158 A (k₀ hb) h0 (core_arithmetic_exists_of_coprime_lem_14 (matrix_linear_prop_lem_234 (sup_le (fun x w => (schemes_curves_iff_lem_132 m).2 ⟨_, (ε ⟨x, w⟩).2, t ⟨x, w⟩⟩)
    ((core_arithmetic_le_lem_4710 A).trans polynomial_rings_eq_lem_1228)) h2) ((inv_inv h).symm ▸ polynomial_rings_eq_lem_1228 (k₀ hb)))) ((h3 b u).elim fun n w => ⟨_, mul_mem (pow_mem h1 _) (sl u), w⟩)
theorem core_arithmetic_eq_of_coprime_lem_4 (V : W.PolynomialRingsNs172 N v) {j S} (L : W.IsSumExistsPred v.V M j S) (c : M.Coprime p) (h : S ≤ ArtinGaloisNs2082 W v m m') : IsMultiplicativeSpectrumPoint v C M 0 y y' := by
  have k := sup_le (L.le.trans h) (L.full.trans (sup_le h (core_arithmetic_le_lem_4710 A)))
  choose z z' e e' q using k
  obtain ⟨ε, t⟩ := schemes_curves_le_lem_30 v fun x w => ⟨_, (z w).2, e w⟩
  obtain ⟨ε', t'⟩ := schemes_curves_le_lem_30 v fun x w => ⟨_, (z' w).2, e' w⟩
  refine ⟨_, A.complex_analytic_eq_lem_4 (ε := ε.comp (Subring.inclusion le_sup_left)) (t.tensor_liouville_le_lem_2 _), A.complex_analytic_eq_lem_4 (ε := ε'.comp (Subring.inclusion le_sup_left)) (t'.tensor_liouville_le_lem_2 _),
    fun f u _ => ?_⟩
  obtain ⟨n, a, b, w⟩ := V.norm_le_of_abs_lem_20 M j f L.val_lt_lem_294.1 c (by simpa using u)
  have := artin_galois_eq_lem_202.1 (show residue v.V (∑ i, a i * ε (b i)) = residue v.V (∑ i, a i * ε' (b i)) by
    simp only [map_sum, map_mul, fun x => show ε x = z x.2 from Subtype.ext ((t x).matrix_linear_eq_of_mvpoly_poly_lem_8 (e x.2)),
      fun x => show ε' x = z' x.2 from Subtype.ext ((t' x).matrix_linear_eq_of_mvpoly_poly_lem_8 (e' x.2)), q])
  rw [w y _ t, w y' _ t']
  simpa using this
omit A

theorem core_arithmetic_eq_lem_1822 (de : IsAnalyticDerivExistsPred) (complexAnalyticDef_58 : IsMatrixIffPred16) (cl : IsMatrixLinearEqPred1916) (he : SchemesCurvesStruct180) (pt : ArtinGaloisNs26) (co : IsConvexMeasureExistsPred152) : IsPrimeExistsPred118 := by
  intro D C s K W l H N A p _ v V M R _ δ R' _ ι c
  obtain ⟨-, _, -, measurableDef_2, ex, derivDef_58, un⟩ := (cl p _ _ _ Fact.out δ.matrixLinearDef_1292).2 _ ι c
  obtain ⟨d, a₀, b⟩ := ArtinGaloisStruct12 δ de co A
  choose d' hd using fun i => derivDef_58 (d i)
  have dt : ∀ i j, d' i (ι (δ.φ ((W.P δ.j).t j))) = if i = j then 1 else 0 := fun i j =>
    (hd i _).trans ((congrArg ι (b.du.1 i j)).trans (by simp [apply_ite ι]))
  have cn := fun i => (b.cn ι (d' i) (ι ∘ a₀ i)).2 (by simp only [dt]; simp)
  obtain ⟨-, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩ := co s _ _ _ _ (A.measurableDef_2 δ.j).2.1 (matrix_det_eq_lem_296 (ι.comp δ.φ) (A.measurableDef_2 δ.j).2.2.1) _ (matrix_eq_lem_2716 ι δ.iso.1)
  have core_arithmetic_ne_zero_lem_70 := fun ε => (pt D C s K W l H N A δ.j).2.2 v.V M δ.S ε δ.primeDef_224
  have hs := c.2.1.toIsHausdorff
  refine ⟨⟨R', c.2.1, c.1, _, measurableDef_2, d', dt, _, fun i j => congrFun (linear_recurrence_eq_lem_486 _ _ _ _ (cn i) (cn j) fun r => sub_eq_zero.1 (DFunLike.congr_fun
      (un R' (((d' i).toLinearMap ∘ₗ (d' j).toLinearMap - (d' j).toLinearMap ∘ₗ (d' i).toLinearMap).toAddMonoidHom) hs fun r => by
        simp [hd, b.du.2 i j]) r)), linear_recurrence_eq_lem_500 d' _ cn
      ((congrArg (fun m : CoreArithmeticNs1920 s.m R' => IsUnit m.det) (Matrix.ext dt : (of fun i j => d' i (ι (δ.φ ((W.P δ.j).t j)))) = 1)).mpr (by simp)),
    fun x y E => δ.ArtinGaloisNs1958 (x.comp ι) y ∧ E = δ.g.map (polynomialRingsDef_562 v (x.comp ι)) * W.E δ.j y, fun x x' y E ⟨t, _⟩ e => ?_, ?_, ?_⟩,
    .refl _, c, fun i => ⟨rfl, cn i⟩, fun _ _ _ => Iff.rfl⟩
  · haveI := (polynomialRingsDef_562 v x).charZero
    haveI : CharZero W.F := algebraRat.charZero _
    refine ((core_arithmetic_ne_zero_lem_70 _).1 fun r z u => (congrArg Subtype.val (e _ fun i => polynomial_rings_mem_lem_68 _ ?_)).trans ((t r).matrix_linear_eq_of_mvpoly_poly_lem_8 (u ▸ A.polynomial_rings_iff_lem_382 t.convex_measure_mem_lem_12 z))).imp
      fun y' t' => ⟨_, t', rfl⟩
    exact ((isAlgebraic_algHom_iff δ.S.subtype.toIntAlgHom δ.S.subtype_injective).1 (u ▸ (((IsFractionRing.isAlgebraic_iff ℤ ℚ _).2
      (Algebra.IsAlgebraic.isAlgebraic z)).algHom (algebraMap AlgebraicNumbers W.F).toIntAlgHom) :)).algHom (ι.comp δ.lam).toIntAlgHom
  · rintro x y _ ⟨t, rfl⟩
    obtain ⟨-, f1, f2⟩ := A.fr δ.j y ((polynomialRingsDef_562 v (x.comp ι)).comp δ.φ) fun r => t ⟨r, δ.primeDef_224.le r.2⟩
    refine ⟨⟨_, A.complex_analytic_eq_lem_4 (ε := (x.comp ι).comp δ.φ) (t.tensor_liouville_le_lem_2 δ.primeDef_224.le)⟩, (f1 _ (core_arithmetic_exists_lem_2 (polynomialRingsDef_562 v (x.comp ι)) δ.iso)).1, fun y' E' => ⟨fun ⟨t', e⟩ =>
      (((core_arithmetic_ne_zero_lem_70 _).2 y y' t).1 t').imp fun γ u => ⟨u.1, u.2, by rw [e, u.2, Matrix.mul_assoc, f2 γ (core_arithmetic_le_lem_6248 δ.primeDef_224.val_lt_lem_294.1.2 u.1)]⟩,
      fun ⟨γ, u, e, e'⟩ => ⟨((core_arithmetic_ne_zero_lem_70 _).2 y y' t).2 ⟨γ, u, e⟩, ?_⟩⟩⟩
    rw [← f2 γ (core_arithmetic_le_lem_6248 δ.primeDef_224.val_lt_lem_294.1.2 u), ← e, ← Matrix.mul_assoc] at e'
    have := congrArg (· * γ⁻¹.1.map (Int.cast : ℤ → ℂ)) e'
    simpa only [Matrix.mul_assoc, show γ.1.map (Int.cast : ℤ → ℂ) * γ⁻¹.1.map Int.cast = 1 from (L.matrix_linear_eq_lem_8980 γ).1, Matrix.mul_one]
      using this
  · rintro x y _ ⟨t, -⟩ y'
    refine ⟨fun h => ?_, fun ⟨x', ⟨⟨_, t', _⟩, q⟩, _⟩ => core_arithmetic_eq_of_coprime_lem_4 A (m := t.convex_measure_mem_lem_12) (m' := t'.convex_measure_mem_lem_12) V δ.primeDef_224 δ.core_arithmetic_eq_of_prime_lem_4 fun r u =>
      ⟨_, _, t ⟨r, u⟩, t' ⟨r, u⟩, artin_galois_eq_lem_202.2 (q _)⟩⟩
    choose z z' e e' q using core_arithmetic_le_lem_5878 A (m := t.convex_measure_mem_lem_12) (m' := h.choose_spec.2.1.1) V δ.primeDef_224 (ε := (x.comp ι).comp δ.lam) t h
    obtain ⟨ε, t'⟩ := schemes_curves_le_lem_30 v fun x w => ⟨_, (z' w).2, e' w⟩
    obtain ⟨x₀, ⟨rfl, r⟩, u⟩ := (he _ _ _ (ArtinGaloisNs2300.measurableDef_2 complexAnalyticDef_58 A δ).2.1).1 v.V ε ((residue v.V).comp (x.comp ι)) (RingHom.ext fun r =>
      (congrArg _ (Subtype.ext ((t r).matrix_linear_eq_of_mvpoly_poly_lem_8 (e r.2)))).trans ((q r.2).trans (congrArg _ (Subtype.ext ((e' r.2).matrix_linear_eq_of_mvpoly_poly_lem_8 (t' r))))))
    obtain ⟨x', rfl, u'⟩ := ex _ x₀ V.pr.2.2.1
    refine ⟨x', ⟨⟨_, t', rfl⟩, fun f => artin_galois_eq_lem_202.1 ?_⟩, fun x'' ⟨⟨_, t'', _⟩, q⟩ => u' _ (u _ ⟨RingHom.ext fun r =>
      Subtype.ext ((t'' r).matrix_linear_eq_of_mvpoly_poly_lem_8 (t' r)), RingHom.ext fun r => (artin_galois_eq_lem_202.2 (q _)).symm⟩)⟩
    obtain ⟨f₀, w, o⟩ := c.2.2.1 f
    rw [eq_add_of_sub_eq o]
    simp only [map_add, map_mul, map_natCast x, map_natCast x', val_eq_zero_lem_4, zero_mul]
    exact congrArg _ (DFunLike.congr_fun r f₀).symm

end PureShimura.PolynomialRingsNs526.SchemesCurvesNs650
