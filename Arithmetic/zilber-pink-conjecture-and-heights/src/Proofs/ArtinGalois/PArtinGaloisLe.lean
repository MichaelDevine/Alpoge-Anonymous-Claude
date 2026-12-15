import Proofs.CombinatoricsGraph.PCoreArithmeticTendsto

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura.SchemesCurvesNs.P
open PureShimura.ArtinGaloisNs1350 IsLocalRing Finset
open PureShimura.ArtinGaloisNs1350.CombinatoricsGraphNs618 hiding X ext

section
variable {Ω : Type} [Field Ω] {K L : Subfield Ω} {w w' : ValuationSubring Ω} {N f f' p : ℕ} {x y : Ω}
theorem artin_galois_le_lem_1880 (d : PolynomialRingsLemmasNs K L N) (e : ∀ a ∈ K, a ∈ w ↔ a ∈ w') (n : ¬ ∀ y ∈ L, y ∈ w ↔ y ∈ w') {x : Fin f → Ω} {x' : Fin f' → Ω}
    (h : CoreArithmeticNs146 K L w x) (h' : CoreArithmeticNs146 K L w' x') : f + f' ≤ N := by
  simpa using artin_galois_mem_lem_526 Ω K L N d 2 ![w, w'] ![f, f'] (Fin.cons x (Fin.cons x' finZeroElim))
    (Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨fun _ _ => id, fun a b => (e a b).1⟩,
      Fin.forall_fin_two.2 ⟨fun a b => (e a b).2, fun _ _ => id⟩⟩)
    (Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨fun _ => rfl, fun a => absurd a n⟩,
      Fin.forall_fin_two.2 ⟨fun a => absurd (fun y b => (a y b).symm) n, fun _ => rfl⟩⟩) (Fin.forall_fin_two.2 ⟨h, h'⟩)
theorem artin_galois_eq_of_prime_val_lem_2 (hp : p.Prime) (h : w.valuation p < 1) (hx : x ∈ L) (hw : x ∈ w) (a : ∃ a ∈ K, w.valuation (x ^ p - a) < 1)
    (b : ∀ b ∈ K, 1 ≤ w.valuation (x - b)) : CoreArithmeticNs146 K L w fun i : Fin p => x ^ i.1 := by
  obtain ⟨a, a1, a2⟩ := a
  refine ⟨fun i => ⟨pow_mem hx _, pow_mem hw _⟩, fun c c1 c2 i => ?_⟩
  simpa using wittSubspaceDef_564 hp h hw a1 a2 b (c := fun i => if h : i < p then c ⟨i, h⟩ else 0)
    (fun i => by by_cases e : i < p <;> simp [e, c1]) (by simpa [matrix_linear_le_lem_2338, sum_range] using c2) i i.2
theorem matrix_eq_of_val_lem (hy : y ∈ L) (hw : y ∈ w) (b : ∀ a ∈ K, 1 ≤ w.valuation (y - a)) : CoreArithmeticNs146 K L w ![1, y] := by
  refine ⟨Fin.forall_fin_two.2 ⟨⟨one_mem _, one_mem _⟩, hy, hw⟩, fun c c1 c2 => ?_⟩
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one] at c2
  have k := mvpoly_poly_val_lt_lem_4 (c1 1).2 fun u => (b _ (div_mem (neg_mem (c1 0).1) (c1 1).1)).not_gt (lt_of_eq_of_lt (congrArg _ (by
    have := (mvpoly_poly_tot_deg_iff_lem_10.1 u).1
    field_simp
    ring)) (small c2 (mvpoly_poly_tot_deg_iff_lem_10.1 u).2.2))
  exact Fin.forall_fin_two.2 ⟨by simpa using w.valuation.map_sub_lt c2 (small k hw), k⟩
end

variable {T : CombinatoricsGraphNs618} {m m' : T.MatrixLinearNs1644} {V : ValuationSubring ℂ} {p : ℕ} {w w' : ValuationSubring T.Ω} {κ : Type} [Field κ]
  {r : m.A V ⊤ →+* κ}
theorem polynomialRingsDef_528 (R : ConvexMeasureNs1340 r) {L : Type} [Field L] (χ : m.A V ⊤ →+* L) (h : ∀ a, χ a = 0 ↔ a ∈ m.coreArithmeticDef_62 V ⊤) :
    ∃ e : κ →+* L, ∀ a, e (r a) = χ a := by
  choose a a' z q using mvpoly_poly_exists_lem_126 R
  have n : ∀ {a}, r a ≠ 0 → χ a ≠ 0 := fun z e => z ((R.1 _).2 ((h _).1 e))
  have k : ∀ y b b', r b' ≠ 0 → y * r b' = r b → χ (a y) / χ (a' y) = χ b / χ b' := fun y b b' z' e => by
    rw [div_eq_div_iff (n (z y)) (n z'), ← sub_eq_zero, ← map_mul, ← map_mul, ← map_sub, h, ← R.1, map_sub, map_mul, map_mul, ← q, ← e]
    ring
  have linear_recurrence_eq_lem_486 : ∀ b, χ (a (r b)) / χ (a' (r b)) = χ b := fun b => (k _ b 1 (by simp) (by simp)).trans (by simp)
  refine ⟨⟨⟨⟨fun y => χ (a y) / χ (a' y), by simpa only [map_one] using linear_recurrence_eq_lem_486 1⟩, fun x y => ?_⟩, by simpa only [map_zero] using linear_recurrence_eq_lem_486 0,
    fun x y => ?_⟩, linear_recurrence_eq_lem_486⟩
  · exact (k _ (a x * a y) (a' x * a' y) (by simp [z]) (by simp only [map_mul, ← q]; ring)).trans (by
      simp only [map_mul, div_mul_div_comm])
  · exact (k _ (a x * a' y + a' x * a y) (a' x * a' y) (by simp [z]) (by simp only [map_add, map_mul, ← q]; ring)).trans (by
      simp only [map_add, map_mul, div_add_div _ _ (n (z x)) (n (z y))])
theorem core_arithmetic_eq_of_disjoint_lem (u' : m.PolynomialRingsNs106 V w') {y : T.Ω} (h : ∃ a b : m.A V ⊤, b ∉ m.coreArithmeticDef_62 V ⊤ ∧ y * T.ι b.1 = T.ι a.1) : y ∈ w' :=
  h.elim fun a ⟨_, q⟩ => polynomial_rings_eq_lem_18 (u'.tensor_liouville_prop_lem_2 q.1) (by rw [mul_comm, q.2]; exact (u' a).1)
theorem artin_galois_mem_lem_398 (t : AlgebraicNumbers) : MatrixLinearNs1324 V fun K _ => ∀ u, combinatoricsGraphDef_36 T t ∈ SchemesCurvesNs922 T K u := ⟨.adjoin ℚ {t.1}, IntermediateField.adjoin.finiteDimensional
  (mem_algebraicClosure_iff.1 t.2).isIntegral, fun _ l _ _ _ _ _ _ _ => Subfield.subset_closure
    ⟨_, .inl ⟨t, ⟨trivial, l (IntermediateField.mem_adjoin_simple_self _ _)⟩, rfl⟩, rfl⟩⟩
theorem artin_galois_mem_lem_1098 (Φ : T.R ≃ₐ[AlgebraicNumbers] T.R) {u : Set T.R} (h : ∀ i, Φ (m.z i) ∈ u) (a : m.A V ⊤) : T.ι (Φ a.1) ∈ SchemesCurvesNs922 T ⊤ u :=
  m.core_arithmetic_le_lem_2526 (S := (SchemesCurvesNs922 T ⊤ u).toSubring.comap (T.ι.comp (Φ : T.R →+* T.R))) (fun c _ => Subfield.subset_closure
    ⟨_, .inl ⟨c, ⟨trivial, trivial⟩, (Φ.commutes c).symm⟩, rfl⟩) (fun i => artin_galois_mem_lem_542 (h i)) a.2

theorem mvpoly_poly_exists_of_val_lem (G : ArtinGaloisNs636 m V p) {y : T.R} (h : T.PolynomialRingsNs64 1 y) : ∃ (N : ℕ) (c : ℕ → m.A V ⊤), (∀ i, T.PolynomialRingsNs64 (N - i) (c i).1) ∧
    (∃ i ≤ N, c i ∉ m.coreArithmeticDef_62 V ⊤) ∧ ∑ i ∈ range (N + 1), (c i).1 * y ^ i = 0 := by
  obtain ⟨_, _, _, -, g⟩ := G.2
  obtain ⟨P, a, b, c⟩ := m.coeff_tot_deg_le_of_abs_lem y
  choose d t t1 t2 using fun i => g.cont_eq_lem (coeff_mem_lem_214 (c i).1 (P.natDegree - i))
  obtain ⟨j, ideal_zmod_eventually_lem, mvpolyPolyDef_950⟩ := tensorLiouvilleDef_6 V (fun i : Fin (P.natDegree + 1) => (d i).1) ⟨.last _, fun z => by
    simpa [show d P.natDegree = 0 from Subtype.ext z, a.coeff_natDegree] using t2 P.natDegree⟩
  have e : ∀ i, algebraMap AlgebraicNumbers T.R (d i / d j) * (t i).1 = algebraMap AlgebraicNumbers T.R (d j)⁻¹ * (T.artinGaloisDef_1432 (P.coeff i)).coeff (P.natDegree - i) :=
    fun i => by rw [t2, Algebra.smul_def, div_eq_inv_mul, map_mul, mul_assoc]
  refine ⟨P.natDegree, fun i => if h : i < P.natDegree + 1 then ⟨_, m.matrix_linear_mem_lem_932 (c := d i / d j) (mvpolyPolyDef_950 ⟨i, h⟩)⟩ * t i else 0, fun i => ?_,
    ⟨j, j.is_le, by
      have := t1 j
      rw [← one_mul (t j)] at this
      simp only [j.2, dif_pos, div_self (show d j ≠ 0 from fun z => ideal_zmod_eventually_lem (congrArg _ z)), map_one]
      exact this⟩, ?_⟩
  · simp only
    split_ifs
    · simpa [← e] using zmod_eq_lem_358 (matrix_linear_mem_lem_526 (d j)⁻¹) (coeff_eq_lem_306 (P.coeff i) (P.natDegree - i))
    · exact fun s x => by simp
  have := congrArg (fun f => algebraMap AlgebraicNumbers T.R (d j)⁻¹ * (T.artinGaloisDef_1432 f).coeff P.natDegree) b
  simp only [Polynomial.eval_eq_sum_range, map_sum, map_mul, map_pow, artin_galois_eq_lem_9866 h, Polynomial.monomial_pow, Polynomial.finsetSum_coeff,
    mul_sum, one_mul, map_zero, Polynomial.coeff_zero, mul_zero] at this
  refine (sum_congr rfl fun i k => ?_).trans this
  simp only [dif_pos (mem_range.1 k)]
  rw [Subring.coe_mul, e, mul_assoc, ← Polynomial.coeff_mul_monomial,
    Nat.sub_add_cancel (mem_range_succ_iff.1 k)]

theorem card_le_lem_860 (le : CoreArithmeticNs2850) (ins : IsArtinGaloisEqPred1272) {s g Φ s' Φ' x'} (c : ArtinGaloisNs842 m m' V p s g Φ) (c' : ArtinGaloisNs842 m' m V p s' g⁻¹ Φ')
    (h' : PolynomialRingsNs1906 m' m V s' g⁻¹ x') (u' : m'.PolynomialRingsNs106 V (matrixLinearDef_962 Φ w)) (z : ∃ i, w.valuation (T.ι (m.z i)) = 1) :
    (MatrixLinearNs1324 V fun K π => ∀ y ∈ SchemesCurvesNs922 T K (.range m.z ∪ submoduleDef_176 m' Φ), y ∈ w → ∃ a ∈ SchemesCurvesNs922 T K (.range m.z), w.valuation (y - a) ≤ w.valuation (combinatoricsGraphDef_36 T π)) ∧
    (MatrixLinearNs1324 V fun K π => PolynomialRingsLemmasNs (SchemesCurvesNs922 T K (submoduleDef_176 m' Φ)) (SchemesCurvesNs922 T K (submoduleDef_176 m' Φ ∪ .range m.z)) (p + 1) ∧ ∀ w, m'.PolynomialRingsNs106 V (matrixLinearDef_962 Φ w) →
      ArtinGaloisNs1148 (SchemesCurvesNs922 T K (submoduleDef_176 m' Φ)) w (combinatoricsGraphDef_36 T π) ∧ ∀ y ∈ SchemesCurvesNs922 T K (submoduleDef_176 m' Φ), y ∈ w → ∃ a b : m'.A V ⊤, b ∉ m'.coreArithmeticDef_62 V ⊤ ∧ y * T.ι (Φ b.1) = T.ι (Φ a.1)) ∧
    ∀ w', m'.PolynomialRingsNs106 V (matrixLinearDef_962 Φ w') → (∃ i, w'.valuation (T.ι (m.z i)) = 1) → ∀ y ∈ SchemesCurvesNs922 T ⊤ (.range m.z ∪ submoduleDef_176 m' Φ), y ∈ w → y ∈ w' := by
  obtain ⟨-, G, G', -⟩ := c.tac_step_4
  have p1 := G.1.one_lt
  obtain ⟨u, mvpoly_poly_tot_deg_exists_lem_18⟩ := (ins T m m' V p s g Φ c).2.1 w u' z
  refine ⟨?_, (and_iff_left_of_imp fun H w' v' z' y a => ?_).2 (artin_galois_eq_lem_3856 (le.2 T m' V p G' _ (val_lt_lem_216 (m' := m) g⁻¹) (submoduleDef_176 m Φ.symm) (by
    rintro _ ⟨i, rfl⟩ γ q; exact core_arithmetic_eq_lem_25726 (artin_galois_eq_lem_8702 c.pb.1) q (m.core_arithmetic_mem_lem_118 i)) (Set.finite_range _)) fun K π ⟨d, q⟩ => ⟨?_, fun w u => ⟨?_, fun y a b => ?_⟩⟩)⟩
  · obtain ⟨w₂, v, z₂⟩ := (ins T m' m V p s' g⁻¹ Φ' c').2.2 x' h'
    let t : AlgebraicNumbers := ⟨_, inv_mem (mul_mem c'.pb.2.1 c.pb.2.1)⟩
    have e : ∀ j, T.ι (Φ'.symm (m'.z j)) = combinatoricsGraphDef_36 T t * T.ι (Φ (m'.z j)) := fun j => (congrArg _ (polynomial_rings_eq_of_mvpoly_poly_lem_898 fun x => by
      rw [map_mul, artin_galois_eq_lem_8702 c'.pb.1, c.pb.1, inv_inv, val_exists_lem_30, val_exists_lem_30, AlgHom.commutes, show algebraMap AlgebraicNumbers ℂ t = (s'.1 * s.1)⁻¹ from rfl,
        Units.val_inv_eq_inv_val]
      field_simp)).trans (map_mul _ _ _)
    have t1 : w.valuation (combinatoricsGraphDef_36 T t) < 1 := (u.val_iff_lem_138 t).2 (by
      have a := c.pb.2.2
      have b := c'.pb.2.2
      rw [map_mul, map_pow] at a b
      rw [show t.1 = (s'.1 * s.1)⁻¹ from rfl, map_inv₀, map_mul, mul_inv, inv_eq_of_mul_eq_one_right a, inv_eq_of_mul_eq_one_right b,
        ← pow_add]
      exact pow_lt_one₀ zero_le (matrixLinearDef_1624 G) (by have := T.kpos; omega))
    refine artin_galois_eq_lem_3856 (artin_galois_eq_lem_1716 (artin_galois_eq_lem_1716 (artin_galois_eq_lem_1716 (artin_galois_mem_lem_398 (T := T) t) mvpoly_poly_tot_deg_exists_lem_18) ((ins T m' m V p s' g⁻¹ Φ' c').2.1 w₂ v z₂).2) (le.2 T m V p G _ (val_lt_lem_216 (m' := m') g)
      (submoduleDef_176 m' Φ) (by rintro _ ⟨i, rfl⟩ γ q; exact core_arithmetic_eq_lem_25726 c.pb.1 q (m'.core_arithmetic_mem_lem_118 i)) (Set.finite_range _)))
      fun K π ⟨⟨⟨schemesCurvesDef_850, r1⟩, r2⟩, d, q⟩ y a b => by_contra fun n => ?_
    rw [← artin_galois_mem_lem_528 (Φ := Φ') (w := w₂)] at r2
    obtain ⟨-, matrix_linear_le_lem_238, j, matrix_linear_le_lem_1950⟩ := artin_galois_prop_lem_186 (ex Φ'.symm) r2
    simp only [artin_galois_prop_of_mvpoly_poly_lem_394, Set.image_union, ← Set.range_comp, Function.comp_def, artin_galois_eq_lem_9816, Φ'.symm_apply_apply] at matrix_linear_le_lem_238 matrix_linear_le_lem_1950
    have tensorLiouvilleDef_118 := v.int ((ins T m' m V p s' g⁻¹ Φ' c').1 j)
    have abelianHeightsDef_238 : T.ι (Φ'.symm (m'.z j)) ∈ SchemesCurvesNs922 T K (.range m.z ∪ submoduleDef_176 m' Φ) := e j ▸ mul_mem (schemesCurvesDef_850 _) (artin_galois_mem_lem_542 (.inr ⟨j, rfl⟩))
    obtain ⟨x0, -, x1⟩ := mvpoly_poly_tot_deg_iff_lem_10.1 ((witt_subspace_le_of_fin_place_ideal_lem_2 tensorLiouvilleDef_118).antisymm (sub_zero (T.ι _) ▸ matrix_linear_le_lem_1950 0 (zero_mem _)))
    have l := c'.le
    rw [inv_inv, primeDef_258] at l
    have := artin_galois_le_lem_1880 d (fun a b => ⟨fun k => core_arithmetic_eq_of_disjoint_lem v ((q w u).2 a b k), fun k => core_arithmetic_eq_of_disjoint_lem u ((q _ v).2 a b k)⟩)
      (fun k => (combinatorics_graph_iff_lem_6.1 (e j ▸ small t1 (val_iff_lem_326.1 (u' (zmodZmodDef_140 m' V j)).1))).elim x0 fun n => n ((k _ (inv_mem abelianHeightsDef_238)).2 x1))
      (matrix_eq_of_val_lem a b fun a' k => not_lt.1 fun l => n ⟨a', k, r1.1 _ (Set.union_comm _ _ ▸ sub_mem a (d.1 k)) l⟩)
      (artin_galois_eq_of_prime_val_lem_2 G.1 (mvpolyPolySumDef_2 G v) abelianHeightsDef_238 tensorLiouvilleDef_118 (matrix_linear_le_lem_238 _ (artin_galois_mem_lem_542 (.inr ⟨j, rfl⟩)) tensorLiouvilleDef_118) matrix_linear_le_lem_1950)
    omega
  · obtain ⟨v, ra'⟩ := (ins T m m' V p s g Φ c).2.1 w' v' z'
    obtain ⟨K, π, ⟨⟨d, q⟩, ⟨-, r1, i, r2⟩, -, matrix_linear_le_lem_238, j, matrix_linear_le_lem_1950⟩, schemesCurvesDef_414⟩ := le.1 T V p _ G.1 (matrixLinearDef_1624 G) (artin_galois_eq_lem_1716 H (artin_galois_eq_lem_1716 mvpoly_poly_tot_deg_exists_lem_18 ra')) 1 _ _
      fun _ => Set.union_comm _ _ ▸ a
    have complex_analytic_eq_lem_432 : ∀ {w w'}, m'.PolynomialRingsNs106 V (matrixLinearDef_962 Φ w) → m'.PolynomialRingsNs106 V (matrixLinearDef_962 Φ w') → ∀ a ∈ SchemesCurvesNs922 T K (submoduleDef_176 m' Φ), a ∈ w → a ∈ w' := fun u v a b k =>
      ((q _ u).2 a b k).elim fun a₁ ⟨b₁, e⟩ => polynomial_rings_eq_lem_18 ((witt_subspace_le_of_fin_place_ideal_lem_2 (val_iff_lem_326.1 (v b₁).1)).eq_of_not_lt (mt (val_iff_lem_276.symm.trans (v b₁).2).1 e.1))
        (by rw [mul_comm, e.2]; exact val_iff_lem_326.1 (v a₁).1)
    have submoduleZmodSubmoduleDef := fun i => artin_galois_mem_lem_542 (K := K) (u := submoduleDef_176 m' Φ ∪ .range m.z) (.inr ⟨i, rfl⟩)
    refine (not_not.1 (fun n => ?_ : ¬ ¬ ∀ y ∈ SchemesCurvesNs922 T K _, y ∈ w ↔ y ∈ w') y (schemesCurvesDef_414 0)).1
    have := artin_galois_le_lem_1880 d (fun a b => ⟨complex_analytic_eq_lem_432 u' v' a b, complex_analytic_eq_lem_432 v' u' a b⟩) n (artin_galois_eq_of_prime_val_lem_2 G.1 (mvpolyPolySumDef_2 G u) (submoduleZmodSubmoduleDef i) (u (zmodZmodDef_140 m V i)).1 (r1 _ (submoduleZmodSubmoduleDef i) (u (zmodZmodDef_140 m V i)).1) r2)
      (artin_galois_eq_of_prime_val_lem_2 G.1 (mvpolyPolySumDef_2 G v) (submoduleZmodSubmoduleDef j) (v (zmodZmodDef_140 m V j)).1 (matrix_linear_le_lem_238 _ (submoduleZmodSubmoduleDef j) (v (zmodZmodDef_140 m V j)).1) matrix_linear_le_lem_1950)
    omega
  · simpa only [artin_galois_prop_of_mvpoly_poly_lem_394, Set.image_union, ← Set.range_comp, Function.comp_def, Φ.apply_symm_apply] using
      mvpoly_poly_supp_mem_lem_66 (ex Φ) (sum_le_lem_1482 d c.le)
  · simpa only [artin_galois_prop_of_mvpoly_poly_lem_394, artin_galois_iff_lem_634, ← Set.range_comp, Function.comp_def] using val_mem_lem_40 (ex Φ) (q _ u).1
  · rw [submoduleDef_176, ← Function.comp_def, Set.range_comp, ← artin_galois_prop_of_mvpoly_poly_lem_394] at a
    obtain ⟨y, a, rfl⟩ := a
    exact ((q _ u).2 y a b).imp fun a₁ => .imp fun b₁ => .imp_right fun e => by rw [← artin_galois_eq_lem_9816, ← artin_galois_eq_lem_9816, ← e, map_mul]; rfl

theorem IsPolynomialRingsExistsPred10 (matrixDef_726 : cardSumZmodDef) (le : CoreArithmeticNs2850) (ins : IsArtinGaloisEqPred1272) (polynomial_rings_eq_lem_3886 : LinIndepAbsStruct) : MatrixLinearNs1980 := by
  intro T m m' V p κ κ' _ _ r r' G G' R R' s g Φ s' Φ' x x' c c' h h'
  obtain ⟨int, core_arithmetic_le_lem_2850, core_arithmetic_le_lem_3670⟩ := ins T m m' V p s g Φ c
  obtain ⟨w, u', z⟩ := core_arithmetic_le_lem_3670 x h
  obtain ⟨u, mvpoly_poly_tot_deg_exists_lem_18⟩ := core_arithmetic_le_lem_2850 w u' z
  obtain ⟨f1, f2, linear_recurrence_eq_lem_228⟩ := card_le_lem_860 le ins c c' h' u' z
  let ρ : m.A V ⊤ →+* w := (T.ι.comp (m.A V ⊤).subtype).codRestrict w fun a => (u a).1
  let ρ' : m'.A V ⊤ →+* w := ((T.ι.comp (Φ : T.R →+* T.R)).comp (m'.A V ⊤).subtype).codRestrict w fun a => val_iff_lem_326.1 (u' a).1
  obtain ⟨e, he⟩ := polynomialRingsDef_528 R ((residue w).comp ρ) fun a => (mvpoly_poly_val_iff_lem_6 _).trans (u a).2
  obtain ⟨e', matrix_linear_eq_zero_lem_1192⟩ := polynomialRingsDef_528 R' ((residue w).comp ρ') fun a => (mvpoly_poly_val_iff_lem_6 _).trans (val_iff_lem_276.symm.trans (u' a).2)
  have cg : ∀ {y : w} {a : T.Ω} (l : w.valuation (y - a) < 1), ∃ a' : w, a'.1 = a ∧ residue w a' = residue w y := fun {y a} l =>
    ⟨y - ⟨_, val_ne_zero_lem_46 l⟩, by simp, by rw [map_sub, (mvpoly_poly_val_iff_lem_6 ⟨_, val_ne_zero_lem_46 l⟩).2 l, sub_zero]⟩
  have deriv_norm_integral_le_lem_2 : ∀ {m : T.MatrixLinearNs1644} {κ : Type} [Field κ] {r : m.A V ⊤ →+* κ} {ρ : m.A V ⊤ →+* w} {e : κ →+* ResidueField w}, ConvexMeasureNs1340 r →
      (∀ a, e (r a) = residue w (ρ a)) → (∀ y : w, (∃ a b, b ∉ m.coreArithmeticDef_62 V ⊤ ∧ y.1 * ρ b = ρ a) → ∃ b, e b = residue w y) ∧
      ∀ L : Subfield T.Ω, (∀ a, (ρ a).1 ∈ L) → ∀ b, ∃ y : w, y.1 ∈ L ∧ residue w y = e b := fun {m κ _ r ρ e} R he =>
    ⟨fun y ⟨a, b, n, q⟩ => ⟨r a / r b, by
      rw [map_div₀, div_eq_iff ((map_ne_zero e).2 (mt (R.1 b).1 n)), he, he, ← map_mul]; exact congrArg _ (Subtype.ext q.symm)⟩,
    fun L l b => by
      obtain ⟨a, a', n, q⟩ := mvpoly_poly_exists_lem_126 R b
      have n' := (map_ne_zero e).2 n
      obtain ⟨u0, -, u⟩ := mvpoly_poly_tot_deg_iff_lem_10.1 ((witt_subspace_le_of_fin_place_ideal_lem_2 (ρ a').2).eq_of_not_lt (mt (mvpoly_poly_val_iff_lem_6 _).2 (he a' ▸ n')))
      refine ⟨ρ a * ⟨_, u⟩, mul_mem (l a) (inv_mem (l a')), mul_right_cancel₀ n' ?_⟩
      rw [← map_mul, q, he, he, ← map_mul]
      exact congrArg _ (Subtype.ext (inv_mul_cancel_right₀ u0 _))⟩
  have h_mem_hyp_1256 := artin_galois_mem_lem_1098 Φ (m := m') (V := V) (u := .range m.z ∪ submoduleDef_176 m' Φ) fun i => .inr ⟨i, rfl⟩
  have h_eq_hyp_8438 := artin_galois_mem_lem_1098 .refl (V := V) (u := submoduleDef_176 m' Φ ∪ .range m.z) fun i => .inr ⟨i, rfl⟩
  choose φ₀ h₀ using fun b => show ∃ b₀, e b₀ = e' b by
    obtain ⟨y, a, q⟩ := (deriv_norm_integral_le_lem_2 R' matrix_linear_eq_zero_lem_1192).2 _ h_mem_hyp_1256 b
    obtain ⟨K, π, ⟨k, -, l⟩, schemesCurvesDef_414⟩ := le.1 T V p _ G.1 (matrixLinearDef_1624 G) (artin_galois_eq_lem_1716 f1 (le.2 T m V p G _ m.op.1 ∅ (by simp) (by simp))) 1 _ _ fun _ => a
    obtain ⟨_, a1, a2⟩ := k y (schemesCurvesDef_414 0) y.2
    obtain ⟨a, rfl, a3⟩ := cg (a2.trans_lt (l w u).1.2.2.1)
    exact q ▸ a3 ▸ (deriv_norm_integral_le_lem_2 R he).1 a ((l w u).2 a a1 a.2)
  let φ : κ' →+* κ := ⟨⟨⟨φ₀, e.injective (by simp [h₀])⟩, fun a b => e.injective (by simp [h₀])⟩, e.injective (by simp [h₀]),
    fun a b => e.injective (by simp [h₀])⟩
  replace h₀ : ∀ b, e (φ b) = e' b := h₀
  clear_value φ
  have norm_lt_of_prime_lem : ∀ a' a b, φ (r' a') * r b = r a ↔ w.valuation (T.ι (Φ a'.1 * b.1 - a.1)) < 1 := fun a' a b => by
    rw [← e.injective.eq_iff, map_mul, h₀, he, he, matrix_linear_eq_zero_lem_1192, ← sub_eq_zero, map_sub, map_mul]
    have := mvpoly_poly_val_iff_lem_6 (ρ' a' * ρ b - ρ a)
    rwa [map_sub, map_mul] at this
  have lv := fun (y : T.Ω) a => le.1 T V p _ G.1 (matrixLinearDef_1624 G) (artin_galois_eq_lem_1716 f2 mvpoly_poly_tot_deg_exists_lem_18) 1 (fun _ => submoduleDef_176 m' Φ ∪ .range m.z) (fun _ => y) fun _ => a
  obtain ⟨i, hi⟩ : ∃ i, ∀ b, φ b ≠ r (zmodZmodDef_140 m V i) := by
    by_contra! H
    choose b hb using H
    choose y core_arithmetic_le_lem_1694 y2 using fun i => (deriv_norm_integral_le_lem_2 R' matrix_linear_eq_zero_lem_1192).2 _ (artin_galois_mem_lem_1098 Φ (u := submoduleDef_176 m' Φ) fun i => ⟨i, rfl⟩) (b i)
    obtain ⟨K, π, ⟨-, -, i, k⟩, schemesCurvesDef_414⟩ := le.1 T V p _ G.1 (matrixLinearDef_1624 G) mvpoly_poly_tot_deg_exists_lem_18 _ _ _ fun i => core_arithmetic_le_lem_1694 ((Fintype.equivFin _).symm i)
    refine (k (y i) (by simpa using schemesCurvesDef_414 (Fintype.equivFin _ i))).not_gt ((mvpoly_poly_val_iff_lem_6 (ρ (zmodZmodDef_140 m V i) - y i)).1 ?_)
    rw [map_sub, y2, ← h₀, hb, he]
    exact sub_self _
  have cs : ∀ (c : AlgebraicNumbers) k, φ (r' ⟨_, m'.matrix_linear_mem_lem_932 (c := c) k⟩) = r ⟨_, m.matrix_linear_mem_lem_932 k⟩ := fun c k =>
    (mul_one _).symm.trans (map_one r ▸ (norm_lt_of_prime_lem _ _ 1).2 (by simp))
  refine ⟨φ, c.pb.1, ⟨w, u, u', norm_lt_of_prime_lem⟩, ⟨fun j => ?_, ⟨le_top, fun k => r (zmodZmodDef_140 m V i) ^ k.1, fun b _ => ?_⟩, Set.Subset.antisymm ?_ ?_⟩,
    ⟨fun b => ?_, fun n => (n _).elim hi⟩, int, fun γ a γ' a' Ξ x I τ ξ ⟨k, ⟨c₀, hc, k₀⟩, t⟩ k' b' => ?_⟩
  · obtain ⟨N, d, d1, ⟨i, d2⟩, d3⟩ := mvpoly_poly_exists_of_val_lem G (y := Φ (m'.z j)) fun t x => by
      simp only [c.pb.1 _, T.polynomialRingsDef_124, smul_comm s t]; exact m'.matrix_linear_mem_lem_1776 j t _
    refine combinatorics_graph_prop_of_sum_lem_76 R G d d1 ⟨i, d2.1, mt (R.1 _).1 d2.2⟩ (e.injective ?_)
    simp only [map_sum, map_mul, map_pow, h₀, he, matrix_linear_eq_zero_lem_1192, RingHom.comp_apply, map_zero]
    simp only [← map_pow, ← map_mul, ← map_sum]
    exact (congrArg _ (Subtype.ext ((map_sum w.subtype _ _).trans (.trans (sum_congr rfl fun _ _ => by
      simp only [map_mul, map_pow]; rfl) ((map_sum T.ι _ _).symm.trans ((congrArg T.ι d3).trans (map_zero _))))))).trans (map_zero _)
  · obtain ⟨y, a, q⟩ := (deriv_norm_integral_le_lem_2 R he).2 _ h_eq_hyp_8438 b
    obtain ⟨K, π, ⟨⟨d, l⟩, -, k, -⟩, schemesCurvesDef_414⟩ := lv y a
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero G.1.ne_zero
    have submoduleZmodSubmoduleDef := artin_galois_mem_lem_542 (K := K) (u := submoduleDef_176 m' Φ ∪ .range m.z) (.inr ⟨i, rfl⟩)
    obtain ⟨a, a1, a2⟩ := k _ submoduleZmodSubmoduleDef (ρ (zmodZmodDef_140 m V i)).2
    obtain ⟨d, d1, d2⟩ := ((val_exists_of_prime_lem_2 G.1 d (l w u').1 (mvpolyPolySumDef_2 G u) ⟨submoduleZmodSubmoduleDef, (ρ (zmodZmodDef_140 m V i)).2⟩ a1 a2 fun a a1 => not_lt.1 fun n => by
      obtain ⟨a, rfl, a3⟩ := cg (y := ρ (zmodZmodDef_140 m V i)) n
      obtain ⟨b, q⟩ := (deriv_norm_integral_le_lem_2 R' matrix_linear_eq_zero_lem_1192).1 a ((l w u').2 a a1 a.2)
      exact hi b (e.injective (by rw [h₀, q, a3, he]; rfl))).2 y (schemesCurvesDef_414 0) y.2).2
    choose t ht using fun k => (deriv_norm_integral_le_lem_2 R' matrix_linear_eq_zero_lem_1192).1 ⟨_, (d1 k).2⟩ ((l w u').2 _ (d1 k).1 (d1 k).2)
    obtain ⟨a, a3, polynomial_rings_le_lem_1128⟩ := cg d2
    refine (Submodule.mem_span_range_iff_exists_fun _).2 ⟨fun k => ⟨φ (t k), _, rfl⟩, e.injective ?_⟩
    simp only [Subfield.smul_def, smul_eq_mul, map_sum, map_mul, map_pow, h₀, ht, he, ← q, ← polynomial_rings_le_lem_1128, RingHom.comp_apply]
    simp only [← map_pow (residue w), ← map_mul, ← map_sum]
    exact congrArg _ (Subtype.ext ((map_sum w.subtype _ _).trans (by rw [a3, matrix_linear_le_lem_2338, sum_range]; rfl)))
  · rintro _ ⟨_, ⟨⟨_, _⟩, ⟨c, k, rfl⟩, rfl⟩, rfl⟩
    exact ⟨_, ⟨c, k, rfl⟩, (cs c k.1).symm⟩
  · rintro _ ⟨⟨_, _⟩, ⟨c, k, rfl⟩, rfl⟩
    exact ⟨_, ⟨_, ⟨c, k, rfl⟩, rfl⟩, cs c k.1⟩
  · obtain ⟨y, a, q⟩ := (deriv_norm_integral_le_lem_2 R he).2 _ h_eq_hyp_8438 b
    obtain ⟨K, π, ⟨⟨-, l⟩, -, k, -⟩, schemesCurvesDef_414⟩ := lv y a
    obtain ⟨_, a1, a2⟩ := k _ (schemesCurvesDef_414 0) y.2
    obtain ⟨a, rfl, a3⟩ := cg (y := y ^ p) a2
    exact ((deriv_norm_integral_le_lem_2 R' matrix_linear_eq_zero_lem_1192).1 a ((l w u').2 a a1 a.2)).imp fun b' q' => e.injective (by rw [h₀, q', a3, map_pow, map_pow, q])
  have fx : ∀ f : m.A V ⊤, T.ρ γ⁻¹ f = f := fun f => m.artin_galois_mem_lem_1256 f.2 _ (inv_mem a)
  have ev : ∀ f, T.ev (γ • x) f = T.ev x (T.ρ γ⁻¹ f) := fun f => by rw [artin_galois_eq_lem_146, inv_inv]
  have e1 : Ξ b' = T.ρ γ⁻¹ (Φ b') := polynomial_rings_eq_of_mvpoly_poly_lem_898 fun x => by
    rw [ξ, artin_galois_eq_lem_146, c.pb.1, inv_inv, ← T.matrix_linear_eq_lem_3452 γ' _ (s • g • γ • x), m'.artin_galois_mem_lem_1256 b'.2 _ a', T.polynomialRingsDef_124, mul_smul, mul_smul]
  have key : ∀ f, T.ι f ∈ SchemesCurvesNs922 T ⊤ (.range m.z ∪ submoduleDef_176 m' Φ) → T.ι f ∈ w → PolynomialRingsNs1006 V (τ (T.ρ γ⁻¹ f)) := fun f b₁ b₂ =>
    polynomial_rings_eq_lem_3886 T m m' V p s g Φ c int f b₁ (fun w' v' z' => ⟨(core_arithmetic_le_lem_2850 w' v' z').1, linear_recurrence_eq_lem_228 w' v' z' _ b₁ b₂, (card_le_lem_860 le ins c c' h' v' z').1⟩) (γ • x) I
      (τ.comp (T.ρ γ⁻¹)) ⟨k.smul a, ⟨c₀, hc, by rwa [ev, fx ⟨_, combinatorics_graph_mem_lem_292 G c₀ I⟩]⟩, fun f => (t.1 _).trans (ev f).symm, fun b =>
        (congrArg τ (fx (zmodZmodDef_140 m V _))).trans ((t.2 b).trans (by rw [ev, show T.ρ γ⁻¹ (m.z (I b)) = m.z (I b) from fx (zmodZmodDef_140 m V _)]))⟩
      (by simpa [T.polynomialRingsDef_124, mul_smul] using k'.smul (inv_mem a'))
  refine ⟨e1 ▸ key _ (h_mem_hyp_1256 b') (ρ' b').2, fun a b q => ?_⟩
  rw [e1, ← fx a, ← fx b, ← map_mul, ← map_sub]
  have L1 : T.ι (Φ b' * b - a) ∈ SchemesCurvesNs922 T ⊤ (.range m.z ∪ submoduleDef_176 m' Φ) := by
    rw [map_sub, map_mul]
    exact sub_mem (mul_mem (h_mem_hyp_1256 b') (Set.union_comm _ _ ▸ h_eq_hyp_8438 b)) (Set.union_comm _ _ ▸ h_eq_hyp_8438 a)
  rw [norm_lt_of_prime_lem] at q
  generalize Φ b' * b - a = F at q L1
  obtain ⟨t, ht⟩ := (matrixDef_726 T m V p G).2.2 w u (T.ι F)
  obtain rfl | t0 := eq_or_ne t 0
  · obtain rfl : F = 0 := by simpa [sum_eq_zero_lem_174] using ht
    exact fun μ => by simp
  have e2 : T.ι (algebraMap AlgebraicNumbers T.R t⁻¹ * F) = T.ι F / combinatoricsGraphDef_36 T t := by rw [map_mul, ← RingHom.comp_apply, map_inv₀, div_eq_inv_mul]; rfl
  have := key _ (by
    rw [map_mul]; exact mul_mem (Subfield.subset_closure ⟨_, .inl ⟨_, ⟨trivial, trivial⟩, rfl⟩, rfl⟩) L1) (e2 ▸ val_iff_lem_160 ht.le)
  rw [← Algebra.smul_def, map_smul, map_smul] at this
  intro μ
  simpa [Algebra.smul_def, schemes_curves_mem_lem_30, t0] using small ((u.val_iff_lem_138 t).1 (ht ▸ q)) (this μ)

end PureShimura.SchemesCurvesNs.P
