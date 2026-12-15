import Proofs.CoreArithmetic.MatrixLinearNs2616MatrixLinearIff

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs2616
open MvPowerSeries IsLocalRing PureShimura.ArtinGaloisNs1350 PureShimura.SchemesCurvesNs PureShimura.SchemesCurvesNs.P PureShimura.MatrixLinearNs832
open PureShimura.ArtinGaloisNs1350.CombinatoricsGraphNs618 hiding X ext
open PolynomialRingsNs1434 (CoreArithmeticNs3880 MatrixLinearNs2076)
variable {T : CombinatoricsGraphNs618} {m : T.MatrixLinearNs1644} {V : ValuationSubring ℂ} {p j N : ℕ} {e f : T.R} {w w' : ValuationSubring T.Ω} {A H : Subgroup T.G}
  {g β γ : T.G} {s s' : ℂˣ} {Φ Φ' : LinearRecurrenceNs94 T} {x y : T.X} {I : MatrixLinearNs1568 m} {τ : WittSubspaceNs304 T} {𝓗 : Set T.G}

theorem val_exists_lem_184 (G : ArtinGaloisNs636 m V p) (b : CoreArithmeticNs3758 m V p s g Φ x I τ) (W : ConvexMeasureNs1494 m V τ w) : SchemesCurvesNs286 m V p Φ w :=
  ⟨W.1, fun i => (W.2 _ (b.fr i).1).1, ⟨I 0, val_mem_lem_16 W (b.fr _).1 (by rw [b.matrix_linear_eq_lem_3254.1.2.2.1, b.pb.1, b.pb.2]; exact matrixLinearDef_10 G b.matrix_linear_eq_lem_3254.1)⟩,
    fun i l => (W.2 _ (polynomial_rings_eq_lem_7288 ((b.fr i).2 l))).2.2 ((b.fr i).2 l)⟩
theorem norm_integral_eq_of_measurable_lem (matrixLinearDef_1292 : IsFinrankEqPred26) (G : ArtinGaloisNs636 m V p) (u : m.PolynomialRingsNs106 V w) (β : T.G) : ∃ s Φ, PolynomialRingsNs1260 s β Φ ∧ (∀ i, T.ι (Φ (m.z i)) ∈ w) ∧
    ∃ i, w.valuation (T.ι (Φ (m.z i))) = 1 := by
  obtain ⟨i, z⟩ := val_exists_lem_120 G u
  obtain ⟨-, _, _, _, -, G⟩ := G
  obtain ⟨l, convexMeasureDef_642, l1⟩ := tensorLiouvilleDef_6 w (fun i => T.ι (T.ρ β⁻¹ (m.z i))) ⟨i, by simpa using (mvpoly_poly_tot_deg_iff_lem_10.1 z).1⟩
  obtain ⟨c, e⟩ := G.val u (T.ι (T.ρ β⁻¹ (m.z l)))⁻¹
  have c0 : (c : ℂ) ≠ 0 := fun t => convexMeasureDef_642 (by simpa [show c = 0 from Subtype.ext t] using e)
  obtain ⟨Φ, b⟩ := (matrixLinearDef_1292 T).2.2 (.mk0 _ c0) β c.2
  have k : ∀ i, w.valuation (T.ι (Φ (m.z i))) = w.valuation (T.ι (T.ρ β⁻¹ (m.z i)) / T.ι (T.ρ β⁻¹ (m.z l))) := fun i => by
    rw [show Φ (m.z i) = T.ρ β⁻¹ (m.z i) * algebraMap AlgebraicNumbers T.R c from polynomial_rings_eq_of_mvpoly_poly_lem_898 fun x => by
      rw [b, MatrixLinearNs1644.schemes_curves_eq_lem_1672, map_mul, artin_galois_eq_lem_146, inv_inv, AlgHom.commutes, mul_comm]; rfl, map_mul, map_mul, ← e, ← map_mul, div_eq_mul_inv]
  exact ⟨_, Φ, b, fun i => (w.valuation_le_one_iff _).1 (k i ▸ witt_subspace_le_of_fin_place_ideal_lem_2 (l1 i)), l, by rw [k, div_self convexMeasureDef_642, map_one]⟩
theorem abelian_heights_eq_lem_8 (B : CoreArithmeticNs3880 m.Γ 𝓗 N) : ∃ R : Finset T.G, ∀ β ∈ 𝓗, ∃ r ∈ R, r * β⁻¹ ∈ m.Γ := by
  obtain ⟨-, S, -, k⟩ := B
  have := fun t => matrix_linear_eq_lem_9368 (m := m) le_rfl (core_arithmetic_le_lem_1346 m.op.1 t)
  refine ⟨(S.finite_toSet.biUnion fun t _ => Set.finite_range fun q : CoreArithmeticNs816 m.Γ (val_lt_lem_128 t m.Γ) => t * (q.out : T.G)⁻¹).toFinset, fun β b => ?_⟩
  obtain ⟨t, t1, t2⟩ := k β b
  obtain ⟨a, e⟩ := QuotientGroup.mk_out_eq_mul ((val_lt_lem_128 t m.Γ).subgroupOf m.Γ) ⟨_, inv_mem t2⟩
  refine ⟨_, (Set.Finite.mem_toFinset _).2 (Set.mem_biUnion t1 ⟨(⟨_, inv_mem t2⟩ : m.Γ), rfl⟩), ?_⟩
  beta_reduce
  rw [e]
  simpa [mul_assoc] using inv_mem (show t * a.1.1 * t⁻¹ ∈ m.Γ from a.2)
theorem core_arithmetic_eq_lem_18126 {y' : T.X} (h : MatrixLinearNs2076 m V p y y') (a : γ ∈ m.Γ) (b : β ∈ m.Γ) : MatrixLinearNs2076 m V p (γ • y) (β • y') :=
  ⟨h.1.smul a, h.2.imp fun _ k i => by rw [artin_galois_eventually_lem_22 (m.core_arithmetic_mem_lem_118 i) a, artin_galois_eventually_lem_22 (m.core_arithmetic_mem_lem_118 i) b]; exact k i⟩

theorem coprime_eventually_lem (matrixLinearDef_1292 : IsFinrankEqPred26) (matrixDef_726 : cardSumZmodDef) (ge : PolynomialRingsNs1888) (mvpolyPolyAbsDef_78 : AbsStruct34) : UniformBounds := by
  classical
  intro T m V p G 𝓗 δ s Φ x I τ B a b
  obtain ⟨w, W, -⟩ := matrix_linear_ne_zero_lem_358 mvpolyPolyAbsDef_78 G b.matrix_linear_eq_lem_3254.1
  have F := val_exists_lem_184 G b W
  replace b := b.pb.1
  have J := F.matrix_linear_eq_lem_220 ge mvpolyPolyAbsDef_78 G b
  have D := F.matrix_linear_exists_lem_22 G (card_le_of_mvpoly_poly_lem_20 B a).1 b J
  obtain ⟨e, S⟩ := D.sum_exists_lem_6 W.1 (polynomial_rings_exists_lem_58 δ) inf_le_left
  obtain ⟨R, hR⟩ := abelian_heights_eq_lem_8 B
  choose d f f1 f2 linear_recurrence_eq_lem_228 linear_recurrence_eq_lem_836 using fun r : T.G => show ∃ d, ∃ f ∈ m.B V ⊥, T.PolynomialRingsNs64 d f ∧ w.valuation (T.ι f) = 1 ∧ ∀ y,
      V.valuation (T.ev y f) = 1 → r ∈ 𝓗 → MatrixLinearNs2076 m V p y (r • y) → r * δ⁻¹ ∈ m.Γ by
    obtain ⟨s', Φ', b', o, u⟩ := norm_integral_eq_of_measurable_lem matrixLinearDef_1292 G W.1 r
    by_cases n : ∀ i l : m.κ, w.valuation (T.ι (polynomial_rings_eq_lem_78 p Φ' i l)) < 1
    · refine ⟨0, 1, one_mem _, by simpa using matrix_linear_mem_lem_526 1, by simp, fun _ _ k _ => ?_⟩
      obtain ⟨γ, l, q, y⟩ := matrix_linear_eq_of_mvpoly_poly_lem_8 G B a k b b' J (SchemesCurvesNs286.matrix_linear_eq_lem_220 ge mvpolyPolyAbsDef_78 G b' ⟨W.1, o, u, n⟩)
      simpa [mul_assoc] using mul_mem q (inv_mem (show δ * γ * δ⁻¹ ∈ m.Γ from
        (D γ l fun j f r d => y j f (m.val_exists_lem_148.1 r).1 d (val_lt_lem_206 W.1 r)).2))
    obtain ⟨i, l, n⟩ : ∃ i l : m.κ, ¬ w.valuation (T.ι (polynomial_rings_eq_lem_78 p Φ' i l)) < 1 := by simpa only [not_forall] using n
    choose k t t1 t2 matrix_linear_le_lem_2088 matrix_linear_lt_lem_352 using fun i => artin_galois_mem_of_mvpoly_poly_lem_12 G bot_le W.1 matrix_linear_iff_lem_414 (o i) ((core_arithmetic_eq_lem_19954 b').2 (m.matrix_linear_mem_lem_1776 i))
    have q : ∀ i, (∏ i, t i) * Φ' (m.z i) ∈ m.B V ⊥ := fun i => by
      rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), mul_assoc]; exact mul_mem (prod_mem fun i _ => t1 i) (matrix_linear_lt_lem_352 i)
    have z := fun i => pow_mem (m.artin_galois_le_lem_568 (V := V) bot_le (m.core_arithmetic_mem_lem_880 V i)) p
    have v : (∏ i, t i) * polynomial_rings_eq_lem_78 p Φ' i l ∈ m.B V ⊥ := by
      rw [mul_sub, ← mul_assoc, ← mul_assoc]; exact sub_mem (mul_mem (q i) (z l)) (mul_mem (q l) (z i))
    exact ⟨_, _, v, zmod_eq_lem_358 (sum_prod_mem_lem_208 _ fun i _ => t2 i) (polynomial_rings_mem_lem_574 b' i l).1, subsetEqualIndicator (val_lt_lem_206 W.1 v) (by rwa [map_mul, val_mem_lem_64 (by simp [matrix_linear_le_lem_2088])]),
      fun y u _ h => ((val_lt_lem_48 G.1.ne_zero b' h (fun i => MatrixLinearNs1644.val_lt_lem_84 h.1.1 (q i)) i l).ne u).elim⟩
  obtain ⟨N, coreArithmeticDef_782⟩ := S.core_arithmetic_eq_zero_lem_70 G matrixDef_726 b F
  obtain ⟨i, u⟩ := F.one
  obtain ⟨j, coreArithmeticDef_1900⟩ := S.dg
  have P := prod_mem (t := R) fun r _ => f1 r
  obtain ⟨h, h1, h2, h3, h4⟩ := ideal_prime_eq_zero_lem le_rfl (mul_mem (mul_mem (constantZero S.mem) (coreArithmeticDef_782 i)) P) T.ι (fun _ => val_lt_lem_206 W.1) (by simp [S.one, u, linear_recurrence_eq_lem_228])
  obtain ⟨k, h3⟩ := h3 _ (zmod_eq_lem_358 (zmod_eq_lem_358 coreArithmeticDef_1900 (zmod_eq_lem_358 (tot_deg_le_of_mvpoly_poly_lem_204 coreArithmeticDef_1900 N) ((core_arithmetic_eq_lem_19954 b).2 (m.matrix_linear_mem_lem_1776 i)))) (sum_prod_mem_lem_208 R fun r _ => f2 r))
  refine ⟨k, ⟨h, core_arithmetic_mem_lem_582 G (constantZero h1) (m.val_exists_lem_148.1 h1).1⟩, h3, fun t => ((W.1 _).2.2 t).ne h2, fun y o v => ?_⟩
  obtain ⟨γ, l, v⟩ : ∃ γ ∈ m.Γ, V.valuation (T.ev (γ • y) (e * (e ^ N * Φ (m.z i)) * ∏ r ∈ R, f r)) = 1 := by_contra fun n =>
    (show V.valuation _ < 1 from h4 (matrixLinearDef_138 (T.ev y : T.R →+* ℂ) V) fun γ l t r => show V.valuation (T.ev y _) < 1 by
      rw [map_mul, artin_galois_eq_lem_146]
      exact small (mvpoly_poly_val_lt_lem_4 (MatrixLinearNs1644.val_lt_lem_84 (o.smul (inv_mem l)).1 (mul_mem (mul_mem (constantZero S.mem) (coreArithmeticDef_782 i)) P)) fun z => n ⟨_, inv_mem l, z⟩)
        (MatrixLinearNs1644.val_lt_lem_84 o.1 r)).ne v
  replace o := o.smul l
  have t := fun f (r : f ∈ m.B V ⊥) => MatrixLinearNs1644.val_lt_lem_84 o.1 r
  rw [map_mul (T.ev _), map_mul (T.ev _)] at v
  obtain ⟨v1, v3⟩ := schemes_curves_eq_lem_1120 (mul_mem (t _ (constantZero S.mem)) (t _ (coreArithmeticDef_782 i))) (t _ P) v
  obtain ⟨v1, v2⟩ := schemes_curves_eq_lem_1120 (t _ (constantZero S.mem)) (t _ (coreArithmeticDef_782 i)) v1
  refine ⟨γ, l, ?_, fun β k core_arithmetic_le_lem_1694 => ?_⟩
  · obtain ⟨I', τ', c⟩ := (mvpolyPolyAbsDef_78 T m V p G _).1 o
    replace v2 : V.valuation (T.ev (γ • y) (Φ (m.z i))) = 1 := by simpa [v1] using v2
    have := core_arithmetic_eq_lem_18126 (y' := δ • γ • y) ⟨o, s * T.ev (γ • y) (m.z i) ^ p / T.ev (γ • y) (Φ (m.z i)), fun n => by
      have := (mvpoly_poly_tot_deg_iff_lem_10.1 v2).1
      rw [← val_mem_lem_64 v2]
      convert (S.polynomial_rings_eq_lem_4404 G matrixDef_726 mvpolyPolyAbsDef_78 c v1 (polynomial_rings_mem_lem_574 b n i).2 (val_ne_zero_lem_46 (F.fr n i))).2 (F.fr n i) 0 using 2
      rw [coeff_zero_eq_constantCoeff, c.2.2.1, map_sub, map_mul, map_mul, map_pow, map_pow, b _ (m.z n), MatrixLinearNs1644.schemes_curves_eq_lem_1672]
      field_simp⟩ (inv_mem l) (one_mem _)
    simpa [mul_smul] using this
  have k := (B.1 β k _ (inv_mem l)).2
  obtain ⟨r, r1, r2⟩ := hR _ k
  rw [← Finset.mul_prod_erase R f r1, map_mul (T.ev _)] at v3
  have := linear_recurrence_eq_lem_836 r _ (schemes_curves_eq_lem_1120 (t _ (f1 r)) (t _ (prod_mem fun r _ => f1 r)) v3).1 (by simpa [mul_assoc] using (B.1 _ k _ r2).1)
    (by simpa [mul_smul] using core_arithmetic_eq_lem_18126 core_arithmetic_le_lem_1694 l r2)
  simpa [mul_assoc] using mul_mem (inv_mem r2) this

theorem val_exists_lem_94 (b : PolynomialRingsNs1260 s g Φ) (b' : PolynomialRingsNs1260 s' g Φ') (i l : m.κ) : Φ (m.z i) * Φ' (m.z l) = Φ (m.z l) * Φ' (m.z i) := polynomial_rings_eq_of_mvpoly_poly_lem_898 fun x => by
  simp only [map_mul, b _ _, b' _ _, MatrixLinearNs1644.schemes_curves_eq_lem_1672]; ring
theorem val_exists_lem_92 (G : ArtinGaloisNs636 m V p) (l : m.ConvexMeasureSitesNs A) (le : H ≤ m.Γ) (u : m.PolynomialRingsNs106 V w) (u' : m.PolynomialRingsNs106 V w')
    (h : ∀ f ∈ m.B V H, w'.valuation (T.ι f) < 1 → w.valuation (T.ι f) < 1) : ∃ γ ∈ H, ∀ f ∈ T.polynomial_rings_exists_lem A,
      (w.valuation (T.ι f) < 1 → w'.valuation (T.ι (T.ρ γ⁻¹ f)) < 1) ∧ (w.valuation (T.ι f) = 1 → w'.valuation (T.ι (T.ρ γ⁻¹ f)) = 1) := by
  classical
  have := matrix_linear_eq_lem_9368 le l.op
  have := Fintype.ofFinite (CoreArithmeticNs816 H A)
  choose P PolynomialRingsNs244 BinaryPolynomial using fun q : CoreArithmeticNs816 H A => TensorLiouvilleNs16.T.polynomial_rings_prop_lem_22 ((T.ι.comp (T.ρ q.out : T.R →+* T.R)).comp (m.B V A).subtype) w
    fun b => val_lt_lem_206 u (IsAbsLtPred30 (le q.out.2) b.2)
  obtain ⟨Q, -, IsValProdExistsPred⟩ := TensorLiouvilleNs16.T.polynomial_rings_prop_lem_22 (T.ι.comp (m.B V A).subtype) w' fun b => val_lt_lem_206 u' b.2
  obtain ⟨q, -, k⟩ := (Ideal.subset_union_prime_finite (Set.finite_univ (α := CoreArithmeticNs816 H A)) (f := P) (1 : H) (1 : H) (fun i _ _ _ => PolynomialRingsNs244 i)
      (I := Q)).1 fun b r => by_contra fun n => by
    have a := (m.val_exists_lem_148.1 b.2).1
    have t := fun q : CoreArithmeticNs816 H A => IsAbsLtPred30 (le q.out.2) b.2
    refine (h (∏ q : CoreArithmeticNs816 H A, T.ρ q.out b.1) (m.val_exists_lem_148.2 ⟨by simpa [Polynomial.coeff_zero_prod] using poly_coeff_val_exists_lem a 0,
      matrix_linear_iff_lem_1272.1 (prod_mem fun q _ => t q)⟩) ?_).ne ?_
    · rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ ((1 : H) : CoreArithmeticNs816 H A)), matrix_linear_mem_lem_1998 a, map_mul]
      exact small ((IsValProdExistsPred b).1 r) (val_lt_lem_206 u' (prod_mem fun q _ => t q))
    · rw [map_prod, map_prod]
      exact Finset.prod_eq_one fun q _ => subsetEqualIndicator (val_lt_lem_206 u (t q)) fun z => n (Set.mem_biUnion trivial ((BinaryPolynomial q b).2 z))
  have a := inv_mem (le q.out.2)
  have linear_recurrence_eq_lem_486 : ∀ f ∈ m.B V A, w.valuation (T.ι f) = 1 → w'.valuation (T.ι (T.ρ (q.out : T.G)⁻¹ f)) = 1 := fun f b t => subsetEqualIndicator (val_lt_lem_206 u' (IsAbsLtPred30 a b))
    fun z => ((BinaryPolynomial q _).1 (k ((IsValProdExistsPred ⟨_, l.artin_galois_exists_of_submodule_lem V a b⟩).2 z))).ne ((congrArg (fun y => w.valuation (T.ι y)) (artin_galois_eq_lem_12 _ f)).trans t)
  refine ⟨q.out, q.out.2, fun f b => ⟨fun t => ?_, fun t => ?_⟩⟩
  · obtain ⟨c, c1, c2, matrix_linear_eq_lem_12938⟩ := val_lt_lem_72 G u t
    obtain ⟨e, e1, e2, matrix_linear_eq_lem_9940⟩ := matrix_linear_prop_lem_120 G l.le u ((SchemesCurvesNs450 A).mul_mem ((SchemesCurvesNs450 A).algebraMap_mem _) b) c2
    rw [matrix_linear_eq_lem_12938, map_mul, map_mul, AlgEquiv.commutes]
    exact small ((u'.val_iff_lem_138 c).2 c1) (val_sum_ne_zero_lem (linear_recurrence_eq_lem_486 e e1 e2) (by rw [← map_mul, ← map_mul]; exact val_lt_lem_206 u' (IsAbsLtPred30 a matrix_linear_eq_lem_9940)))
  · obtain ⟨e, e1, e2, matrix_linear_eq_lem_9940⟩ := matrix_linear_prop_lem_120 G l.le u b (val_mem_lem_6 t)
    rw [← val_mem_lem_64 (linear_recurrence_eq_lem_486 e e1 e2), ← map_mul T.ι, ← map_mul]; exact linear_recurrence_eq_lem_486 _ matrix_linear_eq_lem_9940 (by simp [e2, t])

theorem core_arithmetic_eq_lem_25010 (matrixLinearDef_1292 : IsFinrankEqPred26) (ge : PolynomialRingsNs1888) (mvpolyPolyAbsDef_78 : AbsStruct34) (measurableDef_2 : IsIdealExistsPred8) (cn : IsArtinGaloisIffPred80) : IsCoreArithmeticExistsPred24 := by
  rintro T m V p G 𝓗 δ s Φ x I τ s' Φ' y I' τ' B a matrix_linear_le_of_matrix_lem_2 b' c ⟨u, -, -, -, h⟩ σ Ψ A matrixMatrixDef_222 matrixLinearDef_1608 lv eA
  obtain ⟨w, W, -⟩ := matrix_linear_ne_zero_lem_358 mvpolyPolyAbsDef_78 G matrix_linear_le_of_matrix_lem_2.matrix_linear_eq_lem_3254.1
  obtain ⟨w', W', k⟩ := matrix_linear_ne_zero_lem_358 mvpolyPolyAbsDef_78 G c
  have F := val_exists_lem_184 G matrix_linear_le_of_matrix_lem_2 W
  have b := matrix_linear_le_of_matrix_lem_2.pb.1
  have t := c.2.2.1
  have z := matrixLinearDef_10 G c
  set i := I' 0
  have zp := fun l => (val_lt_lem_178 (val_ne_zero_lem_112 G) ((mvpolyPolyAbsDef_78 T m V p G y).2 I' τ' c (zmodZmodDef_140 m V l)).1).1
  have n : τ' (Φ (m.z i)) * (τ' (Φ (m.z i)))⁻¹ = 1 := MvPowerSeries.mul_inv_cancel _ fun e => (h i 0).ne (by
    rw [t, b, MatrixLinearNs1644.schemes_curves_eq_lem_1672, mul_eq_zero_iff_left s.ne_zero] at e
    simp [t, b' _ _, MatrixLinearNs1644.schemes_curves_eq_lem_1672, e, z])
  obtain ⟨u, h⟩ : ∃ u, ∀ l, CoreArithmeticNs3798 V (u * τ' (Φ (m.z l)) - τ' (m.z l) ^ p) := ⟨u * τ' (Φ' (m.z i)) * (τ' (Φ (m.z i)))⁻¹, fun l => by
    have := congrArg τ' (val_exists_lem_94 b b' i l)
    simp only [map_mul] at this
    convert h l using 2
    linear_combination u * τ' (Φ' (m.z l)) * n - u * (τ' (Φ (m.z i)))⁻¹ * this⟩
  have h1 : ∀ l, PolynomialRingsNs1006 V (u * τ' (Φ (m.z l))) := fun l => sub_add_cancel (u * _) _ ▸ fun a => add_mem (polynomial_rings_eq_lem_7288 (h l) a) (zp l a)
  have h0 : ∀ l, V.valuation (constantCoeff u * T.ev y (Φ (m.z l)) - T.ev y (m.z l) ^ p) < 1 := fun l => by simpa [t] using h l 0
  have h2 : V.valuation (constantCoeff u * T.ev y (Φ (m.z i))) = 1 := sum_ne_zero_of_abs_lem (by simp [z]) (h0 i)
  have i0 : T.ι (Φ (m.z i)) ≠ 0 := fun e => by simp [show Φ (m.z i) = 0 from inj_eq_lem_352 (e.trans (map_zero _).symm)] at h2
  obtain ⟨s₁, Φ₁, b₁, o, v⟩ := norm_integral_eq_of_measurable_lem matrixLinearDef_1292 G W'.1 δ
  have F₁ : SchemesCurvesNs286 m V p Φ₁ w' := ⟨W'.1, o, v, fun l n => by
    have : CoreArithmeticNs3798 V (u * τ' (polynomial_rings_eq_lem_78 p Φ l n)) := by
      convert val_iff_lem_398 (coeff_exists_lem_14 (h l) (zp n)) (coeff_exists_lem_14 (h n) (zp l)) using 1
      simp only [map_sub, map_mul, map_pow, zmodZmodDef_140]; ring
    convert artin_galois_le_of_matrix_prime_lem (o i) ((k _ _ u (polynomial_rings_eq_lem_7288 this) (h1 i) (matrix_linear_iff_lem_630 (by simpa [t] using h2))).2 this) using 2
    rw [← mul_div_assoc, eq_div_iff i0, ← map_mul, ← map_mul]
    exact congrArg _ (by linear_combination m.z n ^ p * val_exists_lem_94 b b₁ i l - m.z l ^ p * val_exists_lem_94 b b₁ i n)⟩
  obtain ⟨N, le, l⟩ := m.matrix_le_lem_144 ((T.up A lv.1).2.1 _ (core_arithmetic_le_lem_1346 lv.1 δ))
  obtain ⟨γ, g1, g2⟩ := val_exists_lem_92 G l (H := m.Γ ⊓ val_lt_lem_128 δ m.Γ) inf_le_left W.1 W'.1 fun f r q => val_lt_lem_162 T.ι fun j => IsCoreArithmeticEqPred2 G (card_le_of_mvpoly_poly_lem_20 B a).1 b b₁
    (F.matrix_linear_eq_lem_220 ge mvpolyPolyAbsDef_78 G b) (F₁.matrix_linear_eq_lem_220 ge mvpolyPolyAbsDef_78 G b₁) (m.val_exists_lem_148.1 (MatrixLinearNs1644.coeff_mem_lem_16 r j)).1 (coeff_eq_lem_306 f j) (val_lt_lem_206 W.1 (MatrixLinearNs1644.coeff_mem_lem_16 r j)) (grw W'.1 r q j)
  obtain ⟨artin_galois_exists_lem_220, core_arithmetic_dvd_of_card_lem⟩ := cn T m V p G 1 s δ Φ x I τ σ Ψ A (by rwa [pow_one]) (by rwa [pow_one]) matrixLinearDef_1608 lv eA
  replace measurableDef_2 := (measurableDef_2 T m V p G A lv.1 lv.2.1 eA).1
  have c₁ := convex_measure_eq_lem_3866 G c g1.1
  have φ : ∀ l, T.ρ γ⁻¹ (Φ (m.z l)) = Φ (m.z l) := fun l => core_arithmetic_eq_lem_25726 b (m.core_arithmetic_mem_lem_118 l) _ (inv_mem g1)
  let r : ℂˣ := .mk0 _ (left_ne_zero_of_mul (mvpoly_poly_tot_deg_iff_lem_10.1 h2).1)
  have e : ∀ l, T.ev (r • s • δ • γ • y) (m.z l) = constantCoeff u * T.ev y (Φ (m.z l)) := fun l => by
    rw [MatrixLinearNs1644.schemes_curves_eq_lem_1672, ← b, artin_galois_eventually_lem_22 (core_arithmetic_eq_lem_25726 b (m.core_arithmetic_mem_lem_118 l)) g1]; rfl
  have pt : ∀ y', (∀ l, V.valuation (T.ev y' (m.z l) - T.ev y (m.z l) ^ p) < 1) → m.ArtinGaloisNs1088 V y' := fun y' q => MatrixLinearNs1644.supp_val_iff_lem.2
    ⟨fun l => sub_add_cancel (T.ev y' _) _ ▸ add_mem (val_ne_zero_lem_46 (q l)) (pow_mem (c.1.1 l) p),
      (MatrixLinearNs1644.supp_val_iff_lem.1 c.1).2.imp fun _ d => ⟨d.1, fun l v => sum_ne_zero_of_abs_lem (by simp [d.2 l v]) (q l)⟩⟩
  have o := pt _ fun l => (e l).symm ▸ h0 l
  obtain ⟨I₂, τ₂, c₂⟩ := (mvpolyPolyAbsDef_78 T m V p G _).1 o
  refine ⟨γ, g1, fun y' mv q => ⟨r * s, ?_⟩⟩
  rw [mul_smul]
  refine ⟨o, pt _ fun l => ?_, fun f d => ?_⟩
  · have := q _ (m.artin_galois_le_lem_568 lv.2.1 (m.core_arithmetic_mem_lem_880 V l))
    rwa [← mv _ (submodule_matrix_exists_lem_4 lv.2.1 (m.core_arithmetic_mem_lem_118 l)), matrixLinearDef_1608.2.1, artin_galois_eventually_lem_22 (m.core_arithmetic_mem_lem_118 l) g1.1] at this
  obtain ⟨f, rfl⟩ := Ψ.surjective f
  rw [poly_coeff_nat_deg_mem_lem_2 f, map_sum, map_sum, map_sum, ← Finset.sum_sub_distrib]
  refine V.valuation.map_sum_lt one_ne_zero fun j _ => ?_
  have d : co f j ∈ m.B V A := MatrixLinearNs1644.coeff_mem_lem_16 ((artin_galois_exists_lem_220 f).1 d) j
  have sum_eq_lem_1946 : T.PolynomialRingsNs64 j (co f j) := coeff_eq_lem_306 f j
  generalize co f j = f at d sum_eq_lem_1946 ⊢
  have d' := (artin_galois_exists_lem_220 f).2 d
  have h_eq_hyp_9216 := matrixLinearDef_1608.1.2.1 j f sum_eq_lem_1946
  have schemesCurvesDef_654 := fun l => submodule_matrix_exists_lem_4 (le.trans (inf_le_inf lv.2.1 (Subgroup.comap_mono lv.2.1))) (core_arithmetic_eq_lem_25726 (H := m.Γ) b (m.core_arithmetic_mem_lem_118 l))
  have D := (core_arithmetic_dvd_of_card_lem j f d sum_eq_lem_1946).2 i
  rw [pow_one] at D
  have D := (g2 _ ((SchemesCurvesNs450 N).sub_mem ((SchemesCurvesNs450 N).mul_mem ((SchemesCurvesNs450 N).pow_mem (submodule_matrix_exists_lem_4 l.le (m.core_arithmetic_mem_lem_118 i)) _) (submodule_matrix_exists_lem_4 le (core_arithmetic_eq_lem_25726 b (m.val_exists_lem_148.1 d').1)))
    ((SchemesCurvesNs450 N).mul_mem ((SchemesCurvesNs450 N).pow_mem (schemesCurvesDef_654 i) j) ((SchemesCurvesNs450 N).pow_mem (submodule_matrix_exists_lem_4 (le.trans inf_le_left) (m.val_exists_lem_148.1 d).1) p)))).1
    ((W.2 _ (polynomial_rings_eq_lem_7288 D)).2.2 D)
  have U := (g2 _ (schemesCurvesDef_654 i)).2 (F.val_eq_lem_462 (W.1.tensor_liouville_prop_lem_2 (a := zmodZmodDef_140 m V i) fun v => (MatrixLinearNs1644.mvpoly_poly_nat_deg_le_lem_56 c.1.1 v).ne z))
  rw [φ] at U
  have tensorPower := fun {F : PolynomialRingsNs8 T ℂ} (h : PolynomialRingsNs1006 V F) n => coeff_iff_lem_66.2 (pow_mem (coeff_iff_lem_66.1 h) n)
  have := (k (T.ρ γ⁻¹ (m.z i ^ (p * j) * Φ (Ψ f) - Φ (m.z i) ^ j * f ^ p)) (Φ (m.z i) ^ j) (u ^ j) (by
    convert polynomial_rings_mem_lem_66 (polynomial_rings_eq_lem_476 (tensorPower (zp i) j) ((core_arithmetic_le_lem_3978 G b c₁.2.2.1 (t := r) (μ := u) rfl c₂ h_eq_hyp_9216 (measurableDef_2 _ _ _ c₂ _ d')).1 fun l => by
      simpa [φ, mul_comm, -map_inv] using h1 l)) (polynomial_rings_eq_lem_476 (tensorPower (h1 i) j) (tensorPower (measurableDef_2 _ _ _ c₁ f d) p)) using 1
    simp only [map_sub, map_mul, map_pow, zmodZmodDef_140, φ, m.core_arithmetic_mem_lem_118 i _ (inv_mem g1.1), show ∀ a, τ'.comp (T.ρ γ⁻¹) a = τ' (T.ρ γ⁻¹ a) from fun _ => rfl]; ring)
    (by simpa [mul_pow] using tensorPower (h1 i) j) (matrix_linear_iff_lem_630 (by rw [map_pow, ← mul_pow, map_pow, map_pow, map_mul, t, h2, one_pow]))).1
    (by rw [map_div₀, map_pow, map_pow, U, one_pow, div_one]; exact D) 0
  obtain ⟨ν, hν⟩ := sub_dvd_pow_sub_pow (⟨_, val_mem_lem_6 h2⟩ : V) (⟨_, c.1.1 i⟩ ^ p) j
  have z : V.valuation (T.ev y (m.z i) ^ (p * j)) = 1 := by simp [z]
  rw [mv f (m.val_exists_lem_148.1 d).1, ← val_mem_lem_64 z]
  convert V.valuation.map_sub_lt (V.valuation.map_add_lt this (small (small (h0 i) ν.2) (pow_mem (MatrixLinearNs1644.val_lt_lem_84 c₁.1.1 d) p)))
    (artin_galois_le_of_matrix_prime_lem (val_mem_lem_6 z) (q f d)) using 2
  replace hν := congrArg Subtype.val hν
  simp only [coeff_zero_eq_constantCoeff, map_sub, map_mul, map_pow, t, φ, m.core_arithmetic_mem_lem_118 i _ (inv_mem g1.1), artin_galois_eq_lem_146, inv_inv, b _ (Ψ f),
    show T.ev (r • _) _ = _ from h_eq_hyp_9216 r _, AddSubgroupClass.coe_sub, MulMemClass.coe_mul, SubmonoidClass.coe_pow, r, Units.val_mk0] at hν ⊢
  linear_combination T.ev (γ • y) f ^ p * hν

end PureShimura.MatrixLinearNs2616
