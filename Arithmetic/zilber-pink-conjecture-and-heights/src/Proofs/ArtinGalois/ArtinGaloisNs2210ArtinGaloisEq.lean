import Proofs.CombinatoricsGraph.PureShimuraBoundsPolynomialRingsEq
import Proofs.ArtinGalois.ArtinGaloisNs2210ArtinGaloisExists

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.M.ArtinGaloisNs2210
open PureShimura PureShimura.ConvexMeasureNs108 PureShimura.ConvexMeasureNs108.ArtinGaloisNs2210 PureShimuraBounds.K.ArtinGaloisNs2210 NumberField Polynomial Module IntermediateField
variable {b l : ℕ} {F : ℕ → ℕ}

instance h_step_hyp_43580 (b : ℕ) : NumberField (CardStruct150 b) := {}
theorem artin_galois_eq_lem_2858 (b : ℕ) : Normal ℚ (CardStruct150 b) := normal_iff.2 fun x => ⟨Algebra.IsIntegral.isIntegral x, by
  rw [IntermediateField.minpoly_eq]
  exact splits_of_mem_adjoin ℚ ℂ (fun z h => ⟨(bij_iff_lem h).isIntegral, splits_of_splits (IsAlgClosed.splits _) fun r m =>
    subset_adjoin _ _ (h.imp fun P k => ⟨k.1, k.2.1, k.2.2.1, (aeval_map_algebraMap ℚ r P).symm.trans (aeval_eq_zero_of_dvd_aeval_eq_zero
      (minpoly.dvd ℚ z ((aeval_map_algebraMap ℚ z P).trans k.2.2.2)) (aeval_eq_zero_of_mem_rootSet m))⟩)⟩) x.2⟩
instance h_step_hyp_628 (b : ℕ) : @IsGalois ℚ _ (CardStruct150 b) _ DivisionRing.toRatAlgebra := @IsGalois.mk ℚ _ (CardStruct150 b) _ DivisionRing.toRatAlgebra _ (artin_galois_eq_lem_2858 b)
theorem artin_galois_eq_lem_3208 (convexMeasureDef_642 : l ≠ 0) (h : l ≤ b) : ∃ ζ : CardStruct150 b, IsPrimitiveRoot ζ l :=
  have r := Complex.isPrimitiveRoot_exp l convexMeasureDef_642
  ⟨⟨_, combinatorics_graph_le_of_abs_lem_20 ⟨X ^ l - C 1, X_pow_sub_C_ne_zero (Nat.pos_of_ne_zero convexMeasureDef_642) 1, natDegree_X_pow_sub_C.le, fun i => by
    rw [coeff_sub, coeff_X_pow, coeff_C, abs_le]; split_ifs <;> omega, by simp [r.1]⟩ h⟩,
    .of_map_of_injective (f := (CardStruct150 b).val) r Subtype.val_injective⟩
theorem inf_place_finrank_le_lem_2 (h : 4 ≤ b) : IsTotallyComplex (CardStruct150 b) := (artin_galois_eq_lem_3208 four_ne_zero h).elim fun _ r =>
  nrRealPlaces_eq_zero_iff.1 (InfinitePlace.IsPrimitiveRoot.nrRealPlaces_eq_zero_of_two_lt (by omega) r)
theorem finrank_eq_lem_118 (h : 4 ≤ b) : K.ArtinGaloisNs2210.ConvexMeasureSitesNs b 6 (finrank ℚ (CardStruct150 b)) ∧ K.ArtinGaloisNs2210.ConvexMeasureSitesNs b 151 (coreArithmeticDef_2492 (CardStruct150 b)) := by
  have := (matrix_linear_prop_of_matrix_lem K.CoreArithmeticNs186.norm_le_lem_130 h (poly_abs_le_lem_6 b).toFinset fun z => (poly_abs_le_lem_6 b).mem_toFinset.1).2
  rw [Set.Finite.coe_toFinset] at this
  obtain ⟨d, _, -, M, -, m, -, -, -, -, -, -, D, -⟩ := this
  have t : K.ArtinGaloisNs2210.ConvexMeasureSitesNs b 0 2 := ⟨h, le_trans (by omega) h⟩
  exact ⟨d, (((t.pow d).mul m).mono (by omega)).convexMeasureDef_16 (Nat.mul_le_mul_left _ (Int.ofNat_le.1 ((Int.natCast_natAbs _).trans_le D)))⟩
theorem mono_exists_lem_10 {i j c x : ℕ} (h : K.ArtinGaloisNs2210.ConvexMeasureSitesNs b j c) (k : K.ArtinGaloisNs2210.ConvexMeasureSitesNs c i x) : K.ArtinGaloisNs2210.ConvexMeasureSitesNs b (i + j) x := ⟨h.1, k.2.trans (by
  rw [Function.iterate_add_apply]
  exact Monotone.iterate (fun _ _ h => Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos h)) i h.2)⟩

theorem matrix_linear_eq_zero_of_det_lem (e : ℕ) : e ≠ 0 → ∀ b k, 4 ≤ b → e ≤ b → ∃ b', K.ArtinGaloisNs2210.ConvexMeasureSitesNs b (700 * e) b' ∧ ∃ i φ, CoreArithmeticNs2062 (ArtinGaloisNs2824 (CardStruct150 b) b) (ArtinGaloisNs2824 (CardStruct150 b') b') k i e φ := by
  induction e using induction_on_primes with
  | zero => exact absurd rfl
  | one => exact fun _ b k h _ => ⟨b, .mono (k := 0) ⟨h, le_rfl⟩ (by omega), k, _, galois_ideal_norm_ideal_exists_lem_2 subset_rfl⟩
  | prime_mul l e p ih =>
    intro z b k h le
    have e0 := Nat.pos_of_ne_zero (right_ne_zero_of_mul z)
    have lb := (Nat.le_mul_of_pos_right l e0).trans le
    have artin_galois_le_lem_2990 := (Nat.le_mul_of_pos_left e p.pos).trans le
    obtain ⟨ζ, r⟩ := artin_galois_eq_lem_3208 p.ne_zero lb
    have := inf_place_finrank_le_lem_2 h
    obtain ⟨d, m⟩ := finrank_eq_lem_118 h
    have o : K.ArtinGaloisNs2210.ConvexMeasureSitesNs b 0 b := ⟨h, le_rfl⟩
    have t := ((o.add m).add (d.mul (o.convexMeasureDef_16 lb))).add ((((((m.mul (o.add m).computable_abs_exists_lem).add (o.convexMeasureDef_16 (b := 1) (by omega))).pow (o.convexMeasureDef_16 lb)).pow d)).mul (d.pow d))
    generalize hc : b + coreArithmeticDef_2492 (CardStruct150 b) + _ + _ = c at t
    obtain ⟨i, φ, log_sum_prod_exists_lem⟩ := artin_galois_exists_of_galois_prime_lem (K := CardStruct150 c) (n := b + coreArithmeticDef_2492 (CardStruct150 b)) (k := k) (inclusion (combinatorics_graph_le_of_abs_lem_36 (by omega))).toRingHom p r (by omega) (by omega)
      fun γ w => by
        obtain ⟨ρ, q⟩ := IsAlgClosed.exists_pow_nat_eq ((γ : CardStruct150 b) : ℂ) p.pos
        obtain ⟨m1, log_sum_prod_exists_lem⟩ := witt_subspace_eq_lem_6 γ.isIntegral_coe (Nat.one_le_pow _ _ (Nat.succ_pos _)) w
        refine ⟨⟨ρ, combinatorics_graph_le_of_abs_lem_20 ⟨expand ℤ l (minpoly ℤ (γ : CardStruct150 b)), (expand_ne_zero p.pos).2 (minpoly.ne_zero γ.isIntegral_coe),
          (natDegree_expand _ _).trans_le ((Nat.mul_le_mul_right l m1).trans (hc ▸ (Nat.le_add_left _ _).trans (Nat.le_add_right _ _))), fun j => ?_, by
            rw [expand_aeval, q]
            exact (aeval_algHom_apply ((CardStruct150 b).val.restrictScalars ℤ) _ _).trans (by rw [minpoly.aeval, map_zero])⟩ le_rfl⟩, Subtype.ext q⟩
        rw [coeff_expand p.pos]
        split_ifs
        exacts [(log_sum_prod_exists_lem _).trans (Int.ofNat_le.2 (hc ▸ Nat.le_add_left _ _)), Int.natCast_nonneg c]
    obtain ⟨b', t', j, χ, abelian_heights_eq_lem_2914⟩ := ih e0.ne' c i (by omega) (by omega)
    exact ⟨b', (mono_exists_lem_10 t t').mono (by have := Nat.mul_le_mul_right e p.two_le; omega), j, _, by
      simpa only [mul_one, one_mul, mul_comm e] using (((galois_ideal_norm_ideal_exists_lem_2 (ideal_iff_lem_18 (by omega))).comp log_sum_prod_exists_lem).comp (galois_ideal_norm_ideal_exists_lem_2 (ideal_iff_lem_18 (by omega)))).comp abelian_heights_eq_lem_2914⟩

theorem convex_measure_eq_lem_4730 (g : PolynomialRingsNs712 F) : IsPolynomialRingsFrequentlyPred F := by
  intro R L _ _ m matrix_linear_mem_of_mvpoly_poly_lem_134 le z submodule_iff_lem_122 p q lt V _ h s w matrix_linear_mem_lem_2754 tensorPower
  have matrix_linear_mem_of_mvpoly_poly_lem_134 : 65536 ≤ R := matrix_linear_mem_of_mvpoly_poly_lem_134
  obtain ⟨e, e0, e1, k⟩ := core_arithmetic_eventually_lem_98 L z
  obtain ⟨k, hk⟩ := k (R + e) (by omega)
  obtain ⟨i, φ, m1⟩ := ext1 (K := CardStruct150 (R + e)) (n := R + e) (k := k) (inclusion (le.trans (combinatorics_graph_le_of_abs_lem_36 (by omega)))).toRingHom
  obtain ⟨b, t, j, χ, log_sum_prod_exists_lem⟩ := matrix_linear_eq_zero_of_det_lem e e0 (R + e) i (by omega) (by omega)
  obtain ⟨d, n⟩ := finrank_eq_lem_118 (b := R) (by omega)
  obtain ⟨d', n'⟩ := finrank_le_lem_298 (inclusion le).toRingHom
  have o : K.ArtinGaloisNs2210.ConvexMeasureSitesNs R 0 R := ⟨by omega, le_rfl⟩
  have x := (((o.convexMeasureDef_16 submodule_iff_lem_122).pow (d.convexMeasureDef_16 d')).mul ((o.convexMeasureDef_16 (b := 2) (by omega)).pow ((n.convexMeasureDef_16 n').computable_abs_exists_lem.pow (d.convexMeasureDef_16 d')))).convexMeasureDef_16 e1
  have y := (o.add ((o.convexMeasureDef_16 (b := 1401) (by omega)).mul x)).fin (by omega)
  have u : b ≤ F R := ((mono_exists_lem_10 (b := ack 6 R) (j := 0) ⟨by omega, show R + e ≤ ack 6 R by omega⟩ t).fin (by omega)).trans (g.polynomial_rings_le_lem_1280 (j := 2))
  exact hk _ b j _ p (mul_one e ▸ m1.comp log_sum_prod_exists_lem) q (u.trans_lt lt) (finrank_le_lem_162 (CardStruct150 b).val.toRingHom q ⟨V, h⟩ fun a => prime_val_le_of_abs_lem s u a a.2)
    ⟨w, matrix_linear_mem_lem_2754.isPrime, fun o => q.ne_zero (Nat.cast_eq_zero.1 (Ideal.mem_bot.1 (o.le tensorPower)))⟩ tensorPower

theorem tor (g : PolynomialRingsNs712 F) (matrix_linear_iff_lem_120 : matrixMatrixDef_282 F) : IsFinrankNcardAbsLePred8 (IsCombinatoricsGraphLePred60 F) := by
  intro D c 𝔱 m R abs_lt_lem_418 z submodule_iff_lem_122 p q lt V h _ s
  obtain ⟨e, al, he⟩ := matrix_linear_iff_lem_120 D c 𝔱 R abs_lt_lem_418
  have ch := g.complex_analytic_eq_lem_4 abs_lt_lem_418.1.1
  have n := abs_lt_lem_418.1.2.1.1
  have := inf_place_finrank_le_lem_2 (b := F R) (by omega)
  let j := (CardStruct150 (F R)).val.toRingHom
  have ii : ∀ {a} {x : CardStruct150 (F R)}, PolynomialRingsNs410 a x → IsIntegral ℤ (a.factorial * x) := fun k =>
    (isIntegral_algHom_iff j.toIntAlgHom j.injective).1 (K.CoreArithmeticNs186.norm_le_lem_130 _ _ (K.P.coeff_ne_zero_lem_18 j k)).2.2.2.2.1
  have deriv_norm_integral_le_lem_2 : ∀ {x : CardStruct150 (F R)}, PolynomialRingsNs410 (F R) x.1 → PolynomialRingsNs410 (F R) x := fun k => k.imp fun P k =>
    ⟨k.1, k.2.1, k.2.2.1, j.injective ((aeval_algHom_apply j.toIntAlgHom _ P).symm.trans (k.2.2.2.trans (map_zero j).symm))⟩
  have core_arithmetic_le_lem_1694 := g.computable_abs_exists_lem (F (F (F R))) le_rfl
  have y2 := g.mul _ core_arithmetic_le_lem_1694 core_arithmetic_le_lem_1694
  have h_val_hyp_172 := g.mul _ (show m ≤ _ by omega) y2
  refine core_arithmetic_eq_lem_5314 abs_lt_lem_418.2.1 z e he j (.of fun a i => ⟨e i a, combinatorics_graph_le_of_abs_lem_20 (al i a)⟩) (fun _ => rfl) (F (F (F R))).factorial (fun u a i b => ?_) q _
    (val_ne_of_galois_ideal_lem j q h (fun v => convex_measure_eq_lem_4730 g _ (CardStruct150 (F R)) _ (show 65536 ≤ _ by omega) (combinatorics_graph_le_of_abs_lem_36 (by omega)) (by positivity) h_val_hyp_172 p q (by omega) V h h
      (prime_val_le_of_abs_lem s (by omega)) _ v.isMaximal) (fun a => prime_val_le_of_abs_lem s (by omega) a a.2) fun σ o => ?_)
  · rw [zsmul_eq_mul, Int.cast_natCast]
    exact ii (g.linear_recurrence_eq_lem_954 ((deriv_norm_integral_le_lem_2 (al i a)).up (by omega)) (g.cont_measurable_matrix_eq_lem (fun a i => deriv_norm_integral_le_lem_2 (al i a)) (Matrix.nonsing_inv_mul _ u) (by simp; omega) (by omega) i b))
  · obtain ⟨x, a, k⟩ : ∃ x : CardStruct150 (F R), PolynomialRingsNs410 (F R) x ∧ σ x ≠ x := by_contra fun k => o (AlgEquiv.coe_algHom_injective
      (adjoin_algHom_ext ℚ fun x a => by_contra fun w => k ⟨⟨x, subset_adjoin _ _ a⟩, deriv_norm_integral_le_lem_2 a, w⟩))
    refine ⟨⟨_, ii a⟩, ?_⟩
    change V.valuation (j (σ (_ * x) - _ * x)) = 1
    rw [map_mul, map_natCast, ← mul_sub, map_mul, map_natCast, map_mul, val_le_lem_124 (b := F (F R)) (Int.cast_natCast (R := ℂ) _ ▸ PolynomialRingsNs274.polynomial_rings_le_of_abs_lem_8 (by
      rw [Nat.abs_cast]; exact Int.ofNat_le.2 (g.computable_abs_exists_lem _ le_rfl)) (by omega)) (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)) p q (by omega) V h, one_mul]
    exact val_le_lem_124 (K.P.coeff_ne_zero_lem_18 j (g.matrix_linear_le_lem_990 (K.P.coeff_ne_zero_lem_18 (σ : CardStruct150 (F R) →+* CardStruct150 (F R)) a) a)) ((map_ne_zero j).2 (sub_ne_zero.2 k)) p q (by omega) V h

end PureShimuraBounds.M.ArtinGaloisNs2210
