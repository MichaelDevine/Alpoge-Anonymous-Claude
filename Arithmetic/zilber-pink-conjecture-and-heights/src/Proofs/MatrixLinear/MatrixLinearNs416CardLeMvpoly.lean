import Proofs.CoreArithmetic.PolynomialRingsNs1402MonoEq66
import Proofs.PolynomialRings.KCoreArithmeticExists
import Proofs.CoreArithmetic.KPolynomialRingsNs1906
import Proofs.MatrixLinear.MatrixLinearNs1796MvpolyPolyTot
import Proofs.CoreArithmetic.CoreArithmeticNs3508CoreArithmeticExists

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace PureShimuraBounds.PolynomialRingsNs1402.MatrixLinearNs416
open PureShimura PureShimuraBounds.K Matrix Filter Topology
variable {D : PolynomialRingsNs280} {R : ℕ}
theorem card_le_of_mvpoly_poly_lem_20 : {p : CoreArithmeticNs1920 D.n ℂ | p * p = p ∧ ∀ x, ad D.L ℂ x * p = p * ad D.L ℂ x}.Countable := by
  have : SecondCountableTopology (CoreArithmeticNs1920 D.n ℂ) := inferInstanceAs (SecondCountableTopology (Fin D.n → Fin D.n → ℂ))
  have := (discreteTopology_subtype_iff (S := {p : CoreArithmeticNs1920 D.n ℂ | p * p = p ∧ ∀ x, ad D.L ℂ x * p = p * ad D.L ℂ x})).2 fun p ⟨a, b⟩ => by
    have k : Continuous fun x : CoreArithmeticNs1920 D.n ℂ => (1 - (x - p) * (x - p)).det :=
      (continuous_const.sub ((continuous_id.sub continuous_const).matrix_mul (continuous_id.sub continuous_const))).matrix_det
    refine inf_principal_eq_bot.2 (eventually_nhdsWithin_iff.2 (((k.continuousAt (x := p)).eventually_ne (y := 0) (by simp)).mono
      fun x n m ⟨a', b'⟩ => m (sub_eq_zero.1 (((isUnit_iff_isUnit_det _).2 n.isUnit).mul_left_eq_zero.1 ?_))))
    have c : p * x = x * p := MatrixLinearNs826.MatrixLinearNs1796.LinearRecurrenceNs142.matrix_linear_mem_lem_14 b b'
    have e1 : x * (x * p) = x * p := by rw [← mul_assoc, a']
    have e2 : p * (x * p) = x * p := by rw [← c, ← mul_assoc, a]
    simp only [mul_sub, sub_mul, mul_one, a, a', c, e1, e2]
    abel
  exact Set.countable_coe_iff.1 (TopologicalSpace.separableSpace_iff_countable.1 inferInstance)
theorem matrix_linear_eq_lem_2772 (h : ArtinGaloisNs818 D R) {p : CoreArithmeticNs1920 D.n ℂ} (a : p * p = p) (b : ∀ x, ad D.L ℂ x * p = p * ad D.L ℂ x) (i j) : PolynomialRingsNs410 (A 4 R) (p i j) := by
  have : PolynomialRingsNs1906 (witt_subspace_le_lem_560 h.1) D.L 0 := ⟨h.2.1⟩
  have d : IsArtinGaloisEqPred1512 (A 1 R) fun q : Unit × CoreArithmeticNs1920 D.n ℂ => q.2 * q.2 = q.2 ∧ ∀ x, ad D.L ℂ x * q.2 = q.2 * ad D.L ℂ x := polynomial_rings_prop_of_abs_lem_6 h.1
  have c : diff_deriv_eq_lem ℂ (CoreArithmeticNs1920 D.n ℂ) ≤ A 1 R := polynomial_rings_le_of_abs_lem_2 h.1 _
  have r : ArtinGaloisNs2632 ℂ (A 2 (A 1 R)) () p := ((CoreArithmeticNs186.polynomial_rings_eq_lem_1386 Unit _ _ ((coreArithmeticDef_2880 h.1).abs_lt_lem_418 1) (Nat.zero_le _) c _ d () () p ⟨a, b⟩).2 card_le_of_mvpoly_poly_lem_20).1
  rw [mono_eq_lem_66] at r
  have t : IsArtinGaloisEqPred1018 ℂ (A 1 (A 3 R)) p := CoreArithmeticNs186.artin_galois_ne_zero_of_mvpoly_poly_lem_36.1 Unit _ _ ((coreArithmeticDef_2880 h.1).abs_lt_lem_418 3) (Nat.zero_le _) (c.trans (core_arithmetic_le_lem_4240 (by omega) R)) _ _ (·.elim) r
  rw [mono_eq_lem_66] at t
  exact t (i, j, ())
theorem matrix_linear_eq_lem_8650 (h : ArtinGaloisNs818 D R) {k : Type} [Field k] (f : k →+* ℂ) {p : CoreArithmeticNs1920 D.n k} (c : MatrixLinearNs826.MatrixLinearNs636.LinearRecurrenceNs142 p) (i j) : PolynomialRingsNs410 (A 4 R) (p i j) :=
  P.polynomial_rings_eq_of_coeff_lem_18 f (matrix_linear_eq_lem_2772 h (c.map f).id (fun x => ((c.map f).r x).trans ((c.map f).l x).symm) i j)
theorem card_sum_exists_lem_10 (matrix_linear_eq_lem_10350 : MatrixLinearNs826.IsPolynomialRingsEventuallyPred8) : IsPolynomialRingsEqPred1012 (A 20) := fun _ R _ h e i j => matrix_linear_le_lem_554 (matrix_linear_eq_lem_8650 h Complex.ofRealHom (MatrixLinearNs826.MatrixLinearNs2740.combinatoricsGraphDef_12 matrix_linear_eq_lem_10350 e) i j) (core_arithmetic_le_lem_4240 (by omega) R)

theorem rel {ι τ : Type} [Fintype ι] (b : ContainsSpecialLinear R) (l : Fintype.card (Option ι) ≤ R) (w : Option ι → τ → ℚ) (hw : ∀ o t, PolynomialRingsNs410 R (w o t))
    {c : ι → ℚ} (e : ∀ t, ∑ j, c j * w (some j) t = w none t) :
    ∃ c : ι → ℚ, (∀ t, ∑ j, c j * w (some j) t = w none t) ∧ ∀ j, ∃ z : ℤ, ((A 1 R).factorial : ℚ) * c j = z := by
  have u : ∀ x : Option ι → ℚ, (∀ l ∈ Set.range fun t o => (w o t : ℂ), l ⬝ᵥ (fun i => (x i : ℂ)) = 0) ↔
      ∀ t, w none t * x none + ∑ j, w (some j) t * x (some j) = 0 := fun x => Set.forall_mem_range.trans (forall_congr' fun t => by
    rw [dotProduct, Fintype.sum_option]; norm_cast)
  obtain ⟨x, ⟨x1, core_arithmetic_le_lem_5742⟩, core_arithmetic_le_lem_5916⟩ := (CoreArithmeticNs186.core_arithmetic_eq_lem_4304 (Option ι) R (Set.range fun t o => (w o t : ℂ)) b l (by
    rintro _ ⟨t, rfl⟩ o; exact P.coeff_ne_zero_lem_18 (Rat.castHom ℂ) (hw o.1 t))).2 (.X none) (by
      rw [MvPolynomial.totalDegree_X]; exact le_trans (by norm_num) b) ⟨fun o => o.elim (-1) c, (u _).2 fun t => by
        simp only [Option.elim, mul_comm (w _ t), e]; ring, by simp⟩
  rw [MvPolynomial.eval_X, Rat.cast_ne_zero] at core_arithmetic_le_lem_5916
  choose y hy using fun o => (⟨_, (Rat.den_eq_one_iff _).1 (core_arithmetic_le_lem_5742 o).1⟩ : ∃ z : ℤ, (z : ℚ) = x o)
  refine ⟨fun j => -x (some j) / x none, fun t => ?_, fun j => ?_⟩
  · refine mul_right_cancel₀ core_arithmetic_le_lem_5916 ?_
    rw [eq_neg_of_add_eq_zero_left ((u x).1 x1 t), Finset.sum_mul, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ => by field_simp
  · have a := (core_arithmetic_le_lem_5742 none).2
    rw [← hy] at a core_arithmetic_le_lem_5916
    have a' : |y none| ≤ A 1 R := by exact_mod_cast a
    obtain ⟨q, hq⟩ := Int.natAbs_dvd.1 (Int.natCast_dvd_natCast.2 (Nat.dvd_factorial (Int.natAbs_pos.2 (Int.cast_ne_zero.1 core_arithmetic_le_lem_5916))
      (Int.ofNat_le.1 ((Int.natCast_natAbs _).trans_le a'))))
    refine ⟨-(q * y (some j)), ?_⟩
    show _ * (-x (some j) / x none) = _
    rw [← Int.cast_natCast, hq, ← hy none, ← hy (some j)]
    push_cast
    field_simp
theorem submodule_abs_le_lem_46 {n b : ℕ} {Γ : Subgroup (matrixLinearDef_768 n)} (nb : n ≤ b) (matrix_linear_eq_lem_4104 : 1 ≤ b) (gen : Γ ≤ Subgroup.closure {γ ∈ Γ | MatrixLinearNs1282 b γ}) :
    Submodule.span ℚ ((fun γ => submoduleDef_162 γ - 1) '' (Γ : Set (matrixLinearDef_768 n))) ≤
      Submodule.span ℚ ((fun γ => submoduleDef_162 γ - 1) '' {γ ∈ Γ | ∀ i j, |γ.1 i j| ≤ ((b * b) ^ (n * n + 1) : ℕ)}) := by
  obtain ⟨W, hW⟩ : ∃ W : ℕ → Submodule ℚ (CoreArithmeticNs1920 n ℚ), ∀ k, W k =
    Submodule.span ℚ ((fun γ => submoduleDef_162 γ - 1) '' {γ ∈ Γ | ∀ i j, |γ.1 i j| ≤ ((b * b) ^ (k + 1) : ℕ)}) := ⟨_, fun _ => rfl⟩
  have mvpolyPolyDef_182 : Monotone W := fun k l q => by
    rw [hW, hW]
    exact Submodule.span_mono (Set.image_mono fun γ m => ⟨m.1, fun i j => (m.2 i j).trans
      (Int.ofNat_le.2 (Nat.pow_le_pow_right (Nat.mul_pos matrix_linear_eq_lem_4104 matrix_linear_eq_lem_4104) (Nat.succ_le_succ q)))⟩)
  obtain ⟨k, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩ : ∃ k ≤ n * n, W (k + 1) ≤ W k := by_contra fun z => by
    have a : ∀ k ≤ n * n + 1, k ≤ Module.finrank ℚ (W k) := fun k => k.rec (fun _ => Nat.zero_le _) fun k ih l =>
      (ih (by omega)).trans_lt (Submodule.finrank_lt_finrank_of_lt (lt_of_le_not_ge (mvpolyPolyDef_182 k.le_succ) fun q => z ⟨k, by omega, q⟩))
    have := (a _ le_rfl).trans (Submodule.finrank_le _)
    simp [Module.finrank_matrix] at this
  have st : ∀ s ∈ Γ, (∀ i j, |s.1 i j| ≤ b) → ∀ γ, submoduleDef_162 γ - 1 ∈ W k → submoduleDef_162 (s * γ) - 1 ∈ W k := fun s m q γ x => by
    have s1 : submoduleDef_162 s - 1 ∈ W k := mvpolyPolyDef_182 k.zero_le (by
      rw [hW]
      exact Submodule.subset_span ⟨s, ⟨m, fun i j => (q i j).trans (Int.ofNat_le.2 (by simpa using Nat.le_mul_self b))⟩, rfl⟩)
    have id : ∀ γ, submoduleDef_162 (s * γ) - 1 = submoduleDef_162 s * (submoduleDef_162 γ - 1) + (submoduleDef_162 s - 1) := fun γ => by
      rw [show submoduleDef_162 (s * γ) = submoduleDef_162 s * submoduleDef_162 γ from L.matrix_eq_lem_940 _ _, mul_sub, mul_one, sub_add_sub_cancel]
    have : W k ≤ (W k).comap (LinearMap.mulLeft ℚ (submoduleDef_162 s)) := (hW k).trans_le (Submodule.span_le.2 (by
      rintro _ ⟨δ, ⟨d1, d2⟩, rfl⟩
      refine (Submodule.add_mem_iff_left _ s1).1 ((id δ).subst (motive := (· ∈ W k)) (linear_recurrence_eq_lem_500 ?_))
      rw [hW]
      refine Submodule.subset_span ⟨s * δ, ⟨mul_mem m d1, fun i j => ?_⟩, rfl⟩
      rw [Units.val_mul, mul_apply]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun l _ => (abs_mul _ _).trans_le
        (mul_le_mul (q i l) (d2 l j) (abs_nonneg _) (Nat.cast_nonneg _))).trans ?_)
      rw [Finset.card_fin, nsmul_eq_mul, pow_succ' (b * b) (k + 1), ← mul_assoc]
      exact_mod_cast Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ nb)))
    rw [id]
    exact add_mem (this x) s1
  rw [← hW]
  refine Submodule.span_le.2 ?_
  rintro _ ⟨γ, m, rfl⟩
  refine mvpolyPolyDef_182 linear_recurrence_eq_lem_486 (Subgroup.closure_induction_left (p := fun γ _ => submoduleDef_162 γ - 1 ∈ W k) ?_ (fun s a γ _ => st s a.1 (fun i j => (a.2 i j).1) γ)
    (fun s a γ _ => st _ (inv_mem a.1) (fun i j => (a.2 i j).2) γ) (gen m))
  rw [show submoduleDef_162 (1 : matrixLinearDef_768 n) = 1 from L.matrix_eq_lem_1670, sub_self]
  exact zero_mem _
open MatrixLinearNs826 in
theorem core_arithmetic_eq_lem_6862 (core_arithmetic_le_lem_6338 : F.MatrixLinearNs992) (IsMvpolyPolyCardExistsPred10 : MatrixLinearNs2868.IsTensorLiouvilleExistsPred64) (tensor_liouville_eq_lem : MatrixLinearNs1772) (matrix_linear_eq_lem_10350 : IsPolynomialRingsEventuallyPred8) (el : IsAbsExistsPred82) (fx : ArtinGaloisStruct484) (absDef_436 : IsFinrankInjEqZeroPred) (val_fld_3346 : F.PolynomialRingsNs1912) (abs_subset_lem : F.IsAbsMemPred16)
    (h : ArtinGaloisNs818 D R) (gen : IsAbsExistsPred132 D 3 R) {e} (he : IsSubmoduleEqZeroPred6 D e) : ∃ N₀, 0 < N₀ ∧ N₀ ≤ A 7 R ∧ MatrixLinearNs1556.CoreArithmeticNs3508.IsCoreArithmeticExistsPred132 D e N₀ := by
  obtain ⟨V, t, s, sp⟩ := IsMvpolyPolyCardExistsPred10 D 3 three_pos dvd_rfl
  obtain ⟨π, p, polynomial_rings_eq_lem_3886⟩ := MatrixLinearNs1556.idealSumDef core_arithmetic_le_lem_6338 tensor_liouville_eq_lem matrix_linear_eq_lem_10350 he t s
  have r1 : 1 ≤ R := le_trans (by norm_num) h.1
  obtain ⟨g, g1, g2, -⟩ := Submodule.exists_fun_fin_finrank_span_eq ℚ
    ((fun γ => submoduleDef_162 γ - 1) '' {γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3 | ∀ i j, |γ.1 i j| ≤ ((R * R) ^ (D.n * D.n + 1) : ℕ)})
  have h_exists_hyp_290 := fun i => (Submodule.mem_span_range_iff_exists_fun ℚ).1 (g2.ge (submodule_abs_le_lem_46 h.2.1.1 r1 gen.1 (sp _ (polynomial_rings_eq_lem_3886 (Pi.single i 1)))))
  have artin_galois_le_lem_818 := (Submodule.finrank_le (Submodule.span ℚ ((fun γ => submoduleDef_162 γ - 1) '' {γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3 | ∀ i j, |γ.1 i j| ≤
    ((R * R) ^ (D.n * D.n + 1) : ℕ)}))).trans_eq (show _ = D.n * D.n by simp [Module.finrank_matrix])
  choose γ h_mem_hyp_2934 h_step_hyp_49720 using g1
  have : PolynomialRingsNs1906 (witt_subspace_le_lem_560 h.1) D.L 0 := ⟨h.2.1⟩
  have n1 : D.n * D.n + 1 ≤ A 1 R := polynomial_rings_le_of_abs_lem_2 h.1 _
  have polynomial_rings_not_lem_24 : (R * R) ^ (D.n * D.n + 1) ≤ A 1 R := polynomial_rings_le_of_abs_lem_2 h.1 _
  have convexMeasureDef_106 : PolynomialRingsNs410 (A 1 R) (matrix_linear_mem_lem_2370 D.L ℂ).det := matrix_linear_le_lem_554 (K.core_arithmetic_le_lem (K := ℂ) (witt_subspace_le_lem_560 h.1) 99 (b := (matrix_linear_mem_lem_2370 D.L ℂ).det) (by decide) ()) (polynomial_rings_le_lem_248 h.1 99)
  have mvpoly_poly_tot_deg_le_lem_236 : ∀ (S : Type) [CommRing S], (matrix_linear_mem_lem_2370 D.L S).det = ((matrix_linear_mem_lem_2370 D.L ℤ).det : ℤ) := fun S _ => (Int.cast_det (matrix_linear_mem_lem_2370 D.L ℤ)).symm
  have polynomial_rings_le_lem_1608 := ((CoreArithmeticNs186.norm_le_lem_130 _ _ convexMeasureDef_106).2.2.2.2.2.2 ((matrix_linear_mem_lem_2370 D.L ℤ).det : ℤ) ((mvpoly_poly_tot_deg_le_lem_236 ℂ).trans (Rat.cast_intCast _).symm)).2
  rw [Rat.num_intCast] at polynomial_rings_le_lem_1608
  have polynomial_rings_exists_lem_690 : ContainsSpecialLinear (A 4 R) := (coreArithmeticDef_2880 h.1).abs_lt_lem_418 4
  have polynomial_rings_le_lem_1756 : ∀ i a b, PolynomialRingsNs410 (A 5 R) (ad D.L ℚ (π *ᵥ Pi.single i 1) a b) := fun i a b => by
    have : PolynomialRingsNs1906 (witt_subspace_le_lem_560 polynomial_rings_exists_lem_690) D.L 0 := ⟨(matrix_linear_eq_lem_12628 h (matrix_linear_le_lem_576 4 R)).2.1⟩
    have : LinearRecurrenceNs138 ℚ (witt_subspace_le_lem_560 polynomial_rings_exists_lem_690) π 0 := .cont_measurable_norm_eq_lem (matrix_linear_eq_lem_8650 h (Rat.castHom ℂ) p.ce)
    exact matrix_linear_le_lem_554 (K.core_arithmetic_le_lem (K := ℚ) (witt_subspace_le_lem_560 polynomial_rings_exists_lem_690) 99 (b := ad D.L ℚ (π *ᵥ Pi.single i 1)) (by decide) (a, b, ())) ((polynomial_rings_le_lem_248 polynomial_rings_exists_lem_690 99).trans_eq (mono_eq_lem_66 1 4 R))
  have polynomial_rings_le_lem_1080 : ∀ j a b, PolynomialRingsNs410 (A 5 R) (g j a b) := fun j a b => by
    have mvpoly_poly_eq_lem_1986 : ContainsSpecialLinear (A 1 R) := (coreArithmeticDef_2880 h.1).abs_lt_lem_418 1
    have : ∀ x y, CoreArithmeticNs1070 (witt_subspace_le_lem_560 mvpoly_poly_eq_lem_1986) ((γ j).1 x y).natAbs 0 := fun x y => .exp_abs_eq_lem (((h_mem_hyp_2934 j).2 x y).trans (Int.ofNat_le.2 polynomial_rings_not_lem_24))
    have : CoreArithmeticNs1070 (witt_subspace_le_lem_560 mvpoly_poly_eq_lem_1986) D.n 0 := ⟨h.2.1.1.trans (matrix_linear_le_lem_576 1 R)⟩
    rw [← h_step_hyp_49720]
    exact matrix_linear_le_lem_554 (K.core_arithmetic_le_lem (K := ℚ) (witt_subspace_le_lem_560 mvpoly_poly_eq_lem_1986) 99 (b := ((γ j).1.map (Int.cast : ℤ → ℚ) - 1 : CoreArithmeticNs1920 D.n ℚ)) (by decide) (a, b, ()))
      (((polynomial_rings_le_lem_248 mvpoly_poly_eq_lem_1986 99).trans_eq (mono_eq_lem_66 1 1 R)).trans (core_arithmetic_le_lem_4240 (by omega) R))
  have k : ∀ i, ∃ c : _ → ℚ, ∑ j, c j • g j = ad D.L ℚ (π *ᵥ Pi.single i 1) ∧ ∀ j, ∃ z : ℤ, ((A 6 R).factorial : ℚ) * c j = z := fun i => by
    obtain ⟨c, hc⟩ := h_exists_hyp_290 i
    obtain ⟨c', c1, c2⟩ := rel (R := A 5 R) ((coreArithmeticDef_2880 h.1).abs_lt_lem_418 5) (by
      rw [Fintype.card_option, Fintype.card_fin]; exact (Nat.succ_le_succ artin_galois_le_lem_818).trans (n1.trans (core_arithmetic_le_lem_4240 (by omega) R)))
      (fun o (t : Fin D.n × Fin D.n) => o.elim (ad D.L ℚ (π *ᵥ Pi.single i 1)) g t.1 t.2) (fun o t => o.rec (polynomial_rings_le_lem_1756 i _ _) fun j => polynomial_rings_le_lem_1080 j _ _)
      (c := c) fun t => (Matrix.sum_apply _ _ _ fun j => c j • g j).symm.trans (congrFun₂ hc t.1 t.2)
    rw [mono_eq_lem_66] at c2
    exact ⟨c', Matrix.ext fun a b => (Matrix.sum_apply _ _ _ _).trans (c1 (a, b)), c2⟩
  choose c c1 z c2 using k
  have d0 : (matrix_linear_mem_lem_2370 D.L ℚ).det ≠ 0 := L.det_ne_zero_lem_14 D.mem
  have MatrixLinearNs996 : 0 < (A 6 R).factorial * ((matrix_linear_mem_lem_2370 D.L ℤ).det.natAbs * (matrix_linear_mem_lem_2370 D.L ℤ).det.natAbs) :=
    Nat.mul_pos (Nat.factorial_pos _) (mul_self_pos.2 (Int.natAbs_ne_zero.2 (Int.cast_ne_zero.1 (mvpoly_poly_tot_deg_le_lem_236 ℚ ▸ d0))))
  refine ⟨_, MatrixLinearNs996, ?_, MatrixLinearNs1556.CoreArithmeticNs3508.core_arithmetic_prop_of_sum_lem_114 tensor_liouville_eq_lem matrix_linear_eq_lem_10350 el fx absDef_436 val_fld_3346 abs_subset_lem t s p polynomial_rings_eq_lem_3886 (g := fun _ => g) (γ := fun _ => γ) c1 (fun _ j => (h_mem_hyp_2934 j).1)
    (fun _ => h_step_hyp_49720) MatrixLinearNs996 (C := fun i j => (z i j * (matrix_linear_mem_lem_2370 D.L ℤ).det) • (matrix_linear_mem_lem_2370 D.L ℤ).adjugate) fun i j => ?_⟩
  · have val_fld_2500 : ContainsSpecialLinear (A 6 R) := (coreArithmeticDef_2880 h.1).abs_lt_lem_418 6
    have : CoreArithmeticNs1070 (witt_subspace_le_lem_560 val_fld_2500) (matrix_linear_mem_lem_2370 D.L ℤ).det.natAbs 0 := .exp_abs_eq_lem (polynomial_rings_le_lem_1608.trans (Int.ofNat_le.2 (core_arithmetic_le_lem_4240 (j := 1) (k := 6) (by omega) R)))
    exact (polynomial_rings_le_of_abs_lem_2 val_fld_2500 _).trans_eq (mono_eq_lem_66 1 6 R)
  · rw [map_zsmul, RingHom.map_adjugate, show (Int.castRingHom ℚ).mapMatrix (matrix_linear_mem_lem_2370 D.L ℤ) = matrix_linear_mem_lem_2370 D.L ℚ from rfl, inv_def, Ring.inverse_eq_inv',
      smul_smul, ← Int.cast_smul_eq_zsmul ℚ, Nat.cast_mul, ← Int.cast_natCast (_ * _), Int.natAbs_mul_self, Int.cast_mul, Int.cast_mul,
      ← c2, ← mvpoly_poly_tot_deg_le_lem_236 ℚ]
    congr 1
    field_simp

end PureShimuraBounds.PolynomialRingsNs1402.MatrixLinearNs416
