import Proofs.WittSubspace.ArtinGaloisNs490FinrankEq

noncomputable section

namespace Arithmetic2.MilnorWood.ArtinGaloisNs490

open NumberField Module Polynomial MeasureTheory Height IntermediateField Filter
open scoped LaurentSeries ENNReal Real
open Arithmetic2.MilnorWood.Field Arithmetic2.MilnorWood.Genus

namespace WittSubspaceNs448

theorem deriv_ne_zero_lem_22 {F : Type} [Field F] (a : F) :
    LaurentSeries.derivative F (algebraMap F F⸨X⸩ a + HahnSeries.single 1 1) = 1 := by
  ext n
  rw [LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_coeff, matrix_linear_le_lem_1900]
  simp only [HahnSeries.coeff_add, HahnSeries.coeff_single, HahnSeries.coeff_one, Nat.cast_one,
    Ring.choose_one_right]
  rcases eq_or_ne n 0 with rfl | h0
  · simp
  · rcases eq_or_ne n (-1) with rfl | h1
    · simp
    · have h2 : n + 1 ≠ 0 := by omega
      have h3 : n + 1 ≠ 1 := by omega
      simp [h0, h2, h3]

def artinGaloisDef_46 {F L M : Type} [Field F] [Field L] [Algebra F L] [AddCommGroup M] [Module L M]
    [Module F M] (CoreArithmeticNs646 : Derivation F L M) : Derivation ℤ L M where
  toFun := CoreArithmeticNs646
  map_add' := CoreArithmeticNs646.map_add
  map_smul' n x := by
    simp only [RingHom.id_apply]
    have h1 := int_smul_eq_zsmul (inferInstance : Module ℤ M) n (CoreArithmeticNs646 x)
    exact (map_zsmul CoreArithmeticNs646 n x).trans h1.symm
  map_one_eq_zero' := CoreArithmeticNs646.map_one_eq_zero
  leibniz' := CoreArithmeticNs646.leibniz

theorem witt_subspace_eq_lem_262 {F L M : Type} [Field F] [Field L] [Algebra F L] [AddCommGroup M] [Module L M]
    [Module F M] (CoreArithmeticNs646 : Derivation F L M) (f : L) :
    artinGaloisDef_46 CoreArithmeticNs646 f = CoreArithmeticNs646 f := rfl

theorem coeff_eq_zero_lem_160 {F : Type} [Field F] {Y W : F⸨X⸩} {b c : F} (hY : Y.order = 0)
    (hb : Y.coeff 0 = b) (polynomial_rings_eq_lem_496 : b ≠ 0) (hW : W.order = 0) (hc : W.coeff 0 = c) (hc0 : c ≠ 0) :
    (Y * W).order = 0 ∧ (Y * W).coeff 0 = b * c := by
  have h_mem_hyp_2608 : Y ≠ 0 := by rintro rfl; rw [HahnSeries.coeff_zero] at hb; exact polynomial_rings_eq_lem_496 hb.symm
  have h_prod_ne_zero_hyp_6 : W ≠ 0 := by rintro rfl; rw [HahnSeries.coeff_zero] at hc; exact hc0 hc.symm
  refine ⟨by rw [HahnSeries.order_mul h_mem_hyp_2608 h_prod_ne_zero_hyp_6, hY, hW, add_zero], ?_⟩
  have := HahnSeries.coeff_mul_order_add_order Y W
  rw [HahnSeries.leadingCoeff_eq, HahnSeries.leadingCoeff_eq, hY, hW, add_zero] at this
  rw [this, hb, hc]

theorem coeff_eq_lem_830 {F : Type} [Field F] (c : F) {Z : F⸨X⸩} {z : F} (IsConvexMeasureExistsPred82 : Z.order = 0)
    (hz : Z.coeff 0 = z) (h_step_hyp_21172 : z ≠ 0) : (algebraMap F F⸨X⸩ c / Z).coeff 0 = c / z := by
  have h_diff_hyp : Z ≠ 0 := by rintro rfl; rw [HahnSeries.coeff_zero] at hz; exact h_step_hyp_21172 hz.symm
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  have hC : algebraMap F F⸨X⸩ c ≠ 0 := (_root_.map_ne_zero _).2 hc
  have h_exp_le_hyp_120 : algebraMap F F⸨X⸩ c / Z * Z = algebraMap F F⸨X⸩ c := div_mul_cancel₀ _ h_diff_hyp
  have polynomial_rings_eq_lem_1442 : algebraMap F F⸨X⸩ c / Z ≠ 0 := div_ne_zero hC h_diff_hyp
  have h_step_hyp_30152 : (algebraMap F F⸨X⸩ c / Z).order = 0 := by
    have h1 := HahnSeries.order_mul polynomial_rings_eq_lem_1442 h_diff_hyp
    rw [h_exp_le_hyp_120, IsConvexMeasureExistsPred82, add_zero, LaurentSeries.algebraMap_apply, HahnSeries.order_C] at h1
    rw [LaurentSeries.algebraMap_apply]
    exact h1.symm
  have h2 := HahnSeries.coeff_mul_order_add_order (algebraMap F F⸨X⸩ c / Z) Z
  rw [HahnSeries.leadingCoeff_eq, HahnSeries.leadingCoeff_eq, h_step_hyp_30152, IsConvexMeasureExistsPred82, hz, add_zero, h_exp_le_hyp_120] at h2
  have h3 : (algebraMap F F⸨X⸩ c).coeff 0 = c := by simp [LaurentSeries.algebraMap_apply]
  rw [h3] at h2
  rw [eq_div_iff h_step_hyp_21172, ← h2]

theorem witt_subspace_prop_lem_386 {F : Type} [Field F] {A : Subalgebra F F⸨X⸩} {θ : F⸨X⸩} (c : F)
    (h : IsPluriform 1 A θ) : IsPluriform 1 A (algebraMap F F⸨X⸩ c * θ) := by
  refine ⟨fun n hn => ?_, ?_⟩
  · rw [LaurentSeries.algebraMap_apply, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul,
      h.1 n hn, smul_zero]
  · have := Submodule.smul_mem _ (algebraMap F A c) h.2
    rwa [Subalgebra.smul_def, smul_eq_mul] at this

theorem core_arithmetic_le_lem_4066 {F : Type} [Field F] [NumberField F] (v : FinitePlace F) (z : ℤ) :
    v (z : F) ≤ 1 := by
  rw [← FinitePlace.norm_embedding_eq v]
  have := FinitePlace.norm_le_one F v.maximalIdeal (z : 𝓞 F)
  simpa using this

theorem core_arithmetic_lt_of_matrix_lem {m1 log_sum_prod_exists_lem : ℝ≥0∞} (h1 : m1 < ⊤) (h2 : log_sum_prod_exists_lem < ⊤) :
    ∃ s : ℕ, 0 < s ∧ 16 * ((s : ℝ≥0∞)⁻¹ ^ 2 * m1) ≤ 1 ∧
      16 * ((s : ℝ≥0∞)⁻¹ ^ 2 * log_sum_prod_exists_lem) ≤ 1 := by
  have t : ∀ m : ℝ≥0∞, m < ⊤ → ∀ᶠ s : ℕ in atTop, 16 * ((s : ℝ≥0∞)⁻¹ ^ 2 * m) ≤ 1 := by
    intro m hm
    have h0 : Tendsto (fun s : ℕ => ((s ^ 2 : ℕ) : ℝ≥0∞)⁻¹) atTop (nhds 0) :=
      ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_pow_atTop two_ne_zero)
    have h3 : Tendsto (fun s : ℕ => 16 * ((s : ℝ≥0∞)⁻¹ ^ 2 * m)) atTop (nhds 0) := by
      have := ENNReal.Tendsto.const_mul (a := 16) (ENNReal.Tendsto.mul_const h0 (Or.inr hm.ne))
        (Or.inr ENNReal.ofNat_ne_top)
      simp only [zero_mul, mul_zero] at this
      refine this.congr fun s => ?_
      simp [Nat.cast_pow, ENNReal.inv_pow]
    exact (h3.eventually (gt_mem_nhds one_pos)).mono fun _ h => h.le
  obtain ⟨s, ⟨hs1, det_eq_lem_132⟩, hs0⟩ := (((t m1 h1).and (t log_sum_prod_exists_lem h2)).and (eventually_gt_atTop 0)).exists
  exact ⟨s, hs0, hs1, det_eq_lem_132⟩

theorem witt_subspace_prop_of_deriv_lem {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]
    (loc : IsWittCardExistsPred) (g : ℕ) (j : K →ₐ[F] F⸨X⸩) (hgen : IsFinrankEventuallyPred F K g)
    (ht : ∃ t, (j t).order = 1) (CoreArithmeticNs646 : Derivation F F⸨X⸩ F⸨X⸩)
    (hD0 : ∀ f, CoreArithmeticNs646 f = LaurentSeries.derivative F f) (s : Set K) (f x : K) (hx : CoreArithmeticNs646 (j x) = 1)
    (h : ∀ (M : Type) [AddCommGroup M] [Module K M] (D : Derivation ℤ K M)
      (O : ValuationSubring K), CoreArithmeticNs2844 O D s (f • D x)) :
    IsPluriform 1 (regularOff j) (j f) := by
  let _ : Algebra K F⸨X⸩ := (j : K →+* F⸨X⸩).toAlgebra
  let D : Derivation ℤ K F⸨X⸩ :=
    { toFun := fun u => CoreArithmeticNs646 (j u)
      map_add' := fun u v => by simp only [map_add]
      map_smul' := fun n u => by
        simp only [RingHom.id_apply]
        rw [map_zsmul j n u, map_zsmul CoreArithmeticNs646 n (j u)]
      map_one_eq_zero' := by
        show CoreArithmeticNs646 (j 1) = 0
        rw [map_one]
        exact CoreArithmeticNs646.map_one_eq_zero
      leibniz' := fun a b => by
        show CoreArithmeticNs646 (j (a * b)) = a • CoreArithmeticNs646 (j b) + b • CoreArithmeticNs646 (j a)
        rw [map_mul, CoreArithmeticNs646.leibniz]
        rfl }
  have hD : ∀ u, D u = CoreArithmeticNs646 (j u) := fun u => rfl
  refine loc F K g j hgen ht (j f) fun O _ => ?_
  have hm := h F⸨X⸩ D O
  have e : f • D x = j f := by
    rw [hD, hx, Algebra.smul_def, mul_one]
    rfl
  rw [CoreArithmeticNs2844, e] at hm
  refine AddSubgroup.closure_mono ?_ hm
  rintro m ⟨a, ha, u, hu, -, rfl⟩
  refine ⟨a, ha, u, hu, ?_⟩
  rw [Algebra.smul_def, hD, hD0]
  rfl

theorem witt_subspace_eq_lem_1522 {A B : Type} [Ring A] [Ring B] (f : A →+* B) (x : A) (p : ℤ[X]) :
    f (aeval x p) = aeval (f x) p := by
  rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.hom_eval₂,
    RingHom.ext_int (f.comp (algebraMap ℤ A)) (algebraMap ℤ B)]

end WittSubspaceNs448

theorem witt_subspace_eq_lem_1790 : IsWittSubspaceEqPred1128 := by
  intro val_fld_3536 loc artin_galois_eventually_lem_82 h_step_hyp_19522 law two artin_galois_mem_lem_392 h_step_hyp_26902 h_step_hyp_44030 n r α β B hn hFH
  obtain ⟨N, hN, artin_galois_eq_lem_6832⟩ := h_step_hyp_44030 n hn
  obtain ⟨R, hR, mvpoly_poly_submodule_exists_lem_6⟩ := h_step_hyp_26902 n hn
  obtain ⟨N', hN', hsep⟩ := artin_galois_mem_lem_392 n hn
  have h_eq_hyp_9690 := (hsep ℂ (by exact_mod_cast hN')).2
  rw [Polynomial.map_mul] at h_eq_hyp_9690
  have h_eq_hyp_7922 := h_eq_hyp_9690.of_mul_left
  have h_nat_deg_hyp_56 : ((X ^ 3 - 2 : ℤ[X]).map (Int.castRingHom ℂ)).natDegree = 3 := by
    have : ((X ^ 3 - 2 : ℤ[X]).map (Int.castRingHom ℂ)) = X ^ 3 - C 2 := by
      simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_ofNat]
      rw [← map_ofNat C 2]
    rw [this, Polynomial.natDegree_X_pow_sub_C]
  have hm1 := law.2 _ h_eq_hyp_7922 h_nat_deg_hyp_56.ge
  have matrix_linear_eq_zero_lem_508 := law.2 _ h_eq_hyp_9690 (by
    rw [Polynomial.natDegree_mul h_eq_hyp_7922.ne_zero h_eq_hyp_9690.of_mul_right.ne_zero]
    omega)
  obtain ⟨s, hs0, hs1, det_eq_lem_132⟩ := WittSubspaceNs448.core_arithmetic_lt_of_matrix_lem hm1 matrix_linear_eq_zero_lem_508
  set M : ℤ := N * (small (n + 1) : ℤ) with h_step_hyp_22732
  have hM : M ≠ 0 := mul_ne_zero hN (by exact_mod_cast (Nat.factorial_pos _).ne')
  refine ⟨|α| * r * Real.log |(M : ℝ)| + B + r * Real.log R + r * Real.log s, ?_⟩
  intro F _ _ a b c hr hb hc hab hac
  obtain ⟨K, _, _, x, y, w, j, hy2, core_arithmetic_exists_lem_718, h_step_hyp_25694, h_step_hyp_29518, h_step_hyp_41086, hgen, h_step_hyp_26672⟩ :=
    artin_galois_eq_lem_6832 F a b c hb hc hab hac
  obtain ⟨S, hS, hS0, hS1⟩ := val_fld_3536.IsPrimeSpectrumAbsExistsPred F M hM
  have ht : ∃ t, (j t).order = 1 := ⟨x - algebraMap F K a, by
    rw [map_sub, h_step_hyp_25694.1, AlgHom.commutes, add_sub_cancel_left, HahnSeries.order_single one_ne_zero]⟩
  obtain ⟨hpc, h_step_hyp_47926⟩ := val_fld_3536.core_arithmetic_le_lem_5394 F K (n + 1) j (Nat.succ_pos n) hgen ht
  have h_step_hyp_39100 : ∀ v ∉ S, GoodReduction (n + 1) (regularOff j) v.1 := by
    intro v core_arithmetic_eq_lem_15176
    have h1 := hS v core_arithmetic_eq_lem_15176
    have hN1 := WittSubspaceNs448.core_arithmetic_le_lem_4066 v N
    have hs1 := WittSubspaceNs448.core_arithmetic_le_lem_4066 v (small (n + 1) : ℤ)
    rw [h_step_hyp_22732, Int.cast_mul, map_mul] at h1
    have val_fld_4070 : 0 ≤ v N := apply_nonneg _ _
    have hs0 : 0 ≤ v ((small (n + 1) : ℤ) : F) := apply_nonneg _ _
    have e1 : v (N : F) = 1 := by nlinarith
    have e2 : v ((small (n + 1) : ℤ) : F) = 1 := by nlinarith
    exact h_step_hyp_47926 v (by exact_mod_cast e2) (h_step_hyp_26672 v e1)
  have hle := hFH F F hr (regularOff j) S hpc h_step_hyp_39100 1 one_pos
  simp only [Module.finrank_self, Nat.cast_one, one_mul] at hle
  obtain ⟨CoreArithmeticNs646, hD0⟩ := val_fld_3536.leibniz F
  have h_coeff_ne_zero_hyp_14 : CoreArithmeticNs646 (j x) = 1 := by rw [hD0, h_step_hyp_25694.1, WittSubspaceNs448.deriv_ne_zero_lem_22]
  have hyw := WittSubspaceNs448.coeff_eq_zero_lem_160 h_step_hyp_25694.2.1 h_step_hyp_25694.2.2.1 h_step_hyp_25694.2.2.2 h_step_hyp_29518.2.1 h_step_hyp_29518.2.2.1 h_step_hyp_29518.2.2.2
  have h_mem_hyp_2608 : j y ≠ 0 := by
    intro h0
    have := h_step_hyp_25694.2.2.1
    rw [h0, HahnSeries.coeff_zero] at this
    exact hb this.symm
  have h_prod_ne_zero_hyp_6 : j w ≠ 0 := by
    intro h0
    have := h_step_hyp_29518.2.2.1
    rw [h0, HahnSeries.coeff_zero] at this
    exact hc this.symm
  have h_step_hyp_36740 : j y ^ 2 = j x ^ 3 - 2 := by rw [← map_pow, hy2, map_sub, map_pow, map_ofNat]
  have h_ne_zero_hyp_688 : y * w ≠ 0 := by
    intro h0
    apply mul_ne_zero h_mem_hyp_2608 h_prod_ne_zero_hyp_6
    rw [← map_mul, h0, map_zero]
  have core_arithmetic_prop_lem_2620 : ∀ f : K, j f ∈ Subfield.closure (regularOff j : Set F⸨X⸩) := by
    intro f
    obtain ⟨e, he0, he, hef⟩ := (val_fld_3536.card_le_of_prime_lem_16 F K (n + 1) j hgen ht).2.2 f
    have h1 : j e ∈ regularOff j := Algebra.subset_adjoin ⟨e, he, rfl⟩
    have h2 : j (e * f) ∈ regularOff j := Algebra.subset_adjoin ⟨e * f, hef, rfl⟩
    have h_le_hyp_13486 : j e ≠ 0 := (_root_.map_ne_zero j).mpr he0
    have : j f = j (e * f) / j e := by rw [map_mul]; field_simp
    rw [this]
    exact Subfield.div_mem _ (Subfield.subset_closure h2) (Subfield.subset_closure h1)
  have polynomial_rings_eq_lem_148 : Subfield.closure {j x, j y, j w} ≤ Subfield.closure (regularOff j : Set F⸨X⸩) := by
    rw [Subfield.closure_le]
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl
    exacts [core_arithmetic_prop_lem_2620 x, core_arithmetic_prop_lem_2620 y, core_arithmetic_prop_lem_2620 w]
  set θ := j ((R : K) / (y * w)) with hθ
  set θ' := j ((R : K) / y) with h_step_hyp_27092
  have h_norm_hyp_162 : θ = (R : F⸨X⸩) / (j y * j w) := by rw [hθ, map_div₀, map_natCast, map_mul]
  have h_step_hyp_5044 : θ' = (R : F⸨X⸩) / j y := by rw [h_step_hyp_27092, map_div₀, map_natCast]
  have h_ne_zero_hyp_2022 : θ.coeff 0 = R / (b * c) := by
    rw [h_norm_hyp_162, ← map_natCast (algebraMap F F⸨X⸩) R]
    exact WittSubspaceNs448.coeff_eq_lem_830 _ hyw.1 hyw.2 (mul_ne_zero hb hc)
  have h_coeff_hyp_14 : θ'.coeff 0 = R * c / (b * c) := by
    rw [h_step_hyp_5044, ← map_natCast (algebraMap F F⸨X⸩) R,
      WittSubspaceNs448.coeff_eq_lem_830 _ h_step_hyp_25694.2.1 h_step_hyp_25694.2.2.1 h_step_hyp_25694.2.2.2]
    field_simp
  have h_step_hyp_56536 : IsPluriform 1 (regularOff j) θ :=
    WittSubspaceNs448.witt_subspace_prop_of_deriv_lem loc (n + 1) j hgen ht CoreArithmeticNs646 hD0 {x, y, w} _ x h_coeff_ne_zero_hyp_14
      fun M _ _ D O => (mvpoly_poly_submodule_exists_lem_6 K M D O x y w h_ne_zero_hyp_688 hy2 core_arithmetic_exists_lem_718).2
  have h_step_hyp_20088 : IsPluriform 1 (regularOff j) θ' :=
    WittSubspaceNs448.witt_subspace_prop_of_deriv_lem loc (n + 1) j hgen ht CoreArithmeticNs646 hD0 {x, y, w} _ x h_coeff_ne_zero_hyp_14
      fun M _ _ D O => (mvpoly_poly_submodule_exists_lem_6 K M D O x y w h_ne_zero_hyp_688 hy2 core_arithmetic_exists_lem_718).1
  have hint : ∀ v : FinitePlace F, IsIntegralForm 1 (regularOff j) θ v.1 ∧
      IsIntegralForm 1 (regularOff j) θ' v.1 := by
    intro v
    have hs' := fun O => mvpoly_poly_submodule_exists_lem_6 F⸨X⸩ F⸨X⸩ (WittSubspaceNs448.artinGaloisDef_46 CoreArithmeticNs646) O (j x) (j y) (j w)
      (mul_ne_zero h_mem_hyp_2608 h_prod_ne_zero_hyp_6) h_step_hyp_36740 (by
        rw [← map_pow, core_arithmetic_exists_lem_718]
        exact WittSubspaceNs448.witt_subspace_eq_lem_1522 (j : K →+* F⸨X⸩) x (artin_galois_eq_lem_34 n))
    refine ⟨fun O _ => ?_, fun O _ => ?_⟩
    · obtain ⟨u, hu, zmodDef_48⟩ := artin_galois_eventually_lem_82 F⸨X⸩ (WittSubspaceNs448.artinGaloisDef_46 CoreArithmeticNs646) O _ _ (hs' O).2
      refine ⟨u, polynomial_rings_eq_lem_148 hu, ?_⟩
      rw [WittSubspaceNs448.witt_subspace_eq_lem_262, WittSubspaceNs448.witt_subspace_eq_lem_262, h_coeff_ne_zero_hyp_14, smul_eq_mul, mul_one,
        hD0] at zmodDef_48
      rw [pow_one, h_norm_hyp_162]
      exact zmodDef_48
    · obtain ⟨u, hu, zmodDef_48⟩ := artin_galois_eventually_lem_82 F⸨X⸩ (WittSubspaceNs448.artinGaloisDef_46 CoreArithmeticNs646) O _ _ (hs' O).1
      refine ⟨u, polynomial_rings_eq_lem_148 hu, ?_⟩
      rw [WittSubspaceNs448.witt_subspace_eq_lem_262, WittSubspaceNs448.witt_subspace_eq_lem_262, h_coeff_ne_zero_hyp_14, smul_eq_mul, mul_one,
        hD0] at zmodDef_48
      rw [pow_one, h_step_hyp_5044]
      exact zmodDef_48
  set k : F := (s : F)⁻¹ with hk
  have hsF : (s : F) ≠ 0 := by exact_mod_cast hs0.ne'
  have h_step_hyp_53930 : (R : F) ≠ 0 := by exact_mod_cast hR
  have h_le_hyp_5738 : (R : F⸨X⸩) ≠ 0 := by
    rw [← map_natCast (algebraMap F F⸨X⸩)]
    exact (_root_.map_ne_zero _).2 h_step_hyp_53930
  have val_fld_2938 : y ^ 2 = aeval x ((X ^ 3 - 2 : ℤ[X]).map (Int.castRingHom F)) := by
    rw [hy2, ← algebraMap_int_eq, Polynomial.aeval_map_algebraMap, map_sub, map_pow,
      Polynomial.aeval_X, map_ofNat]
  have val_fld_4718 : (y * w) ^ 2 = aeval x (((X ^ 3 - 2) * artin_galois_eq_lem_34 n : ℤ[X]).map (Int.castRingHom F)) := by
    rw [mul_pow, hy2, core_arithmetic_exists_lem_718, ← algebraMap_int_eq, Polynomial.aeval_map_algebraMap, map_mul, map_sub,
      map_pow, Polynomial.aeval_X, map_ofNat]
  have h_step_hyp_2822 : IsCoeffNeZeroPred4 j x (y * w) a (b * c) :=
    ⟨h_step_hyp_25694.1, by rw [map_mul]; exact hyw.1, by rw [map_mul]; exact hyw.2, mul_ne_zero hb hc⟩
  have hj1 : j (aeval x (C k) / y) = algebraMap F F⸨X⸩ (k / R) * θ' := by
    rw [h_step_hyp_5044, map_div₀, Polynomial.aeval_C, AlgHom.commutes, map_div₀ (algebraMap F F⸨X⸩),
      map_natCast]
    field_simp
  have hj2 : j (aeval x (C k) / (y * w)) = algebraMap F F⸨X⸩ (k / R) * θ := by
    rw [h_norm_hyp_162, map_div₀, Polynomial.aeval_C, AlgHom.commutes, map_div₀ (algebraMap F F⸨X⸩),
      map_natCast, map_mul]
    field_simp
  have h_le_hyp_6070 : (j (aeval x (C k) / y)).coeff 0 = k / b := by
    rw [map_div₀, Polynomial.aeval_C, AlgHom.commutes]
    exact WittSubspaceNs448.coeff_eq_lem_830 k h_step_hyp_25694.2.1 h_step_hyp_25694.2.2.1 hb
  have h_step_hyp_33804 : (j (aeval x (C k) / (y * w))).coeff 0 = k / (b * c) := by
    rw [map_div₀, Polynomial.aeval_C, AlgHom.commutes, map_mul]
    exact WittSubspaceNs448.coeff_eq_lem_830 k hyw.1 hyw.2 (mul_ne_zero hb hc)
  let η : InfinitePlace F → F⸨X⸩ := fun v =>
    if 1 ≤ v c then j (aeval x (C k) / y) else j (aeval x (C k) / (y * w))
  have hη : ∀ v, IsPluriform 1 (regularOff j) (η v) ∧ (η v).coeff 0 ≠ 0 ∧
      ∀ σ, InfinitePlace.mk σ = v → HasUnitMass 1 (regularOff j) (η v) σ := by
    intro v
    by_cases core_arithmetic_eq_lem_15176 : 1 ≤ v c
    · simp only [η, core_arithmetic_eq_lem_15176, ↓reduceIte]
      refine ⟨by rw [hj1]; exact WittSubspaceNs448.witt_subspace_prop_lem_386 _ h_step_hyp_20088,
        by rw [h_le_hyp_6070]; exact div_ne_zero (inv_ne_zero hsF) hb, fun σ _ => ?_⟩
      refine h_step_hyp_19522 F K (n + 1) _ (C k) x y a b j σ hgen h_step_hyp_25694 val_fld_2938 ?_
      have hs' : (s : ℂ) ≠ 0 := by exact_mod_cast hs0.ne'
      have abs_exists_lem_488 : ‖(s : ℂ)‖ₑ = (s : ℝ≥0∞) := by
        rw [enorm_eq_nnnorm, Complex.nnnorm_natCast, ENNReal.coe_natCast]
      rw [h_step_hyp_41086, Polynomial.map_C, hk, map_inv₀, map_natCast, Polynomial.map_map,
        RingHom.ext_int (σ.comp (Int.castRingHom F)) (Int.castRingHom ℂ), ← mul_one (C _),
        law.1 _ _ _ (inv_ne_zero hs'), enorm_inv hs', abs_exists_lem_488]
      convert hs1 using 2
      norm_num
    · simp only [η, core_arithmetic_eq_lem_15176, ↓reduceIte]
      refine ⟨by rw [hj2]; exact WittSubspaceNs448.witt_subspace_prop_lem_386 _ h_step_hyp_56536,
        by rw [h_step_hyp_33804]; exact div_ne_zero (inv_ne_zero hsF) (mul_ne_zero hb hc), fun σ _ => ?_⟩
      refine h_step_hyp_19522 F K (n + 1) _ (C k) x (y * w) a (b * c) j σ hgen h_step_hyp_2822 val_fld_4718 ?_
      have hs' : (s : ℂ) ≠ 0 := by exact_mod_cast hs0.ne'
      have abs_exists_lem_488 : ‖(s : ℂ)‖ₑ = (s : ℝ≥0∞) := by
        rw [enorm_eq_nnnorm, Complex.nnnorm_natCast, ENNReal.coe_natCast]
      rw [h_step_hyp_41086, Polynomial.map_C, hk, map_inv₀, map_natCast, Polynomial.map_map,
        RingHom.ext_int (σ.comp (Int.castRingHom F)) (Int.castRingHom ℂ), ← mul_one (C _),
        law.1 _ _ _ (inv_ne_zero hs'), enorm_inv hs', abs_exists_lem_488, Polynomial.map_mul]
      convert det_eq_lem_132 using 2
      norm_num
  have key := two F (regularOff j) η θ θ' (b * c) c R _ (mul_ne_zero hb hc) hR hη h_step_hyp_56536 h_step_hyp_20088
    h_ne_zero_hyp_2022 h_coeff_hyp_14 (fun v => ⟨fun _ => (hint v).1, (hint v).2⟩) hle
  have h_lt_hyp_96 : (0 : ℝ) < s := by exact_mod_cast hs0
  have h_abs_hyp_36 : ∀ v : InfinitePlace F,
      Real.log (v ((η v).coeff 0 * (b * c))) - log⁺ (v c) = -Real.log s := by
    intro v
    have hvs : v (s : F) = s := InfinitePlace.map_natCast v s
    have hvc : 0 < v c := InfinitePlace.pos_iff.2 hc
    by_cases core_arithmetic_eq_lem_15176 : 1 ≤ v c
    · simp only [η, core_arithmetic_eq_lem_15176, ↓reduceIte]
      rw [h_le_hyp_6070, Real.posLog_eq_log (by rw [abs_of_pos hvc]; exact core_arithmetic_eq_lem_15176)]
      have : k / b * (b * c) = k * c := by field_simp
      rw [this, map_mul, hk, map_inv₀, hvs, Real.log_mul (inv_ne_zero h_lt_hyp_96.ne') hvc.ne',
        Real.log_inv]
      ring
    · simp only [η, core_arithmetic_eq_lem_15176, ↓reduceIte]
      rw [h_step_hyp_33804, (Real.posLog_eq_zero_iff _).2 (by rw [abs_of_pos hvc]; exact (not_le.1 core_arithmetic_eq_lem_15176).le)]
      have : k / (b * c) * (b * c) = k := by field_simp
      rw [this, hk, map_inv₀, hvs, Real.log_inv]
      ring
  have hsum : ∑ v : InfinitePlace F, (v.mult : ℝ) *
      (Real.log (v ((η v).coeff 0 * (b * c))) - log⁺ (v c)) = -(finrank ℚ F * Real.log s) := by
    simp_rw [h_abs_hyp_36]
    rw [← Finset.sum_mul, ← Nat.cast_sum, InfinitePlace.sum_mult_eq]
    ring
  rw [hsum] at key
  have hd : (finrank ℚ F : ℝ) ≤ r := by exact_mod_cast hr
  have h_eq_hyp_6198 : 0 ≤ Real.log R := Real.log_natCast_nonneg R
  have hls : 0 ≤ Real.log s := Real.log_natCast_nonneg s
  have h_log_le_hyp_124 : 0 ≤ Real.log |(M : ℝ)| := by
    apply Real.log_nonneg
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs hM
  have h1 : α * primeSum (S : Set (FinitePlace F)) ≤ |α| * r * Real.log |(M : ℝ)| := by
    calc α * primeSum (S : Set (FinitePlace F))
        ≤ |α| * primeSum (S : Set (FinitePlace F)) :=
          mul_le_mul_of_nonneg_right (le_abs_self α) hS0
      _ ≤ |α| * (finrank ℚ F * Real.log |(M : ℝ)|) :=
          mul_le_mul_of_nonneg_left hS1 (abs_nonneg α)
      _ ≤ |α| * (r * Real.log |(M : ℝ)|) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hd h_log_le_hyp_124) (abs_nonneg α)
      _ = |α| * r * Real.log |(M : ℝ)| := by ring
  have h2 : (finrank ℚ F : ℝ) * Real.log R ≤ r * Real.log R := mul_le_mul_of_nonneg_right hd h_eq_hyp_6198
  have h3 : (finrank ℚ F : ℝ) * Real.log s ≤ r * Real.log s := mul_le_mul_of_nonneg_right hd hls
  linarith

end Arithmetic2.MilnorWood.ArtinGaloisNs490
