import Proofs.Measure.MeasurableMeasureIntegral46

noncomputable section

namespace aux_sym_5167.aux_sym_7962.AuxNs1254

open NumberField Module Polynomial MeasureTheory Height IntermediateField Filter
open scoped LaurentSeries ENNReal Real
open aux_sym_5167.aux_sym_7962.Field aux_sym_5167.aux_sym_7962.AuxNs3968

namespace AuxNs2716

theorem laurent_eq_lem_9 {F : Type} [Field F] (a : F) :
    LaurentSeries.derivative F (algebraMap F F⸨X⸩ a + HahnSeries.single 1 1) = 1 := by
  ext n
  rw [LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_coeff, laurent_alg_hom_eq_lem_28]
  simp only [HahnSeries.coeff_add, HahnSeries.coeff_single, HahnSeries.coeff_one, Nat.cast_one,
    Ring.choose_one_right]
  rcases eq_or_ne n 0 with rfl | h0
  · simp
  · rcases eq_or_ne n (-1) with rfl | h1
    · simp
    · have h2 : n + 1 ≠ 0 := by omega
      have h3 : n + 1 ≠ 1 := by omega
      simp [h0, h2, h3]

def ringHomDef {F L M : Type} [Field F] [Field L] [Algebra F L] [AddCommGroup M] [Module L M]
    [Module F M] (aux_sym_1531 : Derivation F L M) : Derivation ℤ L M where
  toFun := aux_sym_1531
  map_add' := aux_sym_1531.map_add
  map_smul' n x := by
    simp only [RingHom.id_apply]
    have h1 := int_smul_eq_zsmul (inferInstance : Module ℤ M) n (aux_sym_1531 x)
    exact (map_zsmul aux_sym_1531 n x).trans h1.symm
  map_one_eq_zero' := aux_sym_1531.map_one_eq_zero
  leibniz' := aux_sym_1531.leibniz

theorem eq_of_derivation_lem_64 {F L M : Type} [Field F] [Field L] [Algebra F L] [AddCommGroup M] [Module L M]
    [Module F M] (aux_sym_1531 : Derivation F L M) (f : L) :
    ringHomDef aux_sym_1531 f = aux_sym_1531 f := rfl

theorem coeff_eq_zero_of_laurent_lem_10 {F : Type} [Field F] {Y W : F⸨X⸩} {b c : F} (hY : Y.order = 0)
    (hb : Y.coeff 0 = b) (aux_sym_989 : b ≠ 0) (hW : W.order = 0) (hc : W.coeff 0 = c) (hc0 : c ≠ 0) :
    (Y * W).order = 0 ∧ (Y * W).coeff 0 = b * c := by
  have h_step_33655 : Y ≠ 0 := by rintro rfl; rw [HahnSeries.coeff_zero] at hb; exact aux_sym_989 hb.symm
  have h_step_30850 : W ≠ 0 := by rintro rfl; rw [HahnSeries.coeff_zero] at hc; exact hc0 hc.symm
  refine ⟨by rw [HahnSeries.order_mul h_step_33655 h_step_30850, hY, hW, add_zero], ?_⟩
  have := HahnSeries.coeff_mul_order_add_order Y W
  rw [HahnSeries.leadingCoeff_eq, HahnSeries.leadingCoeff_eq, hY, hW, add_zero] at this
  rw [this, hb, hc]

theorem laurent_alg_hom_eq_lem_30 {F : Type} [Field F] (c : F) {Z : F⸨X⸩} {z : F} (aux_sym_5944 : Z.order = 0)
    (hz : Z.coeff 0 = z) (h_step_18726 : z ≠ 0) : (algebraMap F F⸨X⸩ c / Z).coeff 0 = c / z := by
  have h_step_1054 : Z ≠ 0 := by rintro rfl; rw [HahnSeries.coeff_zero] at hz; exact h_step_18726 hz.symm
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  have hC : algebraMap F F⸨X⸩ c ≠ 0 := (_root_.map_ne_zero _).2 hc
  have h_step_43684 : algebraMap F F⸨X⸩ c / Z * Z = algebraMap F F⸨X⸩ c := div_mul_cancel₀ _ h_step_1054
  have aux_sym_2439 : algebraMap F F⸨X⸩ c / Z ≠ 0 := div_ne_zero hC h_step_1054
  have h_step_26621 : (algebraMap F F⸨X⸩ c / Z).order = 0 := by
    have h1 := HahnSeries.order_mul aux_sym_2439 h_step_1054
    rw [h_step_43684, aux_sym_5944, add_zero, LaurentSeries.algebraMap_apply, HahnSeries.order_C] at h1
    rw [LaurentSeries.algebraMap_apply]
    exact h1.symm
  have h2 := HahnSeries.coeff_mul_order_add_order (algebraMap F F⸨X⸩ c / Z) Z
  rw [HahnSeries.leadingCoeff_eq, HahnSeries.leadingCoeff_eq, h_step_26621, aux_sym_5944, hz, add_zero, h_step_43684] at h2
  have h3 : (algebraMap F F⸨X⸩ c).coeff 0 = c := by simp [LaurentSeries.algebraMap_apply]
  rw [h3] at h2
  rw [eq_div_iff h_step_18726, ← h2]

theorem laurent_alg_hom_of_subalgebra_lem_3 {F : Type} [Field F] {A : Subalgebra F F⸨X⸩} {θ : F⸨X⸩} (c : F)
    (h : IsPluriform2 1 A θ) : IsPluriform2 1 A (algebraMap F F⸨X⸩ c * θ) := by
  refine ⟨fun n hn => ?_, ?_⟩
  · rw [LaurentSeries.algebraMap_apply, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul,
      h.1 n hn, smul_zero]
  · have := Submodule.smul_mem _ (algebraMap F A c) h.2
    rwa [Subalgebra.smul_def, smul_eq_mul] at this

theorem aux_le_lem_6229 {F : Type} [Field F] [NumberField F] (v : FinitePlace F) (z : ℤ) :
    v (z : F) ≤ 1 := by
  rw [← FinitePlace.norm_embedding_eq v]
  have := FinitePlace.norm_le_one F v.maximalIdeal (z : 𝓞 F)
  simpa using this

theorem aux_lem_4866 {m1 aux_sym_1112 : ℝ≥0∞} (h1 : m1 < ⊤) (h2 : aux_sym_1112 < ⊤) :
    ∃ s : ℕ, 0 < s ∧ 16 * ((s : ℝ≥0∞)⁻¹ ^ 2 * m1) ≤ 1 ∧
      16 * ((s : ℝ≥0∞)⁻¹ ^ 2 * aux_sym_1112) ≤ 1 := by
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
  obtain ⟨s, ⟨hs1, aux_sym_4074⟩, hs0⟩ := (((t m1 h1).and (t aux_sym_1112 h2)).and (eventually_gt_atTop 0)).exists
  exact ⟨s, hs0, hs1, aux_sym_4074⟩

theorem of_number_field_derivation_lem_2 {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]
    (loc : auxDef_12423) (g : ℕ) (j : K →ₐ[F] F⸨X⸩) (hgen : auxDef_11259 F K g)
    (ht : ∃ t, (j t).order = 1) (aux_sym_1531 : Derivation F F⸨X⸩ F⸨X⸩)
    (hD0 : ∀ f, aux_sym_1531 f = LaurentSeries.derivative F f) (s : Set K) (f x : K) (hx : aux_sym_1531 (j x) = 1)
    (h : ∀ (M : Type) [AddCommGroup M] [Module K M] (D : Derivation ℤ K M)
      (O : ValuationSubring K), AuxNs4866 O D s (f • D x)) :
    IsPluriform2 1 (regularOff_2 j) (j f) := by
  let _ : Algebra K F⸨X⸩ := (j : K →+* F⸨X⸩).toAlgebra
  let D : Derivation ℤ K F⸨X⸩ :=
    { toFun := fun u => aux_sym_1531 (j u)
      map_add' := fun u v => by simp only [map_add]
      map_smul' := fun n u => by
        simp only [RingHom.id_apply]
        rw [map_zsmul j n u, map_zsmul aux_sym_1531 n (j u)]
      map_one_eq_zero' := by
        show aux_sym_1531 (j 1) = 0
        rw [map_one]
        exact aux_sym_1531.map_one_eq_zero
      leibniz' := fun a b => by
        show aux_sym_1531 (j (a * b)) = a • aux_sym_1531 (j b) + b • aux_sym_1531 (j a)
        rw [map_mul, aux_sym_1531.leibniz]
        rfl }
  have hD : ∀ u, D u = aux_sym_1531 (j u) := fun u => rfl
  refine loc F K g j hgen ht (j f) fun O _ => ?_
  have hm := h F⸨X⸩ D O
  have e : f • D x = j f := by
    rw [hD, hx, Algebra.smul_def, mul_one]
    rfl
  rw [AuxNs4866, e] at hm
  refine AddSubgroup.closure_mono ?_ hm
  rintro m ⟨a, ha, u, hu, -, rfl⟩
  refine ⟨a, ha, u, hu, ?_⟩
  rw [Algebra.smul_def, hD, hD0]
  rfl

theorem aeval_eq_of_poly_lem_21 {A B : Type} [Ring A] [Ring B] (f : A →+* B) (x : A) (p : ℤ[X]) :
    f (aeval x p) = aeval (f x) p := by
  rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.hom_eval₂,
    RingHom.ext_int (f.comp (algebraMap ℤ A)) (algebraMap ℤ B)]

end AuxNs2716

theorem aux_lem_16654 : auxDef_9968 := by
  intro aux_sym_5945 loc aux_sym_4951 h_step_17280 law two aux_sym_3283 h_step_23788 h_step_38901 n r α β B hn hFH
  obtain ⟨N, hN, aux_sym_7270⟩ := h_step_38901 n hn
  obtain ⟨R, hR, aux_sym_2720⟩ := h_step_23788 n hn
  obtain ⟨N', hN', hsep⟩ := aux_sym_3283 n hn
  have h_step_55338 := (hsep ℂ (by exact_mod_cast hN')).2
  rw [Polynomial.map_mul] at h_step_55338
  have h_step_45555 := h_step_55338.of_mul_left
  have h_step_40436 : ((X ^ 3 - 2 : ℤ[X]).map (Int.castRingHom ℂ)).natDegree = 3 := by
    have : ((X ^ 3 - 2 : ℤ[X]).map (Int.castRingHom ℂ)) = X ^ 3 - C 2 := by
      simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_ofNat]
      rw [← map_ofNat C 2]
    rw [this, Polynomial.natDegree_X_pow_sub_C]
  have hm1 := law.2 _ h_step_45555 h_step_40436.ge
  have aux_sym_3668 := law.2 _ h_step_55338 (by
    rw [Polynomial.natDegree_mul h_step_45555.ne_zero h_step_55338.of_mul_right.ne_zero]
    omega)
  obtain ⟨s, hs0, hs1, aux_sym_4074⟩ := AuxNs2716.aux_lem_4866 hm1 aux_sym_3668
  set M : ℤ := N * (small (n + 1) : ℤ) with h_step_20107
  have hM : M ≠ 0 := mul_ne_zero hN (by exact_mod_cast (Nat.factorial_pos _).ne')
  refine ⟨|α| * r * Real.log |(M : ℝ)| + B + r * Real.log R + r * Real.log s, ?_⟩
  intro F _ _ a b c hr hb hc hab hac
  obtain ⟨K, _, _, x, y, w, j, hy2, aux_sym_5848, h_step_22707, h_step_26083, h_step_36272, hgen, h_step_23599⟩ :=
    aux_sym_7270 F a b c hb hc hab hac
  obtain ⟨S, hS, hS0, hS1⟩ := aux_sym_5945.aux_sym_4270 F M hM
  have ht : ∃ t, (j t).order = 1 := ⟨x - algebraMap F K a, by
    rw [map_sub, h_step_22707.1, AlgHom.commutes, add_sub_cancel_left, HahnSeries.order_single one_ne_zero]⟩
  obtain ⟨hpc, h_step_42392⟩ := aux_sym_5945.aux_sym_8699 F K (n + 1) j (Nat.succ_pos n) hgen ht
  have h_step_34552 : ∀ v ∉ S, AuxNs919 (n + 1) (regularOff_2 j) v.1 := by
    intro v aux_sym_6589
    have h1 := hS v aux_sym_6589
    have hN1 := AuxNs2716.aux_le_lem_6229 v N
    have hs1 := AuxNs2716.aux_le_lem_6229 v (small (n + 1) : ℤ)
    rw [h_step_20107, Int.cast_mul, map_mul] at h1
    have aux_sym_6804 : 0 ≤ v N := apply_nonneg _ _
    have hs0 : 0 ≤ v ((small (n + 1) : ℤ) : F) := apply_nonneg _ _
    have e1 : v (N : F) = 1 := by nlinarith
    have e2 : v ((small (n + 1) : ℤ) : F) = 1 := by nlinarith
    exact h_step_42392 v (by exact_mod_cast e2) (h_step_23599 v e1)
  have hle := hFH F F hr (regularOff_2 j) S hpc h_step_34552 1 one_pos
  simp only [Module.finrank_self, Nat.cast_one, one_mul] at hle
  obtain ⟨aux_sym_1531, hD0⟩ := aux_sym_5945.leibniz F
  have h_step_14152 : aux_sym_1531 (j x) = 1 := by rw [hD0, h_step_22707.1, AuxNs2716.laurent_eq_lem_9]
  have hyw := AuxNs2716.coeff_eq_zero_of_laurent_lem_10 h_step_22707.2.1 h_step_22707.2.2.1 h_step_22707.2.2.2 h_step_26083.2.1 h_step_26083.2.2.1 h_step_26083.2.2.2
  have h_step_33655 : j y ≠ 0 := by
    intro h0
    have := h_step_22707.2.2.1
    rw [h0, HahnSeries.coeff_zero] at this
    exact hb this.symm
  have h_step_30850 : j w ≠ 0 := by
    intro h0
    have := h_step_26083.2.2.1
    rw [h0, HahnSeries.coeff_zero] at this
    exact hc this.symm
  have h_step_32435 : j y ^ 2 = j x ^ 3 - 2 := by rw [← map_pow, hy2, map_sub, map_pow, map_ofNat]
  have h_step_20220 : y * w ≠ 0 := by
    intro h0
    apply mul_ne_zero h_step_33655 h_step_30850
    rw [← map_mul, h0, map_zero]
  have aux_sym_7472 : ∀ f : K, j f ∈ Subfield.closure (regularOff_2 j : Set F⸨X⸩) := by
    intro f
    obtain ⟨e, he0, he, hef⟩ := (aux_sym_5945.aux_sym_7455 F K (n + 1) j hgen ht).2.2 f
    have h1 : j e ∈ regularOff_2 j := Algebra.subset_adjoin ⟨e, he, rfl⟩
    have h2 : j (e * f) ∈ regularOff_2 j := Algebra.subset_adjoin ⟨e * f, hef, rfl⟩
    have h_step_48618 : j e ≠ 0 := (_root_.map_ne_zero j).mpr he0
    have : j f = j (e * f) / j e := by rw [map_mul]; field_simp
    rw [this]
    exact Subfield.div_mem _ (Subfield.subset_closure h2) (Subfield.subset_closure h1)
  have aux_sym_446 : Subfield.closure {j x, j y, j w} ≤ Subfield.closure (regularOff_2 j : Set F⸨X⸩) := by
    rw [Subfield.closure_le]
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl
    exacts [aux_sym_7472 x, aux_sym_7472 y, aux_sym_7472 w]
  set θ := j ((R : K) / (y * w)) with hθ
  set θ' := j ((R : K) / y) with h_step_23956
  have h_step_51760 : θ = (R : F⸨X⸩) / (j y * j w) := by rw [hθ, map_div₀, map_natCast, map_mul]
  have h_step_4452 : θ' = (R : F⸨X⸩) / j y := by rw [h_step_23956, map_div₀, map_natCast]
  have h_step_54337 : θ.coeff 0 = R / (b * c) := by
    rw [h_step_51760, ← map_natCast (algebraMap F F⸨X⸩) R]
    exact AuxNs2716.laurent_alg_hom_eq_lem_30 _ hyw.1 hyw.2 (mul_ne_zero hb hc)
  have h_step_7354 : θ'.coeff 0 = R * c / (b * c) := by
    rw [h_step_4452, ← map_natCast (algebraMap F F⸨X⸩) R,
      AuxNs2716.laurent_alg_hom_eq_lem_30 _ h_step_22707.2.1 h_step_22707.2.2.1 h_step_22707.2.2.2]
    field_simp
  have h_step_50037 : IsPluriform2 1 (regularOff_2 j) θ :=
    AuxNs2716.of_number_field_derivation_lem_2 loc (n + 1) j hgen ht aux_sym_1531 hD0 {x, y, w} _ x h_step_14152
      fun M _ _ D O => (aux_sym_2720 K M D O x y w h_step_20220 hy2 aux_sym_5848).2
  have h_step_17774 : IsPluriform2 1 (regularOff_2 j) θ' :=
    AuxNs2716.of_number_field_derivation_lem_2 loc (n + 1) j hgen ht aux_sym_1531 hD0 {x, y, w} _ x h_step_14152
      fun M _ _ D O => (aux_sym_2720 K M D O x y w h_step_20220 hy2 aux_sym_5848).1
  have hint : ∀ v : FinitePlace F, auxDef_13581 1 (regularOff_2 j) θ v.1 ∧
      auxDef_13581 1 (regularOff_2 j) θ' v.1 := by
    intro v
    have hs' := fun O => aux_sym_2720 F⸨X⸩ F⸨X⸩ (AuxNs2716.ringHomDef aux_sym_1531) O (j x) (j y) (j w)
      (mul_ne_zero h_step_33655 h_step_30850) h_step_32435 (by
        rw [← map_pow, aux_sym_5848]
        exact AuxNs2716.aeval_eq_of_poly_lem_21 (j : K →+* F⸨X⸩) x (aux_decl_107 n))
    refine ⟨fun O _ => ?_, fun O _ => ?_⟩
    · obtain ⟨u, hu, aux_sym_1515⟩ := aux_sym_4951 F⸨X⸩ (AuxNs2716.ringHomDef aux_sym_1531) O _ _ (hs' O).2
      refine ⟨u, aux_sym_446 hu, ?_⟩
      rw [AuxNs2716.eq_of_derivation_lem_64, AuxNs2716.eq_of_derivation_lem_64, h_step_14152, smul_eq_mul, mul_one,
        hD0] at aux_sym_1515
      rw [pow_one, h_step_51760]
      exact aux_sym_1515
    · obtain ⟨u, hu, aux_sym_1515⟩ := aux_sym_4951 F⸨X⸩ (AuxNs2716.ringHomDef aux_sym_1531) O _ _ (hs' O).1
      refine ⟨u, aux_sym_446 hu, ?_⟩
      rw [AuxNs2716.eq_of_derivation_lem_64, AuxNs2716.eq_of_derivation_lem_64, h_step_14152, smul_eq_mul, mul_one,
        hD0] at aux_sym_1515
      rw [pow_one, h_step_4452]
      exact aux_sym_1515
  set k : F := (s : F)⁻¹ with hk
  have hsF : (s : F) ≠ 0 := by exact_mod_cast hs0.ne'
  have h_step_47733 : (R : F) ≠ 0 := by exact_mod_cast hR
  have h_step_20630 : (R : F⸨X⸩) ≠ 0 := by
    rw [← map_natCast (algebraMap F F⸨X⸩)]
    exact (_root_.map_ne_zero _).2 h_step_47733
  have aux_sym_4939 : y ^ 2 = aeval x ((X ^ 3 - 2 : ℤ[X]).map (Int.castRingHom F)) := by
    rw [hy2, ← algebraMap_int_eq, Polynomial.aeval_map_algebraMap, map_sub, map_pow,
      Polynomial.aeval_X, map_ofNat]
  have aux_sym_7803 : (y * w) ^ 2 = aeval x (((X ^ 3 - 2) * aux_decl_107 n : ℤ[X]).map (Int.castRingHom F)) := by
    rw [mul_pow, hy2, aux_sym_5848, ← algebraMap_int_eq, Polynomial.aeval_map_algebraMap, map_mul, map_sub,
      map_pow, Polynomial.aeval_X, map_ofNat]
  have h_step_2428 : auxDef_1945 j x (y * w) a (b * c) :=
    ⟨h_step_22707.1, by rw [map_mul]; exact hyw.1, by rw [map_mul]; exact hyw.2, mul_ne_zero hb hc⟩
  have hj1 : j (aeval x (C k) / y) = algebraMap F F⸨X⸩ (k / R) * θ' := by
    rw [h_step_4452, map_div₀, Polynomial.aeval_C, AlgHom.commutes, map_div₀ (algebraMap F F⸨X⸩),
      map_natCast]
    field_simp
  have hj2 : j (aeval x (C k) / (y * w)) = algebraMap F F⸨X⸩ (k / R) * θ := by
    rw [h_step_51760, map_div₀, Polynomial.aeval_C, AlgHom.commutes, map_div₀ (algebraMap F F⸨X⸩),
      map_natCast, map_mul]
    field_simp
  have h_step_21851 : (j (aeval x (C k) / y)).coeff 0 = k / b := by
    rw [map_div₀, Polynomial.aeval_C, AlgHom.commutes]
    exact AuxNs2716.laurent_alg_hom_eq_lem_30 k h_step_22707.2.1 h_step_22707.2.2.1 hb
  have h_step_29774 : (j (aeval x (C k) / (y * w))).coeff 0 = k / (b * c) := by
    rw [map_div₀, Polynomial.aeval_C, AlgHom.commutes, map_mul]
    exact AuxNs2716.laurent_alg_hom_eq_lem_30 k hyw.1 hyw.2 (mul_ne_zero hb hc)
  let η : InfinitePlace F → F⸨X⸩ := fun v =>
    if 1 ≤ v c then j (aeval x (C k) / y) else j (aeval x (C k) / (y * w))
  have hη : ∀ v, IsPluriform2 1 (regularOff_2 j) (η v) ∧ (η v).coeff 0 ≠ 0 ∧
      ∀ σ, InfinitePlace.mk σ = v → HasUnitMass2 1 (regularOff_2 j) (η v) σ := by
    intro v
    by_cases aux_sym_6589 : 1 ≤ v c
    · simp only [η, aux_sym_6589, ↓reduceIte]
      refine ⟨by rw [hj1]; exact AuxNs2716.laurent_alg_hom_of_subalgebra_lem_3 _ h_step_17774,
        by rw [h_step_21851]; exact div_ne_zero (inv_ne_zero hsF) hb, fun σ _ => ?_⟩
      refine h_step_17280 F K (n + 1) _ (C k) x y a b j σ hgen h_step_22707 aux_sym_4939 ?_
      have hs' : (s : ℂ) ≠ 0 := by exact_mod_cast hs0.ne'
      have aux_sym_9403 : ‖(s : ℂ)‖ₑ = (s : ℝ≥0∞) := by
        rw [enorm_eq_nnnorm, Complex.nnnorm_natCast, ENNReal.coe_natCast]
      rw [h_step_36272, Polynomial.map_C, hk, map_inv₀, map_natCast, Polynomial.map_map,
        RingHom.ext_int (σ.comp (Int.castRingHom F)) (Int.castRingHom ℂ), ← mul_one (C _),
        law.1 _ _ _ (inv_ne_zero hs'), enorm_inv hs', aux_sym_9403]
      convert hs1 using 2
      norm_num
    · simp only [η, aux_sym_6589, ↓reduceIte]
      refine ⟨by rw [hj2]; exact AuxNs2716.laurent_alg_hom_of_subalgebra_lem_3 _ h_step_50037,
        by rw [h_step_29774]; exact div_ne_zero (inv_ne_zero hsF) (mul_ne_zero hb hc), fun σ _ => ?_⟩
      refine h_step_17280 F K (n + 1) _ (C k) x (y * w) a (b * c) j σ hgen h_step_2428 aux_sym_7803 ?_
      have hs' : (s : ℂ) ≠ 0 := by exact_mod_cast hs0.ne'
      have aux_sym_9403 : ‖(s : ℂ)‖ₑ = (s : ℝ≥0∞) := by
        rw [enorm_eq_nnnorm, Complex.nnnorm_natCast, ENNReal.coe_natCast]
      rw [h_step_36272, Polynomial.map_C, hk, map_inv₀, map_natCast, Polynomial.map_map,
        RingHom.ext_int (σ.comp (Int.castRingHom F)) (Int.castRingHom ℂ), ← mul_one (C _),
        law.1 _ _ _ (inv_ne_zero hs'), enorm_inv hs', aux_sym_9403, Polynomial.map_mul]
      convert aux_sym_4074 using 2
      norm_num
  have key := two F (regularOff_2 j) η θ θ' (b * c) c R _ (mul_ne_zero hb hc) hR hη h_step_50037 h_step_17774
    h_step_54337 h_step_7354 (fun v => ⟨fun _ => (hint v).1, (hint v).2⟩) hle
  have h_step_2664 : (0 : ℝ) < s := by exact_mod_cast hs0
  have h_step_12338 : ∀ v : InfinitePlace F,
      Real.log (v ((η v).coeff 0 * (b * c))) - log⁺ (v c) = -Real.log s := by
    intro v
    have hvs : v (s : F) = s := InfinitePlace.map_natCast v s
    have hvc : 0 < v c := InfinitePlace.pos_iff.2 hc
    by_cases aux_sym_6589 : 1 ≤ v c
    · simp only [η, aux_sym_6589, ↓reduceIte]
      rw [h_step_21851, Real.posLog_eq_log (by rw [abs_of_pos hvc]; exact aux_sym_6589)]
      have : k / b * (b * c) = k * c := by field_simp
      rw [this, map_mul, hk, map_inv₀, hvs, Real.log_mul (inv_ne_zero h_step_2664.ne') hvc.ne',
        Real.log_inv]
      ring
    · simp only [η, aux_sym_6589, ↓reduceIte]
      rw [h_step_29774, (Real.posLog_eq_zero_iff _).2 (by rw [abs_of_pos hvc]; exact (not_le.1 aux_sym_6589).le)]
      have : k / (b * c) * (b * c) = k := by field_simp
      rw [this, hk, map_inv₀, hvs, Real.log_inv]
      ring
  have hsum : ∑ v : InfinitePlace F, (v.mult : ℝ) *
      (Real.log (v ((η v).coeff 0 * (b * c))) - log⁺ (v c)) = -(finrank ℚ F * Real.log s) := by
    simp_rw [h_step_12338]
    rw [← Finset.sum_mul, ← Nat.cast_sum, InfinitePlace.sum_mult_eq]
    ring
  rw [hsum] at key
  have hd : (finrank ℚ F : ℝ) ≤ r := by exact_mod_cast hr
  have h_step_35672 : 0 ≤ Real.log R := Real.log_natCast_nonneg R
  have hls : 0 ≤ Real.log s := Real.log_natCast_nonneg s
  have h_step_5770 : 0 ≤ Real.log |(M : ℝ)| := by
    apply Real.log_nonneg
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs hM
  have h1 : α * primeSum_2 (S : Set (FinitePlace F)) ≤ |α| * r * Real.log |(M : ℝ)| := by
    calc α * primeSum_2 (S : Set (FinitePlace F))
        ≤ |α| * primeSum_2 (S : Set (FinitePlace F)) :=
          mul_le_mul_of_nonneg_right (le_abs_self α) hS0
      _ ≤ |α| * (finrank ℚ F * Real.log |(M : ℝ)|) :=
          mul_le_mul_of_nonneg_left hS1 (abs_nonneg α)
      _ ≤ |α| * (r * Real.log |(M : ℝ)|) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hd h_step_5770) (abs_nonneg α)
      _ = |α| * r * Real.log |(M : ℝ)| := by ring
  have h2 : (finrank ℚ F : ℝ) * Real.log R ≤ r * Real.log R := mul_le_mul_of_nonneg_right hd h_step_35672
  have h3 : (finrank ℚ F : ℝ) * Real.log s ≤ r * Real.log s := mul_le_mul_of_nonneg_right hd hls
  linarith

end aux_sym_5167.aux_sym_7962.AuxNs1254
