import Proofs.CoreArithmetic.PolynomialRingsNs482ArtinGaloisNs440

noncomputable section

open NumberField MvPolynomial Module
open scoped LaurentSeries

namespace Arithmetic2.MilnorWood.PolynomialRingsNs482.WittSubspaceMapNs
open Genus

section Map

variable {R S : Type} [CommRing R] [CommRing S]

private def IsTensorLiouvilleEqPred8 (φ : R →+* S) : R⸨X⸩ →+* S⸨X⸩ where
  toFun f := f.map φ
  map_one' := by ext n; simp [HahnSeries.coeff_one]
  map_mul' x y := HahnSeries.map_mul (f := (φ : R →ₙ+* S))
  map_zero' := by ext n; simp
  map_add' x y := by ext n; simp

private lemma coeff_eq_lem_234 (φ : R →+* S) (f : R⸨X⸩) (n : ℤ) : (IsTensorLiouvilleEqPred8 φ f).coeff n = φ (f.coeff n) := rfl

private lemma deriv_coeff_eq_lem_16 (φ : R →+* S) (r : R) : IsTensorLiouvilleEqPred8 φ (HahnSeries.C r) = HahnSeries.C (φ r) :=
  HahnSeries.map_C r φ

private lemma deriv_coeff_eq_lem (f : R⸨X⸩) (n : ℤ) :
    (LaurentSeries.derivative R f).coeff n = (n + 1) • f.coeff (n + 1) := by
  have := LaurentSeries.derivative_iterate_coeff (R := R) 1 f n
  simp only [Function.iterate_one] at this
  rw [this]
  simp

private lemma deriv_eq_lem_10 (r : R) : algebraMap R R⸨X⸩ r = HahnSeries.C r := by
  rw [HahnSeries.algebraMap_apply']
  simp

private lemma deriv_eq_lem_786 (φ : R →+* S) (f : R⸨X⸩) :
    IsTensorLiouvilleEqPred8 φ (LaurentSeries.derivative R f) = LaurentSeries.derivative S (IsTensorLiouvilleEqPred8 φ f) := by
  ext n
  simp only [coeff_eq_lem_234, deriv_coeff_eq_lem, map_zsmul]

private lemma mvpoly_poly_eq_lem_1858 {σ : Type} (φ : R →+* S) (Y : σ → R⸨X⸩) (P : MvPolynomial σ R) :
    IsTensorLiouvilleEqPred8 φ (aeval Y P) = aeval (fun i => IsTensorLiouvilleEqPred8 φ (Y i)) (map φ P) := by
  rw [aeval_def, aeval_def, eval₂_map, eval₂_comp_left]
  congr 1
  ext r : 1
  simp only [RingHom.comp_apply, deriv_eq_lem_10, deriv_coeff_eq_lem_16]

private lemma inj_eq_lem_294 {K L : Type} [Field K] [Field L] (φ : K →+* L) : Function.Injective (IsTensorLiouvilleEqPred8 φ) := by
  rw [injective_iff_map_eq_zero]
  intro f hf
  ext n
  have := congrArg (fun g : L⸨X⸩ => g.coeff n) hf
  simpa [coeff_eq_lem_234] using this

private lemma witt_subspace_eq_lem_1910 {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (u w : Fin 3 → A) :
    crossProduct (fun i => f (u i)) (fun i => f (w i)) = fun i => f (crossProduct u w i) := by
  ext i; fin_cases i <;> simp [cross_apply]

end Map

theorem witt_subspace_prop_of_mvpoly_poly_lem_174 {δ : ℕ} {Δ : MvPolynomial (Fin 3 →₀ ℕ) ℤ} (hδ : 3 ≤ δ) (hΔ : IsSuppCoeffSumIffPred δ Δ)
    (gb : IsMvpolyPolyLogHeightExistsPred48) (inf : CoreArithmeticNs2700) {E : Type} [Field E] [NumberField E] (v : InfinitePlace E)
    (G : PolynomialRingsNs232 E) (hG : G.IsHomogeneous δ) (hs : IsSmoothForm G) (a : E) (ha0 : a ≠ 0)
    (ha : ∀ m, v (a * G.coeff m) ≤ 1) (x : Fin 3 → E) (hx : x ≠ 0) (X' : Fin 3 → E⸨X⸩) (ρ' c y z : E⸨X⸩)
    (n : ℕ) (H H' : PolynomialRingsNs232 E) (hb : IsDerivCoeffEqZeroPred G x X' ρ') (hy1 : CoreArithmeticEchelonNs2 (2 * genus δ) y)
    (matrix_linear_eq_lem_13028 : CoreArithmeticEchelonNs2 (2 * genus δ + 1) z) (hy : ConvexMeasureNs78 {t | v t ≤ 1} y) (hz : ConvexMeasureNs78 {t | v t ≤ 1} z)
    (hc : c ≠ 0) (h_subset_hyp_160 : ∀ j, c * X' j ∈ Algebra.adjoin E {y, z}) (hH : H.IsHomogeneous n)
    (h_lt_hyp_1960 : H'.IsHomogeneous n) (coeff_ne_zero_of_val_lem : aeval X' H' ≠ 0) (heq : y * aeval X' H' = z * aeval X' H) :
    v (value_2 Δ (C a * G)) ≤ 2 ^ (3 * δ) ^ 5 ∧
      ((⨆ i, v (x i)) ^ (δ - 3) * v (ρ'.coeff 0) / v a) ^ 2 * v (value_2 Δ (C a * G)) ≤
        (10 ^ 4 * δ) ^ 2 * 2 ^ (3 * δ) ^ 7 := by
  set φ : E →+* ℂ := v.embedding
  have core_arithmetic_eq_lem_15176 : ∀ t, v t = ‖φ t‖ := fun t => (InfinitePlace.norm_embedding_eq v t).symm
  set Φ := IsTensorLiouvilleEqPred8 φ with hΦ
  have h_card_le_hyp_326 : ∀ r, Φ (HahnSeries.C r) = HahnSeries.C (φ r) := deriv_coeff_eq_lem_16 φ
  have h_step_hyp_38452 : ∀ (f : E⸨X⸩) k, (Φ f).coeff k = φ (f.coeff k) := coeff_eq_lem_234 φ
  have h_step_hyp_4078 : ∀ (Y : Fin 3 → E⸨X⸩) (P : PolynomialRingsNs232 E), Φ (aeval Y P) = aeval (fun i => Φ (Y i)) (map φ P) :=
    mvpoly_poly_eq_lem_1858 φ
  have h_step_hyp_29972 : ∀ f, Φ (LaurentSeries.derivative E f) = LaurentSeries.derivative ℂ (Φ f) := deriv_eq_lem_786 φ
  have h_inj_hyp_114 : Function.Injective Φ := inj_eq_lem_294 φ
  set Gc : PolynomialRingsNs232 ℂ := map φ (C a * G)
  have h_cont_hyp_150 : Gc.IsHomogeneous δ := by
    exact (hG.C_mul a).map φ
  have h_step_hyp_40776 : ∀ m, ‖Gc.coeff m‖ ≤ 1 := by
    intro m
    simp only [Gc, coeff_map, coeff_C_mul]
    rw [← core_arithmetic_eq_lem_15176]; exact ha m
  have zmodDef_48 : value_2 Δ Gc = φ (value_2 Δ (C a * G)) := by
    unfold value_2
    simp only [Gc, coeff_map]
    rw [aeval_def, aeval_def, eval₂_comp_left]
    congr 1
    exact RingHom.ext_int _ _
  have h_step_hyp_52628 : v (value_2 Δ (C a * G)) = ‖value_2 Δ Gc‖ := by rw [zmodDef_48, core_arithmetic_eq_lem_15176]
  refine ⟨?_, ?_⟩
  · rw [h_step_hyp_52628]; exact (gb δ Δ hδ hΔ Gc 0 h_cont_hyp_150 h_step_hyp_40776).1
  have hφa : φ a ≠ 0 := (map_ne_zero φ).2 ha0
  have mvpoly_poly_supp_mem_lem_114 : IsSmoothForm Gc := by
    intro L _ ρ w h0 hpd
    have h_supp_subset_hyp_14 : (ρ.comp φ) a ≠ 0 := by simpa using (map_ne_zero ρ).2 hφa
    apply hs L (ρ.comp φ) w
    · simp only [Gc, eval₂_map, eval₂_mul, eval₂_C] at h0
      exact (mul_eq_zero.mp h0).resolve_left h_supp_subset_hyp_14
    · intro i
      have := hpd i
      simp only [Gc, pderiv_map, pderiv_C_mul, eval₂_map, eval₂_mul, eval₂_C] at this
      exact (mul_eq_zero.mp this).resolve_left h_supp_subset_hyp_14
  set h_cont_hyp_182 : Fin 3 → ℂ⸨X⸩ := fun i => Φ (X' i) with h_card_eq_hyp_30
  set h_step_hyp_48196 : ℂ⸨X⸩ := HahnSeries.C (φ a)⁻¹ * Φ ρ' with h_mem_hyp_3336
  have h_log_height_hyp_54 : ∀ i, deriv_sum_eq_lem_42 Gc h_cont_hyp_182 i = HahnSeries.C (φ a) * Φ (deriv_sum_eq_lem_42 G X' i) := by
    intro i
    have : deriv_sum_eq_lem_42 Gc h_cont_hyp_182 i = Φ (aeval X' (pderiv i (C a * G))) := by
      simp only [deriv_sum_eq_lem_42, Gc, pderiv_map, h_cont_hyp_182]; rw [h_step_hyp_4078]
    rw [this, pderiv_C_mul]
    simp only [map_mul, aeval_C, deriv_eq_lem_10, h_card_le_hyp_326]
    rfl
  have hbc : IsDerivCoeffEqZeroPred Gc (φ ∘ x) h_cont_hyp_182 h_step_hyp_48196 := by
    obtain ⟨h1, h2, h3, h4, h5⟩ := hb
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp only [Gc, h_cont_hyp_182]
      rw [← h_step_hyp_4078, map_mul, aeval_C, h1, mul_zero, map_zero]
    · intro i
      refine ⟨?_, fun n hn => ?_⟩
      · simp [h_cont_hyp_182, h_step_hyp_38452, (h2 i).1]
      · simp [h_cont_hyp_182, h_step_hyp_38452, (h2 i).2 n hn]
    · intro n hn
      simp [h_step_hyp_48196, HahnSeries.C_mul_eq_smul, h_step_hyp_38452, h3 n hn]
    · simp only [h_step_hyp_48196, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul]
      exact isUnit_iff_ne_zero.mpr (mul_ne_zero (inv_ne_zero hφa) ((map_ne_zero φ).2 h4.ne_zero))
    · have hd : (fun i => LaurentSeries.derivative ℂ (h_cont_hyp_182 i)) =
          fun i => Φ (LaurentSeries.derivative E (X' i)) := by
        funext i; simp only [h_cont_hyp_182]; rw [h_step_hyp_29972]
      rw [hd, h_card_eq_hyp_30, witt_subspace_eq_lem_1910]
      funext i
      have := congrFun h5 i
      simp only [Pi.smul_apply, smul_eq_mul] at this ⊢
      rw [this, h_log_height_hyp_54, map_mul]
      have hC : HahnSeries.C (φ a)⁻¹ * HahnSeries.C (φ a) = (1 : ℂ⸨X⸩) := by
        rw [← map_mul, inv_mul_cancel₀ hφa, map_one]
      linear_combination (-(Φ ρ' * Φ (deriv_sum_eq_lem_42 G X' i))) * hC
  have hxc : (φ ∘ x) ≠ 0 := by
    intro h; apply hx; funext i
    have := congrFun h i
    simpa using this
  have hyc : CoreArithmeticEchelonNs2 (2 * genus δ) (Φ y) :=
    ⟨by rw [h_step_hyp_38452, hy1.1, map_one], fun n hn => by rw [h_step_hyp_38452, hy1.2 n hn, map_zero]⟩
  have deriv_card_coeff_prop_lem : CoreArithmeticEchelonNs2 (2 * genus δ + 1) (Φ z) :=
    ⟨by rw [h_step_hyp_38452, matrix_linear_eq_lem_13028.1, map_one], fun n hn => by rw [h_step_hyp_38452, matrix_linear_eq_lem_13028.2 n hn, map_zero]⟩
  have h_step_hyp_4652 : ConvexMeasureNs78 {w : ℂ | ‖w‖ ≤ 1} (Φ y) := fun k => by
    show ‖(Φ y).coeff k‖ ≤ 1
    rw [h_step_hyp_38452, ← core_arithmetic_eq_lem_15176]; exact hy k
  have h_le_hyp_14420 : ConvexMeasureNs78 {w : ℂ | ‖w‖ ≤ 1} (Φ z) := fun k => by
    show ‖(Φ z).coeff k‖ ≤ 1
    rw [h_step_hyp_38452, ← core_arithmetic_eq_lem_15176]; exact hz k
  have hcc : Φ c ≠ 0 := fun h => hc (h_inj_hyp_114 (by rw [h, map_zero]))
  have hadj : ∀ f ∈ Algebra.adjoin E ({y, z} : Set E⸨X⸩),
      Φ f ∈ Algebra.adjoin ℂ ({Φ y, Φ z} : Set ℂ⸨X⸩) := by
    intro f hf
    induction hf using Algebra.adjoin_induction with
    | mem f hf =>
      rcases hf with rfl | rfl
      · exact Algebra.subset_adjoin (by simp)
      · exact Algebra.subset_adjoin (by simp)
    | algebraMap e =>
      rw [deriv_eq_lem_10, deriv_coeff_eq_lem_16, ← deriv_eq_lem_10]
      exact Subalgebra.algebraMap_mem _ _
    | add f g _ _ hf hg => rw [map_add]; exact add_mem hf hg
    | mul f g _ _ hf hg => rw [map_mul]; exact mul_mem hf hg
  have h_step_hyp_63218 : ∀ j, Φ c * h_cont_hyp_182 j ∈ Algebra.adjoin ℂ ({Φ y, Φ z} : Set ℂ⸨X⸩) := fun j => by
    simp only [h_cont_hyp_182]; rw [← map_mul]; exact hadj _ (h_subset_hyp_160 j)
  have h_step_hyp_1276 : aeval h_cont_hyp_182 (map φ H') ≠ 0 := by
    simp only [h_cont_hyp_182]; rw [← h_step_hyp_4078]
    intro h; exact coeff_ne_zero_of_val_lem (h_inj_hyp_114 (by rw [h, map_zero]))
  have h_step_hyp_49358 : Φ y * aeval h_cont_hyp_182 (map φ H') = Φ z * aeval h_cont_hyp_182 (map φ H) := by
    simp only [h_cont_hyp_182]; rw [← h_step_hyp_4078, ← h_step_hyp_4078, ← map_mul, ← map_mul, heq]
  have h_eq_hyp_8464 : (0 : ℝ) < 2 ^ (3 * δ) ^ 7 := by positivity
  set m := Real.sqrt (‖value_2 Δ Gc‖ / 2 ^ (3 * δ) ^ 7)
  have hm : ∀ w : Fin 3 → ℂ, ‖w‖ = 1 → eval w Gc = 0 → m ≤ ‖deriv_sum_eq_lem_42 Gc w‖ := by
    intro w hw h0
    have := (gb δ Δ hδ hΔ Gc w h_cont_hyp_150 h_step_hyp_40776).2 hw h0
    calc m ≤ Real.sqrt (‖deriv_sum_eq_lem_42 Gc w‖ ^ 2) :=
          Real.sqrt_le_sqrt ((div_le_iff₀ h_eq_hyp_8464).2 (by rw [mul_comm]; exact this))
      _ = ‖deriv_sum_eq_lem_42 Gc w‖ := Real.sqrt_sq (norm_nonneg _)
  have key := inf δ (2 * genus δ) n Gc (map φ H) (map φ H') (φ ∘ x) h_cont_hyp_182 h_step_hyp_48196 (Φ c) (Φ y) (Φ z) m hδ h_cont_hyp_150 mvpoly_poly_supp_mem_lem_114 hxc
    hbc hyc deriv_card_coeff_prop_lem h_step_hyp_4652 h_le_hyp_14420 hcc h_step_hyp_63218 (hH.map φ) (h_lt_hyp_1960.map φ) h_step_hyp_1276 h_step_hyp_49358 hm
  have hS : 0 ≤ ⨆ i, v (x i) := Real.iSup_nonneg fun i => by rw [core_arithmetic_eq_lem_15176]; exact norm_nonneg _
  have hnx : ‖φ ∘ x‖ = ⨆ i, v (x i) := by
    apply le_antisymm
    · refine (pi_norm_le_iff_of_nonneg hS).2 fun i => ?_
      rw [Function.comp_apply, ← core_arithmetic_eq_lem_15176]
      exact le_ciSup (f := fun i => v (x i)) (Finite.bddAbove_range _) i
    · refine ciSup_le fun i => ?_
      rw [core_arithmetic_eq_lem_15176]; exact norm_le_pi_norm (φ ∘ x) i
  have h_lt_hyp_894 : ‖h_step_hyp_48196.coeff 0‖ = v (ρ'.coeff 0) / v a := by
    simp only [h_step_hyp_48196, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul, h_step_hyp_38452, norm_mul,
      norm_inv, core_arithmetic_eq_lem_15176]
    ring
  rw [hnx, h_lt_hyp_894] at key
  rw [h_step_hyp_52628]
  have hA : 0 ≤ (⨆ i, v (x i)) ^ (δ - 3) * v (ρ'.coeff 0) / v a := by
    have h1 : 0 ≤ v (ρ'.coeff 0) := by rw [core_arithmetic_eq_lem_15176]; exact norm_nonneg _
    have h2 : 0 ≤ v a := by rw [core_arithmetic_eq_lem_15176]; exact norm_nonneg _
    exact div_nonneg (mul_nonneg (pow_nonneg hS _) h1) h2
  have h_eq_hyp_322 : (⨆ i, v (x i)) ^ (δ - 3) * v (ρ'.coeff 0) / v a * m ≤ 10 ^ 4 * δ := by
    rw [mul_div_assoc]; exact key
  have hsq := pow_le_pow_left₀ (mul_nonneg hA (Real.sqrt_nonneg _)) h_eq_hyp_322 2
  rw [mul_pow, Real.sq_sqrt (div_nonneg (norm_nonneg _) h_eq_hyp_8464.le)] at hsq
  calc ((⨆ i, v (x i)) ^ (δ - 3) * v (ρ'.coeff 0) / v a) ^ 2 * ‖value_2 Δ Gc‖
      = ((⨆ i, v (x i)) ^ (δ - 3) * v (ρ'.coeff 0) / v a) ^ 2 * (‖value_2 Δ Gc‖ / (2 : ℝ) ^ (3 * δ) ^ 7) *
          (2 : ℝ) ^ (3 * δ) ^ 7 := by field_simp
    _ ≤ ((10 : ℝ) ^ 4 * δ) ^ 2 * (2 : ℝ) ^ (3 * δ) ^ 7 := by gcongr

end Arithmetic2.MilnorWood.PolynomialRingsNs482.WittSubspaceMapNs
