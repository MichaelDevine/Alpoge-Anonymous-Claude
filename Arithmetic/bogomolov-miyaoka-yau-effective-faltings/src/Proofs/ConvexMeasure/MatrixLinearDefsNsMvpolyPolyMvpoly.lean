import Proofs.WittSubspace.MatrixLinearDefsNsWittSubspaceStruct270

noncomputable section

open NumberField MeasureTheory Metric
open scoped LaurentSeries

namespace Arithmetic2.MilnorWood.CoreArithmeticNs2162.MatrixLinearDefsNs
open Genus (CoreArithmeticEchelonNs2 ConvexMeasureNs78)
open WittSubspaceWeightsNs4 (CoreArithmeticEchelonNs IsWittSubspacePropPred28 MatrixLinearNs760 CoreArithmeticNs1096 IsHasSumCoeffNormLePred IsMatrixLinearExistsPred210)

variable {E : Type} [Field E]

private def mvpolyPolyMvpolyDef_44 (σ : E →+* ℂ) : E⸨X⸩ →+* ℂ⸨X⸩ where
  toFun f := f.map σ
  map_one' := by
    ext n
    simp only [HahnSeries.map_coeff, HahnSeries.coeff_one]
    split_ifs <;> simp
  map_mul' f f' := by
    ext n
    exact congrArg (fun x : ℂ⸨X⸩ => x.coeff n) (HahnSeries.map_mul (x := f) (y := f') σ.toNonUnitalRingHom)
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp

private lemma coeff_eq_of_mvpoly_poly_lem_316 (σ : E →+* ℂ) (f : E⸨X⸩) (n : ℤ) : (mvpolyPolyMvpolyDef_44 σ f).coeff n = σ (f.coeff n) := rfl

private lemma inj_coeff_eq_lem_4 (σ : E →+* ℂ) : Function.Injective (mvpolyPolyMvpolyDef_44 σ) := by
  intro f f' h
  ext n
  exact σ.injective (by simpa [coeff_eq_of_mvpoly_poly_lem_316] using congrArg (fun x : ℂ⸨X⸩ => x.coeff n) h)

private lemma convex_measure_eq_lem_5842 (σ : E →+* ℂ) (e : E) :
    mvpolyPolyMvpolyDef_44 σ (algebraMap E E⸨X⸩ e) = algebraMap ℂ ℂ⸨X⸩ (σ e) := by
  rw [LaurentSeries.algebraMap_apply, LaurentSeries.algebraMap_apply]
  ext n
  by_cases h : n = 0 <;> simp [h, HahnSeries.C_apply, coeff_eq_of_mvpoly_poly_lem_316]

private lemma witt_subspace_eq_lem_2454 {F : Type} [Field F] [Algebra F E] (c : F) :
    algebraMap F E⸨X⸩ c = algebraMap E E⸨X⸩ (algebraMap F E c) := by
  rw [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply, HahnSeries.ofPowerSeries_C,
    LaurentSeries.algebraMap_apply]

private lemma deriv_eq_lem_726 (σ : E →+* ℂ) (f : E⸨X⸩) :
    LaurentSeries.derivative ℂ (mvpolyPolyMvpolyDef_44 σ f) = mvpolyPolyMvpolyDef_44 σ (LaurentSeries.derivative E f) := by
  ext n
  simp [LaurentSeries.derivative_apply, coeff_eq_of_mvpoly_poly_lem_316]

private lemma convex_measure_mem_lem_312 (σ : E →+* ℂ) {k : ℕ} {y : E⸨X⸩} (hy : CoreArithmeticEchelonNs2 k y) : CoreArithmeticEchelonNs2 k (mvpolyPolyMvpolyDef_44 σ y) :=
  ⟨by simp [coeff_eq_of_mvpoly_poly_lem_316, hy.1], fun n hn => by simp [coeff_eq_of_mvpoly_poly_lem_316, hy.2 n hn]⟩

private lemma convex_measure_mem_lem_432 (σ : E →+* ℂ) (B : Subalgebra ℂ ℂ⸨X⸩) {S : Set E⸨X⸩}
    (hS : ∀ x ∈ S, mvpolyPolyMvpolyDef_44 σ x ∈ B) {f : E⸨X⸩} (hf : f ∈ Algebra.adjoin E S) : mvpolyPolyMvpolyDef_44 σ f ∈ B := by
  induction hf using Algebra.adjoin_induction with
  | mem x hx => exact hS x hx
  | algebraMap e => rw [convex_measure_eq_lem_5842]; exact B.algebraMap_mem _
  | add x x' _ _ hx hx' => rw [map_add]; exact B.add_mem hx hx'
  | mul x x' _ _ hx hx' => rw [map_mul]; exact B.mul_mem hx hx'

private lemma convex_measure_mem_of_norm_abs_lem (σ : E →+* ℂ) (B : Subalgebra ℂ ℂ⸨X⸩)
    (h_step_hyp_63396 : ∀ f, ConvexMeasureNs78 {a | ‖a‖ ≤ 1} f → f ∈ B)
    (h_step_hyp_20934 : ∀ f, IsIntegral B f → (∃ c ∈ B, c ≠ 0 ∧ c * f ∈ B) → f ∈ B)
    {R : Subalgebra E E⸨X⸩} {k : ℕ} {y z : E⸨X⸩} (hp : IsWittSubspacePropPred28 R {a | ‖σ a‖ ≤ 1} k y z) {f : E⸨X⸩}
    (hf : f ∈ R) : mvpolyPolyMvpolyDef_44 σ f ∈ B := by
  obtain ⟨-, -, -, -, h_step_hyp_4652, h_le_hyp_14420, hint⟩ := hp
  have hy : mvpolyPolyMvpolyDef_44 σ y ∈ B := h_step_hyp_63396 _ fun n => h_step_hyp_4652 n
  have hz : mvpolyPolyMvpolyDef_44 σ z ∈ B := h_step_hyp_63396 _ fun n => h_le_hyp_14420 n
  have h_mem_hyp_1420 : ∀ x ∈ Algebra.adjoin E {y}, mvpolyPolyMvpolyDef_44 σ x ∈ B := fun x hx =>
    convex_measure_mem_lem_432 σ B (fun x' hx' => by rw [Set.mem_singleton_iff.mp hx']; exact hy) hx
  have h_mem_hyp_2756 : ∀ x ∈ Algebra.adjoin E {y, z}, mvpolyPolyMvpolyDef_44 σ x ∈ B := fun x hx =>
    convex_measure_mem_lem_432 σ B (by rintro _ (rfl | rfl); exacts [hy, hz]) hx
  obtain ⟨hfi, c, hc, hc0, hcf⟩ := hint f hf
  refine h_step_hyp_20934 _ ?_ ⟨mvpolyPolyMvpolyDef_44 σ c, h_mem_hyp_1420 c hc,
    fun h0 => hc0 (inj_coeff_eq_lem_4 σ (h0.trans (map_zero _).symm)), by rw [← map_mul]; exact h_mem_hyp_2756 _ hcf⟩
  exact IsIntegral.map_of_comp_eq
    (RingHom.codRestrict ((mvpolyPolyMvpolyDef_44 σ).comp (Algebra.adjoin E {y}).val.toRingHom) B (fun x => h_mem_hyp_1420 x.1 x.2))
    (mvpolyPolyMvpolyDef_44 σ) (by ext x; rfl) hfi

private lemma convex_measure_eq_lem_2902 (σ : E →+* ℂ) (B : Subalgebra ℂ ℂ⸨X⸩) (e e' : B →ₐ[ℂ] ℂ) {S : Set E⸨X⸩}
    (hmem : ∀ f ∈ Algebra.adjoin E S, mvpolyPolyMvpolyDef_44 σ f ∈ B)
    (hS : ∀ (x : E⸨X⸩) (hx : x ∈ S), e ⟨mvpolyPolyMvpolyDef_44 σ x, hmem x (Algebra.subset_adjoin hx)⟩ =
      e' ⟨mvpolyPolyMvpolyDef_44 σ x, hmem x (Algebra.subset_adjoin hx)⟩)
    {f : E⸨X⸩} (hf : f ∈ Algebra.adjoin E S) : e ⟨mvpolyPolyMvpolyDef_44 σ f, hmem f hf⟩ = e' ⟨mvpolyPolyMvpolyDef_44 σ f, hmem f hf⟩ := by
  induction hf using Algebra.adjoin_induction with
  | mem x hx => exact hS x hx
  | algebraMap r =>
    have hr : (⟨mvpolyPolyMvpolyDef_44 σ (algebraMap E E⸨X⸩ r), hmem _ (Subalgebra.algebraMap_mem _ r)⟩ : B) =
        algebraMap ℂ B (σ r) := Subtype.ext (convex_measure_eq_lem_5842 σ r)
    rw [hr, AlgHom.commutes, AlgHom.commutes]
  | add x x' hx hx' ihx h_step_hyp_20140 =>
    have hsum : (⟨mvpolyPolyMvpolyDef_44 σ (x + x'), hmem _ (add_mem hx hx')⟩ : B) =
        ⟨mvpolyPolyMvpolyDef_44 σ x, hmem x hx⟩ + ⟨mvpolyPolyMvpolyDef_44 σ x', hmem x' hx'⟩ := Subtype.ext (map_add _ _ _)
    rw [hsum, map_add, map_add, ihx, h_step_hyp_20140]
  | mul x x' hx hx' ihx h_step_hyp_20140 =>
    have mvpoly_poly_tot_deg_le_lem_206 : (⟨mvpolyPolyMvpolyDef_44 σ (x * x'), hmem _ (mul_mem hx hx')⟩ : B) =
        ⟨mvpolyPolyMvpolyDef_44 σ x, hmem x hx⟩ * ⟨mvpolyPolyMvpolyDef_44 σ x', hmem x' hx'⟩ := Subtype.ext (map_mul _ _ _)
    rw [mvpoly_poly_tot_deg_le_lem_206, map_mul, map_mul, ihx, h_step_hyp_20140]

private lemma convex_measure_prop_of_submodule_deriv_lem {F : Type} [Field F] [Algebra F E] {A : Subalgebra F F⸨X⸩} (σ : E →+* ℂ)
    (B : Subalgebra ℂ ℂ⸨X⸩) (hderiv : ∀ f ∈ B, LaurentSeries.derivative ℂ f ∈ B) (ι : A →ₐ[F] E⸨X⸩)
    (hR : ∀ f ∈ Algebra.adjoin E (Set.range ι), mvpolyPolyMvpolyDef_44 σ f ∈ B) (Ψ : F⸨X⸩ →+* E⸨X⸩) (J : E⸨X⸩)
    (hΨ : ∀ a : A, Ψ a.1 = ι a)
    (hchain : ∀ f, LaurentSeries.derivative E (Ψ f) = Ψ (LaurentSeries.derivative F f) * J) (m : ℕ) {x : E⸨X⸩}
    (hx : x ∈ Submodule.span (Algebra.adjoin E (Set.range ι))
      (Set.range fun a : Fin m → A => ∏ i, Ψ (LaurentSeries.derivative F (a i).1))) :
    mvpolyPolyMvpolyDef_44 σ (x * J ^ m) ∈ B := by
  have hι : ∀ a : A, mvpolyPolyMvpolyDef_44 σ (ι a) ∈ B := fun a => hR _ (Algebra.subset_adjoin ⟨a, rfl⟩)
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, rfl⟩ := hx
    have matrix_eq_zero_lem_168 : J ^ m = ∏ _i : Fin m, J := by simp
    rw [matrix_eq_zero_lem_168, ← Finset.prod_mul_distrib, map_prod]
    refine prod_mem fun i _ => ?_
    rw [← hchain, hΨ, ← deriv_eq_lem_726]
    exact hderiv _ (hι _)
  | zero => simp
  | add x x' _ _ hx hx' =>
    rw [add_mul, map_add]
    exact B.add_mem hx hx'
  | smul r x _ hx =>
    rw [Subalgebra.smul_def, smul_eq_mul, mul_assoc, map_mul]
    exact B.mul_mem (hR r r.2) hx

private lemma coeff_eq_zero_lem_178 (p : PowerSeries ℂ) {n : ℤ} (hn : n < 0) :
    (HahnSeries.ofPowerSeries ℤ ℂ p).coeff n = 0 := by
  have := PowerSeries.coeff_coe (f := p) n
  rw [ite_eq_left hn] at this
  exact this

private lemma coeff_eq_lem_1010 (p : PowerSeries ℂ) :
    (HahnSeries.ofPowerSeries ℤ ℂ p).coeff 0 = PowerSeries.constantCoeff p := by
  have := LaurentSeries.coeff_coe_powerSeries p 0
  simpa using this

private lemma coeff_eq_lem_980 (x : ℂ⸨X⸩) (hx : ∀ n < 0, x.coeff n = 0) :
    HahnSeries.ofPowerSeries ℤ ℂ (PowerSeries.mk fun k => x.coeff k) = x := by
  ext n
  have := PowerSeries.coeff_coe (f := PowerSeries.mk fun k : ℕ => x.coeff k) n
  refine this.trans ?_
  split_ifs with hn
  · exact (hx n hn).symm
  · rw [PowerSeries.coeff_mk, Int.natAbs_of_nonneg (not_lt.mp hn)]

private lemma coeff_eq_lem_10 (k : ℕ) (f : ℂ⸨X⸩) (n : ℤ) :
    (HahnSeries.single (1 : ℤ) (1 : ℂ) ^ k * f).coeff n = f.coeff (n - k) := by
  rw [HahnSeries.single_pow, HahnSeries.coeff_single_mul, one_pow, one_mul, nsmul_one]

private lemma coeff_le_lem_186 (r : ℂ) (n : ℤ) : (algebraMap ℂ ℂ⸨X⸩ r).coeff n = if n = 0 then r else 0 := by
  rw [LaurentSeries.algebraMap_apply, HahnSeries.C_apply, HahnSeries.coeff_single]
  by_cases hn : n = 0 <;> simp [hn]

private lemma has_sum_coeff_eq_lem_6 (s : ℂ) :
    HasSum (fun n : ℤ => (HahnSeries.single (1 : ℤ) (1 : ℂ)).coeff n * s ^ n) s := by
  have h : (fun n : ℤ => (HahnSeries.single (1 : ℤ) (1 : ℂ)).coeff n * s ^ n) = fun n => if n = 1 then s else 0 := by
    ext n
    rw [HahnSeries.coeff_single]
    split_ifs with hn <;> simp [hn]
  rw [h]
  exact hasSum_ite_eq 1 s

private lemma norm_le_of_has_sum_lem {c : ℤ → ℂ} {s w : ℂ} (hneg : ∀ n < 0, c n = 0) (h0 : c 0 = 1)
    (hle : ∀ n, ‖c n‖ ≤ 1) (hs : ‖s‖ < 1 / 50) (hw : HasSum (fun n => c n * s ^ n) w) : 48 / 49 ≤ ‖w‖ := by
  set r := ‖s‖ with hr
  have hr0 : 0 ≤ r := norm_nonneg _
  have hr1 : r < 1 := by linarith
  have hg : HasSum (fun n : ℤ => if 0 < n then r ^ n else 0) (r * (1 - r)⁻¹) := by
    have h_eq_hyp_6910 := (hasSum_geometric_of_lt_one hr0 hr1).mul_left r
    have hinj : Function.Injective (fun k : ℕ => (k : ℤ) + 1) := fun a b h => by simpa using h
    rw [← hinj.hasSum_iff]
    · convert h_eq_hyp_6910 using 1
      ext k
      simp only [Function.comp_apply]
      rw [ite_eq_left (by omega), ← Nat.cast_succ, zpow_natCast, pow_succ, mul_comm]
    · intro n hn
      rw [ite_eq_right]
      intro hpos
      exact hn ⟨(n - 1).toNat, by simp only; omega⟩
  have hdiff : HasSum (fun n => c n * s ^ n - if n = 0 then 1 else 0) (w - 1) := hw.sub (hasSum_ite_eq 0 1)
  have hbound := hdiff.norm_le_of_bounded hg fun n => by
    rcases lt_trichotomy n 0 with hn | rfl | hn
    · rw [hneg n hn, ite_eq_right hn.ne, ite_eq_right (not_lt.mpr hn.le)]
      simp
    · simp [h0]
    · rw [ite_eq_right hn.ne', sub_zero, ite_eq_left hn, norm_mul, norm_zpow]
      exact mul_le_of_le_one_left (zpow_nonneg hr0 _) (hle n)
  have hq : r * (1 - r)⁻¹ ≤ 1 / 49 := by
    rw [← div_eq_mul_inv, div_le_iff₀ (by linarith)]
    linarith
  have h1 := norm_sub_norm_le (1 : ℂ) w
  rw [norm_sub_rev] at h1
  norm_num at h1
  linarith

private lemma norm_le_lem_366 {c : ℂ} {m : ℕ} (hm : 0 < m)
    (h : ‖c‖ₑ ^ (2 / m : ℝ) * ENNReal.ofReal ((1 / 50 : ℝ) ^ 2) ≤ 1) : ‖c‖ ≤ 50 ^ m := by
  by_contra hle
  have hlt := not_le.mp hle
  have hpos : (0 : ℝ) < 2 / m := by positivity
  have matrix_linear_eq_zero_lem_508 : (m : ℝ) * (2 / m) = 2 := by field_simp
  have key : (2500 : ℝ) < ‖c‖ ^ (2 / m : ℝ) := by
    have hlt' := Real.rpow_lt_rpow (by positivity) hlt hpos
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), matrix_linear_eq_zero_lem_508] at hlt'
    norm_num at hlt'
    exact hlt'
  rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hpos.le,
    ← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_le_one] at h
  norm_num at h
  linarith

theorem inf_place_norm_eq_lem_2 : IsWittSubspaceEqPred1212 := by
  intro pull convergent val_fld_708 artin_galois_eq_lem_4804 clear F E _ _ _ g n m A matrix_linear_nonempty_lem_12 σ ι μ η hg hm h_step_hyp_30238 hdisc mvpoly_poly_log_height_exists_lem_14 h_sum_hyp_258
  have core_arithmetic_eq_lem_15176 : ∀ x, (InfinitePlace.mk σ).1 x = ‖σ x‖ := fun x => InfinitePlace.apply σ x
  obtain ⟨h_le_hyp_5180, y, c, N, h_step_hyp_16046, h_step_hyp_4652, hc, h_step_hyp_50840⟩ := clear F E g n m A matrix_linear_nonempty_lem_12 (InfinitePlace.mk σ).1 ι μ η hdisc mvpoly_poly_log_height_exists_lem_14
  obtain ⟨Ψ, J, y₀, z₀, hΨ, hchain, zmodDef_48, h_step_hyp_18170⟩ := pull F E g A (InfinitePlace.mk σ).1 ι μ hg h_step_hyp_30238 h_le_hyp_5180
  obtain ⟨B, ev, h_step_hyp_63396, h_step_hyp_20934, hB⟩ := convergent
  obtain ⟨φ, a, b, hb, hrel, h_sum_hyp_258⟩ := h_sum_hyp_258
  have h_step_hyp_40216 : IsWittSubspacePropPred28 (Algebra.adjoin E (Set.range ι)) {x | ‖σ x‖ ≤ 1} (2 * g) y₀ z₀ := by
    have h_closed_hyp_32 : {x | (InfinitePlace.mk σ).1 x ≤ 1} = {x | ‖σ x‖ ≤ 1} := by
      ext x
      exact Iff.of_eq (congrArg (· ≤ (1 : ℝ)) (core_arithmetic_eq_lem_15176 x))
    exact h_closed_hyp_32 ▸ h_step_hyp_18170
  have hR : ∀ f ∈ Algebra.adjoin E (Set.range ι), mvpolyPolyMvpolyDef_44 σ f ∈ B :=
    fun f hf => convex_measure_mem_of_norm_abs_lem σ B h_step_hyp_63396 h_step_hyp_20934 h_step_hyp_40216 hf
  have hι : ∀ x : A, mvpolyPolyMvpolyDef_44 σ (ι x) ∈ B := fun x => hR _ (Algebra.subset_adjoin ⟨x, rfl⟩)
  have hderiv : ∀ f ∈ B, LaurentSeries.derivative ℂ f ∈ B := by
    intro f hf
    obtain ⟨f', hf', -⟩ := (hB ⟨f, hf⟩).2.1
    exact hf' ▸ f'.2
  let χ : ℂ → A →+* ℂ := fun s =>
    (ev s : B →+* ℂ).comp (RingHom.codRestrict ((mvpolyPolyMvpolyDef_44 σ).comp (ι : A →+* E⸨X⸩)) B hι)
  have hχ : ∀ s x, χ s x = ev s ⟨mvpolyPolyMvpolyDef_44 σ (ι x), hι x⟩ := fun _ _ => rfl
  have h_step_hyp_25138 : ∀ s, (χ s).comp (algebraMap F A) = σ.comp (algebraMap F E) := by
    intro s
    ext c
    have : (⟨mvpolyPolyMvpolyDef_44 σ (ι (algebraMap F A c)), hι _⟩ : B) = algebraMap ℂ B (σ (algebraMap F E c)) := by
      apply Subtype.ext
      change mvpolyPolyMvpolyDef_44 σ (ι (algebraMap F A c)) = algebraMap ℂ ℂ⸨X⸩ (σ (algebraMap F E c))
      rw [AlgHom.commutes, witt_subspace_eq_lem_2454, convex_measure_eq_lem_5842]
    show ev s ⟨mvpolyPolyMvpolyDef_44 σ (ι (algebraMap F A c)), hι _⟩ = σ (algebraMap F E c)
    rw [this, AlgHom.commutes]
    rfl
  set U : Set ℂ := ball (0 : ℂ) (1 / 50) \ {0} with hU
  have hUopen : IsOpen U := isOpen_ball.sdiff isClosed_singleton
  have h_step_hyp_29072 : U ⊆ ball (0 : ℂ) 1 \ {0} :=
    Set.sdiff_subset_sdiff_left (ball_subset_ball (by norm_num))
  have hinj : ∀ s ∈ U, ∀ s' ∈ U, χ s = χ s' → s = s' := by
    intro s hs s' hs' hss
    have h_step_hyp_48690 : ∀ f (hf : f ∈ Algebra.adjoin E (Set.range ι)),
        ev s ⟨mvpolyPolyMvpolyDef_44 σ f, hR f hf⟩ = ev s' ⟨mvpolyPolyMvpolyDef_44 σ f, hR f hf⟩ := by
      intro f hf
      refine convex_measure_eq_lem_2902 σ B (ev s) (ev s') hR ?_ hf
      rintro _ ⟨x, rfl⟩
      exact (hχ s x).symm.trans ((congrArg (fun χ' : A →+* ℂ => χ' x) hss).trans (hχ s' x))
    refine val_fld_708 (2 * g) (mvpolyPolyMvpolyDef_44 σ y₀) (mvpolyPolyMvpolyDef_44 σ z₀) s s' (ev s ⟨_, hR y₀ h_step_hyp_40216.1⟩)
      (ev s ⟨_, hR z₀ h_step_hyp_40216.2.1⟩) (convex_measure_mem_lem_312 σ h_step_hyp_40216.2.2.1) (convex_measure_mem_lem_312 σ h_step_hyp_40216.2.2.2.1)
      (fun n => h_step_hyp_40216.2.2.2.2.1 n) (fun n => h_step_hyp_40216.2.2.2.2.2.1 n) ?_
    intro t ht
    rcases ht with rfl | rfl
    · exact ⟨hs, (hB ⟨_, hR y₀ h_step_hyp_40216.1⟩).1 t (h_step_hyp_29072 hs), (hB ⟨_, hR z₀ h_step_hyp_40216.2.1⟩).1 t (h_step_hyp_29072 hs)⟩
    · refine ⟨hs', ?_, ?_⟩
      · rw [h_step_hyp_48690 y₀ h_step_hyp_40216.1]
        exact (hB ⟨_, hR y₀ h_step_hyp_40216.1⟩).1 t (h_step_hyp_29072 hs')
      · rw [h_step_hyp_48690 z₀ h_step_hyp_40216.2.1]
        exact (hB ⟨_, hR z₀ h_step_hyp_40216.2.1⟩).1 t (h_step_hyp_29072 hs')
  obtain ⟨φ', h_step_hyp_55940, h_step_hyp_57660⟩ := (hB ⟨mvpolyPolyMvpolyDef_44 σ (ι φ), hι φ⟩).2.1
  set ϕ : ℂ → ℂ := fun s => χ s φ with hϕ
  have h_mem_hyp_4226 : ∀ s ∈ ball (0 : ℂ) 1 \ {0}, deriv ϕ s = ev s φ' := fun s hs => (h_step_hyp_57660 s hs).deriv
  set Hc : ℂ⸨X⸩ := mvpolyPolyMvpolyDef_44 σ (Ψ η * J ^ m) with h_ne_zero_hyp_124
  obtain ⟨h_step_hyp_42526, h_ne_zero_hyp_280⟩ := zmodDef_48 m η mvpoly_poly_log_height_exists_lem_14.1
  have h_coeff_lt_hyp_4 : ∀ k < 0, Hc.coeff k = 0 := fun k hk => by
    rw [h_ne_zero_hyp_124, coeff_eq_of_mvpoly_poly_lem_316, h_step_hyp_42526 k hk, map_zero]
  have h_mem_hyp_2858 : mvpolyPolyMvpolyDef_44 σ (ι b) * Hc = mvpolyPolyMvpolyDef_44 σ (ι a) * (φ' : ℂ⸨X⸩) ^ m := by
    have mvpoly_poly_tot_deg_le_lem_206 : Ψ b.1 * (Ψ η * J ^ m) = Ψ a.1 * (Ψ (LaurentSeries.derivative F φ.1) * J) ^ m := by
      rw [← mul_assoc, ← map_mul, hrel, map_mul, map_pow, mul_pow, mul_assoc]
    rw [h_ne_zero_hyp_124, h_step_hyp_55940, ← hΨ a, ← hΨ b, deriv_eq_lem_726, ← hΨ φ, hchain, ← map_pow, ← map_mul, ← map_mul, mvpoly_poly_tot_deg_le_lem_206]
  set CombinatoricsGraphNs270 : ℂ⸨X⸩ := HahnSeries.single (1 : ℤ) (1 : ℂ) with hXs
  have hX : CombinatoricsGraphNs270 ∈ B := h_step_hyp_63396 _ fun k => by
    show ‖CombinatoricsGraphNs270.coeff k‖ ≤ 1
    rw [hXs, HahnSeries.coeff_single]
    split_ifs <;> simp
  have h_step_hyp_37882 : ∀ k, ‖σ (y.coeff k)‖ ≤ 1 := fun k => by
    have := h_step_hyp_4652 k
    simp only [Set.mem_ofPred_eq, core_arithmetic_eq_lem_15176] at this
    exact this
  have hy : mvpolyPolyMvpolyDef_44 σ y ∈ B := h_step_hyp_63396 _ fun k => h_step_hyp_37882 k
  let artinGaloisDef_1172 : B := ⟨CombinatoricsGraphNs270, hX⟩
  let IsMvpolyPolyLePred38 : B := ⟨mvpolyPolyMvpolyDef_44 σ y, hy⟩
  set K := 2 * g * n * N with hK
  let AlgebraicNumbers : B := artinGaloisDef_1172 ^ K * (∏ i, (IsMvpolyPolyLePred38 - algebraMap ℂ B (σ (c i)))) ^ N
  let S : Fin n → ℂ⸨X⸩ := fun i => CombinatoricsGraphNs270 ^ (2 * g) * (mvpolyPolyMvpolyDef_44 σ y - algebraMap ℂ ℂ⸨X⸩ (σ (c i)))
  have hg0 : ((2 * g : ℕ) : ℤ) ≠ 0 := by omega
  have h_lt_hyp_1166 : ∀ i, ∀ k < 0, (S i).coeff k = 0 := by
    intro i k hk
    simp only [S]
    rw [coeff_eq_lem_10, HahnSeries.coeff_sub, coeff_le_lem_186, ite_eq_right (by omega), coeff_eq_of_mvpoly_poly_lem_316,
      h_step_hyp_16046.2 _ (by omega), map_zero, sub_zero]
  have hS0 : ∀ i, (S i).coeff 0 = 1 := by
    intro i
    simp only [S]
    rw [coeff_eq_lem_10, HahnSeries.coeff_sub, coeff_le_lem_186, ite_eq_right (by omega), coeff_eq_of_mvpoly_poly_lem_316, zero_sub,
      h_step_hyp_16046.1, map_one, sub_zero]
  let p : Fin n → PowerSeries ℂ := fun i => PowerSeries.mk fun k => (S i).coeff k
  have hp : ∀ i, HahnSeries.ofPowerSeries ℤ ℂ (p i) = S i := fun i => coeff_eq_lem_980 _ (h_lt_hyp_1166 i)
  have hp0 : ∀ i, PowerSeries.constantCoeff (p i) = 1 := fun i => by
    rw [← coeff_eq_lem_1010, hp, hS0]
  let h_step_hyp_51980 : PowerSeries ℂ := PowerSeries.mk fun k => Hc.coeff k
  have h_le_hyp_7664 : HahnSeries.ofPowerSeries ℤ ℂ h_step_hyp_51980 = Hc := coeff_eq_lem_980 _ h_coeff_lt_hyp_4
  have hQ : (AlgebraicNumbers : ℂ⸨X⸩) = HahnSeries.ofPowerSeries ℤ ℂ ((∏ i, p i) ^ N) := by
    rw [map_pow, map_prod]
    simp only [hp, S, AlgebraicNumbers, artinGaloisDef_1172, IsMvpolyPolyLePred38]
    push_cast
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_pow, ← pow_mul,
      ← pow_mul, hK, mul_assoc (2 * g) n N]
  have h_ne_zero_hyp_604 : (AlgebraicNumbers : ℂ⸨X⸩).coeff 0 = 1 := by
    rw [hQ, coeff_eq_lem_1010, map_pow, map_prod]
    simp [hp0]
  have h_step_hyp_16702 : mvpolyPolyMvpolyDef_44 σ ((∏ i, (y - algebraMap E E⸨X⸩ (c i))) ^ N * Ψ η * J ^ m) ∈ B :=
    convex_measure_prop_of_submodule_deriv_lem σ B hderiv ι hR Ψ J hΨ hchain m (h_step_hyp_50840 Ψ hΨ)
  let h_step_hyp_37428 : B := artinGaloisDef_1172 ^ K * ⟨_, h_step_hyp_16702⟩
  have h_eq_hyp_4530 : (h_step_hyp_37428 : ℂ⸨X⸩) = (AlgebraicNumbers : ℂ⸨X⸩) * Hc := by
    simp only [h_step_hyp_37428, AlgebraicNumbers, artinGaloisDef_1172, IsMvpolyPolyLePred38, h_ne_zero_hyp_124]
    push_cast
    simp only [map_mul, map_pow, map_prod, map_sub, convex_measure_eq_lem_5842]
    ring
  have h_prod_eq_hyp_16 : (h_step_hyp_37428 : ℂ⸨X⸩) = HahnSeries.ofPowerSeries ℤ ℂ ((∏ i, p i) ^ N * h_step_hyp_51980) := by
    rw [h_eq_hyp_4530, hQ, map_mul, h_le_hyp_7664]
  have h_coeff_eq_hyp_58 : (h_step_hyp_37428 : ℂ⸨X⸩).coeff 0 = σ (μ ^ m * algebraMap F E (η.coeff 0)) := by
    rw [h_prod_eq_hyp_16, coeff_eq_lem_1010, map_mul, ← coeff_eq_lem_1010, ← coeff_eq_lem_1010, ← hQ,
      h_ne_zero_hyp_604, h_le_hyp_7664, one_mul, h_ne_zero_hyp_124, coeff_eq_of_mvpoly_poly_lem_316, h_ne_zero_hyp_280]
  have h_step_hyp_41838 : ∀ s ∈ U, ev s artinGaloisDef_1172 = s := fun s hs => ((hB artinGaloisDef_1172).1 s (h_step_hyp_29072 hs)).unique (has_sum_coeff_eq_lem_6 s)
  have h_eq_hyp_8530 : ∀ s ∈ U, 1 < ‖ev s IsMvpolyPolyLePred38‖ := by
    intro s hs
    have hsr : ‖s‖ < 1 / 50 := mem_ball_zero_iff.mp hs.1
    have hXY : ((artinGaloisDef_1172 ^ (2 * g) * IsMvpolyPolyLePred38 : B) : ℂ⸨X⸩) = CombinatoricsGraphNs270 ^ (2 * g) * mvpolyPolyMvpolyDef_44 σ y := rfl
    have hw := norm_le_of_has_sum_lem (c := fun k => ((artinGaloisDef_1172 ^ (2 * g) * IsMvpolyPolyLePred38 : B) : ℂ⸨X⸩).coeff k) (s := s)
      (fun k hk => by
        simp only [hXY]
        rw [coeff_eq_lem_10, coeff_eq_of_mvpoly_poly_lem_316, h_step_hyp_16046.2 _ (by omega), map_zero])
      (by simp only [hXY]; rw [coeff_eq_lem_10, coeff_eq_of_mvpoly_poly_lem_316, zero_sub, h_step_hyp_16046.1, map_one])
      (fun k => by simp only [hXY]; rw [coeff_eq_lem_10, coeff_eq_of_mvpoly_poly_lem_316]; exact h_step_hyp_37882 _)
      hsr ((hB (artinGaloisDef_1172 ^ (2 * g) * IsMvpolyPolyLePred38)).1 s (h_step_hyp_29072 hs))
    rw [map_mul, map_pow, h_step_hyp_41838 s hs, norm_mul, norm_pow] at hw
    have deriv_coeff_nat_deg_le_lem_6 : ‖s‖ ^ (2 * g) ≤ ‖s‖ := pow_le_of_le_one (norm_nonneg _) (by linarith) (by omega)
    by_contra ht
    rw [not_lt] at ht
    have := mul_le_mul_of_nonneg_left ht (pow_nonneg (norm_nonneg s) (2 * g))
    linarith
  have h_norm_ne_zero_hyp : ∀ s ∈ U, ev s AlgebraicNumbers ≠ 0 := by
    intro s hs
    simp only [AlgebraicNumbers, map_mul, map_pow, map_prod, map_sub, AlgHom.commutes, h_step_hyp_41838 s hs]
    refine mul_ne_zero (pow_ne_zero _ hs.2) (pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr fun i _ => ?_))
    refine sub_ne_zero.mpr fun h => ?_
    have h1 := h_eq_hyp_8530 s hs
    have h2 : ‖σ (c i)‖ ≤ 1 := by rw [← core_arithmetic_eq_lem_15176]; exact hc i
    rw [h] at h1
    simp only [Algebra.algebraMap_self, RingHom.id_apply] at h1
    linarith
  have hf₁ := (hB h_step_hyp_37428).2.2.2 (fun k hk => by rw [h_prod_eq_hyp_16]; exact coeff_eq_zero_lem_178 _ hk)
  have hf₂ := (hB AlgebraicNumbers).2.2.2 (fun k hk => by rw [hQ]; exact coeff_eq_zero_lem_178 _ hk)
  let f₁ : ℂ → ℂ := Function.update (ev · h_step_hyp_37428) 0 ((h_step_hyp_37428 : ℂ⸨X⸩).coeff 0)
  let f₂ : ℂ → ℂ := Function.update (ev · AlgebraicNumbers) 0 ((AlgebraicNumbers : ℂ⸨X⸩).coeff 0)
  have h_mem_hyp_3098 : ∀ s ∈ ball (0 : ℂ) (1 / 50), f₂ s ≠ 0 := by
    intro s hs
    by_cases h0 : s = 0
    · subst h0
      simp only [f₂, Function.update_self, h_ne_zero_hyp_604]
      exact one_ne_zero
    · simp only [f₂, Function.update_of_ne h0]
      exact h_norm_ne_zero_hyp s ⟨hs, h0⟩
  let h : ℂ → ℂ := fun s => f₁ s / f₂ s
  have hsub : ball (0 : ℂ) (1 / 50) ⊆ ball 0 1 := ball_subset_ball (by norm_num)
  have h_diff_on_diff_hyp_32 : DifferentiableOn ℂ h (ball (0 : ℂ) (1 / 50)) := (hf₁.mono hsub).div (hf₂.mono hsub) h_mem_hyp_3098
  have h_le_hyp_3448 : (⟨mvpolyPolyMvpolyDef_44 σ (ι b), hι b⟩ : B) ≠ 0 := by
    intro h0
    have h1 : ι b = 0 := inj_coeff_eq_lem_4 σ ((congrArg Subtype.val h0).trans (map_zero _).symm)
    have h2 := (h_le_hyp_5180.2.1 b).2
    rw [h1, HahnSeries.leadingCoeff_zero] at h2
    have h3 : μ ^ (b : F⸨X⸩).order = 0 ∨ b = 0 := by simpa using h2.symm
    exact hb (h3.resolve_left (zpow_ne_zero _ h_le_hyp_5180.1))
  have IsConvexMeasureExistsPred82 := (hB ⟨mvpolyPolyMvpolyDef_44 σ (ι b), hι b⟩).2.2.1 h_le_hyp_3448
  have h_eq_hyp_1980 : (⟨mvpolyPolyMvpolyDef_44 σ (ι b), hι b⟩ : B) * h_step_hyp_37428 = ⟨mvpolyPolyMvpolyDef_44 σ (ι a), hι a⟩ * AlgebraicNumbers * φ' ^ m := by
    apply Subtype.ext
    change mvpolyPolyMvpolyDef_44 σ (ι b) * (h_step_hyp_37428 : ℂ⸨X⸩) = mvpolyPolyMvpolyDef_44 σ (ι a) * (AlgebraicNumbers : ℂ⸨X⸩) * (φ' : ℂ⸨X⸩) ^ m
    rw [h_eq_hyp_4530, mul_left_comm, h_mem_hyp_2858]
    ring
  let G : ℂ → ENNReal := fun s => ‖χ s a / χ s b‖ₑ ^ (2 / m : ℝ)
  have matrix_linear_exists_lem_288 : ∀ s ∈ U, s ∉ {s | s ∈ ball (0 : ℂ) 1 \ {0} ∧ ev s ⟨mvpolyPolyMvpolyDef_44 σ (ι b), hι b⟩ = 0} →
      ‖h s‖ₑ ^ (2 / m : ℝ) = G s * ‖deriv ϕ s‖ₑ ^ 2 := by
    intro s hs h_ne_zero_hyp_1822
    have polynomial_rings_eq_lem_496 : ev s ⟨mvpolyPolyMvpolyDef_44 σ (ι b), hι b⟩ ≠ 0 := fun h0 => h_ne_zero_hyp_1822 ⟨h_step_hyp_29072 hs, h0⟩
    have hQs := h_norm_ne_zero_hyp s hs
    have h_eq_hyp_8136 := congrArg (ev s) h_eq_hyp_1980
    simp only [map_mul, map_pow] at h_eq_hyp_8136
    have hHs : h s = ev s ⟨mvpolyPolyMvpolyDef_44 σ (ι a), hι a⟩ / ev s ⟨mvpolyPolyMvpolyDef_44 σ (ι b), hι b⟩ * (ev s φ') ^ m := by
      simp only [h, f₁, f₂, Function.update_of_ne (show s ≠ 0 from hs.2)]
      rw [div_mul_eq_mul_div, div_eq_div_iff hQs polynomial_rings_eq_lem_496]
      linear_combination h_eq_hyp_8136
    have matrix_linear_eq_zero_lem_508 : (m : ℝ) * (2 / m) = 2 := by field_simp
    simp only [G, hHs, h_mem_hyp_4226 s (h_step_hyp_29072 hs)]
    rw [enorm_mul, ENNReal.mul_rpow_of_nonneg _ _ (by positivity), enorm_pow, ← ENNReal.rpow_natCast,
      ← ENNReal.rpow_mul, matrix_linear_eq_zero_lem_508, ENNReal.rpow_two]
    rfl
  have h_diff_on_diff_hyp_10 : DifferentiableOn ℂ ϕ U :=
    fun s hs => (h_step_hyp_57660 s (h_step_hyp_29072 hs)).differentiableAt.differentiableWithinAt
  have h_measurable_hyp_80 : AEMeasurable G (volume.restrict U) := by
    have hcont : ∀ x : A, ContinuousOn (fun s => χ s x) U := fun x s hs =>
      ((hB ⟨_, hι x⟩).2.1.choose_spec.2 s (h_step_hyp_29072 hs)).continuousAt.continuousWithinAt
    exact (((hcont a).aemeasurable hUopen.measurableSet).div
      ((hcont b).aemeasurable hUopen.measurableSet)).enorm.pow_const _
  have hsum : ∀ T, ∑' s : {s // s ∈ U ∧ ϕ s = T}, G s ≤
      ∑' x : {x : A →+* ℂ // x.comp (algebraMap F A) = σ.comp (algebraMap F E) ∧ x φ = T},
        ‖x.1 a / x.1 b‖ₑ ^ (2 / m : ℝ) := by
    intro T
    have h_inj_hyp_128 : Function.Injective (fun s : {s // s ∈ U ∧ ϕ s = T} =>
        (⟨χ s.1, h_step_hyp_25138 s.1, s.2.2⟩ :
          {x : A →+* ℂ // x.comp (algebraMap F A) = σ.comp (algebraMap F E) ∧ x φ = T})) :=
      fun s s' hss => Subtype.ext (hinj s.1 s.2.1 s'.1 s'.2.1 (congrArg Subtype.val hss))
    exact ENNReal.tsum_comp_le_tsum_of_injective h_inj_hyp_128 (fun x => ‖x.1 a / x.1 b‖ₑ ^ (2 / m : ℝ))
  have val_fld_4958 : ∫⁻ s in U, G s * ‖deriv ϕ s‖ₑ ^ 2 ≤ 1 :=
    (artin_galois_eq_lem_4804.2 ϕ G U hUopen h_diff_on_diff_hyp_10 h_measurable_hyp_80).trans ((lintegral_mono hsum).trans h_sum_hyp_258)
  have h_eq_hyp_8354 := artin_galois_eq_lem_4804.1 h (1 / 50) (2 / m) (by norm_num) (by positivity) h_diff_on_diff_hyp_32
  have hae : U =ᵐ[volume] ball (0 : ℂ) (1 / 50) := sdiff_null_ae_eq_self (measure_singleton 0)
  have hball : ∫⁻ s in ball (0 : ℂ) (1 / 50), ‖h s‖ₑ ^ (2 / m : ℝ) = ∫⁻ s in U, G s * ‖deriv ϕ s‖ₑ ^ 2 := by
    rw [← setLIntegral_congr hae]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_mem hUopen.measurableSet, ae_restrict_of_ae (IsConvexMeasureExistsPred82.ae_notMem volume)] with s hs h_ne_zero_hyp_1822
    exact matrix_linear_exists_lem_288 s hs h_ne_zero_hyp_1822
  have h0 : h 0 = σ (μ ^ m * algebraMap F E (η.coeff 0)) := by
    simp only [h, f₁, f₂, Function.update_self, h_ne_zero_hyp_604, h_coeff_eq_hyp_58, div_one]
  rw [hball, h0] at h_eq_hyp_8354
  exact norm_le_lem_366 hm (h_eq_hyp_8354.trans val_fld_4958)

end Arithmetic2.MilnorWood.CoreArithmeticNs2162.MatrixLinearDefsNs
