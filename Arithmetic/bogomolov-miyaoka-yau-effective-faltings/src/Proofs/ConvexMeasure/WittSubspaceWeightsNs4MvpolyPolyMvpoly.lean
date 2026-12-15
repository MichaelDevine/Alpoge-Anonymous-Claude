import Proofs.WittSubspace.WittSubspaceWeightsNs4CoreArithmeticEchelon

noncomputable section

open NumberField MeasureTheory Metric
open scoped LaurentSeries

namespace Arithmetic2.MilnorWood.WittSubspaceWeightsNs4
open Genus Genus.PolynomialRingsNs50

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
    (hι : ∀ a : A, mvpolyPolyMvpolyDef_44 σ (ι a) ∈ B) (Ψ : F⸨X⸩ →+* E⸨X⸩) (J : E⸨X⸩) (hΨ : ∀ a : A, Ψ a.1 = ι a)
    (hchain : ∀ f, LaurentSeries.derivative E (Ψ f) = Ψ (LaurentSeries.derivative F f) * J) (m : ℕ)
    {η : F⸨X⸩} (hη : η ∈ Submodule.span A (Set.range fun a : Fin m → A => ∏ i, LaurentSeries.derivative F (a i).1)) :
    mvpolyPolyMvpolyDef_44 σ (Ψ η * J ^ m) ∈ B := by
  induction hη using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, rfl⟩ := hx
    have matrix_eq_zero_lem_168 : J ^ m = ∏ _i : Fin m, J := by simp
    rw [map_prod, matrix_eq_zero_lem_168, ← Finset.prod_mul_distrib, map_prod]
    refine prod_mem fun i _ => ?_
    rw [← hchain, hΨ, ← deriv_eq_lem_726]
    exact hderiv _ (hι _)
  | zero => simp
  | add x x' _ _ hx hx' =>
    rw [map_add, add_mul, map_add]
    exact B.add_mem hx hx'
  | smul r x _ hx =>
    have supp_deg_mem_lem : Ψ (r • x) * J ^ m = ι r * (Ψ x * J ^ m) := by
      rw [Subalgebra.smul_def, smul_eq_mul, map_mul, hΨ, mul_assoc]
    rw [supp_deg_mem_lem, map_mul]
    exact B.mul_mem (hι r) hx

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

theorem convex_measure_eq_lem_1144 : IsWittSubspaceEqPred350 := by
  intro pull convergent val_fld_708 artin_galois_eq_lem_4804 F E _ _ _ g m A σ ι μ η hg hm h_step_hyp_30238 hdisc matrix_linear_eq_lem_8968 h_sum_hyp_258
  obtain ⟨Ψ, J, y, z, hΨ, hchain, zmodDef_48, h_step_hyp_18170⟩ := pull F E g A (InfinitePlace.mk σ).1 ι μ hg h_step_hyp_30238 hdisc
  obtain ⟨B, ev, h_step_hyp_63396, h_step_hyp_20934, hB⟩ := convergent
  obtain ⟨φ, a, b, hb, hrel, h_sum_hyp_258⟩ := h_sum_hyp_258
  have h_step_hyp_40216 : IsWittSubspacePropPred28 (Algebra.adjoin E (Set.range ι)) {x | ‖σ x‖ ≤ 1} (2 * g) y z := by
    have core_arithmetic_eq_lem_15176 : {x | (InfinitePlace.mk σ).1 x ≤ 1} = {x | ‖σ x‖ ≤ 1} := by
      ext x
      exact Iff.of_eq (congrArg (· ≤ (1 : ℝ)) (InfinitePlace.apply σ x))
    exact core_arithmetic_eq_lem_15176 ▸ h_step_hyp_18170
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
    refine val_fld_708 (2 * g) (mvpolyPolyMvpolyDef_44 σ y) (mvpolyPolyMvpolyDef_44 σ z) s s' (ev s ⟨_, hR y h_step_hyp_40216.1⟩)
      (ev s ⟨_, hR z h_step_hyp_40216.2.1⟩) (convex_measure_mem_lem_312 σ h_step_hyp_40216.2.2.1) (convex_measure_mem_lem_312 σ h_step_hyp_40216.2.2.2.1)
      (fun n => h_step_hyp_40216.2.2.2.2.1 n) (fun n => h_step_hyp_40216.2.2.2.2.2.1 n) ?_
    intro t ht
    rcases ht with rfl | rfl
    · exact ⟨hs, (hB ⟨_, hR y h_step_hyp_40216.1⟩).1 t (h_step_hyp_29072 hs), (hB ⟨_, hR z h_step_hyp_40216.2.1⟩).1 t (h_step_hyp_29072 hs)⟩
    · refine ⟨hs', ?_, ?_⟩
      · rw [h_step_hyp_48690 y h_step_hyp_40216.1]
        exact (hB ⟨_, hR y h_step_hyp_40216.1⟩).1 t (h_step_hyp_29072 hs')
      · rw [h_step_hyp_48690 z h_step_hyp_40216.2.1]
        exact (hB ⟨_, hR z h_step_hyp_40216.2.1⟩).1 t (h_step_hyp_29072 hs')
  obtain ⟨φ', h_step_hyp_55940, h_step_hyp_57660⟩ := (hB ⟨mvpolyPolyMvpolyDef_44 σ (ι φ), hι φ⟩).2.1
  set ϕ : ℂ → ℂ := fun s => χ s φ with hϕ
  have h_mem_hyp_4226 : ∀ s ∈ ball (0 : ℂ) 1 \ {0}, deriv ϕ s = ev s φ' := fun s hs => (h_step_hyp_57660 s hs).deriv
  have hH : mvpolyPolyMvpolyDef_44 σ (Ψ η * J ^ m) ∈ B :=
    convex_measure_prop_of_submodule_deriv_lem σ B hderiv ι hι Ψ J hΨ hchain m matrix_linear_eq_lem_8968.2
  let H : B := ⟨_, hH⟩
  have h_eq_hyp_1980 : (⟨mvpolyPolyMvpolyDef_44 σ (ι b), hι b⟩ : B) * H = ⟨mvpolyPolyMvpolyDef_44 σ (ι a), hι a⟩ * φ' ^ m := by
    have mvpoly_poly_tot_deg_le_lem_206 : Ψ b.1 * (Ψ η * J ^ m) = Ψ a.1 * (Ψ (LaurentSeries.derivative F φ.1) * J) ^ m := by
      rw [← mul_assoc, ← map_mul, hrel, map_mul, map_pow, mul_pow, mul_assoc]
    apply Subtype.ext
    change mvpolyPolyMvpolyDef_44 σ (ι b) * mvpolyPolyMvpolyDef_44 σ (Ψ η * J ^ m) = mvpolyPolyMvpolyDef_44 σ (ι a) * (φ' : ℂ⸨X⸩) ^ m
    rw [h_step_hyp_55940, ← hΨ a, ← hΨ b, deriv_eq_lem_726, ← hΨ φ, hchain, ← map_pow, ← map_mul, ← map_mul, mvpoly_poly_tot_deg_le_lem_206]
  have h_le_hyp_3448 : (⟨mvpolyPolyMvpolyDef_44 σ (ι b), hι b⟩ : B) ≠ 0 := by
    intro h0
    have h1 : ι b = 0 := inj_coeff_eq_lem_4 σ ((congrArg Subtype.val h0).trans (map_zero _).symm)
    have h2 := (hdisc.2.1 b).2
    rw [h1, HahnSeries.leadingCoeff_zero] at h2
    have h3 : μ ^ (b : F⸨X⸩).order = 0 ∨ b = 0 := by simpa using h2.symm
    exact hb (h3.resolve_left (zpow_ne_zero _ hdisc.1))
  have IsConvexMeasureExistsPred82 := (hB ⟨mvpolyPolyMvpolyDef_44 σ (ι b), hι b⟩).2.2.1 h_le_hyp_3448
  obtain ⟨h_step_hyp_42526, h_ne_zero_hyp_280⟩ := zmodDef_48 m η matrix_linear_eq_lem_8968.1
  have h_diff_on_diff_hyp_32 := (hB H).2.2.2 (fun n hn => show σ _ = 0 by rw [h_step_hyp_42526 n hn, map_zero])
  let G : ℂ → ENNReal := fun s => ‖χ s a / χ s b‖ₑ ^ (2 / m : ℝ)
  let h : ℂ → ℂ := Function.update (fun s => ev s H) 0 ((H : ℂ⸨X⸩).coeff 0)
  have matrix_linear_exists_lem_288 : ∀ s ∈ U, s ∉ {s | s ∈ ball (0 : ℂ) 1 \ {0} ∧ ev s ⟨mvpolyPolyMvpolyDef_44 σ (ι b), hι b⟩ = 0} →
      ‖h s‖ₑ ^ (2 / m : ℝ) = G s * ‖deriv ϕ s‖ₑ ^ 2 := by
    intro s hs h_ne_zero_hyp_1822
    have polynomial_rings_eq_lem_496 : ev s ⟨mvpolyPolyMvpolyDef_44 σ (ι b), hι b⟩ ≠ 0 := fun h0 => h_ne_zero_hyp_1822 ⟨h_step_hyp_29072 hs, h0⟩
    have h_eq_hyp_8136 := congrArg (ev s) h_eq_hyp_1980
    simp only [map_mul, map_pow] at h_eq_hyp_8136
    have hHs : ev s H = ev s ⟨mvpolyPolyMvpolyDef_44 σ (ι a), hι a⟩ / ev s ⟨mvpolyPolyMvpolyDef_44 σ (ι b), hι b⟩ * (ev s φ') ^ m := by
      rw [div_mul_eq_mul_div, eq_div_iff polynomial_rings_eq_lem_496, mul_comm]
      exact h_eq_hyp_8136
    have matrix_linear_eq_zero_lem_508 : (m : ℝ) * (2 / m) = 2 := by field_simp
    simp only [h, G, Function.update_of_ne (show s ≠ 0 from hs.2), hHs, h_mem_hyp_4226 s (h_step_hyp_29072 hs)]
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
  have h_eq_hyp_8354 := artin_galois_eq_lem_4804.1 h (1 / 50) (2 / m) (by norm_num) (by positivity)
    (h_diff_on_diff_hyp_32.mono (ball_subset_ball (by norm_num)))
  have hae : U =ᵐ[volume] ball (0 : ℂ) (1 / 50) := sdiff_null_ae_eq_self (measure_singleton 0)
  have hball : ∫⁻ s in ball (0 : ℂ) (1 / 50), ‖h s‖ₑ ^ (2 / m : ℝ) = ∫⁻ s in U, G s * ‖deriv ϕ s‖ₑ ^ 2 := by
    rw [← setLIntegral_congr hae]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_mem hUopen.measurableSet, ae_restrict_of_ae (IsConvexMeasureExistsPred82.ae_notMem volume)] with s hs h_ne_zero_hyp_1822
    exact matrix_linear_exists_lem_288 s hs h_ne_zero_hyp_1822
  have h0 : h 0 = σ (μ ^ m * algebraMap F E (η.coeff 0)) := by
    simp only [h, Function.update_self]
    exact congrArg σ h_ne_zero_hyp_280
  rw [hball, h0] at h_eq_hyp_8354
  exact norm_le_lem_366 hm (h_eq_hyp_8354.trans val_fld_4958)

end Arithmetic2.MilnorWood.WittSubspaceWeightsNs4
