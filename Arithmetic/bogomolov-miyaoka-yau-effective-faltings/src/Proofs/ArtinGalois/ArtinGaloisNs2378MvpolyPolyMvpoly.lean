import Proofs.WittSubspace.ArtinGaloisNs2378SchemesCurves8
import Proofs.MatrixLinear.MatrixLinearNs128MatrixLinearEq

noncomputable section
namespace Arithmetic2.SmoothCurve.ArtinGaloisNs2378
open MilnorWood NumberField IntermediateField
open Genus (CoreArithmeticEchelonNs2 ConvexMeasureNs78)
open WittSubspaceWeightsNs4 (CoreArithmeticEchelonNs IsWittSubspacePropPred28)
open WittSubspaceWeightsNs4.MatrixLinearNs128
open LaurentSeries (derivative)
open scoped LaurentSeries

section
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


private lemma coeff_eq_zero_lem_346 (σ : E →+* ℂ) (f : E⸨X⸩) : (mvpolyPolyMvpolyDef_44 σ f).order = f.order := by
  by_cases hf : f = 0
  · subst hf; simp
  refine (matrix_linear_eq_of_coeff_lem_12 ?_ fun m hm => ?_).1
  · rw [coeff_eq_of_mvpoly_poly_lem_316, map_ne_zero]
    rw [← HahnSeries.leadingCoeff_eq]
    exact mt HahnSeries.leadingCoeff_eq_zero.1 hf
  · rw [coeff_eq_of_mvpoly_poly_lem_316, HahnSeries.coeff_eq_zero_of_lt_order hm, map_zero]

end

private lemma artin_galois_le_lem_2878 {F : Type} [Field F] {A : Subalgebra F F⸨X⸩} (hA : ∀ f ∈ A, f.order ≤ 0)
    (ρ : F →+* ℂ) (Φ : F⸨X⸩ →+* ℂ⸨X⸩) (hc : ∀ c, Φ (algebraMap F _ c) = algebraMap ℂ _ (ρ c))
    (ho : ∀ a ∈ A, (Φ a).order = a.order) {f : ℂ⸨X⸩} (hf : f ∈ Algebra.adjoin ℂ (Φ '' A)) : f.order ≤ 0 := by
  set V := Submodule.span ℂ ((fun k => Φ (matrixLinearDef_878 A k)) '' {k | IsMatrixLinearExistsPred26 A k}) with hV
  have h1 : ∀ a ∈ A, Φ a ∈ V := by
    intro a ha
    have := submodule_abs_mem_lem_52 hA ha
    clear ha
    induction this using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨k, hk, rfl⟩ := hx
      exact Submodule.subset_span ⟨k, hk, rfl⟩
    | zero => simp
    | add x y _ _ hx hy => rw [map_add]; exact V.add_mem hx hy
    | smul c x _ hx =>
      rw [polynomial_rings_eq_lem_646, map_mul, hc, ← polynomial_rings_eq_lem_646]
      exact V.smul_mem _ hx
  have h2 : ∀ v ∈ V, f * v ∈ V := by
    induction hf using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨a, ha, rfl⟩ := hx
      intro v core_arithmetic_eq_lem_15176
      induction core_arithmetic_eq_lem_15176 using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨k, hk, rfl⟩ := hx
        rw [← map_mul]
        exact h1 _ (A.mul_mem ha (matrix_linear_mem_lem_652 A k))
      | zero => simp
      | add x y _ _ hx hy => rw [mul_add]; exact V.add_mem hx hy
      | smul c x _ hx =>
        rw [polynomial_rings_eq_lem_646, mul_left_comm, ← polynomial_rings_eq_lem_646]
        exact V.smul_mem _ hx
    | algebraMap c =>
      intro v core_arithmetic_eq_lem_15176
      rw [← polynomial_rings_eq_lem_646]
      exact V.smul_mem _ core_arithmetic_eq_lem_15176
    | add x y _ _ hx hy => intro v core_arithmetic_eq_lem_15176; rw [add_mul]; exact V.add_mem (hx v core_arithmetic_eq_lem_15176) (hy v core_arithmetic_eq_lem_15176)
    | mul x y _ _ hx hy => intro v core_arithmetic_eq_lem_15176; rw [mul_assoc]; exact hx _ (hy v core_arithmetic_eq_lem_15176)
  have h3 : f ∈ V := by simpa using h2 _ (h1 1 A.one_mem)
  by_cases core_arithmetic_eq_zero_lem_46 : f = 0
  · simp [core_arithmetic_eq_zero_lem_46]
  obtain ⟨l, hl, rfl⟩ := (Finsupp.mem_span_image_iff_linearCombination ℂ).1 h3
  have coeff_ne_zero_of_val_lem : l ≠ 0 := by rintro rfl; exact core_arithmetic_eq_zero_lem_46 (by simp)
  have hs : l.support.Nonempty := Finsupp.support_nonempty_iff.2 coeff_ne_zero_of_val_lem
  have hb : ∀ k ∈ l.support, Φ (matrixLinearDef_878 A k) ≠ 0 ∧ (Φ (matrixLinearDef_878 A k)).order = -k := fun k hk => by
    have hm := matrix_linear_ne_zero_lem_670 (matrix_linear_prop_lem_2290 (hl hk))
    exact ⟨(map_ne_zero Φ).2 hm.1, (ho _ (matrix_linear_mem_lem_652 A k)).trans hm.2⟩
  rw [(matrix_linear_eq_of_supp_lem_28 _ l hb (l.support.max'_mem hs) (fun k hk => l.support.le_max' k hk)).1]
  omega

theorem artin_galois_eq_lem_938 : MatrixLinearNs846 := by
  intro hG pull convergent clear core_arithmetic_eq_lem_24118 g m M N hg
  obtain ⟨c, hc1, hc⟩ := core_arithmetic_eq_lem_24118 (2 * g) m M N (by omega)
  refine ⟨c, hc1, ?_⟩
  intro F K _ _ _ _ h_mem_hyp_2840 E _ _ j n matrix_linear_nonempty_lem_12 σ ι μ s τ hτ h_step_hyp_30238 hdisc mvpoly_poly_log_height_exists_lem_14 h_eq_hyp_1204
  have hgen := ((hG.val_fld_2050 F K).1 _).2 ⟨h_mem_hyp_2840, rfl⟩
  obtain ⟨hA, -⟩ := hG.prime_abs_eq_lem F K _ j hgen ⟨τ, hτ⟩
  obtain ⟨-, -, hfr⟩ := hG.card_le_of_prime_lem_16 F K _ j hgen ⟨τ, hτ⟩
  have core_arithmetic_eq_lem_15176 : ∀ x, (InfinitePlace.mk σ).1 x = ‖σ x‖ := fun x => InfinitePlace.apply σ x
  obtain ⟨h_le_hyp_5180, y, a, e, h_step_hyp_16046, h_step_hyp_4652, ha, h_step_hyp_50840⟩ := clear F E g n m _ matrix_linear_nonempty_lem_12 (InfinitePlace.mk σ).1 ι μ _ hdisc mvpoly_poly_log_height_exists_lem_14
  obtain ⟨Ψ, J, y₀, z₀, hΨ, hchain, zmodDef_48, h_step_hyp_18170⟩ := pull F E g _ (InfinitePlace.mk σ).1 ι μ hg h_step_hyp_30238 h_le_hyp_5180
  obtain ⟨B, ev, hconv⟩ := witt_subspace_exists_lem_14 convergent
  obtain ⟨h_step_hyp_63396, h_step_hyp_20934, hB⟩ := id hconv
  have h_closed_hyp_32 : {x | (InfinitePlace.mk σ).1 x ≤ 1} = {x | ‖σ x‖ ≤ 1} := by
    ext x
    exact Iff.of_eq (congrArg (· ≤ (1 : ℝ)) (core_arithmetic_eq_lem_15176 x))
  rw [h_closed_hyp_32] at h_step_hyp_18170 h_step_hyp_4652
  have hR : ∀ f ∈ Algebra.adjoin E (Set.range ι), mvpolyPolyMvpolyDef_44 σ f ∈ B :=
    fun f hf => convex_measure_mem_of_norm_abs_lem σ B h_step_hyp_63396 h_step_hyp_20934 h_step_hyp_18170 hf
  have hderiv : ∀ f ∈ B, LaurentSeries.derivative ℂ f ∈ B := by
    intro f hf
    obtain ⟨f', hf', -⟩ := (hB ⟨f, hf⟩).2.1
    exact hf' ▸ f'.2
  let Φ : F⸨X⸩ →+* ℂ⸨X⸩ := (mvpolyPolyMvpolyDef_44 σ).comp Ψ
  let Θ : K →+* ℂ⸨X⸩ := Φ.comp (j : K →+* F⸨X⸩)
  have hΘ : ∀ f, Θ f = mvpolyPolyMvpolyDef_44 σ (Ψ (j f)) := fun _ => rfl
  have h_cont_hyp_42 : ∀ c, Φ (algebraMap F _ c) = algebraMap ℂ _ (σ.comp (algebraMap F E) c) := by
    intro c
    have := hΨ (algebraMap F _ c)
    rw [AlgHom.commutes, witt_subspace_eq_lem_2454] at this
    change mvpolyPolyMvpolyDef_44 σ (Ψ (algebraMap F _ c)) = _
    rw [show Ψ (algebraMap F _ c) = _ from this, convex_measure_eq_lem_5842]
    rfl
  have hη : Θ s * derivative ℂ (Θ τ) ^ m = mvpolyPolyMvpolyDef_44 σ (Ψ (j s * derivative F (j τ) ^ m) * J ^ m) := by
    rw [hΘ, hΘ, deriv_eq_lem_726, hchain]
    simp only [map_mul, map_pow, mul_pow, mul_assoc]
  obtain ⟨h_step_hyp_42526, h_ne_zero_hyp_280⟩ := zmodDef_48 m _ mvpoly_poly_log_height_exists_lem_14.1
  have h_step_hyp_61398 : Transcendental F τ := by
    intro halg
    obtain ⟨b, rfl⟩ := h_mem_hyp_2840.2 τ halg
    have := h_step_hyp_30238.1 _ ((regularOff j).algebraMap_mem b)
    rw [AlgHom.commutes] at hτ
    omega
  have hU : ∀ {k : ℕ} {w : E⸨X⸩}, CoreArithmeticEchelonNs2 k w → ConvexMeasureNs78 {x | ‖σ x‖ ≤ 1} w → CombinatoricsGraphNs746 k (mvpolyPolyMvpolyDef_44 σ w) :=
    fun h1 h2 => ⟨convex_measure_mem_lem_312 σ h1, fun n => h2 n⟩
  have key := hc F K h_mem_hyp_2840 B ev (σ.comp (algebraMap F E)) Θ (mvpolyPolyMvpolyDef_44 σ y₀) (mvpolyPolyMvpolyDef_44 σ z₀) s τ hconv
    (RingHom.ext fun b => by
      change Φ (j (algebraMap F K b)) = _
      rw [AlgHom.commutes, h_cont_hyp_42]; rfl)
    (hU h_step_hyp_18170.2.2.1 h_step_hyp_18170.2.2.2.2.1) (hU h_step_hyp_18170.2.2.2.1 h_step_hyp_18170.2.2.2.2.2.1) ?_ ?_ h_step_hyp_61398 ?_ h_eq_hyp_1204
  · rwa [hη, coeff_eq_of_mvpoly_poly_lem_316, h_ne_zero_hyp_280] at key
  · intro f hf
    refine artin_galois_le_lem_2878 h_step_hyp_30238.1 _ Φ h_cont_hyp_42 (fun a ha => ?_) (Algebra.adjoin_le ?_ hf)
    · change (mvpolyPolyMvpolyDef_44 σ (Ψ a)).order = _
      rw [coeff_eq_zero_lem_346, hΨ ⟨a, ha⟩, (h_le_hyp_5180.2.1 _).1]
    · have h : ∀ w ∈ Algebra.adjoin E (Set.range ι), mvpolyPolyMvpolyDef_44 σ w ∈ Algebra.adjoin ℂ (Φ '' regularOff j) :=
        fun w hw => convex_measure_mem_lem_432 σ _ (by
          rintro _ ⟨b, rfl⟩
          exact Algebra.subset_adjoin ⟨b.1, b.2, congrArg (mvpolyPolyMvpolyDef_44 σ) (hΨ b)⟩) hw
      rintro _ (rfl | rfl)
      exacts [h _ h_step_hyp_18170.1, h _ h_step_hyp_18170.2.1]
  · apply le_antisymm
    · have hyz : ∀ w ∈ Algebra.adjoin E {y₀, z₀}, mvpolyPolyMvpolyDef_44 σ w ∈ ℂ⟮mvpolyPolyMvpolyDef_44 σ y₀, mvpolyPolyMvpolyDef_44 σ z₀⟯ :=
        fun w hw => convex_measure_mem_lem_432 σ (ℂ⟮mvpolyPolyMvpolyDef_44 σ y₀, mvpolyPolyMvpolyDef_44 σ z₀⟯).toSubalgebra (by
          rintro _ (rfl | rfl)
          exacts [subset_adjoin ℂ _ (Or.inl rfl), subset_adjoin ℂ _ (Or.inr rfl)]) hw
      have hoff : ∀ f, j f ∈ regularOff j → Θ f ∈ ℂ⟮mvpolyPolyMvpolyDef_44 σ y₀, mvpolyPolyMvpolyDef_44 σ z₀⟯ := by
        intro f hf
        obtain ⟨-, d, hd, core_arithmetic_exists_lem_828, artin_galois_eq_lem_6832⟩ := h_step_hyp_18170.2.2.2.2.2.2 (ι ⟨_, hf⟩) (Algebra.subset_adjoin ⟨_, rfl⟩)
        have h1 := hyz _ artin_galois_eq_lem_6832
        have h2 := hyz d (Algebra.adjoin_mono (by simp) hd)
        have h3 : Θ f = mvpolyPolyMvpolyDef_44 σ (d * ι ⟨_, hf⟩) / mvpolyPolyMvpolyDef_44 σ d := by
          rw [map_mul, mul_div_cancel_left₀ _ ((map_ne_zero _).2 core_arithmetic_exists_lem_828), ← hΨ, hΘ]
        rw [h3]
        exact div_mem h1 h2
      rw [adjoin_le_iff]
      rintro _ ⟨f, rfl⟩
      obtain ⟨d, core_arithmetic_exists_lem_828, hd, artin_galois_eq_lem_6832⟩ := hfr f
      have h3 : Θ f = Θ (d * f) / Θ d := by
        rw [map_mul, mul_div_cancel_left₀ _ ((map_ne_zero _).2 core_arithmetic_exists_lem_828)]
      rw [h3]
      exact div_mem (hoff _ ((hA _).2 ⟨_, artin_galois_eq_lem_6832, rfl⟩)) (hoff _ ((hA _).2 ⟨_, hd, rfl⟩))
    · have h : ∀ w ∈ Algebra.adjoin E (Set.range ι), mvpolyPolyMvpolyDef_44 σ w ∈ adjoin ℂ (Set.range Θ) :=
        fun w hw => convex_measure_mem_lem_432 σ (adjoin ℂ (Set.range Θ)).toSubalgebra (by
          rintro _ ⟨b, rfl⟩
          obtain ⟨f, -, hf⟩ := (hA b.1).1 b.2
          exact subset_adjoin ℂ _ ⟨f, by rw [hΘ, hf, hΨ]⟩) hw
      rw [adjoin_le_iff]
      rintro _ (rfl | rfl)
      exacts [h _ h_step_hyp_18170.1, h _ h_step_hyp_18170.2.1]
  · rw [hη]
    refine ⟨fun k hk => by rw [coeff_eq_of_mvpoly_poly_lem_316, h_step_hyp_42526 k hk, map_zero], mvpolyPolyMvpolyDef_44 σ y, n, e, fun i => σ (a i),
      hU h_step_hyp_16046 h_step_hyp_4652, fun i => core_arithmetic_eq_lem_15176 (a i) ▸ ha i, ?_⟩
    have := convex_measure_prop_of_submodule_deriv_lem σ B hderiv ι hR Ψ J hΨ hchain m (h_step_hyp_50840 Ψ hΨ)
    simpa only [map_mul, map_pow, map_prod, map_sub, convex_measure_eq_lem_5842, mul_assoc] using this

end Arithmetic2.SmoothCurve.ArtinGaloisNs2378
