import Proofs.Measure.MeasurableMeasureIntegral42

noncomputable section

open NumberField MeasureTheory Metric
open scoped LaurentSeries

namespace aux_sym_5167.aux_sym_7962.AuxNs5246
open AuxNs3968 AuxNs3968.AuxNs204

variable {E : Type} [Field E]

private def aux_sym_1286 (σ : E →+* ℂ) : E⸨X⸩ →+* ℂ⸨X⸩ where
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

private lemma coeff_eq_lem_146 (σ : E →+* ℂ) (f : E⸨X⸩) (n : ℤ) : (aux_sym_1286 σ f).coeff n = σ (f.coeff n) := rfl

private lemma injective_of_ring_hom_complex_lem_5 (σ : E →+* ℂ) : Function.Injective (aux_sym_1286 σ) := by
  intro f f' h
  ext n
  exact σ.injective (by simpa [coeff_eq_lem_146] using congrArg (fun x : ℂ⸨X⸩ => x.coeff n) h)

private lemma laurent_alg_hom_eq_of_ring_hom_lem_5 (σ : E →+* ℂ) (e : E) :
    aux_sym_1286 σ (algebraMap E E⸨X⸩ e) = algebraMap ℂ ℂ⸨X⸩ (σ e) := by
  rw [LaurentSeries.algebraMap_apply, LaurentSeries.algebraMap_apply]
  ext n
  by_cases h : n = 0 <;> simp [h, HahnSeries.C_apply, coeff_eq_lem_146]

private lemma laurent_alg_hom_eq_lem_22 {F : Type} [Field F] [Algebra F E] (c : F) :
    algebraMap F E⸨X⸩ c = algebraMap E E⸨X⸩ (algebraMap F E c) := by
  rw [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply, HahnSeries.ofPowerSeries_C,
    LaurentSeries.algebraMap_apply]

private lemma laurent_complex_eq_of_ring_hom_lem (σ : E →+* ℂ) (f : E⸨X⸩) :
    LaurentSeries.derivative ℂ (aux_sym_1286 σ f) = aux_sym_1286 σ (LaurentSeries.derivative E f) := by
  ext n
  simp [LaurentSeries.derivative_apply, coeff_eq_lem_146]

private lemma of_laurent_ring_hom_lem_4 (σ : E →+* ℂ) {k : ℕ} {y : E⸨X⸩} (hy : AuxNs2916 k y) : AuxNs2916 k (aux_sym_1286 σ y) :=
  ⟨by simp [coeff_eq_lem_146, hy.1], fun n hn => by simp [coeff_eq_lem_146, hy.2 n hn]⟩

private lemma mem_of_laurent_ring_hom_lem_3 (σ : E →+* ℂ) (B : Subalgebra ℂ ℂ⸨X⸩) {S : Set E⸨X⸩}
    (hS : ∀ x ∈ S, aux_sym_1286 σ x ∈ B) {f : E⸨X⸩} (hf : f ∈ Algebra.adjoin E S) : aux_sym_1286 σ f ∈ B := by
  induction hf using Algebra.adjoin_induction with
  | mem x hx => exact hS x hx
  | algebraMap e => rw [laurent_alg_hom_eq_of_ring_hom_lem_5]; exact B.algebraMap_mem _
  | add x x' _ _ hx hx' => rw [map_add]; exact B.add_mem hx hx'
  | mul x x' _ _ hx hx' => rw [map_mul]; exact B.mul_mem hx hx'

private lemma mem_of_laurent_ring_hom_lem_2 (σ : E →+* ℂ) (B : Subalgebra ℂ ℂ⸨X⸩)
    (h_step_56138 : ∀ f, AuxNs381 {a | ‖a‖ ≤ 1} f → f ∈ B)
    (h_step_18518 : ∀ f, IsIntegral B f → (∃ c ∈ B, c ≠ 0 ∧ c * f ∈ B) → f ∈ B)
    {R : Subalgebra E E⸨X⸩} {k : ℕ} {y z : E⸨X⸩} (hp : aux_decl_732 R {a | ‖σ a‖ ≤ 1} k y z) {f : E⸨X⸩}
    (hf : f ∈ R) : aux_sym_1286 σ f ∈ B := by
  obtain ⟨-, -, -, -, h_step_4077, h_step_52143, hint⟩ := hp
  have hy : aux_sym_1286 σ y ∈ B := h_step_56138 _ fun n => h_step_4077 n
  have hz : aux_sym_1286 σ z ∈ B := h_step_56138 _ fun n => h_step_52143 n
  have h_step_17361 : ∀ x ∈ Algebra.adjoin E {y}, aux_sym_1286 σ x ∈ B := fun x hx =>
    mem_of_laurent_ring_hom_lem_3 σ B (fun x' hx' => by rw [Set.mem_singleton_iff.mp hx']; exact hy) hx
  have h_step_35759 : ∀ x ∈ Algebra.adjoin E {y, z}, aux_sym_1286 σ x ∈ B := fun x hx =>
    mem_of_laurent_ring_hom_lem_3 σ B (by rintro _ (rfl | rfl); exacts [hy, hz]) hx
  obtain ⟨hfi, c, hc, hc0, hcf⟩ := hint f hf
  refine h_step_18518 _ ?_ ⟨aux_sym_1286 σ c, h_step_17361 c hc,
    fun h0 => hc0 (injective_of_ring_hom_complex_lem_5 σ (h0.trans (map_zero _).symm)), by rw [← map_mul]; exact h_step_35759 _ hcf⟩
  exact IsIntegral.map_of_comp_eq
    (RingHom.codRestrict ((aux_sym_1286 σ).comp (Algebra.adjoin E {y}).val.toRingHom) B (fun x => h_step_17361 x.1 x.2))
    (aux_sym_1286 σ) (by ext x; rfl) hfi

private lemma eq_of_laurent_ring_hom_lem_11 (σ : E →+* ℂ) (B : Subalgebra ℂ ℂ⸨X⸩) (e e' : B →ₐ[ℂ] ℂ) {S : Set E⸨X⸩}
    (hmem : ∀ f ∈ Algebra.adjoin E S, aux_sym_1286 σ f ∈ B)
    (hS : ∀ (x : E⸨X⸩) (hx : x ∈ S), e ⟨aux_sym_1286 σ x, hmem x (Algebra.subset_adjoin hx)⟩ =
      e' ⟨aux_sym_1286 σ x, hmem x (Algebra.subset_adjoin hx)⟩)
    {f : E⸨X⸩} (hf : f ∈ Algebra.adjoin E S) : e ⟨aux_sym_1286 σ f, hmem f hf⟩ = e' ⟨aux_sym_1286 σ f, hmem f hf⟩ := by
  induction hf using Algebra.adjoin_induction with
  | mem x hx => exact hS x hx
  | algebraMap r =>
    have hr : (⟨aux_sym_1286 σ (algebraMap E E⸨X⸩ r), hmem _ (Subalgebra.algebraMap_mem _ r)⟩ : B) =
        algebraMap ℂ B (σ r) := Subtype.ext (laurent_alg_hom_eq_of_ring_hom_lem_5 σ r)
    rw [hr, AlgHom.commutes, AlgHom.commutes]
  | add x x' hx hx' ihx h_step_17818 =>
    have hsum : (⟨aux_sym_1286 σ (x + x'), hmem _ (add_mem hx hx')⟩ : B) =
        ⟨aux_sym_1286 σ x, hmem x hx⟩ + ⟨aux_sym_1286 σ x', hmem x' hx'⟩ := Subtype.ext (map_add _ _ _)
    rw [hsum, map_add, map_add, ihx, h_step_17818]
  | mul x x' hx hx' ihx h_step_17818 =>
    have aux_sym_8200 : (⟨aux_sym_1286 σ (x * x'), hmem _ (mul_mem hx hx')⟩ : B) =
        ⟨aux_sym_1286 σ x, hmem x hx⟩ * ⟨aux_sym_1286 σ x', hmem x' hx'⟩ := Subtype.ext (map_mul _ _ _)
    rw [aux_sym_8200, map_mul, map_mul, ihx, h_step_17818]

private lemma mem_of_laurent_submodule_lem {F : Type} [Field F] [Algebra F E] {A : Subalgebra F F⸨X⸩} (σ : E →+* ℂ)
    (B : Subalgebra ℂ ℂ⸨X⸩) (hderiv : ∀ f ∈ B, LaurentSeries.derivative ℂ f ∈ B) (ι : A →ₐ[F] E⸨X⸩)
    (hι : ∀ a : A, aux_sym_1286 σ (ι a) ∈ B) (Ψ : F⸨X⸩ →+* E⸨X⸩) (J : E⸨X⸩) (hΨ : ∀ a : A, Ψ a.1 = ι a)
    (hchain : ∀ f, LaurentSeries.derivative E (Ψ f) = Ψ (LaurentSeries.derivative F f) * J) (m : ℕ)
    {η : F⸨X⸩} (hη : η ∈ Submodule.span A (Set.range fun a : Fin m → A => ∏ i, LaurentSeries.derivative F (a i).1)) :
    aux_sym_1286 σ (Ψ η * J ^ m) ∈ B := by
  induction hη using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, rfl⟩ := hx
    have aux_sym_5952 : J ^ m = ∏ _i : Fin m, J := by simp
    rw [map_prod, aux_sym_5952, ← Finset.prod_mul_distrib, map_prod]
    refine prod_mem fun i _ => ?_
    rw [← hchain, hΨ, ← laurent_complex_eq_of_ring_hom_lem]
    exact hderiv _ (hι _)
  | zero => simp
  | add x x' _ _ hx hx' =>
    rw [map_add, add_mul, map_add]
    exact B.add_mem hx hx'
  | smul r x _ hx =>
    have aux_sym_2955 : Ψ (r • x) * J ^ m = ι r * (Ψ x * J ^ m) := by
      rw [Subalgebra.smul_def, smul_eq_mul, map_mul, hΨ, mul_assoc]
    rw [aux_sym_2955, map_mul]
    exact B.mul_mem (hι r) hx

private lemma norm_le_of_complex_ennreal_lem {c : ℂ} {m : ℕ} (hm : 0 < m)
    (h : ‖c‖ₑ ^ (2 / m : ℝ) * ENNReal.ofReal ((1 / 50 : ℝ) ^ 2) ≤ 1) : ‖c‖ ≤ 50 ^ m := by
  by_contra hle
  have hlt := not_le.mp hle
  have hpos : (0 : ℝ) < 2 / m := by positivity
  have aux_sym_3668 : (m : ℝ) * (2 / m) = 2 := by field_simp
  have key : (2500 : ℝ) < ‖c‖ ^ (2 / m : ℝ) := by
    have hlt' := Real.rpow_lt_rpow (by positivity) hlt hpos
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), aux_sym_3668] at hlt'
    norm_num at hlt'
    exact hlt'
  rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hpos.le,
    ← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_le_one] at h
  norm_num at h
  linarith

theorem aux_lem_4757 : auxDef_2957 := by
  intro pull convergent aux_sym_1484 aux_sym_5298 F E _ _ _ g m A σ ι μ η hg hm h_step_26686 hdisc aux_sym_7039 h_step_42243
  obtain ⟨Ψ, J, y, z, hΨ, hchain, aux_sym_1515, h_step_16059⟩ := pull F E g A (InfinitePlace.mk σ).1 ι μ hg h_step_26686 hdisc
  obtain ⟨B, ev, h_step_56138, h_step_18518, hB⟩ := convergent
  obtain ⟨φ, a, b, hb, hrel, h_step_42243⟩ := h_step_42243
  have h_step_35505 : aux_decl_732 (Algebra.adjoin E (Set.range ι)) {x | ‖σ x‖ ≤ 1} (2 * g) y z := by
    have aux_sym_6589 : {x | (InfinitePlace.mk σ).1 x ≤ 1} = {x | ‖σ x‖ ≤ 1} := by
      ext x
      exact Iff.of_eq (congrArg (· ≤ (1 : ℝ)) (InfinitePlace.apply σ x))
    exact aux_sym_6589 ▸ h_step_16059
  have hR : ∀ f ∈ Algebra.adjoin E (Set.range ι), aux_sym_1286 σ f ∈ B :=
    fun f hf => mem_of_laurent_ring_hom_lem_2 σ B h_step_56138 h_step_18518 h_step_35505 hf
  have hι : ∀ x : A, aux_sym_1286 σ (ι x) ∈ B := fun x => hR _ (Algebra.subset_adjoin ⟨x, rfl⟩)
  have hderiv : ∀ f ∈ B, LaurentSeries.derivative ℂ f ∈ B := by
    intro f hf
    obtain ⟨f', hf', -⟩ := (hB ⟨f, hf⟩).2.1
    exact hf' ▸ f'.2
  let χ : ℂ → A →+* ℂ := fun s =>
    (ev s : B →+* ℂ).comp (RingHom.codRestrict ((aux_sym_1286 σ).comp (ι : A →+* E⸨X⸩)) B hι)
  have hχ : ∀ s x, χ s x = ev s ⟨aux_sym_1286 σ (ι x), hι x⟩ := fun _ _ => rfl
  have h_step_22249 : ∀ s, (χ s).comp (algebraMap F A) = σ.comp (algebraMap F E) := by
    intro s
    ext c
    have : (⟨aux_sym_1286 σ (ι (algebraMap F A c)), hι _⟩ : B) = algebraMap ℂ B (σ (algebraMap F E c)) := by
      apply Subtype.ext
      change aux_sym_1286 σ (ι (algebraMap F A c)) = algebraMap ℂ ℂ⸨X⸩ (σ (algebraMap F E c))
      rw [AlgHom.commutes, laurent_alg_hom_eq_lem_22, laurent_alg_hom_eq_of_ring_hom_lem_5]
    show ev s ⟨aux_sym_1286 σ (ι (algebraMap F A c)), hι _⟩ = σ (algebraMap F E c)
    rw [this, AlgHom.commutes]
    rfl
  set U : Set ℂ := ball (0 : ℂ) (1 / 50) \ {0} with hU
  have hUopen : IsOpen U := isOpen_ball.sdiff isClosed_singleton
  have h_step_25699 : U ⊆ ball (0 : ℂ) 1 \ {0} :=
    Set.sdiff_subset_sdiff_left (ball_subset_ball (by norm_num))
  have hinj : ∀ s ∈ U, ∀ s' ∈ U, χ s = χ s' → s = s' := by
    intro s hs s' hs' hss
    have h_step_43093 : ∀ f (hf : f ∈ Algebra.adjoin E (Set.range ι)),
        ev s ⟨aux_sym_1286 σ f, hR f hf⟩ = ev s' ⟨aux_sym_1286 σ f, hR f hf⟩ := by
      intro f hf
      refine eq_of_laurent_ring_hom_lem_11 σ B (ev s) (ev s') hR ?_ hf
      rintro _ ⟨x, rfl⟩
      exact (hχ s x).symm.trans ((congrArg (fun χ' : A →+* ℂ => χ' x) hss).trans (hχ s' x))
    refine aux_sym_1484 (2 * g) (aux_sym_1286 σ y) (aux_sym_1286 σ z) s s' (ev s ⟨_, hR y h_step_35505.1⟩)
      (ev s ⟨_, hR z h_step_35505.2.1⟩) (of_laurent_ring_hom_lem_4 σ h_step_35505.2.2.1) (of_laurent_ring_hom_lem_4 σ h_step_35505.2.2.2.1)
      (fun n => h_step_35505.2.2.2.2.1 n) (fun n => h_step_35505.2.2.2.2.2.1 n) ?_
    intro t ht
    rcases ht with rfl | rfl
    · exact ⟨hs, (hB ⟨_, hR y h_step_35505.1⟩).1 t (h_step_25699 hs), (hB ⟨_, hR z h_step_35505.2.1⟩).1 t (h_step_25699 hs)⟩
    · refine ⟨hs', ?_, ?_⟩
      · rw [h_step_43093 y h_step_35505.1]
        exact (hB ⟨_, hR y h_step_35505.1⟩).1 t (h_step_25699 hs')
      · rw [h_step_43093 z h_step_35505.2.1]
        exact (hB ⟨_, hR z h_step_35505.2.1⟩).1 t (h_step_25699 hs')
  obtain ⟨φ', h_step_49539, h_step_51034⟩ := (hB ⟨aux_sym_1286 σ (ι φ), hι φ⟩).2.1
  set ϕ : ℂ → ℂ := fun s => χ s φ with hϕ
  have h_step_54508 : ∀ s ∈ ball (0 : ℂ) 1 \ {0}, deriv ϕ s = ev s φ' := fun s hs => (h_step_51034 s hs).deriv
  have hH : aux_sym_1286 σ (Ψ η * J ^ m) ∈ B :=
    mem_of_laurent_submodule_lem σ B hderiv ι hι Ψ J hΨ hchain m aux_sym_7039.2
  let H : B := ⟨_, hH⟩
  have h_step_11144 : (⟨aux_sym_1286 σ (ι b), hι b⟩ : B) * H = ⟨aux_sym_1286 σ (ι a), hι a⟩ * φ' ^ m := by
    have aux_sym_8200 : Ψ b.1 * (Ψ η * J ^ m) = Ψ a.1 * (Ψ (LaurentSeries.derivative F φ.1) * J) ^ m := by
      rw [← mul_assoc, ← map_mul, hrel, map_mul, map_pow, mul_pow, mul_assoc]
    apply Subtype.ext
    change aux_sym_1286 σ (ι b) * aux_sym_1286 σ (Ψ η * J ^ m) = aux_sym_1286 σ (ι a) * (φ' : ℂ⸨X⸩) ^ m
    rw [h_step_49539, ← hΨ a, ← hΨ b, laurent_complex_eq_of_ring_hom_lem, ← hΨ φ, hchain, ← map_pow, ← map_mul, ← map_mul, aux_sym_8200]
  have h_step_12549 : (⟨aux_sym_1286 σ (ι b), hι b⟩ : B) ≠ 0 := by
    intro h0
    have h1 : ι b = 0 := injective_of_ring_hom_complex_lem_5 σ ((congrArg Subtype.val h0).trans (map_zero _).symm)
    have h2 := (hdisc.2.1 b).2
    rw [h1, HahnSeries.leadingCoeff_zero] at h2
    have h3 : μ ^ (b : F⸨X⸩).order = 0 ∨ b = 0 := by simpa using h2.symm
    exact hb (h3.resolve_left (zpow_ne_zero _ hdisc.1))
  have aux_sym_5944 := (hB ⟨aux_sym_1286 σ (ι b), hι b⟩).2.2.1 h_step_12549
  obtain ⟨h_step_37544, h_step_8519⟩ := aux_sym_1515 m η aux_sym_7039.1
  have h_step_42160 := (hB H).2.2.2 (fun n hn => show σ _ = 0 by rw [h_step_37544 n hn, map_zero])
  let G : ℂ → ENNReal := fun s => ‖χ s a / χ s b‖ₑ ^ (2 / m : ℝ)
  let h : ℂ → ℂ := Function.update (fun s => ev s H) 0 ((H : ℂ⸨X⸩).coeff 0)
  have aux_sym_2202 : ∀ s ∈ U, s ∉ {s | s ∈ ball (0 : ℂ) 1 \ {0} ∧ ev s ⟨aux_sym_1286 σ (ι b), hι b⟩ = 0} →
      ‖h s‖ₑ ^ (2 / m : ℝ) = G s * ‖deriv ϕ s‖ₑ ^ 2 := by
    intro s hs h_step_48637
    have aux_sym_989 : ev s ⟨aux_sym_1286 σ (ι b), hι b⟩ ≠ 0 := fun h0 => h_step_48637 ⟨h_step_25699 hs, h0⟩
    have h_step_46689 := congrArg (ev s) h_step_11144
    simp only [map_mul, map_pow] at h_step_46689
    have hHs : ev s H = ev s ⟨aux_sym_1286 σ (ι a), hι a⟩ / ev s ⟨aux_sym_1286 σ (ι b), hι b⟩ * (ev s φ') ^ m := by
      rw [div_mul_eq_mul_div, eq_div_iff aux_sym_989, mul_comm]
      exact h_step_46689
    have aux_sym_3668 : (m : ℝ) * (2 / m) = 2 := by field_simp
    simp only [h, G, Function.update_of_ne (show s ≠ 0 from hs.2), hHs, h_step_54508 s (h_step_25699 hs)]
    rw [enorm_mul, ENNReal.mul_rpow_of_nonneg _ _ (by positivity), enorm_pow, ← ENNReal.rpow_natCast,
      ← ENNReal.rpow_mul, aux_sym_3668, ENNReal.rpow_two]
    rfl
  have h_step_15565 : DifferentiableOn ℂ ϕ U :=
    fun s hs => (h_step_51034 s (h_step_25699 hs)).differentiableAt.differentiableWithinAt
  have h_step_36864 : AEMeasurable G (volume.restrict U) := by
    have hcont : ∀ x : A, ContinuousOn (fun s => χ s x) U := fun x s hs =>
      ((hB ⟨_, hι x⟩).2.1.choose_spec.2 s (h_step_25699 hs)).continuousAt.continuousWithinAt
    exact (((hcont a).aemeasurable hUopen.measurableSet).div
      ((hcont b).aemeasurable hUopen.measurableSet)).enorm.pow_const _
  have hsum : ∀ T, ∑' s : {s // s ∈ U ∧ ϕ s = T}, G s ≤
      ∑' x : {x : A →+* ℂ // x.comp (algebraMap F A) = σ.comp (algebraMap F E) ∧ x φ = T},
        ‖x.1 a / x.1 b‖ₑ ^ (2 / m : ℝ) := by
    intro T
    have h_step_21209 : Function.Injective (fun s : {s // s ∈ U ∧ ϕ s = T} =>
        (⟨χ s.1, h_step_22249 s.1, s.2.2⟩ :
          {x : A →+* ℂ // x.comp (algebraMap F A) = σ.comp (algebraMap F E) ∧ x φ = T})) :=
      fun s s' hss => Subtype.ext (hinj s.1 s.2.1 s'.1 s'.2.1 (congrArg Subtype.val hss))
    exact ENNReal.tsum_comp_le_tsum_of_injective h_step_21209 (fun x => ‖x.1 a / x.1 b‖ₑ ^ (2 / m : ℝ))
  have aux_sym_8118 : ∫⁻ s in U, G s * ‖deriv ϕ s‖ₑ ^ 2 ≤ 1 :=
    (aux_sym_5298.2 ϕ G U hUopen h_step_15565 h_step_36864).trans ((lintegral_mono hsum).trans h_step_42243)
  have h_step_47938 := aux_sym_5298.1 h (1 / 50) (2 / m) (by norm_num) (by positivity)
    (h_step_42160.mono (ball_subset_ball (by norm_num)))
  have hae : U =ᵐ[volume] ball (0 : ℂ) (1 / 50) := sdiff_null_ae_eq_self (measure_singleton 0)
  have hball : ∫⁻ s in ball (0 : ℂ) (1 / 50), ‖h s‖ₑ ^ (2 / m : ℝ) = ∫⁻ s in U, G s * ‖deriv ϕ s‖ₑ ^ 2 := by
    rw [← setLIntegral_congr hae]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_mem hUopen.measurableSet, ae_restrict_of_ae (aux_sym_5944.ae_notMem volume)] with s hs h_step_48637
    exact aux_sym_2202 s hs h_step_48637
  have h0 : h 0 = σ (μ ^ m * algebraMap F E (η.coeff 0)) := by
    simp only [h, Function.update_self]
    exact congrArg σ h_step_8519
  rw [hball, h0] at h_step_47938
  exact norm_le_of_complex_ennreal_lem hm (h_step_47938.trans aux_sym_8118)

end aux_sym_5167.aux_sym_7962.AuxNs5246
