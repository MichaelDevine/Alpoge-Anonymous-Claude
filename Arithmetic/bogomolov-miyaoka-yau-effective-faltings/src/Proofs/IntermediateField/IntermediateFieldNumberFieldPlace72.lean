import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace34
import Proofs.PowerSeries.PowerSeriesLaurentSubmoduleEq3

noncomputable section
namespace aux_sym_5167.AuxNs2369.AuxNs5212
open aux_sym_7962 NumberField IntermediateField
open AuxNs3968 (AuxNs2916 AuxNs381)
open AuxNs5246 (AuxNs923 aux_decl_732)
open AuxNs5246.PowerSeriesLaurentNs
open LaurentSeries (derivative)
open scoped LaurentSeries

section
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

private lemma mem_of_laurent_submodule_lem {F : Type} [Field F] [Algebra F E] {A : Subalgebra F F⸨X⸩} (σ : E →+* ℂ)
    (B : Subalgebra ℂ ℂ⸨X⸩) (hderiv : ∀ f ∈ B, LaurentSeries.derivative ℂ f ∈ B) (ι : A →ₐ[F] E⸨X⸩)
    (hR : ∀ f ∈ Algebra.adjoin E (Set.range ι), aux_sym_1286 σ f ∈ B) (Ψ : F⸨X⸩ →+* E⸨X⸩) (J : E⸨X⸩)
    (hΨ : ∀ a : A, Ψ a.1 = ι a)
    (hchain : ∀ f, LaurentSeries.derivative E (Ψ f) = Ψ (LaurentSeries.derivative F f) * J) (m : ℕ) {x : E⸨X⸩}
    (hx : x ∈ Submodule.span (Algebra.adjoin E (Set.range ι))
      (Set.range fun a : Fin m → A => ∏ i, Ψ (LaurentSeries.derivative F (a i).1))) :
    aux_sym_1286 σ (x * J ^ m) ∈ B := by
  have hι : ∀ a : A, aux_sym_1286 σ (ι a) ∈ B := fun a => hR _ (Algebra.subset_adjoin ⟨a, rfl⟩)
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, rfl⟩ := hx
    have aux_sym_5952 : J ^ m = ∏ _i : Fin m, J := by simp
    rw [aux_sym_5952, ← Finset.prod_mul_distrib, map_prod]
    refine prod_mem fun i _ => ?_
    rw [← hchain, hΨ, ← laurent_complex_eq_of_ring_hom_lem]
    exact hderiv _ (hι _)
  | zero => simp
  | add x x' _ _ hx hx' =>
    rw [add_mul, map_add]
    exact B.add_mem hx hx'
  | smul r x _ hx =>
    rw [Subalgebra.smul_def, smul_eq_mul, mul_assoc, map_mul]
    exact B.mul_mem (hR r r.2) hx


private lemma eq_of_laurent_ring_hom_lem_23 (σ : E →+* ℂ) (f : E⸨X⸩) : (aux_sym_1286 σ f).order = f.order := by
  by_cases hf : f = 0
  · subst hf; simp
  refine (of_laurent_coeff_lem_4 ?_ fun m hm => ?_).1
  · rw [coeff_eq_lem_146, map_ne_zero]
    rw [← HahnSeries.leadingCoeff_eq]
    exact mt HahnSeries.leadingCoeff_eq_zero.1 hf
  · rw [coeff_eq_lem_146, HahnSeries.coeff_eq_zero_of_lt_order hm, map_zero]

end

private lemma le_of_laurent_ring_hom_lem {F : Type} [Field F] {A : Subalgebra F F⸨X⸩} (hA : ∀ f ∈ A, f.order ≤ 0)
    (ρ : F →+* ℂ) (Φ : F⸨X⸩ →+* ℂ⸨X⸩) (hc : ∀ c, Φ (algebraMap F _ c) = algebraMap ℂ _ (ρ c))
    (ho : ∀ a ∈ A, (Φ a).order = a.order) {f : ℂ⸨X⸩} (hf : f ∈ Algebra.adjoin ℂ (Φ '' A)) : f.order ≤ 0 := by
  set V := Submodule.span ℂ ((fun k => Φ (laurentSubalgebraDef_3 A k)) '' {k | laurentSubalgebraDef_2 A k}) with hV
  have h1 : ∀ a ∈ A, Φ a ∈ V := by
    intro a ha
    have := submodule_mem_of_laurent_subalgebra_lem hA ha
    clear ha
    induction this using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨k, hk, rfl⟩ := hx
      exact Submodule.subset_span ⟨k, hk, rfl⟩
    | zero => simp
    | add x y _ _ hx hy => rw [map_add]; exact V.add_mem hx hy
    | smul c x _ hx =>
      rw [laurent_alg_hom_eq_lem_5, map_mul, hc, ← laurent_alg_hom_eq_lem_5]
      exact V.smul_mem _ hx
  have h2 : ∀ v ∈ V, f * v ∈ V := by
    induction hf using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨a, ha, rfl⟩ := hx
      intro v aux_sym_6589
      induction aux_sym_6589 using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨k, hk, rfl⟩ := hx
        rw [← map_mul]
        exact h1 _ (A.mul_mem ha (mem_of_laurent_subalgebra_lem_3 A k))
      | zero => simp
      | add x y _ _ hx hy => rw [mul_add]; exact V.add_mem hx hy
      | smul c x _ hx =>
        rw [laurent_alg_hom_eq_lem_5, mul_left_comm, ← laurent_alg_hom_eq_lem_5]
        exact V.smul_mem _ hx
    | algebraMap c =>
      intro v aux_sym_6589
      rw [← laurent_alg_hom_eq_lem_5]
      exact V.smul_mem _ aux_sym_6589
    | add x y _ _ hx hy => intro v aux_sym_6589; rw [add_mul]; exact V.add_mem (hx v aux_sym_6589) (hy v aux_sym_6589)
    | mul x y _ _ hx hy => intro v aux_sym_6589; rw [mul_assoc]; exact hx _ (hy v aux_sym_6589)
  have h3 : f ∈ V := by simpa using h2 _ (h1 1 A.one_mem)
  by_cases aux_sym_706 : f = 0
  · simp [aux_sym_706]
  obtain ⟨l, hl, rfl⟩ := (Finsupp.mem_span_image_iff_linearCombination ℂ).1 h3
  have aux_sym_8036 : l ≠ 0 := by rintro rfl; exact aux_sym_706 (by simp)
  have hs : l.support.Nonempty := Finsupp.support_nonempty_iff.2 aux_sym_8036
  have hb : ∀ k ∈ l.support, Φ (laurentSubalgebraDef_3 A k) ≠ 0 ∧ (Φ (laurentSubalgebraDef_3 A k)).order = -k := fun k hk => by
    have hm := ne_zero_of_laurent_lem_4 (of_laurent_subalgebra_lem_6 (hl hk))
    exact ⟨(map_ne_zero Φ).2 hm.1, (ho _ (mem_of_laurent_subalgebra_lem_3 A k)).trans hm.2⟩
  rw [(finsupp_eq_of_laurent_lem _ l hb (l.support.max'_mem hs) (fun k hk => l.support.le_max' k hk)).1]
  omega

theorem aux_lem_3133 : AuxNs2128 := by
  intro hG pull convergent clear aux_sym_10313 g m M N hg
  obtain ⟨c, hc1, hc⟩ := aux_sym_10313 (2 * g) m M N (by omega)
  refine ⟨c, hc1, ?_⟩
  intro F K _ _ _ _ h_step_36822 E _ _ j n aux_sym_8060 σ ι μ s τ hτ h_step_26686 hdisc aux_sym_10215 h_step_6903
  have hgen := ((hG.aux_sym_3531 F K).1 _).2 ⟨h_step_36822, rfl⟩
  obtain ⟨hA, -⟩ := hG.aux_sym_2113 F K _ j hgen ⟨τ, hτ⟩
  obtain ⟨-, -, hfr⟩ := hG.aux_sym_7455 F K _ j hgen ⟨τ, hτ⟩
  have aux_sym_6589 : ∀ x, (InfinitePlace.mk σ).1 x = ‖σ x‖ := fun x => InfinitePlace.apply σ x
  obtain ⟨h_step_18584, y, a, e, h_step_14162, h_step_4077, ha, h_step_45022⟩ := clear F E g n m _ aux_sym_8060 (InfinitePlace.mk σ).1 ι μ _ hdisc aux_sym_10215
  obtain ⟨Ψ, J, y₀, z₀, hΨ, hchain, aux_sym_1515, h_step_16059⟩ := pull F E g _ (InfinitePlace.mk σ).1 ι μ hg h_step_26686 h_step_18584
  obtain ⟨B, ev, hconv⟩ := aux_exists_lem_19 convergent
  obtain ⟨h_step_56138, h_step_18518, hB⟩ := id hconv
  have h_step_10179 : {x | (InfinitePlace.mk σ).1 x ≤ 1} = {x | ‖σ x‖ ≤ 1} := by
    ext x
    exact Iff.of_eq (congrArg (· ≤ (1 : ℝ)) (aux_sym_6589 x))
  rw [h_step_10179] at h_step_16059 h_step_4077
  have hR : ∀ f ∈ Algebra.adjoin E (Set.range ι), aux_sym_1286 σ f ∈ B :=
    fun f hf => mem_of_laurent_ring_hom_lem_2 σ B h_step_56138 h_step_18518 h_step_16059 hf
  have hderiv : ∀ f ∈ B, LaurentSeries.derivative ℂ f ∈ B := by
    intro f hf
    obtain ⟨f', hf', -⟩ := (hB ⟨f, hf⟩).2.1
    exact hf' ▸ f'.2
  let Φ : F⸨X⸩ →+* ℂ⸨X⸩ := (aux_sym_1286 σ).comp Ψ
  let Θ : K →+* ℂ⸨X⸩ := Φ.comp (j : K →+* F⸨X⸩)
  have hΘ : ∀ f, Θ f = aux_sym_1286 σ (Ψ (j f)) := fun _ => rfl
  have h_step_7858 : ∀ c, Φ (algebraMap F _ c) = algebraMap ℂ _ (σ.comp (algebraMap F E) c) := by
    intro c
    have := hΨ (algebraMap F _ c)
    rw [AlgHom.commutes, laurent_alg_hom_eq_lem_22] at this
    change aux_sym_1286 σ (Ψ (algebraMap F _ c)) = _
    rw [show Ψ (algebraMap F _ c) = _ from this, laurent_alg_hom_eq_of_ring_hom_lem_5]
    rfl
  have hη : Θ s * derivative ℂ (Θ τ) ^ m = aux_sym_1286 σ (Ψ (j s * derivative F (j τ) ^ m) * J ^ m) := by
    rw [hΘ, hΘ, laurent_complex_eq_of_ring_hom_lem, hchain]
    simp only [map_mul, map_pow, mul_pow, mul_assoc]
  obtain ⟨h_step_37544, h_step_8519⟩ := aux_sym_1515 m _ aux_sym_10215.1
  have h_step_54331 : Transcendental F τ := by
    intro halg
    obtain ⟨b, rfl⟩ := h_step_36822.2 τ halg
    have := h_step_26686.1 _ ((regularOff_2 j).algebraMap_mem b)
    rw [AlgHom.commutes] at hτ
    omega
  have hU : ∀ {k : ℕ} {w : E⸨X⸩}, AuxNs2916 k w → AuxNs381 {x | ‖σ x‖ ≤ 1} w → AuxNs4705 k (aux_sym_1286 σ w) :=
    fun h1 h2 => ⟨of_laurent_ring_hom_lem_4 σ h1, fun n => h2 n⟩
  have key := hc F K h_step_36822 B ev (σ.comp (algebraMap F E)) Θ (aux_sym_1286 σ y₀) (aux_sym_1286 σ z₀) s τ hconv
    (RingHom.ext fun b => by
      change Φ (j (algebraMap F K b)) = _
      rw [AlgHom.commutes, h_step_7858]; rfl)
    (hU h_step_16059.2.2.1 h_step_16059.2.2.2.2.1) (hU h_step_16059.2.2.2.1 h_step_16059.2.2.2.2.2.1) ?_ ?_ h_step_54331 ?_ h_step_6903
  · rwa [hη, coeff_eq_lem_146, h_step_8519] at key
  · intro f hf
    refine le_of_laurent_ring_hom_lem h_step_26686.1 _ Φ h_step_7858 (fun a ha => ?_) (Algebra.adjoin_le ?_ hf)
    · change (aux_sym_1286 σ (Ψ a)).order = _
      rw [eq_of_laurent_ring_hom_lem_23, hΨ ⟨a, ha⟩, (h_step_18584.2.1 _).1]
    · have h : ∀ w ∈ Algebra.adjoin E (Set.range ι), aux_sym_1286 σ w ∈ Algebra.adjoin ℂ (Φ '' regularOff_2 j) :=
        fun w hw => mem_of_laurent_ring_hom_lem_3 σ _ (by
          rintro _ ⟨b, rfl⟩
          exact Algebra.subset_adjoin ⟨b.1, b.2, congrArg (aux_sym_1286 σ) (hΨ b)⟩) hw
      rintro _ (rfl | rfl)
      exacts [h _ h_step_16059.1, h _ h_step_16059.2.1]
  · apply le_antisymm
    · have hyz : ∀ w ∈ Algebra.adjoin E {y₀, z₀}, aux_sym_1286 σ w ∈ ℂ⟮aux_sym_1286 σ y₀, aux_sym_1286 σ z₀⟯ :=
        fun w hw => mem_of_laurent_ring_hom_lem_3 σ (ℂ⟮aux_sym_1286 σ y₀, aux_sym_1286 σ z₀⟯).toSubalgebra (by
          rintro _ (rfl | rfl)
          exacts [subset_adjoin ℂ _ (Or.inl rfl), subset_adjoin ℂ _ (Or.inr rfl)]) hw
      have hoff : ∀ f, j f ∈ regularOff_2 j → Θ f ∈ ℂ⟮aux_sym_1286 σ y₀, aux_sym_1286 σ z₀⟯ := by
        intro f hf
        obtain ⟨-, d, hd, aux_sym_6653, aux_sym_7270⟩ := h_step_16059.2.2.2.2.2.2 (ι ⟨_, hf⟩) (Algebra.subset_adjoin ⟨_, rfl⟩)
        have h1 := hyz _ aux_sym_7270
        have h2 := hyz d (Algebra.adjoin_mono (by simp) hd)
        have h3 : Θ f = aux_sym_1286 σ (d * ι ⟨_, hf⟩) / aux_sym_1286 σ d := by
          rw [map_mul, mul_div_cancel_left₀ _ ((map_ne_zero _).2 aux_sym_6653), ← hΨ, hΘ]
        rw [h3]
        exact div_mem h1 h2
      rw [adjoin_le_iff]
      rintro _ ⟨f, rfl⟩
      obtain ⟨d, aux_sym_6653, hd, aux_sym_7270⟩ := hfr f
      have h3 : Θ f = Θ (d * f) / Θ d := by
        rw [map_mul, mul_div_cancel_left₀ _ ((map_ne_zero _).2 aux_sym_6653)]
      rw [h3]
      exact div_mem (hoff _ ((hA _).2 ⟨_, aux_sym_7270, rfl⟩)) (hoff _ ((hA _).2 ⟨_, hd, rfl⟩))
    · have h : ∀ w ∈ Algebra.adjoin E (Set.range ι), aux_sym_1286 σ w ∈ adjoin ℂ (Set.range Θ) :=
        fun w hw => mem_of_laurent_ring_hom_lem_3 σ (adjoin ℂ (Set.range Θ)).toSubalgebra (by
          rintro _ ⟨b, rfl⟩
          obtain ⟨f, -, hf⟩ := (hA b.1).1 b.2
          exact subset_adjoin ℂ _ ⟨f, by rw [hΘ, hf, hΨ]⟩) hw
      rw [adjoin_le_iff]
      rintro _ (rfl | rfl)
      exacts [h _ h_step_16059.1, h _ h_step_16059.2.1]
  · rw [hη]
    refine ⟨fun k hk => by rw [coeff_eq_lem_146, h_step_37544 k hk, map_zero], aux_sym_1286 σ y, n, e, fun i => σ (a i),
      hU h_step_14162 h_step_4077, fun i => aux_sym_6589 (a i) ▸ ha i, ?_⟩
    have := mem_of_laurent_submodule_lem σ B hderiv ι hR Ψ J hΨ hchain m (h_step_45022 Ψ hΨ)
    simpa only [map_mul, map_pow, map_prod, map_sub, laurent_alg_hom_eq_of_ring_hom_lem_5, mul_assoc] using this

end aux_sym_5167.AuxNs2369.AuxNs5212
