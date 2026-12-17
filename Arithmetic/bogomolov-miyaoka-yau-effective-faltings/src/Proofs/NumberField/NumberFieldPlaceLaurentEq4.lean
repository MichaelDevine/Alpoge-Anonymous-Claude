import Proofs.General.AuxDefs35

noncomputable section

namespace aux_sym_5167.AuxNs2369



namespace AuxNs3208
open aux_sym_7962 CategoryTheory AlgebraicGeometry NumberField
open LaurentSeries (derivative)
open scoped LaurentSeries

section Series
variable {F : Type} [Field F]

theorem coeff_eq_of_laurent_lem (f : F⸨X⸩) (n : ℤ) :
    (derivative F f).coeff n = ((n + 1 : ℤ) : F) * f.coeff (n + 1) := by
  rw [LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_coeff, Ring.choose_one_right,
    zsmul_eq_mul]
  simp

theorem coeff_ne_zero_of_laurent_lem {w : F⸨X⸩} (hw : w ≠ 0) : w.coeff w.order ≠ 0 := by
  rw [← HahnSeries.leadingCoeff_eq]
  exact mt HahnSeries.leadingCoeff_eq_zero.1 hw

theorem eq_zero_of_laurent_coeff_lem_2 {w : F⸨X⸩} (hneg : ∀ n < 0, w.coeff n = 0) (h0 : w.coeff 0 ≠ 0) :
    w.order = 0 := by
  have hw : w ≠ 0 := fun h => h0 (by simp [h])
  refine le_antisymm (HahnSeries.order_le_of_coeff_ne_zero h0) ?_
  by_contra hlt
  exact coeff_ne_zero_of_laurent_lem hw (hneg _ (not_le.1 hlt))

theorem aux_lem_367 {g w : F⸨X⸩} (hw0 : w.order = 0) (hw : w ≠ 0) (hg : 0 ≤ g.order) :
    (∀ n < 0, (g * w).coeff n = 0) ∧ (g * w).coeff 0 = g.coeff 0 * w.coeff 0 := by
  by_cases hg0 : g = 0
  · subst hg0
    simp
  have h_step_26621 : (g * w).order = g.order := by rw [HahnSeries.order_mul hg0 hw, hw0, add_zero]
  refine ⟨fun n hn => HahnSeries.coeff_eq_zero_of_lt_order (by rw [h_step_26621]; omega), ?_⟩
  rcases hg.lt_or_eq with hlt | heq
  · rw [HahnSeries.coeff_eq_zero_of_lt_order (x := g) hlt,
      HahnSeries.coeff_eq_zero_of_lt_order (x := g * w) (by rw [h_step_26621]; exact hlt), zero_mul]
  · have := HahnSeries.coeff_mul_order_add_order g w
    rw [HahnSeries.leadingCoeff_eq, HahnSeries.leadingCoeff_eq, ← heq, hw0, add_zero] at this
    exact this

theorem aux_le_lem_2058 {g w : F⸨X⸩} (hw0 : w.order = 0) (hw : w ≠ 0)
    (hneg : ∀ n < 0, (g * w).coeff n = 0) (h0 : (g * w).coeff 0 ≠ 0) : 0 ≤ g.order := by
  have hg0 : g ≠ 0 := by
    rintro rfl
    simp at h0
  have h_step_26621 : (g * w).order = g.order := by rw [HahnSeries.order_mul hg0 hw, hw0, add_zero]
  by_contra hlt
  exact coeff_ne_zero_of_laurent_lem (mul_ne_zero hg0 hw) (by rw [h_step_26621]; exact hneg _ (not_le.1 hlt))

theorem coeff_ne_zero_of_laurent_lem_5 {f : F⸨X⸩} (hf : f.order = 1) (m : ℕ) :
    (derivative F f ^ m).order = 0 ∧ derivative F f ^ m ≠ 0 ∧
      (derivative F f ^ m).coeff 0 = f.coeff 1 ^ m ∧ f.coeff 1 ≠ 0 := by
  have aux_sym_706 : f ≠ 0 := by
    rintro rfl
    simp at hf
  have hc : f.coeff 1 ≠ 0 := by
    have := coeff_ne_zero_of_laurent_lem aux_sym_706
    rwa [hf] at this
  have hneg : ∀ n < 0, (derivative F f).coeff n = 0 := fun n hn => by
    rw [coeff_eq_of_laurent_lem, HahnSeries.coeff_eq_zero_of_lt_order (by rw [hf]; omega), mul_zero]
  have aux_sym_6653 : (derivative F f).coeff 0 = f.coeff 1 := by
    rw [coeff_eq_of_laurent_lem]
    simp
  have hu0 : (derivative F f).order = 0 := eq_zero_of_laurent_coeff_lem_2 hneg (by rw [aux_sym_6653]; exact hc)
  have hu : derivative F f ≠ 0 := fun h => hc (by rw [← aux_sym_6653, h]; simp)
  refine ⟨by rw [HahnSeries.order_pow, hu0, smul_zero], pow_ne_zero _ hu, ?_, hc⟩
  induction m with
  | zero => simp
  | succ k ih =>
    have hk : 0 ≤ (derivative F f ^ k).order := by rw [HahnSeries.order_pow, hu0, smul_zero]
    rw [pow_succ, (aux_lem_367 hu0 hu hk).2, ih, aux_sym_6653, pow_succ]

end Series

section AuxNs2209
variable {F : Type} [Field F]

theorem log_eq_of_place_lem_9 (v : InfinitePlace F) {a c : F} (ha : a ≠ 0) (hc : c ≠ 0) (m : ℕ) :
    Real.log (v (a * c ^ m)) = Real.log (v a) + m * Real.log (v c) := by
  rw [map_mul, map_pow, Real.log_mul (InfinitePlace.pos_iff.2 ha).ne'
    (pow_ne_zero _ (InfinitePlace.pos_iff.2 hc).ne'), Real.log_pow]

variable [NumberField F]

theorem log_eq_of_place_lem_7 (v : FinitePlace F) {a c : F} (ha : a ≠ 0) (hc : c ≠ 0) (m : ℕ) :
    Real.log (v (a * c ^ m)) = Real.log (v a) + m * Real.log (v c) := by
  rw [map_mul, map_pow, Real.log_mul (FinitePlace.pos_iff.2 ha).ne'
    (pow_ne_zero _ (FinitePlace.pos_iff.2 hc).ne'), Real.log_pow]

theorem place_log_eq_zero_lem_4 {c : F} (hc : c ≠ 0) :
    ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v c) +
      ∑ᶠ v : FinitePlace F, Real.log (v c) = 0 := by
  have h := NumberField.prod_abs_eq_one hc
  have h1 : ∀ w : InfinitePlace F, 0 < w c ^ w.mult :=
    fun w => pow_pos (InfinitePlace.pos_iff.2 hc) _
  have h2 : ∀ w : FinitePlace F, 0 < w c := fun w => FinitePlace.pos_iff.2 hc
  have hA : ∏ w : InfinitePlace F, w c ^ w.mult ≠ 0 := (Finset.prod_pos fun w _ => h1 w).ne'
  have hB : ∏ᶠ w : FinitePlace F, w c ≠ 0 := fun h0 => by
    rw [h0, mul_zero] at h
    exact zero_ne_one h
  have := congrArg Real.log h
  rw [Real.log_one, Real.log_mul hA hB, Real.log_prod (fun w _ => (h1 w).ne'),
    Real.log_finprod h2] at this
  simpa [Real.log_pow] using this

theorem place_iff_lem_3 {c : F} (hc : c ≠ 0) (m : ℕ) (a' : FinitePlace F → F) :
    {v : FinitePlace F | v (a' v * c ^ m) ≠ 1}.Finite ↔
      {v : FinitePlace F | v (a' v) ≠ 1}.Finite := by
  have hC : (Function.mulSupport fun v : FinitePlace F => v c).Finite :=
    FinitePlace.hasFiniteMulSupport hc
  constructor
  · intro hf
    refine (hf.union hC).subset fun v aux_sym_6589 => ?_
    by_contra hn
    simp only [Set.mem_union, Set.mem_ofPred_eq, Function.mem_mulSupport, not_or, not_not] at hn aux_sym_6589
    apply aux_sym_6589
    rw [← hn.1, map_mul, map_pow, hn.2, one_pow, mul_one]
  · intro hf
    refine (hf.union hC).subset fun v aux_sym_6589 => ?_
    by_contra hn
    simp only [Set.mem_union, Set.mem_ofPred_eq, Function.mem_mulSupport, not_or, not_not] at hn aux_sym_6589
    apply aux_sym_6589
    rw [map_mul, map_pow, hn.1, hn.2, one_pow, mul_one]

theorem sum_lem_243 {c : F} (hc : c ≠ 0) (m : ℕ) (a : InfinitePlace F → F)
    (a' : FinitePlace F → F) (ha : ∀ v, a v ≠ 0) (ha' : ∀ v, a' v ≠ 0)
    (hfin : {v : FinitePlace F | v (a' v) ≠ 1}.Finite) :
    ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (a v * c ^ m)) +
        ∑ᶠ v : FinitePlace F, Real.log (v (a' v * c ^ m)) =
      ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (a v)) +
        ∑ᶠ v : FinitePlace F, Real.log (v (a' v)) := by
  have hP := place_log_eq_zero_lem_4 hc
  simp only [log_eq_of_place_lem_9 _ (ha _) hc, log_eq_of_place_lem_7 _ (ha' _) hc]
  have hs1 : Function.HasFiniteSupport fun v : FinitePlace F => Real.log (v (a' v)) := by
    refine hfin.subset fun v aux_sym_6589 => ?_
    simp only [Function.mem_support] at aux_sym_6589
    simp only [Set.mem_ofPred_eq]
    intro h1
    rw [h1, Real.log_one] at aux_sym_6589
    exact aux_sym_6589 rfl
  have aux_sym_4074 : Function.HasFiniteSupport fun v : FinitePlace F => (m : ℝ) * Real.log (v c) := by
    refine (FinitePlace.hasFiniteMulSupport hc).subset fun v aux_sym_6589 => ?_
    simp only [Function.mem_support] at aux_sym_6589
    simp only [Function.mem_mulSupport]
    intro h1
    rw [h1, Real.log_one, mul_zero] at aux_sym_6589
    exact aux_sym_6589 rfl
  rw [finsum_add_distrib hs1 aux_sym_4074, ← mul_finsum]
  have hI : ∑ v : InfinitePlace F, (v.mult : ℝ) * (Real.log (v (a v)) + m * Real.log (v c)) =
      ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (a v)) +
        m * ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v c) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    ring
  rw [hI]
  linear_combination (m : ℝ) * hP

end AuxNs2209

section AuxStruct209
variable {F : Type} [Field F] {C : AuxNs2369 F}

theorem aux_iff_lem_407 (e : C.X ≃ {W : ValuationSubring C.field // Over F W})
    (he : ∀ x, (e x).1.toSubring = aux_sym_5398 x) {n : ℕ} (y : Fin n → C.X) (m : ℕ) :
    ∀ ω, ω ∈ C.submoduleIInfDef_2 (Set.range y) m ↔
      ∀ W ∉ Set.range fun i => (e (y i)).1, Over F W → ω ∈ pluriformsOn_2 F m (W : Set C.field) := by
  intro ω
  have h_step_10179 : ∀ x, (((e x).1 : ValuationSubring C.field) : Set C.field) =
      ((aux_sym_5398 x : Subring C.field) : Set C.field) := fun x => by
    rw [← he x]
    rfl
  simp only [submoduleIInfDef_2, Submodule.mem_iInf]
  constructor
  · intro h W hW hO
    have hx : e.symm ⟨W, hO⟩ ∉ Set.range y := by
      rintro ⟨i, hi⟩
      exact hW ⟨i, by simp only [hi, Equiv.apply_symm_apply]⟩
    have := h _ hx
    rwa [← h_step_10179, Equiv.apply_symm_apply] at this
  · intro h x hx
    have hW : (e x).1 ∉ Set.range fun i => (e (y i)).1 := by
      rintro ⟨i, hi⟩
      exact hx ⟨i, e.injective (Subtype.ext hi)⟩
    have := h _ hW (e x).2
    rwa [h_step_10179] at this

theorem aux_lt_lem_578 (e : C.X ≃ {W : ValuationSubring C.field // Over F W})
    (he : ∀ x, (e x).1.toSubring = aux_sym_5398 x) (x : C.X) {g : C.field}
    (h : AuxNs4283 x g) : (e x).1.valuation g < 1 := by
  obtain ⟨a, ha, rfl⟩ := h
  have hmem : ∀ z : C.field, z ∈ (e x).1 ↔ ∃ b, algebraMap _ C.field b = z := fun z => by
    change z ∈ (e x).1.toSubring ↔ _
    rw [he x]
    rfl
  have mem : algebraMap _ C.field a ∈ (e x).1 := (hmem _).2 ⟨a, rfl⟩
  refine ((e x).1.valuation_lt_one_iff ⟨_, mem⟩).1 ?_
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  rintro ⟨u, hu⟩
  obtain ⟨b, hb⟩ := (hmem _).1 ((u⁻¹ : ((e x).1)ˣ) : (e x).1).2
  have ha' := (IsLocalRing.mem_maximalIdeal a).1 ha
  apply ha'
  have hab : a * b = 1 := IsFractionRing.injective _ C.field ?_
  · exact ⟨⟨a, b, hab, by rw [mul_comm]; exact hab⟩, rfl⟩
  have h1 : (((⟨_, mem⟩ : (e x).1) * ((u⁻¹ : ((e x).1)ˣ) : (e x).1) : (e x).1) : C.field) = 1 := by
    rw [← hu, u.mul_inv]
    rfl
  rw [map_mul, map_one, hb]
  exact h1

end AuxStruct209

theorem aux_decl_21 (G : AuxStruct184) (h_step_24403 : numberFieldRingHomComplexDef_9) (h_step_7053 : ringHomComplexDef_25) (h_step_8232 : auxDef_9860)
    (h_step_32314 : algHomDef_57) (h_step_20385 : algHomCoeffDef_3) : numberFieldAlgHomDef_12 := by
  intro F _ _ C x j n m y χ h hx hm hχ
  have : PerfectField F := PerfectField.ofCharZero
  have h_step_36822 : auxDef_3164 F C.field := (G.words' F C).1
  obtain ⟨-, e, aux_sym_7719⟩ := G.aux_sym_9771 F C
  have he : ∀ x, (e x).1.toSubring = aux_sym_5398 x := fun x => (aux_sym_7719 x).1
  have hPx := h_step_20385 F C x j hx
  have aux_sym_6778 : ∀ t : C.field, (j t).order = 1 → Transcendental F t := by
    intro t ht halg
    obtain ⟨c, rfl⟩ := h_step_36822.2 t halg
    rw [AlgHom.commutes] at ht
    apply (coeff_ne_zero_of_laurent_lem_5 ht 0).2.2.2
    rw [HahnSeries.algebraMap_apply']
    simp
  let P : Fin n → ValuationSubring C.field := fun i => (e (y i).aux_decl_415).1
  have hPc : ∀ i, Over F (P i) ∧ ∀ f (c : regularOff_2 j), j f = c.1 →
      (P i).valuation (f - algebraMap F C.field (χ i c)) < 1 := fun i =>
    ⟨(e (y i).aux_decl_415).2, fun f c hf => aux_lt_lem_578 e he _ (hχ i f c hf)⟩
  have aux_sym_7039 := aux_iff_lem_407 e he (fun i => (y i).aux_decl_415) m
  constructor
  · intro hC η θ hη hθ hfin
    obtain ⟨t, ht⟩ := hx.1
    obtain ⟨hw0, hw, hwc, hc⟩ := coeff_ne_zero_of_laurent_lem_5 (F := F) ht m
    have h_step_36891 := aux_sym_6778 t ht
    have h_step_6502 := h_step_32314 F C.field h_step_36822 j t m ⟨t, ht⟩ h_step_36891 hm n χ P hPc
    have h_step_41995 := h_step_7053 F C.field h_step_36822 j t m ⟨t, ht⟩ h_step_36891 hm
    have h_step_54750 := h_step_8232 F C.field h_step_36822 j t m ⟨t, ht⟩ h_step_36891 hm
    choose s hs1 aux_sym_4074 using fun v => (h_step_6502 (η v)).1 (hη v).1
    choose s' h_step_28023 h_step_4906 using fun v => (h_step_6502 (θ v)).1 (hθ v).1
    have key : ∀ (g : C.field) (ζ : F⸨X⸩), ζ = j g * derivative F (j t) ^ m →
        (∀ k < 0, ζ.coeff k = 0) → ζ.coeff 0 ≠ 0 →
          0 ≤ (j g).order ∧ ζ.coeff 0 = (j g).coeff 0 * (j t).coeff 1 ^ m ∧ (j g).coeff 0 ≠ 0 := by
      intro g ζ hζ h1 h2
      subst hζ
      have hg := aux_le_lem_2058 hw0 hw h1 h2
      have h3 := (aux_lem_367 hw0 hw hg).2
      rw [hwc] at h3
      refine ⟨hg, h3, fun h0 => h2 (by rw [h3, h0, zero_mul])⟩
    have aux_sym_600 := fun v => key (s v) (η v) (hs1 v) (hη v).1.1 (hη v).2.1
    have h_step_23956 := fun v => key (s' v) (θ v) (h_step_28023 v) (hθ v).1.1 (hθ v).2.1
    have h_step_30417 : {v : FinitePlace F | v ((j (s' v)).coeff 0) ≠ 1}.Finite := by
      refine (place_iff_lem_3 hc m _).1 ?_
      simpa only [(h_step_23956 _).2.1] using hfin
    have hle := hC t s (fun v => (j (s v)).coeff 0) s' (fun v => (j (s' v)).coeff 0)
      ((hPx.1 t).2 ht)
      (fun v => ⟨⟨(aux_sym_7039 _).2 (aux_sym_4074 v), (hPx.2 _ _).2 ⟨(aux_sym_600 v).1, rfl⟩, (aux_sym_600 v).2.2⟩,
        fun σ hσ => by
          rw [h_step_24403]
          exact (h_step_41995 σ (s v)).1 (by rw [← hs1 v]; exact (hη v).2.2 σ hσ)⟩)
      (fun v => ⟨⟨(aux_sym_7039 _).2 (h_step_4906 v), (hPx.2 _ _).2 ⟨(h_step_23956 v).1, rfl⟩, (h_step_23956 v).2.2⟩,
        (h_step_54750 v.1 (s' v)).1 (by rw [← h_step_28023 v]; exact (hθ v).2.2)⟩) h_step_30417
    simp only [(aux_sym_600 _).2.1, (h_step_23956 _).2.1]
    rw [sum_lem_243 hc m _ _ (fun v => (aux_sym_600 v).2.2) (fun v => (h_step_23956 v).2.2) h_step_30417]
    exact hle
  · intro hP t s a s' a' ht hs hs' hfin
    have aux_sym_799 := (hPx.1 t).1 ht
    obtain ⟨hw0, hw, hwc, hc⟩ := coeff_ne_zero_of_laurent_lem_5 (F := F) aux_sym_799 m
    have h_step_36891 := aux_sym_6778 t aux_sym_799
    have h_step_6502 := h_step_32314 F C.field h_step_36822 j t m ⟨t, aux_sym_799⟩ h_step_36891 hm n χ P hPc
    have h_step_41995 := h_step_7053 F C.field h_step_36822 j t m ⟨t, aux_sym_799⟩ h_step_36891 hm
    have h_step_54750 := h_step_8232 F C.field h_step_36822 j t m ⟨t, aux_sym_799⟩ h_step_36891 hm
    have key : ∀ (g : C.field) (b : F), AuxNs4283 x.aux_decl_415 (g - algebraMap F _ b) →
        (j g * derivative F (j t) ^ m).coeff 0 = b * (j t).coeff 1 ^ m := by
      intro g b aux_sym_6589
      obtain ⟨h1, h2⟩ := (hPx.2 g b).1 aux_sym_6589
      rw [(aux_lem_367 hw0 hw h1).2, hwc, h2]
    have h_step_30417 : {v : FinitePlace F |
        v ((j (s' v) * derivative F (j t) ^ m).coeff 0) ≠ 1}.Finite := by
      simp only [key _ _ (hs' _).1.2.1]
      exact (place_iff_lem_3 hc m a').2 hfin
    have hle := hP (fun v => j (s v) * derivative F (j t) ^ m)
      (fun v => j (s' v) * derivative F (j t) ^ m)
      (fun v => ⟨(h_step_6502 _).2 ⟨s v, rfl, (aux_sym_7039 _).1 (hs v).1.1⟩,
        by rw [key _ _ (hs v).1.2.1]; exact mul_ne_zero (hs v).1.2.2 (pow_ne_zero _ hc),
        fun σ hσ => (h_step_41995 σ (s v)).2 (by rw [← h_step_24403]; exact (hs v).2 σ hσ)⟩)
      (fun v => ⟨(h_step_6502 _).2 ⟨s' v, rfl, (aux_sym_7039 _).1 (hs' v).1.1⟩,
        by rw [key _ _ (hs' v).1.2.1]; exact mul_ne_zero (hs' v).1.2.2 (pow_ne_zero _ hc),
        (h_step_54750 v.1 (s' v)).2 (hs' v).2⟩) h_step_30417
    simp only [key _ _ (hs _).1.2.1, key _ _ (hs' _).1.2.1] at hle
    rwa [sum_lem_243 hc m a a' (fun v => (hs v).1.2.2) (fun v => (hs' v).1.2.2) hfin] at hle

end AuxNs3208

theorem AuxNs3208 : auxDef_3348 := by
  intro G h_step_24403 _ h_step_7053 h_step_8232 h_step_32314 h_step_20385
  exact AuxNs3208.aux_decl_21 G h_step_24403 h_step_7053 h_step_8232 h_step_32314 h_step_20385

end aux_sym_5167.AuxNs2369
