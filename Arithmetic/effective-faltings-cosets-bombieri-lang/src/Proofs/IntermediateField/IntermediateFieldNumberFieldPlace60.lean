module
public import Proofs.NumberField.NumberFieldMvpolyFinrankLe39
public import Proofs.IntermediateField.IntermediateFieldMvpolyLinIndepMem3
public import Proofs.NumberField.NumberFieldPlaceMvpolyEq20
public import Proofs.NumberField.NumberFieldPlaceFinrankLe51

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294
namespace AuxNs6073
open NumberField Module MvPolynomial aux_sym_5167.V AuxNs5171

variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : AuxNs3590 ρ}
  {K : Type} [Field K] [Algebra k K]

def numberFieldPlaceMvpolyDef_37 (ξ : Fin (r + 1) → K) (b : Fin (r + 1)) {ι' : Type} (τ : ι' → MvPolynomial (Fin (r + 1)) k) :
    ∀ (F : Type) [Field F] [NumberField F], AuxStruct13 K F → ℝ → Prop :=
  fun F _ _ z t => ∃ T : Finset (FinitePlace F), (∀ w ∈ T, ∀ l, w (z.val (ξ l / ξ b)) ≤ 1) ∧
    t = ∑ w ∈ T, -Real.log (⨆ i, w (z.val (aeval (fun l => ξ l / ξ b) (τ i))))

private theorem log_le_lem_280 {x c : ℝ} (hx : 0 ≤ x) (hxc : x ≤ c) (hc : 1 ≤ c) :
    0 ≤ -Real.log x + Real.log c := by
  rcases hx.eq_or_lt with h | h
  · rw [← h, Real.log_zero]
    linarith [Real.log_nonneg hc]
  · linarith [Real.log_le_log h hxc]

private theorem log_le_lem_63 {ν ν' c : ℝ} (hν : 0 ≤ ν) (hνν' : ν ≤ ν') (h : ν' ≤ c * ν) (hc : 1 ≤ c) :
    -Real.log ν ≤ -Real.log ν' + Real.log c := by
  rcases hν.eq_or_lt with h0 | hpos
  · rw [← h0] at h hνν' ⊢
    have : ν' = 0 := le_antisymm (by simpa using h) hνν'
    rw [this, Real.log_zero]
    linarith [Real.log_nonneg hc]
  · have h_step_12388 : 0 < ν' := hpos.trans_le hνν'
    have := Real.log_le_log h_step_12388 h
    rw [Real.log_mul (by linarith) hpos.ne'] at this
    linarith

private theorem log_le_lem_198 {ν h_step_42437 h_step_14802 c : ℝ} (hν : 0 ≤ ν) (hf : ν ≤ h_step_42437) (hg : ν ≤ h_step_14802)
    (hfg : h_step_42437 * h_step_14802 ≤ c * ν) (hfc : h_step_42437 ≤ c) (aux_sym_8786 : h_step_14802 ≤ c) (hc : 1 ≤ c) :
    -Real.log ν ≤ -Real.log h_step_42437 + -Real.log h_step_14802 + Real.log c := by
  rcases hν.eq_or_lt with h0 | hpos
  · rw [← h0] at hf hg hfg ⊢
    have h_step_51736 : h_step_42437 * h_step_14802 = 0 := le_antisymm (by simpa using hfg) (mul_nonneg hf hg)
    rw [Real.log_zero]
    rcases mul_eq_zero.1 h_step_51736 with h | h
    · rw [h, Real.log_zero]
      linarith [log_le_lem_280 hg aux_sym_8786 hc]
    · rw [h, Real.log_zero]
      linarith [log_le_lem_280 hf hfc hc]
  · have h1 := Real.log_le_log (mul_pos (hpos.trans_le hf) (hpos.trans_le hg)) hfg
    rw [Real.log_mul (hpos.trans_le hf).ne' (hpos.trans_le hg).ne', Real.log_mul (by linarith) hpos.ne'] at h1
    linarith

private theorem i_sup_eq_of_option_lem {ι' : Type} [Finite ι'] (h : Option ι' → ℝ) (h0 : ∀ o, 0 ≤ h o) :
    ⨆ o, h o = max (h none) (⨆ i, h (some i)) := by
  apply le_antisymm
  · refine ciSup_le fun o => ?_
    cases o with
    | none => exact le_max_left _ _
    | some i => exact (le_ciSup (f := fun i => h (some i)) (Set.finite_range _).bddAbove i).trans (le_max_right _ _)
  · exact max_le (le_ciSup (Set.finite_range h).bddAbove none)
      (Real.iSup_le (fun i => le_ciSup (Set.finite_range h).bddAbove (some i)) (Real.iSup_nonneg fun o => h0 o))

theorem number_field_place_le_of_mvpoly_lem [NumberField k] (S : Finset (MvPolynomial (Fin (r + 1)) k)) :
    ∃ R : ℕ, 0 < R ∧ ∀ (F : Type) [Field F] [NumberField F] (χ : k →+* F) (w : FinitePlace F),
      ∀ p ∈ S, ∀ m, w ((R : F) * χ (p.coeff m)) ≤ 1 := by
  classical
  obtain ⟨R, hR, h⟩ := number_field_place_le_of_finset_lem_2 (S.biUnion fun p => p.support.image p.coeff)
  refine ⟨R, hR, fun F _ _ χ w p hp m => ?_⟩
  by_cases hm : m ∈ p.support
  · exact h F χ w _ (Finset.mem_biUnion.2 ⟨p, hp, Finset.mem_image.2 ⟨m, hm, rfl⟩⟩)
  · rw [MvPolynomial.notMem_support_iff.1 hm, map_zero, mul_zero, map_zero]
    exact zero_le_one

private theorem aeval_i_sup_le_of_number_field_lem {F : Type} [Field F] [NumberField F] {z : AuxStruct13 K F}
    (hk : ∀ c : k, algebraMap k K c ∈ z.A) {y : Fin (r + 1) → K} (hy : ∀ l, y l ∈ z.A) (w : FinitePlace F)
    (R : ℕ) {ι' : Type} [Fintype ι'] (a τ : ι' → MvPolynomial (Fin (r + 1)) k)
    (ha : ∀ i m, w ((R : F) * aux_sym_10811 z hk ((a i).coeff m)) ≤ 1) (hw : ∀ l, w (z.val (y l)) ≤ 1) :
    w (R : F) * w (∑ i, z.val (aeval y (a i)) * z.val (aeval y (τ i))) ≤ ⨆ i, w (z.val (aeval y (τ i))) := by
  rw [← map_mul, Finset.mul_sum]
  refine AuxNs2516.sum_le_of_place_finset_lem_3 w _ _ (Real.iSup_nonneg fun i => apply_nonneg w _) fun i _ => ?_
  rw [← mul_assoc, map_mul, map_mul]
  have h1 := aeval_le_of_number_field_place_lem hk hy w R (a i) (ha i) hw
  have h2 : w (z.val (aeval y (τ i))) ≤ ⨆ i, w (z.val (aeval y (τ i))) :=
    le_ciSup (f := fun i => w (z.val (aeval y (τ i)))) (Set.finite_range _).bddAbove i
  calc w (R : F) * w (z.val (aeval y (a i))) * w (z.val (aeval y (τ i)))
      ≤ 1 * w (z.val (aeval y (τ i))) := mul_le_mul_of_nonneg_right h1 (apply_nonneg w _)
    _ ≤ _ := by rw [one_mul]; exact h2

private theorem option_aeval_of_number_field_lem {F : Type} [Field F] [NumberField F] (z : AuxStruct13 K F) (y : Fin (r + 1) → K)
    (w : FinitePlace F) {ι' : Type} [Finite ι'] (f : MvPolynomial (Fin (r + 1)) k)
    (τ : ι' → MvPolynomial (Fin (r + 1)) k) :
    ⨆ q : Option ι', w (z.val (aeval y (q.elim f τ))) =
      max (w (z.val (aeval y f))) (⨆ i, w (z.val (aeval y (τ i)))) :=
  i_sup_eq_of_option_lem (fun q => w (z.val (aeval y (q.elim f τ)))) fun _ => apply_nonneg w _

private theorem aux_le_lem_8948 {A B n c : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hn : 0 ≤ n) (h_step_30459 : A ≤ c)
    (hBc : B ≤ c) (hnc : n ≤ c) (hAB : A * B ≤ c * n) : max A n * max B n ≤ c * n := by
  rcases le_total A n with h | h <;> rcases le_total B n with h' | h'
  · rw [max_eq_right h, max_eq_right h']
    nlinarith
  · rw [max_eq_right h, max_eq_left h']
    nlinarith
  · rw [max_eq_left h, max_eq_right h']
    nlinarith
  · rw [max_eq_left h, max_eq_left h']
    exact hAB

private theorem eq_of_derivation_lem_593 (D₁ D₂ : Derivation k K K) {A B : K} (hB : B ≠ 0) :
    D₁ A * D₂ B - D₂ A * D₁ B = B * (D₁ (A / B) * D₂ B - D₂ (A / B) * D₁ B) := by
  rw [Derivation.leibniz_div, Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp
  ring

private theorem le_of_place_lem_71 {F : Type} [Field F] [NumberField F] (w : FinitePlace F) (x y : F) :
    w (x - y) ≤ max (w x) (w y) := by
  rw [sub_eq_add_neg]
  exact (FinitePlace.add_le w x (-y)).trans (by rw [map_neg_eq_map])

private theorem aux_eq_lem_12051 {F : Type} [Field F] [NumberField F] (w : FinitePlace F) {U : F} (hU : w U < 1) :
    w (1 + U) = 1 := by
  apply le_antisymm
  · exact (FinitePlace.add_le w 1 U).trans (by rw [map_one]; exact max_le le_rfl hU.le)
  · have h := FinitePlace.add_le w (1 + U) (-U)
    rw [add_neg_cancel_right, map_one, map_neg_eq_map] at h
    rcases le_max_iff.1 h with h' | h'
    · exact h'
    · exact absurd h' (not_le.2 hU)

private theorem log_le_lem_91 {ν m a G c : ℝ} (hν : 0 ≤ ν) (ha0 : 0 ≤ a) (hG : 0 ≤ G)
    (ha : a ≤ c * ν) (hm : m ≤ a * (G * c)) (hc : 1 ≤ c) :
    -Real.log ν ≤ -Real.log (max m ν) + Real.log (max 1 G) + 2 * Real.log c := by
  have hc0 : 0 ≤ c := by linarith
  have hC : 1 ≤ c ^ 2 * max 1 G := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hc) (le_max_left _ _)
  have h := log_le_lem_63 hν (le_max_right m ν) (c := c ^ 2 * max 1 G) ?_ hC
  · rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at h
    push_cast at h
    linarith
  · refine max_le ?_ (by nlinarith)
    calc m ≤ a * (G * c) := hm
      _ ≤ (c * ν) * (max 1 G * c) :=
        mul_le_mul ha (mul_le_mul_of_nonneg_right (le_max_right 1 G) hc0) (by positivity) (by positivity)
      _ = c ^ 2 * max 1 G * ν := by ring

private theorem log_sum_eq_of_number_field_lem {F B : Type} [Field F] [NumberField F] (j : Option B → F)
    (u : Option B → Unit → F) (hj : j none = 1) (hu : ∀ i, u none i = 1) (T : Finset (FinitePlace F))
    (aux_sym_10991 : FinitePlace F → Option B) (aux_sym_9291 : ∀ w ∉ T, aux_sym_10991 w = none) (h_step_52623 : ∀ w ∈ T, ∀ i, w (u (aux_sym_10991 w) i) = 1) :
    aux_sym_5267 j u (fun _ => none) aux_sym_10991 = ∑ w ∈ T, Real.log (w (j (aux_sym_10991 w))) := by
  classical
  unfold aux_sym_5267
  have h1 : ∑ v : InfinitePlace F, v.mult * Real.log (v (j none)) = 0 := by simp [hj]
  rw [h1, zero_add, finsum_eq_sum_of_support_subset (s := T)]
  · refine Finset.sum_congr rfl fun w hw => ?_
    have : ¬ ∃ i, w (u (aux_sym_10991 w) i) ≠ 1 := by
      push_neg
      exact h_step_52623 w hw
    rw [if_neg this, sub_zero]
  · intro w hw
    by_contra h_step_41654
    apply hw
    simp [aux_sym_9291 w h_step_41654, hj, hu]

theorem of_number_field_mvpoly_lem_26 [NumberField k] (ξ : Fin (r + 1) → K) (b : Fin (r + 1)) {ι' : Type} [Finite ι']
    (τ : ι' → MvPolynomial (Fin (r + 1)) k) (hτ : Ideal.span (Set.range τ) ⊔ RingHom.ker (aeval (fun l => ξ l / ξ b) : MvPolynomial (Fin (r + 1)) k →ₐ[k] K) = ⊤) :
    ω.aux_sym_270 ξ (numberFieldPlaceMvpolyDef_37 ξ b τ) := by
  classical
  have := Fintype.ofFinite ι'
  obtain ⟨a, ha⟩ := mvpoly_aeval_eq_of_ideal_lem τ
    (show (1 : MvPolynomial (Fin (r + 1)) k) ∈ Ideal.span (Set.range τ) ⊔ RingHom.ker (aeval (fun l => ξ l / ξ b) : MvPolynomial (Fin (r + 1)) k →ₐ[k] K) from hτ ▸ Submodule.mem_top)
  obtain ⟨R, hR, h_step_44942⟩ := number_field_place_le_of_mvpoly_lem (r := r) (Finset.univ.image a)
  refine AuxNs3590.aux_sym_270.aux_sym_224 0 (Finset.univ.image fun l => ξ l / ξ b) fun d =>
    ⟨d * Real.log R, fun F _ _ hd z hz hk t ⟨T, hT, ht⟩ => ?_⟩
  have hy : ∀ l, ξ l / ξ b ∈ z.A := fun l => hz _ (Finset.mem_image_of_mem _ (Finset.mem_univ l))
  have h_step_12597 : ∀ w ∈ T, -Real.log (⨆ i, w (z.val (aeval (fun l => ξ l / ξ b) (τ i)))) ≤
      -Real.log (w (R : F)) := by
    intro w hw
    have h_step_12408 : 0 < w (R : F) := FinitePlace.pos_iff.2 (by exact_mod_cast hR.ne')
    have h1 := aeval_i_sup_le_of_number_field_lem hk hy w R a τ
      (fun i m => h_step_44942 F (aux_sym_10811 z hk) w (a i) (Finset.mem_image_of_mem _ (Finset.mem_univ i)) m) (hT w hw)
    rw [← aeval_sum_eq_of_mvpoly_lem_3 hk hy, ← ha, map_one, aux_lem_319, map_one, mul_one] at h1
    linarith [Real.log_le_log h_step_12408 h1]
  have hsum := finrank_log_le_of_place_lem_5 R hR T
  have hL := AuxNs3590.log_le_lem_414 F
  have h_step_33487 : 0 ≤ Real.log R := Real.log_nonneg (by exact_mod_cast hR)
  rw [ht]
  calc ∑ w ∈ T, -Real.log (⨆ i, w (z.val (aeval (fun l => ξ l / ξ b) (τ i))))
      ≤ ∑ w ∈ T, -Real.log (w (R : F)) := Finset.sum_le_sum h_step_12597
    _ ≤ finrank ℚ F * Real.log R := hsum
    _ ≤ 0 * ω.aux_sym_2182 (fun l => z.val (ξ l)) + d * Real.log R * (1 + Real.log |(discr F : ℝ)|) := by
      rw [hd, zero_mul, zero_add]
      nlinarith [mul_nonneg (Nat.cast_nonneg d : (0 : ℝ) ≤ d) h_step_33487]

theorem of_number_field_mvpoly_lem_14 [NumberField k] (ξ : Fin (r + 1) → K) (b : Fin (r + 1)) {ι' : Type} [Finite ι']
    (τ : ι' → MvPolynomial (Fin (r + 1)) k) (f g : MvPolynomial (Fin (r + 1)) k)
    (hfg : f * g ∈ Ideal.span (Set.range τ) ⊔ RingHom.ker (aeval (fun l => ξ l / ξ b) : MvPolynomial (Fin (r + 1)) k →ₐ[k] K))
    (hf : ω.aux_sym_270 ξ (numberFieldPlaceMvpolyDef_37 ξ b fun q : Option ι' => q.elim f τ))
    (hg : ω.aux_sym_270 ξ (numberFieldPlaceMvpolyDef_37 ξ b fun q : Option ι' => q.elim g τ)) :
    ω.aux_sym_270 ξ (numberFieldPlaceMvpolyDef_37 ξ b τ) := by
  classical
  have := Fintype.ofFinite ι'
  obtain ⟨a, ha⟩ := mvpoly_aeval_eq_of_ideal_lem τ hfg
  obtain ⟨R, hR, h_step_44942⟩ := number_field_place_le_of_mvpoly_lem (r := r) (Finset.univ.image a ∪ Finset.univ.image τ ∪ {f, g})
  refine (hf.add hg).mono (Finset.univ.image fun l => ξ l / ξ b) 0 fun d =>
    ⟨d * Real.log R, fun F _ _ hd z hz hk t ⟨T, hT, ht⟩ => ?_⟩
  have hy : ∀ l, ξ l / ξ b ∈ z.A := fun l => hz _ (Finset.mem_image_of_mem _ (Finset.mem_univ l))
  refine ⟨(∑ w ∈ T, -Real.log (⨆ q : Option ι', w (z.val (aeval (fun l => ξ l / ξ b) (q.elim f τ))))) +
      ∑ w ∈ T, -Real.log (⨆ q : Option ι', w (z.val (aeval (fun l => ξ l / ξ b) (q.elim g τ)))),
    ⟨_, _, ⟨T, hT, rfl⟩, ⟨T, hT, rfl⟩, le_rfl⟩, ?_⟩
  have h_step_12597 : ∀ w ∈ T, -Real.log (⨆ i, w (z.val (aeval (fun l => ξ l / ξ b) (τ i)))) ≤
      -Real.log (⨆ q : Option ι', w (z.val (aeval (fun l => ξ l / ξ b) (q.elim f τ)))) +
      -Real.log (⨆ q : Option ι', w (z.val (aeval (fun l => ξ l / ξ b) (q.elim g τ)))) +
      -Real.log (w (R : F)) := by
    intro w hw
    have h_step_12408 : 0 < w (R : F) := FinitePlace.pos_iff.2 (by exact_mod_cast hR.ne')
    have hc : 1 ≤ (w (R : F))⁻¹ := (one_le_inv₀ h_step_12408).2 (aux_sym_5597 w R)
    have hle : ∀ p ∈ Finset.univ.image a ∪ Finset.univ.image τ ∪ {f, g},
        w (z.val (aeval (fun l => ξ l / ξ b) p)) ≤ (w (R : F))⁻¹ := fun p hp => by
      rw [← one_div, le_div_iff₀' h_step_12408]
      exact aeval_le_of_number_field_place_lem hk hy w R p (h_step_44942 F (aux_sym_10811 z hk) w p hp) (hT w hw)
    have h_step_12390 : 0 ≤ ⨆ i, w (z.val (aeval (fun l => ξ l / ξ b) (τ i))) :=
      Real.iSup_nonneg fun i => apply_nonneg w _
    have h_step_41280 : ⨆ i, w (z.val (aeval (fun l => ξ l / ξ b) (τ i))) ≤ (w (R : F))⁻¹ :=
      Real.iSup_le (fun i => hle _ (by simp)) (inv_nonneg.2 h_step_12408.le)
    have hfg' : w (z.val (aeval (fun l => ξ l / ξ b) f)) * w (z.val (aeval (fun l => ξ l / ξ b) g)) ≤
        (w (R : F))⁻¹ * ⨆ i, w (z.val (aeval (fun l => ξ l / ξ b) (τ i))) := by
      have h1 := aeval_i_sup_le_of_number_field_lem hk hy w R a τ
        (fun i m => h_step_44942 F (aux_sym_10811 z hk) w (a i) (by simp) m) (hT w hw)
      rw [← aeval_sum_eq_of_mvpoly_lem_3 hk hy, ← ha, map_mul, aux_lem_585 z (aux_sym_8037 hk hy f) (aux_sym_8037 hk hy g), map_mul] at h1
      rw [inv_mul_eq_div, le_div_iff₀' h_step_12408]
      exact h1
    rw [option_aeval_of_number_field_lem z _ w f τ, option_aeval_of_number_field_lem z _ w g τ]
    have := log_le_lem_198 h_step_12390 (le_max_right _ _) (le_max_right _ _)
      (aux_le_lem_8948 (apply_nonneg w _) (apply_nonneg w _) h_step_12390 (hle f (by simp)) (hle g (by simp)) h_step_41280 hfg')
      (max_le (hle f (by simp)) h_step_41280) (max_le (hle g (by simp)) h_step_41280) hc
    rwa [Real.log_inv] at this
  have hsum := finrank_log_le_of_place_lem_5 R hR T
  have hL := AuxNs3590.log_le_lem_414 F
  have h_step_33487 : 0 ≤ Real.log R := Real.log_nonneg (by exact_mod_cast hR)
  have h2 := Finset.sum_le_sum h_step_12597
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at h2
  rw [ht, hd] at *
  nlinarith [mul_nonneg (Nat.cast_nonneg d : (0 : ℝ) ≤ d) h_step_33487]

theorem of_number_field_mvpoly_lem_9 [NumberField k] (hρ : AuxNs70 ρ) {o : Fin (r + 1)} {ξ : Fin (r + 1) → K}
    (Φ : ω.AuxNs1344 o ξ) {b : Fin (r + 1)} (hb : ω.Λ b = ∅) (h_step_29888 : ξ b ≠ 0)
    {d : Fin Φ.n → Fin (r + 1) → MvPolynomial (Fin (r + 1)) k}
    (hd : ∀ i l, Φ.D i (ξ l / ξ b) = aeval (fun j => ξ j / ξ b) (d i l)) (h_step_6363 : auxDef_9075) {ι' : Type}
    [Finite ι'] (τ : ι' → MvPolynomial (Fin (r + 1)) k) {s₁ s₂ : MvPolynomial (Fin (r + 1)) k}
    (h₁ : s₁ ∈ Ideal.span (Set.range τ) ⊔ RingHom.ker (aeval (fun l => ξ l / ξ b) : MvPolynomial (Fin (r + 1)) k →ₐ[k] K)) (h₂ : s₂ ∈ Ideal.span (Set.range τ) ⊔ RingHom.ker (aeval (fun l => ξ l / ξ b) : MvPolynomial (Fin (r + 1)) k →ₐ[k] K)) (i j : Fin Φ.n)
    (hM : (∑ l, d i l * pderiv l s₁) * (∑ l, d j l * pderiv l s₂) - (∑ l, d j l * pderiv l s₁) * (∑ l, d i l * pderiv l s₂) ∉ Ideal.span (Set.range τ) ⊔ RingHom.ker (aeval (fun l => ξ l / ξ b) : MvPolynomial (Fin (r + 1)) k →ₐ[k] K))
    (hs : ω.aux_sym_270 ξ (numberFieldPlaceMvpolyDef_37 ξ b fun q : Option ι' => q.elim ((∑ l, d i l * pderiv l s₁) * (∑ l, d j l * pderiv l s₂) - (∑ l, d j l * pderiv l s₁) * (∑ l, d i l * pderiv l s₂)) τ)) :
    ω.aux_sym_270 ξ (numberFieldPlaceMvpolyDef_37 ξ b τ) := by
  classical
  have := Fintype.ofFinite ι'
  have hchain : ∀ (c : Fin Φ.n) (s : MvPolynomial (Fin (r + 1)) k),
      aeval (fun l => ξ l / ξ b) (∑ l, d c l * pderiv l s) = Φ.D c (aeval (fun l => ξ l / ξ b) s) := by
    intro c s
    rw [IntermediateFieldDerivationNs38.aeval_lem (Φ.D c) (fun l => ξ l / ξ b) s, map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    show _ = _ • Φ.D c (ξ l / ξ b)
    rw [hd c l, map_mul, smul_eq_mul, mul_comm]
  have aux_sym_5181 : RingHom.ker (aeval (fun l => ξ l / ξ b) : MvPolynomial (Fin (r + 1)) k →ₐ[k] K) ≤ Ideal.span (Set.range τ) ⊔ RingHom.ker (aeval (fun l => ξ l / ξ b) : MvPolynomial (Fin (r + 1)) k →ₐ[k] K) := le_sup_right
  have h_step_54427 : aeval (fun l => ξ l / ξ b) ((∑ l, d i l * pderiv l s₁) * (∑ l, d j l * pderiv l s₂) - (∑ l, d j l * pderiv l s₁) * (∑ l, d i l * pderiv l s₂)) = Φ.D i (aeval (fun l => ξ l / ξ b) s₁) * Φ.D j (aeval (fun l => ξ l / ξ b) s₂) -
      Φ.D j (aeval (fun l => ξ l / ξ b) s₁) * Φ.D i (aeval (fun l => ξ l / ξ b) s₂) := by
    simp only [map_sub, map_mul, hchain]
  have h_step_34968 : aeval (fun l => ξ l / ξ b) s₁ ≠ 0 := fun h0 => hM (aux_sym_5181 (by rw [RingHom.mem_ker, h_step_54427, h0]; simp))
  have h_step_51539 : aeval (fun l => ξ l / ξ b) s₂ ≠ 0 := fun h0 => hM (aux_sym_5181 (by rw [RingHom.mem_ker, h_step_54427, h0]; simp))
  obtain ⟨fn, aux_sym_875⟩ : ∃ fn : Fin 2 × Fin 2 × Fin 2 → K, ∀ e p c, fn (e, p, c) = (if p = 0 then 0 else 1) +
      (if e = 0 then aeval (fun l => ξ l / ξ b) s₁ / aeval (fun l => ξ l / ξ b) s₂ else aeval (fun l => ξ l / ξ b) s₂ / aeval (fun l => ξ l / ξ b) s₁) :=
    ⟨fun β => (if β.2.1 = 0 then 0 else 1) +
      (if β.1 = 0 then aeval (fun l => ξ l / ξ b) s₁ / aeval (fun l => ξ l / ξ b) s₂ else aeval (fun l => ξ l / ξ b) s₂ / aeval (fun l => ξ l / ξ b) s₁), fun _ _ _ => rfl⟩
  obtain ⟨idx, hidx⟩ : ∃ idx : Fin 2 × Fin 2 × Fin 2 → Fin Φ.n, ∀ e p c, idx (e, p, c) = if c = 0 then i else j :=
    ⟨fun β => if β.2.2 = 0 then i else j, fun _ _ _ => rfl⟩
  have h_step_47692 := h_step_6363 k r ι ρ hρ ω K o ξ Φ {β : Fin 2 × Fin 2 × Fin 2 // Φ.D (idx β) (fn β) ≠ 0} (fun β => fn β.1) (fun β => idx β.1) (fun β => β.2)
  obtain ⟨a₁, ha₁⟩ := mvpoly_aeval_eq_of_ideal_lem τ h₁
  obtain ⟨a₂, ha₂⟩ := mvpoly_aeval_eq_of_ideal_lem τ h₂
  obtain ⟨R, hR, h_step_44942⟩ := number_field_place_le_of_mvpoly_lem (r := r) (Finset.univ.image a₁ ∪ Finset.univ.image a₂ ∪
    Finset.univ.image τ ∪ {∑ l, d i l * pderiv l s₁, ∑ l, d j l * pderiv l s₁, ∑ l, d i l * pderiv l s₂,
      ∑ l, d j l * pderiv l s₂})
  refine (hs.add h_step_47692).mono (Finset.univ.image (fun l => ξ l / ξ b) ∪ (Finset.univ.image fn ∪
    (Finset.univ.image (fun β => Φ.D (idx β) (fn β)) ∪ Finset.univ.image (fun β => Φ.D (idx β) (fn β) / fn β)))) 0
    fun aux_sym_4684 => ⟨2 * aux_sym_4684 * Real.log R, fun F _ _ h_step_12493 z hz hk t ⟨T, hT, ht⟩ => ?_⟩
  have hy : ∀ l, ξ l / ξ b ∈ z.A := fun l => hz _ (by simp)
  have h_step_37785 : ∀ β, fn β ∈ z.A := fun β => hz _ (by simp)
  have hDA : ∀ β, Φ.D (idx β) (fn β) ∈ z.A := fun β => hz _ (by simp)
  have h_step_46427 : ∀ β, Φ.D (idx β) (fn β) / fn β ∈ z.A := fun β => hz _ (by simp)
  obtain ⟨aux_sym_4775, h_step_34372⟩ : ∃ aux_sym_4775 : Option {β : Fin 2 × Fin 2 × Fin 2 // Φ.D (idx β) (fn β) ≠ 0} → F,
      aux_sym_4775 = fun β => β.elim 1 fun β => z.val (Φ.D (idx β.1) (fn β.1) / fn β.1) := ⟨_, rfl⟩
  obtain ⟨aux_sym_10153, h_step_22072⟩ : ∃ aux_sym_10153 : Option {β : Fin 2 × Fin 2 × Fin 2 // Φ.D (idx β) (fn β) ≠ 0} → Unit → F,
      aux_sym_10153 = fun β _ => β.elim 1 fun β => z.val (fn β.1) := ⟨_, rfl⟩
  have h_step_12597 : ∀ w ∈ T, ∃ β : Option {β : Fin 2 × Fin 2 × Fin 2 // Φ.D (idx β) (fn β) ≠ 0}, (∀ i', w (aux_sym_10153 β i') = 1) ∧
      -Real.log (⨆ q, w (z.val (aeval (fun l => ξ l / ξ b) (τ q)))) ≤
        -Real.log (⨆ q : Option ι', w (z.val (aeval (fun l => ξ l / ξ b) (q.elim ((∑ l, d i l * pderiv l s₁) * (∑ l, d j l * pderiv l s₂) - (∑ l, d j l * pderiv l s₁) * (∑ l, d i l * pderiv l s₂)) τ)))) + Real.log (w (aux_sym_4775 β)) +
          2 * -Real.log (w (R : F)) := by
    intro w hw
    have h_step_12408 : 0 < w (R : F) := FinitePlace.pos_iff.2 (by exact_mod_cast hR.ne')
    have hc : 1 ≤ (w (R : F))⁻¹ := (one_le_inv₀ h_step_12408).2 (aux_sym_5597 w R)
    have h_step_33487 : 0 ≤ -Real.log (w (R : F)) := by
      linarith [Real.log_nonpos h_step_12408.le (aux_sym_5597 w R)]
    have hle : ∀ p ∈ Finset.univ.image a₁ ∪ Finset.univ.image a₂ ∪ Finset.univ.image τ ∪
        {∑ l, d i l * pderiv l s₁, ∑ l, d j l * pderiv l s₁, ∑ l, d i l * pderiv l s₂, ∑ l, d j l * pderiv l s₂},
        w (z.val (aeval (fun l => ξ l / ξ b) p)) ≤ (w (R : F))⁻¹ := fun p hp => by
      rw [← one_div, le_div_iff₀' h_step_12408]
      exact aeval_le_of_number_field_place_lem hk hy w R p (h_step_44942 F (aux_sym_10811 z hk) w p hp) (hT w hw)
    have h_step_12390 : 0 ≤ ⨆ q, w (z.val (aeval (fun l => ξ l / ξ b) (τ q))) := Real.iSup_nonneg fun q => apply_nonneg w _
    have h_step_6090 : ∀ (s : MvPolynomial (Fin (r + 1)) k) (a : ι' → MvPolynomial (Fin (r + 1)) k),
        aeval (fun l => ξ l / ξ b) s = aeval (fun l => ξ l / ξ b) (∑ q, a q * τ q) →
        (∀ q m, w ((R : F) * aux_sym_10811 z hk ((a q).coeff m)) ≤ 1) →
        w (z.val (aeval (fun l => ξ l / ξ b) s)) ≤ (w (R : F))⁻¹ * ⨆ q, w (z.val (aeval (fun l => ξ l / ξ b) (τ q))) := by
      intro s a aux_sym_10975 ham
      have h1 := aeval_i_sup_le_of_number_field_lem hk hy w R a τ ham (hT w hw)
      rw [← aeval_sum_eq_of_mvpoly_lem_3 hk hy, ← aux_sym_10975] at h1
      rw [inv_mul_eq_div, le_div_iff₀' h_step_12408]
      exact h1
    have hs₁ := h_step_6090 s₁ a₁ ha₁ fun q m => h_step_44942 F (aux_sym_10811 z hk) w (a₁ q) (by simp) m
    have hs₂ := h_step_6090 s₂ a₂ ha₂ fun q m => h_step_44942 F (aux_sym_10811 z hk) w (a₂ q) (by simp) m
    rw [option_aeval_of_number_field_lem z _ w _ τ]
    generalize (⨆ q, w (z.val (aeval (fun l => ξ l / ξ b) (τ q)))) = ν at h_step_12390 hs₁ hs₂ ⊢
    have h_step_40263 : ∀ (e : Fin 2) (aux_sym_1581 h_step_31792 : MvPolynomial (Fin (r + 1)) k) (c₁ c₂ : Fin Φ.n),
        (if e = 0 then aeval (fun l => ξ l / ξ b) s₁ / aeval (fun l => ξ l / ξ b) s₂ else aeval (fun l => ξ l / ξ b) s₂ / aeval (fun l => ξ l / ξ b) s₁) =
          aeval (fun l => ξ l / ξ b) aux_sym_1581 / aeval (fun l => ξ l / ξ b) h_step_31792 →
        aeval (fun l => ξ l / ξ b) h_step_31792 ≠ 0 → (c₁ = i ∧ c₂ = j ∨ c₁ = j ∧ c₂ = i) →
        aeval (fun l => ξ l / ξ b) ((∑ l, d i l * pderiv l s₁) * (∑ l, d j l * pderiv l s₂) - (∑ l, d j l * pderiv l s₁) * (∑ l, d i l * pderiv l s₂)) = aeval (fun l => ξ l / ξ b) h_step_31792 * (Φ.D c₁ (aeval (fun l => ξ l / ξ b) aux_sym_1581 / aeval (fun l => ξ l / ξ b) h_step_31792) * Φ.D c₂ (aeval (fun l => ξ l / ξ b) h_step_31792) -
          Φ.D c₂ (aeval (fun l => ξ l / ξ b) aux_sym_1581 / aeval (fun l => ξ l / ξ b) h_step_31792) * Φ.D c₁ (aeval (fun l => ξ l / ξ b) h_step_31792)) →
        w (z.val (aeval (fun l => ξ l / ξ b) aux_sym_1581)) ≤ w (z.val (aeval (fun l => ξ l / ξ b) h_step_31792)) →
        w (z.val (aeval (fun l => ξ l / ξ b) h_step_31792)) ≤ (w (R : F))⁻¹ * ν →
        w (z.val (aeval (fun l => ξ l / ξ b) (∑ l, d c₁ l * pderiv l h_step_31792))) ≤ (w (R : F))⁻¹ →
        w (z.val (aeval (fun l => ξ l / ξ b) (∑ l, d c₂ l * pderiv l h_step_31792))) ≤ (w (R : F))⁻¹ →
        ∃ β : Option {β : Fin 2 × Fin 2 × Fin 2 // Φ.D (idx β) (fn β) ≠ 0}, (∀ i', w (aux_sym_10153 β i') = 1) ∧
          -Real.log ν ≤ -Real.log (max (w (z.val (aeval (fun l => ξ l / ξ b) ((∑ l, d i l * pderiv l s₁) * (∑ l, d j l * pderiv l s₂) - (∑ l, d j l * pderiv l s₁) * (∑ l, d i l * pderiv l s₂))))) ν) + Real.log (w (aux_sym_4775 β)) +
            2 * -Real.log (w (R : F)) := by
      intro e aux_sym_1581 h_step_31792 c₁ c₂ hbase hD h_step_19645 h_step_8966 aux_sym_6598 h_step_8345 he₁ he₂
      have h_step_8072 : aeval (fun l => ξ l / ξ b) aux_sym_1581 / aeval (fun l => ξ l / ξ b) h_step_31792 ∈ z.A := by
        have := h_step_37785 (e, 0, 0)
        rwa [aux_sym_875, if_pos rfl, zero_add, hbase] at this
      have h_step_2907 : ∀ c : Fin 2, Φ.D (if c = 0 then i else j) (aeval (fun l => ξ l / ξ b) aux_sym_1581 / aeval (fun l => ξ l / ξ b) h_step_31792) ∈ z.A := fun c => by
        have := hDA (e, 0, c)
        rwa [aux_sym_875, hidx, if_pos rfl, zero_add, hbase] at this
      have h_step_5059 : ∀ c, (c = i ∨ c = j) → Φ.D c (aeval (fun l => ξ l / ξ b) aux_sym_1581 / aeval (fun l => ξ l / ξ b) h_step_31792) ∈ z.A := by
        rintro c (rfl | rfl)
        · simpa using h_step_2907 0
        · simpa using h_step_2907 1
      have hc₁ : c₁ = i ∨ c₁ = j := by rcases h_step_19645 with ⟨h, -⟩ | ⟨h, -⟩ <;> simp [h]
      have hc₂ : c₂ = i ∨ c₂ = j := by rcases h_step_19645 with ⟨-, h⟩ | ⟨-, h⟩ <;> simp [h]
      have h_step_52167 : z.val (aeval (fun l => ξ l / ξ b) ((∑ l, d i l * pderiv l s₁) * (∑ l, d j l * pderiv l s₂) - (∑ l, d j l * pderiv l s₁) * (∑ l, d i l * pderiv l s₂))) = z.val (aeval (fun l => ξ l / ξ b) h_step_31792) *
          (z.val (Φ.D c₁ (aeval (fun l => ξ l / ξ b) aux_sym_1581 / aeval (fun l => ξ l / ξ b) h_step_31792)) * z.val (aeval (fun l => ξ l / ξ b) (∑ l, d c₂ l * pderiv l h_step_31792)) -
            z.val (Φ.D c₂ (aeval (fun l => ξ l / ξ b) aux_sym_1581 / aeval (fun l => ξ l / ξ b) h_step_31792)) * z.val (aeval (fun l => ξ l / ξ b) (∑ l, d c₁ l * pderiv l h_step_31792))) := by
        rw [h_step_8966, ← hchain c₂ h_step_31792, ← hchain c₁ h_step_31792,
          aux_lem_585 z (aux_sym_8037 hk hy _) (z.A.sub_mem (z.A.mul_mem (h_step_5059 c₁ hc₁) (aux_sym_8037 hk hy _))
            (z.A.mul_mem (h_step_5059 c₂ hc₂) (aux_sym_8037 hk hy _))),
          aux_lem_432 z (z.A.mul_mem (h_step_5059 c₁ hc₁) (aux_sym_8037 hk hy _)) (z.A.mul_mem (h_step_5059 c₂ hc₂) (aux_sym_8037 hk hy _)),
          aux_lem_585 z (h_step_5059 c₁ hc₁) (aux_sym_8037 hk hy _), aux_lem_585 z (h_step_5059 c₂ hc₂) (aux_sym_8037 hk hy _)]
      have h_step_41509 : 0 ≤ max (w (z.val (Φ.D i (aeval (fun l => ξ l / ξ b) aux_sym_1581 / aeval (fun l => ξ l / ξ b) h_step_31792))))
          (w (z.val (Φ.D j (aeval (fun l => ξ l / ξ b) aux_sym_1581 / aeval (fun l => ξ l / ξ b) h_step_31792)))) := le_max_of_le_left (apply_nonneg w _)
      have h_step_30578 : w (z.val (aeval (fun l => ξ l / ξ b) ((∑ l, d i l * pderiv l s₁) * (∑ l, d j l * pderiv l s₂) - (∑ l, d j l * pderiv l s₁) * (∑ l, d i l * pderiv l s₂)))) ≤ w (z.val (aeval (fun l => ξ l / ξ b) h_step_31792)) *
          (max (w (z.val (Φ.D i (aeval (fun l => ξ l / ξ b) aux_sym_1581 / aeval (fun l => ξ l / ξ b) h_step_31792))))
            (w (z.val (Φ.D j (aeval (fun l => ξ l / ξ b) aux_sym_1581 / aeval (fun l => ξ l / ξ b) h_step_31792)))) * (w (R : F))⁻¹) := by
        have key : w (z.val (aeval (fun l => ξ l / ξ b) ((∑ l, d i l * pderiv l s₁) * (∑ l, d j l * pderiv l s₂) - (∑ l, d j l * pderiv l s₁) * (∑ l, d i l * pderiv l s₂)))) ≤ w (z.val (aeval (fun l => ξ l / ξ b) h_step_31792)) *
            (max (w (z.val (Φ.D c₁ (aeval (fun l => ξ l / ξ b) aux_sym_1581 / aeval (fun l => ξ l / ξ b) h_step_31792))))
              (w (z.val (Φ.D c₂ (aeval (fun l => ξ l / ξ b) aux_sym_1581 / aeval (fun l => ξ l / ξ b) h_step_31792)))) * (w (R : F))⁻¹) := by
          rw [h_step_52167, map_mul]
          refine mul_le_mul_of_nonneg_left ((le_of_place_lem_71 w _ _).trans (max_le ?_ ?_)) (apply_nonneg w _)
          · rw [map_mul]
            exact mul_le_mul (le_max_left _ _) he₂ (apply_nonneg w _) (le_max_of_le_left (apply_nonneg w _))
          · rw [map_mul]
            exact mul_le_mul (le_max_right _ _) he₁ (apply_nonneg w _) (le_max_of_le_left (apply_nonneg w _))
        rcases h_step_19645 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact key
        · rwa [max_comm] at key
      by_cases hD0 : w (z.val (aeval (fun l => ξ l / ξ b) h_step_31792)) = 0
      · refine ⟨none, fun _ => by simp [h_step_22072], ?_⟩
        have hm0 : w (z.val (aeval (fun l => ξ l / ξ b) ((∑ l, d i l * pderiv l s₁) * (∑ l, d j l * pderiv l s₂) - (∑ l, d j l * pderiv l s₁) * (∑ l, d i l * pderiv l s₂)))) = 0 :=
          le_antisymm (by simpa [hD0] using h_step_30578) (apply_nonneg w _)
        rw [hm0, max_eq_right h_step_12390, h_step_34372]
        simp only [Option.elim_none, map_one, Real.log_one]
        linarith
      have h_step_19598 : 0 < w (z.val (aeval (fun l => ξ l / ξ b) h_step_31792)) := lt_of_le_of_ne (apply_nonneg w _) (Ne.symm hD0)
      have hUle : w (z.val (aeval (fun l => ξ l / ξ b) aux_sym_1581 / aeval (fun l => ξ l / ξ b) h_step_31792)) ≤ 1 := by
        have hmul : z.val (aeval (fun l => ξ l / ξ b) aux_sym_1581 / aeval (fun l => ξ l / ξ b) h_step_31792) * z.val (aeval (fun l => ξ l / ξ b) h_step_31792) = z.val (aeval (fun l => ξ l / ξ b) aux_sym_1581) := by
          rw [← aux_lem_585 z h_step_8072 (aux_sym_8037 hk hy _), div_mul_cancel₀ _ hD]
        have h2 := congrArg w hmul
        rw [map_mul] at h2
        nlinarith
      obtain ⟨β, h_step_52623, aux_sym_5417⟩ : ∃ β : Option {β : Fin 2 × Fin 2 × Fin 2 // Φ.D (idx β) (fn β) ≠ 0}, (∀ i', w (aux_sym_10153 β i') = 1) ∧
          Real.log (w (aux_sym_4775 β)) = Real.log (max 1 (max (w (z.val (Φ.D i (aeval (fun l => ξ l / ξ b) aux_sym_1581 / aeval (fun l => ξ l / ξ b) h_step_31792))))
            (w (z.val (Φ.D j (aeval (fun l => ξ l / ξ b) aux_sym_1581 / aeval (fun l => ξ l / ξ b) h_step_31792)))))) := by
        by_cases hG : max (w (z.val (Φ.D i (aeval (fun l => ξ l / ξ b) aux_sym_1581 / aeval (fun l => ξ l / ξ b) h_step_31792))))
            (w (z.val (Φ.D j (aeval (fun l => ξ l / ξ b) aux_sym_1581 / aeval (fun l => ξ l / ξ b) h_step_31792)))) ≤ 1
        · refine ⟨none, fun _ => by simp [h_step_22072], ?_⟩
          rw [h_step_34372, max_eq_left hG]
          simp
        push_neg at hG
        obtain ⟨cs, hcs⟩ : ∃ cs : Fin 2, w (z.val (Φ.D (if cs = 0 then i else j) (aeval (fun l => ξ l / ξ b) aux_sym_1581 / aeval (fun l => ξ l / ξ b) h_step_31792))) =
            max (w (z.val (Φ.D i (aeval (fun l => ξ l / ξ b) aux_sym_1581 / aeval (fun l => ξ l / ξ b) h_step_31792)))) (w (z.val (Φ.D j (aeval (fun l => ξ l / ξ b) aux_sym_1581 / aeval (fun l => ξ l / ξ b) h_step_31792)))) := by
          rcases le_total (w (z.val (Φ.D i (aeval (fun l => ξ l / ξ b) aux_sym_1581 / aeval (fun l => ξ l / ξ b) h_step_31792))))
            (w (z.val (Φ.D j (aeval (fun l => ξ l / ξ b) aux_sym_1581 / aeval (fun l => ξ l / ξ b) h_step_31792)))) with h | h
          · exact ⟨1, by simp [max_eq_right h]⟩
          · exact ⟨0, by simp [max_eq_left h]⟩
        obtain ⟨aux_sym_6886, hps⟩ : ∃ aux_sym_6886 : Fin 2, aux_sym_6886 = if w (z.val (aeval (fun l => ξ l / ξ b) aux_sym_1581 / aeval (fun l => ξ l / ξ b) h_step_31792)) = 1 then 0 else 1 :=
          ⟨_, rfl⟩
        have h_step_24980 : fn (e, aux_sym_6886, cs) = (if aux_sym_6886 = 0 then 0 else 1) + aeval (fun l => ξ l / ξ b) aux_sym_1581 / aeval (fun l => ξ l / ξ b) h_step_31792 := by
          rw [aux_sym_875, hbase]
        have h_step_48212 : Φ.D (idx (e, aux_sym_6886, cs)) (fn (e, aux_sym_6886, cs)) =
            Φ.D (if cs = 0 then i else j) (aeval (fun l => ξ l / ξ b) aux_sym_1581 / aeval (fun l => ξ l / ξ b) h_step_31792) := by
          rw [h_step_24980, hidx, map_add]
          split_ifs <;> simp
        have h_step_31870 : Φ.D (idx (e, aux_sym_6886, cs)) (fn (e, aux_sym_6886, cs)) ≠ 0 := by
          intro h0
          rw [h_step_48212] at h0
          rw [h0, aux_sym_290, map_zero] at hcs
          linarith
        have hw1 : w (z.val (fn (e, aux_sym_6886, cs))) = 1 := by
          rw [h_step_24980]
          by_cases aux_sym_8118 : w (z.val (aeval (fun l => ξ l / ξ b) aux_sym_1581 / aeval (fun l => ξ l / ξ b) h_step_31792)) = 1
          · rw [hps, if_pos aux_sym_8118, if_pos rfl, zero_add]
            exact aux_sym_8118
          · rw [hps, if_neg aux_sym_8118, if_neg (by decide), aux_lem_530 z z.A.one_mem h_step_8072, aux_lem_319]
            exact aux_eq_lem_12051 w (lt_of_le_of_ne hUle aux_sym_8118)
        refine ⟨some ⟨(e, aux_sym_6886, cs), h_step_31870⟩, fun _ => by simpa [h_step_22072] using hw1, ?_⟩
        have h_step_36520 : fn (e, aux_sym_6886, cs) ≠ 0 := fun h => h_step_31870 (by rw [h, map_zero])
        have h_step_12293 : z.val (Φ.D (idx (e, aux_sym_6886, cs)) (fn (e, aux_sym_6886, cs)) / fn (e, aux_sym_6886, cs)) * z.val (fn (e, aux_sym_6886, cs)) =
            z.val (Φ.D (idx (e, aux_sym_6886, cs)) (fn (e, aux_sym_6886, cs))) := by
          rw [← aux_lem_585 z (h_step_46427 _) (h_step_37785 _), div_mul_cancel₀ _ h_step_36520]
        have h2 := congrArg w h_step_12293
        rw [map_mul, hw1, mul_one] at h2
        rw [h_step_34372, max_eq_right hG.le]
        simp only [Option.elim_some]
        rw [h2, h_step_48212, hcs]
      have h := log_le_lem_91 h_step_12390 (apply_nonneg w _) h_step_41509 h_step_8345 h_step_30578 hc
      rw [Real.log_inv, ← aux_sym_5417] at h
      exact ⟨β, h_step_52623, h⟩
    rcases le_total (w (z.val (aeval (fun l => ξ l / ξ b) s₁))) (w (z.val (aeval (fun l => ξ l / ξ b) s₂))) with aux_sym_6598 | aux_sym_6598
    · exact h_step_40263 0 s₁ s₂ i j (by simp) h_step_51539 (Or.inl ⟨rfl, rfl⟩)
        (h_step_54427.trans (eq_of_derivation_lem_593 (Φ.D i) (Φ.D j) h_step_51539)) aux_sym_6598 hs₂ (hle _ (by simp)) (hle _ (by simp))
    · refine h_step_40263 1 s₂ s₁ j i (by simp) h_step_34968 (Or.inr ⟨rfl, rfl⟩) ?_ aux_sym_6598 hs₁ (hle _ (by simp)) (hle _ (by simp))
      rw [h_step_54427, ← eq_of_derivation_lem_593 (Φ.D j) (Φ.D i) h_step_34968]
      ring
  choose aux_sym_10991 aux_sym_9291 using h_step_12597
  obtain ⟨h_step_3170, h_step_47726⟩ : ∃ h_step_3170 : FinitePlace F → Option {β : Fin 2 × Fin 2 × Fin 2 // Φ.D (idx β) (fn β) ≠ 0}, h_step_3170 = fun w => if h : w ∈ T then aux_sym_10991 w h else none :=
    ⟨_, rfl⟩
  have hsum := log_sum_eq_of_number_field_lem aux_sym_4775 aux_sym_10153 (by rw [h_step_34372]; rfl) (fun _ => by rw [h_step_22072]; rfl) T h_step_3170
    (fun w hw => by simp only [h_step_47726, dif_neg hw]) (fun w hw i' => by simp only [h_step_47726, dif_pos hw]; exact (aux_sym_9291 w hw).1 i')
  refine ⟨(∑ w ∈ T, -Real.log (⨆ q : Option ι', w (z.val (aeval (fun l => ξ l / ξ b) (q.elim ((∑ l, d i l * pderiv l s₁) * (∑ l, d j l * pderiv l s₂) - (∑ l, d j l * pderiv l s₁) * (∑ l, d i l * pderiv l s₂)) τ))))) +
      aux_sym_5267 aux_sym_4775 aux_sym_10153 (fun _ => none) h_step_3170,
    ⟨_, _, ⟨T, hT, rfl⟩, ⟨fun _ => none, h_step_3170, by rw [h_step_34372, h_step_22072]⟩, le_rfl⟩, ?_⟩
  have hR' := finrank_log_le_of_place_lem_5 R hR T
  have hL := AuxNs3590.log_le_lem_414 F
  have h_step_33487 : 0 ≤ Real.log R := Real.log_nonneg (by exact_mod_cast hR)
  have h2 : t ≤ (∑ w ∈ T, -Real.log (⨆ q : Option ι', w (z.val (aeval (fun l => ξ l / ξ b) (q.elim ((∑ l, d i l * pderiv l s₁) * (∑ l, d j l * pderiv l s₂) - (∑ l, d j l * pderiv l s₁) * (∑ l, d i l * pderiv l s₂)) τ))))) +
      (∑ w ∈ T, Real.log (w (aux_sym_4775 (h_step_3170 w)))) + 2 * ∑ w ∈ T, -Real.log (w (R : F)) := by
    rw [ht]
    calc ∑ w ∈ T, -Real.log (⨆ q, w (z.val (aeval (fun l => ξ l / ξ b) (τ q))))
        ≤ ∑ w ∈ T, (-Real.log (⨆ q : Option ι', w (z.val (aeval (fun l => ξ l / ξ b) (q.elim ((∑ l, d i l * pderiv l s₁) * (∑ l, d j l * pderiv l s₂) - (∑ l, d j l * pderiv l s₁) * (∑ l, d i l * pderiv l s₂)) τ)))) +
            Real.log (w (aux_sym_4775 (h_step_3170 w))) + 2 * -Real.log (w (R : F))) := by
          refine Finset.sum_le_sum fun w hw => ?_
          have := (aux_sym_9291 w hw).2
          simp only [h_step_47726, dif_pos hw]
          exact this
      _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hsum]
  rw [h_step_12493] at hR'
  nlinarith [mul_nonneg (Nat.cast_nonneg aux_sym_4684 : (0 : ℝ) ≤ aux_sym_4684) h_step_33487]

theorem intermediate_field_mvpoly_eq_zero_of_number_field_lem [NumberField k] (hρ : AuxNs70 ρ) {o : Fin (r + 1)} {ξ : Fin (r + 1) → K}
    (Φ : ω.AuxNs1344 o ξ) {b : Fin (r + 1)} (hb : ω.Λ b = ∅) (h_step_29888 : ξ b ≠ 0)
    {d : Fin Φ.n → Fin (r + 1) → MvPolynomial (Fin (r + 1)) k}
    (hd : ∀ i l, Φ.D i (ξ l / ξ b) = aeval (fun j => ξ j / ξ b) (d i l)) (h_step_6363 : auxDef_9075)
    (J : Ideal (MvPolynomial (Fin (r + 1)) k)) :
    ∀ (ι' : Type) [Finite ι'] (τ : ι' → MvPolynomial (Fin (r + 1)) k),
      Ideal.span (Set.range τ) ⊔ RingHom.ker (aeval (fun l => ξ l / ξ b) : MvPolynomial (Fin (r + 1)) k →ₐ[k] K) = J →
      (∀ (L : Type) [Field L] [Algebra k L] (x : Fin (r + 1) → L), AuxNs2546 k (fun l => ξ l / ξ b) x →
        (∀ i, aeval x (τ i) = 0) → Algebra.trdeg k (IntermediateField.adjoin k (Set.range x)) + 2 ≤ Φ.n) →
      ω.aux_sym_270 ξ (numberFieldPlaceMvpolyDef_37 ξ b τ) := by
  induction J using WellFoundedGT.induction with
  | _ J ih =>
  intro ι' _ τ aux_sym_5952 hH
  have aux_sym_9549 : ∀ f : MvPolynomial (Fin (r + 1)) k,
      Ideal.span (Set.range fun q : Option ι' => q.elim f τ) ⊔ RingHom.ker (aeval (fun l => ξ l / ξ b) : MvPolynomial (Fin (r + 1)) k →ₐ[k] K) = J ⊔ Ideal.span {f} := fun f => by
    have hr : Set.range (fun q : Option ι' => q.elim f τ) = insert f (Set.range τ) := by
      ext p
      constructor
      · rintro ⟨q, rfl⟩
        cases q with
        | none => exact Set.mem_insert _ _
        | some i => exact Set.mem_insert_of_mem _ ⟨i, rfl⟩
      · rintro (rfl | ⟨i, rfl⟩)
        exacts [⟨none, rfl⟩, ⟨some i, rfl⟩]
    rw [hr, Ideal.span_insert, ← aux_sym_5952, sup_assoc]
    exact sup_comm _ _
  have h_step_47210 : ∀ f : MvPolynomial (Fin (r + 1)) k, ∀ (L : Type) [Field L] [Algebra k L] (x : Fin (r + 1) → L),
      AuxNs2546 k (fun l => ξ l / ξ b) x → (∀ q : Option ι', aeval x (q.elim f τ) = 0) →
      Algebra.trdeg k (IntermediateField.adjoin k (Set.range x)) + 2 ≤ Φ.n :=
    fun f L _ _ x hx h0 => hH L x hx fun i => h0 (some i)
  have hlt : ∀ f, f ∉ J → J < J ⊔ Ideal.span {f} := fun f hf =>
    lt_of_le_of_ne le_sup_left fun h => hf (h ▸ Ideal.mem_sup_right (Ideal.mem_span_singleton_self f))
  by_cases htop : J = ⊤
  · exact of_number_field_mvpoly_lem_26 ξ b τ (aux_sym_5952.trans htop)
  by_cases hprime : J.IsPrime
  · have aux_sym_5181 : RingHom.ker (aeval (fun l => ξ l / ξ b) : MvPolynomial (Fin (r + 1)) k →ₐ[k] K) ≤ J := aux_sym_5952 ▸ le_sup_right
    have aux_sym_6778 := hH (AuxNs2370 J) (aux_sym_174 J)
      (fun q hq => (aeval_iff_of_mvpoly_lem_13 J q).2 (aux_sym_5181 (RingHom.mem_ker.2 hq)))
      fun i => (aeval_iff_of_mvpoly_lem_13 J _).2 (aux_sym_5952 ▸ Ideal.mem_sup_left (Ideal.subset_span ⟨i, rfl⟩))
    obtain ⟨s₁, h₁, s₂, h₂, i, j, hM⟩ := mvpoly_sum_mem_of_intermediate_field_lem hρ Φ hb h_step_29888 hd J aux_sym_5181 aux_sym_6778
    exact of_number_field_mvpoly_lem_9 hρ Φ hb h_step_29888 hd h_step_6363 τ (aux_sym_5952 ▸ h₁) (aux_sym_5952 ▸ h₂) i j (aux_sym_5952 ▸ hM)
      (ih _ (hlt _ hM) (Option ι') _ (aux_sym_9549 _) (h_step_47210 _))
  · obtain ⟨f, g, hfg, hf, hg⟩ : ∃ f g, f * g ∈ J ∧ f ∉ J ∧ g ∉ J := by
      by_contra hcon
      push_neg at hcon
      exact hprime ⟨htop, fun {f g} h => or_iff_not_imp_left.2 (hcon f g h)⟩
    exact of_number_field_mvpoly_lem_14 ξ b τ f g (aux_sym_5952 ▸ hfg) (ih _ (hlt f hf) (Option ι') _ (aux_sym_9549 f) (h_step_47210 f))
      (ih _ (hlt g hg) (Option ι') _ (aux_sym_9549 g) (h_step_47210 g))

end AuxNs6073

theorem aux_lem_21311 : AuxNs6073 := by
  intro h_step_6363 k _ _ r ι ρ hρ ω K _ _ o ξ Φ _ b hb h_step_29888 ι' _ τ hτ
  obtain ⟨d, hd⟩ := AuxNs5171.aux_lem_25460 Φ hb
  exact AuxNs6073.intermediate_field_mvpoly_eq_zero_of_number_field_lem hρ Φ hb h_step_29888 hd h_step_6363 _ ι' τ rfl fun L _ _ x hx h0 => hτ L x hx h0

end AuxNs3019.AuxNs3294
