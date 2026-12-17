module

public import Proofs.Matrix.MatrixTendstoEventually5
public import Proofs.Topology.FilterLogFinsetInjective
public import Proofs.Matrix.MatrixFilterNorm2
public import Proofs.Matrix.MatrixFilterExpDefs

@[expose] public section

open Finset Filter Topology MeasureTheory
noncomputable section
namespace aux_sym_4249.AuxNs65.AuxNs5422

variable {I I' : Finset auxDef_9505} {x x' : aux_sym_1917 auxDef_9505} {j : ℕ} {E E' : Finset ℝ}

private theorem aux_lem_1783 (h : AuxNs6574 x E) (h' : AuxNs6574 x E') {e : ℝ} (he : e ∉ E') :
    AuxNs6574 x (E.erase e) := by
  refine ⟨fun u hu => h.1 u (mem_of_mem_erase hu), fun s t hs hst H => ?_⟩
  have hE : ∀ u ∈ E, u ≠ e → u < s ∨ t ≤ u := fun u hu aux_sym_8036 => H u (mem_erase.2 ⟨aux_sym_8036, hu⟩)
  by_cases aux_sym_7472 : e < s ∨ t ≤ e
  · exact h.2 s t hs hst fun u hu => if hu' : u = e then hu' ▸ aux_sym_7472 else hE u hu hu'
  obtain ⟨aux_sym_7598, het⟩ : s ≤ e ∧ e < t := by simpa [not_or] using aux_sym_7472
  obtain ⟨e', aux_sym_7719, aux_sym_2099⟩ := exists_min_image ((insert t E').filter (e < ·)) id ⟨t, by simp [het]⟩
  have hee' : e < e' := (mem_filter.1 aux_sym_7719).2
  have h_step_26955 : e' ≤ t := aux_sym_2099 t (by simp [het])
  have h₁ : x s = x e := h.2 s e hs aux_sym_7598 fun u hu =>
    if hu' : u = e then .inr hu'.ge else (hE u hu hu').imp_right (het.le.trans ·)
  have h₂ : x e = x e' := h'.2 e e' (hs.trans_le aux_sym_7598) hee'.le fun u hu =>
    (lt_or_gt_of_ne fun H : u = e => he (H ▸ hu)).imp_right fun H => aux_sym_2099 u (by simp [hu, H])
  have h₃ : x e' = x t := h.2 e' t (hs.trans_le (aux_sym_7598.trans hee'.le)) h_step_26955 fun u hu =>
    if hu' : u = e then .inl (hu' ▸ hee') else (hE u hu hu').imp_left (·.trans_le (aux_sym_7598.trans hee'.le))
  exact h₁.trans (h₂.trans h₃)

open Classical in
private theorem mem_of_finset_lem_75 (E : Finset ℝ) (h : AuxNs6574 x E) :
    AuxNs6574 x (E.filter fun e => ∀ E', AuxNs6574 x E' → e ∈ E') := by
  induction E using Finset.strongInduction with
  | H E ih =>
    by_cases aux_sym_3246 : ∀ e ∈ E, ∀ E', AuxNs6574 x E' → e ∈ E'
    · rwa [filter_true_of_mem aux_sym_3246]
    push Not at aux_sym_3246
    obtain ⟨e, heE, E', h_step_42058, he⟩ := aux_sym_3246
    have := ih (E.erase e) (erase_ssubset heE) (aux_lem_1783 h h_step_42058 he)
    rwa [filter_erase, erase_eq_of_notMem] at this
    exact fun H => he ((mem_filter.1 H).2 E' h_step_42058)

theorem aux_lem_7371 (h : AuxNs6574 x E) : AuxNs6574 x (aux_sym_2134 x) := by
  have h' : ∃ E, AuxNs6574 x E := ⟨E, h⟩
  rw [aux_sym_2134, dite_eq_left h']
  exact mem_of_finset_lem_75 _ h'.choose_spec

theorem aux_lem_1691 (hx : x.AuxNs392) : AuxNs6574 x (aux_sym_2134 x) := aux_lem_7371 (aux_exists_lem_337 hx).choose_spec

theorem aux_subset_lem_89 (h : AuxNs6574 x E) : aux_sym_2134 x ⊆ E := by
  classical
  intro e he
  rw [aux_sym_2134, dite_eq_left ⟨E, h⟩] at he
  exact (mem_filter.1 he).2 E h

theorem aux_sym_486 {e : ℝ} (he : e ∈ aux_sym_2134 x) : 0 < e := by
  by_cases h : ∃ E, AuxNs6574 x E
  · exact (aux_lem_7371 h.choose_spec).1 e he
  · simp [aux_sym_2134, dite_eq_right h] at he

theorem aux_eq_lem_13060 {t : ℝ} (ht : 0 < t) : (aux_sym_1917.aux_sym_256 : aux_sym_1917 auxDef_9505) t = ⊤ := by
  simp [aux_sym_1917.aux_sym_256, aux_sym_1917.F, ht.not_ge]

theorem aux_eq_lem_10153 : aux_sym_2134 aux_sym_1917.aux_sym_256 = ∅ :=
  subset_empty.1 (aux_subset_lem_89 ⟨by simp, fun _ _ hs hst _ => by rw [aux_eq_lem_13060 hs, aux_eq_lem_13060 (hs.trans_le hst)]⟩)

theorem aux_eq_zero_lem_1965 : integralFinsetDef_2 aux_sym_1917.aux_sym_256 I j = 0 := by
  rw [integralFinsetDef_2, setIntegral_congr_fun (g := fun _ => 0) measurableSet_Ioi fun t ht => by
    simp only [aux_eq_lem_13060 ht, aux_eq_zero_lem_1922]]
  simp

private theorem aux_lem_5191 (h : AuxNs6574 x E) {y : ℝ} (hy : 0 < y) :
    AuxNs6574 (x.aux_sym_226 y) (E.image (y * ·)) := by
  refine ⟨fun u hu => ?_, fun s t hs hst H => ?_⟩
  · obtain ⟨e, he, rfl⟩ := mem_image.1 hu
    exact mul_pos hy (h.1 e he)
  · refine h.2 _ _ (div_pos hs hy) (by gcongr) fun e he => ?_
    rw [lt_div_iff₀' hy, div_le_iff₀' hy]
    exact H _ (mem_image_of_mem _ he)

theorem aux_iff_lem_513 (hx : x.AuxNs392) {y : ℝ} (hy : 0 < y) {e : ℝ} : y * e ∈ aux_sym_2134 (x.aux_sym_226 y) ↔ e ∈ aux_sym_2134 x := by
  have h₁ := aux_lem_5191 (aux_lem_1691 hx) hy
  have h₂ := aux_lem_5191 (aux_lem_7371 h₁) (inv_pos.2 hy)
  have hx' : (x.aux_sym_226 y).aux_sym_226 y⁻¹ = x := funext fun t => by
    rw [aux_sym_1917.aux_sym_226, aux_sym_1917.aux_sym_226, div_inv_eq_mul, mul_div_cancel_right₀ _ hy.ne']
  rw [hx'] at h₂
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨e', aux_sym_7719, h'⟩ := mem_image.1 (aux_subset_lem_89 h₁ h)
    exact mul_left_cancel₀ hy.ne' h' ▸ aux_sym_7719
  · obtain ⟨e', aux_sym_7719, rfl⟩ := mem_image.1 (aux_subset_lem_89 h₂ h)
    rwa [mul_inv_cancel_left₀ hy.ne']

theorem aux_eq_lem_13417 {y : ℝ} (hy : 0 < y) : integralFinsetDef_2 (x.aux_sym_226 y) I j = y * integralFinsetDef_2 x I j := by
  have h := integral_comp_mul_right_Ioi (fun t => aux_sym_9555 (x t) I j) 0 (inv_pos.2 hy)
  simp only [zero_mul, inv_inv, smul_eq_mul] at h
  simp only [integralFinsetDef_2, aux_sym_1917.aux_sym_226, div_eq_mul_inv _ y, h]
  ring

theorem aux_lem_16527 (hE : ∀ e ∈ E, 0 < e) : ∃ (n : ℕ) (e : Fin (n + 1) → ℝ), StrictMono e ∧ e 0 = 0 ∧
    univ.image (fun α : Fin n => e α.succ) = E := by
  refine ⟨#E, Fin.cons 0 (E.orderEmbOfFin rfl), ?_, rfl, ?_⟩
  · exact Fin.strictMono_cons.2 ⟨fun α => hE _ (E.orderEmbOfFin_mem rfl α), (E.orderEmbOfFin rfl).strictMono⟩
  · simp only [Fin.cons_succ]
    exact E.image_orderEmbOfFin_univ rfl

theorem aux_sym_6118 (j : ℕ) : 0 < aux_sym_197 j := by unfold aux_sym_197; positivity

theorem aux_eq_lem_14219 (j : ℕ) : aux_sym_197 j ^ 2 = 2 / 2 ^ j := Real.sq_sqrt (by positivity)

theorem tendsto_nhds_lem_277 : Tendsto (fun j : ℕ => aux_sym_197 j * (j + 1)) atTop (𝓝 0) := by
  have h := (tendsto_pow_const_div_const_pow_of_one_lt 2 (one_lt_two (α := ℝ))).comp (tendsto_add_atTop_nat 1)
  have h' := (h.const_mul 4).sqrt
  rw [mul_zero, Real.sqrt_zero] at h'
  refine h'.congr fun j => ?_
  rw [Real.sqrt_eq_iff_mul_self_eq (by simp only [Function.comp]; positivity) (by have := aux_sym_6118 j; positivity),
    ← sq, mul_pow, aux_eq_lem_14219]
  simp only [Function.comp]
  push_cast
  field_simp
  ring

theorem tendsto_nhds_lem_289 : Tendsto aux_sym_197 atTop (𝓝 0) :=
  squeeze_zero (fun j => (aux_sym_6118 j).le)
    (fun j => le_mul_of_one_le_right (aux_sym_6118 j).le (le_add_of_nonneg_left j.cast_nonneg)) tendsto_nhds_lem_277

theorem aux_eq_lem_2369 {t : ℝ} (ht : 0 < t) : x.add x' t = x t ⊓ x' t := ite_eq_right ht.not_ge

theorem aux_le_lem_6178 (hd : Disjoint I I') (hx : AuxNs2717 I x) (hx' : AuxNs2717 I' x') : ∃ C : ℝ, ∀ j, #(I ∪ I') ≤ j →
    |integralFinsetDef_2 (x.add x') (I ∪ I') j - (integralFinsetDef_2 x I j + integralFinsetDef_2 x' I' j)| ≤ C * (aux_sym_197 j * (j + 1)) := by
  obtain ⟨C, hC⟩ := le_of_finset_lem_114 I I' hd
  have hp := (hx.add hx').1.1
  have hE : ∀ e ∈ aux_sym_2134 x ∪ aux_sym_2134 x' ∪ aux_sym_2134 (x.add x'), 0 < e := fun e he => by
    simp only [mem_union] at he
    rcases he with (he | he) | he <;> exact aux_sym_486 he
  obtain ⟨n, e, he, h0, h_step_42209⟩ := aux_lem_16527 hE
  refine ⟨(∑ α : Fin n, (e α.succ - e α.castSucc)) * C / 2, fun j hj => ?_⟩
  rw [sum_of_finset_lem_2 hp e he h0 (h_step_42209 ▸ (aux_lem_1691 hp).mono subset_union_right hE),
    sum_of_finset_lem_2 hx.1.1 e he h0 (h_step_42209 ▸ (aux_lem_1691 hx.1.1).mono (subset_union_left.trans subset_union_left) hE),
    sum_of_finset_lem_2 hx'.1.1 e he h0
      (h_step_42209 ▸ (aux_lem_1691 hx'.1.1).mono (subset_union_right.trans subset_union_left) hE),
    ← mul_add, ← mul_sub, ← sum_add_distrib, ← sum_sub_distrib, abs_mul, abs_of_pos (half_pos (aux_sym_6118 j))]
  calc _ ≤ aux_sym_197 j / 2 * ∑ α : Fin n, (e α.succ - e α.castSucc) * (C * (j + 1)) := by
        refine mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun α _ => ?_))
          (half_pos (aux_sym_6118 j)).le
        have hα : 0 < e α.succ := h0 ▸ he α.succ_pos
        have aux_sym_5024 : 0 ≤ e α.succ - e α.castSucc := sub_nonneg.2 (he α.castSucc_lt_succ).le
        obtain ⟨h₁, h₂⟩ := hC j hj _ _ (hx.2.pos _ hα) (hx'.2.pos _ hα)
        rw [← mul_add, ← mul_sub, abs_mul, abs_of_nonneg aux_sym_5024, aux_eq_lem_2369 hα, abs_sub_comm,
          abs_of_nonneg (sub_nonneg.2 h₁)]
        exact mul_le_mul_of_nonneg_left (by linarith) aux_sym_5024
    _ = _ := by rw [← sum_mul]; ring

theorem option_of_finset_lem (I : Finset auxDef_9505) (j : ℕ) (x : aux_sym_1917 auxDef_9505) (E : Finset ℝ) :
    AuxNs5165 (aux_sym_10393 I j x E) fun ω => Option.rec ω fun e => ω.aux_sym_5829 (x e) where
  one _ := by classical exact ite_eq_left ⟨rfl, fun _ => rfl⟩
  zero _ _ h := by
    classical
    refine ite_eq_right fun H => h (funext ?_)
    rintro (_ | e)
    exacts [H.1, H.2 e]
  wt _ _ := rfl

theorem norm_eq_lem_68 (a : ℝ) : ‖(!₂[a, 0] : AuxNs119)‖ = |a| := by
  simp [EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs]

theorem aux_le_lem_10541 {R : ℝ} (hR : 0 ≤ R) (h : ∀ e ∈ E, |e| ≤ R) : (aux_sym_10393 I j x E).aux_sym_6549 ≤ R * aux_sym_197 j := by
  refine Real.iSup_le ?_ (mul_nonneg hR (aux_sym_6118 j).le)
  rintro (_ | e)
  · exact norm_zero.trans_le (mul_nonneg hR (aux_sym_6118 j).le)
  · refine (norm_eq_lem_68 _).trans_le ?_
    rw [abs_mul, abs_of_pos (aux_sym_6118 j)]
    exact mul_le_mul_of_nonneg_right (h e e.2) (aux_sym_6118 j).le

theorem tendsto_nhds_of_finset_lem_9 (I : Finset auxDef_9505) (x : aux_sym_1917 auxDef_9505) :
    Tendsto (fun j => (aux_sym_10296 I j x).aux_sym_6549) atTop (𝓝 0) := by
  have h := tendsto_nhds_lem_289.const_mul (∑ e ∈ aux_sym_2134 x, |e|)
  rw [mul_zero] at h
  exact squeeze_zero (fun j => aux_sym_340.aux_le_lem_8747 _) (fun j => aux_le_lem_10541 (sum_nonneg fun _ _ => abs_nonneg _)
    fun e he => single_le_sum (f := fun e : ℝ => |e|) (fun _ _ => abs_nonneg _) he) h

private theorem aux_lem_26069 {e : aux_sym_340 (aux_sym_8238 I j)} {ψ} (he : AuxNs5165 e ψ) (hd : ∀ l, e.d l = 0) (hw : e.aux_sym_6643 = 0)
    (l₀ : e.L) (h₀ : ∀ ω ω', ψ ω l₀ = ψ ω' l₀ → ω = ω') : e.AuxNs5089 :=
  ⟨aux_lem_20382 he (AuxNs5165.aux_decl_189 _) (fun l => .inl (hd l)) (fun l _ _ h => by rw [h () (hd l).symm]) hw.le,
    aux_lem_20382 (AuxNs5165.aux_decl_189 _) he (fun _ => .inl rfl) (fun _ _ _ h => h₀ _ _ (h l₀ (hd l₀))) hw.ge⟩

theorem aux_lem_11482 : (aux_sym_10296 I j aux_sym_1917.aux_sym_256).AuxNs5089 := by
  refine aux_lem_26069 (option_of_finset_lem _ _ _ _) ?_ (neg_eq_zero.2 aux_eq_zero_lem_1965) none fun _ _ h => h
  rintro (_ | ⟨e, he⟩)
  · rfl
  · simp [aux_eq_lem_10153] at he

theorem aux_lem_20564 : (aux_sym_10296 I j x).aux_sym_159.Eqv (aux_sym_10296 I j x) := by
  have hd : ∀ l, (aux_sym_10296 I j x).aux_sym_159.d l = (aux_sym_10296 I j x).d l := by
    rintro (_ | e) <;> ext i <;> fin_cases i <;> simp [aux_sym_340.aux_sym_159, aux_sym_10296, aux_sym_10393, aux_sym_4445]
  exact ⟨aux_lem_20382 (option_of_finset_lem _ _ _ _).aux_sym_159 (option_of_finset_lem _ _ _ _) (fun l => .inr ⟨l, (hd l).symm⟩)
      (fun l _ _ h => h l (hd l).symm) le_rfl,
    aux_lem_20382 (option_of_finset_lem _ _ _ _) (option_of_finset_lem _ _ _ _).aux_sym_159 (fun l => .inr ⟨l, hd l⟩) (fun l _ _ h => h l (hd l)) le_rfl⟩

theorem aux_lem_27322 (hx : x.AuxNs392) {y : ℝ} (hy : 0 ≤ y) : (aux_sym_10296 I j (aux_decl_870 x y)).Eqv ((aux_sym_10296 I j x).aux_sym_226 y) := by
  rcases hy.eq_or_lt with rfl | hy
  · have h : ((aux_sym_10296 I j x).aux_sym_226 0).AuxNs5089 :=
      aux_lem_26069 ((option_of_finset_lem _ _ _ _).aux_sym_226 0) (fun l => zero_smul ℝ _) (zero_mul _) none fun _ _ h => h
    rw [aux_decl_870, ite_eq_left le_rfl]
    exact ⟨aux_lem_11482.1.trans h.2, h.1.trans aux_lem_11482.2⟩
  rw [aux_decl_870, ite_eq_right hy.not_ge]
  have hw : (aux_sym_10296 I j (x.aux_sym_226 y)).aux_sym_6643 = ((aux_sym_10296 I j x).aux_sym_226 y).aux_sym_6643 :=
    (congrArg Neg.neg (aux_eq_lem_13417 hy)).trans (mul_neg _ _).symm
  have hd : ∀ (e : aux_sym_2134 x) (e' : aux_sym_2134 (x.aux_sym_226 y)), y * e = e' →
      ((aux_sym_10296 I j x).aux_sym_226 y).d (some e) = (aux_sym_10296 I j (x.aux_sym_226 y)).d (some e') := fun e e' h => by
    ext i
    fin_cases i <;> simp [aux_sym_340.aux_sym_226, aux_sym_10296, aux_sym_10393, ← h, mul_assoc]
  have hx' : ∀ (e e' : ℝ), y * e = e' → x.aux_sym_226 y e' = x e := fun e e' h => by
    rw [← h, aux_sym_1917.aux_sym_226, mul_div_cancel_left₀ _ hy.ne']
  have h₀ : ((aux_sym_10296 I j x).aux_sym_226 y).d none = 0 := smul_zero y
  have down : ∀ e' : aux_sym_2134 (x.aux_sym_226 y), ∃ e : aux_sym_2134 x, y * e = e' := fun e' =>
    have h : y * (e' / y) = e' := mul_div_cancel₀ _ hy.ne'
    ⟨⟨e' / y, (aux_iff_lem_513 hx hy).1 (h.symm ▸ e'.2)⟩, h⟩
  refine ⟨aux_lem_20382 (option_of_finset_lem _ _ _ _) ((option_of_finset_lem _ _ _ _).aux_sym_226 y) ?_ ?_ hw.le,
    aux_lem_20382 ((option_of_finset_lem _ _ _ _).aux_sym_226 y) (option_of_finset_lem _ _ _ _) ?_ ?_ hw.ge⟩
  · rintro (_ | e')
    · exact .inl rfl
    · exact .inr ⟨some _, hd _ _ (down e').choose_spec⟩
  · rintro (_ | e') ω ω' h
    · exact h none h₀
    · obtain ⟨e, he⟩ := down e'
      change ω.aux_sym_5829 (x.aux_sym_226 y e') = ω'.aux_sym_5829 (x.aux_sym_226 y e')
      rw [hx' _ _ he]
      exact h (some e) (hd _ _ he)
  · rintro (_ | e)
    · exact .inl h₀
    · exact .inr ⟨some ⟨_, (aux_iff_lem_513 hx hy).2 e.2⟩, (hd _ _ rfl).symm⟩
  · rintro (_ | e) ω ω' h
    · exact h none h₀.symm
    · change ω.aux_sym_5829 (x e) = ω'.aux_sym_5829 (x e)
      rw [← hx' e _ rfl]
      exact h (some ⟨_, (aux_iff_lem_513 hx hy).2 e.2⟩) (hd _ _ rfl).symm

end aux_sym_4249.AuxNs65.AuxNs5422
