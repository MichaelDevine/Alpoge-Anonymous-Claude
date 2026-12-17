module

public import Proofs.Matrix.MatrixTendstoEventually13
public import Proofs.Topology.FilterLogFinsetInjective2
public import Proofs.Matrix.MatrixFilterEnnreal2
public import Proofs.Matrix.MatrixFilterExpDefs2

@[expose] public section

open Finset Filter Topology MeasureTheory
noncomputable section
namespace aux_sym_4249.AuxNs65.AuxNs5422

variable {I I' : Finset auxDef_9505} {x x' : aux_sym_1917 auxDef_9505} {j : ℕ} {E E' : Finset ℝ}

private theorem aux_lem_1783 (h : AuxNs6574 x E) (h' : AuxNs6574 x E') {e : ℝ} (he : e ∉ E') :
    AuxNs6574 x (E.erase e) := by
  refine ⟨fun f hf => h.1 f (mem_of_mem_erase hf), fun s t hs hst hE => ?_⟩
  by_cases hout : e < s ∨ t ≤ e
  · refine h.2 s t hs hst fun f hf => ?_
    by_cases hfe : f = e
    · exact hfe ▸ hout
    · exact hE f (mem_erase.2 ⟨hfe, hf⟩)
  push Not at hout
  obtain ⟨e', aux_sym_7719, aux_sym_2099⟩ := ((insert t E').filter (e < ·)).exists_min_image id
    ⟨t, mem_filter.2 ⟨mem_insert_self _ _, hout.2⟩⟩
  obtain ⟨h_step_44866, hee'⟩ := mem_filter.1 aux_sym_7719
  have h_step_26955 : e' ≤ t := aux_sym_2099 t (mem_filter.2 ⟨mem_insert_self _ _, hout.2⟩)
  have h1 : x s = x e := h.2 s e hs hout.1 fun f hf => by
    by_cases hfe : f = e
    · exact Or.inr hfe.ge
    · exact (hE f (mem_erase.2 ⟨hfe, hf⟩)).imp_right fun htf => hout.2.le.trans htf
  have h2 : x e = x e' := h'.2 e e' (hs.trans_le hout.1) hee'.le fun f hf => by
    rcases lt_or_gt_of_ne (ne_of_mem_of_not_mem hf he) with hfe | hfe
    · exact Or.inl hfe
    · exact Or.inr (aux_sym_2099 f (mem_filter.2 ⟨mem_insert_of_mem hf, hfe⟩))
  have h3 : x e' = x t := h.2 e' t (hs.trans_le (hout.1.trans hee'.le)) h_step_26955 fun f hf => by
    by_cases hfe : f = e
    · exact Or.inl (hfe ▸ hee')
    · exact (hE f (mem_erase.2 ⟨hfe, hf⟩)).imp_left fun aux_sym_6822 => aux_sym_6822.trans_le (hout.1.trans hee'.le)
  rw [h1, h2, h3]

open Classical in
private theorem mem_of_finset_lem_75 (E : Finset ℝ) (h : AuxNs6574 x E) :
    AuxNs6574 x (E.filter fun e => ∀ E', AuxNs6574 x E' → e ∈ E') := by
  induction E using Finset.strongInduction with
  | H E ih =>
    by_cases aux_sym_3246 : ∀ e ∈ E, ∀ E', AuxNs6574 x E' → e ∈ E'
    · rwa [filter_true_of_mem aux_sym_3246]
    push Not at aux_sym_3246
    obtain ⟨e, heE, E', h_step_42058, he⟩ := aux_sym_3246
    have := ih _ (erase_ssubset heE) (aux_lem_1783 h h_step_42058 he)
    have aux_sym_8036 : e ∉ E.filter fun e => ∀ E', AuxNs6574 x E' → e ∈ E' :=
      fun hm => he ((mem_filter.1 hm).2 E' h_step_42058)
    rwa [filter_erase, erase_eq_of_notMem aux_sym_8036] at this

theorem aux_lem_7371 (h : AuxNs6574 x E) : AuxNs6574 x (aux_sym_2134 x) := by
  have hex : ∃ E, AuxNs6574 x E := ⟨E, h⟩
  rw [aux_sym_2134, dite_eq_left_of_eq_true (eq_true hex)]
  exact mem_of_finset_lem_75 _ hex.choose_spec

theorem aux_lem_1691 (hx : x.AuxNs392) : AuxNs6574 x (aux_sym_2134 x) :=
  aux_lem_7371 (aux_exists_lem_337 hx).choose_spec

open Classical in
theorem aux_subset_lem_89 (h : AuxNs6574 x E) : aux_sym_2134 x ⊆ E := by
  intro e he
  rw [aux_sym_2134, dite_eq_left_of_eq_true (eq_true ⟨E, h⟩)] at he
  exact (mem_filter.1 he).2 E h

open Classical in
theorem aux_sym_486 {e : ℝ} (he : e ∈ aux_sym_2134 x) : 0 < e := by
  rw [aux_sym_2134] at he
  split_ifs at he with h
  · exact h.choose_spec.1 e (mem_filter.1 he).1
  · simp at he

theorem aux_eq_lem_13060 {t : ℝ} (ht : 0 < t) : (aux_sym_1917.aux_sym_256 : aux_sym_1917 auxDef_9505) t = ⊤ := by
  simp [aux_sym_1917.aux_sym_256, aux_sym_1917.F, not_le.2 ht]

theorem aux_eq_lem_10153 : aux_sym_2134 aux_sym_1917.aux_sym_256 = ∅ :=
  subset_empty.1 <| aux_subset_lem_89 ⟨by simp, fun s t hs hst _ => by
    rw [aux_eq_lem_13060 hs, aux_eq_lem_13060 (hs.trans_le hst)]⟩

theorem aux_eq_zero_lem_1965 : integralFinsetDef_2 aux_sym_1917.aux_sym_256 I j = 0 := by
  rw [integralFinsetDef_2, setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) => by
    rw [aux_eq_lem_13060 ht, aux_eq_zero_lem_1922]]
  simp

private theorem aux_lem_5191 (h : AuxNs6574 x E) {y : ℝ} (hy : 0 < y) :
    AuxNs6574 (x.aux_sym_226 y) (E.image (y * ·)) := by
  refine ⟨by simpa using fun e he => mul_pos hy (h.1 e he), fun s t hs hst hE => ?_⟩
  refine h.2 (s / y) (t / y) (div_pos hs hy) (div_le_div_of_nonneg_right hst hy.le) fun e he => ?_
  rcases hE (y * e) (mem_image_of_mem _ he) with h' | h'
  · exact Or.inl ((lt_div_iff₀' hy).2 h')
  · exact Or.inr ((div_le_iff₀' hy).2 h')

theorem aux_iff_lem_513 (hx : x.AuxNs392) {y : ℝ} (hy : 0 < y) {e : ℝ} :
    y * e ∈ aux_sym_2134 (x.aux_sym_226 y) ↔ e ∈ aux_sym_2134 x := by
  have hb := aux_lem_5191 (aux_lem_1691 hx) hy
  have h_step_14939 : (x.aux_sym_226 y).aux_sym_226 y⁻¹ = x := by
    funext t
    simp only [aux_sym_1917.aux_sym_226, div_inv_eq_mul, mul_div_assoc, div_self hy.ne', mul_one]
  constructor
  · intro he
    obtain ⟨f, hf, hfe⟩ := mem_image.1 (aux_subset_lem_89 hb he)
    rwa [mul_left_cancel₀ hy.ne' hfe] at hf
  · intro he
    have hb' := aux_lem_5191 (aux_lem_7371 hb) (inv_pos.2 hy)
    rw [h_step_14939] at hb'
    obtain ⟨f, hf, hfe⟩ := mem_image.1 (aux_subset_lem_89 hb' he)
    rwa [← hfe, mul_inv_cancel_left₀ hy.ne']

theorem aux_eq_lem_13417 {y : ℝ} (hy : 0 < y) : integralFinsetDef_2 (x.aux_sym_226 y) I j = y * integralFinsetDef_2 x I j := by
  have := integral_comp_mul_right_Ioi (fun t => aux_sym_9555 (x t) I j) 0 (inv_pos.2 hy)
  simp only [zero_mul, inv_inv, smul_eq_mul] at this
  simp only [integralFinsetDef_2, aux_sym_1917.aux_sym_226, div_eq_mul_inv, this]
  ring

theorem aux_lem_16527 (hE : ∀ e ∈ E, 0 < e) : ∃ (n : ℕ) (e : Fin (n + 1) → ℝ),
    StrictMono e ∧ e 0 = 0 ∧ univ.image (fun α : Fin n => e α.succ) = E := by
  refine ⟨_, Fin.cons 0 (E.orderEmbOfFin rfl), Fin.strictMono_cons.2
    ⟨fun α => hE _ (orderEmbOfFin_mem _ _ _), (E.orderEmbOfFin rfl).strictMono⟩, rfl, ?_⟩
  simp [image_orderEmbOfFin_univ]

theorem aux_sym_6118 (j : ℕ) : 0 < aux_sym_197 j := Real.sqrt_pos.2 (by positivity)

theorem aux_eq_lem_14219 (j : ℕ) : aux_sym_197 j ^ 2 = 2 / 2 ^ j := Real.sq_sqrt (by positivity)

theorem tendsto_nhds_lem_277 : Tendsto (fun j : ℕ => aux_sym_197 j * (j + 1)) atTop (𝓝 0) := by
  have h := ((tendsto_pow_const_div_const_pow_of_one_lt 2 one_lt_two).comp
    (tendsto_add_atTop_nat 1)).const_mul 4
  rw [mul_zero] at h
  have h' := (Real.continuous_sqrt.tendsto 0).comp h
  rw [Real.sqrt_zero] at h'
  refine h'.congr fun j => ?_
  simp only [Function.comp_apply]
  rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by have := aux_sym_6118 j; positivity), mul_pow, aux_eq_lem_14219]
  push_cast
  rw [pow_succ]
  field_simp
  ring

theorem tendsto_nhds_lem_289 : Tendsto aux_sym_197 atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds tendsto_nhds_lem_277
    (fun j => (aux_sym_6118 j).le) fun j => le_mul_of_one_le_right (aux_sym_6118 j).le (by simp)

theorem aux_eq_lem_2369 {t : ℝ} (ht : 0 < t) : x.add x' t = x t ⊓ x' t :=
  by simp [aux_sym_1917.add, not_le.2 ht]

theorem aux_le_lem_6178 (hd : Disjoint I I') (hx : AuxNs2717 I x) (hx' : AuxNs2717 I' x') : ∃ C : ℝ, ∀ j,
    #(I ∪ I') ≤ j → |integralFinsetDef_2 (x.add x') (I ∪ I') j - (integralFinsetDef_2 x I j + integralFinsetDef_2 x' I' j)| ≤
      C * (aux_sym_197 j * (j + 1)) := by
  obtain ⟨C, hC⟩ := le_of_finset_lem_114 I I' hd
  have hp : (x.add x').AuxNs392 := ⟨_, (hx.add hx').2⟩
  have hpos : ∀ e ∈ aux_sym_2134 x ∪ aux_sym_2134 x' ∪ aux_sym_2134 (x.add x'), 0 < e := by
    simp only [mem_union]
    rintro e ((h | h) | h) <;> exact aux_sym_486 h
  obtain ⟨n, e, hmono, h0, h_step_5657⟩ := aux_lem_16527 hpos
  have hb : ∀ z : aux_sym_1917 auxDef_9505, z.AuxNs392 → aux_sym_2134 z ⊆ aux_sym_2134 x ∪ aux_sym_2134 x' ∪ aux_sym_2134 (x.add x') →
      AuxNs6574 z (univ.image fun α : Fin n => e α.succ) := fun z hz hs =>
    h_step_5657 ▸ (aux_lem_1691 hz).mono hs hpos
  have hxp : x.AuxNs392 := ⟨I, hx.2⟩
  have h_step_43898 : x'.AuxNs392 := ⟨I', hx'.2⟩
  refine ⟨(∑ α : Fin n, (e α.succ - e α.castSucc)) * C / 2, fun j hj => ?_⟩
  rw [sum_of_finset_lem_2 hp e hmono h0 (hb _ hp (by intro; simp +contextual)),
    sum_of_finset_lem_2 hxp e hmono h0 (hb _ hxp (by intro; simp +contextual)),
    sum_of_finset_lem_2 h_step_43898 e hmono h0 (hb _ h_step_43898 (by intro; simp +contextual)),
    ← mul_add, ← mul_sub, ← sum_add_distrib, ← sum_sub_distrib, abs_mul,
    abs_of_pos (by have := aux_sym_6118 j; positivity)]
  have aux_sym_5024 : ∀ α : Fin n, 0 ≤ e α.succ - e α.castSucc := fun α =>
    sub_nonneg.2 (hmono.monotone (Fin.castSucc_le_succ α))
  refine (mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun α _ =>
    (?_ : _ ≤ (e α.succ - e α.castSucc) * (C * (j + 1)))))
      (by have := aux_sym_6118 j; positivity)).trans_eq (by rw [← sum_mul]; ring)
  have he0 : 0 < e α.succ := h0 ▸ hmono (Fin.succ_pos α)
  rw [← mul_add, ← mul_sub, abs_mul, abs_of_nonneg (aux_sym_5024 α), aux_eq_lem_2369 he0]
  obtain ⟨h1, h2⟩ := hC j hj _ _ (hx.2.pos _ he0) (hx'.2.pos _ he0)
  exact mul_le_mul_of_nonneg_left (abs_le.2 ⟨by linarith, by linarith⟩) (aux_sym_5024 α)

theorem option_of_finset_lem (I : Finset auxDef_9505) (j : ℕ) (x : aux_sym_1917 auxDef_9505) (E : Finset ℝ) :
    AuxNs5165 (aux_sym_10393 I j x E) fun ω => Option.rec ω fun e => ω.aux_sym_5829 (x e) := by
  refine ⟨fun ω => by simp [aux_sym_10393], fun ω z hz => ?_, fun _ _ => rfl⟩
  simp only [aux_sym_10393, ite_eq_right_iff, one_ne_zero, imp_false, not_and]
  refine fun h1 h2 => hz (funext fun o => ?_)
  cases o with
  | none => exact h1
  | some e => exact h2 e

theorem norm_eq_lem_68 (a : ℝ) : ‖(!₂[a, 0] : AuxNs119)‖ = |a| := by
  simp [EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs]

theorem aux_le_lem_10541 {R : ℝ} (hR : 0 ≤ R) (h : ∀ e ∈ E, |e| ≤ R) :
    (aux_sym_10393 I j x E).aux_sym_6549 ≤ R * aux_sym_197 j := by
  have hw := aux_sym_6118 j
  refine Real.iSup_le (fun l => ?_) (by positivity)
  rcases l with _ | ⟨e, he⟩
  · simp [aux_sym_10393, mul_nonneg hR hw.le]
  · simp only [aux_sym_10393, Option.elim_some, norm_eq_lem_68, abs_mul, abs_of_pos hw]
    exact mul_le_mul_of_nonneg_right (h e he) hw.le

theorem tendsto_nhds_of_finset_lem_9 (I : Finset auxDef_9505) (x : aux_sym_1917 auxDef_9505) :
    Tendsto (fun j => (aux_sym_10296 I j x).aux_sym_6549) atTop (𝓝 0) := by
  have hR : 0 ≤ ∑ e ∈ aux_sym_2134 x, |e| := sum_nonneg fun _ _ => abs_nonneg _
  have h := tendsto_nhds_lem_289.const_mul (∑ e ∈ aux_sym_2134 x, |e|)
  rw [mul_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun j => Real.iSup_nonneg fun _ => norm_nonneg _) fun j => aux_le_lem_10541 hR fun e he => ?_
  exact single_le_sum (f := fun e => |e|) (fun _ _ => abs_nonneg _) he

private theorem aux_lem_32515 {A : Type} {e : aux_sym_340 A} {ψ} (he : AuxNs5165 e ψ) (t : ℝ) : AuxNs5165 (e.aux_sym_226 t) ψ :=
  ⟨he.one, he.zero, fun l z => by simp [aux_sym_340.aux_sym_226, he.wt l z]⟩

private theorem aux_lem_26069 {e : aux_sym_340 (aux_sym_8238 I j)} {ψ} (he : AuxNs5165 e ψ) (hd : ∀ l, e.d l = 0)
    (hw : e.aux_sym_6643 = 0) (l₀ : e.L) (h₀ : ∀ ω ω', ψ ω l₀ = ψ ω' l₀ → ω = ω') : e.AuxNs5089 :=
  ⟨aux_lem_20382 he (AuxNs5165.aux_decl_189 _) (fun l => Or.inl (hd l))
      (fun l β β' h => by rw [h () (hd l).symm]) hw.le,
    aux_lem_20382 (AuxNs5165.aux_decl_189 _) he (fun _ => Or.inl rfl)
      (fun _ β β' h => h₀ β β' (h l₀ (hd l₀))) hw.ge⟩

theorem aux_lem_11482 : (aux_sym_10296 I j aux_sym_1917.aux_sym_256).AuxNs5089 := by
  refine aux_lem_26069 (option_of_finset_lem I j _ _) (fun l => ?_) (by simp [aux_sym_10296, aux_sym_10393, aux_eq_zero_lem_1965]) none
    fun _ _ h => h
  rcases l with _ | ⟨e, he⟩
  · rfl
  · simp [aux_eq_lem_10153] at he

theorem aux_lem_20564 : (aux_sym_10296 I j x).aux_sym_159.Eqv (aux_sym_10296 I j x) := by
  have hd : ∀ l, aux_sym_4445 ((aux_sym_10296 I j x).d l) = (aux_sym_10296 I j x).d l := by
    rintro (_ | e) <;> ext i <;> fin_cases i <;> simp [aux_sym_10296, aux_sym_10393, aux_sym_4445]
  have he := option_of_finset_lem I j x (aux_sym_2134 x)
  have hf : AuxNs5165 (aux_sym_10296 I j x).aux_sym_159 fun ω => Option.rec ω fun e => ω.aux_sym_5829 (x e) :=
    ⟨he.one, he.zero, he.wt⟩
  exact ⟨aux_lem_20382 hf he (fun l => Or.inr ⟨l, (hd l).symm⟩) (fun l _ _ h => h l (hd l).symm) le_rfl,
    aux_lem_20382 he hf (fun l => Or.inr ⟨l, hd l⟩) (fun l _ _ h => h l (hd l)) le_rfl⟩

theorem aux_lem_27322 (hx : x.AuxNs392) {y : ℝ} (hy : 0 ≤ y) :
    (aux_sym_10296 I j (aux_decl_870 x y)).Eqv ((aux_sym_10296 I j x).aux_sym_226 y) := by
  have hs := aux_lem_32515 (option_of_finset_lem I j x (aux_sym_2134 x)) y
  rcases hy.eq_or_lt with rfl | hy
  · have h0 : ((aux_sym_10296 I j x).aux_sym_226 0).AuxNs5089 :=
      aux_lem_26069 hs (fun _ => zero_smul _ _) (zero_mul _) none fun _ _ h => h
    rw [show aux_decl_870 x 0 = aux_sym_1917.aux_sym_256 by simp [aux_decl_870]]
    exact ⟨Relation.ReflTransGen.trans aux_lem_11482.1 h0.2,
      Relation.ReflTransGen.trans h0.1 aux_lem_11482.2⟩
  rw [show aux_decl_870 x y = x.aux_sym_226 y by simp [aux_decl_870, not_le.2 hy]]
  have hA := option_of_finset_lem I j (x.aux_sym_226 y) (aux_sym_2134 (x.aux_sym_226 y))
  have hm : ∀ f ∈ aux_sym_2134 (x.aux_sym_226 y), f / y ∈ aux_sym_2134 x := fun f hf =>
    (aux_iff_lem_513 hx hy).1 (by rwa [mul_div_cancel₀ _ hy.ne'])
  have hw : (aux_sym_10296 I j (x.aux_sym_226 y)).aux_sym_6643 = ((aux_sym_10296 I j x).aux_sym_226 y).aux_sym_6643 := by
    simp [aux_sym_10296, aux_sym_10393, aux_sym_340.aux_sym_226, aux_eq_lem_13417 hy]
  refine ⟨aux_lem_20382 hA hs ?_ ?_ hw.le, aux_lem_20382 hs hA ?_ ?_ hw.ge⟩
  · rintro (_ | ⟨f, hf⟩)
    · exact Or.inl rfl
    · refine Or.inr ⟨some ⟨f / y, hm f hf⟩, ?_⟩
      ext i; fin_cases i <;> simp [aux_sym_10296, aux_sym_10393, aux_sym_340.aux_sym_226]; field_simp
  · rintro (_ | ⟨f, hf⟩) β β' h
    · exact h none (by simp [aux_sym_10296, aux_sym_10393, aux_sym_340.aux_sym_226])
    · have := h (some ⟨f / y, hm f hf⟩) (by
        ext i; fin_cases i <;> simp [aux_sym_10296, aux_sym_10393, aux_sym_340.aux_sym_226]; field_simp)
      exact this
  · rintro (_ | ⟨e, he⟩)
    · exact Or.inl (by simp [aux_sym_10296, aux_sym_10393, aux_sym_340.aux_sym_226])
    · refine Or.inr ⟨some ⟨y * e, (aux_iff_lem_513 hx hy).2 he⟩, ?_⟩
      ext i; fin_cases i <;> simp [aux_sym_10296, aux_sym_10393, aux_sym_340.aux_sym_226]; ring
  · rintro (_ | ⟨e, he⟩) β β' h
    · exact h none (by simp [aux_sym_10296, aux_sym_10393, aux_sym_340.aux_sym_226])
    · have := h (some ⟨y * e, (aux_iff_lem_513 hx hy).2 he⟩) (by
        ext i; fin_cases i <;> simp [aux_sym_10296, aux_sym_10393, aux_sym_340.aux_sym_226]; ring)
      simp only [aux_sym_1917.aux_sym_226, mul_div_cancel_left₀ _ hy.ne'] at this
      exact this

end aux_sym_4249.AuxNs65.AuxNs5422
