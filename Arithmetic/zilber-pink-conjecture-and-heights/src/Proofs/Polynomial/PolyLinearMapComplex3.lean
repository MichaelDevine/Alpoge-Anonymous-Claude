import Proofs.MvPolynomial.MvpolyMatrixDet53

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_2662.F.PolyLinearMapNs2

noncomputable section

open Filter Topology Polynomial

def polyComplexSumDef_4 (d : ℕ) (c : Fin d → ℂ) : ℂ[X] := Polynomial.X ^ d + ∑ i : Fin d, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)

theorem poly_complex_lt_lem (d : ℕ) (c : Fin d → ℂ) :
    (∑ i : Fin d, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)).degree < (Polynomial.X ^ d : ℂ[X]).degree := by
  rw [degree_X_pow]
  exact degree_sum_fin_lt c

theorem poly_of_complex_lem (d : ℕ) (c : Fin d → ℂ) : (polyComplexSumDef_4 d c).Monic :=
  (monic_X_pow d).add_of_left (poly_complex_lt_lem d c)

theorem poly_eq_of_complex_lem_3 (d : ℕ) (c : Fin d → ℂ) : (polyComplexSumDef_4 d c).natDegree = d := by
  unfold polyComplexSumDef_4
  rw [natDegree_add_eq_left_of_degree_lt (poly_complex_lt_lem d c), natDegree_X_pow]

theorem eval_sum_eq_of_complex_lem (d : ℕ) (c : Fin d → ℂ) (z : ℂ) :
    (polyComplexSumDef_4 d c).eval z = z ^ d + ∑ i : Fin d, c i * z ^ (i : ℕ) := by
  simp [polyComplexSumDef_4, eval_finsetSum]

def complexFinsetDef_14 (d : ℕ) (c : Fin d → ℂ) : Finset ℂ := (polyComplexSumDef_4 d c).roots.toFinset

theorem sum_iff_of_complex_lem_2 (d : ℕ) (c : Fin d → ℂ) (z : ℂ) :
    z ∈ complexFinsetDef_14 d c ↔ z ^ d + ∑ i : Fin d, c i * z ^ (i : ℕ) = 0 := by
  rw [complexFinsetDef_14, Multiset.mem_toFinset, mem_roots (poly_of_complex_lem d c).ne_zero, IsRoot, eval_sum_eq_of_complex_lem]

theorem card_le_of_complex_lem_4 (d : ℕ) (c : Fin d → ℂ) : (complexFinsetDef_14 d c).card ≤ d :=
  (Multiset.toFinset_card_le _).trans ((card_roots' _).trans (poly_eq_of_complex_lem_3 d c).le)

theorem norm_card_le_of_complex_lem_25 (z : ℂ) (δ : ℝ) (hδ : 0 ≤ δ) (s : Multiset ℂ) :
    (∀ a ∈ s, δ ≤ ‖z - a‖) → δ ^ Multiset.card s ≤ ‖(s.map fun a => z - a).prod‖ := by
  induction s using Multiset.induction_on with
  | empty => intro _; simp
  | cons a s ih =>
    intro h
    rw [Multiset.map_cons, Multiset.prod_cons, norm_mul, Multiset.card_cons, pow_succ]
    have h1 := h a (Multiset.mem_cons_self a s)
    have h2 := ih fun b hb => h b (Multiset.mem_cons_of_mem hb)
    calc δ ^ Multiset.card s * δ ≤ ‖(s.map fun a => z - a).prod‖ * ‖z - a‖ :=
          mul_le_mul h2 h1 hδ (norm_nonneg _)
      _ = ‖z - a‖ * ‖(s.map fun a => z - a).prod‖ := mul_comm _ _

theorem aux_lem_23670 (d : ℕ) (hd : 1 ≤ d) (c : Fin d → ℂ) (z : ℂ) (δ : ℝ) (hδ : 0 ≤ δ)
    (h : ‖(polyComplexSumDef_4 d c).eval z‖ ≤ δ ^ d) : ∃ ρ ∈ complexFinsetDef_14 d c, ‖z - ρ‖ ≤ δ := by
  classical
  have hm := poly_of_complex_lem d c
  have hcard : Multiset.card (polyComplexSumDef_4 d c).roots = (polyComplexSumDef_4 d c).natDegree :=
    IsAlgClosed.card_roots_eq_natDegree
  have aux_sym_8036 : (complexFinsetDef_14 d c).Nonempty := by
    rw [complexFinsetDef_14, Multiset.toFinset_nonempty]
    intro h0
    rw [h0, Multiset.card_zero, poly_eq_of_complex_lem_3] at hcard
    omega
  obtain ⟨ρ, hρ, aux_sym_2099⟩ := Finset.exists_min_image (complexFinsetDef_14 d c) (fun a => ‖z - a‖) aux_sym_8036
  refine ⟨ρ, hρ, ?_⟩
  have aux_sym_8200 := prod_multiset_X_sub_C_of_monic_of_roots_card_eq hm hcard
  have aux_sym_398 : (polyComplexSumDef_4 d c).eval z = ((polyComplexSumDef_4 d c).roots.map fun a => z - a).prod := by
    conv_lhs => rw [← aux_sym_8200]
    rw [eval_multiset_prod, Multiset.map_map]
    congr 1
    apply Multiset.map_congr rfl
    intro a _
    simp
  have aux_sym_1561 := norm_card_le_of_complex_lem_25 z ‖z - ρ‖ (norm_nonneg _) (polyComplexSumDef_4 d c).roots
    (fun a ha => aux_sym_2099 a (Multiset.mem_toFinset.mpr ha))
  rw [hcard, poly_eq_of_complex_lem_3, ← aux_sym_398] at aux_sym_1561
  exact le_of_pow_le_pow_left₀ (by omega) hδ (aux_sym_1561.trans h)

def AuxNs2056 (T : ℕ → ℝ) (ρ : ℕ → ℝ) : Prop := ∀ C : ℝ, ∀ᶠ m in aux_sym_10496, ρ m ≤ T m ^ (-C)

theorem aux_le_lem_408 {T k C : ℝ} (hT : 0 < T) (hk : k ≤ T) : k * T ^ (-(C + 1)) ≤ T ^ (-C) := by
  calc k * T ^ (-(C + 1)) ≤ T * T ^ (-(C + 1)) :=
        mul_le_mul_of_nonneg_right hk (Real.rpow_nonneg hT.le _)
    _ = T ^ (-C) := by
        rw [show -C = 1 + -(C + 1) by ring, Real.rpow_add hT, Real.rpow_one]

theorem of_tendsto_filter_lem_2 {T : ℕ → ℝ} (hT : Tendsto T aux_sym_10496 atTop) {ρ : ℕ → ℝ} (hρ : AuxNs2056 T ρ)
    (k : ℝ) (hk : 0 ≤ k) : AuxNs2056 T (fun m => k * ρ m) := by
  intro C
  filter_upwards [hρ (C + 1), hT.eventually_ge_atTop (max k 1)] with m h1 h2
  have aux_sym_4786 : 0 < T m := lt_of_lt_of_le one_pos ((le_max_right _ _).trans h2)
  exact (mul_le_mul_of_nonneg_left h1 hk).trans (aux_le_lem_408 aux_sym_4786 ((le_max_left _ _).trans h2))

theorem aux_lem_28626 {T : ℕ → ℝ} (hT : Tendsto T aux_sym_10496 atTop) {ρ σ : ℕ → ℝ} (hρ : AuxNs2056 T ρ) (hσ : AuxNs2056 T σ) :
    AuxNs2056 T (fun m => ρ m + σ m) := by
  intro C
  filter_upwards [hρ (C + 1), hσ (C + 1), hT.eventually_ge_atTop 2] with m h1 h2 h3
  have aux_sym_4786 : 0 < T m := by linarith
  have := aux_le_lem_408 (C := C) aux_sym_4786 h3
  linarith

theorem aux_lem_26010 {T : ℕ → ℝ} (hT : Tendsto T aux_sym_10496 atTop) : AuxNs2056 T (fun _ => 0) := by
  intro C
  filter_upwards [hT.eventually_ge_atTop 0] with m h
  exact Real.rpow_nonneg h _

theorem sum_mem_of_finset_lem_68 {T : ℕ → ℝ} (hT : Tendsto T aux_sym_10496 atTop) {ι : Type} (s : Finset ι)
    (ρ : ι → ℕ → ℝ) (h : ∀ i ∈ s, AuxNs2056 T (ρ i)) : AuxNs2056 T (fun m => ∑ i ∈ s, ρ i m) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using aux_lem_26010 hT
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact aux_lem_28626 hT (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem of_tendsto_filter_lem_6 {T : ℕ → ℝ} (hT : Tendsto T aux_sym_10496 atTop) {ρ : ℕ → ℝ} (hρ : AuxNs2056 T ρ)
    (h0 : ∀ m, 0 ≤ ρ m) (a : ℝ) (ha : 0 < a) : AuxNs2056 T (fun m => ρ m ^ a) := by
  intro C
  filter_upwards [hρ (C / a), hT.eventually_ge_atTop 0] with m h1 h2
  calc ρ m ^ a ≤ (T m ^ (-(C / a))) ^ a := Real.rpow_le_rpow (h0 m) h1 ha.le
    _ = T m ^ (-C) := by
        rw [← Real.rpow_mul h2]
        congr 1
        field_simp

theorem eventually_lt_of_tendsto_filter_lem_2 {T : ℕ → ℝ} (hT : Tendsto T aux_sym_10496 atTop) {a ε : ℝ} (ha : 0 < a) (hε : 0 < ε) :
    ∀ᶠ m in aux_sym_10496, T m ^ (-a) < ε :=
  ((tendsto_rpow_neg_atTop ha).comp hT).eventually (gt_mem_nhds hε)

theorem of_linear_map_complex_lem_4 {N ℓ s : ℕ} {T : ℕ → ℝ} {S : AuxNs274 N ℓ} {π : aux_sym_5591 ℓ}
    {A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)} {P : Fin s → π.W N → ℂ}
    (h : aux_decl_562 T S s π A P) : linearMapComplexAnalyticDef_3 A P :=
  ⟨h.1, fun j => ⟨(h.2.2 j).1, (h.2.2 j).2.1, (h.2.2 j).2.2.1⟩⟩

theorem eq_zero_of_complex_lem_163 {N : ℕ} (u : Fin N → ℂ) : aux_sym_6659 N u = 0 := by
  funext i
  simp [aux_sym_6659, i.isLt]

theorem complex_analytic_lem_106 {r p N : ℕ} (j : Fin N) :
    AnalyticAt ℂ (fun w : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ) => w.2.2 j) 0 :=
  ((ContinuousLinearMap.proj j).comp ((ContinuousLinearMap.snd ℂ (Fin p → ℂ) (Fin N → ℂ)).comp
    (ContinuousLinearMap.snd ℂ (Fin r → ℂ) ((Fin p → ℂ) × (Fin N → ℂ))))).analyticAt 0

theorem complex_analytic_eq_zero_of_linear_map_lem (hF : linearMapComplexAnalyticDef_7) {N ℓ : ℕ} {T : ℕ → ℝ} {S : AuxNs274 N ℓ} {π : aux_sym_5591 ℓ}
    {A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)} {P : Fin N → π.W N → ℂ}
    (h : aux_decl_562 T S N π A P) :
    ∃ (d : Fin N → ℕ) (c : ∀ j, Fin (d j) → π.W N → ℂ), (∀ j i, AnalyticAt ℂ (c j i) 0) ∧
      ∀ᶠ w in 𝓝 (0 : π.W N), (∀ j, P j w = 0) → ∀ j,
        w.2.2 j ^ d j + ∑ i, c j i (w.1, w.2.1, 0) * w.2.2 j ^ (i : ℕ) = 0 := by
  choose d c hc aux_sym_398 using fun j : Fin N =>
    hF π.r π.p N N A P (of_linear_map_complex_lem_4 h) (fun w => w.2.2 j) (complex_analytic_lem_106 j)
  refine ⟨d, c, fun j i => (hc j i).1, ?_⟩
  filter_upwards [Filter.eventually_all.2 aux_sym_398,
    Filter.eventually_all.2 fun j => Filter.eventually_all.2 fun i => (hc j i).2] with w h1 h2 hP j
  have e : ∀ i, c j i w = c j i (w.1, w.2.1, 0) := fun i => by
    have := h2 j i
    simp only [eq_zero_of_complex_lem_163, map_zero] at this
    exact this
  have := h1 j hP
  rw [Finset.sum_congr rfl (fun i _ => by rw [e i])] at this
  exact this

theorem eq_zero_of_linear_map_complex_lem_9 {N ℓ s : ℕ} {T : ℕ → ℝ} {S : AuxNs274 N ℓ} {π : aux_sym_5591 ℓ}
    {A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)} {P : Fin s → π.W N → ℂ}
    (h : aux_decl_562 T S s π A P) : aux_sym_7508 S (fun m x => ∀ j, P j (π.arg m x) = 0) :=
  (Filter.eventually_all.2 fun j => (h.2.2 j).2.2.2).mono fun _ hm x hx j => (hm j x hx).1

theorem norm_lt_of_tendsto_filter_lem {N ℓ : ℕ} {T : ℕ → ℝ} (hT : Tendsto T aux_sym_10496 atTop) {S : AuxNs274 N ℓ} {π : aux_sym_5591 ℓ}
    (hB : Base T S) (hA : aux_sym_7570 T π S) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m in aux_sym_10496, ∀ x ∈ S m, ‖π.arg m x‖ < ε := by
  obtain ⟨η, hη, hb⟩ := hB
  filter_upwards [Metric.tendsto_nhds.mp π.aux_sym_4491 ε hε, hb, hA 1, eventually_lt_of_tendsto_filter_lem_2 hT hη hε,
    eventually_lt_of_tendsto_filter_lem_2 hT one_pos hε] with m h1 h2 h3 h4 h5 x hx
  rw [aux_sym_5591.arg, Prod.norm_def, Prod.norm_def]
  rw [dist_zero_right] at h1
  exact max_lt h1 (max_lt ((h3 x hx).trans_lt h5) ((h2 x hx).trans_lt h4))

theorem norm_le_lem_199 {α β γ : Type} [NormedAddCommGroup α] [NormedAddCommGroup β]
    [NormedAddCommGroup γ] (a : α) (b : β) (t : γ) : ‖((a, b, (0 : γ)) : α × β × γ)‖ ≤ ‖(a, b, t)‖ := by
  simp only [Prod.norm_def, norm_zero]
  exact max_le_max le_rfl (max_le_max le_rfl (norm_nonneg _))

theorem norm_le_lem_25 {α β γ : Type} [NormedAddCommGroup α] [NormedAddCommGroup β]
    [NormedAddCommGroup γ] (a : α) (b : β) (t : γ) :
    ‖((a, (0 : β), (0 : γ)) : α × β × γ)‖ ≤ ‖(a, b, t)‖ := by
  simp only [Prod.norm_def, norm_zero]
  exact max_le_max le_rfl (max_le_max (norm_nonneg _) (norm_nonneg _))

theorem dist_norm_eq_lem {α β γ : Type} [NormedAddCommGroup α] [NormedAddCommGroup β]
    [NormedAddCommGroup γ] (a : α) (b : β) :
    dist ((a, (0 : β), (0 : γ)) : α × β × γ) (a, b, 0) = ‖b‖ := by
  rw [dist_eq_norm]
  simp [Prod.norm_def]

theorem aux_decl_919 (hF : linearMapComplexAnalyticDef_7) : complexDef_213 := by
  intro _ N ℓ T hT S π A P hℓ aux_sym_9862 h_step_39148 h_step_18195
  subst hℓ
  obtain ⟨d, c, -, aux_sym_398⟩ := complex_analytic_eq_zero_of_linear_map_lem hF h_step_18195
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp aux_sym_398
  obtain ⟨η, hη, h_step_34892⟩ := aux_sym_9862
  have hK : ∀ᶠ m in aux_sym_10496, ((S m).card : ℝ) ≤ ∏ j, (d j : ℝ) := by
    filter_upwards [norm_lt_of_tendsto_filter_lem hT h_step_39148 h_step_18195.2.1 hε, eq_zero_of_linear_map_complex_lem_9 h_step_18195] with m h1 h2
    let R : Fin N → Finset ℂ := fun j => complexFinsetDef_14 (d j) (fun i => c j i (π.lam m, π.aux_sym_344 m 0, 0))
    have hmaps : ∀ x ∈ S m, x.1 ∈ Fintype.piFinset R := by
      intro x hx
      rw [Fintype.mem_piFinset]
      intro j
      have hx2 : x.2 = 0 := Subsingleton.elim _ _
      have := hball (y := π.arg m x) (by rw [dist_zero_right]; exact h1 x hx) (h2 x hx) j
      simp only [R, sum_iff_of_complex_lem_2]
      simpa [aux_sym_5591.arg, hx2] using this
    have hinj : Set.InjOn Prod.fst (S m : Set (X N 0)) :=
      fun x _ y _ h => Prod.ext h (Subsingleton.elim _ _)
    have h3 : (S m).card ≤ ∏ j, d j := by
      refine (Finset.card_le_card_of_injOn Prod.fst (fun x hx => hmaps x hx) hinj).trans ?_
      rw [Fintype.card_piFinset]
      exact Finset.prod_le_prod' fun j _ => card_le_of_complex_lem_4 _ _
    exact_mod_cast h3
  have h_step_10212 := ((tendsto_rpow_atTop hη).comp hT).eventually_gt_atTop (∏ j, (d j : ℝ))
  obtain ⟨m, h1, h2, h3⟩ := (h_step_34892.and (hK.and h_step_10212)).exists
  simp only [Function.comp] at h3
  linarith

theorem norm_eval_le_of_complex_lem_3 (d : ℕ) (aux_sym_741 aux_sym_3044 : Fin d → ℂ) (z : ℂ) (hz : ‖z‖ ≤ 1)
    (aux_sym_8526 : z ^ d + ∑ i, aux_sym_741 i * z ^ (i : ℕ) = 0) (L : ℝ) (hL : ∀ i, ‖aux_sym_3044 i - aux_sym_741 i‖ ≤ L) :
    ‖(polyComplexSumDef_4 d aux_sym_3044).eval z‖ ≤ d * L := by
  rw [eval_sum_eq_of_complex_lem]
  have e1 : z ^ d + ∑ i, aux_sym_3044 i * z ^ (i : ℕ) = ∑ i, (aux_sym_3044 i - aux_sym_741 i) * z ^ (i : ℕ) := by
    calc z ^ d + ∑ i, aux_sym_3044 i * z ^ (i : ℕ)
        = (z ^ d + ∑ i, aux_sym_3044 i * z ^ (i : ℕ)) - (z ^ d + ∑ i, aux_sym_741 i * z ^ (i : ℕ)) := by
          rw [aux_sym_8526, sub_zero]
      _ = ∑ i, (aux_sym_3044 i - aux_sym_741 i) * z ^ (i : ℕ) := by
          rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
          simp [sub_mul]
  rw [e1]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ i, ‖(aux_sym_3044 i - aux_sym_741 i) * z ^ (i : ℕ)‖ ≤ ∑ _i : Fin d, L := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [norm_mul, norm_pow]
        calc ‖aux_sym_3044 i - aux_sym_741 i‖ * ‖z‖ ^ (i : ℕ) ≤ L * 1 :=
              mul_le_mul (hL i) (pow_le_one₀ (norm_nonneg _) hz) (by positivity)
                ((norm_nonneg _).trans (hL i))
          _ = L := mul_one L
    _ = d * L := by simp


theorem le_of_tendsto_eventually_lem_4 {α : Type} {T : ℕ → ℝ} (hT : Tendsto T aux_sym_10496 atTop) (S : ℕ → Finset α)
    (f : ℕ → α → ℝ) (hf : ∀ m x, 0 ≤ f m x)
    (h : ∀ C : ℝ, ∀ᶠ m in aux_sym_10496, ∀ x ∈ S m, f m x ≤ T m ^ (-C)) :
    ∃ e : ℕ → ℝ, (∀ m, 0 ≤ e m) ∧ (∀ m, ∀ x ∈ S m, f m x ≤ e m) ∧ AuxNs2056 T e := by
  classical
  refine ⟨fun m => if hS : (S m).Nonempty then (S m).sup' hS (f m) else 0, fun m => ?_,
    fun m x hx => ?_, fun C => ?_⟩
  · dsimp only
    split_ifs with hS
    · obtain ⟨x, hx⟩ := hS
      exact (hf m x).trans (Finset.le_sup' (f m) hx)
    · exact le_rfl
  · dsimp only
    rw [dif_pos ⟨x, hx⟩]
    exact Finset.le_sup' (f m) hx
  · filter_upwards [h C, hT.eventually_ge_atTop 0] with m hm h0
    split_ifs with hS
    · exact Finset.sup'_le hS _ fun x hx => hm x hx
    · exact Real.rpow_nonneg h0 _

theorem aux_sym_91 {N : ℕ} {T : ℕ → ℝ} (hT : Tendsto T aux_sym_10496 atTop) (d : Fin N → ℕ) (AuxStruct224 : ℝ)
    (h_step_53154 : 0 ≤ AuxStruct224) (e : ℕ → ℝ) (he0 : ∀ m, 0 ≤ e m) (h_step_9550 : AuxNs2056 T e) :
    ∃ ρ : ℕ → ℝ, AuxNs2056 T ρ ∧ (∀ m, 0 ≤ ρ m) ∧
      ∀ j m, 1 ≤ d j → ((d j : ℝ) * AuxStruct224 * e m) ^ (1 / (d j : ℝ)) ≤ ρ m := by
  have hnn : ∀ (k : ℕ) m, 0 ≤ (k : ℝ) * AuxStruct224 * e m := fun k m =>
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) h_step_53154) (he0 m)
  refine ⟨fun m => ∑ j, (((max (d j) 1 : ℕ) : ℝ) * AuxStruct224 * e m) ^ (1 / ((max (d j) 1 : ℕ) : ℝ)),
    ?_, fun m => Finset.sum_nonneg fun j _ => Real.rpow_nonneg (hnn _ m) _, fun j m hd => ?_⟩
  · refine sum_mem_of_finset_lem_68 hT _ _ fun j _ => of_tendsto_filter_lem_6 hT
      (of_tendsto_filter_lem_2 hT h_step_9550 _ (mul_nonneg (Nat.cast_nonneg _) h_step_53154))
      (fun m => hnn _ m) _ (by positivity)
  · have h1 := Finset.single_le_sum
      (f := fun j => (((max (d j) 1 : ℕ) : ℝ) * AuxStruct224 * e m) ^ (1 / ((max (d j) 1 : ℕ) : ℝ)))
      (fun j _ => Real.rpow_nonneg (hnn _ m) _) (Finset.mem_univ j)
    simp only [max_eq_left hd] at h1
    exact h1

theorem complex_norm_le_of_finset_lem_4 {N ℓ : ℕ} (S : Finset (X N ℓ)) (R : Fin N → Finset ℂ) (ρ : ℝ)
    (hρ : 0 ≤ ρ) (K0 : ℝ) (hcard : ((Fintype.piFinset R).card : ℝ) ≤ K0)
    (PP : ∀ x ∈ S, ∀ j, ∃ r ∈ R j, ‖x.1 j - r‖ ≤ ρ) :
    ∃ F ⊆ S, (S.card : ℝ) ≤ (K0 + 1) * F.card ∧ ∃ w : Fin N → ℂ, ∀ x ∈ F, ‖x.1 - w‖ ≤ ρ := by
  classical
  let g : X N ℓ → Fin N → ℂ := fun x j =>
    if h : ∃ r ∈ R j, ‖x.1 j - r‖ ≤ ρ then h.choose else 0
  have hg : ∀ x ∈ S, ∀ j, g x j ∈ R j ∧ ‖x.1 j - g x j‖ ≤ ρ := fun x hx j => by
    simp only [g, dif_pos (PP x hx j)]
    exact (PP x hx j).choose_spec
  have hmaps : ∀ x ∈ S, g x ∈ Fintype.piFinset R := fun x hx => by
    rw [Fintype.mem_piFinset]; exact fun j => (hg x hx j).1
  rcases S.eq_empty_or_nonempty with hS | hS
  · exact ⟨∅, Finset.empty_subset _, by simp [hS], 0, by simp⟩
  · obtain ⟨x0, hx0⟩ := hS
    have ht : (Fintype.piFinset R).Nonempty := ⟨g x0, hmaps x0 hx0⟩
    obtain ⟨aux_sym_3129, -, hy0⟩ := Finset.exists_max_image (Fintype.piFinset R)
      (fun y => (S.filter fun x => g x = y).card) ht
    refine ⟨S.filter fun x => g x = aux_sym_3129, Finset.filter_subset _ _, ?_, aux_sym_3129, ?_⟩
    · have hsum := Finset.card_eq_sum_card_fiberwise (f := g) (s := S) (t := Fintype.piFinset R)
        (fun x hx => hmaps x hx)
      have hle : S.card ≤ (Fintype.piFinset R).card * (S.filter fun x => g x = aux_sym_3129).card := by
        rw [hsum]
        calc ∑ b ∈ Fintype.piFinset R, (S.filter fun x => g x = b).card
            ≤ ∑ _b ∈ Fintype.piFinset R, (S.filter fun x => g x = aux_sym_3129).card :=
              Finset.sum_le_sum hy0
          _ = (Fintype.piFinset R).card * (S.filter fun x => g x = aux_sym_3129).card := by simp
      have hle' : (S.card : ℝ) ≤
          ((Fintype.piFinset R).card : ℝ) * (S.filter fun x => g x = aux_sym_3129).card := by
        exact_mod_cast hle
      exact hle'.trans (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _))
    · intro x hx
      rw [Finset.mem_filter] at hx
      rw [pi_norm_le_iff_of_nonneg hρ]
      intro j
      have := (hg x hx.1 j).2
      rw [hx.2] at this
      simpa using this

theorem aux_lem_154 {N ℓ : ℕ} {T : ℕ → ℝ} (hT : Tendsto T aux_sym_10496 atTop) (S : AuxNs274 N ℓ) (aux_sym_9862 : aux_sym_6058 T S)
    (K0 : ℝ) (hK0 : 0 ≤ K0) (ρ : ℕ → ℝ) (h_step_51415 : AuxNs2056 T ρ)
    (h_step_48755 : ∀ᶠ m in aux_sym_10496, ∃ F ⊆ S m, ((S m).card : ℝ) ≤ (K0 + 1) * F.card ∧
      ∃ w : Fin N → ℂ, ∀ x ∈ F, ‖x.1 - w‖ ≤ ρ m) :
    ∃ S' : AuxNs274 N ℓ, AuxNs3941 S' S ∧ aux_sym_6058 T S' ∧
      ∀ C : ℝ, ∀ᶠ m in aux_sym_10496, ∃ t0 : Fin N → ℂ, ∀ x ∈ S' m, ‖x.1 - t0‖ ≤ T m ^ (-C) := by
  classical
  let aux_sym_8606 : ℕ → Finset (X N ℓ) → Prop := fun m F => F ⊆ S m ∧
    ((S m).card : ℝ) ≤ (K0 + 1) * F.card ∧ ∃ w : Fin N → ℂ, ∀ x ∈ F, ‖x.1 - w‖ ≤ ρ m
  have hG : ∀ᶠ m in aux_sym_10496, ∃ F, aux_sym_8606 m F :=
    h_step_48755.mono fun m ⟨F, h1, h2, h3⟩ => ⟨F, h1, h2, h3⟩
  let S' : AuxNs274 N ℓ := fun m => if h : ∃ F, aux_sym_8606 m F then h.choose else ∅
  refine ⟨S', fun m => ?_, ?_, fun C => ?_⟩
  · simp only [S']
    split_ifs with h
    · exact h.choose_spec.1
    · exact Finset.empty_subset _
  · obtain ⟨η, hη, h_step_34892⟩ := aux_sym_9862
    refine ⟨η / 2, by positivity, ?_⟩
    filter_upwards [h_step_34892, hG, hT.eventually_gt_atTop 0,
      ((tendsto_rpow_atTop (half_pos hη)).comp hT).eventually_ge_atTop (K0 + 1)] with m h1 h2 h3 h4
    simp only [Function.comp] at h4
    have hS' : S' m = h2.choose := dif_pos h2
    obtain ⟨-, hcard, -⟩ := h2.choose_spec
    rw [hS']
    have hsplit : T m ^ η = T m ^ (η / 2) * T m ^ (η / 2) := by
      rw [← Real.rpow_add h3]; ring_nf
    have hpos : 0 < K0 + 1 := by linarith
    have h5 : T m ^ (η / 2) * (K0 + 1) ≤ (h2.choose.card : ℝ) * (K0 + 1) := by
      calc T m ^ (η / 2) * (K0 + 1) ≤ T m ^ (η / 2) * T m ^ (η / 2) :=
            mul_le_mul_of_nonneg_left h4 (Real.rpow_nonneg h3.le _)
        _ = T m ^ η := hsplit.symm
        _ ≤ (S m).card := h1
        _ ≤ (K0 + 1) * h2.choose.card := hcard
        _ = (h2.choose.card : ℝ) * (K0 + 1) := mul_comm _ _
    exact le_of_mul_le_mul_right h5 hpos
  · filter_upwards [h_step_51415 C] with m hm
    by_cases h : ∃ F, aux_sym_8606 m F
    · obtain ⟨w, hw⟩ := h.choose_spec.2.2
      refine ⟨w, fun x hx => ?_⟩
      have hx' : x ∈ h.choose := by simpa only [S', dif_pos h] using hx
      exact (hw x hx').trans hm
    · refine ⟨0, fun x hx => ?_⟩
      simp [S', dif_neg h] at hx

theorem aux_lem_9006 (hF : linearMapComplexAnalyticDef_7) : complexDef_427 := by
  classical
  intro _ N ℓ T hT S π A P aux_sym_9862 h_step_39148 h_step_18195
  obtain ⟨d, c, hc, aux_sym_398⟩ := complex_analytic_eq_zero_of_linear_map_lem hF h_step_18195
  have hlip : ∀ j i, ∃ K : NNReal, ∃ U ∈ 𝓝 (0 : π.W N), LipschitzOnWith K (c j i) U :=
    fun j i => ((hc j i).contDiffAt (n := 1)).exists_lipschitzOnWith
  choose K U hU hL using hlip
  obtain ⟨ε0, hε0, hball⟩ := Metric.eventually_nhds_iff.mp
    (aux_sym_398.and (Filter.eventually_all.2 fun j => Filter.eventually_all.2 fun i => hU j i))
  obtain ⟨AuxStruct224, h_step_53154, h_step_10229⟩ : ∃ AuxStruct224 : ℝ, 0 ≤ AuxStruct224 ∧ ∀ j i, (K j i : ℝ) ≤ AuxStruct224 :=
    ⟨∑ j, ∑ i, (K j i : ℝ), by positivity, fun j i =>
      (Finset.single_le_sum (f := fun i => (K j i : ℝ)) (fun _ _ => by positivity)
        (Finset.mem_univ i)).trans
      (Finset.single_le_sum (f := fun j => ∑ i, (K j i : ℝ)) (fun _ _ => by positivity)
        (Finset.mem_univ j))⟩
  obtain ⟨e, he0, h_step_7478, h_step_9550⟩ := le_of_tendsto_eventually_lem_4 hT S (fun m x => ‖π.aux_sym_344 m x.2‖)
    (fun _ _ => norm_nonneg _) h_step_18195.2.1
  obtain ⟨ρ, h_step_51415, h_step_22640, h_step_44897⟩ := aux_sym_91 hT d AuxStruct224 h_step_53154 e he0 h_step_9550
  let R : Fin N → ℕ → Finset ℂ := fun j m => complexFinsetDef_14 (d j) (fun i => c j i (π.lam m, 0, 0))
  have key : ∀ m, ∀ x ∈ S m, ‖π.arg m x‖ < min ε0 1 → (∀ j, P j (π.arg m x) = 0) →
      ∀ j, ∃ r ∈ R j m, ‖x.1 j - r‖ ≤ ρ m := by
    intro m x hx hxa hP j
    have hnorm : ‖π.arg m x‖ = ‖((π.lam m, π.aux_sym_344 m x.2, x.1) : π.W N)‖ := rfl
    have ha : dist (π.arg m x) 0 < ε0 := by
      rw [dist_zero_right]; exact hxa.trans_le (min_le_left _ _)
    have aux_sym_8526 := (hball ha).1 hP j
    simp only [aux_sym_5591.arg] at aux_sym_8526
    have hlt : ‖π.arg m x‖ < ε0 := hxa.trans_le (min_le_left _ _)
    have hn1 : ‖((π.lam m, π.aux_sym_344 m x.2, 0) : π.W N)‖ < ε0 :=
      lt_of_le_of_lt ((norm_le_lem_199 _ _ _).trans_eq hnorm.symm) hlt
    have hn2 : ‖((π.lam m, 0, 0) : π.W N)‖ < ε0 :=
      lt_of_le_of_lt ((norm_le_lem_25 _ (π.aux_sym_344 m x.2) x.1).trans_eq hnorm.symm) hlt
    have ha' : ∀ i, ((π.lam m, π.aux_sym_344 m x.2, 0) : π.W N) ∈ U j i := fun i => by
      have h := (hball (y := ((π.lam m, π.aux_sym_344 m x.2, 0) : π.W N)) (by rw [dist_zero_right]; exact hn1)).2 j i
      exact h
    have hb : ∀ i, ((π.lam m, 0, 0) : π.W N) ∈ U j i := fun i => by
      have h := (hball (y := ((π.lam m, 0, 0) : π.W N)) (by rw [dist_zero_right]; exact hn2)).2 j i
      exact h
    have hz : ‖x.1 j‖ ≤ 1 := by
      have h1 : ‖x.1‖ ≤ ‖π.arg m x‖ := by
        rw [hnorm, Prod.norm_def, Prod.norm_def]
        exact (le_max_right _ _).trans (le_max_right _ _)
      exact (norm_le_pi_norm x.1 j).trans (h1.trans (hxa.le.trans (min_le_right _ _)))
    rcases Nat.eq_zero_or_pos (d j) with h0 | hd
    · exfalso
      have hs : ∑ i : Fin (d j), c j i (π.lam m, π.aux_sym_344 m x.2, 0) * x.1 j ^ (i : ℕ) = 0 := by
        have : IsEmpty (Fin (d j)) := by rw [h0]; infer_instance
        exact Finset.sum_of_isEmpty _
      rw [hs, add_zero, h0, pow_zero] at aux_sym_8526
      exact one_ne_zero aux_sym_8526
    · have hest := norm_eval_le_of_complex_lem_3 (d j) (fun i => c j i (π.lam m, π.aux_sym_344 m x.2, 0))
        (fun i => c j i (π.lam m, 0, 0)) (x.1 j) hz aux_sym_8526 (AuxStruct224 * e m) (fun i => by
          rw [← dist_eq_norm]
          refine ((hL j i).dist_le_mul _ (hb i) _ (ha' i)).trans ?_
          rw [dist_norm_eq_lem]
          exact mul_le_mul (h_step_10229 j i) (h_step_7478 m x hx) (norm_nonneg _) h_step_53154)
      have aux_sym_6035 : 0 ≤ (d j : ℝ) * AuxStruct224 * e m :=
        mul_nonneg (mul_nonneg (Nat.cast_nonneg _) h_step_53154) (he0 m)
      have hδ : (((d j : ℝ) * AuxStruct224 * e m) ^ (1 / (d j : ℝ))) ^ (d j) = (d j : ℝ) * AuxStruct224 * e m := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul aux_sym_6035]
        have : (1 / (d j : ℝ)) * (d j : ℝ) = 1 := by
          have : (d j : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
          field_simp
        rw [this, Real.rpow_one]
      obtain ⟨r, hr, hdist⟩ := aux_lem_23670 (d j) hd _ (x.1 j) _
        (Real.rpow_nonneg aux_sym_6035 _) (by rw [hδ]; linarith [hest])
      exact ⟨r, hr, hdist.trans (h_step_44897 j m hd)⟩
  have hK0 : (0 : ℝ) ≤ ∏ j, (d j : ℝ) := by positivity
  refine aux_lem_154 hT S aux_sym_9862 _ hK0 ρ h_step_51415 ?_
  filter_upwards [norm_lt_of_tendsto_filter_lem hT h_step_39148 h_step_18195.2.1 (lt_min hε0 one_pos), eq_zero_of_linear_map_complex_lem_9 h_step_18195] with m h1 h2
  refine complex_norm_le_of_finset_lem_4 (S m) (fun j => R j m) (ρ m) (h_step_22640 m) _ ?_
    (fun x hx => key m x hx (h1 x hx) (h2 x hx))
  have : (Fintype.piFinset fun j => R j m).card ≤ ∏ j, d j := by
    rw [Fintype.card_piFinset]
    exact Finset.prod_le_prod' fun j _ => card_le_of_complex_lem_4 _ _
  exact_mod_cast this

end

end aux_sym_2662.F.PolyLinearMapNs2
