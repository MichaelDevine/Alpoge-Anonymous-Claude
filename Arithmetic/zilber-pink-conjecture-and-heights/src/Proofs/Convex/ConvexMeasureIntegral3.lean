module

public import Proofs.Finset.FinsetMod35

@[expose] public section

set_option linter.unusedSectionVars false

open Finset
noncomputable section
namespace aux_sym_4249.AuxNs65.AuxNs439
open Flat (aux_sym_9435)
variable {E : Type} [Fintype E] [DecidableEq E] {X : Bool ⊕ E → Type} [∀ v, Fintype (X v)]
  {T : (∀ v, X v) → ℚ}
  {ξ : E → ℝ} {Y : ℝ} {Γ : Type} [Group Γ] {ρ : ∀ v, Γ →* Equiv.Perm (X v)}

private def aux_decl_740 (T : (∀ v, X v) → ℚ) (ξ : E → ℝ) (s : ℝ) : ℝ :=
  ⨆ e, if s ≤ ξ e then logDef_80 T (.inr e) else 0

theorem aux_le_lem_8496 (T : (∀ v, X v) → ℚ) (v : Bool ⊕ E) : 0 ≤ logDef_80 T v :=
  Real.log_natCast_nonneg _

private theorem aux_le_lem_8814 (s : ℝ) : 0 ≤ aux_decl_740 T ξ s :=
  Real.iSup_nonneg fun _ => ite_nonneg (aux_le_lem_8496 _ _) le_rfl

private theorem aux_lem_25803 : Antitone (aux_decl_740 T ξ) := fun s s' h =>
  ciSup_mono (Set.finite_range _).bddAbove fun e => by
    split_ifs with h1 h2
    exacts [le_rfl, absurd (h.trans h1) h2, aux_le_lem_8496 _ _, le_rfl]

private theorem aux_le_lem_7091 {s : ℝ} {e : E} (h : s ≤ ξ e) : logDef_80 T (.inr e) ≤ aux_decl_740 T ξ s :=
  le_ciSup_of_le (Set.finite_range _).bddAbove e (if_pos h).ge

private theorem measure_lem_4 (a b : ℝ) : IntervalIntegrable (aux_decl_740 T ξ) MeasureTheory.volume a b :=
  aux_lem_25803.intervalIntegrable

private theorem integral_le_lem_26 {m : ℝ} {e : E} (h : m ≤ ξ e) :
    (∫ s in (0 : ℝ)..m, aux_decl_740 T ξ s) + (ξ e - m) * logDef_80 T (.inr e) ≤
      ∫ s in (0 : ℝ)..ξ e, aux_decl_740 T ξ s := by
  rw [← intervalIntegral.integral_add_adjacent_intervals (measure_lem_4 0 m) (measure_lem_4 m (ξ e))]
  gcongr
  simpa using intervalIntegral.integral_mono_on h intervalIntegrable_const (measure_lem_4 m _)
    fun s hs => aux_le_lem_7091 (T := T) hs.2

private theorem integral_le_lem_44 (hξ : ∀ e, ξ e ≤ Y) {m : ℝ} (h0 : 0 ≤ m) (hm : m ≤ Y) :
    (∫ s in (0 : ℝ)..m, aux_decl_740 T ξ s) / 2 ≤ integralISupDef T ξ := by
  have hY : ∫ s in Set.Ioi (0 : ℝ), aux_decl_740 T ξ s = ∫ s in (0 : ℝ)..Y, aux_decl_740 T ξ s := by
    rw [intervalIntegral.integral_of_le (h0.trans hm)]
    refine MeasureTheory.setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
      Set.Ioc_subset_Ioi_self fun s hs => ?_
    have hs' : Y < s := lt_of_not_ge fun h => hs.2 ⟨hs.1, h⟩
    exact (congrArg iSup (funext fun e => if_neg (not_le.2 ((hξ e).trans_lt hs')))).trans
      Real.iSup_const_zero
  show _ ≤ (∫ s in Set.Ioi (0 : ℝ), aux_decl_740 T ξ s) / 2
  rw [hY, ← intervalIntegral.integral_add_adjacent_intervals (measure_lem_4 0 m) (measure_lem_4 m Y)]
  linarith [intervalIntegral.integral_nonneg (μ := MeasureTheory.volume) hm fun s _ =>
    aux_le_lem_8814 (T := T) (ξ := ξ) s]

theorem aux_eq_lem_11415 {L : ℝ} (hL : 0 ≤ L) (m : ℝ) :
    aux_sym_9435 ![0, !₂[0, L], !₂[m, 0]] = (L + |m| + √(L ^ 2 + m ^ 2)) / 2 := by
  rw [dist_eq_lem_13]
  simp [EuclideanSpace.dist_eq, EuclideanSpace.norm_eq, Real.sqrt_sq hL, Real.sqrt_sq_eq_abs,
    add_comm]
  ring

private theorem convex_mem_lem {L m m' : ℝ} (h0 : 0 ≤ m) (h : m ≤ m') :
    (!₂[m, 0] : AuxNs119) ∈ convexHull ℝ (Set.range ![0, !₂[0, L], (!₂[m', 0] : AuxNs119)]) := by
  convert (convex_convexHull ℝ _).smul_mem_of_zero_mem
    (subset_convexHull ℝ (Set.range ![0, !₂[0, L], (!₂[m', 0] : AuxNs119)]) ⟨0, rfl⟩)
    (subset_convexHull ℝ _ ⟨2, rfl⟩) (t := m / m')
    ⟨div_nonneg h0 (h0.trans h), div_le_one_of_le₀ h (h0.trans h)⟩ using 1
  ext i; fin_cases i <;>
    simp [div_mul_cancel_of_imp fun h' : m' = 0 => le_antisymm (h.trans h'.le) h0]

private def aux_sym_528 (T : (∀ v, X v) → ℚ) (D : Finset E) : Bool ⊕ E → Setoid (AuxNs2836 T)
  | .inl false => aux_sym_9018 T (.inl false)
  | .inl true => ⊥
  | .inr e => if e ∈ D then aux_sym_9018 T (.inr e) else ⊤

private theorem aux_le_lem_3769 (G : Flat) {L : ℝ} (hL : 0 ≤ L) :
    auxDef_3963 G (aux_sym_201 T) (aux_sym_9918 ξ L) (aux_sym_528 T ∅) ≤ logDef_80 T (.inl false) * L := by
  set y := aux_sym_9918 ξ L
  let κ : Bool ⊕ E → Setoid (AuxNs2836 T) := fun p => if p = .inl true then ⊥ else ⊤
  have ht := le_of_finset_lem_83 G (aux_sym_201 T) y (S := {.inl true}) (κ := κ) (σ := aux_sym_9018 T (.inl false))
    (singleton_nonempty _) (fun u hu => by simp [mem_singleton.1 hu, κ]) {.inl false}
  have aux_sym_6589 : aux_sym_10069 y ({.inl false} ∪ {.inl true}) ≤ L := by
    refine (le_of_convex_finset_lem (y' := ![0, !₂[0, L], !₂[0, 0]]) fun p hp => ?_).trans
      (by rw [aux_eq_lem_11415 hL]; simp [Real.sqrt_sq hL])
    simp only [mem_union, mem_singleton] at hp
    rcases hp with rfl | rfl
    exacts [subset_convexHull ℝ _ ⟨0, rfl⟩, subset_convexHull ℝ _ ⟨1, rfl⟩]
  rw [show aux_sym_10069 y {.inl true} = 0 by simp [aux_sym_10069, aux_eq_zero_lem_1794], sub_zero, ← aux_eq_lem_15495] at ht
  refine (aux_le_lem_9215 G _ y fun p => ?_).trans (ht.trans ?_)
  · rcases p with (_ | _) | e <;> simp [aux_sym_9594, aux_sym_528, κ]
  · linarith [aux_le_lem_3792 G (aux_sym_201 T) y (κ := κ) (.inl true) fun p hp => if_neg hp,
      mul_le_mul_of_nonneg_right aux_sym_6589 (aux_le_lem_8496 T (.inl false))]

private theorem le_of_finset_lem_149 (h : AuxNs3525 T ξ Y Γ ρ) (G : Flat) {L : ℝ} (hL : 0 ≤ L)
    (D : Finset E) (e : E)
    {u : Bool ⊕ E} {m : ℝ} (hu : aux_sym_9918 ξ L u = !₂[m, 0]) (h0 : 0 ≤ m) (hm : m ≤ ξ e)
    (h_step_2182 : aux_sym_528 T D u ≤ aux_sym_9018 T (.inr e)) :
    auxDef_3963 G (aux_sym_201 T) (aux_sym_9918 ξ L) (aux_sym_528 T (insert e D)) ≤
      auxDef_3963 G (aux_sym_201 T) (aux_sym_9918 ξ L) (aux_sym_528 T D) +
      ((ξ e - m) + (√(L ^ 2 + ξ e ^ 2) - √(L ^ 2 + m ^ 2))) / 2 * logDef_80 T (.inr e) := by
  set y := aux_sym_9918 ξ L
  set S : Finset (Bool ⊕ E) := {.inl false, .inl true, u}
  have ht := le_of_finset_lem_83 G (aux_sym_201 T) y (S := S) (κ := aux_sym_528 T D) (σ := aux_sym_9018 T (.inr e))
    (insert_nonempty _ _) (fun v aux_sym_6589 => by
      simp only [S, mem_insert, mem_singleton] at aux_sym_6589
      rcases aux_sym_6589 with rfl | rfl | rfl
      exacts [aux_sym_8260 h e, bot_le, h_step_2182]) {.inr e}
  have h1 : aux_sym_9435 ![0, !₂[0, L], !₂[m, 0]] ≤ aux_sym_10069 y S := le_of_finset_lem_81 fun i => by
    fin_cases i
    exacts [⟨.inl false, by simp [S], rfl⟩, ⟨.inl true, by simp [S], rfl⟩, ⟨u, by simp [S], hu⟩]
  have h2 : aux_sym_10069 y ({.inr e} ∪ S) ≤ aux_sym_9435 ![0, !₂[0, L], !₂[ξ e, 0]] := le_of_convex_finset_lem fun p hp => by
    simp only [S, mem_union, mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl
    exacts [subset_convexHull ℝ _ ⟨2, rfl⟩, subset_convexHull ℝ _ ⟨0, rfl⟩,
      subset_convexHull ℝ _ ⟨1, rfl⟩, hu ▸ convex_mem_lem h0 hm]
  rw [aux_eq_lem_11415 hL, abs_of_nonneg h0] at h1
  rw [aux_eq_lem_11415 hL, abs_of_nonneg (h0.trans hm)] at h2
  rw [← aux_eq_lem_15495] at ht
  refine (aux_le_lem_9215 G _ y fun p => ?_).trans (ht.trans ?_)
  · rcases p with (_ | _) | e' <;> simp [aux_sym_9594, aux_sym_528] <;> split_ifs <;> simp_all
  · nlinarith [aux_le_lem_8496 T (.inr e)]

private theorem integral_le_of_finset_lem_2 (h : AuxNs3525 T ξ Y Γ ρ) (G : Flat) {L : ℝ} (hL : 0 ≤ L)
    (D : Finset E) :
    ∃ (u : Bool ⊕ E) (m : ℝ), aux_sym_9918 ξ L u = !₂[m, 0] ∧ 0 ≤ m ∧ m ≤ Y ∧
      (∀ e, (∀ e' ∈ D, ξ e' ≤ ξ e) → m ≤ ξ e ∧ aux_sym_528 T D u ≤ aux_sym_9018 T (.inr e)) ∧
      auxDef_3963 G (aux_sym_201 T) (aux_sym_9918 ξ L) (aux_sym_528 T D) ≤
        logDef_80 T (.inl false) * (L + √(L ^ 2 + m ^ 2)) / 2 +
          (∫ s in (0 : ℝ)..m, aux_decl_740 T ξ s) / 2 := by
  induction D using Finset.induction_on_max_value ξ with
  | empty =>
    refine ⟨.inl false, 0, ?_, le_rfl, h.aux_sym_7105, fun e _ => ⟨(h.range e).1, aux_sym_8260 h e⟩, ?_⟩
    · ext i; fin_cases i <;> simp [aux_sym_9918]
    · have := aux_le_lem_3769 (T := T) (ξ := ξ) G hL
      rw [show (0 : ℝ) ^ 2 = 0 by norm_num, add_zero, Real.sqrt_sq hL,
        intervalIntegral.integral_same]
      linarith
  | insert a s _ hmax ih =>
    obtain ⟨u, m, hu, h0, -, aux_sym_3246, hs⟩ := ih
    obtain ⟨aux_sym_10627, hk⟩ := aux_sym_3246 a hmax
    refine ⟨.inr a, ξ a, rfl, (h.range a).1, (h.range a).2,
      fun e he => ⟨he a (mem_insert_self a s), ?_⟩, ?_⟩
    · simpa [aux_sym_528] using aux_le_lem_3202 h (he a (mem_insert_self a s))
    · have h_step_35346 := le_of_finset_lem_149 h G hL s a hu h0 aux_sym_10627 hk
      have hint := integral_le_lem_26 (T := T) aux_sym_10627
      have hla : logDef_80 T (.inr a) ≤ logDef_80 T (.inl false) := by
        rw [aux_eq_lem_15495, aux_eq_lem_15495]; exact aux_le_lem_9423 (aux_sym_8260 h a)
      have hsq : √(L ^ 2 + m ^ 2) ≤ √(L ^ 2 + ξ a ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      linarith [mul_le_mul_of_nonneg_left hla (sub_nonneg.2 hsq)]

theorem aux_le_lem_4691 (h : AuxNs3525 T ξ Y Γ ρ) (G : Flat) {L : ℝ} (hL : 0 < L) :
    G.val (aux_sym_2072 T (aux_sym_9918 ξ L)) ≤
      L * logDef_80 T (.inl false) + integralISupDef T ξ + logDef_80 T (.inl false) * Y ^ 2 / (4 * L) := by
  obtain ⟨u, m, -, h0, hm, -, hs⟩ := integral_le_of_finset_lem_2 h G hL.le univ
  have hq : √(L ^ 2 + m ^ 2) ≤ L + Y ^ 2 / (2 * L) :=
    (aux_le_lem_1960 hL).2.trans (by gcongr <;> assumption)
  have e : logDef_80 T (.inl false) * Y ^ 2 / (4 * L) =
      logDef_80 T (.inl false) * (Y ^ 2 / (2 * L)) / 2 := by field_simp; ring
  rw [aux_eq_lem_13658, e]
  refine (aux_le_lem_9215 G _ _ fun p => ?_).trans (hs.trans ?_)
  · rcases p with (_ | _) | e <;> simp [aux_sym_528]
  · nlinarith [mul_le_mul_of_nonneg_left hq (aux_le_lem_8496 T (.inl false)),
      integral_le_lem_44 (T := T) (fun e => (h.range e).2) h0 hm]

end aux_sym_4249.AuxNs65.AuxNs439
