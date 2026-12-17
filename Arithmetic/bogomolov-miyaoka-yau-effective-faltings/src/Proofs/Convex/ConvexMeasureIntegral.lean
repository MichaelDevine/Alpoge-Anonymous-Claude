module

public import Proofs.Finset.FinsetMod10

@[expose] public section

set_option linter.unusedSectionVars false

open Finset
noncomputable section
namespace aux_sym_4249.AuxNs65.AuxNs439
open Flat (aux_sym_9435)
variable {E : Type} [Fintype E] [DecidableEq E] {X : Bool ⊕ E → Type} [∀ v, Fintype (X v)] {T : (∀ v, X v) → ℚ}
  {ξ : E → ℝ} {Y : ℝ} {Γ : Type} [Group Γ] {ρ : ∀ v, Γ →* Equiv.Perm (X v)}

private def aux_decl_740 (T : (∀ v, X v) → ℚ) (ξ : E → ℝ) (s : ℝ) : ℝ := ⨆ e, if s ≤ ξ e then logDef_80 T (.inr e) else 0

theorem aux_le_lem_8496 (T : (∀ v, X v) → ℚ) (v : Bool ⊕ E) : 0 ≤ logDef_80 T v := Real.log_natCast_nonneg _

private theorem aux_le_lem_8814 (s : ℝ) : 0 ≤ aux_decl_740 T ξ s :=
  Real.iSup_nonneg fun e => by split_ifs; exacts [aux_le_lem_8496 T _, le_rfl]

private theorem aux_lem_25803 : Antitone (aux_decl_740 T ξ) := fun s s' h =>
  ciSup_mono (Finite.bddAbove_range _) fun e => by
    split_ifs with h1 h2
    exacts [le_rfl, absurd (h.trans h1) h2, aux_le_lem_8496 T _, le_rfl]

private theorem aux_le_lem_7091 {s : ℝ} {e : E} (h : s ≤ ξ e) : logDef_80 T (.inr e) ≤ aux_decl_740 T ξ s :=
  le_trans (ite_eq_left h).ge (le_ciSup (f := fun e => if s ≤ ξ e then logDef_80 T (.inr e) else 0)
    (Finite.bddAbove_range _) e)

private theorem integral_le_lem_26 {m : ℝ} {e : E} (h : m ≤ ξ e) :
    (∫ s in (0 : ℝ)..m, aux_decl_740 T ξ s) + (ξ e - m) * logDef_80 T (.inr e) ≤ ∫ s in (0 : ℝ)..ξ e, aux_decl_740 T ξ s := by
  have h1 := intervalIntegral.integral_mono_on h (intervalIntegrable_const (μ := MeasureTheory.volume))
    (aux_lem_25803 (T := T) (ξ := ξ)).intervalIntegrable fun s hs => aux_le_lem_7091 hs.2
  rw [intervalIntegral.integral_const, smul_eq_mul] at h1
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := m) (c := ξ e) aux_lem_25803.intervalIntegrable
    aux_lem_25803.intervalIntegrable]
  linarith

private theorem integral_le_lem_44 (hξ : ∀ e, ξ e ≤ Y) {m : ℝ} (h0 : 0 ≤ m) (hm : m ≤ Y) :
    (∫ s in (0 : ℝ)..m, aux_decl_740 T ξ s) / 2 ≤ integralISupDef T ξ := by
  have h1 : ∫ s in Set.Ioi (0 : ℝ), aux_decl_740 T ξ s = ∫ s in (0 : ℝ)..Y, aux_decl_740 T ξ s := by
    rw [intervalIntegral.integral_of_le (h0.trans hm)]
    refine MeasureTheory.setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Set.Ioc_subset_Ioi_self
      fun s hs => ?_
    have hs' : Y < s := lt_of_not_ge fun h => hs.2 ⟨hs.1, h⟩
    simp [aux_decl_740, fun e => ((hξ e).trans_lt hs').not_ge]
  have h2 : 0 ≤ ∫ s in m..Y, aux_decl_740 T ξ s := intervalIntegral.integral_nonneg hm fun s _ => aux_le_lem_8814 s
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := m) aux_lem_25803.intervalIntegrable
    aux_lem_25803.intervalIntegrable] at h1
  have h3 : integralISupDef T ξ = (∫ s in Set.Ioi (0 : ℝ), aux_decl_740 T ξ s) / 2 := rfl
  linarith

theorem aux_eq_lem_11415 {L : ℝ} (hL : 0 ≤ L) (m : ℝ) :
    aux_sym_9435 ![0, !₂[0, L], !₂[m, 0]] = (L + |m| + √(L ^ 2 + m ^ 2)) / 2 := by
  rw [dist_eq_lem_13]
  simp [EuclideanSpace.dist_eq, EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs, abs_of_nonneg hL, add_comm, add_left_comm,
    add_assoc]

private theorem convex_mem_lem {L m m' : ℝ} (h0 : 0 ≤ m) (h : m ≤ m') :
    (!₂[m, 0] : AuxNs119) ∈ convexHull ℝ (Set.range ![0, !₂[0, L], (!₂[m', 0] : AuxNs119)]) := by
  have e : (!₂[m, 0] : AuxNs119) = (m / m') • !₂[m', 0] := by
    have : m / m' * m' = m := div_mul_cancel_of_imp fun h' => le_antisymm (h' ▸ h) h0
    ext i
    fin_cases i <;> simp [this]
  rw [e]
  exact (convex_convexHull ℝ _).smul_mem_of_zero_mem (subset_convexHull ℝ _ (Set.mem_range_self (0 : Fin 3)))
    (subset_convexHull ℝ _ (Set.mem_range_self (2 : Fin 3)))
    ⟨div_nonneg h0 (h0.trans h), div_le_one_of_le₀ h (h0.trans h)⟩

private def aux_sym_528 (T : (∀ v, X v) → ℚ) (D : Finset E) : Bool ⊕ E → Setoid (AuxNs2836 T)
  | .inl false => aux_sym_9018 T (.inl false)
  | .inl true => ⊥
  | .inr e => if e ∈ D then aux_sym_9018 T (.inr e) else ⊤

private theorem aux_le_lem_3769 (G : Flat) {L : ℝ} (hL : 0 ≤ L) :
    auxDef_3963 G (aux_sym_201 T) (aux_sym_9918 ξ L) (aux_sym_528 T ∅) ≤ logDef_80 T (.inl false) * L := by
  let κ : Bool ⊕ E → Setoid (AuxNs2836 T) := fun v => if v = .inl true then ⊥ else ⊤
  have h0 := aux_le_lem_3792 G (aux_sym_201 T) (aux_sym_9918 ξ L) (κ := κ) (.inl true) fun p hp => ite_eq_right hp
  have tell := le_of_finset_lem_83 G (aux_sym_201 T) (aux_sym_9918 ξ L) (κ := κ) (σ := aux_sym_9018 T (.inl false))
    (singleton_nonempty (.inl true)) (by simp [κ]) {.inl false}
  have aux_sym_6007 := aux_le_lem_9215 G (aux_sym_201 T) (aux_sym_9918 ξ L) (κ := aux_sym_9594 κ {.inl false} (aux_sym_9018 T (.inl false)))
    (κ' := aux_sym_528 T ∅) (by rintro ((_ | _) | e) <;> simp [aux_sym_9594, κ, aux_sym_528])
  have h1 : aux_sym_10069 (aux_sym_9918 ξ L) ({.inl false} ∪ {.inl true}) ≤ aux_sym_9435 ![0, !₂[0, L], !₂[0, 0]] :=
    le_of_convex_finset_lem fun p hp => subset_convexHull ℝ _ <| by
      rcases mem_union.1 hp with hp | hp <;> rw [mem_singleton.1 hp]
      exacts [⟨0, rfl⟩, ⟨1, rfl⟩]
  have h2 : 0 ≤ aux_sym_10069 (aux_sym_9918 ξ L) {.inl true} := eq_of_finset_lem_258 _ _ ▸ aux_sym_7701 _
  rw [aux_eq_lem_11415 hL, abs_zero, zero_pow two_ne_zero, add_zero, add_zero, Real.sqrt_sq hL] at h1
  rw [← aux_eq_lem_15495] at tell
  nlinarith [aux_le_lem_8496 T (.inl false)]

private theorem le_of_finset_lem_149 (h : AuxNs3525 T ξ Y Γ ρ) (G : Flat) {L : ℝ} (hL : 0 ≤ L) (D : Finset E) (e : E)
    {u : Bool ⊕ E} {m : ℝ} (hu : aux_sym_9918 ξ L u = !₂[m, 0]) (h0 : 0 ≤ m) (hm : m ≤ ξ e)
    (h_step_2182 : aux_sym_528 T D u ≤ aux_sym_9018 T (.inr e)) :
    auxDef_3963 G (aux_sym_201 T) (aux_sym_9918 ξ L) (aux_sym_528 T (insert e D)) ≤ auxDef_3963 G (aux_sym_201 T) (aux_sym_9918 ξ L) (aux_sym_528 T D) +
      ((ξ e - m) + (√(L ^ 2 + ξ e ^ 2) - √(L ^ 2 + m ^ 2))) / 2 * logDef_80 T (.inr e) := by
  have tell := le_of_finset_lem_83 G (aux_sym_201 T) (aux_sym_9918 ξ L) (κ := aux_sym_528 T D) (σ := aux_sym_9018 T (.inr e))
    (S := {.inl false, .inl true, u}) (insert_nonempty ..) (fun p hp => by
      simp only [mem_insert, mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      exacts [aux_sym_8260 h e, bot_le, h_step_2182]) {.inr e}
  have aux_sym_6007 := aux_le_lem_9215 G (aux_sym_201 T) (aux_sym_9918 ξ L) (κ := aux_sym_9594 (aux_sym_528 T D) {.inr e} (aux_sym_9018 T (.inr e)))
    (κ' := aux_sym_528 T (insert e D)) <| by
      rintro ((_ | _) | e')
      · simp [aux_sym_9594, aux_sym_528]
      · simp [aux_sym_9594, aux_sym_528]
      · by_cases he : e' = e <;> simp [aux_sym_9594, aux_sym_528, he]
  have h1 : aux_sym_10069 (aux_sym_9918 ξ L) ({.inr e} ∪ {.inl false, .inl true, u}) ≤ aux_sym_9435 ![0, !₂[0, L], !₂[ξ e, 0]] :=
    le_of_convex_finset_lem fun p hp => by
      simp only [mem_union, mem_insert, mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl
      exacts [subset_convexHull ℝ _ ⟨2, rfl⟩, subset_convexHull ℝ _ ⟨0, rfl⟩, subset_convexHull ℝ _ ⟨1, rfl⟩,
        hu ▸ convex_mem_lem h0 hm]
  have h2 : aux_sym_9435 ![0, !₂[0, L], !₂[m, 0]] ≤ aux_sym_10069 (aux_sym_9918 ξ L) {.inl false, .inl true, u} :=
    le_of_finset_lem_81 fun i => by
      fin_cases i
      exacts [⟨.inl false, by simp, rfl⟩, ⟨.inl true, by simp, rfl⟩, ⟨u, by simp, hu⟩]
  rw [aux_eq_lem_11415 hL, abs_of_nonneg (h0.trans hm)] at h1
  rw [aux_eq_lem_11415 hL, abs_of_nonneg h0] at h2
  rw [← aux_eq_lem_15495] at tell
  nlinarith [aux_le_lem_8496 T (.inr e)]

theorem aux_le_lem_1321 (h : AuxNs3525 T ξ Y Γ ρ) (e : E) : logDef_80 T (.inr e) ≤ logDef_80 T (.inl false) := by
  rw [aux_eq_lem_15495, aux_eq_lem_15495]
  exact aux_le_lem_9423 (aux_sym_8260 h e)

private theorem integral_le_of_finset_lem_2 (h : AuxNs3525 T ξ Y Γ ρ) (G : Flat) {L : ℝ} (hL : 0 ≤ L) (D : Finset E) :
    ∃ (u : Bool ⊕ E) (m : ℝ), aux_sym_9918 ξ L u = !₂[m, 0] ∧ 0 ≤ m ∧ m ≤ Y ∧
      (∀ e, (∀ e' ∈ D, ξ e' ≤ ξ e) → m ≤ ξ e ∧ aux_sym_528 T D u ≤ aux_sym_9018 T (.inr e)) ∧
      auxDef_3963 G (aux_sym_201 T) (aux_sym_9918 ξ L) (aux_sym_528 T D) ≤
        logDef_80 T (.inl false) * (L + √(L ^ 2 + m ^ 2)) / 2 + (∫ s in (0 : ℝ)..m, aux_decl_740 T ξ s) / 2 := by
  induction D using Finset.induction_on_max_value ξ with
  | empty =>
    refine ⟨.inl false, 0, by ext i; fin_cases i <;> rfl, le_rfl, h.aux_sym_7105,
      fun e _ => ⟨(h.range e).1, aux_sym_8260 h e⟩, ?_⟩
    rw [zero_pow two_ne_zero, add_zero, Real.sqrt_sq hL, intervalIntegral.integral_same]
    linarith [aux_le_lem_3769 (T := T) (ξ := ξ) G hL]
  | insert e D _ hmax ih =>
    obtain ⟨u, m, hu, h0, -, hnext, ih⟩ := ih
    obtain ⟨hm, h_step_2182⟩ := hnext e hmax
    refine ⟨.inr e, ξ e, rfl, (h.range e).1, (h.range e).2, fun e' aux_sym_7719 => ?_, ?_⟩
    · have hee' := aux_sym_7719 e (mem_insert_self ..)
      exact ⟨hee', by simpa [aux_sym_528] using aux_le_lem_3202 h hee'⟩
    · have hs : √(L ^ 2 + m ^ 2) ≤ √(L ^ 2 + ξ e ^ 2) := by gcongr
      nlinarith [le_of_finset_lem_149 h G hL D e hu h0 hm h_step_2182, integral_le_lem_26 (T := T) hm,
        mul_le_mul_of_nonneg_left (aux_le_lem_1321 h e) (sub_nonneg.2 hs)]

theorem aux_le_lem_4691 (h : AuxNs3525 T ξ Y Γ ρ) (G : Flat) {L : ℝ} (hL : 0 < L) :
    G.val (aux_sym_2072 T (aux_sym_9918 ξ L)) ≤
      L * logDef_80 T (.inl false) + integralISupDef T ξ + logDef_80 T (.inl false) * Y ^ 2 / (4 * L) := by
  obtain ⟨u, m, -, h0, hY, -, hle⟩ := integral_le_of_finset_lem_2 h G hL.le univ
  have aux_sym_6007 := aux_le_lem_9215 G (aux_sym_201 T) (aux_sym_9918 ξ L) (κ := aux_sym_528 T univ) (κ' := aux_sym_9018 T)
    (by rintro ((_ | _) | e) <;> simp [aux_sym_528])
  have hs : √(L ^ 2 + m ^ 2) ≤ L + Y ^ 2 / (2 * L) := (aux_le_lem_1960 hL).2.trans (by gcongr)
  have hmul := mul_le_mul_of_nonneg_left hs (aux_le_lem_8496 T (.inl false))
  have e : logDef_80 T (.inl false) * Y ^ 2 / (4 * L) = logDef_80 T (.inl false) * (Y ^ 2 / (2 * L)) / 2 := by ring
  rw [aux_eq_lem_13658, e]
  linarith [integral_le_lem_44 (T := T) (fun e => (h.range e).2) h0 hY]

end aux_sym_4249.AuxNs65.AuxNs439
