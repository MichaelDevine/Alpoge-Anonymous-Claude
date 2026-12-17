module

public import Proofs.Measure.MeasureEventuallyFilterLe20
public import Proofs.Topology.ZmodPrimeTendsto2
import Proofs.Measure.MeasureTendstoEventuallyEq

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
set_option linter.unusedSectionVars false

noncomputable section

namespace aux_sym_4249.AuxNs4096
open AuxNs1028 MeasureTendstoNs3

def aux_sym_10243 (R : AuxNs6363) (τ : Fin 7 → ℝ≥0) : AuxStruct196 R.n → ℕ → ℝ
  | (β, false) => fun i => τ β.aux_sym_73 * R.J i
  | (_, true) => R.logDef_34

variable {R : AuxNs6363} {τ : Fin 7 → ℝ≥0} {Z : AuxStruct196 R.n → auxDef_6683} {y : aux_sym_3628 auxDef_283}

private theorem aux_eq_lem_7651 (hτ : ∀ l, 0 < τ l ∧ τ l < 2) (α : AuxStruct196 R.n) :
    R.AuxNs2477 (aux_sym_10243 R τ α) ∧ R.aux_decl_53 (aux_sym_10243 R τ α) = aux_sym_357 (fun β => τ β.aux_sym_73) 0 α := by
  obtain ⟨β, _ | _⟩ := α
  exacts [aux_eq_lem_9503 (hτ β.aux_sym_73).1 (hτ β.aux_sym_73).2, aux_eq_zero_lem_880]

theorem aux_lem_7412 (R : AuxNs6363) (hτ : ∀ l, 0 < τ l ∧ τ l < 2) : ∃ Z, R.AuxNs212 Z (aux_sym_10243 R τ) := by
  obtain ⟨Z, aux_sym_5944, -⟩ := AuxNs6363.aux_exists_lem_49 (Z := fun e : Empty => e.elim) (fun e => e.elim)
    fun α => (aux_eq_lem_7651 hτ α).1
  exact ⟨Z, aux_sym_5944⟩

theorem aux_lem_25436 (hτ : ∀ l, 0 < τ l) (y : aux_sym_3628 ℤ) : aux_sym_7570 R τ fun l => (y l : auxDef_283) := by
  refine fun l => ⟨AuxNs6363.aux_lem_2524 _, ?_⟩
  exact (AuxNs6363.aux_eq_lem_283 (tendsto_nhds_lem_203 (y l))).trans_lt (hτ l)

theorem aux_lem_14784 (hτ : ∀ l, 0 < τ l) : aux_sym_7570 R τ 0 := aux_lem_25436 hτ 0

private theorem aux_lem_17770 (hy : aux_sym_7570 R τ y) {V : AuxStruct196 R.n → auxDef_6683} (h : R.AuxNs212 V (aux_sym_10243 R τ)) (β : aux_sym_788 R.n) :
    R.AuxNs212 (MeasureEventuallyNs.aux_sym_4519 (β, false) (β, true) (y β.aux_sym_73) V) (aux_sym_10243 R τ) :=
  MeasureEventuallyNs.of_eventually_filter_lem_17 h (by simp) (eventually_filter_le_of_tendsto_lem_4 (tendsto_nhds_lem_44 (hy β.aux_sym_73).1) (hy β.aux_sym_73).2)

theorem aux_sym_2089 (h : R.AuxNs212 Z (aux_sym_10243 R τ)) (hy : aux_sym_7570 R τ y) : R.AuxNs212 (aux_sym_53 y Z) (aux_sym_10243 R τ) :=
  aux_lem_25723 (P := fun V => R.AuxNs212 V (aux_sym_10243 R τ)) h fun _ β hV => aux_lem_17770 hy hV β

theorem aux_sym_5322 {E} (h : R.aux_sym_7357 Z E) : R.aux_sym_7357 (aux_sym_53 y Z) fun p => aux_sym_53 (aux_sym_81 p.1 ((p.2 : ℕ) ^ R.n) y) (E p) := by
  have := AuxNs594.of_zmod_eventually_lem h (Z' := aux_sym_53 y Z) (fun p => auxDef_8935 (aux_sym_81 p.1 ((p.2 : ℕ) ^ R.n) y))
    (Eventually.of_forall fun _ => aux_surjective_lem_70 _) fun p ω => by
      funext ⟨β, b⟩
      cases b <;> simp [auxDef_8935, aux_sym_53, aux_sym_81]
  convert this using 1
  funext p ⟨β, b⟩ ω
  cases b <;> rfl

variable {a b c : ℕ → ℕ} (W : AuxNs2914 R a b c)

def aux_sym_7325 (Z : AuxStruct196 R.n → auxDef_6683) (y : aux_sym_3628 auxDef_283) (s t : aux_sym_788 R.n → ℝ≥0) : W.X := W.K (aux_sym_53 y Z) (wt s t)

def aux_sym_237 (τ : Fin 7 → ℝ≥0) (Z : AuxStruct196 R.n → auxDef_6683) (y : aux_sym_3628 auxDef_283) : W.X := aux_sym_7325 W Z y (fun β => τ β.aux_sym_73) 0

variable {W} (hn : 0 < R.n) (hτ : ∀ l, 0 < τ l ∧ τ l < 2) (h : R.AuxNs212 Z (aux_sym_10243 R τ)) (hy : aux_sym_7570 R τ y)
include hn hτ h

section
include hy

theorem aux_sym_8384 (s s' t t' : aux_sym_788 R.n → ℝ≥0) : aux_sym_7325 W Z y (s + s') (t + t') = aux_sym_7325 W Z y s t ⊞ aux_sym_7325 W Z y s' t' := by
  rw [aux_sym_7325, aux_lem_14003, W.toAuxStruct239.aux_eq_lem_10984 (.aux_lem_28384 (aux_sym_2089 h hy)), aux_sym_7325, aux_sym_7325]

theorem aux_sym_6005 (ξ : ℝ≥0) (s t : aux_sym_788 R.n → ℝ≥0) : aux_sym_7325 W Z y (ξ • s) (ξ • t) = ξ • aux_sym_7325 W Z y s t := by
  rw [aux_sym_7325, aux_eq_lem_391, W.toAuxStruct239.eq_of_nnreal_lem_186 (.aux_lem_28384 (aux_sym_2089 h hy)), aux_sym_7325]

theorem aux_sym_10600 {s t : aux_sym_788 R.n → ℝ≥0} : aux_sym_7325 W Z y s t = 0 ↔ s = 0 ∧ t = 0 := by
  rw [← iff_of_nnreal_lem hn]
  refine ⟨aux_eq_zero_lem_1036 W.toAuxStruct239 (.aux_lem_28384 (aux_sym_2089 h hy)), fun e => ?_⟩
  rw [aux_sym_7325, e, W.toAuxStruct239.aux_eq_zero_lem_965 (.aux_lem_28384 (aux_sym_2089 h hy))]

theorem aux_sym_455 {s t : aux_sym_788 R.n → ℝ≥0} (hst : ∀ β, s β ≤ t β ∨ y β.aux_sym_73 = 0) : aux_sym_7325 W Z y s t = aux_sym_7325 W Z 0 s t := by
  rw [aux_sym_7325, aux_sym_7325, aux_eq_lem_10721]
  refine (aux_lem_25723 (P := fun V => R.AuxNs212 V (aux_sym_10243 R τ) ∧ W.K V (wt s t) = W.K Z (wt s t)) ⟨h, rfl⟩
    fun V β ⟨hV, e⟩ => ⟨aux_lem_17770 hy hV β, ?_⟩).2
  rw [← e, MeasureEventuallyNs.aux_sym_4519]
  rcases hst β with le | zero
  · have size := (aux_lem_17770 hy hV β).aux_sym_10048 (β, false)
    rw [MeasureEventuallyNs.aux_sym_4519, Function.update_self] at size
    have := W.aux_sym_10435 V (β, false) (β, true) 1 (y β.aux_sym_73) (wt s t) (by simp) (AuxStruct239.AuxStruct302.aux_lem_28384 hV).1 hV.aux_lem_17768
      (AuxNs6363.aux_lem_2524 1) (hy β.aux_sym_73).1 (by simp) ⟨_, by rwa [one_smul]⟩ fun l => by
        simpa only [eq_of_nnreal_lem_442 hn, eq_of_nnreal_lem_25 hn] using le_of_nnreal_lem_166 _ le l
    rwa [one_smul] at this
  · rw [zero, zero_smul, add_zero, Function.update_eq_self]

theorem aux_sym_4313 (s t : aux_sym_788 R.n → ℝ≥0) : W.D (aux_sym_7325 W Z y s t) = aux_sym_6129 (aux_sym_7325 W Z y s t) (aux_sym_237 W τ Z y) := by
  rw [aux_sym_237, aux_sym_7325, aux_sym_7325, eq_of_nnreal_lem_213 hn (fun β => τ β.aux_sym_73) 0]
  refine W.eq_of_nnreal_lem_237 hn (aux_sym_2089 h hy) _ (fun α => (aux_eq_lem_7651 hτ α).2.symm) fun α j hj => .inl ?_
  rw [eq_of_nnreal_lem_213 hn]
  exact ite_eq_right hj.ne'

theorem aux_sym_6221 (s t : aux_sym_788 R.n → ℝ≥0) : aux_sym_6129 (aux_sym_7325 W Z y s 0) (aux_sym_7325 W Z y 0 t) = 0 := by
  rw [aux_sym_7325, aux_sym_7325, W.toAuxStruct239.sum_lem_44 (.aux_lem_28384 (aux_sym_2089 h hy))]
  refine Finset.sum_eq_zero fun ⟨β, b⟩ _ => ?_
  cases b <;> simp [wt]

theorem aux_sym_1969 {𝔭 : aux_sym_360} (h_step_13091 : 𝔭.AuxNs149 R) (hd : 𝔭.depth R = 1) : W.toAuxStruct239.Top 𝔭 (aux_sym_237 W τ Z y) := by
  let e : aux_sym_788 R.n ↪ AuxStruct196 R.n := ⟨fun β => (β, false), fun _ _ e => congrArg Prod.fst e⟩
  have aux_sym_425 := AuxStruct239.AuxStruct302.aux_lem_28384 (aux_sym_2089 h hy)
  have off : ∀ p, p.1 ∉ Set.range e → wt (fun β => τ β.aux_sym_73) 0 p = 0 := by
    rintro ⟨⟨β, _ | _⟩, j⟩ hp
    · exact absurd ⟨β, rfl⟩ hp
    · simp [wt]
  rw [aux_sym_237, aux_sym_7325, W.aux_sym_3356 _ e _ aux_sym_425.1 aux_sym_425.2 off, eq_of_nnreal_lem_213 hn]
  exact W.of_nnreal_lem_415 hn h_step_13091 hd ((aux_sym_2089 h hy).comp e) (aux_sym_61 hn) (t := fun β => τ β.aux_sym_73)
    fun β => ⟨(hτ β.aux_sym_73).1, (aux_eq_lem_7651 hτ (β, false)).2.symm⟩

omit hτ in
theorem aux_sym_8129 {𝔭 : aux_sym_360} (h_step_13091 : 𝔭.AuxNs149 R) (hd : 0 < 𝔭.depth R) (s s' t t' : aux_sym_788 R.n → ℝ≥0) :
    W.toAuxStruct239.AuxNs465 𝔭 (aux_sym_7325 W Z y s t) (aux_sym_7325 W Z y s' t') :=
  W.toAuxStruct239.aux_lem_9497 h_step_13091 (.aux_lem_28384 (aux_sym_2089 h hy))
    (W.aux_lem_26940 hn h_step_13091 hd _ _ (aux_sym_2089 h hy) fun _ => trivial) _ _

theorem aux_sym_7084 {u : ℕ → ℕ} (hu : (aux_sym_360.fin u).AuxNs149 R) (hd : 0 < (aux_sym_360.fin u).depth R)
    (h2 : 2 * (aux_sym_360.fin u).depth R < τ 6) (e : y 6 = aux_sym_2745 u) {s : aux_sym_788 R.n → ℝ≥0}
    (hs : ∀ β, s β = if aux_sym_788.aux_sym_73 β = 6 then 1 else 0) :
    W.ν (.fin u) (aux_sym_7325 W Z y s 0) = W.ν (.fin u) (aux_sym_7325 W Z 0 s 0) := by
  have small : R.aux_sym_270 (Z (none, true)) := by simpa using aux_lem_27487 (h.aux_sym_10048 (none, true)) 1
  have indep := prod_lem_22 h (α := (none, false)) (γ := (none, true)) (by simp) 1
  rw [one_smul] at indep
  have := W.eq_of_prod_lem_2 hu hd (o := aux_sym_61 hn none) rfl (h.aux_sym_10048 (none, false))
    (h2.trans_eq (aux_eq_lem_7651 hτ (none, false)).2.symm) (h.1 (none, true)) indep small
  rw [aux_sym_7325, aux_sym_7325, aux_eq_lem_10721, eq_of_nnreal_lem_36 hn hs, W.toAuxStruct239.eq_of_nnreal_lem_26 (.aux_lem_28384 (aux_sym_2089 h hy)),
    W.toAuxStruct239.eq_of_nnreal_lem_26 (.aux_lem_28384 h)]
  rw [← e] at this
  exact this

end

theorem aux_eq_lem_15829 (hs : W.toAuxStruct239.AuxStruct286) {u : ℕ → ℕ} (hu : (aux_sym_360.inf u).AuxNs149 R) (hd : (aux_sym_360.inf u).depth R = 1)
    (y : aux_sym_3628 ℤ) : W.ν (.inf u) (aux_sym_237 W τ Z fun l => (y l : auxDef_283)) = W.ν (.inf u) (aux_sym_237 W τ Z 0) := by
  have hy := aux_lem_25436 (R := R) (fun l => (hτ l).1) y
  rw [aux_sym_237, aux_sym_237, aux_sym_7325, aux_sym_7325, aux_eq_lem_10721]
  set w := wt (fun β : aux_sym_788 R.n => τ β.aux_sym_73) 0 with hw
  refine (aux_lem_25723 (P := fun V => R.AuxNs212 V (aux_sym_10243 R τ) ∧ W.ν (.inf u) (W.K V w) = W.ν (.inf u) (W.K Z w))
    ⟨h, rfl⟩ fun V β ⟨hV, e⟩ => ⟨aux_lem_17770 hy hV β, ?_⟩).2
  have one := W.aux_sym_10801 hn hs hu hd (aux_sym_61 hn β) (hV.aux_sym_10048 (β, false)) (hτ β.aux_sym_73).1
    (aux_eq_lem_7651 hτ (β, false)).2.ge (fun i => (hV.1 (β, true) i).comp (y β.aux_sym_73 * ·))
    (prod_lem_22 hV (γ := (β, true)) (by simp) (y β.aux_sym_73)) (aux_lem_27487 (hV.aux_sym_10048 (β, true)) _)
  have all := W.toAuxStruct239.dist_le_of_nnreal_lem_84 hu (W.aux_lem_26940 hn hu (hd ▸ one_pos)) (fun _ => trivial) (β, false) hV
    (aux_lem_17770 hy hV β) w (eq_of_nnreal_lem_442 hn _ _ β) (dist_eq_zero.2 one.symm).le
  rw [← e, eq_comm, MeasureEventuallyNs.aux_sym_4519]
  simpa using all

end aux_sym_4249.AuxNs4096
