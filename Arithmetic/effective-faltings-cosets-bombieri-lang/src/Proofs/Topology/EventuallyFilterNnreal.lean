import Proofs.Topology.FilterLogNnrealEq
import Proofs.Measure.MeasureEventuallyFilter4

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.G
open aux_sym_4249 aux_sym_4249.AuxNs1028
open aux_sym_4249.AuxNs4096.MeasureTendstoNs3 (tendsto_nhds_lem_44 tendsto_nhds_lem_203 eventually_filter_le_of_tendsto_lem_4 aux_eq_zero_lem_880 aux_eq_lem_9503
  prod_lem_22 aux_lem_27487)

variable {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)

def nnrealDef_108 (R : AuxNs6363) (τ : ι → ℝ≥0) : AuxStruct196 dep → ℕ → ℝ
  | (β, false) => fun i => τ (aux_sym_788.aux_sym_73 β) * R.J i
  | (_, true) => R.logDef_34

variable {dep} {R : AuxNs6363} {τ : ι → ℝ≥0} {Z : AuxStruct196 dep → auxDef_6683} {y : ι → auxDef_283}

theorem aux_eq_lem_7651 (hτ : ∀ l, 0 < τ l ∧ τ l < 2) (α : AuxStruct196 dep) :
    R.AuxNs2477 (nnrealDef_108 dep R τ α) ∧ R.aux_decl_53 (nnrealDef_108 dep R τ α) = nnrealDef_114 (fun β => τ (aux_sym_788.aux_sym_73 β)) 0 α := by
  obtain ⟨β, _ | _⟩ := α
  exacts [aux_eq_lem_9503 (hτ (aux_sym_788.aux_sym_73 β)).1 (hτ (aux_sym_788.aux_sym_73 β)).2, aux_eq_zero_lem_880]

variable (dep) in
theorem aux_lem_7412 (R : AuxNs6363) (hτ : ∀ l, 0 < τ l ∧ τ l < 2) : ∃ Z : AuxStruct196 dep → auxDef_6683, R.AuxNs212 Z (nnrealDef_108 dep R τ) := by
  obtain ⟨Z, aux_sym_5944, -⟩ := AuxNs6363.aux_exists_lem_49 (Z := fun e : Empty => e.elim) (fun e => e.elim)
    fun α => (aux_eq_lem_7651 (dep := dep) (R := R) hτ α).1
  exact ⟨Z, aux_sym_5944⟩

theorem aux_lem_25436 (hτ : ∀ l, 0 < τ l) (y : ι → ℤ) : AuxNs331 R τ fun l => (y l : auxDef_283) := by
  refine fun l => ⟨AuxNs6363.aux_lem_2524 _, ?_⟩
  exact (AuxNs6363.aux_eq_lem_283 (tendsto_nhds_lem_203 (y l))).trans_lt (NNReal.coe_pos.2 (hτ l))

theorem aux_lem_14784 (hτ : ∀ l, 0 < τ l) : AuxNs331 R τ (0 : ι → auxDef_283) := aux_lem_25436 hτ 0

theorem aux_lem_703 (hτ : ∀ l, 0 < τ l) {x : ι → auxDef_283} (h : logDef_61 R x) : AuxNs331 R τ x :=
  fun l => ⟨(h l).1, (h l).2.trans_lt (NNReal.coe_pos.2 (hτ l))⟩

theorem aux_lem_7021 (y : ι → ℤ) : logDef_61 R fun l => (y l : auxDef_283) :=
  fun l => ⟨AuxNs6363.aux_lem_2524 _, AuxNs6363.aux_eq_lem_283 (tendsto_nhds_lem_203 (y l))⟩

theorem aux_lem_17770 (hy : AuxNs331 R τ y) {V : AuxStruct196 dep → auxDef_6683} (h : R.AuxNs212 V (nnrealDef_108 dep R τ)) (β : aux_sym_788 dep) :
    R.AuxNs212 (MeasureEventuallyNs.aux_sym_4519 (β, false) (β, true) (y (aux_sym_788.aux_sym_73 β)) V) (nnrealDef_108 dep R τ) :=
  MeasureEventuallyNs.of_eventually_filter_lem_17 h (by simp) (eventually_filter_le_of_tendsto_lem_4 (tendsto_nhds_lem_44 (hy (aux_sym_788.aux_sym_73 β)).1) (hy (aux_sym_788.aux_sym_73 β)).2)

theorem aux_sym_2089 (h : R.AuxNs212 Z (nnrealDef_108 dep R τ)) (hy : AuxNs331 R τ y) : R.AuxNs212 (aux_sym_53 dep y Z) (nnrealDef_108 dep R τ) :=
  aux_lem_25723 (P := fun V => R.AuxNs212 V (nnrealDef_108 dep R τ)) h fun _ β hV => aux_lem_17770 hy hV β

theorem aux_sym_5322 {E} (h : R.aux_sym_7357 Z E) :
    R.aux_sym_7357 (aux_sym_53 dep y Z) fun p => aux_sym_53 dep (auxDef_11271 p.1 ((p.2 : ℕ) ^ R.n) y) (E p) := by
  have := AuxNs594.of_zmod_eventually_lem h (Z' := aux_sym_53 dep y Z) (fun p => auxDef_2897 (auxDef_11271 p.1 ((p.2 : ℕ) ^ R.n) y))
    (Eventually.of_forall fun _ => aux_surjective_lem_70 _) fun p ω => by
      funext ⟨β, b⟩
      cases b <;> simp [auxDef_2897, aux_sym_53, auxDef_11271]
  convert this using 1
  funext p ⟨β, b⟩ ω
  cases b <;> rfl

variable {a b c : ℕ → ℕ} (W : AuxNs2914 R a b c)

variable (dep) in
def auxDef_10120 (Z : AuxStruct196 dep → auxDef_6683) (y : ι → auxDef_283) (s t : aux_sym_788 dep → ℝ≥0) : W.X := W.K (aux_sym_53 dep y Z) (wt dep s t)

variable (dep) in
def nnrealDef_128 (τ : ι → ℝ≥0) (Z : AuxStruct196 dep → auxDef_6683) (y : ι → auxDef_283) : W.X := auxDef_10120 dep W Z y (fun β => τ (aux_sym_788.aux_sym_73 β)) 0

variable {W} (hn : 0 < R.n) (hd : ∀ l, dep l ≤ R.n) (hτ : ∀ l, 0 < τ l ∧ τ l < 2) (h : R.AuxNs212 Z (nnrealDef_108 dep R τ))
  (hy : AuxNs331 R τ y)
include hn hd hτ h

section
include hy

theorem aux_sym_8384 (s s' t t' : aux_sym_788 dep → ℝ≥0) :
    auxDef_10120 dep W Z y (s + s') (t + t') = auxDef_10120 dep W Z y s t ⊞ auxDef_10120 dep W Z y s' t' := by
  rw [auxDef_10120, aux_lem_14003, W.toAuxStruct239.aux_eq_lem_10984 (.aux_lem_28384 (aux_sym_2089 h hy)), auxDef_10120, auxDef_10120]

theorem aux_sym_6005 (ξ : ℝ≥0) (s t : aux_sym_788 dep → ℝ≥0) : auxDef_10120 dep W Z y (ξ • s) (ξ • t) = ξ • auxDef_10120 dep W Z y s t := by
  rw [auxDef_10120, aux_eq_lem_391, W.toAuxStruct239.eq_of_nnreal_lem_186 (.aux_lem_28384 (aux_sym_2089 h hy)), auxDef_10120]

theorem aux_sym_10600 {s t : aux_sym_788 dep → ℝ≥0} : auxDef_10120 dep W Z y s t = 0 ↔ s = 0 ∧ t = 0 := by
  rw [← iff_of_nnreal_lem hd]
  refine ⟨AuxNs4096.MeasureTendstoNs3.aux_eq_zero_lem_1036 W.toAuxStruct239 (.aux_lem_28384 (aux_sym_2089 h hy)), fun e => ?_⟩
  rw [auxDef_10120, e, W.toAuxStruct239.aux_eq_zero_lem_965 (.aux_lem_28384 (aux_sym_2089 h hy))]

theorem aux_sym_455 {s t : aux_sym_788 dep → ℝ≥0} (hst : ∀ β, s β ≤ t β ∨ y (aux_sym_788.aux_sym_73 β) = 0) :
    auxDef_10120 dep W Z y s t = auxDef_10120 dep W Z 0 s t := by
  rw [auxDef_10120, auxDef_10120, aux_eq_lem_10721]
  refine (aux_lem_25723 (P := fun V => R.AuxNs212 V (nnrealDef_108 dep R τ) ∧ W.K V (wt dep s t) = W.K Z (wt dep s t)) ⟨h, rfl⟩
    fun V β ⟨hV, e⟩ => ⟨aux_lem_17770 hy hV β, ?_⟩).2
  rw [← e, MeasureEventuallyNs.aux_sym_4519]
  rcases hst β with le | zero
  · have size := (aux_lem_17770 hy hV β).aux_sym_10048 (β, false)
    rw [MeasureEventuallyNs.aux_sym_4519, Function.update_self] at size
    have := W.aux_sym_10435 V (β, false) (β, true) 1 (y (aux_sym_788.aux_sym_73 β)) (wt dep s t) (by simp) (AuxStruct239.AuxStruct302.aux_lem_28384 hV).1
      hV.aux_lem_17768 (AuxNs6363.aux_lem_2524 1) (hy (aux_sym_788.aux_sym_73 β)).1 (by simp) ⟨_, by rwa [one_smul]⟩ fun l => by
        simpa only [eq_of_nnreal_lem_442 hd, eq_of_nnreal_lem_25 hd] using le_of_nnreal_lem_166 _ le l
    rwa [one_smul] at this
  · rw [zero, zero_smul, add_zero, Function.update_eq_self]

theorem aux_sym_4313 (s t : aux_sym_788 dep → ℝ≥0) : W.D (auxDef_10120 dep W Z y s t) = aux_sym_6129 (auxDef_10120 dep W Z y s t) (nnrealDef_128 dep W τ Z y) := by
  rw [nnrealDef_128, auxDef_10120, auxDef_10120, eq_of_nnreal_lem_213 hd (fun β => τ (aux_sym_788.aux_sym_73 β)) 0]
  refine W.eq_of_nnreal_lem_237 hn (aux_sym_2089 h hy) _ (fun α => (aux_eq_lem_7651 hτ α).2.symm) fun α j hj => .inl ?_
  rw [eq_of_nnreal_lem_213 hd]
  exact ite_eq_right hj.ne'

theorem aux_sym_6221 (s t : aux_sym_788 dep → ℝ≥0) : aux_sym_6129 (auxDef_10120 dep W Z y s 0) (auxDef_10120 dep W Z y 0 t) = 0 := by
  rw [auxDef_10120, auxDef_10120, W.toAuxStruct239.sum_lem_44 (.aux_lem_28384 (aux_sym_2089 h hy))]
  refine Finset.sum_eq_zero fun ⟨β, b⟩ _ => ?_
  cases b <;> simp [wt]

theorem aux_sym_1969 {𝔭 : aux_sym_360} (h_step_13091 : 𝔭.AuxNs149 R) (aux_sym_4142 : 𝔭.depth R = 1) : W.toAuxStruct239.Top 𝔭 (nnrealDef_128 dep W τ Z y) := by
  let e : aux_sym_788 dep ↪ AuxStruct196 dep := ⟨fun β => (β, false), fun _ _ e => congrArg Prod.fst e⟩
  have aux_sym_425 := AuxStruct239.AuxStruct302.aux_lem_28384 (aux_sym_2089 h hy)
  have off : ∀ p : AuxStruct196 dep × Fin R.n, p.1 ∉ Set.range e → wt dep (fun β => τ (aux_sym_788.aux_sym_73 β)) 0 p = 0 := by
    rintro ⟨⟨β, _ | _⟩, j⟩ hp
    · exact absurd ⟨β, rfl⟩ hp
    · simp [wt]
  rw [nnrealDef_128, auxDef_10120, W.aux_sym_3356 _ e _ aux_sym_425.1 aux_sym_425.2 off, eq_of_nnreal_lem_213 hd]
  exact W.of_nnreal_lem_415 hn h_step_13091 aux_sym_4142 ((aux_sym_2089 h hy).comp e) (aux_decl_928 hd) (t := fun β => τ (aux_sym_788.aux_sym_73 β))
    fun β => ⟨(hτ (aux_sym_788.aux_sym_73 β)).1, (aux_eq_lem_7651 hτ (β, false)).2.symm⟩

omit hτ in
theorem aux_sym_8129 {𝔭 : aux_sym_360} (h_step_13091 : 𝔭.AuxNs149 R) (aux_sym_4142 : 0 < 𝔭.depth R) (s s' t t' : aux_sym_788 dep → ℝ≥0) :
    W.toAuxStruct239.AuxNs465 𝔭 (auxDef_10120 dep W Z y s t) (auxDef_10120 dep W Z y s' t') :=
  W.toAuxStruct239.aux_lem_9497 h_step_13091 (.aux_lem_28384 (aux_sym_2089 h hy))
    (W.aux_lem_26940 hn h_step_13091 aux_sym_4142 _ _ (aux_sym_2089 h hy) fun _ => trivial) _ _

theorem aux_sym_7084 {ϖ : ι} (h1 : dep ϖ = 1) {u : ℕ → ℕ} (hu : (aux_sym_360.fin u).AuxNs149 R) (hdu : 0 < (aux_sym_360.fin u).depth R)
    (h2 : 2 * (aux_sym_360.fin u).depth R < τ ϖ) (e : y ϖ = aux_sym_2745 u) {s : aux_sym_788 dep → ℝ≥0}
    (hs : ∀ β, s β = if aux_sym_788.aux_sym_73 β = ϖ then 1 else 0) :
    W.ν (.fin u) (auxDef_10120 dep W Z y s 0) = W.ν (.fin u) (auxDef_10120 dep W Z 0 s 0) := by
  have small : R.aux_sym_270 (Z (auxDef_13769 ϖ h1, true)) := by simpa using aux_lem_27487 (h.aux_sym_10048 (auxDef_13769 ϖ h1, true)) 1
  have indep := prod_lem_22 h (α := (auxDef_13769 ϖ h1, false)) (γ := (auxDef_13769 ϖ h1, true)) (by simp) 1
  rw [one_smul] at indep
  have := W.eq_of_prod_lem_2 hu hdu (o := aux_decl_928 hd (auxDef_13769 ϖ h1)) rfl (h.aux_sym_10048 (auxDef_13769 ϖ h1, false))
    (h2.trans_eq (aux_eq_lem_7651 hτ (auxDef_13769 ϖ h1, false)).2.symm) (h.1 (auxDef_13769 ϖ h1, true)) indep small
  rw [auxDef_10120, auxDef_10120, aux_eq_lem_10721, aux_sym_7558 hd h1 hs, W.toAuxStruct239.eq_of_nnreal_lem_26 (.aux_lem_28384 (aux_sym_2089 h hy)),
    W.toAuxStruct239.eq_of_nnreal_lem_26 (.aux_lem_28384 h)]
  rw [← e] at this
  exact this

end

theorem aux_sym_10801 (hs : W.toAuxStruct239.AuxStruct286) {u : ℕ → ℕ} (hu : (aux_sym_360.inf u).AuxNs149 R) (hdu : (aux_sym_360.inf u).depth R = 1)
    (hy : logDef_61 R y) : W.ν (.inf u) (nnrealDef_128 dep W τ Z y) = W.ν (.inf u) (nnrealDef_128 dep W τ Z 0) := by
  have hy' : AuxNs331 R τ y := aux_lem_703 (fun l => (hτ l).1) hy
  rw [nnrealDef_128, nnrealDef_128, auxDef_10120, auxDef_10120, aux_eq_lem_10721]
  set w := wt dep (n := R.n) (fun β : aux_sym_788 dep => τ (aux_sym_788.aux_sym_73 β)) 0 with hw
  refine (aux_lem_25723 (P := fun V => R.AuxNs212 V (nnrealDef_108 dep R τ) ∧ W.ν (.inf u) (W.K V w) = W.ν (.inf u) (W.K Z w))
    ⟨h, rfl⟩ fun V β ⟨hV, e⟩ => ⟨aux_lem_17770 hy' hV β, ?_⟩).2
  have one := W.aux_sym_10801 hn hs hu hdu (aux_decl_928 hd β) (hV.aux_sym_10048 (β, false)) (hτ (aux_sym_788.aux_sym_73 β)).1
    (aux_eq_lem_7651 hτ (β, false)).2.ge (fun i => (hV.1 (β, true) i).comp (y (aux_sym_788.aux_sym_73 β) i * ·))
    (prod_lem_22 hV (γ := (β, true)) (by simp) (y (aux_sym_788.aux_sym_73 β)))
    (aux_lem_353 (hV.aux_sym_10048 (β, true)) (hy (aux_sym_788.aux_sym_73 β)).1 (hy (aux_sym_788.aux_sym_73 β)).2)
  have all := W.toAuxStruct239.dist_le_of_nnreal_lem_84 hu (W.aux_lem_26940 hn hu (hdu ▸ one_pos)) (fun _ => trivial) (β, false) hV
    (aux_lem_17770 hy' hV β) w (eq_of_nnreal_lem_442 hd _ _ β) (dist_eq_zero.2 one.symm).le
  rw [← e, eq_comm, MeasureEventuallyNs.aux_sym_4519]
  simpa using all

end aux_sym_5167.G
