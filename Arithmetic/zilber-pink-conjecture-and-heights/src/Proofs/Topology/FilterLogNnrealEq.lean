import Proofs.Topology.ZmodPrimeTendsto
import Proofs.Measure.MeasurableMeasureTendstoEq8

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.G
open aux_sym_4249 aux_sym_4249.AuxNs1028

section Frames
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

theorem aux_eq_lem_10721 (Z : AuxStruct196 dep → auxDef_6683) : aux_sym_53 dep (0 : ι → auxDef_283) Z = Z := by
  funext ⟨β, b⟩
  cases b <;> simp [aux_sym_53]

def finsetDef_267 (s : Finset (aux_sym_788 dep)) (y : ι → auxDef_283) (Z : AuxStruct196 dep → auxDef_6683) : AuxStruct196 dep → auxDef_6683
  | (β, false) => if β ∈ s then Z (β, false) + y (aux_sym_788.aux_sym_73 β) • Z (β, true) else Z (β, false)
  | (β, true) => Z (β, true)

theorem aux_eq_lem_13745 (y : ι → auxDef_283) (Z : AuxStruct196 dep → auxDef_6683) : finsetDef_267 ∅ y Z = Z := by
  funext ⟨β, b⟩
  cases b <;> simp [finsetDef_267]

theorem finset_eq_lem_97 (y : ι → auxDef_283) (Z : AuxStruct196 dep → auxDef_6683) : finsetDef_267 Finset.univ y Z = aux_sym_53 dep y Z := by
  funext ⟨β, b⟩
  cases b <;> simp [finsetDef_267, aux_sym_53]

theorem eq_of_finset_lem_436 {s : Finset (aux_sym_788 dep)} {β : aux_sym_788 dep} (hβ : β ∉ s) (y : ι → auxDef_283) (Z : AuxStruct196 dep → auxDef_6683) :
    finsetDef_267 (insert β s) y Z = MeasureEventuallyNs.aux_sym_4519 (β, false) (β, true) (y (aux_sym_788.aux_sym_73 β)) (finsetDef_267 s y Z) := by
  funext ⟨γ, b⟩
  cases b
  · by_cases hγ : γ = β
    · simp [finsetDef_267, MeasureEventuallyNs.aux_sym_4519, hγ, hβ]
    · simp [finsetDef_267, MeasureEventuallyNs.aux_sym_4519, hγ]
  · simp [finsetDef_267, MeasureEventuallyNs.aux_sym_4519]

theorem aux_lem_25723 {P : (AuxStruct196 dep → auxDef_6683) → Prop} {y : ι → auxDef_283} {Z : AuxStruct196 dep → auxDef_6683} (base : P Z)
    (step : ∀ V β, P V → P (MeasureEventuallyNs.aux_sym_4519 (β, false) (β, true) (y (aux_sym_788.aux_sym_73 β)) V)) : P (aux_sym_53 dep y Z) := by
  rw [← finset_eq_lem_97]
  induction (Finset.univ : Finset (aux_sym_788 dep)) using Finset.induction_on with
  | empty => rwa [aux_eq_lem_13745]
  | insert β s hβ ih => exact eq_of_finset_lem_436 hβ y Z ▸ step _ β ih

def auxDef_2897 {A : Type} [CommRing A] (y : ι → A) : (AuxStruct196 dep → A) →+ (AuxStruct196 dep → A) where
  toFun := aux_sym_53 dep y
  map_zero' := by
    funext ⟨β, b⟩
    cases b <;> simp [aux_sym_53]
  map_add' v w := by
    funext ⟨β, b⟩
    cases b
    · simp only [aux_sym_53, Pi.add_apply, smul_eq_mul]
      ring
    · rfl

theorem aux_surjective_lem_70 {A : Type} [CommRing A] (y : ι → A) : Function.Surjective (auxDef_2897 (dep := dep) y) := fun v =>
  ⟨aux_sym_53 dep (-y) v, by
    funext ⟨β, b⟩
    cases b <;> simp [auxDef_2897, aux_sym_53]⟩

end Frames

section Weights
variable {ι : Type} [DecidableEq ι] {dep : ι → ℕ} {n : ℕ}

theorem aux_lt_lem_1127 (hd : ∀ l, dep l ≤ n) (β : aux_sym_788 dep) : aux_sym_788.aux_decl_404 β < n := lt_of_lt_of_le β.2 (hd _)

def aux_decl_928 (hd : ∀ l, dep l ≤ n) (β : aux_sym_788 dep) : Fin n := ⟨aux_sym_788.aux_decl_404 β, aux_lt_lem_1127 hd β⟩

def nnrealDef_114 (s t : aux_sym_788 dep → ℝ≥0) (α : AuxStruct196 dep) : ℝ≥0 := if α.2 then t α.1 else s α.1

theorem eq_of_nnreal_lem_213 (hd : ∀ l, dep l ≤ n) (s t : aux_sym_788 dep → ℝ≥0) :
    wt dep (n := n) s t = nnrealDef_68 (fun α => aux_decl_928 hd α.1) (nnrealDef_114 s t) := by
  funext q
  simp [wt, nnrealDef_68, aux_sym_10420, aux_decl_928, nnrealDef_114, Fin.ext_iff]

theorem eq_of_nnreal_lem_442 (hd : ∀ l, dep l ≤ n) (s t : aux_sym_788 dep → ℝ≥0) (β : aux_sym_788 dep) (j : Fin n) :
    wt dep s t ((β, false), j) = aux_sym_10420 (aux_decl_928 hd β) (s β) j := by
  simp [eq_of_nnreal_lem_213 hd, nnrealDef_68, nnrealDef_114]

theorem eq_of_nnreal_lem_25 (hd : ∀ l, dep l ≤ n) (s t : aux_sym_788 dep → ℝ≥0) (β : aux_sym_788 dep) (j : Fin n) :
    wt dep s t ((β, true), j) = aux_sym_10420 (aux_decl_928 hd β) (t β) j := by
  simp [eq_of_nnreal_lem_213 hd, nnrealDef_68, nnrealDef_114]

theorem aux_lem_14003 (s s' t t' : aux_sym_788 dep → ℝ≥0) : wt dep (n := n) (s + s') (t + t') = wt dep s t + wt dep s' t' := by
  funext q
  simp only [wt, Pi.add_apply]
  split_ifs <;> simp

theorem aux_eq_lem_391 (ξ : ℝ≥0) (s t : aux_sym_788 dep → ℝ≥0) : wt dep (n := n) (ξ • s) (ξ • t) = ξ • wt dep s t := by
  funext q
  simp only [wt, Pi.smul_apply]
  split_ifs <;> simp

theorem iff_of_nnreal_lem (hd : ∀ l, dep l ≤ n) {s t : aux_sym_788 dep → ℝ≥0} : wt dep (n := n) s t = 0 ↔ s = 0 ∧ t = 0 := by
  refine ⟨fun h => ⟨funext fun β => ?_, funext fun β => ?_⟩, ?_⟩
  · simpa [eq_of_nnreal_lem_442 hd, aux_sym_10420] using congrFun h ((β, false), aux_decl_928 hd β)
  · simpa [eq_of_nnreal_lem_25 hd, aux_sym_10420] using congrFun h ((β, true), aux_decl_928 hd β)
  · rintro ⟨rfl, rfl⟩
    funext q
    simp [wt]

def auxDef_13769 (ϖ : ι) (h1 : dep ϖ = 1) : aux_sym_788 dep := ⟨(ϖ, 0), show 0 < dep ϖ by omega⟩

theorem aux_iff_lem_392 {ϖ : ι} (h1 : dep ϖ = 1) {β : aux_sym_788 dep} : aux_sym_788.aux_sym_73 β = ϖ ↔ β = auxDef_13769 ϖ h1 := by
  obtain ⟨⟨l, j⟩, hj⟩ := β
  change l = ϖ ↔ _
  constructor
  · rintro rfl
    have hj' : j < dep l := hj
    have : j = 0 := by omega
    subst this
    rfl
  · intro e
    exact congrArg (fun b : aux_sym_788 dep => b.1.1) e

theorem aux_sym_7558 (hd : ∀ l, dep l ≤ n) {ϖ : ι} (h1 : dep ϖ = 1) {s : aux_sym_788 dep → ℝ≥0}
    (hs : ∀ β, s β = if aux_sym_788.aux_sym_73 β = ϖ then 1 else 0) :
    wt dep (n := n) s 0 = fun p => if p.1 = (auxDef_13769 ϖ h1, false) then aux_sym_10420 (aux_decl_928 hd (auxDef_13769 ϖ h1)) 1 p.2 else 0 := by
  funext ⟨⟨β, b⟩, j⟩
  cases b
  · by_cases hβ : β = auxDef_13769 ϖ h1 <;> simp [eq_of_nnreal_lem_442 hd, hs, aux_iff_lem_392 h1, hβ, aux_sym_10420]
  · simp [wt]

end Weights

theorem aux_lem_353 {R : AuxNs6363} {X : auxDef_6683} (h : R.AuxNs131 X R.logDef_34) {u : auxDef_283} (hu : R.AuxNs408 u)
    (h0 : R.aux_decl_53 (fun i => Real.log (max 1 |(u i : ℝ)|)) = 0) : R.aux_sym_270 (u • X) := fun ε hε => by
  refine MeasureEventuallyNs.aux_lem_31464 h.aux_sym_277 _ ?_
  filter_upwards [AuxNs4096.MeasureTendstoNs3.eventually_filter_le_of_tendsto_lem_4 (AuxNs4096.MeasureTendstoNs3.tendsto_nhds_lem_44 hu) (h0.trans_lt hε),
    AuxNs6363.tendsto_filter_lem_9.eventually_ge_atTop 1] with i hi aux_sym_5952
  refine le_trans ?_ hi
  rw [mul_assoc]
  exact le_mul_of_one_le_left (by positivity) aux_sym_5952

end aux_sym_5167.G
