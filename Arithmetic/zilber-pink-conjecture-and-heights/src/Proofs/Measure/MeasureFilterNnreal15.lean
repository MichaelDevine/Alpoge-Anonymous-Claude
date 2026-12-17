module

public import Proofs.Measure.MeasureEventuallyFilterLe61
public import Proofs.Topology.ZmodPrimeTendsto2
import Proofs.Measure.MeasurableMeasureTendstoEq8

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
  rcases α with ⟨β, _ | _⟩
  · obtain ⟨h1, h2⟩ :=
      aux_eq_lem_9503 (R := R) (t := τ β.aux_sym_73) (mod_cast (hτ β.aux_sym_73).1) (mod_cast (hτ β.aux_sym_73).2)
    exact ⟨h1, by simpa [aux_sym_10243, aux_sym_357] using h2⟩
  · exact ⟨aux_eq_zero_lem_880.1, by simpa [aux_sym_10243, aux_sym_357] using (aux_eq_zero_lem_880 (R := R)).2⟩

private theorem aux_lem_31716 {σ : Type} [Fintype σ] {V : σ → auxDef_6683} {z : σ → ℕ → ℝ} (h : R.AuxNs212 V z)
    (α : σ) : R.AuxNs131 (V α) (z α) :=
  h.comp ⟨fun _ : Unit => α, fun _ _ _ => Subsingleton.elim _ _⟩

theorem aux_lem_7412 (R : AuxNs6363) (hτ : ∀ l, 0 < τ l ∧ τ l < 2) :
    ∃ Z, R.AuxNs212 Z (aux_sym_10243 R τ) :=
  let ⟨V, hV, _⟩ :=
    AuxNs6363.aux_exists_lem_49 (Z := fun e : Empty => e.elim) (·.elim) (aux_eq_lem_7651 hτ · |>.1)
  ⟨V, hV⟩

theorem aux_lem_25436 (hτ : ∀ l, 0 < τ l) (y : aux_sym_3628 ℤ) : aux_sym_7570 R τ fun l => (y l : auxDef_283) := fun l =>
  ⟨AuxNs6363.aux_lem_2524 (y l), by
    simpa [AuxNs6363.aux_decl_53, AuxNs6363.aux_eq_lem_283 (tendsto_nhds_lem_203 (y l))] using hτ l⟩

theorem aux_lem_14784 (hτ : ∀ l, 0 < τ l) : aux_sym_7570 R τ 0 := by
  convert aux_lem_25436 (R := R) hτ 0 using 1

private theorem aux_lem_17770 (hy : aux_sym_7570 R τ y) {V : AuxStruct196 R.n → auxDef_6683} (h : R.AuxNs212 V (aux_sym_10243 R τ))
    (β : aux_sym_788 R.n) : R.AuxNs212 (MeasureEventuallyNs.aux_sym_4519 (β, false) (β, true) (y β.aux_sym_73) V) (aux_sym_10243 R τ) :=
  MeasureEventuallyNs.of_eventually_filter_lem_17 h (by simp) <| by
    simpa [aux_sym_10243] using eventually_filter_le_of_tendsto_lem_4 (tendsto_nhds_lem_44 (hy β.aux_sym_73).1) (hy β.aux_sym_73).2

theorem aux_sym_2089 (h : R.AuxNs212 Z (aux_sym_10243 R τ)) (hy : aux_sym_7570 R τ y) : R.AuxNs212 (aux_sym_53 y Z) (aux_sym_10243 R τ) :=
  aux_lem_25723 (P := fun V => R.AuxNs212 V (aux_sym_10243 R τ)) h fun _ β hV => aux_lem_17770 hy hV β

private theorem aux_lem_19527 (h : R.AuxNs212 Z (aux_sym_10243 R τ)) (hy : aux_sym_7570 R τ y) : AuxStruct239.AuxStruct302 R (aux_sym_53 y Z) :=
  .aux_lem_28384 (aux_sym_2089 h hy)

theorem aux_sym_5322 {E} (h : R.aux_sym_7357 Z E) :
    R.aux_sym_7357 (aux_sym_53 y Z) fun p => aux_sym_53 (aux_sym_81 p.1 ((p.2 : ℕ) ^ R.n) y) (E p) := by
  convert AuxNs594.of_zmod_eventually_lem h (fun p => auxDef_8935 (aux_sym_81 p.1 ((p.2 : ℕ) ^ R.n) y))
    (.of_forall fun p => aux_surjective_lem_70 _) (fun p ω => ?_) using 1 <;>
    [funext p ⟨β, b⟩ ω; funext ⟨β, b⟩] <;> cases b <;> simp [aux_sym_53, auxDef_8935, aux_sym_81]

variable {a b c : ℕ → ℕ} (W : AuxNs2914 R a b c)

def aux_sym_7325 (Z : AuxStruct196 R.n → auxDef_6683) (y : aux_sym_3628 auxDef_283) (s t : aux_sym_788 R.n → ℝ≥0) : W.X := W.K (aux_sym_53 y Z) (wt s t)

def aux_sym_237 (τ : Fin 7 → ℝ≥0) (Z : AuxStruct196 R.n → auxDef_6683) (y : aux_sym_3628 auxDef_283) : W.X := aux_sym_7325 W Z y (fun β => τ β.aux_sym_73) 0

variable {W} (hn : 0 < R.n) (hτ : ∀ l, 0 < τ l ∧ τ l < 2) (h : R.AuxNs212 Z (aux_sym_10243 R τ))
  (hy : aux_sym_7570 R τ y)
include hn hτ h

section
include hy

theorem aux_sym_8384 (s s' t t' : aux_sym_788 R.n → ℝ≥0) :
    aux_sym_7325 W Z y (s + s') (t + t') = aux_sym_7325 W Z y s t ⊞ aux_sym_7325 W Z y s' t' := by
  simp only [aux_sym_7325, aux_lem_14003, W.toAuxStruct239.aux_eq_lem_10984 (aux_lem_19527 h hy)]

theorem aux_sym_6005 (ξ : ℝ≥0) (s t : aux_sym_788 R.n → ℝ≥0) :
    aux_sym_7325 W Z y (ξ • s) (ξ • t) = ξ • aux_sym_7325 W Z y s t := by
  simp only [aux_sym_7325, aux_eq_lem_391, W.toAuxStruct239.eq_of_nnreal_lem_186 (aux_lem_19527 h hy)]

theorem aux_sym_10600 {s t : aux_sym_788 R.n → ℝ≥0} : aux_sym_7325 W Z y s t = 0 ↔ s = 0 ∧ t = 0 := by
  refine ⟨fun e => (iff_of_nnreal_lem hn).1 (aux_eq_zero_lem_1036 _ (aux_lem_19527 h hy) e), ?_⟩
  rintro ⟨rfl, rfl⟩
  rw [aux_sym_7325, (iff_of_nnreal_lem hn).2 ⟨rfl, rfl⟩, W.toAuxStruct239.aux_eq_zero_lem_965 (aux_lem_19527 h hy)]

theorem aux_sym_455 {s t : aux_sym_788 R.n → ℝ≥0} (hst : ∀ β, s β ≤ t β ∨ y β.aux_sym_73 = 0) :
    aux_sym_7325 W Z y s t = aux_sym_7325 W Z 0 s t := by
  simp only [aux_sym_7325, aux_eq_lem_10721]
  refine (aux_lem_25723 (P := fun V => R.AuxNs212 V (aux_sym_10243 R τ) ∧ W.K V (wt s t) = W.K Z (wt s t))
    ⟨h, rfl⟩ ?_).2
  rintro V β ⟨hV, hK⟩
  refine ⟨aux_lem_17770 hy hV β, hK ▸ ?_⟩
  rcases hst β with hle | h0
  · have hF := AuxStruct239.AuxStruct302.aux_lem_28384 hV
    have aux_sym_2965 := aux_lem_31716 (aux_lem_17770 hy hV β) (β, false)
    simp only [MeasureEventuallyNs.aux_sym_4519, Function.update_self] at aux_sym_2965
    simpa [MeasureEventuallyNs.aux_sym_4519] using W.toAuxStruct239.aux_sym_10435 V (β, false) (β, true) 1 (y β.aux_sym_73) (wt s t)
      (by simp) hF.1 hF.2 (AuxNs6363.aux_lem_2524 1) (hy β.aux_sym_73).1 (.of_forall fun _ => one_ne_zero)
      ⟨_, by simpa using aux_sym_2965⟩ fun l => Finset.sum_le_sum fun j _ => by
        simp only [wt]
        split_ifs <;> simp_all
  · simp [MeasureEventuallyNs.aux_sym_4519, h0]

theorem aux_sym_4313 (s t : aux_sym_788 R.n → ℝ≥0) : W.D (aux_sym_7325 W Z y s t) = aux_sym_6129 (aux_sym_7325 W Z y s t) (aux_sym_237 W τ Z y) := by
  simp only [aux_sym_237, aux_sym_7325, eq_of_nnreal_lem_213 hn]
  exact W.eq_of_nnreal_lem_237 hn (aux_sym_2089 h hy) _ (fun α => (aux_eq_lem_7651 hτ α).2.symm) fun α j hj => by
    simp [nnrealDef_68, aux_sym_10420, hj.ne']

theorem aux_sym_6221 (s t : aux_sym_788 R.n → ℝ≥0) : aux_sym_6129 (aux_sym_7325 W Z y s 0) (aux_sym_7325 W Z y 0 t) = 0 := by
  rw [aux_sym_7325, aux_sym_7325, W.toAuxStruct239.sum_lem_44 (aux_lem_19527 h hy)]
  refine Finset.sum_eq_zero fun ⟨β, b⟩ _ => Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero ?_
  cases b <;> simp [wt]

theorem aux_sym_1969 {𝔭 : aux_sym_360} (h_step_13091 : 𝔭.AuxNs149 R) (hd : 𝔭.depth R = 1) : W.toAuxStruct239.Top 𝔭 (aux_sym_237 W τ Z y) := by
  have hF := aux_lem_19527 h hy
  let e : aux_sym_788 R.n ↪ AuxStruct196 R.n := ⟨fun β => (β, false), fun _ _ h => (Prod.mk.inj h).1⟩
  have he : ∀ β, e β = (β, false) := fun _ => rfl
  rw [aux_sym_237, aux_sym_7325, W.toAuxStruct239.aux_sym_3356 (aux_sym_53 y Z) e _ hF.1 hF.2]
  · convert W.of_nnreal_lem_415 hn h_step_13091 hd ((aux_sym_2089 h hy).comp e) (fun β => aux_sym_61 hn β) fun β =>
      ⟨(hτ β.aux_sym_73).1, by simpa [he, aux_sym_357] using ((aux_eq_lem_7651 hτ (β, false)).2).symm⟩ using 2
    funext ⟨β, j⟩
    simp only [he, wt, nnrealDef_68, aux_sym_10420, aux_sym_61, Fin.ext_iff]
    split_ifs <;> simp_all
  · rintro ⟨⟨β, _ | _⟩, j⟩ hp
    · exact absurd ⟨β, rfl⟩ hp
    · simp [wt]

omit hτ in
theorem aux_sym_8129 {𝔭 : aux_sym_360} (h_step_13091 : 𝔭.AuxNs149 R) (hd : 0 < 𝔭.depth R) (s s' t t' : aux_sym_788 R.n → ℝ≥0) :
    W.toAuxStruct239.AuxNs465 𝔭 (aux_sym_7325 W Z y s t) (aux_sym_7325 W Z y s' t') :=
  W.toAuxStruct239.aux_lem_9497 h_step_13091 (aux_lem_19527 h hy)
    (W.aux_lem_26940 hn h_step_13091 hd _ _ (aux_sym_2089 h hy) fun _ => trivial) _ _

theorem aux_sym_7084 {u : ℕ → ℕ} (hu : (aux_sym_360.fin u).AuxNs149 R) (hd : 0 < (aux_sym_360.fin u).depth R)
    (h2 : 2 * (aux_sym_360.fin u).depth R < τ 6) (e : y 6 = aux_sym_2745 u) {s : aux_sym_788 R.n → ℝ≥0}
    (hs : ∀ β, s β = if aux_sym_788.aux_sym_73 β = 6 then 1 else 0) :
    W.ν (.fin u) (aux_sym_7325 W Z y s 0) = W.ν (.fin u) (aux_sym_7325 W Z 0 s 0) := by
  have e1 : aux_sym_53 y Z (none, false) = Z (none, false) + aux_sym_2745 u • Z (none, true) := by
    rw [← e]
    rfl
  simp only [aux_sym_7325, aux_eq_lem_10721, eq_of_nnreal_lem_36 hn hs]
  rw [W.toAuxStruct239.eq_of_nnreal_lem_26 (aux_lem_19527 h hy), W.toAuxStruct239.eq_of_nnreal_lem_26 (.aux_lem_28384 h), e1]
  exact W.eq_of_prod_lem_2 hu hd (o := aux_sym_61 hn none) rfl (aux_lem_31716 h _)
    (by rw [(aux_eq_lem_7651 hτ _).2]; exact h2) (h.1 (none, true))
    (by simpa using prod_lem_22 h (α := (none, false)) (γ := (none, true)) (by simp) 1)
    (by simpa using aux_lem_27487 (aux_lem_31716 h (none, true)) 1)

end

theorem aux_eq_lem_15829 (hs : W.toAuxStruct239.AuxStruct286) {u : ℕ → ℕ} (hu : (aux_sym_360.inf u).AuxNs149 R)
    (hd : (aux_sym_360.inf u).depth R = 1) (y : aux_sym_3628 ℤ) :
    W.ν (.inf u) (aux_sym_237 W τ Z fun l => (y l : auxDef_283)) = W.ν (.inf u) (aux_sym_237 W τ Z 0) := by
  have hA := aux_lem_25436 (R := R) (fun l => (hτ l).1) y
  simp only [aux_sym_237, aux_sym_7325, aux_eq_lem_10721]
  set w := wt (fun β : aux_sym_788 R.n => τ β.aux_sym_73) 0
  refine (aux_lem_25723 (P := fun V => R.AuxNs212 V (aux_sym_10243 R τ) ∧
    W.ν (.inf u) (W.K V w) = W.ν (.inf u) (W.K Z w)) ⟨h, rfl⟩ ?_).2
  rintro V β ⟨hV, hν⟩
  refine ⟨aux_lem_17770 hA hV β, hν ▸ ?_⟩
  have hloc : ∀ i, Loc ((((y β.aux_sym_73 : ℤ) : auxDef_283) • V (β, true)) i) := fun i => by
    obtain ⟨I, hI⟩ := hV.1 (β, true) i
    exact ⟨I, fun ω ω' hω => by simp only [aux_eq_lem_15198, hI hω]⟩
  have aux_sym_4595 := W.aux_sym_10801 hn hs hu hd (aux_sym_61 hn β) (aux_lem_31716 hV _) (t := τ β.aux_sym_73) (hτ β.aux_sym_73).1
    (by rw [(aux_eq_lem_7651 hτ _).2]; exact le_rfl) hloc
    (prod_lem_22 hV (α := (β, false)) (γ := (β, true)) (by simp) _)
    (aux_lem_27487 (aux_lem_31716 hV (β, true)) (y β.aux_sym_73))
  have aux_sym_5488 := W.toAuxStruct239.dist_le_of_nnreal_lem_84 hu (W.aux_lem_26940 hn hu (by rw [hd]; exact one_pos))
    (fun _ => trivial) (β, false) hV (aux_lem_17770 hA hV β) w
    (fun j => eq_of_nnreal_lem_442 hn _ _ β j) (le_of_eq (by rw [aux_sym_4595, dist_self]))
  simp at aux_sym_5488
  exact aux_sym_5488.symm

end aux_sym_4249.AuxNs4096
