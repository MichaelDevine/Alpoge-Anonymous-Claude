module

public import Proofs.Measure.MeasureSubmoduleLinIndepDefs3
public import Proofs.Matrix.MatrixLinearMapZmodNeZero
import Proofs.General.NnrealEq13
import Proofs.General.NnrealEq10
import Proofs.Measure.MeasureIntegrableIntegralEq60

@[expose] public section

open Filter Topology
open scoped NNReal
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs5458
open aux_sym_10020 AuxNs112
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M N : aux_sym_3844.{0} K}
variable {a : AuxStruct247 (AuxNs6406 p) M} {b : AuxStruct247 (AuxNs6406 p) N} {X Y : AuxNs112 a}

theorem eq_of_nnreal_lem_300 {G : Type} [Group G] (a : AuxStruct247 G M) (g : G) (t : ℝ≥0) (x : M.F) :
    a.aux_sym_4638 g (t • x) = t • a.aux_sym_4638 g x := aux_sym_10195 _ _ t x

theorem aux_eq_lem_15705 {G : Type} [Group G] (a : AuxStruct247 G M) (g : G) (x y : M.F) :
    a.aux_sym_4638 g (x ⊞₂ y) = a.aux_sym_4638 g x ⊞₂ a.aux_sym_4638 g y := aux_sym_1736 _ _ x y

theorem continuous_lem_127 {G : Type} [Group G] (a : AuxStruct247 G M) (g : G) : Continuous (a.aux_sym_4638 g) :=
  (aux_lem_22905 _ _).continuous

theorem aux_lem_17194 {v : auxDef_270 p} {φ : AuxNs781 p} (hφ : AuxNs5229 p φ) (h : φ v ≠ 0) :
    ∃ g : AuxNs6406 p, ∀ X : AuxNs112 a, X.F v = a.aux_sym_4638 g (X.f 0) ∧ X.H φ = a.aux_sym_4638 g (X.h 0) := by
  obtain ⟨g, aux_sym_6589, hg⟩ := aux_lem_25785 hφ h
  refine ⟨g, fun X => ⟨?_, ?_⟩⟩
  · rw [← aux_sym_6589]; exact (X.fld_196 g _ (aux_ne_zero_lem_5 0)).symm
  · rw [← X.aux_sym_6056 _ φ (inv_ne_zero h), ← hg]; exact (X.fld_2958 g _ (aux_lem_23404 0)).symm

theorem aux_ne_zero_lem_667 (i : ℕ) : finsuppDef_53 p i (e p i) ≠ 0 := by simp

theorem aux_lem_22008 (X : AuxNs112 a) (i : ℕ) : aux_sym_6440.aux_sym_9799 (X.f i) (X.h i) :=
  X.aux_sym_1109 (aux_lem_23404 i) (aux_ne_zero_lem_667 i)

theorem aux_lem_2321 (h : AuxNs415 X Y) (i j : ℕ) : Y.auxDef_9106 i (X.f j) :=
  h.of_zmod_lem_89 (aux_lem_23404 i) (aux_ne_zero_lem_667 i) (aux_ne_zero_lem_5 j) ((eq_or_ne i j).elim
    (fun e => .inr ⟨1, by rw [e, one_smul]⟩) fun hij => .inl (by simp [hij]))

theorem aux_lem_9977 (h : AuxNs415 X Y) (i j : ℕ) : Y.auxDef_9106 i (X.h j) :=
  h.of_zmod_lem_146 (aux_lem_23404 i) (aux_ne_zero_lem_667 i) (aux_lem_23404 j) ((eq_or_ne i j).elim
    (fun e => .inr ⟨1, by rw [e, one_smul]⟩) fun hij => .inl (by simp [hij.symm]))

theorem aux_eq_zero_lem_928 (h : AuxNs415 X Y) {i j : ℕ} (hij : i ≠ j) : aux_sym_6129 (X.f i) (Y.h j) = 0 := by
  rw [h.aux_lem_32212 (aux_lem_23404 j) (aux_ne_zero_lem_5 i)]; simp [hij.symm]

theorem aux_eq_zero_lem_1203 (h : AuxNs415 X Y) {i j : ℕ} (hij : i ≠ j) : aux_sym_6129 (X.h i) (Y.f j) = 0 := by
  rw [aux_sym_876, h.symm.aux_lem_32212 (aux_lem_23404 i) (aux_ne_zero_lem_5 j)]; simp [hij]

theorem aux_eq_zero_lem_397 (h : AuxNs415 X Y) {i j : ℕ} (hij : i ≠ j) : aux_sym_6129 (X.f i) (Y.f j) = 0 :=
  h.eq_zero_of_lin_indep_zmod_lem_3 <| LinearIndependent.pair_iff.2 fun s t hst =>
    ⟨by simpa [hij] using congrArg (finsuppDef_53 p i) hst,
      by simpa [hij.symm] using congrArg (finsuppDef_53 p j) hst⟩

theorem aux_eq_zero_lem_1583 (h : AuxNs415 X Y) {i j : ℕ} (hij : i ≠ j) : aux_sym_6129 (X.h i) (Y.h j) = 0 :=
  h.eq_zero_of_lin_indep_zmod_lem_2 (aux_lem_23404 i) (aux_lem_23404 j) <| LinearIndependent.pair_iff.2 fun s t hst =>
    ⟨by simpa [hij.symm] using LinearMap.congr_fun hst (e p i),
      by simpa [hij] using LinearMap.congr_fun hst (e p j)⟩

section Two
variable {L : Type*} [aux_sym_7861 L] {n n' m m' x y : aux_sym_6440 L} (hn : aux_sym_6440.aux_sym_9799 n n') (hm : aux_sym_6440.aux_sym_9799 m m')
  (aux_sym_6281 : aux_sym_6440.AuxNs5301 m m' n) (aux_sym_8270 : aux_sym_6440.AuxNs5301 n n' x) (ny : aux_sym_6440.AuxNs5301 n n' y) (aux_sym_4537 : aux_sym_6440.AuxNs5301 m m' x)
  (my : aux_sym_6440.AuxNs5301 m m' y)
include hn hm aux_sym_6281 aux_sym_8270 ny aux_sym_4537 my
theorem aux_eq_lem_12106 : (n ⊞₂ m) ⊞₂ (x ⊞₂ y) = (n ⊞₂ x) ⊞₂ (m ⊞₂ y) := by
  rw [aux_sym_7494 (n ⊞₂ m), aux_sym_7494 n x, aux_sym_7494 m y]
  exact (aux_sym_5591.aux_eq_lem_10110 hn hm (hn.aux_sym_187 aux_sym_8270) (hn.aux_sym_187 ny) (hm.aux_sym_187 aux_sym_4537) (hm.aux_sym_187 my) (hm.aux_sym_187 aux_sym_6281)).symm

theorem aux_eq_zero_lem_372 (h₁ : aux_sym_6129 n x = 0) (h₂ : aux_sym_6129 n y = 0) (h₃ : aux_sym_6129 m x = 0)
    (h₄ : aux_sym_6129 m y = 0) : aux_sym_6129 (n ⊞₂ m) (x ⊞₂ y) = 0 := by
  rw [aux_sym_876, hm.aux_lem_27896 aux_sym_6281 (hm.aux_lem_29127 aux_sym_4537 my), aux_sym_876 _ n, aux_sym_876 _ m,
    hn.aux_eq_lem_12972 aux_sym_8270 ny, hm.aux_eq_lem_12972 aux_sym_4537 my, h₁, h₂, h₃, h₄, add_zero, add_zero]
end Two

theorem aux_eq_lem_1817 (h : AuxNs415 X Y) {u v : auxDef_270 p} {φ : AuxNs781 p} (hφ : AuxNs5229 p φ)
    (hu : φ u ≠ 0) (aux_sym_6589 : v ≠ 0) (h₀ : φ v = 0) :
    (X.F u ⊞₂ Y.F u) ⊞₂ (X.F v ⊞₂ Y.F v) = (X.F u ⊞₂ X.F v) ⊞₂ (Y.F u ⊞₂ Y.F v) := by
  have k := fun {Z W : AuxNs112 a} (c : AuxNs415 Z W) => c.of_zmod_lem_89 hφ hu aux_sym_6589 (.inl h₀)
  exact aux_eq_lem_12106 (X.aux_sym_1109 hφ hu) (Y.aux_sym_1109 hφ hu) (h.of_zmod_lem_89 hφ hu (fun e => hu (by simp [e]))
    (.inr ⟨1, (one_smul _ _).symm⟩)) (k X.aux_sym_9629) (k h.symm) (k h) (k Y.aux_sym_9629)

theorem aux_eq_lem_5509 (h : AuxNs415 X Y) {u : auxDef_270 p} {φ ψ : AuxNs781 p} (hφ : AuxNs5229 p φ)
    (hu : φ u ≠ 0) (hψ : AuxNs5229 p ψ) (h₀ : ψ u = 0) :
    (X.H φ ⊞₂ Y.H φ) ⊞₂ (X.H ψ ⊞₂ Y.H ψ) = (X.H φ ⊞₂ X.H ψ) ⊞₂ (Y.H φ ⊞₂ Y.H ψ) := by
  have k := fun {Z W : AuxNs112 a} (c : AuxNs415 Z W) => (c.of_zmod_lem_146 hφ hu hψ (.inl h₀)).symm
  exact aux_eq_lem_12106 (X.aux_sym_1109 hφ hu).symm (Y.aux_sym_1109 hφ hu).symm (h.of_zmod_lem_146 hφ hu hφ
    (.inr ⟨1, (one_smul _ _).symm⟩)).symm (k X.aux_sym_9629) (k h.symm) (k h) (k Y.aux_sym_9629)

theorem aux_eq_lem_8957 (h : AuxNs415 X Y) {u : auxDef_270 p} {ψ : AuxNs781 p} (hu : u ≠ 0)
    (hψ : AuxNs5229 p ψ) (h₀ : ψ u = 0) :
    (X.F u ⊞₂ Y.F u) ⊞₂ (X.H ψ ⊞₂ Y.H ψ) = (X.F u ⊞₂ X.H ψ) ⊞₂ (Y.F u ⊞₂ Y.H ψ) := by
  obtain ⟨i, hi⟩ := aux_ne_zero_lem_246 hu
  have hφ := aux_lem_23404 (p := p) i
  have k := fun {Z W : AuxNs112 a} (c : AuxNs415 Z W) => c.of_zmod_lem_146 hφ hi hψ (.inl h₀)
  exact aux_eq_lem_12106 (X.aux_sym_1109 hφ hi) (Y.aux_sym_1109 hφ hi) (h.of_zmod_lem_89 hφ hi hu
    (.inr ⟨1, (one_smul _ _).symm⟩)) (k X.aux_sym_9629) (k h.symm) (k h) (k Y.aux_sym_9629)

theorem dist_eq_lem_158 (h : AuxNs415 X Y) : dist (X.h 0) (Y.h 0) = dist (X.f 0) (Y.f 0) :=
  X.aux_sym_2786.aux_lem_575 Y.aux_sym_2786 h.2.1 h.symm.1

section AuxStruct334
variable (d : AuxNs1852 a b) (hX : aux_sym_6440.aux_sym_9799 (d.aux_sym_4638 (X.f 0)) (d.aux_sym_4638 (X.h 0)))
include hX
theorem aux_lem_32168 {v : auxDef_270 p} {φ : AuxNs781 p} (hφ : AuxNs5229 p φ) (h : φ v ≠ 0) :
    aux_sym_6440.aux_sym_9799 (d.aux_sym_4638 (X.F v)) (d.aux_sym_4638 (X.H φ)) := by
  obtain ⟨g, hg⟩ := aux_lem_17194 (a := a) hφ h
  rw [(hg X).1, (hg X).2, d.aux_eq_lem_14431, d.aux_eq_lem_14431]
  exact (aux_lem_8935 _ _).2 hX

theorem aux_eq_lem_13672 {v : auxDef_270 p} {φ : AuxNs781 p} (hφ : AuxNs5229 p φ) (h : φ v ≠ 0) {z : M.F}
    (hz : aux_sym_6440.AuxNs5301 (X.F v) (X.H φ) z) : d.aux_sym_4638 (z ⊞₂ X.F v) = d.aux_sym_4638 z ⊞₂ d.aux_sym_4638 (X.F v) :=
  aux_eq_lem_12456 d.toAuxStruct334 (aux_eq_lem_854 d.toAuxStruct334 (aux_lem_32168 d hX hφ h) hz).2.1.le

theorem aux_eq_lem_15021 {v : auxDef_270 p} {φ : AuxNs781 p} (hφ : AuxNs5229 p φ) (h : φ v ≠ 0) {z : M.F}
    (hz : aux_sym_6440.AuxNs5301 (X.F v) (X.H φ) z) : d.aux_sym_4638 (z ⊞₂ X.H φ) = d.aux_sym_4638 z ⊞₂ d.aux_sym_4638 (X.H φ) :=
  aux_eq_lem_12456 d.toAuxStruct334 (aux_eq_lem_854 d.toAuxStruct334 (aux_lem_32168 d hX hφ h).symm hz.symm).2.1.le
end AuxStruct334

section AuxNs6770
variable {S : ℕ → AuxNs112 a}
theorem tendsto_nhds_eq_lem_4 {x : M.F} (h : Tendsto (fun n => (S n).f 0) atTop (𝓝 x)) {v : auxDef_270 p}
    (aux_sym_6589 : v ≠ 0) :
    ∃ y, Tendsto (fun n => (S n).F v) atTop (𝓝 y) ∧ ∀ X : AuxNs112 a, X.f 0 = x → X.F v = y := by
  obtain ⟨g, hg⟩ := aux_lem_17194 (a := a) (aux_lem_23404 _) (aux_ne_zero_lem_246 aux_sym_6589).choose_spec
  exact ⟨a.aux_sym_4638 g x, (((continuous_lem_127 a g).tendsto x).comp h).congr fun n => (hg (S n)).1.symm,
    fun X hX => by rw [(hg X).1, hX]⟩

theorem tendsto_nhds_eq_lem_5 {x : M.F} (h : Tendsto (fun n => (S n).h 0) atTop (𝓝 x)) {φ : AuxNs781 p}
    (hφ : AuxNs5229 p φ) :
    ∃ y, Tendsto (fun n => (S n).H φ) atTop (𝓝 y) ∧ ∀ X : AuxNs112 a, X.h 0 = x → X.H φ = y := by
  obtain ⟨g, hg⟩ := aux_lem_17194 (a := a) hφ (aux_ne_zero_lem_1120 hφ).choose_spec
  exact ⟨a.aux_sym_4638 g x, (((continuous_lem_127 a g).tendsto x).comp h).congr fun n => (hg (S n)).2.symm,
    fun X hX => by rw [(hg X).2, hX]⟩

theorem of_tendsto_nhds_lem_6 (hf : Tendsto (fun n => (S n).f 0) atTop (𝓝 (X.f 0)))
    (hh : Tendsto (fun n => (S n).h 0) atTop (𝓝 (X.h 0))) (h : ∀ n, AuxNs415 (S n) Y) :
    AuxNs415 X Y := by
  have closed : IsClosed {z | Y.auxDef_9106 0 z} := by
    simp only [auxDef_9106, Y.aux_sym_2786.aux_iff_lem_232]; exact aux_lem_2706 _ _
  obtain ⟨y, hy, hX⟩ := tendsto_nhds_eq_lem_4 hf (aux_ne_zero_lem_5 1)
  obtain ⟨y', hy', hX'⟩ := tendsto_nhds_eq_lem_5 hh (aux_lem_23404 1)
  have k₃ := closed.mem_of_tendsto hy (.of_forall fun n => (h n).2.2.1)
  have k₄ := closed.mem_of_tendsto hy' (.of_forall fun n => (h n).2.2.2)
  rw [← hX X rfl] at k₃; rw [← hX' X rfl] at k₄
  exact ⟨closed.mem_of_tendsto hf (.of_forall fun n => (h n).1),
    closed.mem_of_tendsto hh (.of_forall fun n => (h n).2.1), k₃, k₄⟩
end AuxNs6770
section Cont
variable {E : Type*} [MetricSpace E] [aux_sym_10020 E] {x y : ℕ → E} {x' y' : E}
theorem tendsto_nhds_lem_260 (hx : Tendsto x atTop (𝓝 x')) (hy : Tendsto y atTop (𝓝 y')) :
    Tendsto (fun n => aux_sym_6129 (x n) (y n)) atTop (𝓝 (aux_sym_6129 x' y')) := by
  have hc : Continuous fun q : E × E => aux_sym_6129 q.1 q.2 := by unfold aux_sym_6129 aux_sym_2804; fun_prop
  exact ((hc.tendsto (x', y')).comp (hx.prodMk_nhds hy) :)

theorem eq_zero_of_tendsto_nhds_lem_2 (hx : Tendsto x atTop (𝓝 x')) (hy : Tendsto y atTop (𝓝 y'))
    (h : ∀ n, aux_sym_6129 (x n) (y n) = 0) : aux_sym_6129 x' y' = 0 :=
  tendsto_nhds_unique (tendsto_nhds_lem_260 hx hy) (by simp only [h]; exact tendsto_const_nhds)

theorem tendsto_nhds_lem_123 [AuxNs355 E] (hx : Tendsto x atTop (𝓝 x')) (hy : Tendsto y atTop (𝓝 y')) :
    Tendsto (fun n => x n ⊞₂ y n) atTop (𝓝 (x' ⊞₂ y')) :=
  ((continuous_lem_69.tendsto (x', y')).comp (hx.prodMk_nhds hy) :)
end Cont

end aux_sym_4249.aux_sym_1256.AuxNs5458
