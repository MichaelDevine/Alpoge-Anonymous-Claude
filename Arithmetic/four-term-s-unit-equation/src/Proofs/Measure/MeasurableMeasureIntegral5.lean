module

public import Proofs.Measure.MeasureZmodPrimeNonempty3
public import Proofs.Measure.MeasureMatrixTendsto5
public import Proofs.Matrix.MatrixLinIndepLinearMap
import Proofs.Measure.MeasureSubmoduleLinIndepDefs2
import Proofs.Measure.MeasurableMeasureIntegrableLe15
import Proofs.General.NnrealMem

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
set_option linter.dupNamespace false
noncomputable section
namespace aux_sym_4249.aux_sym_1256
open aux_sym_10020 AuxNs355
variable (p : ℕ) [Fact p.Prime]

abbrev aux_sym_7932 : Type := AlgebraicClosure (ZMod p)
def aux_sym_5666 (γ : ℝ → ℝ≥0) : Prop := Measurable γ ∧ BddAbove (γ '' Set.Ico 1 p)
def measureEnnrealDef : Measure ℝ := (volume.restrict (Set.Ico (1 : ℝ) p)).withDensity fun μ => ENNReal.ofReal μ⁻¹
def aux_sym_312 {M : aux_sym_3844.{0} (aux_sym_7932 p)} (N : Finset (OnePoint (ZMod p))) (z : OnePoint (ZMod p) → M.F)
    (s : OnePoint (ZMod p)) : M.F :=
  aux_sym_10283 p (N.map (aux_sym_138 p)) (fun v => z (Function.invFun (aux_sym_138 p) v)) (aux_sym_138 p s)
def aux_sym_5910 (i : ℕ) (d : auxDef_270 p) : Prop := d.support ⊆ Finset.range i
def finsuppDef_57 (i : ℕ) (φ : AuxNs781 p) : Prop := ∀ l < i, φ (Finsupp.single l 1) = 0
def zmodDef_303 (d d' : auxDef_270 p) : OnePoint (ZMod p) → auxDef_270 p
  | OnePoint.infty => d'
  | (s : ZMod p) => d + s • d'

structure AuxNs857 (M : aux_sym_3844.{0} (aux_sym_7932 p)) where
  M₀ : aux_sym_3844.{0} (aux_sym_7932 p)
  mass : M₀.aux_sym_127 = 1
  a : AuxStruct247 (AuxNs6406 p) M₀
  X : AuxNs112 a
  B : AuxNs6157 X
  φ : M₀.toAuxStruct26.Hom M.toAuxStruct26
  aux_sym_6360 : ∀ (ι : Type) [Fintype ι] (S : M₀.Sub ι), aux_sym_3844.aux_sym_6360 (M := M) (φ.app ι S) = aux_sym_3844.aux_sym_6360 S

variable {p} {M M' : aux_sym_3844.{0} (aux_sym_7932 p)}
structure AuxNs1495 (𝒦 : Set M.F) : Prop where
  cone : AuxNs5943 𝒦
  closed : IsClosed 𝒦
  fib : ∀ N z s, (∀ v ∈ N, z v ∈ 𝒦) → aux_sym_312 p N z s ∈ 𝒦
structure AuxNs1320 (𝒦 : Set (M.F × M'.F)) : Prop where
  zero : (0, 0) ∈ 𝒦
  smul : ∀ (c : ℝ≥0) x x', (x, x') ∈ 𝒦 → (c • x, c • x') ∈ 𝒦
  box : ∀ x x' y y', (x, x') ∈ 𝒦 → (y, y') ∈ 𝒦 → (x ⊞₂ y, x' ⊞₂ y') ∈ 𝒦
  closed : IsClosed 𝒦
  fib : ∀ N z z' s, (∀ v ∈ N, (z v, z' v) ∈ 𝒦) → (aux_sym_312 p N z s, aux_sym_312 p N z' s) ∈ 𝒦
set_option linter.unusedVariables false in
theorem aux_le_lem_10028 (hM : M.aux_sym_127 = 1) (u : M.F) : AuxNs1495 {x | 0 ≤ aux_sym_6129 u x} where
  cone := (aux_le_lem_1637 u).1
  closed := (aux_le_lem_1637 u).2
  fib N z s hz := by
    refine le_trans ?_ ((sum_le_lem_121 p _ _ _ u).trans_eq (aux_sym_876 _ _))
    refine Finset.sum_nonneg fun v aux_sym_6589 => ?_
    obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 aux_sym_6589
    rw [Function.leftInverse_invFun (aux_sym_138 p).injective, aux_sym_876]
    exact hz w hw
set_option linter.unusedVariables false in
theorem aux_lem_1103 (hM : M.aux_sym_127 = 1) {n n' : M.F} (h : aux_sym_6440.aux_sym_9799 n n') : AuxNs1495 {x | aux_sym_6440.AuxNs5301 n n' x} where
  cone := ⟨(h.aux_sym_6701 _).2 (aux_lem_28813 n n'), fun c x hx => (h.aux_sym_6701 _).2 (aux_sym_5591.smul ((h.aux_sym_6701 x).1 hx) c),
    fun x hx y hy => (h.aux_sym_6701 _).2 (aux_sym_5591.box h ((h.aux_sym_6701 x).1 hx) ((h.aux_sym_6701 y).1 hy))⟩
  closed := (aux_lem_22179 h).closed
  fib N z s hz := aux_lem_9654 p _ _ _ h fun v aux_sym_6589 => by
    obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 aux_sym_6589
    rw [Function.leftInverse_invFun (aux_sym_138 p).injective]
    exact hz w hw
private theorem AuxNs1495.aux_decl_90 {𝒦 : Set M.F} (h : AuxNs1495 𝒦) : AuxNs1320 {x : M.F × M'.F | x.1 ∈ 𝒦} :=
  ⟨h.cone.zero, fun c x _ => h.cone.smul c x, fun _ _ _ _ hx hy => h.cone.box _ hx _ hy,
    h.closed.preimage continuous_fst, fun N z _ s => h.fib N z s⟩
private theorem AuxNs1320.aux_lem_25993 {𝒦 : Set (M.F × M'.F)} (h : AuxNs1320 𝒦) : AuxNs6819 p 𝒦 :=
  ⟨h.closed, fun c x => h.smul c x.1 x.2, fun _ hx _ hy => h.box _ _ _ _ hx hy,
    fun z z' s hz => h.fib Finset.univ z z' s fun v _ => hz v⟩

section h_step_22411
set_option linter.unusedSectionVars false
theorem aux_sym_5666.const (c : ℝ≥0) : aux_sym_5666 p fun _ => c := aux_sym_4209.measurable_of_nnreal_lem_2 c
theorem aux_sym_5666.add {γ γ' : ℝ → ℝ≥0} (h : aux_sym_5666 p γ) (h' : aux_sym_5666 p γ') : aux_sym_5666 p (γ + γ') :=
  aux_sym_4209.measurable_lem_149 ⟨γ, h⟩ ⟨γ', h'⟩
theorem aux_sym_5666.mul {γ γ' : ℝ → ℝ≥0} (h : aux_sym_5666 p γ) (h' : aux_sym_5666 p γ') : aux_sym_5666 p (γ * γ') := by
  obtain ⟨C, hC⟩ := h.2
  obtain ⟨C', hC'⟩ := h'.2
  refine ⟨h.1.mul h'.1, C * C', ?_⟩
  rintro _ ⟨μ, hμ, rfl⟩
  exact mul_le_mul' (hC ⟨μ, hμ, rfl⟩) (hC' ⟨μ, hμ, rfl⟩)
theorem aux_sym_5666.smul {γ : ℝ → ℝ≥0} (h : aux_sym_5666 p γ) (c : ℝ≥0) : aux_sym_5666 p (c • γ) := aux_sym_4209.of_nnreal_lem_173 c ⟨γ, h⟩
omit [Fact p.Prime] in
private theorem aux_sym_5666.aux_sym_224 {γ γ' : ℝ → ℝ≥0} (h : aux_sym_5666 p γ) (h' : Measurable γ') (le : ∀ μ, γ' μ ≤ γ μ) :
    aux_sym_5666 p γ' := by
  obtain ⟨C, hC⟩ := h.2
  refine ⟨h', C, ?_⟩
  rintro _ ⟨μ, hμ, rfl⟩
  exact (le μ).trans (hC ⟨μ, hμ, rfl⟩)
theorem aux_sym_5666.aux_sym_60 {γ γ' : ℝ → ℝ≥0} (h : aux_sym_5666 p γ) (h' : Measurable γ') : aux_sym_5666 p (γ - γ') :=
  h.aux_sym_224 (h.1.sub h') fun _ => tsub_le_self
theorem aux_sym_5666.min {γ γ' : ℝ → ℝ≥0} (h : aux_sym_5666 p γ) (h' : Measurable γ') : aux_sym_5666 p (γ ⊓ γ') :=
  h.aux_sym_224 (h.1.inf h') fun _ => inf_le_left
theorem aux_sym_5666.aux_decl_155 {γ : ℝ → ℝ≥0} (h : aux_sym_5666 p γ) {I : Set ℝ} (hI : MeasurableSet I) :
    aux_sym_5666 p (I.indicator γ) := h.aux_sym_224 (h.1.indicator hI) (Set.indicator_le_self I γ)
theorem aux_sym_5666.aux_decl_6 : aux_sym_5666 p Real.toNNReal := by
  refine ⟨measurable_real_toNNReal, Real.toNNReal p, ?_⟩
  rintro _ ⟨μ, hμ, rfl⟩
  exact Real.toNNReal_le_toNNReal hμ.2.le
private def aux_sym_5666.nnrealDef_32 {γ : ℝ → ℝ≥0} (h : aux_sym_5666 p γ) : aux_sym_4209 (p := p) := ⟨γ, h⟩
end h_step_22411

namespace AuxNs857
variable (B : AuxNs857 p M)
open Classical in
def F (γ : ℝ → ℝ≥0) (d : auxDef_270 p) : M.F :=
  if h : aux_sym_5666 p γ then aux_sym_3844.aux_decl_926 B.φ (B.aux_sym_6360 Unit) ((B.B.aux_sym_8338 ⟨γ, h⟩).F d) else 0
open Classical in
def H (γ : ℝ → ℝ≥0) (φ : AuxNs781 p) : M.F :=
  if h : aux_sym_5666 p γ then aux_sym_3844.aux_decl_926 B.φ (B.aux_sym_6360 Unit) ((B.B.aux_sym_8338 ⟨γ, h⟩).H φ) else 0
def m : Measure ℝ := B.B.m
instance : IsFiniteMeasure B.m := B.B.fin
theorem aux_eq_zero_lem_292 : B.m (Set.Ico 1 (p : ℝ))ᶜ = 0 := B.B.supp
include B in
theorem aux_sym_10508 : M.aux_sym_127 = 1 := by
  rw [← B.mass, aux_sym_3844.aux_sym_127, aux_sym_3844.aux_sym_127, ← B.aux_sym_6360 Unit ⊤]
  exact congrArg aux_sym_3844.aux_sym_6360 (B.φ.app Unit).map_top'.symm
private theorem aux_lem_25490 {γ} (hγ : aux_sym_5666 p γ) (d) :
    B.F γ d = aux_sym_3844.aux_decl_926 B.φ (B.aux_sym_6360 Unit) ((B.B.aux_sym_8338 hγ.nnrealDef_32).F d) := dite_eq_left hγ
private theorem aux_sym_7207 {γ} (hγ : aux_sym_5666 p γ) (φ) :
    B.H γ φ = aux_sym_3844.aux_decl_926 B.φ (B.aux_sym_6360 Unit) ((B.B.aux_sym_8338 hγ.nnrealDef_32).H φ) := dite_eq_left hγ
theorem aux_eq_lem_782 {d} (hd : d ≠ 0) : B.F 1 d = aux_sym_3844.aux_decl_926 B.φ (B.aux_sym_6360 Unit) (B.X.F d) :=
  (B.aux_lem_25490 (aux_sym_5666.const 1) d).trans (congrArg _ (B.B.one.F hd))
theorem aux_lem_632 {φ} (hφ : AuxNs5229 p φ) : B.H 1 φ = aux_sym_3844.aux_decl_926 B.φ (B.aux_sym_6360 Unit) (B.X.H φ) :=
  (B.aux_sym_7207 (aux_sym_5666.const 1) φ).trans (congrArg _ (B.B.one.H hφ))
variable {γ γ' : ℝ → ℝ≥0} (hγ : aux_sym_5666 p γ) (hγ' : aux_sym_5666 p γ')
include hγ
theorem eq_of_zmod_lem_299 {c : ZMod p} (hc : c ≠ 0) (d) : B.F γ (c • d) = B.F γ d := by
  rw [B.aux_lem_25490 hγ, B.aux_lem_25490 hγ, AuxNs112.aux_sym_3689 _ c d hc]
theorem aux_sym_3689 (c : ℝ≥0) {d} (hd : d ≠ 0) : B.F (c • γ) d = c • B.F γ d := by
  rw [B.aux_lem_25490 (hγ.smul c), B.aux_lem_25490 hγ, (B.B.smul c hγ.nnrealDef_32 (hγ.smul c).nnrealDef_32 fun _ => rfl).F hd,
    AuxNs112.eq_of_nnreal_lem_293, aux_sym_10195]
theorem aux_sym_6056 (c : ℝ≥0) {φ} (hφ : AuxNs5229 p φ) : B.H (c • γ) φ = c • B.H γ φ := by
  rw [B.aux_sym_7207 (hγ.smul c), B.aux_sym_7207 hγ, (B.B.smul c hγ.nnrealDef_32 (hγ.smul c).nnrealDef_32 fun _ => rfl).H hφ,
    AuxNs112.eq_of_nnreal_lem_58, aux_sym_10195]
theorem aux_sym_2786 {d φ} (hφ : AuxNs5229 p φ) (h : φ d ≠ 0) : aux_sym_6440.aux_sym_9799 (B.F γ d) (B.H γ φ) := by
  rw [B.aux_lem_25490 hγ, B.aux_sym_7207 hγ, aux_lem_8935]
  exact AuxNs112.aux_sym_1109 _ hφ h
theorem aux_sym_4246 {d d'} (h : LinearIndependent (ZMod p) ![d, d']) :
    B.F γ (d + d') ⊞₂ B.F γ d' = B.F γ d ⊞₂ B.F γ d' := by
  simp only [B.aux_lem_25490 hγ, ← aux_sym_1736, AuxNs112.eq_of_lin_indep_zmod_lem_4 _ h]
include hγ'
theorem aux_sym_8892 {d} (hd : d ≠ 0) : B.F (γ + γ') d = B.F γ d ⊞₂ B.F γ' d := by
  rw [B.aux_lem_25490 (hγ.add hγ'), B.aux_lem_25490 hγ, B.aux_lem_25490 hγ', ← aux_sym_1736,
    (B.B.add hγ.nnrealDef_32 hγ'.nnrealDef_32 (hγ.add hγ').nnrealDef_32 fun _ => rfl).F hd]
theorem aux_lem_2651 {φ} (hφ : AuxNs5229 p φ) : B.H (γ + γ') φ = B.H γ φ ⊞₂ B.H γ' φ := by
  rw [B.aux_sym_7207 (hγ.add hγ'), B.aux_sym_7207 hγ, B.aux_sym_7207 hγ', ← aux_sym_1736,
    (B.B.add hγ.nnrealDef_32 hγ'.nnrealDef_32 (hγ.add hγ').nnrealDef_32 fun _ => rfl).H hφ]
theorem aux_eq_lem_7142 {d} (hd : d ≠ 0) : aux_sym_6129 (B.F γ d) (B.F γ' d) = ∫ μ, (γ μ * γ' μ : ℝ) ∂B.m := by
  rw [B.aux_lem_25490 hγ, B.aux_lem_25490 hγ', aux_eq_lem_5471, (B.B.aux_sym_258 _ _).aux_eq_lem_7142 hd, B.B.aux_sym_4277]
  rfl
theorem aux_sym_2729 {d d'} (h : LinearIndependent (ZMod p) ![d, d']) : aux_sym_6129 (B.F γ d) (B.F γ' d') = 0 := by
  rw [B.aux_lem_25490 hγ, B.aux_lem_25490 hγ', aux_eq_lem_5471, (B.B.aux_sym_258 _ _).eq_zero_of_lin_indep_zmod_lem_3 h]
theorem aux_lem_32212 {d φ} (hφ : AuxNs5229 p φ) (h : φ d ≠ 0) :
    aux_sym_6129 (B.F γ d) (B.H γ' φ) = -∫ μ, (γ μ * γ' μ : ℝ) ∂B.m := by
  have hd : d ≠ 0 := fun h0 => h (by rw [h0, map_zero])
  rw [B.aux_lem_25490 hγ, B.aux_sym_7207 hγ', aux_eq_lem_5471, (B.B.aux_sym_258 _ _).aux_lem_32212 hφ hd, ite_eq_right h, B.B.aux_sym_4277]
  rfl
theorem aux_eq_zero_lem_1381 {d φ} (hφ : AuxNs5229 p φ) (hd : d ≠ 0) (h : φ d = 0) : aux_sym_6129 (B.F γ d) (B.H γ' φ) = 0 := by
  rw [B.aux_lem_25490 hγ, B.aux_sym_7207 hγ', aux_eq_lem_5471, (B.B.aux_sym_258 _ _).aux_lem_32212 hφ hd, ite_eq_left h]
theorem aux_eq_lem_5502 {φ} (hφ : AuxNs5229 p φ) : aux_sym_6129 (B.H γ φ) (B.H γ' φ) = ∫ μ, (γ μ * γ' μ : ℝ) ∂B.m := by
  rw [B.aux_sym_7207 hγ, B.aux_sym_7207 hγ', aux_eq_lem_5471, (B.B.aux_sym_258 _ _).aux_eq_lem_5502 hφ, B.B.aux_sym_4277]
  rfl
theorem eq_zero_of_lin_indep_zmod_lem {φ φ'} (hφ : AuxNs5229 p φ) (hφ' : AuxNs5229 p φ') (h : LinearIndependent (ZMod p) ![φ, φ']) :
    aux_sym_6129 (B.H γ φ) (B.H γ' φ') = 0 := by
  rw [B.aux_sym_7207 hγ, B.aux_sym_7207 hγ', aux_eq_lem_5471, (B.B.aux_sym_258 _ _).eq_zero_of_lin_indep_zmod_lem_2 hφ hφ' h]
theorem aux_eq_lem_8159 (h : γ =ᵐ[B.m] γ') {d} (hd : d ≠ 0) : B.F γ d = B.F γ' d := by
  rw [B.aux_lem_25490 hγ, B.aux_lem_25490 hγ', (B.B.aux_lem_1367 (γ := hγ.nnrealDef_32) (γ' := hγ'.nnrealDef_32) h).F hd]
omit hγ hγ'
theorem aux_lem_3432 {σ : Type} [Fintype σ] [DecidableEq σ] (d : σ → auxDef_270 p) (φ : σ → AuxNs781 p)
    (hφ : ∀ α, AuxNs5229 p (φ α)) (h : ∀ α β, φ α (d β) = if α = β then 1 else 0) : ∃ 𝒦 : Set M.F, AuxNs938 𝒦 ∧
      (∀ γ α, aux_sym_5666 p γ → B.F γ (d α) ∈ 𝒦 ∧ B.H γ (φ α) ∈ 𝒦) ∧
      ∀ γ α, aux_sym_5666 p γ → ∀ x ∈ 𝒦, aux_sym_6440.AuxNs5301 (B.F γ (d α)) (B.H γ (φ α)) x := by
  have hd : ∀ α, φ α (d α) ≠ 0 := fun α => by simp [h]
  have comm : aux_sym_6440.AuxNs3561 (fun q : aux_sym_4209 (p := p) × σ => B.F q.1.1 (d q.2)) fun q => B.H q.1.1 (φ q.2) := by
    refine ⟨fun q => B.aux_sym_2786 q.1.2 (hφ _) (hd _), fun ⟨γ, α⟩ ⟨γ', β⟩ => ?_⟩
    simp only [B.aux_lem_25490 γ.2, B.aux_lem_25490 γ'.2, B.aux_sym_7207 γ.2, B.aux_sym_7207 γ'.2, aux_lem_13510]
    refine ⟨(B.B.aux_sym_258 _ _).of_zmod_lem_89 (hφ α) (hd α) (fun h0 => hd β (by rw [h0, map_zero])) ?_,
      (B.B.aux_sym_258 _ _).of_zmod_lem_146 (hφ α) (hd α) (hφ β) ?_⟩
    all_goals obtain rfl | aux_sym_8036 := eq_or_ne α β
    · exact .inr ⟨1, (one_smul _ _).symm⟩
    · exact .inl (by simp [h, aux_sym_8036])
    · exact .inr ⟨1, (one_smul _ _).symm⟩
    · exact .inl (by simp [h, aux_sym_8036.symm])
  obtain ⟨𝒦, h₁, h₂, h₃⟩ := comm.aux_mem_lem_1496
  exact ⟨𝒦, h₁, fun γ α hγ => h₂ (⟨γ, hγ⟩, α), fun γ α hγ => h₃ (⟨γ, hγ⟩, α)⟩
private def pull (B' : AuxNs857 p M') (𝒦 : Set (M.F × M'.F)) (g : AuxNs6406 p) : Set (B.M₀.F × B'.M₀.F) :=
  {x | (aux_sym_3844.aux_decl_926 B.φ (B.aux_sym_6360 Unit) (B.a.aux_sym_4638 1 x.1), aux_sym_3844.aux_decl_926 B'.φ (B'.aux_sym_6360 Unit) (B'.a.aux_sym_4638 g x.2)) ∈ 𝒦}
private theorem aux_lem_30957 (B' : AuxNs857 p M') {𝒦 : Set (M.F × M'.F)} (h_step_11735 : AuxNs1320 𝒦) (g : AuxNs6406 p) :
    AuxNs6819 p (B.pull B' 𝒦 g) := (h_step_11735.aux_lem_25993.aux_sym_254 B.φ (B.aux_sym_6360 Unit) B'.φ (B'.aux_sym_6360 Unit)).aux_sym_47 1 g
private theorem aux_iff_lem_1615 (B' : AuxNs857 p M') {𝒦 : Set (M.F × M'.F)} (g : AuxNs6406 p) {γ} (hγ : aux_sym_5666 p γ) {d}
    (hd : d ≠ 0) : ((B.B.aux_sym_8338 hγ.nnrealDef_32).F d, (B'.B.aux_sym_8338 hγ.nnrealDef_32).F d) ∈ B.pull B' 𝒦 g ↔
      (B.F γ d, B'.F γ (g.1 d)) ∈ 𝒦 := by
  simp only [pull, Set.mem_ofPred_eq, AuxStruct247.aux_eq_lem_5438, AuxNs112.fld_196 _ g d hd, aux_lem_25490 _ hγ]
private theorem aux_iff_lem_950 (B' : AuxNs857 p M') {𝒦 : Set (M.F × M'.F)} (g : AuxNs6406 p) {γ} (hγ : aux_sym_5666 p γ) {φ}
    (hφ : AuxNs5229 p φ) : ((B.B.aux_sym_8338 hγ.nnrealDef_32).H φ, (B'.B.aux_sym_8338 hγ.nnrealDef_32).H φ) ∈ B.pull B' 𝒦 g ↔
      (B.H γ φ, B'.H γ (aux_decl_593 g φ)) ∈ 𝒦 := by
  simp only [pull, Set.mem_ofPred_eq, AuxStruct247.aux_eq_lem_5438, AuxNs112.fld_2958 _ g φ hφ, aux_sym_7207 _ hγ]
private theorem aux_mem_lem_341 (B' : AuxNs857 p M') {𝒦 : Set (M.F × M'.F)} (g : AuxNs6406 p) {d} (hd : d ≠ 0)
    (h : (B.F 1 d, B'.F 1 (g.1 d)) ∈ 𝒦) : (B.X.F d, B'.X.F d) ∈ B.pull B' 𝒦 g := by
  rw [← B.B.one.F hd, ← B'.B.one.F hd]
  exact (B.aux_iff_lem_1615 B' g (aux_sym_5666.const 1) hd).2 h
private theorem aux_mem_lem_1449 (B' : AuxNs857 p M') {𝒦 : Set (M.F × M'.F)} (g : AuxNs6406 p) {φ} (hφ : AuxNs5229 p φ)
    (h : (B.H 1 φ, B'.H 1 (aux_decl_593 g φ)) ∈ 𝒦) : (B.X.H φ, B'.X.H φ) ∈ B.pull B' 𝒦 g := by
  rw [← B.B.one.H hφ, ← B'.B.one.H hφ]
  exact (B.aux_iff_lem_950 B' g (aux_sym_5666.const 1) hφ).2 h
private theorem aux_lem_31419 (B' : AuxNs857 p M') {𝒦 : Set (M.F × M'.F)} (h_step_11735 : AuxNs1320 𝒦) (g : AuxNs6406 p) (i : ℕ)
    (hF : ∀ d, ¬ aux_sym_5910 p i d → (B.F 1 d, B'.F 1 (g.1 d)) ∈ 𝒦)
    (hH : ∀ φ, AuxNs5229 p φ → finsuppDef_57 p i φ → (B.H 1 φ, B'.H 1 (aux_decl_593 g φ)) ∈ 𝒦) {γ} (hγ : aux_sym_5666 p γ) :
    (∀ d, d ≠ 0 → (B.F γ d, B'.F γ (g.1 d)) ∈ 𝒦) ∧
      ∀ φ, AuxNs5229 p φ → finsuppDef_57 p i φ → (B.H γ φ, B'.H γ (aux_decl_593 g φ)) ∈ 𝒦 := by
  obtain ⟨h₁, h₂⟩ := (B.aux_lem_30957 B' h_step_11735 g).all B.mass B'.mass B.B B'.B (i := i)
    (fun φ hφ hi => B.aux_mem_lem_1449 B' g hφ (hH φ hφ hi))
    (fun d hd => B.aux_mem_lem_341 B' g (fun h0 => hd (by simp [h0])) (hF d hd)) hγ.nnrealDef_32
  exact ⟨fun d hd => (B.aux_iff_lem_1615 B' g hγ hd).1 (h₁ d hd), fun φ hφ hi => (B.aux_iff_lem_950 B' g hγ hφ).1 (h₂ φ hφ hi)⟩
theorem aux_decl_194 {𝒦 : Set M.F} (h_step_11735 : AuxNs1495 𝒦) (i : ℕ) (hF : ∀ d, ¬ aux_sym_5910 p i d → B.F 1 d ∈ 𝒦)
    (hH : ∀ φ, AuxNs5229 p φ → finsuppDef_57 p i φ → B.H 1 φ ∈ 𝒦) {γ} (hγ : aux_sym_5666 p γ) :
    (∀ d, d ≠ 0 → B.F γ d ∈ 𝒦) ∧ ∀ φ, AuxNs5229 p φ → finsuppDef_57 p i φ → B.H γ φ ∈ 𝒦 :=
  B.aux_lem_31419 B h_step_11735.aux_decl_90 1 i hF hH hγ
theorem mem_of_zmod_lem_4 {𝒦 : Set M.F} (h_step_11735 : AuxNs1495 𝒦) (i : ℕ) (d₀ : auxDef_270 p) (h₀ : d₀ ≠ 0) (hi : aux_sym_5910 p i d₀)
    (hF : ∀ (c : ZMod p) (d : auxDef_270 p), d ≠ 0 → (∀ l ∈ d.support, i ≤ l) → B.F 1 (c • d₀ + d) ∈ 𝒦)
    (hH : ∀ φ, AuxNs5229 p φ → finsuppDef_57 p i φ → B.H 1 φ ∈ 𝒦) {γ} (hγ : aux_sym_5666 p γ) : B.F γ d₀ ∈ 𝒦 := by
  refine (B.aux_iff_lem_1615 B (𝒦 := {x | x.1 ∈ 𝒦}) 1 hγ h₀).1 ?_
  refine (B.aux_lem_30957 B h_step_11735.aux_decl_90 1).aux_sym_215 B.mass B.mass B.B B.B (i := i)
    (fun φ hφ hi => B.aux_mem_lem_1449 B 1 hφ (hH φ hφ hi)) h₀ hi
    (fun c d hd hd' => B.aux_mem_lem_341 B 1 (fun h0 => ?_) (hF c d hd hd')) hγ.nnrealDef_32
  obtain ⟨l, hl⟩ := Finsupp.support_nonempty_iff.2 hd
  have hl₀ : d₀ l = 0 := by
    by_contra h
    exact (Finset.mem_range.1 (hi (Finsupp.mem_support_iff.2 h))).not_ge (hd' l hl)
  exact Finsupp.mem_support_iff.1 hl (by simpa [hl₀] using DFunLike.congr_fun h0 l)
theorem aux_lem_5763 (B' : AuxNs857 p M') {𝒦 : Set (M.F × M'.F)} (h_step_11735 : AuxNs1320 𝒦) (g : AuxNs6406 p) (i : ℕ)
    (hF : ∀ d, ¬ aux_sym_5910 p i d → (B.F 1 d, B'.F 1 (g.1 d)) ∈ 𝒦)
    (hH : ∀ φ, AuxNs5229 p φ → finsuppDef_57 p i φ → (B.H 1 φ, B'.H 1 (φ ∘ₗ g.1.symm.toLinearMap)) ∈ 𝒦) {γ} (hγ : aux_sym_5666 p γ) :
    (∀ d, d ≠ 0 → (B.F γ d, B'.F γ (g.1 d)) ∈ 𝒦) ∧
      ∀ φ, AuxNs5229 p φ → finsuppDef_57 p i φ → (B.H γ φ, B'.H γ (φ ∘ₗ g.1.symm.toLinearMap)) ∈ 𝒦 :=
  B.aux_lem_31419 B' h_step_11735 g i hF hH hγ
def AuxNs3975 (y : M.F) : Prop := ∀ d φ, AuxNs5229 p φ → φ d ≠ 0 → aux_sym_6440.AuxNs5301 (B.F 1 d) (B.H 1 φ) y
private theorem aux_eq_lem_12912 (x : ℕ → B.M₀.F) (n : ℕ) :
    auxDef_2712 (fun i => aux_sym_3844.aux_decl_926 B.φ (B.aux_sym_6360 Unit) (x i)) n = aux_sym_3844.aux_decl_926 B.φ (B.aux_sym_6360 Unit) (auxDef_2712 x n) := by
  induction n with
  | zero => exact (aux_eq_zero_lem_1355 _ _).symm
  | succ n ih => rw [auxDef_2712, auxDef_2712, ih, aux_sym_1736]
private theorem AuxNs3975.aux_sym_62 {B : AuxNs857 p M} {y : M.F} (h : B.AuxNs3975 y) :
    (∀ d, d ≠ 0 → aux_sym_6129 y (B.F 1 d) = 0) ∧ ∀ φ, AuxNs5229 p φ → aux_sym_6129 y (B.H 1 φ) = 0 := by
  have sum : ∀ d φ, AuxNs5229 p φ → φ d ≠ 0 → aux_sym_6129 y (B.F 1 d) + aux_sym_6129 y (B.H 1 φ) = 0 := fun d φ hφ hd =>
    ((B.aux_sym_2786 (aux_sym_5666.const 1) hφ hd).aux_sym_6701 y).1 (h d φ hφ hd)
  have diag : ∀ n, aux_sym_6129 y (B.F 1 (e p n)) + aux_sym_6129 y (B.H 1 (finsuppDef_53 p n)) = 0 := fun n =>
    sum _ _ (aux_lem_23404 n) (by simp)
  have aux_sym_1626 : ∀ n, aux_sym_6129 y (B.F 1 (e p n)) = aux_sym_6129 y (B.F 1 (e p 0)) := fun n => by
    rcases eq_or_ne n 0 with rfl | hn
    · rfl
    have h₀ : (finsuppDef_53 p 0 + finsuppDef_53 p n) (e p 0) ≠ 0 := by simp [hn]
    have hφ : AuxNs5229 p (finsuppDef_53 p 0 + finsuppDef_53 p n) := ⟨fun h0 => h₀ (by simp [h0]), by
      filter_upwards [eventually_gt_atTop n] with m hm
      simp [hm.ne, (Nat.zero_lt_of_lt hm).ne]⟩
    linarith [sum _ _ hφ h₀, sum (e p n) _ hφ (by simp [hn.symm])]
  have aux_sym_2023 := B.X.aux_eq_lem_14674 (Function.Embedding.refl ℕ)
  have le : aux_sym_6129 y (B.F 1 (e p 0)) ≤ 0 := by
    refine aux_le_lem_6727 (x := fun i => B.F 1 (e p i)) (ξ := y) (C := aux_sym_2804 (B.X.f 0) ^ 2) (fun n => ?_)
      fun i => by rw [aux_sym_876 _ y, aux_sym_1626 i]
    simp only [B.aux_eq_lem_782 (aux_ne_zero_lem_5 _), B.aux_eq_lem_12912, aux_eq_lem_7493]
    exact (aux_sym_2023 n).1.le
  have ge : -aux_sym_6129 y (B.F 1 (e p 0)) ≤ 0 := by
    refine aux_le_lem_6727 (x := fun i => B.H 1 (finsuppDef_53 p i)) (ξ := y) (C := aux_sym_2804 (B.X.f 0) ^ 2) (fun n => ?_)
      fun i => by rw [aux_sym_876 _ y]; linarith [aux_sym_1626 i, diag i]
    simp only [B.aux_lem_632 (aux_lem_23404 _), B.aux_eq_lem_12912, aux_eq_lem_7493]
    exact (aux_sym_2023 n).2.le
  refine ⟨fun d hd => ?_, fun φ hφ => ?_⟩
  · obtain ⟨l, hl⟩ := Finsupp.support_nonempty_iff.2 hd
    linarith [sum d _ (aux_lem_23404 l) (Finsupp.mem_support_iff.1 hl), diag l, aux_sym_1626 l]
  · obtain ⟨l, hl⟩ := hφ.aux_sym_7249
    linarith [sum _ φ hφ hl, aux_sym_1626 l]
theorem AuxNs3975.aux_sym_8338 {B : AuxNs857 p M} {y : M.F} (h : B.AuxNs3975 y) {γ} (hγ : aux_sym_5666 p γ) :
    (∀ d, d ≠ 0 → aux_sym_6129 y (B.F γ d) = 0) ∧ (∀ φ, AuxNs5229 p φ → aux_sym_6129 y (B.H γ φ) = 0) ∧
      ∀ d φ, AuxNs5229 p φ → φ d ≠ 0 → aux_sym_6440.AuxNs5301 (B.F γ d) (B.H γ φ) y := by
  obtain ⟨h₁, h₂⟩ := B.aux_decl_194 (aux_le_lem_10028 B.aux_sym_10508 y) 0 (fun d hd => (h.aux_sym_62.1 d fun h0 => hd (by simp [aux_sym_5910, h0])).ge)
    (fun φ hφ _ => (h.aux_sym_62.2 φ hφ).ge) hγ
  have zero : ∀ d φ, AuxNs5229 p φ → φ d ≠ 0 → aux_sym_6129 y (B.F γ d) = 0 ∧ aux_sym_6129 y (B.H γ φ) = 0 := fun d φ hφ hd => by
    have hF : 0 ≤ aux_sym_6129 y (B.F γ d) := h₁ d fun h0 => hd (by rw [h0, map_zero])
    have hH : 0 ≤ aux_sym_6129 y (B.H γ φ) := h₂ φ hφ fun l hl => absurd hl l.not_lt_zero
    constructor <;> linarith [(B.aux_sym_2786 hγ hφ hd).aux_le_lem_6218 y]
  refine ⟨fun d hd => ?_, fun φ hφ => ?_, fun d φ hφ hd => ((B.aux_sym_2786 hγ hφ hd).aux_sym_6701 y).2 ?_⟩
  · obtain ⟨l, hl⟩ := Finsupp.support_nonempty_iff.2 hd
    exact (zero d _ (aux_lem_23404 l) (Finsupp.mem_support_iff.1 hl)).1
  · obtain ⟨l, hl⟩ := hφ.aux_sym_7249
    exact (zero _ φ hφ hl).2
  · rw [(zero d φ hφ hd).1, (zero d φ hφ hd).2, add_zero]
theorem aux_lem_3759 {y : M.F} (hF : ∀ d, d ≠ 0 → 0 ≤ aux_sym_6129 y (B.F 1 d)) (hH : ∀ φ, AuxNs5229 p φ → 0 ≤ aux_sym_6129 y (B.H 1 φ)) :
    B.AuxNs3975 y := fun d φ hφ hd => by
  have aux_sym_2786 := B.aux_sym_2786 (aux_sym_5666.const 1) hφ hd
  exact (aux_sym_2786.aux_sym_6701 y).2 (le_antisymm (aux_sym_2786.aux_le_lem_6218 y)
    (add_nonneg (hF d fun h0 => hd (by rw [h0, map_zero])) (hH φ hφ)))
theorem aux_lem_11811 : AuxNs1495 {y | B.AuxNs3975 y} := by
  have h : ∀ d φ, AuxNs5229 p φ → φ d ≠ 0 → AuxNs1495 {y | aux_sym_6440.AuxNs5301 (B.F 1 d) (B.H 1 φ) y} := fun d φ hφ hd =>
    aux_lem_1103 B.aux_sym_10508 (B.aux_sym_2786 (aux_sym_5666.const 1) hφ hd)
  refine ⟨⟨fun d φ hφ hd => (h d φ hφ hd).cone.zero,
    fun c x hx d φ hφ hd => (h d φ hφ hd).cone.smul c x (hx d φ hφ hd),
    fun x hx y hy d φ hφ hd => (h d φ hφ hd).cone.box x (hx d φ hφ hd) y (hy d φ hφ hd)⟩, ?_,
    fun N z s hz d φ hφ hd => (h d φ hφ hd).fib N z s fun v aux_sym_6589 => hz v aux_sym_6589 d φ hφ hd⟩
  simp only [AuxNs3975, Set.ofPred_forall]
  exact isClosed_iInter fun d => isClosed_iInter fun φ => isClosed_iInter fun hφ => isClosed_iInter fun hd =>
    (h d φ hφ hd).closed
def nnrealFinsetFinsuppDef (l : ℝ≥0) : ℝ :=
  aux_sym_2804 (aux_sym_312 p Finset.univ (fun v => l • B.F 1 (zmodDef_303 p (Finsupp.single 0 1) (Finsupp.single 1 1) v)) OnePoint.infty) ^ 2
private theorem eq_of_nnreal_lem_396 (l : ℝ≥0) : B.nnrealFinsetFinsuppDef l = (l • B.X).aux_sym_153 := by
  have line : ∀ v, zmodDef_303 p (Finsupp.single 0 1) (Finsupp.single 1 1) v = zmodDef_275 v := fun v => by
    induction v using OnePoint.rec <;> rfl
  rw [AuxNs112.aux_sym_153, AuxNs112.auxDef_10489, ← aux_eq_lem_7493 B.φ (B.aux_sym_6360 Unit), ← eq_of_zmod_lem_320]
  simp only [nnrealFinsetFinsuppDef, line, B.aux_eq_lem_782 (ne_zero_of_zmod_lem_21 _), AuxNs112.eq_of_nnreal_lem_293, aux_sym_10195]
  rfl
theorem integral_of_nnreal_lem_4 {l : ℝ≥0} (hl : 0 < l) : B.nnrealFinsetFinsuppDef l = (p + 1) ^ 2 * l ^ 2 / 2 * B.m.real Set.univ +
    ∫ μ, 2 * ((p + 1) * l / 2 - μ * (p : ℝ) ^ ⌈Real.logb p (l / μ)⌉) ^ 2 ∂B.m := by
  have mass : aux_sym_2804 (B.X.f 0) ^ 2 = B.m.real Set.univ := by
    rw [← B.B.one.1, ← aux_sym_2604]
    simpa [aux_sym_4209.const, m] using B.B.aux_sym_4277 (.const 1) (.const 1)
  rw [eq_of_nnreal_lem_396, AuxNs112.aux_lem_28527 B.mass, ← AuxNs112.eq_of_nnreal_lem_110 B.mass B.X l OnePoint.infty,
    B.B.integral_of_nnreal_lem_2 B.mass l hl, AuxNs112.f, AuxNs112.eq_of_nnreal_lem_293, aux_eq_lem_14871, mul_pow, mass, m]
  ring
theorem aux_eq_lem_11068 (B' : AuxNs857 p M') (hm : B.m Set.univ = B'.m Set.univ) (h : ∀ l, B.nnrealFinsetFinsuppDef l ≤ B'.nnrealFinsetFinsuppDef l) :
    B.m = B'.m := by
  refine eq_of_measure_integral_lem_3 B.aux_eq_zero_lem_292 B'.aux_eq_zero_lem_292 hm fun l hl => ?_
  have le := h l
  rwa [B.integral_of_nnreal_lem_4 hl, B'.integral_of_nnreal_lem_4 hl, Measure.real, Measure.real, hm, add_le_add_iff_left] at le
end AuxNs857

end aux_sym_4249.aux_sym_1256
