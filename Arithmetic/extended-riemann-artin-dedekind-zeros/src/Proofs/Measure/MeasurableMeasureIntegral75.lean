module

public import Proofs.Measure.MeasureZmodPrimeNonempty9
public import Proofs.Measure.MeasureMatrixTendsto13
public import Proofs.Matrix.MatrixLinIndepLinearMap4
import Proofs.Measure.MeasureLinIndepLinearMapDefs
import Proofs.Measure.MeasureIntegrableIntegral100
import Proofs.General.Nnreal37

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

def measureEnnrealDef : Measure ℝ := (volume.restrict (Set.Ico (1 : ℝ) p)).withDensity fun μ =>
    ENNReal.ofReal μ⁻¹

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
theorem aux_le_lem_10028 (hM : M.aux_sym_127 = 1) (u : M.F) : AuxNs1495 {x | 0 ≤ aux_sym_6129 u x} := by
  refine ⟨(aux_le_lem_1637 u).1, (aux_le_lem_1637 u).2, fun N z s hz => ?_⟩
  show 0 ≤ aux_sym_6129 u (aux_sym_10283 p _ _ _)
  rw [aux_sym_876]
  refine le_trans (Finset.sum_nonneg fun v aux_sym_6589 => ?_) (sum_le_lem_121 p _ _ _ u)
  obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 aux_sym_6589
  rw [Function.leftInverse_invFun (aux_sym_138 p).injective w, aux_sym_876]
  exact hz w hw

set_option linter.unusedVariables false in
theorem aux_lem_1103 (hM : M.aux_sym_127 = 1) {n n' : M.F} (h : aux_sym_6440.aux_sym_9799 n n') :
    AuxNs1495 {x | aux_sym_6440.AuxNs5301 n n' x} := by
  refine ⟨⟨h.aux_iff_lem_232.2 (aux_lem_28813 n n'),
    fun c _ hx => h.aux_iff_lem_232.2 ((h.aux_iff_lem_232.1 hx).smul c),
    fun _ hx _ hy => h.aux_iff_lem_232.2 (aux_sym_5591.box h (h.aux_iff_lem_232.1 hx) (h.aux_iff_lem_232.1 hy))⟩,
    h.aux_lem_22179.closed, fun N z s hz => aux_lem_9654 p _ _ _ h fun v aux_sym_6589 => ?_⟩
  obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 aux_sym_6589
  simpa only [Function.leftInverse_invFun (aux_sym_138 p).injective w, Set.mem_setOf_eq] using hz w hw

private theorem of_measurable_nnreal_lem_29 {γ δ : ℝ → ℝ≥0} (hγ : aux_sym_5666 p γ) (hδ : Measurable δ)
    (hle : ∀ x, δ x ≤ γ x) :
    aux_sym_5666 p δ := by
  obtain ⟨b, hb⟩ := hγ.2
  exact ⟨hδ, b, by rintro _ ⟨x, hx, rfl⟩; exact (hle x).trans (hb ⟨x, hx, rfl⟩)⟩

private theorem aux_sym_385 {γ : ℝ → ℝ≥0} (hγ : aux_sym_5666 p γ) :
    ∃ b, ∀ x ∈ Set.Ico (1 : ℝ) p, γ x ≤ b :=
  hγ.2.imp fun _ hb x hx => hb ⟨x, hx, rfl⟩

section h_step_22411

set_option linter.unusedSectionVars false

theorem aux_sym_5666.const (c : ℝ≥0) : aux_sym_5666 p fun _ => c :=
  ⟨measurable_const, c, by rintro _ ⟨x, -, rfl⟩; exact le_rfl⟩

theorem aux_sym_5666.add {γ γ' : ℝ → ℝ≥0} (h : aux_sym_5666 p γ) (h' : aux_sym_5666 p γ') : aux_sym_5666 p (γ + γ') := by
  obtain ⟨⟨b, hb⟩, ⟨b', hb'⟩⟩ := And.intro (aux_sym_385 h) (aux_sym_385 h')
  exact ⟨h.1.add h'.1, b + b', by rintro _ ⟨x, hx, rfl⟩; exact add_le_add (hb x hx) (hb' x hx)⟩

theorem aux_sym_5666.mul {γ γ' : ℝ → ℝ≥0} (h : aux_sym_5666 p γ) (h' : aux_sym_5666 p γ') : aux_sym_5666 p (γ * γ') := by
  obtain ⟨⟨b, hb⟩, ⟨b', hb'⟩⟩ := And.intro (aux_sym_385 h) (aux_sym_385 h')
  exact ⟨h.1.mul h'.1, b * b', by rintro _ ⟨x, hx, rfl⟩; exact mul_le_mul' (hb x hx) (hb' x hx)⟩

theorem aux_sym_5666.smul {γ : ℝ → ℝ≥0} (h : aux_sym_5666 p γ) (c : ℝ≥0) : aux_sym_5666 p (c • γ) := by
  obtain ⟨b, hb⟩ := aux_sym_385 h
  exact ⟨h.1.const_smul c, c * b, by
    rintro _ ⟨x, hx, rfl⟩; simpa using mul_le_mul_of_nonneg_left (hb x hx) (zero_le (a := c))⟩

theorem aux_sym_5666.aux_sym_60 {γ γ' : ℝ → ℝ≥0} (h : aux_sym_5666 p γ) (h' : Measurable γ') : aux_sym_5666 p (γ - γ') :=
  of_measurable_nnreal_lem_29 h (h.1.sub h') fun _ => tsub_le_self

theorem aux_sym_5666.min {γ γ' : ℝ → ℝ≥0} (h : aux_sym_5666 p γ) (h' : Measurable γ') : aux_sym_5666 p (γ ⊓ γ') :=
  of_measurable_nnreal_lem_29 h (h.1.inf h') fun _ => inf_le_left

theorem aux_sym_5666.aux_decl_155 {γ : ℝ → ℝ≥0} (h : aux_sym_5666 p γ) {I : Set ℝ} (hI : MeasurableSet I) :
    aux_sym_5666 p (I.indicator γ) :=
  of_measurable_nnreal_lem_29 h (h.1.indicator hI) fun x => Set.indicator_le_self _ _ x

theorem aux_sym_5666.aux_decl_6 : aux_sym_5666 p Real.toNNReal := by
  refine ⟨measurable_real_toNNReal, Real.toNNReal p, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  exact Real.toNNReal_le_toNNReal hx.2.le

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

private theorem aux_sym_9298 (B : AuxNs857 p M) {γ : ℝ → ℝ≥0} (hγ : aux_sym_5666 p γ) (d : auxDef_270 p) :
    B.F γ d = aux_sym_3844.aux_decl_926 B.φ (B.aux_sym_6360 Unit) ((B.B.aux_sym_8338 hγ.nnrealDef_32).F d) :=
  dif_pos hγ

private theorem aux_sym_3182 (B : AuxNs857 p M) {γ : ℝ → ℝ≥0} (hγ : aux_sym_5666 p γ) (φ : AuxNs781 p) :
    B.H γ φ = aux_sym_3844.aux_decl_926 B.φ (B.aux_sym_6360 Unit) ((B.B.aux_sym_8338 hγ.nnrealDef_32).H φ) :=
  dif_pos hγ

private theorem aux_lem_24873 : aux_sym_5666 p (1 : ℝ → ℝ≥0) := (aux_sym_4209.const (p := p) 1).2

private theorem of_nnreal_lem_423 (B : AuxNs857 p M) {γ γ' : ℝ → ℝ≥0} (hγ : aux_sym_5666 p γ) (hγ' : aux_sym_5666 p γ') :
    AuxNs112.AuxNs3724 (B.B.aux_sym_8338 hγ.nnrealDef_32) (B.B.aux_sym_8338 hγ'.nnrealDef_32) (B.B.aux_sym_8338 (hγ.add hγ').nnrealDef_32) :=
  B.B.add _ _ _ fun _ => rfl

private theorem of_nnreal_lem_157 (B : AuxNs857 p M) {γ : ℝ → ℝ≥0} (hγ : aux_sym_5666 p γ) (c : ℝ≥0) :
    AuxNs112.Eqv (B.B.aux_sym_8338 (hγ.smul c).nnrealDef_32) (c • B.B.aux_sym_8338 ⟨γ, hγ⟩) :=
  B.B.smul c _ _ fun _ => rfl

private theorem submodule_zmod_eq_lem_4 (d d' : auxDef_270 p) :
    Submodule.span (ZMod p) {d + d', d'} = Submodule.span (ZMod p) {d, d'} := by
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_) <;>
    rintro x (rfl | rfl | _)
  · exact add_mem (Submodule.subset_span (by simp)) (Submodule.subset_span (by simp))
  · exact Submodule.subset_span (by simp)
  · simpa using sub_mem (Submodule.subset_span (by simp) : x + d' ∈ Submodule.span
      (ZMod p) {x + d', d'})
      (Submodule.subset_span (by simp) : d' ∈ Submodule.span (ZMod p) {x + d', d'})
  · exact Submodule.subset_span (by simp)

private theorem lin_indep_zmod_lem_6 {d d' : auxDef_270 p}
    (h : LinearIndependent (ZMod p) ![d, d']) : LinearIndependent (ZMod p) ![d + d', d'] :=
  LinearIndependent.pair_iff.2 fun s t hst => by
    have := LinearIndependent.pair_iff.1 h s (s + t) (by rw [← hst]; module)
    exact ⟨this.1, by simpa [this.1] using this.2⟩

private theorem aux_lem_15329 {M M' : aux_sym_3844.{0} (aux_sym_7932 p)} {𝒦 : Set (M.F × M'.F)}
    (h : AuxNs1320 𝒦) : AuxNs6819 p 𝒦 where
  closed := h.closed
  smul c x hx := h.smul c x.1 x.2 hx
  box x hx y hy := h.box x.1 x.2 y.1 y.2 hx hy
  fib z z' s hz := h.fib Finset.univ z z' s fun v _ => hz v

private theorem aux_mem_lem_905 {M : aux_sym_3844.{0} (aux_sym_7932 p)} {𝒦 : Set M.F} (h : AuxNs1495 𝒦) :
    AuxNs6819 p {x : M.F × M.F | x.1 ∈ 𝒦} where
  closed := h.closed.preimage continuous_fst
  smul c x hx := h.cone.smul c x.1 hx
  box x hx y hy := h.cone.box x.1 hx y.1 hy
  fib z _ s hz := h.fib Finset.univ z s fun v _ => hz v

private abbrev auxDef_8516 {M : aux_sym_3844.{0} (aux_sym_7932 p)} {a : AuxStruct247 (AuxNs6406 p) M} {X : AuxNs112 a}
    (B : AuxNs6157 X) : AuxNs6157 (B.aux_sym_8338 (aux_sym_4209.const 1)) :=
  { B with one := ⟨rfl, rfl⟩ }

private theorem of_zmod_nnreal_lem_63 (B : AuxNs857 p M) {γ γ' : ℝ → ℝ≥0} (hγ : aux_sym_5666 p γ) (hγ' : aux_sym_5666 p γ')
    {d v : auxDef_270 p} {φ : AuxNs781 p} (hφ : AuxNs5229 p φ) (hd : φ d ≠ 0) (aux_sym_6589 : v ≠ 0)
    (hf : φ v = 0 ∨ ∃ c : ZMod p, v = c • d) :
    aux_sym_6440.AuxNs5301 (B.F γ d) (B.H γ φ) (B.F γ' v) := by
  simp only [AuxNs857.F, AuxNs857.H, hγ, hγ', dite_true]
  exact (aux_lem_13510 B.φ (B.aux_sym_6360 Unit)).2 ((B.B.aux_sym_258 hγ'.nnrealDef_32 hγ.nnrealDef_32).of_zmod_lem_89 hφ hd aux_sym_6589 hf)

private theorem of_zmod_nnreal_lem_52 (B : AuxNs857 p M) {γ γ' : ℝ → ℝ≥0} (hγ : aux_sym_5666 p γ) (hγ' : aux_sym_5666 p γ')
    {d : auxDef_270 p} {φ ψ : AuxNs781 p} (hφ : AuxNs5229 p φ) (hd : φ d ≠ 0) (hψ : AuxNs5229 p ψ)
    (hf : ψ d = 0 ∨ ∃ c : ZMod p, ψ = c • φ) :
    aux_sym_6440.AuxNs5301 (B.F γ d) (B.H γ φ) (B.H γ' ψ) := by
  simp only [AuxNs857.F, AuxNs857.H, hγ, hγ', dite_true]
  exact (aux_lem_13510 B.φ (B.aux_sym_6360 Unit)).2 ((B.B.aux_sym_258 hγ'.nnrealDef_32 hγ.nnrealDef_32).of_zmod_lem_146 hφ hd hψ hf)

theorem aux_eq_zero_lem_292 : B.m (Set.Ico 1 (p : ℝ))ᶜ = 0 := B.B.supp

include B in
theorem aux_sym_10508 : M.aux_sym_127 = 1 := by
  have h := B.aux_sym_6360 Unit ⊤
  rw [AuxStruct26.Hom.aux_eq_lem_15408] at h
  exact h.trans B.mass

theorem aux_eq_lem_782 {d} (hd : d ≠ 0) : B.F 1 d = aux_sym_3844.aux_decl_926 B.φ (B.aux_sym_6360 Unit) (B.X.F d) := by
  rw [AuxNs857.F, dite_eq_left_of_eq_true (eq_true aux_lem_24873)]
  exact congrArg _ (B.B.one.F hd)

theorem aux_lem_632 {φ} (hφ : AuxNs5229 p φ) : B.H 1 φ = aux_sym_3844.aux_decl_926 B.φ (B.aux_sym_6360 Unit) (B.X.H φ) := by
  rw [AuxNs857.H, dite_eq_left_of_eq_true (eq_true aux_lem_24873)]
  exact congrArg _ (B.B.one.H hφ)

variable {γ γ' : ℝ → ℝ≥0} (hγ : aux_sym_5666 p γ) (hγ' : aux_sym_5666 p γ')

include hγ

theorem eq_of_zmod_lem_299 {c : ZMod p} (hc : c ≠ 0) (d) : B.F γ (c • d) = B.F γ d := by
  rw [aux_sym_9298 B hγ, aux_sym_9298 B hγ, (B.B.aux_sym_8338 _).aux_sym_3689 c d hc]

theorem aux_sym_3689 (c : ℝ≥0) {d} (hd : d ≠ 0) : B.F (c • γ) d = c • B.F γ d := by
  rw [aux_sym_9298 B (hγ.smul c), aux_sym_9298 B hγ, (of_nnreal_lem_157 B hγ c).F hd, ← aux_sym_10195]
  rfl

theorem aux_sym_6056 (c : ℝ≥0) {φ} (hφ : AuxNs5229 p φ) : B.H (c • γ) φ = c • B.H γ φ := by
  rw [aux_sym_3182 B (hγ.smul c), aux_sym_3182 B hγ, (of_nnreal_lem_157 B hγ c).H hφ, ← aux_sym_10195]
  rfl

theorem aux_sym_2786 {d φ} (hφ : AuxNs5229 p φ) (h : φ d ≠ 0) : aux_sym_6440.aux_sym_9799 (B.F γ d) (B.H γ φ) := by
  rw [aux_sym_9298 B hγ, aux_sym_3182 B hγ, aux_lem_8935]
  exact (B.B.aux_sym_8338 _).aux_sym_1109 hφ h

theorem aux_sym_4246 {d d'} (h : LinearIndependent (ZMod p) ![d, d']) :
    B.F γ (d + d') ⊞₂ B.F γ d' = B.F γ d ⊞₂ B.F γ d' := by
  rw [aux_sym_9298 B hγ, aux_sym_9298 B hγ, aux_sym_9298 B hγ, ← aux_sym_1736, ← aux_sym_1736,
    (B.B.aux_sym_8338 _).eq_of_submodule_lin_indep_lem_7 (lin_indep_zmod_lem_6 h) (submodule_zmod_eq_lem_4 d d')]

include hγ'

theorem aux_sym_8892 {d} (hd : d ≠ 0) : B.F (γ + γ') d = B.F γ d ⊞₂ B.F γ' d := by
  rw [aux_sym_9298 B (hγ.add hγ'), aux_sym_9298 B hγ, aux_sym_9298 B hγ', (of_nnreal_lem_423 B hγ hγ').F hd, aux_sym_1736]

theorem aux_lem_2651 {φ} (hφ : AuxNs5229 p φ) : B.H (γ + γ') φ = B.H γ φ ⊞₂ B.H γ' φ := by
  rw [aux_sym_3182 B (hγ.add hγ'), aux_sym_3182 B hγ, aux_sym_3182 B hγ', (of_nnreal_lem_423 B hγ hγ').H hφ, aux_sym_1736]

theorem aux_eq_lem_7142 {d} (hd : d ≠ 0) : aux_sym_6129 (B.F γ d) (B.F γ' d) = ∫ μ, (γ μ * γ' μ : ℝ) ∂B.m := by
  rw [aux_sym_9298 B hγ, aux_sym_9298 B hγ', aux_eq_lem_5471, (B.B.aux_sym_258 _ _).aux_eq_lem_7142 hd, B.B.aux_sym_4277]; rfl

theorem aux_sym_2729 {d d'} (h : LinearIndependent (ZMod p) ![d, d']) : aux_sym_6129 (B.F γ d) (B.F γ' d') = 0 := by
  rw [aux_sym_9298 B hγ, aux_sym_9298 B hγ', aux_eq_lem_5471, (B.B.aux_sym_258 _ _).eq_zero_of_lin_indep_zmod_lem_3 h]

theorem aux_lem_32212 {d φ} (hφ : AuxNs5229 p φ) (h : φ d ≠ 0) :
    aux_sym_6129 (B.F γ d) (B.H γ' φ) = -∫ μ, (γ μ * γ' μ : ℝ) ∂B.m := by
  have hd : d ≠ 0 := by rintro rfl; exact h (map_zero φ)
  rw [aux_sym_9298 B hγ, aux_sym_3182 B hγ', aux_eq_lem_5471, (B.B.aux_sym_258 _ _).aux_lem_32212 hφ hd, ite_eq_right h, B.B.aux_sym_4277]; rfl

theorem aux_eq_zero_lem_1381 {d φ} (hφ : AuxNs5229 p φ) (hd : d ≠ 0) (h : φ d = 0) :
    aux_sym_6129 (B.F γ d) (B.H γ' φ) = 0 := by
  rw [aux_sym_9298 B hγ, aux_sym_3182 B hγ', aux_eq_lem_5471, (B.B.aux_sym_258 _ _).aux_lem_32212 hφ hd, ite_eq_left h]

theorem aux_eq_lem_5502 {φ} (hφ : AuxNs5229 p φ) : aux_sym_6129 (B.H γ φ) (B.H γ' φ) = ∫ μ, (γ μ * γ' μ : ℝ) ∂B.m := by
  rw [aux_sym_3182 B hγ, aux_sym_3182 B hγ', aux_eq_lem_5471, (B.B.aux_sym_258 _ _).aux_eq_lem_5502 hφ, B.B.aux_sym_4277]; rfl

theorem eq_zero_of_lin_indep_zmod_lem {φ φ'} (hφ : AuxNs5229 p φ) (hφ' : AuxNs5229 p φ')
    (h : LinearIndependent (ZMod p) ![φ, φ']) :
    aux_sym_6129 (B.H γ φ) (B.H γ' φ') = 0 := by
  rw [aux_sym_3182 B hγ, aux_sym_3182 B hγ', aux_eq_lem_5471, (B.B.aux_sym_258 _ _).eq_zero_of_lin_indep_zmod_lem_2 hφ hφ' h]

theorem aux_eq_lem_8159 (h : γ =ᵐ[B.m] γ') {d} (hd : d ≠ 0) : B.F γ d = B.F γ' d := by
  rw [aux_sym_9298 B hγ, aux_sym_9298 B hγ', (B.B.aux_lem_1367 (γ := aux_sym_5666.nnrealDef_32 hγ)
      (γ' := aux_sym_5666.nnrealDef_32 hγ') h).F hd]

omit hγ hγ'

theorem aux_lem_3432 {σ : Type} [Fintype σ] [DecidableEq σ] (d : σ → auxDef_270 p) (φ : σ → AuxNs781 p)
    (hφ : ∀ α, AuxNs5229 p (φ α)) (h : ∀ α β, φ α (d β) = if α = β then 1 else 0) :
    ∃ 𝒦 : Set M.F, AuxNs938 𝒦 ∧
      (∀ γ α, aux_sym_5666 p γ → B.F γ (d α) ∈ 𝒦 ∧ B.H γ (φ α) ∈ 𝒦) ∧
      ∀ γ α, aux_sym_5666 p γ → ∀ x ∈ 𝒦, aux_sym_6440.AuxNs5301 (B.F γ (d α)) (B.H γ (φ α)) x := by
  have one : ∀ α, φ α (d α) ≠ 0 := fun α => by simp [h]
  have comm : aux_sym_6440.AuxNs3561 (J := {γ : ℝ → ℝ≥0 // aux_sym_5666 p γ} × σ) (fun j => B.F j.1.1 (d j.2))
      (fun j => B.H j.1.1 (φ j.2)) := by
    refine ⟨fun j => B.aux_sym_2786 j.1.2 (hφ j.2) (one j.2), fun i j => ?_⟩
    have aux_sym_6589 : d j.2 ≠ 0 := fun h0 => one j.2 (by simp [h0])
    rcases eq_or_ne i.2 j.2 with hij | hij
    · rw [hij]
      exact ⟨of_zmod_nnreal_lem_63 B i.1.2 j.1.2 (hφ _) (one _) aux_sym_6589 (.inr ⟨1, (one_smul _ _).symm⟩),
        of_zmod_nnreal_lem_52 B i.1.2 j.1.2 (hφ _) (one _) (hφ _) (.inr ⟨1, (one_smul _ _).symm⟩)⟩
    exact ⟨of_zmod_nnreal_lem_63 B i.1.2 j.1.2 (hφ i.2) (one i.2) aux_sym_6589 (.inl (by simp [h, hij])),
      of_zmod_nnreal_lem_52 B i.1.2 j.1.2 (hφ i.2) (one i.2) (hφ j.2) (.inl (by simp [h, Ne.symm hij]))⟩
  obtain ⟨𝒦, h₁, h₂, h₃⟩ := comm.aux_mem_lem_1496
  exact ⟨𝒦, h₁, fun γ α hγ => h₂ (⟨γ, hγ⟩, α), fun γ α hγ => h₃ (⟨γ, hγ⟩, α)⟩

theorem aux_decl_194 {𝒦 : Set M.F} (h_step_11735 : AuxNs1495 𝒦) (i : ℕ) (hF : ∀ d, ¬ aux_sym_5910 p i d → B.F 1 d ∈ 𝒦)
    (hH : ∀ φ, AuxNs5229 p φ → finsuppDef_57 p i φ → B.H 1 φ ∈ 𝒦) {γ} (hγ : aux_sym_5666 p γ) :
    (∀ d, d ≠ 0 → B.F γ d ∈ 𝒦) ∧ ∀ φ, AuxNs5229 p φ → finsuppDef_57 p i φ → B.H γ φ ∈ 𝒦 := by
  have hS := AuxNs6819.aux_sym_254 (aux_mem_lem_905 h_step_11735) B.φ (B.aux_sym_6360 Unit) B.φ
    (B.aux_sym_6360 Unit)
  have key := AuxNs6819.all hS B.mass B.mass (auxDef_8516 B.B) (auxDef_8516 B.B) (i := i)
    (fun φ hφ h_step_5317 => by have := hH φ hφ h_step_5317; rwa [aux_sym_3182 B aux_lem_24873] at this)
    (fun d hd => by have := hF d hd; rwa [aux_sym_9298 B aux_lem_24873] at this) hγ.nnrealDef_32
  exact ⟨fun d hd => aux_sym_9298 B hγ d ▸ key.1 d hd, fun φ hφ h_step_5317 => aux_sym_3182 B hγ φ ▸ key.2 φ hφ h_step_5317⟩

theorem mem_of_zmod_lem_4 {𝒦 : Set M.F} (h_step_11735 : AuxNs1495 𝒦) (i : ℕ) (d₀ : auxDef_270 p) (h₀ : d₀ ≠ 0)
    (hi : aux_sym_5910 p i d₀)
    (hF : ∀ (c : ZMod p) (d : auxDef_270 p), d ≠ 0 → (∀ l ∈ d.support, i ≤ l) → B.F 1 (c • d₀ + d) ∈ 𝒦)
    (hH : ∀ φ, AuxNs5229 p φ → finsuppDef_57 p i φ → B.H 1 φ ∈ 𝒦) {γ} (hγ : aux_sym_5666 p γ) : B.F γ d₀ ∈ 𝒦 := by
  have hS := AuxNs6819.aux_sym_254 (aux_mem_lem_905 h_step_11735) B.φ (B.aux_sym_6360 Unit) B.φ
    (B.aux_sym_6360 Unit)
  rw [aux_sym_9298 B hγ]
  exact AuxNs6819.aux_sym_215 hS B.mass B.mass (auxDef_8516 B.B) (auxDef_8516 B.B) (i := i)
    (fun φ hφ h_step_5317 => by have := hH φ hφ h_step_5317; rwa [aux_sym_3182 B aux_lem_24873] at this) h₀ hi
    (fun c d hd hdi => by have := hF c d hd hdi; rwa [aux_sym_9298 B aux_lem_24873] at this) hγ.nnrealDef_32

theorem aux_lem_5763 (B' : AuxNs857 p M') {𝒦 : Set (M.F × M'.F)} (h_step_11735 : AuxNs1320 𝒦) (g : AuxNs6406 p) (i : ℕ)
    (hF : ∀ d, ¬ aux_sym_5910 p i d → (B.F 1 d, B'.F 1 (g.1 d)) ∈ 𝒦)
    (hH : ∀ φ, AuxNs5229 p φ → finsuppDef_57 p i φ → (B.H 1 φ, B'.H 1 (φ ∘ₗ g.1.symm.toLinearMap)) ∈ 𝒦) {γ}
        (hγ : aux_sym_5666 p γ) :
    (∀ d, d ≠ 0 → (B.F γ d, B'.F γ (g.1 d)) ∈ 𝒦) ∧
      ∀ φ, AuxNs5229 p φ → finsuppDef_57 p i φ → (B.H γ φ, B'.H γ (φ ∘ₗ g.1.symm.toLinearMap)) ∈ 𝒦 := by
  have hS := AuxNs6819.aux_sym_47 (a := B.a) (b := B'.a)
    (AuxNs6819.aux_sym_254 (aux_lem_15329 h_step_11735) B.φ (B.aux_sym_6360 Unit) B'.φ
      (B'.aux_sym_6360 Unit)) 1 g
  have key := AuxNs6819.all hS B.mass B'.mass (auxDef_8516 B.B) (auxDef_8516 B'.B)
    (i := i) (fun φ hφ h_step_5317 => by
      have := hH φ hφ h_step_5317
      rw [aux_sym_3182 B aux_lem_24873, aux_sym_3182 B' aux_lem_24873] at this
      show (_, _) ∈ 𝒦
      rwa [AuxStruct247.aux_eq_lem_5438, AuxNs112.fld_2958 _ g φ hφ])
    (fun d hd => by
      have aux_sym_6653 : d ≠ 0 := by rintro rfl; exact hd (by simp)
      have := hF d hd
      rw [aux_sym_9298 B aux_lem_24873, aux_sym_9298 B' aux_lem_24873] at this
      show (_, _) ∈ 𝒦
      rwa [AuxStruct247.aux_eq_lem_5438, AuxNs112.fld_196 _ g d aux_sym_6653]) hγ.nnrealDef_32
  exact ⟨fun d hd => by
      rw [aux_sym_9298 B hγ, aux_sym_9298 B' hγ]; simpa only [Set.mem_setOf_eq, AuxStruct247.aux_eq_lem_5438, AuxNs112.fld_196 _ g d hd] using key.1 d hd,
    fun φ hφ h_step_5317 => by
      rw [aux_sym_3182 B hγ, aux_sym_3182 B' hγ]; simpa only [Set.mem_setOf_eq, AuxStruct247.aux_eq_lem_5438, AuxNs112.fld_2958 _ g φ hφ] using key.2 φ hφ h_step_5317⟩

def AuxNs3975 (y : M.F) : Prop := ∀ d φ, AuxNs5229 p φ → φ d ≠ 0 → aux_sym_6440.AuxNs5301 (B.F 1 d) (B.H 1 φ) y

private theorem aux_lem_29369 {n : ℕ} (hn : n ≠ 0) : AuxNs5229 p (finsuppDef_53 p 0 + finsuppDef_53 p n) := by
  refine ⟨fun h => ?_, Filter.eventually_atTop.2 ⟨n + 1, fun m hm => ?_⟩⟩
  · have := LinearMap.congr_fun h (e p 0)
    simp [aux_sym_928, hn] at this
  · simp [aux_sym_928, show (0 : ℕ) ≠ m by omega, show n ≠ m by omega]

private theorem aux_le_lem_664 {X : Type} [MetricSpace X] [aux_sym_10020 X] [AuxNs355 X] {x z : ℕ → X}
    {y : X} {t c : ℝ} (ht : ∀ i, aux_sym_6129 y (x i) = t) (hc : ∀ k, aux_sym_2804 (x k) ^ 2 ≤ c)
    (aux_sym_9255 : ∀ k w, aux_sym_6129 w (x k) + aux_sym_6129 w (z k) ≤ 0) (ho : ∀ i k, i < k → aux_sym_6129 (x i) (z k) = 0) :
    t ≤ 0 := by
  have hx : ∀ k, aux_sym_6129 (aux_sym_10020.aux_sym_5842 x k) (x k) ≤ 0 := fun k => by
    have := aux_sym_10020.finset_sum_le_lem_19 (z k) x k
    rw [Finset.sum_eq_zero fun i hi => by rw [aux_sym_876, ho i k (Finset.mem_range.1 hi)], aux_sym_876] at this
    linarith [aux_sym_9255 k (aux_sym_10020.aux_sym_5842 x k)]
  replace hc : ∀ n : ℕ, aux_sym_2804 (aux_sym_10020.aux_sym_5842 x n) ^ 2 ≤ n * c := fun n => by
    induction n with
    | zero => simp [aux_sym_10020.aux_sym_5842]
    | succ n ih => rw [aux_sym_10020.aux_sym_5842, aux_eq_lem_15214]; push_cast; linarith [hc n, hx n]
  exact aux_le_lem_6727 (C := c) (ξ := y) (fun n => by rw [aux_eq_lem_14868, mul_comm]; exact hc n)
    fun i => (ht i).ge.trans_eq (aux_sym_876 _ _)

private theorem aux_ne_zero_lem_802 (B : AuxNs857 p M) {y : M.F} (hy : B.AuxNs3975 y) :
    (∀ d : auxDef_270 p, d ≠ 0 → aux_sym_6129 y (B.F 1 d) = 0) ∧
      (∀ φ : AuxNs781 p, AuxNs5229 p φ → aux_sym_6129 y (B.H 1 φ) = 0) := by
  have hsum : ∀ (d : auxDef_270 p) (φ : AuxNs781 p), AuxNs5229 p φ → φ d ≠ 0 →
      aux_sym_6129 y (B.F 1 d) + aux_sym_6129 y (B.H 1 φ) = 0 := fun d φ hφ hd =>
    ((AuxNs857.aux_sym_2786 B aux_lem_24873 hφ hd).aux_sym_6701 y).1 (hy d φ hφ hd)
  set t := aux_sym_6129 y (B.F 1 (e p 0))
  have hF : ∀ n, aux_sym_6129 y (B.F 1 (e p n)) = t := fun n => by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rfl
    linarith [hsum (e p 0) _ (aux_lem_29369 hn.ne') (by simp [aux_sym_928, hn.ne']),
      hsum (e p n) _ (aux_lem_29369 hn.ne') (by simp [aux_sym_928, hn.ne])]
  have hH : ∀ n, aux_sym_6129 y (B.H 1 (finsuppDef_53 p n)) = -t := fun n => by
    linarith [hsum (e p n) _ (aux_lem_23404 n) (by simp [aux_sym_928]), hF n]
  have hFH : ∀ i k, i ≠ k → aux_sym_6129 (B.F 1 (e p i)) (B.H 1 (finsuppDef_53 p k)) = 0 := fun i k hik =>
    AuxNs857.aux_eq_zero_lem_1381 B aux_lem_24873 aux_lem_24873 (aux_lem_23404 k) (aux_ne_zero_lem_5 i)
      (by simp [aux_sym_928, hik.symm])
  have h_step_27243 : ∀ k, aux_sym_2804 (B.F 1 (e p k)) ^ 2 = aux_sym_2804 (B.F 1 (e p 0)) ^ 2 := fun k => by
    simp only [← aux_sym_2604, B.aux_eq_lem_7142 aux_lem_24873 aux_lem_24873 (aux_ne_zero_lem_5 _)]
  have h_step_15408 : ∀ k, aux_sym_2804 (B.H 1 (finsuppDef_53 p k)) ^ 2 = aux_sym_2804 (B.H 1 (finsuppDef_53 p 0)) ^ 2 := fun k => by
    simp only [← aux_sym_2604, B.aux_eq_lem_5502 aux_lem_24873 aux_lem_24873 (aux_lem_23404 _)]
  have h_step_19063 : ∀ k, aux_sym_6440.aux_sym_9799 (B.F 1 (e p k)) (B.H 1 (finsuppDef_53 p k)) := fun k =>
    AuxNs857.aux_sym_2786 B aux_lem_24873 (aux_lem_23404 k) (by simp [aux_sym_928])
  have htF := aux_le_lem_664 hF (fun k => (h_step_27243 k).le) (fun k => (h_step_19063 k).aux_le_lem_6218)
    fun i k h => hFH i k h.ne
  have h_step_9845 := aux_le_lem_664 (z := fun k => B.F 1 (e p k)) hH (fun k => (h_step_15408 k).le)
    (fun k w => by linarith [(h_step_19063 k).aux_le_lem_6218 w])
    fun i k h => by rw [aux_sym_876]; exact hFH k i h.ne'
  have ht : t = 0 := le_antisymm htF (by linarith)
  refine ⟨fun d hd => ?_, fun φ hφ => ?_⟩
  · obtain ⟨l, hl⟩ := Finsupp.ne_iff.1 hd
    have := hsum d _ (aux_lem_23404 l) (by simpa [finsuppDef_53] using hl)
    linarith [hH l]
  · obtain ⟨l, hl⟩ := AuxNs5229.aux_sym_7249 hφ
    linarith [hsum (e p l) φ hφ hl, hF l]

private theorem aux_eq_zero_lem_1868 {n n' y : M.F} (h : aux_sym_6440.aux_sym_9799 n n') (hn : 0 ≤ aux_sym_6129 y n)
    (hn' : 0 ≤ aux_sym_6129 y n') : aux_sym_6129 y n = 0 ∧ aux_sym_6129 y n' = 0 ∧ aux_sym_6440.AuxNs5301 n n' y := by
  have := h.aux_le_lem_6218 y
  exact ⟨by linarith, by linarith, (h.aux_sym_6701 y).2 (by linarith)⟩

theorem AuxNs3975.aux_sym_8338 {B : AuxNs857 p M} {y : M.F} (h : B.AuxNs3975 y) {γ} (hγ : aux_sym_5666 p γ) :
    (∀ d, d ≠ 0 → aux_sym_6129 y (B.F γ d) = 0) ∧ (∀ φ, AuxNs5229 p φ → aux_sym_6129 y (B.H γ φ) = 0) ∧
      ∀ d φ, AuxNs5229 p φ → φ d ≠ 0 → aux_sym_6440.AuxNs5301 (B.F γ d) (B.H γ φ) y := by
  obtain ⟨h_step_40395, h_step_21721⟩ := aux_ne_zero_lem_802 B h
  obtain ⟨hF, hH⟩ := AuxNs857.aux_decl_194 B (aux_le_lem_10028 (AuxNs857.aux_sym_10508 B) y) 0
    (fun d hd => (h_step_40395 d fun h0 => hd (by simp [h0, aux_sym_5910])).ge) (fun φ hφ _ => (h_step_21721 φ hφ).ge) hγ
  have h_step_16059 : ∀ (d : auxDef_270 p) (φ : AuxNs781 p), AuxNs5229 p φ → φ d ≠ 0 →
      aux_sym_6129 y (B.F γ d) = 0 ∧ aux_sym_6129 y (B.H γ φ) = 0 ∧ aux_sym_6440.AuxNs5301 (B.F γ d) (B.H γ φ) y :=
    fun d φ hφ hd => aux_eq_zero_lem_1868 (AuxNs857.aux_sym_2786 B hγ hφ hd)
      (hF d fun h0 => hd (by simp [h0])) (hH φ hφ fun l hl => absurd hl (Nat.not_lt_zero l))
  refine ⟨fun d hd => ?_, fun φ hφ => ?_, fun d φ hφ hd => (h_step_16059 d φ hφ hd).2.2⟩
  · obtain ⟨l, hl⟩ := Finsupp.ne_iff.1 hd
    exact (h_step_16059 d _ (aux_lem_23404 l) (by simpa [finsuppDef_53] using hl)).1
  · obtain ⟨l, hl⟩ := AuxNs5229.aux_sym_7249 hφ
    exact (h_step_16059 _ φ hφ hl).2.1

theorem aux_lem_3759 {y : M.F} (hF : ∀ d, d ≠ 0 → 0 ≤ aux_sym_6129 y (B.F 1 d))
    (hH : ∀ φ, AuxNs5229 p φ → 0 ≤ aux_sym_6129 y (B.H 1 φ)) :
    B.AuxNs3975 y :=
  fun d φ hφ hd => (aux_eq_zero_lem_1868 (AuxNs857.aux_sym_2786 B aux_lem_24873 hφ hd)
    (hF d fun h => hd (by simp [h])) (hH φ hφ)).2.2

theorem aux_lem_11811 : AuxNs1495 {y | B.AuxNs3975 y} := by
  have hK : ∀ (d : auxDef_270 p) (φ : AuxNs781 p) (hφ : AuxNs5229 p φ) (hd : φ d ≠ 0),
      AuxNs1495 {x | aux_sym_6440.AuxNs5301 (B.F 1 d) (B.H 1 φ) x} := fun d φ hφ hd =>
    aux_lem_1103 (AuxNs857.aux_sym_10508 B) (AuxNs857.aux_sym_2786 B aux_lem_24873 hφ hd)
  refine ⟨⟨fun d φ hφ hd => (hK d φ hφ hd).cone.zero,
    fun c x hx d φ hφ hd => (hK d φ hφ hd).cone.smul c x (hx d φ hφ hd),
    fun x hx x' hx' d φ hφ hd => (hK d φ hφ hd).cone.box x (hx d φ hφ hd) x' (hx' d φ hφ hd)⟩,
    ?_, fun N z s hz d φ hφ hd => (hK d φ hφ hd).fib N z s fun v aux_sym_6589 => hz v aux_sym_6589 d φ hφ hd⟩
  simp only [AuxNs857.AuxNs3975, Set.ofPred_forall]
  exact isClosed_iInter fun d => isClosed_iInter fun φ => isClosed_iInter fun hφ =>
    isClosed_iInter fun hd => (hK d φ hφ hd).closed

def nnrealFinsetFinsuppDef (l : ℝ≥0) : ℝ :=
  aux_sym_2804 (aux_sym_312 p Finset.univ (fun v => l • B.F 1 (zmodDef_303 p (Finsupp.single 0 1) (Finsupp.single 1 1) v))
          OnePoint.infty) ^ 2

private theorem finsupp_eq_of_zmod_lem_6 (v : OnePoint (ZMod p)) :
    zmodDef_303 p (Finsupp.single 0 1) (Finsupp.single 1 1) v = zmodDef_275 v := by
  cases v <;> rfl

private theorem eq_of_nnreal_lem_396 (B : AuxNs857 p M) (l : ℝ≥0) : B.nnrealFinsetFinsuppDef l = (l • B.X).aux_sym_153 := by
  have h1 : ∀ v, l • B.F 1 (zmodDef_303 p (Finsupp.single 0 1) (Finsupp.single 1 1) v) =
      aux_sym_3844.aux_decl_926 B.φ (B.aux_sym_6360 Unit) ((l • B.X).F (zmodDef_275 v)) := by
    intro v
    rw [finsupp_eq_of_zmod_lem_6, B.aux_eq_lem_782 (ne_zero_of_zmod_lem_21 v)]
    exact (aux_sym_6440.eq_of_nnreal_lem_102 _ _ _ l _).symm
  rw [AuxNs857.nnrealFinsetFinsuppDef, funext h1, AuxNs112.aux_sym_153, AuxNs112.auxDef_10489, aux_sym_6767, aux_sym_312, aux_eq_lem_12801, aux_sym_3844.aux_decl_926,
    (aux_sym_6440.aux_le_lem_396 _ _ _ _ 0).2]
  rfl

private theorem aux_eq_lem_4718 (B : AuxNs857 p M) : aux_sym_10020.aux_sym_2804 (B.X.f 0) ^ 2 = B.m.real Set.univ := by
  have h := B.B.aux_sym_4277 (aux_sym_4209.const 1) (aux_sym_4209.const 1)
  rw [AuxNs112.aux_sym_1324, B.B.one.1, aux_sym_10020.aux_sym_2604] at h
  rw [h]
  simp [aux_sym_4209.const, AuxNs857.m]

theorem integral_of_nnreal_lem_4 {l : ℝ≥0} (hl : 0 < l) : B.nnrealFinsetFinsuppDef l =
    (p + 1) ^ 2 * l ^ 2 / 2 * B.m.real Set.univ +
    ∫ μ, 2 * ((p + 1) * l / 2 - μ * (p : ℝ) ^ ⌈Real.logb p (l / μ)⌉) ^ 2 ∂B.m := by
  rw [eq_of_nnreal_lem_396, AuxNs112.aux_lem_28527 B.mass, ← AuxNs112.eq_of_nnreal_lem_110 B.mass B.X l OnePoint.infty,
    B.B.integral_of_nnreal_lem_2 B.mass l hl]
  have hf : (l • B.X).f 0 = l • B.X.f 0 := rfl
  rw [hf, aux_sym_10020.aux_eq_lem_14871, mul_pow, aux_eq_lem_4718]
  simp only [AuxNs857.m]; ring

theorem aux_eq_lem_11068 (B' : AuxNs857 p M') (hm : B.m Set.univ = B'.m Set.univ)
    (h : ∀ l, B.nnrealFinsetFinsuppDef l ≤ B'.nnrealFinsetFinsuppDef l) :
    B.m = B'.m := by
  refine eq_of_measure_integral_lem_3 B.B.supp B'.B.supp hm fun l hl => ?_
  have h_step_38824 : B.m.real Set.univ = B'.m.real Set.univ := by
    simp only [measureReal_def, hm]
  have := h l
  rw [integral_of_nnreal_lem_4 B hl, integral_of_nnreal_lem_4 B' hl, h_step_38824] at this
  exact (add_le_add_iff_left _).1 this

end AuxNs857

end aux_sym_4249.aux_sym_1256
