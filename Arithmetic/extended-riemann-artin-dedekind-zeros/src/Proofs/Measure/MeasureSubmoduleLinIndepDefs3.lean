module

public import Proofs.Measure.MeasureTendstoEventually18
public import Proofs.Measure.MeasureMatrixDet27
import Proofs.Submodule.DetSubmoduleLinIndepEq2
import Proofs.Topology.TendstoNhdsFilter31
import Proofs.General.NnrealEq13
import Proofs.General.NnrealEq10
import Proofs.Measure.MeasurableMeasureIntegrableEq41

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256
open aux_sym_10020 AuxNs355

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M N : aux_sym_3844.{0} K}
structure AuxNs112 (a : AuxStruct247 (AuxNs6406 p) M) where
  F : auxDef_270 p → M.F
  H : AuxNs781 p → M.F
  fld_196 : ∀ (g : AuxNs6406 p) d, d ≠ 0 → a.aux_sym_4638 g (F d) = F (g.1 d)
  fld_2958 : ∀ (g : AuxNs6406 p) φ, AuxNs5229 p φ → a.aux_sym_4638 g (H φ) = H (φ ∘ₗ g.1.symm.toLinearMap)
  aux_sym_3689 : ∀ (c : ZMod p) d, c ≠ 0 → F (c • d) = F d
  aux_sym_6056 : ∀ (c : ZMod p) φ, c ≠ 0 → H (c • φ) = H φ
  mean : (F (e p 0)).aux_sym_181 = 0
  aux_sym_2786 : aux_sym_6440.aux_sym_9799 (F (e p 0)) (H (finsuppDef_53 p 0))
  aux_sym_4337 : aux_sym_6129 (F (e p 0)) (F (e p 1)) = 0
  fld_2261 : aux_sym_6129 (F (e p 0)) (H (finsuppDef_53 p 1)) = 0
  fld_1046 : aux_sym_6129 (H (finsuppDef_53 p 0)) (H (finsuppDef_53 p 1)) = 0
  aux_sym_4246 : F (e p 0 + e p 1) ⊞₂ F (e p 1) = F (e p 0) ⊞₂ F (e p 1)
  fld_2887 : H (finsuppDef_53 p 0 + finsuppDef_53 p 1) ⊞₂ H (finsuppDef_53 p 1) = H (finsuppDef_53 p 0) ⊞₂ H (finsuppDef_53 p 1)
structure AuxNs6656 (a : AuxStruct247 (AuxNs6406 p) M) where
  F : auxDef_270 p → M.F
  fld_196 : ∀ (g : AuxNs6406 p) d, d ≠ 0 → a.aux_sym_4638 g (F d) = F (g.1 d)
  aux_sym_3689 : ∀ (c : ZMod p) d, c ≠ 0 → F (c • d) = F d
  mean : (F (e p 0)).aux_sym_181 = 0
  aux_sym_4337 : aux_sym_6129 (F (e p 0)) (F (e p 1)) = 0
  aux_sym_4246 : F (e p 0 + e p 1) ⊞₂ F (e p 1) = F (e p 0) ⊞₂ F (e p 1)
variable {a : AuxStruct247 (AuxNs6406 p) M} {b : AuxStruct247 (AuxNs6406 p) N}
namespace AuxNs112
abbrev f (X : AuxNs112 a) (i : ℕ) : M.F := X.F (e p i)
abbrev h (X : AuxNs112 a) (i : ℕ) : M.F := X.H (finsuppDef_53 p i)
abbrev auxDef_9106 (X : AuxNs112 a) (i : ℕ) (z : M.F) : Prop := aux_sym_6440.AuxNs5301 (X.f i) (X.h i) z
def Eqv (X Y : AuxNs112 a) : Prop := X.f 0 = Y.f 0 ∧ X.h 0 = Y.h 0
def AuxNs415 (X Y : AuxNs112 a) : Prop :=
  Y.auxDef_9106 0 (X.f 0) ∧ Y.auxDef_9106 0 (X.h 0) ∧ Y.auxDef_9106 0 (X.f 1) ∧ Y.auxDef_9106 0 (X.h 1)
def aux_sym_9018 (X : AuxNs112 a) (s : OnePoint (ZMod p)) : M.F := (1 / 2 : ℝ≥0) • (X.F (zmodDef_275 s) ⊞₂ X.H
    (auxDef_13650 s))
abbrev aux_sym_1324 (X Y : AuxNs112 a) : ℝ := aux_sym_6129 (X.f 0) (Y.f 0)
def V (X : AuxNs112 a) : M.F := X.f 0 ⊞₂ X.f 1
def V' (X : AuxNs112 a) : M.F := X.h 0 ⊞₂ X.h 1
variable {X Y Z : AuxNs112 a}

section AuxNs4456
open AuxNs5046
variable {u v : auxDef_270 p} {φ ψ : AuxNs781 p}
private theorem aux_eq_lem_13964 (X : AuxNs112 a) (g : AuxNs6406 p) (i : ℕ) : a.aux_sym_4638 g (X.f i) = X.F (g.1 (e p i)) :=
  X.fld_196 g _ (aux_ne_zero_lem_5 i)

private theorem aux_eq_lem_9759 (X : AuxNs112 a) (g : AuxNs6406 p) (i : ℕ) : a.aux_sym_4638 g (X.h i) = X.H (aux_decl_593 g (finsuppDef_53 p
    i)) :=
  X.fld_2958 g _ (aux_lem_23404 i)

private structure AuxNs3684 (a : AuxStruct247 (AuxNs6406 p) M) (g : AuxNs6406 p) (u v : auxDef_270 p) (φ ψ : AuxNs781 p) : Prop where
  f₀ : ∀ X : AuxNs112 a, X.F u = a.aux_sym_4638 g (X.f 0)
  f₁ : ∀ X : AuxNs112 a, X.F v = a.aux_sym_4638 g (X.f 1)
  h₀ : ∀ X : AuxNs112 a, X.H φ = a.aux_sym_4638 g (X.h 0)
  h₁ : ∀ X : AuxNs112 a, X.H ψ = a.aux_sym_4638 g (X.h 1)
private theorem aux_lem_10226 (a : AuxStruct247 (AuxNs6406 p) M) (h : aux_sym_2504 u v φ ψ) : ∃ g, AuxNs3684 a g u v φ ψ := by
  have h₁ := inv_ne_zero h.aux_sym_2855
  have h₂ := inv_ne_zero h.aux_sym_690
  obtain ⟨g, aux_sym_6713, g1, h_step_34184, aux_sym_5354⟩ := aux_sym_2504.aux_eq_lem_2953 (u := u) (v := v) (φ := (φ u)⁻¹ • φ) (ψ := (ψ v)⁻¹ •
    ψ)
    ⟨h.aux_sym_4056.smul h₁, h.aux_sym_2722.smul h₂, by simp [h.aux_sym_2855], by simp [h.aux_sym_690], by simp [h.eq₁], by simp
      [h.eq₂]⟩
    (by simp [h.aux_sym_2855]) (by simp [h.aux_sym_690])
  exact ⟨g, ⟨fun X => by rw [aux_eq_lem_13964, aux_sym_6713], fun X => by rw [aux_eq_lem_13964, g1],
    fun X => by rw [aux_eq_lem_9759, h_step_34184, X.aux_sym_6056 _ _ h₁], fun X => by rw [aux_eq_lem_9759, aux_sym_5354, X.aux_sym_6056 _ _ h₂]⟩⟩

private theorem aux_eq_lem_3255 (g : AuxNs6406 p) (x y : M.F) : aux_sym_6129 (a.aux_sym_4638 g x) (a.aux_sym_4638 g y) = aux_sym_6129 x y :=
  aux_eq_lem_5471 _ _ x y

private theorem aux_eq_lem_4335 (a : AuxStruct247 (AuxNs6406 p) M) (hu : u ≠ 0) : ∃ g, ∀ X : AuxNs112 a, X.F u = a.aux_sym_4638 g
    (X.f 0) := by
  obtain ⟨v, φ, ψ, fr⟩ := aux_exists_lem_345 hu
  obtain ⟨g, hg⟩ := aux_lem_10226 a fr
  exact ⟨g, hg.f₀⟩

private theorem aux_eq_lem_12560 (a : AuxStruct247 (AuxNs6406 p) M) (hφ : AuxNs5229 p φ) :
    ∃ g, ∀ X : AuxNs112 a, X.H φ = a.aux_sym_4638 g (X.h 0) := by
  obtain ⟨u, v, ψ, fr⟩ := aux_exists_lem_538 hφ
  obtain ⟨g, hg⟩ := aux_lem_10226 a fr
  exact ⟨g, hg.h₀⟩

private theorem aux_eq_lem_15543 (a : AuxStruct247 (AuxNs6406 p) M) (hφ : AuxNs5229 p φ) (h : φ u ≠ 0) :
    ∃ g, ∀ X : AuxNs112 a, X.F u = a.aux_sym_4638 g (X.f 0) ∧ X.H φ = a.aux_sym_4638 g (X.h 0) := by
  obtain ⟨v, ψ, fr⟩ := aux_exists_lem_145 hφ h
  obtain ⟨g, hg⟩ := aux_lem_10226 a fr
  exact ⟨g, fun X => ⟨hg.f₀ X, hg.h₀ X⟩⟩

end AuxNs4456
open AuxNs5046

theorem Eqv.F (h : Eqv X Y) {d} (hd : d ≠ 0) : X.F d = Y.F d := by
  obtain ⟨g, hg⟩ := aux_eq_lem_4335 a hd
  rw [hg X, hg Y, h.1]

theorem Eqv.H (h : Eqv X Y) {φ} (hφ : AuxNs5229 p φ) : X.H φ = Y.H φ := by
  obtain ⟨g, hg⟩ := aux_eq_lem_12560 a hφ
  rw [hg X, hg Y, h.2]

theorem aux_sym_1109 (X : AuxNs112 a) {d φ} (hφ : AuxNs5229 p φ) (h : φ d ≠ 0) : aux_sym_6440.aux_sym_9799 (X.F d) (X.H φ) := by
  obtain ⟨g, hg⟩ := aux_eq_lem_15543 a hφ h
  rw [(hg X).1, (hg X).2]
  exact (aux_lem_8935 _ _).mpr X.aux_sym_2786

theorem aux_eq_zero_lem_665 (X : AuxNs112 a) {d} (hd : d ≠ 0) : (X.F d).aux_sym_181 = 0 := by
  obtain ⟨g, hg⟩ := aux_eq_lem_4335 a hd
  rw [hg X]
  exact (aux_eq_lem_761 _ _ _).trans X.mean

theorem aux_lem_19306 (X : AuxNs112 a) {φ} (hφ : AuxNs5229 p φ) : (X.H φ).aux_sym_181 = 0 := by
  obtain ⟨g, hg⟩ := aux_eq_lem_12560 a hφ
  rw [hg X]
  exact (aux_eq_lem_761 _ _ _).trans (by rw [X.aux_sym_2786.aux_sym_181, X.mean, neg_zero])

theorem aux_sym_2657 (X : AuxNs112 a) {d} (hd : d ≠ 0) : aux_sym_2804 (X.F d) = aux_sym_2804 (X.f 0) := by
  obtain ⟨g, hg⟩ := aux_eq_lem_4335 a hd
  rw [hg X]
  exact aux_eq_lem_7493 _ _ _

theorem aux_eq_lem_15784 (X : AuxNs112 a) {φ} (hφ : AuxNs5229 p φ) : aux_sym_2804 (X.H φ) = aux_sym_2804 (X.f 0) := by
  obtain ⟨g, hg⟩ := aux_eq_lem_12560 a hφ
  rw [hg X]
  exact (aux_eq_lem_7493 _ _ _).trans X.aux_sym_2786.aux_sym_4301

private theorem aux_ne_zero_lem_1007 (j : ℕ) : finsuppDef_53 p j (e p j) ≠ 0 := (aux_lem_19858 (Nat.succ_ne_self j).symm).aux_sym_2855

private theorem aux_lem_21704 (X : AuxNs112 a) (j : ℕ) : aux_sym_6440.aux_sym_9799 (X.f j) (X.h j) := X.aux_sym_1109 (aux_lem_23404 j)
    (aux_ne_zero_lem_1007 j)

private theorem aux_eq_zero_lem_2084 (X : AuxNs112 a) {i j : ℕ} (h : i ≠ j) :
    aux_sym_6129 (X.F (e p i)) (X.F (e p j)) = 0 ∧ aux_sym_6129 (X.H (finsuppDef_53 p i)) (X.H (finsuppDef_53 p j)) = 0 := by
  obtain ⟨g, hg⟩ := aux_lem_10226 a (aux_lem_19858 (p := p) h)
  rw [hg.f₀ X, hg.f₁ X, hg.h₀ X, hg.h₁ X, aux_eq_lem_3255, aux_eq_lem_3255]
  exact ⟨X.aux_sym_4337, X.fld_1046⟩

private theorem aux_eq_zero_lem_780 (X : AuxNs112 a) : aux_sym_6129 (X.f 1) (X.h 0) = 0 := by
  obtain ⟨g, hg⟩ := aux_lem_10226 a (aux_lem_19858 one_ne_zero)
  rw [f, h, hg.f₀ X, hg.h₁ X, aux_eq_lem_3255]
  exact X.fld_2261

theorem aux_sym_9629 (X : AuxNs112 a) : AuxNs415 X X :=
  ⟨X.aux_sym_2786.aux_sym_5519, X.aux_sym_2786.aux_lem_6816,
    (X.aux_sym_2786.aux_sym_6701 _).2 (by rw [aux_sym_876, X.aux_sym_4337, aux_eq_zero_lem_780, add_zero]),
    (X.aux_sym_2786.aux_sym_6701 _).2 (by rw [aux_sym_876, X.fld_2261, aux_sym_876, X.fld_1046, add_zero])⟩

private theorem AuxNs415.aux_lem_28145 (h : AuxNs415 X Y) {u v φ ψ} (fr : aux_sym_2504 u v φ ψ) :
    aux_sym_6440.AuxNs5301 (Y.F u) (Y.H φ) (X.F u) ∧ aux_sym_6440.AuxNs5301 (Y.F u) (Y.H φ) (X.H φ) ∧
      aux_sym_6440.AuxNs5301 (Y.F u) (Y.H φ) (X.F v) ∧ aux_sym_6440.AuxNs5301 (Y.F u) (Y.H φ) (X.H ψ) := by
  obtain ⟨g, hg⟩ := aux_lem_10226 a fr
  rw [hg.f₀ X, hg.f₀ Y, hg.h₀ X, hg.h₀ Y, hg.f₁ X, hg.h₁ X]
  exact ⟨(aux_lem_13510 _ _).2 h.1, (aux_lem_13510 _ _).2 h.2.1, (aux_lem_13510 _ _).2 h.2.2.1, (aux_lem_13510
    _ _).2 h.2.2.2⟩

theorem AuxNs415.symm (h : AuxNs415 X Y) : AuxNs415 Y X := by
  have h' := h.aux_lem_28145 (aux_lem_19858 (p := p) (one_ne_zero (α := ℕ)))
  have k := aux_lem_12258 X.aux_sym_2786 Y.aux_sym_2786 h.1 h.2.1
  have k' := aux_lem_12258 X.aux_sym_2786 (aux_lem_21704 Y 1) h'.2.2.1 h'.2.2.2
  exact ⟨k.1, k.2, k'.1, k'.2⟩

theorem AuxNs415.congr {X' Y'} (h : AuxNs415 X Y) (hX : Eqv X X') (hY : Eqv Y Y') : AuxNs415 X' Y' := by
  have f1 : X'.f 1 = X.f 1 := (hX.F (aux_ne_zero_lem_5 1)).symm
  have h1 : X'.h 1 = X.h 1 := (hX.H (aux_lem_23404 1)).symm
  rw [AuxNs415, auxDef_9106, auxDef_9106, auxDef_9106, auxDef_9106, ← hX.1, ← hX.2, ← hY.1, ← hY.2, f1, h1]
  exact h

theorem AuxNs415.of_zmod_lem_89 (h : AuxNs415 X Y) {d φ v} (hφ : AuxNs5229 p φ) (hd : φ d ≠ 0) (aux_sym_6589 : v ≠ 0)
    (hf : φ v = 0 ∨ ∃ c : ZMod p, v = c • d) : aux_sym_6440.AuxNs5301 (Y.F d) (Y.H φ) (X.F v) := by
  rcases hf with hf | ⟨c, rfl⟩
  · obtain ⟨ψ, fr⟩ := aux_exists_lem_112 hφ hd aux_sym_6589 hf
    exact (h.aux_lem_28145 fr).2.2.1
  · obtain ⟨w, ψ, fr⟩ := aux_exists_lem_145 hφ hd
    rw [X.aux_sym_3689 c d (by rintro rfl; exact aux_sym_6589 (zero_smul _ d))]
    exact (h.aux_lem_28145 fr).1

theorem AuxNs415.of_zmod_lem_146 (h : AuxNs415 X Y) {d φ ψ} (hφ : AuxNs5229 p φ) (hd : φ d ≠ 0) (hψ : AuxNs5229 p ψ)
    (hf : ψ d = 0 ∨ ∃ c : ZMod p, ψ = c • φ) : aux_sym_6440.AuxNs5301 (Y.F d) (Y.H φ) (X.H ψ) := by
  rcases hf with hf | ⟨c, rfl⟩
  · obtain ⟨v, fr⟩ := aux_exists_lem_335 hφ hd hψ hf
    exact (h.aux_lem_28145 fr).2.2.2
  · obtain ⟨w, ψ, fr⟩ := aux_exists_lem_145 hφ hd
    rw [X.aux_sym_6056 c φ (by rintro rfl; exact hψ.1 (zero_smul _ φ))]
    exact (h.aux_lem_28145 fr).2.1

theorem aux_eq_lem_14674 (X : AuxNs112 a) (ι : ℕ ↪ ℕ) (n) :
    aux_sym_2804 (auxDef_2712 (fun i => X.f (ι i)) n) ^ 2 = aux_sym_2804 (X.f 0) ^ 2 * n ∧
      aux_sym_2804 (auxDef_2712 (fun i => X.h (ι i)) n) ^ 2 = aux_sym_2804 (X.f 0) ^ 2 * n := by
  have hi : ∀ {i k : ℕ}, i < k → ι k ≠ ι i := fun h => ι.injective.ne h.ne'
  exact ⟨aux_eq_lem_13112 (x' := fun i => X.h (ι i)) (fun i => aux_lem_21704 X _) (fun i => X.aux_sym_2657 (aux_ne_zero_lem_5
    _))
      (fun i k hk => ⟨(aux_lem_21704 X _).aux_sym_187 ((aux_sym_9629 X).of_zmod_lem_89 (aux_lem_23404 _) (aux_ne_zero_lem_1007 _) (aux_ne_zero_lem_5
        _)
        (.inl (aux_lem_19858 (hi hk)).eq₁)), (aux_eq_zero_lem_2084 X (hi hk)).1⟩) n,
    aux_eq_lem_13112 (x' := fun i => X.f (ι i)) (fun i => (aux_lem_21704 X _).symm) (fun i => X.aux_eq_lem_15784
      (aux_lem_23404 _))
      (fun i k hk => ⟨(aux_lem_21704 X _).symm.aux_sym_187 ((aux_sym_9629 X).of_zmod_lem_146 (aux_lem_23404 _) (aux_ne_zero_lem_1007 _)
        (aux_lem_23404 _) (.inl (aux_lem_19858 (hi hk).symm).eq₁)).symm, (aux_eq_zero_lem_2084 X (hi hk)).2⟩) n⟩

private theorem aux_le_lem_9210 (X Y : AuxNs112 a) : (aux_sym_6129 (X.f 1) (Y.f 0) ≤ 0 ∧ aux_sym_6129 (X.f 1) (Y.h 0) ≤ 0) ∧
    aux_sym_6129 (X.h 1) (Y.f 0) ≤ 0 ∧ aux_sym_6129 (X.h 1) (Y.h 0) ≤ 0 := by
  have mv := fun i : ℕ => aux_lem_10226 a (aux_lem_19858 (p := p) (j := auxDef_5722 i) (Nat.succ_ne_zero i).symm)
  have b := aux_eq_lem_14674 X auxDef_5722
  have go := fun (x : ℕ → M.F) ξ (hb : ∀ n : ℕ, aux_sym_2804 (auxDef_2712 x n) ^ 2 = aux_sym_2804 (X.f 0) ^ 2 * n)
    (he : ∀ i, aux_sym_6129 (x i) ξ = aux_sym_6129 (x 0) ξ) => aux_le_lem_6727 (fun n => (hb n).le) (fun i => (he
      i).ge)
  refine ⟨⟨go (X.f ∘ auxDef_5722) _ (fun n => (b n).1) fun i => ?_, go (X.f ∘ auxDef_5722) _ (fun n => (b n).1) fun
    i => ?_⟩,
    go (X.h ∘ auxDef_5722) _ (fun n => (b n).2) fun i => ?_, go (X.h ∘ auxDef_5722) _ (fun n => (b n).2) fun i =>
      ?_⟩ <;>
    obtain ⟨g, hg⟩ := mv i
  exacts [(congrArg₂ aux_sym_6129 (hg.f₁ X) (hg.f₀ Y)).trans (aux_eq_lem_3255 g _ _),
    (congrArg₂ aux_sym_6129 (hg.f₁ X) (hg.h₀ Y)).trans (aux_eq_lem_3255 g _ _),
    (congrArg₂ aux_sym_6129 (hg.h₁ X) (hg.f₀ Y)).trans (aux_eq_lem_3255 g _ _),
    (congrArg₂ aux_sym_6129 (hg.h₁ X) (hg.h₀ Y)).trans (aux_eq_lem_3255 g _ _)]

private structure AuxNs77 (X Y : AuxNs112 a) (u v : auxDef_270 p) (φ ψ : AuxNs781 p) : Prop where
  aux_sym_9571 : aux_sym_6129 (X.F u) (Y.F u) = aux_sym_1324 X Y
  aux_sym_4364 : aux_sym_6129 (X.F u) (Y.H φ) = -aux_sym_1324 X Y
  HF : aux_sym_6129 (X.H φ) (Y.F u) = -aux_sym_1324 X Y
  HH : aux_sym_6129 (X.H φ) (Y.H φ) = aux_sym_1324 X Y
  fld_1885 : aux_sym_6129 (X.F v) (Y.F u) = 0
  fld_2963 : aux_sym_6129 (X.F v) (Y.H φ) = 0
  fld_104 : aux_sym_6129 (X.H ψ) (Y.F u) = 0
  fld_1269 : aux_sym_6129 (X.H ψ) (Y.H φ) = 0
private theorem AuxNs415.aux_decl_225 (h : AuxNs415 X Y) {u v φ ψ} (fr : aux_sym_2504 u v φ ψ) : AuxNs77 X Y u v φ ψ := by
  obtain ⟨g, hg⟩ := aux_lem_10226 a fr
  have aux_sym_5336 := (X.aux_sym_2786.aux_sym_6701 _).1 h.symm.1
  have aux_sym_5555 := (Y.aux_sym_2786.aux_sym_6701 _).1 h.1
  have aux_sym_3657 := (Y.aux_sym_2786.aux_sym_6701 _).1 h.2.1
  have aux_sym_9236 := (Y.aux_sym_2786.aux_sym_6701 _).1 h.2.2.1
  have aux_sym_4183 := (Y.aux_sym_2786.aux_sym_6701 _).1 h.2.2.2
  have n := aux_le_lem_9210 X Y
  rw [aux_sym_876 (Y.f 0), aux_sym_876 (Y.f 0)] at aux_sym_5336
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [hg.f₀ X, hg.f₀ Y, hg.f₁ X, hg.h₀ X, hg.h₀ Y, hg.h₁ X, aux_eq_lem_3255, aux_sym_1324] <;> linarith

theorem AuxNs415.aux_eq_lem_7142 (h : AuxNs415 X Y) {d} (hd : d ≠ 0) : aux_sym_6129 (X.F d) (Y.F d) = aux_sym_1324 X Y := by
  obtain ⟨v, φ, ψ, fr⟩ := aux_exists_lem_345 hd
  exact (h.aux_decl_225 fr).aux_sym_9571

theorem AuxNs415.aux_eq_lem_5502 (h : AuxNs415 X Y) {φ} (hφ : AuxNs5229 p φ) : aux_sym_6129 (X.H φ) (Y.H φ) = aux_sym_1324 X Y := by
  obtain ⟨u, v, ψ, fr⟩ := aux_exists_lem_538 hφ
  exact (h.aux_decl_225 fr).HH

theorem AuxNs415.aux_lem_32212 (h : AuxNs415 X Y) {d φ} (hφ : AuxNs5229 p φ) (hd : d ≠ 0) :
    aux_sym_6129 (X.F d) (Y.H φ) = if φ d = 0 then 0 else -aux_sym_1324 X Y := by
  split_ifs with h0
  · obtain ⟨u, ψ, fr⟩ := aux_exists_lem_336 hφ hd h0
    exact (h.aux_decl_225 fr).fld_2963
  · obtain ⟨v, ψ, fr⟩ := aux_exists_lem_145 hφ h0
    exact (h.aux_decl_225 fr).aux_sym_4364

theorem AuxNs415.eq_zero_of_lin_indep_zmod_lem_3 (h : AuxNs415 X Y) {u v} (huv : LinearIndependent (ZMod p) ![u, v]) :
    aux_sym_6129 (X.F u) (Y.F v) = 0 := by
  obtain ⟨φ, ψ, fr, -⟩ := eq_of_lin_indep_zmod_lem_11 huv
  exact (h.aux_decl_225 fr.symm).fld_1885

theorem AuxNs415.eq_zero_of_lin_indep_zmod_lem_2 (h : AuxNs415 X Y) {φ ψ} (hφ : AuxNs5229 p φ) (hψ : AuxNs5229 p ψ)
    (huv : LinearIndependent (ZMod p) ![φ, ψ]) : aux_sym_6129 (X.H φ) (Y.H ψ) = 0 := by
  obtain ⟨u, v, fr, -⟩ := eq_of_lin_indep_zmod_lem hφ hψ huv
  exact (h.aux_decl_225 fr.symm).fld_1269

private theorem aux_eq_lem_15705 (g : AuxNs6406 p) (x y : M.F) : a.aux_sym_4638 g (x ⊞₂ y) = a.aux_sym_4638 g x ⊞₂ a.aux_sym_4638 g y :=
  aux_sym_1736 _ _ x y

private theorem eq_of_lin_indep_zmod_lem_5 (X : AuxNs112 a) {u v : auxDef_270 p} (h : LinearIndependent (ZMod p) ![u, v]) :
    X.F (u + v) ⊞₂ X.F v = X.F u ⊞₂ X.F v := by
  obtain ⟨φ, ψ, fr, h₁, h₂⟩ := eq_of_lin_indep_zmod_lem_11 h
  obtain ⟨g, rfl, rfl, -⟩ := fr.aux_eq_lem_2953 h₁ h₂
  rw [← map_add, ← X.fld_196 g _ (by simpa [zmodDef_275] using ne_zero_of_zmod_lem_21 ((1 : ZMod p) : OnePoint (ZMod
    p))), ← aux_eq_lem_13964, ← aux_eq_lem_13964,
    ← aux_eq_lem_15705, ← aux_eq_lem_15705, X.aux_sym_4246]

private theorem eq_of_lin_indep_zmod_lem_8 (X : AuxNs112 a) {φ ψ : AuxNs781 p} (hφ : AuxNs5229 p φ) (hψ : AuxNs5229 p ψ)
    (h : LinearIndependent (ZMod p) ![φ, ψ]) : X.H (φ + ψ) ⊞₂ X.H ψ = X.H φ ⊞₂ X.H ψ := by
  obtain ⟨u, v, fr, h₁, h₂⟩ := eq_of_lin_indep_zmod_lem hφ hψ h
  obtain ⟨g, -, -, rfl, rfl⟩ := fr.aux_eq_lem_2953 h₁ h₂
  rw [← LinearMap.add_comp, ← X.fld_2958 g _ (by simpa [auxDef_13650, add_comm] using
    (of_zmod_lem_49 ((-1 : ZMod p) : OnePoint           (ZMod p))).smul (neg_ne_zero.2 (one_ne_zero (α :=
      ZMod p)))),
    ← aux_eq_lem_9759, ← aux_eq_lem_9759, ← aux_eq_lem_15705, ← aux_eq_lem_15705, X.fld_2887]

theorem eq_of_submodule_lin_indep_lem_7 (X : AuxNs112 a) {u v u' v'} (h : LinearIndependent (ZMod p) ![u, v])
    (hs : Submodule.span (ZMod p) {u, v} = Submodule.span (ZMod p) {u', v'}) :
    X.F u ⊞₂ X.F v = X.F u' ⊞₂ X.F v' :=
  aux_lem_20234 (P := ⊤) (B := fun u v => X.F u ⊞₂ X.F v) (fun _ _ => aux_sym_7494 _ _)
    (fun c u v hc => by simp only [X.aux_sym_3689 c u hc]) (fun _ _ _ _ h => X.eq_of_lin_indep_zmod_lem_5 h) trivial trivial
      h hs

theorem eq_of_submodule_lin_indep_lem_2 (X : AuxNs112 a) {u v u' v'} (hu : AuxNs5229 p u) (aux_sym_6589 : AuxNs5229 p v)
    (h : LinearIndependent (ZMod p) ![u, v])
    (hs : Submodule.span (ZMod p) {u, v} = Submodule.span (ZMod p) {u', v'}) :
    X.H u ⊞₂ X.H v = X.H u' ⊞₂ X.H v' :=
  aux_lem_20234 (P := submoduleLinearMapZmodDef p) (B := fun u v => X.H u ⊞₂ X.H v) (fun _ _ => aux_sym_7494 _ _)
    (fun c u v hc => by simp only [X.aux_sym_6056 c u hc])
    (fun _ hu _ aux_sym_6589 h => X.eq_of_lin_indep_zmod_lem_8 ⟨fun h0 => h.ne_zero 0 (by simpa using h0), hu⟩
      ⟨fun h0 => h.ne_zero 1 (by simpa using h0), aux_sym_6589⟩ h) hu.2 aux_sym_6589.2 h hs

private theorem aux_lem_16125 (X : AuxNs112 a) {u v φ ψ} (fr : aux_sym_2504 u v φ ψ) :
    aux_sym_6440.aux_sym_9799 (X.F u ⊞₂ X.F v) (X.H φ ⊞₂ X.H ψ) ∧ ∀ z, aux_sym_6440.AuxNs5301 (X.F u) (X.H φ) z → aux_sym_6440.AuxNs5301 (X.F
      v) (X.H ψ) z →
      aux_sym_6440.AuxNs5301 (X.F u ⊞₂ X.F v) (X.H φ ⊞₂ X.H ψ) z := by
  have k := (aux_sym_9629 X).aux_lem_28145 fr
  have o := X.aux_sym_1109 fr.aux_sym_4056 fr.aux_sym_2855
  have o' := X.aux_sym_1109 fr.aux_sym_2722 fr.aux_sym_690
  rw [aux_sym_7494 (X.F u), aux_sym_7494 (X.H φ)]
  exact ⟨o.box o' k.2.2.1 k.2.2.2, fun z hz hz' => o.aux_lem_9525 o' k.2.2.1 k.2.2.2 hz hz'⟩

theorem aux_lem_27520 (X : AuxNs112 a) : aux_sym_6440.aux_sym_9799 X.V X.V' :=
  (aux_lem_16125 X (aux_lem_19858 zero_ne_one)).1

theorem aux_eq_zero_lem_1982 (X : AuxNs112 a) {χ : AuxNs781 p} (hχ : χ = 0 ∨ AuxNs5229 p χ) {S : M.Sub Unit}
    (h : ∀ v ψ, χ v = 0 → AuxNs5229 p ψ → ψ v ≠ 0 → aux_sym_6440.AuxNs6352 (X.F v) (X.H ψ) S) {v ψ} (aux_sym_6589 : χ v =
      0)
    (hψ : AuxNs5229 p ψ) (h' : ψ v ≠ 0) : aux_sym_6129 (aux_sym_6440.aux_sym_294 S) (X.F v) = 0 ∧ aux_sym_6129 (aux_sym_6440.aux_sym_294 S) (X.H ψ) = 0 :=
      by
  obtain ⟨N, hN⟩ := aux_lem_3416 hχ hψ h'
  have c : ∀ n ≥ N, aux_sym_6129 (aux_sym_6440.aux_sym_294 S) (X.F (e p n)) = aux_sym_6129 (aux_sym_6440.aux_sym_294 S) (X.F v) ∧
      aux_sym_6129 (aux_sym_6440.aux_sym_294 S) (X.H (finsuppDef_53 p n)) = -aux_sym_6129 (aux_sym_6440.aux_sym_294 S) (X.F v) := by
    intro n hn
    obtain ⟨h_step_17160, ψ', hψ', hv', hn'⟩ := hN n hn
    have aux_sym_5336 := h _ _ h_step_17160 hψ' hn'
    have aux_sym_5555 := h _ _ aux_sym_6589 hψ' hv'
    have aux_sym_3657 := h _ _ h_step_17160 (aux_lem_23404 n) (aux_ne_zero_lem_1007 n)
    unfold aux_sym_6440.AuxNs6352 at aux_sym_5336 aux_sym_5555 aux_sym_3657
    constructor <;> linarith
  let ι : ℕ ↪ ℕ := ⟨fun i => i + N, add_left_injective N⟩
  have b := aux_eq_lem_14674 X ι
  have l1 := aux_le_lem_6727 (x := X.f ∘ ι) (ξ := aux_sym_6440.aux_sym_294 S) (t := aux_sym_6129 (aux_sym_6440.aux_sym_294 S) (X.F v))
    (fun k => (b k).1.le) fun i => by rw [aux_sym_876 ((X.f ∘ ι) i)]; exact (c _ (Nat.le_add_left N
      i)).1.ge
  have aux_sym_1247 := aux_le_lem_6727 (x := X.h ∘ ι) (ξ := aux_sym_6440.aux_sym_294 S) (t := -aux_sym_6129 (aux_sym_6440.aux_sym_294 S) (X.F v))
    (fun k => (b k).2.le) fun i => by rw [aux_sym_876 ((X.h ∘ ι) i)]; exact (c _ (Nat.le_add_left N
      i)).2.ge
  have k := h v ψ aux_sym_6589 hψ h'
  unfold aux_sym_6440.AuxNs6352 at k
  constructor <;> linarith

theorem aux_lem_15396 (X : AuxNs112 a) {s t} (h : s ≠ t) : aux_sym_6440.aux_sym_9799 (X.aux_sym_9018 s) (X.aux_sym_9018 t) := by
  have fr := of_zmod_lem_259 h
  have k := (aux_sym_9629 X).aux_lem_28145 fr
  have o := (X.aux_sym_1109 fr.aux_sym_4056 fr.aux_sym_2855).box (X.aux_sym_1109 fr.aux_sym_2722 fr.aux_sym_690).symm k.2.2.2 k.2.2.1
  rw [aux_sym_7494 (X.H (auxDef_13650 s))] at o
  exact o.smul _

private theorem AuxNs415.aux_eq_lem_2594 (h : AuxNs415 X Y) {u v φ ψ} (fr : aux_sym_2504 u v φ ψ) :
    aux_sym_6129 (X.F u ⊞₂ X.H ψ) (Y.F u ⊞₂ Y.H ψ) = 2 * aux_sym_1324 X Y ∧ aux_sym_6129 (X.F u ⊞₂ X.H ψ) (Y.F v ⊞₂ Y.H φ) = -(2
      * aux_sym_1324 X Y) := by
  have P : ∀ {x y z : M.F}, aux_sym_6440.aux_sym_9799 x y → aux_sym_6440.AuxNs5301 y x z → aux_sym_5591 x y z := fun o k => o.aux_sym_187 k.symm
  have h_step_29963 := (X.aux_sym_1109 fr.aux_sym_2722 fr.aux_sym_690).symm
  have h_step_25304 := (Y.aux_sym_1109 fr.aux_sym_2722 fr.aux_sym_690).symm
  have h_step_4920 := (Y.aux_sym_1109 fr.aux_sym_4056 fr.aux_sym_2855).symm
  have a1 := (aux_sym_9629 X).aux_lem_28145 fr.symm
  have a2 := h.symm.aux_lem_28145 fr.symm
  have a3 := h.aux_lem_28145 fr.symm
  have aux_sym_6438 := (aux_sym_9629 Y).aux_lem_28145 fr.symm
  have aux_sym_8407 := h.aux_lem_28145 fr
  have aux_sym_6691 := (aux_sym_9629 Y).aux_lem_28145 fr
  have t := h.aux_decl_225 fr
  have t' := h.aux_decl_225 fr.symm
  rw [aux_sym_5591.aux_lem_29122 h_step_29963 h_step_25304 (P h_step_29963 a1.2.2.1) (P h_step_29963 a2.2.2.1) (P h_step_29963 a2.2.1) (P h_step_25304 a3.2.2.1) (P h_step_25304
    aux_sym_6438.2.2.1)
      (P h_step_25304 a3.2.1),
    aux_sym_5591.aux_lem_29122 h_step_29963 h_step_4920 (P h_step_29963 a1.2.2.1) (P h_step_29963 a2.1) (P h_step_29963 a2.2.2.2) (P h_step_4920 aux_sym_8407.1) (P h_step_4920 aux_sym_6691.2.2.1)
      (P h_step_4920 aux_sym_8407.2.2.2)]
  constructor <;> linarith [t.aux_sym_9571, t.fld_104, t'.fld_2963, t'.HH, t'.fld_1885, t'.HF, t.aux_sym_4364, t.fld_1269]

private theorem aux_lem_17329 (s : OnePoint (ZMod p)) : ∃ t, s ≠ t ∧ ∀ X : AuxNs112 a,
    X.V = X.F (zmodDef_275 s) ⊞₂ X.F (zmodDef_275 t) ∧ X.V' = X.H (auxDef_13650 t) ⊞₂ X.H (auxDef_13650 s) := by
  have i := (aux_lem_19858 (p := p) zero_ne_one).aux_lem_150
  have i' := (aux_lem_19858 (p := p) zero_ne_one).indep'
  induction s using OnePoint.rec with
  | infty => exact ⟨(0 : ZMod p), OnePoint.infty_ne_coe 0, fun X =>
      ⟨X.eq_of_submodule_lin_indep_lem_7 i ((submodule_zmod_lem_2 0).trans (by rw [Set.pair_comm])),
        (X.eq_of_submodule_lin_indep_lem_2 (aux_lem_23404 0) (aux_lem_23404 1) i' (submodule_zmod_lem 0)).trans (aux_sym_7494 _ _)⟩⟩
  | coe c => exact ⟨OnePoint.infty, OnePoint.coe_ne_infty c, fun X =>
      ⟨X.eq_of_submodule_lin_indep_lem_7 i (submodule_zmod_lem_2 c), X.eq_of_submodule_lin_indep_lem_2 (aux_lem_23404 0) (aux_lem_23404 1) i' (submodule_zmod_lem c)⟩⟩

theorem AuxNs415.aux_eq_lem_5563 (h : AuxNs415 X Y) (s t) [Decidable (s = t)] :
    aux_sym_6129 (X.aux_sym_9018 s) (Y.aux_sym_9018 t) = if s = t then aux_sym_1324 X Y / 2 else -aux_sym_1324 X Y / 2 := by
  rw [aux_sym_9018, aux_sym_9018, aux_sym_3973]
  split_ifs with hst
  · subst hst
    obtain ⟨t', ht', -⟩ := aux_lem_17329 (a := a) s
    rw [(h.aux_eq_lem_2594 (of_zmod_lem_259 ht')).1]
    push_cast
    ring
  · rw [(h.aux_eq_lem_2594 (of_zmod_lem_259 hst)).2]
    push_cast
    ring

theorem AuxNs415.aux_lem_26387 (h : AuxNs415 X Y) {s t} (hst : s ≠ t) :
    aux_sym_6440.AuxNs5301 (Y.aux_sym_9018 s) (Y.aux_sym_9018 t) (X.aux_sym_9018 s) ∧ aux_sym_6440.AuxNs5301 (Y.aux_sym_9018 s) (Y.aux_sym_9018 t) (X.aux_sym_9018 t) := by
  classical
  have o := Y.aux_lem_15396 hst
  refine ⟨(o.aux_sym_6701 _).2 ?_, (o.aux_sym_6701 _).2 ?_⟩ <;> rw [h.aux_eq_lem_5563, h.aux_eq_lem_5563] <;>
    simp [hst, Ne.symm hst] <;> ring

theorem AuxNs415.aux_lem_11901 (h : AuxNs415 X Y) (s) : aux_sym_6440.AuxNs5301 Y.V Y.V' (X.aux_sym_9018 s) ∧
    aux_sym_6440.AuxNs5301 Y.V Y.V' (X.F (zmodDef_275 s)) ∧ aux_sym_6440.AuxNs5301 Y.V Y.V' (X.H (auxDef_13650 s)) := by
  obtain ⟨t, hst, hV⟩ := aux_lem_17329 (a := a) s
  have fr := of_zmod_lem_259 hst
  have k := h.aux_lem_28145 fr
  have k' := h.aux_lem_28145 fr.symm
  obtain ⟨o, ok⟩ := aux_lem_16125 Y fr
  rw [(hV Y).1, (hV Y).2]
  have h_step_28570 := ok _ k.1 k'.2.2.1
  have aux_sym_1369 := ok _ k.2.2.2 k'.2.1
  exact ⟨o.aux_sym_5039 (o.aux_lem_29127 h_step_28570 aux_sym_1369) _, h_step_28570, aux_sym_1369⟩

private theorem nnreal_eq_lem_29 (x : M.F) : (1 / 2 : ℝ≥0) • (x ⊞₂ x) = x := by
  have e := aux_sym_2792 (1 : ℝ≥0) 1 x
  rw [one_smul] at e
  rw [e, smul_smul]
  norm_num

theorem nnreal_eq_lem_35 (X : AuxNs112 a) (s) : X.aux_sym_9018 s ⊞₂ (1 / 2 : ℝ≥0) • X.V = X.F (zmodDef_275 s) ∧
    X.aux_sym_9018 s ⊞₂ (1 / 2 : ℝ≥0) • X.V' = X.H (auxDef_13650 s) := by
  obtain ⟨t, hst, hV⟩ := aux_lem_17329 (a := a) s
  have fr := of_zmod_lem_259 hst
  have k := (aux_sym_9629 X).aux_lem_28145 fr
  have k' := (aux_sym_9629 X).aux_lem_28145 fr.symm
  have o := X.aux_sym_1109 fr.aux_sym_4056 fr.aux_sym_2855
  have o' := (X.aux_sym_1109 fr.aux_sym_2722 fr.aux_sym_690).symm
  rw [(hV X).1, (hV X).2, aux_sym_9018, ← aux_sym_7451, ← aux_sym_7451,
    aux_sym_5591.aux_eq_lem_14498 o' (o'.aux_sym_187 k'.2.2.1.symm) (o'.aux_sym_187 k'.2.2.1.symm), aux_sym_7494 (X.F _) (X.H _),
    aux_sym_7494 (X.H (auxDef_13650 t)), aux_sym_5591.aux_eq_lem_14498 o (o.aux_sym_187 k.2.2.2) (o.aux_sym_187 k.2.2.2), nnreal_eq_lem_29,
    nnreal_eq_lem_29]
  exact ⟨rfl, rfl⟩

theorem Eqv.aux_sym_9018 (h : Eqv X Y) (s) : X.aux_sym_9018 s = Y.aux_sym_9018 s := by
  rw [AuxNs112.aux_sym_9018, AuxNs112.aux_sym_9018, h.F (ne_zero_of_zmod_lem_21 s), h.H (of_zmod_lem_49 s)]

private theorem eq_of_nnreal_lem_300 (g : AuxNs6406 p) (t : ℝ≥0) (x : M.F) : a.aux_sym_4638 g (t • x) = t • a.aux_sym_4638 g x :=
  aux_sym_10195 _ _ t x

private theorem zmod_nnreal_eq_lem (X : AuxNs112 a) (m : ℕ) :
    a.aux_sym_4638 (primeDef_163 p 1 (m + 1)) (X.aux_sym_9018 (0 : ZMod p)) = (1 / 2 : ℝ≥0) • (X.h (m + 1) ⊞₂ X.f 0) ∧
      a.aux_sym_4638 (primeDef_163 p 1 (m + 1)) (X.aux_sym_9018 OnePoint.infty) = (1 / 2 : ℝ≥0) • (X.f (m + 1) ⊞₂ X.h 0) :=
        by
  have s0 : (primeDef_163 p 1 (m + 1)).1 (e p 0) = e p 0 := by
    simp [primeDef_163, aux_sym_4116, e, Equiv.swap_apply_of_ne_of_ne zero_ne_one (Nat.succ_ne_zero m).symm]
  have s1 : (primeDef_163 p 1 (m + 1)).1 (e p 1) = e p (m + 1) := by simp [primeDef_163, aux_sym_4116, e]
  have t0 : aux_decl_593 (primeDef_163 p 1 (m + 1)) (finsuppDef_53 p 0) = finsuppDef_53 p 0 := by
    ext v
    simp [primeDef_163, aux_sym_4116, finsuppDef_53, Finsupp.single_apply, Equiv.swap_apply_eq_iff,
      Equiv.swap_apply_of_ne_of_ne zero_ne_one (Nat.succ_ne_zero m).symm]
  have t1 : aux_decl_593 (primeDef_163 p 1 (m + 1)) (finsuppDef_53 p 1) = finsuppDef_53 p (m + 1) := by
    ext v
    simp [primeDef_163, aux_sym_4116, finsuppDef_53, Finsupp.single_apply, Equiv.swap_apply_eq_iff]
  have v0 : X.F (zmodDef_275 ((0 : ZMod p) : OnePoint (ZMod p))) = X.f 0 := by simp [zmodDef_275]
  have aux_sym_1305 : X.H (auxDef_13650 ((0 : ZMod p) : OnePoint (ZMod p))) = X.h 1 := by
    rw [show auxDef_13650 ((0 : ZMod p) : OnePoint (ZMod p)) = (-1 : ZMod p) • finsuppDef_53 p 1 by simp [auxDef_13650]]
    exact X.aux_sym_6056 _ _ (neg_ne_zero.mpr one_ne_zero)
  have aux_sym_6371 : X.F (zmodDef_275 (OnePoint.infty : OnePoint (ZMod p))) = X.f 1 := rfl
  have aux_sym_4494 : X.H (auxDef_13650 (OnePoint.infty : OnePoint (ZMod p))) = X.h 0 := rfl
  refine ⟨?_, ?_⟩
  · rw [aux_sym_9018, eq_of_nnreal_lem_300, aux_eq_lem_15705, v0, aux_sym_1305, aux_eq_lem_13964, aux_eq_lem_9759, s0, t1, aux_sym_7494]
  · rw [aux_sym_9018, eq_of_nnreal_lem_300, aux_eq_lem_15705, aux_sym_6371, aux_sym_4494, aux_eq_lem_13964, aux_eq_lem_9759, s1, t0]

theorem zmod_tendsto_lem_2 (X : AuxNs112 a) (n : ℕ) :
    Tendsto (auxDef_12919 fun l => a.aux_sym_4638 (primeDef_163 p 1 (l + n + 1)) (X.aux_sym_9018 (0 : ZMod p))) atTop
      (𝓝 ((1 / 2 : ℝ≥0) • X.f 0)) ∧
    Tendsto (auxDef_12919 fun l => a.aux_sym_4638 (primeDef_163 p 1 (l + n + 1)) (X.aux_sym_9018 OnePoint.infty)) atTop
      (𝓝 ((1 / 2 : ℝ≥0) • X.h 0)) := by
  let ι : ℕ ↪ ℕ := ⟨fun l => l + n + 1, fun i j h => by simpa using h⟩
  have aux_sym_8036 : ∀ l, ι l ≠ 0 := fun l => Nat.succ_ne_zero _
  simp only [zmod_nnreal_eq_lem]
  have b := aux_eq_lem_14674 X ι
  exact ⟨tendsto_nhds_of_nnreal_lem_13 X.aux_sym_2786 (fun i => X.aux_sym_2786.aux_sym_187 ((aux_sym_9629 X).of_zmod_lem_146 (aux_lem_23404 0)
    (aux_ne_zero_lem_1007 0)
      (aux_lem_23404 _) (.inl (aux_lem_19858 (aux_sym_8036 i)).eq₁))) (fun k => (b k).2) _,
    tendsto_nhds_of_nnreal_lem_13 X.aux_sym_2786.symm (fun i => X.aux_sym_2786.symm.aux_sym_187 ((aux_sym_9629 X).of_zmod_lem_89 (aux_lem_23404
      0)
      (aux_ne_zero_lem_1007 0) (aux_ne_zero_lem_5 _) (.inl (aux_lem_19858 (aux_sym_8036 i).symm).eq₁)).symm) (fun k => (b k).1) _⟩

end AuxNs112

end aux_sym_4249.aux_sym_1256
