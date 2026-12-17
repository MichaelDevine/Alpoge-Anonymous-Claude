module

public import Proofs.Measure.MeasureTendstoEventually9
public import Proofs.Measure.MeasureMatrixDet7
import Proofs.Submodule.DetSubmoduleLinIndepEq
import Proofs.Topology.TendstoNhdsFilter11
import Proofs.General.NnrealEq4
import Proofs.General.NnrealEq2
import Proofs.Measure.MeasurableMeasureIntegrableEq11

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
def aux_sym_9018 (X : AuxNs112 a) (s : OnePoint (ZMod p)) : M.F := (1 / 2 : ℝ≥0) • (X.F (zmodDef_275 s) ⊞₂ X.H (auxDef_13650 s))
abbrev aux_sym_1324 (X Y : AuxNs112 a) : ℝ := aux_sym_6129 (X.f 0) (Y.f 0)
def V (X : AuxNs112 a) : M.F := X.f 0 ⊞₂ X.f 1
def V' (X : AuxNs112 a) : M.F := X.h 0 ⊞₂ X.h 1
variable {X Y Z : AuxNs112 a}

section AuxNs4456
open AuxNs5046
variable {u v : auxDef_270 p} {φ ψ : AuxNs781 p}
private theorem aux_eq_lem_13964 (X : AuxNs112 a) (g : AuxNs6406 p) (i : ℕ) : a.aux_sym_4638 g (X.f i) = X.F (g.1 (e p i)) :=
  X.fld_196 g _ (aux_ne_zero_lem_5 i)
private theorem aux_eq_lem_9759 (X : AuxNs112 a) (g : AuxNs6406 p) (i : ℕ) : a.aux_sym_4638 g (X.h i) = X.H (aux_decl_593 g (finsuppDef_53 p i)) :=
  X.fld_2958 g _ (aux_lem_23404 i)
private structure AuxNs3684 (a : AuxStruct247 (AuxNs6406 p) M) (g : AuxNs6406 p) (u v : auxDef_270 p) (φ ψ : AuxNs781 p) : Prop where
  f₀ : ∀ X : AuxNs112 a, X.F u = a.aux_sym_4638 g (X.f 0)
  f₁ : ∀ X : AuxNs112 a, X.F v = a.aux_sym_4638 g (X.f 1)
  h₀ : ∀ X : AuxNs112 a, X.H φ = a.aux_sym_4638 g (X.h 0)
  h₁ : ∀ X : AuxNs112 a, X.H ψ = a.aux_sym_4638 g (X.h 1)
private theorem aux_lem_10226 (a : AuxStruct247 (AuxNs6406 p) M) (h : aux_sym_2504 u v φ ψ) : ∃ g, AuxNs3684 a g u v φ ψ := by
  have normed : aux_sym_2504 u v ((φ u)⁻¹ • φ) ((ψ v)⁻¹ • ψ) :=
    ⟨h.aux_sym_4056.smul (inv_ne_zero h.aux_sym_2855), h.aux_sym_2722.smul (inv_ne_zero h.aux_sym_690), by simp [h.aux_sym_2855], by simp [h.aux_sym_690],
      by simp [h.eq₁], by simp [h.eq₂]⟩
  obtain ⟨g, e₀, e₁, s₀, s₁⟩ := normed.aux_eq_lem_2953 (by simp [h.aux_sym_2855]) (by simp [h.aux_sym_690])
  exact ⟨g, fun X => by rw [aux_eq_lem_13964, e₀], fun X => by rw [aux_eq_lem_13964, e₁],
    fun X => by rw [aux_eq_lem_9759, s₀, X.aux_sym_6056 _ _ (inv_ne_zero h.aux_sym_2855)],
    fun X => by rw [aux_eq_lem_9759, s₁, X.aux_sym_6056 _ _ (inv_ne_zero h.aux_sym_690)]⟩
private theorem aux_eq_lem_3255 (g : AuxNs6406 p) (x y : M.F) : aux_sym_6129 (a.aux_sym_4638 g x) (a.aux_sym_4638 g y) = aux_sym_6129 x y := aux_eq_lem_5471 _ _ x y
private theorem aux_lem_6322 (g : AuxNs6406 p) {x y z : M.F} (h : aux_sym_6440.AuxNs5301 x y z) :
    aux_sym_6440.AuxNs5301 (a.aux_sym_4638 g x) (a.aux_sym_4638 g y) (a.aux_sym_4638 g z) := (aux_lem_13510 _ _).2 h
private theorem aux_eq_lem_4335 (a : AuxStruct247 (AuxNs6406 p) M) (hu : u ≠ 0) : ∃ g, ∀ X : AuxNs112 a, X.F u = a.aux_sym_4638 g (X.f 0) := by
  obtain ⟨_, _, _, fr⟩ := aux_exists_lem_345 hu
  exact (aux_lem_10226 a fr).imp fun _ m => m.f₀
private theorem aux_eq_lem_12560 (a : AuxStruct247 (AuxNs6406 p) M) (hφ : AuxNs5229 p φ) :
    ∃ g, ∀ X : AuxNs112 a, X.H φ = a.aux_sym_4638 g (X.h 0) := by
  obtain ⟨_, _, _, fr⟩ := aux_exists_lem_538 hφ
  exact (aux_lem_10226 a fr).imp fun _ m => m.h₀
private theorem aux_eq_lem_15543 (a : AuxStruct247 (AuxNs6406 p) M) (hφ : AuxNs5229 p φ) (h : φ u ≠ 0) :
    ∃ g, ∀ X : AuxNs112 a, X.F u = a.aux_sym_4638 g (X.f 0) ∧ X.H φ = a.aux_sym_4638 g (X.h 0) := by
  obtain ⟨_, _, fr⟩ := aux_exists_lem_145 hφ h
  exact (aux_lem_10226 a fr).imp fun _ m X => ⟨m.f₀ X, m.h₀ X⟩
end AuxNs4456
open AuxNs5046

theorem Eqv.F (h : Eqv X Y) {d} (hd : d ≠ 0) : X.F d = Y.F d := by
  obtain ⟨g, m⟩ := aux_eq_lem_4335 a hd
  rw [m, m, h.1]
theorem Eqv.H (h : Eqv X Y) {φ} (hφ : AuxNs5229 p φ) : X.H φ = Y.H φ := by
  obtain ⟨g, m⟩ := aux_eq_lem_12560 a hφ
  rw [m, m, h.2]
theorem aux_sym_1109 (X : AuxNs112 a) {d φ} (hφ : AuxNs5229 p φ) (h : φ d ≠ 0) : aux_sym_6440.aux_sym_9799 (X.F d) (X.H φ) := by
  obtain ⟨g, m⟩ := aux_eq_lem_15543 a hφ h
  rw [(m X).1, (m X).2]
  exact (aux_lem_8935 _ _).2 X.aux_sym_2786
theorem aux_eq_zero_lem_665 (X : AuxNs112 a) {d} (hd : d ≠ 0) : (X.F d).aux_sym_181 = 0 := by
  obtain ⟨g, m⟩ := aux_eq_lem_4335 a hd
  rw [m]
  exact (aux_eq_lem_761 _ _ _).trans X.mean
theorem aux_lem_19306 (X : AuxNs112 a) {φ} (hφ : AuxNs5229 p φ) : (X.H φ).aux_sym_181 = 0 := by
  obtain ⟨d, hd⟩ := aux_ne_zero_lem_250 hφ
  rw [(X.aux_sym_1109 hφ hd).aux_sym_181, X.aux_eq_zero_lem_665 fun e => hd (by simp [e]), neg_zero]
theorem aux_sym_2657 (X : AuxNs112 a) {d} (hd : d ≠ 0) : aux_sym_2804 (X.F d) = aux_sym_2804 (X.f 0) := by
  obtain ⟨g, m⟩ := aux_eq_lem_4335 a hd
  rw [m]
  exact aux_eq_lem_7493 _ _ _
theorem aux_eq_lem_15784 (X : AuxNs112 a) {φ} (hφ : AuxNs5229 p φ) : aux_sym_2804 (X.H φ) = aux_sym_2804 (X.f 0) := by
  obtain ⟨d, hd⟩ := aux_ne_zero_lem_250 hφ
  rw [(X.aux_sym_1109 hφ hd).aux_sym_4301, X.aux_sym_2657 fun e => hd (by simp [e])]

private theorem aux_exists_lem_546 (a : AuxStruct247 (AuxNs6406 p) M) : ∃ g, AuxNs3684 a g (e p 1) (e p 0) (finsuppDef_53 p 1) (finsuppDef_53 p 0) :=
  aux_lem_10226 a (aux_lem_19858 one_ne_zero)
private theorem aux_eq_zero_lem_780 (X : AuxNs112 a) : aux_sym_6129 (X.f 1) (X.h 0) = 0 := by
  obtain ⟨g, m⟩ := aux_exists_lem_546 a
  rw [f, h, m.f₀, m.h₁, aux_eq_lem_3255, X.fld_2261]
theorem aux_sym_9629 (X : AuxNs112 a) : AuxNs415 X X :=
  ⟨X.aux_sym_2786.aux_sym_5519, X.aux_sym_2786.aux_lem_6816,
    (X.aux_sym_2786.aux_sym_6701 _).2 (by rw [aux_sym_876 _ (X.F _), X.aux_sym_4337, X.aux_eq_zero_lem_780, add_zero]),
    (X.aux_sym_2786.aux_sym_6701 _).2 (by rw [aux_sym_876 _ (X.F _), X.fld_2261, aux_sym_876, X.fld_1046, add_zero])⟩
private theorem AuxNs415.aux_lem_28145 (h : AuxNs415 X Y) {u v φ ψ} (fr : aux_sym_2504 u v φ ψ) :
    aux_sym_6440.AuxNs5301 (Y.F u) (Y.H φ) (X.F u) ∧ aux_sym_6440.AuxNs5301 (Y.F u) (Y.H φ) (X.H φ) ∧
      aux_sym_6440.AuxNs5301 (Y.F u) (Y.H φ) (X.F v) ∧ aux_sym_6440.AuxNs5301 (Y.F u) (Y.H φ) (X.H ψ) := by
  obtain ⟨g, m⟩ := aux_lem_10226 a fr
  simp only [m.f₀, m.f₁, m.h₀, m.h₁]
  exact ⟨aux_lem_6322 g h.1, aux_lem_6322 g h.2.1, aux_lem_6322 g h.2.2.1, aux_lem_6322 g h.2.2.2⟩
theorem AuxNs415.symm (h : AuxNs415 X Y) : AuxNs415 Y X := by
  have aux_sym_3679 := aux_lem_12258 X.aux_sym_2786 Y.aux_sym_2786 h.1 h.2.1
  have aux_sym_6942 := h.aux_lem_28145 (aux_lem_19858 one_ne_zero)
  have aux_sym_3399 := aux_lem_12258 X.aux_sym_2786 (Y.aux_sym_1109 (aux_lem_23404 1) (by simp)) aux_sym_6942.2.2.1 aux_sym_6942.2.2.2
  exact ⟨aux_sym_3679.1, aux_sym_3679.2, aux_sym_3399.1, aux_sym_3399.2⟩
theorem AuxNs415.congr {X' Y'} (h : AuxNs415 X Y) (hX : Eqv X X') (hY : Eqv Y Y') : AuxNs415 X' Y' := by
  have f₁ : X.f 1 = X'.f 1 := hX.F (aux_ne_zero_lem_5 1)
  have h₁ : X.h 1 = X'.h 1 := hX.H (aux_lem_23404 1)
  rw [AuxNs415, auxDef_9106, auxDef_9106, auxDef_9106, auxDef_9106, ← hX.1, ← hX.2, ← hY.1, ← hY.2, ← f₁, ← h₁]
  exact h
theorem AuxNs415.of_zmod_lem_89 (h : AuxNs415 X Y) {d φ v} (hφ : AuxNs5229 p φ) (hd : φ d ≠ 0) (aux_sym_6589 : v ≠ 0)
    (hf : φ v = 0 ∨ ∃ c : ZMod p, v = c • d) : aux_sym_6440.AuxNs5301 (Y.F d) (Y.H φ) (X.F v) := by
  obtain hf | ⟨c, rfl⟩ := hf
  · obtain ⟨_, fr⟩ := aux_exists_lem_112 hφ hd aux_sym_6589 hf
    exact (h.aux_lem_28145 fr).2.2.1
  · obtain ⟨_, _, fr⟩ := aux_exists_lem_145 hφ hd
    rw [X.aux_sym_3689 c d (left_ne_zero_of_smul aux_sym_6589)]
    exact (h.aux_lem_28145 fr).1
theorem AuxNs415.of_zmod_lem_146 (h : AuxNs415 X Y) {d φ ψ} (hφ : AuxNs5229 p φ) (hd : φ d ≠ 0) (hψ : AuxNs5229 p ψ)
    (hf : ψ d = 0 ∨ ∃ c : ZMod p, ψ = c • φ) : aux_sym_6440.AuxNs5301 (Y.F d) (Y.H φ) (X.H ψ) := by
  obtain hf | ⟨c, rfl⟩ := hf
  · obtain ⟨_, fr⟩ := aux_exists_lem_335 hφ hd hψ hf
    exact (h.aux_lem_28145 fr).2.2.2
  · obtain ⟨_, _, fr⟩ := aux_exists_lem_145 hφ hd
    rw [X.aux_sym_6056 c φ (left_ne_zero_of_smul hψ.1)]
    exact (h.aux_lem_28145 fr).2.1
theorem aux_eq_lem_14674 (X : AuxNs112 a) (ι : ℕ ↪ ℕ) (n) :
    aux_sym_2804 (auxDef_2712 (fun i => X.f (ι i)) n) ^ 2 = aux_sym_2804 (X.f 0) ^ 2 * n ∧
      aux_sym_2804 (auxDef_2712 (fun i => X.h (ι i)) n) ^ 2 = aux_sym_2804 (X.f 0) ^ 2 * n := by
  have aux_sym_2786 : ∀ i, aux_sym_6440.aux_sym_9799 (X.f (ι i)) (X.h (ι i)) := fun i => X.aux_sym_1109 (aux_lem_23404 _) (by simp)
  have fr : ∀ {i k}, i < k → aux_sym_2504 (e p (ι k)) (e p (ι i)) (finsuppDef_53 p (ι k)) (finsuppDef_53 p (ι i)) :=
    fun hik => aux_lem_19858 (ι.injective.ne hik.ne')
  refine ⟨aux_eq_lem_13112 aux_sym_2786 (fun i => X.aux_sym_2657 (aux_ne_zero_lem_5 _)) (fun i k hik => ?_) n,
    aux_eq_lem_13112 (fun i => (aux_sym_2786 i).symm) (fun i => X.aux_eq_lem_15784 (aux_lem_23404 _)) (fun i k hik => ?_) n⟩
  · obtain ⟨g, m⟩ := aux_lem_10226 a (fr hik)
    exact ⟨(aux_sym_2786 k).aux_sym_187 (X.aux_sym_9629.aux_lem_28145 (fr hik)).2.2.1, by rw [f, f, m.f₀, m.f₁, aux_eq_lem_3255, X.aux_sym_4337]⟩
  · obtain ⟨g, m⟩ := aux_lem_10226 a (fr hik)
    exact ⟨((aux_sym_2786 k).aux_sym_187 (X.aux_sym_9629.aux_lem_28145 (fr hik)).2.2.2).symm, by rw [h, h, m.h₀, m.h₁, aux_eq_lem_3255, X.fld_1046]⟩

private theorem aux_le_lem_9210 (X Y : AuxNs112 a) : (aux_sym_6129 (X.f 1) (Y.f 0) ≤ 0 ∧ aux_sym_6129 (X.f 1) (Y.h 0) ≤ 0) ∧
    aux_sym_6129 (X.h 1) (Y.f 0) ≤ 0 ∧ aux_sym_6129 (X.h 1) (Y.h 0) ≤ 0 := by
  choose g m using fun i : ℕ => aux_lem_10226 a (aux_lem_19858 (p := p) (Nat.succ_ne_zero i).symm)
  have lines := fun n => (X.aux_eq_lem_14674 auxDef_5722 n).1.le
  have hyps := fun n => (X.aux_eq_lem_14674 auxDef_5722 n).2.le
  refine ⟨⟨aux_le_lem_6727 (ξ := Y.f 0) lines fun i => ?_, aux_le_lem_6727 (ξ := Y.h 0) lines fun i => ?_⟩,
    aux_le_lem_6727 (ξ := Y.f 0) hyps fun i => ?_, aux_le_lem_6727 (ξ := Y.h 0) hyps fun i => ?_⟩
  · rw [← aux_eq_lem_3255 (g i), ← (m i).f₁, ← (m i).f₀]; rfl
  · rw [← aux_eq_lem_3255 (g i), ← (m i).f₁, ← (m i).h₀]; rfl
  · rw [← aux_eq_lem_3255 (g i), ← (m i).h₁, ← (m i).f₀]; rfl
  · rw [← aux_eq_lem_3255 (g i), ← (m i).h₁, ← (m i).h₀]; rfl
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
  obtain ⟨g, m⟩ := aux_lem_10226 a fr
  obtain ⟨⟨n₁, n₂⟩, n₃, n₄⟩ := aux_le_lem_9210 X Y
  have k₁ := (Y.aux_sym_2786.aux_sym_6701 _).1 h.1
  have k₂ := (Y.aux_sym_2786.aux_sym_6701 _).1 h.2.1
  have k₃ := (Y.aux_sym_2786.aux_sym_6701 _).1 h.2.2.1
  have k₄ := (Y.aux_sym_2786.aux_sym_6701 _).1 h.2.2.2
  have h_step_22847 := (X.aux_sym_2786.aux_sym_6701 _).1 h.symm.1
  rw [aux_sym_876 _ (X.F _), aux_sym_876 _ (X.H _)] at h_step_22847
  constructor <;> simp only [m.f₀, m.f₁, m.h₀, m.h₁, aux_eq_lem_3255] <;> linarith
theorem AuxNs415.aux_eq_lem_7142 (h : AuxNs415 X Y) {d} (hd : d ≠ 0) : aux_sym_6129 (X.F d) (Y.F d) = aux_sym_1324 X Y := by
  obtain ⟨_, _, _, fr⟩ := aux_exists_lem_345 hd
  exact (h.aux_decl_225 fr).aux_sym_9571
theorem AuxNs415.aux_eq_lem_5502 (h : AuxNs415 X Y) {φ} (hφ : AuxNs5229 p φ) : aux_sym_6129 (X.H φ) (Y.H φ) = aux_sym_1324 X Y := by
  obtain ⟨_, _, _, fr⟩ := aux_exists_lem_538 hφ
  exact (h.aux_decl_225 fr).HH
theorem AuxNs415.aux_lem_32212 (h : AuxNs415 X Y) {d φ} (hφ : AuxNs5229 p φ) (hd : d ≠ 0) :
    aux_sym_6129 (X.F d) (Y.H φ) = if φ d = 0 then 0 else -aux_sym_1324 X Y := by
  split_ifs with h₀
  · obtain ⟨_, _, fr⟩ := aux_exists_lem_336 hφ hd h₀
    exact (h.aux_decl_225 fr).fld_2963
  · obtain ⟨_, _, fr⟩ := aux_exists_lem_145 hφ h₀
    exact (h.aux_decl_225 fr).aux_sym_4364
theorem AuxNs415.eq_zero_of_lin_indep_zmod_lem_3 (h : AuxNs415 X Y) {u v} (huv : LinearIndependent (ZMod p) ![u, v]) :
    aux_sym_6129 (X.F u) (Y.F v) = 0 := by
  obtain ⟨_, _, fr, -⟩ := eq_of_lin_indep_zmod_lem_11 huv
  exact (h.aux_decl_225 fr.symm).fld_1885
theorem AuxNs415.eq_zero_of_lin_indep_zmod_lem_2 (h : AuxNs415 X Y) {φ ψ} (hφ : AuxNs5229 p φ) (hψ : AuxNs5229 p ψ)
    (huv : LinearIndependent (ZMod p) ![φ, ψ]) : aux_sym_6129 (X.H φ) (Y.H ψ) = 0 := by
  obtain ⟨_, _, fr, -⟩ := eq_of_lin_indep_zmod_lem hφ hψ huv
  exact (h.aux_decl_225 fr.symm).fld_1269
private theorem aux_eq_lem_15705 (g : AuxNs6406 p) (x y : M.F) : a.aux_sym_4638 g (x ⊞₂ y) = a.aux_sym_4638 g x ⊞₂ a.aux_sym_4638 g y := aux_sym_1736 _ _ x y
theorem eq_of_submodule_lin_indep_lem_7 (X : AuxNs112 a) {u v u' v'} (h : LinearIndependent (ZMod p) ![u, v])
    (hs : Submodule.span (ZMod p) {u, v} = Submodule.span (ZMod p) {u', v'}) :
    X.F u ⊞₂ X.F v = X.F u' ⊞₂ X.F v' := by
  refine aux_lem_20234 (P := ⊤) (B := fun u v => X.F u ⊞₂ X.F v) (fun _ _ => aux_sym_7494 _ _)
    (fun c u v hc => by rw [X.aux_sym_3689 c u hc]) (fun u _ v _ huv => ?_) trivial trivial h hs
  obtain ⟨φ, ψ, fr, h₁, h₂⟩ := eq_of_lin_indep_zmod_lem_11 huv
  obtain ⟨g, rfl, rfl, -⟩ := fr.aux_eq_lem_2953 h₁ h₂
  have ne : e p 0 + e p 1 ≠ 0 := fun e => by simpa using congrArg (finsuppDef_53 p 0) e
  rw [← map_add, ← X.fld_196 g _ ne, ← aux_eq_lem_13964, ← aux_eq_lem_13964, ← aux_eq_lem_15705, ← aux_eq_lem_15705, X.aux_sym_4246]
theorem eq_of_submodule_lin_indep_lem_2 (X : AuxNs112 a) {u v u' v'} (hu : AuxNs5229 p u) (aux_sym_6589 : AuxNs5229 p v)
    (h : LinearIndependent (ZMod p) ![u, v])
    (hs : Submodule.span (ZMod p) {u, v} = Submodule.span (ZMod p) {u', v'}) :
    X.H u ⊞₂ X.H v = X.H u' ⊞₂ X.H v' := by
  refine aux_lem_20234 (P := submoduleLinearMapZmodDef p) (B := fun u v => X.H u ⊞₂ X.H v) (fun _ _ => aux_sym_7494 _ _)
    (fun c u v hc => by rw [X.aux_sym_6056 c u hc]) (fun φ hφ ψ hψ huv => ?_) hu.2 aux_sym_6589.2 h hs
  obtain ⟨u, v, fr, h₁, h₂⟩ := eq_of_lin_indep_zmod_lem ⟨huv.ne_zero 0, hφ⟩ ⟨huv.ne_zero 1, hψ⟩ huv
  obtain ⟨g, -, -, rfl, rfl⟩ := fr.aux_eq_lem_2953 h₁ h₂
  have fin : AuxNs5229 p (finsuppDef_53 p 0 + finsuppDef_53 p 1) := ⟨fun e => by simpa using LinearMap.congr_fun e (aux_sym_1256.e p 0),
    (submoduleLinearMapZmodDef p).add_mem (aux_lem_23404 0).2 (aux_lem_23404 1).2⟩
  rw [← LinearMap.add_comp, ← X.fld_2958 g _ fin, ← aux_eq_lem_9759, ← aux_eq_lem_9759, ← aux_eq_lem_15705, ← aux_eq_lem_15705, X.fld_2887]
private theorem aux_lem_16125 (X : AuxNs112 a) {u v φ ψ} (fr : aux_sym_2504 u v φ ψ) :
    aux_sym_6440.aux_sym_9799 (X.F u ⊞₂ X.F v) (X.H φ ⊞₂ X.H ψ) ∧ ∀ z, aux_sym_6440.AuxNs5301 (X.F u) (X.H φ) z → aux_sym_6440.AuxNs5301 (X.F v) (X.H ψ) z →
      aux_sym_6440.AuxNs5301 (X.F u ⊞₂ X.F v) (X.H φ ⊞₂ X.H ψ) z := by
  have o₁ := X.aux_sym_1109 fr.aux_sym_4056 fr.aux_sym_2855
  have o₂ := X.aux_sym_1109 fr.aux_sym_2722 fr.aux_sym_690
  obtain ⟨k₁, k₂⟩ := (X.aux_sym_9629.aux_lem_28145 fr.symm).2.2
  exact ⟨o₂.box o₁ k₁ k₂, fun z h₁ h₂ => o₂.aux_lem_9525 o₁ k₁ k₂ h₂ h₁⟩
theorem aux_lem_27520 (X : AuxNs112 a) : aux_sym_6440.aux_sym_9799 X.V X.V' := (X.aux_lem_16125 (aux_lem_19858 zero_ne_one)).1
theorem aux_eq_zero_lem_1982 (X : AuxNs112 a) {χ : AuxNs781 p} (hχ : χ = 0 ∨ AuxNs5229 p χ) {S : M.Sub Unit}
    (h : ∀ v ψ, χ v = 0 → AuxNs5229 p ψ → ψ v ≠ 0 → aux_sym_6440.AuxNs6352 (X.F v) (X.H ψ) S) {v ψ} (aux_sym_6589 : χ v = 0)
    (hψ : AuxNs5229 p ψ) (h' : ψ v ≠ 0) : aux_sym_6129 (aux_sym_6440.aux_sym_294 S) (X.F v) = 0 ∧ aux_sym_6129 (aux_sym_6440.aux_sym_294 S) (X.H ψ) = 0 := by
  obtain ⟨N, hN⟩ := aux_lem_3416 hχ hψ h'
  have aux_sym_3399 : ∀ i, aux_sym_6129 (aux_sym_6440.aux_sym_294 S) (X.f (i + N)) = aux_sym_6129 (aux_sym_6440.aux_sym_294 S) (X.F v) ∧
      aux_sym_6129 (aux_sym_6440.aux_sym_294 S) (X.h (i + N)) = -aux_sym_6129 (aux_sym_6440.aux_sym_294 S) (X.F v) := fun i => by
    obtain ⟨hn, ψ', fin, n₁, n₂⟩ := hN (i + N) (Nat.le_add_left N i)
    have k₁ : _ + _ = _ := h v ψ' aux_sym_6589 fin n₁
    have k₂ : _ + _ = _ := h _ ψ' hn fin n₂
    have k₃ : _ + _ = _ := h _ _ hn (aux_lem_23404 (i + N)) (by simp)
    constructor <;> linarith
  have le := aux_le_lem_6727 (ξ := aux_sym_6440.aux_sym_294 S) (fun n => (X.aux_eq_lem_14674 (addRightEmbedding N) n).1.le)
    fun i => ((aux_sym_876 _ _).trans (aux_sym_3399 i).1).ge
  have ge := aux_le_lem_6727 (ξ := aux_sym_6440.aux_sym_294 S) (fun n => (X.aux_eq_lem_14674 (addRightEmbedding N) n).2.le)
    fun i => ((aux_sym_876 _ _).trans (aux_sym_3399 i).2).ge
  have k : _ + _ = _ := h v ψ aux_sym_6589 hψ h'
  constructor <;> linarith

theorem aux_lem_15396 (X : AuxNs112 a) {s t} (h : s ≠ t) : aux_sym_6440.aux_sym_9799 (X.aux_sym_9018 s) (X.aux_sym_9018 t) := by
  have fr := of_zmod_lem_259 h
  obtain ⟨k₁, k₂⟩ := (X.aux_sym_9629.aux_lem_28145 fr.symm).2.2
  have := (X.aux_sym_1109 fr.aux_sym_2722 fr.aux_sym_690).symm.box (X.aux_sym_1109 fr.aux_sym_4056 fr.aux_sym_2855) k₁.symm k₂.symm
  rw [aux_sym_7494 (X.H _)] at this
  exact this.smul _
private theorem AuxNs415.aux_eq_lem_2594 (h : AuxNs415 X Y) {u v φ ψ} (fr : aux_sym_2504 u v φ ψ) :
    aux_sym_6129 (X.F u ⊞₂ X.H ψ) (Y.F u ⊞₂ Y.H ψ) = 2 * aux_sym_1324 X Y ∧ aux_sym_6129 (X.F u ⊞₂ X.H ψ) (Y.F v ⊞₂ Y.H φ) = -(2 * aux_sym_1324 X Y) := by
  have h_step_29963 := X.aux_sym_1109 fr.aux_sym_2722 fr.aux_sym_690
  have h_step_36844 := Y.aux_sym_1109 fr.aux_sym_4056 fr.aux_sym_2855
  have h_step_12585 := Y.aux_sym_1109 fr.aux_sym_2722 fr.aux_sym_690
  have h_step_10036 := (h_step_29963.aux_sym_187 (X.aux_sym_9629.aux_lem_28145 fr.symm).2.2.1).symm
  obtain ⟨h_step_51147, h_step_22833, h_step_32691, h_step_19343⟩ := h.symm.aux_lem_28145 fr.symm
  have t := h.aux_decl_225 fr
  have t' := h.aux_decl_225 fr.symm
  constructor
  · rw [aux_sym_5591.aux_lem_29122 h_step_29963.symm h_step_12585.symm h_step_10036 (h_step_29963.aux_sym_187 h_step_32691).symm (h_step_29963.aux_sym_187 h_step_22833).symm
      (h_step_12585.aux_sym_187 (h.aux_lem_28145 fr.symm).2.2.1).symm (h_step_12585.aux_sym_187 (Y.aux_sym_9629.aux_lem_28145 fr.symm).2.2.1).symm
      (h_step_12585.aux_sym_187 (h.aux_lem_28145 fr.symm).2.1).symm, t.aux_sym_9571, t.fld_104, t'.fld_2963, t'.HH]
    ring
  · rw [aux_sym_5591.aux_lem_29122 h_step_29963.symm h_step_36844.symm h_step_10036 (h_step_29963.aux_sym_187 h_step_51147).symm (h_step_29963.aux_sym_187 h_step_19343).symm
      (h_step_36844.aux_sym_187 (h.aux_lem_28145 fr).1).symm (h_step_36844.aux_sym_187 (Y.aux_sym_9629.aux_lem_28145 fr).2.2.1).symm
      (h_step_36844.aux_sym_187 (h.aux_lem_28145 fr).2.2.2).symm, t'.fld_1885, t'.HF, t.aux_sym_4364, t.fld_1269]
    ring
private theorem aux_lem_17329 (s : OnePoint (ZMod p)) : ∃ t, s ≠ t ∧ ∀ X : AuxNs112 a,
    X.V = X.F (zmodDef_275 s) ⊞₂ X.F (zmodDef_275 t) ∧ X.V' = X.H (auxDef_13650 t) ⊞₂ X.H (auxDef_13650 s) := by
  have fr : aux_sym_2504 (e p 0) (e p 1) (finsuppDef_53 p 0) (finsuppDef_53 p 1) := aux_lem_19858 zero_ne_one
  have fin : ∀ (c : ZMod p) (X : AuxNs112 a), X.V = X.F (zmodDef_275 c) ⊞₂ X.F (zmodDef_275 OnePoint.infty) ∧
      X.V' = X.H (auxDef_13650 OnePoint.infty) ⊞₂ X.H (auxDef_13650 c) := fun c X =>
    ⟨X.eq_of_submodule_lin_indep_lem_7 fr.aux_lem_150 (submodule_zmod_lem_2 c), X.eq_of_submodule_lin_indep_lem_2 fr.aux_sym_4056 fr.aux_sym_2722 fr.indep' (submodule_zmod_lem c)⟩
  induction s using OnePoint.rec with
  | infty => exact ⟨_, OnePoint.infty_ne_coe 0, fun X =>
      ⟨(fin 0 X).1.trans (aux_sym_7494 _ _), (fin 0 X).2.trans (aux_sym_7494 _ _)⟩⟩
  | coe c => exact ⟨_, OnePoint.coe_ne_infty c, fin c⟩
theorem AuxNs415.aux_eq_lem_5563 (h : AuxNs415 X Y) (s t) [Decidable (s = t)] :
    aux_sym_6129 (X.aux_sym_9018 s) (Y.aux_sym_9018 t) = if s = t then aux_sym_1324 X Y / 2 else -aux_sym_1324 X Y / 2 := by
  rw [aux_sym_9018, aux_sym_9018, aux_sym_3973]
  split_ifs with hst
  · obtain ⟨t', ht', -⟩ := aux_lem_17329 (a := a) s
    rw [← hst, (h.aux_eq_lem_2594 (of_zmod_lem_259 ht')).1]
    push_cast
    ring
  · rw [(h.aux_eq_lem_2594 (of_zmod_lem_259 hst)).2]
    push_cast
    ring
theorem AuxNs415.aux_lem_26387 (h : AuxNs415 X Y) {s t} (hst : s ≠ t) :
    aux_sym_6440.AuxNs5301 (Y.aux_sym_9018 s) (Y.aux_sym_9018 t) (X.aux_sym_9018 s) ∧ aux_sym_6440.AuxNs5301 (Y.aux_sym_9018 s) (Y.aux_sym_9018 t) (X.aux_sym_9018 t) := by
  classical
  simp only [(Y.aux_lem_15396 hst).aux_sym_6701, h.aux_eq_lem_5563, hst, hst.symm, ↓reduceIte]
  constructor <;> ring
theorem AuxNs415.aux_lem_11901 (h : AuxNs415 X Y) (s) : aux_sym_6440.AuxNs5301 Y.V Y.V' (X.aux_sym_9018 s) ∧
    aux_sym_6440.AuxNs5301 Y.V Y.V' (X.F (zmodDef_275 s)) ∧ aux_sym_6440.AuxNs5301 Y.V Y.V' (X.H (auxDef_13650 s)) := by
  obtain ⟨t, hst, hV⟩ := aux_lem_17329 (a := a) s
  have fr := of_zmod_lem_259 hst
  have h_step_28570 := (Y.aux_lem_16125 fr).2 _ (h.aux_lem_28145 fr).1 (h.aux_lem_28145 fr.symm).2.2.1
  have aux_sym_1369 := (Y.aux_lem_16125 fr).2 _ (h.aux_lem_28145 fr).2.2.2 (h.aux_lem_28145 fr.symm).2.1
  rw [← (hV Y).1, ← (hV Y).2] at h_step_28570 aux_sym_1369
  exact ⟨Y.aux_lem_27520.aux_sym_5039 (Y.aux_lem_27520.aux_lem_29127 h_step_28570 aux_sym_1369) _, h_step_28570, aux_sym_1369⟩
private theorem nnreal_eq_lem_29 (x : M.F) : (1 / 2 : ℝ≥0) • (x ⊞₂ x) = x := by
  rw [aux_sym_7451, aux_sym_2792, add_halves, one_smul]
theorem nnreal_eq_lem_35 (X : AuxNs112 a) (s) : X.aux_sym_9018 s ⊞₂ (1 / 2 : ℝ≥0) • X.V = X.F (zmodDef_275 s) ∧
    X.aux_sym_9018 s ⊞₂ (1 / 2 : ℝ≥0) • X.V' = X.H (auxDef_13650 s) := by
  obtain ⟨t, hst, hV⟩ := aux_lem_17329 (a := a) s
  have fr := of_zmod_lem_259 hst
  have o₁ := X.aux_sym_1109 fr.aux_sym_4056 fr.aux_sym_2855
  have o₂ := X.aux_sym_1109 fr.aux_sym_2722 fr.aux_sym_690
  have k₁ := o₁.aux_sym_187 (X.aux_sym_9629.aux_lem_28145 fr).2.2.2
  have k₂ := (o₂.aux_sym_187 (X.aux_sym_9629.aux_lem_28145 fr.symm).2.2.1).symm
  constructor
  · rw [aux_sym_9018, ← aux_sym_7451, (hV X).1, aux_sym_5591.aux_eq_lem_14498 o₂.symm k₂ k₂, nnreal_eq_lem_29]
  · rw [aux_sym_9018, ← aux_sym_7451, (hV X).2, aux_sym_7494 (X.F _), aux_sym_7494 (X.H (auxDef_13650 t)), aux_sym_5591.aux_eq_lem_14498 o₁ k₁ k₁,
      nnreal_eq_lem_29]
theorem Eqv.aux_sym_9018 (h : Eqv X Y) (s) : X.aux_sym_9018 s = Y.aux_sym_9018 s := by
  rw [AuxNs112.aux_sym_9018, AuxNs112.aux_sym_9018, h.F (ne_zero_of_zmod_lem_21 s), h.H (of_zmod_lem_49 s)]
private theorem eq_of_nnreal_lem_300 (g : AuxNs6406 p) (t : ℝ≥0) (x : M.F) : a.aux_sym_4638 g (t • x) = t • a.aux_sym_4638 g x := aux_sym_10195 _ _ t x
private theorem zmod_nnreal_eq_lem (X : AuxNs112 a) {m : ℕ} (hm : m ≠ 0) :
    a.aux_sym_4638 (primeDef_163 p 1 m) (X.aux_sym_9018 (0 : ZMod p)) = (1 / 2 : ℝ≥0) • (X.h m ⊞₂ X.f 0) ∧
      a.aux_sym_4638 (primeDef_163 p 1 m) (X.aux_sym_9018 OnePoint.infty) = (1 / 2 : ℝ≥0) • (X.f m ⊞₂ X.h 0) := by
  have zero : X.aux_sym_9018 (0 : ZMod p) = (1 / 2 : ℝ≥0) • (X.h 1 ⊞₂ X.f 0) := by
    change _ • (X.F (e p 0 + (0 : ZMod p) • e p 1) ⊞₂ X.H ((0 : ZMod p) • finsuppDef_53 p 0 - finsuppDef_53 p 1)) = _
    rw [aux_sym_7494, zero_smul, zero_smul, add_zero, zero_sub, ← neg_one_smul (ZMod p),
      X.aux_sym_6056 _ _ (neg_ne_zero.2 one_ne_zero)]
  have infty : X.aux_sym_9018 OnePoint.infty = (1 / 2 : ℝ≥0) • (X.f 1 ⊞₂ X.h 0) := rfl
  simp only [zero, infty, eq_of_nnreal_lem_300, aux_eq_lem_15705, aux_eq_lem_13964, aux_eq_lem_9759, primeDef_163, aux_eq_lem_8944, aux_eq_lem_11173, Equiv.swap_apply_left,
    Equiv.swap_apply_of_ne_of_ne zero_ne_one hm.symm, and_self]
theorem zmod_tendsto_lem_2 (X : AuxNs112 a) (n : ℕ) :
    Tendsto (auxDef_12919 fun l => a.aux_sym_4638 (primeDef_163 p 1 (l + n + 1)) (X.aux_sym_9018 (0 : ZMod p))) atTop
      (𝓝 ((1 / 2 : ℝ≥0) • X.f 0)) ∧
    Tendsto (auxDef_12919 fun l => a.aux_sym_4638 (primeDef_163 p 1 (l + n + 1)) (X.aux_sym_9018 OnePoint.infty)) atTop
      (𝓝 ((1 / 2 : ℝ≥0) • X.h 0)) := by
  have aux_sym_4773 := fun l => (X.aux_sym_9629.aux_lem_28145 (aux_lem_19858 (l + n).succ_ne_zero.symm)).2.2
  have aux_sym_10018 := X.aux_eq_lem_14674 (addRightEmbedding (n + 1))
  simp only [fun l => (X.zmod_nnreal_eq_lem (l + n).succ_ne_zero).1, fun l => (X.zmod_nnreal_eq_lem (l + n).succ_ne_zero).2]
  exact ⟨tendsto_nhds_of_nnreal_lem_13 X.aux_sym_2786 (fun l => X.aux_sym_2786.aux_sym_187 (aux_sym_4773 l).2) (fun k => (aux_sym_10018 k).2) _,
    tendsto_nhds_of_nnreal_lem_13 X.aux_sym_2786.symm (fun l => (X.aux_sym_2786.aux_sym_187 (aux_sym_4773 l).1).symm) (fun k => (aux_sym_10018 k).1) _⟩
end AuxNs112

end aux_sym_4249.aux_sym_1256
