module

public import Proofs.Measure.MeasureSubmoduleLinIndepDefs
import Proofs.Topology.PrimeTendstoNhdsEq
import Proofs.General.NnrealEq2
import Proofs.Measure.MeasurableMeasureIntegrableEq11

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256
open aux_sym_10020 AuxNs355 AuxNs5458

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M N P : aux_sym_3844.{0} K}
variable {a : AuxStruct247 (AuxNs6406 p) M} {b : AuxStruct247 (AuxNs6406 p) N} {c : AuxStruct247 (AuxNs6406 p) P}
structure AuxNs3814 (a : AuxStruct247 (AuxNs6406 p) M) (F : auxDef_270 p → M.F) (H : AuxNs781 p → M.F) : Prop where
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
def AuxNs3814.aux_sym_7810 {F H} (h : AuxNs3814 a F H) : AuxNs112 a := { h with F := F, H := H }
def AuxNs1852.AuxNs5301 (d : AuxNs1852 a b) (X : AuxNs112 a) : Prop := aux_sym_6440.aux_sym_9799 (d.aux_sym_4638 (X.f 0)) (d.aux_sym_4638 (X.h 0))
def AuxNs1852.aux_sym_9908 (d : AuxNs1852 a b) (X : AuxNs112 a) (Y : AuxNs112 b) : Prop :=
  Y.f 0 = d.aux_sym_4638 (X.f 0) ∧ Y.h 0 = d.aux_sym_4638 (X.h 0)
namespace AuxNs112
variable {X Y Z : AuxNs112 a}
private theorem aux_eq_lem_11456 (hF : ∀ d, X.F d = Y.F d) (hH : ∀ φ, X.H φ = Y.H φ) : X = Y := by
  cases X
  cases Y
  congr 1
  exacts [funext hF, funext hH]
theorem of_nnreal_lem_375 (t : ℝ≥0) (X : AuxNs112 a) : AuxNs3814 a (fun d => t • X.F d) fun φ => t • X.H φ where
  fld_196 g d hd := by rw [eq_of_nnreal_lem_300, X.fld_196 g d hd]
  fld_2958 g φ hφ := by rw [eq_of_nnreal_lem_300, X.fld_2958 g φ hφ]
  aux_sym_3689 c d hc := by rw [X.aux_sym_3689 c d hc]
  aux_sym_6056 c φ hc := by rw [X.aux_sym_6056 c φ hc]
  mean := by rw [aux_sym_6440.aux_sym_1080, X.mean, mul_zero]
  aux_sym_2786 := X.aux_sym_2786.smul t
  aux_sym_4337 := by rw [aux_sym_3973, X.aux_sym_4337, mul_zero]
  fld_2261 := by rw [aux_sym_3973, X.fld_2261, mul_zero]
  fld_1046 := by rw [aux_sym_3973, X.fld_1046, mul_zero]
  aux_sym_4246 := by rw [← aux_sym_7451, ← aux_sym_7451, X.aux_sym_4246]
  fld_2887 := by rw [← aux_sym_7451, ← aux_sym_7451, X.fld_2887]
def smul (t : ℝ≥0) (X : AuxNs112 a) : AuxNs112 a := (of_nnreal_lem_375 t X).aux_sym_7810
instance : SMul ℝ≥0 (AuxNs112 a) := ⟨smul⟩
@[simp] theorem eq_of_nnreal_lem_293 (t : ℝ≥0) (X : AuxNs112 a) (d) : (t • X).F d = t • X.F d := rfl
@[simp] theorem eq_of_nnreal_lem_58 (t : ℝ≥0) (X : AuxNs112 a) (φ) : (t • X).H φ = t • X.H φ := rfl
theorem aux_lem_28141 (h : AuxNs415 X Y) : AuxNs3814 a (fun d => X.F d ⊞₂ Y.F d) fun φ => X.H φ ⊞₂ Y.H φ where
  fld_196 g d hd := by rw [aux_eq_lem_15705, X.fld_196 g d hd, Y.fld_196 g d hd]
  fld_2958 g φ hφ := by rw [aux_eq_lem_15705, X.fld_2958 g φ hφ, Y.fld_2958 g φ hφ]
  aux_sym_3689 c d hc := by rw [X.aux_sym_3689 c d hc, Y.aux_sym_3689 c d hc]
  aux_sym_6056 c φ hc := by rw [X.aux_sym_6056 c φ hc, Y.aux_sym_6056 c φ hc]
  mean := by rw [aux_sym_6440.aux_eq_lem_2289, X.mean, Y.mean, add_zero]
  aux_sym_2786 := Y.aux_sym_2786.box X.aux_sym_2786 h.1 h.2.1
  aux_sym_4337 := aux_eq_zero_lem_372 X.aux_sym_2786 Y.aux_sym_2786 h.1 (aux_lem_2321 X.aux_sym_9629 0 1) (aux_lem_2321 h.symm 0 1) (aux_lem_2321 h 0 1)
    (aux_lem_2321 Y.aux_sym_9629 0 1) X.aux_sym_4337 (aux_eq_zero_lem_397 h zero_ne_one) (aux_eq_zero_lem_397 h.symm zero_ne_one) Y.aux_sym_4337
  fld_2261 := aux_eq_zero_lem_372 X.aux_sym_2786 Y.aux_sym_2786 h.1 (aux_lem_9977 X.aux_sym_9629 0 1) (aux_lem_9977 h.symm 0 1) (aux_lem_9977 h 0 1)
    (aux_lem_9977 Y.aux_sym_9629 0 1) X.fld_2261 (aux_eq_zero_lem_928 h zero_ne_one) (aux_eq_zero_lem_928 h.symm zero_ne_one) Y.fld_2261
  fld_1046 := aux_eq_zero_lem_372 X.aux_sym_2786.symm Y.aux_sym_2786.symm h.2.1.symm (aux_lem_9977 X.aux_sym_9629 0 1).symm
    (aux_lem_9977 h.symm 0 1).symm (aux_lem_9977 h 0 1).symm (aux_lem_9977 Y.aux_sym_9629 0 1).symm X.fld_1046
    (aux_eq_zero_lem_1583 h zero_ne_one) (aux_eq_zero_lem_1583 h.symm zero_ne_one) Y.fld_1046
  aux_sym_4246 := by
    rw [aux_eq_lem_1817 h (aux_lem_23404 0) (by simp) (aux_ne_zero_lem_5 1) (by simp),
      aux_eq_lem_1817 h (aux_lem_23404 0) (by simp) (aux_ne_zero_lem_5 1) (by simp), X.aux_sym_4246, Y.aux_sym_4246]
  fld_2887 := by
    rw [aux_eq_lem_5509 h (u := e p 0) aux_lem_10369 (by simp) (aux_lem_23404 1) (by simp),
      aux_eq_lem_5509 h (u := e p 0) (aux_lem_23404 0) (by simp) (aux_lem_23404 1) (by simp), X.fld_2887, Y.fld_2887]
def box (X Y : AuxNs112 a) (h : AuxNs415 X Y) : AuxNs112 a := (aux_lem_28141 h).aux_sym_7810
@[simp] theorem aux_eq_lem_4732 (h : AuxNs415 X Y) (d) : (X.box Y h).F d = X.F d ⊞₂ Y.F d := rfl
@[simp] theorem aux_eq_lem_8976 (h : AuxNs415 X Y) (φ) : (X.box Y h).H φ = X.H φ ⊞₂ Y.H φ := rfl
def AuxNs3724 (X Y Z : AuxNs112 a) : Prop := AuxNs415 X Y ∧ Z.f 0 = X.f 0 ⊞₂ Y.f 0 ∧ Z.h 0 = X.h 0 ⊞₂ Y.h 0
def Le (X Z : AuxNs112 a) : Prop := ∃ Y, AuxNs3724 X Y Z
theorem aux_lem_16033 (h : AuxNs415 X Y) : AuxNs3724 X Y (X.box Y h) := ⟨h, rfl, rfl⟩
theorem aux_lem_28058 (X : AuxNs112 a) :
    AuxNs3814 (a.comp (aux_sym_358 p)) (fun d => X.H (zmodFinsuppDef_2 d))
      fun φ => open Classical in if AuxNs5229 p φ then X.F (auxDef_8764 φ) else 0 where
  fld_196 g d hd := by rw [AuxStruct247.aux_eq_lem_15653, X.fld_2958 _ _ (aux_lem_29642 hd), ← aux_eq_lem_4827]
  fld_2958 g φ hφ := by
    rw [ite_eq_left hφ, ite_eq_left (hφ.aux_decl_593 g), AuxStruct247.aux_eq_lem_15653, X.fld_196 _ _ (aux_ne_zero_lem_516 hφ), aux_eq_lem_10393 g hφ]
  aux_sym_3689 c d hc := by rw [eq_of_zmod_lem_305, X.aux_sym_6056 c _ hc]
  aux_sym_6056 c φ hc := by
    by_cases hφ : AuxNs5229 p φ
    · rw [ite_eq_left hφ, ite_eq_left (hφ.smul hc), eq_of_zmod_lem_131 hc hφ, X.aux_sym_3689 c _ hc]
    · rw [ite_eq_right hφ, ite_eq_right (mt (iff_of_zmod_lem_3 hc).1 hφ)]
  mean := by rw [aux_eq_lem_14017, X.aux_lem_19306 (aux_lem_23404 0)]
  aux_sym_2786 := by simpa only [aux_eq_lem_14017, ite_eq_left (aux_lem_23404 _), aux_eq_lem_10245] using X.aux_sym_2786.symm
  aux_sym_4337 := by simpa only [aux_eq_lem_14017] using X.fld_1046
  fld_2261 := by
    simpa only [aux_eq_lem_14017, ite_eq_left (aux_lem_23404 _), aux_eq_lem_10245] using aux_eq_zero_lem_1203 X.aux_sym_9629 zero_ne_one
  fld_1046 := by simpa only [ite_eq_left (aux_lem_23404 _), aux_eq_lem_10245] using X.aux_sym_4337
  aux_sym_4246 := by simpa only [aux_eq_lem_10565, aux_eq_lem_14017] using X.fld_2887
  fld_2887 := by
    simpa only [ite_eq_left (aux_lem_23404 _), ite_eq_left aux_lem_10369, aux_eq_lem_10245, aux_eq_lem_549] using X.aux_sym_4246
def aux_decl_343 (X : AuxNs112 a) : AuxNs112 (a.comp (aux_sym_358 p)) := (aux_lem_28058 X).aux_sym_7810
theorem aux_eq_lem_14142 (X : AuxNs112 a) (d) : X.aux_decl_343.F d = X.H (zmodFinsuppDef_2 d) := rfl
theorem aux_eq_lem_12978 (X : AuxNs112 a) {φ} (h : AuxNs5229 p φ) : X.aux_decl_343.H φ = X.F (auxDef_8764 φ) := ite_eq_left h
@[simp] theorem aux_eq_lem_2885 (X : AuxNs112 a) (i) : X.aux_decl_343.f i = X.h i := by
  rw [f, aux_eq_lem_14142 X, aux_eq_lem_14017]
@[simp] theorem aux_eq_lem_13608 (X : AuxNs112 a) (i) : X.aux_decl_343.h i = X.f i := by
  rw [h, aux_eq_lem_12978 X (aux_lem_23404 i), aux_eq_lem_10245]
theorem aux_lem_25652 (X : AuxNs112 a) (ι : ℕ ↪ ℕ) :
    AuxNs3814 (a.comp (aux_sym_1669 p ι)) (fun d => X.F (aux_sym_2184 ι d)) fun φ => X.H (aux_decl_995 ι φ) := by
  obtain ⟨g, aux_sym_6589, hφ⟩ := aux_lem_4759 (p := p) ι
  have f₀ : X.F (aux_sym_2184 ι (e p 0)) = a.aux_sym_4638 g (X.f 0) := by rw [X.fld_196 g _ (aux_ne_zero_lem_5 0), aux_sym_6589 _ (by simp)]
  have f₁ : X.F (aux_sym_2184 ι (e p 1)) = a.aux_sym_4638 g (X.f 1) := by rw [X.fld_196 g _ (aux_ne_zero_lem_5 1), aux_sym_6589 _ (by simp)]
  have f₂ : X.F (aux_sym_2184 ι (e p 0 + e p 1)) = a.aux_sym_4638 g (X.F (e p 0 + e p 1)) := by
    rw [X.fld_196 g _ aux_ne_zero_lem_459, aux_sym_6589 _ (by simp)]
  have h₀ : X.H (aux_decl_995 ι (finsuppDef_53 p 0)) = a.aux_sym_4638 g (X.h 0) := by rw [X.fld_2958 g _ (aux_lem_23404 0), ← hφ _ (by simp)]
  have h₁ : X.H (aux_decl_995 ι (finsuppDef_53 p 1)) = a.aux_sym_4638 g (X.h 1) := by rw [X.fld_2958 g _ (aux_lem_23404 1), ← hφ _ (by simp)]
  have h₂ : X.H (aux_decl_995 ι (finsuppDef_53 p 0 + finsuppDef_53 p 1)) = a.aux_sym_4638 g (X.H (finsuppDef_53 p 0 + finsuppDef_53 p 1)) := by
    rw [X.fld_2958 g _ aux_lem_10369, ← hφ _ (by simp)]
  exact {
    fld_196 g d hd := by
      rw [AuxStruct247.aux_eq_lem_15653, X.fld_196 _ _ ((map_ne_zero_iff _ (aux_injective_lem_230 ι)).2 hd), aux_eq_lem_6271]
    fld_2958 g φ hφ := by rw [AuxStruct247.aux_eq_lem_15653, X.fld_2958 _ _ (hφ.aux_decl_995 ι), ← aux_eq_lem_2234]
    aux_sym_3689 c d hc := by rw [LinearMap.map_smul, X.aux_sym_3689 c _ hc]
    aux_sym_6056 c φ hc := by rw [eq_of_zmod_lem_255, X.aux_sym_6056 c _ hc]
    mean := by rw [aux_eq_lem_5739, X.aux_eq_zero_lem_665 (aux_ne_zero_lem_5 _)]
    aux_sym_2786 := by rw [f₀, h₀]; exact (aux_lem_8935 _ _).2 X.aux_sym_2786
    aux_sym_4337 := by rw [f₀, f₁]; exact (aux_eq_lem_5471 _ _ _ _).trans X.aux_sym_4337
    fld_2261 := by rw [f₀, h₁]; exact (aux_eq_lem_5471 _ _ _ _).trans X.fld_2261
    fld_1046 := by rw [h₀, h₁]; exact (aux_eq_lem_5471 _ _ _ _).trans X.fld_1046
    aux_sym_4246 := by rw [f₀, f₁, f₂, ← aux_eq_lem_15705, ← aux_eq_lem_15705, X.aux_sym_4246]
    fld_2887 := by rw [h₀, h₁, h₂, ← aux_eq_lem_15705, ← aux_eq_lem_15705, X.fld_2887] }
def aux_sym_81 (X : AuxNs112 a) (ι : ℕ ↪ ℕ) : AuxNs112 (a.comp (aux_sym_1669 p ι)) := (aux_lem_25652 X ι).aux_sym_7810
@[simp] theorem aux_eq_lem_13953 (X : AuxNs112 a) (ι i) : (X.aux_sym_81 ι).f i = X.f (ι i) := congrArg X.F (aux_eq_lem_5739 ι i)
@[simp] theorem aux_eq_lem_2392 (X : AuxNs112 a) (ι i) : (X.aux_sym_81 ι).h i = X.h (ι i) := congrArg X.H (aux_eq_lem_6930 ι i)
theorem aux_lem_26221 (d : AuxNs1852 a b) (h : d.AuxNs5301 X) :
    AuxNs3814 b (fun v => d.aux_sym_4638 (X.F v)) fun φ => d.aux_sym_4638 (X.H φ) := by
  have kf := aux_lem_2321 X.aux_sym_9629 0 1
  have aux_sym_2565 := aux_lem_9977 X.aux_sym_9629 0 1
  have s₀ := aux_lem_23404 (p := p) 0
  have s₁ := aux_lem_23404 (p := p) 1
  have s₂ := aux_lem_10369 (p := p)
  exact {
    fld_196 g v aux_sym_6589 := by rw [← d.aux_eq_lem_14431, X.fld_196 g v aux_sym_6589]
    fld_2958 g φ hφ := by rw [← d.aux_eq_lem_14431, X.fld_2958 g φ hφ]
    aux_sym_3689 c v hc := by rw [X.aux_sym_3689 c v hc]
    aux_sym_6056 c φ hc := by rw [X.aux_sym_6056 c φ hc]
    mean := (aux_eq_lem_5575 _ _).trans X.mean
    aux_sym_2786 := h
    aux_sym_4337 := (aux_sym_876 _ _).trans ((aux_eq_lem_854 _ h kf).2.1.trans ((aux_sym_876 _ _).trans X.aux_sym_4337))
    fld_2261 := (aux_sym_876 _ _).trans ((aux_eq_lem_854 _ h aux_sym_2565).2.1.trans ((aux_sym_876 _ _).trans X.fld_2261))
    fld_1046 := (aux_sym_876 _ _).trans ((aux_eq_lem_854 _ h aux_sym_2565).2.2.trans ((aux_sym_876 _ _).trans X.fld_1046))
    aux_sym_4246 := by
      have k : aux_sym_6440.AuxNs5301 (X.F (e p 0 + e p 1)) (X.h 0) (X.f 1) :=
        X.aux_sym_9629.of_zmod_lem_89 s₀ (by simp) (aux_ne_zero_lem_5 1) (.inl (by simp))
      rw [aux_sym_7494, ← aux_eq_lem_13672 d h s₀ (by simp) k, aux_sym_7494, X.aux_sym_4246, aux_sym_7494,
        aux_eq_lem_13672 d h s₀ (by simp) kf, aux_sym_7494]
    fld_2887 := by
      have k : aux_sym_6440.AuxNs5301 (X.f 0) (X.H (finsuppDef_53 p 0 + finsuppDef_53 p 1)) (X.h 1) :=
        X.aux_sym_9629.of_zmod_lem_146 s₂ (by simp) s₁ (.inl (by simp))
      rw [aux_sym_7494, ← aux_eq_lem_15021 d h s₂ (by simp) k, aux_sym_7494, X.fld_2887, aux_sym_7494,
        aux_eq_lem_15021 d h s₀ (by simp) aux_sym_2565, aux_sym_7494] }
def map (X : AuxNs112 a) (d : AuxNs1852 a b) (h : d.AuxNs5301 X) : AuxNs112 b := (aux_lem_26221 d h).aux_sym_7810
theorem aux_lem_7718 (i : AuxNs651 a b) (X : AuxNs112 a) : i.aux_sym_10573.AuxNs5301 X := (aux_lem_8935 _ _).2 X.aux_sym_2786
def aux_decl_668 (X : AuxNs112 a) (i : AuxNs651 a b) : AuxNs112 b := X.map i.aux_sym_10573 (aux_lem_7718 i X)
@[simp] theorem aux_eq_lem_16360 (X : AuxNs112 a) (i : AuxNs651 a b) (v) : (X.aux_decl_668 i).F v = i.aux_sym_4638 (X.F v) := rfl
@[simp] theorem aux_eq_lem_13074 (X : AuxNs112 a) (i : AuxNs651 a b) (φ) : (X.aux_decl_668 i).H φ = i.aux_sym_4638 (X.H φ) := rfl
theorem aux_lem_25474 (d : AuxNs1852 a b) (h : d.AuxNs5301 X) : d.aux_sym_9908 X (X.map d h) := ⟨rfl, rfl⟩
theorem aux_lem_1547 (i : AuxNs651 a b) (X : AuxNs112 a) : i.aux_sym_10573.aux_sym_9908 X (X.aux_decl_668 i) := ⟨rfl, rfl⟩
theorem eq_of_nnreal_lem_521 (i : AuxNs651 a b) (t : ℝ≥0) (X : AuxNs112 a) : (t • X).aux_decl_668 i = t • X.aux_decl_668 i :=
  aux_eq_lem_11456 (fun _ => aux_sym_10195 i.hom (i.aux_sym_6360 Unit) t _) fun _ => aux_sym_10195 i.hom (i.aux_sym_6360 Unit) t _
theorem aux_eq_lem_8906 (i : AuxNs651 a b) (X : AuxNs112 a) : X.aux_decl_343.aux_decl_668 (i.aux_sym_81 (aux_sym_358 p)) = (X.aux_decl_668 i).aux_decl_343 :=
  aux_eq_lem_11456 (fun _ => rfl) fun φ => by
    classical
    exact (apply_ite i.aux_sym_4638 (AuxNs5229 p φ) _ _).trans (if_congr Iff.rfl rfl (aux_eq_zero_lem_1355 i.hom (i.aux_sym_6360 Unit)))
theorem eq_of_nnreal_lem_296 (t : ℝ≥0) (X : AuxNs112 a) : (t • X).aux_decl_343 = t • X.aux_decl_343 :=
  aux_eq_lem_11456 (fun _ => rfl) fun φ => by
    classical
    exact ((apply_ite (t • · : M.F → M.F) (AuxNs5229 p φ) _ _).trans (if_congr Iff.rfl rfl (aux_sym_10020.eq_zero_of_nnreal_lem t))).symm
theorem eq_of_nnreal_lem_31 (t : ℝ≥0) (X : AuxNs112 a) (ι) : (t • X).aux_sym_81 ι = t • X.aux_sym_81 ι := rfl

theorem AuxNs415.smul (h : AuxNs415 X Y) (s t : ℝ≥0) : AuxNs415 (s • X) (t • Y) :=
  have k : ∀ {z}, Y.auxDef_9106 0 z → (t • Y).auxDef_9106 0 (s • z) := fun hz => Y.aux_sym_2786.of_nnreal_lem_149 (Y.aux_sym_2786.aux_sym_5039 hz s) t
  ⟨k h.1, k h.2.1, k h.2.2.1, k h.2.2.2⟩
private theorem AuxNs3724.aux_decl_23 (h : AuxNs3724 X Y Z) : Eqv Z (X.box Y h.1) := h.2
private theorem AuxNs3724.aux_eq_lem_105 (h : AuxNs3724 X Y Z) (i) : Z.f i = X.f i ⊞₂ Y.f i := h.aux_decl_23.F (aux_ne_zero_lem_5 i)
private theorem AuxNs3724.aux_eq_lem_32 (h : AuxNs3724 X Y Z) (i) : Z.h i = X.h i ⊞₂ Y.h i := h.aux_decl_23.H (aux_lem_23404 i)
private theorem AuxNs3724.aux_eq_lem_4182 (h : AuxNs3724 X Y Z) (i) : Y.f i = Z.f i ⊞₂ X.h i ∧ Y.h i = Z.h i ⊞₂ X.f i := by
  rw [h.aux_eq_lem_105, h.aux_eq_lem_32, aux_sym_7494 (X.f i), aux_sym_7494 (X.h i), (aux_lem_22008 X i).aux_eq_lem_8972 (aux_lem_2321 h.1.symm i i),
    (aux_lem_22008 X i).symm.aux_eq_lem_8972 (aux_lem_9977 h.1.symm i i).symm]
  exact ⟨rfl, rfl⟩
theorem AuxNs3724.aux_sym_258 {W} (h : AuxNs3724 X Y Z) (hX : AuxNs415 X W) (hY : AuxNs415 Y W) : AuxNs415 Z W := by
  rw [AuxNs415, h.aux_eq_lem_105, h.aux_eq_lem_32, h.aux_eq_lem_105, h.aux_eq_lem_32]
  exact ⟨W.aux_sym_2786.aux_lem_29127 hX.1 hY.1, W.aux_sym_2786.aux_lem_29127 hX.2.1 hY.2.1, W.aux_sym_2786.aux_lem_29127 hX.2.2.1 hY.2.2.1,
    W.aux_sym_2786.aux_lem_29127 hX.2.2.2 hY.2.2.2⟩
theorem AuxNs3724.aux_lem_25335 {W} (h : AuxNs3724 X Y Z) (hX : AuxNs415 X W) (aux_sym_5944 : AuxNs415 Z W) : AuxNs415 Y W := by
  rw [AuxNs415, (h.aux_eq_lem_4182 0).1, (h.aux_eq_lem_4182 0).2, (h.aux_eq_lem_4182 1).1, (h.aux_eq_lem_4182 1).2]
  exact ⟨W.aux_sym_2786.aux_lem_29127 aux_sym_5944.1 hX.2.1, W.aux_sym_2786.aux_lem_29127 aux_sym_5944.2.1 hX.1, W.aux_sym_2786.aux_lem_29127 aux_sym_5944.2.2.1 hX.2.2.2,
    W.aux_sym_2786.aux_lem_29127 aux_sym_5944.2.2.2 hX.2.2.1⟩
theorem AuxNs3724.symm (h : AuxNs3724 X Y Z) : AuxNs3724 Y X Z :=
  ⟨h.1.symm, h.2.1.trans (aux_sym_7494 _ _), h.2.2.trans (aux_sym_7494 _ _)⟩
theorem AuxNs3724.F (h : AuxNs3724 X Y Z) {d} (hd : d ≠ 0) : Z.F d = X.F d ⊞₂ Y.F d := h.aux_decl_23.F hd
theorem AuxNs3724.H (h : AuxNs3724 X Y Z) {φ} (hφ : AuxNs5229 p φ) : Z.H φ = X.H φ ⊞₂ Y.H φ := h.aux_decl_23.H hφ
theorem AuxNs3724.aux_sym_9018 (h : AuxNs3724 X Y Z) (s) : Z.aux_sym_9018 s = X.aux_sym_9018 s ⊞₂ Y.aux_sym_9018 s := by
  rw [AuxNs112.aux_sym_9018, h.F (ne_zero_of_zmod_lem_21 s), h.H (of_zmod_lem_49 s),
    aux_eq_lem_8957 h.1 (ne_zero_of_zmod_lem_21 s) (of_zmod_lem_49 s) (iff_of_zmod_lem_13.2 rfl), aux_sym_7451]
  rfl
theorem AuxNs3724.aux_sym_1324 {W} (h : AuxNs3724 X Y Z) (hX : AuxNs415 X W) (hY : AuxNs415 Y W) :
    aux_sym_1324 Z W = aux_sym_1324 X W + aux_sym_1324 Y W := by
  rw [AuxNs112.aux_sym_1324, h.2.1, aux_sym_876, W.aux_sym_2786.aux_eq_lem_12972 hX.1 hY.1, aux_sym_876 (W.f 0), aux_sym_876 (W.f 0)]
theorem AuxNs3724.aux_lem_28 (h : AuxNs3724 X Y Z) : Y.f 0 = Z.f 0 ⊞₂ X.h 0 ∧ Y.h 0 = Z.h 0 ⊞₂ X.f 0 := h.aux_eq_lem_4182 0
theorem AuxNs3724.smul (h : AuxNs3724 X Y Z) (t : ℝ≥0) : AuxNs3724 (t • X) (t • Y) (t • Z) :=
  ⟨h.1.smul t t, (congrArg (t • ·) h.2.1).trans (aux_sym_7451 _ _ _), (congrArg (t • ·) h.2.2).trans (aux_sym_7451 _ _ _)⟩
theorem of_nnreal_lem_29 (X : AuxNs112 a) (s t : ℝ≥0) : AuxNs3724 (s • X) (t • X) ((s + t) • X) :=
  ⟨X.aux_sym_9629.smul s t, (aux_sym_2792 _ _ _).symm, (aux_sym_2792 _ _ _).symm⟩
theorem eq_of_nnreal_lem_429 (t : ℝ≥0) (X : AuxNs112 a) (s) : (t • X).aux_sym_9018 s = t • X.aux_sym_9018 s := by
  rw [aux_sym_9018, aux_sym_9018, eq_of_nnreal_lem_293, eq_of_nnreal_lem_58, ← aux_sym_7451, ← mul_smul, ← mul_smul, mul_comm]
theorem eq_of_nnreal_lem_3 (s t : ℝ≥0) (X : AuxNs112 a) : s • t • X = (s * t) • X :=
  aux_eq_lem_11456 (fun _ => (mul_smul s t _).symm) fun _ => (mul_smul s t _).symm
theorem nnreal_eq_lem (X : AuxNs112 a) : (1 : ℝ≥0) • X = X :=
  aux_eq_lem_11456 (fun _ => _root_.one_smul ℝ≥0 _) fun _ => _root_.one_smul ℝ≥0 _
theorem Le.aux_sym_258 (h : Le X Y) : AuxNs415 X Y :=
  have ⟨_, hs⟩ := h
  (hs.aux_sym_258 X.aux_sym_9629 hs.1.symm).symm
theorem Le.aux_sym_169 (X : AuxNs112 a) : Le X X :=
  ⟨(0 : ℝ≥0) • X, by simpa only [add_zero, nnreal_eq_lem] using of_nnreal_lem_29 X 1 0⟩
theorem Le.trans (h : Le X Y) (h' : Le Y Z) (hc : AuxNs415 X Z) : Le X Z := by
  obtain ⟨D, hD⟩ := h
  obtain ⟨E, hE⟩ := h'
  have hXE : AuxNs415 X E := (hE.aux_lem_25335 (Le.aux_sym_258 ⟨D, hD⟩).symm hc.symm).symm
  have hDE : AuxNs415 D E := hD.aux_lem_25335 hXE hE.1
  refine ⟨D.box E hDE, ((aux_lem_16033 hDE).aux_sym_258 hD.1.symm hXE.symm).symm, ?_, ?_⟩
  · rw [hE.2.1, hD.2.1, E.aux_sym_2786.aux_eq_lem_3409 hXE.1 hDE.1]
    rfl
  · rw [hE.2.2, hD.2.2, E.aux_sym_2786.symm.aux_eq_lem_3409 hXE.2.1.symm hDE.2.1.symm]
    rfl
theorem Le.smul (h : Le X Y) (t : ℝ≥0) : Le (t • X) (t • Y) := h.elim fun D hD => ⟨t • D, hD.smul t⟩
theorem Le.congr {X' Y'} (h : Le X Y) (hX : Eqv X X') (hY : Eqv Y Y') : Le X' Y' :=
  h.imp fun _ hD => ⟨hD.1.congr hX ⟨rfl, rfl⟩, by rw [← hY.1, ← hX.1, hD.2.1], by rw [← hY.2, ← hX.2, hD.2.2]⟩
theorem aux_lem_6993 (X : AuxNs112 a) {s t : ℝ≥0} (h : s ≤ t) : Le (s • X) (t • X) :=
  ⟨(t - s) • X, by simpa only [add_tsub_cancel_of_le h] using of_nnreal_lem_29 X s (t - s)⟩
theorem AuxNs415.aux_decl_343 (h : AuxNs415 X Y) : AuxNs415 X.aux_decl_343 Y.aux_decl_343 := by
  simp only [AuxNs415, auxDef_9106, aux_eq_lem_2885, aux_eq_lem_13608]
  exact ⟨h.2.1.symm, h.1.symm, h.2.2.2.symm, h.2.2.1.symm⟩
theorem AuxNs415.aux_sym_81 (h : AuxNs415 X Y) (ι) : AuxNs415 (X.aux_sym_81 ι) (Y.aux_sym_81 ι) := by
  simp only [AuxNs415, auxDef_9106, aux_eq_lem_13953, aux_eq_lem_2392]
  exact ⟨aux_lem_2321 h _ _, aux_lem_9977 h _ _, aux_lem_2321 h _ _, aux_lem_9977 h _ _⟩
theorem Le.aux_decl_343 (h : Le X Y) : Le X.aux_decl_343 Y.aux_decl_343 :=
  h.elim fun D hD => ⟨D.aux_decl_343, hD.1.aux_decl_343, by simpa only [aux_eq_lem_2885] using hD.2.2, by simpa only [aux_eq_lem_13608] using hD.2.1⟩
private theorem aux_iff_lem_2072 (i : AuxNs651 a b) : AuxNs415 (X.aux_decl_668 i) (Y.aux_decl_668 i) ↔ AuxNs415 X Y :=
  have k : ∀ {z}, (Y.aux_decl_668 i).auxDef_9106 0 (i.aux_sym_4638 z) ↔ Y.auxDef_9106 0 z := aux_lem_13510 i.hom (i.aux_sym_6360 Unit)
  and_congr k (and_congr k (and_congr k k))
theorem Le.aux_decl_668 (h : Le X Y) (i : AuxNs651 a b) : Le (X.aux_decl_668 i) (Y.aux_decl_668 i) :=
  h.elim fun D hD => ⟨D.aux_decl_668 i, (aux_iff_lem_2072 i).2 hD.1,
    (congrArg i.aux_sym_4638 hD.2.1).trans (aux_sym_1736 i.hom (i.aux_sym_6360 Unit) _ _),
    (congrArg i.aux_sym_4638 hD.2.2).trans (aux_sym_1736 i.hom (i.aux_sym_6360 Unit) _ _)⟩
theorem aux_iff_lem_1316 (i : AuxNs651 a b) : AuxNs415 (X.aux_decl_668 i) (Y.aux_decl_668 i) ↔ AuxNs415 X Y := aux_iff_lem_2072 i
theorem aux_eq_lem_9823 (i : AuxNs651 a b) (X : AuxNs112 a) (s) : (X.aux_decl_668 i).aux_sym_9018 s = i.aux_sym_4638 (X.aux_sym_9018 s) :=
  ((aux_sym_10195 i.hom (i.aux_sym_6360 Unit) _ _).trans (congrArg _ (aux_sym_1736 i.hom (i.aux_sym_6360 Unit) _ _))).symm
theorem matrix_zmod_eq_lem_21 : ∃ (γ : Matrix.GeneralLinearGroup (Fin 2) (ZMod p)),
    ∀ {M : aux_sym_3844.{0} K} {a : AuxStruct247 (AuxNs6406 p) M} (X : AuxNs112 a) s, X.aux_decl_343.aux_sym_9018 s = X.aux_sym_9018 (γ • s) := by
  refine ⟨AuxNs5458.aux_sym_159 p, fun X s => ?_⟩
  obtain ⟨⟨c, hc, aux_sym_4538⟩, c', hc', ec'⟩ := zmod_ne_zero_lem_18 s
  rw [aux_sym_9018, aux_sym_9018, aux_eq_lem_14142, aux_eq_lem_12978 X (of_zmod_lem_49 s), aux_sym_4538, ec', aux_eq_lem_6922 (smul_ne_zero hc' (ne_zero_of_zmod_lem_21 _)),
    X.aux_sym_3689 c' _ hc', X.aux_sym_6056 c _ hc, aux_sym_7494]
private theorem filter_of_tendsto_nhds_lem_2 (X : ℕ → AuxNs112 a) {x x' : M.F} (hx : Tendsto (fun n => (X n).f 0) atTop (𝓝 x))
    (hx' : Tendsto (fun n => (X n).h 0) atTop (𝓝 x')) :
    AuxNs3814 a (fun v => limUnder atTop fun n => (X n).F v) fun φ => limUnder atTop fun n => (X n).H φ := by
  have aux_sym_410 : ∀ {v}, v ≠ 0 → Tendsto (fun n => (X n).F v) atTop (𝓝 (limUnder atTop fun n => (X n).F v)) :=
    fun aux_sym_6589 => tendsto_nhds_limUnder ((tendsto_nhds_eq_lem_4 hx aux_sym_6589).imp fun _ h => h.1)
  have aux_sym_826 : ∀ {φ}, AuxNs5229 p φ → Tendsto (fun n => (X n).H φ) atTop (𝓝 (limUnder atTop fun n => (X n).H φ)) :=
    fun hφ => tendsto_nhds_limUnder ((tendsto_nhds_eq_lem_5 hx' hφ).imp fun _ h => h.1)
  have f₀ := aux_sym_410 (aux_ne_zero_lem_5 0)
  have f₁ := aux_sym_410 (aux_ne_zero_lem_5 1)
  have h₀ := aux_sym_826 (aux_lem_23404 0)
  have h₁ := aux_sym_826 (aux_lem_23404 1)
  exact {
    fld_196 g v aux_sym_6589 := by
      have := ((continuous_lem_127 a g).tendsto _).comp (aux_sym_410 aux_sym_6589)
      simp only [Function.comp_def, AuxNs112.fld_196 _ g v aux_sym_6589] at this
      exact this.limUnder_eq.symm
    fld_2958 g φ hφ := by
      have := ((continuous_lem_127 a g).tendsto _).comp (aux_sym_826 hφ)
      simp only [Function.comp_def, AuxNs112.fld_2958 _ g φ hφ] at this
      exact this.limUnder_eq.symm
    aux_sym_3689 c v hc := by simp only [AuxNs112.aux_sym_3689 _ c v hc]
    aux_sym_6056 c φ hc := by simp only [AuxNs112.aux_sym_6056 _ c φ hc]
    mean := by
      rw [← aux_sym_6440.aux_eq_lem_4633]
      exact eq_zero_of_tendsto_nhds_lem_2 tendsto_const_nhds f₀ fun n => (aux_sym_6440.aux_eq_lem_4633 _).trans (X n).mean
    aux_sym_2786 := tendsto_nhds_unique (tendsto_nhds_lem_123 f₀ h₀) (tendsto_const_nhds.congr fun n => Eq.symm (X n).aux_sym_2786)
    aux_sym_4337 := eq_zero_of_tendsto_nhds_lem_2 f₀ f₁ fun n => (X n).aux_sym_4337
    fld_2261 := eq_zero_of_tendsto_nhds_lem_2 f₀ h₁ fun n => (X n).fld_2261
    fld_1046 := eq_zero_of_tendsto_nhds_lem_2 h₀ h₁ fun n => (X n).fld_1046
    aux_sym_4246 := tendsto_nhds_unique (tendsto_nhds_lem_123 (aux_sym_410 aux_ne_zero_lem_459) f₁)
      ((tendsto_nhds_lem_123 f₀ f₁).congr fun n => (X n).aux_sym_4246.symm)
    fld_2887 := tendsto_nhds_unique (tendsto_nhds_lem_123 (aux_sym_826 aux_lem_10369) h₁)
      ((tendsto_nhds_lem_123 h₀ h₁).congr fun n => (X n).fld_2887.symm) }
theorem aux_lem_21994 (X : ℕ → AuxNs112 a) (hc : ∀ m n, AuxNs415 (X m) (X n)) (h : CauchySeq fun n => (X n).f 0) :
    ∃ Y : AuxNs112 a, Tendsto (fun n => (X n).f 0) atTop (𝓝 (Y.f 0)) ∧ Tendsto (fun n => (X n).h 0) atTop (𝓝 (Y.h 0)) ∧
      ∀ W, (∀ n, AuxNs415 (X n) W) → AuxNs415 Y W := by
  have h' : CauchySeq fun n => (X n).h 0 := by
    simpa only [Metric.cauchySeq_iff, dist_eq_lem_158 (hc _ _)] using h
  have hf := h.tendsto_limUnder
  have hh := h'.tendsto_limUnder
  exact ⟨(filter_of_tendsto_nhds_lem_2 X hf hh).aux_sym_7810, hf, hh, fun W hW => of_tendsto_nhds_lem_6 hf hh hW⟩
theorem Le.of_tendsto_nhds_lem_27 {X Y : ℕ → AuxNs112 a} {X' Y' : AuxNs112 a} (h : ∀ n, Le (X n) (Y n))
    (h_step_26865 : ∀ m n, AuxNs415 (X m) (X n)) (hXY : ∀ m n, AuxNs415 (X m) (Y n)) (h_step_16517 : ∀ m n, AuxNs415 (Y m) (Y n))
    (hX : Tendsto (fun n => (X n).f 0) atTop (𝓝 (X'.f 0)) ∧ Tendsto (fun n => (X n).h 0) atTop (𝓝 (X'.h 0)))
    (hY : Tendsto (fun n => (Y n).f 0) atTop (𝓝 (Y'.f 0)) ∧ Tendsto (fun n => (Y n).h 0) atTop (𝓝 (Y'.h 0))) :
    Le X' Y' := by
  choose D hD using h
  have hDX : ∀ m n, AuxNs415 (D m) (X n) := fun m n => (hD m).aux_lem_25335 (h_step_26865 m n) (hXY n m).symm
  have h_step_3358 : ∀ m n, AuxNs415 (D m) (Y n) := fun m n => (hD m).aux_lem_25335 (hXY m n) (h_step_16517 m n)
  have h_step_3639 : ∀ m n, AuxNs415 (D m) (D n) := fun m n => (hD m).aux_lem_25335 (hDX n m).symm (h_step_3358 n m).symm
  have conv : Tendsto (fun n => (D n).f 0) atTop (𝓝 (Y'.f 0 ⊞₂ X'.h 0)) :=
    (tendsto_nhds_lem_123 hY.1 hX.2).congr fun n => (hD n).aux_lem_28.1.symm
  obtain ⟨D', hf, hh, hW⟩ := aux_lem_21994 D h_step_3639 conv.cauchySeq
  exact ⟨D', (hW X' fun n => (of_tendsto_nhds_lem_6 hX.1 hX.2 fun m => (hDX n m).symm).symm).symm,
    tendsto_nhds_unique hY.1 ((tendsto_nhds_lem_123 hX.1 hf).congr fun n => (hD n).2.1.symm),
    tendsto_nhds_unique hY.2 ((tendsto_nhds_lem_123 hX.2 hh).congr fun n => (hD n).2.2.symm)⟩
theorem aux_eq_lem_8771 (Q : AuxNs6656 a) (Q' : AuxNs6656 (a.comp (aux_sym_358 p))) (h : aux_sym_6440.aux_sym_9799 (Q.F (e p 0)) (Q'.F (e p 0)))
    (h' : aux_sym_6129 (Q.F (e p 0)) (Q'.F (e p 1)) = 0) :
    ∃ X : AuxNs112 a, (∀ v, X.F v = Q.F v) ∧ ∀ φ, AuxNs5229 p φ → X.H φ = Q'.F (auxDef_8764 φ) := by
  classical
  have hm : AuxNs3814 a Q.F fun φ => if AuxNs5229 p φ then Q'.F (auxDef_8764 φ) else 0 := {
    fld_196 := Q.fld_196
    fld_2958 g φ hφ := by
      rw [ite_eq_left hφ, ite_eq_left (hφ.aux_decl_593 g), ← aux_eq_lem_10393 g hφ, ← Q'.fld_196 _ _ (aux_ne_zero_lem_516 hφ),
        AuxStruct247.aux_eq_lem_15653, aux_eq_lem_14519]
    aux_sym_3689 := Q.aux_sym_3689
    aux_sym_6056 c φ hc := by
      by_cases hφ : AuxNs5229 p φ
      · rw [ite_eq_left hφ, ite_eq_left (hφ.smul hc), eq_of_zmod_lem_131 hc hφ, Q'.aux_sym_3689 c _ hc]
      · rw [ite_eq_right hφ, ite_eq_right (mt (iff_of_zmod_lem_3 hc).1 hφ)]
    mean := Q.mean
    aux_sym_2786 := by simpa only [ite_eq_left (aux_lem_23404 _), aux_eq_lem_10245] using h
    aux_sym_4337 := Q.aux_sym_4337
    fld_2261 := by simpa only [ite_eq_left (aux_lem_23404 _), aux_eq_lem_10245] using h'
    fld_1046 := by simpa only [ite_eq_left (aux_lem_23404 _), aux_eq_lem_10245] using Q'.aux_sym_4337
    aux_sym_4246 := Q.aux_sym_4246
    fld_2887 := by
      simpa only [ite_eq_left (aux_lem_23404 _), ite_eq_left aux_lem_10369, aux_eq_lem_10245, aux_eq_lem_549]
        using Q'.aux_sym_4246 }
  exact ⟨hm.aux_sym_7810, fun _ => rfl, fun φ hφ => ite_eq_left hφ⟩
end AuxNs112
namespace AuxNs1852.aux_sym_9908
open AuxNs112
variable {d : AuxNs1852 a b} {X Y Z : AuxNs112 a} {X' Y' Z' : AuxNs112 b}
theorem aux_sym_10934 (h : d.aux_sym_9908 X X') : d.AuxNs5301 X := by rw [AuxNs1852.AuxNs5301, ← h.1, ← h.2]; exact X'.aux_sym_2786
theorem F (h : d.aux_sym_9908 X X') {v} (aux_sym_6589 : v ≠ 0) : X'.F v = d.aux_sym_4638 (X.F v) :=
  Eqv.F (Y := X.map d h.aux_sym_10934) h aux_sym_6589
theorem H (h : d.aux_sym_9908 X X') {φ} (hφ : AuxNs5229 p φ) : X'.H φ = d.aux_sym_4638 (X.H φ) :=
  Eqv.H (Y := X.map d h.aux_sym_10934) h hφ
theorem aux_sym_9018 (h : d.aux_sym_9908 X X') (s) : X'.aux_sym_9018 s = d.aux_sym_4638 (X.aux_sym_9018 s) := by
  obtain ⟨i, hi⟩ := aux_ne_zero_lem_246 (ne_zero_of_zmod_lem_21 s)
  have k := X.aux_sym_9629.of_zmod_lem_146 (aux_lem_23404 i) hi (of_zmod_lem_49 s) (.inl (iff_of_zmod_lem_13.2 rfl))
  rw [AuxNs112.aux_sym_9018, h.F (ne_zero_of_zmod_lem_21 s), h.H (of_zmod_lem_49 s), aux_sym_7494,
    ← aux_eq_lem_13672 d h.aux_sym_10934 (aux_lem_23404 i) hi k, aux_sym_7494]
  exact (eq_of_nnreal_lem_454 d.toAuxStruct334 _ _).symm
theorem trans {d' : AuxNs1852 b c} {X'' : AuxNs112 c} (h : d.aux_sym_9908 X X') (h' : d'.aux_sym_9908 X' X'') :
    (d.trans d').aux_sym_9908 X X'' := ⟨by rw [h'.1, h.1]; rfl, by rw [h'.2, h.2]; rfl⟩
theorem congr (h : d.aux_sym_9908 X X') (hX : Eqv X Y) (hY : Eqv X' Y') : d.aux_sym_9908 Y Y' :=
  ⟨by rw [← hX.1, ← hY.1, h.1], by rw [← hX.2, ← hY.2, h.2]⟩
theorem aux_sym_258 (h : d.aux_sym_9908 X X') (h' : d.aux_sym_9908 Y Y') (hc : AuxNs415 X Y) :
    AuxNs415 X' Y' ∧ aux_sym_1324 X' Y' = aux_sym_1324 X Y := by
  have k : ∀ {z}, Y.auxDef_9106 0 z → _ := fun hz => aux_eq_lem_854 d.toAuxStruct334 h'.aux_sym_10934 hz
  have f₁ : X'.f 1 = d.aux_sym_4638 (X.f 1) := h.F (aux_ne_zero_lem_5 1)
  have h₁ : X'.h 1 = d.aux_sym_4638 (X.h 1) := h.H (aux_lem_23404 1)
  rw [AuxNs415, auxDef_9106, auxDef_9106, auxDef_9106, auxDef_9106, aux_sym_1324, h.1, h.2, h'.1, h'.2, f₁, h₁]
  exact ⟨⟨(k hc.1).1, (k hc.2.1).1, (k hc.2.2.1).1, (k hc.2.2.2).1⟩, (k hc.1).2.1⟩
theorem smul (h : d.aux_sym_9908 X X') (t : ℝ≥0) : d.aux_sym_9908 (t • X) (t • X') :=
  ⟨(congrArg (t • ·) h.1).trans (eq_of_nnreal_lem_454 d.toAuxStruct334 t _).symm,
    (congrArg (t • ·) h.2).trans (eq_of_nnreal_lem_454 d.toAuxStruct334 t _).symm⟩
theorem aux_sym_39 (h : d.aux_sym_9908 X X') (h' : d.aux_sym_9908 Y Y') (hs : AuxNs3724 X Y Z) (hs' : AuxNs3724 X' Y' Z') :
    d.aux_sym_9908 Z Z' :=
  ⟨by rw [hs'.2.1, hs.2.1, h.1, h'.1, aux_eq_lem_13672 d h'.aux_sym_10934 (aux_lem_23404 0) (aux_ne_zero_lem_667 0) hs.1.1],
    by rw [hs'.2.2, hs.2.2, h.2, h'.2, aux_eq_lem_15021 d h'.aux_sym_10934 (aux_lem_23404 0) (aux_ne_zero_lem_667 0) hs.1.2.1]⟩
theorem aux_lem_28 (h : d.aux_sym_9908 X X') (h' : d.aux_sym_9908 Z Z') (hs : AuxNs3724 X Y Z) (hs' : AuxNs3724 X' Y' Z') :
    d.aux_sym_9908 Y Y' :=
  have hc : AuxNs415 Z X := (Le.aux_sym_258 ⟨Y, hs⟩).symm
  ⟨by rw [hs'.aux_lem_28.1, hs.aux_lem_28.1, h.2, h'.1, aux_eq_lem_15021 d h.aux_sym_10934 (aux_lem_23404 0) (aux_ne_zero_lem_667 0) hc.1],
    by rw [hs'.aux_lem_28.2, hs.aux_lem_28.2, h.1, h'.2, aux_eq_lem_13672 d h.aux_sym_10934 (aux_lem_23404 0) (aux_ne_zero_lem_667 0) hc.2.1]⟩
theorem aux_decl_343 (h : d.aux_sym_9908 X X') : (d.aux_sym_81 (aux_sym_358 p)).aux_sym_9908 X.aux_decl_343 X'.aux_decl_343 :=
  ⟨by simpa using h.2, by simpa using h.1⟩
theorem aux_sym_81 (h : d.aux_sym_9908 X X') (ι) : (d.aux_sym_81 (aux_sym_1669 p ι)).aux_sym_9908 (X.aux_sym_81 ι) (X'.aux_sym_81 ι) :=
  ⟨by simpa using h.F (aux_ne_zero_lem_5 _), by simpa using h.H (aux_lem_23404 _)⟩
end AuxNs1852.aux_sym_9908
def AuxNs6656.AuxNs5286 (Q : AuxNs6656 a) (G : AuxNs112 a) : Prop := G.auxDef_9106 0 (Q.F (e p 0)) ∧ G.auxDef_9106 0 (Q.F (e p 1))
def AuxNs6656.AuxNs3832 (Q : AuxNs6656 a) : Prop :=
  ∀ ξ : M.F, (∀ᶠ n in atTop, a.aux_sym_4638 (primeDef_163 p 0 n) ξ = ξ) → aux_sym_6129 (Q.F (e p 0)) ξ ≤ 0
theorem AuxNs112.aux_lem_33328 {X G : AuxNs112 a} {Q : AuxNs6656 a} {Q' : AuxNs6656 (a.comp (aux_sym_358 p))}
    (h : ∀ i, X.f i = Q.F (e p i)) (h' : ∀ i, X.h i = Q'.F (e p i)) (hQ : Q.AuxNs5286 G) (hQ' : Q'.AuxNs5286 G.aux_decl_343) :
    X.AuxNs415 G := by
  simp only [AuxNs6656.AuxNs5286, AuxNs112.auxDef_9106, AuxNs112.aux_eq_lem_2885, AuxNs112.aux_eq_lem_13608] at hQ'
  rw [AuxNs112.AuxNs415, h, h, h', h']
  exact ⟨hQ.1, hQ'.1.symm, hQ.2, hQ'.2.symm⟩

end aux_sym_4249.aux_sym_1256
