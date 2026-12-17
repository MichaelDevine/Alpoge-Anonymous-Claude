module
public import Proofs.Measure.MeasureSubmoduleLinIndepDefs3
import Proofs.LinearMap.LinIndepLinearMapPrimeEq
import Proofs.General.NnrealEq10
import Proofs.Measure.MeasurableMeasureIntegrableEq41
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
  cases X; cases Y; simp only [AuxNs112.mk.injEq]; exact ⟨funext hF, funext hH⟩
theorem of_nnreal_lem_375 (t : ℝ≥0) (X : AuxNs112 a) : AuxNs3814 a (fun d => t • X.F d) fun φ => t • X.H φ
    where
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
theorem aux_lem_28141 (h : AuxNs415 X Y) : AuxNs3814 a (fun d => X.F d ⊞₂ Y.F d) fun φ => X.H φ ⊞₂ Y.H
    φ where
  fld_196 g d hd := by rw [aux_eq_lem_15705, X.fld_196 g d hd, Y.fld_196 g d hd]
  fld_2958 g φ hφ := by rw [aux_eq_lem_15705, X.fld_2958 g φ hφ, Y.fld_2958 g φ hφ]
  aux_sym_3689 c d hc := by rw [X.aux_sym_3689 c d hc, Y.aux_sym_3689 c d hc]
  aux_sym_6056 c φ hc := by rw [X.aux_sym_6056 c φ hc, Y.aux_sym_6056 c φ hc]
  mean := by rw [aux_sym_6440.aux_eq_lem_2289, X.mean, Y.mean, add_zero]
  aux_sym_2786 := Y.aux_sym_2786.box X.aux_sym_2786 h.1 h.2.1
  aux_sym_4337 := aux_eq_zero_lem_372 X.aux_sym_2786 Y.aux_sym_2786 h.1 (aux_lem_2321 X.aux_sym_9629 0 1) (aux_lem_2321 h.symm 0 1)
    (aux_lem_2321 h 0 1) (aux_lem_2321 Y.aux_sym_9629 0 1) X.aux_sym_4337 (aux_eq_zero_lem_397 h zero_ne_one) (aux_eq_zero_lem_397 h.symm
        zero_ne_one) Y.aux_sym_4337
  fld_2261 := aux_eq_zero_lem_372 X.aux_sym_2786 Y.aux_sym_2786 h.1 (aux_lem_9977 X.aux_sym_9629 0 1) (aux_lem_9977 h.symm 0 1)
    (aux_lem_9977 h 0 1) (aux_lem_9977 Y.aux_sym_9629 0 1) X.fld_2261 (aux_eq_zero_lem_928 h zero_ne_one) (aux_eq_zero_lem_928 h.symm
        zero_ne_one) Y.fld_2261
  fld_1046 := aux_eq_zero_lem_372 X.aux_sym_2786.symm Y.aux_sym_2786.symm h.2.1.symm (aux_lem_9977 X.aux_sym_9629 0 1).symm
    (aux_lem_9977 h.symm 0 1).symm (aux_lem_9977 h 0 1).symm (aux_lem_9977 Y.aux_sym_9629 0 1).symm X.fld_1046
    (aux_eq_zero_lem_1583 h zero_ne_one) (aux_eq_zero_lem_1583 h.symm zero_ne_one) Y.fld_1046
  aux_sym_4246 := by
    rw [aux_eq_lem_1817 h (aux_lem_23404 0) (u := e p 0 + e p 1) (by simp) (aux_ne_zero_lem_5 1) (by simp),
        X.aux_sym_4246,
      Y.aux_sym_4246, ← aux_eq_lem_1817 h (aux_lem_23404 0) (aux_ne_zero_lem_667 0) (aux_ne_zero_lem_5 1) (by simp)]
  fld_2887 := by
    rw [aux_eq_lem_5509 h aux_lem_10369 (u := e p 0) (by simp) (aux_lem_23404 1) (by simp),
        X.fld_2887,
      Y.fld_2887, ← aux_eq_lem_5509 h (aux_lem_23404 0) (aux_ne_zero_lem_667 0) (aux_lem_23404 1) (by simp)]
def box (X Y : AuxNs112 a) (h : AuxNs415 X Y) : AuxNs112 a := (aux_lem_28141 h).aux_sym_7810
@[simp] theorem aux_eq_lem_4732 (h : AuxNs415 X Y) (d) : (X.box Y h).F d = X.F d ⊞₂ Y.F d := rfl
@[simp] theorem aux_eq_lem_8976 (h : AuxNs415 X Y) (φ) : (X.box Y h).H φ = X.H φ ⊞₂ Y.H φ := rfl
def AuxNs3724 (X Y Z : AuxNs112 a) : Prop := AuxNs415 X Y ∧ Z.f 0 = X.f 0 ⊞₂ Y.f 0 ∧ Z.h 0 = X.h 0 ⊞₂ Y.h 0
def Le (X Z : AuxNs112 a) : Prop := ∃ Y, AuxNs3724 X Y Z
theorem aux_lem_16033 (h : AuxNs415 X Y) : AuxNs3724 X Y (X.box Y h) := ⟨h, rfl, rfl⟩
theorem aux_lem_28058 (X : AuxNs112 a) :
    AuxNs3814 (a.comp (aux_sym_358 p)) (fun d => X.H (zmodFinsuppDef_2 d))
      fun φ => open Classical in if AuxNs5229 p φ then X.F (auxDef_8764 φ) else 0 where
  fld_196 g d hd := by
    rw [AuxStruct247.aux_eq_lem_15653, X.fld_2958 _ _ (aux_lem_29642 hd)]; exact congrArg X.H (aux_eq_lem_4827 g d)
  fld_2958 g φ hφ := by
    rw [if_pos hφ, if_pos (hφ.aux_decl_593 g), AuxStruct247.aux_eq_lem_15653, X.fld_196 _ _ (aux_ne_zero_lem_516 hφ), aux_eq_lem_10393 g hφ]
  aux_sym_3689 c d hc := by rw [eq_of_zmod_lem_305, X.aux_sym_6056 c _ hc]
  aux_sym_6056 c φ hc := by
    by_cases hφ : AuxNs5229 p φ
    · rw [if_pos (hφ.smul hc), if_pos hφ, eq_of_zmod_lem_131 hc hφ, X.aux_sym_3689 c _ hc]
    · rw [if_neg (mt (iff_of_zmod_lem_3 hc).1 hφ), if_neg hφ]
  mean := by rw [aux_eq_lem_14017]; exact X.aux_lem_19306 (aux_lem_23404 0)
  aux_sym_2786 := by rw [aux_eq_lem_14017, if_pos (aux_lem_23404 0), aux_eq_lem_10245]; exact X.aux_sym_2786.symm
  aux_sym_4337 := by rw [aux_eq_lem_14017, aux_eq_lem_14017]; exact X.fld_1046
  fld_2261 := by rw [aux_eq_lem_14017, if_pos (aux_lem_23404 1), aux_eq_lem_10245,
      aux_sym_876];  exact aux_eq_zero_lem_928 X.aux_sym_9629 one_ne_zero
  fld_1046 := by rw [if_pos (aux_lem_23404 0), if_pos (aux_lem_23404 1), aux_eq_lem_10245,
      aux_eq_lem_10245];  exact X.aux_sym_4337
  aux_sym_4246 := by rw [aux_eq_lem_10565, aux_eq_lem_14017, aux_eq_lem_14017]; exact X.fld_2887
  fld_2887 := by
    rw [if_pos aux_lem_10369, if_pos (aux_lem_23404 1), if_pos (aux_lem_23404 0),
        aux_eq_lem_549, aux_eq_lem_10245,
      aux_eq_lem_10245]
    exact X.aux_sym_4246
def aux_decl_343 (X : AuxNs112 a) : AuxNs112 (a.comp (aux_sym_358 p)) := (aux_lem_28058 X).aux_sym_7810
theorem aux_eq_lem_14142 (X : AuxNs112 a) (d) : X.aux_decl_343.F d = X.H (zmodFinsuppDef_2 d) := rfl
theorem aux_eq_lem_12978 (X : AuxNs112 a) {φ} (h : AuxNs5229 p φ) : X.aux_decl_343.H φ = X.F (auxDef_8764 φ) := if_pos h
private theorem aux_eq_zero_lem_594 (X : AuxNs112 a) {φ} (h : ¬AuxNs5229 p φ) : X.aux_decl_343.H φ = 0 := if_neg h
@[simp] theorem aux_eq_lem_2885 (X : AuxNs112 a) (i) : X.aux_decl_343.f i = X.h i := congrArg X.H (aux_eq_lem_14017 i)
@[simp] theorem aux_eq_lem_13608 (X : AuxNs112 a) (i) : X.aux_decl_343.h i = X.f i :=
  (aux_eq_lem_12978 X (aux_lem_23404 i)).trans (congrArg X.F (aux_eq_lem_10245 i))
theorem aux_lem_25652 (X : AuxNs112 a) (ι : ℕ ↪ ℕ) :
    AuxNs3814 (a.comp (aux_sym_1669 p ι)) (fun d => X.F (aux_sym_2184 ι d)) fun φ => X.H (aux_decl_995 ι φ) := by
  obtain ⟨g, aux_sym_6589, hφ⟩ := aux_lem_4759 (p := p) ι
  exact
  { fld_196 := fun g d hd => by
      rw [AuxStruct247.aux_eq_lem_15653, X.fld_196 _ _ ((map_ne_zero_iff _ (aux_injective_lem_230 ι)).2 hd), aux_eq_lem_6271]
    fld_2958 := fun g φ hφ => by rw [AuxStruct247.aux_eq_lem_15653,
            X.fld_2958 _ _ (hφ.aux_decl_995 ι)]; exact congrArg X.H (aux_eq_lem_2234 ι g φ)
    aux_sym_3689 := fun c d hc => by rw [map_smul, X.aux_sym_3689 c _ hc]
    aux_sym_6056 := fun c φ hc => by rw [eq_of_zmod_lem_255, X.aux_sym_6056 c _ hc]
    mean := by rw [aux_eq_lem_5739]; exact X.aux_eq_zero_lem_665 (aux_ne_zero_lem_5 _)
    aux_sym_2786 := by rw [aux_eq_lem_5739, aux_eq_lem_6930]; exact aux_lem_22008 X _
    aux_sym_4337 := by rw [aux_eq_lem_5739, aux_eq_lem_5739]; exact aux_eq_zero_lem_397 X.aux_sym_9629 (ι.injective.ne zero_ne_one)
    fld_2261 := by rw [aux_eq_lem_5739, aux_eq_lem_6930]; exact aux_eq_zero_lem_928 X.aux_sym_9629 (ι.injective.ne zero_ne_one)
    fld_1046 := by rw [aux_eq_lem_6930, aux_eq_lem_6930]; exact aux_eq_zero_lem_1583 X.aux_sym_9629 (ι.injective.ne zero_ne_one)
    aux_sym_4246 := by
      rw [← aux_sym_6589 _ (by simp), ← aux_sym_6589 (e p 1) (by simp), ← aux_sym_6589 (e p 0) (by simp),
          ← X.fld_196 g _ aux_ne_zero_lem_459,
        ← X.fld_196 g _ (aux_ne_zero_lem_5 1), ← X.fld_196 g _ (aux_ne_zero_lem_5 0), ← aux_eq_lem_15705, ← aux_eq_lem_15705, X.aux_sym_4246]
    fld_2887 := by
      rw [← hφ _ (by simp), ← hφ (finsuppDef_53 p 1) (by simp), ← hφ (finsuppDef_53 p 0) (by simp),
        ← X.fld_2958 g _ aux_lem_10369, ← X.fld_2958 g _ (aux_lem_23404 1),
            ← X.fld_2958 g _ (aux_lem_23404 0), ← aux_eq_lem_15705,
        ← aux_eq_lem_15705, X.fld_2887] }
def aux_sym_81 (X : AuxNs112 a) (ι : ℕ ↪ ℕ) : AuxNs112 (a.comp (aux_sym_1669 p ι)) := (aux_lem_25652 X ι).aux_sym_7810
@[simp] theorem aux_eq_lem_13953 (X : AuxNs112 a) (ι i) : (X.aux_sym_81 ι).f i = X.f (ι i) := congrArg X.F (aux_eq_lem_5739 ι i)
@[simp] theorem aux_eq_lem_2392 (X : AuxNs112 a) (ι i) : (X.aux_sym_81 ι).h i = X.h (ι i)
    := congrArg X.H (aux_eq_lem_6930 ι i)
theorem aux_lem_26221 (d : AuxNs1852 a b) (h : d.AuxNs5301 X) :
    AuxNs3814 b (fun v => d.aux_sym_4638 (X.F v)) fun φ => d.aux_sym_4638 (X.H φ) := by
  have k := fun {z} (hz : X.auxDef_9106 0 z) => aux_eq_lem_854 d.toAuxStruct334 h hz
  exact
  { fld_196 := fun g v aux_sym_6589 => by rw [← d.aux_eq_lem_14431, X.fld_196 g v aux_sym_6589]
    fld_2958 := fun g φ hφ => by rw    [← d.aux_eq_lem_14431, X.fld_2958 g φ hφ]
    aux_sym_3689 := fun c v hc => by       rw [X.aux_sym_3689 c v hc]
    aux_sym_6056 := fun c φ hc => by       rw [X.aux_sym_6056 c φ hc]
    mean := (aux_eq_lem_5575 d.toAuxStruct334      _).trans X.mean
    aux_sym_2786 := h
    aux_sym_4337 := (aux_sym_876 _ _).trans    ((k (aux_lem_2321 X.aux_sym_9629 0 1)).2.1.trans ((aux_sym_876 _ _).trans
        X.aux_sym_4337))
    fld_2261 := (aux_sym_876 _ _).trans    ((k (aux_lem_9977 X.aux_sym_9629 0 1)).2.1.trans ((aux_sym_876 _ _).trans
        X.fld_2261))
    fld_1046 := (aux_sym_876 _ _).trans    ((k (aux_lem_9977 X.aux_sym_9629 0 1)).2.2.trans ((aux_sym_876 _ _).trans
        X.fld_1046))
    aux_sym_4246 := by
      rw [aux_sym_7494, ← aux_eq_lem_13672          d h (aux_lem_23404 0) (v := e p 0 + e p 1) (by simp)
        (X.aux_sym_9629.of_zmod_lem_89            (aux_lem_23404 0) (by simp) (aux_ne_zero_lem_5 1) (.inl (by simp))),
            aux_sym_7494 (d.aux_sym_4638 _),
        ← aux_eq_lem_13672 d h (aux_lem_23404        0) (aux_ne_zero_lem_667 0) (aux_lem_2321 X.aux_sym_9629 0 1),
            aux_sym_7494 _ (X.F _),
        X.aux_sym_4246, aux_sym_7494]
    fld_2887 := by
      rw [aux_sym_7494, ← aux_eq_lem_15021          d h aux_lem_10369 (v := e p 0) (by simp)
        (X.aux_sym_9629.of_zmod_lem_146            aux_lem_10369 (by simp) (aux_lem_23404 1) (.inl (by simp))),
        aux_sym_7494 (d.aux_sym_4638 _),
            ← aux_eq_lem_15021 d h             (aux_lem_23404 0) (aux_ne_zero_lem_667 0) (aux_lem_9977 X.aux_sym_9629 0 1),
        aux_sym_7494 _ (X.H _), X.fld_2887, aux_sym_7494] }
def map (X : AuxNs112 a) (d : AuxNs1852 a b) (h : d.AuxNs5301 X) : AuxNs112 b := (aux_lem_26221 d h).aux_sym_7810
theorem aux_lem_7718 (i : AuxNs651 a b) (X : AuxNs112 a) : i.aux_sym_10573.AuxNs5301 X :=
  (aux_lem_8935 i.hom (i.aux_sym_6360 Unit)).2 X.aux_sym_2786
def aux_decl_668 (X : AuxNs112 a) (i : AuxNs651 a b) : AuxNs112 b := X.map i.aux_sym_10573 (aux_lem_7718 i X)
@[simp] theorem aux_eq_lem_16360 (X : AuxNs112 a) (i : AuxNs651 a b) (v) : (X.aux_decl_668 i).F v = i.aux_sym_4638 (X.F v) := rfl
@[simp] theorem aux_eq_lem_13074 (X : AuxNs112 a) (i : AuxNs651 a b) (φ) : (X.aux_decl_668 i).H φ = i.aux_sym_4638 (X.H φ) := rfl
theorem aux_lem_25474 (d : AuxNs1852 a b) (h : d.AuxNs5301 X) : d.aux_sym_9908 X (X.map d h) := ⟨rfl, rfl⟩
theorem aux_lem_1547 (i : AuxNs651 a b) (X : AuxNs112 a) : i.aux_sym_10573.aux_sym_9908 X (X.aux_decl_668 i) := ⟨rfl, rfl⟩
theorem eq_of_nnreal_lem_521 (i : AuxNs651 a b) (t : ℝ≥0) (X : AuxNs112 a) : (t • X).aux_decl_668 i = t • X.aux_decl_668 i :=
  aux_eq_lem_11456 (fun _ => aux_sym_10195 i.hom (i.aux_sym_6360 Unit) t _) fun _ => aux_sym_10195 i.hom (i.aux_sym_6360 Unit) t _
theorem aux_eq_lem_8906 (i : AuxNs651 a b) (X : AuxNs112 a) : X.aux_decl_343.aux_decl_668 (i.aux_sym_81 (aux_sym_358 p)) = (X.aux_decl_668 i).aux_decl_343
    := by
  refine aux_eq_lem_11456 (fun _ => rfl) fun φ => ?_
  by_cases hφ : AuxNs5229 p φ
  · rw [aux_eq_lem_13074, aux_eq_lem_12978 _ hφ, aux_eq_lem_12978 _ hφ, aux_eq_lem_16360]; rfl
  · rw [aux_eq_lem_13074, aux_eq_zero_lem_594 _ hφ, aux_eq_zero_lem_594 _ hφ]; exact aux_eq_zero_lem_1355 _ _
theorem eq_of_nnreal_lem_296 (t : ℝ≥0) (X : AuxNs112 a) : (t • X).aux_decl_343 = t • X.aux_decl_343 := by
  refine aux_eq_lem_11456 (fun _ => rfl) fun φ => ?_
  by_cases hφ : AuxNs5229 p φ
  · rw [eq_of_nnreal_lem_58, aux_eq_lem_12978 _ hφ, aux_eq_lem_12978 _ hφ]; rfl
  · rw [eq_of_nnreal_lem_58, aux_eq_zero_lem_594 _ hφ, aux_eq_zero_lem_594 _ hφ, aux_sym_10020.eq_zero_of_nnreal_lem]
theorem eq_of_nnreal_lem_31 (t : ℝ≥0) (X : AuxNs112 a) (ι) : (t • X).aux_sym_81 ι = t • X.aux_sym_81 ι := rfl
theorem AuxNs415.smul (h : AuxNs415 X Y) (s t : ℝ≥0) : AuxNs415 (s • X) (t • Y) :=
  have k := fun {z} (hz : Y.auxDef_9106 0 z) => Y.aux_sym_2786.of_nnreal_lem_149 (Y.aux_sym_2786.aux_sym_5039 hz s) t
  ⟨k h.1, k h.2.1, k h.2.2.1, k h.2.2.2⟩
private theorem AuxNs3724.aux_decl_23 (h : AuxNs3724 X Y Z) : Eqv Z (X.box Y h.1) := h.2
private theorem AuxNs3724.aux_eq_lem_105 (h : AuxNs3724 X Y Z) (i) : Z.f i = X.f i ⊞₂ Y.f i := h.aux_decl_23.F (aux_ne_zero_lem_5 i)
private theorem AuxNs3724.aux_eq_lem_32 (h : AuxNs3724 X Y Z) (i) : Z.h i = X.h i ⊞₂ Y.h i
    := h.aux_decl_23.H (aux_lem_23404 i)
private theorem AuxNs3724.aux_eq_lem_4182 (h : AuxNs3724 X Y Z) (i) : Y.f i = Z.f i ⊞₂ X.h i ∧ Y.h i = Z.h i ⊞₂ X.f
    i :=
  ⟨by rw [h.aux_eq_lem_105, aux_sym_7494 (X.f i), (aux_lem_22008 X i).aux_eq_lem_8972 (aux_lem_2321 h.1.symm i i)],
    by rw [h.aux_eq_lem_32, aux_sym_7494 (X.h i), (aux_lem_22008 X i).symm.aux_eq_lem_8972 (aux_lem_9977 h.1.symm i i).symm]⟩
theorem AuxNs3724.aux_sym_258 {W} (h : AuxNs3724 X Y Z) (hX : AuxNs415 X W) (hY : AuxNs415 Y W) : AuxNs415 Z W := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h.aux_eq_lem_105]; exact W.aux_sym_2786.aux_lem_29127 hX.1 hY.1
  · rw [h.aux_eq_lem_32]; exact W.aux_sym_2786.aux_lem_29127 hX.2.1 hY.2.1
  · rw [h.aux_eq_lem_105]; exact W.aux_sym_2786.aux_lem_29127 hX.2.2.1 hY.2.2.1
  · rw [h.aux_eq_lem_32]; exact W.aux_sym_2786.aux_lem_29127 hX.2.2.2 hY.2.2.2
theorem AuxNs3724.aux_lem_25335 {W} (h : AuxNs3724 X Y Z) (hX : AuxNs415 X W) (aux_sym_5944 : AuxNs415 Z W) : AuxNs415 Y W
    := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [(h.aux_eq_lem_4182 0).1]; exact W.aux_sym_2786.aux_lem_29127 aux_sym_5944.1 hX.2.1
  · rw [(h.aux_eq_lem_4182 0).2]; exact W.aux_sym_2786.aux_lem_29127 aux_sym_5944.2.1 hX.1
  · rw [(h.aux_eq_lem_4182 1).1]; exact W.aux_sym_2786.aux_lem_29127 aux_sym_5944.2.2.1 hX.2.2.2
  · rw [(h.aux_eq_lem_4182 1).2]; exact W.aux_sym_2786.aux_lem_29127 aux_sym_5944.2.2.2 hX.2.2.1
theorem AuxNs3724.symm (h : AuxNs3724 X Y Z) : AuxNs3724 Y X Z := ⟨h.1.symm, by rw [h.2.1, aux_sym_7494],
    by rw [h.2.2, aux_sym_7494]⟩
theorem AuxNs3724.F (h : AuxNs3724 X Y Z) {d} (hd : d ≠ 0) : Z.F d = X.F d ⊞₂ Y.F d := h.aux_decl_23.F hd
theorem AuxNs3724.H (h : AuxNs3724 X Y Z) {φ} (hφ : AuxNs5229 p φ) : Z.H φ = X.H φ ⊞₂ Y.H φ := h.aux_decl_23.H hφ
theorem AuxNs3724.aux_sym_9018 (h : AuxNs3724 X Y Z) (s) : Z.aux_sym_9018 s = X.aux_sym_9018 s ⊞₂ Y.aux_sym_9018 s := by
  rw [AuxNs112.aux_sym_9018, AuxNs112.aux_sym_9018, AuxNs112.aux_sym_9018, h.F (ne_zero_of_zmod_lem_21 s), h.H (of_zmod_lem_49 s),
    aux_eq_lem_8957 h.1 (ne_zero_of_zmod_lem_21 s) (of_zmod_lem_49 s) (iff_of_zmod_lem_13.2 rfl), aux_sym_7451]
theorem AuxNs3724.aux_sym_1324 {W} (h : AuxNs3724 X Y Z) (hX : AuxNs415 X W) (hY : AuxNs415 Y W) :
    aux_sym_1324 Z W = aux_sym_1324 X W + aux_sym_1324 Y W := by
  show aux_sym_6129 (Z.f 0) (W.f 0) = aux_sym_6129 (X.f 0) (W.f 0) + aux_sym_6129 (Y.f 0) (W.f 0)
  rw [h.2.1, aux_sym_876, W.aux_sym_2786.aux_eq_lem_12972 hX.1 hY.1, aux_sym_876, aux_sym_876 (W.f 0)]
theorem AuxNs3724.aux_lem_28 (h : AuxNs3724 X Y Z) : Y.f 0 = Z.f 0 ⊞₂ X.h 0 ∧ Y.h 0 = Z.h 0 ⊞₂ X.f 0
    := h.aux_eq_lem_4182 0
theorem AuxNs3724.smul (h : AuxNs3724 X Y Z) (t : ℝ≥0) : AuxNs3724 (t • X) (t • Y) (t • Z) :=
  ⟨h.1.smul t t, by show t • Z.f 0 = _; rw [h.2.1, aux_sym_7451]; rfl,
    by show t • Z.h 0 = _; rw [h.2.2, aux_sym_7451]; rfl⟩
theorem of_nnreal_lem_29 (X : AuxNs112 a) (s t : ℝ≥0) : AuxNs3724 (s • X) (t • X) ((s + t) • X) :=
  ⟨X.aux_sym_9629.smul s t, (aux_sym_2792 s t _).symm, (aux_sym_2792 s t _).symm⟩
theorem eq_of_nnreal_lem_429 (t : ℝ≥0) (X : AuxNs112 a) (s) : (t • X).aux_sym_9018 s = t • X.aux_sym_9018 s := by
  unfold AuxNs112.aux_sym_9018
  rw [eq_of_nnreal_lem_293, eq_of_nnreal_lem_58, ← aux_sym_7451, _root_.smul_smul, _root_.smul_smul, mul_comm]
theorem eq_of_nnreal_lem_3 (s t : ℝ≥0) (X : AuxNs112 a) : s • t • X = (s * t) • X :=
  aux_eq_lem_11456 (fun _ => _root_.smul_smul _ _ _) fun _ => _root_.smul_smul _ _ _
theorem nnreal_eq_lem (X : AuxNs112 a) : (1 : ℝ≥0) • X = X :=
  aux_eq_lem_11456 (fun _ => _root_.one_smul _ _) fun _ => _root_.one_smul _ _
theorem Le.aux_sym_258 (h : Le X Y) : AuxNs415 X Y :=
  h.elim fun _ hW => (hW.aux_sym_258 X.aux_sym_9629 hW.1.symm).symm
theorem Le.aux_sym_169 (X : AuxNs112 a) : Le X X := by
  have := of_nnreal_lem_29 X 1 0
  rw [add_zero, AuxNs112.nnreal_eq_lem] at this
  exact ⟨_, this⟩
theorem Le.trans (h : Le X Y) (h' : Le Y Z) (hc : AuxNs415 X Z) : Le X Z := by
  obtain ⟨A, hA⟩ := h
  obtain ⟨B, hB⟩ := h'
  have hBX : AuxNs415 B X := hB.aux_lem_25335 (hA.aux_sym_258 X.aux_sym_9629 hA.1.symm) hc.symm
  have hAB : AuxNs415 A B := hA.aux_lem_25335 hBX.symm hB.1
  refine ⟨A.box B hAB, ((aux_lem_16033 hAB).aux_sym_258 hA.1.symm hBX).symm, ?_, ?_⟩
  · show Z.f 0 = X.f 0 ⊞₂ (A.f 0 ⊞₂ B.f 0)
    rw [hB.2.1, hA.2.1, B.aux_sym_2786.aux_eq_lem_3409 hBX.symm.1 hAB.1]
  · show Z.h 0 = X.h 0 ⊞₂ (A.h 0 ⊞₂ B.h 0)
    rw [hB.2.2, hA.2.2, B.aux_sym_2786.symm.aux_eq_lem_3409 hBX.symm.2.1.symm hAB.2.1.symm]
theorem Le.smul (h : Le X Y) (t : ℝ≥0) : Le (t • X) (t • Y) :=
  h.elim fun W hW => ⟨t • W, hW.smul t⟩
theorem Le.congr {X' Y'} (h : Le X Y) (hX : Eqv X X') (hY : Eqv Y Y') : Le X' Y' :=
  h.imp fun _ hW => ⟨hW.1.congr hX ⟨rfl, rfl⟩, by rw [← hY.1, hW.2.1, hX.1], by rw [← hY.2, hW.2.2,
    hX.2]⟩
theorem aux_lem_6993 (X : AuxNs112 a) {s t : ℝ≥0} (h : s ≤ t) : Le (s • X) (t • X) := by
  have := of_nnreal_lem_29 X s (t - s)
  rw [add_tsub_cancel_of_le h] at this
  exact ⟨_, this⟩
theorem AuxNs415.aux_decl_343 (h : AuxNs415 X Y) : AuxNs415 X.aux_decl_343 Y.aux_decl_343 := by
  rw [AuxNs415, auxDef_9106, auxDef_9106, auxDef_9106, auxDef_9106]
  simp only [aux_eq_lem_2885, aux_eq_lem_13608]
  exact ⟨h.2.1.symm, h.1.symm, h.2.2.2.symm, h.2.2.1.symm⟩
theorem AuxNs415.aux_sym_81 (h : AuxNs415 X Y) (ι) : AuxNs415 (X.aux_sym_81 ι) (Y.aux_sym_81 ι) := by
  rw [AuxNs415, auxDef_9106, auxDef_9106, auxDef_9106, auxDef_9106]
  simp only [aux_eq_lem_13953, aux_eq_lem_2392]
  exact ⟨aux_lem_2321 h _ _, aux_lem_9977 h _ _, aux_lem_2321 h _ _, aux_lem_9977 h _ _⟩
theorem Le.aux_decl_343 (h : Le X Y) : Le X.aux_decl_343 Y.aux_decl_343 :=
  h.elim fun W hW => ⟨W.aux_decl_343, hW.1.aux_decl_343, by rw [aux_eq_lem_2885, aux_eq_lem_2885, aux_eq_lem_2885]; exact hW.2.2,
    by rw [aux_eq_lem_13608, aux_eq_lem_13608, aux_eq_lem_13608]; exact hW.2.1⟩
private theorem aux_iff_lem_2072 (i : AuxNs651 a b) : AuxNs415 (X.aux_decl_668 i) (Y.aux_decl_668 i) ↔ AuxNs415 X Y := by
  simp only [AuxNs415, auxDef_9106, f, h, aux_eq_lem_16360, aux_eq_lem_13074, AuxNs651.aux_sym_4638, aux_lem_13510]
theorem Le.aux_decl_668 (h : Le X Y) (i : AuxNs651 a b) : Le (X.aux_decl_668 i) (Y.aux_decl_668 i) := by
  obtain ⟨W, hW⟩ := h
  exact ⟨W.aux_decl_668 i, (aux_iff_lem_2072 i).2 hW.1,
      by show i.aux_sym_4638 (Y.f 0) = i.aux_sym_4638 (X.f 0) ⊞₂ i.aux_sym_4638 (W.f 0); rw [hW.2.1]; exact aux_sym_1736 _ _ _ _,
    by show i.aux_sym_4638 (Y.h 0) = i.aux_sym_4638 (X.h 0) ⊞₂ i.aux_sym_4638 (W.h 0); rw [hW.2.2]; exact aux_sym_1736 _ _ _ _⟩
theorem aux_iff_lem_1316 (i : AuxNs651 a b) : AuxNs415 (X.aux_decl_668 i) (Y.aux_decl_668 i) ↔ AuxNs415 X Y := aux_iff_lem_2072 i
theorem aux_eq_lem_9823 (i : AuxNs651 a b) (X : AuxNs112 a) (s) : (X.aux_decl_668 i).aux_sym_9018 s = i.aux_sym_4638 (X.aux_sym_9018 s) := by
  unfold AuxNs112.aux_sym_9018
  simp only [aux_eq_lem_16360, aux_eq_lem_13074, AuxNs651.aux_sym_4638, aux_sym_10195, aux_sym_1736]
private def matrixZmodDef_44 : Matrix.GeneralLinearGroup (Fin 2) (ZMod p) :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![0, -1; 1, 0] (by simp [Matrix.det_fin_two])
private theorem zmod_ne_zero_lem_9 (s : OnePoint (ZMod p)) :
    ∃ c : ZMod p, c ≠ 0 ∧ zmodFinsuppDef_2 (zmodDef_275 s) = c • auxDef_13650 (matrixZmodDef_44 (p := p) • s) := by
  induction s using OnePoint.rec with
  | infty =>
    refine ⟨-1, neg_ne_zero.2 one_ne_zero, ?_⟩
    rw [OnePoint.smul_infty_eq_ite]
    simp [matrixZmodDef_44, Matrix.GeneralLinearGroup.mkOfDetNeZero, zmodDef_275, auxDef_13650, aux_eq_lem_14017]
  | coe t =>
    by_cases ht : t = 0
    · subst ht
      refine ⟨1, one_ne_zero, ?_⟩
      rw [OnePoint.smul_some_eq_ite]
      simp [matrixZmodDef_44, Matrix.GeneralLinearGroup.mkOfDetNeZero, zmodDef_275, auxDef_13650, aux_eq_lem_14017]
    · refine ⟨-t, neg_ne_zero.2 ht, ?_⟩
      rw [OnePoint.smul_some_eq_ite]
      simp only [matrixZmodDef_44, Matrix.GeneralLinearGroup.mkOfDetNeZero, zmodDef_275, auxDef_13650]
      simp [ht, aux_eq_lem_5412, eq_of_zmod_lem_305, aux_eq_lem_14017, smul_sub, _root_.smul_smul, div_eq_mul_inv]
private theorem eq_of_zmod_lem_18 (s : OnePoint (ZMod p)) : matrixZmodDef_44 (p := p) • matrixZmodDef_44 (p := p) • s = s
    := by
  rw [_root_.smul_smul]
  induction s using OnePoint.rec <;>
    simp [OnePoint.smul_infty_eq_ite, OnePoint.smul_some_eq_ite, matrixZmodDef_44,
        Matrix.GeneralLinearGroup.mkOfDetNeZero]
private theorem zmod_ne_zero_lem_5 (s : OnePoint (ZMod p)) :
    ∃ c : ZMod p, c ≠ 0 ∧ auxDef_8764 (auxDef_13650 s) = c • zmodDef_275 (matrixZmodDef_44 (p := p) • s) := by
  obtain ⟨c, hc, h⟩ := zmod_ne_zero_lem_9 (matrixZmodDef_44 (p := p) • s)
  rw [eq_of_zmod_lem_18] at h
  refine ⟨c⁻¹, inv_ne_zero hc, ?_⟩
  rw [← aux_eq_lem_6922 (ne_zero_of_zmod_lem_21 (matrixZmodDef_44 • s)), h, eq_of_zmod_lem_131 hc (of_zmod_lem_49 s),
      inv_smul_smul₀ hc]
theorem matrix_zmod_eq_lem_21 : ∃ (γ : Matrix.GeneralLinearGroup (Fin 2) (ZMod p)),
    ∀ {M : aux_sym_3844.{0} K} {a : AuxStruct247 (AuxNs6406 p) M} (X : AuxNs112 a) s, X.aux_decl_343.aux_sym_9018 s = X.aux_sym_9018 (γ • s) := by
  refine ⟨matrixZmodDef_44, fun X s => ?_⟩
  obtain ⟨c, hc, hF⟩ := zmod_ne_zero_lem_9 (p := p) s
  obtain ⟨c', hc', hH⟩ := zmod_ne_zero_lem_5 (p := p) s
  unfold AuxNs112.aux_sym_9018
  rw [aux_eq_lem_14142, aux_eq_lem_12978 X (of_zmod_lem_49 s), hF, hH, X.aux_sym_6056 c _ hc, X.aux_sym_3689 c' _ hc', aux_sym_7494]
private theorem filter_of_tendsto_nhds_lem_2 (X : ℕ → AuxNs112 a) {x x' : M.F} (hx : Tendsto (fun n => (X n).f 0)
    atTop (𝓝 x))
    (hx' : Tendsto (fun n => (X n).h 0) atTop (𝓝 x')) :
    AuxNs3814 a (fun v => limUnder atTop fun n => (X n).F v) fun φ => limUnder atTop fun n => (X
        n).H φ := by
  have aux_sym_410 := fun {v : auxDef_270 p} (aux_sym_6589 : v ≠ 0) =>
    tendsto_nhds_limUnder ⟨_, (tendsto_nhds_eq_lem_4 hx aux_sym_6589).choose_spec.1⟩
  have aux_sym_826 := fun {φ : AuxNs781 p} (hφ : AuxNs5229 p φ) =>
    tendsto_nhds_limUnder ⟨_, (tendsto_nhds_eq_lem_5 hx' hφ).choose_spec.1⟩
  exact
  { fld_196 := fun g d hd => tendsto_nhds_unique (((continuous_lem_127 a g).tendsto _).comp (aux_sym_410 hd))
      ((aux_sym_410 (by simpa using hd)).congr fun n => ((X n).fld_196 g d hd).symm)
    fld_2958 := fun g φ hφ => tendsto_nhds_unique (((continuous_lem_127 a g).tendsto _).comp (aux_sym_826 hφ))
      ((aux_sym_826 (hφ.aux_decl_593 g)).congr fun n => ((X n).fld_2958 g φ hφ).symm)
    aux_sym_3689 := fun c d hc => congrArg (limUnder atTop) (funext fun n => (X n).aux_sym_3689 c d hc)
    aux_sym_6056 := fun c φ hc => congrArg (limUnder atTop) (funext fun n => (X n).aux_sym_6056 c φ hc)
    mean := by
      rw [← aux_sym_6440.aux_eq_lem_4633]
      exact eq_zero_of_tendsto_nhds_lem_2 tendsto_const_nhds (aux_sym_410 (aux_ne_zero_lem_5 0)) fun n => (aux_sym_6440.aux_eq_lem_4633 _).trans
          (X n).mean
    aux_sym_2786 := tendsto_nhds_unique (tendsto_nhds_lem_123 (aux_sym_410 (aux_ne_zero_lem_5 0)) (aux_sym_826 (aux_lem_23404 0)))
      (tendsto_const_nhds.congr fun n => Eq.symm (X n).aux_sym_2786)
    aux_sym_4337 := eq_zero_of_tendsto_nhds_lem_2 (aux_sym_410 (aux_ne_zero_lem_5 0)) (aux_sym_410 (aux_ne_zero_lem_5 1)) fun n => (X n).aux_sym_4337
    fld_2261 := eq_zero_of_tendsto_nhds_lem_2 (aux_sym_410 (aux_ne_zero_lem_5 0)) (aux_sym_826 (aux_lem_23404 1)) fun n => (X n).fld_2261
    fld_1046 := eq_zero_of_tendsto_nhds_lem_2 (aux_sym_826 (aux_lem_23404 0)) (aux_sym_826 (aux_lem_23404 1)) fun n => (X n).fld_1046
    aux_sym_4246 := tendsto_nhds_unique (tendsto_nhds_lem_123 (aux_sym_410 aux_ne_zero_lem_459) (aux_sym_410 (aux_ne_zero_lem_5 1)))
      ((tendsto_nhds_lem_123 (aux_sym_410 (aux_ne_zero_lem_5 0)) (aux_sym_410 (aux_ne_zero_lem_5 1))).congr fun n => (X n).aux_sym_4246.symm)
    fld_2887 := tendsto_nhds_unique (tendsto_nhds_lem_123 (aux_sym_826 aux_lem_10369) (aux_sym_826 (aux_lem_23404 1)))
      ((tendsto_nhds_lem_123 (aux_sym_826 (aux_lem_23404 0)) (aux_sym_826 (aux_lem_23404 1))).congr fun n => (X n).fld_2887.symm)
          }
theorem aux_lem_21994 (X : ℕ → AuxNs112 a) (hc : ∀ m n,
    AuxNs415 (X m) (X n)) (h : CauchySeq fun n => (X n).f 0) :
    ∃ Y : AuxNs112 a,
        Tendsto (fun n => (X n).f 0) atTop (𝓝 (Y.f 0)) ∧ Tendsto (fun n => (X n).h 0) atTop (𝓝
        (Y.h 0)) ∧
      ∀ W, (∀ n, AuxNs415 (X n) W) → AuxNs415 Y W := by
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete h
  obtain ⟨x', hx'⟩ := cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.2 fun ε hε =>
    (Metric.cauchySeq_iff.1 h ε hε).imp fun N hN m hm n hn => by
      rw [dist_eq_lem_158 (hc m n)]; exact hN m hm n hn)
  have hf := tendsto_nhds_limUnder ⟨x, hx⟩
  have hh := tendsto_nhds_limUnder ⟨x', hx'⟩
  exact ⟨(filter_of_tendsto_nhds_lem_2 X hx hx').aux_sym_7810, hf, hh, fun W hW => of_tendsto_nhds_lem_6 hf hh hW⟩
theorem Le.of_tendsto_nhds_lem_27 {X Y : ℕ → AuxNs112 a} {X' Y' : AuxNs112 a} (h : ∀ n, Le (X n) (Y n))
    (h_step_26865 : ∀ m n, AuxNs415 (X m) (X n)) (hXY : ∀ m n, AuxNs415 (X m) (Y n)) (h_step_16517 : ∀ m n,
        AuxNs415 (Y m) (Y n))
    (hX : Tendsto (fun n => (X n).f 0) atTop (𝓝 (X'.f 0)) ∧ Tendsto (fun n => (X n).h 0) atTop (𝓝
        (X'.h 0)))
    (hY : Tendsto (fun n => (Y n).f 0) atTop (𝓝 (Y'.f 0)) ∧ Tendsto (fun n => (Y n).h 0) atTop (𝓝
        (Y'.h 0))) :
    Le X' Y' := by
  choose D hD using h
  have aux_sym_6746 := (tendsto_nhds_lem_123 hY.1 hX.2).congr fun n => ((hD n).aux_lem_28.1).symm
  have aux_sym_5344 := (tendsto_nhds_lem_123 hY.2 hX.1).congr fun n => ((hD n).aux_lem_28.2).symm
  set L := (filter_of_tendsto_nhds_lem_2 D aux_sym_6746 aux_sym_5344).aux_sym_7810
  have aux_sym_10258 : L.f 0 = Y'.f 0 ⊞₂ X'.h 0 := aux_sym_6746.limUnder_eq
  have aux_sym_658 : L.h 0 = Y'.h 0 ⊞₂ X'.f 0 := aux_sym_5344.limUnder_eq
  have hYX : AuxNs415 Y' X' :=
    of_tendsto_nhds_lem_6 hY.1 hY.2 fun n => (of_tendsto_nhds_lem_6 hX.1 hX.2 fun m => hXY m n).symm
  refine ⟨L, of_tendsto_nhds_lem_6 hX.1 hX.2 fun n => (of_tendsto_nhds_lem_6 (aux_sym_10258 ▸ aux_sym_6746) (aux_sym_658 ▸ aux_sym_5344) fun m =>
    (hD m).aux_lem_25335 (h_step_26865 m n) (hXY n m).symm).symm, ?_, ?_⟩
  · rw [aux_sym_10258, aux_sym_7494, X'.aux_sym_2786.symm.aux_eq_lem_8972 hYX.1.symm]
  · rw [aux_sym_658, aux_sym_7494, X'.aux_sym_2786.aux_eq_lem_8972 hYX.2.1]
theorem aux_eq_lem_8771 (Q : AuxNs6656 a) (Q' : AuxNs6656 (a.comp (aux_sym_358 p))) (h : aux_sym_6440.aux_sym_9799 (Q.F (e p 0)) (Q'.F
    (e p 0)))
    (h' : aux_sym_6129 (Q.F (e p 0)) (Q'.F (e p 1)) = 0) :
    ∃ X : AuxNs112 a, (∀ v, X.F v = Q.F v) ∧ ∀ φ, AuxNs5229 p φ → X.H φ = Q'.F (auxDef_8764 φ) := by
  classical
  have m : AuxNs3814 a Q.F fun φ => if AuxNs5229 p φ then Q'.F (auxDef_8764 φ) else 0 :=
  { fld_196 := Q.fld_196, aux_sym_3689 := Q.aux_sym_3689, mean := Q.mean, aux_sym_4337 := Q.aux_sym_4337, aux_sym_4246 := Q.aux_sym_4246
    fld_2958 := fun g φ hφ => by
      rw [if_pos hφ, if_pos (hφ.aux_decl_593 g), ← aux_eq_lem_10393 g hφ, ← Q'.fld_196 _ _ (aux_ne_zero_lem_516 hφ),
          AuxStruct247.aux_eq_lem_15653,
        aux_eq_lem_14519]
    aux_sym_6056 := fun c φ hc => by
      by_cases hφ : AuxNs5229 p φ
      · rw [if_pos (hφ.smul hc), if_pos hφ, eq_of_zmod_lem_131 hc hφ, Q'.aux_sym_3689 c _ hc]
      · rw [if_neg (mt (iff_of_zmod_lem_3 hc).1 hφ), if_neg hφ]
    aux_sym_2786 := by rw [if_pos (aux_lem_23404 0), aux_eq_lem_10245]; exact h
    fld_2261 := by rw [if_pos (aux_lem_23404 1), aux_eq_lem_10245]; exact h'
    fld_1046 := by rw [if_pos (aux_lem_23404 0), if_pos (aux_lem_23404 1), aux_eq_lem_10245,
        aux_eq_lem_10245];  exact Q'.aux_sym_4337
    fld_2887 := by
      rw [if_pos aux_lem_10369, if_pos (aux_lem_23404 1), if_pos (aux_lem_23404 0),
          aux_eq_lem_549,
        aux_eq_lem_10245, aux_eq_lem_10245]
      exact Q'.aux_sym_4246 }
  exact ⟨m.aux_sym_7810, fun _ => rfl, fun φ hφ => if_pos hφ⟩
end AuxNs112
namespace AuxNs1852.aux_sym_9908
open AuxNs112
variable {d : AuxNs1852 a b} {X Y Z : AuxNs112 a} {X' Y' Z' : AuxNs112 b}
theorem aux_sym_10934 (h : d.aux_sym_9908 X X') : d.AuxNs5301 X := by
  unfold AuxNs1852.AuxNs5301; rw [← h.1, ← h.2]; exact X'.aux_sym_2786
theorem F (h : d.aux_sym_9908 X X') {v} (aux_sym_6589 : v ≠ 0) : X'.F v = d.aux_sym_4638 (X.F v) :=
  (show Eqv X' (X.map d h.aux_sym_10934) from h).F aux_sym_6589
theorem H (h : d.aux_sym_9908 X X') {φ} (hφ : AuxNs5229 p φ) : X'.H φ = d.aux_sym_4638 (X.H φ) :=
  (show Eqv X' (X.map d h.aux_sym_10934) from h).H hφ
theorem aux_sym_9018 (h : d.aux_sym_9908 X X') (s) : X'.aux_sym_9018 s = d.aux_sym_4638 (X.aux_sym_9018 s) := by
  have z : ∀ {N : aux_sym_3844.{0} K} {b : AuxStruct247 (AuxNs6406 p) N} (W : AuxNs112 b),
      aux_sym_6129 (W.F (zmodDef_275 s)) (W.H (auxDef_13650 s)) = 0 :=
    fun W => by rw [W.aux_sym_9629.aux_lem_32212 (of_zmod_lem_49 s) (ne_zero_of_zmod_lem_21 s),
        if_pos (iff_of_zmod_lem_13.2 rfl)]
  have e : aux_sym_6129 (d.aux_sym_4638 (X.F (zmodDef_275 s))) (d.aux_sym_4638 (X.H (auxDef_13650 s))) ≤ aux_sym_6129 (X.F (zmodDef_275 s)) (X.H (auxDef_13650
      s)) := by
    rw [← h.F (ne_zero_of_zmod_lem_21 s), ← h.H (of_zmod_lem_49 s), z, z]
  unfold AuxNs112.aux_sym_9018
  rw [h.F (ne_zero_of_zmod_lem_21 s), h.H (of_zmod_lem_49 s)]
  exact (congrArg ((1 / 2 : ℝ≥0) • ·) (aux_eq_lem_12456 d.toAuxStruct334 e)).symm.trans (eq_of_nnreal_lem_454 d.toAuxStruct334 _
      _).symm
theorem trans {d' : AuxNs1852 b c} {X'' : AuxNs112 c} (h : d.aux_sym_9908 X X') (h' : d'.aux_sym_9908 X' X'') :
    (d.trans d').aux_sym_9908 X X'' :=
  ⟨by rw [AuxNs1852.aux_eq_lem_12140, ← h.1, ← h'.1], by rw [AuxNs1852.aux_eq_lem_12140, ← h.2, ← h'.2]⟩
theorem congr (h : d.aux_sym_9908 X X') (hX : Eqv X Y) (hY : Eqv X' Y') : d.aux_sym_9908 Y Y' :=
  ⟨by rw [← hY.1, ← hX.1]; exact h.1, by rw [← hY.2, ← hX.2]; exact h.2⟩
theorem aux_sym_258 (h : d.aux_sym_9908 X X') (h' : d.aux_sym_9908 Y Y') (hc : AuxNs415 X Y) :
    AuxNs415 X' Y' ∧ aux_sym_1324 X' Y' = aux_sym_1324 X Y := by
  have k := fun {z} (hz : Y.auxDef_9106 0 z) => aux_eq_lem_854 d.toAuxStruct334 h'.aux_sym_10934 hz
  have f₁ : X'.f 1 = d.aux_sym_4638 (X.f 1) := h.F (aux_ne_zero_lem_5 1)
  have h₁ : X'.h 1 = d.aux_sym_4638 (X.h 1) := h.H (aux_lem_23404 1)
  rw [AuxNs415, auxDef_9106, auxDef_9106, auxDef_9106, auxDef_9106, aux_sym_1324, aux_sym_1324, h'.1, h'.2, h.1, h.2, f₁, h₁]
  exact ⟨⟨(k hc.1).1, (k hc.2.1).1, (k hc.2.2.1).1, (k hc.2.2.2).1⟩, (k hc.1).2.1⟩
theorem smul (h : d.aux_sym_9908 X X') (t : ℝ≥0) : d.aux_sym_9908 (t • X) (t • X') :=
  ⟨by show t • X'.f 0 = d.aux_sym_4638 (t • X.f 0); rw [h.1]; exact (eq_of_nnreal_lem_454 d.toAuxStruct334 t _).symm,
    by show t • X'.h 0 = d.aux_sym_4638 (t • X.h 0); rw [h.2]; exact (eq_of_nnreal_lem_454 d.toAuxStruct334 t _).symm⟩
theorem aux_sym_39 (h : d.aux_sym_9908 X X') (h' : d.aux_sym_9908 Y Y') (hs : AuxNs3724 X Y Z) (hs' : AuxNs3724 X' Y' Z') :
    d.aux_sym_9908 Z Z' := by
  have k := fun {z} (hz : Y.auxDef_9106 0 z) => aux_eq_lem_854 d.toAuxStruct334 h'.aux_sym_10934 hz
  exact ⟨by rw [hs'.2.1, hs.2.1, h.1, h'.1]; exact (aux_eq_lem_12456 d.toAuxStruct334 (k hs.1.1).2.1.le).symm,
    by rw [hs'.2.2, hs.2.2, h.2, h'.2]; exact (aux_eq_lem_12456 d.toAuxStruct334 (k hs.1.2.1).2.2.le).symm⟩
theorem aux_lem_28 (h : d.aux_sym_9908 X X') (h' : d.aux_sym_9908 Z Z') (hs : AuxNs3724 X Y Z) (hs' : AuxNs3724 X' Y' Z') :
    d.aux_sym_9908 Y Y' := by
  have kf : X.auxDef_9106 0 (Z.f 0)
      := by rw [hs.2.1]; exact X.aux_sym_2786.aux_lem_29127 X.aux_sym_2786.aux_sym_5519 hs.1.symm.1
  have aux_sym_2565 : X.auxDef_9106 0 (Z.h 0)
      := by rw [hs.2.2]; exact X.aux_sym_2786.aux_lem_29127 X.aux_sym_2786.aux_lem_6816 hs.1.symm.2.1
  exact ⟨by rw [hs'.aux_lem_28.1, hs.aux_lem_28.1, h.2, h'.1,
      aux_eq_lem_15021 d h.aux_sym_10934 (aux_lem_23404 0) (aux_ne_zero_lem_667 0) kf],
    by rw [hs'.aux_lem_28.2, hs.aux_lem_28.2, h.1, h'.2,
        aux_eq_lem_13672 d h.aux_sym_10934 (aux_lem_23404 0) (aux_ne_zero_lem_667 0) aux_sym_2565]⟩
theorem aux_decl_343 (h : d.aux_sym_9908 X X') : (d.aux_sym_81 (aux_sym_358 p)).aux_sym_9908 X.aux_decl_343 X'.aux_decl_343 := by
  unfold AuxNs1852.aux_sym_9908
  rw [aux_eq_lem_2885, aux_eq_lem_2885, aux_eq_lem_13608, aux_eq_lem_13608, AuxNs1852.aux_eq_lem_2066, AuxNs1852.aux_eq_lem_2066]
  exact ⟨h.2, h.1⟩
theorem aux_sym_81 (h : d.aux_sym_9908 X X') (ι) : (d.aux_sym_81 (aux_sym_1669 p ι)).aux_sym_9908 (X.aux_sym_81 ι) (X'.aux_sym_81 ι) :=
  ⟨by rw [aux_eq_lem_13953, aux_eq_lem_13953, AuxNs1852.aux_eq_lem_2066]; exact h.F (aux_ne_zero_lem_5 _),
    by rw [aux_eq_lem_2392, aux_eq_lem_2392, AuxNs1852.aux_eq_lem_2066]; exact h.H (aux_lem_23404 _)⟩
end AuxNs1852.aux_sym_9908
def AuxNs6656.AuxNs5286 (Q : AuxNs6656 a) (G : AuxNs112 a) : Prop
    := G.auxDef_9106 0 (Q.F (e p 0)) ∧ G.auxDef_9106 0 (Q.F (e p 1))
def AuxNs6656.AuxNs3832 (Q : AuxNs6656 a) : Prop :=
  ∀ ξ : M.F, (∀ᶠ n in atTop, a.aux_sym_4638 (primeDef_163 p 0 n) ξ = ξ) → aux_sym_6129 (Q.F (e p 0)) ξ ≤ 0
theorem AuxNs112.aux_lem_33328 {X G : AuxNs112 a} {Q : AuxNs6656 a} {Q' : AuxNs6656 (a.comp (aux_sym_358 p))}
    (h : ∀ i, X.f i = Q.F (e p i)) (h' : ∀ i,
        X.h i = Q'.F (e p i)) (hQ : Q.AuxNs5286 G) (hQ' : Q'.AuxNs5286 G.aux_decl_343) :
    X.AuxNs415 G :=
  ⟨by rw [h 0]; exact hQ.1, by rw [h' 0]; simpa using hQ'.1.symm, by rw [h 1]; exact hQ.2,
    by rw [h' 1]; simpa using hQ'.2.symm⟩
end aux_sym_4249.aux_sym_1256
