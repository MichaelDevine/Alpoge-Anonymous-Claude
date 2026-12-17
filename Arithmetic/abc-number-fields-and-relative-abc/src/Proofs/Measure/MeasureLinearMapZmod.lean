module

public import Proofs.Measure.MeasureZmodPrimeNe
import Proofs.Measure.MeasurableMeasureIntegrableEq11

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs5992
open aux_sym_10020 AuxNs355 AuxNs112
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M : aux_sym_3844.{0} K} {a : AuxStruct247 (AuxNs6406 p) M} {X Y Z : AuxNs112 a}

theorem nnreal_lem_22 (h : AuxNs415 Z X) (s) : aux_sym_5591 ((1 / 2 : ℝ≥0) • X.V) ((1 / 2 : ℝ≥0) • X.V') (Z.aux_sym_9018 s) :=
  (X.aux_lem_27520.aux_iff_lem_232.1 (h.aux_lem_11901 s).1).aux_lem_238 _
theorem aux_lem_31633 (h : AuxNs415 Z X) : aux_sym_5591 ((1 / 2 : ℝ≥0) • X.V) ((1 / 2 : ℝ≥0) • X.V') ((1 / 2 : ℝ≥0) • Z.V) ∧
    aux_sym_5591 ((1 / 2 : ℝ≥0) • X.V) ((1 / 2 : ℝ≥0) • X.V') ((1 / 2 : ℝ≥0) • Z.V') := by
  obtain ⟨-, f₀, h₁⟩ := h.aux_lem_11901 (0 : ZMod p)
  obtain ⟨-, f₁, h₀⟩ := h.aux_lem_11901 OnePoint.infty
  rw [zmod_eq_lem_25] at f₀
  rw [zmod_eq_lem_23] at h₁
  exact ⟨((X.aux_lem_27520.aux_iff_lem_232.1 (X.aux_lem_27520.aux_lem_29127 f₀ f₁)).aux_lem_238 _).smul _,
    ((X.aux_lem_27520.aux_iff_lem_232.1 (X.aux_lem_27520.aux_lem_29127 h₀ h₁)).aux_lem_238 _).smul _⟩

def nnrealDef_72 (Z X : AuxNs112 a) : M.F := (1 / 2 : ℝ≥0) • Z.V ⊞₂ (1 / 2 : ℝ≥0) • X.V'

theorem aux_eq_lem_10763 (h : AuxNs415 Z X) (s t) :
    Z.F (zmodDef_275 s) ⊞₂ X.H (auxDef_13650 t) = (Z.aux_sym_9018 s ⊞₂ X.aux_sym_9018 t) ⊞₂ nnrealDef_72 Z X := by
  rw [← (Z.nnreal_eq_lem_35 s).1, ← (X.nnreal_eq_lem_35 t).2]
  exact aux_sym_5591.aux_eq_lem_10110 (Z.aux_lem_27520.smul _) (X.aux_lem_27520.smul _).symm (nnreal_lem_22 Z.aux_sym_9629 s) (nnreal_lem_22 h.symm t)
    (nnreal_lem_22 h s).symm (nnreal_lem_22 X.aux_sym_9629 t).symm (aux_lem_31633 h).1.symm

theorem aux_lem_17602 (h : AuxNs415 Z X) {s t} (hst : s ≠ t) :
    (Z.F (zmodDef_275 s) ⊞₂ X.H (auxDef_13650 t)) ⊞₂ (Z.F (zmodDef_275 t) ⊞₂ X.H (auxDef_13650 s)) = nnrealDef_72 Z X ⊞₂ nnrealDef_72 Z X := by
  obtain ⟨aux_sym_2786, par⟩ := aux_lem_24100 (X.aux_lem_27520.smul (1 / 2)).symm (Z.aux_lem_27520.smul (1 / 2)) (aux_lem_31633 h).1.symm
    (aux_lem_31633 h).2.symm
  have aux_sym_4773 := fun s t => aux_sym_5591.box aux_sym_2786 (par _ (nnreal_lem_22 h s).symm (nnreal_lem_22 Z.aux_sym_9629 s))
    (par _ (nnreal_lem_22 X.aux_sym_9629 t).symm (nnreal_lem_22 h.symm t))
  have zero := (aux_lem_24100 (X.aux_lem_15396 hst.symm) (Z.aux_lem_15396 hst) (aux_lem_21263 h hst).symm (aux_lem_21263 h hst.symm)).1
  rw [aux_eq_lem_10763 h, aux_eq_lem_10763 h, nnrealDef_72,
    aux_sym_5591.aux_eq_lem_10110 aux_sym_2786 aux_sym_2786 (aux_sym_4773 s t) (aux_sym_4773 t s) (aux_sym_4773 s t) (aux_sym_4773 t s) (aux_lem_7677 aux_sym_2786), zero, aux_sym_3680]

theorem AuxNs1288.aux_sym_3472 (hf : AuxNs1288 Z X) (h : AuxNs415 Z X) {s t u} (hst : s ≠ t) (aux_sym_10045 : s ≠ u) :
    Z.F (zmodDef_275 s) ⊞₂ X.H (auxDef_13650 t) = Z.F (zmodDef_275 s) ⊞₂ X.H (auxDef_13650 u) := by
  rw [aux_eq_lem_10763 h, aux_eq_lem_10763 h, hf s t u hst aux_sym_10045]

theorem aux_eq_lem_2511 {d : auxDef_270 p} {φ φ' : AuxNs781 p} (hφ : AuxNs5229 p φ) (hφ' : AuxNs5229 p φ') (hd : φ d = 1)
    (hd' : φ' d = 1) (ne : φ ≠ φ') :
    ∃ g : AuxNs6406 p, g.1 (e p 0) = d ∧ aux_decl_593 g (finsuppDef_53 p 0) = φ ∧ aux_decl_593 g (finsuppDef_53 p 0 - finsuppDef_53 p 1) = φ' := by
  have hψ : AuxNs5229 p (φ - φ') := ⟨sub_ne_zero.2 ne, by
    filter_upwards [hφ.2, hφ'.2] with n h₁ h₂
    simp [h₁, h₂]⟩
  obtain ⟨v, aux_sym_6589⟩ := LinearMap.surjective_of_ne_zero hψ.1 1
  obtain ⟨g, hg⟩ := AuxNs6406.aux_lem_30523 ![d, v - φ v • d] ![φ, φ - φ'] (by simp [Fin.forall_fin_two, hφ, hψ])
    (by simpa [Fin.forall_fin_two, hd, hd'] using aux_sym_6589)
  refine ⟨g, (hg 0).1, (hg 0).2, ?_⟩
  rw [aux_decl_593, LinearMap.sub_comp]
  exact (congrArg₂ (· - ·) (hg 0).2 (hg 1).2).trans (sub_sub_cancel φ φ')

theorem AuxNs1288.aux_sym_198 (hf : AuxNs1288 Z X) (h : AuxNs415 Z X) {d : auxDef_270 p} {φ φ' : AuxNs781 p} (hφ : AuxNs5229 p φ)
    (hφ' : AuxNs5229 p φ') (hd : φ d ≠ 0) (hd' : φ' d ≠ 0) : Z.F d ⊞₂ X.H φ = Z.F d ⊞₂ X.H φ' := by
  rw [← X.aux_sym_6056 _ φ (inv_ne_zero hd), ← X.aux_sym_6056 _ φ' (inv_ne_zero hd')]
  by_contra ne
  obtain ⟨g, h₀, h₁, h₂⟩ := aux_eq_lem_2511 (d := d) (hφ.smul (inv_ne_zero hd)) (hφ'.smul (inv_ne_zero hd'))
    (by simp [hd]) (by simp [hd']) fun e => ne (by rw [e])
  have key := congrArg (a.aux_sym_4638 g) (hf.aux_sym_3472 h zmod_ne_lem_2 zero_ne_one')
  rw [aux_eq_lem_15705, aux_eq_lem_15705, Z.fld_196 g _ (ne_zero_of_zmod_lem_21 _), X.fld_2958 g _ (of_zmod_lem_49 _), X.fld_2958 g _ (of_zmod_lem_49 _),
    zmod_eq_lem_25, zmod_eq_lem_68, h₀] at key
  exact ne (h₁ ▸ h₂ ▸ key)

def auxDef_12669 (d : auxDef_270 p) : AuxNs781 p := Classical.epsilon fun φ => AuxNs5229 p φ ∧ φ d ≠ 0
theorem aux_ne_zero_lem_251 {d : auxDef_270 p} (hd : d ≠ 0) : AuxNs5229 p (auxDef_12669 d) ∧ auxDef_12669 d d ≠ 0 := by
  obtain ⟨φ, hφ, h⟩ := aux_lem_29244 ![d] (by simpa using hd)
  exact Classical.epsilon_spec (p := fun φ => AuxNs5229 p φ ∧ φ d ≠ 0)
    ⟨φ 0, hφ 0, by simpa using (h 0 0).trans_ne one_ne_zero⟩
def auxDef_8879 (Z X : AuxNs112 a) (d : auxDef_270 p) : M.F := Z.F d ⊞₂ X.H (auxDef_12669 d)

section AuxNs6656
variable (hf : AuxNs1288 Z X) (h : AuxNs415 Z X)
include hf h
theorem AuxNs1288.aux_eq_lem_3070 {d : auxDef_270 p} {φ : AuxNs781 p} (hφ : AuxNs5229 p φ) (hd : φ d ≠ 0) :
    auxDef_8879 Z X d = Z.F d ⊞₂ X.H φ := by
  have hd' := aux_ne_zero_lem_251 (d := d) fun e => hd (by rw [e, map_zero])
  exact hf.aux_sym_198 h hd'.1 hφ hd'.2 hd
theorem AuxNs1288.aux_eq_lem_7081 (i : ℕ) : auxDef_8879 Z X (e p i) = Z.f i ⊞₂ X.h i :=
  hf.aux_eq_lem_3070 h (aux_lem_23404 i) (by simp)
theorem AuxNs1288.aux_eq_lem_14803 (g : AuxNs6406 p) (d) (hd : d ≠ 0) : a.aux_sym_4638 g (auxDef_8879 Z X d) = auxDef_8879 Z X (g.1 d) := by
  obtain ⟨hφ, h₁⟩ := aux_ne_zero_lem_251 hd
  rw [hf.aux_eq_lem_3070 h (d := g.1 d) (hφ.aux_decl_593 g) (by simpa using h₁), auxDef_8879, aux_eq_lem_15705, Z.fld_196 g d hd, X.fld_2958 g _ hφ]
theorem AuxNs1288.eq_of_zmod_lem_346 (c : ZMod p) (d) (hc : c ≠ 0) : auxDef_8879 Z X (c • d) = auxDef_8879 Z X d := by
  rcases eq_or_ne d 0 with rfl | hd
  · rw [_root_.smul_zero]
  obtain ⟨hφ, h₁⟩ := aux_ne_zero_lem_251 hd
  rw [hf.aux_eq_lem_3070 h hφ (by simp [hc, h₁]), Z.aux_sym_3689 c d hc, auxDef_8879]
theorem AuxNs1288.aux_lem_28988 : auxDef_8879 Z X (e p 0 + e p 1) ⊞₂ auxDef_8879 Z X (e p 1) =
    auxDef_8879 Z X (e p 0) ⊞₂ auxDef_8879 Z X (e p 1) := by
  have key : ∀ {s t}, s ≠ t → auxDef_8879 Z X (zmodDef_275 s) ⊞₂ auxDef_8879 Z X (zmodDef_275 t) = nnrealDef_72 Z X ⊞₂ nnrealDef_72 Z X := fun hst => by
    rw [hf.aux_eq_lem_3070 h (of_zmod_lem_49 _) (mt iff_of_zmod_lem_13.1 hst.symm),
      hf.aux_eq_lem_3070 h (of_zmod_lem_49 _) (mt iff_of_zmod_lem_13.1 hst), aux_lem_17602 h hst]
  have := (key zmod_ne_lem_13.symm).trans (key zmod_ne_lem_2).symm
  rwa [zmod_eq_lem_25, zmod_eq_lem_157] at this
end AuxNs6656

theorem aux_lem_22008 (X : AuxNs112 a) (i : ℕ) : aux_sym_6440.aux_sym_9799 (X.f i) (X.h i) := X.aux_sym_1109 (aux_lem_23404 i) (by simp)
theorem aux_lem_29025 (h : AuxNs415 Z X) (i j : ℕ) : aux_sym_5591 (X.f i) (X.h i) (Z.f j) :=
  (aux_lem_22008 X i).aux_iff_lem_232.1 (h.of_zmod_lem_89 (aux_lem_23404 i) (by simp) (aux_ne_zero_lem_5 j)
    ((eq_or_ne i j).elim (fun e => .inr ⟨1, by simp [e]⟩) fun ne => .inl (by simp [ne])))
theorem aux_lem_19216 (h : AuxNs415 Z X) (i j : ℕ) : aux_sym_5591 (X.f i) (X.h i) (Z.h j) :=
  (aux_lem_22008 X i).aux_iff_lem_232.1 (h.of_zmod_lem_146 (aux_lem_23404 i) (by simp) (aux_lem_23404 j)
    ((eq_or_ne j i).elim (fun e => .inr ⟨1, by simp [e]⟩) fun ne => .inl (by simp [ne])))
theorem aux_lem_13704 (h : AuxNs415 Z X) {i j : ℕ} (ne : j ≠ i) : aux_sym_6129 (Z.f i) (X.h j) = 0 := by
  rw [h.aux_lem_32212 (aux_lem_23404 j) (aux_ne_zero_lem_5 i), ite_eq_left (by simp [ne])]
theorem aux_eq_zero_lem_1680 (h : AuxNs415 Z X) : aux_sym_6129 (Z.f 0) (X.f 1) = 0 := by
  have := aux_lem_29025 h 1 0
  rwa [aux_sym_5591, aux_lem_13704 h one_ne_zero, add_zero] at this
theorem aux_eq_zero_lem_1472 (h : AuxNs415 Z X) : aux_sym_6129 (Z.h 0) (X.h 1) = 0 := by
  have := aux_lem_19216 h 1 0
  rwa [aux_sym_5591, aux_sym_876, aux_lem_13704 h.symm zero_ne_one, zero_add] at this

def AuxNs1288.aux_sym_8482 (hf : AuxNs1288 Z X) (h : AuxNs415 Z X) : AuxNs6656 a where
  F := auxDef_8879 Z X
  fld_196 := hf.aux_eq_lem_14803 h
  aux_sym_3689 := hf.eq_of_zmod_lem_346 h
  mean := by rw [hf.aux_eq_lem_7081 h, aux_sym_6440.aux_eq_lem_2289, Z.mean, X.aux_lem_19306 (aux_lem_23404 0), add_zero]
  aux_sym_4337 := by
    rw [hf.aux_eq_lem_7081 h, hf.aux_eq_lem_7081 h, aux_sym_5591.aux_lem_29122 (aux_lem_22008 X 0).symm (aux_lem_22008 X 1).symm (aux_lem_29025 h 0 0).symm
      (aux_lem_29025 h 0 1).symm (aux_lem_19216 X.aux_sym_9629 0 1).symm (aux_lem_29025 h 1 0).symm (aux_lem_29025 h 1 1).symm
      (aux_lem_19216 X.aux_sym_9629 1 0).symm, Z.aux_sym_4337, X.fld_1046, aux_sym_876, aux_lem_13704 h zero_ne_one, aux_lem_13704 h one_ne_zero]
    ring
  aux_sym_4246 := hf.aux_lem_28988 h

theorem AuxNs1288.le (hf : AuxNs1288 Z X) (h : AuxNs415 Z X) : Le X Z := by
  have aux_sym_8653 : ∀ i, (hf.aux_sym_8482 h).F (e p i) = Z.f i ⊞₂ X.h i := hf.aux_eq_lem_7081 h
  have aux_sym_2954 : ∀ i, (hf.aux_decl_343.aux_sym_8482 h.aux_decl_343).F (e p i) = Z.h i ⊞₂ X.f i := fun i =>
    (hf.aux_decl_343.aux_eq_lem_7081 h.aux_decl_343 i).trans (by rw [aux_eq_lem_2885, aux_eq_lem_13608])
  refine (aux_eq_lem_8771 (hf.aux_sym_8482 h) (hf.aux_decl_343.aux_sym_8482 h.aux_decl_343) ?_ ?_).elim fun Y ⟨hF, hH⟩ => ?_
  rotate_left 2
  · have aux_sym_886 : ∀ i, Y.f i = Z.f i ⊞₂ X.h i := fun i => (hF _).trans (aux_sym_8653 i)
    have yh : ∀ i, Y.h i = Z.h i ⊞₂ X.f i := fun i => by rw [← aux_sym_2954, AuxNs112.h, hH _ (aux_lem_23404 i), aux_eq_lem_10245]
    have kf : ∀ i, X.auxDef_9106 0 (Y.f i) := fun i => X.aux_sym_2786.aux_iff_lem_232.2 <|
      aux_sym_886 i ▸ aux_sym_5591.box X.aux_sym_2786 (aux_lem_29025 h 0 i) (aux_lem_19216 X.aux_sym_9629 0 i)
    have aux_sym_2565 : ∀ i, X.auxDef_9106 0 (Y.h i) := fun i => X.aux_sym_2786.aux_iff_lem_232.2 <|
      yh i ▸ aux_sym_5591.box X.aux_sym_2786 (aux_lem_19216 h 0 i) (aux_lem_29025 X.aux_sym_9629 0 i)
    refine ⟨Y, AuxNs415.symm ⟨kf 0, aux_sym_2565 0, kf 1, aux_sym_2565 1⟩, ?_, ?_⟩
    · rw [aux_sym_886, aux_sym_7494, aux_sym_5591.aux_lem_114 X.aux_sym_2786.symm (aux_lem_29025 h 0 0).symm]
    · rw [yh, aux_sym_7494, aux_sym_5591.aux_lem_114 X.aux_sym_2786 (aux_lem_19216 h 0 0)]
  · rw [aux_sym_8653, aux_sym_2954]
    exact (aux_lem_24100 X.aux_sym_2786.symm Z.aux_sym_2786 (aux_lem_29025 h 0 0).symm (aux_lem_19216 h 0 0).symm).1
  · rw [aux_sym_8653, aux_sym_2954, aux_sym_5591.aux_lem_29122 (aux_lem_22008 X 0).symm (aux_lem_22008 X 1) (aux_lem_29025 h 0 0).symm (aux_lem_19216 h 0 1).symm
      (aux_lem_29025 X.aux_sym_9629 0 1).symm (aux_lem_29025 h 1 0) (aux_lem_19216 h 1 1) (aux_lem_19216 X.aux_sym_9629 1 0), Z.fld_2261,
      aux_eq_zero_lem_1472 h.symm, aux_eq_zero_lem_1680 h, aux_sym_876, aux_lem_13704 X.aux_sym_9629 zero_ne_one]
    ring

end aux_sym_4249.aux_sym_1256.AuxNs5992
