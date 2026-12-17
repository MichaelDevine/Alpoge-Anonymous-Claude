module

public import Proofs.Measure.MeasureZmodPrimeNe2
import Proofs.Measure.MeasurableMeasureIntegrableEq41

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs5992
open aux_sym_10020 AuxNs355 AuxNs112
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M : aux_sym_3844.{0} K} {a : AuxStruct247 (AuxNs6406 p) M}
  {X Y Z : AuxNs112 a}

theorem nnreal_lem_22 (h : AuxNs415 Z X) (s) :
    aux_sym_5591 ((1 / 2 : ℝ≥0) • X.V) ((1 / 2 : ℝ≥0) • X.V') (Z.aux_sym_9018 s) :=
  (X.aux_lem_27520.aux_iff_lem_232.1 (h.aux_lem_11901 s).1).aux_lem_238 _

theorem aux_lem_31633 (h : AuxNs415 Z X) :
    aux_sym_5591 ((1 / 2 : ℝ≥0) • X.V) ((1 / 2 : ℝ≥0) • X.V') ((1 / 2 : ℝ≥0) • Z.V) ∧
    aux_sym_5591 ((1 / 2 : ℝ≥0) • X.V) ((1 / 2 : ℝ≥0) • X.V') ((1 / 2 : ℝ≥0) • Z.V') := by
  have k := fun s => (h.aux_lem_11901 s).2
  have aux_sym_9048 := X.aux_lem_27520.aux_lem_29127 (k ((0 : ZMod p) : OnePoint (ZMod p))).1 (k OnePoint.infty).1
  have h_step_42746 := X.aux_lem_27520.aux_lem_29127 (k OnePoint.infty).2 (k ((0 : ZMod p) : OnePoint (ZMod p))).2
  simp only [zmod_eq_lem_25, zmod_eq_lem_23] at aux_sym_9048 h_step_42746
  exact ⟨((X.aux_lem_27520.aux_iff_lem_232.1 aux_sym_9048).smul _).aux_lem_238 _,
    ((X.aux_lem_27520.aux_iff_lem_232.1 h_step_42746).smul _).aux_lem_238 _⟩

def nnrealDef_72 (Z X : AuxNs112 a) : M.F := (1 / 2 : ℝ≥0) • Z.V ⊞₂ (1 / 2 : ℝ≥0) • X.V'

theorem aux_eq_lem_10763 (h : AuxNs415 Z X) (s t) :
    Z.F (zmodDef_275 s) ⊞₂ X.H (auxDef_13650 t) = (Z.aux_sym_9018 s ⊞₂ X.aux_sym_9018 t) ⊞₂ nnrealDef_72 Z X := by
  rw [← (Z.nnreal_eq_lem_35 s).1, ← (X.nnreal_eq_lem_35 t).2, aux_sym_5591.aux_eq_lem_10110 (Z.aux_lem_27520.smul _)
    (X.aux_lem_27520.symm.smul _) (nnreal_lem_22 Z.aux_sym_9629 s) (nnreal_lem_22 h.symm t) (nnreal_lem_22 h s).symm
    (nnreal_lem_22 X.aux_sym_9629 t).symm (aux_lem_31633 h).1.symm, nnrealDef_72]

theorem aux_lem_17602 (h : AuxNs415 Z X) {s t} (hst : s ≠ t) :
    (Z.F (zmodDef_275 s) ⊞₂ X.H (auxDef_13650 t)) ⊞₂ (Z.F (zmodDef_275 t) ⊞₂ X.H (auxDef_13650 s)) =
      nnrealDef_72 Z X ⊞₂ nnrealDef_72 Z X := by
  have o : nnrealDef_72 Z X ⊞₂ ((1 / 2 : ℝ≥0) • Z.V' ⊞₂ (1 / 2 : ℝ≥0) • X.V) = 0 :=
    (aux_lem_24100 (X.aux_lem_27520.symm.smul _) (Z.aux_lem_27520.smul _) (aux_lem_31633 h).1.symm (aux_lem_31633 h).2.symm).1
  have k : ∀ s t, aux_sym_5591 (nnrealDef_72 Z X) ((1 / 2 : ℝ≥0) • Z.V' ⊞₂ (1 / 2 : ℝ≥0) • X.V)
      (Z.aux_sym_9018 s ⊞₂ X.aux_sym_9018 t) := fun s t =>
    (aux_lem_24100 (X.aux_lem_27520.symm.smul _) (Z.aux_lem_27520.smul _) (aux_lem_31633 h).1.symm (aux_lem_31633 h).2.symm).2 _
      (aux_sym_5591.box (X.aux_lem_27520.smul _) (nnreal_lem_22 h s) (nnreal_lem_22 X.aux_sym_9629 t)).symm
      (aux_sym_5591.box (Z.aux_lem_27520.smul _) (nnreal_lem_22 Z.aux_sym_9629 s) (nnreal_lem_22 h.symm t))
  rw [aux_eq_lem_10763 h, aux_eq_lem_10763 h, aux_sym_5591.aux_eq_lem_10110 o o (k s t) (k t s) (k s t) (k t s) (aux_lem_7677 o),
    (aux_lem_24100 (X.aux_lem_15396 hst.symm) (Z.aux_lem_15396 hst) (aux_lem_30185 h hst.symm) (aux_lem_21263 h hst.symm)).1,
    aux_sym_3680]

theorem AuxNs1288.aux_sym_3472 (hf : AuxNs1288 Z X) (h : AuxNs415 Z X) {s t u} (hst : s ≠ t) (aux_sym_10045 : s ≠ u) :
    Z.F (zmodDef_275 s) ⊞₂ X.H (auxDef_13650 t) = Z.F (zmodDef_275 s) ⊞₂ X.H (auxDef_13650 u) := by
  rw [aux_eq_lem_10763 h, aux_eq_lem_10763 h, hf s t u hst aux_sym_10045]

theorem aux_eq_lem_2511 {d : auxDef_270 p} {φ φ' : AuxNs781 p} (hφ : AuxNs5229 p φ) (hφ' : AuxNs5229 p φ')
    (hd : φ d = 1) (hd' : φ' d = 1) (ne : φ ≠ φ') :
    ∃ g : AuxNs6406 p, g.1 (e p 0) = d ∧ aux_decl_593 g (finsuppDef_53 p 0) = φ ∧
      aux_decl_593 g (finsuppDef_53 p 0 - finsuppDef_53 p 1) = φ' := by
  obtain ⟨v, aux_sym_6589⟩ := DFunLike.ne_iff.1 (sub_ne_zero.2 ne)
  obtain ⟨w, hw⟩ : ∃ w, φ w - φ' w = 1 := ⟨((φ - φ') v)⁻¹ • v, by
    rw [← LinearMap.sub_apply, map_smul, smul_eq_mul, inv_mul_cancel₀ aux_sym_6589]⟩
  obtain ⟨g, hg⟩ := AuxNs6406.aux_lem_30523 ![d, w - φ w • d] ![φ, φ - φ'] (fun i => by
      fin_cases i
      exacts [hφ, ⟨sub_ne_zero.2 ne, (hφ.2.and hφ'.2).mono fun n hn => by simp [hn.1, hn.2]⟩])
    fun i j => by
      fin_cases i <;> fin_cases j <;> simp [hd, hd']
      linear_combination hw
  refine ⟨g, (hg 0).1, (hg 0).2, ?_⟩
  simpa [LinearMap.sub_comp] using congrArg₂ (· - ·) (hg 0).2 (hg 1).2

theorem AuxNs1288.aux_sym_198 (hf : AuxNs1288 Z X) (h : AuxNs415 Z X) {d : auxDef_270 p} {φ φ' : AuxNs781 p}
    (hφ : AuxNs5229 p φ) (hφ' : AuxNs5229 p φ') (hd : φ d ≠ 0) (hd' : φ' d ≠ 0) :
    Z.F d ⊞₂ X.H φ = Z.F d ⊞₂ X.H φ' := by
  rw [← X.aux_sym_6056 _ φ (inv_ne_zero hd), ← X.aux_sym_6056 _ φ' (inv_ne_zero hd')]
  by_cases hc : (φ d)⁻¹ • φ = (φ' d)⁻¹ • φ'
  · rw [hc]
  obtain ⟨g, h₀, h₁, h₂⟩ := aux_eq_lem_2511 (d := d) (hφ.smul (inv_ne_zero hd))
    (hφ'.smul (inv_ne_zero hd')) (by simp [hd]) (by simp [hd']) hc
  have key := hf.aux_sym_3472 h zmod_ne_lem_2 (zero_ne_one' (p := p))
  have e₁ : X.H ((φ d)⁻¹ • φ) = a.aux_sym_4638 g (X.H (auxDef_13650 OnePoint.infty)) :=
    (congrArg X.H h₁.symm).trans (X.fld_2958 g (auxDef_13650 OnePoint.infty) (of_zmod_lem_49 _)).symm
  have e₂ : X.H ((φ' d)⁻¹ • φ') = a.aux_sym_4638 g (X.H (auxDef_13650 ((1 : ZMod p) : OnePoint (ZMod p)))) := by
    rw [X.fld_2958 g _ (of_zmod_lem_49 _), zmod_eq_lem_68]; exact congrArg X.H h₂.symm
  rw [zmod_eq_lem_25] at key; rw [e₁, e₂, ← h₀, ← Z.fld_196 g _ (aux_ne_zero_lem_5 0), ← aux_eq_lem_15705, ← aux_eq_lem_15705, key]

def auxDef_12669 (d : auxDef_270 p) : AuxNs781 p := Classical.epsilon fun φ => AuxNs5229 p φ ∧ φ d ≠ 0
theorem aux_ne_zero_lem_251 {d : auxDef_270 p} (hd : d ≠ 0) : AuxNs5229 p (auxDef_12669 d) ∧ auxDef_12669 d d ≠ 0 := by
  obtain ⟨n, hn⟩ := Finsupp.ne_iff.1 hd
  exact Classical.epsilon_spec (p := fun φ : AuxNs781 p => AuxNs5229 p φ ∧ φ d ≠ 0)
    ⟨finsuppDef_53 p n, aux_lem_23404 n, hn⟩

def auxDef_8879 (Z X : AuxNs112 a) (d : auxDef_270 p) : M.F := Z.F d ⊞₂ X.H (auxDef_12669 d)

section AuxNs6656
variable (hf : AuxNs1288 Z X) (h : AuxNs415 Z X)
include hf h
theorem AuxNs1288.aux_eq_lem_3070 {d : auxDef_270 p} {φ : AuxNs781 p} (hφ : AuxNs5229 p φ) (hd : φ d ≠ 0) :
    auxDef_8879 Z X d = Z.F d ⊞₂ X.H φ :=
  have hd₀ : d ≠ 0 := by rintro rfl; exact hd (map_zero φ)
  hf.aux_sym_198 h (aux_ne_zero_lem_251 hd₀).1 hφ (aux_ne_zero_lem_251 hd₀).2 hd

theorem AuxNs1288.aux_eq_lem_7081 (i : ℕ) : auxDef_8879 Z X (e p i) = Z.f i ⊞₂ X.h i :=
  hf.aux_eq_lem_3070 h (aux_lem_23404 i) (by simp)

theorem AuxNs1288.aux_eq_lem_14803 (g : AuxNs6406 p) (d) (hd : d ≠ 0) :
    a.aux_sym_4638 g (auxDef_8879 Z X d) = auxDef_8879 Z X (g.1 d) := by
  obtain ⟨hφ, h_step_20666⟩ := aux_ne_zero_lem_251 hd
  rw [auxDef_8879, aux_eq_lem_15705, Z.fld_196 g d hd, X.fld_2958 g _ hφ]
  exact (hf.aux_eq_lem_3070 h (hφ.aux_decl_593 g) (by simpa using h_step_20666)).symm

theorem AuxNs1288.eq_of_zmod_lem_346 (c : ZMod p) (d) (hc : c ≠ 0) : auxDef_8879 Z X (c • d) = auxDef_8879 Z X d := by
  by_cases hd : d = 0
  · rw [hd, _root_.smul_zero]
  obtain ⟨hφ, h_step_20666⟩ := aux_ne_zero_lem_251 hd
  rw [hf.aux_eq_lem_3070 h hφ (by simp [h_step_20666, hc]), Z.aux_sym_3689 c d hc, auxDef_8879]

theorem AuxNs1288.aux_lem_28988 : auxDef_8879 Z X (e p 0 + e p 1) ⊞₂ auxDef_8879 Z X (e p 1) =
    auxDef_8879 Z X (e p 0) ⊞₂ auxDef_8879 Z X (e p 1) := by
  have k : ∀ s t, s ≠ t → auxDef_8879 Z X (zmodDef_275 s) ⊞₂ auxDef_8879 Z X (zmodDef_275 t) = nnrealDef_72 Z X ⊞₂ nnrealDef_72 Z X :=
    fun s t hst => by
      rw [hf.aux_eq_lem_3070 h (of_zmod_lem_49 t) (mt iff_of_zmod_lem_13.1 hst.symm),
        hf.aux_eq_lem_3070 h (of_zmod_lem_49 s) (mt iff_of_zmod_lem_13.1 hst), aux_lem_17602 h hst]
  rw [← zmod_eq_lem_157, ← zmod_eq_lem_25]
  exact (k _ _ zmod_ne_lem_13.symm).trans (k _ _ zmod_ne_lem_2).symm

end AuxNs6656

theorem aux_lem_22008 (X : AuxNs112 a) (i : ℕ) : aux_sym_6440.aux_sym_9799 (X.f i) (X.h i) :=
  X.aux_sym_1109 (aux_lem_23404 i) (by simp)

theorem aux_lem_29025 (h : AuxNs415 Z X) (i j : ℕ) : aux_sym_5591 (X.f i) (X.h i) (Z.f j) := by
  refine (aux_lem_22008 X i).aux_iff_lem_232.1 (h.of_zmod_lem_89 (aux_lem_23404 i) (by simp) (aux_ne_zero_lem_5 j) ?_)
  rcases eq_or_ne i j with rfl | hij
  exacts [.inr ⟨1, (_root_.one_smul _ _).symm⟩, .inl (by simp [hij])]

theorem aux_lem_19216 (h : AuxNs415 Z X) (i j : ℕ) : aux_sym_5591 (X.f i) (X.h i) (Z.h j) := by
  refine (aux_lem_22008 X i).aux_iff_lem_232.1 (h.of_zmod_lem_146 (aux_lem_23404 i) (by simp) (aux_lem_23404 j) ?_)
  rcases eq_or_ne i j with rfl | hij
  exacts [.inr ⟨1, (_root_.one_smul _ _).symm⟩, .inl (by simp [Ne.symm hij])]

theorem aux_lem_13704 (h : AuxNs415 Z X) {i j : ℕ} (ne : j ≠ i) : aux_sym_6129 (Z.f i) (X.h j) = 0 := by
  rw [h.aux_lem_32212 (aux_lem_23404 j) (aux_ne_zero_lem_5 i)]; simp [ne]

theorem aux_eq_zero_lem_1680 (h : AuxNs415 Z X) : aux_sym_6129 (Z.f 0) (X.f 1) = 0 :=
  h.eq_zero_of_lin_indep_zmod_lem_3 (LinearIndependent.pair_iff.2 fun s t hst =>
    ⟨by simpa using congrArg (finsuppDef_53 p 0) hst, by simpa using congrArg (finsuppDef_53 p 1) hst⟩)

theorem aux_eq_zero_lem_1472 (h : AuxNs415 Z X) : aux_sym_6129 (Z.h 0) (X.h 1) = 0 :=
  h.eq_zero_of_lin_indep_zmod_lem_2 (aux_lem_23404 0) (aux_lem_23404 1) (LinearIndependent.pair_iff.2 fun s t hst =>
    ⟨by simpa using LinearMap.congr_fun hst (e p 0),
      by simpa using LinearMap.congr_fun hst (e p 1)⟩)

def AuxNs1288.aux_sym_8482 (hf : AuxNs1288 Z X) (h : AuxNs415 Z X) : AuxNs6656 a where
  F := auxDef_8879 Z X
  fld_196 := hf.aux_eq_lem_14803 h
  aux_sym_3689 := hf.eq_of_zmod_lem_346 h
  mean := by rw [hf.aux_eq_lem_7081 h, aux_sym_6440.aux_eq_lem_2289, Z.mean, X.aux_lem_19306 (aux_lem_23404 0), add_zero]
  aux_sym_4337 := by
    rw [hf.aux_eq_lem_7081 h, hf.aux_eq_lem_7081 h, aux_sym_5591.aux_lem_29122 (aux_lem_22008 X 0).symm (aux_lem_22008 X 1).symm
      (aux_lem_29025 h 0 0).symm (aux_lem_29025 h 0 1).symm (aux_lem_19216 X.aux_sym_9629 0 1).symm (aux_lem_29025 h 1 0).symm
      (aux_lem_29025 h 1 1).symm (aux_lem_19216 X.aux_sym_9629 1 0).symm, Z.aux_sym_4337, X.fld_1046, aux_sym_876,
      aux_lem_13704 h zero_ne_one, aux_lem_13704 h one_ne_zero]; ring
  aux_sym_4246 := hf.aux_lem_28988 h

theorem AuxNs1288.le (hf : AuxNs1288 Z X) (h : AuxNs415 Z X) : Le X Z := by
  have hQ : ∀ i, (hf.aux_sym_8482 h).F (e p i) = Z.f i ⊞₂ X.h i := hf.aux_eq_lem_7081 h
  have hQ' : ∀ i, (hf.aux_decl_343.aux_sym_8482 h.aux_decl_343).F (e p i) = Z.h i ⊞₂ X.f i := fun i =>
    (hf.aux_decl_343.aux_eq_lem_7081 h.aux_decl_343 i).trans (by rw [aux_eq_lem_2885, aux_eq_lem_13608])
  have o : aux_sym_6440.aux_sym_9799 (Z.f 0 ⊞₂ X.h 0) (Z.h 0 ⊞₂ X.f 0) :=
    (aux_lem_24100 (aux_lem_22008 X 0).symm Z.aux_sym_2786 (aux_lem_29025 h 0 0).symm (aux_lem_19216 h 0 0).symm).1
  obtain ⟨D, hF, hH⟩ := aux_eq_lem_8771 (hf.aux_sym_8482 h) (hf.aux_decl_343.aux_sym_8482 h.aux_decl_343)
    (by rw [hQ, hQ']; exact o)
    (by
      rw [hQ, hQ', aux_sym_5591.aux_lem_29122 (aux_lem_22008 X 0).symm (aux_lem_22008 X 1) (aux_lem_29025 h 0 0).symm
        (aux_lem_19216 h 0 1).symm (aux_lem_29025 X.aux_sym_9629 0 1).symm (aux_lem_29025 h 1 0) (aux_lem_19216 h 1 1)
        (aux_lem_19216 X.aux_sym_9629 1 0), Z.fld_2261, aux_eq_zero_lem_1472 h.symm, aux_eq_zero_lem_1680 h, aux_sym_876 (X.h 0),
        aux_lem_13704 X.aux_sym_9629 zero_ne_one]; simp)
  have hD : ∀ i, D.f i = Z.f i ⊞₂ X.h i := fun i => (hF _).trans (hQ i)
  have hD' : ∀ i, D.h i = Z.h i ⊞₂ X.f i := fun i => by
    show D.H (finsuppDef_53 p i) = _; rw [hH _ (aux_lem_23404 i), aux_eq_lem_10245, hQ']
  have k : ∀ z, aux_sym_5591 (Z.f 0) (Z.h 0) z → aux_sym_5591 (X.h 0) (X.f 0) z → D.auxDef_9106 0 z := fun z hz hx => by
    show aux_sym_6440.AuxNs5301 (D.f 0) (D.h 0) z; rw [hD, hD']
    exact o.aux_iff_lem_232.2
      ((aux_lem_24100 (aux_lem_22008 X 0).symm Z.aux_sym_2786 (aux_lem_29025 h 0 0).symm (aux_lem_19216 h 0 0).symm).2 _ hx hz)
  refine ⟨D, ⟨k _ (aux_lem_29025 h.symm 0 0) (aux_lem_29025 X.aux_sym_9629 0 0).symm,
    k _ (aux_lem_19216 h.symm 0 0) (aux_lem_19216 X.aux_sym_9629 0 0).symm, k _ (aux_lem_29025 h.symm 0 1)
    (aux_lem_29025 X.aux_sym_9629 0 1).symm, k _ (aux_lem_19216 h.symm 0 1) (aux_lem_19216 X.aux_sym_9629 0 1).symm⟩, ?_, ?_⟩
  · rw [hD, aux_sym_7494 (X.f 0), aux_sym_5591.aux_lem_114 (aux_lem_22008 X 0).symm (aux_lem_29025 h 0 0).symm]
  · rw [hD', aux_sym_7494 (X.h 0), aux_sym_5591.aux_lem_114 (aux_lem_22008 X 0) (aux_lem_19216 h 0 0)]

end aux_sym_4249.aux_sym_1256.AuxNs5992
