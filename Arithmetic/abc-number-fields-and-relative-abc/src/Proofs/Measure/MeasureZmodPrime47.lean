module
public import Proofs.Measure.MeasureSubmoduleZmod
public import Proofs.ZMod.ZmodPrimeNnrealDefs
public import Proofs.Measure.MeasureMatrixZmodEq2
import Proofs.ZMod.ZmodPrimeNnreal3
import Proofs.Measure.MeasureZmodPrime45
import Proofs.Measure.MeasureLinIndepZmodEq

@[expose] public section
open scoped NNReal BigOperators
set_option linter.unusedSectionVars false
noncomputable section
namespace aux_sym_4249.AuxNs4096
open aux_sym_10020 aux_sym_1256
variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} {D : AuxNs413 W}

def aux_sym_5108 (D : AuxNs413 W) (n : ℕ) : aux_sym_6687 W n := nnreal_aux_3 D n fun _ => 1 - nnrealIndicatorDef_3 p

open aux_sym_4249.aux_sym_1256.aux_sym_4366 in
private theorem aux_lem_12908 [W.IsDense] {n j : ℕ} (hj : j ≤ n) {E : aux_sym_1797 → ZMod (p ^ n)} (hE : AuxNs2909 E) {x : W.M.F}
    (hx : aux_sym_34 (aux_sym_27 p j ∘ E) x) : aux_sym_6129 (aux_sym_9505 W E) x = aux_sym_6129 (aux_sym_9505 W (aux_sym_27 p j ∘ E)) x := by
  obtain ⟨B, hB⟩ := hE.aux_exists_lem_448
  obtain ⟨B₁, B₂, split, h₁, h₂⟩ := finset_exists_lem_4 hE hB (Finset.range_subset_range.2 hj)
  obtain ⟨u, u', ind⟩ := aux_sym_3104.1 (finset_lem_33 hE (Finset.range_subset_range.2 hj))
  have fix : aux_sym_34 (aux_sym_7883 p (Finset.range j) E) x :=
    hx.mono (aux_lem_27010 fun _ _ e => (aux_sym_10264 hj).2 (by simpa using e))
  rw [← hB.top, split.aux_sym_1207.1, h₁.top, h₂.top, aux_sym_7494,
    aux_eq_lem_10659 ind.symm (aux_lem_13361 u'.1) (aux_sym_9660 u'.1) (aux_sym_9660 u.1) fix, ← aux_sym_8835 hj]

namespace aux_sym_10109
variable (S : aux_sym_10109 D)

def aux_sym_1281 (n : ℕ) (E : aux_sym_1797 → ZMod (p ^ n)) : Set W.M.F :=
  {x | (∃ γ j, aux_sym_8188 p γ ∧ j ≤ n ∧ x = S.G γ n j E) ∨ x = aux_sym_5108 D n E ∨ x = aux_sym_9505 W E}

def co (γ : ℝ → ℝ≥0) (lam : ℝ≥0) (n : ℕ) : aux_sym_6687 W n := fun E =>
  S.Z (lam • nnrealIndicatorDef_3 p - γ) n E ⊞₂ lam • aux_sym_5108 D n E

variable [W.IsDense] {γ γ' : ℝ → ℝ≥0} {n j j' : ℕ} {E : aux_sym_1797 → ZMod (p ^ n)} {lam : ℝ≥0}

theorem eq_of_nnreal_lem_527 (γ : ℝ → ℝ≥0) (n : ℕ) : S.G γ n n = S.Z γ n :=
  funext fun _ => congrArg (S.Z γ n) (funext fun _ => eq_of_zmod_lem_193 _)
theorem aux_eq_lem_2411 (h : j ≤ j') (h' : j' ≤ n) : (S.G γ j' j).up n = S.G γ n j := AuxNs4037.aux_lem_7278 h h' _
theorem aux_sym_478 (hγ : aux_sym_8188 p γ) (hE : AuxNs2909 E) : S.G γ n 0 E = 0 := S.zero γ _ hγ (AuxNs4037.aux_lem_6633 n.zero_le hE)
theorem aux_sym_10068 (hγ : aux_sym_8188 p γ) (hj : j ≤ n) : AuxStruct273 (S.G γ n j) := AuxNs4037.aux_lem_33210 hj (S.aux_sym_2841 γ j hγ)
theorem aux_lem_10548 (hγ : aux_sym_8188 p γ) (hj : j ≤ n) (hE : AuxNs2909 E) : aux_sym_34 (aux_sym_27 p j ∘ E) (S.G γ n j E) :=
  (S.aux_sym_2841 γ j hγ).eqv.aux_sym_35 (AuxNs4037.aux_lem_6633 hj hE)
theorem aux_sym_2542 (hγ : aux_sym_8188 p γ) (hj : j ≤ n) (β : (ZMod (p ^ n))ˣ) (hE : AuxNs2909 E) :
    S.G γ n j (fun ω => β * E ω) = S.G γ n j E := AuxNs4037.eq_of_zmod_lem_99 hj (fun β' E' => S.unit γ j β' E' hγ) β hE
theorem aux_sym_8155 (hγ : aux_sym_8188 p γ) (hj : j ≤ n) (hE : AuxNs2909 E) :
    aux_sym_7087 (aux_sym_6141 W n E) (S.G γ n j E) (nnreal_aux_3 D n (fun i => if i < j then γ else 0) E) := by
  have low := AuxNs4037.aux_lem_6633 hj hE
  rw [← lt_of_zmod_nnreal_lem_3 hj (fun _ => hγ.1) hE]
  exact aux_lem_20880 hj hE (S.aux_lem_10548 hγ hj hE) ((of_nnreal_lem_153 fun _ => hγ.1).eqv.aux_sym_35 low) (S.aux_sym_3679 γ j _ hγ low)
theorem aux_sym_3703 (hγ : aux_sym_8188 p γ) (hj : j ≤ n) (hE : AuxNs2909 E) : aux_sym_6129 (aux_sym_9505 W E) (S.G γ n j E) = j * integralPrimeNnrealDef_3 p γ :=
  (aux_lem_12908 hj hE (S.aux_lem_10548 hγ hj hE)).trans (S.mass γ j _ hγ (AuxNs4037.aux_lem_6633 hj hE))

private def low (γ : ℝ → ℝ≥0) (j : ℕ) : ℕ → ℝ → ℝ≥0 := fun i => if i < j then γ else 0

omit [W.IsDense] in
private theorem aux_lem_30232 (hγ : aux_sym_8188 p γ) (j i : ℕ) : aux_sym_5666 p (low γ j i) := by
  unfold low
  split_ifs
  exacts [hγ.1, AuxNs4970.aux_lem_25878]
omit [W.IsDense] in
private theorem aux_lem_9950 : aux_sym_5666 p (1 - nnrealIndicatorDef_3 p) := AuxNs4970.aux_lem_24873.aux_sym_60 (aux_lem_31020 (p := p)).1.1
omit [W.IsDense] in
private theorem nnreal_eq_zero_lem_12 (hγ : aux_sym_8188 p γ) (μ : ℝ) : (γ μ * (1 - nnrealIndicatorDef_3 p : ℝ → ℝ≥0) μ : ℝ) = 0 := by
  by_cases hμ : μ ∈ aux_decl_165 p
  · simp [nnrealIndicatorDef_3, hμ]
  · simp [hγ.2 μ hμ]
omit [W.IsDense] [Fact p.Prime] in
private theorem aux_eq_lem_4393 : nnrealIndicatorDef_3 p + (1 - nnrealIndicatorDef_3 p) = 1 := funext fun μ => by
  by_cases hμ : μ ∈ aux_decl_165 p <;> simp [nnrealIndicatorDef_3, hμ]
omit [W.IsDense] in
private theorem aux_sym_232 (hγ : aux_sym_8188 p γ) (le : ∀ μ, γ μ ≤ lam) : γ ≤ lam • nnrealIndicatorDef_3 p := fun μ => by
  by_cases hμ : μ ∈ aux_decl_165 p
  · simpa [nnrealIndicatorDef_3, hμ] using le μ
  · simp [hγ.2 μ hμ]
omit [W.IsDense] in
private theorem of_nnreal_lem_4 (hγ : aux_sym_8188 p γ) (lam : ℝ≥0) : aux_sym_8188 p (lam • nnrealIndicatorDef_3 p - γ) := (aux_lem_31020.smul lam).aux_sym_60 hγ.1.1

theorem aux_lem_27304 (n : ℕ) : AuxStruct273 (aux_sym_5108 D n) := of_nnreal_lem_153 fun _ => aux_lem_9950

include S in
private theorem aux_lem_11699 (hγ : aux_sym_8188 p γ) (hj : j ≤ n) (hE : AuxNs2909 E) {δ : ℕ → ℝ → ℝ≥0} (hδ : ∀ i, aux_sym_5666 p (δ i)) :
    aux_sym_6129 (nnreal_aux_3 D n (low γ j) E) (nnreal_aux_3 D n δ E) = ∑ i ∈ Finset.range j, integralPrimeNnrealDef p γ (δ i) := by
  rw [(integral_finset_eq_of_zmod_lem (aux_lem_30232 hγ j) hδ 1 hE).2.2, D.aux_sym_3515 (by have := S.aux_sym_9678; omega),
    ← Finset.sum_subset (Finset.range_mono hj) fun i _ hi => by simp [low, Finset.mem_range.not.1 hi]]
  exact Finset.sum_congr rfl fun i hi => by rw [low, ite_eq_left (Finset.mem_range.1 hi), integralPrimeNnrealDef]
include S in
private theorem aux_lem_2193 (hγ : aux_sym_8188 p γ) (hγ' : aux_sym_8188 p γ') (hj : j ≤ n) (hE : AuxNs2909 E) :
    aux_sym_6129 (nnreal_aux_3 D n (low γ j) E) (nnreal_aux_3 D n (low γ' j') E) = (min j j' : ℕ) * integralPrimeNnrealDef p γ γ' := by
  rw [S.aux_lem_11699 hγ hj hE (aux_lem_30232 hγ' j'), ← Finset.sum_subset (Finset.range_mono (min_le_left j j'))
    fun i hi hi' => by
      have : ¬i < j' := fun h => hi' (Finset.mem_range.2 (lt_min (Finset.mem_range.1 hi) h))
      simp [low, this, integralPrimeNnrealDef],
    Finset.sum_congr rfl fun i hi => by rw [low, ite_eq_left ((Finset.mem_range.1 hi).trans_le (min_le_right _ _))]]
  simp
include S in
private theorem aux_eq_zero_lem_756 (hγ : aux_sym_8188 p γ) (hj : j ≤ n) (hE : AuxNs2909 E) :
    aux_sym_6129 (nnreal_aux_3 D n (low γ j) E) (aux_sym_5108 D n E) = 0 := by
  rw [aux_sym_5108, S.aux_lem_11699 hγ hj hE fun _ => aux_lem_9950]
  simp only [integralPrimeNnrealDef, nnreal_eq_zero_lem_12 hγ, MeasureTheory.integral_zero, Finset.sum_const_zero]
include S in
private theorem aux_eq_lem_10891 (hγ : aux_sym_8188 p γ) (hj : j ≤ n) (hE : AuxNs2909 E) :
    aux_sym_6129 (nnreal_aux_3 D n (low γ j) E) (aux_sym_9505 W E) = j * integralPrimeNnrealDef_3 p γ := by
  rw [← aux_sym_10185 (D := D) hE, S.aux_lem_11699 hγ hj hE fun _ => AuxNs4970.aux_lem_24873]
  simp [integralPrimeNnrealDef, integralPrimeNnrealDef_3]

private inductive AuxStruct27 (S : aux_sym_10109 D) (n : ℕ) (E : aux_sym_1797 → ZMod (p ^ n)) : W.M.F → W.M.F → Prop
  | aux_sym_3864 {γ : ℝ → ℝ≥0} {j : ℕ} (hγ : aux_sym_8188 p γ) (hj : j ≤ n) : AuxStruct27 S n E (S.G γ n j E) (nnreal_aux_3 D n (low γ j) E)
  | aux_sym_5108 : AuxStruct27 S n E (aux_sym_5108 D n E) (aux_sym_5108 D n E)
  | top : AuxStruct27 S n E (aux_sym_9505 W E) (aux_sym_9505 W E)

omit [W.IsDense] in
private theorem aux_iff_lem_1461 {x : W.M.F} : Cone (S.aux_sym_1281 n E) x ↔ ∃ y, Span (AuxStruct27 S n E) x y := by
  constructor
  · intro h
    induction h with
    | gen h =>
      obtain ⟨γ, j, hγ, hj, rfl⟩ | rfl | rfl := h
      exacts [⟨_, .gen (.aux_sym_3864 hγ hj)⟩, ⟨_, .gen .aux_sym_5108⟩, ⟨_, .gen .top⟩]
    | zero => exact ⟨_, .zero⟩
    | box _ _ ih ih' => exact ⟨_, ih.choose_spec.box ih'.choose_spec⟩
    | smul c _ ih => exact ⟨_, ih.choose_spec.smul c⟩
  · rintro ⟨y, h⟩
    induction h with
    | gen h =>
      cases h with
      | aux_sym_3864 hγ hj => exact .gen (.inl ⟨_, _, hγ, hj, rfl⟩)
      | aux_sym_5108 => exact .gen (.inr (.inl rfl))
      | top => exact .gen (.inr (.inr rfl))
    | zero => exact .zero
    | smul c _ ih => exact ih.smul c
    | box _ _ ih ih' => exact ih.box ih'

omit [W.IsDense] in
private theorem aux_lem_21661 (hγ : aux_sym_8188 p γ) (hj : j ≤ j') (hj' : j' ≤ n) : Le (S.G γ n j) (S.G γ n j') :=
  AuxNs4970.aux_iff_lem_1824.1 (by simpa using S.sh γ n j j' 0 hγ (hj.trans hj') hj' hj)

private theorem AuxStruct27.aux_sym_35 {S : aux_sym_10109 D} (hE : AuxNs2909 E) {x y : W.M.F} (h : AuxStruct27 S n E x y) : aux_sym_34 E x := by
  cases h with
  | aux_sym_3864 hγ hj => exact (S.aux_sym_10068 hγ hj).eqv.aux_sym_35 hE
  | aux_sym_5108 => exact (aux_lem_27304 n).eqv.aux_sym_35 hE
  | top => exact aux_sym_9660 hE.1

private theorem aux_le_lem_5406 (hγ : aux_sym_8188 p γ) (hj : j ≤ n) (hE : AuxNs2909 E) {x y : W.M.F} (hx : AuxStruct27 S n E x y) :
    aux_sym_6129 (nnreal_aux_3 D n (low γ j) E) y ≤ aux_sym_6129 (S.G γ n j E) x := by
  have fix := hx.aux_sym_35 hE
  cases hx with
  | aux_sym_3864 hγ' hj' => exact ((S.aux_lem_2193 hγ hγ' hj hE).trans (S.gram _ _ n _ _ E hγ hγ' hj hj' hE).symm).le
  | aux_sym_5108 =>
    exact (S.aux_eq_zero_lem_756 hγ hj hE).trans_le (aux_le_lem_4315 (S.aux_sym_10068 hγ hj) (S.aux_lem_21661 hγ le_rfl hj) hE (fix.aux_lem_32935 hE.1))
  | top => rw [S.aux_eq_lem_10891 hγ hj hE, aux_sym_876, S.aux_sym_3703 hγ hj hE]

private theorem aux_le_lem_7905 (hE : AuxNs2909 E) {x y x' y' : W.M.F} (hx : AuxStruct27 S n E x y) (hx' : AuxStruct27 S n E x' y') :
    aux_sym_6129 y y' ≤ aux_sym_6129 x x' := by
  cases hx with
  | aux_sym_3864 hγ hj => exact S.aux_le_lem_5406 hγ hj hE hx'
  | aux_sym_5108 =>
    cases hx' with
    | aux_sym_3864 hγ hj => rw [aux_sym_876, aux_sym_876 (aux_sym_5108 D n E)]; exact S.aux_le_lem_5406 hγ hj hE .aux_sym_5108
    | aux_sym_5108 => exact le_rfl
    | top => exact le_rfl
  | top =>
    cases hx' with
    | aux_sym_3864 hγ hj => rw [aux_sym_876, aux_sym_876 (aux_sym_9505 W E)]; exact S.aux_le_lem_5406 hγ hj hE .top
    | aux_sym_5108 => exact le_rfl
    | top => exact le_rfl

private theorem aux_lem_5915 (hE : AuxNs2909 E) : ∃ h_step_14826, AuxNs6542 (aux_sym_6141 W n E) h_step_14826 (AuxNs4970.zmodDef_190 D E) (AuxStruct27 S n E) := by
  obtain ⟨B, hB⟩ := hE.aux_exists_lem_448
  obtain ⟨aux_sym_2786, -, -, aux_sym_10934, -⟩ := nnreal_of_zmod_lem_9 (D := D) hE hB
  refine ⟨finsetDef_338 W n B E, aux_sym_2786, AuxNs4970.aux_lem_26008 hE, ?_, fun x y hx => ?_, fun x y hx => ?_,
    fun _ _ _ _ => S.aux_le_lem_7905 hE⟩
  · rintro _ ⟨γ, hγ, rfl⟩
    exact aux_sym_10934 γ hγ
  · cases hx with
    | aux_sym_3864 hγ hj => exact ⟨_, aux_lem_30232 hγ _, rfl⟩
    | aux_sym_5108 => exact ⟨_, fun _ => aux_lem_9950, rfl⟩
    | top => exact ⟨_, fun _ => AuxNs4970.aux_lem_24873, (aux_sym_10185 hE).symm⟩
  · cases hx with
    | aux_sym_3864 hγ hj => exact S.aux_sym_8155 hγ hj hE
    | aux_sym_5108 => exact aux_sym_7087.aux_sym_169 _ _
    | top => exact aux_sym_7087.aux_sym_169 _ _

theorem aux_lem_5543 (hE : AuxNs2909 E) : AuxNs938 {x | Cone (S.aux_sym_1281 n E) x} ∧
    ∀ x, Cone (S.aux_sym_1281 n E) x → AuxNs3846 x ∧ aux_sym_34 E x := by
  obtain ⟨_, G⟩ := S.aux_lem_5915 hE
  simp only [S.aux_iff_lem_1461]
  refine ⟨G.aux_exists_lem_135, fun x ⟨y, hx⟩ => ⟨?_, hx.aux_sym_10355 (aux_lem_5172 E).1 fun _ _ h => h.aux_sym_35 hE⟩⟩
  obtain ⟨γ, hγ, rfl⟩ := G.aux_lem_4523 hx
  simpa using ((G.aux_lem_29589 hx).aux_sym_1611 hE (by have := S.aux_sym_9678; omega) hγ).1 0

theorem aux_eq_lem_12250 (hγ : aux_sym_8188 p γ) (hγ' : aux_sym_8188 p γ') (hj : j ≤ n) (hE : AuxNs2909 E) :
    S.G (γ + γ') n j E = S.G γ n j E ⊞₂ S.G γ' n j E := by
  obtain ⟨_, G⟩ := S.aux_lem_5915 hE
  refine G.aux_eq_lem_950 (.gen (.aux_sym_3864 (hγ.add hγ') hj)) ?_
  rw [show low (γ + γ') j = low γ j + low γ' j from funext fun i => by by_cases h : i < j <;> simp [low, h],
    (integral_finset_eq_of_zmod_lem (aux_lem_30232 hγ j) (aux_lem_30232 hγ' j) 1 hE).1]
  exact .box (.gen (.aux_sym_3864 hγ hj)) (.gen (.aux_sym_3864 hγ' hj))
theorem aux_eq_lem_8545 (hγ : aux_sym_8188 p γ) (c : ℝ≥0) (hj : j ≤ n) (hE : AuxNs2909 E) : S.G (c • γ) n j E = c • S.G γ n j E := by
  obtain ⟨_, G⟩ := S.aux_lem_5915 hE
  refine G.aux_eq_lem_950 (.gen (.aux_sym_3864 (hγ.smul c) hj)) ?_
  rw [show low (c • γ) j = c • low γ j from funext fun i => by by_cases h : i < j <;> simp [low, h],
    AuxNs4970.eq_of_nnreal_lem_90 hE (aux_lem_30232 hγ j)]
  exact .smul c (.gen (.aux_sym_3864 hγ hj))
omit [W.IsDense] in
private theorem aux_lem_6546 (hγ : aux_sym_8188 p γ) (hj : j ≤ n) : Cone (S.aux_sym_1281 n E) (S.G γ n j E) :=
  .gen (.inl ⟨γ, j, hγ, hj, rfl⟩)
theorem sum_eq_of_nnreal_finset_lem_4 {ι : Type} {s : Finset ι} {f : ι → ℝ → ℝ≥0} (hf : ∀ i ∈ s, aux_sym_8188 p (f i)) (hj : j ≤ n) (hE : AuxNs2909 E) :
    S.G (∑ i ∈ s, f i) n j E = aux_sym_4518 s fun i => S.G (f i) n j E := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using S.aux_eq_lem_8545 aux_sym_8188.aux_sym_256 0 hj hE
  | insert a s ha ih =>
    have hs : ∀ i ∈ s, aux_sym_8188 p (f i) := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [eq_of_finset_lem_289 (S.aux_lem_5543 hE).1 ha fun i hi => S.aux_lem_6546 (hf i hi) hj, Finset.sum_insert ha,
      S.aux_eq_lem_12250 (hf a (Finset.mem_insert_self a s)) (aux_sym_8188.aux_sym_39 hs) hj hE, ih hs]
theorem aux_eq_lem_3887 (hE : AuxNs2909 E) : S.G (nnrealIndicatorDef_3 p) n n E ⊞₂ aux_sym_5108 D n E = aux_sym_9505 W E := by
  obtain ⟨_, G⟩ := S.aux_lem_5915 hE
  refine G.aux_eq_lem_950 ?_ (.gen .top)
  have aux_sym_5120 : nnreal_aux_3 D n (low (nnrealIndicatorDef_3 p) n) E ⊞₂ aux_sym_5108 D n E = aux_sym_9505 W E := by
    rw [aux_sym_5108, ← (integral_finset_eq_of_zmod_lem (aux_lem_30232 aux_lem_31020 n) (fun _ => aux_lem_9950) 1 hE).1, ← aux_sym_10185 (D := D) hE]
    exact AuxNs4970.aux_eq_lem_1282 (fun i hi => by rw [Pi.add_apply, low, ite_eq_left hi, aux_eq_lem_4393]) E
  rw [← aux_sym_5120]
  exact .box (.gen (.aux_sym_3864 aux_lem_31020 le_rfl)) (.gen .aux_sym_5108)

private theorem aux_lem_17272 {x y y' z : aux_sym_6687 W n} (hx : AuxStruct273 x) (hy : Eqv y) (hy' : Eqv y') (h : Le x y)
    (hz : ∀ E, AuxNs2909 E → y E ⊞₂ y' E = z E) : Le x z :=
  aux_sym_85.2 (aux_iff_lem_910.2 fun E hE => hz E hE ▸ AuxNs1023.box hx (hy.aux_sym_35 hE) (hy'.aux_sym_35 hE) (aux_iff_lem_910.1 (aux_sym_85.1 h) E hE))

theorem aux_sym_5971 (hγ : aux_sym_8188 p γ) (hγ' : aux_sym_8188 p γ') (le : γ ≤ γ') (hj : j ≤ j') (hj' : j' ≤ n) :
    Le (S.G γ n j) (S.G γ' n j') := by
  have diff := hγ'.aux_sym_60 hγ.1.1
  refine aux_lem_17272 (S.aux_sym_10068 hγ (hj.trans hj')) (S.aux_sym_10068 hγ hj').eqv (S.aux_sym_10068 diff hj').eqv (S.aux_lem_21661 hγ hj hj')
    fun E hE => ?_
  rw [← S.aux_eq_lem_12250 hγ diff hj' hE, add_tsub_cancel_of_le le]

private theorem eq_of_nnreal_lem_513 (lam : ℝ≥0) (hE : AuxNs2909 E) :
    S.G (lam • nnrealIndicatorDef_3 p) n n E ⊞₂ lam • aux_sym_5108 D n E = lam • aux_sym_9505 W E := by
  rw [S.aux_eq_lem_8545 aux_lem_31020 lam le_rfl hE, ← aux_sym_7451, S.aux_eq_lem_3887 hE]

theorem aux_sym_9613 (hγ : aux_sym_8188 p γ) (le : ∀ μ, γ μ ≤ lam) (hj : j ≤ n) : Le (S.G γ n j) fun E => lam • aux_sym_9505 W E :=
  aux_lem_17272 (S.aux_sym_10068 hγ hj) (S.aux_sym_10068 (aux_lem_31020.smul lam) le_rfl).eqv ((aux_lem_27304 n).eqv.smul lam)
    (S.aux_sym_5971 hγ (aux_lem_31020.smul lam) (aux_sym_232 hγ le) hj le_rfl) fun _ => S.eq_of_nnreal_lem_513 lam

private theorem aux_lem_6079 (hγ : aux_sym_8188 p γ) (lam : ℝ≥0) : Cone (S.aux_sym_1281 n E) (S.co γ lam n E) := by
  rw [co, ← S.eq_of_nnreal_lem_527]
  exact (S.aux_lem_6546 (of_nnreal_lem_4 hγ lam) le_rfl).box (.smul lam (.gen (.inr (.inl rfl))))
theorem of_nnreal_lem_488 (hγ : aux_sym_8188 p γ) (lam : ℝ≥0) (n : ℕ) : AuxStruct273 (S.co γ lam n) :=
  ⟨(S.aux_sym_2841 _ n (of_nnreal_lem_4 hγ lam)).eqv.box ((aux_lem_27304 n).eqv.smul lam),
    fun _ hE => ((S.aux_lem_5543 hE).2 _ (S.aux_lem_6079 hγ lam)).1⟩
theorem aux_eq_lem_2323 (hγ : aux_sym_8188 p γ) (le : ∀ μ, γ μ ≤ lam) (hE : AuxNs2909 E) :
    S.G γ n n E ⊞₂ S.co γ lam n E = lam • aux_sym_9505 W E := by
  rw [co, ← S.eq_of_nnreal_lem_527, ← (S.aux_lem_5543 hE).1.aux_lem_58 (S.aux_lem_6546 hγ le_rfl) (S.aux_lem_6546 (of_nnreal_lem_4 hγ lam) le_rfl)
    (Cone.smul lam (.gen (.inr (.inl rfl)))), ← S.aux_eq_lem_12250 hγ (of_nnreal_lem_4 hγ lam) le_rfl hE,
    add_tsub_cancel_of_le (aux_sym_232 hγ le), S.eq_of_nnreal_lem_513 lam hE]
theorem aux_eq_lem_12225 (hγ : aux_sym_8188 p γ) (le : ∀ μ, γ μ ≤ lam) (hj : j ≤ n) (hE : AuxNs2909 E) :
    aux_sym_6129 (S.G γ n j E) (S.co γ lam n E) = j * (lam * integralPrimeNnrealDef_3 p γ - integralPrimeNnrealDef p γ γ) := by
  have add := (S.aux_lem_5543 hE).1.add _ (S.aux_lem_6546 hγ le_rfl) _ (S.aux_lem_6079 hγ lam) _ (S.aux_lem_6546 hγ hj)
  rw [S.aux_eq_lem_2323 hγ le hE, eq_of_nnreal_lem_359, aux_sym_876, S.aux_sym_3703 hγ hj hE, S.gram γ γ n j n E hγ hγ hj le_rfl hE,
    min_eq_left hj] at add
  linarith

theorem eq_zero_of_zmod_lem_25 {σ : Type} [Fintype σ] [DecidableEq σ] {E : σ → aux_sym_1797 → ZMod (p ^ n)}
    (hE : AuxNs2909 fun ω α => E α ω) : ∃ ℒ : Set W.M.F, AuxNs938 ℒ ∧ (∀ α x, Cone (S.aux_sym_1281 n (E α)) x → x ∈ ℒ) ∧
      (∀ x ∈ ℒ, AuxNs3846 x ∧ aux_sym_34 (fun ω α => E α ω) x) ∧
      ∀ α α' x x', α ≠ α' → Cone (S.aux_sym_1281 n (E α)) x → Cone (S.aux_sym_1281 n (E α')) x' → aux_sym_6129 x x' = 0 := by
  obtain ⟨aux_sym_4795, ind⟩ := aux_iff_lem_1763.1 hE
  have one := fun α => S.aux_lem_5543 (aux_sym_4795 α)
  obtain ⟨ℒ, flat, sub, hN, -⟩ := finset_sum_eq_lem_153 ind (fun α => (one α).1) fun α => (one α).2
  exact ⟨ℒ, flat, fun α x hx => sub α hx, hN, fun α α' x x' e hx hx' =>
    aux_eq_zero_lem_338 (aux_sym_3104.1 (AuxNs4970.aux_lem_21941 hE e)).2.2 ((one α).2 x hx).1 ((one α).2 x hx).2 ((one α').2 x' hx').2⟩

end aux_sym_10109
end aux_sym_4249.AuxNs4096
