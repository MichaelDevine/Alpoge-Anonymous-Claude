module
public import Proofs.Measure.MeasureSubmoduleZmod9
public import Proofs.ZMod.ZmodPrimeNnrealDefs5
public import Proofs.Measure.MeasureMatrixZmodEq22
import Proofs.ZMod.ZmodPrimeNnreal25
import Proofs.Measure.MeasureZmodPrime152
import Proofs.Measure.MeasureLinIndepZmodEq3

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.AuxNs4096
open _root_.aux_sym_4249
open aux_sym_10020 aux_sym_1256
variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} {D : AuxNs413 W}

def aux_sym_5108 (D : AuxNs413 W) (n : ℕ) : aux_sym_6687 W n := nnreal_aux_3 D n fun _ => 1 - nnrealIndicatorDef_3 p

open _root_.aux_sym_4249.aux_sym_1256.aux_sym_4366 in
open aux_sym_4249.aux_sym_1256.aux_sym_4366 in
private theorem aux_lem_12908 [W.IsDense] {n j : ℕ} (hj : j ≤ n) {E : aux_sym_1797 → ZMod (p ^ n)} (hE : AuxNs2909 E)
    {x : W.M.F} (hx : aux_sym_34 (aux_sym_27 p j ∘ E) x) : aux_sym_6129 (aux_sym_9505 W E) x = aux_sym_6129 (aux_sym_9505 W (aux_sym_27 p j ∘ E)) x := by
  have hs : Finset.range j ⊆ Finset.range n := Finset.range_mono hj
  have hu := finset_lem_33 hE hs
  have hi : Indep (aux_sym_7883 p (Finset.range n \ Finset.range j) E) (aux_sym_7883 p (Finset.range j) E) :=
    of_finset_lem_42 hE Finset.sdiff_subset hs Finset.sdiff_disjoint
  have e : aux_sym_9505 W E =
      aux_sym_9505 W (aux_sym_7883 p (Finset.range n \ Finset.range j) E) ⊞₂ aux_sym_9505 W (aux_sym_7883 p (Finset.range j) E) := by
    rw [aux_sym_7494, ← (aux_sym_9780 hi.symm).1, finset_eq_lem_169 (j := n)]
    refine aux_eq_lem_12077 ((aux_iff_lem_352).2 fun ω ω' e i hi' => ?_) (aux_lem_27010 fun ω ω' e =>
      Prod.ext (funext fun i => e i (hs i.2)) (funext fun i => e i (Finset.sdiff_subset i.2)))
    by_cases h : i < j
    · exact congrFun (congrArg Prod.fst e) ⟨i, Finset.mem_range.2 h⟩
    · exact congrFun (congrArg Prod.snd e) ⟨i, Finset.mem_sdiff.2 ⟨hi', by simpa using h⟩⟩
  have hx' : aux_sym_34 (aux_sym_7883 p (Finset.range j) E) x :=
    hx.mono (aux_lem_27010 fun ω ω' e => (aux_sym_10264 hj).2 fun l hl => e l (Finset.mem_range.2 hl))
  rw [e, aux_sym_8835 hj]
  exact aux_eq_lem_10659 hi (aux_lem_13361 hu.snd.1) (aux_sym_9660 hu.snd.1) (aux_sym_9660 hu.aux_decl_90.1) hx'

namespace aux_sym_10109
variable (S : aux_sym_10109 D)

def aux_sym_1281 (n : ℕ) (E : aux_sym_1797 → ZMod (p ^ n)) : Set W.M.F :=
  {x | (∃ γ j, aux_sym_8188 p γ ∧ j ≤ n ∧ x = S.G γ n j E) ∨ x = aux_sym_5108 D n E ∨ x = aux_sym_9505 W E}

def co (γ : ℝ → ℝ≥0) (lam : ℝ≥0) (n : ℕ) : aux_sym_6687 W n := fun E =>
  S.Z (lam • nnrealIndicatorDef_3 p - γ) n E ⊞₂ lam • aux_sym_5108 D n E

variable [W.IsDense] {γ γ' : ℝ → ℝ≥0} {n j j' : ℕ} {E : aux_sym_1797 → ZMod (p ^ n)} {lam : ℝ≥0}

theorem eq_of_nnreal_lem_527 (γ : ℝ → ℝ≥0) (n : ℕ) : S.G γ n n = S.Z γ n :=
  funext fun _ => congrArg (S.Z γ n) (funext fun _ => eq_of_zmod_lem_193 _)

theorem aux_eq_lem_2411 (h : j ≤ j') (h' : j' ≤ n) : (S.G γ j' j).up n = S.G γ n j :=
  AuxNs4037.aux_lem_7278 h h' _

theorem aux_sym_478 (hγ : aux_sym_8188 p γ) (hE : AuxNs2909 E) : S.G γ n 0 E = 0 :=
  S.zero γ _ hγ (AuxNs4037.aux_lem_6633 (Nat.zero_le n) hE)

theorem aux_sym_10068 (hγ : aux_sym_8188 p γ) (hj : j ≤ n) : AuxStruct273 (S.G γ n j) :=
  AuxNs4037.aux_lem_33210 hj (S.aux_sym_2841 γ j hγ)

theorem aux_lem_10548 (hγ : aux_sym_8188 p γ) (hj : j ≤ n) (hE : AuxNs2909 E) : aux_sym_34 (aux_sym_27 p j ∘ E) (S.G γ n j E) :=
  (S.aux_sym_2841 γ j hγ).eqv.aux_sym_35 (AuxNs4037.aux_lem_6633 hj hE)

theorem aux_sym_2542 (hγ : aux_sym_8188 p γ) (hj : j ≤ n) (β : (ZMod (p ^ n))ˣ) (hE : AuxNs2909 E) :
    S.G γ n j (fun ω => β * E ω) = S.G γ n j E :=
  AuxNs4037.eq_of_zmod_lem_99 hj (fun β E hE => S.unit γ j β E hγ hE) β hE

theorem aux_sym_8155 (hγ : aux_sym_8188 p γ) (hj : j ≤ n) (hE : AuxNs2909 E) :
    aux_sym_7087 (aux_sym_6141 W n E) (S.G γ n j E) (nnreal_aux_3 D n (fun i => if i < j then γ else 0) E) := by
  have hr := AuxNs4037.aux_lem_6633 hj hE
  have h := aux_lem_20880 hj hE (S.aux_lem_10548 hγ hj hE) ((of_nnreal_lem_153 (D := D) fun _ => hγ.1).eqv.aux_sym_35 hr)
    (S.aux_sym_3679 γ j _ hγ hr)
  convert h using 1
  exact (lt_of_zmod_nnreal_lem_3 hj (fun _ => hγ.1) hE).symm

theorem aux_sym_3703 (hγ : aux_sym_8188 p γ) (hj : j ≤ n) (hE : AuxNs2909 E) :
    aux_sym_6129 (aux_sym_9505 W E) (S.G γ n j E) = j * integralPrimeNnrealDef_3 p γ := by
  rw [aux_lem_12908 hj hE (S.aux_lem_10548 hγ hj hE)]
  exact S.mass γ j _ hγ (AuxNs4037.aux_lem_6633 hj hE)

private def low (γ : ℝ → ℝ≥0) (j : ℕ) : ℕ → ℝ → ℝ≥0 := fun i => if i < j then γ else 0

omit [W.IsDense] in
private theorem aux_lem_30232 (hγ : aux_sym_8188 p γ) (j i : ℕ) : aux_sym_5666 p (low γ j i) := by
  unfold low
  split_ifs
  exacts [hγ.1, AuxNs4970.aux_lem_25878]

omit [W.IsDense] in
private theorem aux_lem_9950 : aux_sym_5666 p (1 - nnrealIndicatorDef_3 p) := AuxNs4970.aux_lem_24873.aux_sym_60 aux_lem_31020.1.1

omit [W.IsDense] in
private theorem nnreal_eq_zero_lem_12 (hγ : aux_sym_8188 p γ) (μ : ℝ) : (γ μ * (1 - nnrealIndicatorDef_3 p : ℝ → ℝ≥0) μ : ℝ) = 0 := by
  by_cases h : μ ∈ aux_decl_165 p
  · simp [nnrealIndicatorDef_3, h]
  · simp [hγ.2 μ h]

omit [W.IsDense] [Fact p.Prime] in
private theorem aux_eq_lem_4393 : nnrealIndicatorDef_3 p + (1 - nnrealIndicatorDef_3 p) = 1 := by
  ext μ
  by_cases h : μ ∈ aux_decl_165 p <;> simp [nnrealIndicatorDef_3, h]

omit [W.IsDense] in
private theorem aux_sym_232 (hγ : aux_sym_8188 p γ) (le : ∀ μ, γ μ ≤ lam) : γ ≤ lam • nnrealIndicatorDef_3 p := fun μ => by
  by_cases h : μ ∈ aux_decl_165 p
  · simpa [nnrealIndicatorDef_3, h] using le μ
  · simp [hγ.2 μ h]

omit [W.IsDense] in
private theorem of_nnreal_lem_4 (hγ : aux_sym_8188 p γ) (lam : ℝ≥0) : aux_sym_8188 p (lam • nnrealIndicatorDef_3 p - γ) :=
  (aux_lem_31020.smul lam).aux_sym_60 hγ.1.1

theorem aux_lem_27304 (n : ℕ) : AuxStruct273 (aux_sym_5108 D n) := of_nnreal_lem_153 fun _ => aux_lem_9950

include S in
private theorem aux_lem_11699 (hγ : aux_sym_8188 p γ) (hj : j ≤ n) (hE : AuxNs2909 E) {δ : ℕ → ℝ → ℝ≥0}
    (hδ : ∀ i, aux_sym_5666 p (δ i)) :
    aux_sym_6129 (nnreal_aux_3 D n (low γ j) E) (nnreal_aux_3 D n δ E) = ∑ i ∈ Finset.range j, integralPrimeNnrealDef p γ (δ i) := by
  rw [(integral_finset_eq_of_zmod_lem (aux_lem_30232 hγ j) hδ 1 hE).2.2, D.aux_sym_3515 (by have := S.aux_sym_9678; omega)]
  have e : ∀ i, ∫ μ, (low γ j i μ * δ i μ : ℝ) ∂measureEnnrealDef p = if i < j then integralPrimeNnrealDef p γ (δ i) else 0 :=
    fun i => by by_cases h : i < j <;> simp [low, h, integralPrimeNnrealDef]
  simp only [e]
  rw [← Finset.sum_filter]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_range]
  omega

include S in
private theorem aux_lem_2193 (hγ : aux_sym_8188 p γ) (hγ' : aux_sym_8188 p γ') (hj : j ≤ n) (hE : AuxNs2909 E) :
    aux_sym_6129 (nnreal_aux_3 D n (low γ j) E) (nnreal_aux_3 D n (low γ' j') E) = (min j j' : ℕ) * integralPrimeNnrealDef p γ γ' := by
  rw [S.aux_lem_11699 hγ hj hE (aux_lem_30232 hγ' j')]
  have e : ∀ i, integralPrimeNnrealDef p γ (low γ' j' i) = if i < j' then integralPrimeNnrealDef p γ γ' else 0 := fun i => by
    by_cases h : i < j' <;> simp [low, h, integralPrimeNnrealDef]
  have r : (Finset.range j).filter (· < j') = Finset.range (min j j') := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  simp only [e, ← Finset.sum_filter, r, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

include S in
private theorem aux_eq_zero_lem_756 (hγ : aux_sym_8188 p γ) (hj : j ≤ n) (hE : AuxNs2909 E) :
    aux_sym_6129 (nnreal_aux_3 D n (low γ j) E) (aux_sym_5108 D n E) = 0 := by
  rw [aux_sym_5108, S.aux_lem_11699 hγ hj hE fun _ => aux_lem_9950]
  simp only [integralPrimeNnrealDef, nnreal_eq_zero_lem_12 hγ, MeasureTheory.integral_zero, Finset.sum_const_zero]

include S in
private theorem aux_eq_lem_10891 (hγ : aux_sym_8188 p γ) (hj : j ≤ n) (hE : AuxNs2909 E) :
    aux_sym_6129 (nnreal_aux_3 D n (low γ j) E) (aux_sym_9505 W E) = j * integralPrimeNnrealDef_3 p γ := by
  rw [← aux_sym_10185 hE, S.aux_lem_11699 hγ hj hE fun _ => AuxNs4970.aux_lem_24873]
  simp [integralPrimeNnrealDef, integralPrimeNnrealDef_3]

private inductive AuxStruct27 (S : aux_sym_10109 D) (n : ℕ) (E : aux_sym_1797 → ZMod (p ^ n)) : W.M.F → W.M.F → Prop
  | aux_sym_3864 {γ : ℝ → ℝ≥0} {j : ℕ} (hγ : aux_sym_8188 p γ) (hj : j ≤ n) :
      AuxStruct27 S n E (S.G γ n j E) (nnreal_aux_3 D n (low γ j) E)
  | aux_sym_5108 : AuxStruct27 S n E (aux_sym_5108 D n E) (aux_sym_5108 D n E)
  | top : AuxStruct27 S n E (aux_sym_9505 W E) (aux_sym_9505 W E)

omit [W.IsDense] in
private theorem aux_iff_lem_1461 {x : W.M.F} : Cone (S.aux_sym_1281 n E) x ↔ ∃ y, Span (AuxStruct27 S n E) x y := by
  constructor
  · intro h
    induction h with
    | gen hx =>
      rcases hx with ⟨γ, j, hγ, hj, rfl⟩ | rfl | rfl
      exacts [⟨_, .gen (.aux_sym_3864 hγ hj)⟩, ⟨_, .gen .aux_sym_5108⟩, ⟨_, .gen .top⟩]
    | zero => exact ⟨0, .zero⟩
    | box _ _ ih ih' => exact ih.elim fun _ hy => ih'.elim fun _ hy' => ⟨_, .box hy hy'⟩
    | smul c _ ih => exact ih.elim fun _ hy => ⟨_, .smul c hy⟩
  · rintro ⟨y, h⟩
    induction h with
    | gen hg =>
      cases hg with
      | aux_sym_3864 hγ hj => exact .gen (Or.inl ⟨_, _, hγ, hj, rfl⟩)
      | aux_sym_5108 => exact .gen (Or.inr (Or.inl rfl))
      | top => exact .gen (Or.inr (Or.inr rfl))
    | zero => exact .zero
    | smul c _ ih => exact .smul c ih
    | box _ _ ih ih' => exact .box ih ih'

omit [W.IsDense] in
private theorem aux_lem_21661 (hγ : aux_sym_8188 p γ) (hj : j ≤ j') (hj' : j' ≤ n) :
    Le (S.G γ n j) (S.G γ n j') :=
  AuxNs4970.aux_iff_lem_1824.1 (by simpa using S.sh γ n j j' 0 hγ (hj.trans hj') hj' (by simpa using hj))

private theorem AuxStruct27.aux_sym_35 {S : aux_sym_10109 D} (hE : AuxNs2909 E) {x y : W.M.F} (h : AuxStruct27 S n E x y) : aux_sym_34 E x := by
  cases h with
  | aux_sym_3864 hγ hj => exact (S.aux_lem_10548 hγ hj hE).mono (aux_sym_4366.aux_lem_24822 _ _)
  | aux_sym_5108 => exact (aux_lem_27304 n).eqv.aux_sym_35 hE
  | top => exact aux_sym_9660 hE.1

private theorem aux_le_lem_5406 (hγ : aux_sym_8188 p γ) (hj : j ≤ n) (hE : AuxNs2909 E) {x y : W.M.F}
    (hx : AuxStruct27 S n E x y) : aux_sym_6129 (nnreal_aux_3 D n (low γ j) E) y ≤ aux_sym_6129 (S.G γ n j E) x := by
  cases hx with
  | aux_sym_3864 hγ' hj' =>
    rw [S.aux_lem_2193 hγ hγ' hj hE, S.gram γ _ n j _ E hγ hγ' hj hj' hE]
  | aux_sym_5108 =>
    rw [S.aux_eq_zero_lem_756 hγ hj hE]
    exact aux_le_lem_4315 (S.aux_sym_10068 hγ hj) (S.aux_lem_21661 hγ le_rfl hj) hE
      (((aux_lem_27304 n).eqv.aux_sym_35 hE).aux_lem_32935 hE.1)
  | top => rw [S.aux_eq_lem_10891 hγ hj hE, aux_sym_876, S.aux_sym_3703 hγ hj hE]

private theorem aux_le_lem_7905 (hE : AuxNs2909 E) {x y x' y' : W.M.F} (hx : AuxStruct27 S n E x y)
    (hx' : AuxStruct27 S n E x' y') : aux_sym_6129 y y' ≤ aux_sym_6129 x x' := by
  cases hx with
  | aux_sym_3864 hγ hj => exact S.aux_le_lem_5406 hγ hj hE hx'
  | _ =>
    cases hx' with
    | aux_sym_3864 hγ hj =>
      rw [aux_sym_876, aux_sym_876 _ (S.G _ _ _ _)]
      exact S.aux_le_lem_5406 hγ hj hE (by constructor)
    | _ => exact le_rfl

private theorem aux_lem_5915 (hE : AuxNs2909 E) :
    ∃ h_step_14826, AuxNs6542 (aux_sym_6141 W n E) h_step_14826 (AuxNs4970.zmodDef_190 D E) (AuxStruct27 S n E) := by
  obtain ⟨B, hB⟩ := hE.aux_exists_lem_448
  obtain ⟨aux_sym_2786, -, -, aux_sym_10934, -⟩ := nnreal_of_zmod_lem_9 (D := D) hE hB
  refine ⟨_, aux_sym_2786, AuxNs4970.aux_lem_26008 hE, ?_, ?_, ?_, fun x y x' y' => S.aux_le_lem_7905 hE⟩
  · rintro y ⟨δ, hδ, rfl⟩
    exact aux_sym_10934 δ hδ
  · intro x y h
    cases h with
    | aux_sym_3864 hγ hj => exact ⟨_, aux_lem_30232 hγ _, rfl⟩
    | aux_sym_5108 => exact ⟨_, fun _ => aux_lem_9950, rfl⟩
    | top => exact ⟨_, fun _ => AuxNs4970.aux_lem_24873, (aux_sym_10185 hE).symm⟩
  · intro x y h
    cases h with
    | aux_sym_3864 hγ hj => exact S.aux_sym_8155 hγ hj hE
    | _ => exact aux_sym_10229 (t := 0) rfl

theorem aux_lem_5543 (hE : AuxNs2909 E) : AuxNs938 {x | Cone (S.aux_sym_1281 n E) x} ∧
    ∀ x, Cone (S.aux_sym_1281 n E) x → AuxNs3846 x ∧ aux_sym_34 E x := by
  obtain ⟨h_step_14826, G⟩ := S.aux_lem_5915 hE
  refine ⟨?_, fun x hx => ?_⟩
  · convert G.aux_exists_lem_135 using 1
    exact Set.ext fun _ => S.aux_iff_lem_1461
  obtain ⟨y, h⟩ := S.aux_iff_lem_1461.1 hx
  obtain ⟨δ, hδ, rfl⟩ := G.aux_lem_4523 h
  refine ⟨by simpa using (aux_sym_7087.aux_sym_1611 hE (by have := S.aux_sym_9678; omega) hδ (G.aux_lem_29589 h)).1 0, ?_⟩
  exact h.aux_sym_10355 (aux_lem_5172 E).1 fun _ _ => AuxStruct27.aux_sym_35 hE

theorem aux_eq_lem_12250 (hγ : aux_sym_8188 p γ) (hγ' : aux_sym_8188 p γ') (hj : j ≤ n) (hE : AuxNs2909 E) :
    S.G (γ + γ') n j E = S.G γ n j E ⊞₂ S.G γ' n j E := by
  obtain ⟨h_step_14826, G⟩ := S.aux_lem_5915 hE
  refine G.aux_eq_lem_950 (.gen (.aux_sym_3864 (hγ.add hγ') hj)) ?_
  have e : low (γ + γ') j = low γ j + low γ' j := by
    ext i μ
    by_cases h : i < j <;> simp [low, h]
  rw [e, (integral_finset_eq_of_zmod_lem (aux_lem_30232 hγ j) (aux_lem_30232 hγ' j) 1 hE).1]
  exact .box (.gen (.aux_sym_3864 hγ hj)) (.gen (.aux_sym_3864 hγ' hj))

theorem aux_eq_lem_8545 (hγ : aux_sym_8188 p γ) (c : ℝ≥0) (hj : j ≤ n) (hE : AuxNs2909 E) :
    S.G (c • γ) n j E = c • S.G γ n j E := by
  obtain ⟨h_step_14826, G⟩ := S.aux_lem_5915 hE
  refine G.aux_eq_lem_950 (.gen (.aux_sym_3864 (hγ.smul c) hj)) ?_
  have e : low (c • γ) j = c • low γ j := by
    ext i μ
    by_cases h : i < j <;> simp [low, h]
  rw [e, (integral_finset_eq_of_zmod_lem (aux_lem_30232 hγ j) (aux_lem_30232 hγ j) c hE).2.1]
  exact .smul c (.gen (.aux_sym_3864 hγ hj))

omit [W.IsDense] in
private theorem aux_lem_6546 (hγ : aux_sym_8188 p γ) (hj : j ≤ n) : Cone (S.aux_sym_1281 n E) (S.G γ n j E) :=
  .gen (Or.inl ⟨γ, j, hγ, hj, rfl⟩)

theorem sum_eq_of_nnreal_finset_lem_4 {ι : Type} {s : Finset ι} {f : ι → ℝ → ℝ≥0} (hf : ∀ i ∈ s, aux_sym_8188 p (f i))
    (hj : j ≤ n) (hE : AuxNs2909 E) : S.G (∑ i ∈ s, f i) n j E = aux_sym_4518 s fun i => S.G (f i) n j E := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa [aux_sym_4518] using S.aux_eq_lem_8545 aux_sym_8188.aux_sym_256 0 hj hE
  | insert a s ha ih =>
    have h := fun i (hi : i ∈ s) => hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, S.aux_eq_lem_12250 (hf a (Finset.mem_insert_self a s)) (aux_sym_8188.aux_sym_39 h) hj hE, ih h,
      eq_of_finset_lem_289 (S.aux_lem_5543 hE).1 ha fun i hi => S.aux_lem_6546 (hf i hi) hj]

theorem aux_eq_lem_3887 (hE : AuxNs2909 E) : S.G (nnrealIndicatorDef_3 p) n n E ⊞₂ aux_sym_5108 D n E = aux_sym_9505 W E := by
  obtain ⟨h_step_14826, G⟩ := S.aux_lem_5915 hE
  refine G.aux_eq_lem_950 (.box (.gen (.aux_sym_3864 aux_lem_31020 le_rfl)) (.gen .aux_sym_5108)) ?_
  rw [aux_sym_5108, ← (integral_finset_eq_of_zmod_lem (aux_lem_30232 aux_lem_31020 n) (fun _ => aux_lem_9950) 1 hE).1,
    AuxNs4970.aux_eq_lem_1282 (γ' := fun _ => 1) (fun i hi => by simp [low, hi, aux_eq_lem_4393]) E,
    aux_sym_10185 hE]
  exact .gen .top

theorem aux_sym_5971 (hγ : aux_sym_8188 p γ) (hγ' : aux_sym_8188 p γ') (le : γ ≤ γ') (hj : j ≤ j') (hj' : j' ≤ n) :
    Le (S.G γ n j) (S.G γ' n j') := by
  have hd : aux_sym_8188 p (γ' - γ) := hγ'.aux_sym_60 hγ.1.1
  refine aux_sym_4366.aux_lem_33379 (aux_sym_4366.aux_lem_17272 (S.aux_sym_10068 hγ (hj.trans hj'))
    (S.aux_sym_10068 hγ hj').eqv (S.aux_sym_10068 hd hj').eqv (S.aux_lem_21661 hγ hj hj')) (fun _ _ => rfl)
    fun E hE => ?_
  rw [← S.aux_eq_lem_12250 hγ hd hj' hE, add_tsub_cancel_of_le le]

private theorem eq_of_nnreal_lem_513 (lam : ℝ≥0) (hE : AuxNs2909 E) :
    S.G (lam • nnrealIndicatorDef_3 p) n n E ⊞₂ lam • aux_sym_5108 D n E = lam • aux_sym_9505 W E := by
  rw [S.aux_eq_lem_8545 aux_lem_31020 lam le_rfl hE, ← aux_sym_10020.aux_sym_7451, S.aux_eq_lem_3887 hE]

theorem aux_sym_9613 (hγ : aux_sym_8188 p γ) (le : ∀ μ, γ μ ≤ lam) (hj : j ≤ n) :
    Le (S.G γ n j) fun E => lam • aux_sym_9505 W E :=
  aux_sym_4366.aux_lem_33379 (aux_sym_4366.aux_lem_17272 (S.aux_sym_10068 hγ hj)
    (S.aux_sym_10068 (aux_lem_31020.smul lam) le_rfl).eqv ((aux_lem_27304 n).eqv.smul lam)
    (S.aux_sym_5971 hγ (aux_lem_31020.smul lam) (aux_sym_10109.aux_sym_232 hγ le) hj le_rfl)) (fun _ _ => rfl)
    fun _ hE => S.eq_of_nnreal_lem_513 lam hE

private theorem aux_lem_6079 (hγ : aux_sym_8188 p γ) (lam : ℝ≥0) : Cone (S.aux_sym_1281 n E) (S.co γ lam n E) := by
  refine .box ?_ (.smul lam (.gen (Or.inr (Or.inl rfl))))
  rw [← S.eq_of_nnreal_lem_527]
  exact S.aux_lem_6546 (of_nnreal_lem_4 hγ lam) le_rfl

theorem of_nnreal_lem_488 (hγ : aux_sym_8188 p γ) (lam : ℝ≥0) (n : ℕ) : AuxStruct273 (S.co γ lam n) :=
  ⟨(S.aux_sym_2841 _ n (of_nnreal_lem_4 hγ lam)).eqv.box ((aux_lem_27304 n).eqv.smul lam), fun _ hE =>
    ((S.aux_lem_5543 hE).2 _ (S.aux_lem_6079 hγ lam)).1⟩

theorem aux_eq_lem_2323 (hγ : aux_sym_8188 p γ) (le : ∀ μ, γ μ ≤ lam) (hE : AuxNs2909 E) :
    S.G γ n n E ⊞₂ S.co γ lam n E = lam • aux_sym_9505 W E := by
  have hK := (S.aux_lem_5543 hE).1
  have hd := of_nnreal_lem_4 hγ lam
  simp only [co]
  rw [← S.eq_of_nnreal_lem_527, ← hK.aux_lem_58 (S.aux_lem_6546 hγ le_rfl) (S.aux_lem_6546 hd le_rfl)
    (hK.smul lam _ (.gen (Or.inr (Or.inl rfl)))), ← S.aux_eq_lem_12250 hγ hd le_rfl hE,
    add_tsub_cancel_of_le (aux_sym_10109.aux_sym_232 hγ le), S.eq_of_nnreal_lem_513 lam hE]

theorem aux_eq_lem_12225 (hγ : aux_sym_8188 p γ) (le : ∀ μ, γ μ ≤ lam) (hj : j ≤ n) (hE : AuxNs2909 E) :
    aux_sym_6129 (S.G γ n j E) (S.co γ lam n E) = j * (lam * integralPrimeNnrealDef_3 p γ - integralPrimeNnrealDef p γ γ) := by
  have h := (S.aux_lem_5543 hE).1.add _ (S.aux_lem_6546 hγ le_rfl) _ (S.aux_lem_6079 hγ lam) _ (S.aux_lem_6546 hγ hj)
  rw [S.aux_eq_lem_2323 hγ le hE, eq_of_nnreal_lem_359, aux_sym_876, S.aux_sym_3703 hγ hj hE,
    S.gram γ γ n j n E hγ hγ hj le_rfl hE, min_eq_left hj] at h
  linear_combination -h

theorem eq_zero_of_zmod_lem_25 {σ : Type} [Fintype σ] [DecidableEq σ] {E : σ → aux_sym_1797 → ZMod (p ^ n)}
    (hE : AuxNs2909 fun ω α => E α ω) :
    ∃ ℒ : Set W.M.F, AuxNs938 ℒ ∧ (∀ α x, Cone (S.aux_sym_1281 n (E α)) x → x ∈ ℒ) ∧
      (∀ x ∈ ℒ, AuxNs3846 x ∧ aux_sym_34 (fun ω α => E α ω) x) ∧
      ∀ α α' x x', α ≠ α' → Cone (S.aux_sym_1281 n (E α)) x → Cone (S.aux_sym_1281 n (E α')) x' →
        aux_sym_6129 x x' = 0 := by
  obtain ⟨hu, hi⟩ := aux_iff_lem_1763.1 hE
  obtain ⟨ℒ, h_step_50765, sub, hN, -⟩ :=
    finset_sum_eq_lem_153 hi (fun α => (S.aux_lem_5543 (hu α)).1) fun α x hx => (S.aux_lem_5543 (hu α)).2 x hx
  refine ⟨ℒ, h_step_50765, fun α x hx => sub α hx, hN, fun α α' x x' e hx hx' => ?_⟩
  have h2 : AuxNs2909 (aux_sym_352 (E α) (E α')) := hE.comp (aux_lem_30302
    ((Pi.evalAddMonoidHom (fun _ => ZMod (p ^ n)) α).prod (Pi.evalAddMonoidHom _ α'))
    fun y => ⟨Pi.single α y.1 + Pi.single α' y.2, by simp [e, e.symm]⟩)
  have h1 := (S.aux_lem_5543 (hu α)).2 x hx
  have h := aux_sym_4366.aux_eq_lem_10659 h2.aux_lem_150 h1.1 h1.2 (aux_lem_5172 _).1.zero
    ((S.aux_lem_5543 (hu α')).2 x' hx').2
  rwa [aux_sym_4274, aux_eq_zero_lem_1076] at h

end aux_sym_10109
end aux_sym_4249.aux_sym_6157.aux_sym_4249.AuxNs4096
