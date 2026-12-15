import Proofs.CoreArithmetic.Bounded2CoreArithmeticEqPart30
import Proofs.CoreArithmetic.CoreArithmeticNs1444CoreArithmeticLe
import Proofs.ConvexMeasure.ConvexMeasureNs106ConvexMeasureMeasurable

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 NumberField WittSubspaceNs70
open Arithmetic2.E (convexMeasureDef_52 ConvexMeasureNs2086 MatrixLinearNs2764 convexMeasureDef_90)
open Arithmetic2.E.CoreArithmeticNs3364 (matrix_linear_exists_lem_20)

namespace ConvexMeasureNs2000

structure MatrixLinearNs1402 (A : ConvexMeasureReductionNs) (n : ℕ) (𝒮 : Type) where
  V : Type
  R : Type
  val_fld_646 : Fintype V
  val_fld_830 : DecidableEq V
  val_fld_140 : Fintype R
  val_fld_5606 : DecidableEq R
  Z : V → convexMeasureDef_52
  z : V → ℝ
  w : R → 𝒮 ⊕ V → A.CoreArithmeticNs16
  a : R × Fin n → ℝ≥0
  y : A.M.F
  e : ℝ
  c : ℕ
  I : Finset CombinatoricsGraphNs16

attribute [local instance] MatrixLinearNs1402.val_fld_646 MatrixLinearNs1402.val_fld_830 MatrixLinearNs1402.val_fld_140 MatrixLinearNs1402.val_fld_5606

variable {A : ConvexMeasureReductionNs} {n : ℕ} {𝒮 : Type} [Fintype 𝒮] [DecidableEq 𝒮]

def IsCoreArithmeticEqPred168 (K : CoreArithmeticNs104 A n) (Z₀ : 𝒮 → convexMeasureDef_52) (z₀ : 𝒮 → ℝ) (I₀ : Finset CombinatoricsGraphNs16) (s : MatrixLinearNs1402 A n 𝒮)
    (p : SchemesCurvesNs400 × (s.V → convexMeasureDef_52) × Finset CombinatoricsGraphNs16) : Prop :=
  WittSubspacePointsNs4 I₀ p.1 ∧ Disjoint I₀ p.2.2 ∧ (∀ α, DependsOn (Sum.elim s.Z p.2.1 α) (p.2.2 : Set CombinatoricsGraphNs16)) ∧
    (∀ P, ConvexMeasureNs2250 P fun α => IsAbsPropPred24 s.w α ∘ Sum.inr) ∧
    ConvexMeasureNs2086 (Sum.elim Z₀ (Sum.elim s.Z p.2.1)) (Sum.elim z₀ (Sum.elim s.z s.z)) 0 ∧
    K.CoreArithmeticNs3162 (Sum.elim Z₀ (Sum.elim s.Z p.2.1)) (IsAbsPropPred24 s.w) (absDef_178 s.a s.a) (s.y ⊞₂ p.1 • s.y)
      (2 * s.e + 1) 100 (2 * s.c + 1) ∧
    tac_step_4 K.S (absDef_178 s.a s.a) 0 = √2 * tac_step_4 K.S s.a 0

open Classical in
def IsCoreArithmeticExistsPred22 (K : CoreArithmeticNs104 A n) (Z₀ : 𝒮 → convexMeasureDef_52) (z₀ : 𝒮 → ℝ) (I₀ : Finset CombinatoricsGraphNs16) (s : MatrixLinearNs1402 A n 𝒮) :
    SchemesCurvesNs400 × (s.V → convexMeasureDef_52) × Finset CombinatoricsGraphNs16 :=
  if h : ∃ p, IsCoreArithmeticEqPred168 K Z₀ z₀ I₀ s p then h.choose else (1, s.Z, s.I)

theorem core_arithmetic_prop_lem_3106 {K : CoreArithmeticNs104 A n} {Z₀ : 𝒮 → convexMeasureDef_52} {z₀ : 𝒮 → ℝ} {I₀ : Finset CombinatoricsGraphNs16}
    {s : MatrixLinearNs1402 A n 𝒮} (h : ∃ p, IsCoreArithmeticEqPred168 K Z₀ z₀ I₀ s p) :
    IsCoreArithmeticEqPred168 K Z₀ z₀ I₀ s (IsCoreArithmeticExistsPred22 K Z₀ z₀ I₀ s) := by
  unfold IsCoreArithmeticExistsPred22
  split
  · next h' => exact h'.choose_spec
  · contradiction

theorem matrix_eq_lem_2390 (I₀ : Finset CombinatoricsGraphNs16) : WittSubspacePointsNs4 I₀ 1 := by
  unfold WittSubspacePointsNs4
  exact MatrixLinearNs370.convex_measure_iff_lem_130.mpr (one_mem _)

theorem core_arithmetic_prop_lem_1214 (K : CoreArithmeticNs104 A n) (Z₀ : 𝒮 → convexMeasureDef_52) (z₀ : 𝒮 → ℝ) (I₀ : Finset CombinatoricsGraphNs16)
    (s : MatrixLinearNs1402 A n 𝒮) : WittSubspacePointsNs4 I₀ (IsCoreArithmeticExistsPred22 K Z₀ z₀ I₀ s).1 := by
  unfold IsCoreArithmeticExistsPred22
  split
  · next h => exact h.choose_spec.1
  · exact matrix_eq_lem_2390 I₀

def next (K : CoreArithmeticNs104 A n) (Z₀ : 𝒮 → convexMeasureDef_52) (z₀ : 𝒮 → ℝ) (I₀ : Finset CombinatoricsGraphNs16) (s : MatrixLinearNs1402 A n 𝒮) :
    MatrixLinearNs1402 A n 𝒮 where
  V := s.V ⊕ s.V
  R := s.R ⊕ s.R
  val_fld_646 := inferInstance
  val_fld_830 := inferInstance
  val_fld_140 := inferInstance
  val_fld_5606 := inferInstance
  Z := Sum.elim s.Z (IsCoreArithmeticExistsPred22 K Z₀ z₀ I₀ s).2.1
  z := Sum.elim s.z s.z
  w := IsAbsPropPred24 s.w
  a := absDef_178 s.a s.a
  y := s.y ⊞₂ (IsCoreArithmeticExistsPred22 K Z₀ z₀ I₀ s).1 • s.y
  e := 2 * s.e + 1
  c := 2 * s.c + 1
  I := (IsCoreArithmeticExistsPred22 K Z₀ z₀ I₀ s).2.2

def log_exp_le_of_norm_lem_12 (K : CoreArithmeticNs104 A n) (Z₀ : 𝒮 → convexMeasureDef_52) (z₀ : 𝒮 → ℝ) (I₀ : Finset CombinatoricsGraphNs16) (s₀ : MatrixLinearNs1402 A n 𝒮) :
    ℕ → MatrixLinearNs1402 A n 𝒮
  | 0 => s₀
  | l + 1 => next K Z₀ z₀ I₀ (log_exp_le_of_norm_lem_12 K Z₀ z₀ I₀ s₀ l)

structure CardStruct102 (K : CoreArithmeticNs104 A n) (Z₀ : 𝒮 → convexMeasureDef_52) (z₀ : 𝒮 → ℝ) (I₀ : Finset CombinatoricsGraphNs16) (N : ℕ)
    (g : ℝ) (l : ℕ) (s : MatrixLinearNs1402 A n 𝒮) : Prop where
  val_fld_160 : ConvexMeasureNs2086 (Sum.elim Z₀ s.Z) (Sum.elim z₀ s.z) 0
  size : ∀ α, K.val_fld_6270 ≤ s.z α
  card : Fintype.card s.V ≤ 2 ^ l * N
  lin_indep_submodule_disjoint_exists_lem : Disjoint I₀ s.I
  dep : ∀ α, DependsOn (s.Z α) (s.I : Set CombinatoricsGraphNs16)
  frame : ∀ P, ConvexMeasureNs2250 P fun α => s.w α ∘ Sum.inr
  rep : K.CoreArithmeticNs3162 (Sum.elim Z₀ s.Z) s.w s.a s.y s.e 100 s.c
  err : s.e + 1 = 2 ^ l * (K.coreArithmeticDef_1504 60 + 1)
  card_le_of_mvpoly_poly_lem_20 : s.c + 1 = 2 ^ (l + 1)
  gram : tac_step_4 K.S s.a 0 = √2 ^ l * g

theorem core_arithmetic_le_lem_770 {K : CoreArithmeticNs104 A n} (hK : K.CoreArithmeticNs1444) {l : ℕ} (hl : l ≤ K.j₀) :
    2 ^ (l + 1) ≤ 4 * K.Q ^ 42 := by
  have h₁ : 2 ^ l ≤ 2 ^ K.j₀ := Nat.pow_le_pow_right (by norm_num) hl
  rw [pow_succ]
  linarith [hK.depth.2.1]

theorem core_arithmetic_prop_lem_3636 {K : CoreArithmeticNs104 A n} (hK : K.CoreArithmeticNs1444) (hD : CoreArithmeticNs2218) {Z₀ : 𝒮 → convexMeasureDef_52} {z₀ : 𝒮 → ℝ}
    {I₀ : Finset CombinatoricsGraphNs16} (h_le_hyp_14048 : ∀ s, DependsOn (Z₀ s) (I₀ : Set CombinatoricsGraphNs16)) {N : ℕ} {g : ℝ} {l : ℕ}
    {s : MatrixLinearNs1402 A n 𝒮} (hl : l < K.j₀) (I : CardStruct102 K Z₀ z₀ I₀ N g l s) :
    CardStruct102 K Z₀ z₀ I₀ N g (l + 1) (next K Z₀ z₀ I₀ s) := by
  have hc : 2 * s.c ≤ K.Q ^ 60 := by
    have h₁ : 2 ^ (l + 1 + 1) ≤ 4 * K.Q ^ 42 := core_arithmetic_le_lem_770 hK hl
    have h₂ := hK.core_arithmetic_le_lem_4868 (i := 42) (j := 60) (by norm_num)
    have h₃ : 2 ^ (l + 1 + 1) = 2 * 2 ^ (l + 1) := by rw [pow_succ, mul_comm]
    linarith [I.card_le_of_mvpoly_poly_lem_20]
  obtain ⟨g', Z', I', hk, hdisj, h_lin_indep_not_hyp, hframe, h_step_hyp_41566, hrep, h_step_hyp_9926⟩ :=
    hD K hK Z₀ s.Z z₀ s.z I₀ s.I s.w s.a s.y s.e 100 s.c I.val_fld_160 I.lin_indep_submodule_disjoint_exists_lem h_le_hyp_14048 I.dep I.frame I.rep hc
  obtain ⟨_, d₁, e₁, f₁, c₁, r₁, g₁⟩ :=
    core_arithmetic_prop_lem_3106 ⟨(g', Z', I'), hk, hdisj, h_lin_indep_not_hyp, hframe, h_step_hyp_41566, hrep, h_step_hyp_9926⟩
  refine ⟨c₁, ?_, ?_, d₁, e₁, f₁, r₁, ?_, ?_, ?_⟩
  · rintro (α | α) <;> exact I.size α
  · change Fintype.card (s.V ⊕ s.V) ≤ 2 ^ (l + 1) * N
    rw [Fintype.card_sum, pow_succ]
    linarith [I.card]
  · change 2 * s.e + 1 + 1 = 2 ^ (l + 1) * (K.coreArithmeticDef_1504 60 + 1)
    rw [pow_succ]
    linear_combination 2 * I.err
  · change 2 * s.c + 1 + 1 = 2 ^ (l + 1 + 1)
    rw [pow_succ 2 (l + 1)]
    linarith [I.card_le_of_mvpoly_poly_lem_20]
  · change tac_step_4 K.S (absDef_178 s.a s.a) 0 = √2 ^ (l + 1) * g
    rw [g₁, I.gram, pow_succ]
    ring

theorem core_arithmetic_prop_of_abs_lem_2 {K : CoreArithmeticNs104 A n} (hK : K.CoreArithmeticNs1444) (hD : CoreArithmeticNs2218) {Z₀ : 𝒮 → convexMeasureDef_52} {z₀ : 𝒮 → ℝ}
    {I₀ : Finset CombinatoricsGraphNs16} (h_le_hyp_14048 : ∀ s, DependsOn (Z₀ s) (I₀ : Set CombinatoricsGraphNs16)) {N : ℕ} {g : ℝ}
    {s₀ : MatrixLinearNs1402 A n 𝒮} (h₀ : CardStruct102 K Z₀ z₀ I₀ N g 0 s₀) :
    ∀ l ≤ K.j₀, CardStruct102 K Z₀ z₀ I₀ N g l (log_exp_le_of_norm_lem_12 K Z₀ z₀ I₀ s₀ l)
  | 0, _ => h₀
  | l + 1, hl => core_arithmetic_prop_lem_3636 hK hD h_le_hyp_14048 hl (core_arithmetic_prop_of_abs_lem_2 hK hD h_le_hyp_14048 h₀ l (Nat.le_of_succ_le hl))

theorem core_arithmetic_le_lem_2854 {K : CoreArithmeticNs104 A n} (hK : K.CoreArithmeticNs1444) (hM : CoreArithmeticNs1654) (hB : CoreArithmeticNs1594) (hR : IsAbsEqZeroPred4)
    {Z₀ : 𝒮 → convexMeasureDef_52} {z₀ : 𝒮 → ℝ} {I₀ : Finset CombinatoricsGraphNs16} (hz₀ : ∀ s, K.val_fld_6270 ≤ z₀ s)
    (hS : Fintype.card 𝒮 ≤ K.Q ^ 15 * 2 ^ K.r) {N : ℕ} (hN : N ≤ K.Q ^ 15 * 2 ^ K.r) {g : ℝ}
    {l : ℕ} {s : MatrixLinearNs1402 A n 𝒮} (hl : l ≤ K.j₀) (I : CardStruct102 K Z₀ z₀ I₀ N g l s) :
    K.ConvexMeasureNs408 (K.Q ^ 43) s.y ∧ norm_integral_eq_of_measurable_lem s.y.matrix_linear_eq_lem_3254 ≤ √2 ^ l * g + 2 ^ l * (2 * K.coreArithmeticDef_1504 60) := by
  have h₄ := core_arithmetic_le_lem_770 hK hl
  have h_step_hyp_11176 := hK.core_arithmetic_le_lem_4868 (i := 42) (j := 43) (by norm_num)
  have h_eq_hyp_7978 := hK.core_arithmetic_le_lem_4868 (i := 42) (j := 59) (by norm_num)
  have h_eq_hyp_2294 := hK.core_arithmetic_le_lem_4868 (i := 57) (j := 60) (by norm_num)
  have h_step_hyp_51620 := I.card_le_of_mvpoly_poly_lem_20
  refine ⟨(hM K hK).mono s.c _ s.y I.rep.1 (by linarith), ?_⟩
  have hcard : Fintype.card (𝒮 ⊕ s.V) ≤ K.Q ^ 60 * 2 ^ K.r := by
    have h_card_supp_le_hyp : Fintype.card s.V ≤ 2 ^ l * (K.Q ^ 15 * 2 ^ K.r) :=
      I.card.trans (Nat.mul_le_mul_left _ hN)
    have matrix_linear_le_lem_796 : K.Q ^ 15 * 2 ^ K.r ≤ 2 ^ l * (K.Q ^ 15 * 2 ^ K.r) :=
      Nat.le_mul_of_pos_left _ (by positivity)
    calc Fintype.card (𝒮 ⊕ s.V) = Fintype.card 𝒮 + Fintype.card s.V := Fintype.card_sum
      _ ≤ 2 ^ (l + 1) * (K.Q ^ 15 * 2 ^ K.r) := by rw [pow_succ]; nlinarith
      _ ≤ 4 * K.Q ^ 42 * (K.Q ^ 15 * 2 ^ K.r) := Nat.mul_le_mul_right _ h₄
      _ = 4 * K.Q ^ 57 * 2 ^ K.r := by ring
      _ ≤ K.Q ^ 60 * 2 ^ K.r :=
        Nat.mul_le_mul_right _ (by linarith [Nat.zero_le (K.Q ^ 57)] : 4 * K.Q ^ 57 ≤ K.Q ^ 60)
  have hsize : ∀ α, K.val_fld_6270 ≤ Sum.elim z₀ s.z α := by
    rintro (α | α)
    · exact hz₀ α
    · exact I.size α
  have sumDef_588 := ((hB K hK).1 (Sum.elim Z₀ s.Z) (Sum.elim z₀ s.z) 10 I.val_fld_160 hsize hcard
    (by norm_num)).1
  have h_step_hyp_16176 := (hR K hK (Sum.elim Z₀ s.Z) s.w s.a s.a s.y s.y s.e s.e 100 100 s.c s.c sumDef_588 I.rep
    I.rep (by norm_num) (by norm_num) (by linarith)).2.2.1
  have matrix_linear_eq_lem_4016 := hK.core_arithmetic_le_lem_5704 (i := 60) le_rfl
  have h2 : (0 : ℝ) ≤ 2 ^ l := by positivity
  have hmul := mul_le_mul_of_nonneg_left matrix_linear_eq_lem_4016 h2
  have h_sum_hyp_8 := I.err
  rw [I.gram] at h_step_hyp_16176
  linarith [(abs_sub_le_iff.1 h_step_hyp_16176).1]

section Split
variable {K : CoreArithmeticNs104 A n} {σ : Type} [Fintype σ] [DecidableEq σ] [WittSubspaceNs18 σ]

def split (K : CoreArithmeticNs104 A n) (σ : Type) :
    {l : σ × K.C // l.2 ≠ ∅} ⊕ {l : σ × K.C // ¬l.2 ≠ ∅} ≃ σ × K.C :=
  Equiv.sumCompl fun l : σ × K.C => l.2 ≠ ∅

theorem card_le_lem_846 (p : σ × K.C → Prop) [DecidablePred p] :
    Fintype.card {l // p l} ≤ Fintype.card σ * 2 ^ K.r := by
  refine (Fintype.card_subtype_le p).trans (le_of_eq ?_)
  simp [Fintype.card_prod, Fintype.card_finset]

theorem core_arithmetic_ne_lem_168 (P : A.CoreArithmeticInjNs2) :
    ConvexMeasureNs2250 P fun (α : σ) (x : {l : σ × K.C // ¬l.2 ≠ ∅}) => K.polynomial_rings_eq_lem_4394 σ α x.1 := by
  refine Fintype.linearIndependent_iff.2 fun g hg α => ?_
  have h := congrFun hg ⟨(α, ∅), by simp⟩
  have hr : ∀ β, K.polynomial_rings_eq_lem_4394 σ β (α, ∅) = if α = β then 1 else 0 := fun β => by
    simp only [CoreArithmeticNs104.polynomial_rings_eq_lem_4394, CoreArithmeticNs104.row]
    split_ifs <;> simp_all [K.prop_fld_1396]
  simp only [Finset.sum_apply, Pi.smul_apply, Matrix.of_apply, hr] at h
  rw [Finset.sum_eq_single α (fun β _ hβ => by simp [Ne.symm hβ]) (by simp)] at h
  simpa using h

theorem core_arithmetic_eq_lem_12818 {τ : Type} [Fintype τ] (e : τ ≃ σ × K.C) (Z : σ × K.C → convexMeasureDef_52) :
    MatrixLinearNs2764 (convexMeasureDef_90 1 Z) (matrix_linear_exists_lem_20 (fun v => v ∘ e.symm) (Z ∘ e)) ((0 : ℕ) * K.π) := by
  have h : ∀ ω, ¬∃ x, convexMeasureDef_90 1 Z x ω ≠ matrix_linear_exists_lem_20 (fun v => v ∘ e.symm) (Z ∘ e) x ω := by
    rintro ω ⟨x, hx⟩
    refine hx ?_
    simp only [convexMeasureDef_90, matrix_linear_exists_lem_20, MatrixLinearNs370.convex_measure_iff_lem_130.mpr (one_mem _), Function.comp_apply,
      Equiv.apply_symm_apply]
    first | rfl | simp
  simp only [MatrixLinearNs2764, Nat.cast_zero, zero_mul]
  exact (MatrixLinearNs370.CombinatoricsGraphNs104.convex_measure_eq_zero_lem_50 h).le

theorem core_arithmetic_eq_lem_2222 {τ : Type} [Fintype τ] (e : τ ≃ σ × K.C) :
    IsCoreArithmeticPropPred62 (fun v => v ∘ e.symm) (K.polynomial_rings_eq_lem_4394 σ) (fun α => K.polynomial_rings_eq_lem_4394 σ α ∘ e) := by
  refine ⟨⟨fun _ _ => rfl, fun u => ⟨u ∘ e, by funext l; simp⟩⟩, fun α v => ?_⟩
  simp only [sum_eq_lem_32]
  rw [← Equiv.sum_comp e]
  simp

end Split

end ConvexMeasureNs2000

open ConvexMeasureNs2000 in
theorem core_arithmetic_eq_lem_8296 : ConvexMeasureConeNs28 := by
  intro hM hRK hB hR hD A n K hK σ _ _ _ Z z I₀ I a y h_step_hyp_41566 hcard hdisj h_step_hyp_44216 h_lin_indep_not_hyp hrep
  let e := split K σ
  let Z₀ : {l : σ × K.C // l.2 ≠ ∅} → convexMeasureDef_52 := fun s => Z s.1
  let z₀ : {l : σ × K.C // l.2 ≠ ∅} → ℝ := fun s => K.IsMatrixLinearLePred z s.1
  let s₀ : MatrixLinearNs1402 A n {l : σ × K.C // l.2 ≠ ∅} :=
    ⟨{l : σ × K.C // ¬l.2 ≠ ∅}, σ, inferInstance, inferInstance, inferInstance, inferInstance,
      fun x => Z x.1, fun x => K.IsMatrixLinearLePred z x.1, fun α => K.polynomial_rings_eq_lem_4394 σ α ∘ e, a, y, K.coreArithmeticDef_1504 60, 1, I⟩
  have h_step_hyp_56416 : Sum.elim Z₀ s₀.Z = Z ∘ e := by
    funext x
    cases x <;> rfl
  have h_step_hyp_40174 : Sum.elim z₀ s₀.z = K.IsMatrixLinearLePred z ∘ e := by
    funext x
    cases x <;> rfl
  have h_step_hyp_8892 : Fintype.card σ * 2 ^ K.r ≤ K.Q ^ 15 * 2 ^ K.r := Nat.mul_le_mul_right _ hcard
  have h_le_hyp_14048 : ∀ s, DependsOn (Z₀ s) (I₀ : Set CombinatoricsGraphNs16) := by
    rintro ⟨⟨α, c⟩, hc⟩
    exact h_step_hyp_44216 α c hc
  have h_eq_hyp_1408 : ConvexMeasureNs2086 (Sum.elim Z₀ s₀.Z) (Sum.elim z₀ s₀.z) 0 := by
    rw [h_step_hyp_56416, h_step_hyp_40174]
    exact Arithmetic2.E.ConvexMeasureNs106.convex_measure_eq_lem_200 Z (K.IsMatrixLinearLePred z) 0 h_step_hyp_41566 e.toEmbedding
  have h_exp_eq_hyp : K.CoreArithmeticNs3162 (Sum.elim Z₀ s₀.Z) s₀.w a y (K.coreArithmeticDef_1504 60) 100 1 := by
    rw [h_step_hyp_56416]
    have h := (hRK K hK Z (K.polynomial_rings_eq_lem_4394 σ)).carry (Z ∘ e) (fun v => v ∘ e.symm)
      (fun α => K.polynomial_rings_eq_lem_4394 σ α ∘ e) 1 a y (K.coreArithmeticDef_1504 60) 100 0 1 h_step_hyp_41566.1 (core_arithmetic_eq_lem_12818 e Z) (core_arithmetic_eq_lem_2222 e)
      (by simpa using hrep)
    simpa using h
  have h₀ : CardStruct102 K Z₀ z₀ I₀ (K.Q ^ 15 * 2 ^ K.r) (tac_step_4 K.S a 0) 0 s₀ :=
    { val_fld_160 := h_eq_hyp_1408
      size := fun _ => le_max_left _ _
      card := by
        show Fintype.card {l : σ × K.C // ¬l.2 ≠ ∅} ≤ 2 ^ 0 * (K.Q ^ 15 * 2 ^ K.r)
        rw [_root_.pow_zero, one_mul]
        exact (card_le_lem_846 (K := K) (fun l : σ × K.C => ¬l.2 ≠ ∅)).trans h_step_hyp_8892
      lin_indep_submodule_disjoint_exists_lem := hdisj
      dep := by
        rintro ⟨⟨α, c⟩, hc⟩
        simp only [not_not] at hc
        subst hc
        exact h_lin_indep_not_hyp α
      frame := core_arithmetic_ne_lem_168
      rep := h_exp_eq_hyp
      err := by simp [s₀]
      card_le_of_mvpoly_poly_lem_20 := by simp [s₀]
      gram := by simp [s₀] }
  refine ⟨fun l => (log_exp_le_of_norm_lem_12 K Z₀ z₀ I₀ s₀ l).y, fun l => (IsCoreArithmeticExistsPred22 K Z₀ z₀ I₀ (log_exp_le_of_norm_lem_12 K Z₀ z₀ I₀ s₀ l)).1,
    fun l => core_arithmetic_prop_lem_1214 K Z₀ z₀ I₀ _, rfl, fun _ => rfl, ?_⟩
  intro l hl
  exact core_arithmetic_le_lem_2854 hK hM hB hR (fun _ => le_max_left _ _)
    ((card_le_lem_846 (K := K) (fun l : σ × K.C => l.2 ≠ ∅)).trans h_step_hyp_8892) le_rfl hl
    (core_arithmetic_prop_of_abs_lem_2 hK hD h_le_hyp_14048 h₀ l hl)

end Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2
