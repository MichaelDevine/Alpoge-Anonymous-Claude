import Proofs.CoreArithmetic.Bounded2CoreArithmeticEqPart22
import Proofs.CoreArithmetic.CoreArithmeticNs1444CoreArithmeticLe

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 NumberField WittSubspaceNs70
open Arithmetic2.E (convexMeasureDef_52 ConvexMeasureNs2086)

namespace ConvexMeasureNs2000

structure MatrixLinearNs1402 (A : ConvexMeasureReductionNs) (n : ℕ) where
  V : Type
  R : Type
  val_fld_646 : Fintype V
  val_fld_830 : DecidableEq V
  val_fld_140 : Fintype R
  val_fld_5606 : DecidableEq R
  Z : V → convexMeasureDef_52
  z : V → ℝ
  w : R → V → A.CoreArithmeticNs16
  a : R × Fin n → ℝ≥0
  y : A.M.F
  e : ℝ
  c : ℕ

attribute [local instance] MatrixLinearNs1402.val_fld_646 MatrixLinearNs1402.val_fld_830 MatrixLinearNs1402.val_fld_140 MatrixLinearNs1402.val_fld_5606

variable {A : ConvexMeasureReductionNs} {n : ℕ}

def IsCoreArithmeticEqPred168 (K : CoreArithmeticNs104 A n) (s : MatrixLinearNs1402 A n) (p : SchemesCurvesNs400 × (s.V → convexMeasureDef_52)) : Prop :=
  ConvexMeasureNs2086 (Sum.elim s.Z p.2) (Sum.elim s.z s.z) 0 ∧
    K.CoreArithmeticNs3162 (Sum.elim s.Z p.2) (absDef_190 s.w s.w) (absDef_178 s.a s.a) (s.y ⊞₂ p.1 • s.y)
      (2 * s.e + 1) 100 (2 * s.c + 1) ∧
    tac_step_4 K.S (absDef_178 s.a s.a) 0 = √2 * tac_step_4 K.S s.a 0

open Classical in
def IsCoreArithmeticExistsPred22 (K : CoreArithmeticNs104 A n) (s : MatrixLinearNs1402 A n) : SchemesCurvesNs400 × (s.V → convexMeasureDef_52) :=
  if h : ∃ p, IsCoreArithmeticEqPred168 K s p then h.choose else (1, s.Z)

theorem core_arithmetic_prop_lem_3106 {K : CoreArithmeticNs104 A n} {s : MatrixLinearNs1402 A n} (h : ∃ p, IsCoreArithmeticEqPred168 K s p) :
    IsCoreArithmeticEqPred168 K s (IsCoreArithmeticExistsPred22 K s) := by
  unfold IsCoreArithmeticExistsPred22
  split
  · next h' => exact h'.choose_spec
  · contradiction

def next (K : CoreArithmeticNs104 A n) (s : MatrixLinearNs1402 A n) : MatrixLinearNs1402 A n where
  V := s.V ⊕ s.V
  R := s.R ⊕ s.R
  val_fld_646 := inferInstance
  val_fld_830 := inferInstance
  val_fld_140 := inferInstance
  val_fld_5606 := inferInstance
  Z := Sum.elim s.Z (IsCoreArithmeticExistsPred22 K s).2
  z := Sum.elim s.z s.z
  w := absDef_190 s.w s.w
  a := absDef_178 s.a s.a
  y := s.y ⊞₂ (IsCoreArithmeticExistsPred22 K s).1 • s.y
  e := 2 * s.e + 1
  c := 2 * s.c + 1

def log_exp_le_of_norm_lem_12 (K : CoreArithmeticNs104 A n) (s₀ : MatrixLinearNs1402 A n) : ℕ → MatrixLinearNs1402 A n
  | 0 => s₀
  | l + 1 => next K (log_exp_le_of_norm_lem_12 K s₀ l)

structure CardStruct102 (K : CoreArithmeticNs104 A n) (N : ℕ) (g : ℝ) (l : ℕ) (s : MatrixLinearNs1402 A n) : Prop where
  val_fld_160 : ConvexMeasureNs2086 s.Z s.z 0
  size : ∀ α, K.val_fld_6270 ≤ s.z α
  card : Fintype.card s.V ≤ 2 ^ l * N
  rep : K.CoreArithmeticNs3162 s.Z s.w s.a s.y s.e 100 s.c
  err : s.e + 1 = 2 ^ l * (K.coreArithmeticDef_1504 60 + 1)
  card_le_of_mvpoly_poly_lem_20 : s.c + 1 = 2 ^ (l + 1)
  gram : tac_step_4 K.S s.a 0 = √2 ^ l * g

theorem core_arithmetic_le_lem_770 {K : CoreArithmeticNs104 A n} (hK : K.CoreArithmeticNs1444) {l : ℕ} (hl : l ≤ K.j₀) :
    2 ^ (l + 1) ≤ 4 * K.Q ^ 42 := by
  have h₁ : 2 ^ l ≤ 2 ^ K.j₀ := Nat.pow_le_pow_right (by norm_num) hl
  rw [pow_succ]
  linarith [hK.depth.2.1]

theorem core_arithmetic_prop_lem_3636 {K : CoreArithmeticNs104 A n} (hK : K.CoreArithmeticNs1444) (hD : CoreArithmeticNs2218) {N : ℕ} {g : ℝ} {l : ℕ}
    {s : MatrixLinearNs1402 A n} (hl : l < K.j₀) (I : CardStruct102 K N g l s) :
    CardStruct102 K N g (l + 1) (next K s) := by
  have hc : 2 * s.c ≤ K.Q ^ 60 := by
    have h₁ : 2 ^ (l + 1 + 1) ≤ 4 * K.Q ^ 42 := core_arithmetic_le_lem_770 hK hl
    have h₂ := hK.core_arithmetic_le_lem_4868 (i := 42) (j := 60) (by norm_num)
    have h₃ : 2 ^ (l + 1 + 1) = 2 * 2 ^ (l + 1) := by rw [pow_succ, mul_comm]
    linarith [I.card_le_of_mvpoly_poly_lem_20]
  obtain ⟨g', Z', h_step_hyp_41566, hrep, h_step_hyp_9926⟩ := hD K hK s.Z s.z s.w s.a s.y s.e 100 s.c I.val_fld_160 I.rep hc
  obtain ⟨h₁, h₂, h₃⟩ := core_arithmetic_prop_lem_3106 ⟨(g', Z'), h_step_hyp_41566, hrep, h_step_hyp_9926⟩
  refine ⟨h₁, ?_, ?_, h₂, ?_, ?_, ?_⟩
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
    rw [h₃, I.gram, pow_succ]
    ring

theorem core_arithmetic_prop_of_abs_lem_2 {K : CoreArithmeticNs104 A n} (hK : K.CoreArithmeticNs1444) (hD : CoreArithmeticNs2218) {N : ℕ} {g : ℝ} {s₀ : MatrixLinearNs1402 A n}
    (h₀ : CardStruct102 K N g 0 s₀) : ∀ l ≤ K.j₀, CardStruct102 K N g l (log_exp_le_of_norm_lem_12 K s₀ l)
  | 0, _ => h₀
  | l + 1, hl => core_arithmetic_prop_lem_3636 hK hD hl (core_arithmetic_prop_of_abs_lem_2 hK hD h₀ l (Nat.le_of_succ_le hl))

theorem core_arithmetic_le_lem_2854 {K : CoreArithmeticNs104 A n} (hK : K.CoreArithmeticNs1444) (hM : CoreArithmeticNs1654) (hB : CoreArithmeticNs1594) (hR : IsAbsEqZeroPred4)
    {N : ℕ} (hN : N ≤ K.Q ^ 15 * 2 ^ K.r) {g : ℝ} {l : ℕ} {s : MatrixLinearNs1402 A n} (hl : l ≤ K.j₀)
    (I : CardStruct102 K N g l s) :
    K.ConvexMeasureNs408 (K.Q ^ 43) s.y ∧ norm_integral_eq_of_measurable_lem s.y.matrix_linear_eq_lem_3254 ≤ √2 ^ l * g + 2 ^ l * (2 * K.coreArithmeticDef_1504 60) := by
  have h₄ := core_arithmetic_le_lem_770 hK hl
  have h_step_hyp_11176 := hK.core_arithmetic_le_lem_4868 (i := 42) (j := 43) (by norm_num)
  have h_eq_hyp_7978 := hK.core_arithmetic_le_lem_4868 (i := 42) (j := 59) (by norm_num)
  have h_eq_hyp_2294 := hK.core_arithmetic_le_lem_4868 (i := 57) (j := 60) (by norm_num)
  have h_step_hyp_51620 := I.card_le_of_mvpoly_poly_lem_20
  refine ⟨(hM K hK).mono s.c _ s.y I.rep.1 (by linarith), ?_⟩
  have hcard : Fintype.card s.V ≤ K.Q ^ 60 * 2 ^ K.r := by
    have h₁ : 2 ^ l ≤ 2 ^ K.j₀ := Nat.pow_le_pow_right (by norm_num) hl
    calc Fintype.card s.V ≤ 2 ^ l * N := I.card
      _ ≤ 2 ^ K.j₀ * (K.Q ^ 15 * 2 ^ K.r) := Nat.mul_le_mul h₁ hN
      _ ≤ 2 * K.Q ^ 42 * (K.Q ^ 15 * 2 ^ K.r) := Nat.mul_le_mul_right _ hK.depth.2.1
      _ = 2 * K.Q ^ 57 * 2 ^ K.r := by ring
      _ ≤ K.Q ^ 60 * 2 ^ K.r := Nat.mul_le_mul_right _ (by linarith [Nat.zero_le (K.Q ^ 57)])
  have sumDef_588 := ((hB K hK).1 s.Z s.z 10 I.val_fld_160 I.size hcard (by norm_num)).1
  have h_step_hyp_16176 := (hR K hK s.Z s.w s.a s.a s.y s.y s.e s.e 100 100 s.c s.c sumDef_588 I.rep I.rep
    (by norm_num) (by norm_num) (by linarith)).2.2.1
  have matrix_linear_eq_lem_4016 := hK.core_arithmetic_le_lem_5704 (i := 60) le_rfl
  have h2 : (0 : ℝ) ≤ 2 ^ l := by positivity
  have hmul := mul_le_mul_of_nonneg_left matrix_linear_eq_lem_4016 h2
  have h_sum_hyp_8 := I.err
  rw [I.gram] at h_step_hyp_16176
  linarith [(abs_sub_le_iff.1 h_step_hyp_16176).1]

end ConvexMeasureNs2000

open ConvexMeasureNs2000 in
theorem core_arithmetic_eq_lem_8296 : ConvexMeasureConeNs28 := by
  intro hM _ hB hR hD A n K hK 𝒜 σ _ _ _ _ Z z w a y h_step_hyp_41566 hsize hcard hrep
  let s₀ : MatrixLinearNs1402 A n := ⟨𝒜, σ, inferInstance, inferInstance, inferInstance, inferInstance,
    Z, z, w, a, y, K.coreArithmeticDef_1504 60, 1⟩
  have h₀ : CardStruct102 K (K.Q ^ 15 * 2 ^ K.r) (tac_step_4 K.S a 0) 0 s₀ :=
    ⟨h_step_hyp_41566, hsize, by simpa using hcard, hrep, by simp [s₀], by simp [s₀], by simp [s₀]⟩
  refine ⟨fun l => (log_exp_le_of_norm_lem_12 K s₀ l).y, fun l => (IsCoreArithmeticExistsPred22 K (log_exp_le_of_norm_lem_12 K s₀ l)).1, rfl, fun _ => rfl, ?_⟩
  intro l hl
  exact core_arithmetic_le_lem_2854 hK hM hB hR le_rfl hl (core_arithmetic_prop_of_abs_lem_2 hK hD h₀ l hl)

end Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2
