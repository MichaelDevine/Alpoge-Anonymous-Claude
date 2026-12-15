import Proofs.CoreArithmetic.CoreArithmeticNs3662CoreArithmeticPred44
import Proofs.MatrixLinear.CoreArithmeticNs3662MatrixLinearLe
import Proofs.MatrixLinear.CoreArithmeticNs3662LocalMatrixLinearEqPart2

noncomputable section

namespace Arithmetic2.CoreArithmeticNs3662

open Module
open scoped NNReal Classical

set_option linter.unusedSectionVars false

theorem log_iff_lem_4 (a : ℝ≥0) (n : ℤ) : matrixLinearDef_900 (a ^ n) = n * matrixLinearDef_900 a := by
  unfold matrixLinearDef_900
  rw [NNReal.coe_zpow, Real.log_zpow]
  ring

theorem log_iff_lem_6 {a a' : ℝ≥0} (ha : a ≠ 0) (ha' : a' ≠ 0) : matrixLinearDef_900 a ≤ matrixLinearDef_900 a' ↔ a' ≤ a := by
  unfold matrixLinearDef_900
  rw [neg_le_neg_iff, Real.log_le_log_iff (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ha'))
    (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ha))]
  exact NNReal.coe_le_coe

theorem log_iff_lem_10 {a : ℝ≥0} (ha : a ≠ 0) : 0 < matrixLinearDef_900 a ↔ a < 1 := by
  unfold matrixLinearDef_900
  rw [neg_pos, Real.log_neg_iff (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ha))]
  exact NNReal.coe_lt_one

theorem core_arithmetic_ne_zero_lem_18 {a : ℝ≥0} (h : matrixLinearDef_900 a = 1) : a ≠ 0 ∧ a < 1 := by
  have ha : a ≠ 0 := by
    rintro rfl
    simp [matrixLinearDef_900] at h
  exact ⟨ha, (log_iff_lem_10 ha).mp (by rw [h]; exact one_pos)⟩

section CoreArithmeticNs3360

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F]
variable {b : Valuation Ω ℝ≥0} {S : MatrixLinearNs2202 L} {M : CoreArithmeticNs3360 F S}

namespace CoreArithmeticNs1792
variable (h : CoreArithmeticNs1792 b M)
include h

theorem core_arithmetic_eq_zero_lem_278 (i : S.ι) : M.red i 0 = 0 :=
  (h.core_arithmetic_eq_zero_lem_196 i 0 (by simp)).mpr (by simp)

theorem ideal_iff_lem_106 (i : S.ι) : M.red i 1 = 1 := by
  simpa using h.val_iff_lem_208 i 1

theorem core_arithmetic_eq_lem_6620 {i : S.ι} {f : F} (hf : M.v i f ≤ 1) : M.red i (-f) = -M.red i f := by
  have h1 := h.zmod_le_lem_42 i f (-f) hf (by rwa [Valuation.map_neg])
  rw [add_neg_cancel, h.core_arithmetic_eq_zero_lem_278 i] at h1
  exact (neg_eq_of_add_eq_zero_right h1.symm).symm

theorem core_arithmetic_eq_lem_7778 {i : S.ι} {f f' : F} (hf : M.v i f ≤ 1) (hf' : M.v i f' ≤ 1) :
    M.red i (f - f') = M.red i f - M.red i f' := by
  rw [sub_eq_add_neg, h.zmod_le_lem_42 i f (-f') hf (by rwa [Valuation.map_neg]), h.core_arithmetic_eq_lem_6620 hf', sub_eq_add_neg]

theorem core_arithmetic_le_lem_5036 {i : S.ι} {f f' : F} (hf : M.v i f ≤ 1) (hf' : M.v i f' ≤ 1) : M.v i (f - f') ≤ 1 :=
  le_trans (Valuation.map_sub _ _ _) (max_le hf hf')

theorem core_arithmetic_le_lem_6336 {i : S.ι} {f f' : F} (hf : M.v i f ≤ 1) (hf' : M.v i f' ≤ 1) : M.v i (f + f') ≤ 1 :=
  le_trans (Valuation.map_add _ _ _) (max_le hf hf')

theorem core_arithmetic_le_lem_4136 {i : S.ι} {f f' : F} (hf : M.v i f ≤ 1) (hf' : M.v i f' ≤ 1) : M.v i (f * f') ≤ 1 := by
  rw [Valuation.map_mul]
  exact mul_le_one' hf hf'

theorem abs_sum_le_lem_66 {i : S.ι} {f : F} (hf : M.v i f ≤ 1) (n : ℕ) : M.red i (f ^ n) = M.red i f ^ n := by
  induction n with
  | zero => simpa using h.ideal_iff_lem_106 i
  | succ n ih =>
    rw [pow_succ, h.zmod_le_lem_74 i _ _ (by rw [Valuation.map_pow]; exact pow_le_one₀ (by simp) hf) hf, ih, pow_succ]

theorem sum_eq_lem_1344 {i : S.ι} {ι : Type} (s : Finset ι) (g : ι → F) (hg : ∀ j ∈ s, M.v i (g j) ≤ 1) :
    M.red i (∑ j ∈ s, g j) = ∑ j ∈ s, M.red i (g j) ∧ M.v i (∑ j ∈ s, g j) ≤ 1 := by
  induction s using Finset.induction_on with
  | empty => exact ⟨by simpa using h.core_arithmetic_eq_zero_lem_278 i, by simp⟩
  | insert a s ha ih =>
    have ih' := ih fun j hj => hg j (Finset.mem_insert_of_mem hj)
    have hga := hg a (Finset.mem_insert_self a s)
    rw [Finset.sum_insert ha, Finset.sum_insert ha, h.zmod_le_lem_42 i _ _ hga ih'.2, ih'.1]
    exact ⟨rfl, h.core_arithmetic_le_lem_6336 hga ih'.2⟩

theorem prod_le_lem_10 {i : S.ι} {ι : Type} (s : Finset ι) (g : ι → F) (hg : ∀ j ∈ s, M.v i (g j) ≤ 1) :
    M.red i (∏ j ∈ s, g j) = ∏ j ∈ s, M.red i (g j) ∧ M.v i (∏ j ∈ s, g j) ≤ 1 := by
  induction s using Finset.induction_on with
  | empty => exact ⟨by simpa using h.ideal_iff_lem_106 i, by simp⟩
  | insert a s ha ih =>
    have ih' := ih fun j hj => hg j (Finset.mem_insert_of_mem hj)
    have hga := hg a (Finset.mem_insert_self a s)
    rw [Finset.prod_insert ha, Finset.prod_insert ha, h.zmod_le_lem_74 i _ _ hga ih'.2, ih'.1]
    exact ⟨rfl, h.core_arithmetic_le_lem_4136 hga ih'.2⟩

theorem core_arithmetic_iff_lem_1046 {i : S.ι} {f : F} (hf : M.v i f ≤ 1) : M.v i f = 1 ↔ M.red i f ≠ 0 := by
  rw [Ne, h.core_arithmetic_eq_zero_lem_196 i f hf, not_lt]
  exact ⟨fun e => e.ge, fun e => le_antisymm hf e⟩

theorem core_arithmetic_ne_zero_lem_542 {i : S.ι} {f : F} (hf : M.v i f = 1) : M.red i f⁻¹ = (M.red i f)⁻¹ := by
  have core_arithmetic_eq_zero_lem_46 : f ≠ 0 := by
    rintro rfl
    simp at hf
  have hi : M.v i f⁻¹ = 1 := by rw [map_inv₀, hf, inv_one]
  have h1 := h.zmod_le_lem_74 i f f⁻¹ hf.le hi.le
  rw [mul_inv_cancel₀ core_arithmetic_eq_zero_lem_46, h.ideal_iff_lem_106 i] at h1
  exact (eq_inv_of_mul_eq_one_right h1.symm)

theorem core_arithmetic_eq_lem_23342 {i : S.ι} {f g : F} (hf : M.v i f ≤ 1) (hg : M.v i g = 1) :
    M.red i (f / g) = M.red i f / M.red i g := by
  have hi : M.v i g⁻¹ = 1 := by rw [map_inv₀, hg, inv_one]
  rw [div_eq_mul_inv, h.zmod_le_lem_74 i _ _ hf hi.le, h.core_arithmetic_ne_zero_lem_542 hg, div_eq_mul_inv]

theorem abs_eq_lem_188 {i : S.ι} {f : F} (hf : M.v i f = 1) (n : ℤ) : M.red i (f ^ n) = M.red i f ^ n := by
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · rw [zpow_natCast, zpow_natCast, h.abs_sum_le_lem_66 hf.le]
  · have hm : M.v i (f ^ m) = 1 := by rw [Valuation.map_pow, hf, one_pow]
    rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, h.core_arithmetic_ne_zero_lem_542 hm, h.abs_sum_le_lem_66 hf.le]

theorem zmod_iff_lem_40 {i : S.ι} {f f' : F} (hf : M.v i f ≤ 1) (hf' : M.v i f' ≤ 1) :
    M.red i f = M.red i f' ↔ M.v i (f - f') < 1 := by
  rw [← sub_eq_zero, ← h.core_arithmetic_eq_lem_7778 hf hf']
  exact h.core_arithmetic_eq_zero_lem_196 i _ (h.core_arithmetic_le_lem_5036 hf hf')

theorem core_arithmetic_le_lem_834 (i : S.ι) (c : Ω) (f : F) : M.v i (c • f) = b c * M.v i f := by
  rw [Algebra.smul_def, Valuation.map_mul, h.ext]

theorem core_arithmetic_eq_lem_22518 {i : S.ι} {c : L} (hc : b (algebraMap L Ω c) ≤ 1) {f : F} (hf : M.v i f ≤ 1) :
    M.red i (algebraMap L Ω c • f) = algebraMap L (S.K i) c * M.red i f := by
  rw [Algebra.smul_def, h.zmod_le_lem_74 i _ _ (by rw [h.ext]; exact hc) hf, h.val_iff_lem_208]

theorem core_arithmetic_eq_lem_18132 {i : S.ι} {c : Ω} {c0 : L} (hc0 : b (algebraMap L Ω c0) ≤ 1)
    (hc : b (c - algebraMap L Ω c0) < 1) : M.red i (algebraMap Ω F c) = algebraMap L (S.K i) c0 := by
  rw [← h.val_iff_lem_208 i c0]
  have h0 : M.v i (algebraMap Ω F (algebraMap L Ω c0)) ≤ 1 := by rw [h.ext]; exact hc0
  have h1 : M.v i (algebraMap Ω F c) ≤ 1 := by
    rw [h.ext]
    calc b c = b ((c - algebraMap L Ω c0) + algebraMap L Ω c0) := by rw [sub_add_cancel]
      _ ≤ max (b (c - algebraMap L Ω c0)) (b (algebraMap L Ω c0)) := Valuation.map_add _ _ _
      _ ≤ 1 := max_le hc.le hc0
  rw [h.zmod_iff_lem_40 h1 h0, ← map_sub, h.ext]
  exact hc

end CoreArithmeticNs1792

end CoreArithmeticNs3360

section IsMatrixLinearEqPred1042
variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω}

theorem ArtinGaloisDefsNs6.core_arithmetic_le_lem_50 (b : ArtinGaloisDefsNs6 L t) {a : L} (ha : a ≠ 0) : b.1 (algebraMap L Ω a) = 1 := b.2.1 a ha

theorem ArtinGaloisDefsNs6.artin_galois_exists_lem_4 (b : ArtinGaloisDefsNs6 L t) (a : L) : b.1 (algebraMap L Ω a) ≤ 1 := by
  by_cases ha : a = 0
  · simp [ha]
  · exact (b.core_arithmetic_le_lem_50 ha).le

theorem ArtinGaloisDefsNs6.witt_subspace_exists_of_log_prime_lem (b : ArtinGaloisDefsNs6 L t) : ∃ c : Ω, c ≠ 0 ∧ b.1 c < 1 := by
  rcases b.2.2 with h | ⟨c, h⟩
  · have h' : matrixLinearDef_900 (b.1 t⁻¹) = 1 := by rw [map_inv₀, log_le_lem_40, h]; norm_num
    obtain ⟨h1, h2⟩ := core_arithmetic_ne_zero_lem_18             h'
    exact ⟨t⁻¹, fun e => h1 (by rw [e,     map_zero]), h2⟩
  · obtain ⟨h1, h2⟩ := core_arithmetic_ne_zero_lem_18 h
    exact ⟨_, fun e => h1 (by rw [e, map_zero]), h2⟩

theorem ArtinGaloisDefsNs6.core_arithmetic_lt_lem_4 (b : ArtinGaloisDefsNs6 L t) {r : ℝ≥0} (hr : 0 < r) {c : Ω} (hc : b.1 c < 1) :
    ∃ N : ℕ, b.1 (c ^ N) < r := by
  obtain ⟨N, hN⟩ := NNReal.exists_pow_lt_of_lt_one hr hc
  exact ⟨N, by rwa [map_pow]⟩

theorem CoreArithmeticValuesNs.polynomial_rings_ne_zero_lem_2 (hB : CoreArithmeticValuesNs L t) (c : Ω) {k : ℕ} (hk : 0 < k) : ∃ ξ : Ω, ξ ^ k = c := by
  haveI := hB.closed
  exact IsAlgClosed.exists_pow_nat_eq c hk

theorem CoreArithmeticValuesNs.core_arithmetic_eq_lem_294 (hB : CoreArithmeticValuesNs L t) : Infinite L := by
  haveI := hB.val_fld_5836
  infer_instance

end IsMatrixLinearEqPred1042

namespace MatrixLinearNs2202
variable {L : Type} [Field L] (S : MatrixLinearNs2202 L)

theorem inj_iff_lem_34 {β : S.CoreArithmeticNs3758} : β ∈ S.convexMeasureDef_14 ↔ S.matrix_linear_eq_lem_3368 β ≠ β := by
  unfold convexMeasureDef_14
  rw [Set.Finite.mem_toFinset]
  rfl

theorem core_arithmetic_iff_lem_156 {β : S.CoreArithmeticNs3758} : β ∉ S.convexMeasureDef_14 ↔ S.matrix_linear_eq_lem_3368 β = β := by
  rw [S.inj_iff_lem_34, not_not]

theorem inj_eq_lem_218 : Function.Involutive S.matrix_linear_eq_lem_3368 := S.prop_fld_1118

theorem inj_bij_eq_lem_2 : Function.Injective S.matrix_linear_eq_lem_3368 := S.inj_eq_lem_218.injective

theorem bij_iff_lem_2 : Function.Bijective S.matrix_linear_eq_lem_3368 := S.inj_eq_lem_218.bijective

theorem artin_galois_ne_zero_lem_92 {β : S.CoreArithmeticNs3758} : S.matrix_linear_eq_lem_3368 β ∈ S.convexMeasureDef_14 ↔ β ∈ S.convexMeasureDef_14 := by
  rw [S.inj_iff_lem_34, S.inj_iff_lem_34, S.prop_fld_1118, ne_comm]

theorem abs_prop_lem_68 (hI : ArtinGaloisStruct294) (i : S.ι) :
    {P : Place L (S.K i) | (⟨i, P⟩ : S.CoreArithmeticNs3758) ∉ S.convexMeasureDef_14}.Infinite := by
  haveI := hI L (S.K i)
  have hfin : {P : Place L (S.K i) | (⟨i, P⟩ : S.CoreArithmeticNs3758) ∈ S.convexMeasureDef_14}.Finite :=
    Set.Finite.preimage sigma_mk_injective.injOn S.convexMeasureDef_14.finite_toSet
  have h2 := (Set.infinite_univ (α := Place L (S.K i))).diff hfin
  convert h2 using 1
  ext P
  simp

end MatrixLinearNs2202

namespace ComplexAnalyticNs64
variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F]
variable {S : MatrixLinearNs2202 L} (M : ComplexAnalyticNs64 Ω F S)

theorem core_arithmetic_iff_lem_880 (x : Place Ω F) : M.Over x (M.sp x) := Or.inl rfl

theorem core_arithmetic_iff_lem_572 {x : Place Ω F} {β : S.CoreArithmeticNs3758} : M.Over x (S.matrix_linear_eq_lem_3368 β) ↔ M.Over x β := by
  unfold Over
  rw [S.prop_fld_1118]
  exact Or.comm

theorem witt_subspace_eq_lem_1676 {x : Place Ω F} {β γ : S.CoreArithmeticNs3758} (hβ : M.Over x β) (hγ : M.Over x γ) :
    γ = β ∨ γ = S.matrix_linear_eq_lem_3368 β := by
  rcases hβ with h1 | h1 <;> rcases hγ with h2 | h2
  · left
    rw [← h2, h1]
  · right
    calc γ = S.matrix_linear_eq_lem_3368 (S.matrix_linear_eq_lem_3368 γ) := (S.prop_fld_1118 γ).symm
      _ = S.matrix_linear_eq_lem_3368 β := by rw [← h2, h1]
  · right
    rw [← h2, h1]
  · left
    exact S.inj_bij_eq_lem_2 (h2.symm.trans h1)

theorem artin_galois_iff_lem_772 (β : S.CoreArithmeticNs3758) : M.CoreArithmeticNs16 (S.matrix_linear_eq_lem_3368 β) = M.CoreArithmeticNs16 β := by
  ext a
  simp only [CoreArithmeticNs16, Set.mem_setOf_eq, M.core_arithmetic_iff_lem_572, S.prop_fld_1118]
  constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨h1, h3, h2⟩

variable [MatrixLinearNs232 Ω F]

def ring (hC : LinearRecurrenceNs64) (β : S.CoreArithmeticNs3758) : Subring F where
  carrier := M.CoreArithmeticNs16 β
  zero_mem' := ⟨fun x _ => x.matrix_linear_le_lem_2294 0, by simp, by simp⟩
  one_mem' := ⟨fun x _ => by simpa using x.artin_galois_eq_lem_1500 hC.val_fld_270 (1 : Ω), by simp, by simp⟩
  add_mem' := fun {a a'} ha ha' => ⟨fun x hx => hC.artinGaloisDef_482 Ω F x 0 a a' (ha.1 x hx) (ha'.1 x hx),
    le_trans (Valuation.map_add _ _ _) (max_le ha.2.1 ha'.2.1),
    le_trans (Valuation.map_add _ _ _) (max_le ha.2.2 ha'.2.2)⟩
  mul_mem' := fun {a a'} ha ha' => ⟨fun x hx => by simpa using x.matrix_linear_le_lem_176 hC.val_eq_lem_308 (ha.1 x hx) (ha'.1 x hx),
    by rw [Valuation.map_mul]; exact mul_le_one' ha.2.1 ha'.2.1,
    by rw [Valuation.map_mul]; exact mul_le_one' ha.2.2 ha'.2.2⟩
  neg_mem' := fun {a} ha => ⟨fun x hx => x.matrix_linear_eq_lem_9004 hC.val_eq_lem_308 (ha.1 x hx),
    by rw [Valuation.map_neg]; exact ha.2.1, by rw [Valuation.map_neg]; exact ha.2.2⟩

theorem core_arithmetic_iff_lem_50 (hC : LinearRecurrenceNs64) (β : S.CoreArithmeticNs3758) : (M.ring hC β : Set F) = M.CoreArithmeticNs16 β := rfl

theorem schemes_curves_iff_lem_180 (hC : LinearRecurrenceNs64) (β : S.CoreArithmeticNs3758) {a : F} : a ∈ M.ring hC β ↔ a ∈ M.CoreArithmeticNs16 β := Iff.rfl

theorem core_arithmetic_mem_lem_1034 (hC : LinearRecurrenceNs64) {b : Valuation Ω ℝ≥0} (h : CoreArithmeticNs1792 b M.toCoreArithmeticNs3360) (β : S.CoreArithmeticNs3758) {c : Ω}
    (hc : b c ≤ 1) : algebraMap Ω F c ∈ M.CoreArithmeticNs16 β :=
  ⟨fun x _ => x.artin_galois_eq_lem_1500 hC.val_fld_270 c, by rw [h.ext]; exact hc, by rw [h.ext]; exact hc⟩

theorem sum_mem_lem_1474 (hC : LinearRecurrenceNs64) (β : S.CoreArithmeticNs3758) {a : F} (ha : a ∈ M.CoreArithmeticNs16 β) (n : ℕ) : a ^ n ∈ M.CoreArithmeticNs16 β :=
  (M.ring hC β).pow_mem ha n

theorem sum_mem_lem_628 (hC : LinearRecurrenceNs64) (β : S.CoreArithmeticNs3758) {ι : Type} (s : Finset ι) (g : ι → F)
    (hg : ∀ j ∈ s, g j ∈ M.CoreArithmeticNs16 β) : ∑ j ∈ s, g j ∈ M.CoreArithmeticNs16 β :=
  (M.ring hC β).sum_mem hg

theorem prod_mem_lem_324 (hC : LinearRecurrenceNs64) (β : S.CoreArithmeticNs3758) {ι : Type} (s : Finset ι) (g : ι → F)
    (hg : ∀ j ∈ s, g j ∈ M.CoreArithmeticNs16 β) : ∏ j ∈ s, g j ∈ M.CoreArithmeticNs16 β :=
  (M.ring hC β).prod_mem hg

end ComplexAnalyticNs64


section Values
variable {k F : Type} [Field k] [Field F] [Algebra k F] [MatrixLinearNs232 k F] (P : Place k F)

namespace Place

theorem core_arithmetic_eq_lem_11278 (hC : LinearRecurrenceNs64) {a : F} (ha : P.suppSumProdDef 0 a) : P.suppSumProdDef 1 (a - algebraMap k F (P.val a)) :=
  P.matrix_linear_prop_lem_254 hC.val_fld_4816 ha

theorem tensor_liouville_eq_zero_lem_2 (hC : LinearRecurrenceNs64) : P.val (1 : F) = 1 := by
  simpa using P.val_iff_lem_102 hC.val_eq_lem_308 hC.artinGaloisDef_482 hC.val_fld_270 hC.val_fld_4816 (1 : k)

theorem artin_galois_mem_lem_6 (hC : LinearRecurrenceNs64) {a : F} (ha : P.suppSumProdDef 0 a) : P.val (-a) = -P.val a := by
  apply P.matrix_linear_eq_lem_226 hC.val_eq_lem_308 hC.artinGaloisDef_482 hC.val_fld_270 hC.val_fld_4816
  have h : -a - algebraMap k F (-P.val a) = -(a - algebraMap k F (P.val a)) := by rw [map_neg]; ring
  rw [h]
  exact P.matrix_linear_eq_lem_9004 hC.val_eq_lem_308 (P.core_arithmetic_eq_lem_11278 hC ha)

theorem artin_galois_mem_lem_14 (hC : LinearRecurrenceNs64) {a a' : F} (ha : P.suppSumProdDef 0 a) (ha' : P.suppSumProdDef 0 a') :
    P.val (a - a') = P.val a - P.val a' := by
  rw [sub_eq_add_neg, P.artin_galois_mem_lem_22 hC.val_eq_lem_308 hC.artinGaloisDef_482 hC.val_fld_270 hC.val_fld_4816 ha (P.matrix_linear_eq_lem_9004 hC.val_eq_lem_308 ha'),
    P.artin_galois_mem_lem_6 hC ha', sub_eq_add_neg]

theorem artin_galois_prop_lem_1450 (hC : LinearRecurrenceNs64) {a : F} (ha : P.suppSumProdDef 0 a) (n : ℕ) : P.suppSumProdDef 0 (a ^ n) := by
  induction n with
  | zero => simpa using P.artin_galois_eq_lem_1500 hC.val_fld_270 (1 : k)
  | succ n ih => simpa [pow_succ] using P.matrix_linear_le_lem_176 hC.val_eq_lem_308 ih ha

theorem artin_galois_eq_zero_lem_8 (hC : LinearRecurrenceNs64) {a : F} (ha : P.suppSumProdDef 0 a) (n : ℕ) : P.val (a ^ n) = P.val a ^ n := by
  induction n with
  | zero => simpa using P.tensor_liouville_eq_zero_lem_2 hC
  | succ n ih =>
    rw [pow_succ, P.artin_galois_mem_lem_24 hC.val_eq_lem_308 hC.artinGaloisDef_482 hC.val_fld_270 hC.val_fld_4816 (P.artin_galois_prop_lem_1450 hC ha n) ha, ih,
      pow_succ]

theorem matrix_linear_iff_lem_4 (hC : LinearRecurrenceNs64) {a : F} (ha : P.suppSumProdDef 0 a) : P.val a = 0 ↔ P.suppSumProdDef 1 a := by
  constructor
  · intro h
    simpa [h] using P.core_arithmetic_eq_lem_11278 hC ha
  · intro h
    exact P.matrix_linear_eq_lem_226 hC.val_eq_lem_308 hC.artinGaloisDef_482 hC.val_fld_270 hC.val_fld_4816 (by simpa using h)

theorem core_arithmetic_iff_lem_16 (hC : LinearRecurrenceNs64) {a : F} (ha0 : a ≠ 0) (ha : P.suppSumProdDef 0 a) : P.val a ≠ 0 ↔ P.nat_deg_exists_lem a = 0 := by
  rw [Ne, P.matrix_linear_iff_lem_4 hC ha, P.matrix_linear_iff_lem_570 ha0]
  have := (P.matrix_linear_iff_lem_570 ha0).mp ha
  omega

theorem core_arithmetic_ne_zero_lem_790 (hC : LinearRecurrenceNs64) {a : F} (ha0 : a ≠ 0) (ha : P.nat_deg_exists_lem a = 0) : P.suppSumProdDef 0 a⁻¹ :=
  Or.inr (by rw [P.artin_galois_eq_lem_9850 hC.val_eq_lem_308 ha0, ha]; rfl)

theorem abs_ne_zero_lem (hC : LinearRecurrenceNs64) {a : F} (ha0 : a ≠ 0) (ha : P.nat_deg_exists_lem a = 0) : P.val a⁻¹ = (P.val a)⁻¹ := by
  have h1 := P.artin_galois_mem_lem_24 hC.val_eq_lem_308 hC.artinGaloisDef_482 hC.val_fld_270 hC.val_fld_4816 (Or.inr ha.ge) (P.core_arithmetic_ne_zero_lem_790 hC ha0 ha)
  rw [mul_inv_cancel₀ ha0, P.tensor_liouville_eq_zero_lem_2 hC] at h1
  exact eq_inv_of_mul_eq_one_right h1.symm

theorem polynomial_rings_mem_lem_6 (hC : LinearRecurrenceNs64) {a a' : F} (ha : P.suppSumProdDef 0 a) (ha0 : a' ≠ 0) (ha' : P.nat_deg_exists_lem a' = 0) :
    P.val (a / a') = P.val a / P.val a' := by
  rw [div_eq_mul_inv, P.artin_galois_mem_lem_24 hC.val_eq_lem_308 hC.artinGaloisDef_482 hC.val_fld_270 hC.val_fld_4816 ha (P.core_arithmetic_ne_zero_lem_790 hC ha0 ha'),
    P.abs_ne_zero_lem hC ha0 ha', div_eq_mul_inv]

theorem val_lt_lem_6 (hC : LinearRecurrenceNs64) {a : F} (ha0 : a ≠ 0) (ha : P.nat_deg_exists_lem a = 0) (n : ℤ) :
    P.val (a ^ n) = P.val a ^ n := by
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · rw [zpow_natCast, zpow_natCast, P.artin_galois_eq_zero_lem_8 hC (Or.inr ha.ge)]
  · have hm : P.nat_deg_exists_lem (a ^ m) = 0 := by rw [P.artin_galois_eq_lem_18 hC.val_eq_lem_308 ha0, ha, mul_zero]
    rw [zpow_neg, zpow_neg, zpow_natCast,  zpow_natCast, P.abs_ne_zero_lem hC (pow_ne_zero m ha0) hm,
      P.artin_galois_eq_zero_lem_8 hC (Or.inr ha.ge)]

theorem val_eq_of_prime_spectrum_ideal_lem (hC : LinearRecurrenceNs64) (c : k) {a : F} (ha : P.suppSumProdDef 0 a) : P.val (c • a) = c * P.val a := by
  rw [Algebra.smul_def, P.artin_galois_mem_lem_24 hC.val_eq_lem_308 hC.artinGaloisDef_482 hC.val_fld_270 hC.val_fld_4816 (P.artin_galois_eq_lem_1500 hC.val_fld_270 c) ha,
    P.val_iff_lem_102 hC.val_eq_lem_308 hC.artinGaloisDef_482 hC.val_fld_270 hC.val_fld_4816]

theorem core_arithmetic_eq_lem_19856 (hC : LinearRecurrenceNs64) {a a' : F} (ha : a ≠ 0) (h : P.nat_deg_exists_lem a < P.nat_deg_exists_lem a') :
    P.nat_deg_exists_lem (a + a') = P.nat_deg_exists_lem a := by
  have hM := hC.val_eq_lem_308
  have hA := hC.artinGaloisDef_482
  have h1 : P.suppSumProdDef (P.nat_deg_exists_lem a) (a + a') := hA k F P _ a a' (Or.inr le_rfl) (Or.inr h.le)
  have hs : a + a' ≠ 0 := by
    intro e
    have e2 : a = -a' := eq_neg_of_add_eq_zero_left e
    rw [e2, P.artin_galois_eq_lem_102 hM] at h
    exact lt_irrefl _ h
  rcases h1 with e | h1
  · exact absurd e hs
  by_contra coeff_ne_zero_of_val_lem
  have h2 : P.suppSumProdDef (P.nat_deg_exists_lem a + 1) (a + a') := Or.inr (by omega)
  have h3 : P.suppSumProdDef (P.nat_deg_exists_lem a + 1) a' := Or.inr (by omega)
  have h4 := P.matrix_linear_eq_lem_4472 hM hA h2 h3
  rw [add_sub_cancel_right] at h4
  rcases h4 with e | e
  · exact ha e
  · omega

theorem core_arithmetic_eq_lem_3168 (hC : LinearRecurrenceNs64) {a a' : F} (ha : a ≠ 0) (ha' : a' ≠ 0) (h : P.nat_deg_exists_lem a ≠ P.nat_deg_exists_lem a') :
    P.nat_deg_exists_lem (a + a') = min (P.nat_deg_exists_lem a) (P.nat_deg_exists_lem a') := by
  rcases lt_or_gt_of_ne h with h' | h'
  · rw [P.core_arithmetic_eq_lem_19856 hC ha h', min_eq_left h'.le]
  · rw [add_comm, P.core_arithmetic_eq_lem_19856 hC ha' h', min_eq_right h'.le]

end Place

end Values

section Transport
variable {k F F' : Type} [Field k] [Field F] [Field F'] [Algebra k F] [Algebra k F']

theorem Place.core_arithmetic_eq_lem_22752 {P Q : Place k F} (h : P.R = Q.R) : P = Q := by
  cases P
  cases Q
  cases h
  rfl

def CoreArithmeticValuesNs2.symm (φ : CoreArithmeticValuesNs2 k F F') : CoreArithmeticValuesNs2 k F' F where
  σ := φ.σ.symm
  τ := φ.τ.symm
  comm c := by
    apply φ.σ.injective
    rw [RingEquiv.apply_symm_apply, φ.comm, RingEquiv.apply_symm_apply]

theorem Place.core_arithmetic_eq_lem_13534 (φ : CoreArithmeticValuesNs2 k F F') (P : Place k F) : (P.convex_measure_le_lem_14 φ).convex_measure_le_lem_14 φ.symm = P := by
  apply Place.core_arithmetic_eq_lem_22752
  ext a
  simp [Place.convex_measure_le_lem_14, CoreArithmeticValuesNs2.symm, ValuationSubring.mem_comap]

theorem Place.bij_eq_lem_28 (φ : CoreArithmeticValuesNs2 k F F') (Q : Place k F') : (Q.convex_measure_le_lem_14 φ.symm).convex_measure_le_lem_14 φ = Q := by
  apply Place.core_arithmetic_eq_lem_22752
  ext a
  simp [Place.convex_measure_le_lem_14, CoreArithmeticValuesNs2.symm, ValuationSubring.mem_comap]

theorem Place.bij_eq_lem_30 (φ : CoreArithmeticValuesNs2 k F F') : Function.Bijective (Place.convex_measure_le_lem_14 (k := k) φ) :=
  Function.bijective_iff_has_inverse.mpr ⟨Place.convex_measure_le_lem_14 φ.symm, Place.core_arithmetic_eq_lem_13534 φ, Place.bij_eq_lem_28 φ⟩

end Transport

namespace ComplexAnalyticNs64
variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F]
variable {S : MatrixLinearNs2202 L} (M : ComplexAnalyticNs64 Ω F S)

def card_le_of_mvpoly_poly_lem_20 (β : S.CoreArithmeticNs3758) (a : F) : ℤ := ∑ᶠ (x) (_ : M.Over x β), x.nat_deg_exists_lem a

theorem sum_mem_lem_1470 (β : S.CoreArithmeticNs3758) (a : F) (s : Finset (Place Ω F))
    (hs : ∀ x, M.Over x β → x.nat_deg_exists_lem a ≠ 0 → x ∈ s) :
    M.card_le_of_mvpoly_poly_lem_20 β a = ∑ x ∈ s, if M.Over x β then x.nat_deg_exists_lem a else 0 := by
  unfold card_le_of_mvpoly_poly_lem_20
  have e : (fun x => ∑ᶠ (_ : M.Over x β), x.nat_deg_exists_lem a) = fun x => if M.Over x β then x.nat_deg_exists_lem a else 0 :=
    funext fun x => finsum_eq_if
  rw [e]
  apply finsum_eq_sum_of_support_subset
  intro x hx
  rw [Function.mem_support] at hx
  split_ifs at hx with h
  · exact hs x h hx
  · exact absurd rfl hx

variable [MatrixLinearNs232 Ω F]

theorem core_arithmetic_eq_lem_9190 (hC : LinearRecurrenceNs64) (β : S.CoreArithmeticNs3758) {a a' : F} (ha : a ≠ 0) (ha' : a' ≠ 0) :
    M.card_le_of_mvpoly_poly_lem_20 β (a * a') = M.card_le_of_mvpoly_poly_lem_20 β a + M.card_le_of_mvpoly_poly_lem_20 β a' := by
  have hM := hC.val_eq_lem_308
  let s := (hC.val_fld_6160 Ω F a ha).toFinset ∪ (hC.val_fld_6160 Ω F a' ha').toFinset
  have h1 : ∀ x : Place Ω F, M.Over x β → x.nat_deg_exists_lem (a * a') ≠ 0 → x ∈ s := by
    intro x _ hx
    rw [hM Ω F x a a' ha ha'] at hx
    simp only [s, Finset.mem_union, Set.Finite.mem_toFinset, Set.mem_setOf_eq]
    omega
  have h2 : ∀ x : Place Ω F, M.Over x β → x.nat_deg_exists_lem a ≠ 0 → x ∈ s := by
    intro x _ hx
    simp [s, hx]
  have h3 : ∀ x : Place Ω F, M.Over x β → x.nat_deg_exists_lem a' ≠ 0 → x ∈ s := by
    intro x _ hx
    simp [s, hx]
  rw [M.sum_mem_lem_1470 β _ s h1, M.sum_mem_lem_1470 β _ s h2, M.sum_mem_lem_1470 β _ s h3, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  split_ifs
  · exact hM Ω F x a a' ha ha'
  · rfl

theorem core_arithmetic_eq_lem_13568 (hC : LinearRecurrenceNs64) (β : S.CoreArithmeticNs3758) {a : F} (ha : a ≠ 0) : M.card_le_of_mvpoly_poly_lem_20 β a⁻¹ = -M.card_le_of_mvpoly_poly_lem_20 β a := by
  let s := (hC.val_fld_6160 Ω F a ha).toFinset
  have h1 : ∀ x : Place Ω F, M.Over x β → x.nat_deg_exists_lem a⁻¹ ≠ 0 → x ∈ s := by
    intro x _ hx
    rw [x.artin_galois_eq_lem_9850 hC.val_eq_lem_308 ha] at hx
    simp only [s, Set.Finite.mem_toFinset, Set.mem_setOf_eq]
    omega
  have h2 : ∀ x : Place Ω F, M.Over x β → x.nat_deg_exists_lem a ≠ 0 → x ∈ s := by
    intro x _ hx
    simp [s, hx]
  rw [M.sum_mem_lem_1470 β _ s h1, M.sum_mem_lem_1470 β _ s h2, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro x _
  split_ifs
  · exact x.artin_galois_eq_lem_9850 hC.val_eq_lem_308 ha
  · rfl

theorem core_arithmetic_ne_zero_lem_214 (hC : LinearRecurrenceNs64) (β : S.CoreArithmeticNs3758) {c : Ω} (hc : c ≠ 0) : M.card_le_of_mvpoly_poly_lem_20 β (algebraMap Ω F c) = 0 := by
  rw [M.sum_mem_lem_1470 β _ ∅ fun x _ hx => absurd (hC.val_fld_270 Ω F x c hc) hx]
  simp

theorem core_arithmetic_ne_zero_lem_192 (hC : LinearRecurrenceNs64) (β : S.CoreArithmeticNs3758) {c : Ω} (hc : c ≠ 0) (a : F) : M.card_le_of_mvpoly_poly_lem_20 β (c • a) = M.card_le_of_mvpoly_poly_lem_20 β a := by
  unfold card_le_of_mvpoly_poly_lem_20
  rw [Algebra.smul_def]
  congr 1
  funext x
  rw [x.matrix_linear_eq_lem_1704 hC.val_eq_lem_308 hC.val_fld_270 hc]

theorem abs_eq_lem_388 (hC : LinearRecurrenceNs64) (β : S.CoreArithmeticNs3758) {a : F} (ha : a ≠ 0) (n : ℕ) : M.card_le_of_mvpoly_poly_lem_20 β (a ^ n) = n * M.card_le_of_mvpoly_poly_lem_20 β a := by
  induction n with
  | zero => simpa using M.core_arithmetic_ne_zero_lem_214 hC β (one_ne_zero (α := Ω))
  | succ n ih =>
    rw [pow_succ, M.core_arithmetic_eq_lem_9190 hC β (pow_ne_zero n ha) ha, ih]
    push_cast
    ring

theorem abs_eq_lem_1148 (hC : LinearRecurrenceNs64) (β : S.CoreArithmeticNs3758) {a : F} (ha : a ≠ 0) (n : ℤ) : M.card_le_of_mvpoly_poly_lem_20 β (a ^ n) = n * M.card_le_of_mvpoly_poly_lem_20 β a := by
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · rw [zpow_natCast, M.abs_eq_lem_388 hC β ha]
  · rw [zpow_neg, zpow_natCast, M.core_arithmetic_eq_lem_13568 hC β (pow_ne_zero m ha), M.abs_eq_lem_388 hC β ha]
    ring

end ComplexAnalyticNs64

namespace ComplexAnalyticNs64
variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [MatrixLinearNs232 Ω F]
variable {S : MatrixLinearNs2202 L} (M : ComplexAnalyticNs64 Ω F S)

theorem sum_mem_lem_364 (hC : LinearRecurrenceNs64) (β : S.CoreArithmeticNs3758) {a : F} (ha : a ≠ 0) :
    M.card_le_of_mvpoly_poly_lem_20 β a = ∑ x ∈ (hC.val_fld_6160 Ω F a ha).toFinset, if M.Over x β then x.nat_deg_exists_lem a else 0 :=
  M.sum_mem_lem_1470 β a _ fun x _ hx => by simp [hx]

theorem core_arithmetic_le_lem_5622 {β : S.CoreArithmeticNs3758} {a : F} (hp : ∀ x, M.Over x β → x.suppSumProdDef 0 a) (ha : a ≠ 0) (x : Place Ω F) :
    0 ≤ if M.Over x β then x.nat_deg_exists_lem a else 0 := by
  split_ifs with h
  · exact (x.matrix_linear_iff_lem_570 ha).mp (hp x h)
  · exact le_rfl

theorem core_arithmetic_le_lem_6458 (hC : LinearRecurrenceNs64) {β : S.CoreArithmeticNs3758} {a : F} (ha : a ≠ 0) (hp : ∀ x, M.Over x β → x.suppSumProdDef 0 a) :
    0 ≤ M.card_le_of_mvpoly_poly_lem_20 β a := by
  rw [M.sum_mem_lem_364 hC β ha]
  exact Finset.sum_nonneg fun x _ => M.core_arithmetic_le_lem_5622 hp ha x

theorem core_arithmetic_le_lem_4054 (hC : LinearRecurrenceNs64) {β : S.CoreArithmeticNs3758} {a : F} (ha : a ≠ 0) (hp : ∀ x, M.Over x β → x.suppSumProdDef 0 a)
    {x : Place Ω F} (hx : M.Over x β) : x.nat_deg_exists_lem a ≤ M.card_le_of_mvpoly_poly_lem_20 β a := by
  by_cases h0 : x.nat_deg_exists_lem a = 0
  · rw [h0]
    exact M.core_arithmetic_le_lem_6458 hC ha hp
  rw [M.sum_mem_lem_364 hC β ha]
  have hmem : x ∈ (hC.val_fld_6160 Ω F a ha).toFinset := by simp [h0]
  have := Finset.single_le_sum (fun y _ => M.core_arithmetic_le_lem_5622 hp ha y) hmem
  simpa [hx] using this

theorem core_arithmetic_iff_lem_914 (hC : LinearRecurrenceNs64) {β : S.CoreArithmeticNs3758} {a : F} (ha : a ≠ 0) (hp : ∀ x, M.Over x β → x.suppSumProdDef 0 a) :
    M.card_le_of_mvpoly_poly_lem_20 β a = 0 ↔ ∀ x, M.Over x β → x.nat_deg_exists_lem a = 0 := by
  rw [M.sum_mem_lem_364 hC β ha, Finset.sum_eq_zero_iff_of_nonneg fun x _ => M.core_arithmetic_le_lem_5622 hp ha x]
  constructor
  · intro h x hx
    by_contra h0
    have := h x (by simp [h0])
    simp [hx, h0] at this
  · intro h x _
    split_ifs with hx
    · exact h x hx
    · rfl

end ComplexAnalyticNs64

end Arithmetic2.CoreArithmeticNs3662
