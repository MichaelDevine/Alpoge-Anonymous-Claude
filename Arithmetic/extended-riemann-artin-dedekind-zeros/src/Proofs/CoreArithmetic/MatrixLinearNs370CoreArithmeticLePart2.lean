module
public import Proofs.ConvexMeasure.MatrixLinearNs370CalculusSubmoduleAbsExistsPart2

@[expose] public section

open scoped BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370
open CoreArithmeticNs170
variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K}

theorem core_arithmetic_le_lem_5346 (c : K) (f : M.toCoreArithmeticNs170.matrixLinearDef_1282) : IsSubmoduleAbsExistsPred2 (c • f) ≤ IsSubmoduleAbsExistsPred2 f := CoreArithmeticNs170.Sub.core_arithmetic_le_lem_1816 c f ⊤
theorem core_arithmetic_eq_lem_24874 : IsSubmoduleAbsExistsPred2 (0 : M.toCoreArithmeticNs170.matrixLinearDef_1282) = ⊥ := convex_measure_iff_lem_114.2 rfl

namespace Stab
variable {S : M.Sub Unit}

theorem top (f : M.toCoreArithmeticNs170.matrixLinearDef_1282) : Stab f ⊤ := le_top
theorem IsWittSubspaceLePred2 (f : M.toCoreArithmeticNs170.matrixLinearDef_1282) : Stab f ⊥ := (CoreArithmeticNs170.Sub.core_arithmetic_le_lem_1906 f).le

theorem core_arithmetic_eq_lem_284 {u : M.toCoreArithmeticNs170.matrixLinearDef_1282ˣ} (h : Stab u.1 S) : S.matrixLinearDef_58 u.1 = S :=
  ConvexMeasureNs826.core_arithmetic_le_lem_3452 h (convex_measure_prop_lem_414 u S).ge

theorem core_arithmetic_eq_lem_90 {u : M.toCoreArithmeticNs170.matrixLinearDef_1282ˣ} (h : Stab u.1 S) : Stab (u⁻¹).1 S :=
  ((congrArg (fun T => T.matrixLinearDef_58 (u⁻¹).1) (core_arithmetic_eq_lem_284 h)).symm.trans (CoreArithmeticNs170.Sub.core_arithmetic_eq_lem_13470 u S)).le
end Stab

def coreArithmeticDef_2520 (S : M.Sub Unit) : Subalgebra K M.toCoreArithmeticNs170.matrixLinearDef_1282 where
  carrier := {f | Stab f S}
  mul_mem' := Stab.mul
  add_mem' := Stab.add
  algebraMap_mem' c := by
    rw [Algebra.algebraMap_eq_smul_one]
    exact (Stab.mvpoly_poly_eq_lem S).smul c

namespace CoreArithmeticNs506
variable (G : CoreArithmeticNs506 M) {f g : M.toCoreArithmeticNs170.matrixLinearDef_1282}

theorem core_arithmetic_eq_lem_23022 (h : ∀ a b, G.π a * f * G.π b = G.π a * g * G.π b) : f = g :=
  G.sum_mem_lem_186 fun a => G.convex_measure_eq_lem_644 fun b => h a b

theorem core_arithmetic_eq_lem_5022 (φ : ℤ → K) (f : M.toCoreArithmeticNs170.matrixLinearDef_1282) (a b : ℤ) :
    G.π a * (G.polynomial_rings_eq_lem_74 φ * f) * G.π b = φ a • (G.π a * f * G.π b) := by
  rw [← mul_assoc, G.convex_measure_eq_lem_3544, smul_mul_assoc, smul_mul_assoc]

theorem core_arithmetic_eq_lem_1456 (φ : ℤ → K) (f : M.toCoreArithmeticNs170.matrixLinearDef_1282) (a b : ℤ) :
    G.π a * (f * G.polynomial_rings_eq_lem_74 φ) * G.π b = φ b • (G.π a * f * G.π b) := by
  rw [← mul_assoc, mul_assoc _ (G.polynomial_rings_eq_lem_74 φ), G.convex_measure_eq_lem_7614, mul_smul_comm]

theorem supp_sum_mem_lem_2 (s : Finset ℤ) (h : ∀ m ∉ s, f * G.π m = 0 ∨ G.π m * g = 0) :
    f * g = ∑ m ∈ s, f * G.π m * g := by
  have zero : ∀ m ∉ s, f * G.π m * g = 0 := fun m hm =>
    (h m hm).elim (fun h => by rw [h, zero_mul]) fun h => by rw [mul_assoc, h, mul_zero]
  rw [← sub_eq_zero]
  refine convex_measure_eq_zero_of_tendsto_lem_4 G.tendsto_sum_mem_lem_16 ((Filter.eventually_ge_atTop s).mono fun t ht => ?_)
  have : f * g - ∑ m ∈ s, f * G.π m * g = f * (1 - ∑ i ∈ t, G.π i) * g := by
    rw [Finset.sum_subset ht fun m _ hm => zero m hm, mul_sub, sub_mul, mul_one, Finset.mul_sum, Finset.sum_mul]
  exact this ▸ (ConvexMeasureNs826.convex_measure_eq_zero_lem_730 _ _).1.trans (ConvexMeasureNs826.convex_measure_eq_zero_lem_730 _ _).2

theorem core_arithmetic_eq_of_inj_lem_14 {σ : ℤ → ℤ} (h : ∀ a b, a ≠ σ b → G.π a * f * G.π b = 0) (hσ : Function.Injective σ)
    (b : ℤ) : f * G.π b = G.π (σ b) * f := G.sum_mem_lem_186 fun a => by
  rw [← mul_assoc, ← mul_assoc, G.sum_mem_lem_870]
  split_ifs with ha
  · subst ha
    refine G.convex_measure_eq_lem_644 fun c => ?_
    by_cases hc : c = b
    · rw [hc, mul_assoc _ (G.π b), G.idem]
    · rw [mul_assoc _ (G.π b), G.matrix_linear_eq_zero_lem_1342 b c (Ne.symm hc), mul_zero, h (σ b) c fun e => hc (hσ e).symm]
  · rw [zero_mul]
    exact h a b ha

def abelianHeightsDef_4 (s : Set ℤ) : M.Sub Unit := ⨆ l ∈ s, IsSubmoduleAbsExistsPred2 (G.π l)
theorem core_arithmetic_eq_lem_7352 (i : ℤ) : G.suppSumProdDef i = G.abelianHeightsDef_4 (Set.Ici i) := rfl
theorem core_arithmetic_mem_lem_176 (i : ℤ) : G.core_arithmetic_le_lem_36 i = G.abelianHeightsDef_4 (Set.Iio i) := rfl
theorem core_arithmetic_le_lem_1948 (f : M.toCoreArithmeticNs170.matrixLinearDef_1282) (s : Set ℤ) : (G.abelianHeightsDef_4 s).matrixLinearDef_58 f = ⨆ l ∈ s, IsSubmoduleAbsExistsPred2 (f * G.π l) := by
  rw [abelianHeightsDef_4, ← G.convex_measure_ne_zero_lem_214, G.convex_measure_lt_lem_222]

theorem core_arithmetic_le_lem_3818 {s : Set ℤ} {l : ℤ} (h : l ∈ s) : IsSubmoduleAbsExistsPred2 (G.π l) ≤ G.abelianHeightsDef_4 s := le_iSup₂_of_le l h le_rfl
theorem core_arithmetic_iff_lem_930 {s : Set ℤ} : IsSubmoduleAbsExistsPred2 f ≤ G.abelianHeightsDef_4 s ↔ ∀ a ∉ s, G.π a * f = 0 := by
  refine ⟨fun h a ha => ?_, fun h => ?_⟩
  · rw [← convex_measure_iff_lem_114, convex_measure_le_lem_2714, ← le_bot_iff]
    refine (CoreArithmeticNs170.Sub.core_arithmetic_le_lem_2282 _ h).trans ?_
    rw [G.core_arithmetic_le_lem_1948]
    exact iSup₂_le fun l hl => le_of_eq (by rw [G.matrix_linear_eq_zero_lem_1342 a l (ne_of_mem_of_not_mem hl ha).symm, core_arithmetic_eq_lem_24874])
  · rw [abelianHeightsDef_4, ← G.convex_measure_ne_zero_lem_214, convex_measure_iff_lem_86 (G.convex_measure_eq_lem_302 s)]
    refine G.sum_mem_lem_186 fun a => ?_
    rw [← mul_assoc, card_abs_prod_le_lem, convex_measure_eq_lem_3544]
    by_cases ha : a ∈ s
    · rw [Set.indicator_of_mem ha, Pi.one_apply, one_smul]
    · rw [Set.indicator_of_notMem ha, zero_smul, zero_mul, h a ha]

theorem core_arithmetic_iff_lem_492 {s t : Set ℤ} :
    (G.abelianHeightsDef_4 s).matrixLinearDef_58 f ≤ G.abelianHeightsDef_4 t ↔ ∀ a ∉ t, ∀ b ∈ s, G.π a * f * G.π b = 0 := by
  rw [G.core_arithmetic_le_lem_1948, iSup₂_le_iff]
  simp only [G.core_arithmetic_iff_lem_930, ← mul_assoc]
  exact ⟨fun h a ha b hb => h b hb a ha, fun h b hb a ha => h a ha b hb⟩

theorem core_arithmetic_iff_lem_752 {i j : ℤ} :
    (G.suppSumProdDef i).matrixLinearDef_58 f ≤ G.suppSumProdDef j ↔ ∀ a < j, ∀ b ≥ i, G.π a * f * G.π b = 0 := by
  rw [G.core_arithmetic_eq_lem_7352 i, G.core_arithmetic_eq_lem_7352 j, core_arithmetic_iff_lem_492]
  simp only [Set.mem_Ici, not_le, ge_iff_le]

theorem core_arithmetic_iff_lem_108 {i j : ℤ} :
    (G.core_arithmetic_le_lem_36 i).matrixLinearDef_58 f ≤ G.core_arithmetic_le_lem_36 j ↔ ∀ a ≥ j, ∀ b < i, G.π a * f * G.π b = 0 := by
  rw [G.core_arithmetic_mem_lem_176 i, G.core_arithmetic_mem_lem_176 j, core_arithmetic_iff_lem_492]
  simp only [Set.mem_Iio, not_lt, ge_iff_le]

theorem core_arithmetic_eq_lem_21102 (φ : ℤ → K) (s : Set ℤ) : Stab (G.polynomial_rings_eq_lem_74 φ) (G.abelianHeightsDef_4 s) := by
  refine G.convex_measure_iff_lem_206 (fun i => ?_) φ
  rw [Stab, G.core_arithmetic_le_lem_1948]
  refine iSup₂_le fun l hl => ?_
  rw [G.sum_mem_lem_870]
  split_ifs with h
  · exact G.core_arithmetic_le_lem_3818 (by rwa [h])
  · rw [core_arithmetic_eq_lem_24874]
    exact bot_le

def CoreArithmeticNs466 (g : M.toCoreArithmeticNs170.matrixLinearDef_1282) : Prop := ∀ a b, a ≤ b → G.π a * g * G.π b = G.π a * G.π b

variable {G}

theorem core_arithmetic_iff_lem_414 : G.CoreArithmeticNs466 g ↔ ∀ i, (G.suppSumProdDef i).matrixLinearDef_58 (g - 1) ≤ G.suppSumProdDef (i + 1) := by
  simp only [CoreArithmeticNs466, core_arithmetic_iff_lem_752, mul_sub, sub_mul, mul_one, sub_eq_zero]
  exact ⟨fun h i a ha b hb => h a b (by omega), fun h a b hab => h b a (by omega) b le_rfl⟩

theorem CoreArithmeticNs466.artin_galois_exists_of_submodule_lem (h : G.CoreArithmeticNs466 g) (i : ℤ) : Stab g (G.suppSumProdDef i) :=
  G.core_arithmetic_iff_lem_752.2 fun a ha b hb => by rw [h a b (by omega), G.matrix_linear_eq_zero_lem_1342 a b (by omega)]

theorem CoreArithmeticNs466.mul (hf : G.CoreArithmeticNs466 f) (hg : G.CoreArithmeticNs466 g) : G.CoreArithmeticNs466 (f * g) := by
  intro a b hab
  have key : G.π a * (f * g) * G.π b = ∑ m ∈ Finset.Icc b a, G.π a * f * G.π m * (g * G.π b) := by
    rw [← mul_assoc, mul_assoc _ g]
    refine G.supp_sum_mem_lem_2 _ fun m hm => ?_
    simp only [Finset.mem_Icc, not_and_or, not_le] at hm
    rcases hm with hm | hm
    · exact .inr (by rw [← mul_assoc, hg m b (by omega), G.matrix_linear_eq_zero_lem_1342 m b (by omega)])
    · exact .inl (by rw [hf a m (by omega), G.matrix_linear_eq_zero_lem_1342 a m (by omega)])
  rw [key]
  rcases hab.lt_or_eq with hab | rfl
  · rw [Finset.Icc_eq_empty_of_lt hab, Finset.sum_empty, G.matrix_linear_eq_zero_lem_1342 a b hab.ne]
  · rw [Finset.Icc_self, Finset.sum_singleton, hf a a le_rfl, G.idem, ← mul_assoc, hg a a le_rfl, G.idem]

theorem CoreArithmeticNs466.schemes_curves_eq_of_matrix_lem (h : G.CoreArithmeticNs466 g) (h' : ∀ i, Stab g (G.core_arithmetic_le_lem_36 i)) : g = 1 := G.core_arithmetic_eq_lem_23022 fun a b => by
  rw [mul_one]
  rcases le_or_gt a b with hab | hab
  · exact h a b hab
  · rw [G.core_arithmetic_iff_lem_108.1 (h' a) a le_rfl b hab, G.matrix_linear_eq_zero_lem_1342 a b hab.ne']
end CoreArithmeticNs506
end PlacedTensorLiouville.MatrixLinearNs370
