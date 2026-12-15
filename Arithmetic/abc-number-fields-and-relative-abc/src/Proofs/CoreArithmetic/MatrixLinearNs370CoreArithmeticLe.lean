module

public import Proofs.ConvexMeasure.MatrixLinearNs370CalculusSubmoduleAbsExists

@[expose] public section

open scoped BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370
open CoreArithmeticNs170
variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K}

theorem core_arithmetic_le_lem_5346 (c : K) (f : M.toCoreArithmeticNs170.matrixLinearDef_1282) : IsSubmoduleAbsExistsPred2 (c • f) ≤ IsSubmoduleAbsExistsPred2 f := Sub.core_arithmetic_le_lem_1816 c f ⊤

theorem core_arithmetic_eq_lem_24874 : IsSubmoduleAbsExistsPred2 (0 : M.toCoreArithmeticNs170.matrixLinearDef_1282) = ⊥ := Sub.matrix_linear_le_lem_1668 ⊤

namespace Stab
variable {S : M.Sub Unit}

theorem top (f : M.toCoreArithmeticNs170.matrixLinearDef_1282) : Stab f ⊤ := le_top

theorem IsWittSubspaceLePred2 (f : M.toCoreArithmeticNs170.matrixLinearDef_1282) : Stab f ⊥ := (Sub.core_arithmetic_le_lem_1906 f).le

theorem core_arithmetic_eq_lem_284 {u : M.toCoreArithmeticNs170.matrixLinearDef_1282ˣ} (h : Stab u.1 S) : S.matrixLinearDef_58 u.1 = S :=
  ConvexMeasureNs826.core_arithmetic_le_lem_3452 h (convex_measure_prop_lem_414 u S).ge

theorem core_arithmetic_eq_lem_90 {u : M.toCoreArithmeticNs170.matrixLinearDef_1282ˣ} (h : Stab u.1 S) : Stab (u⁻¹).1 S := by
  unfold Stab
  nth_rw 1 [← h.core_arithmetic_eq_lem_284]
  rw [← Sub.matrix_linear_eq_lem_2128, Units.inv_mul, Sub.matrix_linear_eq_lem_11784]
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
  G.sum_mem_lem_186 fun a => G.convex_measure_eq_lem_644 (h a)

theorem core_arithmetic_eq_lem_5022 (φ : ℤ → K) (f : M.toCoreArithmeticNs170.matrixLinearDef_1282) (a b : ℤ) :
    G.π a * (G.polynomial_rings_eq_lem_74 φ * f) * G.π b = φ a • (G.π a * f * G.π b) := by
  rw [← mul_assoc, G.convex_measure_eq_lem_3544, smul_mul_assoc, smul_mul_assoc]

theorem core_arithmetic_eq_lem_1456 (φ : ℤ → K) (f : M.toCoreArithmeticNs170.matrixLinearDef_1282) (a b : ℤ) :
    G.π a * (f * G.polynomial_rings_eq_lem_74 φ) * G.π b = φ b • (G.π a * f * G.π b) := by
  rw [mul_assoc, mul_assoc, G.convex_measure_eq_lem_7614, mul_smul_comm, mul_smul_comm, mul_assoc]

theorem supp_sum_mem_lem_2 (s : Finset ℤ) (h : ∀ m ∉ s, f * G.π m = 0 ∨ G.π m * g = 0) :
    f * g = ∑ m ∈ s, f * G.π m * g := by
  classical
  let χ : ℤ → K := fun m => if f * G.π m = 0 then 0 else 1
  have hχ : ∀ m, χ m • (f * G.π m) = f * G.π m := fun m => by
    by_cases hm : f * G.π m = 0 <;> simp [χ, hm]
  have h₁ : f = f * G.polynomial_rings_eq_lem_74 χ := G.convex_measure_eq_lem_644 fun m => by rw [mul_assoc, G.convex_measure_eq_lem_7614, mul_smul_comm, hχ]
  have h₂ : G.polynomial_rings_eq_lem_74 χ * g = ∑ m ∈ s, χ m • (G.π m * g) := G.sum_mem_lem_186 fun k => by
    simp only [← mul_assoc, G.convex_measure_eq_lem_3544, Finset.mul_sum, mul_smul_comm, G.sum_mem_lem_870, smul_mul_assoc, ite_mul,
      zero_mul, smul_ite, smul_zero, Finset.sum_ite_eq]
    split_ifs with hk
    · rfl
    · rcases h k hk with h₀ | h₀ <;> simp [χ, h₀]
  calc f * g = f * (G.polynomial_rings_eq_lem_74 χ * g) := by rw [← mul_assoc, ← h₁]
    _ = _ := by
      rw [h₂, Finset.mul_sum]
      exact Finset.sum_congr rfl fun m      _ => by rw [mul_smul_comm, ← mul_assoc, ← smul_mul_assoc, hχ]

theorem core_arithmetic_eq_of_inj_lem_14 {σ : ℤ → ℤ} (h : ∀ a b, a ≠ σ b → G.π a * f * G.π b = 0) (hσ : Function.Injective σ)
    (b : ℤ) : f * G.π b = G.π (σ b) * f := by
  refine G.core_arithmetic_eq_lem_23022 fun a c => ?_
  rw [mul_assoc, mul_assoc, G.sum_mem_lem_870, ← mul_assoc (G.π a) (G.π (σ b)), G.sum_mem_lem_870]
  by_cases hb : b = c
  · subst hb
    by_cases ha : a = σ b
    · simp [ha, mul_assoc]
    · simp [ha, ← mul_assoc, h a b ha]
  · by_cases ha : a = σ b
    · simp [ha, hb, h _ c (hσ.ne hb)]
    · simp [ha, hb]

def abelianHeightsDef_4 (s : Set ℤ) : M.Sub Unit := ⨆ l ∈ s, IsSubmoduleAbsExistsPred2 (G.π l)

theorem core_arithmetic_eq_lem_7352 (i : ℤ) : G.suppSumProdDef i = G.abelianHeightsDef_4 (Set.Ici i) := rfl

theorem core_arithmetic_mem_lem_176 (i : ℤ) : G.core_arithmetic_le_lem_36 i = G.abelianHeightsDef_4 (Set.Iio i) := rfl

theorem core_arithmetic_le_lem_1948 (f : M.toCoreArithmeticNs170.matrixLinearDef_1282) (s : Set ℤ) : (G.abelianHeightsDef_4 s).matrixLinearDef_58 f = ⨆ l ∈ s, IsSubmoduleAbsExistsPred2 (f * G.π l) := by
  simp only [abelianHeightsDef_4, ConvexMeasureNs826.core_arithmetic_eq_lem_25566, convex_measure_le_lem_2714]

theorem core_arithmetic_le_lem_3818 {s : Set ℤ} {l : ℤ} (h : l ∈ s) : IsSubmoduleAbsExistsPred2 (G.π l) ≤ G.abelianHeightsDef_4 s :=
  le_iSup₂ (f := fun l (_ : l ∈ s) => IsSubmoduleAbsExistsPred2 (G.π l)) l h

theorem core_arithmetic_iff_lem_930 {s : Set ℤ} : IsSubmoduleAbsExistsPred2 f ≤ G.abelianHeightsDef_4 s ↔ ∀ a ∉ s, G.π a * f = 0 := by
  have core_arithmetic_eq_lem_17920 : ∀ a, G.π a * (G.card_abs_prod_le_lem s * f) = s.indicator (1 : ℤ → K) a • (G.π a * f) := fun a => by
    rw [← mul_assoc, card_abs_prod_le_lem, G.convex_measure_eq_lem_3544, smul_mul_assoc]
  rw [abelianHeightsDef_4, ← G.convex_measure_ne_zero_lem_214, convex_measure_iff_lem_86 (G.convex_measure_eq_lem_302 s)]
  refine ⟨fun h a ha => ?_, fun h => G.sum_mem_lem_186 fun a => ?_⟩
  · rw [← h, core_arithmetic_eq_lem_17920, Set.indicator_of_notMem ha, zero_smul]
  · by_cases ha : a ∈ s <;> simp [core_arithmetic_eq_lem_17920, ha, h a]

theorem core_arithmetic_iff_lem_492 {s t : Set ℤ} :
    (G.abelianHeightsDef_4 s).matrixLinearDef_58 f ≤ G.abelianHeightsDef_4 t ↔ ∀ a ∉ t, ∀ b ∈ s, G.π a * f * G.π b = 0 := by
  simp only [G.core_arithmetic_le_lem_1948, iSup_le_iff, G.core_arithmetic_iff_lem_930, mul_assoc]
  exact ⟨fun h a ha b hb => h b hb a ha, fun h b hb a ha => h a ha b hb⟩

theorem core_arithmetic_iff_lem_752 {i j : ℤ} :
    (G.suppSumProdDef i).matrixLinearDef_58 f ≤ G.suppSumProdDef j ↔ ∀ a < j, ∀ b ≥ i, G.π a * f * G.π b = 0 := by
  simp only [core_arithmetic_eq_lem_7352, core_arithmetic_iff_lem_492, Set.mem_Ici, not_le, ge_iff_le]

theorem core_arithmetic_iff_lem_108 {i j : ℤ} :
    (G.core_arithmetic_le_lem_36 i).matrixLinearDef_58 f ≤ G.core_arithmetic_le_lem_36 j ↔ ∀ a ≥ j, ∀ b < i, G.π a * f * G.π b = 0 := by
  simp only [core_arithmetic_mem_lem_176, core_arithmetic_iff_lem_492, Set.mem_Iio, not_lt, ge_iff_le]

theorem core_arithmetic_eq_lem_21102 (φ : ℤ → K) (s : Set ℤ) : Stab (G.polynomial_rings_eq_lem_74 φ) (G.abelianHeightsDef_4 s) :=
  G.core_arithmetic_iff_lem_492.2 fun a ha b hb => by
    rw [G.convex_measure_eq_lem_3544, smul_mul_assoc, G.matrix_linear_eq_zero_lem_1342 a b (by rintro rfl; exact ha hb), smul_zero]

def CoreArithmeticNs466 (g : M.toCoreArithmeticNs170.matrixLinearDef_1282) : Prop := ∀ a b, a ≤ b → G.π a * g * G.π b = G.π a * G.π b

variable {G}

theorem core_arithmetic_iff_lem_414 : G.CoreArithmeticNs466 g ↔ ∀ i, (G.suppSumProdDef i).matrixLinearDef_58 (g - 1) ≤ G.suppSumProdDef (i + 1) := by
  simp only [core_arithmetic_iff_lem_752, mul_sub, sub_mul, mul_one, sub_eq_zero]
  exact ⟨fun h i a ha b hb => h a b (by omega), fun h a b hab => h b a (by omega) b le_rfl⟩

theorem CoreArithmeticNs466.artin_galois_exists_of_submodule_lem (h : G.CoreArithmeticNs466 g) (i : ℤ) : Stab g (G.suppSumProdDef i) :=
  G.core_arithmetic_iff_lem_752.2 fun a ha b hb => by rw [h a b (by omega), G.matrix_linear_eq_zero_lem_1342 a b (by omega)]

theorem CoreArithmeticNs466.mul (hf : G.CoreArithmeticNs466 f) (hg : G.CoreArithmeticNs466 g) : G.CoreArithmeticNs466 (f * g) := by
  refine core_arithmetic_iff_lem_414.2 fun i => ?_
  rw [show f * g - 1 = (f - 1) * g + (g - 1) by noncomm_ring]
  refine (Sub.submodule_matrix_le_lem_6 _ _ _).trans (sup_le ?_ (core_arithmetic_iff_lem_414.1 hg i))
  rw [Sub.matrix_linear_eq_lem_2128]
  exact (Sub.core_arithmetic_le_lem_2282 _ (hg.artin_galois_exists_of_submodule_lem i)).trans (core_arithmetic_iff_lem_414.1 hf i)

theorem CoreArithmeticNs466.schemes_curves_eq_of_matrix_lem (h : G.CoreArithmeticNs466 g) (h' : ∀ i, Stab g (G.core_arithmetic_le_lem_36 i)) : g = 1 := by
  refine G.core_arithmetic_eq_lem_23022 fun a b => ?_
  rw [mul_one]
  rcases le_or_gt a b with hab | hab
  · exact h a b hab
  · rw [G.core_arithmetic_iff_lem_108.1 (h' a) a le_rfl b hab, G.matrix_linear_eq_zero_lem_1342 a b hab.ne']
end CoreArithmeticNs506
end PlacedTensorLiouville.MatrixLinearNs370
