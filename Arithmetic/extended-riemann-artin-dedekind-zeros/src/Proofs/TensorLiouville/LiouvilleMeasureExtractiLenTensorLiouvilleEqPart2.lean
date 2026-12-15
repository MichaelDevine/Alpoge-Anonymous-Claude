module

public import Proofs.CoreArithmetic.LiouvilleMeasureExtractiCoreArithmeticNs760Part2
import Proofs.TensorLiouville.CoreArithmeticNs1106TensorLiouvilleLePart2
import Proofs.CoreArithmetic.CoreArithmeticNs1106InjSurjStructPart2
import Proofs.CoreArithmetic.CoreArithmeticNs1106OpsCoreArithmetic980Part2
import Proofs.CoreArithmetic.CoreArithmeticNs1106CutCoreArithmeticLePart2

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction

namespace CoreArithmeticNs760
variable {C R : Type} [Preorder C] [Preorder R] (r : CoreArithmeticNs760 C R)
  {ι ι' κ κ' : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ']

theorem tensor_liouville_eq_of_matrix_lem (b : κ → R) (a : ι → C) (m : Matrix κ ι ℚ) (e : ι' ≃ ι) (f : κ' ≃ κ) :
    r.N (b ∘ f) (a ∘ e) (m.submatrix f e) = r.N b a m :=
  CoreArithmeticNs1106.tensor_liouville_eq_of_matrix_lem r b a m e f
theorem sum_le_of_matrix_lem_24 (b : κ → R) (a : ι → C) (m : Matrix κ ι ℚ) :
    (r.N b a m : ℝ) ≤ ∑ k, ∑ i, r.mvpoly_poly_eq_lem (b k) (a i) :=
  CoreArithmeticNs1106.sum_le_of_matrix_lem_24 r b a m
theorem tendsto_eventually_lem_12 {S : Type} (𝒰 : Ultrafilter S) (r : S → CoreArithmeticNs760 C R)
    (h : ∀ b a, ∃ B : ℝ, ∀ᶠ σ in (𝒰 : Filter S), (r σ).mvpoly_poly_eq_lem b a ≤ B) :
    ∃ r' : CoreArithmeticNs760 C R, ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → R) (a : ι → C)
      (m : Matrix κ ι ℚ), Tendsto (fun σ => (r σ).N b a m) 𝒰 (𝓝 (r'.N b a m)) :=
  CoreArithmeticNs1106.tendsto_eventually_lem_12 𝒰 r h
end CoreArithmeticNs760

theorem CoreArithmeticNs760.HasHasseSchmidtDerivationKernel.matrix_lt_lem {C R : Type} {r : PolynomialRingsNs2058 C R} (h : r.HasHasseSchmidtDerivationKernel) : r.matrix_lt_lem.HasHasseSchmidtDerivationKernel := by
  have n {D E : Type} (c : ℝ) (f : D → Tag E) :
      Tag.mvpoly_poly_eq_lem_14 ∘ (Tag.up c ∘ f) = Tag.up (-c) ∘ (Tag.mvpoly_poly_eq_lem_14 ∘ f) :=
    funext fun i => Tag.ext rfl (show -((f i).h + c) = -(f i).h + -c by ring)
  constructor <;> intros <;> simp only [CoreArithmeticNs760.core_arithmetic_eq_of_matrix_lem_642, n]
  · rw [h.row, neg_neg]
  · rw [h.col]

section len
variable (M : CoreArithmeticNs3872.{0} ℚ) {ι : Type} [Fintype ι]

structure CoreArithmeticNs106 (A B : M.toCoreArithmeticNs170.Sub Unit) where
  N : ConvexMeasureNs826.{0} ℚ
  read : ∀ (ι : Type) [Fintype ι], M.toCoreArithmeticNs170.Sub ι →o N.Sub ι
  surj : ∀ (ι : Type) [Fintype ι] (S : N.Sub ι), ∃ S', B.pow ι ≤ S' ∧ S' ≤ A.pow ι ∧ read ι S' = S
  convex_measure_eq_lem_5094 : ∀ (ι : Type) [Fintype ι] (S T : M.toCoreArithmeticNs170.Sub ι), B.pow ι ≤ S → S ≤ A.pow ι →
    B.pow ι ≤ T → T ≤ A.pow ι → N.rel (read ι S) (read ι T) = M.rel S T
  prop_fld_1422 : ∀ (ι : Type) [Fintype ι], read ι (A.pow ι) = ⊤
  prop_fld_1866 : ∀ (ι : Type) [Fintype ι], read ι (B.pow ι) = ⊥
  prop_fld_2222 : ∀ (ι : Type) [Fintype ι] (S T : M.toCoreArithmeticNs170.Sub ι), B.pow ι ≤ S → S ≤ A.pow ι →
    B.pow ι ≤ T → T ≤ A.pow ι → read ι (S ⊔ T) = read ι S ⊔ read ι T
  convex_measure_eq_lem_4902 : ∀ (ι : Type) [Fintype ι] (S T : M.toCoreArithmeticNs170.Sub ι), B.pow ι ≤ S → S ≤ A.pow ι →
    B.pow ι ≤ T → T ≤ A.pow ι → read ι (S ⊓ T) = read ι S ⊓ read ι T
  matrix_le_fld_4 : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℚ) (S : M.toCoreArithmeticNs170.Sub ι),
    B.pow ι ≤ S → S ≤ A.pow ι → read κ (S.map t ⊔ B.pow κ) = (read ι S).map t
  matrix_le_fld_6 : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℚ) (T : M.toCoreArithmeticNs170.Sub κ),
    B.pow κ ≤ T → T ≤ A.pow κ → read ι (A.pow ι ⊓ T.tensorLiouvilleDef_10 t) = (read κ T).tensorLiouvilleDef_10 t

open CoreArithmeticNs1106 in
theorem tensor_liouville_eq_lem_190 (A B : M.toCoreArithmeticNs170.Sub Unit) (h : B ≤ A) (hfin : M.rel A B ≠ ∞) :
    Nonempty (CoreArithmeticNs106 M A B) :=
  ⟨{ N := M.cont_measurable_norm_eq_lem A B h hfin, read := core_arithmetic_eq_lem_110 h hfin
     surj := fun _ _ S => ⟨InjSurjStruct S, core_arithmetic_le_lem_3848 S, core_arithmetic_le_lem_3298 S, core_arithmetic_eq_lem_23662 S⟩
     convex_measure_eq_lem_5094 := fun _ _ S T h₁ h₂ h₃ h₄ => by rw [core_arithmetic_le_lem_2518, abs_lt_lem_144 h₁ h₂, abs_lt_lem_144 h₃ h₄]
     prop_fld_1422 := fun _ _ => core_arithmetic_eq_lem_2776 core_arithmetic_eq_lem_11518
     prop_fld_1866 := fun _ _ => core_arithmetic_eq_lem_2776 matrix_eq_lem_1676
     prop_fld_2222 := fun _ _ S T h₁ h₂ h₃ h₄ => core_arithmetic_eq_lem_2776 <| by
       rw [matrix_eq_lem_2522, abs_lt_lem_144 h₁ h₂, abs_lt_lem_144 h₃ h₄]
     convex_measure_eq_lem_4902 := fun _ _ S T h₁ h₂ h₃ h₄ => core_arithmetic_eq_lem_2776 <| by
       rw [core_arithmetic_eq_lem_19672, abs_lt_lem_144 h₁ h₂, abs_lt_lem_144 h₃ h₄]
     matrix_le_fld_4 := fun t S h₁ h₂ => core_arithmetic_eq_lem_2776 <| by rw [core_arithmetic_eq_of_matrix_lem_280, abs_lt_lem_144 h₁ h₂]
     matrix_le_fld_6 := fun t T h₁ h₂ => core_arithmetic_eq_lem_2776 <| by rw [matrix_linear_eq_of_submodule_inj_lem, abs_lt_lem_144 h₁ h₂, inf_comm] }⟩
end len

namespace CoreArithmeticNs1212
variable {C R : Type} [Preorder C] [Preorder R] {r r' : CoreArithmeticNs760 C R} (ρ : CoreArithmeticNs1212 r)
  {ι κ μ ν inf_place_fld_8 : Type} [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν] [Fintype inf_place_fld_8]

theorem tensor_liouville_eq_lem_50 (a : ι → C) (b : κ → R) :
    ρ.M.rel (ρ.high a) (ρ.low b) = ENNReal.ofReal (r.IsCardExistsPred b a) := by
  rw [CoreArithmeticNs1106.tensor_liouville_eq_lem_50, CoreArithmeticNs760.IsCardExistsPred, ENNReal.ofReal_coe_nnreal]
theorem matrix_eq_lem_2910 (a : C) (b : R) : ρ.M.rel (ρ.U a) (ρ.K b) = ENNReal.ofReal (r.mvpoly_poly_eq_lem b a) := by
  rw [CoreArithmeticNs1106.matrix_eq_lem_2910, CoreArithmeticNs760.mvpoly_poly_eq_lem, ENNReal.ofReal_coe_nnreal]
theorem CoreArithmeticNs262.tensor_liouville_eq_of_matrix_lem_4 {ρ : CoreArithmeticNs1212 r} {ρ' : CoreArithmeticNs1212 r'} {b₀ : inf_place_fld_8 → R} {c : ℝ≥0}
    (hN : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → R) (a : ι → C) (m : Matrix κ ι ℚ),
      r'.N b a m = c * r.N b a m) {A B : ρ.Sub ι} {A' B' : ρ'.Sub ι}
    (hA : CoreArithmeticNs262 ρ ρ' b₀ ι A A') (hB : CoreArithmeticNs262 ρ ρ' b₀ ι B B') : ρ'.M.rel A' B' = c * ρ.M.rel A B :=
  CoreArithmeticNs1106.core_arithmetic_eq_of_matrix_lem_336 hN hA hB
end CoreArithmeticNs1212

namespace CoreArithmeticNs1212
variable {C R : Type} {r r' : PolynomialRingsNs2058 C R} (ρ : CoreArithmeticNs1212 r) {ι κ : Type} [Fintype ι] [Fintype κ]

theorem tensor_liouville_le_lem_50 {u u₀ : C} (h : r.MatrixStruct16 u u₀) (c : ℝ) (b : κ → Tag R) :
    ρ.U ⟨u, c⟩ ≤ ρ.U ⟨u₀, c⟩ ⊔ ρ.low b :=
  CoreArithmeticNs1106.tensor_liouville_le_lem_50 ρ h c b
theorem tensor_liouville_le_lem_54 {τ t₀ : R} (h : r.CoreArithmeticNs898 τ t₀) (c : ℝ) (a : ι → Tag C) :
    ρ.K ⟨t₀, c⟩ ⊓ ρ.high a ≤ ρ.K ⟨τ, c⟩ :=
  CoreArithmeticNs1106.tensor_liouville_le_lem_54 ρ h c a
theorem abs_exists_lem_32 (k₀ : Tag R) (γ : ℝ → C) (c b : ℝ) :
    IsGLB {A | ∃ y ≥ (0 : ℝ), A = ρ.U ⟨γ y, c - y * b⟩ ⊔ ρ.K k₀} (ρ.core_arithmetic_prop_lem_2 k₀ γ c b) :=
  CoreArithmeticNs1106.abs_exists_lem_32 ρ k₀ γ c b
theorem tensor_liouville_le_lem_214 (k₀ : Tag R) (γ : ℝ → C) (c b : ℝ) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ Y : Finset ℝ, (∀ y ∈ Y, 0 ≤ y) ∧
      ρ.M.rel (Y.inf fun y => ρ.U ⟨γ y, c - y * b⟩ ⊔ ρ.K k₀) (ρ.core_arithmetic_prop_lem_2 k₀ γ c b) ≤ ε :=
  CoreArithmeticNs1106.tensor_liouville_le_lem_214 ρ k₀ γ c b hε
theorem tensor_liouville_le_lem_94 (k₀ : Tag R) (γ : ℝ → C) {c c' b b' : ℝ} (hc : c ≤ c') (hb : b' ≤ b) :
    ρ.core_arithmetic_prop_lem_2 k₀ γ c b ≤ ρ.core_arithmetic_prop_lem_2 k₀ γ c' b' :=
  CoreArithmeticNs1106.tensor_liouville_le_lem_94 ρ k₀ γ hc hb
theorem abs_exists_lem_446 (h : r.HasHasseSchmidtDerivationKernel) (k₀ : Tag R) (γ : ℝ → C) (c b : ℝ) :
    IsGLB {A | ∃ b' < b, A = ρ.core_arithmetic_prop_lem_2 k₀ γ c b'} (ρ.core_arithmetic_prop_lem_2 k₀ γ c b) :=
  CoreArithmeticNs1106.abs_exists_lem_446 ρ k₀ γ c b h
theorem tensor_liouville_eq_lem_736 (ρ' : CoreArithmeticNs1212 r') (k₀ : Tag R) (γ : ℝ → C) (c b : ℝ) :
    CoreArithmeticNs262 ρ ρ' (fun _ : Unit => k₀) Unit (ρ.core_arithmetic_prop_lem_2 k₀ γ c b) (ρ'.core_arithmetic_prop_lem_2 k₀ γ c b) :=
  CoreArithmeticNs1106.tensor_liouville_eq_lem_736 ρ k₀ γ c b ρ'
end CoreArithmeticNs1212
end PlacedTensorLiouville.LiouvilleMeasureExtraction
