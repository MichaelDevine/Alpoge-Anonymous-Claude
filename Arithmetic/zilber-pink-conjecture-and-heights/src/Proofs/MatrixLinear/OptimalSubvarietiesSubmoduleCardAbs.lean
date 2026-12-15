import Proofs.ArtinGalois.MatrixLinearNs1842ArtinGaloisExists
import Proofs.PolynomialRings.CoreArithmeticNs1418ArtinGaloisNs394
import Proofs.MatrixLinear.OptimalSubvarietiesEuclideanPlaneR2
import Proofs.MatrixLinear.MatrixLinearNs1842WittSubspaceNs680
set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties
open Matrix Complex MatrixLinearNs2372
open CoreArithmeticNs1418 (E ContainsSpecialLinear)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
def SubmoduleCardAbsStruct : Prop := ∀ (κ : Type) [Fintype κ], ∀ R₀ : ℕ, ContainsSpecialLinear R₀ → Fintype.card κ ≤ R₀ → ∃ e : ℕ, e ≤ E 5 R₀ ∧
  ∀ (ι : Type) (N : ℕ) (A : ι → κ → ℤ) (b : ι → ℤ),
  (∀ i, |b i| ≤ N ∧ ∀ k, |A i k| ≤ N) →
  (∀ x : κ → ℚ, (∀ i, ∑ k, (A i k : ℚ) * x k = 0) → x ∈ Submodule.span ℚ
    {y | ∃ z : κ → ℤ, (∀ k, |z k| ≤ (N + 2) ^ e) ∧ (∀ i, ∑ k, A i k * z k = 0) ∧ y = fun k => (z k : ℚ)}) ∧
  ((∃ x : κ → ℝ, ∀ i, ∑ k, (A i k : ℝ) * x k = b i) → ∃ (q : ℕ) (z : κ → ℤ), 0 < q ∧ q ≤ (N + 2) ^ e ∧
    (∀ k, |z k| ≤ (N + 2) ^ e) ∧ ∀ i, ∑ k, A i k * z k = q * b i)
def IsAbsExistsPred32 : Prop := ∀ g r (c : ℝ), 0 < c → ∀ R₀ : ℕ, ContainsSpecialLinear R₀ → g ≤ R₀ → r ≤ R₀ → c⁻¹ ≤ R₀ → ∃ e : ℕ, e ≤ E 10 R₀ ∧
  ∀ (𝔩 : Lie (g + r)) T N, IsSubmoduleMatrixAbsLePred c T → ArtinGaloisNs1668 𝔩 T → MatrixLinearNs466 𝔩 N →
  ∃ (q : ℕ) (v₀ : MatrixLinearNs2262 g r ℤ) (s₀ : MatrixLinearNs1734 r ℤ) (h_step_hyp_27536 : Lie (g + r)), 0 < q ∧ q ≤ (N + 2) ^ e ∧ s₀.IsSymm ∧
    (∀ i j, |v₀ i j| ≤ (N + 2) ^ e) ∧ (∀ i j, |s₀ i j| ≤ (N + 2) ^ e) ∧
    CoreArithmeticNs3204 (combinatorics_graph_eq_lem_20 1 ((q : ℚ)⁻¹ • v₀.map Int.cast) ((q : ℚ)⁻¹ • s₀.map Int.cast)) h_step_hyp_27536 𝔩 ∧ IsConvexMeasureLtPred g r ∈ h_step_hyp_27536.normalizer ∧
    (ConvexMeasureNs1540 𝔩 T → IsConvexMeasureLtPred g r ∈ h_step_hyp_27536) ∧ MatrixLinearNs1724 (tensorLiouvilleDef_20 h_step_hyp_27536).toSubmodule ((N + 2) ^ e) ∧ MatrixLinearNs1724 (submoduleAbsDef_2 h_step_hyp_27536) ((N + 2) ^ e) ∧
    MatrixLinearNs1724 (core_arithmetic_eq_lem_192 h_step_hyp_27536) ((N + 2) ^ e)
def IsSubmoduleAbsIffPred2 : Prop := ∀ g r (c : ℝ), 0 < c → ∀ R₀ : ℕ, ContainsSpecialLinear R₀ → g ≤ R₀ → r ≤ R₀ → c⁻¹ ≤ R₀ → ∃ e : ℕ, e ≤ E 10 R₀ ∧
  ∀ (𝔥 : Lie (g + r)) T N, IsSubmoduleMatrixAbsLePred c T → ConvexMeasureNs1540 𝔥 T → MatrixLinearNs466 𝔥 N →
  ∃ (h l : artinGaloisDef_1040 (g + r) × artinGaloisDef_1040 (g + r) → AbelianHeightsNs14 (g + r) ℤ), (∀ k i j, |h k i j| ≤ (N + 2) ^ e ∧ |l k i j| ≤ (N + 2) ^ e) ∧
    core_arithmetic_le_lem 𝔥 = Submodule.span ℂ (Set.range fun k => toC (combinatoricsGraphDef_32 (h k))) ∧
    ∀ Y, Y ∈ core_arithmetic_le_lem 𝔥 ↔ ∀ k, (toC (combinatoricsGraphDef_32 (l k)) * Y).trace = 0
namespace MatrixLinearNs1842
def IsMatrixLinearExistsPred432 : Prop := ∃ e : ℕ, e = 6 ∧ ∀ (𝔸 Λ Γ : Type) [AddCommGroup 𝔸] [AddCommGroup Λ] [LinearOrderedCommGroupWithZero Γ]
  (j : Λ →+ 𝔸) (H : ℤ) (K lam : Γ) (φ ψ : 𝔸 → Γ), PolynomialRingsNs1906 j H K lam φ ψ → (∀ a, ψ a ≠ 0) →
  (∀ P Q, ψ (P + Q) * ψ (P - Q) ≤ (K * lam) ^ e * (ψ P * ψ Q) ^ 2 ∧
    (ψ P * ψ Q) ^ 2 ≤ (K * lam) ^ e * (ψ (P + Q) * ψ (P - Q))) ∧
  (∀ P x (n : ℕ), 0 < n → n • x ∈ j.range → ψ (P + x) ≤ (K * lam) ^ e * ψ P) ∧
  (∀ P (n : ℕ), ψ P ^ n ^ 2 ≤ (K * lam) ^ (e * (n ^ 2 + 1)) * ψ (n • P) ∧
    ψ (n • P) ≤ (K * lam) ^ (e * (n ^ 2 + 1)) * ψ P ^ n ^ 2) ∧
  ∀ (r : ℕ) (p : Fin r → 𝔸) (B : Γ) (m : Fin r → ℤ) (n : ℕ), 1 ≤ B → (∀ i, ψ (p i) ≤ B ∧ 1 ≤ B * ψ (p i)) →
    (∀ i i', i ≠ i' → ψ (p i + p i') ≤ B ∧ 1 ≤ B * ψ (p i + p i')) → ∑ i, |m i| ≤ n →
      ψ (∑ i, m i • p i) ≤ (B * K * lam) ^ (e * (n ^ 2 + 1)) ∧ 1 ≤ (B * K * lam) ^ (e * (n ^ 2 + 1)) * ψ (∑ i, m i • p i)
theorem MatrixLinearNs952.mono {g r M b b' : ℕ} (h : MatrixLinearNs952 g r M b) (e : b ≤ b') : MatrixLinearNs952 g r M b' := fun m n R hR hb =>
  h m n R hR (e.trans hb)
end MatrixLinearNs1842
end OptimalSubvarieties

namespace ArtinGaloisNs298.R
open MatrixLinearNs2372 CoreArithmeticNs1418
variable {g r M a b R₀ : ℕ} (hB₀ : ContainsSpecialLinear R₀)
include hB₀
theorem card_abs_eq_zero_lem_10 (ha : a ≤ R₀) (hb : b ≤ R₀) : a + b ≤ E 1 R₀ := matrix_linear_eq_lem_192 (k := 0) hB₀ (by repeat' first | exact CoreArithmeticNs1418.Le.coreArithmeticDef_56 (CoreArithmeticNs1418.up (by with_reducible assumption) (by norm_num)) | exact CoreArithmeticNs1418.Le.coreArithmeticDef_56 (CoreArithmeticNs1418.core_arithmetic_le_lem_5026 _ (by with_reducible assumption)) | (with_reducible first | apply CoreArithmeticNs1418.Le.add | apply CoreArithmeticNs1418.Le.mul | apply CoreArithmeticNs1418.Le.pow | apply CoreArithmeticNs1418.Le.max) | (apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_126; decide))
theorem card_abs_eq_zero_lem_2 (hg : g ≤ R₀) : Fintype.card (artinGaloisDef_1040 g) ≤ E 1 R₀ := matrix_linear_eq_lem_192 (k := 0) hB₀ (by simp only [Fintype.card_sum, Fintype.card_fin]; repeat' first | exact CoreArithmeticNs1418.Le.coreArithmeticDef_56 (CoreArithmeticNs1418.up (by with_reducible assumption) (by norm_num)) | exact CoreArithmeticNs1418.Le.coreArithmeticDef_56 (CoreArithmeticNs1418.core_arithmetic_le_lem_5026 _ (by with_reducible assumption)) | (with_reducible first | apply CoreArithmeticNs1418.Le.add | apply CoreArithmeticNs1418.Le.mul | apply CoreArithmeticNs1418.Le.pow | apply CoreArithmeticNs1418.Le.max) | (apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_126; decide))
theorem card_le_lem_1100 (hg : g ≤ R₀) : Fintype.card (artinGaloisDef_1040 g × artinGaloisDef_1040 g) ≤ E 1 R₀ := matrix_linear_prop_of_surj_lem_4 hB₀ (Le.card_eq_lem_358 (Le.coreArithmeticDef_56 hg))
theorem card_le_lem_420 (hg : g ≤ R₀) : Fintype.card ((artinGaloisDef_1040 g × artinGaloisDef_1040 g) × (artinGaloisDef_1040 g × artinGaloisDef_1040 g)) ≤ E 1 R₀ := matrix_linear_prop_of_surj_lem_4 hB₀ (Le.card_exists_lem_14 (Le.coreArithmeticDef_56 hg))
theorem card_le_lem_324 (hg : g ≤ R₀) (hM : M ≤ R₀) : Fintype.card (MatrixLinearNs1568 g M) ≤ E 1 R₀ :=
  matrix_linear_eq_lem_192 (k := 0) hB₀ (by simp only [Fintype.card_fun, Fintype.card_sum, Fintype.card_fin]; repeat' first | exact CoreArithmeticNs1418.Le.coreArithmeticDef_56 (CoreArithmeticNs1418.up (by with_reducible assumption) (by norm_num)) | exact CoreArithmeticNs1418.Le.coreArithmeticDef_56 (CoreArithmeticNs1418.core_arithmetic_le_lem_5026 _ (by with_reducible assumption)) | (with_reducible first | apply CoreArithmeticNs1418.Le.add | apply CoreArithmeticNs1418.Le.mul | apply CoreArithmeticNs1418.Le.pow | apply CoreArithmeticNs1418.Le.max) | (apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_126; decide))
theorem card_le_lem_370 (hg : g ≤ R₀) (hr : r ≤ R₀) (hM : M ≤ R₀) : Fintype.card (OptimalSubvarieties.tensorLiouvilleDef_74 g r M) ≤ E 1 R₀ := by
  have : Fintype.card (OptimalSubvarieties.tensorLiouvilleDef_74 g r M) ≤ (r * r + 1) * M ^ (g + g) := by
    rw [Fintype.card_prod, Fintype.card_option, Fintype.card_fun, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    exact Nat.mul_le_mul_right _ (Nat.add_le_add_right ((Fintype.card_subtype_le _).trans (by simp)) 1)
  exact this.trans (matrix_linear_eq_lem_192 (k := 0) hB₀ (by repeat' first | exact CoreArithmeticNs1418.Le.coreArithmeticDef_56 (CoreArithmeticNs1418.up (by with_reducible assumption) (by norm_num)) | exact CoreArithmeticNs1418.Le.coreArithmeticDef_56 (CoreArithmeticNs1418.core_arithmetic_le_lem_5026 _ (by with_reducible assumption)) | (with_reducible first | apply CoreArithmeticNs1418.Le.add | apply CoreArithmeticNs1418.Le.mul | apply CoreArithmeticNs1418.Le.pow | apply CoreArithmeticNs1418.Le.max) | (apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_126; decide)))
theorem shift {j B c X Y : ℕ} (hb : b ≤ R₀) (hc : c ≤ R₀) (hY : Y ≤ 2 ^ X ^ c) (h : B ≤ E j (b + Y)) :
    B ≤ E (j + 1) (R₀ + X) := by
  have h1 := hb.trans (Nat.le_add_right R₀ X)
  have h2 := hc.trans (Nat.le_add_right R₀ X)
  have h3 := Nat.le_add_left X R₀
  replace hB₀ := hB₀.mono (Nat.le_add_right R₀ X)
  generalize R₀ + X = R at *
  rw [← abs_le_lem_1444]
  exact h.trans (matrix_linear_le_lem_1746 j ((Nat.add_le_add_left hY b).trans (matrix_linear_eq_lem_192 (k := 0) hB₀ (by repeat' first | exact CoreArithmeticNs1418.Le.coreArithmeticDef_56 (CoreArithmeticNs1418.up (by with_reducible assumption) (by norm_num)) | exact CoreArithmeticNs1418.Le.coreArithmeticDef_56 (CoreArithmeticNs1418.core_arithmetic_le_lem_5026 _ (by with_reducible assumption)) | (with_reducible first | apply CoreArithmeticNs1418.Le.add | apply CoreArithmeticNs1418.Le.mul | apply CoreArithmeticNs1418.Le.pow | apply CoreArithmeticNs1418.Le.max) | (apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_126; decide)))))
omit hB₀ in
theorem matrix_linear_le_lem_2216 (C k : ℕ) : ∃ c : ℕ, c = C + k ∧ ∀ N : ℕ, C * (N + 2) ^ k ≤ (N + 2) ^ c := ⟨C + k, rfl, fun N => by
  rw [pow_add]; exact Nat.mul_le_mul_right _ (Nat.lt_pow_self (by omega)).le⟩
end ArtinGaloisNs298.R
