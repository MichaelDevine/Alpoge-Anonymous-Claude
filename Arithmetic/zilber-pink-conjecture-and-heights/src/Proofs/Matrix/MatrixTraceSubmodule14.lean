import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly158
import Proofs.NumberField.NumberFieldMvpolyFinrank40
import Proofs.Scheme.SchemeDerivationMvpoly
import Proofs.Galois.GaloisNumberFieldMatrix2
set_option autoImplicit false
noncomputable section
namespace aux_sym_2832
open Matrix Complex aux_sym_9078
open aux_sym_3620 (E aux_sym_6058)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
def submoduleCardSumDef : Prop := ∀ (κ : Type) [Fintype κ], ∀ R₀ : ℕ, aux_sym_6058 R₀ → Fintype.card κ ≤ R₀ → ∃ e : ℕ, e ≤ E 5 R₀ ∧
  ∀ (ι : Type) (N : ℕ) (A : ι → κ → ℤ) (b : ι → ℤ),
  (∀ i, |b i| ≤ N ∧ ∀ k, |A i k| ≤ N) →
  (∀ x : κ → ℚ, (∀ i, ∑ k, (A i k : ℚ) * x k = 0) → x ∈ Submodule.span ℚ
    {y | ∃ z : κ → ℤ, (∀ k, |z k| ≤ (N + 2) ^ e) ∧ (∀ i, ∑ k, A i k * z k = 0) ∧ y = fun k => (z k : ℚ)}) ∧
  ((∃ x : κ → ℝ, ∀ i, ∑ k, (A i k : ℝ) * x k = b i) → ∃ (q : ℕ) (z : κ → ℤ), 0 < q ∧ q ≤ (N + 2) ^ e ∧
    (∀ k, |z k| ≤ (N + 2) ^ e) ∧ ∀ i, ∑ k, A i k * z k = q * b i)
def auxDef_723 : Prop := ∀ g r (c : ℝ), 0 < c → ∀ R₀ : ℕ, aux_sym_6058 R₀ → g ≤ R₀ → r ≤ R₀ → c⁻¹ ≤ R₀ → ∃ e : ℕ, e ≤ E 10 R₀ ∧
  ∀ (𝔩 : Lie (g + r)) T N, auxDef_12497 c T → aux_sym_5787 𝔩 T → aux_sym_1601 𝔩 N →
  ∃ (q : ℕ) (v₀ : aux_sym_8656 g r ℤ) (s₀ : AuxNs4330 r ℤ) (h_step_24355 : Lie (g + r)), 0 < q ∧ q ≤ (N + 2) ^ e ∧ s₀.IsSymm ∧
    (∀ i j, |v₀ i j| ≤ (N + 2) ^ e) ∧ (∀ i j, |s₀ i j| ≤ (N + 2) ^ e) ∧
    aux_sym_8668 (aux_sym_175 1 ((q : ℚ)⁻¹ • v₀.map Int.cast) ((q : ℚ)⁻¹ • s₀.map Int.cast)) h_step_24355 𝔩 ∧ aux_sym_237 g r ∈ h_step_24355.normalizer ∧
    (aux_sym_7570 𝔩 T → aux_sym_237 g r ∈ h_step_24355) ∧ AuxNs4273 (aux_decl_421 h_step_24355).toSubmodule ((N + 2) ^ e) ∧ AuxNs4273 (aux_decl_233 h_step_24355) ((N + 2) ^ e) ∧
    AuxNs4273 (aux_decl_287 h_step_24355) ((N + 2) ^ e)
def traceSubmoduleComplexDef_2 : Prop := ∀ g r (c : ℝ), 0 < c → ∀ R₀ : ℕ, aux_sym_6058 R₀ → g ≤ R₀ → r ≤ R₀ → c⁻¹ ≤ R₀ → ∃ e : ℕ, e ≤ E 10 R₀ ∧
  ∀ (𝔥 : Lie (g + r)) T N, auxDef_12497 c T → aux_sym_7570 𝔥 T → aux_sym_1601 𝔥 N →
  ∃ (h l : aux_sym_6975 (g + r) × aux_sym_6975 (g + r) → AuxNs196 (g + r) ℤ), (∀ k i j, |h k i j| ≤ (N + 2) ^ e ∧ |l k i j| ≤ (N + 2) ^ e) ∧
    aux_sym_13 𝔥 = Submodule.span ℂ (Set.range fun k => toC (aux_sym_345 (h k))) ∧
    ∀ Y, Y ∈ aux_sym_13 𝔥 ↔ ∀ k, (toC (aux_sym_345 (l k)) * Y).trace = 0
namespace aux_sym_7288
def sumDef_168 : Prop := ∃ e : ℕ, e = 6 ∧ ∀ (𝔸 Λ Γ : Type) [AddCommGroup 𝔸] [AddCommGroup Λ] [LinearOrderedCommGroupWithZero Γ]
  (j : Λ →+ 𝔸) (H : ℤ) (K lam : Γ) (φ ψ : 𝔸 → Γ), aux_sym_9112 j H K lam φ ψ → (∀ a, ψ a ≠ 0) →
  (∀ P Q, ψ (P + Q) * ψ (P - Q) ≤ (K * lam) ^ e * (ψ P * ψ Q) ^ 2 ∧
    (ψ P * ψ Q) ^ 2 ≤ (K * lam) ^ e * (ψ (P + Q) * ψ (P - Q))) ∧
  (∀ P x (n : ℕ), 0 < n → n • x ∈ j.range → ψ (P + x) ≤ (K * lam) ^ e * ψ P) ∧
  (∀ P (n : ℕ), ψ P ^ n ^ 2 ≤ (K * lam) ^ (e * (n ^ 2 + 1)) * ψ (n • P) ∧
    ψ (n • P) ≤ (K * lam) ^ (e * (n ^ 2 + 1)) * ψ P ^ n ^ 2) ∧
  ∀ (r : ℕ) (p : Fin r → 𝔸) (B : Γ) (m : Fin r → ℤ) (n : ℕ), 1 ≤ B → (∀ i, ψ (p i) ≤ B ∧ 1 ≤ B * ψ (p i)) →
    (∀ i i', i ≠ i' → ψ (p i + p i') ≤ B ∧ 1 ≤ B * ψ (p i + p i')) → ∑ i, |m i| ≤ n →
      ψ (∑ i, m i • p i) ≤ (B * K * lam) ^ (e * (n ^ 2 + 1)) ∧ 1 ≤ (B * K * lam) ^ (e * (n ^ 2 + 1)) * ψ (∑ i, m i • p i)
theorem AuxNs2428.mono {g r M b b' : ℕ} (h : AuxNs2428 g r M b) (e : b ≤ b') : AuxNs2428 g r M b' := fun m n R hR hb =>
  h m n R hR (e.trans hb)
end aux_sym_7288
end aux_sym_2832

namespace AuxNs893.R
open aux_sym_9078 aux_sym_3620
variable {g r M a b R₀ : ℕ} (hB₀ : aux_sym_6058 R₀)
include hB₀
theorem aux_sym_5847 (ha : a ≤ R₀) (hb : b ≤ R₀) : a + b ≤ E 1 R₀ := aux_sym_302 (k := 0) hB₀ (by repeat' first | exact aux_sym_3620.Le.aux_decl_256 (aux_sym_3620.up (by with_reducible assumption) (by norm_num)) | exact aux_sym_3620.Le.aux_decl_256 (aux_sym_3620.aux_sym_8093 _ (by with_reducible assumption)) | (with_reducible first | apply aux_sym_3620.Le.add | apply aux_sym_3620.Le.mul | apply aux_sym_3620.Le.pow | apply aux_sym_3620.Le.max) | (apply aux_sym_3620.Le.aux_lem_283; decide))
theorem card_le_lem_119 (hg : g ≤ R₀) : Fintype.card (aux_sym_6975 g) ≤ E 1 R₀ := aux_sym_302 (k := 0) hB₀ (by simp only [Fintype.card_sum, Fintype.card_fin]; repeat' first | exact aux_sym_3620.Le.aux_decl_256 (aux_sym_3620.up (by with_reducible assumption) (by norm_num)) | exact aux_sym_3620.Le.aux_decl_256 (aux_sym_3620.aux_sym_8093 _ (by with_reducible assumption)) | (with_reducible first | apply aux_sym_3620.Le.add | apply aux_sym_3620.Le.mul | apply aux_sym_3620.Le.pow | apply aux_sym_3620.Le.max) | (apply aux_sym_3620.Le.aux_lem_283; decide))
theorem card_le_lem_379 (hg : g ≤ R₀) : Fintype.card (aux_sym_6975 g × aux_sym_6975 g) ≤ E 1 R₀ := aux_sym_10407 hB₀ (Le.card_lem_84 (Le.aux_decl_256 hg))
theorem card_le_lem_155 (hg : g ≤ R₀) : Fintype.card ((aux_sym_6975 g × aux_sym_6975 g) × (aux_sym_6975 g × aux_sym_6975 g)) ≤ E 1 R₀ := aux_sym_10407 hB₀ (Le.card_lem_21 (Le.aux_decl_256 hg))
theorem card_le_lem_121 (hg : g ≤ R₀) (hM : M ≤ R₀) : Fintype.card (aux_sym_6119 g M) ≤ E 1 R₀ :=
  aux_sym_302 (k := 0) hB₀ (by simp only [Fintype.card_fun, Fintype.card_sum, Fintype.card_fin]; repeat' first | exact aux_sym_3620.Le.aux_decl_256 (aux_sym_3620.up (by with_reducible assumption) (by norm_num)) | exact aux_sym_3620.Le.aux_decl_256 (aux_sym_3620.aux_sym_8093 _ (by with_reducible assumption)) | (with_reducible first | apply aux_sym_3620.Le.add | apply aux_sym_3620.Le.mul | apply aux_sym_3620.Le.pow | apply aux_sym_3620.Le.max) | (apply aux_sym_3620.Le.aux_lem_283; decide))
theorem card_le_lem_140 (hg : g ≤ R₀) (hr : r ≤ R₀) (hM : M ≤ R₀) : Fintype.card (aux_sym_2832.aux_sym_3063 g r M) ≤ E 1 R₀ := by
  have : Fintype.card (aux_sym_2832.aux_sym_3063 g r M) ≤ (r * r + 1) * M ^ (g + g) := by
    rw [Fintype.card_prod, Fintype.card_option, Fintype.card_fun, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    exact Nat.mul_le_mul_right _ (Nat.add_le_add_right ((Fintype.card_subtype_le _).trans (by simp)) 1)
  exact this.trans (aux_sym_302 (k := 0) hB₀ (by repeat' first | exact aux_sym_3620.Le.aux_decl_256 (aux_sym_3620.up (by with_reducible assumption) (by norm_num)) | exact aux_sym_3620.Le.aux_decl_256 (aux_sym_3620.aux_sym_8093 _ (by with_reducible assumption)) | (with_reducible first | apply aux_sym_3620.Le.add | apply aux_sym_3620.Le.mul | apply aux_sym_3620.Le.pow | apply aux_sym_3620.Le.max) | (apply aux_sym_3620.Le.aux_lem_283; decide)))
theorem shift {j B c X Y : ℕ} (hb : b ≤ R₀) (hc : c ≤ R₀) (hY : Y ≤ 2 ^ X ^ c) (h : B ≤ E j (b + Y)) :
    B ≤ E (j + 1) (R₀ + X) := by
  have h1 := hb.trans (Nat.le_add_right R₀ X)
  have h2 := hc.trans (Nat.le_add_right R₀ X)
  have h3 := Nat.le_add_left X R₀
  replace hB₀ := hB₀.mono (Nat.le_add_right R₀ X)
  generalize R₀ + X = R at *
  rw [← aux_eq_lem_9873]
  exact h.trans (aux_le_lem_7464 j ((Nat.add_le_add_left hY b).trans (aux_sym_302 (k := 0) hB₀ (by repeat' first | exact aux_sym_3620.Le.aux_decl_256 (aux_sym_3620.up (by with_reducible assumption) (by norm_num)) | exact aux_sym_3620.Le.aux_decl_256 (aux_sym_3620.aux_sym_8093 _ (by with_reducible assumption)) | (with_reducible first | apply aux_sym_3620.Le.add | apply aux_sym_3620.Le.mul | apply aux_sym_3620.Le.pow | apply aux_sym_3620.Le.max) | (apply aux_sym_3620.Le.aux_lem_283; decide)))))
omit hB₀ in
theorem aux_le_lem_9453 (C k : ℕ) : ∃ c : ℕ, c = C + k ∧ ∀ N : ℕ, C * (N + 2) ^ k ≤ (N + 2) ^ c := ⟨C + k, rfl, fun N => by
  rw [pow_add]; exact Nat.mul_le_mul_right _ (Nat.lt_pow_self (by omega)).le⟩
end AuxNs893.R
