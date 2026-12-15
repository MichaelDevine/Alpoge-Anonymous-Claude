module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGalois706
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasure346
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618SumIntegral
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ExpSumMem
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618CoreArithmeticEq
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618MonoPart2

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332
open AnalyticZeroFree

variable {g : CoreArithmeticNs2422}

def expDef_36 (g : CoreArithmeticNs2422) (i : ℕ) : ℝ := g.β * Real.exp (i * g.η)

def IsArtinGaloisNePred (A B : WittSubspaceNs8 g) (lo hi : ℝ) : Prop :=
  ∀ i, A.φ i = B.φ i ∧ B.f i ≤ A.f i ∧ A.f i ≤ B.f i + 1 ∧
    (A.f i ≠ B.f i → lo ≤ expDef_36 g i ∧ expDef_36 g (i + 1) ≤ hi)

def artinGaloisDef_420 (g : CoreArithmeticNs2422) (f : ℕ → ℕ) : WittSubspaceNs8 g where
  φ := fun _ => 1
  f := f
  prop_fld_1072 := fun _ => le_rfl
  φ_one := fun _ _ => rfl

def logDef_60 (g : CoreArithmeticNs2422) (iA P : ℕ) : ℕ := iA - ⌊Real.log ((P : ℝ) / 4) / g.η⌋₊

def IsArtinGaloisLePred68 (n iL : ℕ) (f : ℕ → ℕ) (j i : ℕ) : ℕ :=
  if j ≤ n then (if i < iL then f i - j else f i) else (if i < iL then 0 else f i - (j - (n + 1)))

def IsGaloisLePred (g : CoreArithmeticNs2422) (n iA artinGaloisDef_970 j : ℕ) : WittSubspaceNs8 g :=
  if j ≤ n then g.convexMeasureDef_346 iA artinGaloisDef_970 else artinGaloisDef_420 g fun _ => 0

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def IsConvexMeasureLePred18 (g : CoreArithmeticNs2422) (σ : L ≃ₐ[ℚ] L) (n iA artinGaloisDef_970 iL : ℕ) (S : WittSubspaceNs8 g) (j : ℕ) : (L ≃ₐ[ℚ] L) → WittSubspaceNs8 g :=
  artinGaloisDef_316 σ (IsGaloisLePred g n iA artinGaloisDef_970 j) (artinGaloisDef_420 g (IsArtinGaloisLePred68 n iL S.f j))

namespace ArtinGaloisNs824

theorem artin_galois_le_lem_1838 {A B : WittSubspaceNs8 g} (hφ : A.φ = B.φ) (hf : A.f = B.f) : A = B := by
  cases A
  cases B
  simp only [WittSubspaceNs8.mk.injEq]
  exact ⟨hφ, hf⟩

theorem exp_le_lem_98 (g : CoreArithmeticNs2422) {i k : ℕ} (h : i ≤ k) : expDef_36 g i ≤ expDef_36 g k :=
  mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by exact_mod_cast h) g.val_fld_6058.le)) g.val_fld_5168.le

theorem artin_galois_le_lem_2874 (g : CoreArithmeticNs2422) (i : ℕ) : g.β ≤ expDef_36 g i :=
  le_mul_of_one_le_right g.val_fld_5168.le (Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) g.val_fld_6058.le))

theorem artin_galois_le_lem_602 (g : CoreArithmeticNs2422) (n iA artinGaloisDef_970 j i : ℕ) :
    (IsGaloisLePred g n iA artinGaloisDef_970 j).f i = if j ≤ n then (if iA ≤ i ∧ i < artinGaloisDef_970 then 1 else 0) else 0 := by
  unfold IsGaloisLePred
  by_cases hj : j ≤ n
  · rw [if_pos hj, if_pos hj]; rfl
  · rw [if_neg hj, if_neg hj]; rfl

open Classical in
theorem artin_galois_eq_lem_6790 (g : CoreArithmeticNs2422) (σ : L ≃ₐ[ℚ] L) (n iA artinGaloisDef_970 iL : ℕ) (S : WittSubspaceNs8 g) (j : ℕ) (τ' : L ≃ₐ[ℚ] L)
    (i : ℕ) : (IsConvexMeasureLePred18 g σ n iA artinGaloisDef_970 iL S j τ').f i =
      (if τ' = 1 then (IsGaloisLePred g n iA artinGaloisDef_970 j).f i else 0) + (if τ' = σ then IsArtinGaloisLePred68 n iL S.f j i else 0) :=
  rfl

theorem artin_galois_eq_lem_3566 {g : CoreArithmeticNs2422} {σ : L ≃ₐ[ℚ] L} (hσ : σ ≠ 1) {n iA artinGaloisDef_970 iL : ℕ} {S : WittSubspaceNs8 g} {j i : ℕ} :
    (IsConvexMeasureLePred18 g σ n iA artinGaloisDef_970 iL S j σ).f i = IsArtinGaloisLePred68 n iL S.f j i := by
  rw [artin_galois_eq_lem_6790, if_neg hσ, if_pos (rfl : σ = σ), zero_add]

theorem artin_galois_eq_lem_1630 {g : CoreArithmeticNs2422} {σ : L ≃ₐ[ℚ] L} (hσ : σ ≠ 1) {n iA artinGaloisDef_970 iL : ℕ} {S : WittSubspaceNs8 g} {j i : ℕ} :
    (IsConvexMeasureLePred18 g σ n iA artinGaloisDef_970 iL S j 1).f i = (IsGaloisLePred g n iA artinGaloisDef_970 j).f i := by
  rw [artin_galois_eq_lem_6790, if_pos (rfl : (1 : L ≃ₐ[ℚ] L) = 1), if_neg (Ne.symm hσ), add_zero]

theorem artin_galois_eq_zero_lem_106 {g : CoreArithmeticNs2422} {σ τ' : L ≃ₐ[ℚ] L} (h1 : τ' ≠ 1) (h2 : τ' ≠ σ) {n iA artinGaloisDef_970 iL : ℕ}
    {S : WittSubspaceNs8 g} {j i : ℕ} : (IsConvexMeasureLePred18 g σ n iA artinGaloisDef_970 iL S j τ').f i = 0 := by
  rw [artin_galois_eq_lem_6790, if_neg h1, if_neg h2, add_zero]

end ArtinGaloisNs824

theorem artin_galois_eq_lem_8754 (g : CoreArithmeticNs2422) (σ : L ≃ₐ[ℚ] L) (n iA artinGaloisDef_970 iL : ℕ) (S : WittSubspaceNs8 g) :
    IsConvexMeasureLePred18 g σ n iA artinGaloisDef_970 iL S 0 = artinGaloisDef_316 σ (g.convexMeasureDef_346 iA artinGaloisDef_970) S := by
  funext τ'
  have h1 : IsGaloisLePred g n iA artinGaloisDef_970 0 = g.convexMeasureDef_346 iA artinGaloisDef_970 := if_pos (Nat.zero_le n)
  have hd : ∀ i, IsArtinGaloisLePred68 n iL S.f 0 i = S.f i := fun i => by
    unfold IsArtinGaloisLePred68
    rw [if_pos (Nat.zero_le n)]
    split_ifs <;> rfl
  refine ArtinGaloisNs824.artin_galois_le_lem_1838 rfl (funext fun i => ?_)
  rw [ArtinGaloisNs824.artin_galois_eq_lem_6790, h1, hd]
  rfl

theorem artin_galois_eq_zero_lem_622 (g : CoreArithmeticNs2422) (σ : L ≃ₐ[ℚ] L) (n iA artinGaloisDef_970 iL : ℕ) (S : WittSubspaceNs8 g) (hS : ∀ i, S.f i ≤ n)
    (τ' : L ≃ₐ[ℚ] L) (i : ℕ) : (IsConvexMeasureLePred18 g σ n iA artinGaloisDef_970 iL S (2 * n + 1) τ').f i = 0 := by
  have hn : ¬ 2 * n + 1 ≤ n := by omega
  have hd : IsArtinGaloisLePred68 n iL S.f (2 * n + 1) i = 0 := by
    have := hS i
    unfold IsArtinGaloisLePred68
    rw [if_neg hn]
    split_ifs <;> omega
  rw [ArtinGaloisNs824.artin_galois_eq_lem_6790, ArtinGaloisNs824.artin_galois_le_lem_602, if_neg hn, hd]
  simp

theorem artin_galois_ne_lem_12 (g : CoreArithmeticNs2422) {σ : L ≃ₐ[ℚ] L} (hσ : σ ≠ 1) (n iA artinGaloisDef_970 iL : ℕ) (S : WittSubspaceNs8 g) {j : ℕ} (hj : j < n) :
    (∀ τ', τ' ≠ σ → IsConvexMeasureLePred18 g σ n iA artinGaloisDef_970 iL S (j + 1) τ' = IsConvexMeasureLePred18 g σ n iA artinGaloisDef_970 iL S j τ') ∧
      IsArtinGaloisNePred (IsConvexMeasureLePred18 g σ n iA artinGaloisDef_970 iL S j σ) (IsConvexMeasureLePred18 g σ n iA artinGaloisDef_970 iL S (j + 1) σ) g.β (expDef_36 g iL) := by
  have hj1 : j ≤ n := hj.le
  have hj2 : j + 1 ≤ n := hj
  refine ⟨fun τ' hτ' => ArtinGaloisNs824.artin_galois_le_lem_1838 rfl (funext fun i => ?_), ?_⟩
  · rw [ArtinGaloisNs824.artin_galois_eq_lem_6790, ArtinGaloisNs824.artin_galois_eq_lem_6790, if_neg hτ', if_neg hτ', ArtinGaloisNs824.artin_galois_le_lem_602,
      ArtinGaloisNs824.artin_galois_le_lem_602, if_pos hj1, if_pos hj2]
  · intro i
    rw [ArtinGaloisNs824.artin_galois_eq_lem_3566 hσ, ArtinGaloisNs824.artin_galois_eq_lem_3566 hσ]
    unfold IsArtinGaloisLePred68
    rw [if_pos hj1, if_pos hj2]
    refine ⟨rfl, ?_, ?_, fun coeff_ne_zero_of_val_lem => ?_⟩
    · split_ifs <;> omega
    · split_ifs <;> omega
    · by_cases hi : i < iL
      · exact ⟨ArtinGaloisNs824.artin_galois_le_lem_2874 g i, ArtinGaloisNs824.exp_le_lem_98 g hi⟩
      · rw [if_neg hi, if_neg hi] at coeff_ne_zero_of_val_lem
        exact absurd rfl coeff_ne_zero_of_val_lem

theorem artin_galois_ne_lem_20 (g : CoreArithmeticNs2422) {σ : L ≃ₐ[ℚ] L} (hσ : σ ≠ 1) (n iA artinGaloisDef_970 iL : ℕ) (S : WittSubspaceNs8 g)
    (hS : ∀ i, S.f i ≤ n) :
    (∀ τ', τ' ≠ 1 → IsConvexMeasureLePred18 g σ n iA artinGaloisDef_970 iL S (n + 1) τ' = IsConvexMeasureLePred18 g σ n iA artinGaloisDef_970 iL S n τ') ∧
      IsArtinGaloisNePred (IsConvexMeasureLePred18 g σ n iA artinGaloisDef_970 iL S n 1) (IsConvexMeasureLePred18 g σ n iA artinGaloisDef_970 iL S (n + 1) 1) (expDef_36 g iA) (expDef_36 g artinGaloisDef_970) := by
  have hn1 : ¬ n + 1 ≤ n := by omega
  refine ⟨fun τ' hτ' => ArtinGaloisNs824.artin_galois_le_lem_1838 rfl (funext fun i => ?_), ?_⟩
  · by_cases h2 : τ' = σ
    · rw [h2, ArtinGaloisNs824.artin_galois_eq_lem_3566 hσ, ArtinGaloisNs824.artin_galois_eq_lem_3566 hσ]
      have := hS i
      unfold IsArtinGaloisLePred68
      rw [if_pos (le_refl n), if_neg hn1]
      split_ifs <;> omega
    · rw [ArtinGaloisNs824.artin_galois_eq_zero_lem_106 hτ' h2, ArtinGaloisNs824.artin_galois_eq_zero_lem_106 hτ' h2]
  · intro i
    rw [ArtinGaloisNs824.artin_galois_eq_lem_1630 hσ, ArtinGaloisNs824.artin_galois_eq_lem_1630 hσ, ArtinGaloisNs824.artin_galois_le_lem_602,
      ArtinGaloisNs824.artin_galois_le_lem_602, if_pos (le_refl n), if_neg hn1]
    refine ⟨rfl, Nat.zero_le _, ?_, fun coeff_ne_zero_of_val_lem => ?_⟩
    · split_ifs <;> omega
    · by_cases hi : iA ≤ i ∧ i < artinGaloisDef_970
      · exact ⟨ArtinGaloisNs824.exp_le_lem_98 g hi.1, ArtinGaloisNs824.exp_le_lem_98 g hi.2⟩
      · rw [if_neg hi] at coeff_ne_zero_of_val_lem
        exact absurd rfl coeff_ne_zero_of_val_lem

theorem artin_galois_ne_lem_62 (g : CoreArithmeticNs2422) {σ : L ≃ₐ[ℚ] L} (hσ : σ ≠ 1) (n iA artinGaloisDef_970 iL : ℕ) (S : WittSubspaceNs8 g)
    (hS0 : ∀ i, iA ≤ i → S.f i = 0) {r : ℕ} (hr : r < n) :
    (∀ τ', τ' ≠ σ → IsConvexMeasureLePred18 g σ n iA artinGaloisDef_970 iL S (n + 2 + r) τ' = IsConvexMeasureLePred18 g σ n iA artinGaloisDef_970 iL S (n + 1 + r) τ') ∧
      IsArtinGaloisNePred (IsConvexMeasureLePred18 g σ n iA artinGaloisDef_970 iL S (n + 1 + r) σ) (IsConvexMeasureLePred18 g σ n iA artinGaloisDef_970 iL S (n + 2 + r) σ)
        (expDef_36 g iL) (expDef_36 g iA) := by
  have h1 : ¬ n + 1 + r ≤ n := by omega
  have h2 : ¬ n + 2 + r ≤ n := by omega
  refine ⟨fun τ' hτ' => ArtinGaloisNs824.artin_galois_le_lem_1838 rfl (funext fun i => ?_), ?_⟩
  · by_cases h3 : τ' = 1
    · rw [h3, ArtinGaloisNs824.artin_galois_eq_lem_1630 hσ, ArtinGaloisNs824.artin_galois_eq_lem_1630 hσ, ArtinGaloisNs824.artin_galois_le_lem_602,
        ArtinGaloisNs824.artin_galois_le_lem_602, if_neg h1, if_neg h2]
    · rw [ArtinGaloisNs824.artin_galois_eq_zero_lem_106 h3 hτ', ArtinGaloisNs824.artin_galois_eq_zero_lem_106 h3 hτ']
  · intro i
    rw [ArtinGaloisNs824.artin_galois_eq_lem_3566 hσ, ArtinGaloisNs824.artin_galois_eq_lem_3566 hσ]
    unfold IsArtinGaloisLePred68
    rw [if_neg h1, if_neg h2]
    refine ⟨rfl, ?_, ?_, fun coeff_ne_zero_of_val_lem => ?_⟩
    · split_ifs <;> omega
    · split_ifs <;> omega
    · by_cases hi : i < iL
      · rw [if_pos hi, if_pos hi] at coeff_ne_zero_of_val_lem
        exact absurd rfl coeff_ne_zero_of_val_lem
      · rw [if_neg hi, if_neg hi] at coeff_ne_zero_of_val_lem
        have h_step_hyp_3272 : i < iA := by
          by_contra hc
          have := hS0 i (by omega)
          omega
        exact ⟨ArtinGaloisNs824.exp_le_lem_98 g (by omega), ArtinGaloisNs824.exp_le_lem_98 g h_step_hyp_3272⟩

theorem artin_galois_eq_zero_lem_286 (g : CoreArithmeticNs2422) {σ : L ≃ₐ[ℚ] L} (hσ : σ ≠ 1) (n iA artinGaloisDef_970 iL : ℕ) (S : WittSubspaceNs8 g)
    (hS : ∀ i, S.f i ≤ n) (j i : ℕ) :
    (IsConvexMeasureLePred18 g σ n iA artinGaloisDef_970 iL S j σ).f i ≤ n ∧ (IsConvexMeasureLePred18 g σ n iA artinGaloisDef_970 iL S j 1).f i ≤ 1 ∧
      ∀ τ', τ' ≠ 1 → τ' ≠ σ → (IsConvexMeasureLePred18 g σ n iA artinGaloisDef_970 iL S j τ').f i = 0 := by
  rw [ArtinGaloisNs824.artin_galois_eq_lem_3566 hσ, ArtinGaloisNs824.artin_galois_eq_lem_1630 hσ, ArtinGaloisNs824.artin_galois_le_lem_602]
  refine ⟨?_, ?_, fun τ' h1 h2 => ArtinGaloisNs824.artin_galois_eq_zero_lem_106 h1 h2⟩
  · have := hS i
    unfold IsArtinGaloisLePred68
    split_ifs <;> omega
  · split_ifs <;> omega

theorem artin_galois_le_lem_2700 (g : CoreArithmeticNs2422) (iA P : ℕ) (hP : 4 ≤ P) :
    4 * expDef_36 g iA / P ≤ expDef_36 g (logDef_60 g iA P) ∧
      (0 < logDef_60 g iA P → expDef_36 g (logDef_60 g iA P) ≤ 5 * expDef_36 g iA / P) := by
  have hβ := g.val_fld_5168
  have hη := g.val_fld_6058
  have hP0 : (0 : ℝ) < P := by exact_mod_cast (show 0 < P by omega)
  have h_step_hyp_23492 : (4 : ℝ) ≤ P := by exact_mod_cast hP
  have h_ne_zero_hyp_604 : (0 : ℝ) < (P : ℝ) / 4 := by positivity
  have diff_on_diff_exists_lem_8 : 0 ≤ Real.log ((P : ℝ) / 4) :=
    Real.log_nonneg (by rw [le_div_iff₀ (by norm_num)]; linarith)
  have hy0 : 0 ≤ Real.log ((P : ℝ) / 4) / g.η := div_nonneg diff_on_diff_exists_lem_8 hη.le
  unfold logDef_60 expDef_36
  set k := ⌊Real.log ((P : ℝ) / 4) / g.η⌋₊ with hk
  have schemes_curves_mem_lem_272 : (k : ℝ) * g.η ≤ Real.log ((P : ℝ) / 4) := (le_div_iff₀ hη).mp (Nat.floor_le hy0)
  have core_arithmetic_eq_lem_1694 : Real.log ((P : ℝ) / 4) < ((k : ℝ) + 1) * g.η :=
    (div_lt_iff₀ hη).mp (Nat.lt_floor_add_one _)
  have hX1 : Real.exp ((k : ℝ) * g.η) ≤ (P : ℝ) / 4 :=
    (Real.exp_le_exp.mpr schemes_curves_mem_lem_272).trans (Real.exp_log h_ne_zero_hyp_604).le
  have hX2 : (P : ℝ) / 4 < Real.exp ((k : ℝ) * g.η) * Real.exp g.η := by
    calc (P : ℝ) / 4 = Real.exp (Real.log ((P : ℝ) / 4)) := (Real.exp_log h_ne_zero_hyp_604).symm
      _ < Real.exp (((k : ℝ) + 1) * g.η) := Real.exp_lt_exp.mpr core_arithmetic_eq_lem_1694
      _ = Real.exp ((k : ℝ) * g.η) * Real.exp g.η := by rw [← Real.exp_add]; congr 1; ring
  have he : Real.exp g.η ≤ 5 / 4 := (exp_le_lem_476 g).trans (by norm_num)
  have h_norm_lt_hyp_42 := Real.exp_pos ((k : ℝ) * g.η)
  have hE := Real.exp_pos ((iA : ℝ) * g.η)
  have h_step_hyp_35208 : 0 ≤ g.β * Real.exp ((iA : ℝ) * g.η) := (mul_pos hβ hE).le
  by_cases hki : k ≤ iA
  · have hc : ((iA - k : ℕ) : ℝ) = (iA : ℝ) - k := Nat.cast_sub hki
    have hsplit : Real.exp (((iA - k : ℕ) : ℝ) * g.η) =
        Real.exp ((iA : ℝ) * g.η) * Real.exp (-((k : ℝ) * g.η)) := by
      rw [hc, ← Real.exp_add]; congr 1; ring
    have val_fld_588 : 4 / (P : ℝ) ≤ Real.exp (-((k : ℝ) * g.η)) := by
      rw [Real.exp_neg, div_le_iff₀ hP0, inv_mul_eq_div, le_div_iff₀ h_norm_lt_hyp_42]
      linarith
    have hZ2 : Real.exp (-((k : ℝ) * g.η)) ≤ 5 / (P : ℝ) := by
      rw [Real.exp_neg, le_div_iff₀ hP0, inv_mul_eq_div, div_le_iff₀ h_norm_lt_hyp_42]
      linarith [mul_le_mul_of_nonneg_left he h_norm_lt_hyp_42.le]
    rw [hsplit]
    refine ⟨?_, fun _ => ?_⟩
    · calc 4 * (g.β * Real.exp ((iA : ℝ) * g.η)) / P = (g.β * Real.exp ((iA : ℝ) * g.η)) * (4 / P) := by
            ring
        _ ≤ (g.β * Real.exp ((iA : ℝ) * g.η)) * Real.exp (-((k : ℝ) * g.η)) :=
            mul_le_mul_of_nonneg_left val_fld_588 h_step_hyp_35208
        _ = g.β * (Real.exp ((iA : ℝ) * g.η) * Real.exp (-((k : ℝ) * g.η))) := by ring
    · calc g.β * (Real.exp ((iA : ℝ) * g.η) * Real.exp (-((k : ℝ) * g.η)))
            = (g.β * Real.exp ((iA : ℝ) * g.η)) * Real.exp (-((k : ℝ) * g.η)) := by ring
        _ ≤ (g.β * Real.exp ((iA : ℝ) * g.η)) * (5 / P) := mul_le_mul_of_nonneg_left hZ2 h_step_hyp_35208
        _ = 5 * (g.β * Real.exp ((iA : ℝ) * g.η)) / P := by ring
  · have h0 : iA - k = 0 := by omega
    rw [h0]
    refine ⟨?_, fun h => absurd h (lt_irrefl 0)⟩
    have val_fld_2826 : Real.exp ((iA : ℝ) * g.η) ≤ (P : ℝ) / 4 :=
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : iA ≤ k)) hη.le)).trans hX1
    rw [Nat.cast_zero, zero_mul, Real.exp_zero, mul_one, div_le_iff₀ hP0]
    linarith [mul_le_mul_of_nonneg_left val_fld_2826 hβ.le]

def logDef_6 (g : CoreArithmeticNs2422) (iA : ℕ) (Q : ℝ) : ℕ := iA + ⌊Real.log Q / g.η⌋₊ - 1

def IsLogExpNeZeroPred (g : CoreArithmeticNs2422) (iA : ℕ) (Q : ℝ) : ℕ → ℝ → ℝ≥0 := g.sumDef_520 (iA + 1) (logDef_6 g iA Q)

theorem log_exp_ne_zero_lem_4 (g : CoreArithmeticNs2422) (iA : ℕ) {Q : ℝ} (hQ : 1 ≤ Q) :
    Real.log Q - 3 * g.η ≤ IsPrimeSumIntegralNeZeroPred 1 (IsLogExpNeZeroPred g iA Q) ∧ ConvexMeasureNs1910 1 (IsLogExpNeZeroPred g iA Q) ∧
      (∀ m μ, IsLogExpNeZeroPred g iA Q m μ ≤ 1) ∧
      (∀ m μ, IsLogExpNeZeroPred g iA Q m μ ≠ 0 → expDef_36 g (iA + 1) < μ ∧ μ ≤ expDef_36 g iA * Q * Real.exp (-g.η)) := by
  have hβ := g.val_fld_5168
  have hη := g.val_fld_6058
  have h_ne_zero_hyp_604 : 0 < Q := lt_of_lt_of_le one_pos hQ
  have hx0 : 0 ≤ Real.log Q / g.η := div_nonneg (Real.log_nonneg hQ) hη.le
  set m := ⌊Real.log Q / g.η⌋₊ with hm
  have hm1 : (m : ℝ) * g.η ≤ Real.log Q := (le_div_iff₀ hη).mp (Nat.floor_le hx0)
  have matrix_linear_eq_zero_lem_508 : Real.log Q < ((m : ℝ) + 1) * g.η := (div_lt_iff₀ hη).mp (Nat.lt_floor_add_one _)
  have htop : logDef_6 g iA Q = iA + m - 1 := rfl
  have hoff : ∀ j μ, j ≠ 0 → IsLogExpNeZeroPred g iA Q j μ = 0 := fun j μ hj => by
    simp [IsLogExpNeZeroPred, CoreArithmeticNs2422.sumDef_520, hj]
  have hemp : ¬ iA + 1 ≤ logDef_6 g iA Q → ∀ μ, IsLogExpNeZeroPred g iA Q 0 μ = 0 := fun hI μ => by
    have : Finset.Ico (iA + 1) (logDef_6 g iA Q) = ∅ := Finset.Ico_eq_empty_of_le (by omega)
    simp [IsLogExpNeZeroPred, CoreArithmeticNs2422.sumDef_520, this]
  have hcast : iA + 1 ≤ logDef_6 g iA Q → ((logDef_6 g iA Q : ℕ) : ℝ) + 1 = iA + m := fun hI => by
    have : logDef_6 g iA Q + 1 = iA + m := by rw [htop] at hI ⊢; omega
    exact_mod_cast this
  have h_val_hyp_138 : ∀ j μ, IsLogExpNeZeroPred g iA Q j μ ≤ 1 := by
    intro j μ
    by_cases hj : j = 0
    · subst hj
      by_cases hI : iA + 1 ≤ logDef_6 g iA Q
      · rw [← NNReal.coe_le_coe, NNReal.coe_one, IsLogExpNeZeroPred, ConvexMeasureNs1386.exp_eq_lem_96 g hI]
        unfold Set.indicator
        split_ifs <;> norm_num
      · rw [hemp hI μ]; exact zero_le_one
    · rw [hoff j μ hj]; exact zero_le_one
  have hsupp : ∀ j μ, IsLogExpNeZeroPred g iA Q j μ ≠ 0 → iA + 1 ≤ logDef_6 g iA Q ∧
      μ ∈ Set.Ioc (g.β * Real.exp (((iA + 1 : ℕ) : ℝ) * g.η))
        (g.β * Real.exp ((logDef_6 g iA Q : ℝ) * g.η)) := by
    intro j μ h
    by_cases hj : j = 0
    · subst hj
      by_cases hI : iA + 1 ≤ logDef_6 g iA Q
      · refine ⟨hI, ?_⟩
        have h' : ((IsLogExpNeZeroPred g iA Q 0 μ : ℝ≥0) : ℝ) ≠ 0 := by exact_mod_cast h
        rw [IsLogExpNeZeroPred, ConvexMeasureNs1386.exp_eq_lem_96 g hI] at h'
        by_contra hc
        exact h' (by rw [Set.indicator_apply, if_neg hc])
      · exact absurd (hemp hI μ) h
    · exact absurd (hoff j μ hj) h
  have hst : ConvexMeasureNs1910 1 (IsLogExpNeZeroPred g iA Q) := by
    unfold ConvexMeasureNs1910
    refine ⟨fun j => ConvexMeasureNs272.measurable_le_lem_28 g _ _ j, ⟨1, h_val_hyp_138⟩, fun j μ => ?_,
      fun j hj => funext fun μ => hoff j μ (by omega)⟩
    rw [hoff (j + 1) μ (Nat.succ_ne_zero j)]
    positivity
  refine ⟨?_, hst, h_val_hyp_138, fun j μ h => ?_⟩
  · simp only [IsPrimeSumIntegralNeZeroPred, Finset.sum_range_one]
    by_cases hI : iA + 1 ≤ logDef_6 g iA Q
    · have hc := hcast hI
      have h_le_hyp_15048 : 0 < g.β * Real.exp (((iA + 1 : ℕ) : ℝ) * g.η) := mul_pos hβ (Real.exp_pos _)
      have h_exp_hyp_76 : g.β * Real.exp (((iA + 1 : ℕ) : ℝ) * g.η) ≤
          g.β * Real.exp ((logDef_6 g iA Q : ℝ) * g.η) := ArtinGaloisNs824.exp_le_lem_98 g hI
      have hsub : Set.Ioc (g.β * Real.exp (((iA + 1 : ℕ) : ℝ) * g.η))
          (g.β * Real.exp ((logDef_6 g iA Q : ℝ) * g.η)) ⊆ Set.Ioi 0 := fun μ hμ => lt_trans h_le_hyp_15048 hμ.1
      have h_eq_hyp_9734 : ∀ μ : ℝ, ((IsLogExpNeZeroPred g iA Q 0 μ : ℝ≥0) : ℝ) / μ =
          (Set.Ioc (g.β * Real.exp (((iA + 1 : ℕ) : ℝ) * g.η))
            (g.β * Real.exp ((logDef_6 g iA Q : ℝ) * g.η))).indicator (fun μ => μ⁻¹) μ := fun μ => by
        rw [IsLogExpNeZeroPred, ConvexMeasureNs1386.exp_eq_lem_96 g hI]
        by_cases hμ : μ ∈ Set.Ioc (g.β * Real.exp (((iA + 1 : ℕ) : ℝ) * g.η))
            (g.β * Real.exp ((logDef_6 g iA Q : ℝ) * g.η))
        · simp only [Set.indicator_apply, if_pos hμ, one_div]
        · simp only [Set.indicator_apply, if_neg hμ, zero_div]
      simp_rw [h_eq_hyp_9734]
      rw [MeasureTheory.integral_indicator measurableSet_Ioc,
        MeasureTheory.Measure.restrict_restrict measurableSet_Ioc, Set.inter_eq_left.mpr hsub,
        ← intervalIntegral.integral_of_le h_exp_hyp_76, integral_inv_of_pos h_le_hyp_15048 (h_le_hyp_15048.trans_le h_exp_hyp_76),
        mul_div_mul_left _ _ hβ.ne', ← Real.exp_sub, Real.log_exp]
      have e1 : (logDef_6 g iA Q : ℝ) * g.η - ((iA + 1 : ℕ) : ℝ) * g.η = (m : ℝ) * g.η - 2 * g.η := by
        push_cast
        rw [show (logDef_6 g iA Q : ℝ) = iA + m - 1 by linarith]
        ring
      have e2 : ((m : ℝ) + 1) * g.η = (m : ℝ) * g.η + g.η := by ring
      linarith
    · simp only [hemp hI, NNReal.coe_zero, zero_div, MeasureTheory.integral_zero]
      have prop_fld_212 : m ≤ 1 := by rw [htop] at hI; omega
      have h_le_hyp_3382 : (m : ℝ) + 1 ≤ 2 := by
        have : (m : ℝ) ≤ 1 := by exact_mod_cast prop_fld_212
        linarith
      have := mul_le_mul_of_nonneg_right h_le_hyp_3382 hη.le
      linarith
  · obtain ⟨hI, h1, h2⟩ := hsupp j μ h
    have hc := hcast hI
    refine ⟨h1, h2.trans ?_⟩
    have hR : expDef_36 g iA * Q * Real.exp (-g.η) = g.β * Real.exp ((iA : ℝ) * g.η + Real.log Q - g.η) := by
      unfold expDef_36
      rw [sub_eq_add_neg, Real.exp_add, Real.exp_add, Real.exp_log h_ne_zero_hyp_604]
      ring
    rw [hR]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hβ.le
    have e1 : (logDef_6 g iA Q : ℝ) * g.η = ((iA : ℝ) + m) * g.η - g.η := by rw [← hc]; ring
    have e2 : ((iA : ℝ) + m) * g.η = (iA : ℝ) * g.η + (m : ℝ) * g.η := by ring
    linarith

end AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332

