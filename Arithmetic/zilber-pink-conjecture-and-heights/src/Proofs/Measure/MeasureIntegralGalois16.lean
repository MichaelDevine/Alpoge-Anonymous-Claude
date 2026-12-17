module
public import Proofs.Measure.MeasureGaloisNumberField273
public import Proofs.Measure.MeasurableExpNnreal2
public import Proofs.Measure.MeasurableMeasureIntegrable163
public import Proofs.Measure.MeasurableMeasureExpMem2
public import Proofs.Measure.MeasurableMeasureIntegral115
public import Proofs.Measure.MeasureExpLogLe24

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace aux_sym_9833.Field.AuxNs305.AuxNs6869
open aux_sym_9833

variable {g : aux_sym_6503}

def expDef_47 (g : aux_sym_6503) (i : ℕ) : ℝ := g.β * Real.exp (i * g.η)

def auxDef_487 (A B : AuxNs38 g) (lo hi : ℝ) : Prop :=
  ∀ i, A.φ i = B.φ i ∧ B.f i ≤ A.f i ∧ A.f i ≤ B.f i + 1 ∧
    (A.f i ≠ B.f i → lo ≤ expDef_47 g i ∧ expDef_47 g (i + 1) ≤ hi)

def auxDef_3425 (g : aux_sym_6503) (f : ℕ → ℕ) : AuxNs38 g where
  φ := fun _ => 1
  f := f
  fld_1363 := fun _ => le_rfl
  φ_one := fun _ _ => rfl

def aux_sym_8334 (g : aux_sym_6503) (iA P : ℕ) : ℕ := iA - ⌊Real.log ((P : ℝ) / 4) / g.η⌋₊

def auxDef_6477 (n iL : ℕ) (f : ℕ → ℕ) (j i : ℕ) : ℕ :=
  if j ≤ n then (if i < iL then f i - j else f i) else (if i < iL then 0 else f i - (j - (n + 1)))

def auxDef_3192 (g : aux_sym_6503) (n iA aux_sym_6470 j : ℕ) : AuxNs38 g :=
  if j ≤ n then g.aux_sym_4361 iA aux_sym_6470 else auxDef_3425 g fun _ => 0

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def aux_sym_1233 (g : aux_sym_6503) (σ : L ≃ₐ[ℚ] L) (n iA aux_sym_6470 iL : ℕ) (S : AuxNs38 g) (j : ℕ) : (L ≃ₐ[ℚ] L) → AuxNs38 g :=
  algHomDef_44 σ (auxDef_3192 g n iA aux_sym_6470 j) (auxDef_3425 g (auxDef_6477 n iL S.f j))

namespace MeasureIntegralNs6

theorem aux_eq_lem_8262 {A B : AuxNs38 g} (hφ : A.φ = B.φ) (hf : A.f = B.f) : A = B := by
  cases A
  cases B
  simp only [AuxNs38.mk.injEq]
  exact ⟨hφ, hf⟩

theorem aux_le_lem_1574 (g : aux_sym_6503) {i k : ℕ} (h : i ≤ k) : expDef_47 g i ≤ expDef_47 g k :=
  mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by exact_mod_cast h) g.fld_2681.le)) g.fld_2271.le

theorem aux_le_lem_8103 (g : aux_sym_6503) (i : ℕ) : g.β ≤ expDef_47 g i :=
  le_mul_of_one_le_right g.fld_2271.le (Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) g.fld_2681.le))

theorem aux_le_lem_1900 (g : aux_sym_6503) (n iA aux_sym_6470 j i : ℕ) :
    (auxDef_3192 g n iA aux_sym_6470 j).f i = if j ≤ n then (if iA ≤ i ∧ i < aux_sym_6470 then 1 else 0) else 0 := by
  unfold auxDef_3192
  by_cases hj : j ≤ n
  · rw [if_pos hj, if_pos hj]; rfl
  · rw [if_neg hj, if_neg hj]; rfl

open Classical in
theorem eq_of_alg_hom_lem_193 (g : aux_sym_6503) (σ : L ≃ₐ[ℚ] L) (n iA aux_sym_6470 iL : ℕ) (S : AuxNs38 g) (j : ℕ) (τ' : L ≃ₐ[ℚ] L)
    (i : ℕ) : (aux_sym_1233 g σ n iA aux_sym_6470 iL S j τ').f i =
      (if τ' = 1 then (auxDef_3192 g n iA aux_sym_6470 j).f i else 0) + (if τ' = σ then auxDef_6477 n iL S.f j i else 0) :=
  rfl

theorem eq_of_alg_hom_lem_99 {g : aux_sym_6503} {σ : L ≃ₐ[ℚ] L} (hσ : σ ≠ 1) {n iA aux_sym_6470 iL : ℕ} {S : AuxNs38 g} {j i : ℕ} :
    (aux_sym_1233 g σ n iA aux_sym_6470 iL S j σ).f i = auxDef_6477 n iL S.f j i := by
  rw [eq_of_alg_hom_lem_193, if_neg hσ, if_pos (rfl : σ = σ), zero_add]

theorem eq_of_alg_hom_lem_42 {g : aux_sym_6503} {σ : L ≃ₐ[ℚ] L} (hσ : σ ≠ 1) {n iA aux_sym_6470 iL : ℕ} {S : AuxNs38 g} {j i : ℕ} :
    (aux_sym_1233 g σ n iA aux_sym_6470 iL S j 1).f i = (auxDef_3192 g n iA aux_sym_6470 j).f i := by
  rw [eq_of_alg_hom_lem_193, if_pos (rfl : (1 : L ≃ₐ[ℚ] L) = 1), if_neg (Ne.symm hσ), add_zero]

theorem eq_zero_of_alg_hom_lem_10 {g : aux_sym_6503} {σ τ' : L ≃ₐ[ℚ] L} (h1 : τ' ≠ 1) (h2 : τ' ≠ σ) {n iA aux_sym_6470 iL : ℕ}
    {S : AuxNs38 g} {j i : ℕ} : (aux_sym_1233 g σ n iA aux_sym_6470 iL S j τ').f i = 0 := by
  rw [eq_of_alg_hom_lem_193, if_neg h1, if_neg h2, add_zero]

end MeasureIntegralNs6

theorem eq_of_alg_hom_lem_252 (g : aux_sym_6503) (σ : L ≃ₐ[ℚ] L) (n iA aux_sym_6470 iL : ℕ) (S : AuxNs38 g) :
    aux_sym_1233 g σ n iA aux_sym_6470 iL S 0 = algHomDef_44 σ (g.aux_sym_4361 iA aux_sym_6470) S := by
  funext τ'
  have h1 : auxDef_3192 g n iA aux_sym_6470 0 = g.aux_sym_4361 iA aux_sym_6470 := if_pos (Nat.zero_le n)
  have hd : ∀ i, auxDef_6477 n iL S.f 0 i = S.f i := fun i => by
    unfold auxDef_6477
    rw [if_pos (Nat.zero_le n)]
    split_ifs <;> rfl
  refine MeasureIntegralNs6.aux_eq_lem_8262 rfl (funext fun i => ?_)
  rw [MeasureIntegralNs6.eq_of_alg_hom_lem_193, h1, hd]
  rfl

theorem eq_zero_of_alg_hom_lem_34 (g : aux_sym_6503) (σ : L ≃ₐ[ℚ] L) (n iA aux_sym_6470 iL : ℕ) (S : AuxNs38 g) (hS : ∀ i, S.f i ≤ n)
    (τ' : L ≃ₐ[ℚ] L) (i : ℕ) : (aux_sym_1233 g σ n iA aux_sym_6470 iL S (2 * n + 1) τ').f i = 0 := by
  have hn : ¬ 2 * n + 1 ≤ n := by omega
  have hd : auxDef_6477 n iL S.f (2 * n + 1) i = 0 := by
    have := hS i
    unfold auxDef_6477
    rw [if_neg hn]
    split_ifs <;> omega
  rw [MeasureIntegralNs6.eq_of_alg_hom_lem_193, MeasureIntegralNs6.aux_le_lem_1900, if_neg hn, hd]
  simp

theorem ne_of_alg_hom_lem_2 (g : aux_sym_6503) {σ : L ≃ₐ[ℚ] L} (hσ : σ ≠ 1) (n iA aux_sym_6470 iL : ℕ) (S : AuxNs38 g) {j : ℕ} (hj : j < n) :
    (∀ τ', τ' ≠ σ → aux_sym_1233 g σ n iA aux_sym_6470 iL S (j + 1) τ' = aux_sym_1233 g σ n iA aux_sym_6470 iL S j τ') ∧
      auxDef_487 (aux_sym_1233 g σ n iA aux_sym_6470 iL S j σ) (aux_sym_1233 g σ n iA aux_sym_6470 iL S (j + 1) σ) g.β (expDef_47 g iL) := by
  have hj1 : j ≤ n := hj.le
  have hj2 : j + 1 ≤ n := hj
  refine ⟨fun τ' hτ' => MeasureIntegralNs6.aux_eq_lem_8262 rfl (funext fun i => ?_), ?_⟩
  · rw [MeasureIntegralNs6.eq_of_alg_hom_lem_193, MeasureIntegralNs6.eq_of_alg_hom_lem_193, if_neg hτ', if_neg hτ', MeasureIntegralNs6.aux_le_lem_1900,
      MeasureIntegralNs6.aux_le_lem_1900, if_pos hj1, if_pos hj2]
  · intro i
    rw [MeasureIntegralNs6.eq_of_alg_hom_lem_99 hσ, MeasureIntegralNs6.eq_of_alg_hom_lem_99 hσ]
    unfold auxDef_6477
    rw [if_pos hj1, if_pos hj2]
    refine ⟨rfl, ?_, ?_, fun aux_sym_8036 => ?_⟩
    · split_ifs <;> omega
    · split_ifs <;> omega
    · by_cases hi : i < iL
      · exact ⟨MeasureIntegralNs6.aux_le_lem_8103 g i, MeasureIntegralNs6.aux_le_lem_1574 g hi⟩
      · rw [if_neg hi, if_neg hi] at aux_sym_8036
        exact absurd rfl aux_sym_8036

theorem ne_of_alg_hom_lem_3 (g : aux_sym_6503) {σ : L ≃ₐ[ℚ] L} (hσ : σ ≠ 1) (n iA aux_sym_6470 iL : ℕ) (S : AuxNs38 g)
    (hS : ∀ i, S.f i ≤ n) :
    (∀ τ', τ' ≠ 1 → aux_sym_1233 g σ n iA aux_sym_6470 iL S (n + 1) τ' = aux_sym_1233 g σ n iA aux_sym_6470 iL S n τ') ∧
      auxDef_487 (aux_sym_1233 g σ n iA aux_sym_6470 iL S n 1) (aux_sym_1233 g σ n iA aux_sym_6470 iL S (n + 1) 1) (expDef_47 g iA) (expDef_47 g aux_sym_6470) := by
  have hn1 : ¬ n + 1 ≤ n := by omega
  refine ⟨fun τ' hτ' => MeasureIntegralNs6.aux_eq_lem_8262 rfl (funext fun i => ?_), ?_⟩
  · by_cases h2 : τ' = σ
    · rw [h2, MeasureIntegralNs6.eq_of_alg_hom_lem_99 hσ, MeasureIntegralNs6.eq_of_alg_hom_lem_99 hσ]
      have := hS i
      unfold auxDef_6477
      rw [if_pos (le_refl n), if_neg hn1]
      split_ifs <;> omega
    · rw [MeasureIntegralNs6.eq_zero_of_alg_hom_lem_10 hτ' h2, MeasureIntegralNs6.eq_zero_of_alg_hom_lem_10 hτ' h2]
  · intro i
    rw [MeasureIntegralNs6.eq_of_alg_hom_lem_42 hσ, MeasureIntegralNs6.eq_of_alg_hom_lem_42 hσ, MeasureIntegralNs6.aux_le_lem_1900,
      MeasureIntegralNs6.aux_le_lem_1900, if_pos (le_refl n), if_neg hn1]
    refine ⟨rfl, Nat.zero_le _, ?_, fun aux_sym_8036 => ?_⟩
    · split_ifs <;> omega
    · by_cases hi : iA ≤ i ∧ i < aux_sym_6470
      · exact ⟨MeasureIntegralNs6.aux_le_lem_1574 g hi.1, MeasureIntegralNs6.aux_le_lem_1574 g hi.2⟩
      · rw [if_neg hi] at aux_sym_8036
        exact absurd rfl aux_sym_8036

theorem ne_of_alg_hom_lem_4 (g : aux_sym_6503) {σ : L ≃ₐ[ℚ] L} (hσ : σ ≠ 1) (n iA aux_sym_6470 iL : ℕ) (S : AuxNs38 g)
    (hS0 : ∀ i, iA ≤ i → S.f i = 0) {r : ℕ} (hr : r < n) :
    (∀ τ', τ' ≠ σ → aux_sym_1233 g σ n iA aux_sym_6470 iL S (n + 2 + r) τ' = aux_sym_1233 g σ n iA aux_sym_6470 iL S (n + 1 + r) τ') ∧
      auxDef_487 (aux_sym_1233 g σ n iA aux_sym_6470 iL S (n + 1 + r) σ) (aux_sym_1233 g σ n iA aux_sym_6470 iL S (n + 2 + r) σ)
        (expDef_47 g iL) (expDef_47 g iA) := by
  have h1 : ¬ n + 1 + r ≤ n := by omega
  have h2 : ¬ n + 2 + r ≤ n := by omega
  refine ⟨fun τ' hτ' => MeasureIntegralNs6.aux_eq_lem_8262 rfl (funext fun i => ?_), ?_⟩
  · by_cases h3 : τ' = 1
    · rw [h3, MeasureIntegralNs6.eq_of_alg_hom_lem_42 hσ, MeasureIntegralNs6.eq_of_alg_hom_lem_42 hσ, MeasureIntegralNs6.aux_le_lem_1900,
        MeasureIntegralNs6.aux_le_lem_1900, if_neg h1, if_neg h2]
    · rw [MeasureIntegralNs6.eq_zero_of_alg_hom_lem_10 h3 hτ', MeasureIntegralNs6.eq_zero_of_alg_hom_lem_10 h3 hτ']
  · intro i
    rw [MeasureIntegralNs6.eq_of_alg_hom_lem_99 hσ, MeasureIntegralNs6.eq_of_alg_hom_lem_99 hσ]
    unfold auxDef_6477
    rw [if_neg h1, if_neg h2]
    refine ⟨rfl, ?_, ?_, fun aux_sym_8036 => ?_⟩
    · split_ifs <;> omega
    · split_ifs <;> omega
    · by_cases hi : i < iL
      · rw [if_pos hi, if_pos hi] at aux_sym_8036
        exact absurd rfl aux_sym_8036
      · rw [if_neg hi, if_neg hi] at aux_sym_8036
        have h_step_2835 : i < iA := by
          by_contra hc
          have := hS0 i (by omega)
          omega
        exact ⟨MeasureIntegralNs6.aux_le_lem_1574 g (by omega), MeasureIntegralNs6.aux_le_lem_1574 g h_step_2835⟩

theorem eq_zero_of_alg_hom_lem_19 (g : aux_sym_6503) {σ : L ≃ₐ[ℚ] L} (hσ : σ ≠ 1) (n iA aux_sym_6470 iL : ℕ) (S : AuxNs38 g)
    (hS : ∀ i, S.f i ≤ n) (j i : ℕ) :
    (aux_sym_1233 g σ n iA aux_sym_6470 iL S j σ).f i ≤ n ∧ (aux_sym_1233 g σ n iA aux_sym_6470 iL S j 1).f i ≤ 1 ∧
      ∀ τ', τ' ≠ 1 → τ' ≠ σ → (aux_sym_1233 g σ n iA aux_sym_6470 iL S j τ').f i = 0 := by
  rw [MeasureIntegralNs6.eq_of_alg_hom_lem_99 hσ, MeasureIntegralNs6.eq_of_alg_hom_lem_42 hσ, MeasureIntegralNs6.aux_le_lem_1900]
  refine ⟨?_, ?_, fun τ' h1 h2 => MeasureIntegralNs6.eq_zero_of_alg_hom_lem_10 h1 h2⟩
  · have := hS i
    unfold auxDef_6477
    split_ifs <;> omega
  · split_ifs <;> omega

theorem aux_le_lem_7585 (g : aux_sym_6503) (iA P : ℕ) (hP : 4 ≤ P) :
    4 * expDef_47 g iA / P ≤ expDef_47 g (aux_sym_8334 g iA P) ∧
      (0 < aux_sym_8334 g iA P → expDef_47 g (aux_sym_8334 g iA P) ≤ 5 * expDef_47 g iA / P) := by
  have hβ := g.fld_2271
  have hη := g.fld_2681
  have hP0 : (0 : ℝ) < P := by exact_mod_cast (show 0 < P by omega)
  have h_step_20804 : (4 : ℝ) ≤ P := by exact_mod_cast hP
  have h_step_17208 : (0 : ℝ) < (P : ℝ) / 4 := by positivity
  have aux_sym_5417 : 0 ≤ Real.log ((P : ℝ) / 4) :=
    Real.log_nonneg (by rw [le_div_iff₀ (by norm_num)]; linarith)
  have hy0 : 0 ≤ Real.log ((P : ℝ) / 4) / g.η := div_nonneg aux_sym_5417 hη.le
  unfold aux_sym_8334 expDef_47
  set k := ⌊Real.log ((P : ℝ) / 4) / g.η⌋₊ with hk
  have aux_sym_6640 : (k : ℝ) * g.η ≤ Real.log ((P : ℝ) / 4) := (le_div_iff₀ hη).mp (Nat.floor_le hy0)
  have aux_sym_969 : Real.log ((P : ℝ) / 4) < ((k : ℝ) + 1) * g.η :=
    (div_lt_iff₀ hη).mp (Nat.lt_floor_add_one _)
  have hX1 : Real.exp ((k : ℝ) * g.η) ≤ (P : ℝ) / 4 :=
    (Real.exp_le_exp.mpr aux_sym_6640).trans (Real.exp_log h_step_17208).le
  have hX2 : (P : ℝ) / 4 < Real.exp ((k : ℝ) * g.η) * Real.exp g.η := by
    calc (P : ℝ) / 4 = Real.exp (Real.log ((P : ℝ) / 4)) := (Real.exp_log h_step_17208).symm
      _ < Real.exp (((k : ℝ) + 1) * g.η) := Real.exp_lt_exp.mpr aux_sym_969
      _ = Real.exp ((k : ℝ) * g.η) * Real.exp g.η := by rw [← Real.exp_add]; congr 1; ring
  have he : Real.exp g.η ≤ 5 / 4 := (exp_le_lem_250 g).trans (by norm_num)
  have h_step_24650 := Real.exp_pos ((k : ℝ) * g.η)
  have hE := Real.exp_pos ((iA : ℝ) * g.η)
  have h_step_31046 : 0 ≤ g.β * Real.exp ((iA : ℝ) * g.η) := (mul_pos hβ hE).le
  by_cases hki : k ≤ iA
  · have hc : ((iA - k : ℕ) : ℝ) = (iA : ℝ) - k := Nat.cast_sub hki
    have hsplit : Real.exp (((iA - k : ℕ) : ℝ) * g.η) =
        Real.exp ((iA : ℝ) * g.η) * Real.exp (-((k : ℝ) * g.η)) := by
      rw [hc, ← Real.exp_add]; congr 1; ring
    have aux_sym_1266 : 4 / (P : ℝ) ≤ Real.exp (-((k : ℝ) * g.η)) := by
      rw [Real.exp_neg, div_le_iff₀ hP0, inv_mul_eq_div, le_div_iff₀ h_step_24650]
      linarith
    have hZ2 : Real.exp (-((k : ℝ) * g.η)) ≤ 5 / (P : ℝ) := by
      rw [Real.exp_neg, le_div_iff₀ hP0, inv_mul_eq_div, div_le_iff₀ h_step_24650]
      linarith [mul_le_mul_of_nonneg_left he h_step_24650.le]
    rw [hsplit]
    refine ⟨?_, fun _ => ?_⟩
    · calc 4 * (g.β * Real.exp ((iA : ℝ) * g.η)) / P = (g.β * Real.exp ((iA : ℝ) * g.η)) * (4 / P) := by
            ring
        _ ≤ (g.β * Real.exp ((iA : ℝ) * g.η)) * Real.exp (-((k : ℝ) * g.η)) :=
            mul_le_mul_of_nonneg_left aux_sym_1266 h_step_31046
        _ = g.β * (Real.exp ((iA : ℝ) * g.η) * Real.exp (-((k : ℝ) * g.η))) := by ring
    · calc g.β * (Real.exp ((iA : ℝ) * g.η) * Real.exp (-((k : ℝ) * g.η)))
            = (g.β * Real.exp ((iA : ℝ) * g.η)) * Real.exp (-((k : ℝ) * g.η)) := by ring
        _ ≤ (g.β * Real.exp ((iA : ℝ) * g.η)) * (5 / P) := mul_le_mul_of_nonneg_left hZ2 h_step_31046
        _ = 5 * (g.β * Real.exp ((iA : ℝ) * g.η)) / P := by ring
  · have h0 : iA - k = 0 := by omega
    rw [h0]
    refine ⟨?_, fun h => absurd h (lt_irrefl 0)⟩
    have aux_sym_4735 : Real.exp ((iA : ℝ) * g.η) ≤ (P : ℝ) / 4 :=
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : iA ≤ k)) hη.le)).trans hX1
    rw [Nat.cast_zero, zero_mul, Real.exp_zero, mul_one, div_le_iff₀ hP0]
    linarith [mul_le_mul_of_nonneg_left aux_sym_4735 hβ.le]

def logDef_10 (g : aux_sym_6503) (iA : ℕ) (Q : ℝ) : ℕ := iA + ⌊Real.log Q / g.η⌋₊ - 1

def nnrealDef_131 (g : aux_sym_6503) (iA : ℕ) (Q : ℝ) : ℕ → ℝ → ℝ≥0 := g.nnrealFinsetIndicatorDef_9 (iA + 1) (logDef_10 g iA Q)

theorem exp_log_ne_zero_lem_15 (g : aux_sym_6503) (iA : ℕ) {Q : ℝ} (hQ : 1 ≤ Q) :
    Real.log Q - 3 * g.η ≤ integralNnrealFinsetDef_3 1 (nnrealDef_131 g iA Q) ∧ AuxNs5949 1 (nnrealDef_131 g iA Q) ∧
      (∀ m μ, nnrealDef_131 g iA Q m μ ≤ 1) ∧
      (∀ m μ, nnrealDef_131 g iA Q m μ ≠ 0 → expDef_47 g (iA + 1) < μ ∧ μ ≤ expDef_47 g iA * Q * Real.exp (-g.η)) := by
  have hβ := g.fld_2271
  have hη := g.fld_2681
  have h_step_17208 : 0 < Q := lt_of_lt_of_le one_pos hQ
  have hx0 : 0 ≤ Real.log Q / g.η := div_nonneg (Real.log_nonneg hQ) hη.le
  set m := ⌊Real.log Q / g.η⌋₊ with hm
  have hm1 : (m : ℝ) * g.η ≤ Real.log Q := (le_div_iff₀ hη).mp (Nat.floor_le hx0)
  have aux_sym_3668 : Real.log Q < ((m : ℝ) + 1) * g.η := (div_lt_iff₀ hη).mp (Nat.lt_floor_add_one _)
  have htop : logDef_10 g iA Q = iA + m - 1 := rfl
  have hoff : ∀ j μ, j ≠ 0 → nnrealDef_131 g iA Q j μ = 0 := fun j μ hj => by
    simp [nnrealDef_131, aux_sym_6503.nnrealFinsetIndicatorDef_9, hj]
  have hemp : ¬ iA + 1 ≤ logDef_10 g iA Q → ∀ μ, nnrealDef_131 g iA Q 0 μ = 0 := fun hI μ => by
    have : Finset.Ico (iA + 1) (logDef_10 g iA Q) = ∅ := Finset.Ico_eq_empty_of_le (by omega)
    simp [nnrealDef_131, aux_sym_6503.nnrealFinsetIndicatorDef_9, this]
  have hcast : iA + 1 ≤ logDef_10 g iA Q → ((logDef_10 g iA Q : ℕ) : ℝ) + 1 = iA + m := fun hI => by
    have : logDef_10 g iA Q + 1 = iA + m := by rw [htop] at hI ⊢; omega
    exact_mod_cast this
  have h_step_22516 : ∀ j μ, nnrealDef_131 g iA Q j μ ≤ 1 := by
    intro j μ
    by_cases hj : j = 0
    · subst hj
      by_cases hI : iA + 1 ≤ logDef_10 g iA Q
      · rw [← NNReal.coe_le_coe, NNReal.coe_one, nnrealDef_131, AuxNs4418.exp_indicator_lem g hI]
        unfold Set.indicator
        split_ifs <;> norm_num
      · rw [hemp hI μ]; exact zero_le_one
    · rw [hoff j μ hj]; exact zero_le_one
  have hsupp : ∀ j μ, nnrealDef_131 g iA Q j μ ≠ 0 → iA + 1 ≤ logDef_10 g iA Q ∧
      μ ∈ Set.Ioc (g.β * Real.exp (((iA + 1 : ℕ) : ℝ) * g.η))
        (g.β * Real.exp ((logDef_10 g iA Q : ℝ) * g.η)) := by
    intro j μ h
    by_cases hj : j = 0
    · subst hj
      by_cases hI : iA + 1 ≤ logDef_10 g iA Q
      · refine ⟨hI, ?_⟩
        have h' : ((nnrealDef_131 g iA Q 0 μ : ℝ≥0) : ℝ) ≠ 0 := by exact_mod_cast h
        rw [nnrealDef_131, AuxNs4418.exp_indicator_lem g hI] at h'
        by_contra hc
        exact h' (by rw [Set.indicator_apply, if_neg hc])
      · exact absurd (hemp hI μ) h
    · exact absurd (hoff j μ hj) h
  have hst : AuxNs5949 1 (nnrealDef_131 g iA Q) := by
    unfold AuxNs5949
    refine ⟨fun j => AuxNs1094.measurable_lem_87 g _ _ j, ⟨1, h_step_22516⟩, fun j μ => ?_,
      fun j hj => funext fun μ => hoff j μ (by omega)⟩
    rw [hoff (j + 1) μ (Nat.succ_ne_zero j)]
    positivity
  refine ⟨?_, hst, h_step_22516, fun j μ h => ?_⟩
  · simp only [integralNnrealFinsetDef_3, Finset.sum_range_one]
    by_cases hI : iA + 1 ≤ logDef_10 g iA Q
    · have hc := hcast hI
      have h_step_54627 : 0 < g.β * Real.exp (((iA + 1 : ℕ) : ℝ) * g.η) := mul_pos hβ (Real.exp_pos _)
      have h_step_26770 : g.β * Real.exp (((iA + 1 : ℕ) : ℝ) * g.η) ≤
          g.β * Real.exp ((logDef_10 g iA Q : ℝ) * g.η) := MeasureIntegralNs6.aux_le_lem_1574 g hI
      have hsub : Set.Ioc (g.β * Real.exp (((iA + 1 : ℕ) : ℝ) * g.η))
          (g.β * Real.exp ((logDef_10 g iA Q : ℝ) * g.η)) ⊆ Set.Ioi 0 := fun μ hμ => lt_trans h_step_54627 hμ.1
      have h_step_55675 : ∀ μ : ℝ, ((nnrealDef_131 g iA Q 0 μ : ℝ≥0) : ℝ) / μ =
          (Set.Ioc (g.β * Real.exp (((iA + 1 : ℕ) : ℝ) * g.η))
            (g.β * Real.exp ((logDef_10 g iA Q : ℝ) * g.η))).indicator (fun μ => μ⁻¹) μ := fun μ => by
        rw [nnrealDef_131, AuxNs4418.exp_indicator_lem g hI]
        by_cases hμ : μ ∈ Set.Ioc (g.β * Real.exp (((iA + 1 : ℕ) : ℝ) * g.η))
            (g.β * Real.exp ((logDef_10 g iA Q : ℝ) * g.η))
        · simp only [Set.indicator_apply, if_pos hμ, one_div]
        · simp only [Set.indicator_apply, if_neg hμ, zero_div]
      simp_rw [h_step_55675]
      rw [MeasureTheory.integral_indicator measurableSet_Ioc,
        MeasureTheory.Measure.restrict_restrict measurableSet_Ioc, Set.inter_eq_left.mpr hsub,
        ← intervalIntegral.integral_of_le h_step_26770, integral_inv_of_pos h_step_54627 (h_step_54627.trans_le h_step_26770),
        mul_div_mul_left _ _ hβ.ne', ← Real.exp_sub, Real.log_exp]
      have e1 : (logDef_10 g iA Q : ℝ) * g.η - ((iA + 1 : ℕ) : ℝ) * g.η = (m : ℝ) * g.η - 2 * g.η := by
        push_cast
        rw [show (logDef_10 g iA Q : ℝ) = iA + m - 1 by linarith]
        ring
      have e2 : ((m : ℝ) + 1) * g.η = (m : ℝ) * g.η + g.η := by ring
      linarith
    · simp only [hemp hI, NNReal.coe_zero, zero_div, MeasureTheory.integral_zero]
      have aux_sym_1236 : m ≤ 1 := by rw [htop] at hI; omega
      have h_step_12318 : (m : ℝ) + 1 ≤ 2 := by
        have : (m : ℝ) ≤ 1 := by exact_mod_cast aux_sym_1236
        linarith
      have := mul_le_mul_of_nonneg_right h_step_12318 hη.le
      linarith
  · obtain ⟨hI, h1, h2⟩ := hsupp j μ h
    have hc := hcast hI
    refine ⟨h1, h2.trans ?_⟩
    have hR : expDef_47 g iA * Q * Real.exp (-g.η) = g.β * Real.exp ((iA : ℝ) * g.η + Real.log Q - g.η) := by
      unfold expDef_47
      rw [sub_eq_add_neg, Real.exp_add, Real.exp_add, Real.exp_log h_step_17208]
      ring
    rw [hR]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hβ.le
    have e1 : (logDef_10 g iA Q : ℝ) * g.η = ((iA : ℝ) + m) * g.η - g.η := by rw [← hc]; ring
    have e2 : ((iA : ℝ) + m) * g.η = (iA : ℝ) * g.η + (m : ℝ) * g.η := by ring
    linarith

end aux_sym_9833.Field.AuxNs305.AuxNs6869

