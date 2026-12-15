import Mathlib
import Proofs.MatrixLinear.MatrixLinearNs272SumEqLin

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AbelianHeightsNs446.MatrixLinearNs1640.MatrixLinearNs272

open MvPowerSeries AbelianHeightsNs446.MatrixLinearNs1640 AbelianHeightsNs446.MatrixLinearNs1640.Z AbelianHeightsNs446.MatrixLinearNs1640.MatrixLinearNs1864 AbelianHeightsNs446.MatrixLinearNs1640.PolynomialRingsNs408

noncomputable section

def matrixLinearDef_1056 (i : Fin 4) (k : ℕ) : MatrixLinearNs2040 :=
  if k % 2 = 0 then convexMeasureDef_152 i ^ (k / 2) else convexMeasureDef_152 i ^ ((k - 3) / 2) * artinGaloisDef_864 i

def zmodZmodDef (J : Finset (Fin 4)) (K : ℕ) (n : ↥J → Fin (K + 1)) : MatrixLinearNs2040 := ∏ i : ↥J, matrixLinearDef_1056 i (n i)

theorem matrix_linear_eq_lem_11840 (J : Finset (Fin 4)) (K : ℕ) (a b : Fin 4 → ℕ) (h : IsSubmoduleEqZeroPred4 J K a b)
    (hb : ∀ i, b i ≤ 1) :
    prod_eq_lem_2 a b = zmodZmodDef J K (fun i => ⟨2 * a i + 3 * b i, Nat.lt_succ_of_le (h.2 i)⟩) := by
  rw [prod_eq_lem_2, zmodZmodDef, Finset.prod_coe_sort J (fun i => matrixLinearDef_1056 i (2 * a i + 3 * b i))]
  symm
  rw [Finset.prod_subset (Finset.subset_univ J)]
  · refine Finset.prod_congr rfl fun i _ => ?_
    rw [matrixLinearDef_1056]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (hb i) with h0 | h1
    · rw [h0]
      have : (2 * a i + 3 * 0) % 2 = 0 := by omega
      rw [if_pos this, show (2 * a i + 3 * 0) / 2 = a i by omega]
      simp
    · rw [h1]
      have : ¬ (2 * a i + 3 * 1) % 2 = 0 := by omega
      rw [if_neg this, show (2 * a i + 3 * 1 - 3) / 2 = a i by omega, pow_one]
  · intro i _ hi
    rw [(h.1 i hi).1, (h.1 i hi).2]
    simp [matrixLinearDef_1056]

theorem nat_deg_lt_lem_38 {l : ℂ} (Λ : AbelianHeightsNs22 l) (i : Fin 4) : (Λ.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 i).natDegree < 4 := by
  have := poly_separable_deg_eq_zero_lem (Λ.core_arithmetic_eq_lem_17920 i) (polynomial_rings_le_lem_2 l)
  rw [AbelianHeightsNs22.linear_recurrence_eq_zero_of_submodule_matrix_lem_4]
  omega

theorem reduce {l : ℂ} (Λ : AbelianHeightsNs22 l) (J : Finset (Fin 4)) (K : ℕ) {V : Type} [AddCommGroup V]
    [Module ℂ V] (Ψ : MatrixLinearNs2040 →ₗ[ℂ] V)
    (hΨ : ∀ q, ∀ i ∈ J, Ψ (q * (artinGaloisDef_864 i ^ 2 - Polynomial.aeval (convexMeasureDef_152 i) (Λ.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 i))) = 0) :
    ∀ a b, IsSubmoduleEqZeroPred4 J K a b → Ψ (prod_eq_lem_2 a b) ∈ Submodule.span ℂ (Set.range fun n => Ψ (zmodZmodDef J K n)) := by
  classical
  have main : ∀ N, ∀ a b, ∑ i, b i = N → IsSubmoduleEqZeroPred4 J K a b →
      Ψ (prod_eq_lem_2 a b) ∈ Submodule.span ℂ (Set.range fun n => Ψ (zmodZmodDef J K n)) := by
    intro N
    induction N using Nat.strong_induction_on with
    | _ N ih =>
      intro a b hN h
      by_cases hb : ∀ i, b i ≤ 1
      · rw [matrix_linear_eq_lem_11840 J K a b h hb]
        exact Submodule.subset_span ⟨_, rfl⟩
      · push Not at hb
        obtain ⟨i, hi⟩ := hb
        have h_step_hyp_1844 : i ∈ J := by
          by_contra hn
          have := (h.1 i hn).2
          omega
        set b' : Fin 4 → ℕ := Function.update b i (b i - 2) with hb'
        have h_ne_zero_hyp_1932 : b = b' + Pi.single i 2 := by
          funext j
          by_cases hj : j = i
          · subst hj
            simp [hb']
            omega
          · simp [hb', hj]
        have hsum : ∑ j, b j = ∑ j, b' j + 2 := by
          rw [h_ne_zero_hyp_1932]
          simp only [Pi.add_apply]
          rw [Finset.sum_add_distrib]
          simp
        have h_step_hyp_18768 : prod_eq_lem_2 a b = prod_eq_lem_2 a b' * artinGaloisDef_864 i ^ 2 := by
          rw [h_ne_zero_hyp_1932, show a = a + 0 by simp, matrix_linear_eq_lem_2398, ← Pi.single_zero i, matrix_linear_eq_lem_6184]
          simp
        have artin_galois_eq_lem_782 : ∀ k : ℕ, k ≤ 3 → Ψ (prod_eq_lem_2 (a + Pi.single i k) b') ∈
            Submodule.span ℂ (Set.range fun n => Ψ (zmodZmodDef J K n)) := by
          intro k hk
          refine ih (∑ j, b' j) (by omega) _ _ rfl ⟨fun j hj => ?_, fun j => ?_⟩
          · have hji : j ≠ i := fun e => hj (e ▸ h_step_hyp_1844)
            simp [hb', hji, (h.1 j hj).1, (h.1 j hj).2]
          · have := h.2 j
            by_cases hj : j = i
            · subst hj
              simp [hb']
              omega
            · simp [hb', hj]
              omega
        have h_mem_hyp_2010 := hΨ (prod_eq_lem_2 a b') i h_step_hyp_1844
        rw [mul_sub, map_sub, sub_eq_zero] at h_mem_hyp_2010
        rw [h_step_hyp_18768, h_mem_hyp_2010, Polynomial.aeval_eq_sum_range' (nat_deg_lt_lem_38 Λ i), Finset.mul_sum,
          map_sum]
        refine Submodule.sum_mem _ fun k hk => ?_
        have prop_fld_1940 : k ≤ 3 := by
          have := Finset.mem_range.mp hk
          omega
        rw [mul_smul_comm, map_smul]
        refine Submodule.smul_mem _ _ ?_
        have : prod_eq_lem_2 a b' * convexMeasureDef_152 i ^ k = prod_eq_lem_2 (a + Pi.single i k) b' := by
          rw [show b' = b' + 0 by simp, matrix_linear_eq_lem_2398, ← Pi.single_zero i, matrix_linear_eq_lem_6184]
          simp
        rw [this]
        exact artin_galois_eq_lem_782 k prop_fld_1940
  intro a b h
  exact main _ a b rfl h

theorem finrank_submodule_card_le_lem (J : Finset (Fin 4)) (K : ℕ) {V : Type} [AddCommGroup V] [Module ℂ V]
    (Ψ : MatrixLinearNs2040 →ₗ[ℂ] V) :
    Module.finrank ℂ (Submodule.span ℂ (Set.range fun n => Ψ (zmodZmodDef J K n))) ≤ (K + 1) ^ J.card := by
  have := finrank_range_le_card (R := ℂ) (fun n : ↥J → Fin (K + 1) => Ψ (zmodZmodDef J K n))
  rw [Set.finrank] at this
  simpa [Fintype.card_fun, Fintype.card_coe, Fintype.card_fin] using this

def IsMatrixLinearLtPred30 (σ T' k : ℕ) {m : ℕ} (j : Fin m) : ℕ := if (j : ℕ) < σ then k * T' else k

def matrixLinearDef_522 {m : ℕ} (a : Fin m → ℕ) (ν : (j : Fin m) → Fin (a j)) : Fin m →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun j => (ν j : ℕ)

theorem matrix_linear_eq_lem_8570 {m : ℕ} (a : Fin m → ℕ) (ν : (j : Fin m) → Fin (a j)) (j : Fin m) :
    matrixLinearDef_522 a ν j = ν j := rfl

theorem inj_le_lem_40 {m : ℕ} (a : Fin m → ℕ) : Function.Injective (matrixLinearDef_522 a) := by
  intro ν ν' h
  funext j
  exact Fin.ext (by rw [← matrix_linear_eq_lem_8570, ← matrix_linear_eq_lem_8570, h])

theorem matrix_linear_lt_lem_408 (σ T' k : ℕ) {m : ℕ} (hm : m ≤ 4) (hk : 1 ≤ k) (hT : 1 ≤ T')
    (ν : (j : Fin m) → Fin (IsMatrixLinearLtPred30 σ T' k j)) :
    Finsupp.weight (wt σ T') (matrixLinearDef_522 (IsMatrixLinearLtPred30 σ T' k) ν) < 4 * k * T' := by
  rw [witt_subspace_eq_of_sum_lem_14]
  have h_abs_hyp_36 : ∀ j : Fin m, matrixLinearDef_522 (IsMatrixLinearLtPred30 σ T' k) ν j * wt σ T' j ≤ k * T' - 1 := by
    intro j
    rw [matrix_linear_eq_lem_8570]
    have hν := (ν j).isLt
    unfold IsMatrixLinearLtPred30 at hν
    unfold wt
    split_ifs at hν ⊢ with h
    · omega
    · have : (ν j : ℕ) ≤ k - 1 := by omega
      calc (ν j : ℕ) * T' ≤ (k - 1) * T' := Nat.mul_le_mul_right _ this
        _ = k * T' - T' := by rw [Nat.sub_mul, one_mul]
        _ ≤ k * T' - 1 := by omega
  have hs := Finset.sum_le_card_nsmul Finset.univ _ _ (fun j _ => h_abs_hyp_36 j)
  rw [Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hs
  have h_mem_hyp_2636 : 1 ≤ k * T' := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  have : m * (k * T' - 1) ≤ 4 * (k * T' - 1) := Nat.mul_le_mul_right _ hm
  have e : 4 * k * T' = 4 * (k * T') := by ring
  rw [e]
  omega

theorem card_eq_lem_240 (σ T' k : ℕ) {m : ℕ} (hσ : σ ≤ m) :
    Fintype.card ((j : Fin m) → Fin (IsMatrixLinearLtPred30 σ T' k j)) = k ^ m * T' ^ σ := by
  rw [Fintype.card_pi]
  simp only [Fintype.card_fin]
  show ∏ i : Fin m, (if (i : ℕ) < σ then k * T' else k) = _
  rw [Fin.prod_univ_eq_prod_range (fun j => if j < σ then k * T' else k) m]
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hσ
  rw [Finset.prod_range_add]
  have h1 : ∏ x ∈ Finset.range σ, (if x < σ then k * T' else k) = (k * T') ^ σ := by
    rw [Finset.prod_congr rfl fun x hx => if_pos (Finset.mem_range.mp hx), Finset.prod_const,
      Finset.card_range]
  have h2 : ∏ x ∈ Finset.range r, (if σ + x < σ then k * T' else k) = k ^ r := by
    rw [Finset.prod_congr rfl fun x _ => if_neg (by omega), Finset.prod_const, Finset.card_range]
  rw [h1, h2, mul_pow, pow_add]
  ring

end

end AbelianHeightsNs446.MatrixLinearNs1640.MatrixLinearNs272
