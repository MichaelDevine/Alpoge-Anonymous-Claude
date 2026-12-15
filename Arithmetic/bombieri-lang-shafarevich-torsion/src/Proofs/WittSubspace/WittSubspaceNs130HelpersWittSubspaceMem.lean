import Proofs.WittSubspace.WittSubspaceNs130Data2

noncomputable section
namespace Arithmetic2.FixedDegree.WittSubspaceNs130
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs42

section Helpers

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {ι : Type}

theorem witt_subspace_mem_of_prime_lem_20 : (1 : MatrixLinearNs166 K n ι) ∈ IsSubmoduleAbsLePred p (fun _ : ι => n) K 1 0 := by
  simpa using abs_mem_lem_232 (p := p) (zero_mem (IsSubmoduleAbsLePred p (fun _ : ι => n) K 1 0)) 0

def wittSubspaceDef_756 (d : MatrixLinearNs166 K n ι) (hd : d ≠ 0) (lam : ℝ) : WittJetPolynomials.FilteredRingGrading (FractionRing (MatrixLinearNs166 K n ι)) where
  F x :=
    { carrier := {y | ∃ B ∈ IsSubmoduleAbsLePred p (fun _ : ι => n) K 1 (lam * x),
        algebraMap _ (FractionRing (MatrixLinearNs166 K n ι)) d ^ x * y = algebraMap _ _ B}
      zero_mem' := ⟨0, zero_mem _, by simp⟩
      add_mem' := by
        rintro a b ⟨B, hB, h⟩ ⟨B', hB', h'⟩
        exact ⟨B + B', add_mem hB hB', by rw [mul_add, h, h', map_add]⟩
      neg_mem' := by
        rintro a ⟨B, hB, h⟩
        exact ⟨-B, neg_mem hB, by rw [mul_neg, h, map_neg]⟩ }
  one := ⟨1, by simpa using witt_subspace_mem_of_prime_lem_20 (p := p) (K := K) (n := n) (ι := ι), by simp⟩
  mul := by
    rintro x x' a b ⟨B, hB, h⟩ ⟨B', hB', h'⟩
    have hd' : algebraMap _ (FractionRing (MatrixLinearNs166 K n ι)) d ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 hd
    refine ⟨B * B', ?_, ?_⟩
    · have := witt_subspace_mem_lem_190 hB hB'
      rw [show lam * ((x + x' : ℤ) : ℝ) = lam * x + lam * x' by push_cast; ring]
      exact this
    · rw [zpow_add₀ hd', map_mul, ← h, ← h']
      ring

theorem mono_prop_lem_4 (d : MatrixLinearNs166 K n ι) (hd : d ≠ 0) {lam : ℝ}
    (hdl : d ∈ IsSubmoduleAbsLePred p (fun _ : ι => n) K 1 lam) : Monotone (wittSubspaceDef_756 (p := p) d hd lam).F := by
  intro x x' hxx' y ⟨B, hB, h⟩
  have hd' : algebraMap _ (FractionRing (MatrixLinearNs166 K n ι)) d ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 hd
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, x' = x + k := ⟨(x' - x).toNat, by omega⟩
  refine ⟨d ^ k * B, ?_, ?_⟩
  · have := witt_subspace_mem_lem_190 (abs_mem_lem_232 hdl k) hB
    rw [show lam * ((x + k : ℤ) : ℝ) = k * lam + lam * x by push_cast; ring]
    exact this
  · rw [zpow_add₀ hd', zpow_natCast, map_mul, map_pow, ← h]
    ring

end Helpers

theorem witt_subspace_prop_of_prime_lem (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) :
    WittCoeffStruct p K n := by
  intro ι c CoreArithmeticNs1746 hn hD0 h_step_hyp_43102 E hE j hj
  have : CharP (FractionRing (MatrixLinearNs166 K n ι)) p :=
    charP_of_injective_algebraMap (algebraMap K (FractionRing (MatrixLinearNs166 K n ι))).injective p
  set d : FractionRing (MatrixLinearNs166 K n ι) := algebraMap _ _ (CoreArithmeticNs1746.coeff 0) with h_abs_hyp_130
  have hd : d ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 hD0
  set lam : ℝ := c * p / p ^ n with h_step_hyp_62112
  have h_step_hyp_40776 : ∀ i < n, CoreArithmeticNs1746.coeff i ∈ IsSubmoduleAbsLePred p (fun _ : ι => n) K 1 (lam * p ^ i) := fun i hi => by
    have := h_step_hyp_43102 i hi
    rw [show c * (p : ℝ) ^ (i + 1) / p ^ n = lam * p ^ i by rw [h_step_hyp_62112, pow_succ]; ring] at this
    exact this
  have hc0 : CoreArithmeticNs1746.coeff 0 ∈ IsSubmoduleAbsLePred p (fun _ : ι => n) K 1 lam := by simpa using h_step_hyp_40776 0 hn
  have hm := mono_prop_lem_4 (p := p) (CoreArithmeticNs1746.coeff 0) hD0 hc0
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  set X : WittVector p (FractionRing (MatrixLinearNs166 K (m + 1) ι)) :=
    WittVector.teichmuller p d⁻¹ * WittVector.map (algebraMap _ _) CoreArithmeticNs1746 with h_step_hyp_37742
  have h_card_eq_hyp_30 : ∀ i, X.coeff i = d⁻¹ ^ p ^ i * algebraMap _ _ (CoreArithmeticNs1746.coeff i) := fun i => by
    rw [h_step_hyp_37742, WittJetPolynomials.witt_teichmuller_coeff_eq_lem_30, WittVector.map_coeff]
  have h_step_hyp_61424 : X.coeff 0 = 1 := by rw [h_card_eq_hyp_30, pow_zero, pow_one, ← h_abs_hyp_130, inv_mul_cancel₀ hd]
  have hXR : WittJetPolynomials.WittSubspaceNs982 (wittSubspaceDef_756 (p := p) (CoreArithmeticNs1746.coeff 0) hD0 lam) 0 m X := by
    intro i hi
    rcases i with _ | k
    · refine ⟨1, by simpa using witt_subspace_mem_of_prime_lem_20 (p := p) (K := K) (n := m + 1) (ι := ι), ?_⟩
      rw [h_step_hyp_61424]; simp
    · refine ⟨CoreArithmeticNs1746.coeff 0 ^ (k * p ^ (k + 1)) * CoreArithmeticNs1746.coeff (k + 1), ?_, ?_⟩
      · have := witt_subspace_mem_lem_190 (abs_mem_lem_232 hc0 (k * p ^ (k + 1))) (h_step_hyp_40776 (k + 1) (by omega))
        rw [show lam * (((0 : ℤ) + ((k + 1 : ℕ) : ℤ)) * (p : ℤ) ^ (k + 1) : ℤ) =
          ((k * p ^ (k + 1) : ℕ) : ℝ) * lam + lam * (p : ℝ) ^ (k + 1) by push_cast; ring]
        exact this
      · rw [show ((0 : ℤ) + ((k + 1 : ℕ) : ℤ)) * (p : ℤ) ^ (k + 1) =
          ((k * p ^ (k + 1) + p ^ (k + 1) : ℕ) : ℤ) by push_cast; ring, zpow_natCast, h_card_eq_hyp_30,
          ← h_abs_hyp_130, map_mul, map_pow, ← h_abs_hyp_130, pow_add]
        rw [show d ^ (k * p ^ (k + 1)) * d ^ p ^ (k + 1) * (d⁻¹ ^ p ^ (k + 1) *
            algebraMap _ _ (CoreArithmeticNs1746.coeff (k + 1))) = d ^ (k * p ^ (k + 1)) * (d * d⁻¹) ^ p ^ (k + 1) *
            algebraMap _ _ (CoreArithmeticNs1746.coeff (k + 1)) by ring, mul_inv_cancel₀ hd, one_pow, mul_one]
  have hY := (WittJetPolynomials.WittSubspaceNs982.pow hm hXR (p ^ m - 1)).toI hm
  have h_step_hyp_42726 : E * X = WittVector.teichmuller p d⁻¹ := by
    rw [h_step_hyp_37742, mul_comm E, mul_assoc, hE, mul_one]
  have matrix_linear_mem_lem_1702 : WittVector.truncate (m + 1) E =
      WittVector.truncate (m + 1) (WittVector.teichmuller p d⁻¹ * X ^ (p ^ m - 1)) := by
    have h1 := WittJetPolynomials.witt_eq_of_coeff_lem_6 (m := m) h_step_hyp_61424
    have hp : p ^ m - 1 + 1 = p ^ m :=
      Nat.sub_add_cancel (Nat.one_le_pow _ _ (Fact.out : p.Prime).pos)
    calc WittVector.truncate (m + 1) E
        = WittVector.truncate (m + 1) E * WittVector.truncate (m + 1) (X ^ p ^ m) := by
          rw [h1, mul_one]
      _ = WittVector.truncate (m + 1) (E * X ^ p ^ m) := by rw [map_mul]
      _ = _ := by
        have h_le_hyp_15196 : X ^ p ^ m = X * X ^ (p ^ m - 1) := by rw [← pow_succ', hp]
        rw [h_le_hyp_15196, ← mul_assoc, h_step_hyp_42726]
  have h_coeff_hyp_8 : E.coeff j = d⁻¹ ^ p ^ j * (X ^ (p ^ m - 1)).coeff j := by
    have := congrArg (TruncatedWittVector.coeff ⟨j, hj⟩) matrix_linear_mem_lem_1702
    rw [WittVector.coeff_truncate, WittVector.coeff_truncate, WittJetPolynomials.witt_teichmuller_coeff_eq_lem_30] at this
    exact this
  obtain ⟨B, hB, h_eq_hyp_9552⟩ := hY j (by omega)
  refine ⟨B, ?_, ?_⟩
  · refine supp_iff_lem_50.2 fun a ha => (supp_iff_lem_50.1 hB a ha).trans ?_
    rw [h_step_hyp_62112]
    push_cast
    have hpj : (0 : ℝ) ≤ c * (p : ℝ) ^ (j + 1) / p ^ (m + 1) := by positivity
    have : c * (p : ℝ) / p ^ (m + 1) * (((0 : ℝ) + m) * (p : ℝ) ^ j) =
        m * (c * (p : ℝ) ^ (j + 1) / p ^ (m + 1)) := by rw [pow_succ (p : ℝ) j]; ring
    rw [this, show ((m : ℝ) + 1) * c * (p : ℝ) ^ (j + 1) / p ^ (m + 1) =
      ((m : ℝ) + 1) * (c * (p : ℝ) ^ (j + 1) / p ^ (m + 1)) by ring]
    nlinarith
  · rw [h_coeff_hyp_8, ← h_eq_hyp_9552, map_pow, ← h_abs_hyp_130,
      show ((0 : ℤ) + (m : ℤ)) * (p : ℤ) ^ j = ((m * p ^ j : ℕ) : ℤ) by push_cast; ring,
      zpow_natCast,
      show (m + 1) * p ^ j = m * p ^ j + p ^ j by ring, pow_add]
    rw [show d ^ (m * p ^ j) * d ^ p ^ j * (d⁻¹ ^ p ^ j * (X ^ (p ^ m - 1)).coeff j) =
      d ^ (m * p ^ j) * (d * d⁻¹) ^ p ^ j * (X ^ (p ^ m - 1)).coeff j by ring, mul_inv_cancel₀ hd,
      one_pow, mul_one]

end Arithmetic2.FixedDegree.WittSubspaceNs130
