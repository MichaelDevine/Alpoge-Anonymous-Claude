module
public import Proofs.PolynomialRings.PolynomialRingsNs14ArtinGalois40

@[expose] public section

namespace Arithmetic2.V.SharpForm.PolynomialRingsNs14

namespace CoreArithmeticNs2638

theorem core_arithmetic_le_lem_3234 {a A : ℕ} (hA : sumDef_256 a 3 ≤ A) : sumDef_256 a 1 + 3 ≤ A := by
  have hc : 1000 ≤ sumDef_256 a 1 := by
    unfold sumDef_256
    simp only [pow_one]
    omega
  have h3 : sumDef_256 a 3 = sumDef_256 a 1 ^ 3 := by
    unfold sumDef_256
    rw [pow_one]
  have h_step_hyp_36490 : sumDef_256 a 1 + 3 ≤ sumDef_256 a 1 ^ 3 := by
    rw [show sumDef_256 a 1 ^ 3 = sumDef_256 a 1 * sumDef_256 a 1 * sumDef_256 a 1 by ring]
    nlinarith [Nat.mul_le_mul hc hc]
  omega

theorem core_arithmetic_le_lem_3970 {a A L : ℕ} (hA : 1 ≤ A) :
    ∀ i, L ≤ artinGaloisDef_40 a A L i ∧ artinGaloisDef_40 a A L i ≤ artinGaloisDef_40 a A L (i + 1) := by
  intro i
  have step : ∀ j, artinGaloisDef_40 a A L j ≤ artinGaloisDef_40 a A L (j + 1) := by
    intro j
    show artinGaloisDef_40 a A L j ≤ A * (artinGaloisDef_40 a A L j + sumDef_256 a 1) + 2
    nlinarith
  refine ⟨?_, step i⟩
  induction i with
  | zero => exact le_rfl
  | succ i ih => exact ih.trans (step i)

theorem core_arithmetic_le_lem_3552 {a A L : ℕ} (hA : sumDef_256 a 3 ≤ A) (hL : 0 < L) :
    ∀ i, artinGaloisDef_40 a A L i + sumDef_256 a 1 ≤ A ^ (2 * i + 1) * L := by
  have h3 := core_arithmetic_le_lem_3234 hA
  intro i
  induction i with
  | zero =>
    show L + sumDef_256 a 1 ≤ A ^ (2 * 0 + 1) * L
    rw [show 2 * 0 + 1 = 1 from rfl, pow_one]
    nlinarith
  | succ i ih =>
    show A * (artinGaloisDef_40 a A L i + sumDef_256 a 1) + 2 + sumDef_256 a 1 ≤ A ^ (2 * (i + 1) + 1) * L
    have hB : 1 ≤ A ^ (2 * i + 2) * L :=
      Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (pow_ne_zero _ (by omega)) (by omega))
    have e1 : A * (A ^ (2 * i + 1) * L) = A ^ (2 * i + 2) * L := by ring
    have e2 : A ^ (2 * (i + 1) + 1) * L = A * (A ^ (2 * i + 2) * L) := by ring
    have hmul : A * (artinGaloisDef_40 a A L i + sumDef_256 a 1) ≤ A * (A ^ (2 * i + 1) * L) :=
      Nat.mul_le_mul_left A ih
    rw [e2]
    rw [e1] at hmul
    nlinarith

end CoreArithmeticNs2638

theorem core_arithmetic_le_lem_1038 : CoreArithmeticNs2638 := by
  intro a A L i hA hL
  have h1 : 1 ≤ A := by have := CoreArithmeticNs2638.core_arithmetic_le_lem_3234 hA; omega
  exact ⟨(CoreArithmeticNs2638.core_arithmetic_le_lem_3970 h1 i).1, (CoreArithmeticNs2638.core_arithmetic_le_lem_3970 h1 i).2, CoreArithmeticNs2638.core_arithmetic_le_lem_3552 hA hL i⟩

end Arithmetic2.V.SharpForm.PolynomialRingsNs14
