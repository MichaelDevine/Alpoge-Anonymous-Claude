import Proofs.MatrixLinear.AllDegreesFormLawsIdealFinrankLog

open scoped ENNReal
noncomputable section
namespace Arithmetic2.AllDegreesForm
open PlacedTensorLiouville NumberField Module

variable {A : MatrixLinearNs110} {F : Type} [Field F] [NumberField F] {ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F)}
  {B : CoreArithmeticNs2482 A F}
namespace CoreArithmeticNs788

theorem core_arithmetic_le_of_matrix_prime_lem_6 (h : CoreArithmeticNs788 (ω := ω) B) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ]
    (t : Matrix κ ι (𝓞 F)) (X Y : (B.pl ℓ).T.toCoreArithmeticNs170.Sub ι) :
    (B.pl ℓ).T.rel (B.op ℓ t X) (B.op ℓ t Y) ≤ (B.pl ℓ).T.rel X Y := by
  set P := h.pow ℓ
  have hd : ((Fintype.card (Fin (finrank ℚ F)) : ℕ) : ℝ≥0∞) ≠ 0 := by
    simpa using (Module.finrank_pos (R := ℚ) (M := F)).ne'
  have key := P.rel (B.op ℓ t X) (B.op ℓ t Y)
  rw [h.e_op, h.e_op] at key
  have base := P.rel X Y
  have hle := (A.pl ℓ).T.convex_measure_le_of_mono_lem (lin_indep_eq_lem ω t) (P.e ι X) (P.e ι Y)
  rw [← key, ← base] at hle
  exact (ENNReal.mul_le_mul_iff_right hd (ENNReal.natCast_ne_top _)).1 hle

theorem core_arithmetic_eq_of_matrix_prime_lem_8 (h : CoreArithmeticNs788 (ω := ω) B) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ]
    (t : Matrix κ ι (𝓞 F)) (s : ℝ) {X : (B.pl ℓ).T.toCoreArithmeticNs170.Sub ι} (hX : X ∈ (B.pl ℓ).T.C ι) :
    B.op ℓ t ((B.pl ℓ).T.tensorPower s X) = (B.pl ℓ).T.tensorPower s (B.op ℓ t X) := by
  set P := h.pow ℓ
  apply (P.e κ).injective
  rw [h.e_op, P.tensorPower, P.tensorPower, h.e_op, ← CoreArithmeticNs1216.convex_measure_eq_of_matrix_lem_154 (t := lin_indep_eq_lem ω t) (hX := (P.mem X).1 hX)]

end CoreArithmeticNs788

end Arithmetic2.AllDegreesForm
