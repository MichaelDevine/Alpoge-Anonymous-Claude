module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGalois1616

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs760.ArtinGaloisNs2446
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem log_card_le_lem_144 {w : CombinatoricsGraphNs232 L} {c₂ cF : ℕ} {sc : CoreArithmeticNs3364} {g : CoreArithmeticNs2422} {val_fld_3224 : ℝ} {σ : L ≃ₐ[ℚ] L} {p : CoreArithmeticNs226 L}
    {κ : Type} [Fintype κ] [DecidableEq κ] (K : ArtinGaloisNs1510 w c₂ cF sc g val_fld_3224 σ p κ) :
    Real.log (Nat.card (𝓞 L ⧸ RingHom.ker p.1.ι)) ≤ val_fld_3224 := by
  classical
  have hd : Module.finrank ℤ (𝓞 L) = Fintype.card w.D := Module.finrank_eq_card_basis w.ω
  have hle : Ideal.span {((p.1.P : ℕ) : 𝓞 L)} ≤ RingHom.ker p.1.ι := by
    rw [Ideal.span_le, Set.singleton_subset_iff]
    exact prime_mem_lem_20 p.1.ι
  have hN : Ideal.absNorm (Ideal.span {((p.1.P : ℕ) : 𝓞 L)}) = (p.1.P : ℕ) ^ Fintype.card w.D := by
    have hcast : ((p.1.P : ℕ) : 𝓞 L) = algebraMap ℤ (𝓞 L) ((p.1.P : ℕ) : ℤ) := by simp
    rw [Ideal.absNorm_span_singleton, hcast, Algebra.norm_algebraMap, hd]
    simp [Int.natAbs_pow]
  have hcard : Nat.card (𝓞 L ⧸ RingHom.ker p.1.ι) ≤ (p.1.P : ℕ) ^ Fintype.card w.D := by
    have h1 := Ideal.absNorm_dvd_absNorm_of_le hle
    rw [hN] at h1
    have h2 := Nat.le_of_dvd (pow_pos p.1.P.2.pos _) h1
    rwa [Ideal.absNorm_apply, Submodule.cardQuot_apply] at h2
  have hT : (Nat.card (𝓞 L ⧸ RingHom.ker p.1.ι) : ℝ) ≤ val_fld_3224 :=
    calc (Nat.card (𝓞 L ⧸ RingHom.ker p.1.ι) : ℝ) ≤ (((p.1.P : ℕ) ^ Fintype.card w.D : ℕ) : ℝ) := by
          exact_mod_cast hcard
      _ = (artinGaloisDef_310 p : ℝ) ^ Fintype.card w.D := by push_cast; rfl
      _ ≤ val_fld_3224 := K.abs_eq_zero_lem_264
  exact (Real.log_le_self (Nat.cast_nonneg _)).trans hT

end AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs760.ArtinGaloisNs2446
