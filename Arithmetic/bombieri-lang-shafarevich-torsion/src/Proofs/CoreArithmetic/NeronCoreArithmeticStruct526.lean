module
public import Proofs.AbelianHeights.NeronSchemesCurvesNs466

@[expose] public section

noncomputable section
namespace Arithmetic2.AbelianHeights.Neron
open CoreArithmeticNs3868
open scoped Nat

structure CoreArithmeticStruct526 : Prop where
  matrix_linear_dvd_of_ideal_prime_lem : IsPrimeSpectrumValIffPred
  mvpoly_poly_exists_lem_94 : IsPrimeSpectrumExistsPred2
  form : IsAbelianHeightsEqPred334
  core_arithmetic_eq_lem_10388 : IsFinrankPrimeNeZeroPred
  cover : IsMvpolyPolyMatrixExistsPred124
  span : IsMvpolyPolyMatrixExistsPred152
  level : IsPrimeSpectrumFinrankMatrixExistsPred2
  val_fld_1238 : IsArtinGaloisEqPred686
  field : IsMatrixLtPred50
  model : IsCoeffExistsPred
  discriminant : IsArtinGaloisEqPred998
  relations : IsMatrixLtPred12

structure WittSubspaceNs1034 : Prop where
  schemes_curves_eq_of_scheme_lem_168 : SchemesCurvesNs466
  proper : IsAbelianHeightsExistsPred200
  localRing : SchemesCurvesNs94
  card_le_lem_860 : SchemesCurvesNs888
  core_arithmetic_eq_lem_14846 : IsAbelianHeightsEqPred858
  up : MatrixLinearNs1212
  discr_log_prime_le_lem : SchemesCurvesNs658
  core_arithmetic_prop_of_prime_lem_8 : MatrixLinearNs846
  taylor : ArtinGaloisNs258
  artin_galois_eq_of_prime_val_lem : ArtinGaloisNs1060
  val_fld_3144 : IsAbelianHeightsEqPred302
  degree : WittSubspaceIdealsNs
  down : CoreArithmeticNs2758
  derivAbsDef_16 : SchemesCurvesTransportNs
  theta : IsLogSqrtLtPred
  smooth : CoreArithmeticNs1430
  top : IsAbelianHeightsEqPred1072

theorem CoreArithmeticNs316.mono {M₀ : ℕ → ℕ} {C C' : ℕ → ℕ → ℝ} (h : CoreArithmeticNs316 M₀ C)
    (le : ∀ g M, C g M ≤ C' g M) : CoreArithmeticNs316 M₀ C' :=
  fun g => ⟨(h g).1, fun M hM hd τ hτ L _ _ i y hy hζ hr F _ _ ρ hρ m hm hc => by
  obtain ⟨L₁, _, _, a, H⟩ := (h g).2 M hM hd τ hτ L i y hy hζ hr F ρ hρ m hm hc
  refine ⟨L₁, _, ‹_›, a, fun L' K' _ _ _ _ _ b hb => ?_⟩
  obtain ⟨I, h₀, h₁, h₂⟩ := H L' K' b hb
  exact ⟨I, h₀, h₁, h₂.trans (by linarith [le g M])⟩⟩

theorem CoreArithmeticNs1160.mono {C C' : ℕ → ℕ → ℕ → ℕ} (h : CoreArithmeticNs1160 C) (le : ∀ g n d, C g n d ≤ C' g n d) :
    CoreArithmeticNs1160 C' := fun n K _ A hA S hS m hm => by
  obtain ⟨L₁, _, _, a, H⟩ := h n K A hA S hS m hm
  refine ⟨L₁, _, ‹_›, a, fun L' K' _ _ _ _ _ b hb => ?_⟩
  obtain ⟨I, h₀, h₁, h₂⟩ := H L' K' b hb
  exact ⟨I, h₀, h₁, h₂.trans (add_le_add le_rfl (Nat.cast_le.2 (le _ _ _)))⟩

theorem matrix_linear_prop_lem_2180 (K : CoreArithmeticStruct526) (S : WittSubspaceNs1034) {M₁ : ℕ → ℕ → ℕ} {C₁ : ℕ → ℕ → ℕ → ℕ → ℕ} (hθ : MatrixLinearNs2836.IsLogHeightDiscrFinrankLePred M₁ C₁)
    {L : ℕ → ℕ} {N δ : ℕ → ℕ → ℕ} {b : ℕ → ℕ → ℝ} (hI : IsArtinGaloisLtPred40 L N δ b)
    (hA : ∀ (g M : ℕ) (hM : 0 < M), L g ∣ M → IsMvpolyPolyMatrixExistsPred8 g M hM) {C₂ : ℕ → ℕ → ℕ}
    (hC : ∀ g M, Real.log (N g M * (δ g M)! ^ (6 * g) : ℕ) - Real.log ((2 * Real.pi) ^ g * √(b g M)) ≤ C₂ g M)
    {C : ℕ → ℕ → ℕ → ℕ} (le : ∀ g n d, schemesCurvesDef_788 M₁ (fun g => L g * L g) C₁ C₂ g n d ≤ C g n d) :
    IsFinrankEqPred22 ∧ CoreArithmeticNs1160 C ∧ IsSchemesCurvesExistsPred18 C :=
  have core_arithmetic_eq_lem_14846 := S.core_arithmetic_eq_lem_14846 S.schemes_curves_eq_of_scheme_lem_168 S.proper S.localRing S.card_le_lem_860
  have smooth := S.smooth S.down (S.derivAbsDef_16 K.cover K.span K.level K.field K.model S.down) K.val_fld_1238 K.field
    K.model K.discriminant K.relations _ _ _ _ hθ ((S.theta (S.val_fld_3144 K.matrix_linear_dvd_of_ideal_prime_lem K.mvpoly_poly_exists_lem_94 K.form S.discr_log_prime_le_lem S.up
      (S.core_arithmetic_prop_of_prime_lem_8 K.matrix_linear_dvd_of_ideal_prime_lem S.discr_log_prime_le_lem) (S.artin_galois_eq_of_prime_val_lem K.core_arithmetic_eq_lem_10388 (S.taylor S.discr_log_prime_le_lem))) S.degree S.down L L N δ b hI
        (fun g => (hI g).1) hA).mono hC)
  ⟨core_arithmetic_eq_lem_14846, smooth.mono le, S.top core_arithmetic_eq_lem_14846 _ (smooth.mono le)⟩

end Arithmetic2.AbelianHeights.Neron
