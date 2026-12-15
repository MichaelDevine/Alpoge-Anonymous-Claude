module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGalois1158
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart30

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def artinGaloisDef_1616 (p : CoreArithmeticNs226 L) : ℝ := (artinGaloisDef_310 p : ℝ) ^ (artinGaloisDef_1386 p - 1)

structure ArtinGaloisNs1510 (w : CombinatoricsGraphNs232 L) (c₂ cF : ℕ) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422) (val_fld_3224 : ℝ) (σ : L ≃ₐ[ℚ] L) (p : CoreArithmeticNs226 L)
    (κ : Type) [Fintype κ] [DecidableEq κ] where
  exp_eventually_lem_18 : w.ArtinGaloisNs1530 c₂ sc g
  prop_fld_862 : c₂ ≤ cF
  T_eq : sc.T = val_fld_3224 ^ 30
  prop_fld_1224 : 100 ≤ val_fld_3224
  eta : val_fld_3224⁻¹ ≤ g.η
  artin_galois_le_lem_1856 : w.artinGaloisDef_1328 ^ 10 ≤ val_fld_3224
  frob : ∀ a : 𝓞 L, p.1.ι (σ • a) = p.1.ι a ^ artinGaloisDef_310 p
  val_fld_6314 : w.artinGaloisDef_1328 < (artinGaloisDef_310 p : ℝ)
  abs_eq_zero_lem_264 : (artinGaloisDef_310 p : ℝ) ^ Fintype.card w.D ≤ val_fld_3224
  card : (Fintype.card κ : ℝ) ≤ val_fld_3224
  log_le_fld_44 : sc.n * Real.log sc.Y ≤ val_fld_3224
  iA : κ → ℕ
  prop_fld_1274 : ∀ α, logDef_6 g (iA α) (artinGaloisDef_1616 p) ≤ g.K
  exp_fld_2 : ∀ α, g.β * Real.exp (iA α * g.η) ≤ g.β * val_fld_3224
  prop_fld_1632 : CoreArithmeticNs3364
  val_fld_6466 : prop_fld_1632.ω = sc.ω ∧ prop_fld_1632.n = sc.n ∧ prop_fld_1632.Y = sc.Y ∧ prop_fld_1632.T = sc.T ∧ prop_fld_1632.τ = sc.τ
  U : w.ArtinGaloisNs2060 prop_fld_1632 σ κ (fun α => IsLogExpNeZeroPred g (iA α) (artinGaloisDef_1616 p)) g.β cF
  good : U.CoreArithmeticNs3170 sc (sc.T ^ 5)⁻¹
  Γ : ℕ
  prop_fld_772 : ∃ k : ℕ, Γ = artinGaloisDef_310 p ^ k
  val_fld_6442 : (g.β * val_fld_3224) ^ 3 ≤ (Γ : ℝ)
  val_fld_2364 : (Γ : ℝ) ≤ (g.β * val_fld_3224) ^ 4

variable {w : CombinatoricsGraphNs232 L} {c₂ cF : ℕ} {sc : CoreArithmeticNs3364} {g : CoreArithmeticNs2422} {val_fld_3224 : ℝ} {σ : L ≃ₐ[ℚ] L} {p : CoreArithmeticNs226 L} {κ : Type}
  [Fintype κ] [DecidableEq κ]

def ArtinGaloisNs1510.SchemesCurvesNs40 (K : ArtinGaloisNs1510 w c₂ cF sc g val_fld_3224 σ p κ) (N : ℕ) : Prop :=
  N ≠ 0 ∧ K.Γ ^ 2 ∣ N ∧ K.prop_fld_1632.Y ^ K.prop_fld_1632.n * (g.β * K.prop_fld_1632.T) ^ (cF : ℝ) * (K.Γ : ℝ) ^ 4 ≤ N ∧
    (Fintype.card w.D : ℝ) * Real.log N ≤ val_fld_3224

def ArtinGaloisNs1510.IsLogCardNeZeroPred2 (K : ArtinGaloisNs1510 w c₂ cF sc g val_fld_3224 σ p κ) (N : ℕ) : Prop :=
  N ≠ 0 ∧ K.prop_fld_1632.Y ^ K.prop_fld_1632.n * (g.β * K.prop_fld_1632.T) ^ (cF : ℝ) ≤ N ∧ (Fintype.card w.D : ℝ) * Real.log N ≤ val_fld_3224

theorem ArtinGaloisNs1510.artin_galois_eq_lem_3100 (K : ArtinGaloisNs1510 w c₂ cF sc g val_fld_3224 σ p κ) {N : ℕ} (h : K.SchemesCurvesNs40 N) : K.IsLogCardNeZeroPred2 N := by
  obtain ⟨val_fld_4070, hdvd, polynomial_rings_le_of_mvpoly_poly_lem_152, diff_on_diff_exists_lem_8⟩ := h
  refine ⟨val_fld_4070, ?_, diff_on_diff_exists_lem_8⟩
  have h_le_hyp_12266 : K.Γ ≠ 0 := by
    rintro hΓ
    rw [hΓ] at hdvd
    exact val_fld_4070 (by simpa using hdvd)
  have h_norm_hyp_6 : (1 : ℝ) ≤ (K.Γ : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h_le_hyp_12266
  have h_le_hyp_14500 : (1 : ℝ) ≤ (K.Γ : ℝ) ^ 4 := one_le_pow₀ h_norm_hyp_6
  have h_le_hyp_12796 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg _
  rcases le_or_gt (K.prop_fld_1632.Y ^ K.prop_fld_1632.n * (g.β * K.prop_fld_1632.T) ^ (cF : ℝ)) 0 with h0 | h0
  · exact h0.trans h_le_hyp_12796
  · exact (le_mul_of_one_le_right h0.le h_le_hyp_14500).trans polynomial_rings_le_of_mvpoly_poly_lem_152

theorem ArtinGaloisNs1510.artin_galois_prop_lem_2710 (K : ArtinGaloisNs1510 w c₂ cF sc g val_fld_3224 σ p κ) {N : κ → ℕ} (h : ∀ α, K.IsLogCardNeZeroPred2 (N α)) :
    K.U.ConvexMeasureNs1540 N := by
  intro α
  obtain ⟨val_fld_4070, polynomial_rings_le_of_mvpoly_poly_lem_152, diff_on_diff_exists_lem_8⟩ := h α
  refine ⟨val_fld_4070, polynomial_rings_le_of_mvpoly_poly_lem_152, ?_⟩
  have h1 : (1 : ℝ) ≤ val_fld_3224 := by linarith [K.prop_fld_1224]
  have h_le_hyp_10858 : val_fld_3224 ≤ val_fld_3224 ^ 30 := le_self_pow₀ h1 (by norm_num)
  rw [K.val_fld_6466.2.2.2.1, K.T_eq]
  linarith

def ArtinGaloisNs1510.IsArtinGaloisPropPred120 (K : ArtinGaloisNs1510 w c₂ cF sc g val_fld_3224 σ p κ) {ν : Type} (AlgebraicNumbers : ν → ℕ)
    (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) : Prop :=
  (∀ i, ConvexMeasureNs1910 sc.n (a i) ∧ g.CoreArithmeticNs2604 (a i) ∧ ∀ m μ, a i m μ ≤ 1) ∧ ∀ γ, K.IsLogCardNeZeroPred2 (AlgebraicNumbers γ)

theorem ArtinGaloisNs1510.artin_galois_prop_lem_2050 (K : ArtinGaloisNs1510 w c₂ cF sc g val_fld_3224 σ p κ) {N : κ → ℕ} (h : ∀ α, K.SchemesCurvesNs40 (N α)) :
    K.U.ConvexMeasureNs1540 N :=
  K.artin_galois_prop_lem_2710 fun α => K.artin_galois_eq_lem_3100 (h α)

end AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332
