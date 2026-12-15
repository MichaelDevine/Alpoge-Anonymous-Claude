module
public import Proofs.CoreArithmetic.ArtinGaloisNs2200ArtinGaloisLt
public import Proofs.CombinatoricsGraph.ArtinGaloisNs2200ComplexAnalyticLt
public import Proofs.CoreArithmetic.FieldCardExists28
public import Proofs.ArtinGalois.FieldGaloisArtinGaloisEq
public import Proofs.ArtinGalois.QuantitativeConvexMeasureNs1206
public import Proofs.ConvexMeasure.MatrixLinearNs370DiscrMeasurableEqPart2
public import Proofs.ConvexMeasure.ConvexMeasureNs72ConvexMeasureLePart2
public import Proofs.ArtinGalois.ArtinGaloisNs66ArtinGaloisNs3010

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace ArtinDedekindLSeries.ArtinGaloisNs66.ArtinGaloisNs480
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 AnalyticZeroFree AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative AnalyticZeroFree.Field.CoreArithmeticNs3528 AnalyticZeroFree.Field.CoreArithmeticNs3528.ArtinGaloisNs2200 ArtinDedekindLSeries.ArtinGaloisNs66

namespace ArtinGaloisNs314

theorem artin_galois_eq_of_inj_lem_6 {σ ι D : Type} [Fintype σ] [DecidableEq σ] [Fintype ι] [DecidableEq ι] [Fintype D]
    [DecidableEq D] {m : ℕ} [NeZero m] {E : towerBound → ι → convexMeasureDef_696 D m} (hE : MatrixLinearNs1134 E) {f : σ → ι}
    (hf : Function.Injective f) : MatrixLinearNs1134 (fun o γ => E o (f γ)) := by
  classical
  let φ : (ι → convexMeasureDef_696 D m) →+ (σ → convexMeasureDef_696 D m) :=
    { toFun := fun x γ => x (f γ), map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hφ : Function.Surjective φ := fun y =>
    ⟨Function.extend f y 0, funext fun γ => hf.extend_apply y 0 γ⟩
  have h := hE.comp (convex_measure_prop_of_surj_lem_8 φ hφ)
  exact h

theorem artin_galois_le_lem_194 {d N m B Q u τ : ℝ} (hd : 0 ≤ d) (hN : 0 ≤ N) (hm : 0 ≤ m) (hQ : 0 < Q) (hu : 0 < u)
    (h_step_hyp_18422 : Q ≤ B) (h1 : 4 * N * d * m / Q ≤ τ / 8) (h2 : 8 * N * d / u ≤ τ) :
    d * (2 * N * m / B + N / u) ≤ τ / 4 := by
  have a1 : d * (2 * N * m / B) ≤ (4 * N * d * m / Q) / 2 := by
    rw [show d * (2 * N * m / B) = 2 * N * d * m / B by ring,
      show (4 * N * d * m / Q) / 2 = 2 * N * d * m / Q by ring]
    exact div_le_div_of_nonneg_left (by positivity) hQ h_step_hyp_18422
  have a2 : d * (N / u) = (8 * N * d / u) / 8 := by ring
  have h0 : 0 ≤ 8 * N * d / u := by positivity
  rw [mul_add]
  linarith

theorem artin_galois_le_lem_3084 {d N m B Q u τ : ℝ} (hd : 0 ≤ d) (hN : 1 ≤ N) (hm : 0 ≤ m) (hQ : 0 < Q) (hu : 0 < u)
    (h_step_hyp_18422 : Q ≤ B) (h1 : 4 * N * d * m / Q ≤ τ / 8) (h2 : 8 * N * d / u ≤ τ) :
    d * (2 * N * m / B + 2 * m / Q + N / u) ≤ τ / 4 := by
  have a1 : d * (2 * N * m / B) ≤ (4 * N * d * m / Q) / 2 := by
    rw [show d * (2 * N * m / B) = 2 * N * d * m / B by ring,
      show (4 * N * d * m / Q) / 2 = 2 * N * d * m / Q by ring]
    exact div_le_div_of_nonneg_left (by positivity) hQ h_step_hyp_18422
  have a3 : d * (2 * m / Q) ≤ (4 * N * d * m / Q) / 2 := by
    rw [show d * (2 * m / Q) = 2 * d * m / Q by ring,
      show (4 * N * d * m / Q) / 2 = 2 * N * d * m / Q by ring]
    apply div_le_div_of_nonneg_right _ hQ.le
    have : 0 ≤ d * m := mul_nonneg hd hm
    nlinarith
  have a2 : d * (N / u) = (8 * N * d / u) / 8 := by ring
  have h0 : 0 ≤ 8 * N * d / u := by have : (0 : ℝ) ≤ N := by linarith
                                    positivity
  rw [mul_add, mul_add]
  linarith

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
  {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ} (G : CoreArithmeticNs3528 b c)

theorem artin_galois_le_lem_1060 : (G.PolynomialRingsNs134 : ℝ) ≤ G.B₀ := by
  have h1 : (1 : ℝ) ≤ c ^ 4 := one_le_pow₀ G.law.one_le
  have h2 : (1 : ℝ) ≤ G.val_fld_1494 := G.prop_fld_2388
  have hq : (0 : ℝ) ≤ G.PolynomialRingsNs134 := Nat.cast_nonneg _
  calc (G.PolynomialRingsNs134 : ℝ) = 1 * 1 * G.PolynomialRingsNs134 := by ring
    _ ≤ c ^ 4 * G.val_fld_1494 * G.PolynomialRingsNs134 := by gcongr
    _ ≤ G.B₀ := G.prop_fld_1816

def absDef_270 {k : ℕ} (hk : k < G.n) (γ : Fin k ⊕ Fin (G.n - k)) : Fin (G.n + 1) :=
  ⟨IsArtinGaloisLtPred2 G k γ, by
    rcases γ with a | j
    · have := a.2
      simp only [IsArtinGaloisLtPred2, Sum.elim_inl]
      omega
    · have := j.2
      simp only [IsArtinGaloisLtPred2, Sum.elim_inr]
      omega⟩

theorem inj_eq_lem_36 {k : ℕ} (hk : k < G.n) : Function.Injective (absDef_270 G hk) := by
  intro γ γ' h
  have h' : IsArtinGaloisLtPred2 G k γ = IsArtinGaloisLtPred2 G k γ' := congrArg Fin.val h
  rcases γ with a | j <;> rcases γ' with a' | j'
  · simp only [IsArtinGaloisLtPred2, Sum.elim_inl] at h'
    exact congrArg Sum.inl (Fin.ext h')
  · have := a.2
    simp only [IsArtinGaloisLtPred2, Sum.elim_inl, Sum.elim_inr] at h'
    omega
  · have := a'.2
    simp only [IsArtinGaloisLtPred2, Sum.elim_inl, Sum.elim_inr] at h'
    omega
  · simp only [IsArtinGaloisLtPred2, Sum.elim_inr] at h'
    exact congrArg Sum.inr (Fin.ext (by omega))

theorem abs_ne_lem_48 {k : ℕ} (hk : k < G.n) (γ : Fin k ⊕ Fin (G.n - k)) : ((absDef_270 G hk γ : Fin (G.n + 1)) : ℕ) ≠ k := by
  rcases γ with a | j
  · have := a.2
    simp only [absDef_270, IsArtinGaloisLtPred2, Sum.elim_inl]
    omega
  · simp only [absDef_270, IsArtinGaloisLtPred2, Sum.elim_inr]
    omega

end ArtinGaloisNs314

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : AnalyticZeroFree.Field.Quantitative.CombinatoricsGraphNs232 L} {G : CoreArithmeticNs3528 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) w.artinGaloisDef_1328}
  {c : ℕ} {sc : CoreArithmeticNs3364} {g : CoreArithmeticNs2422} {p₀ : CoreArithmeticNs226 L} {convexMeasureDef_462 : ℕ → (L ≃ₐ[ℚ] L)}

theorem zmod_eq_of_prime_lem_96 (hF : ArtinGaloisStruct632 w G c sc g p₀ convexMeasureDef_462) {k : ℕ} (hk : k < G.n) {P : Nat.Primes}
    (hP : P ∈ sc.ω.S) :
    ∃ E : (Fin k ⊕ Fin (G.n - k)) × (L ≃ₐ[ℚ] L) → towerBound → ZMod ((P : ℕ) ^ sc.n),
      w.IsPrimeZmodPropPred2 P sc.n (sc.τ / 4) E (fun γ => w.artinGaloisDef_1058 1 (absZmodDef_2 G k γ)) := by
  classical
  have hP' : P ∈ w.IsMultiplicativeSpectrumPoint := hF.exp_eventually_lem_18.2.2.1.2.1 hP
  haveI : NeZero ((P : ℕ) ^ sc.n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
  obtain ⟨E₀, h_step_hyp_40588, hpr⟩ := G.card_exists_lem_28 hk.le ((P : ℕ) ^ sc.n)
  have hU := ArtinGaloisNs314.artin_galois_eq_of_inj_lem_6 h_step_hyp_40588 (ArtinGaloisNs314.inj_eq_lem_36 G hk)
  have val_fld_5684 := artin_galois_eq_of_prime_zmod_lem_28 (w.prop_fld_1344 P hP') (w.prime_zmod_mem_fld P hP' sc.n) (w.matrix_linear_eq_of_mvpoly_poly_lem 1) hU
  refine ⟨fun p o => euclidMatrixSumDef (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (zmodZmodDef_198 (w.prime_zmod_mem_fld P hP' sc.n)) (E₀ o (ArtinGaloisNs314.absDef_270 G hk p.1)) p.2,
    ?_, ?_⟩
  · convert val_fld_5684
  · intro α τ'
    refine le_trans (PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs72.convex_measure_iff_lem_124 fun o ho => ⟨ArtinGaloisNs314.absDef_270 G hk α, ArtinGaloisNs314.abs_ne_lem_48 G hk α, fun heq => ho ?_⟩)
      (le_trans hpr ?_)
    · have h_step_hyp_18422 := ArtinGaloisNs314.artin_galois_le_lem_1060 G
      have h1 : 4 * ((G.n : ℝ) + 1) * (Fintype.card w.D : ℝ) * ((((P : ℕ) ^ sc.n : ℕ)) : ℝ) / (G.PolynomialRingsNs134 : ℝ) ≤
          sc.τ / 8 := by
        rw [show ((((P : ℕ) ^ sc.n : ℕ)) : ℝ) = ((P : ℕ) : ℝ) ^ sc.n from Nat.cast_pow _ _]
        exact hF.artin_galois_ne_lem_14 P hP
      have h2 := hF.card_le_fld_20
      have hQ : (0 : ℝ) < G.PolynomialRingsNs134 := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
      have hu : (0 : ℝ) < G.u := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
      exact ArtinGaloisNs314.artin_galois_le_lem_194 (by positivity) (by positivity) (by positivity) hQ hu h_step_hyp_18422 h1 h2
    · have hiv : w.artinGaloisDef_1058 1 (absZmodDef_2 G k α) o = G.IsCoreArithmeticLtPred26 k (IsArtinGaloisLtPred2 G k α) o := congrFun (combinatorics_graph_eq_lem_5984 G hk α) o
      show euclidMatrixSumDef (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (zmodZmodDef_198 (w.prime_zmod_mem_fld P hP' sc.n)) (E₀ o (ArtinGaloisNs314.absDef_270 G hk α)) τ' =
        w.matrix_linear_exists_lem_470 P sc.n (τ' • w.artinGaloisDef_1058 1 (absZmodDef_2 G k α) o)
      rw [heq, artin_galois_eq_of_zmod_lem_34, artin_galois_eq_of_zmod_lem_20, hiv]
      simp only [CombinatoricsGraphNs232.matrix_linear_exists_lem_470, dif_pos hP']
      rfl

theorem zmod_eq_of_prime_lem_76 (hF : ArtinGaloisStruct632 w G c sc g p₀ convexMeasureDef_462) {c₀ : ℤ} (hc : c₀ = 0 ∨ c₀ = 1) {k : ℕ}
    (hk : k < G.n) {P : Nat.Primes} (hP : P ∈ sc.ω.S) :
    ∃ E : (Fin k ⊕ Fin (G.n - k)) × (L ≃ₐ[ℚ] L) → towerBound → ZMod ((P : ℕ) ^ sc.n),
      w.IsPrimeZmodPropPred2 P sc.n (sc.τ / 4) E (fun γ => w.artinGaloisDef_1058 1 (absZmodDef_38 G c₀ k γ)) := by
  classical
  have hP' : P ∈ w.IsMultiplicativeSpectrumPoint := hF.exp_eventually_lem_18.2.2.1.2.1 hP
  haveI : NeZero ((P : ℕ) ^ sc.n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
  obtain ⟨E₀, h_step_hyp_40588, hpr⟩ := G.card_exists_lem_40 hc hk.le ((P : ℕ) ^ sc.n)
  have hU := ArtinGaloisNs314.artin_galois_eq_of_inj_lem_6 h_step_hyp_40588 (ArtinGaloisNs314.inj_eq_lem_36 G hk)
  have val_fld_5684 := artin_galois_eq_of_prime_zmod_lem_28 (w.prop_fld_1344 P hP') (w.prime_zmod_mem_fld P hP' sc.n) (w.matrix_linear_eq_of_mvpoly_poly_lem 1) hU
  refine ⟨fun p o => euclidMatrixSumDef (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (zmodZmodDef_198 (w.prime_zmod_mem_fld P hP' sc.n)) (E₀ o (ArtinGaloisNs314.absDef_270 G hk p.1)) p.2,
    ?_, ?_⟩
  · convert val_fld_5684
  · intro α τ'
    refine le_trans (PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs72.convex_measure_iff_lem_124 fun o ho => ⟨ArtinGaloisNs314.absDef_270 G hk α, ArtinGaloisNs314.abs_ne_lem_48 G hk α, fun heq => ho ?_⟩)
      (le_trans hpr ?_)
    · have h_step_hyp_18422 := ArtinGaloisNs314.artin_galois_le_lem_1060 G
      have h1 : 4 * ((G.n : ℝ) + 1) * (Fintype.card w.D : ℝ) * ((((P : ℕ) ^ sc.n : ℕ)) : ℝ) / (G.PolynomialRingsNs134 : ℝ) ≤
          sc.τ / 8 := by
        rw [show ((((P : ℕ) ^ sc.n : ℕ)) : ℝ) = ((P : ℕ) : ℝ) ^ sc.n from Nat.cast_pow _ _]
        exact hF.artin_galois_ne_lem_14 P hP
      have h2 := hF.card_le_fld_20
      have hQ : (0 : ℝ) < G.PolynomialRingsNs134 := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
      have hu : (0 : ℝ) < G.u := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
      have hN : (1 : ℝ) ≤ (G.n : ℝ) + 1 := by linarith [(Nat.cast_nonneg G.n : (0 : ℝ) ≤ G.n)]
      exact ArtinGaloisNs314.artin_galois_le_lem_3084 (by positivity) hN (by positivity) hQ hu h_step_hyp_18422 h1 h2
    · have hiv : w.artinGaloisDef_1058 1 (absZmodDef_38 G c₀ k α) o = G.IsCoreArithmeticLtPred8 c₀ k (IsArtinGaloisLtPred2 G k α) o :=
        congrFun (combinatorics_graph_eq_lem_5888 G hc hk α) o
      show euclidMatrixSumDef (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (zmodZmodDef_198 (w.prime_zmod_mem_fld P hP' sc.n)) (E₀ o (ArtinGaloisNs314.absDef_270 G hk α)) τ' =
        w.matrix_linear_exists_lem_470 P sc.n (τ' • w.artinGaloisDef_1058 1 (absZmodDef_38 G c₀ k α) o)
      rw [heq, artin_galois_eq_of_zmod_lem_34, artin_galois_eq_of_zmod_lem_20, hiv]
      simp only [CombinatoricsGraphNs232.matrix_linear_exists_lem_470, dif_pos hP']
      rfl

end ArtinDedekindLSeries.ArtinGaloisNs66.ArtinGaloisNs480
