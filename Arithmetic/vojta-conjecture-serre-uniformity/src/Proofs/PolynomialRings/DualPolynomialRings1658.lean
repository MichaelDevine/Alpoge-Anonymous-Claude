module
public import Proofs.PolynomialRings.PolynomialRingsNs1842LogLe14
public import Proofs.MatrixLinear.AbelianHeightsNs390HelpersArtinGalois1890

@[expose] public section

noncomputable section
namespace Arithmetic2.PolynomialRingsNs1842.Dual
open AbcStatement NumberField Height MvPolynomial Module Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.V.MatrixLinearNs768 Arithmetic2.V.SchemeSetting Arithmetic2.CompleteVarieties
  Arithmetic2.PolynomialRingsNs264 Arithmetic2.DivisorialModels
open Arithmetic2.PolynomialRingsNs264.AbelianHeightsNs390 (matrixLinearDef_160 matrix_linear_eq_lem_13742 matrix_linear_eq_lem_6762 artin_galois_prop_lem_3028)

theorem polynomial_rings_prop_lem_1658 (hS : DivisorialModels.ConvexMeasureNs2232) {g : ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)}
    (hP : IsWittSubspaceLePred70 g P T) : IsPolynomialRingsLePred166 (g + 1) P T := by
  have hinj : Function.Injective T := fun i j h => hP.2.1.injective (congrArg P.x h)
  have hn : P.n ≤ P.M + 1 := by simpa using Fintype.card_le_of_injective T hinj
  have hM : P.M + 1 ≤ g + 1 := by have := hP.1; omega
  refine ⟨(hS P.K P.n (P.x ∘ T)).1 (g + 1) ⟨hP.2.1, by omega, P.M + 1, hM, P.x,
    fun b => artin_galois_prop_lem_3028 (Nat.le_succ g) (hP.2.2.1 b), P.adjoin_x⟩, by omega, hM⟩

theorem polynomial_rings_prop_lem_606 {m k : ℕ} {P : Pair} {b : Basis (Fin P.n) P.K (Derivation ℚ P.K P.K)}
    {δ f : P.K} (h_step_hyp_5298 : ∀ u : Fin P.n → P.K, P.matrixDetDef_90 u = (matrixLinearDef_160 P b).matrixDetDef_90 u * δ)
    (h : IsValExistsPred36 P m k f) : IsValExistsPred36 (matrixLinearDef_160 P b) m k (f / δ ^ m) := by
  intro O c hO hc
  obtain ⟨u, hu, hmem, hunit⟩ := h O c hO hc
  have matrix_eq_zero_lem_168 := h_step_hyp_5298 u
  refine ⟨u, fun h0 => hu (by rw [matrix_eq_zero_lem_168]; exact mul_eq_zero_of_left h0 δ), ?_, hunit⟩
  change f / δ ^ m / (P.x c ^ k * (matrixLinearDef_160 P b).matrixDetDef_90 u ^ m) ∈ O
  have e : f / δ ^ m / (P.x c ^ k * (matrixLinearDef_160 P b).matrixDetDef_90 u ^ m) = f / (P.x c ^ k * P.matrixDetDef_90 u ^ m) := by
    rw [matrix_eq_zero_lem_168]
    ring
  rw [e]
  exact hmem

theorem core_arithmetic_eventually_of_abs_lem (hS : DivisorialModels.ConvexMeasureNs2232) {s : ℕ → ℕ} {N : ℕ → ℕ+} {e : ℕ → ℕ → ℕ} {err : ℕ → ℕ → ℝ → ℝ}
    (h_eq_hyp_2758 : IsAbsExistsPred316 s N e err) {g m k r : ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)} {f : Fin r → P.K}
    (hB : IsWittSubspaceLePred192 g P T m k f) (hF : ∀ i, IsValExistsPred36 P m k (f i)) (F : Type) [Field F] [NumberField F]
    (y : Fin (P.M + 1) → F) (hy : Specialises P.x y) :
    Exceptional (e g (finrank ℚ F)) (y ∘ T) ∨
      ∃ (b : Basis (Fin P.n) P.K (Derivation ℚ P.K P.K)) (δ : P.K) (z : CoreArithmeticNs62 P.K F), δ ≠ 0 ∧
        IsPolynomialRingsLePred166 (g + 1) (matrixLinearDef_160 P b) T ∧ CoreArithmeticNs3310.IsWittSubspaceEqPred632 (matrixLinearDef_160 P b) T ∧
        IsWittSubspaceLePred192 g (matrixLinearDef_160 P b) T m k (fun i => f i / δ ^ m) ∧
        (∀ i, IsValExistsPred36 (matrixLinearDef_160 P b) m k (f i / δ ^ m)) ∧ z.val ∘ P.x = y ∧
        ArtinGaloisNs20 (s g) (N g) (err g (finrank ℚ F) (Real.log |(discr F : ℝ)|)) (matrixLinearDef_160 P b) T z := by
  obtain ⟨b, δ, hδ, hD, h_step_hyp_5298⟩ := matrix_linear_eq_lem_13742 P T hB.1
  have hT : IsPolynomialRingsLePred166 (g + 1) (matrixLinearDef_160 P b) T := polynomial_rings_prop_lem_1658 hS hB.1
  rcases h_eq_hyp_2758 g (matrixLinearDef_160 P b) T hT hB.1 hD F y hy with hE | ⟨z, hzy, hz⟩
  · exact Or.inl hE
  exact Or.inr ⟨b, δ, z, hδ, hT, hD, matrix_linear_eq_lem_6762 h_step_hyp_5298 hB, fun i => polynomial_rings_prop_lem_606 h_step_hyp_5298 (hF i),
    hzy, hz⟩

end Arithmetic2.PolynomialRingsNs1842.Dual
