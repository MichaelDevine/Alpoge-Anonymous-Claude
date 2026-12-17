module
public import Proofs.Measure.MeasureGaloisNumberField347
public import Proofs.Matrix.MatrixIdealAlgHom
public import Proofs.Metric.ZmodDistLog13
public import Proofs.Measure.MeasurePolyMatrixMono2
public import Proofs.Measure.MeasurePolyMatrix14
public import Proofs.Measure.MeasureZmodFinsetIff2

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace aux_sym_9833.Field.AuxNs305
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10033 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def auxDef_5197 (sc : AuxStruct286) (g : aux_sym_6503) : ℕ := auxDef_4286 (g.β * sc.T ^ 2) sc.T

namespace AuxNs4655
variable {w : AuxNs1686 L} {sc : AuxStruct286} {g : aux_sym_6503} {c : ℕ} {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀]
  [Fintype σ₁] [DecidableEq σ₁] {h_step_41925 h_step_39495 : Type} [Fintype h_step_41925] [DecidableEq h_step_41925] [Fintype h_step_39495] [DecidableEq h_step_39495]
  {N : ℕ} [NeZero N] {aux_sym_4014 : σ₀ ⊕ σ₁ → ℕ} [∀ γ, NeZero (aux_sym_4014 γ)]
  (aux_sym_7877 : AuxNs4655 w sc g c σ₀ σ₁ h_step_41925 h_step_39495 N aux_sym_4014)

def R₀ : ℕ := ⌈2 * aux_sym_7877.aux_sym_998 * sc.T ^ 4⌉₊ + 4

def aux_sym_2934 : ℝ := nnrealSumDef_18 sc.n aux_sym_7877.b

def D₁ : ℝ := integralNnrealFinsetDef_2 sc.n (aux_sym_7877.b (none, aux_sym_7877.τ)) (aux_sym_7877.b (some (.inr aux_sym_7877.j), aux_sym_7877.τ))

def aux_decl_973 (t : ℝ) (A₀ : Finset (σ₀ ⊕ σ₁)) : ℝ :=
  t * ∑ τ', integralNnrealFinsetDef_3 sc.n (aux_sym_7877.b (some (.inr aux_sym_7877.j), τ')) +
    ∑ m ∈ Finset.range sc.n, (∫ μ in Set.Ioi (0 : ℝ),
      ((aux_sym_7877.b (none, aux_sym_7877.τ) m μ : ℝ) - aux_sym_7877.b (some (.inr aux_sym_7877.j), aux_sym_7877.τ) m μ) * min t μ / μ) +
    t * ∑ γ ∈ A₀, ∑ τ', integralNnrealFinsetDef_3 sc.n (aux_sym_7877.b (some γ, τ'))

end AuxNs4655

structure NumberFieldDistExpStruct {w : AuxNs1686 L} {sc : AuxStruct286} {g : aux_sym_6503} {c : ℕ} {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀]
    [Fintype σ₁] [DecidableEq σ₁] {h_step_41925 h_step_39495 : Type} [Fintype h_step_41925] [DecidableEq h_step_41925] [Fintype h_step_39495] [DecidableEq h_step_39495]
    {N : ℕ} [NeZero N] {aux_sym_4014 : σ₀ ⊕ σ₁ → ℕ} [∀ γ, NeZero (aux_sym_4014 γ)]
    (aux_sym_7877 : AuxNs4655 w sc g c σ₀ σ₁ h_step_41925 h_step_39495 N aux_sym_4014) (F : Finset (𝓞 L)) where
  k : ℕ
  hk : k = ⌈sc.T ^ 60⌉₊
  cN : Fin k → ℤ
  fld_1225 : Function.Injective cN
  fld_2414 : ∀ v, -((k : ℤ) + 2) ≤ cN v ∧ cN v ≤ -1
  fld_2816 : ∀ v, ((cN v : 𝓞 L)) ∉ F
  D : aux_sym_10033.AuxStruct29 w.W.M k
  hg : ∀ v, D.g v = toF (auxDef_653 ((cN v : 𝓞 L)))
  hR : ∀ v, D.R v = aux_sym_7877.R₀
  err : ℝ
  aux_sym_4207 : 0 ≤ err
  aux_sym_6813 : err ≤ g.β ^ 2 * sc.T ^ 30
  fld_800 : ∀ v, (k : ℝ) ^ 2 * aux_sym_2804 (D.z v) ^ 2 ≤ (k : ℝ) ^ 2 * aux_sym_7877.aux_sym_2934 + err
  aux_sym_10750 : (k : ℝ) ^ 2 * aux_sym_7877.aux_sym_2934 - 2 * k * aux_sym_7877.D₁ - err ≤ aux_sym_2804 (D.aux_sym_228.aux_sym_347 (0, 1)) ^ 2
  aux_sym_4155 : D.aux_sym_228.aux_sym_92 ≤ k * aux_sym_7877.D₁ + err
  aux_sym_7458 : 3 * aux_sym_2804 (D.aux_sym_228.aux_sym_347 (0, 1)) ≤ err
  sqrt_fld_2 : Real.sqrt aux_sym_7877.aux_sym_2934 ≤ g.β * sc.T ^ 3
  neg : ∀ aux_sym_8534 : aux_sym_788, aux_sym_2804 (aux_sym_8534.top w.W) ^ 2 ≤ 3 * sc.T →
    -(k * nnrealSumDef_11 sc.n aux_sym_7877.b) - err / (g.β * sc.T ^ 2) ≤ ∑ v, aux_sym_6129 (D.z v) (aux_sym_8534.aux_sym_191 w.W)
  number_field_log_fld_2 : ∀ u : 𝓞 L, (∀ v, aux_sym_7877.τ • u ≠ (cN v : 𝓞 L)) → Real.log (1 + NumberField.house (u : L)) ≤ sc.T ^ 2 →
    ∀ t : ℝ, 1 ≤ t → t ≤ g.β * sc.T ^ 2 →
    ∀ (Θ : Type) [Fintype Θ] [DecidableEq Θ], (Fintype.card Θ : ℝ) ≤ Real.exp (2 * sc.T) →
    ∀ (Z : aux_sym_1797 → Θ), AuxNs2909 Z → ∀ κ : Θ → 𝓞 L,
      aux_sym_297 (fun o => κ (Z o) ≠ aux_sym_7877.V none o + u * aux_sym_7877.V (some (.inr aux_sym_7877.j)) o) ≤ (sc.T ^ 901)⁻¹ →
    ∀ A₀ : Finset (σ₀ ⊕ σ₁), Sum.inr aux_sym_7877.j ∉ A₀ → (∀ γ ∈ A₀, auxDef_10189 (aux_sym_7877.U γ) Z) →
      ∃ y : w.W.M.F, AuxNs2652 y (auxDef_5197 sc g) ∧ dist y (t.toNNReal • aux_sym_9505 w.W Z) ≤ 3 ∧
        k * aux_sym_7877.aux_decl_973 t A₀ - 2 * err ≤ D.aux_sym_228.matrixDef_241 (toF (auxDef_653 (aux_sym_7877.τ • u))) y (auxDef_5197 sc g)
  fld_2706 : ∀ t : ℝ, 1 ≤ t → t ≤ g.β * sc.T ^ 2 →
    ∀ (Θ : Type) [Fintype Θ] [DecidableEq Θ], (Fintype.card Θ : ℝ) ≤ Real.exp (2 * sc.T) →
    ∀ (Z : aux_sym_1797 → Θ), AuxNs2909 Z → ∀ κ : Θ → 𝓞 L,
      aux_sym_297 (fun o => κ (Z o) ≠ aux_sym_7877.V (some (.inr aux_sym_7877.j)) o) ≤ (sc.T ^ 901)⁻¹ →
    ∀ A₀ : Finset (σ₀ ⊕ σ₁), Sum.inr aux_sym_7877.j ∉ A₀ → (∀ γ ∈ A₀, auxDef_10189 (aux_sym_7877.U γ) Z) →
      ∃ y : w.W.M.F, AuxNs2652 y (auxDef_5197 sc g) ∧ dist y (t.toNNReal • aux_sym_9505 w.W Z) ≤ 3 ∧
        k * aux_sym_7877.aux_decl_973 t A₀ - 2 * err ≤ D.aux_sym_228.matrixDef_241 (aux_sym_439 (OnePoint.infty : OnePoint L)) y (auxDef_5197 sc g)
  number_field_log_fld : ∀ u : 𝓞 L, (∀ v, aux_sym_7877.τ • u ≠ (cN v : 𝓞 L)) → Real.log (1 + NumberField.house (u : L)) ≤ sc.T ^ 2 →
    ∀ V₀ : aux_sym_1797 → 𝓞 L, Loc V₀ → aux_sym_297 (fun o => V₀ o ≠ aux_sym_7877.V none o + u * aux_sym_7877.V (some (.inr aux_sym_7877.j)) o) ≤ sc.τ / 4 →
    ∀ x : w.W.M.F, w.AuxNs6522 sc aux_sym_7877.a (fun α => α.elim V₀ fun γ => w.algHomDef_175 1 (aux_sym_7877.U γ)) x →
      dist (((k : ℝ≥0))⁻¹ • (D.aux_sym_228.aux_sym_347 ((((aux_sym_7877.τ • u : 𝓞 L)) : L), 1)).aux_sym_2728) (aux_sym_7877.aux_sym_998.toNNReal • x) ≤
        g.β / sc.T ^ 9
  fld_2814 : ∀ x : w.W.M.F,
    w.AuxNs6522 sc (aux_sym_7877.a ∘ @Equiv.swap _ (Classical.decEq _) (none, aux_sym_7877.τ) (some (.inr aux_sym_7877.j), aux_sym_7877.τ)) aux_sym_7877.V x →
      dist (((k : ℝ≥0))⁻¹ • (D.aux_sym_228.aux_sym_347 (1, 0)).aux_sym_2728) (aux_sym_7877.aux_sym_998.toNNReal • x) ≤ g.β / sc.T ^ 9
  mean : ∀ q : L × L, q ≠ 0 → |(D.aux_sym_228.aux_sym_347 q).aux_sym_181| ≤ k * g.β / sc.T ^ 100

end aux_sym_9833.Field.AuxNs305
