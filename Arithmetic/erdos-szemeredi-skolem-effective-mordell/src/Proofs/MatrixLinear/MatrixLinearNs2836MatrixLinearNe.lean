module
public import Proofs.PolynomialRings.MatrixLinearNs2836MvpolyPolyPred44

@[expose] public section

noncomputable section
namespace Arithmetic2.AbelianHeights.MatrixLinearNs2836
open MvPolynomial Arithmetic2.V.EffectiveForm NumberField Height Module Fintype Matrix

def IsMatrixLinearNeZeroPred38 {ι K : Type} [Field K] (w : ι → K) (a : K) : Prop := a ≠ 0 ∧ a⁻¹ ∈ Subring.closure (Set.range w)

structure MatrixLinearStruct160 {𝒞 : Cone} {g : ℕ} (𝓗 : WittSubspaceLawsNs2 𝒞 g) {r k : ℕ} (σ : Fin r ⊕ Fin k ≃ Fin g) {ι K : Type} [Field K]
    (w : ι → K) (τ : Type) [DecidableEq τ] where
  point : 𝒞.θ ⊕ 𝒞.η → ι
  free : τ → 𝒞.θ
  tangent : τ → 𝒞.θ ⊕ 𝒞.η → ι
  frame : Fin g → 𝓗.E
  ν : Fin r → Fin g → ι
  u : (Fin k → 𝓗.E) → ι
  target : (Fin g → 𝓗.E) × 𝒞.Φ → ι
  relations : ∀ G ∈ 𝒞.I, aeval (w ∘ point) G = 0
  units : ∃ α f, IsMatrixLinearNeZeroPred38 w (aeval (w ∘ point) (𝓗.U α * 𝒞.W f * 𝓗.D frame))
  isTangent : ∀ t, WittSubspaceLawsNs2.ConvexMeasureConeNs6 𝒞 (w ∘ point) (w ∘ tangent t)
  simple : ∀ c, ∃ P : MvPolynomial (Option τ) ℤ, let z := fun o : Option τ => w (point (.inl (o.elim c free)))
    aeval z P = 0 ∧ IsMatrixLinearNeZeroPred38 w (aeval z (pderiv none P)) ∧
      ∀ t, aeval z (pderiv none P) * w (tangent t (.inl c)) + aeval z (pderiv (some t) P) = 0
  kernel : ∃ a, w (point (.inl a)) = 1 ∧
    ∀ i t e, ∑ j, w (ν i j) * 𝓗.derivDef_2 (w ∘ point) a (w ∘ tangent t) (frame j) e = 0
  split : ∀ i i', w (ν i (σ (.inl i'))) = if i = i' then 1 else 0
  u_eq : ∀ I, aeval (w ∘ point) (𝓗.D frame) ^ k * w (u I) = aeval (w ∘ point) (𝓗.D frame) * (Matrix.of fun i j =>
    Sum.elim (fun i => w ∘ ν i) (fun i => 𝓗.wittSubspaceDef_16 (w ∘ point) frame (I i)) i (σ j)).det
  target_eq : ∀ q, w (target q) = aeval (w ∘ point) (𝓗.D q.1 * 𝒞.W q.2 ^ r)

def WittSubspaceNs836 : Prop := ∀ (𝒞 : Cone) (g r k b s : ℕ) (𝓗 : WittSubspaceLawsNs2 𝒞 g) (σ : Fin r ⊕ Fin k ≃ Fin g) (ι K τ : Type)
  [Field K] [CharZero K] [Fintype τ] [DecidableEq τ] (w : ι → K) (Λ : MatrixLinearStruct160 𝓗 σ w τ), 𝓗.CoreArithmeticNs134 →
    𝓗.WittSubspaceNs788 b s → IsMatrixLinearPropPred64 s (r * (𝒞.k₁ + 1)) (r * b) w (Λ.point ∘ .inl) Λ.u Λ.target

variable (G : ℕ → ℕ)

def IsLinIndepSubmoduleMatrixLePred2 : Prop := ∀ (s g k : ℕ) (E τ F : Type) [Fintype E] [Fintype τ] [DecidableEq τ] [Nonempty τ]
  [Field F] [CharZero F] (H : E → Fin g → F) (B : τ → Matrix (Fin g) (Fin g) F) (col : Fin k → τ × E),
  card E + g ≤ s → (∀ t, (B t).IsSymm) → LinearIndependent F B → Submodule.span F (Set.range H) = ⊤ →
  let N := fun e (q : τ × E) => H e ⬝ᵥ B q.1 *ᵥ H q.2
  IsMatrixLinearNeZeroPred64 N col → 0 < k ∧ ∃ Ψ : MvPolynomial (Fin (4 * g ^ 4) × Fin g) F, Ψ ≠ 0 ∧
    Ψ.IsHomogeneous ((2 * card τ - 2) * k) ∧ ∀ I I' m, ∃ Q : MvPolynomial (τ → E × E) ℤ, Q.IsHomogeneous k ∧
      Bounded2 (G s) Q ∧ IsSubmoduleMatrixDetExistsPred2 N col I * IsSubmoduleMatrixDetExistsPred2 N col I' * (aeval (fun q => ∑ e, C (H e q.2) * X (q.1, e)) Ψ :
        MvPolynomial (Fin (4 * g ^ 4) × E) F).coeff m = aeval (combinatorics_graph_le_lem_16 B H) Q

def IsMatrixLinearEqZeroPred26 : Prop := ∀ (s g N k : ℕ) (𝒞 : Cone) (𝓗 : WittSubspaceLawsNs2 𝒞 g) (τ L L' : Type) [Fintype τ] [DecidableEq τ]
  [Nonempty τ] [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L'] (y : 𝒞.θ → L)
  (x : 𝒞.θ ⊕ 𝒞.η → L') a₀ E₀ (T : τ → 𝒞.θ) (v : τ → 𝒞.θ ⊕ 𝒞.η → L') (col : Fin k → τ × 𝓗.E), 𝓗.Sized2 s → 𝓗.CoreArithmeticNs134 →
  𝓗.CoreArithmeticNs3170 N s y x a₀ E₀ → (∀ t, WittSubspaceLawsNs2.ConvexMeasureConeNs6 𝒞 x (v t) ∧ v t (.inl a₀) = 0 ∧
    ∀ t', v t (.inl (T t')) = if t = t' then 1 else 0) →
  let A := fun e (q : τ × 𝓗.E) => 𝓗.derivDef_2 x a₀ (v q.1) e q.2
  IsMatrixLinearNeZeroPred64 A col → k ≤ g ∧ 2 * logHeight (IsSubmoduleMatrixDetExistsPred2 A col) + (k * (card τ - 1) - 1 / (N + 1 : ℝ)) * logHeight (x ∘ .inl) ≤
    k * logHeight (matrix_linear_dvd_of_ideal_prime_lem (x ∘ .inl) fun t => v t ∘ .inl) + G s * finrank ℚ L'

def IsMatrixLinearEqPred798 : Prop := IsMvpolyPolyDerivExistsPred4 → WittSubspaceNs836
def MatrixLinearNs742 : Prop := MatrixLinearNs2320 → ∀ G G', Lift G G' → IsLinIndepSubmoduleMatrixLePred2 G'
def AbelianHeightsNs126 : Prop := ∀ G G', Lift G G' → IsLinIndepSubmoduleMatrixLePred2 G → IsLinIndepSubmoduleMatrixLePred G'
def WittSubspaceNs850 : Prop := ∀ G G', Lift G G' → IsLogHeightMatrixSumNeZeroPred G → IsLinIndepSubmoduleMatrixLePred G → IsMatrixLinearEqZeroPred26 G'
def PolynomialRingsNs2204 : Prop := WittSubspaceNs836 → ∀ G G', Lift G G' → PolynomialRingsNs54 G → WittSubspaceNs190 G → ZetaLSeriesNs38 G'
def AbelianHeightsNs546 : Prop := ∀ G G', Lift G G' → PolynomialRingsNs54 G → IsMatrixLinearEqZeroPred26 G → ZetaLSeriesNs38 G → IsLogHeightDiscrFinrankLePred4 G → IsMvpolyPolyExistsPred224 G →
  CoreArithmeticNs24 G'

end Arithmetic2.AbelianHeights.MatrixLinearNs2836
