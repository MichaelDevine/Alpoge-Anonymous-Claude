import Proofs.Galois.GaloisIntermediateFieldDerivation10
import Proofs.Matrix.MatrixDetSubmodule37

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_7188
open Matrix MvPolynomial
open W hiding AuxNs363 auxDef_5371 auxDef_1415 complexLogFinsetDef_2 auxDef_2554 auxDef_650 aux_sym_10258 auxDef_12462 complexDef_426 linIndepComplexDef_14 auxDef_14276 auxDef_4593 auxDef_5508 complexDef_477 galoisDerivationFinrankDef complexInnerProdNormDef_4 complexNormSumDef_8 aux_sym_672 auxDef_11963 AuxNs789 derivationSubfieldComplexDef complexDef_494 complexExpDef_21
open aux_sym_10665 (aux_decl_156)

def mvpolyIdealComplexDef_3 : Prop := ∀ (κ : Type) [Fintype κ] (P : Ideal (MvPolynomial κ ℂ)), P.IsPrime → ∀ h ∉ P,
  zeroLocus ℂ P ⊆ closure {x ∈ zeroLocus ℂ P | eval x h ≠ 0}
def auxDef_10081 : Prop := ∀ (E B : Type) [TopologicalSpace E] [T2Space E] [TopologicalSpace B] [T2Space B] [LocallyConnectedSpace B]
  (p : E → B) (U : Set B) (G : Set (E → E)), Continuous p → IsOpen U → IsLocalHomeomorphOn p (p ⁻¹' U) →
  (∀ g ∈ G, Continuous g ∧ ∀ x, p (g x) = p x) →
  (∀ b ∈ U, ∃ K, IsCompact K ∧ ∀ᶠ b' in nhds b, ∀ x, p x = b' → ∃ g ∈ G, ∃ k ∈ K, x = g k) → IsCoveringMapOn p U
def derivationDef_32 : Prop := ∀ (R : Type) [CommRing R] (ι : R →+* ℂ) (d : R →+ ℂ), Function.Injective ι →
  (∀ a b, d (a * b) = ι a * d b + ι b * d a) → ∃ δ : Derivation ℚ ℂ ℂ, ∀ a, δ (ι a) = d a
def complexDerivDef_6 : Prop := ∀ (e r : ℕ) (Ω : Set (Fin e → ℂ)) (z : (Fin e → ℂ) → Fin r → ℂ), IsOpen Ω → DifferentiableOn ℂ z Ω →
  Dense {c : Fin e → Fin r → ℂ | ∀ v ∈ Ω, z v ≠ 0 → of c *ᵥ z v = 0 → ∀ ξ, of c *ᵥ fderiv ℂ z v ξ = 0 → ξ = 0}

section
variable (D : AuxStruct54) (β : Fin (aux_decl_190 D) → aux_sym_3583 D.n ℂ)
def aux_sym_1797 : Set (Fin (aux_decl_190 D) → ℂ) := {v | ∑ i, v i • β i ∈ D.co D.y₀ '' D.X}
def aux_sym_283 (v : Fin (aux_decl_190 D) → ℂ) : aux_sym_3583 D.n ℝ := Function.invFunOn (D.co D.y₀) D.X (∑ i, v i • β i)
def aux_sym_9497 (M w : ℕ) (s : aux_sym_3583 D.n ℝ → Fin (aux_decl_190 D + 1) → ℂ) (𝔇 : MvPolynomial (Fin (aux_decl_190 D + 1)) ℂ) (h : aux_sym_3583 D.n ℝ → ℂ) : Prop := AuxStruct50 D β ∧
  (∃ m, D.AuxStruct153 M m h ∧ m + (w * (aux_decl_190 D + 1) + 1) = w * 𝔇.totalDegree) ∧ ∀ y ∈ D.X, eval (s y) 𝔇 = h y * aux_decl_357 D β s y
end
def complexDef_243 : Prop := ∀ D : AuxStruct54, (∃ β, AuxStruct50 D β) ∧ Set.InjOn (D.co D.y₀) D.X ∧ ∀ β, AuxStruct50 D β → IsOpen (aux_sym_1797 D β) ∧ Convex ℝ (aux_sym_1797 D β) ∧
  Bornology.IsBounded (aux_sym_1797 D β) ∧ ContinuousOn (aux_sym_283 D β) (aux_sym_1797 D β) ∧
    ∃ cd : aux_sym_3583 D.n ℝ → Fin (aux_decl_190 D) → ℂ, ContinuousOn cd D.X ∧ ∀ y ∈ D.X, ∑ i, cd y i • β i = D.co D.y₀ y
def detComplexDerivDef : Prop := ∀ (D : AuxStruct54) β, AuxStruct50 D β → ∃ C : ℝ, ∀ φ : (Fin (aux_decl_190 D) → ℂ) → Fin (aux_decl_190 D) → ℂ,
  DifferentiableOn ℂ φ (Metric.ball 0 1) → Set.MapsTo φ (Metric.ball 0 1) (aux_sym_1797 D β) →
    ‖(fderiv ℂ φ 0).det‖ ^ 2 ≤ C * aux_decl_156 D (aux_sym_283 D β (φ 0))
def auxDef_6107 : Prop := ∀ (D D' : AuxStruct54) α (N : ℕ) β β', D'.AuxNs199 D α → (∀ i k, (α i k).den ∣ N) → 0 < N → AuxStruct50 D β → AuxStruct50 D' β' →
  Set.SurjOn (aux_sym_816 α) D'.X D.X ∧ ∃ (h : aux_decl_190 D' = aux_decl_190 D) (J : aux_sym_3583 D'.n ℝ → Matrix (Fin (aux_decl_190 D')) (Fin (aux_decl_190 D')) ℂ),
    (∀ y ∈ D'.X, (J y).det ≠ 0) ∧ D'.aux_sym_8435 (fun y => (J y).det) ∧ (∀ f, D.aux_sym_8435 f → D'.aux_sym_8435 (fun x => f (aux_sym_816 α x)) ∧ ∀ y ∈ D'.X, ∀ i,
      aux_decl_266 D' (β' i) (fun x => f (aux_sym_816 α x)) y = ∑ k, J y i k * aux_decl_266 D (β (k.cast h)) f (aux_sym_816 α y)) ∧ ∀ M k f, D.AuxStruct153 M k f →
        D'.AuxStruct153 (M * N ^ 2 * (aux_sym_9261 D'.L ℤ).det.natAbs) k fun y => (J y).det ^ k * f (aux_sym_816 α y)
def auxDef_11963 : Prop := auxDef_9058 fun c D _ M w z Δ => ∀ β lam (B : ℝ), 0 ≤ B → aux_sym_2064 D M w z β lam ((Δ + 2) ^ c) B →
  ∀ Ξ : Finset _, ↑Ξ ⊆ D.X → ∃ s 𝔇, AuxStruct121 D z Ξ ((Δ + B + Real.log (1 + Ξ.card) + 2) ^ c) s 𝔇 ∧ (∃ h, aux_sym_9497 D β M w s 𝔇 h) ∧
    ∃ d, d ≠ 0 ∧ aux_sym_1830 ((Δ + B + Real.log (1 + Ξ.card) + 2) ^ c) d ∧ AuxNs188 D.X ((Δ + B + Real.log (1 + Ξ.card) + 2) ^ c)
      (w * (aux_decl_190 D + 1) + 1) (fun y => d * (lam * aux_decl_357 D β s y ^ w)) s
def complexLogFinsetDef_2 (S : aux_sym_10109) : Prop := ∀ D₀, aux_sym_10278.AuxNs363 D₀ → ∀ n, ∃ (c : ℕ) (r : AuxStruct54 → ℕ → ℕ)
  (z : ∀ D M, aux_sym_3583 D.n ℝ → Fin (r D M) → ℂ), ∀ D ι X M, auxDef_194 D → D.n ≤ n → aux_sym_8415 D₀ D ι X X → 0 < M → 3 ∣ M → M ≤ X →
  (∃ w, AuxNs79 D M w (z D M) ((X + 2) ^ c) ∧ aux_sym_4529 D M w ((S.C D).θ M) (z D M) ∧ ∀ Ξ : Finset _, ↑Ξ ⊆ D.X →
    ∃ s 𝔇 β h, AuxStruct121 D (z D M) Ξ ((X + Real.log (1 + Ξ.card) + 2) ^ c) s 𝔇 ∧ aux_sym_9497 D β M w s 𝔇 h) ∧
  ∀ D' ι' M', auxDef_194 D' → aux_sym_8415 D₀ D' ι' X X → 0 < M' → 3 ∣ M' → M' ≤ X → ∃ w w' : ℕ, 0 < w ∧ 0 < w' ∧ w + w' ≤ (X + 2) ^ c ∧
    ∀ N : ℕ, 0 < N → ∃ d, d ≠ 0 ∧ aux_sym_1830 ((X + Real.log N + 2) ^ c) d ∧ ∀ α, aux_sym_8415 D' D α N X → (∀ i k, (α i k).den ∣ N) →
      ∃ j, D'.aux_sym_8435 j ∧ AuxNs21 D'.X ((X + Real.log N + 2) ^ c) d w w' (fun y => j y • z D M (aux_sym_816 α y)) (z D' M')
theorem aux_lem_1508 (S : aux_sym_10109) (h : complexLogFinsetDef_2 S) : aux_sym_10278.complexLogFinsetDef_2 S := fun D₀ h₀ n => by
  obtain ⟨c, r, z, hz⟩ := h D₀ h₀ n
  refine ⟨c, r, z, fun D ι X M a b c d e f => ?_⟩
  obtain ⟨⟨w, h1, h2, h3⟩, h4⟩ := hz D ι X M a b c d e f
  exact ⟨⟨w, h1, h2⟩, fun Ξ h_step_53136 => let ⟨s, 𝔇, _, _, h5, _⟩ := h3 Ξ h_step_53136; ⟨s, 𝔇, h5⟩, h4⟩
def auxDef_9912 : Prop := complexDef_243 → auxDef_3078
def auxDef_12595 : Prop := complexDef_243 → aux_sym_10278.compactDef_4 → auxDef_3078 → auxDef_1899
def auxDef_11011 : Prop := complexDef_243 → auxDef_3078 → AuxNs3175
def auxDef_3149 : Prop := complexDef_243 → auxDef_6107 → finrankDef_51 → auxDef_5492 → auxDef_10148 → ∀ S, auxDef_4220 S
def auxDef_3726 : Prop := auxDef_369 → complexDef_243 → aux_sym_10278.compactDef_4 → mvpolyIdealComplexDef_3 → auxDef_10081 → complexDerivDef_6 → auxDef_11963
def auxDef_2731 : Prop := auxDef_369 → complexDef_243 → aux_sym_10278.compactDef_4 → mvpolyIdealComplexDef_3 → derivationDef_32 → detComplexDerivDef → auxDef_6107 → mvpolyComplexDerivDef_5 → measureMvpolyComplexDef → measureMvpolyComplexDef_4 → complexDerivDistDef → auxDef_11963 → detComplexLogDef
def auxDef_6280 : Prop := ∀ S, complexDef_243 → aux_sym_10278.auxDef_4593 → aux_sym_10278.auxDef_2806 → aux_sym_6529.linIndepComplexDef_14 → aux_sym_10278.complexDef_314 S → auxDef_4220 S → auxDef_1899 → auxDef_11963 → detComplexLogDef → AuxNs3175 → aux_sym_10278.auxDef_14276 → aux_sym_6529.auxDef_11504 → aux_sym_6529.auxDef_8147 → complexLogFinsetDef_2 S

end aux_sym_6671.aux_sym_7188
