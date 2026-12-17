import Proofs.IntermediateField.IntermediateFieldMvpolyAlgHomEq2
import Proofs.IntermediateField.IntermediateFieldMvpolyFilterDefs
import Proofs.IntermediateField.IntermediateFieldMvpolyFilter4
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_10583
open MvPolynomial IntermediateField Filter AuxNs ENNReal
noncomputable section

def auxDef_13263 : Prop := ∀ (S : aux_sym_10109 aux_sym_7787) (Ω : Type) [Field Ω] [Algebra aux_sym_7787 Ω] [IsAlgClosed Ω] (T : AuxNs3324 S Ω),
  (∀ β, AuxNs3220 {u | ¬ T.AuxNs163 u β}) ∨ ∃ s E m β, T.AuxStruct113 s E m β
def auxDef_5012 : Prop := ∀ t, ∃ C : ℕ, ∀ (S : aux_sym_10109 aux_sym_7787) (x) (σ : AuxStruct286) (Ω : Type) [Field Ω] [Algebra aux_sym_7787 Ω] [IsAlgClosed Ω]
  (T : AuxStruct14 S x σ Ω), S.AuxNs235 x → T.t = t → ∀ (u n : ℕ) (ι : Type) [Fintype ι] (a : ι → Ω), (∀ i, a i ∈ T.A u n) →
    σ.aux_sym_9676 (T.e.val ∘ a) ≤ C * n * σ.aux_sym_9676 (T.e.val ∘ T.w u)
def AuxNs444 : Prop := ∀ (S : aux_sym_10109 aux_sym_7787) (x) (σ : AuxStruct286) (Ω : Type) [Field Ω] [Algebra aux_sym_7787 Ω] [IsAlgClosed Ω]
  (T : AuxStruct14 S x σ Ω), S.AuxNs235 x → (∀ β, AuxNs3220 {u | ¬ T.AuxNs163 u β}) → ∀ (l : ℕ) (ε : ℝ≥0∞), ε ≠ 0 →
    AuxNs3220 {u | ¬ σ.aux_decl_340.mass {q | ∃ τ : Ω ≃ₐ[aux_sym_7787] Ω, (∀ a ∈ T.aux_sym_3475 u, τ a = a) ∧ ∃ a ∈ aux_sym_138 (τ ∘ T.w (u + l)),
      T.e.val a ∉ σ.aux_decl_340.aux_sym_3254 q} ≤ ε * σ.aux_sym_9676 (T.e.val ∘ T.w u)}
def ennrealNnrealAevalDef : Prop := ∀ (S : aux_sym_10109 aux_sym_7787) (x) (D), S.AuxNs235 x → S.AuxNs190 D → Hom D → ¬ S.AuxNs5436 D → ∃ (i₁ : ℕ) (c : ℝ≥0∞), c ≠ 0 ∧
  ∀ (σ : AuxStruct286) (n : σ.I → ℕ), σ.aux_sym_5586 S.d n →
    (∀ (m : ℕ) (P : S.R), P.IsHomogeneous m → aeval (σ.aux_sym_1032 S x n) P = 0 → P ∈ S.I) → c * σ.aux_sym_9676 (σ.aux_sym_1032 S x n) ≤
      σ.aux_decl_340.mass {q | ∃ i ≤ i₁, ∀ P ∈ D, (σ.aux_decl_340.O q).valuation (aeval (S.aux_sym_387^[i] (σ.aux_sym_1032 S x n)) P) < 1}
def auxDef_5864 : Prop := ∀ (S : aux_sym_10109 aux_sym_7787) (x) (σ : AuxStruct286) (n : σ.I → ℕ) (Ω : Type) [Field Ω] [Algebra aux_sym_7787 Ω] [IsAlgClosed Ω]
  (e : σ.aux_sym_3628 Ω) (y y' : ℤ → S.ι → Ω), S.AuxNs235 x → σ.aux_sym_5586 S.d n → S.auxDef_4875 y → S.auxDef_4875 y' → (∃ a, y a = y' a) →
  (∀ b i, y b i ∈ e.O ∧ e.val (y b i) = σ.aux_sym_1032 S x (fun j => (n j - b).toNat) i) →
  (∀ (m : ℕ) (P : S.R), P.IsHomogeneous m → aeval (σ.aux_sym_1032 S x n) P = 0 → P ∈ S.I) →
  (∀ b, ∀ a ∈ aux_sym_138 (y' b), σ.aux_sym_270 (e.val a)) → S.AuxNs6656 y y'
def auxDef_1006 : Prop := ∀ (k : Type) [Field k] [IsAlgClosed k] (S : AuxStruct217 k), S.AuxNs5212 → ∀ (Ω : Type) [Field Ω] [Algebra k Ω]
  [IsAlgClosed Ω] (y y' : ℤ → S.ι → Ω) (O : ValuationSubring Ω) (z : ℤ → S.ι → k) (π : ℕ), S.AuxNs124 y y' → Over k O →
  0 < π → (∀ b, z (b + π) = z b) → S.evalDef_18 (z 0) →
  (∀ b i, O.valuation (y b i - algebraMap k Ω (z b i)) < 1 ∧ O.valuation (y' b i - algebraMap k Ω (z b i)) < 1) → y = y'
def aux_sym_22 : Prop := ∀ (S : aux_sym_10109 aux_sym_7787) (x), S.AuxNs235 x → ∃ m : ℕ, 0 < m ∧ ∀ (Ω : Type) [Field Ω] [Algebra aux_sym_7787 Ω] [IsAlgClosed Ω]
  (y y' : ℤ → S.ι → Ω) (O : ValuationSubring Ω) (p : ℕ), p.Prime → ¬ p ∣ m → O.valuation (p : Ω) < 1 → S.AuxNs124 y y' →
  (∀ b, ∃ n, ∀ i, O.valuation (y b i - algebraMap aux_sym_7787 Ω (S.aux_sym_387^[n] x i)) < 1 ∧
    O.valuation (y' b i - algebraMap aux_sym_7787 Ω (S.aux_sym_387^[n] x i)) < 1) → y = y'
def intermediateFieldMvpolyAlgHomDef_9 : Prop := ∀ (K : IntermediateField ℚ aux_sym_7787) [FiniteDimensional ℚ K] (O : ValuationSubring aux_sym_7787), O ≠ ⊤ →
  ∀ (ι : Type) [Fintype ι] (G : ι → MvPolynomial ι aux_sym_7787) (ζ : ℤ → ι → aux_sym_7787) (N : ℕ → ℕ),
  (∀ i α, (G i).coeff α ∈ K ∧ (G i).coeff α ∈ O) → (∀ b i, eval (ζ b) (G i) = ζ (b + 1) i) →
  (∀ i, ζ 0 i ∈ K ∧ ζ 0 i ∈ O) → (∀ b i, O.valuation (ζ b i - ζ 0 i) < 1) →
  (∀ b : ℕ, {z | ∃ ρ : aux_sym_7787 ≃ₐ[K] aux_sym_7787, (∀ a ∈ O, O.valuation (ρ a - a) < 1) ∧ z = ρ ∘ ζ (-b)}.ncard ≤ N b) →
  (∀ c r : ℕ, ∃ b, c * N (r * b) < 2 ^ b) → ∀ H : MvPolynomial ι aux_sym_7787, {j : ℕ | eval (ζ j) H = 0}.Infinite →
    ∃ a b : ℕ, 0 < b ∧ ∀ j : ℕ, eval (ζ (a + b * j : ℕ)) H = 0

def auxDef_8475 : Prop := aux_sym_10866 → auxDef_5012 → AuxNs60 → AuxNs444
def auxDef_7621 : Prop := aux_sym_10866 → auxDef_5012
def auxDef_5054 : Prop := aux_sym_10866 → ennrealNnrealAevalDef
def auxDef_8403 : Prop := aux_sym_10866 → auxDef_13263 → AuxNs444 → ennrealNnrealAevalDef → auxDef_5864
def auxDef_4917 : Prop := auxDef_1006 → aux_sym_22
def auxDef_8791 : Prop := auxDef_13263 → AuxNs444 → auxDef_5864 → aux_sym_22 → intermediateFieldMvpolyAlgHomDef_9 → ∀ S : aux_sym_10109 aux_sym_7787, S.auxDef_10555
def auxDef_6938 : Prop := (∀ S : aux_sym_10109 aux_sym_7787, S.auxDef_10555) → aux_sym_142

theorem aux_sym_3819 (hV : aux_sym_10866) (c : auxDef_13263) (s : AuxNs60) (a : auxDef_7621) (p : auxDef_8475) (w : auxDef_5054) (x : auxDef_8403) (z : auxDef_1006)
    (r : auxDef_4917) (l : intermediateFieldMvpolyAlgHomDef_9) (t : auxDef_8791) (f : auxDef_6938) : aux_sym_142 :=
  f (t c (p hV (a hV) s) (x hV c (p hV (a hV) s) (w hV)) (r z) l)

end
end aux_sym_10583
