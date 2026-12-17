module
public import Proofs.NumberField.NumberFieldPlaceMvpoly90

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs890.AuxNs1452
open aux_sym_4157 NumberField MvPolynomial aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.AuxNs1934 aux_sym_5167.V.aux_sym_6479

def auxDef_3148 (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (h : AlgebraicIndependent ℚ (P.x ∘ T)) :
    AuxNs1828 where
  K := P.K
  τ := Fin P.n
  y := P.x ∘ T
  indep := h

structure AuxNs302 (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (g₁ m k : ℕ) {t N : ℕ} (u : Fin t → P.K)
    (f : Fin N → P.K) : Prop where
  card : P.n + P.M + 2 * t + t ^ P.n + 2 ≤ g₁
  coord : ∀ b, aux_sym_9536 g₁ (P.x ∘ T) (P.x b) ∧ aux_sym_9536 g₁ (P.x ∘ T) (P.x b)⁻¹
  ratio : ∀ i b, aux_sym_9536 g₁ (P.x ∘ T) (P.x i / P.x b)
  unit : ∀ l, aux_sym_9536 g₁ (P.x ∘ T) (u l) ∧ aux_sym_9536 g₁ (P.x ∘ T) (u l)⁻¹
  jac : ∀ I I' : Fin P.n → Fin t, aux_sym_9536 g₁ (P.x ∘ T) (P.aux_sym_10671 (u ∘ I)) ∧
    aux_sym_9536 g₁ (P.x ∘ T) (P.aux_sym_10671 (u ∘ I))⁻¹ ∧
    aux_sym_9536 g₁ (P.x ∘ T) (P.aux_sym_10671 (u ∘ I') / P.aux_sym_10671 (u ∘ I))
  form : ∀ j b, aux_sym_9536 g₁ (P.x ∘ T) (aeval (fun i => P.x i / P.x b) (P.g j)) ∧
    aux_sym_9536 g₁ (P.x ∘ T) (aeval (fun i => P.x i / P.x b) (P.g j))⁻¹
  sec : ∀ i, aux_sym_9536 g₁ (P.x ∘ T) (f i) ∧ aux_sym_9536 g₁ (P.x ∘ T) (f i)⁻¹
  quot : ∀ (I : Fin P.n → Fin t) b i,
    aux_sym_9536 g₁ (P.x ∘ T) (P.x b ^ k * P.aux_sym_10671 (u ∘ I) ^ m / f i)

end aux_sym_5167.AuxNs890.AuxNs1452
