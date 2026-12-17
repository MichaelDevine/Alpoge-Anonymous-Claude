import Proofs.MvPolynomial.MvpolyPolyFinrank25
import Proofs.MvPolynomial.MvpolyMatrixLinearMap12

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_7188.H
open MvPolynomial W V K
open MvpolyPolyNs67 (aux_sym_924)
open aux_sym_9078.F (aux_sym_4014)

section
variable {κ : Type} [Fintype κ]
abbrev aux_sym_3994 (v : κ → ℂ) : MvPolynomial κ aux_sym_924 →+* ℂ := eval₂Hom aux_sym_924.subtype v
abbrev aux_sym_4847 (σ : ℂ ≃+* ℂ) (v : κ → ℂ) : MvPolynomial κ aux_sym_924 →+* ℂ := eval₂Hom (σ.toRingHom.comp aux_sym_924.subtype) v
def aux_sym_1601 (B : ℝ) (Q : ℕ) (f : MvPolynomial κ aux_sym_924) : Prop := f.totalDegree ≤ Q ∧ ∀ σ v, ‖aux_sym_4847 σ v f‖ ≤ Real.exp B * (1 + ‖v‖) ^ Q
def aux_sym_9090 (B : ℝ) (k : ℕ) (a : ℂ) (x : κ → ℂ) : Prop := ∃ P : Polynomial (MvPolynomial κ aux_sym_924), P.Monic ∧ P.eval₂ (aux_sym_3994 x) a = 0 ∧
  ∀ σ v t, P.eval₂ (aux_sym_4847 σ v) t = 0 → ‖t‖ ≤ Real.exp B * (1 + ‖v‖) ^ k
end
def mvpolyCardDef_18 : Prop := ∀ e n, ∃ c : ℕ, ∀ (κ Λ : Type) [Fintype κ] [Fintype Λ] (ω : κ → ℂ) (j : Fin e → κ) (Q k k' : ℕ) (B : ℝ)
  (a a' p h : MvPolynomial κ aux_sym_924) (b b' : Λ → MvPolynomial κ aux_sym_924), Fintype.card κ ≤ n → Fintype.card Λ ≤ Q → k ≤ Q → 0 < k → 0 ≤ B →
  AlgebraicIndependent aux_sym_4014 (ω ∘ j) → (∀ o, aux_sym_9152 Q (ω ∘ j) (ω o) ∧ aux_sym_9090 B Q (ω o) (ω ∘ j)) → aux_sym_1601 B Q a → aux_sym_1601 B Q a' → aux_sym_3994 ω a' ≠ 0 →
  aux_sym_3994 ω p ≠ 0 → (∀ l, aux_sym_1601 B Q (b l) ∧ aux_sym_1601 B Q (b' l) ∧ aux_sym_3994 ω (b' l) ≠ 0) →
  (∀ i, ∃ l l', aux_sym_3994 ω (b l') ≠ 0 ∧ (aux_sym_3994 ω (b l') / aux_sym_3994 ω (b' l') - aux_sym_3994 ω (b l) / aux_sym_3994 ω (b' l)) * ω (j i) = aux_sym_3994 ω (b l') / aux_sym_3994 ω (b' l')) →
  (∀ N₀, ∃ N ≥ N₀, ∃ K ≥ 0, ∀ v ∈ aux_sym_9593 ω, aux_sym_3994 v a' ≠ 0 → aux_sym_3994 v p ≠ 0 → ∀ ρ : ℝ, 1 ≤ ρ →
    (∀ l, aux_sym_3994 v (b' l) ≠ 0 ∧ ‖aux_sym_3994 v (b l) / aux_sym_3994 v (b' l)‖ ≤ ρ) →
      ‖aux_sym_3994 v a / aux_sym_3994 v a'‖ ^ N * ‖aux_sym_3994 v p‖ ≤ K * ρ ^ (k * N + k') * ‖aux_sym_3994 v h‖) →
  ∃ d, d ≠ 0 ∧ aux_sym_1830 ((Q + B + 2) ^ c) d ∧ Le ((Q + B + 2) ^ c) k (d * (aux_sym_3994 ω a / aux_sym_3994 ω a'))
    fun o : Option Λ => o.elim 1 fun l => aux_sym_3994 ω (b l) / aux_sym_3994 ω (b' l)
def aux_sym_10778 {e : ℕ} (s : Fin (e + 1) → ℂ) (j : Fin e) : ℂ := s j.succ / s 0
def complexOptionDef_14 : Prop := auxDef_9058 fun c D _ M w z Δ => ∀ A (M' k : ℕ) a y, aux_sym_929 z A → 0 < M' → M ∣ M' → D.AuxStruct153 M' (w * k) a →
  AuxNs2107 D.X (fun x (o : Option _) => o.elim (a x) (aux_sym_10768 z A x)) y → aux_sym_10768 z A y 0 ≠ 0 ∧ AlgebraicIndependent aux_sym_4014 (aux_sym_10778 (aux_sym_10768 z A y)) ∧
    (IsIntegral (aux_decl_203 (aux_sym_10778 (aux_sym_10768 z A y))) (a y / aux_sym_10768 z A y 0 ^ k) → aux_sym_9152 ((Δ + M' + k + 2) ^ c) (aux_sym_10778 (aux_sym_10768 z A y)) (a y / aux_sym_10768 z A y 0 ^ k) ∧
      Int (Set.univ : Set Unit) aux_sym_4014 k (fun _ => a y / aux_sym_10768 z A y 0 ^ k) fun _ => (Fin.cons 1 (aux_sym_10778 (aux_sym_10768 z A y)) : Fin (aux_decl_190 D + 1) → ℂ))
def auxDef_13747 : Prop := complexDef_243 → complexOptionDef_14

section
variable {e : ℕ} (q : Fin e → MvPolynomial (Fin e) aux_sym_924) (x : Fin e → ℂ)
def aux_decl_474 (f : Fin e → ℂ) : Prop := ∀ j, aux_sym_3994 (x + Pi.single j (f j)) (q j) = 0
def aux_sym_5128 (B : ℝ) (w : ℕ) (a : ℂ) : Prop := (∀ O : ValuationSubring ℂ, ∃ f, aux_decl_474 q x f ∧ a * (∏ j, f j) ^ w ∈ O) ∧
  ∀ φ : ℂ ≃+* ℂ, ∃ f, aux_decl_474 q x f ∧ ‖φ (a * (∏ j, f j) ^ w)‖ ≤ Real.exp B
end
def complexNormDef_34 : Prop := ∀ (D : AuxStruct54) (M w : ℕ) β (s : aux_sym_3583 D.n ℝ → Fin (aux_decl_190 D + 1) → ℂ) a (𝒰 : Set _) (N : ℕ), 0 < M → 3 ∣ M → AuxStruct50 D β →
  (∀ j, D.AuxStruct153 M w (s · j)) → D.AuxStruct153 M w a → IsCoveringMapOn (fun p : D.X × ℂˣ => (p.2 : ℂ) • s p.1) 𝒰 →
  (∀ y ∈ D.X, ∀ l : ℂ, l • s y ∈ 𝒰 → aux_decl_357 D β s y ≠ 0) → ∃ K ≥ 0, ∀ y ∈ D.X, ∀ ψ : (Fin (aux_decl_190 D) → ℂ) → Fin (aux_decl_190 D) → ℂ, s y 0 ≠ 0 →
    ψ 0 = aux_sym_10778 (s y) → DifferentiableOn ℂ ψ (Metric.ball 0 1) → (∀ v ∈ Metric.ball 0 1, Fin.cons 1 (ψ v) ∈ 𝒰) →
      ‖a y‖ ^ (N * (aux_decl_190 D + 1)) * ‖s y 0 ^ (aux_decl_190 D + 1) * (fderiv ℂ ψ 0).det‖ ^ (w * (N + 1) * (aux_decl_190 D + 1) + 1) ≤
        K * ‖aux_decl_357 D β s y‖ ^ (w * (N + 1) * (aux_decl_190 D + 1))
def auxDef_12406 : Prop := complexDef_243 → aux_sym_10278.compactDef_4 → detComplexDerivDef → complexNormDef_34

end aux_sym_6671.aux_sym_7188.H
