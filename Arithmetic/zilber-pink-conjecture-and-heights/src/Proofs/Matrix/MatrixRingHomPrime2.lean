import Proofs.Matrix.MatrixDetRingHom40
import Proofs.IntermediateField.IntermediateFieldDetComplex
import Proofs.Matrix.MatrixPrime2
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [aux_sym_4729.AuxNs5718.aux_sym_703]
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_4504
open Matrix AuxStruct54
open aux_sym_7836 (AuxNs5604 AuxNs34 Eqv aux_sym_3395)
variable {D : AuxStruct54} {C : D.AuxNs171} {p : ℕ} [Fact p.Prime] {e : aux_sym_6649 D C p}
def primeComplexDef_17 (S : aux_sym_10109) : Prop := ∀ D, Top.auxDef_13952 D → aux_sym_4729.Y.aux_sym_2678 ((aux_sym_4729.AuxNs5718.aux_sym_9593 S D).aux_decl_400 (aux_sym_4729.Y.aux_sym_10453 D)) (aux_sym_4729.Y.aux_sym_326 1) aux_sym_4729.Y.aux_sym_10453 fun (g : AuxStruct292 D (S.C D)) => aux_sym_4729.Y.aux_sym_2678 ((aux_sym_4729.AuxNs5718.aux_sym_9593 S D).aux_decl_400 (aux_sym_4729.Y.aux_sym_10453 D)) (aux_sym_4729.Y.aux_sym_326 1) aux_sym_4729.Y.aux_sym_10453 fun (c : ℕ) => aux_sym_4729.Y.aux_sym_2678 ((aux_sym_4729.AuxNs5718.aux_sym_9593 S D).aux_decl_400 (aux_sym_4729.Y.aux_sym_10453 D)) (aux_sym_4729.Y.aux_sym_326 1) aux_sym_4729.Y.aux_sym_10453 fun (ζ : ℂ) => IsAlgebraic ℚ ζ ∧ ∀ (p : ℕ) [Fact p.Prime] (v : AuxNs5604 p),
  c < p → AuxNs2424.aux_sym_7783 v → v.σ ζ = ζ → ∃ e : aux_sym_6649 D (S.C D) p, e.v = v ∧ e.toAuxStruct292 = g
def ringHomDef_30 : Prop := AuxNs5550 (h_step_10426 := (aux_sym_4729.Y.aux_sym_326 4)) (Sₜ := aux_sym_4729.Y.AuxStruct232.top) fun {_ _ p _} e _ => ∀ M, ∀ a ∈ e.𝒜 M, (∃ φ, AuxNs6498.Lift a φ) ∧ ∀ φ, AuxNs6498.Lift a φ →
  (e.aux_sym_78 a φ).AuxNs149 p e.H e.μ ⊤ ∧ ∀ φ', AuxNs6498.Lift a φ' → ∀ (A : Type) [CommRing A] (ψ : A →+* A) x G, AuxNs4262 p A → Lift p ψ →
    aux_sym_7528 p e.H (e.aux_sym_78 a φ) ψ x G → aux_sym_7528 p e.H (e.aux_sym_78 a φ') ψ x G
def coprimeDef_27 : Prop := AuxNs5550 (h_step_10426 := (aux_sym_4729.Y.aux_sym_326 10)) (Sₜ := aux_sym_4729.Y.AuxStruct232.top) fun {D C p _} e c => (∀ S ∈ ({aux_sym_2902 D p, e.aux_sym_6952} ∪ {S | ∃ M, S = aux_sym_8795 D p M} : Set (Set _)), 1 ∈ S ∧
    ∀ a ∈ S, IsUnit a ∧ a⁻¹ ∈ S ∧ ∀ b ∈ S, a * b ∈ S) ∧ e.aux_sym_6952 ⊆ aux_sym_2902 D p ∧
  (∀ a ∈ aux_sym_2902 D p, (∃ N, AuxNs3969 N a) ∧ ∃ d α, Nat.Coprime d p ∧ AuxNs6498.aux_sym_10430 D D d α ∧ (aux_sym_4055 p α)⁻¹ * a ∈ aux_sym_8795 D p 3) ∧
  (∀ y y' u, C.AuxNs1714 e.v.σ y y' u → ∃ u' ∈ aux_sym_8795 D p 3, AuxNs6770 u u') ∧
  ∀ (q : {q : Nat.Primes // q.1 ≠ p}) (h : aux_sym_3583 D.n ℚ_[q.1.1]), AuxNs2521.aux_sym_9732 D q.1.1 h → ∃ τ ∈ e.aux_sym_6952,
    (∀ q', q' ≠ q → τ.map (· q') = 1) ∧ ∀ (x : aux_sym_3583 D.n ℚ_[q.1.1]) (i : ℤ), ad D.L _ h *ᵥ x = (i : ℚ_[q.1.1]) • x →
      τ.map (· q) *ᵥ x = (q.1.1 : ℚ_[q.1.1]) ^ (c * i) • x
def auxDef_6625 : Prop := AuxNs5550 (h_step_10426 := (aux_sym_4729.Y.aux_sym_326 11)) (Sₜ := aux_sym_4729.Y.AuxStruct232.top) fun {D _ p _} e _ => (∀ P : aux_sym_3628 e, P.AuxNs149 → aux_sym_22 P P ∧ (∃ E c x, aux_sym_6738 (⟨P.y, P.a, E⟩ : aux_sym_3628 e) c x 1) ∧
    (∃ Q b, aux_sym_22 P Q ∧ aux_sym_7954 Q 1 b) ∧ ∀ k ∈ aux_sym_8795 D p 3, aux_sym_22 P (P.aux_decl_212 k) → k = 1) ∧
  (∀ P Q : aux_sym_3628 e, (Eq P Q → Eq Q P) ∧ (aux_sym_22 P Q → aux_sym_22 Q P ∧ (∀ T, aux_sym_22 Q T ∨ Eq Q T → aux_sym_22 P T) ∧
    ∀ η ∈ aux_sym_2902 D p, aux_sym_22 (P.aux_decl_212 η) (Q.aux_decl_212 η))) ∧
  ∀ (P : aux_sym_3628 e) c x h, aux_sym_6738 P c x h → (∀ η ∈ e.aux_sym_6952, ∃ c' x' h', aux_sym_6738 (P.aux_decl_212 η) c' x' h') ∧ (∀ Q c' x' h', aux_sym_22 P Q → aux_sym_6738 Q c' x' h' →
      ∃ x'' h'', aux_sym_6738 Q c x'' h'' ∧ ∀ f, e.v.ν (x'' f - x f).1 < 1) ∧ (∀ x', (∀ f, e.v.ν (x' f - x f).1 < 1) → ∀ h',
      ∃ Q, aux_sym_22 P Q ∧ aux_sym_6738 Q c x' h') ∧ (∀ Q, aux_sym_22 P Q → aux_sym_6738 Q c x h → Eq P Q) ∧
    ∀ η ∈ e.aux_sym_6952, ∀ c' x' h', aux_sym_6738 (P.aux_decl_212 η) c' x' h' → ∃ k ∈ aux_sym_5566.G e.H ⊤ e.w.V.toSubring, AuxNs6441 e.H e.μ k ∧ h = h' * k
def auxDef_715 : Prop := AuxNs5550 (h_step_10426 := (aux_sym_4729.Y.aux_sym_326 13)) (Sₜ := aux_sym_4729.Y.AuxStruct232.top) fun {_ _ p _} e _ => (∀ P Q : aux_sym_3628 e, aux_sym_7106 P Q → aux_sym_7106 Q P ∧ (∀ T, aux_sym_7106 Q T ∨ Eq Q T → aux_sym_7106 P T) ∧
    (∀ η ∈ e.aux_sym_6952, aux_sym_7106 (P.aux_decl_212 η) (Q.aux_decl_212 η)) ∧ (∀ g, aux_sym_7106 (P.aux_sym_53 g) (Q.aux_sym_53 g)) ∧
    ∀ c x h c' x' h', aux_sym_6738 P c x h → aux_sym_6738 Q c' x' h' → IsUnit h → AuxNs6441 e.H e.μ (h⁻¹ * h') → Eq P Q) ∧
  ∀ (P : aux_sym_3628 e) h b, aux_sym_7954 P h b → aux_sym_7106 P P ∧ (∃ k ∈ aux_sym_5566.G e.H ⊤ e.W.toSubring, h⁻¹ * b * h.map e.σ = k * e.H.aux_sym_9569 e.μ e.ϖ) ∧
    (∀ η ∈ e.aux_sym_6952, ∃ h', aux_sym_7954 (P.aux_decl_212 η) h' b ∧ e.AuxNs4741 h h') ∧
    (∀ g ∈ aux_sym_5566.G e.H ⊤ ⊤, aux_sym_7954 (P.aux_sym_53 g) (g * h) (g * b * (g.map e.σ)⁻¹)) ∧
    (∀ Q h' b', aux_sym_7954 Q h' b' → (aux_sym_7106 P Q → b = b' ∧ e.AuxNs4741 h h') ∧ (aux_sym_22 P Q → ∃! g, g ∈ aux_sym_5566.G e.H ⊤ ⊤ ∧ aux_sym_7106 P (Q.aux_sym_53 g))) ∧
    ∀ Z, AuxNs1402 e.H e.μ ⊤ Z → (∀ i, e.v.ν (Z i) ^ (p - 1) < (p : ℝ)⁻¹) →
      ∃ Q c x h', aux_sym_7106 P Q ∧ aux_sym_6738 Q c x h' ∧ AuxNs6441 e.H e.μ (h'⁻¹ * (e.C h * ex e.H Z))
def ringHomDef_84 : Prop := AuxNs5550 (h_step_10426 := (aux_sym_4729.Y.aux_sym_326 11)) (Sₜ := aux_sym_4729.Y.AuxStruct232.top) fun e _ => ∀ (f : ℕ) (P : aux_sym_3628 e), (∀ c x h, aux_sym_6738 P c x h → ∃ P', aux_sym_8668 (e.v.σ ^ f) P P') ∧
  ∀ P', aux_sym_8668 (e.v.σ ^ f) P P' → (∀ Q Q', aux_sym_8668 (e.v.σ ^ f) Q Q' → (Eq P Q → Eq P' Q') ∧ (aux_sym_22 P Q → aux_sym_22 P' Q') ∧ (aux_sym_7106 P Q → aux_sym_7106 P' Q')) ∧
    (∀ η ∈ e.aux_sym_6952, aux_sym_8668 (e.v.σ ^ f) (P.aux_decl_212 η) (P'.aux_decl_212 η)) ∧
    (∀ g, aux_sym_8668 (e.v.σ ^ f) (P.aux_sym_53 g) (P'.aux_sym_53 (g.map (e.σ ^ f : e.K ≃+* e.K)))) ∧
    (∀ P'', aux_sym_8668 e.v.σ P' P'' → aux_sym_8668 (e.v.σ ^ (f + 1)) P P'') ∧
    ∀ h b, aux_sym_7954 P h b → aux_sym_7954 P' (h.map (e.σ ^ f : e.K ≃+* e.K)) (b.map (e.σ ^ f : e.K ≃+* e.K))
def finsetCardDef_35 : Prop := AuxNs5550 (h_step_10426 := (aux_sym_4729.Y.aux_sym_326 14)) (Sₜ := aux_sym_4729.Y.AuxStruct232.top) fun {D _ p _} e c => ∀ (M N : ℕ) γ θ (ι : Type) (s : Finset ι) (P : ι → aux_sym_3628 e) (a : ι → aux_sym_5046 D.n (aux_sym_1633 p)),
  AuxNs34 p M → (M * N * p) ^ c < s.card → θ ∈ aux_sym_2902 D p → (∀ i ∈ s, aux_sym_1963 (P i) γ ∧ aux_sym_22 (P i) ((P i).aux_decl_212 θ) ∧
    a i ∈ aux_sym_2902 D p ∧ AuxNs3969 1 ((a i)⁻¹ * γ * a i) ∧ AuxNs3969 N ((a i)⁻¹ * θ * a i)) → ∃ i ∈ s, ∃ j ∈ s, i ≠ j ∧ ∃ κ ∈ aux_sym_8795 D p M,
      let η := a i * κ * (a j)⁻¹
      η ∈ e.aux_sym_6952 ∧ η * γ = γ * η ∧ η * θ = θ * η ∧ aux_sym_22 ((P i).aux_decl_212 η) (P j)
def auxDef_9384 : Prop := AuxNs5550 (h_step_10426 := (aux_sym_4729.Y.aux_sym_326 13)) (Sₜ := aux_sym_4729.Y.AuxStruct232.top) fun e _ => ∀ Λ (P : aux_sym_3628 e) h b h', aux_sym_7954 P h b → e.AuxNs4741 h h' → h' ∈ aux_sym_5566.G e.H Λ ⊤ →
  (∃ k ∈ aux_sym_5566.G e.H Λ e.W.toSubring, h'⁻¹ * b * h'.map e.σ = k * e.H.aux_sym_9569 e.μ e.ϖ) → ∃ Δ : AuxNs444 Λ P, Δ.h = h'
def complexDef_660 (S : aux_sym_10109) : Prop := ∀ D, Top.auxDef_13952 D → aux_sym_4729.Y.aux_sym_2678 ((aux_sym_4729.AuxNs5718.aux_sym_9593 S D).aux_decl_400 (aux_sym_4729.Y.aux_sym_10453 D)) (aux_sym_4729.Y.aux_sym_326 3) aux_sym_4729.Y.aux_sym_10453 fun (c : ℕ) => aux_sym_4729.Y.aux_sym_2678 ((aux_sym_4729.AuxNs5718.aux_sym_9593 S D).aux_decl_400 (aux_sym_4729.Y.aux_sym_10453 D)) (aux_sym_4729.Y.aux_sym_326 3) aux_sym_4729.Y.aux_sym_10453 fun (ζ : ℂ) => 0 < c ∧ IsAlgebraic ℚ ζ ∧ ∀ p (v : AuxNs5604 p) x 𝔱 (f : ℕ) u,
  c < p → v.σ ζ = ζ → c ∣ f → AuxNs6081 D 𝔱 x →
  (S.C D).AuxNs1714 (v.σ ^ f) x x u → ∃ δ, AuxNs742 D 𝔱 δ ∧ IsIntegral ℤ ((p : ℚ) ^ f • δ) ∧ ∀ M, AuxNs34 p M → Eqv p M δ (aux_sym_3395 (u M))
def primeDef_62 : Prop := ∀ (D : AuxStruct54) (r₀ : ℕ), 0 < r₀ → aux_sym_4729.Y.aux_sym_2678 ((aux_sym_4729.Y.aux_sym_10453 D).aux_decl_400 (aux_sym_4729.Y.aux_sym_10453 r₀)) (aux_sym_4729.Y.aux_sym_326 4) aux_sym_4729.Y.aux_sym_10453 fun (c : ℕ) => 0 < c ∧ ∀ (p : ℕ) [Fact p.Prime] x 𝔱 δ' (g : aux_sym_5046 D.n (aux_sym_1633 p)) (f : ℕ),
  0 < f → AuxNs6081 D 𝔱 x → AuxNs742 D 𝔱 δ' → Lie.AuxNs120 D.L g → (∀ a ∈ 𝔱, (g *ᵥ fun i _ => (a i : ℚ_[_])) = fun i _ => (a i : ℚ_[_])) →
  g ^ f = aux_sym_4055 p δ' → ∃ δ, AuxNs742 D 𝔱 δ ∧ δ ^ f = δ' ^ c ∧ ∀ q, q.1.1 ∣ r₀ → (aux_sym_4055 p δ).map (· q) = (g ^ c).map (· q)
end aux_sym_6671.aux_sym_4504
