import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly36
import Proofs.MvPolynomial.MvpolyPolyMatrixNeZero3
import Proofs.NumberField.NumberFieldMatrixLinearMapNeZero
set_option autoImplicit false

noncomputable section
namespace aux_sym_3085
open AuxNs1944 aux_sym_2950.T AuxNs2092.K aux_sym_1701 aux_sym_9917 aux_sym_4240 aux_sym_4240.aux_sym_7528 Matrix Module
open scoped ComplexOrder
section
variable {g : ℕ} {I G : Type} [Fintype I] [AddCommGroup G]
structure aux_sym_10109 (e : Q →+* ℂ) (Λ : AddSubgroup (Fin g → ℂ)) (u : AddSubgroup ((Fin g → ℂ) × G)) (H : Matrix (Fin g) (Fin g) ℂ)
    (y : G → I → Q) : Prop where
  ex : ∃ ϑ, aux_sym_3548 Λ H ϑ ∧ (∀ z, ϑ z ≠ 0) ∧ ∀ z a, (z, a) ∈ u → ∃ c : ℂ, ϑ z = c • (e ∘ y a)
structure Base (Λ : AddSubgroup (Fin g → ℂ)) (u : AddSubgroup ((Fin g → ℂ) × G)) : Prop where
  aux_sym_5846 : AuxNs420 Λ
  aux_sym_3763 : ∃ (n : ℕ) (Λ' : _) (f : _ → Fin n → ℂ), Λ ≤ Λ' ∧ aux_sym_5356 (RingHom.id ℂ) Λ' f
  aux_sym_1139 : ∀ a, ∃ z, (z, a) ∈ u
  ker : (∀ z, (z, 0) ∈ u ↔ z ∈ Λ) ∧ ∀ a, (0, a) ∈ u → a = 0
  tor : ∀ z (n : ℕ), n ≠ 0 → n • z ∈ Λ → ∃ a, (z, a) ∈ u
def aux_sym_8954 {I' : Type} (y : G → I → Q) (y' : G → I' → Q) : Prop := ∀ η ≠ 0, ∀ η' ≠ 0,
  (∀ P : MvPolynomial (I ⊕ I') Q, (∀ a (n : ℕ) (c c' : Q), n ≠ 0 → n • a = 0 → P.eval (Sum.elim (c • y a) (c' • y' a)) = 0) →
    P.eval (Sum.elim η η') = 0) ↔ ∃ a, aux_sym_5591 η (y a) ∧ aux_sym_5591 η' (y' a)
end
def auxDef_9744 (P : ∀ {g : ℕ} {G : Type} [AddCommGroup G], (Q →+* ℂ) → AddSubgroup (Fin g → ℂ) → AddSubgroup ((Fin g → ℂ) × G) → Prop) :
    Prop := ∀ (g : ℕ) (G : Type) [AddCommGroup G] e Λ (u : AddSubgroup ((Fin g → ℂ) × G)), Base Λ u → P e Λ u

def auxDef_9684 : Prop := ∀ g, 0 < g → 9 * (1 + aux_sym_8248 1 g) * (aux_sym_8248 5 (ack 5 g) + ack 7 (8 * g)) ≤ ack 8 g ∧ 9 * ack 6 (g + 9) ^ 2 ≤ ack 7 g ∧
  ∀ d, 17 * ack 8 (ack 5 g + aux_sym_8248 1 g * d) ≤ ack 11 (g + d)
def auxDef_10406 : Prop := ∀ (E I I' J : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] [Fintype I] [Fintype I']
  [Fintype J] (e : Q →+* ℂ) (α : E → I → ℂ) (β : E → I' → ℂ) (f : E → J → ℂ) (C : Set E), Differentiable ℂ α → Differentiable ℂ β →
  (∀ z, α z ≠ 0 ∧ β z ≠ 0) → Cone Set.univ f → IsCompact C →
  (∀ z, ∃ w ∈ C, ∃ c c' : ℂ, α z = c • α w ∧ β z = c • β w ∧ f z = c' • f w) →
    ∃ B : ℝ, ∀ z a b (s t : ℂ), α z = s • (e ∘ a) → β z = t • (e ∘ b) → |ht a - ht b| ≤ B
def auxDef_578 : Prop := auxDef_9744 fun {_ G} _ e Λ u => ∀ (I : Type) [Fintype I] H (y : G → I → Q), aux_sym_10109 e Λ u H y →
  aux_sym_5642 (ht ∘ y) ∧ ∃ C, ∀ a, |ht (y a) + ht (y (-a)) - 2 * aux_sym_7115 (ht ∘ y) a| ≤ C
def auxDef_5761 : Prop := auxDef_9744 fun {_ G} _ e Λ u => ∀ (I₁ I₂ I : Type) [Fintype I₁] [Fintype I₂] [Fintype I] H₁ H₂ H (y₁ : G → I₁ → Q)
  (y₂ : G → I₂ → Q) (y : G → I → Q) (j k : ℕ), aux_sym_10109 e Λ u H₁ y₁ → aux_sym_10109 e Λ u H₂ y₂ → aux_sym_10109 e Λ u H y → j • H₁ + H₂ = k • H →
    ∀ a, j * aux_sym_7115 (ht ∘ y₁) a ≤ k * aux_sym_7115 (ht ∘ y) a
def auxDef_9101 : Prop := auxDef_9744 fun {_ G} _ e Λ u => ∀ (I I' : Type) [Fintype I] [Fintype I'] H H' ϑ (y : G → I → Q) (y' : G → I' → Q),
  aux_sym_3548 Λ H ϑ → (∀ z, ϑ z ≠ 0) → (∀ z a, (z, a) ∈ u → ∃ c : ℂ, ϑ z = c • (e ∘ y a)) →
  (∀ z (c : ℂ) η, ϑ z = c • (e ∘ η) → ∃ a, (z, a) ∈ u) → aux_sym_10109 e Λ u H' y' → aux_sym_8954 y y'
def ringHomDef_59 : Prop := ∀ (G I I' : Type) [AddCommGroup G] [Fintype I] [Fintype I'] (y : G → I → Q) (z : G → I' → Q) (s : Q ≃+* Q)
  (ρ : G ≃+ G), (∀ a, y a ≠ 0 ∧ z a ≠ 0) → (∀ a b, aux_sym_5591 (y a) (y b) → a = b) → aux_sym_8954 y z → (∀ a, aux_sym_5591 (y (ρ a)) (s ∘ y a)) →
    (∀ S, aux_decl_224 y S ⊆ aux_decl_224 z S ∧ aux_decl_224 y S ⊆ aux_decl_224 (fun a => aux_sym_4751 (z (ρ a)) (s ∘ z a)) S) ∧
      ((∀ a, IsOfFinAddOrder a → aux_sym_5591 (z (ρ a)) (s ∘ z a)) → ∀ a, aux_sym_5591 (z (ρ a)) (s ∘ z a))
structure aux_sym_7939 {h : ℕ} {T : Type} [AddCommGroup T] (e : Q →+* ℂ) (W : Matrix (Fin h) (Fin h) ℂ) (x : T → aux_sym_6119 (Fin h) 4 → Q)
    (τ : aux_sym_9092 (Fin h) →+ T) (ρ : T →+ V (Fin h) ⧸ aux_sym_5109 h) : Prop where
  inj : Function.Injective ρ
  tor : ∀ a, ρ (τ a) = aux_sym_152 a
  val : ∀ t (v : V (Fin h)), ρ t = v → ∃ c : ℂ, aux_sym_317 4 W v = c • (e ∘ x t)
  all : ∀ (v : V (Fin h)) (c : ℂ) η, aux_sym_317 4 W v = c • (e ∘ η) → ∃ t, ρ t = v
def aux_decl_752 (P : ∀ {h : ℕ}, (Q →+* ℂ) → Matrix (Fin h) (Fin h) ℂ → (ℚ → Q) → (aux_sym_9092 (Fin h) → Q) → Prop) : Prop :=
  ∀ h e (W : Matrix (Fin h) (Fin h) ℂ) c ε θ, aux_sym_6412 e W c ε θ → P e W ε θ
def auxDef_5044 (P : ∀ {h : ℕ} {T : Type} [AddCommGroup T], (T → aux_sym_6119 (Fin h) 4 → Q) → (aux_sym_9092 (Fin h) → aux_sym_6119 (Fin h) 4 → Q) →
    (aux_sym_9092 (Fin h) →+ T) → Prop) : Prop := aux_decl_752 fun e W ε θ => ∀ (T : Type) [AddCommGroup T] x τ ρ, aux_sym_7939 (T := T) e W x τ ρ → P x (aux_sym_10744 4 ε θ) τ
def auxDef_2992 : Prop := aux_decl_752 fun e W ε θ => (∃ L, AuxNs124 (aux_sym_10744 4 ε θ) L) ∧ ∃ (T : Type) (_ : AddCommGroup T) (x τ ρ : _), aux_sym_7939 (T := T) e W x τ ρ
def auxDef_4336 : Prop := auxDef_5044 fun x ξ τ => (∀ a b, aux_sym_5591 (x a) (x b) → a = b) ∧ (∀ a, aux_sym_5591 (ξ a) (x (τ a))) ∧ (∀ b, b ∈ aux_decl_224 x (Set.range τ)) ∧
  ∀ L, AuxNs124 ξ L → aux_decl_75 x L
def auxDef_5954 : Prop := auxDef_5044 fun x _ _ => aux_sym_7951 x
def AuxNs34 {h : ℕ} (k : aux_sym_789) (ε : ℚ → Q) (θ : aux_sym_9092 (Fin h) → Q) (R : (Q ≃ₐ[k] Q) → ℕ → (aux_sym_9092 (Fin h) →ₗ[ℚ] aux_sym_9092 (Fin h)) → Prop) : Prop :=
  ∀ (s : Q ≃ₐ[k] Q) (N : ℕ), N ≠ 0 → ∃ U, aux_sym_2950.aux_decl_536 ε θ s (32 * N) U ∧ (∀ a, 32 • a ∈ AuxStruct291 _ → U a - a ∈ AuxStruct291 _) ∧ R s N U
def algHomDef_233 : Prop := aux_decl_752 fun {h} _ _ ε θ => ∀ k, (AuxNs34 k ε θ fun _ _ _ => True) → AuxNs104 k (16 ^ h) (aux_sym_10744 4 ε θ) ∧
  ∀ (s : Q ≃ₐ[k] Q) N U a, N ≠ 0 → aux_sym_2950.aux_decl_536 ε θ s (32 * N) U → (∀ a, 32 • a ∈ AuxStruct291 _ → U a - a ∈ AuxStruct291 _) → N • a ∈ AuxStruct291 _ →
    s ∘ aux_sym_10744 4 ε θ a = aux_sym_10744 4 ε θ (U a)
def AuxNs1704 {g h : ℕ} (Ω : Matrix (Fin g) (Fin g) ℂ) (W : Matrix (Fin h) (Fin h) ℂ) (C : ℕ) (y : aux_sym_9092 (Fin g) →ₗ[ℚ] aux_sym_9092 (Fin h)) : Prop :=
  ∃ N : Matrix _ _ ℂ, (∀ a, aux_sym_5201 W (aux_sym_152 (y a)) = N *ᵥ aux_sym_5201 Ω (aux_sym_152 a)) ∧ ∀ a a' b b', aux_sym_5201 Ω a' = Complex.I • aux_sym_5201 Ω a →
    aux_sym_5201 W b = N *ᵥ aux_sym_5201 Ω a → aux_sym_5201 W b' = N *ᵥ aux_sym_5201 Ω a' → sym b' b ≤ C * sym a' a
def AuxNs1962 : Prop := aux_decl_752 fun {h} _ W ε θ => ∀ k : aux_sym_789, FiniteDimensional ℚ k → (AuxNs34 k ε θ fun _ _ _ => True) →
  ∀ y : aux_sym_9092 (Fin h) →ₗ[ℚ] aux_sym_9092 (Fin h), matrixComplexDef_58 W W y → (∀ l ∈ AuxStruct291 _, y l ∈ AuxStruct291 _) →
    y ∈ AddSubgroup.closure {y' | AuxNs1704 W W ((2 * finrank ℚ k) ^ ack 7 h) y' ∧ ∀ l ∈ AuxStruct291 _, y' l ∈ AuxStruct291 _}

def complexDef_511 : Prop := ∀ g (Λ : AddSubgroup (Fin g → ℂ)) (H : Matrix (Fin g) (Fin g) ℂ), AuxNs420 Λ → H.PosDef →
  (∀ l ∈ Λ, ∀ l' ∈ Λ, ∃ n : ℤ, (aux_sym_106 H l l').im = n) → ∃ (Ω N : Matrix (Fin g) (Fin g) ℂ) (n : ℕ), aux_sym_4990 Ω ∧ N.det ≠ 0 ∧ n ≠ 0 ∧
    (∀ a, N *ᵥ aux_sym_5201 Ω a ∈ Λ → a ∈ aux_sym_5109 g) ∧ (∀ a ∈ aux_sym_5109 g, N *ᵥ aux_sym_5201 Ω (n • a) ∈ Λ) ∧
    ∀ a b, sym a b = (aux_sym_106 H (N *ᵥ aux_sym_5201 Ω a) (N *ᵥ aux_sym_5201 Ω b)).im
def aux_sym_4394 : Prop := ∀ (K : aux_sym_789) [NumberField K] (A : AuxNs4256 K) (e : Q →+* ℂ) (ε : ℚ → Q) g Ω (j : V (Fin g) →+ AuxStruct232 A e), (∀ t : ℚ, e (ε t) = ex t) → aux_sym_1065 A Ω j →
  ∃ (M : AuxStruct297) (_ : NumberField M) (X : Ab M e ε (Fin g)) (π : _), X.Ω = Ω ∧ aux_sym_3305 A X π ∧ ∀ a, AuxNs372.aux_sym_3628.map A e rfl (π a) = j (aux_sym_152 a)
def auxDef_8021 : Prop := ∀ g h (Λ : AddSubgroup (Fin g → ℂ)) (W : Matrix (Fin h) (Fin h) ℂ) (N : Matrix (Fin h) (Fin g) ℂ), aux_sym_4990 W →
  (∀ l ∈ Λ, ∃ b ∈ aux_sym_5109 h, aux_sym_5201 W b = N *ᵥ l) → ∃ H ϑ, aux_sym_3548 Λ H ϑ ∧ (∀ z w b b', aux_sym_5201 W b = N *ᵥ z → aux_sym_5201 W b' = N *ᵥ w →
    (aux_sym_106 H z w).im = 16 * sym b b') ∧ ∀ z b, aux_sym_5201 W b = N *ᵥ z → ∃ κ : ℂ, κ ≠ 0 ∧ ϑ z = κ • aux_sym_317 4 W b
def auxDef_9491 : Prop := auxDef_9744 fun {_ G} _ e Λ u => ∀ (I I' : Type) [Fintype I] [Fintype I'] H H' (ϑ : _ → I → ℂ) (h_step_43419 : _ → I' → ℂ) (y : G → I → Q),
  aux_sym_3548 Λ H ϑ → aux_sym_3548 Λ H' h_step_43419 → (∀ z, ϑ z ≠ 0 ∧ h_step_43419 z ≠ 0) → (∀ z a, (z, a) ∈ u → ∃ c : ℂ, ϑ z = c • (e ∘ y a)) →
  (∀ z w (c : ℂ), ϑ z = c • ϑ w → z - w ∈ Λ) → (∀ z (n : ℕ), n ≠ 0 → n • z ∈ Λ → ∃ (c : ℂ) (η : _), h_step_43419 z = c • (e ∘ η)) →
    ∀ z a, (z, a) ∈ u → ∃ (c : ℂ) (η : _), h_step_43419 z = c • (e ∘ η)
def auxDef_7185 : Prop := auxDef_9744 fun {g G} _ e Λ u => ∀ (I : Type) [Fintype I] H (y : G → I → Q) (Γ : AddSubgroup G), aux_sym_10109 e Λ u H y →
  ∃ (U : Submodule ℂ (Fin g → ℂ)) (N : ℕ), N ≠ 0 ∧ (∀ z ∈ U, z ∈ Submodule.span ℝ (U ∩ Λ : Set _)) ∧
    ∀ z a, (z, a) ∈ u → (z ∈ U → a ∈ aux_decl_224 y Γ) ∧ (a ∈ Γ → ∃ l ∈ Λ, N • z - l ∈ U)
def auxDef_6731 : Prop := auxDef_9744 fun {g G} _ e Λ u => ∀ (I : Type) [Fintype I] H ϑ (y : G → I → Q) (U : Submodule ℂ (Fin g → ℂ)) (n : ℕ),
  aux_sym_3548 Λ H ϑ → (∀ z, ϑ z ≠ 0) → (∀ z a, (z, a) ∈ u → ∃ c : ℂ, ϑ z = c • (e ∘ y a)) → (∀ z w (c : ℂ), ϑ z = c • ϑ w → z - w ∈ Λ) →
  n ≠ 0 → (∀ z ∈ U, z ∈ Submodule.span ℝ (U ∩ Λ : Set _)) → (∀ b, b ∈ aux_decl_224 y {a | ∃ z, ∃ l ∈ Λ, (z, a) ∈ u ∧ n • z - l ∈ U}) → U = ⊤

end aux_sym_3085
