import Proofs.NumberField.NumberFieldMatrixDet2
import Proofs.NumberField.NumberFieldMatrixFinrank28
import Proofs.NumberField.NumberFieldFinrankLinIndep
import Proofs.Scheme.SchemeNumberFieldMatrix
set_option autoImplicit false

noncomputable section
namespace aux_sym_3085
open CategoryTheory AlgebraicGeometry AuxNs1944 aux_sym_2950.T AuxNs2092.K aux_sym_1701 aux_sym_9917 aux_sym_4240 aux_sym_4240.aux_sym_7528 Matrix Module
open Fintype (card)
open aux_sym_5167.aux_sym_6953 (AuxNs6036)
section
variable {g : ℕ} {I G : Type} [Fintype I] [AddCommGroup G] (e : Q →+* ℂ) (Λ : AddSubgroup (Fin g → ℂ))
  (u : AddSubgroup ((Fin g → ℂ) × G)) (H : Matrix (Fin g) (Fin g) ℂ)
structure aux_decl_960 (ϑ : (Fin g → ℂ) → I → ℂ) (y : G → I → Q) : Prop where
  base : Base Λ u
  aux_sym_6746 : aux_sym_3548 Λ H ϑ
  ne : ∀ z, ϑ z ≠ 0
  val : ∀ z a, (z, a) ∈ u → ∃ c : ℂ, ϑ z = c • (e ∘ y a)
  inj : ∀ z w (c : ℂ), ϑ z = c • ϑ w → z - w ∈ Λ
  all : ∀ z (c : ℂ) η, ϑ z = c • (e ∘ η) → ∃ a, (z, a) ∈ u
def AuxStruct23 (Γ : Set G) : Prop := ∀ N : Matrix (Fin g) (Fin g) ℂ, (∀ l ∈ Λ, N *ᵥ l ∈ Λ) → ∀ z, ∀ a ∈ Γ, (z, a) ∈ u → ∃ a' ∈ Γ, (N *ᵥ z, a') ∈ u
structure aux_sym_8115 (W : Matrix (Fin g) (Fin g) ℂ) (ρ : G →+ auxDef_1707 g) : Prop where
  sg : aux_sym_4990 W
  aux_sym_5846 : ∀ a, aux_sym_5201 W a ∈ Λ ↔ a ∈ aux_sym_5109 g
  aux_sym_8744 : ∀ a t, (aux_sym_5201 W a, t) ∈ u ↔ ρ t = a
  form : ∀ a b, (aux_sym_106 H (aux_sym_5201 W a) (aux_sym_5201 W b)).im = 16 * sym a b
def auxDef_5809 (ϑ : (Fin g → ℂ) → I → ℂ) : Prop := ∀ f : (Fin g → ℂ) → ℂ, Differentiable ℂ f →
  (∀ l ∈ Λ, ∀ z, f (z + l) = Complex.exp (Real.pi * (aux_sym_106 H z l + aux_sym_106 H l l / 2)) * f z) → ∃ c : I → ℂ, ∀ z, f z = c ⬝ᵥ ϑ z
end
def auxDef_8161 (P : ∀ {g : ℕ} {I G : Type} [Fintype I] [AddCommGroup G], (Q →+* ℂ) → AddSubgroup (Fin g → ℂ) →
    AddSubgroup ((Fin g → ℂ) × G) → Matrix (Fin g) (Fin g) ℂ → ((Fin g → ℂ) → I → ℂ) → (G → I → Q) → Prop) : Prop :=
  ∀ (g : ℕ) (I G : Type) [Fintype I] [AddCommGroup G] e Λ (u : AddSubgroup ((Fin g → ℂ) × G)) H ϑ (y : G → I → Q),
    aux_decl_960 e Λ u H ϑ y → P e Λ u H ϑ y

def auxDef_3631 : Prop := aux_decl_752 fun e W _ _ => ∀ (T : Type) [AddCommGroup T] x τ ρ, aux_sym_7939 (T := T) e W x τ ρ →
  ∃ Λ u H ϑ, aux_decl_960 e Λ u H ϑ x ∧ aux_sym_8115 Λ u H W ρ ∧ auxDef_5809 Λ H ϑ
def auxDef_5734 : Prop := auxDef_8161 fun {g _ G} _ _ _ _ _ _ _ y => (∀ R, 2 * g ≤ R → aux_sym_929 y R) ∧ {a : G | 2 • a = 0}.encard = (4 ^ g : ℕ)
def auxDef_10987 : Prop := auxDef_5044 fun x _ _ => ∃ J : Matrix _ _ Q, (∀ a, aux_sym_5591 (x (-a)) (J *ᵥ x a)) ∧ ∀ a, 2 • a = 0 → J *ᵥ x a = x a
def auxDef_5444 : Prop := ∀ (k : aux_sym_789) [NumberField k] (ι G : Type) [Fintype ι] [AddCommGroup G] (x : G → ι → Q) L, aux_decl_75 x L → (∀ i, AuxStruct101 k (L i)) →
  (∀ a b, aux_sym_5591 (x a) (x b) → a = b) → (∀ y ≠ 0, (∀ P, AuxNs6466 x P → P.eval y = 0) → ∃ a, aux_sym_5591 y (x a)) →
  (∀ P P', AuxNs6466 x (P * P') → AuxNs6466 x P ∨ AuxNs6466 x P') → (∀ (γ : Q ≃ₐ[k] Q) a, ∃ a', aux_sym_5591 (x a') (γ ∘ x a)) →
    ∃ (A : AuxNs6036 k) (c : AuxNs43 A (card ι)) (θ : AuxStruct92 A ≃+ G) (σ : Fin (card ι) ≃ ι),
      (∀ y, AuxNs6671 c y → ∀ P, aux_sym_5591 (y P) (x (θ P) ∘ σ)) ∧ (∀ a, aux_sym_9773 k (x a) → ∃ P, θ (up A P) = a) ∧ ∀ S : Set (AuxNs243 A),
        (∀ b, b ∈ aux_decl_224 x (θ '' (up A '' S))) → ∀ O : A.toOver.left.Opens, Nonempty O → ∃ P ∈ S, auxDef_76 P O
def complexDef_83 : Prop := auxDef_13530 fun _ _ _ x _ => ∀ e, ∃ (g : ℕ) (Λ : AddSubgroup (Fin g → ℂ)) (u H ϑ : _), aux_decl_960 e Λ u H ϑ x
def auxDef_13684 : Prop := auxDef_8161 fun {g _ G} _ _ e Λ u _ _ y => auxDef_8161 fun {g' _ G'} _ _ e' Λ' u' _ _ y' => e' = e →
  ∃ (Λ₂ : AddSubgroup (Fin (g + g') → ℂ)) (aux_sym_2424 : AddSubgroup (_ × (G × G'))) (H₂ : _), Base Λ₂ aux_sym_2424 ∧
    (aux_sym_10109 e Λ₂ aux_sym_2424 H₂ fun p => aux_sym_4751 (y p.1) (y' p.2)) ∧ ∀ z z', (Fin.append z z' ∈ Λ₂ ↔ z ∈ Λ ∧ z' ∈ Λ') ∧
      ∀ p, (Fin.append z z', p) ∈ aux_sym_2424 ↔ (z, p.1) ∈ u ∧ (z', p.2) ∈ u'
def matrixComplexDef_72 : Prop := (auxDef_8161 fun {_ _ G} _ _ e Λ u _ _ _ => auxDef_8161 fun {_ _ G'} _ _ e' Λ' u' H' _ y' => e' = e → ∀ N : Matrix _ _ ℂ,
    (∀ l ∈ Λ, N *ᵥ l ∈ Λ') → ∃ f : G →+ G', (∀ z a, (z, a) ∈ u → (N *ᵥ z, f a) ∈ u') ∧ aux_sym_10109 e Λ u (Nᴴ * H' * N) (y' ∘ f)) ∧
  auxDef_9744 fun {_ G} _ e Λ u => ∀ (I I' : Type) [Fintype I] [Fintype I'] H H' (y : G → I → Q) (y' : G → I' → Q), aux_sym_10109 e Λ u H y →
    aux_sym_10109 e Λ u H' y' → (aux_sym_10109 e Λ u (H + H') fun a => aux_sym_4751 (y a) (y' a)) ∧ (H = H' → aux_sym_7115 (ht ∘ y) = aux_sym_7115 (ht ∘ y')) ∧
      ∀ a, aux_sym_7115 (ht ∘ fun a => aux_sym_4751 (y a) (y' a)) a = aux_sym_7115 (ht ∘ y) a + aux_sym_7115 (ht ∘ y') a
def auxDef_6583 : Prop := auxDef_8161 fun {g _ G} _ _ e Λ u _ _ x => ∀ L (s : Q ≃+* Q) g' (Λ' : AddSubgroup (Fin g' → ℂ)) u' H' h_step_43419 (Γ : AddSubgroup G),
  aux_decl_75 x L → (aux_decl_960 e Λ' u' H' h_step_43419 fun a => s ∘ x a) → (∀ b, b ∈ aux_decl_224 x Γ) → aux_sym_3214 x s Γ → ∃ N : Matrix (Fin g') (Fin g) ℂ,
    (∀ l ∈ Λ, N *ᵥ l ∈ Λ') ∧ ∀ z, ∀ a ∈ Γ, (z, a) ∈ u → (N *ᵥ z, a) ∈ u'
def auxDef_8536 : Prop := auxDef_8161 fun {_ _ G} _ _ e Λ u H _ x => ∀ W ρ (I' : Type) [Fintype I'] H' (z : G → I' → Q) (Γ : AddSubgroup G),
  aux_sym_8115 Λ u H W ρ → aux_sym_10109 e Λ u H' z → (∀ b, b ∈ aux_decl_224 x Γ) → AuxStruct23 Λ u Γ → {a ∈ Γ | aux_sym_7115 (ht ∘ x) a = 0}.Finite →
  (∀ a ∈ Γ, aux_sym_7115 (ht ∘ z) a = aux_sym_7115 (ht ∘ x) a) → H' = H
def auxDef_5482 : Prop := auxDef_13530 fun k _ _ x _ => {a | aux_sym_9773 k (x a) ∧ aux_sym_7115 (ht ∘ x) a = 0}.Finite
def auxDef_388 : Prop := auxDef_13530 fun {ι T _} _ _ _ k _ _ x _ => ∀ e g (Λ : AddSubgroup (Fin g → ℂ)) u H ϑ W ρ (J : Matrix ι ι Q) (Γ : AddSubgroup T) s,
  aux_decl_960 e Λ u H ϑ x → aux_sym_8115 Λ u H W ρ → auxDef_5809 Λ H ϑ → (∀ a, aux_sym_5591 (x (-a)) (J *ᵥ x a)) → (∀ a, 2 • a = 0 → J *ᵥ x a = x a) →
  (∀ a ∈ Γ, aux_sym_9773 k (x a)) → (∀ b, b ∈ aux_decl_224 x Γ) → AuxStruct23 Λ u Γ → aux_sym_3214 x s Γ → matrixRingHomDef_2 x s Γ
def finrankDef_55 : Prop := auxDef_2564 fun {K _ A _ c} s => A.dim ≠ 0 → ∀ t : ℝ, AuxNs48 {P | c.aux_decl_273 P ≤ t} →
  1 ≤ (2 * finrank ℚ K) ^ ack 11 A.dim * t ∧ aux_sym_7179 (aux_sym_10744 4 s.ε s.θ) ((2 * finrank ℚ K) ^ ack 11 A.dim * t)

def auxDef_13510 : Prop := aux_decl_752 fun {h} _ W ε θ => ∀ k : aux_sym_789, FiniteDimensional ℚ k → (AuxNs34 k ε θ fun _ _ _ => True) →
  ∀ U : Submodule ℂ (Fin h → ℂ), (∀ z ∈ U, z ∈ Submodule.span ℝ (U ∩ aux_sym_5201 W '' aux_sym_5109 h : Set _)) → ∃ (n C : ℕ) (y : aux_sym_8736 h h) (N : Matrix _ _ ℂ),
    0 < n ∧ n ≤ (2 * finrank ℚ k) ^ ack 7 h ∧ AuxNs1704 W W C y ∧ (∀ l ∈ AuxStruct291 _, y l ∈ AuxStruct291 _) ∧ (∀ a, aux_sym_5201 W (aux_sym_152 (y a)) = N *ᵥ aux_sym_5201 W (aux_sym_152 a)) ∧
      (∀ z ∈ U, N *ᵥ z = 0) ∧ ∀ z, N *ᵥ z - n • z ∈ U
def auxDef_11570 : Prop := aux_sym_9716.AuxNs92 → auxDef_13530 fun k R _ x _ => aux_sym_929 x R →
  {a | aux_sym_9773 k (x a) ∧ IsOfFinAddOrder a}.encard ≤ ((2 * finrank ℚ k) ^ ack 7 R : ℕ)
def finrankDef_3 : Prop := aux_sym_9716.AuxNs92 → auxDef_7314 fun {K _ A _ _} s _ _ x _ ρ => A.dim ≠ 0 → ∀ ψ ∈ s.Hom, ∀ f C, AuxNs292 s ρ ψ f → AuxNs1704 s.X.Ω s.W C ψ →
  ∀ P : AuxNs243 A, ∃ n : ℕ, 0 < n ∧ n ≤ (2 * finrank ℚ K) ^ ack 10 A.dim ∧ ∀ p q, AuxNs6466 (fun m : ℤ => x (m • n • f (up A P))) (p * q) →
    AuxNs6466 (fun m : ℤ => x (m • n • f (up A P))) p ∨ AuxNs6466 (fun m : ℤ => x (m • n • f (up A P))) q
def finrankDef_44 : Prop := aux_sym_9716.AuxNs92 → aux_sym_384 fun {K _ A _} c =>
  {P | ((2 * finrank ℚ K) ^ ack 13 A.dim : ℕ) * c.aux_decl_273 P ≤ 1}.encard ≤ ((2 * finrank ℚ K) ^ ack 13 A.dim : ℕ)
def auxDef_7813 : Prop := ∀ g, (0 < g → 9 * (1 + aux_sym_8248 1 g) * (ack 8 (ack 5 g) + ack 7 (8 * g)) ≤ ack 10 g ∧
  9 * (1 + aux_sym_8248 1 g) * (ack 11 (8 * g) + ack 10 g) ≤ ack 13 g ∧ 9 * aux_sym_8248 9 g * ack 7 (aux_sym_8248 9 g) ≤ ack 8 g) ∧
    ∀ d, 0 < d → 4 * ((2 * d) ^ ack 13 g) ^ 3 + ack 31 g * (2 * d) ^ ack 13 g ≤ (2 * d) ^ ack 32 g

end aux_sym_3085
