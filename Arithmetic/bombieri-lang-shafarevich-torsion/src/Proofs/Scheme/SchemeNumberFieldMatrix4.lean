import Proofs.Scheme.SchemeNumberFieldMatrix
import Proofs.Matrix.MatrixTraceFinrank10

set_option autoImplicit false
noncomputable section
namespace aux_sym_9716
open AuxNs4536 CategoryTheory AlgebraicGeometry MonObj Module Matrix Multiplicative
open aux_sym_9078 (aux_sym_6975)
open aux_sym_9078.aux_sym_7320 (AuxStruct297)
open Fintype (card)

abbrev auxDef_13863 (F : Type) [Field F] := Grp (CategoryTheory.Over (Spec (.of F)))
abbrev aux_sym_7939 {F : Type} [Field F] (i : F →+* aux_sym_335) (G : auxDef_13863 F) : Type := CategoryTheory.Over.mk (schemeRingHomDef_27 i) ⟶ G.X
abbrev aux_sym_2849 (α C : Type) [Group C] : Type := ∀ n : ℕ+, Multiplicative (α → ZMod n) →* C
abbrev AuxNs181 (K : aux_decl_563) : Type := aux_sym_335 ≃ₐ[K] aux_sym_335
def aux_decl_886 {α C : Type} [Group C] (t : aux_sym_2849 α C) : Prop :=
  ∀ n, Function.Injective (t n) ∧ ∀ P, P ∈ (t n).range ↔ P ^ (n : ℕ) = 1

section
variable {F α κ : Type} [Field F] {i : F →+* aux_sym_335} {G H : auxDef_13863 F} [Fintype α] [DecidableEq α] [Fintype κ]
  (t : aux_sym_2849 α (aux_sym_7939 i G)) (t' : aux_sym_2849 κ (aux_sym_7939 i H))
def aux_sym_9930 (f : G ⟶ H) (a : Matrix κ α ℤ) : Prop :=
  ∀ n p, t n (ofAdd p) ≫ f.hom.hom = t' n (ofAdd (aux_sym_364 (ZMod n) a *ᵥ p))
structure Dual (U : AddSubgroup (Matrix κ α ℤ)) : Prop where
  mat : ∀ f, ∃ a ∈ U, aux_sym_9930 t t' f a ∧ ∀ δ, AuxNs2553 a δ → ∀ P ∈ kernel i f, P ^ δ = 1
  mor : ∀ a ∈ U, ∃ f, aux_sym_9930 t t' f a
  ext : ∀ f f' a, aux_sym_9930 t t' f a → aux_sym_9930 t t' f' a → f = f'
  add : ∀ f f' : G ⟶ H, ∃ f'' : G ⟶ H, f''.hom.hom = f.hom.hom * f'.hom.hom
end

variable {K : aux_decl_563}
structure aux_sym_2504 (A : AuxNs6036 K) (g : ℕ) where
  L : aux_sym_10109 (AuxNs181 K) (aux_sym_6975 g)
  t : aux_sym_2849 (aux_sym_6975 g) (AuxStruct92 A)
  aux_sym_6437 : aux_decl_886 t
  law : ∀ s n p, aux_sym_47 s (t n (ofAdd p)) = t n (ofAdd (aux_sym_3555 n (L.ρ s) *ᵥ p))
variable {A : AuxNs6036 K} {g : ℕ}
def auxDef_12998 (u : AuxStruct92 A ≃* aux_sym_7939 (RingHom.id _) (aux_sym_2528 A)) : Prop := ∀ P, (u P).left ≫ Limits.pullback.fst _ _ = P.left
def aux_sym_2504.up (Φ : aux_sym_2504 A g) (u : AuxStruct92 A ≃* aux_sym_7939 (RingHom.id _) (aux_sym_2528 A)) : aux_sym_2849 (aux_sym_6975 g) (aux_sym_7939 (RingHom.id _) (aux_sym_2528 A)) :=
  fun n => u.toMonoidHom.comp (Φ.t n)
def AuxNs451 (e : aux_sym_335 →+* ℂ) {k : AuxStruct297} (r : aux_sym_4831 k →* AuxNs181 K) : Prop := ∀ σ x, e (r σ x) = σ.1 (e x)
def aux_sym_384 (P : ∀ {K : aux_decl_563} [NumberField K], AuxNs6036 K → AuxNs6036 K → Prop) : Prop :=
  ∀ (K : aux_decl_563) [NumberField K] (A B : AuxNs6036 K), P A B

def AuxStruct134 : Prop := aux_sym_384 fun A _ => ∃ u, auxDef_12998 (A := A) u
def AuxNs3175 : Prop := ∀ (K : aux_decl_563) (e : aux_sym_335 →+* ℂ) (k : AuxStruct297), (∀ x : K, e x ∈ k) → ∃ r : aux_sym_4831 k →* AuxNs181 K, AuxNs451 e r
def matrixRingHomSubringDef_2 : Prop := ∀ (F α : Type) [Field F] [Fintype α] [DecidableEq α] (i : F →+* aux_sym_335) (G : auxDef_13863 F) (t : aux_sym_2849 α (aux_sym_7939 i G))
  U (v : GL α ℤ) (O : Subring (Matrix α α ℤ)), aux_decl_886 t → Dual t t U → (∀ a, a ∈ O ↔ v.1 * a * v⁻¹.1 ∈ U) → auxDef_13552 G O
def AuxNs6736 : Prop := ∀ (F α κ : Type) [Field F] [Fintype α] [DecidableEq α] [Fintype κ] [DecidableEq κ] (i : F →+* aux_sym_335)
  (G H : auxDef_13863 F) (t : aux_sym_2849 α (aux_sym_7939 i G)) (t' : aux_sym_2849 κ (aux_sym_7939 i H)) U X Y, aux_decl_886 t → aux_decl_886 t' → Dual t t' U → X ^ card α ≤ Y →
    ((∃ a ∈ U, ∃ δ, AuxNs2553 a δ) → ∃ a ∈ U, ∃ δ ≤ X, AuxNs2553 a δ) → aux_sym_7087 i G H Y
def auxDef_1917 : Prop := aux_sym_384 fun A B => ∀ g g' (Φ : aux_sym_2504 A g) (Φ' : aux_sym_2504 B g') X,
  (Dual (G := A.toGrp) (H := B.toGrp) Φ.t Φ'.t (Hom Φ.L Φ'.L ⊤) → AuxNs3319 Φ.L Φ'.L X → AuxNs5258 X A B) ∧
    (Dual (G := A.toGrp) (H := A.toGrp) Φ.t Φ.t (Hom Φ.L Φ.L ⊤) → aux_sym_7606 Φ.L X → AuxNs309 X A)
def auxDef_11369 : Prop := aux_sym_384 fun A _ => ∀ g (Φ : aux_sym_2504 A g) X,
  Dual (G := A.toGrp) (H := A.toGrp) Φ.t Φ.t (Hom Φ.L Φ.L ⊤) → Sub Φ.L X → AuxNs5902 Φ.L X → subgroupPrimeDef_2 X A
def cardDef_93 : Prop := aux_sym_384 fun {K} _ A _ => ∀ e g (Φ : aux_sym_2504 A g) (k : AuxStruct297) (r : aux_sym_4831 k →* AuxNs181 K) c X Y, AuxNs451 e r → complexDef_236 c →
  X ^ card (aux_sym_6975 g) ≤ Y → AuxNs104 (Φ.L.aux_sym_254 r) c X → TorsionCMInternal Y A
def AuxNs3831 : Prop := aux_sym_384 fun A _ => ∀ (_ : aux_sym_2504 A A.aux_decl_432) X, TorsionCMInternal X A → algHomPrimeDef_7 X A

end aux_sym_9716
