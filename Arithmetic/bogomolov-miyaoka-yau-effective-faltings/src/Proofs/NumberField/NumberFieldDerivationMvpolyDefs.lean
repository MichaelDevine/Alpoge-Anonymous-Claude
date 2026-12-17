module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace46
public import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly106
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace14

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294.AuxNs4994
open NumberField Height Module MvPolynomial aux_sym_5167.V.aux_sym_7037

structure AuxNs409 (r p : ℕ) (γ K : Type) [Field K] [CharZero K] where
  W : γ ⊕ Fin (r + 1) → K
  U : Finset γ
  T : Finset (Fin (r + 1))
  D : T → Derivation ℚ K K
  Λ : Fin (r + 1) → Finset (Fin (r + 1))
  o : Fin (r + 1)
  q : Fin p → Fin (r + 1) → Fin (r + 1) → MvPolynomial (γ ⊕ Fin (r + 1)) ℤ
  J : Option T → T → Fin p

namespace AuxNs409
variable {r p : ℕ} {γ K : Type} [Field K] [CharZero K] (X : AuxNs409 r p γ K)

def v : X.U ⊕ X.T → K := Sum.elim (fun j => X.W (.inl j)) fun t => X.W (.inr t)

def auxDef_261 (l : Fin (r + 1)) : K := X.W (.inr l)

def aux_decl_88 (i : Fin p) (t : X.T) : K := ∑ l, aeval X.W (X.q i X.o l) * X.D t (X.auxDef_261 l)

def f (s : Option X.T) : K := (Matrix.of fun t t' : X.T => X.aux_decl_88 (X.J s t) t').det

structure AuxNs327 [Fintype γ] (g : ℕ) : Prop where
  card_le : Fintype.card γ + r + p + 1 ≤ g
  aux_sym_6354 : gen X.W = ⊤
  indep : AlgebraicIndependent ℚ X.v
  size : ∀ i, aux_sym_9536 g X.v (X.W i)
  dual : ∀ t, (∀ j, X.D t (X.W (.inl j)) = 0) ∧ ∀ t' : X.T, X.D t (X.auxDef_261 t') = if t = t' then 1 else 0
  bounded : ∀ i b l, aux_sym_388 g (X.q i b l)
  fld_292 : X.auxDef_261 X.o = 1
  aux_sym_7565 : ∀ b, X.auxDef_261 b ≠ 0 → (∀ l ∈ X.Λ b, X.auxDef_261 l ≠ 0) ∧ ∀ i t, X.aux_decl_88 i t = aux_sym_3112 (X.Λ b) b X.auxDef_261
    (fun l => aeval (Sum.elim (fun j => X.W (.inl j)) fun j => X.auxDef_261 j / X.auxDef_261 b) (X.q i b l)) (X.D t)
  fld_2662 : X.f none ≠ 0
  jacobian : (Matrix.of fun s t : X.T => X.D t (X.f (some s) / X.f none)).det ≠ 0

def aux_sym_177 (b l : Fin (r + 1)) : K := X.auxDef_261 l / X.auxDef_261 b

def coeff (b : Fin (r + 1)) (i : Fin p) (l : Fin (r + 1)) : K :=
  aeval (Sum.elim (fun j => X.W (.inl j)) (X.aux_sym_177 b)) (X.q i b l)

def aux_sym_2394 (b : Fin (r + 1)) (ε : Fin (r + 1) → Bool) (l : Fin (r + 1)) : K :=
  if l ∉ X.Λ b ∧ ε l = true then 1 + X.aux_sym_177 b l else X.aux_sym_177 b l

def aux_sym_257 (b : Fin (r + 1)) (ε : Fin (r + 1) → Bool) (l : Fin (r + 1)) : K :=
  if l ∈ X.Λ b then 1 else X.aux_sym_2394 b ε l

def aux_sym_288 (b : Fin (r + 1)) (ε : Fin (r + 1) → Bool) (φ : X.T → Fin (r + 1)) : X.U ⊕ X.T → K :=
  Sum.elim (fun j => X.W (.inl j)) fun t => X.aux_sym_2394 b ε (φ t)

open Classical in
def auxDef_13547 (aux_sym_1508 : Basis (X.U ⊕ X.T) K (Derivation ℚ K K)) : Prop :=
  (∀ j a, aux_sym_1508 (.inl j) (X.v a) = if a = .inl j then 1 else 0) ∧ ∀ t, aux_sym_1508 (.inr t) = X.D t

variable {F : Type} [Field F]

def auxDef_8411 (x : Fin (r + 1) → F) (b l : Fin (r + 1)) : F := x l / x b

def auxDef_1910 (c : γ → F) (x : Fin (r + 1) → F) (b : Fin (r + 1)) (i : Fin p) (l : Fin (r + 1)) : F :=
  aeval (Sum.elim c (auxDef_8411 x b)) (X.q i b l)

def auxDef_11846 (x : Fin (r + 1) → F) (b : Fin (r + 1)) (ε : Fin (r + 1) → Bool) (l : Fin (r + 1)) : F :=
  if l ∉ X.Λ b ∧ ε l = true then 1 + auxDef_8411 x b l else auxDef_8411 x b l

def auxDef_8535 (x : Fin (r + 1) → F) (b : Fin (r + 1)) (ε : Fin (r + 1) → Bool) (l : Fin (r + 1)) : F :=
  if l ∈ X.Λ b then 1 else X.auxDef_11846 x b ε l

def auxDef_13346 (c : γ → F) (x : Fin (r + 1) → F) (b : Fin (r + 1)) (ε : Fin (r + 1) → Bool)
    (φ : X.T → Fin (r + 1)) : X.U ⊕ X.T → F :=
  Sum.elim (fun j => c j) fun t => X.auxDef_11846 x b ε (φ t)

section Pair
variable [Fintype γ] {g : ℕ}

abbrev aux_sym_313 : Fin (Fintype.card (γ ⊕ Fin (r + 1)) + 1) → K := AuxNs6077.cardDef_55 X.W

def index (a : X.U ⊕ X.T) : Fin (Fintype.card (γ ⊕ Fin (r + 1)) + 1) :=
  (Fintype.equivFin (γ ⊕ Fin (r + 1)) (Sum.map Subtype.val Subtype.val a)).succ

def aux_sym_352 (hX : X.AuxNs327 g) (aux_sym_1508 : Basis (X.U ⊕ X.T) K (Derivation ℚ K K)) : aux_sym_4157.Pair where
  K := K
  M := Fintype.card (γ ⊕ Fin (r + 1))
  x := X.aux_sym_313
  x_zero := by simp [AuxNs6077.cardDef_55]
  x_ne b h := by
    induction b using Fin.cases with
    | zero => simp [AuxNs6077.cardDef_55] at h
    | succ b => exact AuxNs6077.aux_ne_zero_lem_1040 X.W _ (by simpa [AuxNs6077.cardDef_55] using h)
  intermediate_field_fld_3 := (AuxNs6077.intermediate_field_eq_lem_36 X.W).trans hX.aux_sym_6354
  n := Fintype.card (X.U ⊕ X.T)
  aux_sym_1508 := aux_sym_1508.reindex (Fintype.equivFin _)
  r := 1
  g _ := 1
  deg _ := 0
  homogeneous _ := isHomogeneous_one _ _
  proper := ⟨0, by simp⟩

def auxDef_812 (hX : X.AuxNs327 g) (aux_sym_1508 : Basis (X.U ⊕ X.T) K (Derivation ℚ K K)) :
    Fin (X.aux_sym_352 hX aux_sym_1508).n → Fin ((X.aux_sym_352 hX aux_sym_1508).M + 1) :=
  fun i => X.index ((Fintype.equivFin (X.U ⊕ X.T)).symm i)

def auxDef_6562 (hX : X.AuxNs327 g) (aux_sym_1508 : Basis (X.U ⊕ X.T) K (Derivation ℚ K K)) (b : Fin (r + 1))
    (ε : Fin (r + 1) → Bool) (φ : X.T → Fin (r + 1)) : Fin (X.aux_sym_352 hX aux_sym_1508).n → (X.aux_sym_352 hX aux_sym_1508).K :=
  fun i => X.aux_sym_288 b ε φ ((Fintype.equivFin (X.U ⊕ X.T)).symm i)

end Pair

end AuxNs409

end AuxNs3019.AuxNs3294.AuxNs4994
