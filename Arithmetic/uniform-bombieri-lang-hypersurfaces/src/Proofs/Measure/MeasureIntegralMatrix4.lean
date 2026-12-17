module

public import Proofs.General.AuxModule46
public import Proofs.Convex.ConvexMeasureIntegralDefs

@[expose] public section

open MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
universe u

open Classical in
def AuxStruct26.Sub.aux_decl_828 {R : Type} [CommRing R] {M : AuxStruct26.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]
    (S : M.Sub ι) (T : M.Sub κ) : M.Sub (ι × κ) :=
  (AuxStruct26.Sub.aux_decl_151 fun _ : κ => S) ⊓
    (AuxStruct26.Sub.aux_decl_151 fun _ : ι => T).aux_sym_254 fun (p : κ × ι) (q : ι × κ) => if p = q.swap then 1 else 0

variable {N : Type} [AuxClass N] [DecidableEq N] {K : Type} [Field K]

def matrixISupDef_2 {M : aux_sym_3844.{u} K} {ρ κ : Type} [Fintype ρ] (v : Matrix ρ κ ℤ) (U : κ → M.Sub Unit) :
    M.Sub ρ :=
  ⨆ i, AuxStruct26.Sub.aux_sym_139 (fun j => (v j i : K)) (U i)

open Classical in
def integralCardDef {M : aux_sym_3844.{u} K} (F : aux_sym_1917 N → M.F) : auxDef_6965 N := fun {ρ _} s =>
  if h : Finite ρ then
    haveI := @Fintype.ofFinite ρ h
    ∫ b, (aux_sym_3844.aux_sym_6360 (matrixISupDef_2 s.v fun i => (F (s.x i)).step (b - s.β i)) -
      if b < 0 then (Fintype.card ρ : ℝ) else 0)
  else 0

def finsetDef_67 {M : aux_sym_3844.{u} K} (Q : aux_sym_1917 N → Prop) (F : aux_sym_1917 N → M.F) (I : Finset N) :
    Set (M.Sub Unit) :=
  {U | ∃ x a, Q x ∧ x.AuxNs6217 I ∧ U = (F x).step a}

def AuxNs2568 {M : aux_sym_3844.{u} K} (Q : aux_sym_1917 N → Prop) (F : aux_sym_1917 N → M.F) : Prop :=
  ∀ (I I' : Finset N), Disjoint I I' → ∀ {ι κ : Type} [Fintype ι] [Fintype κ]
    (S : M.Sub ι) (T : M.Sub κ), AuxStruct26.AuxNs457 (finsetDef_67 Q F I) ι S → AuxStruct26.AuxNs457 (finsetDef_67 Q F I') κ T →
    aux_sym_3844.aux_sym_6360 (M := M) (S.aux_decl_828 T) = aux_sym_3844.aux_sym_6360 S * aux_sym_3844.aux_sym_6360 T

def AuxNs1559 {M : aux_sym_3844.{u} K} (Q : aux_sym_1917 N → Prop) (F : aux_sym_1917 N → M.F) : Prop :=
  ∀ (I : Finset N) (x x' : aux_sym_1917 N), Q x → Q x' → aux_sym_1917.AuxNs6159 I x x' → ∀ p q r : ℝ,
    p ^ 2 = aux_sym_1917.aux_sym_4755 I x x → p * q = aux_sym_1917.aux_sym_4755 I x x' →
    q ^ 2 + r ^ 2 = aux_sym_1917.aux_sym_4755 I x' x' →
    ∀ a b, aux_sym_3844.aux_sym_6360 (M := M) ((F x).step a ⊓ (F x').step b) = prodDef_43 p q r a b

open aux_sym_10020 in
structure AuxNs400 where
  M : aux_sym_3844.{0} ℚ
  mass : M.aux_sym_127 = 1
  F : aux_sym_1917 auxDef_9505 → M.F
  move : ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (x : κ → aux_sym_1917 auxDef_9505) (a : κ → ℝ)
    (g : Equiv.Perm (auxDef_77 auxDef_9505)), (∀ i, (x i).AuxNs423) → AuxNs4763 g →
    aux_sym_3844.aux_sym_6360 (matrixISupDef_2 v fun i => (F ((x i).move g)).step (a i)) =
      aux_sym_3844.aux_sym_6360 (matrixISupDef_2 v fun i => (F (x i)).step (a i))
  normal : AuxNs1559 aux_sym_1917.AuxNs423 F
  add : ∀ (I I' : Finset auxDef_9505) (x x' : aux_sym_1917 auxDef_9505), x.AuxNs423 → x'.AuxNs423 → x.AuxNs6217 I → x'.AuxNs6217 I' →
    Disjoint I I' → F (x.add x') = F x ⊞₂ F x'
  prod : AuxNs2568 aux_sym_1917.AuxNs423 F
  Δ : ℕ → auxDef_6965 auxDef_9505
  aux_sym_1155 : AuxNs6835 aux_sym_1917.AuxNs423 (integralCardDef F) Δ

def auxDef_520 : Prop := Nonempty AuxNs400

end aux_sym_4249
