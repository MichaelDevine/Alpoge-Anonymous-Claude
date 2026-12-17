import Proofs.General.AuxLemmas866

noncomputable section

open Set Filter Equiv

namespace aux_sym_5167.aux_sym_7962.AuxNs3697
open Order AuxNs102

section
variable {d D : ℕ} {V : Type} [DecidableEq V]

def auxDef_6570 (ε : Fin d → Sym2 V) : Prop := ∀ v w, ∃ n : ℕ, auxDef_106 ε v (aux_sym_160 .univ ^ n) = w

def AuxNs652 (j : Fin d ↪o Fin D) (ε : Fin d → Sym2 V) (ε' : Fin D → Sym2 V) : Prop :=
  (∀ i, ε' (j i) = ε i ∧ ¬(ε i).IsDiag) ∧ ∀ p ∉ range j, (ε' p).IsDiag

end

def auxDef_4724 (P : ∀ {d D : ℕ} {V : Type} [DecidableEq V],
    (Fin (d + 2) ↪o Fin (D + 2)) → (Fin (d + 2) → Sym2 V) → (Fin (D + 2) → Sym2 V) → Prop) : Prop :=
  ∀ (d D : ℕ) (V : Type) [DecidableEq V] [Fintype V] (j : Fin (d + 2) ↪o Fin (D + 2)) (ε : Fin (d + 2) → Sym2 V) ε',
    AuxNs652 j ε ε' → P j ε ε'

def auxDef_238 : Prop := auxDef_4724 fun {d D _} _ j ε ε' => ∃ (π : Order.aux_sym_348 (D + 2) →* Order.aux_sym_348 (d + 2))
  (σ : Order.aux_sym_348 (d + 2) →* Order.aux_sym_348 (D + 2)), (∀ i, π (gen (j i)) = gen i ∧ σ (gen i) = gen (j i)) ∧
  (∀ p ∉ range j, π (gen p) = 1) ∧ (∀ S, π (aux_sym_160 S) = aux_sym_160 {i | j i ∈ S}) ∧ ∀ v,
    (∀ g, auxDef_106 ε v (π g) = auxDef_106 ε' v g ∧ aux_sym_310 ε v (π g) = π (aux_sym_310 ε' v g)) ∧
    ∀ g, auxDef_106 ε' v (σ g) = auxDef_106 ε v g ∧ aux_sym_310 ε' v (σ g) = σ (aux_sym_310 ε v g)

def auxDef_3966 : Prop := AuxNs366 fun ε => ∀ S v, (∀ i, ¬(ε i).IsDiag) → aux_sym_223 ε S v → ∀ g ∈ aux_sym_60 S, auxDef_106 ε v g = v → aux_sym_310 ε v g = 1

def auxDef_1177 : Prop := auxDef_4724 fun j ε ε' => ∀ S, (∀ v, aux_sym_223 ε {i | j i ∈ S} v) →
  (∀ p ∈ S, ∀ q ∈ S, p ∉ range j → q ∉ range j → ∀ v ∈ ε' p, ∀ g ∈ aux_sym_60 S, auxDef_106 ε' v g ∈ ε' q → p = q) → ∀ v, aux_sym_223 ε' S v

def auxDef_11031 : Prop := AuxNs366 fun ε => ∀ S v, ∀ p ∈ S, ∀ q ∈ S, p ≠ q → ε p = s(v, v) → ε q = s(v, v) → ¬aux_sym_223 ε S v

def auxDef_6128 : Prop := auxDef_4724 fun j ε ε' => ∀ (col : _ → ℕ) v, auxDef_6570 ε → ¬aux_sym_223 ε .univ v → Monotone col →
  (∀ n t : ℕ, ¬aux_sym_10349 ε' .univ v (aux_sym_160 .univ ^ n * aux_sym_160 {p | col p ≤ t})) →
    (∀ n t : ℕ, ¬aux_sym_10349 ε .univ v (aux_sym_160 .univ ^ n * aux_sym_160 {i | col (j i) ≤ t})) ∧
      ∀ p ∉ range j, ∃ w, ¬aux_sym_223 ε {i | col (j i) = col p} w

def auxDef_10174 : Prop := AuxNs366 fun ε => ∀ S v, ¬aux_sym_223 ε S v → ∃ g ∈ aux_sym_60 S, aux_sym_10349 ε S v g

def cardListProdDef : Prop := ∀ (d : ℕ) (V : Type) [DecidableEq V] [Fintype V] (ε : Fin (d + 2) → Sym2 V) (m : ℕ)
  (col : Fin (d + 2) → ℕ) (φ : MulAut (Order.aux_sym_348 (d + 2))) (l : List (MulAut (Order.aux_sym_348 (d + 2)))), 0 < m →
  (Fintype.card V).factorial ∣ m → Monotone col → auxDef_9720 col m φ → (∀ ψ ∈ l, ∃ col', Monotone col' ∧ auxDef_9720 col' m ψ) →
    AuxNs5938 (l.prod * φ) ε → ∀ i v, aux_sym_223 ε (aux_sym_55 col i) v

def auxDef_11263 : Prop := AuxNs366 fun ε => ∀ π φ ε', AuxNs1031 π φ → (∀ v i, auxDef_106 ε' v (φ (gen i)) = aux_sym_159 (ε i) v) →
  (∀ i, (ε i).IsDiag → ∀ v ∈ ε i, aux_sym_310 ε' v (φ (gen i)) ≠ 1) → aux_sym_9908 φ ε ε'

def cardDef_91 : Prop := ∀ (d : ℕ) (V : Type) [DecidableEq V] [Fintype V] (ε : Fin (d + 2) → Sym2 V) (v : V),
  auxDef_6570 ε → ∃ c : {t // aux_sym_310 ε v t = t ∧ aux_sym_10349 ε .univ v t} → {t // aux_sym_310 ε v t = t ∧ aux_sym_10349 ε .univ v t} → ℝ, AuxStruct220 c ∧
    (∀ s t t', t'.1 = aux_sym_310 ε v ((aux_sym_160 .univ ^ Fintype.card V)⁻¹ * t.1 * aux_sym_160 .univ ^ Fintype.card V) →
      c s t' = c s t + 1) ∧
    ∀ φ, aux_sym_9908 φ ε ε → ∀ s t s' t', s'.1 = aux_sym_310 ε v (φ s.1) → t'.1 = aux_sym_310 ε v (φ t.1) → c s' t' = c s t

def auxDef_6835 : Prop := ∀ (d : ℕ) (V : Type) [DecidableEq V] [Fintype V] (ε : Fin (d + 2) → Sym2 V) (v : V),
  auxDef_6570 ε → ¬aux_sym_223 ε .univ v → Nonempty (SubgroupCardStruct ε v)

end aux_sym_5167.aux_sym_7962.AuxNs3697
