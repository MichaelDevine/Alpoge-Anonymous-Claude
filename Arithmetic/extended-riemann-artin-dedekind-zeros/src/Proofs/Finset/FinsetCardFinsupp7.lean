module
public import Proofs.ZMod.ZmodFinsetCard24
import Proofs.Matrix.MatrixSubmoduleLinearMapLe6

@[expose] public section

namespace aux_sym_4249.AuxNs385.AuxNs2943
open Finset aux_sym_10366 Classical
open W (F)
open Comp (aux_sym_9419 aux_sym_8261 aux_sym_7789 aux_sym_845 aux_lt_lem_699 aux_injective_lem_145 aux_sym_4844)
open Fintype (card)
noncomputable section

def aux_sym_8121 (d : ℕ) (v : Fin (d + 1) → F) : SignType × ℤ := (1, (aux_sym_8261 v : ℤ) - 2 ^ d)

abbrev AuxStruct297 (i d : ℕ) := Fin (i + 1) × Fin (d + 1)

def aux_sym_7538 {i d : ℕ} (φ : AuxStruct297 i d → F) : aux_sym_7418 := ∏ j : Fin (i + 1), mono j (aux_sym_8121 d fun t => φ (j, t))

variable {i d c m D : ℕ}

lemma aux_le_lem_9795 (hD : 2 ^ d ≤ D) (φ : AuxStruct297 i d → F) : aux_sym_2804 D (aux_sym_7538 φ) ≤ 2 ^ (i + 1) := by
  have hD' : (2 : ℤ) ^ d ≤ D := by exact_mod_cast hD
  simpa [aux_sym_7538] using AuxNs3990.card_prod_le_lem (D := D) (b := 1)
    (f := fun j : Fin (i + 1) => mono j (aux_sym_8121 d fun t => φ (j, t))) fun j => by
      have h1 : ((aux_sym_8261 fun t => φ (j, t) : ℕ) : ℤ) < 2 ^ d * 2 := by
        exact_mod_cast (pow_succ 2 d) ▸ aux_lt_lem_699 fun t => φ (j, t)
      refine (aux_lem_17029 (abs_le.2 ⟨?_, ?_⟩)).trans_eq (pow_one 2).symm <;>
        simp only [aux_sym_8121] <;> linarith [Nat.cast_nonneg (α := ℤ) (aux_sym_8261 fun t => φ (j, t))]

lemma aux_lem_16286 (φ : AuxStruct297 i d → F) : AuxNs6840 0 (i + 1) (aux_sym_7538 φ) :=
  AuxNs6840.aux_decl_100 fun j _ => aux_lem_16100 _ (Nat.zero_le _) j.isLt

lemma aux_sym_337 {R : Type} [Fintype R] (v : R → ℕ) (a : R → ℤ) :
    ∏ r, mono (v r) (1, a r) = aux_sym_6377 (∑ r, Finsupp.single (v r) (a r)) := by
  simp [mono, aux_sym_6377, AddMonoidAlgebra.prod_single]

lemma aux_eq_lem_10256 (i : ℕ) (s : SignType) (a : ℤ) : mono i (s, a) = mono i (1, a) * (s : aux_sym_7418) := by
  cases s <;> simp [mono]

def aux_sym_373 (d c : ℕ) (p : (Fin i → Fin (2 * c + 1)) × Fin (m + 1)) : Fin (i + 1) → ℕ :=
  Fin.snoc (α := fun _ => ℕ) (fun j => p.1 j + (2 ^ d - c)) (2 ^ d - p.2)

def aux_decl_160 (d c : ℕ) (p : (Fin i → Fin (2 * c + 1)) × Fin (m + 1)) (a : AuxStruct297 i d) : F := aux_sym_7789 (d + 1) (aux_sym_373 d c p a.1) a.2

lemma aux_eq_lem_10090 (h : c + m < 2 ^ d) (p : (Fin i → Fin (2 * c + 1)) × Fin (m + 1)) (j : Fin (i + 1)) :
    aux_sym_8261 (fun t => aux_decl_160 d c p (j, t)) = aux_sym_373 d c p j := by
  show aux_sym_8261 (aux_sym_7789 (d + 1) (aux_sym_373 d c p j)) = _
  refine aux_sym_845 ?_
  rw [pow_succ]
  have := p.2.isLt
  induction j using Fin.lastCases with
  | last => simp only [aux_sym_373, Fin.snoc_last]; omega
  | cast j => have := (p.1 j).isLt; simp only [aux_sym_373, Fin.snoc_castSucc]; omega

lemma aux_lem_11228 (h : c + m < 2 ^ d) : (aux_decl_160 (i := i) (m := m) d c).Injective := by
  intro p q hpq
  have key (j : Fin (i + 1)) : aux_sym_373 d c p j = aux_sym_373 d c q j := by
    rw [← aux_eq_lem_10090 h p j, ← aux_eq_lem_10090 h q j, hpq]
  have h1 (j : Fin i) := key j.castSucc
  have h2 := key (Fin.last i)
  simp only [aux_sym_373, Fin.snoc_castSucc, Fin.snoc_last] at h1 h2
  have := p.2.isLt
  have := q.2.isLt
  exact Prod.ext (funext fun j => Fin.ext (by have := h1 j; omega)) (Fin.ext (by omega))

lemma aux_eq_lem_13719 (h : c + m < 2 ^ d) (p : (Fin i → Fin (2 * c + 1)) × Fin (m + 1)) :
    aux_sym_7538 (aux_decl_160 d c p) = aux_sym_6377 (finsuppSumDef_9 Fin.val c fun r => p.1 r) * mono i (1, -(p.2.1 : ℤ)) := by
  have hc : c ≤ 2 ^ d := by omega
  have hm : p.2.1 ≤ 2 ^ d := by have := p.2.isLt; omega
  simp only [aux_sym_7538, aux_sym_8121, aux_eq_lem_10090 h, Fin.prod_univ_castSucc, aux_sym_373, Fin.snoc_castSucc, Fin.snoc_last,
    Fin.val_castSucc, Fin.val_last]
  rw [aux_sym_337, finsuppSumDef_9]
  congr 3
  · funext r
    congr 1
    push_cast [Nat.cast_sub hc]
    ring
  · push_cast [Nat.cast_sub hm]
    ring

theorem sum_exists_lem_2 {w : aux_sym_7418} (hD : 0 < D) (hn : aux_sym_2804 D w ≤ 2 ^ m) (he : AuxNs6840 0 i w) (h : D * m + m < 2 ^ d) :
    ∃ β : (AuxStruct297 i d → F) → SignType, AuxNs6329 i (∑ φ, aux_sym_7538 φ * (β φ : aux_sym_7418)) w := by
  obtain ⟨b, hb⟩ := aux_decl_193 (i := i) (v := (Fin.val : Fin i → ℕ)) Fin.val_injective hD hn
    fun e aux_sym_7719 j hj => ⟨⟨j, (he e aux_sym_7719 j hj).2⟩, rfl⟩
  have hi := aux_lem_11228 (i := i) (m := m) h
  let β := Function.extend (aux_decl_160 (i := i) (m := m) d (D * m)) (fun p => b p.1 p.2) fun _ => 0
  refine ⟨β, ?_⟩
  rw [← Fintype.sum_of_injective _ hi (fun p => aux_sym_7538 (aux_decl_160 d (D * m) p) * ((b p.1 p.2 : SignType) : aux_sym_7418))
    (fun φ => aux_sym_7538 φ * (β φ : aux_sym_7418)) (fun φ hφ => by simp [β, Function.extend_apply' _ _ _ hφ])
    fun p => by simp [β, hi.extend_apply]]
  simpa only [Fintype.sum_prod_type, aux_eq_lem_13719 h, mul_assoc, ← aux_eq_lem_10256] using hb

end
end aux_sym_4249.AuxNs385.AuxNs2943
