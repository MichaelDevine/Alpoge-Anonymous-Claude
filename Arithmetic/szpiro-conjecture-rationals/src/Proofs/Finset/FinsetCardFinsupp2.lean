module

public import Proofs.ZMod.ZmodFinsetCard4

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
  refine (prod_le_of_finset_lem_17 _ _).trans ?_
  have h : ∀ j : Fin (i + 1), aux_sym_2804 D (mono j (aux_sym_8121 d fun t => φ (j, t))) ≤ 2 := fun j => by
    refine aux_lem_17029 ?_
    have h1 : ((aux_sym_8261 fun t => φ (j, t) : ℕ) : ℤ) < 2 ^ (d + 1) := by exact_mod_cast aux_lt_lem_699 _
    have h2 : (2 : ℤ) ^ d ≤ D := by exact_mod_cast hD
    have h3 : (0 : ℤ) ≤ (aux_sym_8261 fun t => φ (j, t) : ℕ) := Int.natCast_nonneg _
    rw [pow_succ] at h1
    simp only [aux_sym_8121]
    rw [abs_le]
    constructor <;> linarith
  calc _ ≤ ∏ _j : Fin (i + 1), (2 : ℝ) := prod_le_prod₀ (fun j _ => aux_sym_6881 _ _) fun j _ => h j
    _ = 2 ^ (i + 1) := by simp

lemma aux_lem_16286 (φ : AuxStruct297 i d → F) : AuxNs6840 0 (i + 1) (aux_sym_7538 φ) :=
  AuxNs6840.aux_decl_100 fun j _ => aux_lem_16100 _ (Nat.zero_le _) j.2

lemma aux_sym_337 {R : Type} [Fintype R] (v : R → ℕ) (a : R → ℤ) :
    ∏ r, mono (v r) (1, a r) = aux_sym_6377 (∑ r, Finsupp.single (v r) (a r)) := by
  have key : ∀ s : Finset R, ∏ r ∈ s, mono (v r) (1, a r) = aux_sym_6377 (∑ r ∈ s, Finsupp.single (v r) (a r)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [aux_sym_6377, AddMonoidAlgebra.one_def]
    | insert r s hr ih =>
      rw [prod_insert hr, sum_insert hr, ih]
      simp [mono, aux_sym_6377, AddMonoidAlgebra.single_mul_single]
  exact key univ

lemma aux_eq_lem_10256 (i : ℕ) (s : SignType) (a : ℤ) : mono i (s, a) = mono i (1, a) * (s : aux_sym_7418) := by
  cases s <;> simp [mono]

def aux_sym_373 (d c : ℕ) (p : (Fin i → Fin (2 * c + 1)) × Fin (m + 1)) : Fin (i + 1) → ℕ :=
  Fin.snoc (α := fun _ => ℕ) (fun j => p.1 j + (2 ^ d - c)) (2 ^ d - p.2)

def aux_decl_160 (d c : ℕ) (p : (Fin i → Fin (2 * c + 1)) × Fin (m + 1)) (a : AuxStruct297 i d) : F := aux_sym_7789 (d + 1) (aux_sym_373 d c p a.1) a.2

lemma aux_eq_lem_10090 (h : c + m < 2 ^ d) (p : (Fin i → Fin (2 * c + 1)) × Fin (m + 1)) (j : Fin (i + 1)) :
    aux_sym_8261 (fun t => aux_decl_160 d c p (j, t)) = aux_sym_373 d c p j := by
  refine aux_sym_845 (n := d + 1) (k := aux_sym_373 d c p j) ?_
  rw [pow_succ]
  refine Fin.lastCases ?_ (fun j => ?_) j
  · simp only [aux_sym_373, Fin.snoc_last]; omega
  · have := (p.1 j).2
    simp only [aux_sym_373, Fin.snoc_castSucc]; omega

lemma aux_lem_11228 (h : c + m < 2 ^ d) : (aux_decl_160 (i := i) (m := m) d c).Injective := by
  intro p q e
  have k : ∀ j, aux_sym_373 d c p j = aux_sym_373 d c q j := fun j => by rw [← aux_eq_lem_10090 h, ← aux_eq_lem_10090 h, e]
  refine Prod.ext (funext fun j => Fin.ext ?_) (Fin.ext ?_)
  · simpa [aux_sym_373] using k j.castSucc
  · have h1 := k (Fin.last i)
    have := p.2.2
    have := q.2.2
    simp only [aux_sym_373, Fin.snoc_last] at h1
    omega

lemma aux_eq_lem_13719 (h : c + m < 2 ^ d) (p : (Fin i → Fin (2 * c + 1)) × Fin (m + 1)) :
    aux_sym_7538 (aux_decl_160 d c p) = aux_sym_6377 (finsuppSumDef_9 Fin.val c fun r => p.1 r) * mono i (1, -(p.2.1 : ℤ)) := by
  have h2 := p.2.2
  simp only [aux_sym_7538, aux_sym_8121, aux_eq_lem_10090 h, Fin.prod_univ_castSucc, aux_sym_373, Fin.snoc_last, Fin.snoc_castSucc, finsuppSumDef_9, ← aux_sym_337]
  congr 1
  · refine prod_congr rfl fun j _ => ?_
    rw [Nat.cast_add, Nat.cast_sub (by omega), Fin.val_castSucc]
    congr 2
    push_cast; ring
  · rw [Nat.cast_sub (by omega)]
    congr 2
    push_cast; ring

theorem sum_exists_lem_2 {w : aux_sym_7418} (hD : 0 < D) (hn : aux_sym_2804 D w ≤ 2 ^ m) (he : AuxNs6840 0 i w) (h : D * m + m < 2 ^ d) :
    ∃ β : (AuxStruct297 i d → F) → SignType, AuxNs6329 i (∑ φ, aux_sym_7538 φ * (β φ : aux_sym_7418)) w := by
  obtain ⟨b, hb⟩ := aux_decl_193 (v := (Fin.val : Fin i → ℕ)) Fin.val_injective hD hn
    fun e h1 j h2 => ⟨⟨j, (he e h1 j h2).2⟩, rfl⟩
  refine ⟨Function.extend (aux_decl_160 d (D * m)) (fun p => b p.1 p.2) fun _ => 0, ?_⟩
  convert hb using 1
  rw [← Fintype.sum_prod_type']
  refine (Fintype.sum_of_injective (aux_decl_160 d (D * m)) (aux_lem_11228 h) _ _ (fun φ hφ => ?_) fun p => ?_).symm
  · rw [Function.extend_apply' _ _ _ hφ]; simp
  · rw [(aux_lem_11228 h).extend_apply, aux_eq_lem_13719 h, aux_eq_lem_10256 i (b p.1 p.2), mul_assoc]

end
end aux_sym_4249.AuxNs385.AuxNs2943
