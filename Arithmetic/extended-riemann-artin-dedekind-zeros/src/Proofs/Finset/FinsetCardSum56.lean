module

public import Proofs.Finset.FinsetCardOptionLe8
public import Proofs.Finset.FinsetCardSum71

@[expose] public section

namespace aux_sym_4249.AuxNs385.AuxNs429.aux_sym_348
open Finset aux_sym_10366 Classical
open aux_sym_6343 (zmodDef)
open W (F)
open Comp (aux_sym_9419 aux_sym_8261 aux_sym_7789 aux_sym_845 aux_lt_lem_699 aux_injective_lem_145 aux_sym_4844)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
variable {D aux_sym_9860 X Λ W : Type} [Fintype D] [Fintype aux_sym_9860] [Fintype X] {z : ℕ} [Fact (2 ≤ z)]

abbrev aux_sym_2821 (D aux_sym_9860 : Type) := D × aux_sym_1288 D aux_sym_9860 × aux_sym_1288 D aux_sym_9860

section cells
variable (cl : aux_sym_2821 D aux_sym_9860 → Bool → Fin z → Λ) (g : AuxStruct77 D aux_sym_9860)
def aux_sym_10046 : Fin 4 → Fin z → Λ := ![cl (aux_sym_390 g) false, cl (aux_decl_150 g) false, cl (aux_sym_390 g) true, cl (aux_decl_150 g) true]
def aux_sym_4544 (s : ℕ × ℕ) (v : Fin 4) (p : ℕ) : Λ :=
  aux_sym_10046 cl g v (.ofNat z (p + (![s.1, s.2, s.1, s.2] v - aux_sym_10091 s * 4)))
def auxDef_8714 (b : Bool) (p : Fin 5) (s : Bool) : Fin 4 :=
  cond s (![auxDef_9173 (!b) false false, auxDef_9173 (!b) true false, 2, 2, 3] p) (![0, 2, 0, 0, 1] p)
abbrev aux_sym_9224 (D aux_sym_9860 Λ : Type) (z : ℕ) := Λ ⊕ (AuxStruct77 D aux_sym_9860 × Fin 4) × Bool × Fin z
def aux_sym_119 (b : Bool) (s : ℕ × ℕ) (p : Fin 5) (t : Bool) (j : Fin z) : aux_sym_9224 D aux_sym_9860 Λ z :=
  let v := auxDef_8714 b p t
  let u := cond t (.inl (aux_sym_4544 cl g s v j)) (.inr ((g, v), false, j))
  ![u, u, .inr ((g, v), true, j), .inl (aux_sym_10046 cl g v j), .inl (aux_sym_10046 cl g v j)] p
end cells

variable (π : D → Equiv.Perm X) (cl : aux_sym_2821 D aux_sym_9860 → Bool → Fin z → Λ) (n : aux_sym_2821 D aux_sym_9860 → X → ℕ)
def auxDef_13035 (g : AuxStruct77 D aux_sym_9860) (v : Fin 4) (o : X) : X × aux_sym_1288 D aux_sym_9860 := (aux_decl_187 π g v o, aux_sym_8265 g v)
lemma aux_injective_lem_247 (g : AuxStruct77 D aux_sym_9860) (v) : (auxDef_13035 π g v).Injective := by
  exact fun x y h => (aux_decl_187 π g v).injective (congrArg Prod.fst h)
def auxDef_5647 (o : X) (g : AuxStruct77 D aux_sym_9860) : ℕ × ℕ := (n (aux_sym_390 g) o, n (aux_decl_150 g) o)
def aux_sym_5108 (a : X × aux_sym_1288 D aux_sym_9860 → Λ → W) : Prop :=
  (∀ (k : aux_sym_941 D aux_sym_9860) o (j : Fin z), j < n k o →
    a (o, k.1.2.1) (cl k false j) = a (π k.1.1 o, k.1.2.2) (cl k true j)) ∧
  ∀ g o, (∀ j : Fin z, j < n (aux_sym_390 g) o - aux_sym_10091 (auxDef_5647 n o g) * 4 →
      a (auxDef_13035 π g 0 o) (aux_sym_10046 cl g 0 j) = a (auxDef_13035 π g 2 o) (aux_sym_10046 cl g 2 j)) ∧
    ∀ j : Fin z, j < n (aux_decl_150 g) o - aux_sym_10091 (auxDef_5647 n o g) * 4 →
      a (auxDef_13035 π g 1 o) (aux_sym_10046 cl g 1 j) = a (auxDef_13035 π g 3 o) (aux_sym_10046 cl g 3 j)
def aux_sym_4681 (a : X × aux_sym_1288 D aux_sym_9860 → Λ → W) (g : AuxStruct77 D aux_sym_9860) (o : X) (j : ℕ) : Fin 4 → Fin 4 → W :=
  auxDef_9767 (aux_sym_4544 cl g (auxDef_5647 n o g)) j fun v => a (auxDef_13035 π g v o)

variable {π cl n}
lemma aux_iff_lem_1472 {a m : ℕ} (h : m ≤ a) (h' : a ≤ z) (P : Fin z → Prop) : (∀ j : Fin z, j < a → P j) ↔
    (∀ j : Fin z, j < a - m → P j) ∧ ∀ p < m, P (.ofNat z (p + (a - m))) := by
  refine ⟨fun H => ⟨fun j hj => H j (by omega),
    fun p hp => H _ ((Nat.mod_le _ _).trans_lt (by omega))⟩,
    fun ⟨H1, H2⟩ j hj => if h : (j : ℕ) < a - m then H1 j h else ?_⟩
  convert H2 (j - (a - m)) (by omega)
  ext; rw [Fin.val_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
lemma aux_iff_lem_1284 {c : ℕ} (hc : c ≤ z) (P : ℕ → Prop) :
    (∀ p < c * 4, P p) ↔ ∀ j : Fin z, j < c → ∀ r : Fin 4, P (r + 4 * j) := by
  refine ⟨fun H j hj r => H _ (by omega), fun H p hp => ?_⟩
  have := H ⟨p / 4, by omega⟩ (show p / 4 < c by omega) ⟨p % 4, by omega⟩
  simpa [Nat.mod_add_div] using this
lemma aux_le_lem_8334 (o : X) (g : AuxStruct77 D aux_sym_9860) :
    aux_sym_10091 (auxDef_5647 n o g) * 4 ≤ n (aux_sym_390 g) o ∧ aux_sym_10091 (auxDef_5647 n o g) * 4 ≤ n (aux_decl_150 g) o := by
  exact le_min_iff.mp (aux_lem_5329 _)

lemma aux_iff_lem_1879 (hn : ∀ k o, n k o ≤ z) (a : X × aux_sym_1288 D aux_sym_9860 → Λ → W) :
    (∀ k o (j : Fin z), j < n k o → a (aux_sym_9551 π k.1 false o, cond false k.2.2 k.2.1) (cl k false j) =
      a (aux_sym_9551 π k.1 true o, cond true k.2.2 k.2.1) (cl k true j)) ↔
    aux_sym_5108 π cl n a ∧ ∀ u : (AuxStruct77 D aux_sym_9860 × X) × Fin z, u.2 < aux_sym_10091 (auxDef_5647 n u.1.2 u.1.1) →
      aux_sym_4681 π cl n a u.1.1 u.1.2 u.2 0 = aux_sym_4681 π cl n a u.1.1 u.1.2 u.2 2 ∧
      aux_sym_4681 π cl n a u.1.1 u.1.2 u.2 1 = aux_sym_4681 π cl n a u.1.1 u.1.2 u.2 3 := by
  simp only [aux_bijective_lem_42.surjective.forall, Sum.forall, Sum.elim_inl, Sum.elim_inr, aux_sym_5108, and_assoc,
    Prod.forall (β := Fin z), Prod.forall (β := X)]
  refine and_congr Iff.rfl (forall_and.symm.trans (Iff.trans (forall_congr' fun g =>
    forall_and.symm.trans (Iff.trans (forall_congr' fun o => ?_) forall_and)) forall_and))
  obtain ⟨h0, h1⟩ := aux_le_lem_8334 (n := n) o g
  have hc : aux_sym_10091 (auxDef_5647 n o g) ≤ z := by have := hn (aux_sym_390 g) o; omega
  rw [aux_iff_lem_1472 h0 (hn _ _), aux_iff_lem_1472 h1 (hn _ _), and_and_and_comm]
  simp only [aux_iff_lem_1284 hc, funext_iff, imp_and, forall_and]
  rfl

abbrev aux_sym_2554 (D aux_sym_9860 Λ : Type) (z : ℕ) := (aux_sym_1288 D aux_sym_9860 × aux_sym_1288 D aux_sym_9860) × aux_sym_9224 D aux_sym_9860 Λ z
variable (cl) in
def auxDef_6791 (m : aux_sym_941 D aux_sym_9860 → ℕ) (b b' : Bool) (k : aux_sym_941 D aux_sym_9860) (p : Fin 5) : aux_sym_5701 z (aux_sym_2554 D aux_sym_9860 Λ z) :=
  (if p = 0 then m (aux_sym_7369 b b' k) else 0, (false, true), fun t j =>
    (cond t (aux_sym_2220 b' k.1.2.2, k.1.2.2) (aux_sym_2220 b k.1.2.1, k.1.2.1), .inl (cl (aux_sym_7369 b b' k) t j)))
variable (cl) in
def auxDef_14153 (μ : AuxStruct77 D aux_sym_9860 → aux_sym_2916) (b : Bool) (g : AuxStruct77 D aux_sym_9860) (p : Fin 5) : aux_sym_5701 z (aux_sym_2554 D aux_sym_9860 Λ z) :=
  (aux_decl_142 b (μ (aux_decl_34 b p g)) p, sd b p, fun t j =>
    ((aux_sym_8265 (aux_decl_34 b p g) (auxDef_8714 b p t), aux_sym_2220 b (aux_sym_8265 (aux_decl_34 b p g) (auxDef_8714 b p t))),
      aux_sym_119 cl (aux_decl_34 b p g) b (μ (aux_decl_34 b p g)).1 p t j))
variable (π cl n) in
def aux_sym_2926 (μ : X → AuxStruct77 D aux_sym_9860 → aux_sym_2916) (op : X → Bool) (q : aux_sym_941 D aux_sym_9860 ⊕ AuxStruct77 D aux_sym_9860) (p : Fin 5) (o : X) :
    aux_sym_5701 z (aux_sym_2554 D aux_sym_9860 Λ z) :=
  q.elim (fun k => auxDef_6791 cl (n · o) (op o) (op (π k.1.1 o)) k p) fun g => auxDef_14153 cl (μ o) (op o) g p
variable (π) in
def auxDef_106 (b : Bool) (x : X × aux_sym_1288 D aux_sym_9860) : X × aux_sym_1288 D aux_sym_9860 × aux_sym_1288 D aux_sym_9860 :=
  (aux_decl_35 π (aux_sym_2220 b x.2) x.1, x.2, aux_sym_2220 b x.2)
variable (π cl n) in
def auxDef_7344 (μ : X → AuxStruct77 D aux_sym_9860 → aux_sym_2916) (op : X → Bool) (a : X × aux_sym_1288 D aux_sym_9860 → aux_sym_9224 D aux_sym_9860 Λ z → W) : Prop :=
  aux_sym_5108 π cl n (fun x l => a x (.inl l)) ∧
    ∀ g o, auxDef_5542 (!op o) (aux_sym_10091 (μ o g).1) ((μ o g).2 !op o) (aux_sym_4544 cl g (μ o g).1)
    fun v l => a (auxDef_13035 π g v o) (l.map id ((g, v), ·))

variable {μ : X → AuxStruct77 D aux_sym_9860 → aux_sym_2916} {op : X → Bool}
lemma aux_iff_lem_437 (hμ : ∀ o g, (μ o g).1 = auxDef_5647 n o g) (a : X → aux_sym_2554 D aux_sym_9860 Λ z → W) :
    (∀ q o p (j : Fin z), j < (aux_sym_2926 π cl n μ op q p o).1 →
      a (aux_sym_4233 π q (aux_sym_2926 π cl n μ op q p o).2.1.1 o) ((aux_sym_2926 π cl n μ op q p o).2.2 false j) =
        a (aux_sym_4233 π q (aux_sym_2926 π cl n μ op q p o).2.1.2 o) ((aux_sym_2926 π cl n μ op q p o).2.2 true j)) ↔
    auxDef_7344 π cl n μ op fun x l => a (auxDef_106 π (op x.1) x).1 ((auxDef_106 π (op x.1) x).2, l) := by
  rw [Sum.forall, auxDef_7344, aux_sym_5108, and_assoc]
  refine and_congr ?_ ?_
  · refine forall_swap.trans (Iff.trans (forall_congr' fun o => ?_) forall_swap)
    refine Iff.trans ?_ (aux_lem_18957 (op o) fun d => op (π d o)).surjective.forall.symm
    simp [Fin.forall_fin_succ, aux_sym_7369, aux_sym_4233, aux_sym_2926, auxDef_6791, auxDef_106]
  · refine Iff.trans ?_ ((forall_congr' fun g => forall_and).trans forall_and)
    refine forall_swap.trans (Iff.trans (forall_congr' fun o => ?_) forall_swap)
    rw [forall_swap, forall_congr' fun p => (aux_lem_27597 (op o) p).surjective.forall, forall_swap]
    refine forall_congr' fun g => ?_
    simp only [aux_sym_2926, auxDef_14153, Sum.elim_inr, aux_lem_27597 _ _ g, auxDef_5542]
    cases hb : op o <;>
      simp [hb, hμ, Fin.forall_fin_succ, aux_decl_34, sd, auxDef_8714, aux_sym_8265, aux_decl_187, aux_sym_4233, aux_decl_35, aux_sym_390, aux_decl_150, aux_sym_119, auxDef_9173, aux_decl_142, auxDef_106,
        auxDef_13035, auxDef_5647] <;> simp [aux_sym_2220] <;> tauto

lemma sum_eq_lem_170 {M : Type} [AddCommMonoid M] (f : aux_sym_2821 D aux_sym_9860 → M) :
    ∑ k, f k = ∑ k : aux_sym_941 D aux_sym_9860, f k + (∑ g, f (aux_sym_390 g) + ∑ g, f (aux_decl_150 g)) := by
  simp [← aux_bijective_lem_42.sum_comp f]

lemma aux_lem_4494 {K : ℕ} (hμ : ∀ o g, (μ o g).1 = auxDef_5647 n o g)
    (hr : ∀ o g row, (μ o g).2 row ≤ 8 * aux_sym_10091 (μ o g).1)
    (hn : ∀ k o, n k o ≤ K) (q p o) : (aux_sym_2926 π cl n μ op q p o).1 ≤ 2 * K := by
  rcases q with k | g
  · simp only [aux_sym_2926, Sum.elim_inl, auxDef_6791]
    split_ifs
    exacts [(hn _ o).trans (by omega), Nat.zero_le _]
  · simp only [aux_sym_2926, Sum.elim_inr, auxDef_14153]
    generalize aux_decl_34 (op o) p g = g'
    have h1 := hr o g' (!op o); have h2 := aux_lem_5329 (μ o g').1
    have := hn (aux_sym_390 g') o; have := hn (aux_decl_150 g') o
    fin_cases p <;> simp [aux_decl_142, hμ, auxDef_5647] at h1 h2 ⊢ <;> omega

lemma sum_lem_235 (hμ : ∀ o g, (μ o g).1 = auxDef_5647 n o g)
    (hr : ∀ o g row, (μ o g).2 row ≤ 8 * aux_sym_10091 (μ o g).1) :
    ∑ q, ∑ o, ∑ p, (aux_sym_2926 π cl n μ op q p o).1 ≤ 3 * ∑ k, ∑ o, n k o := by
  rw [sum_comm, sum_comm (f := n), mul_sum]
  refine sum_le_sum fun o _ => ?_
  have := sum_le_sum fun g (_ : g ∈ univ) =>
    show ∑ p, aux_decl_142 (op o) (μ o g) p ≤ 3 * (n (aux_sym_390 g) o + n (aux_decl_150 g) o) by
      have h1 := hr o g (!op o); have h2 := aux_lem_5329 (μ o g).1
      simp [Fin.sum_univ_five, aux_decl_142, hμ, auxDef_5647] at h1 h2 ⊢; omega
  rw [sum_comm, ← sum_congr rfl fun p _ =>
    (aux_lem_27597 (op o) p).bijective.sum_comp _, sum_comm,
    ← mul_sum, sum_add_distrib] at this
  rw [Fintype.sum_sum_type, sum_eq_lem_170,
    ← (aux_lem_18957 (op o) fun d => op (π d o)).bijective.sum_comp fun k : aux_sym_941 D aux_sym_9860 => n k o]
  simp [aux_sym_2926, auxDef_6791, auxDef_14153]; omega

abbrev aux_sym_199 (q : aux_sym_941 D aux_sym_9860 ⊕ AuxStruct77 D aux_sym_9860) : ℕ := q.elim (fun _ => 640) fun _ => 1279

lemma sum_lem_24 (o : X) : ∑ q, (∑ p, ((aux_sym_2926 π cl n μ op q p o).aux_decl_88 : ℝ)) ^ 2 / aux_sym_199 q =
    (∑ k : aux_sym_941 D aux_sym_9860, (n k o : ℝ) ^ 2) / 640 + aux_sym_4185 (μ o) (op o) / 1279 := by
  rw [Fintype.sum_sum_type, aux_sym_4185, sum_div, sum_div]
  congr 1
  simp [aux_sym_2926, auxDef_6791, aux_sym_5701.aux_decl_88]
  exact (aux_lem_18957 (op o) fun d => op (π d o)).bijective.sum_comp
    fun k : aux_sym_941 D aux_sym_9860 => (n k o : ℝ) ^ 2 / 640

end
end aux_sym_4249.AuxNs385.AuxNs429.aux_sym_348
