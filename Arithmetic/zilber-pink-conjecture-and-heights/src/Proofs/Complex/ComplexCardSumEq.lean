import Proofs.MvPolynomial.MvpolyIdealComplexLe2
import Proofs.Complex.ComplexLe4
import Proofs.MvPolynomial.MvpolyMatrixSubmodule59

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 800000
namespace AuxNs5875.AuxNs2714
open aux_sym_4729 aux_sym_4729.K aux_sym_4729.AuxNs924
open aux_sym_9078 (aux_sym_5591)
open aux_sym_2832.C (aux_lem_7253)
variable {κ κ₂ ι : Type} {n n' m m' m₂ Z : ℕ}

theorem aux_eq_lem_9196 (j k R : ℕ) : A j (A k R) = A (j + k) R := (Function.iterate_add_apply _ _ _ _).symm
theorem aux_sym_68 {π₁ : κ₂ → κ} {π₂ : κ₂ → ι} {a a' : κ → ℂ} {b b' : ι → ℂ} {u : ι} (aux_sym_6786 : ∀ k, ∃ i, π₁ i = k ∧ π₂ i = u) (hu : b u ≠ 0)
    (h : aux_sym_5591 (fun i => a (π₁ i) * b (π₂ i)) fun i => a' (π₁ i) * b' (π₂ i)) (n : a ≠ 0) : aux_sym_5591 a a' := by
  obtain ⟨s, -, e⟩ := aux_lem_7253 h
  have e : a = (s * b' u / b u) • a' := funext fun k => by
    obtain ⟨i, rfl, rfl⟩ := aux_sym_6786 k
    rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hu, congrFun e i, Pi.smul_apply, smul_eq_mul]
    ring
  exact aux_lem_7253 ⟨_, fun z => n (by rw [e, z, zero_smul]), e⟩
theorem of_complex_lem_255 {α : Type} [AuxNs165 ℂ α] {S S' : α → Prop} (h : aux_sym_7604 Z S) (l : Z ≤ n) (e : ∀ w, S' w ↔ S w) : aux_sym_7604 n S' :=
  P.aux_lem_13039 (fun _ _ _ _ q k => (e _).2 (h _ _ _ _ q ((e _).1 k))) l
variable (z : aux_sym_6058 Z)
include z
theorem aux_decl_262 (l : n ≤ Z) {a b : Fin n → ℂ} (u : ∀ i, aux_sym_1701 Z (a i)) (v : ∀ i, aux_sym_1701 Z (b i)) : aux_sym_1701 (A 1 Z) (∑ i, a i * b i) :=
  have : aux_sym_2733 (aux_sym_4813 z) n 0 := ⟨l⟩
  have : aux_sym_8737 ℂ (aux_sym_4813 z) a 0 := ⟨fun i => u i.1⟩
  have : aux_sym_8737 ℂ (aux_sym_4813 z) b 0 := ⟨fun i => v i.1⟩
  have := K.aux_sym_13 (K := ℂ) (aux_sym_4813 z) 99 (b := ∑ i, a i * b i)
  aux_sym_8505 (this ()) (aux_le_lem_1210 z 99)
theorem aux_sym_3958 (l : n ≤ Z) {b : ι → Fin n → ℂ} {t : ι → ℂ} {s : Fin n → ℂ} (u : ∀ p i, aux_sym_1701 Z (b p i)) (v : ∀ p, aux_sym_1701 Z (t p))
    (h : ∀ x, (∀ p, ∑ i, x i * b p i = t p) ↔ x = s) (i) : aux_sym_1701 (A 4 Z) (s i) := by
  have : aux_sym_2733 (aux_sym_4813 z) n 0 := ⟨l⟩
  have : ∀ p, aux_sym_8737 ℂ (aux_sym_4813 z) (b p) 0 := fun p => ⟨fun i => u p i.1⟩
  have : ∀ p, aux_sym_8737 ℂ (aux_sym_4813 z) (t p) 0 := fun p => ⟨fun _ => v p⟩
  have d : aux_sym_7604 (A 1 Z) fun x : Unit × (Fin n → ℂ) => ∀ p, ∑ i, x.2 i * b p i = t p := aux_lem_3209 z
  have c : aux_decl_368 ℂ (Fin n → ℂ) ≤ A 1 Z := aux_le_lem_3231 z _
  have r : aux_sym_9152 ℂ (A 2 (A 1 Z)) () s := ((AuxNs366.aux_lem_6471 Unit _ _ ((aux_sym_10768 z).aux_sym_8675 1) (Nat.zero_le _) c _ d () () s ((h s).2 rfl)).2
    ((Set.countable_singleton s).mono fun x e => (h x).1 e)).1
  rw [aux_eq_lem_9196] at r
  have q : auxDef_6426 ℂ (A 1 (A 3 Z)) s := AuxNs366.aux_sym_8548.1 Unit _ _ ((aux_sym_10768 z).aux_sym_8675 3) (Nat.zero_le _) (c.trans (AuxNs5875.aux_le_lem_6523 (by omega) Z)) _ _ (·.elim) r
  rw [aux_eq_lem_9196] at q
  exact q (i, ())
theorem complex_prod_eq_of_card_lem_2 [Fintype κ] [Fintype κ₂] (π₁ π₂ : κ₂ → κ) (α : Fin n → κ → ℕ) (α' : Fin n' → κ → ℕ) {S : (κ₂ × Fin m₂ → ℂ) → Prop}
    {G : (Fin m₂ → ℂ) × (Fin m → ℂ) → Prop} {G' : (Fin m₂ → ℂ) × (Fin m' → ℂ) → Prop}
    (l : Fintype.card κ ≤ Z ∧ Fintype.card κ₂ ≤ Z ∧ n ≤ Z ∧ n' ≤ Z ∧ m ≤ Z ∧ m' ≤ Z ∧ m₂ ≤ Z) (a : ∀ i k, α i k ≤ Z) (a' : ∀ i k, α' i k ≤ Z)
    (s : aux_sym_7604 Z S) (g : aux_sym_7604 Z G) (g' : aux_sym_7604 Z G') : aux_sym_7604 (A 1 Z) fun w : (Fin n × Fin m → ℂ) × (Fin n' × Fin m' → ℂ) =>
      ∃ (c c' : κ → ℂ) (η : Fin m₂ → ℂ) (t : Fin m → ℂ) (t' : Fin m' → ℂ), S (fun i => c (π₁ i.1) * c' (π₂ i.1) * η i.2) ∧ G (η, t) ∧ G' (η, t') ∧
        (∀ i, w.1 i = (∏ k, c k ^ α i.1 k) * t i.2) ∧ ∀ i, w.2 i = (∏ k, c' k ^ α' i.1 k) * t' i.2 := by
  obtain ⟨l1, aux_sym_1247, aux_sym_2187, aux_sym_3490, aux_sym_10256, aux_sym_6523, aux_sym_2344⟩ := l
  have : aux_sym_2733 (aux_sym_4813 z) (Fintype.card κ) 0 := ⟨l1⟩
  have : aux_sym_2733 (aux_sym_4813 z) (Fintype.card κ₂) 0 := ⟨aux_sym_1247⟩
  have : aux_sym_2733 (aux_sym_4813 z) n 0 := ⟨aux_sym_2187⟩
  have : aux_sym_2733 (aux_sym_4813 z) n' 0 := ⟨aux_sym_3490⟩
  have : aux_sym_2733 (aux_sym_4813 z) m 0 := ⟨aux_sym_10256⟩
  have : aux_sym_2733 (aux_sym_4813 z) m' 0 := ⟨aux_sym_6523⟩
  have : aux_sym_2733 (aux_sym_4813 z) m₂ 0 := ⟨aux_sym_2344⟩
  have : ∀ i k, aux_sym_2733 (aux_sym_4813 z) (α i k) 0 := fun i k => ⟨a i k⟩
  have : ∀ i k, aux_sym_2733 (aux_sym_4813 z) (α' i k) 0 := fun i k => ⟨a' i k⟩
  have := (aux_sym_7622.aux_decl_157 (s := aux_sym_4813 z) s).comp
  have := (aux_sym_7622.aux_decl_157 (s := aux_sym_4813 z) g).comp
  have := (aux_sym_7622.aux_decl_157 (s := aux_sym_4813 z) g').comp
  exact aux_lem_3209 z
theorem aux_sym_4128 {g r M : ℕ} (a : g ≤ Z) (b : r ≤ Z) (c : M ≤ Z) : Fintype.card (aux_sym_2832.aux_sym_3063 g r M) ≤ A 1 Z :=
  have : aux_sym_2733 (aux_sym_4813 z) g 0 := ⟨a⟩
  have : aux_sym_2733 (aux_sym_4813 z) r 0 := ⟨b⟩
  have : aux_sym_2733 (aux_sym_4813 z) M 0 := ⟨c⟩
  (Fintype.card_prod _ _).trans_le ((Nat.mul_le_mul (Fintype.card_option.trans_le (Nat.succ_le_succ
    ((Fintype.card_subtype_le _).trans_eq (by simp)))) (by simp)).trans (aux_le_lem_3231 z ((r * r + 1) * M ^ (g + g))))

end AuxNs5875.AuxNs2714
