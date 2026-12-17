module

public import Proofs.Finset.ExpFinsetCard2

@[expose] public section

open Finset

namespace aux_sym_4249.AuxStruct2

open AuxNs787

set_option linter.unusedSectionVars false

variable {V : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
  [∀ v, Fintype (Z v)] {ι : Type} [Fintype ι] [DecidableEq ι]

theorem card_lem_157 {κ : Type} [Fintype κ] [DecidableEq κ] (T : (∀ v, X v) → ℚ) :
    AuxNs2818 (aux_decl_529 (X := fun _ : κ => X) fun _ => T) (aux_sym_9569 (Fintype.card κ) T) :=
  AuxNs2818.sub' (fun _ x i => x ((Fintype.equivFin κ).symm i)) fun x =>
    ((Fintype.equivFin κ).symm.prod_comp fun k => T fun v => x v k).symm

theorem aux_lem_307 (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) (n a c : ι → ℕ) :
    AuxNs2818 (aux_decl_529 fun i => aux_sym_9569 (n i) (aux_sym_6806 (aux_sym_9569 (a i) S) (aux_sym_9569 (c i) T)))
      (aux_sym_6806 (aux_sym_9569 (∑ i, n i * a i) S) (aux_sym_9569 (∑ i, n i * c i) T)) := by
  have hcard : ∀ b : ι → ℕ, Fintype.card (Σ i, Fin (n i) × Fin (b i)) = ∑ i, n i * b i := fun b => by simp
  rw [← hcard, ← hcard]
  refine AuxNs2818.trans (AuxNs2818.sub' (fun _ x => (fun k => (x k.1 k.2.1).1 k.2.2, fun k => (x k.1 k.2.1).2 k.2.2))
    fun x => ?_) ((card_lem_157 S).aux_sym_6806 (card_lem_157 T))
  simp only [aux_decl_529, aux_sym_9569, aux_sym_6806, prod_mul_distrib, Fintype.prod_sigma, Fintype.prod_prod_type]

def aux_decl_297 {j : ℕ} (ω : Fin j → ι) (i : ι) : ℕ := Fintype.card {l // ω l = i}

theorem sum_eq_lem_329 {j : ℕ} (ω : Fin j → ι) (a : ι → ℕ) : ∑ i, aux_decl_297 ω i * a i = ∑ l, a (ω l) := by
  rw [← Fintype.sum_fiberwise' ω a]
  simp [aux_decl_297]

theorem sum_eq_lem_307 {j : ℕ} (ω : Fin j → ι) : ∑ i, aux_decl_297 ω i = j := by
  simpa using sum_eq_lem_329 ω fun _ => 1

theorem aux_lem_28715 {j : ℕ} (ω : Fin j → ι) (B : ι → (∀ v, X v) → ℚ) :
    ∃ g : ∀ v, (Fin j → X v) → ∀ i, Fin (aux_decl_297 ω i) → X v, ∀ x,
      aux_decl_529 (X := fun _ => X) (fun l => B (ω l)) x = aux_decl_529 (fun i => aux_sym_9569 (aux_decl_297 ω i) (B i)) fun v => g v (x v) := by
  refine ⟨fun _ x i k => x ((Fintype.equivFin {l // ω l = i}).symm k), fun x => ?_⟩
  rw [aux_decl_529, ← Fintype.prod_fiberwise ω]
  refine prod_congr rfl fun i _ => ?_
  rw [← (Fintype.equivFin {l // ω l = i}).symm.prod_comp]
  exact prod_congr rfl fun k _ => by rw [((Fintype.equivFin {l // ω l = i}).symm k).2]

variable [Nonempty V]

theorem exp_lem_28 {T : (∀ v, X v) → ℚ} (hT : Integral T ∧ T ≠ 0) {m n : ℕ} (h : m ≤ n) :
    AuxNs3608 (Real.exp (aux_decl_269 T * n)) (aux_sym_9569 m T) (aux_sym_9569 n T) := by
  refine (AuxNs3608.aux_lem_14589 hT.1 hT.2 (aux_le_lem_10656 T) h).mono ((exp_le_lem_70 (aux_le_lem_2975 T) _).trans ?_)
  gcongr
  exacts [aux_le_lem_2975 T, Nat.sub_le _ _]

theorem AuxNs2797.aux_decl_1013 {B : ι → (∀ v, X v) → ℚ} {S : (∀ v, Y v) → ℚ} {T : (∀ v, Z v) → ℚ}
    (hS : Integral S ∧ S ≠ 0) (hT : Integral T ∧ T ≠ 0) {a c : ι → ℕ} {K : ι → ℝ} {η H : ℝ}
    (h : ∀ i (n : ℕ), AuxNs2797 (K i * Real.exp (η * n)) (H ^ n) (aux_sym_9569 n (B i)) (aux_sym_9569 n (aux_sym_6806 (aux_sym_9569 (a i) S) (aux_sym_9569 (c i) T))))
    {j : ℕ} (ω : Fin j → ι) {α β : ℕ} (hα : ∑ l, a (ω l) ≤ α) (hβ : ∑ l, c (ω l) ≤ β) :
    AuxNs2797 ((∏ i, K i) * Real.exp (η * j)) (H ^ j * (Real.exp (aux_decl_269 S * α) * Real.exp (aux_decl_269 T * β)))
      (aux_decl_529 (X := fun _ => X) fun l => B (ω l)) (aux_sym_6806 (aux_sym_9569 α S) (aux_sym_9569 β T)) := by
  obtain ⟨g, hg⟩ := aux_lem_28715 ω B
  rw [← sum_eq_lem_329] at hα hβ
  have key := (((AuxNs2797.aux_decl_529 fun i => h i (aux_decl_297 ω i)).aux_lem_4719 (aux_lem_307 S T _ a c)).aux_lem_7599
    ((exp_lem_28 hS hα).aux_sym_6806 (exp_lem_28 hT hβ))).aux_sym_60 g hg
  rwa [prod_mul_distrib, ← Real.exp_sum, ← mul_sum, ← Nat.cast_sum, prod_pow_eq_pow_sum, sum_eq_lem_307] at key

end aux_sym_4249.AuxStruct2
