import Proofs.NumberField.NumberFieldMatrixFinrank29
import Proofs.Computability.ComputableListSum2

namespace AuxNs4304.AuxNs98.AuxNs6858

open Finset AuxNs6749 aux_sym_9224.aux_sym_7783

open private computable_lem_816 from Proofs.IntermediateField.IntermediateFieldNumberFieldMatrixEq5

variable {e C : ℕ → ℕ → ℕ} {α : Type} [Primcodable α] {g N d k t : α → ℕ}

theorem computable_sum_mem_lem {f : α → ℕ → ℕ → ℕ} (ht : Computable t)
    (hf : Computable fun x : α × ℕ × ℕ => f x.1 x.2.1 x.2.2) :
    Computable fun x => ∑ g ∈ range (t x + 1), ∑ k ∈ range (t x + 1), f x g k :=
  show Computable fun x => ((List.range (t x + 1)).map fun g => ((List.range (t x + 1)).map (f x g)).sum).sum from
    computable_sum_of_list_lem_4 (map (aux_lem_230 (aux_decl_289 ht)) (computable_sum_of_list_lem_4 (map (aux_lem_230 (aux_decl_289 (ht.comp .fst)))
      (hf.comp ((Computable.fst.comp .fst).pair ((Computable.snd.comp .fst).pair .snd))))))

variable (he : Computable₂ e) (hC : Computable₂ C) (hg : Computable g) (hN : Computable N) (hd : Computable d)
include he hC hg hN hd

theorem computable_lem_610 : Computable fun x => listSumDef_4 e C (g x) (N x) (d x) := by
  obtain ⟨r, hr, aux_sym_5656⟩ : ∃ r, Computable r ∧ ∀ x, auxDef_13897 (g x) (N x) (d x) = r x :=
    ⟨_, computable_lem_153 hg hN hd, fun _ => rfl⟩
  obtain ⟨c, hc, aux_sym_4538⟩ : ∃ c, Computable c ∧ ∀ x, aux_sym_1997 (g x) (N x) = c x :=
    ⟨_, Computable₂.comp (f := aux_sym_1997) (AuxNs2315.computable_lem_870.comp computable_lem_816) hg hN,
      fun _ => rfl⟩
  obtain ⟨D, hD, aux_sym_1682⟩ : ∃ D : α × ℕ → ℕ, Computable D ∧ ∀ x j, auxDef_11806 (e j) (g x) (N x) (r x) = D (x, j) :=
    ⟨_, computable_lem_525 (hg.comp .fst) (hN.comp .fst) he .snd (hr.comp .fst), fun _ _ => rfl⟩
  obtain ⟨T, hT, eT⟩ : ∃ T : α × ℕ → ℕ, Computable T ∧ ∀ x j, bound (e j) (auxDef_8071 (g x) (N x) (r x)) = T (x, j) :=
    ⟨_, (computable_lem_755 he).comp .snd ((computable_lem_505 hg hN hr).comp .fst), fun _ _ => rfl⟩
  obtain ⟨m, hm, em⟩ : ∃ m, Computable m ∧ ∀ x,
      auxDef_243 (g x) (N x) ((List.range (d x + 1)).map fun j => D (x, j)).sum = m x :=
    ⟨_, computable_lem_344 hg hN (computable_sum_of_list_lem_4 (map (aux_lem_230 (add hd (.const 1))) hD)), fun _ => rfl⟩
  obtain ⟨S, hS, aux_sym_5370⟩ : ∃ S : α × ℕ → ℕ, Computable S ∧ ∀ x j,
      ((List.range (T (x, j) + 1)).map (C j)).sum = S (x, j) :=
    ⟨_, computable_sum_of_list_lem_4 (map (h := fun x n => C x.2 n) (aux_lem_230 (add hT (.const 1)))
      (hC.comp (Computable.snd.comp .fst) .snd)), fun _ _ => rfl⟩
  simp only [listSumDef_4, aux_sym_5656, aux_sym_4538, aux_sym_1682, eT, em, aux_sym_5370]
  fun_prop

theorem computable_lem_218 : Computable fun x => listSumDef_7 e C (g x) (N x) (d x) := by
  obtain ⟨r, hr, aux_sym_5656⟩ : ∃ r, Computable r ∧ ∀ x, auxDef_13897 (g x) (N x) (d x) = r x :=
    ⟨_, computable_lem_153 hg hN hd, fun _ => rfl⟩
  obtain ⟨D, hD, aux_sym_1682⟩ : ∃ D : α × ℕ → ℕ, Computable D ∧ ∀ x j, auxDef_11806 (e j) (g x) (N x) (r x) = D (x, j) :=
    ⟨_, computable_lem_525 (hg.comp .fst) (hN.comp .fst) he .snd (hr.comp .fst), fun _ _ => rfl⟩
  obtain ⟨S, hS, aux_sym_5370⟩ : ∃ S, Computable S ∧ ∀ x, listSumDef_4 e C (g x) (N x) (d x) = S x :=
    ⟨_, computable_lem_610 he hC hg hN hd, fun _ => rfl⟩
  obtain ⟨Z, aux_sym_5944, eZ⟩ : ∃ Z, Computable Z ∧ ∀ x, sumDef_48 (3 ^ (1 + S x * 2 + 4 ^ g x * d x + d x)) = Z x :=
    ⟨_, computable_lem_480.comp (by fun_prop), fun _ => rfl⟩
  simp only [listSumDef_7, aux_sym_5656, aux_sym_1682, aux_sym_5370, eZ]
  exact add (computable_sum_of_list_lem_4 (map (aux_lem_230 (add hd (.const 1))) hD)) (add (.const 1) aux_sym_5944)

omit he hC hN in
theorem computable_lem_124 (hk : Computable k) : Computable fun x => auxDef_12550 (g x) (k x) (d x) := by
  unfold auxDef_12550 auxDef_13393 aux_sym_5756
  fun_prop

attribute [local irreducible] Computable

omit hg hN in
theorem computable_lem_738 (ht : Computable t) : Computable fun x => sumDef_220 e C (d x) (t x) := by
  unfold sumDef_220
  refine mul (.const 2) (aux_decl_18 (computable_sum_mem_lem (f := fun x g k =>
    (listSumDef_7 e C g (2 * aux_sym_5756 g) (auxDef_12550 g k (d x)) + 2) * (2 * aux_sym_5756 g) ^ 2) ht ?_))
  have hN : Computable fun x : α × ℕ × ℕ => 2 * aux_sym_5756 x.2.1 := by
    unfold aux_sym_5756
    fun_prop
  have hD := computable_lem_124 (Computable.fst.comp .snd) (hd.comp .fst) (Computable.snd.comp .snd)
  have hT := computable_lem_218 he hC (Computable.fst.comp .snd) hN hD
  exact mul (add hT (.const 2)) (pow hN (.const 2))

omit hg hN in
theorem computable_lem_89 (ht : Computable t) : Computable fun x => sumDef_54 e C (d x) (t x) := by
  unfold sumDef_54
  refine computable_sum_mem_lem (f := fun x g k => (auxDef_6428 (auxDef_12550 g k (d x)) + 2 * 64 ^ g + 2) *
    (((16 * (2 * aux_sym_5756 g * k) ^ 2) ^ g) ^ 2 + (4 ^ g * auxDef_12550 g k (d x) + 2) *
      auxDef_2374 e C g (2 * aux_sym_5756 g) (auxDef_12550 g k (d x))) *
    (auxDef_12550 g k (d x) * (2 * aux_sym_5756 g) ^ 2) + auxDef_12550 g k (d x)) ht ?_
  have hN : Computable fun x : α × ℕ × ℕ => 2 * aux_sym_5756 x.2.1 := by
    unfold aux_sym_5756
    fun_prop
  have hD := computable_lem_124 (Computable.fst.comp .snd) (hd.comp .fst) (Computable.snd.comp .snd)
  obtain ⟨M, hM, aux_sym_8077⟩ : ∃ M, Computable M ∧ ∀ x : α × ℕ × ℕ,
      auxDef_2374 e C x.2.1 (2 * aux_sym_5756 x.2.1) (auxDef_12550 x.2.1 x.2.2 (d x.1)) = M x :=
    ⟨_, computable_lem_272 (Computable.fst.comp .snd) hN he hC hD, fun _ => rfl⟩
  obtain ⟨S, hS, aux_sym_5370⟩ : ∃ S, Computable S ∧ ∀ x : α × ℕ × ℕ,
      auxDef_6428 (auxDef_12550 x.2.1 x.2.2 (d x.1)) = S x :=
    ⟨_, computable_lem_624.comp hD, fun _ => rfl⟩
  obtain ⟨L, hL, eL⟩ : ∃ L, Computable L ∧ ∀ x : α × ℕ × ℕ, auxDef_12550 x.2.1 x.2.2 (d x.1) = L x := ⟨_, hD, fun _ => rfl⟩
  obtain ⟨V, hV, aux_sym_10544⟩ : ∃ V, Computable V ∧ ∀ x : α × ℕ × ℕ, 2 * aux_sym_5756 x.2.1 = V x := ⟨_, hN, fun _ => rfl⟩
  simp only [aux_sym_8077, aux_sym_5370]
  simp only [eL, aux_sym_10544]
  fun_prop

omit hg hN hd in
theorem computable_lem_748 : Computable₂ (auxDef_450 e C) := by
  have hT := computable_lem_738 (α := (ℕ × ℕ) × ℕ × ℕ × ℕ) he hC (Computable.snd.comp .fst)
    (t := fun q => 8 * q.1.1 + q.2.1) (by fun_prop)
  have hL := computable_lem_89 (α := (ℕ × ℕ) × ℕ × ℕ × ℕ) he hC (Computable.snd.comp .fst)
    (t := fun q => 8 * q.1.1 + q.2.1) (by fun_prop)
  obtain ⟨T, hT, eT⟩ : ∃ T, Computable T ∧ ∀ q : (ℕ × ℕ) × ℕ × ℕ × ℕ, sumDef_220 e C q.1.2 (8 * q.1.1 + q.2.1) = T q :=
    ⟨_, hT, fun _ => rfl⟩
  obtain ⟨L, hL, eL⟩ : ∃ L, Computable L ∧ ∀ q : (ℕ × ℕ) × ℕ × ℕ × ℕ, sumDef_54 e C q.1.2 (8 * q.1.1 + q.2.1) = L q :=
    ⟨_, hL, fun _ => rfl⟩
  have step : Computable fun q : (ℕ × ℕ) × ℕ × ℕ × ℕ => aux_decl_739 e C q.1.2 (8 * q.1.1) q.2 := by
    simp only [aux_decl_739, eT, eL, aux_sym_5676, auxDef_1742]
    fun_prop
  have it : Computable fun a : ℕ × ℕ => (aux_decl_739 e C a.2 (8 * a.1))^[8 * a.1 + 1] (1, 1, 1) :=
    iterate step (by fun_prop) (.const _)
  unfold Computable₂ auxDef_450 aux_sym_6090
  exact mul (mul (.const 128) (add .snd (.const 1))) (snd (snd it))

end AuxNs4304.AuxNs98.AuxNs6858
