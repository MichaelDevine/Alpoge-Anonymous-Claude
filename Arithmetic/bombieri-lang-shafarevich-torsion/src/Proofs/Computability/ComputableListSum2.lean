import Proofs.Computability.ComputableListSum3

namespace AuxNs4304

open AuxNs6749 aux_sym_9224.aux_sym_7783

open private computable_lem_816 from Proofs.IntermediateField.IntermediateFieldNumberFieldMatrixEq5

variable {e C : ℕ → ℕ → ℕ} {α : Type} [Primcodable α] {g N d k r : α → ℕ}

theorem computable_lem_755 (he : Computable₂ e) : Computable₂ fun k n => bound (e k) n := by
  have hs : Computable₂ fun k n => aux_sym_302 (e k) n := by
    obtain ⟨f, hf, aux_sym_2110⟩ : ∃ f : ℕ × ℕ → ℕ, Computable f ∧ ∀ k n, e k n = f (k, n) := ⟨_, he, fun _ _ => rfl⟩
    simp only [Computable₂, aux_sym_302, aux_sym_2110]
    fun_prop
  exact iterate (h := fun (x : ℕ × ℕ) n => aux_sym_302 (e x.1) n) (n := fun x => x.2 + 1) (g := fun x => x.2)
    (hs.comp (Computable.fst.comp .fst) .snd) (Computable.succ.comp .snd) .snd

theorem computable_lem_480 : Computable sumDef_48 := computable_sum_of_list_lem_4 (map computable_lem_819 (aux_decl_250 .snd))

theorem computable_lem_624 : Computable auxDef_6428 := by
  unfold auxDef_6428
  fun_prop

variable (hg : Computable g) (hN : Computable N)
include hg hN

theorem computable_lem_344 (hk : Computable k) : Computable fun x => auxDef_243 (g x) (N x) (k x) := by
  unfold auxDef_243
  fun_prop

theorem computable_lem_643 (hk : Computable k) : Computable fun x => aux_decl_430 (k x) (g x) (N x) := by
  unfold aux_decl_430
  fun_prop

theorem computable_lem_834 (hd : Computable d) : Computable fun x => auxDef_6237 (g x) (N x) (d x) := by
  unfold auxDef_6237
  fun_prop

theorem computable_lem_153 (hd : Computable d) : Computable fun x => auxDef_13897 (g x) (N x) (d x) := by
  have hk := computable_lem_690.comp hg hN
  unfold auxDef_13897 auxDef_4748
  exact add (mul hd (add (add (mul (add (computable_lem_643 hg hN hk) (.const 1)) hk) (.const 1))
    (computable_lem_624.comp hd))) (.const 1)

theorem computable_lem_505 (hr : Computable r) : Computable fun x => auxDef_8071 (g x) (N x) (r x) := by
  have hk := computable_lem_690.comp hg hN
  unfold auxDef_8071
  exact add (add (add (add (computable_lem_643 hg hN hk) (mul hr (pow hN (mul (.const 2) hg)))) hr) hk) (.const 1)

theorem computable_lem_525 (he : Computable₂ e) (hk : Computable k) (hr : Computable r) :
    Computable fun x => auxDef_11806 (e (k x)) (g x) (N x) (r x) := by
  have : Computable fun x => (N x ^ (2 * g x) + 1) * auxDef_1742 (g x) (N x) := by
    unfold auxDef_1742
    fun_prop
  unfold auxDef_11806
  exact add ((computable_lem_755 he).comp hk (computable_lem_505 hg hN hr)) this

theorem computable_lem_341 (hd : Computable d) (hk : Computable k) :
    Computable fun x => auxDef_8590 (g x) (N x) (d x) (k x) := by
  have : Computable fun x => 3 ^ (1 + k x * 2 + 4 ^ g x * d x + d x) := by fun_prop
  unfold auxDef_8590
  exact add hk (mul (add (.const 1) hk)
    (pow (computable_lem_344 hg hN (add (.const 1) (computable_lem_480.comp this))) (.const 2)))

theorem computable_lem_272 (he : Computable₂ e) (hC : Computable₂ C) (hd : Computable d) :
    Computable fun x => auxDef_2374 e C (g x) (N x) (d x) := by
  refine computable_lem_341 hg hN hd ?_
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

theorem computable_lem_521 (he : Computable₂ e) (hC : Computable₂ C) (hd : Computable d) :
    Computable fun x => auxDef_8556 e C (g x) (N x) (d x) := by
  have level := computable_lem_834 hg hN hd
  unfold auxDef_8556
  exact add (computable_lem_272 hg hN he hC level) level

end AuxNs4304
