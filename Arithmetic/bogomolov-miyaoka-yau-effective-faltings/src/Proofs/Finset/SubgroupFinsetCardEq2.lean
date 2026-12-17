import Proofs.General.AuxLemmas866
import Proofs.Finset.FinsetCardOption47
import Proofs.Finset.FinsetListSumMem

open Equiv Equiv.Perm Function

namespace aux_sym_5167.aux_sym_7962.AuxNs102
open _root_.aux_sym_5167.aux_sym_7962.Order aux_sym_5167.aux_sym_7962.AuxNs102.AuxNs3344.AuxNs704.FinsetCardNs11
  aux_sym_5167.aux_sym_7962.AuxNs102.AuxNs3344.AuxNs704.FinsetListNs

section Walk
variable {d : ℕ} {V : Type} [DecidableEq V] [Fintype V] (hW : cardDef_3) (ε : Fin (d + 2) → Sym2 V)
include hW

private theorem aux_sym_8793 (v : V) (g h : Order.aux_sym_348 (d + 2)) : auxDef_106 ε v (g * h) = auxDef_106 ε (auxDef_106 ε v g) h :=
  (((hW d V ε v).2.2.2.2 g).1 h).1

private theorem aux_sym_754 (v : V) (g h : Order.aux_sym_348 (d + 2)) :
    aux_sym_310 ε v (g * h) = aux_sym_310 ε v g * aux_sym_310 ε (auxDef_106 ε v g) h :=
  (((hW d V ε v).2.2.2.2 g).1 h).2

private theorem aux_sym_4883 (v : V) : auxDef_106 ε v 1 = v := (hW d V ε v).2.1

private theorem aux_sym_2978 (v : V) : aux_sym_310 ε v 1 = 1 := (hW d V ε v).2.2.1

private theorem aux_eq_lem_13235 (v : V) (i : Fin (d + 2)) : auxDef_106 ε v (gen i) = aux_sym_159 (ε i) v :=
  ((hW d V ε v).2.2.2.1 i).1

private theorem aux_eq_lem_13453 (v : V) (i : Fin (d + 2)) : aux_sym_310 ε v (gen i) = if v ∈ ε i then gen i else 1 :=
  ((hW d V ε v).2.2.2.1 i).2

private noncomputable def auxDef_1404 (g : Order.aux_sym_348 (d + 2)) : Perm V where
  toFun v := auxDef_106 ε v g
  invFun v := auxDef_106 ε v g⁻¹
  left_inv v := by
    change auxDef_106 ε (auxDef_106 ε v g) g⁻¹ = v
    rw [← aux_sym_8793 hW, mul_inv_cancel, aux_sym_4883 hW]
  right_inv v := by
    change auxDef_106 ε (auxDef_106 ε v g⁻¹) g = v
    rw [← aux_sym_8793 hW, inv_mul_cancel, aux_sym_4883 hW]

private theorem aux_eq_lem_8145 (g : Order.aux_sym_348 (d + 2)) (v : V) : auxDef_1404 hW ε g v = auxDef_106 ε v g := rfl

private theorem eq_of_finset_lem_203 (S : Finset (Fin (d + 2))) (ρ : V → Order.aux_sym_348 (d + 2))
    (hρ : ∀ i ∈ S, ∀ v, aux_sym_310 ε v (gen i) = (ρ v)⁻¹ * ρ (auxDef_106 ε v (gen i))) :
    ∀ g ∈ aux_sym_60 S, ∀ v, aux_sym_310 ε v g = (ρ v)⁻¹ * ρ (auxDef_106 ε v g) := by
  intro g hg
  induction hg using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨i, hi, rfl⟩ := hx
    exact hρ i hi
  | one => intro v; rw [aux_sym_2978 hW, aux_sym_4883 hW, inv_mul_cancel]
  | mul x y _ _ hx hy => intro v; rw [aux_sym_754 hW, aux_sym_8793 hW, hx, hy]; group
  | inv x _ hx =>
    intro v
    have h1 : auxDef_106 ε (auxDef_106 ε v x⁻¹) x = v := by rw [← aux_sym_8793 hW, inv_mul_cancel, aux_sym_4883 hW]
    have h2 := aux_sym_754 hW ε v x⁻¹ x
    rw [inv_mul_cancel, aux_sym_2978 hW, hx, h1] at h2
    rw [eq_inv_of_mul_eq_one_left h2.symm]
    group

end Walk

private theorem aux_sym_2502 {n : ℕ} (i : Fin n) : (gen i : Order.aux_sym_348 n) * gen i = 1 :=
  PresentedGroup.one_of_mem (x := FreeGroup.of i * FreeGroup.of i) ⟨i, rfl⟩

private theorem aux_eq_lem_7166 {n : ℕ} (i : Fin n) : (gen i : Order.aux_sym_348 n)⁻¹ = gen i :=
  inv_eq_of_mul_eq_one_right (aux_sym_2502 i)

private theorem aux_eq_lem_6580 {V : Type} [DecidableEq V] (x y : V) : aux_sym_159 s(x, y) = swap x y := rfl

private theorem mem_of_finset_lem_107 {n : ℕ} (S : Finset (Fin n)) : aux_sym_160 S ∈ aux_sym_60 S := by
  unfold aux_sym_160 aux_sym_133 aux_sym_60
  apply Subgroup.list_prod_mem
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
  exact Subgroup.subset_closure ⟨i, by simpa using hi, rfl⟩

private theorem finset_eq_lem_50 {n : ℕ} : aux_sym_160 (∅ : Finset (Fin n)) = 1 := by
  simp [aux_sym_160, aux_sym_133]

private theorem eq_of_finset_lem_318 {n : ℕ} (a : Fin n) (S : Finset (Fin n)) (h : ∀ x ∈ S, x < a) :
    aux_sym_160 (insert a S) = aux_sym_160 S * gen a := by
  have hs : ∀ P : Finset (Fin n), ((List.finRange n).filter (· ∈ P)).Pairwise (· < ·) :=
    fun P => (List.pairwise_lt_finRange n).filter _
  have hl : (List.finRange n).filter (· ∈ insert a S) = (List.finRange n).filter (· ∈ S) ++ [a] := by
    symm
    refine List.Perm.eq_of_pairwise (le := (· < ·)) (fun a b _ _ h1 h2 => absurd (h1.trans h2) (lt_irrefl _))
      ?_ (hs _) ?_
    · rw [List.pairwise_append]
      refine ⟨hs S, by simp, ?_⟩
      intro x hx y hy
      simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hx
      simp only [List.mem_singleton] at hy
      exact hy ▸ h x hx
    · rw [List.perm_ext_iff_of_nodup _ ((hs _).imp ne_of_lt)]
      · intro x
        simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq, Finset.mem_insert,
          List.mem_append, List.mem_singleton]
        tauto
      · refine List.Pairwise.imp ne_of_lt ?_
        rw [List.pairwise_append]
        refine ⟨hs S, by simp, ?_⟩
        intro x hx y hy
        simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hx
        simp only [List.mem_singleton] at hy
        exact hy ▸ h x hx
  simp only [aux_sym_160, hl, aux_sym_133, List.map_append, List.prod_append, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, mul_one]

section Induction
variable {d : ℕ} {V : Type} [DecidableEq V] [Fintype V] (hW : cardDef_3) (ε : Fin (d + 2) → Sym2 V)

private def aux_sym_8606 (S : Finset (Fin (d + 2))) : Prop :=
  (∃ ρ : V → Order.aux_sym_348 (d + 2), ∀ i ∈ S, ∀ v, aux_sym_310 ε v (gen i) = (ρ v)⁻¹ * ρ (auxDef_106 ε v (gen i))) ∧
    ∀ i ∈ S, ∀ v, (auxDef_1404 hW ε (aux_sym_160 S)).SameCycle v (auxDef_106 ε v (gen i))

private theorem eq_of_finset_lem_420 (S : Finset (Fin (d + 2))) : finsetCardDef_55 ε S = cardDef_126 (auxDef_1404 hW ε (aux_sym_160 S)) := by
  unfold finsetCardDef_55
  exact card_eq_lem_84 (auxDef_1404 hW ε (aux_sym_160 S))

private theorem eq_of_finset_lem_315 (a : Fin (d + 2)) (S : Finset (Fin (d + 2))) (h : ∀ x ∈ S, x < a) (x y : V)
    (hxy : ε a = s(x, y)) : auxDef_1404 hW ε (aux_sym_160 (insert a S)) = swap x y * auxDef_1404 hW ε (aux_sym_160 S) := by
  ext v
  rw [Perm.mul_apply, aux_eq_lem_8145, aux_eq_lem_8145, eq_of_finset_lem_318 a S h, aux_sym_8793 hW, aux_eq_lem_13235 hW, hxy,
    aux_eq_lem_6580]

private theorem of_finset_lem_181 (S : Finset (Fin (d + 2))) (hG : aux_sym_8606 hW ε S) (v : V) : aux_sym_223 ε S v := by
  obtain ⟨ρ, hρ⟩ := hG.1
  refine ⟨(Fintype.card V).factorial, Nat.factorial_pos _, ?_⟩
  have hc : aux_sym_160 S ^ (Fintype.card V).factorial ∈ aux_sym_60 S := Subgroup.pow_mem _ (mem_of_finset_lem_107 S) _
  rw [eq_of_finset_lem_203 hW ε S ρ hρ _ hc v, ((hW d V ε v).2.2.2.2 (aux_sym_160 S)).2.2.2.2.1, inv_mul_cancel]

private theorem card_le_of_finset_lem_19 (hε : ∀ i, ¬(ε i).IsDiag) (S : Finset (Fin (d + 2))) :
    Fintype.card V ≤ S.card + finsetCardDef_55 ε S ∧ (S.card + finsetCardDef_55 ε S = Fintype.card V → aux_sym_8606 hW ε S) := by
  induction S using Finset.induction_on_max with
  | empty =>
    have h1 : auxDef_1404 hW ε (aux_sym_160 ∅) = 1 := by
      ext v
      rw [aux_eq_lem_8145, finset_eq_lem_50, aux_sym_4883 hW, Perm.one_apply]
    rw [eq_of_finset_lem_420 hW, h1, card_eq_lem_124]
    exact ⟨by simp, fun _ => ⟨⟨1, by simp⟩, by simp⟩⟩
  | insert a S ha ih =>
    have haS : a ∉ S := fun h => lt_irrefl a (ha a h)
    obtain ⟨⟨x, y⟩, hxy⟩ := Quot.exists_rep (ε a)
    have hxy' : ε a = s(x, y) := hxy.symm
    have aux_sym_8036 : x ≠ y := by
      have := hε a
      rw [hxy', Sym2.mk_isDiag_iff] at this
      exact this
    have hP := eq_of_finset_lem_315 hW ε a S ha x y hxy'
    rw [Finset.card_insert_of_notMem haS, eq_of_finset_lem_420 hW, hP]
    rw [eq_of_finset_lem_420 hW] at ih
    set τ := auxDef_1404 hW ε (aux_sym_160 S) with hτ
    by_cases h : τ.SameCycle x y
    · have h2 := aux_eq_lem_7695 (aux_lem_15816 aux_sym_8036 h)
      rw [swap_mul_self_mul] at h2
      refine ⟨by omega, fun h3 => ?_⟩
      omega
    · have h2 := aux_eq_lem_7695 h
      refine ⟨by omega, fun h3 => ?_⟩
      obtain ⟨⟨ρ, hρ⟩, hcomp⟩ := ih.2 (by omega)
      have hyx : ¬τ.SameCycle y x := fun h' => h h'.symm
      have hgen : ∀ v, auxDef_106 ε v (gen a) = swap x y v := fun v => by rw [aux_eq_lem_13235 hW, hxy', aux_eq_lem_6580]
      refine ⟨⟨fun w => if τ.SameCycle y w then ρ x * gen a * (ρ y)⁻¹ * ρ w else ρ w, ?_⟩, ?_⟩
      · intro i hi v
        rcases Finset.mem_insert.1 hi with rfl | hi
        · rw [aux_eq_lem_13453 hW, hgen, hxy']
          beta_reduce
          by_cases hvx : v = x
          · subst hvx
            simp [swap_apply_left, hyx, SameCycle.refl]
          by_cases hvy : v = y
          · subst hvy
            simp [swap_apply_right, hyx, SameCycle.refl, aux_eq_lem_7166]
          · have aux_sym_6589 : v ∉ s(x, y) := by simp [hvx, hvy]
            rw [swap_apply_of_ne_of_ne hvx    hvy, ite_eq_right aux_sym_6589, inv_mul_cancel]
        · have hc := hcomp i hi v
          have hiff : τ.SameCycle y v ↔ τ.SameCycle y (auxDef_106 ε v (gen i)) :=
            ⟨fun h' => h'.trans hc, fun h' => h'.trans hc.symm⟩
          rw [hρ i hi v]
          beta_reduce
          by_cases hyv : τ.SameCycle y v
          · rw [ite_eq_left hyv, ite_eq_left (hiff.1 hyv)]
            group
          · rw [ite_eq_right hyv, ite_eq_right (fun h' => hyv (hiff.2 h'))]
      · intro i hi v
        rw [hP]
        rcases Finset.mem_insert.1 hi with rfl | hi
        · rw [hgen]
          by_cases hvx : v = x
          · subst hvx
            rw [swap_apply_left]
            exact aux_lem_5995 h
          by_cases hvy : v = y
          · subst hvy
            rw [swap_apply_right]
            exact (aux_lem_5995 h).symm
          · rw [swap_apply_of_ne_of_ne hvx hvy]
        · exact aux_lem_3882 h (hcomp i hi v)

end Induction

theorem aux_lem_30739 : auxDef_1077 := by
  intro hN hB hW _ hC d V _ _ ε S hε
  constructor
  · intro h
    exact of_finset_lem_181 hW ε S ((card_le_of_finset_lem_19 hW ε hε S).2 h)
  · intro aux_sym_446
    set σ := auxDef_1404 hW ε (aux_sym_160 S) with hσ
    have key := sum_eq_of_finset_lem_14 σ
      (fun v => ((aux_sym_1319 (aux_sym_310 ε v (aux_sym_160 S))).length : ℤ) - 2) (-2) (fun v => by
        rw [Finset.sum_sub_distrib]
        have := finset_sum_mem_lem_36 hN hB hW hC ε hε S v (aux_sym_446 v)
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        rw [show (⇑σ) = fun w => auxDef_106 ε w (aux_sym_160 S) from rfl, this]
        ring)
    have hsum := (hC d V ε S).2 hε Finset.univ (fun _ _ _ _ => Finset.mem_univ _)
    have hS : ({i ∈ S | ∃ v ∈ (Finset.univ : Finset V), v ∈ ε i} : Finset _) = S := by
      apply Finset.filter_true_of_mem
      intro i _
      induction ε i using Sym2.ind with
      | h p q => exact ⟨p, Finset.mem_univ _, Sym2.mem_mk_left p q⟩
    rw [hS] at hsum
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at key
    rw [eq_of_finset_lem_420 hW, ← hσ]
    have hsum' : ∑ v : V, ((aux_sym_1319 (aux_sym_310 ε v (aux_sym_160 S))).length : ℤ) = 2 * S.card := by exact_mod_cast hsum
    rw [hsum'] at key
    omega

end aux_sym_5167.aux_sym_7962.AuxNs102
