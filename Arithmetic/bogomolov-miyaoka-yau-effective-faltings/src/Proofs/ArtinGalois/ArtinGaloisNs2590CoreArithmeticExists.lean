import Proofs.CoreArithmetic.CoreArithmeticNs52CoreArithmeticEqPart5

open Equiv

namespace Arithmetic2.MilnorWood.CoreArithmeticNs52.ConvexMeasureNs1032.CoreArithmeticNs360.ArtinGaloisNs2590
open Arithmetic2.MilnorWood.CoreArithmeticNs52 Arithmetic2.MilnorWood.Order

private theorem core_arithmetic_exists_lem_568 {d : ℕ} (i : Fin d) : gen i * gen i = (1 : Order.CoreArithmeticNs212 d) := by
  show (QuotientGroup.mk (FreeGroup.of i * FreeGroup.of i) : Order.CoreArithmeticNs212 d) = 1
  rw [QuotientGroup.eq_one_iff]
  exact Subgroup.subset_normalClosure ⟨i, rfl⟩

private theorem core_arithmetic_eq_lem_20256 {d : ℕ} (l l' : List (Fin d)) : abs_sum_exists_of_deg_lem (l ++ l') = abs_sum_exists_of_deg_lem l * abs_sum_exists_of_deg_lem l' := by
  simp [abs_sum_exists_of_deg_lem]

private theorem core_arithmetic_eq_lem_13094 {d : ℕ} (l : List (Fin d)) : abs_sum_exists_of_deg_lem l.reverse = (abs_sum_exists_of_deg_lem l)⁻¹ := by
  induction l with
  | nil => simp [abs_sum_exists_of_deg_lem]
  | cons a l ih =>
    rw [List.reverse_cons, core_arithmetic_eq_lem_20256, ih]
    have h : abs_sum_exists_of_deg_lem [a] = gen a := by simp [abs_sum_exists_of_deg_lem]
    have h' : abs_sum_exists_of_deg_lem (a :: l) = gen a * abs_sum_exists_of_deg_lem l := by simp [abs_sum_exists_of_deg_lem]
    rw [h, h', mul_inv_rev, inv_eq_of_mul_eq_one_right (core_arithmetic_exists_lem_568 a)]

private theorem artin_galois_prop_lem_252 {d : ℕ} :
    ∀ (n : ℕ) (l : List (Fin d)), l.length = n → l ≠ [] → PolynomialRingsNs6 l → l.reverse = l →
      ∃ u a, l = u ++ a :: u.reverse := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro l hn coeff_ne_zero_of_val_lem hr hp
    obtain ⟨b, IsCombinatoricsGraphLtPred14, rfl⟩ := List.exists_cons_of_ne_nil coeff_ne_zero_of_val_lem
    rcases List.eq_nil_or_concat IsCombinatoricsGraphLtPred14 with rfl | ⟨k, c, rfl⟩
    · exact ⟨[], b, rfl⟩
    simp only [List.concat_eq_append] at *
    have h1 : (b :: (k ++ [c])).reverse = c :: (k.reverse ++ [b]) := by simp
    rw [h1, List.cons.injEq] at hp
    obtain ⟨rfl, hp⟩ := hp
    have hk : k.reverse = k := List.append_cancel_right hp
    rcases k with _ | ⟨e, k⟩
    · exact absurd hr (by simp [PolynomialRingsNs6])
    · have hrk : PolynomialRingsNs6 (e :: k) := by
        unfold PolynomialRingsNs6 at hr ⊢
        exact hr.infix ⟨[c], [c], by simp⟩
      obtain ⟨u, a, hu⟩ := ih (e :: k).length (by simp at hn ⊢; omega) (e :: k) rfl (by simp) hrk hk
      refine ⟨c :: u, a, ?_⟩
      rw [hu]
      simp

theorem artin_galois_ne_lem_106 (hN : DyadicSignedPlaquetteExpansion) (hW : IsCombinatoricsGraphMemPred) {d : ℕ} {V : Type} [DecidableEq V] [Fintype V]
    (ε : Fin (d + 2) → Sym2 V) (hε : ∀ i, ¬(ε i).IsDiag) (v : V) (g : Order.CoreArithmeticNs212 (d + 2))
    (h_step_hyp_28732 : derivDef_8 ε v g = g) (h_step_hyp_33272 : combinatoricsGraphDef_16 ε v g = v) (hg : g ≠ 1) : g * g ≠ 1 := by
  intro hgg
  have hL := fun z => hW d V ε z
  have hmul : ∀ z (g h : Order.CoreArithmeticNs212 (d + 2)),
      combinatoricsGraphDef_16 ε z (g * h) = combinatoricsGraphDef_16 ε (combinatoricsGraphDef_16 ε z g) h ∧ derivDef_8 ε z (g * h) = derivDef_8 ε z g * derivDef_8 ε (combinatoricsGraphDef_16 ε z g) h :=
    fun z g h => ((hL z).2.2.2.2 g).1 h
  obtain ⟨l, ⟨hr, hw⟩, huniq⟩ := hN (d + 2) g
  have h_step_hyp_32032 : l.reverse = l := by
    apply huniq
    refine ⟨?_, ?_⟩
    · unfold PolynomialRingsNs6 at hr ⊢
      rw [List.isChain_reverse]
      exact hr.imp fun a b h => Ne.symm h
    · rw [core_arithmetic_eq_lem_13094, hw]
      exact inv_eq_of_mul_eq_one_right hgg
  have coeff_ne_zero_of_val_lem : l ≠ [] := by
    rintro rfl
    exact hg (by rw [← hw]; simp [abs_sum_exists_of_deg_lem])
  obtain ⟨u, a, hu⟩ := artin_galois_prop_lem_252 l.length l rfl coeff_ne_zero_of_val_lem hr h_step_hyp_32032
  have hg' : g = abs_sum_exists_of_deg_lem u * gen a * (abs_sum_exists_of_deg_lem u)⁻¹ := by
    rw [← hw, hu, core_arithmetic_eq_lem_20256, ← core_arithmetic_eq_lem_13094]
    simp [abs_sum_exists_of_deg_lem, mul_assoc]
  set h := abs_sum_exists_of_deg_lem u
  set w := combinatoricsGraphDef_16 ε v h
  have hinj : ∀ z z', combinatoricsGraphDef_16 ε z h⁻¹ = combinatoricsGraphDef_16 ε z' h⁻¹ → z = z' := by
    intro z z' hz
    have e1 : combinatoricsGraphDef_16 ε (combinatoricsGraphDef_16 ε z h⁻¹) h = z := by
      rw [← (hmul z _ _).1, inv_mul_cancel, (hL z).2.1]
    have e2 : combinatoricsGraphDef_16 ε (combinatoricsGraphDef_16 ε z' h⁻¹) h = z' := by
      rw [← (hmul z' _ _).1, inv_mul_cancel, (hL z').2.1]
    rw [← e1, ← e2, hz]
  have hgen := ((hL w).2.2.2.1 a)
  have core_arithmetic_eq_lem_3242 : combinatoricsGraphDef_16 ε v g = combinatoricsGraphDef_16 ε (matrix_lt_lem (ε a) w) h⁻¹ := by
    rw [hg', (hmul _ _ _).1, (hmul _ _ _).1, hgen.1]
  have has_deriv_eq_lem_62 : combinatoricsGraphDef_16 ε w h⁻¹ = v := by
    rw [← (hmul v _ _).1, mul_inv_cancel, (hL v).2.1]
  have hfix : matrix_lt_lem (ε a) w = w := hinj _ _ (by rw [← core_arithmetic_eq_lem_3242, h_step_hyp_33272, has_deriv_eq_lem_62])
  by_cases hwa : w ∈ ε a
  · apply hε a
    obtain ⟨⟨p, q⟩, hpq⟩ := Quot.exists_rep (ε a)
    have hpq' : ε a = s(p, q) := hpq.symm
    rw [hpq'] at hwa hfix ⊢
    simp only [matrix_lt_lem, Sym2.lift_mk] at hfix
    rcases Sym2.mem_iff.1 hwa with rfl | rfl
    · rw [swap_apply_left] at hfix; simp [hfix]
    · rw [swap_apply_right] at hfix; simp [hfix]
  · apply hg
    have h_deg_hyp_22 : derivDef_8 ε w (gen a) = 1 := by rw [hgen.2]; simp [hwa]
    rw [← h_step_hyp_28732, hg', (hmul _ _ _).2, (hmul _ _ _).2, (hmul _ _ _).1, hgen.1, hfix, h_deg_hyp_22, mul_one, ← (hmul v _ _).2, mul_inv_cancel, (hL v).2.2.1]

end Arithmetic2.MilnorWood.CoreArithmeticNs52.ConvexMeasureNs1032.CoreArithmeticNs360.ArtinGaloisNs2590
