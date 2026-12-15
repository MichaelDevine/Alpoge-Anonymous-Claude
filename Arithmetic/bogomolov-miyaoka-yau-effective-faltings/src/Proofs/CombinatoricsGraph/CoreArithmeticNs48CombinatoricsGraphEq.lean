import Proofs.MatrixLinear.CoreArithmeticNs48OneArtinGaloisLt

noncomputable section

namespace Arithmetic2.Parshin.CoreArithmeticNs48

namespace CombinatoricsGraphNs768

open Polynomial

theorem combinatorics_graph_eq_zero_of_inj_sum_lem {k : Type} [Field k] {s : ℕ} (b c d : Fin s → k) (hb : Function.Injective b)
    (hc : Function.Injective c) (hcb : ∀ m j, c m ≠ b j) (h : ∀ m, ∑ j, d j / (c m - b j) = 0) : d = 0 := by
  classical
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · exact funext fun i => i.elim0
  set p : k[X] := ∑ l, C (d l) * ∏ j ∈ Finset.univ.erase l, (X - C (b j)) with hp
  have heval : ∀ m, p.eval (c m) = 0 := by
    intro m
    have coeff_ne_zero_of_val_lem : ∀ j, c m - b j ≠ 0 := fun j => sub_ne_zero.mpr (hcb m j)
    have key : p.eval (c m) = (∏ j, (c m - b j)) * ∑ j, d j / (c m - b j) := by
      rw [hp, eval_finsetSum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [eval_mul, eval_C, eval_prod,
        ← Finset.mul_prod_erase Finset.univ (fun j => c m - b j) (Finset.mem_univ l)]
      simp only [eval_sub, eval_X, eval_C]
      field_simp [coeff_ne_zero_of_val_lem l]
    rw [key, h m, mul_zero]
  have IsPolyCoeffNatDegLePred6 : p.natDegree < Fintype.card (Fin s) := by
    refine lt_of_le_of_lt (natDegree_sum_le_of_forall_le _ _ (n := s - 1) fun l _ => ?_) ?_
    · refine (natDegree_C_mul_le _ _).trans ?_
      rw [natDegree_finsetProd_X_sub_C_eq_card, Finset.card_erase_of_mem (Finset.mem_univ l),
        Finset.card_univ, Fintype.card_fin]
    · rw [Fintype.card_fin]
      omega
  have hp0 : p = 0 := eq_zero_of_natDegree_lt_card_of_eval_eq_zero p hc heval IsPolyCoeffNatDegLePred6
  funext i
  have hi : p.eval (b i) = d i * ∏ j ∈ Finset.univ.erase i, (b i - b j) := by
    rw [hp, eval_finsetSum, Finset.sum_eq_single i]
    · simp [eval_prod]
    · intro l _ hl
      rw [eval_mul, eval_prod, Finset.prod_eq_zero (i := i)
        (Finset.mem_erase.mpr ⟨Ne.symm hl, Finset.mem_univ _⟩) (by simp), mul_zero]
    · simp
  rw [hp0, eval_zero] at hi
  have mvpoly_poly_tot_deg_le_lem_206 : ∏ j ∈ Finset.univ.erase i, (b i - b j) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j hj => sub_ne_zero.mpr (hb.ne (Finset.ne_of_mem_erase hj).symm)
  simpa [mvpoly_poly_tot_deg_le_lem_206] using hi.symm

end CombinatoricsGraphNs768

open Filter CombinatoricsGraphNs768 Val

theorem combinatorics_graph_eq_lem_5732 : SchemesCurvesNs858 := by
  intro h_step_hyp_13192 h_le_hyp_5486 h_eq_hyp_862 h_subset_hyp_210 h_eq_hyp_2486 I U k₀ F₀ k F _ _ _ _ _ _ _ _ φ Φ hL X₀ X sp hx mvpoly_poly_submodule_exists_lem_6 s b u hb η hη
  have hφ := hL.const
  have : CharZero k₀ := CoreArithmeticNs3662.MatrixLinearNs232.val_fld_5046 (F := F₀)
  have : Infinite k₀ := Infinite.of_injective _ (Nat.cast_injective (R := k₀))
  have hinf : (Set.range b)ᶜ.Infinite := (Set.finite_range b).infinite_compl
  let c : Fin s → k₀ := fun m => (hinf.natEmbedding _ m.1 : k₀)
  have hc : Function.Injective c := fun m m' h =>
    Fin.ext ((hinf.natEmbedding _).injective (Subtype.ext h))
  have hcb : ∀ m j, c m ≠ b j := fun m j h => (hinf.natEmbedding _ m.1).2 ⟨j, h.symm⟩
  have h_step_hyp_47926 : ∀ᶠ i in U, MatrixLinearNs118 (X i) fun j => φ i (b j) := by
    filter_upwards [(h_subset_hyp_210 I U k₀ F₀ k F φ Φ hL X₀ X sp hx mvpoly_poly_submodule_exists_lem_6 s b).1] with i hi using hi.mpr hb
  have h_eventually_hyp_204 : ∀ᶠ i in U, Φ i η ∈ (X i).R 2 0 := (h_eq_hyp_862 I U k₀ F₀ k F φ Φ hL X₀ X sp hx mvpoly_poly_submodule_exists_lem_6 2).1 η hη
  have h_eventually_hyp_152 : ∀ᶠ i in U, ∀ j j', φ i (b j) = φ i (b j') ↔ b j = b j' :=
    eventually_all.mpr fun j => eventually_all.mpr fun j' => hφ.polynomial_rings_iff_of_mvpoly_poly_lem _ _
  have h_eventually_hyp_106 : ∀ᶠ i in U, ∀ m m', φ i (c m) = φ i (c m') ↔ c m = c m' :=
    eventually_all.mpr fun m => eventually_all.mpr fun m' => hφ.polynomial_rings_iff_of_mvpoly_poly_lem _ _
  have h_eventually_hyp_72 : ∀ᶠ i in U, ∀ m j, φ i (c m) ≠ φ i (b j) :=
    eventually_all.mpr fun m => eventually_all.mpr fun j => hφ.matrix_linear_ne_zero_of_matrix_lem_2 (hcb m j)
  have h_step_hyp_26934 : ∀ m, ∀ᶠ i in U, artin_galois_lt_of_sum_lem (X i) (φ i (c m)) (fun Q => Q.val (Φ i η)) =
      φ i (artin_galois_lt_of_sum_lem X₀ (c m) fun P => P.val η) := fun m =>
    (h_eq_hyp_2486 I U k₀ F₀ k F φ Φ hL X₀ X sp hx mvpoly_poly_submodule_exists_lem_6).1 (c m) _ _ fun P => mvpoly_poly_submodule_exists_lem_6.val P η
  have hres : ∀ m, artin_galois_lt_of_sum_lem X₀ (c m) (fun P => P.val η) = ∑ j, matrixLinearDef_666 X₀ (b j) η / (c m - b j) := fun m =>
    (h_step_hyp_13192 k₀ F₀ X₀ s b hb η hη).2 (c m) fun ⟨j, hj⟩ => hcb m j hj.symm
  have mvpoly_poly_coeff_eq_lem_106 : ∀ m, ∀ᶠ i in U, φ i (∑ j, matrixLinearDef_666 X₀ (b j) η / (c m - b j)) =
      ∑ j, φ i (matrixLinearDef_666 X₀ (b j) η) / (φ i (c m) - φ i (b j)) := fun m => by
    filter_upwards [hφ.core_arithmetic_prop_lem_8 Finset.univ fun j => matrixLinearDef_666 X₀ (b j) η / (c m - b j),
      eventually_all.mpr fun j => hφ.core_arithmetic_eq_lem_300 (matrixLinearDef_666 X₀ (b j) η) (c m - b j),
      eventually_all.mpr fun j => hφ.core_arithmetic_prop_lem_12 (c m) (b j)] with i h1 h2 h3
    rw [h1]
    exact Finset.sum_congr rfl fun j _ => by rw [h2 j, h3 j]
  have key : ∀ᶠ i in U, ∀ j, matrixLinearDef_666 (X i) (φ i (b j)) (Φ i η) = φ i (matrixLinearDef_666 X₀ (b j) η) := by
    filter_upwards [h_step_hyp_47926, h_eventually_hyp_204, h_eventually_hyp_152, h_eventually_hyp_106, h_eventually_hyp_72, eventually_all.mpr h_step_hyp_26934, eventually_all.mpr mvpoly_poly_coeff_eq_lem_106]
      with i h1 h2 h3 h4 h5 core_arithmetic_eq_lem_23628 h7
    have hb' : Function.Injective fun j => φ i (b j) := fun j j' h => hb.inj ((h3 j j').mp h)
    have hc' : Function.Injective fun m => φ i (c m) := fun m m' h => hc ((h4 m m').mp h)
    have hsum : ∀ m, ∑ j, (matrixLinearDef_666 (X i) (φ i (b j)) (Φ i η) - φ i (matrixLinearDef_666 X₀ (b j) η)) /
        (φ i (c m) - φ i (b j)) = 0 := by
      intro m
      have e1 : artin_galois_lt_of_sum_lem (X i) (φ i (c m)) (fun Q => Q.val (Φ i η)) =
          ∑ j, matrixLinearDef_666 (X i) (φ i (b j)) (Φ i η) / (φ i (c m) - φ i (b j)) :=
        (h_step_hyp_13192 k (F i) (X i) s _ h1 (Φ i η) h2).2 (φ i (c m)) fun ⟨j, hj⟩ => h5 m j hj.symm
      simp only [sub_div, Finset.sum_sub_distrib]
      rw [← e1, ← h7 m, ← hres m, core_arithmetic_eq_lem_23628 m, sub_self]
    intro j
    exact sub_eq_zero.mp (congrFun (combinatorics_graph_eq_zero_of_inj_sum_lem _ _ _ hb' hc' (fun m j => h5 m j) hsum) j)
  filter_upwards [key, h_step_hyp_47926, h_eventually_hyp_204, hφ.card_sum_eq_lem_2 Finset.univ u fun j => matrixLinearDef_666 X₀ (b j) η] with i h1 h2 h3 h4
  have e1 : mvpoly_poly_eq_lem_28 (X i) (fun j => φ i (b j)) (fun j => φ i (u j)) (Φ i η) =
      ∑ j, φ i (u j) * matrixLinearDef_666 (X i) (φ i (b j)) (Φ i η) := (h_le_hyp_5486 k (F i) (X i) s _ h2 (Φ i η) h3).2.2.2 _
  have e0 : mvpoly_poly_eq_lem_28 X₀ b u η = ∑ j, u j * matrixLinearDef_666 X₀ (b j) η := (h_le_hyp_5486 k₀ F₀ X₀ s b hb η hη).2.2.2 u
  rw [e1, e0, h4]
  exact Finset.sum_congr rfl fun j _ => by rw [h1 j]

end Arithmetic2.Parshin.CoreArithmeticNs48
