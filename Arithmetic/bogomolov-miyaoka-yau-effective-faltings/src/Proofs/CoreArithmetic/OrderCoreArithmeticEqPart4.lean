import Proofs.CoreArithmetic.OrderCoreArithmeticEq

namespace Arithmetic2.MilnorWood.Order

variable {d : ℕ}

private lemma core_arithmetic_eq_lem_5416 (i : Fin d) : gen i * gen i = 1 := by
  unfold gen
  change PresentedGroup.mk _ (FreeGroup.of i) * PresentedGroup.mk _ (FreeGroup.of i) = 1
  rw [← map_mul]
  exact PresentedGroup.one_of_mem ⟨i, rfl⟩

private lemma core_arithmetic_eq_lem_11158 (i : Fin d) : (gen i)⁻¹ = gen i :=
  inv_eq_of_mul_eq_one_left (core_arithmetic_eq_lem_5416 i)

private lemma core_arithmetic_eq_lem_20256 (u v : List (Fin d)) : abs_sum_exists_of_deg_lem (u ++ v) = abs_sum_exists_of_deg_lem u * abs_sum_exists_of_deg_lem v := by
  simp [abs_sum_exists_of_deg_lem, List.map_append, List.prod_append]

private lemma core_arithmetic_eq_lem_13094 (l : List (Fin d)) : abs_sum_exists_of_deg_lem l.reverse = (abs_sum_exists_of_deg_lem l)⁻¹ := by
  rw [abs_sum_exists_of_deg_lem, abs_sum_exists_of_deg_lem, List.prod_inv_reverse, List.map_map, List.map_reverse]
  simp [Function.comp_def, core_arithmetic_eq_lem_11158]

private lemma abs_lt_lem_490 (x y : Option (Fin d)) : matrix_linear_eq_lem_192 y x = -matrix_linear_eq_lem_192 x y := by
  rcases x with _ | a <;> rcases y with _ | b <;> simp [matrix_linear_eq_lem_192, ← Int.sign_neg]

private lemma core_arithmetic_eq_lem_17008 (a : Fin d) (l : List (Fin d)) :
    coreArithmeticDef_2112 (a :: l) = matrix_linear_eq_lem_192 (some a) l.head? + coreArithmeticDef_2112 l := by
  cases l with
  | nil => simp [coreArithmeticDef_2112, matrix_linear_eq_lem_192]
  | cons b t => simp [coreArithmeticDef_2112]

private lemma core_arithmetic_eq_lem_20730 (u v : List (Fin d)) :
    coreArithmeticDef_2112 (u ++ v) = coreArithmeticDef_2112 u + matrix_linear_eq_lem_192 u.getLast? v.head? + coreArithmeticDef_2112 v := by
  induction u with
  | nil => simp [coreArithmeticDef_2112, matrix_linear_eq_lem_192]
  | cons a t ih =>
    rw [List.cons_append, core_arithmetic_eq_lem_17008, ih, core_arithmetic_eq_lem_17008 a t]
    cases t with
    | nil => simp [coreArithmeticDef_2112, matrix_linear_eq_lem_192]
    | cons b s =>
      simp only [List.cons_append, List.head?_cons, List.getLast?_cons_cons]
      ring

private lemma abs_eq_zero_lem_18 (l : List (Fin d)) : coreArithmeticDef_2112 l.reverse = -coreArithmeticDef_2112 l := by
  induction l with
  | nil => simp [coreArithmeticDef_2112]
  | cons a t ih =>
    rw [List.reverse_cons, core_arithmetic_eq_lem_20730, ih, List.getLast?_reverse, core_arithmetic_eq_lem_17008 a t,
      List.head?_cons, abs_lt_lem_490 (some a) t.head?, show coreArithmeticDef_2112 [a] = 0 from rfl]
    ring

private lemma core_arithmetic_eq_lem_23168 {l : List (Fin d)} (h : PolynomialRingsNs6 l) : PolynomialRingsNs6 l.reverse :=
  List.isChain_reverse.2 (h.imp fun _ _ hab => hab.symm)

private lemma core_arithmetic_eq_lem_14924 (hN : DyadicSignedPlaquetteExpansion) {l : List (Fin d)} (hl : PolynomialRingsNs6 l) :
    coreArithmeticDef_330 (abs_sum_exists_of_deg_lem l) = coreArithmeticDef_2112 l := by
  have hs := Classical.epsilon_spec (p := fun l' => PolynomialRingsNs6 l' ∧ abs_sum_exists_of_deg_lem l' = abs_sum_exists_of_deg_lem l) ⟨l, hl, rfl⟩
  obtain ⟨_, _, huniq⟩ := hN d (abs_sum_exists_of_deg_lem l)
  unfold coreArithmeticDef_330
  rw [(huniq _ hs).trans (huniq l ⟨hl, rfl⟩).symm]

private lemma polynomial_rings_eq_zero_of_mvpoly_poly_lem_142 (l l' : List (Fin d)) :
    ∃ u v w, l = u ++ v ∧ l' = u ++ w ∧ ∀ a, v.head? = some a → w.head? ≠ some a := by
  induction l generalizing l' with
  | nil => exact ⟨[], [], l', by simp, by simp, by simp⟩
  | cons a t ih =>
    cases l' with
    | nil => exact ⟨[], a :: t, [], by simp, by simp, by simp⟩
    | cons b t' =>
      by_cases hab : a = b
      · obtain ⟨u, v, w, h1, h2, h3⟩ := ih t'
        exact ⟨a :: u, v, w, by simp [h1], by simp [h2, hab], h3⟩
      · exact ⟨[], a :: t, b :: t', by simp, by simp, by simp [Ne.symm hab]⟩

theorem ArtinGaloisNs1144 : IsMatrixLinearEqPred1198 := by
  intro hN d
  refine ⟨fun l hl => core_arithmetic_eq_lem_14924 hN hl, core_arithmetic_eq_lem_20730, ?_, polynomial_rings_eq_zero_of_mvpoly_poly_lem_142, ?_⟩
  · intro g
    obtain ⟨l, ⟨hl, rfl⟩, -⟩ := hN d g
    rw [← core_arithmetic_eq_lem_13094, core_arithmetic_eq_lem_14924 hN (core_arithmetic_eq_lem_23168 hl), core_arithmetic_eq_lem_14924 hN hl, abs_eq_zero_lem_18]
  · intro u v w huv huw hvw
    have core_arithmetic_eq_lem_15176 : PolynomialRingsNs6 v := (List.isChain_append.1 huv).2.1
    have hw : PolynomialRingsNs6 w := (List.isChain_append.1 huw).2.1
    have hvw' : PolynomialRingsNs6 (v.reverse ++ w) := by
      refine List.isChain_append.2 ⟨core_arithmetic_eq_lem_23168 core_arithmetic_eq_lem_15176, hw, ?_⟩
      intro x hx y hy
      rw [List.getLast?_reverse] at hx
      rintro rfl
      exact hvw x hx hy
    have mvpoly_poly_tot_deg_le_lem_206 : (abs_sum_exists_of_deg_lem (u ++ v))⁻¹ * abs_sum_exists_of_deg_lem (u ++ w) = abs_sum_exists_of_deg_lem (v.reverse ++ w) := by
      rw [core_arithmetic_eq_lem_20256, core_arithmetic_eq_lem_20256, core_arithmetic_eq_lem_20256, core_arithmetic_eq_lem_13094]
      group
    unfold coreArithmeticDef_2784
    rw [mvpoly_poly_tot_deg_le_lem_206, core_arithmetic_eq_lem_14924 hN huv, core_arithmetic_eq_lem_14924 hN huw, core_arithmetic_eq_lem_14924 hN hvw', core_arithmetic_eq_lem_20730, core_arithmetic_eq_lem_20730,
      core_arithmetic_eq_lem_20730, abs_eq_zero_lem_18, List.getLast?_reverse]
    ring

end Arithmetic2.MilnorWood.Order
