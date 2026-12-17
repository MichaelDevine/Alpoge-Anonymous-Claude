module
public import Proofs.NumberField.NumberFieldPlaceMvpoly108

@[expose] public section

namespace aux_sym_5167.AuxNs191.AuxNs380

theorem aux_lem_29072 (hN : numberFieldDef_22) (hP : numberFieldPlaceFinsetDef_12) (hU : auxDef_8895)
    (hB : auxDef_11539) (hV : finsetSumDef_83) (hC : iUnionIInterProdDef)
    (hA : auxDef_11471) : auxDef_11425 :=
  fun h_step_25877 => hA hV (hB hP (hU h_step_25877 hN)) hC

theorem aux_lem_14103 (A : ℕ → ℕ → ℕ) (hV : finsetSumDef_83)
    (hU : auxDef_4950 A) (hA : auxDef_3715 A) : auxDef_9650 A :=
  fun h_step_25877 => hA hV (hU h_step_25877)

theorem aux_lem_23643 (A : ℕ → ℕ) (h_step_366 : sumDef_77) (hCF : sumDef_18)
    (h_step_23698 : auxDef_7731) (h_step_31127 : auxDef_2558) (hV : finsetSumDef_83)
    (h_step_21099 : auxDef_2333 A) (h_step_15150 : finsetCardDef_37) (h_step_6700 : auxDef_2667 A)
    (hAs : auxDef_4447 A) : auxDef_3887 A :=
  fun aux_sym_5944 => hAs (h_step_6700 (h_step_23698 h_step_366 hCF) h_step_31127 hV (h_step_21099 aux_sym_5944) h_step_15150) (h_step_23698 h_step_366 hCF)

theorem aux_lem_30016 (h_step_366 : sumDef_77) (hCF : sumDef_18)
    (h_step_23698 : auxDef_7731) (h_step_31127 : auxDef_2558) (hV : finsetSumDef_83)
    (h_step_21099 : ∀ A, auxDef_2333 A) (h_step_15150 : finsetCardDef_37) (h_step_6700 : ∀ A, auxDef_2667 A)
    (hAs : ∀ A, auxDef_4447 A) : auxDef_13097 := by
  intro aux_sym_5944
  choose A hA using aux_sym_5944
  exact ⟨auxDef_6646 A, aux_lem_23643 A h_step_366 hCF h_step_23698 h_step_31127 hV (h_step_21099 A) h_step_15150 (h_step_6700 A)
    (hAs A) hA⟩

theorem aux_lem_9698 (h_step_366 : sumDef_77) (hCF : sumDef_18)
    (h_step_23698 : auxDef_7731) (h_step_31127 : auxDef_2558) (hV : finsetSumDef_83)
    (h_step_21099 : ∀ A, auxDef_2333 A) (h_step_15150 : finsetCardDef_37) (h_step_6700 : ∀ A, auxDef_2667 A)
    (hAs : ∀ A, auxDef_4447 A) (hS : computableDef_92) (hBC : computableDef_157) :
    auxDef_6342 := by
  rintro ⟨A, h_step_30459, hA⟩
  exact hS (fun x => auxDef_6646 A x.1 x.2.1 x.2.2.1 x.2.2.2) (hBC A h_step_30459)
    (aux_lem_23643 A h_step_366 hCF h_step_23698 h_step_31127 hV (h_step_21099 A) h_step_15150 (h_step_6700 A) (hAs A) hA)

theorem aux_lem_2798 (hN : numberFieldDef_22) (hP : numberFieldPlaceFinsetDef_12) (hU : auxDef_8895)
    (hB : auxDef_11539) (hV : finsetSumDef_83) (hC : iUnionIInterProdDef)
    (hA : auxDef_11471) (h_step_13420 : auxDef_11334) (hW : auxDef_4059) :
    auxDef_12921 := by
  intro h_step_25877 K _ _ N k m B A G aux_sym_1012
  have hE := aux_lem_29072 hN hP hU hB hV hC hA h_step_25877
  have h_step_10179 : {n : Fin k → ℤ | ∀ l, MvPolynomial.eval (fun x => matrixListProdDef B A n x.1 x.2) (G l) = 0}
      = ⋂ l, {n | MvPolynomial.eval (fun x => matrixListProdDef B A n x.1 x.2) (G l) = 0} := by
    ext n
    simp
  rw [h_step_10179]
  refine hC.2.2 k (Fin m) _ fun l => ?_
  obtain ⟨r, a, β, h⟩ := hW h_step_13420 K N k B A aux_sym_1012 (G l)
  have hl : {n : Fin k → ℤ | MvPolynomial.eval (fun x => matrixListProdDef B A n x.1 x.2) (G l) = 0}
      = {n | sumDef_82 a β n = 0} := by
    ext n
    simp only [Set.mem_ofPred_eq, h n]
  rw [hl]
  exact hE K r k a β

end aux_sym_5167.AuxNs191.AuxNs380
