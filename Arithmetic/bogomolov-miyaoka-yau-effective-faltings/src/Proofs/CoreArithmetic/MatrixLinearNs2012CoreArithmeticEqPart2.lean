import Proofs.MatrixLinear.MatrixLinearNs2524CoeffEqZero

noncomputable section
namespace Arithmetic2.CoreArithmeticNs50.MatrixLinearNs2012
open ArtinGaloisNs1868.V Module WithZero MatrixLinearNs2524
open scoped Classical LaurentSeries

theorem core_arithmetic_eq_lem_646 (h : WittSubspaceStruct236) : MatrixLinearNs2012.IdealSuppSchemeStruct := by
  intro K L _ _ _ _ _ _ x u J matrix_eq_zero_lem_168 d C hd hC k a ha
  obtain ⟨e1, e2⟩ := h.val_fld_4066 K L x u
  have hu := e1.2 ⟨J, matrix_eq_zero_lem_168⟩
  have e := fun z => (e2 J matrix_eq_zero_lem_168 z).1
  let T : matrixDef_200 (k • IsConvexMeasureExistsPred2 x) →ₗ[K] (Fin k → K) := .pi fun i => coeff_eq_lem_6 J 1 _ (-i - 1)
  let S : matrixDef_200 C →ₗ[K] Dual K (Fin k → K) := ∑ i : Fin k, (coeff_eq_lem_6 J (d u) C i).smulRight (.proj i)
  have hT : ∀ z i, T z i = (J z).coeff (-i - 1) := fun z i => by simp [T, submodule_prime_coeff_iff_lem]
  have hS : ∀ φ b, S φ b = ∑ i, b i * (J (φ / d u)).coeff i := fun φ b => by
    simp [S, submodule_prime_coeff_iff_lem, LinearMap.sum_apply, mul_comm]
  have p1 : ∀ z : matrixDef_200 (k • IsConvexMeasureExistsPred2 x), ∀ l < -(k : ℤ), (J z).coeff l = 0 := fun z => (e z k).1 (by simpa using z.2 x)
  have p2 : ∀ φ : matrixDef_200 C, ∀ l < 0, (J (φ / d u)).coeff l = 0 := fun φ => by
    simpa using (e _ 0).1 ((combinatorics_graph_le_lem_38 hd hC hu φ 0).2 (by simpa using φ.2 x))
  have linear_recurrence_eq_lem_486 : finrank K T.ker ≤ tensorLiouvilleDef_12 (0 : CoreArithmeticNs1746 K L) := finrank_le_lem _ fun z hz P => by
    rcases eq_or_ne P x with rfl | ne
    · refine (e z 0).2 fun l hl => ?_
      rcases lt_or_ge l (-k) with t | t
      · exact p1 z l t
      · have := (hT z ⟨(-l - 1).toNat, by omega⟩).symm.trans (congrFun hz _)
        rwa [show -(((⟨(-l - 1).toNat, by omega⟩ : Fin k) : ℕ) : ℤ) - 1 = l by simp only; omega] at this
    · simpa [ne] using artin_galois_iff_lem_392.1 z.2 P
  have linear_recurrence_eq_lem_500 : finrank K S.ker ≤ tensorLiouvilleDef_12 (C - k • IsConvexMeasureExistsPred2 x) := finrank_le_lem _ fun φ hφ => artin_galois_iff_lem_392.2 fun P => by
    rcases eq_or_ne P x with rfl | ne
    · have : P.1 φ ≤ exp (C P + -k) := (combinatorics_graph_le_lem_38 hd hC hu φ _).1 <| (e _ _).2 fun l hl => by
        rcases lt_or_ge l 0 with t | t
        · exact p2 φ l t
        · have := (hS φ (Pi.single ⟨l.toNat, by omega⟩ 1)).symm.trans (LinearMap.congr_fun hφ _)
          rw [Finset.sum_eq_single ⟨l.toNat, by omega⟩ (fun j _ hj => by simp [hj]) (by simp)] at this
          simpa [max_eq_left t] using this
      simpa [sub_eq_add_neg] using this
    · simpa [ne] using artin_galois_iff_lem_392.1 φ.2 P
  have c := hC.abelianHeightsDef_12 hd
  obtain ⟨z, hz⟩ := artin_galois_eq_lem_84 T S (fun z φ => by
    have := h.val_fld_3096 K L x u J matrix_eq_zero_lem_168 d C hd hC (z * φ) fun P ne => by
      simpa [ne] using artin_galois_iff_lem_392.1 (artin_galois_mem_lem_690 z.2 φ.2) P
    rw [mul_div_assoc, map_mul, coeff_sum_mem_lem_2 k _ _ (p1 z) (p2 φ)] at this
    simpa only [hS, hT] using this) (v := a) (by
      have c1 := c (k • IsConvexMeasureExistsPred2 x)
      have c2 := c.deg_ne_lem.2
      have matrix_linear_eq_lem_12938 : (k • IsConvexMeasureExistsPred2 x).degree = k := by simp
      rw [artin_galois_eq_lem_6714] at linear_recurrence_eq_lem_486
      rw [finrank_fin_fun]
      change _ ≤ tensorLiouvilleDef_12 (k • IsConvexMeasureExistsPred2 x) + tensorLiouvilleDef_12 C
      omega) fun φ => (hS φ a).trans (ha φ φ.2)
  exact ⟨z, z.2, fun i => (hT z i).symm.trans (congrFun hz i)⟩

end Arithmetic2.CoreArithmeticNs50.MatrixLinearNs2012
