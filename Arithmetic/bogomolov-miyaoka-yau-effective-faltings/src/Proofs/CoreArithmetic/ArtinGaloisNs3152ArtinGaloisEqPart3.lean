import Proofs.CoreArithmetic.ArtinGaloisNs3152CountSumMem402
import Proofs.MatrixLinear.CoreArithmeticNs3662ArtinGaloisEq

namespace Arithmetic2.CoreArithmeticNs3662.ArtinGaloisNs3152

open Module
open scoped NNReal Classical

private theorem artin_galois_eq_zero_lem_6 {k F : Type} [Field k] [Field F] [Algebra k F] [MatrixLinearNs232 k F] (cl : LinearRecurrenceNs64)
    (P : Place k F) : P.val 0 = 0 := (P.matrix_linear_iff_lem_4 cl (Or.inl rfl)).2 (Or.inl rfl)

private theorem combinatorics_graph_ne_zero_lem_260 {k F : Type} [Field k] [Field F] [Algebra k F] [MatrixLinearNs232 k F]
    {P : Place k F} {a : F} (h : P.nat_deg_exists_lem a ≠ 0) : a ≠ 0 := by
  rintro rfl
  exact h P.artin_galois_eq_zero_lem_4

theorem core_arithmetic_eq_lem_20964 : IsArtinGaloisEqPred2256 := by
  intro cl hK hC hS hD L Ω F _ _ _ _ _ _ b S V hb hV X B f β a hT hβ polynomial_rings_eq_lem_5442 huniq
  have K := hK L Ω F b S V hb hV
  have CoreArithmeticNs812 := hC L Ω F b S V hb hV f hT.full
  have ht : X.x - algebraMap Ω F a ≠ 0 := fun h => by
    have := X.hD
    rw [sub_eq_zero.1 h] at this
    simp at this
  have first : ∀ β', V.CoreArithmeticNs3992 Ω f β β' → S.coreArithmeticDef_352 β' = V.idealIdealDef Ω β' (X.x - algebraMap Ω F a) - 1 := by
    intro γ hγ
    obtain ⟨π, hπ, hz⟩ := hT.vert γ.1
    have hr : algebraMap Ω F (π.2 - π.1) ≠ 0 := by
      simpa [sub_eq_zero] using (Finset.mem_offDiag.1 hπ).2.2.symm
    obtain ⟨c, hc⟩ := K.scale γ.1 _ ht
    have e : c • (X.x - algebraMap Ω F a) = (c * (π.2 - π.1)) • V.z γ.1 + algebraMap Ω F (c * (π.1 - a)) := by
      rw [hz, matrix_linear_eq_lem_10600]
      simp only [Algebra.smul_def, map_mul]
      field_simp
      simp only [map_sub]
      ring
    have coeff_ne_zero_of_val_lem := polynomial_rings_eq_lem_5442 γ hγ
    rw [K.matrix_linear_eq_of_ideal_lem_72 γ _ c hc, e] at coeff_ne_zero_of_val_lem ⊢
    rw [e] at hc
    generalize c * (π.2 - π.1) = u at hc coeff_ne_zero_of_val_lem
    generalize c * (π.1 - a) = w at hc coeff_ne_zero_of_val_lem
    have huw : b u ≤ 1 ∧ b w ≤ 1 := by
      by_cases hu : u = 0
      · rw [hu, zero_smul, zero_add, hV.ext] at hc
        simp [hu, hc]
      · have e' : u • V.z γ.1 + algebraMap Ω F w = u • (V.z γ.1 - algebraMap Ω F (-(w / u))) := by
          have : algebraMap Ω F u ≠ 0 := by simpa using hu
          simp only [Algebra.smul_def, map_neg, map_div₀]
          field_simp
          ring
        have hbu : b u ≠ 0 := by simpa using hu
        rw [e', K.smul, (K.prop_fld_1822 γ.1 _).2, Valuation.map_neg, map_div₀, mul_max_of_nonneg _ _ zero_le, mul_one,
          mul_div_cancel₀ _ hbu] at hc
        exact max_le_iff.1 hc.le
    obtain ⟨u', hu'⟩ := hb.residue _ huw.1
    obtain ⟨w', hw'⟩ := hb.residue _ huw.2
    have h1 := (hV.frame γ.1).1
    rw [hV.zmod_le_lem_42 _ _ _ (by rw [K.smul]; exact mul_le_one' huw.1 h1) (by rw [hV.ext]; exact huw.2),
      K.matrix_linear_eq_lem_886 _ _ _ _ hu' h1, K.const _ _ _ hw', (hV.frame γ.1).2] at coeff_ne_zero_of_val_lem ⊢
    refine (hD L _ (S.X γ.1) γ.2).2.2 u' w' (fun h => coeff_ne_zero_of_val_lem ?_) coeff_ne_zero_of_val_lem
    rw [h, zero_smul, zero_add]
    by_cases hw : w' = 0
    · rw [hw, map_zero, γ.2.artin_galois_eq_zero_lem_4]
    · exact cl.val_fld_270 _ _ _ _ hw
  refine ⟨first, ?_⟩
  have slope := hS L Ω F b S V hb hV f β _ hT.full hβ ht
  have fin := abs_sum_ne_zero_lem_6 cl (V.ConvexMeasureGenNs b f β) ht
  have up : ∀ y, V.ConvexMeasureGenNs b f β y → y.nat_deg_exists_lem (X.x - algebraMap Ω F a) = 0 → X.K y = 0 := fun y hy h0 => by
    by_contra coeff_ne_zero_of_val_lem
    have hreg : y.suppSumProdDef 0 X.x := by
      simpa using cl.artinGaloisDef_482 _ _ y 0 _ _ (Or.inr h0.ge) (y.artin_galois_eq_lem_1500 cl.val_fld_270 a)
    have := y.core_arithmetic_eq_lem_11278 cl hreg
    rw [huniq y hy hreg (hT.matrix_linear_ne_zero_lem_412 y hreg coeff_ne_zero_of_val_lem), y.matrix_linear_iff_lem_570 ht] at this
    omega
  have e1 : fin.toFinset.filter (V.ConvexMeasureGenNs b f β) = fin.toFinset := Finset.filter_true_of_mem fun y hy => by
    simpa using (fin.mem_toFinset.1 hy).1
  have e2 : (CoreArithmeticNs812.fin β).toFinset.filter (V.CoreArithmeticNs3992 Ω f β) = (CoreArithmeticNs812.fin β).toFinset :=
    Finset.filter_true_of_mem fun y hy => (CoreArithmeticNs812.fin β).mem_toFinset.1 hy
  rw [sum_mem_lem_402 _ _ fin.toFinset fun y h h' => fin.mem_toFinset.2 ⟨h, h'⟩,
    sum_mem_lem_402 (V.CoreArithmeticNs3992 Ω f β) _ _ fun y h _ => (CoreArithmeticNs812.fin β).mem_toFinset.2 h, e1, e2] at slope
  rw [CoreArithmeticNs3360.up, CoreArithmeticNs3360.ideal_prime_eq_zero_lem, CoreArithmeticNs3360.absDef,
    sum_mem_lem_402 _ _ fin.toFinset fun y h h' => fin.mem_toFinset.2 ⟨h, fun h0 => h' (up y h h0)⟩,
    sum_mem_lem_402 (V.CoreArithmeticNs3992 Ω f β) _ _ fun y h _ => (CoreArithmeticNs812.fin β).mem_toFinset.2 h, e1, e2,
    Set.ncard_eq_toFinset_card _ fin, Set.ncard_eq_toFinset_card _ (CoreArithmeticNs812.fin β),
    Finset.sum_congr rfl fun γ hγ => first γ ((CoreArithmeticNs812.fin β).mem_toFinset.1 hγ),
    Finset.sum_congr rfl (g := fun y => y.nat_deg_exists_lem (X.x - algebraMap Ω F a) - 1) fun y hy => ?_]
  · simp only [Finset.sum_sub_distrib, slope, Finset.sum_const, nsmul_one]
    ring
  · have := (hD Ω F X y).2.2 1 (-a) one_ne_zero
    rw [one_smul, map_neg, ← sub_eq_add_neg] at this
    exact this (fin.mem_toFinset.1 hy).2

end Arithmetic2.CoreArithmeticNs3662.ArtinGaloisNs3152
