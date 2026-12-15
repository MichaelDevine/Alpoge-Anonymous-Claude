import Proofs.MatrixLinear.PolynomialRingsNs106PolynomialRingsNs74
import Proofs.MatrixLinear.PolynomialRingsNs106LinearMatrixLinearMem

namespace Arithmetic2.CoreArithmeticNs3662.PolynomialRingsNs106

open Module TensorProduct
open scoped NNReal Classical

theorem matrix_linear_eq_lem_5746 : IsMatrixLinearEqPred52 := by
  intro cl hm matrix_eq_zero_lem_168 L _ S n m t hsum
  obtain ⟨h_step_hyp_42908, hcusp, hgen, -, -, h_step_hyp_7254, -⟩ := hm.skel L S
  let E : ∀ v, SchemesCurvesNs8 L (S.K v) := fun v => n • (S.X v).K + (n - 1) • S.matrixLinearDef_696 v
  let T : ∀ v, Finset (Place L (S.K v)) := fun v =>
    (S.coreArithmeticDef_324.filter fun β => β.1 = v).preimage (fun P : Place L (S.K v) => (⟨v, P⟩ : S.CoreArithmeticNs3758))
      (fun a _ b _ h => by simpa using h)
  have hT : ∀ v P, P ∈ T v ↔ (⟨v, P⟩ : S.CoreArithmeticNs3758) ∈ S.coreArithmeticDef_324 := by
    intro v P
    exact ⟨fun h => (Finset.mem_filter.1 (Finset.mem_preimage.1 h)).1,
      fun h => Finset.mem_preimage.2 (Finset.mem_filter.2 ⟨h, rfl⟩)⟩
  have h_mem_hyp_1006 : ∀ v P, P ∈ T v → (⟨v, P⟩ : S.CoreArithmeticNs3758) ∈ S.convexMeasureDef_14 := fun v P h =>
    (Finset.mem_filter.1 ((hT v P).1 h)).1
  have hE : ∀ v (P : Place L (S.K v)), (⟨v, P⟩ : S.CoreArithmeticNs3758) ∈ S.convexMeasureDef_14 → E v P + 1 = n * ((S.X v).K P + 1) := by
    intro v P hP
    simp only [E, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, hcusp, if_pos hP]
    ring
  have h_step_hyp_45338 : ∀ β : S.CoreArithmeticNs3758, β ∈ S.convexMeasureDef_14 → β.2.nat_deg_exists_lem (S.gen β ^ n) = n * ((S.X β.1).K β.2 + 1) := by
    intro β hβ
    rw [β.2.artin_galois_eq_zero_lem_668 cl.val_eq_lem_308 (hgen β).1, (hgen β).2, hcusp, if_pos hβ]
  have h_lt_hyp_794 : ∀ v, 0 < S.d v → ∃ f ∈ matrixDef_200 L (E v), ∀ P ∈ T v, ∀ N ∈ Finset.Icc 1 (m ⟨v, P⟩),
      P.mvpoly_poly_tot_deg_exists_lem P.polynomial_rings_exists_lem_18 N (f * S.gen ⟨v, P⟩ ^ n) = t ⟨v, P⟩ N := by
    intro v core_arithmetic_eq_lem_15176
    refine matrix_eq_zero_lem_168 L (S.K v) (S.X v) (E v) (T v) (fun P => m ⟨v, P⟩) (fun P => S.gen ⟨v, P⟩ ^ n)
      (fun P N => t ⟨v, P⟩ N) ?_ ?_
    · intro P hP
      have coreArithmeticDef_2740 := h_mem_hyp_1006 v P hP
      refine ⟨zpow_ne_zero _ (hgen ⟨v, P⟩).1, ?_⟩
      show P.nat_deg_exists_lem (S.gen ⟨v, P⟩ ^ n) = E v P + 1
      rw [h_step_hyp_45338 ⟨v, P⟩ coreArithmeticDef_2740, hE v P coreArithmeticDef_2740]
    · have IsPolyCoeffNatDegLePred6 : (E v).deg_ne_lem = 2 * (genus L (S.K v) : ℤ) - 2 + (n - 1) * S.d v := by
        have hd : S.d v = ((S.X v).K + S.matrixLinearDef_696 v).deg_ne_lem := rfl
        rw [witt_subspace_le_lem_1044, cl.val_fld_2456] at hd
        show (n • (S.X v).K + (n - 1) • S.matrixLinearDef_696 v).deg_ne_lem = _
        rw [witt_subspace_le_lem_1044, matrix_linear_eq_lem_10116, matrix_linear_eq_lem_10116, cl.val_fld_2456, hd]
        ring
      have hs : ∑ P ∈ T v, (m ⟨v, P⟩ : ℤ) = ∑ β ∈ S.coreArithmeticDef_324 with β.1 = v, (m β : ℤ) := by
        refine Finset.sum_preimage (fun P : Place L (S.K v) => (⟨v, P⟩ : S.CoreArithmeticNs3758)) _ _ (fun β => (m β : ℤ)) fun β hβ hr => absurd ?_ hr
        obtain ⟨w, P⟩ := β
        have hw : w = v := (Finset.mem_filter.1 hβ).2
        subst hw
        exact ⟨P, rfl⟩
      have key : 2 * (genus L (S.K v) : ℤ) - 2 < (E v).deg_ne_lem - ∑ P ∈ T v, (m ⟨v, P⟩ : ℤ) := by
        rw [IsPolyCoeffNatDegLePred6, hs]
        linarith [hsum v core_arithmetic_eq_lem_15176]
      exact_mod_cast key
  choose f h_mem_hyp_170 hfc using h_lt_hyp_794
  let y : ∀ i, S.K i := fun v => if h : 0 < S.d v then f v h else 0
  have h_step_hyp_8582 : ∀ β ∈ S.convexMeasureDef_14, β.2.val (y β.1 * S.gen β ^ n) = 0 := by
    intro β hβ
    apply β.2.matrix_linear_eq_lem_226 cl.val_eq_lem_308 cl.artinGaloisDef_482 cl.val_fld_270 cl.val_fld_4816
    rw [map_zero, sub_zero]
    by_cases h : 0 < S.d β.1
    · have hy : y β.1 = f β.1 h := dif_pos h
      rw [hy]
      have hf := h_mem_hyp_170 β.1 h
      rw [cl.val_fld_2362] at hf
      have hg : β.2.suppSumProdDef (n * ((S.X β.1).K β.2 + 1)) (S.gen β ^ n) := Or.inr (h_step_hyp_45338 β hβ).ge
      have h1 := β.2.matrix_linear_le_lem_176 cl.val_eq_lem_308 (hf β.2) hg
      refine β.2.sum_mem_lem_1812 (le_of_eq ?_) h1
      have := hE β.1 β.2 hβ
      linarith
    · have hy : y β.1 = 0 := dif_neg h
      rw [hy, zero_mul]
      exact β.2.matrix_linear_le_lem_2294 1
  refine ⟨y, (h_step_hyp_7254 n 0 y (fun β _ => by simp)).2 ⟨fun v => ?_, fun β hβ => ?_⟩, fun β hβ N hN => ?_⟩
  · by_cases h : 0 < S.d v
    · have hy : y v = f v h := dif_pos h
      rw [hy]
      have hle : E v ≤ n • (S.X v).K + (n • S.matrixLinearDef_696 v + (0 : ∀ i, SchemesCurvesNs8 L (S.K i)) v) := fun P => by
        simp only [E, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, hcusp, Pi.zero_apply,
          add_zero]
        split_ifs <;> linarith
      exact artin_galois_le_lem_3462 cl.val_fld_2362 hle (h_mem_hyp_170 v h)
    · have hy : y v = 0 := dif_neg h
      rw [hy]
      exact Submodule.zero_mem _
  · rw [h_step_hyp_8582 β hβ, h_step_hyp_8582 (S.matrix_linear_eq_lem_3368 β) (S.artin_galois_ne_zero_lem_92.2 hβ), mul_zero]
  · obtain ⟨v, P⟩ := β
    have core_arithmetic_eq_lem_15176 : 0 < S.d v := (Finset.mem_filter.1 hβ).2
    have h_step_hyp_50318 : P ∈ T v := (hT v P).2 hβ
    have hy : y v = f v core_arithmetic_eq_lem_15176 := dif_pos core_arithmetic_eq_lem_15176
    show P.mvpoly_poly_tot_deg_exists_lem P.polynomial_rings_exists_lem_18 N (y v * S.gen ⟨v, P⟩ ^ n) = t ⟨v, P⟩ N
    rw [hy]
    exact hfc v core_arithmetic_eq_lem_15176 P h_step_hyp_50318 N hN

end Arithmetic2.CoreArithmeticNs3662.PolynomialRingsNs106
