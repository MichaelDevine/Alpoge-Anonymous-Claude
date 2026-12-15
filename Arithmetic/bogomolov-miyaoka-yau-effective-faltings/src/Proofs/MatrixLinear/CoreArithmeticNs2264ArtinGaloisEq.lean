import Proofs.MatrixLinear.CoreArithmeticNs2264FinrankLinIndep
import Proofs.CoreArithmetic.CoreArithmeticNs3662ValuesLogIff4

noncomputable section

namespace Arithmetic2.CoreArithmeticNs3662.CoreArithmeticNs2264

open Module Finset
open scoped NNReal Classical

theorem artin_galois_eq_lem_6944 : IsMatrixLinearEqPred518 := by
  intro hC hS hB hF L _ S val_fld_652
  obtain ⟨hd, hcu, hgen, h_norm_le_hyp_172, h_step_hyp_22738, h_step_hyp_7254, -⟩ := hS L S
  have mem : ∀ i E y, y ∈ (S.X i).R 2 E ↔ ∀ P : Place L (S.K i), P.suppSumProdDef (-(2 * (S.X i).K P + E P)) y := fun i E y => by
    simp [Frame.R, hC.val_fld_2362 L _ _ y]
  have h_step_hyp_62632 : ∀ i P, S.matrixLinearDef_696 i P = 0 ∨ S.matrixLinearDef_696 i P = 1 := fun i P => by rw [hcu]; split_ifs <;> simp
  have c1 : ∀ β ∈ S.convexMeasureDef_14, S.matrixLinearDef_696 β.1 β.2 = 1 := fun β h => by rw [hcu, if_pos h]
  have sh : ∀ β ∈ S.convexMeasureDef_14, ∀ n y, β.2.suppSumProdDef n (y * S.gen β ^ (2 : ℤ)) ↔ β.2.suppSumProdDef (n - (2 * (S.X β.1).K β.2 + 2)) y := by
    intro β h n y
    rcases eq_or_ne y 0 with rfl | h0
    · simp [Place.suppSumProdDef]
    have matrixLinearDef_936 := zpow_ne_zero 2 (hgen β).1
    rw [β.2.matrix_linear_iff_lem_570 h0, β.2.matrix_linear_iff_lem_570 (mul_ne_zero h0 matrixLinearDef_936), hC.val_eq_lem_308 _ _ _ _ _ h0 matrixLinearDef_936,
      β.2.artin_galois_eq_zero_lem_668 hC.val_eq_lem_308 (hgen β).1, (hgen β).2, c1 β h]
    omega
  let U : Submodule L (∀ i, S.K i) := .pi Set.univ fun i => (S.X i).R 2 ((2 : ℤ) • S.matrixLinearDef_696 i)
  have reg : ∀ q ∈ U, ∀ β ∈ S.convexMeasureDef_14, β.2.suppSumProdDef 0 (q β.1 * S.gen β ^ (2 : ℤ)) := fun q hq β h => by
    rw [sh β h]
    simpa [c1 β h] using (mem _ _ _).1 (hq β.1 trivial) β.2
  obtain ⟨r, hr⟩ : ∃ r : (∀ i, S.K i) →ₗ[L] (S.CoreArithmeticNs3758 → L), ∀ q ∈ U, ∀ β ∈ S.convexMeasureDef_14,
      r q β = β.2.val (q β.1 * S.gen β ^ (2 : ℤ)) := by
    obtain ⟨r, hr⟩ := LinearMap.exists_extend (p := U) (V' := S.CoreArithmeticNs3758 → L)
      ⟨⟨fun q β => if β ∈ S.convexMeasureDef_14 then β.2.val (q.1 β.1 * S.gen β ^ (2 : ℤ)) else 0, fun q q' => funext fun β => by
        rw [Pi.add_apply]
        split_ifs with h
        · rw [← β.2.artin_galois_mem_lem_22 hC.val_eq_lem_308 hC.artinGaloisDef_482 hC.val_fld_270 hC.val_fld_4816 (reg _ q.2 β h) (reg _ q'.2 β h), ← add_mul]
          rfl
        · rw [add_zero]⟩, fun c q => funext fun β => by
        simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul]
        split_ifs with h
        · rw [← β.2.val_eq_of_prime_spectrum_ideal_lem hC c (reg _ q.2 β h), ← smul_mul_assoc]
          rfl
        · rw [mul_zero]⟩
    exact ⟨r, fun q hq β h => (congrFun (LinearMap.congr_fun hr ⟨q, hq⟩) β).trans (if_pos h)⟩
  have sec : ∀ q, q ∈ S.CoreArithmeticStepNs2 2 0 ↔ q ∈ U ∧ ∀ β ∈ S.convexMeasureDef_14, r q β = r q (S.matrix_linear_eq_lem_3368 β) := fun q => by
    rw [h_step_hyp_7254 2 0 q fun _ _ => rfl]
    simp only [Pi.zero_apply, add_zero, show (-1 : L) ^ (2 : ℤ) = 1 by norm_num, one_mul]
    refine ⟨fun h => ⟨fun i _ => h.1 i, fun β hβ => ?_⟩, fun h => ⟨fun i => h.1 i trivial, fun β hβ => ?_⟩⟩
    · rw [hr q (fun i _ => h.1 i) β hβ, hr q (fun i _ => h.1 i) _ (S.artin_galois_ne_zero_lem_92.2 hβ), h.2 β hβ]
    · rw [← hr q h.1 β hβ, ← hr q h.1 _ (S.artin_galois_ne_zero_lem_92.2 hβ), h.2 β hβ]
  have zero : ∀ q ∈ U, ∀ β ∈ S.convexMeasureDef_14, r q β = 0 ↔ β.2.suppSumProdDef (-(2 * (S.X β.1).K β.2 + 1)) (q β.1) := fun q hq β h => by
    rw [hr q hq β h, β.2.matrix_linear_iff_lem_4 hC (reg q hq β h), sh β h]
    congr! 1
    ring
  have artinGaloisDef_1548 : ∀ i (E : SchemesCurvesNs8 L (S.K i)), (∀ P, E P ≤ 2 * S.matrixLinearDef_696 i P) → ∀ y ∈ (S.X i).R 2 E, Pi.single i y ∈ U ∧
      ∀ γ ∈ S.convexMeasureDef_14, (∀ P, γ = ⟨i, P⟩ → E P ≤ 1) → r (Pi.single i y) γ = 0 := fun i E hE y hy => by
    have hU : Pi.single i y ∈ U := fun j _ => by
      rcases eq_or_ne j i with rfl | h
      · rw [Pi.single_eq_same]
        exact (mem _ _ _).2 fun P => P.sum_mem_lem_1812 (by simpa using hE P) ((mem _ _ _).1 hy P)
      · rw [Pi.single_eq_of_ne h]
        exact zero_mem _
    refine ⟨hU, fun ⟨j, P⟩ hγ h => (zero _ hU _ hγ).2 ?_⟩
    rcases eq_or_ne j i with rfl | h'
    · rw [Pi.single_eq_same]
      exact P.sum_mem_lem_1812 (by simpa using h P rfl) ((mem _ _ _).1 hy P)
    · rw [Pi.single_eq_of_ne h']
      exact .inl rfl
  have g2 : ∀ β ∈ S.convexMeasureDef_14, S.gen β ^ (2 : ℤ) = (β.2.polynomial_rings_exists_lem_18 / (S.X β.1).D β.2.polynomial_rings_exists_lem_18) ^ 2 := fun β h => by
    rw [MatrixLinearNs2202.gen, if_pos h, zpow_ofNat]
  have hn : ∀ β ∈ S.coreArithmeticDef_324, β ∈ S.convexMeasureDef_14 := fun β h => (mem_filter.1 h).1
  have hf := fun β h => h_norm_le_hyp_172 β (hn β h) ((h_step_hyp_22738 val_fld_652 β (hn β h)).2 h).1
  have hfe := fun β h => ((h_step_hyp_22738 val_fld_652 β (hn β h)).2 h).2
  have one : ∀ β ∈ S.coreArithmeticDef_324, ∃ q ∈ U, ∀ γ ∈ S.convexMeasureDef_14, r q γ = if γ = β then 1 else 0 := fun ⟨i, P⟩ h => by
    have h1 := c1 _ (hn _ h)
    obtain ⟨y, core_arithmetic_le_lem_1694, y2⟩ := hF L _ (S.X i) (S.matrixLinearDef_696 i) (h_step_hyp_62632 i) (mem_filter.1 h).2 P h1
    obtain ⟨s1, s2⟩ := artinGaloisDef_1548 i _ (fun Q => by
      rcases eq_or_ne Q P with rfl | h
      · simp [show S.matrixLinearDef_696 i Q = 1 from h1]
      · rcases h_step_hyp_62632 i Q with c | c <;> simp [c, h]) y core_arithmetic_le_lem_1694
    refine ⟨_, s1, fun γ hγ => ?_⟩
    split_ifs with e
    · rw [e, hr _ s1 _ (hn _ h), g2 _ (hn _ h), Pi.single_eq_same, y2]
    · refine s2 γ hγ fun Q hQ => ?_
      have : Q ≠ P := fun h => e (h ▸ hQ)
      rcases h_step_hyp_62632 i Q with c | c <;> simp [c, this]
  have matrix_linear_le_of_matrix_lem_2 : ∀ β ∈ S.coreArithmeticDef_324, (∀ q ∈ U, r q (S.matrix_linear_eq_lem_3368 β) = r q (S.matrix_linear_eq_lem_3368 (S.log_eventually_lem_8 β))) ∧
      ∃ q ∈ U, ∀ γ ∈ S.convexMeasureDef_14, r q γ = if γ = S.matrix_linear_eq_lem_3368 β ∨ γ = S.matrix_linear_eq_lem_3368 (S.log_eventually_lem_8 β) then 1 else 0 := fun β h => by
    obtain ⟨a1, a2, -, polynomial_rings_le_lem_1128⟩ := hf β h
    have n1 := S.artin_galois_ne_zero_lem_92.2 (hn β h)
    have polynomial_rings_not_lem_24 := S.artin_galois_ne_zero_lem_92.2 a1
    have hw := (polynomial_rings_le_lem_1128 _ polynomial_rings_not_lem_24).2 (.inr rfl)
    have d0 := (val_fld_652.2 _ n1).2 (by rw [S.prop_fld_1118]; exact (mem_filter.1 h).2)
    have ne : S.matrix_linear_eq_lem_3368 β ≠ S.matrix_linear_eq_lem_3368 (S.log_eventually_lem_8 β) := fun h => a2 (S.inj_bij_eq_lem_2 h).symm
    generalize S.matrix_linear_eq_lem_3368 β = A, S.matrix_linear_eq_lem_3368 (S.log_eventually_lem_8 β) = B at *
    obtain ⟨w, P⟩ := A
    obtain ⟨w', Q⟩ := B
    obtain rfl : w' = w := hw
    have ne' : P ≠ Q := fun h => ne (h ▸ rfl)
    obtain ⟨y, core_arithmetic_le_lem_1694, y2, h_val_hyp_172⟩ := (hB L _ (S.X w') P Q ((val_fld_652.1 _).2 d0) ne').2
    have e : Finsupp.single P 2 + Finsupp.single Q 2 = (2 : ℤ) • S.matrixLinearDef_696 w' := Finsupp.ext fun R => by
      have : ⟨w', R⟩ ∈ S.convexMeasureDef_14 ↔ R = P ∨ R = Q :=
        ⟨fun h => by simpa using (polynomial_rings_le_lem_1128 _ h).1 rfl, by rintro (rfl | rfl) <;> assumption⟩
      rw [Finsupp.add_apply, Finsupp.smul_apply, hcu, if_congr this rfl rfl]
      by_cases h1 : R = P
      · simp [h1, ne']
      · by_cases h2 : R = Q
        · simp [h2, ne'.symm]
        · simp [h1, h2]
    rw [e] at core_arithmetic_le_lem_1694
    obtain ⟨s1, s2⟩ := artinGaloisDef_1548 w' _ (fun _ => le_rfl) y (core_arithmetic_le_lem_1694 ▸ Submodule.mem_span_singleton_self y)
    have r1 := reg _ s1 _ n1
    have r2 := reg _ s1 _ polynomial_rings_not_lem_24
    rw [← g2 _ n1] at y2
    rw [← g2 _ polynomial_rings_not_lem_24] at h_val_hyp_172
    rw [Pi.single_eq_same] at r1 r2
    refine ⟨fun q hq => ?_, _, s1, fun γ hγ => ?_⟩
    · obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (core_arithmetic_le_lem_1694.le (hq w' trivial))
      rw [hr q hq _ n1, hr q hq _ polynomial_rings_not_lem_24, ← hc, smul_mul_assoc, smul_mul_assoc, P.val_eq_of_prime_spectrum_ideal_lem hC c r1, Q.val_eq_of_prime_spectrum_ideal_lem hC c r2,
        y2, h_val_hyp_172]
    · split_ifs with e
      · rcases e with rfl | rfl <;> rwa [hr _ s1 _ hγ, Pi.single_eq_same]
      · exact s2 γ hγ fun R hR => (e ((polynomial_rings_le_lem_1128 γ hγ).1 (by rw [hR]))).elim
  let f : (∀ i, S.K i) →ₗ[L] (S.CoreArithmeticNs3758 → L) := .pi fun β => if β ∈ S.coreArithmeticDef_324 then .proj β ∘ₗ r else 0
  have matrix_det_deriv_eq_lem_18 : ∀ q β, f q β = if β ∈ S.coreArithmeticDef_324 then r q β else 0 := fun q β => by
    rw [LinearMap.pi_apply]
    split_ifs <;> rfl
  refine ⟨f, fun q hq β => ?_, le_antisymm ?_ (iSup_le ?_), le_antisymm ?_ (Submodule.span_le.2 ?_),
    fun i hi => ?_⟩
  · rw [matrix_det_deriv_eq_lem_18]
    exact if_ctx_congr Iff.rfl (fun h => hr q ((sec q).1 hq).1 β (hn β h)) fun _ => rfl
  · rintro q ⟨h1, h2⟩
    obtain ⟨u, m⟩ := (sec q).1 h1
    have matrix_linear_mem_lem_1776 : ∀ β ∈ S.coreArithmeticDef_324, r q β = 0 := fun β h => by simpa [matrix_det_deriv_eq_lem_18, h] using congrFun (LinearMap.mem_ker.1 h2) β
    rw [← univ_sum_single q]
    refine sum_mem fun i _ => Submodule.mem_iSup_of_mem i ⟨q i, (mem _ _ _).2 fun P => ?_, rfl⟩
    by_cases h : ⟨i, P⟩ ∈ S.convexMeasureDef_14
    · rw [c1 _ h]
      refine (zero q u _ h).1 ((em _).elim (matrix_linear_mem_lem_1776 _) fun h' => (m _ h).trans (matrix_linear_mem_lem_1776 _ ?_))
      exact by_contra fun h'' => h' ((h_step_hyp_22738 val_fld_652 _ h).1.2 h'')
    · simpa [hcu, h] using (mem _ _ _).1 (u i trivial) P
  · rintro i _ ⟨y, hy, rfl⟩
    obtain ⟨s1, s2⟩ := artinGaloisDef_1548 i _ (fun P => by have := h_step_hyp_62632 i P; omega) y hy
    have witt_subspace_eq_lem_2272 := fun γ hγ => s2 γ hγ fun P _ => by have := h_step_hyp_62632 i P; omega
    refine ⟨(sec _).2 ⟨s1, fun β h => (witt_subspace_eq_lem_2272 β h).trans (witt_subspace_eq_lem_2272 _ (S.artin_galois_ne_zero_lem_92.2 h)).symm⟩, funext fun β => ?_⟩
    exact (matrix_det_deriv_eq_lem_18 _ β).trans (ite_eq_right_iff.2 fun h => witt_subspace_eq_lem_2272 β (hn β h))
  · rintro _ ⟨q, hq, rfl⟩
    obtain ⟨u, m⟩ := (sec q).1 hq
    have := (S.polynomial_rings_mem_of_has_deriv_deriv_lem S.pos.some).val_fld_5046
    have e1 : ∑ β ∈ S.coreArithmeticDef_324, r q β • Pi.single β (1 : L) = f q := funext fun γ => by
      simp [matrix_det_deriv_eq_lem_18, Finset.sum_apply, Pi.single_apply]
    have e2 : ∑ β ∈ S.coreArithmeticDef_324, r q β • Pi.single (S.log_eventually_lem_8 β) (1 : L) = f q := by
      rw [← e1]
      exact sum_nbij' S.log_eventually_lem_8 S.log_eventually_lem_8 hfe hfe (fun β h => (hf β h).2.2.1) (fun β h => (hf β h).2.2.1) fun β h => by
        rw [m β (hn β h), (matrix_linear_le_of_matrix_lem_2 β h).1 q u, ← m _ (hf β h).1]
    rw [← Submodule.smul_mem_iff _ (two_ne_zero (α := L)), two_smul]
    nth_rw 1 [← e1]
    rw [← e2, ← sum_add_distrib]
    refine sum_mem fun β h => ?_
    rw [← smul_add]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨β, h, by congr!⟩)
  · rintro _ ⟨β, h, rfl⟩
    obtain ⟨witt_subspace_eq_lem_336, u1, r1⟩ := one β h
    obtain ⟨core_arithmetic_exists_lem_182, core_arithmetic_eq_lem_20322, r2⟩ := one _ (hfe β h)
    obtain ⟨matrix_linear_ne_zero_lem_334, wittMvpolyPolyDef_84, matrix_linear_le_lem_238⟩ := (matrix_linear_le_of_matrix_lem_2 β h).2
    have ne := (hf β h).2.1
    have sp : ∀ γ A B : S.CoreArithmeticNs3758, B ≠ A →
        (if γ = A ∨ γ = B then (1 : L) else 0) = (if γ = A then 1 else 0) + if γ = B then 1 else 0 := by
      intro γ A B h
      by_cases h1 : γ = A
      · simp [h1, h.symm]
      · simp [h1]
    refine ⟨witt_subspace_eq_lem_336 + core_arithmetic_exists_lem_182 + matrix_linear_ne_zero_lem_334, (sec _).2 ⟨add_mem (add_mem u1 core_arithmetic_eq_lem_20322) wittMvpolyPolyDef_84, fun γ hγ => ?_⟩, funext fun γ => ?_⟩
    · have h' := S.artin_galois_ne_zero_lem_92.2 hγ
      have matrix_linear_eq_lem_2540 : ∀ A, S.matrix_linear_eq_lem_3368 γ = A ↔ γ = S.matrix_linear_eq_lem_3368 A := fun A => S.inj_eq_lem_218.eq_iff
      simp only [map_add, Pi.add_apply, r1 _ hγ, r2 _ hγ, matrix_linear_le_lem_238 _ hγ, r1 _ h', r2 _ h', matrix_linear_le_lem_238 _ h', matrix_linear_eq_lem_2540, S.prop_fld_1118,
        sp _ _ _ ne, sp _ _ _ (S.inj_bij_eq_lem_2.ne ne)]
      ring
    · rw [matrix_det_deriv_eq_lem_18]
      split_ifs with hγ
      · have matrix_linear_le_lem_2040 : γ ≠ S.matrix_linear_eq_lem_3368 β := fun e => (h_step_hyp_22738 val_fld_652 β (hn β h)).1.1 h (e ▸ hγ)
        have polynomial_rings_le_lem_1078 : γ ≠ S.matrix_linear_eq_lem_3368 (S.log_eventually_lem_8 β) := fun e => (h_step_hyp_22738 val_fld_652 _ (hf β h).1).1.1 (hfe β h) (e ▸ hγ)
        simp [r1 _ (hn _ hγ), r2 _ (hn _ hγ), matrix_linear_le_lem_238 _ (hn _ hγ), matrix_linear_le_lem_2040, polynomial_rings_le_lem_1078, Pi.single_apply]
        congr!
      · have matrix_linear_le_lem_2040 : γ ≠ β := fun e => hγ (e ▸ h)
        have polynomial_rings_le_lem_1078 : γ ≠ S.log_eventually_lem_8 β := fun e => hγ (e ▸ hfe β h)
        simp [matrix_linear_le_lem_2040, polynomial_rings_le_lem_1078]
  · have matrixLinearDef_936 := (val_fld_652.1 i).2 hi
    rw [MatrixLinearNs2202.d, SchemesCurvesNs8.witt_subspace_le_lem_1044, hC.val_fld_2456, matrixLinearDef_936] at hi
    rw [poly_tot_deg_mem_of_mvpoly_lem, Frame.R, hC.val_fld_1184 _ _ _ (by rw [SchemesCurvesNs8.witt_subspace_le_lem_1044, SchemesCurvesNs8.matrix_linear_le_lem_708, hC.val_fld_2456, matrixLinearDef_936]; omega),
      Submodule.map_bot]

end Arithmetic2.CoreArithmeticNs3662.CoreArithmeticNs2264
