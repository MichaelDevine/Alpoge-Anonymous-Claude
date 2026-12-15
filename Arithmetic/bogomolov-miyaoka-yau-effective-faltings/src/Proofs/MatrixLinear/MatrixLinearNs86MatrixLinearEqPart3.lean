import Proofs.CoreArithmetic.MatrixLinearNs86SumMem1014

namespace Arithmetic2.CoreArithmeticNs3662.MatrixLinearNs86

open scoped Classical NNReal

theorem MatrixLinearNs872.matrix_linear_eq_lem_11768 (cl : LinearRecurrenceNs64) (co : IsMatrixLinearIffPred34) (la : IsMatrixLinearExistsPred214) (lo : IsMatrixLinearExistsPred52) {k F : Type} [Field k]
    [Field F] [Algebra k F] [MatrixLinearNs232 k F] (X : Frame k F) {P : Place k F} {z z' f : F} (hz : P.nat_deg_exists_lem z = 1)
    (hz' : P.nat_deg_exists_lem z' = 1) (hf : P.suppSumProdDef 1 (f * X.D z)) : P.val (f * X.D z' / z') = P.mvpoly_poly_tot_deg_exists_lem z 1 (f * X.D z) := by
  have z0 : z ≠ 0 := fun h => by simp [h, P.artin_galois_eq_zero_lem_4] at hz
  have h_ne_zero_hyp_1868 : z' ≠ 0 := fun h => by simp [h, P.artin_galois_eq_zero_lem_4] at hz'
  obtain ⟨u, rfl⟩ : ∃ u, z' = z * u := ⟨z⁻¹ * z', by field_simp⟩
  have u0 : u ≠ 0 := right_ne_zero_of_mul h_ne_zero_hyp_1868
  have hu : P.nat_deg_exists_lem u = 0 := by
    have := cl.val_eq_lem_308 k F P z u z0 u0
    omega
  have h1 := (((lo k F X 0 _ ((la k F X).2.1 f).1).2 P z hz).1 0 (by simpa using hf) 1 _
    (P.core_arithmetic_eq_lem_11278 cl (Or.inr hu.ge))).1
  have h2 : P.suppSumProdDef 1 (f * X.D u * u⁻¹) := by simpa using P.matrix_linear_le_lem_176 cl.val_eq_lem_308 h1 (P.core_arithmetic_ne_zero_lem_790 cl u0 hu)
  have h3 : P.suppSumProdDef 0 (z ^ (-1 : ℤ) * (f * X.D z)) := by
    simpa using P.matrix_linear_le_lem_176 cl.val_eq_lem_308 (n := -1) (a := z⁻¹) (Or.inr (by rw [P.artin_galois_eq_lem_9850 cl.val_eq_lem_308 z0, hz])) hf
  have h4 : f * X.D (z * u) / (z * u) = z ^ (-1 : ℤ) * (f * X.D z) + f * X.D u * u⁻¹ := by
    simp only [Derivation.leibniz, smul_eq_mul, zpow_neg_one]
    field_simp
    ring
  rw [h4, P.artin_galois_mem_lem_22 cl.val_eq_lem_308 cl.artinGaloisDef_482 cl.val_fld_270 cl.val_fld_4816 h3 (P.sum_mem_lem_1812 zero_le_one h2),
    (P.matrix_linear_iff_lem_4 cl (P.sum_mem_lem_1812 zero_le_one h2)).2 h2, add_zero, (co k F X P z hz).2.2.2.2.2.2.1 _ h3,
    (co k F X P z hz).2.2.1]
  rfl

theorem sum_mem_lem_554 : IsMatrixLinearEqPred394 := by
  intro cl artin_galois_le_lem_818 polynomial_rings_eq_lem_4466 rr co la lo _ rc L Ω F _ _ _ _ _ _ t ht hg X b S M hM D hD
  refine ⟨2 + ∑ i, 2 * (S.d i).natAbs, fun N hN f hf hr => ?_⟩
  have hz : ∀ x ∈ D, x.nat_deg_exists_lem (cen M x) = 1 := fun x hx => (rc L Ω F t ht hg X b S M hM x (hD.2.1 x hx)).1
  have hE : ∀ x, (∑ x ∈ D, Finsupp.single x ((N : ℤ) - 1)) x ≠ 0 → M.sp x ∉ S.convexMeasureDef_14 := fun x hx => by
    rw [sum_mem_lem_34] at hx
    exact hD.2.1 x (by by_contra h; exact hx (if_neg h))
  have h3 : ∀ i, 0 < (-1 - 1) * S.d i + (M.push (∑ x ∈ D, Finsupp.single x ((N : ℤ) - 1)) i).deg_ne_lem := fun i => by
    obtain ⟨x, hx, hi⟩ := hD.2.2 i
    have e1 := Finset.single_le_sum (f := fun x => if (M.sp x).1 = i then (N : ℤ) - 1 else 0)
      (fun _ _ => by split_ifs <;> omega) hx
    have e2 := Finset.single_le_sum (f := fun i => 2 * (S.d i).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    rw [core_arithmetic_eq_lem_3516, sum_mem_lem_1368 D _ fun x => (M.sp x).1 = i]
    simp only [if_pos hi] at e1
    omega
  have h4 := Finset.sum_pos (fun i _ => h3 i) (Finset.univ_nonempty_iff.2 S.pos)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_ne_zero_lem_88, artin_galois_le_lem_818.degree L Ω F t ht X b S M hM.pre] at h4
  obtain ⟨w, hw, core_arithmetic_eq_lem_15176, hrf⟩ := (matrix_linear_eq_lem_78 cl artin_galois_le_lem_818 polynomial_rings_eq_lem_4466 rr ht hg hM (-1) _ ∅ hE (by simp) (by simp) (fun i _ => h3 i) h4).2 f
    (Submodule.subset_span ⟨fun i => (artin_galois_iff_lem_136 cl).2 fun P => by
      have h := (core_arithmetic_iff_lem_416 co (hf ⟨i, P⟩).1 _ _).2 (hf ⟨i, P⟩).2
      refine P.sum_mem_lem_1812 (le_of_eq ?_) h
      rw [Finsupp.add_apply, sum_mem_lem_1508 M hD.1 _ ⟨i, P⟩, Finsupp.smul_apply, (artin_galois_le_lem_818.skel L S).2.1]
      split_ifs with c1 c2 c2
      · obtain ⟨x, hx, e⟩ := Finset.mem_image.1 c2
        exact absurd c1 (e ▸ hD.2.1 x hx)
      all_goals simp, fun β hβ => by
      have key : ∀ γ ∈ S.convexMeasureDef_14, γ.2.val (f γ.1 * S.gen γ ^ (-1 : ℤ)) = IsCoreArithmeticLePred472 S f (coreArithmeticDef_2488 M) γ := fun γ hγ => by
        have h := (hf γ).2
        rw [if_neg fun c => by
          obtain ⟨x, hx, e⟩ := Finset.mem_image.1 c
          exact hD.2.1 x hx (e ▸ hγ), if_pos hγ] at h
        rw [MatrixLinearNs2202.gen, if_pos hγ, zpow_neg_one, inv_div, ← mul_div_assoc]
        exact MatrixLinearNs872.matrix_linear_eq_lem_11768 cl co la lo _ (hf γ).1 (γ.2.matrix_linear_exists_lem_1188 cl.val_fld_3306) h
      rw [key β hβ, key _ (S.artin_galois_ne_zero_lem_92.2 hβ), eq_neg_of_add_eq_zero_left (hr β hβ)]
      simp⟩)
  refine ⟨w, (sum_iff_lem_6 cl co hz w).2 hw, fun i => by simpa [ComplexAnalyticNs64.val_le_lem_110] using core_arithmetic_eq_lem_15176 i, ?_⟩
  rw [← hrf]
  funext i
  simp [coreArithmeticDef_2802, ComplexAnalyticNs64.norm_le_lem_972]

end Arithmetic2.CoreArithmeticNs3662.MatrixLinearNs86
