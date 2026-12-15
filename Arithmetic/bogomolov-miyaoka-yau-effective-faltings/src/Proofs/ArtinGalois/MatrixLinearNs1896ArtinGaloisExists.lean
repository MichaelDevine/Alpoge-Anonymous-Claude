import Proofs.ArtinGalois.MatrixLinearNs1896DegreeConvexMeasureEq
import Proofs.ArtinGalois.MatrixLinearNs1896ArtinGaloisPred58

noncomputable section

namespace Arithmetic2.Parshin.MatrixLinearNs1896

open Module CoreArithmeticNs3662 IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

section

variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] [MatrixLinearNs232 Ω F]

omit [MatrixLinearNs232 Ω F] in
theorem artin_galois_exists_lem_52 {ι : Type} [Fintype ι] (s : ι → F) (h : ∃ i, s i ≠ 0) (P : Place Ω F) :
    (∃ i, s i ≠ 0 ∧ P.nat_deg_exists_lem (s i) = low s P) ∧ ∀ i, s i ≠ 0 → low s P ≤ P.nat_deg_exists_lem (s i) := by
  have hfin : {n : ℤ | ∃ i, s i ≠ 0 ∧ P.nat_deg_exists_lem (s i) = n}.Finite :=
    (Set.finite_range fun i => P.nat_deg_exists_lem (s i)).subset fun n ⟨i, _, e⟩ => ⟨i, e⟩
  obtain ⟨i, hi⟩ := h
  have coeff_ne_zero_of_val_lem : {n : ℤ | ∃ i, s i ≠ 0 ∧ P.nat_deg_exists_lem (s i) = n}.Nonempty := ⟨_, i, hi, rfl⟩
  refine ⟨Int.csInf_mem coeff_ne_zero_of_val_lem hfin.bddBelow, fun j hj => ?_⟩
  exact csInf_le hfin.bddBelow ⟨j, hj, rfl⟩

theorem artin_galois_eq_lem_6648 (hC : LinearRecurrenceNs64) {ι : Type} [Fintype ι] (s : ι → F) (h : ∃ i, s i ≠ 0)
    (P : Place Ω F) : matrix_eq_of_mvpoly_poly_lem_14 Ω s P = -low s P := by
  unfold matrix_eq_of_mvpoly_poly_lem_14
  apply SchemesCurvesNs8.matrix_linear_eq_of_supp_lem_20
  have hsub : (Function.support fun P : Place Ω F => -low s P) ⊆
      ⋃ i : {i // s i ≠ 0}, {P : Place Ω F | P.nat_deg_exists_lem (s i) ≠ 0} := by
    intro Q hQ
    rw [Function.mem_support] at hQ
    obtain ⟨⟨i, hi, e⟩, -⟩ := artin_galois_exists_lem_52 s h Q
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
    refine ⟨⟨i, hi⟩, ?_⟩
    rw [e]
    intro h0
    apply hQ
    simp [h0]
  exact (Set.finite_iUnion fun i => hC.val_fld_6160 Ω F _ i.2).subset hsub

omit [MatrixLinearNs232 Ω F] in
theorem artin_galois_le_lem_2504 {D : SchemesCurvesNs8 Ω F} (h : ∀ P, 0 ≤ D P) : 0 ≤ D.deg_ne_lem :=
  Finsupp.sum_nonneg fun P _ => h P

omit [MatrixLinearNs232 Ω F] in
theorem artin_galois_lt_lem_34 {D : SchemesCurvesNs8 Ω F} (h : ∀ P, 0 ≤ D P) {P : Place Ω F} (hP : 0 < D P) :
    0 < D.deg_ne_lem := by
  have hm : P ∈ D.support := Finsupp.mem_support_iff.mpr hP.ne'
  have := Finset.single_le_sum (f := fun Q => D Q) (fun Q _ => h Q) hm
  have e : D.deg_ne_lem = ∑ Q ∈ D.support, D Q := rfl
  omega

theorem artin_galois_exists_lem_562 (hC : LinearRecurrenceNs64) (S : Finset F) (hS : ArtinGaloisMemNs S) :
    (∀ s ∈ S, s ∈ matrixDef_200 Ω (val_iff_lem_160 Ω S)) ∧ 0 ≤ (val_iff_lem_160 Ω S).deg_ne_lem ∧ ∀ P : Place Ω F,
      val_iff_lem_160 Ω S P = -low (fun s : S => (s : F)) P ∧ ∃ s ∈ S, s ≠ 0 ∧ P.nat_deg_exists_lem s = -val_iff_lem_160 Ω S P := by
  obtain ⟨s0, hs0, h_ne_zero_hyp_1960⟩ := hS
  have hex : ∃ i : S, (fun s : S => (s : F)) i ≠ 0 := ⟨⟨s0, hs0⟩, h_ne_zero_hyp_1960⟩
  have h_step_hyp_42908 : ∀ P, val_iff_lem_160 Ω S P = -low (fun s : S => (s : F)) P := fun P => artin_galois_eq_lem_6648 hC _ hex P
  refine ⟨fun s hs => ?_, ?_, fun P => ⟨h_step_hyp_42908 P, ?_⟩⟩
  · rw [hC.val_fld_2362 Ω F]
    intro P
    by_cases h0 : s = 0
    · exact Or.inl h0
    · right
      rw [h_step_hyp_42908, neg_neg]
      exact (artin_galois_exists_lem_52 _ hex P).2 ⟨s, hs⟩ h0
  · have hle : ∀ P, 0 ≤ (val_iff_lem_160 Ω S + core_arithmetic_eq_lem_300 Ω s0) P := by
      intro P
      rw [Finsupp.add_apply, h_step_hyp_42908, supp_eq_lem hC.val_fld_6160 h_ne_zero_hyp_1960]
      have := (artin_galois_exists_lem_52 _ hex P).2 ⟨s0, hs0⟩ h_ne_zero_hyp_1960
      simp only at this
      omega
    have := artin_galois_le_lem_2504 hle
    rwa [SchemesCurvesNs8.witt_subspace_le_lem_1044, hC.val_fld_6542 Ω F s0 h_ne_zero_hyp_1960, add_zero] at this
  · obtain ⟨i, hi, e⟩ := (artin_galois_exists_lem_52 _ hex P).1
    exact ⟨i, i.2, hi, by rw [h_step_hyp_42908, neg_neg]; exact e⟩

theorem artin_galois_iff_lem_568 (hC : LinearRecurrenceNs64) (a : F) (E : SchemesCurvesNs8 Ω F) (ha : a ≠ 0) (φ : F) :
    a * φ ∈ matrixDef_200 Ω (E - core_arithmetic_eq_lem_300 Ω a) ↔ φ ∈ matrixDef_200 Ω E := by
  rw [hC.val_fld_2362 Ω F, hC.val_fld_2362 Ω F]
  refine forall_congr' fun P => ?_
  rw [Finsupp.sub_apply, supp_eq_lem hC.val_fld_6160 ha]
  by_cases hφ : φ = 0
  · simp [hφ, Place.suppSumProdDef]
  rw [P.matrix_linear_iff_lem_570 (mul_ne_zero ha hφ), P.matrix_linear_iff_lem_570 hφ, hC.val_eq_lem_308 Ω F P a φ ha hφ]
  omega

theorem artin_galois_lt_lem_50 (hC : LinearRecurrenceNs64) (u : F) (hu : PolynomialRingsNs910 Ω [u]) :
    0 < (val_iff_lem_160 Ω ({1, u} : Finset F)).deg_ne_lem := by
  have hnc : ∀ c : Ω, u ≠ algebraMap Ω F c := hu u (by simp)
  have hu0 : u ≠ 0 := by simpa using hnc 0
  obtain ⟨P, hP⟩ : ∃ P : Place Ω F, ¬P.suppSumProdDef 0 u := by
    by_contra h
    simp only [not_exists, not_not] at h
    obtain ⟨c, hc⟩ := hC.val_fld_4084 Ω F u h
    exact hnc c hc
  rw [P.matrix_linear_iff_lem_570 hu0] at hP
  have hm := (artin_galois_exists_lem_562 (Ω := Ω) hC ({1, u} : Finset F) (artin_galois_eq_lem_5944 u)).1
  have h1 : ∀ Q : Place Ω F, 0 ≤ val_iff_lem_160 Ω ({1, u} : Finset F) Q := by
    intro Q
    have := (hC.val_fld_2362 Ω F _ 1).mp (hm 1 (by simp)) Q
    rw [Q.matrix_linear_iff_lem_570 one_ne_zero, Q.artin_galois_eq_zero_lem_10 hC.val_eq_lem_308] at this
    omega
  have h2 := (hC.val_fld_2362 Ω F _ u).mp (hm u (by simp)) P
  rw [P.matrix_linear_iff_lem_570 hu0] at h2
  exact artin_galois_lt_lem_34 h1 (P := P) (by omega)

theorem abs_exists_lem_294 (hC : LinearRecurrenceNs64) (u : F) (hu : PolynomialRingsNs910 Ω [u]) :
    {c : Ω | ∃ P : Place Ω F, 2 ≤ P.nat_deg_exists_lem (u - algebraMap Ω F c)}.Finite := by
  have hnc : ∀ c : Ω, u ≠ algebraMap Ω F c := hu u (by simp)
  obtain ⟨D, hD⟩ := hC.val_fld_2444 Ω F u hnc
  let Φ : Frame Ω F := ⟨u, D, hD⟩
  refine ((Φ.K.support.finite_toSet).image fun P => P.val u).subset ?_
  rintro c ⟨P, hP⟩
  have coeff_ne_zero_of_val_lem : u - algebraMap Ω F c ≠ 0 := sub_ne_zero.mpr (hnc c)
  have hg : P.suppSumProdDef 1 (u - algebraMap Ω F c) := (P.matrix_linear_iff_lem_570 coeff_ne_zero_of_val_lem).mpr (by omega)
  refine ⟨P, ?_, P.matrix_linear_eq_lem_226 hC.val_eq_lem_308 hC.artinGaloisDef_482 hC.val_fld_270 hC.val_fld_4816 hg⟩
  have hz := P.matrix_linear_exists_lem_1188 hC.val_fld_3306
  have h_step_hyp_21172 := P.matrix_linear_ne_zero_lem_230 hC.val_fld_3306
  obtain ⟨hDz, hK⟩ := Φ.matrix_linear_ne_zero_lem_864 hC.val_fld_270 hC.val_fld_2444 hC.val_fld_2134 hC.val_fld_2682 P hz
  set z := P.polynomial_rings_exists_lem_18 with h_step_hyp_5108
  have h_step_hyp_27910 : D z ≠ 0 := hDz
  have hK' : Φ.K P = -(P.nat_deg_exists_lem (D z)) := hK
  let a : Derivation ℤ F F := (D z)⁻¹ • D.restrictScalars ℤ
  have ha : ∀ f, a f = (D z)⁻¹ * D f := fun f => by
    simp only [a, Derivation.smul_apply, Derivation.restrictScalars_apply, smul_eq_mul]
  set h := (u - algebraMap Ω F c) / z with hh
  have hgh : u - algebraMap Ω F c = z * h := by rw [hh, mul_div_cancel₀ _ h_step_hyp_21172]
  have infPlaceFinPlaceDiscrDef : h ≠ 0 := div_ne_zero coeff_ne_zero_of_val_lem h_step_hyp_21172
  have h_le_hyp_1424 : 1 ≤ P.nat_deg_exists_lem h := by
    rw [hh, P.sum_prod_ne_zero_lem_10 hC.val_eq_lem_308 coeff_ne_zero_of_val_lem h_step_hyp_21172, hz]
    omega
  have h_step_hyp_11556 : h ∈ P.R := (hC.val_fld_892 Ω F P h).mpr ((P.matrix_linear_iff_lem_570 infPlaceFinPlaceDiscrDef).mpr (by omega))
  have key := (hC.val_fld_568 Ω F P z a 0 hz (fun c' => by simp [ha])).1.mpr
    (by rw [ha, inv_mul_cancel₀ h_step_hyp_27910]; exact P.R.one_mem) h h_step_hyp_11556
  have h_mem_hyp_2864 : P.suppSumProdDef 0 (a h) := (hC.val_fld_892 Ω F P _).mp key
  have h_le_hyp_8424 : a (u - algebraMap Ω F c) = (D z)⁻¹ := by
    rw [ha, map_sub, D.map_algebraMap, hD, sub_zero, mul_one]
  have h_step_hyp_55586 : a (u - algebraMap Ω F c) = z * a h + h * 1 := by
    rw [hgh, Derivation.leibniz, ha z, inv_mul_cancel₀ h_step_hyp_27910, smul_eq_mul, smul_eq_mul]
  have IsSumExistsPred28 : P.suppSumProdDef 1 ((D z)⁻¹) := by
    rw [← h_le_hyp_8424, h_step_hyp_55586]
    refine hC.artinGaloisDef_482 Ω F P 1 _ _ ?_ ?_
    · simpa using P.matrix_linear_le_lem_176 hC.val_eq_lem_308 ((P.matrix_linear_iff_lem_570 h_step_hyp_21172).mpr hz.ge) h_mem_hyp_2864
    · rw [mul_one]
      exact (P.matrix_linear_iff_lem_570 infPlaceFinPlaceDiscrDef).mpr h_le_hyp_1424
  rw [P.matrix_linear_iff_lem_570 (inv_ne_zero h_step_hyp_27910), P.artin_galois_eq_lem_9850 hC.val_eq_lem_308 h_step_hyp_27910] at IsSumExistsPred28
  rw [Finset.mem_coe, Finsupp.mem_support_iff, hK']
  omega

end

theorem artin_galois_eq_lem_1588 : IsCoreArithmeticEqPred1910 := by
  intro hB Ω F _ _ _ _
  exact ⟨fun S hS => artin_galois_exists_lem_562 hB.1 S hS, fun a E ha φ => artin_galois_iff_lem_568 hB.1 a E ha φ,
    fun u hu => ⟨abs_exists_lem_294 hB.1 u hu, artin_galois_lt_lem_50 hB.1 u hu⟩⟩

end Arithmetic2.Parshin.MatrixLinearNs1896
