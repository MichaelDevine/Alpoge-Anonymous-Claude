import Proofs.ArtinGalois.CoreArithmeticNs3662SubmoduleStruct8
import Proofs.MatrixLinear.CoreArithmeticNs3662LocalMatrixLinearEqPart2

namespace Arithmetic2.CoreArithmeticNs3662.MatrixLinearLocalNs4

open IntermediateField Module
open scoped NNReal

section Local

variable {Ω V : Type} [Field Ω] [AddCommGroup V] [Module Ω V]

theorem sum_eq_of_matrix_lem_72 {r s : ℕ} {e : Fin r → V} {u : Fin s → V} {c : Matrix (Fin r) (Fin s) Ω}
    (hc : ∀ i, e i = ∑ j, c i j • u j) (a : Fin r → Ω) :
    ∑ i, a i • e i = ∑ j, (∑ i, a i * c i j) • u j := by
  simp_rw [hc, Finset.smul_sum, smul_smul, Finset.sum_smul]
  exact Finset.sum_comm

theorem sum_eq_of_matrix_lem_106 {r s q : ℕ} {e : Fin r → V} {f : Fin s → V} {u : Fin q → V}
    {M : Matrix (Fin r) (Fin s) Ω} {Q : Matrix (Fin s) (Fin q) Ω}
    (hM : ∀ i, e i = ∑ j, M i j • f j) (hQ : ∀ j, f j = ∑ k, Q j k • u k) (i : Fin r) :
    e i = ∑ k, (M * Q) i k • u k := by
  rw [hM i, sum_eq_of_matrix_lem_72 hQ]
  simp [Matrix.mul_apply]

theorem lin_indep_matrix_sum_eq_lem {r : ℕ} (e : Fin r → V) (i : Fin r) : ∑ j, (1 : Matrix (Fin r) (Fin r) Ω) i j • e j = e i := by
  simp [Matrix.one_apply]

theorem matrix_linear_eq_of_lin_indep_matrix_lem_2 {r s : ℕ} {e : Fin r → V} (he : LinearIndependent Ω e)
    {A B : Matrix (Fin s) (Fin r) Ω} (h : ∀ i, ∑ j, A i j • e j = ∑ j, B i j • e j) : A = B := by
  ext i j
  have h0 := Fintype.linearIndependent_iff.mp he (fun k => A i k - B i k)
    (by simp [sub_smul, Finset.sum_sub_distrib, h i])
  exact sub_eq_zero.mp (h0 j)

theorem matrix_sum_eq_of_submodule_lem_2 {r s : ℕ} {e : Fin r → V} {u : Fin s → V}
    (h : ∀ i, e i ∈ Submodule.span Ω (Set.range u)) :
    ∃ c : Matrix (Fin r) (Fin s) Ω, ∀ i, e i = ∑ j, c i j • u j := by
  choose c hc using fun i => (Submodule.mem_span_range_iff_exists_fun Ω).mp (h i)
  exact ⟨c, fun i => (hc i).symm⟩

theorem det_ne_zero_of_fin_place_matrix_lem {r : ℕ} {e f : Fin r → V} (he : LinearIndependent Ω e) {M : Matrix (Fin r) (Fin r) Ω}
    (hM : ∀ i, e i = ∑ j, M i j • f j) (hf : ∀ i, f i ∈ Submodule.span Ω (Set.range e)) : M.det ≠ 0 := by
  obtain ⟨M', hM'⟩ := matrix_sum_eq_of_submodule_lem_2 hf
  have h1 : M * M' = 1 := matrix_linear_eq_of_lin_indep_matrix_lem_2 he fun i => by rw [← sum_eq_of_matrix_lem_106 hM hM' i, lin_indep_matrix_sum_eq_lem]
  intro h0
  have h2 := congrArg Matrix.det h1
  rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at h2
  exact zero_ne_one h2

theorem matrix_linear_prop_of_matrix_sum_lem_18 {b : Valuation Ω ℝ≥0} {ν : V → ℝ≥0} {r s : ℕ} {e : Fin r → V} {u : Fin s → V}
    (hu : MatrixLinearNs1310 b ν u) {c : Matrix (Fin r) (Fin s) Ω} {d : Matrix (Fin s) (Fin r) Ω}
    (hc : ∀ i, e i = ∑ j, c i j • u j) (hcd : c * d = 1) (hcb : ∀ i j, b (c i j) ≤ 1)
    (hdb : ∀ i j, b (d i j) ≤ 1) : MatrixLinearNs1310 b ν e := by
  intro a
  rw [sum_eq_of_matrix_lem_72 hc a, hu]
  apply le_antisymm
  · refine Finset.sup_le fun j _ => b.map_sum_le fun i _ => ?_
    rw [map_mul]
    calc b (a i) * b (c i j) ≤ b (a i) * 1 := by gcongr; exact hcb i j
      _ = b (a i) := mul_one _
      _ ≤ _ := Finset.le_sup (f := fun i => b (a i)) (Finset.mem_univ i)
  · refine Finset.sup_le fun k _ => ?_
    have hk : a k = ∑ j, (∑ i, a i * c i j) * d j k := by
      have h1 : ∑ j, (∑ i, a i * c i j) * d j k = ∑ i, a i * (c * d) i k := by
        simp_rw [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
        exact Finset.sum_comm
      rw [h1, hcd]
      simp [Matrix.one_apply]
    rw [hk]
    refine b.map_sum_le fun j _ => ?_
    rw [map_mul]
    calc b (∑ i, a i * c i j) * b (d j k) ≤ b (∑ i, a i * c i j) * 1 := by gcongr; exact hdb j k
      _ = b (∑ i, a i * c i j) := mul_one _
      _ ≤ _ := Finset.le_sup (f := fun j => b (∑ i, a i * c i j)) (Finset.mem_univ j)

end Local

section IsPrimeSpectrumIdealNormIdealExistsPred50

variable {L Ω V : Type} [Field L] [Field Ω] [Algebra L Ω] [AddCommGroup V] [Module Ω V] {t : Ω}

theorem matrix_linear_eq_zero_lem_1272 (x : Ω) : WittSubspaceNs266 (L := L) (t := t) fun b => b.1 x ≤ 1 := by
  by_cases hx : x = 0
  · exact ⟨1, one_ne_zero, fun b _ => by simp [hx]⟩
  · exact ⟨x, hx, fun _ hb => hb.le⟩

theorem matrix_linear_eq_lem_8412 (hB : ∀ p q : ArtinGaloisDefsNs6 L t → Prop, WittSubspaceNs266 p → WittSubspaceNs266 q → WittSubspaceNs266 fun b => p b ∧ q b)
    {ι : Type} [Fintype ι] (p : ι → ArtinGaloisDefsNs6 L t → Prop) (h : ∀ i, WittSubspaceNs266 (p i)) :
    WittSubspaceNs266 fun b => ∀ i, p i b := by
  classical
  have key : ∀ s : Finset ι, WittSubspaceNs266 fun b => ∀ i ∈ s, p i b := by
    intro s
    refine Finset.induction_on s ⟨1, one_ne_zero, fun _ _ i hi => by simp at hi⟩ fun a s _ ih => ?_
    obtain ⟨x, hx, hp⟩ := hB _ _ (h a) ih
    refine ⟨x, hx, fun b hb i hi => ?_⟩
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact (hp b hb).1
    · exact (hp b hb).2 i hi
  obtain ⟨x, hx, hp⟩ := key Finset.univ
  exact ⟨x, hx, fun b hb i => hp b hb i (Finset.mem_univ i)⟩

theorem matrix_linear_eq_lem_13520 {N : CoreArithmeticNs172 L t} {ν : ArtinGaloisDefsNs6 L t → V → ℝ≥0} {r : ℕ} {e : Fin r → V}
    (hr : WittSubspaceNs60 N ν e) (γ : Ω ≃ₐ[N.1] Ω) {b b' : ArtinGaloisDefsNs6 L t} (hm : b.ConvexMeasureNs1152 γ b') :
    convex_measure_eq_lem_7024 Ω (ν b') e = convex_measure_eq_lem_7024 Ω (ν b) e := by
  let σ : Matrix.SpecialLinearGroup (Fin r) Ω ≃ Matrix.SpecialLinearGroup (Fin r) Ω :=
    { toFun := Matrix.SpecialLinearGroup.map (γ.toRingEquiv : Ω →+* Ω)
      invFun := Matrix.SpecialLinearGroup.map (γ.symm.toRingEquiv : Ω →+* Ω)
      left_inv := fun g => by ext; simp
      right_inv := fun g => by ext; simp }
  let F : Matrix.SpecialLinearGroup (Fin r) Ω → ℝ≥0 := fun g => ∏ i, ν b (∑ j, g.1 i j • e j)
  calc convex_measure_eq_lem_7024 Ω (ν b') e = ⨅ g, F (σ g) := by
        unfold convex_measure_eq_lem_7024
        congr 1
        funext g
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [hr γ b b' hm (fun j => g.1 i j)]
        rfl
    _ = convex_measure_eq_lem_7024 Ω (ν b) e := σ.iInf_comp

theorem matrix_linear_prop_of_matrix_sum_lem_10 {N N' : CoreArithmeticNs172 L t} (hle : N.1 ≤ N'.1) {ν : ArtinGaloisDefsNs6 L t → V → ℝ≥0} {r s : ℕ}
    {e : Fin r → V} {u : Fin s → V} (hu : WittSubspaceNs60 N ν u) {c : Matrix (Fin r) (Fin s) Ω}
    (hc : ∀ i, e i = ∑ j, c i j • u j) (h_le_hyp_2026 : ∀ i j, c i j ∈ N'.1) : WittSubspaceNs60 N' ν e := by
  intro γ b b' hm a
  let γ₀ : Ω ≃ₐ[N.1] Ω := { γ.toRingEquiv with commutes' := fun x => γ.commutes ⟨x.1, hle x.2⟩ }
  have hfix : ∀ i j, γ (c i j) = c i j := fun i j => γ.commutes ⟨c i j, h_le_hyp_2026 i j⟩
  rw [sum_eq_of_matrix_lem_72 hc, sum_eq_of_matrix_lem_72 hc, hu γ₀ b b' hm]
  congr 2
  funext j
  congr 1
  show γ (∑ i, a i * c i j) = _
  simp [map_sum, map_mul, hfix]

theorem matrix_linear_exists_of_lin_indep_lem_12 (hN : ∀ b : Valuation Ω ℝ≥0, IsContCompactNormExistsPred Ω V V b) (hM : ArtinGaloisStruct332 L t)
    {ν : ArtinGaloisDefsNs6 L t → V → ℝ≥0} {r : ℕ} {e : Fin r → V} (hA : MatrixLinearLocalNs ν (.span Ω (Set.range e)))
    (he : LinearIndependent Ω e) :
    (∃ N, WittSubspaceNs60 N ν e) ∧ (WittSubspaceNs266 fun b => MatrixLinearNs1310 b.1 (ν b) e) ∧ ConvexMeasureNs18 fun b => matrixLinearDef_900 (convex_measure_eq_lem_7024 Ω (ν b) e) := by
  classical
  obtain ⟨-, N, s, u, hs, hr, ha⟩ := hA
  obtain ⟨c, hc⟩ := matrix_sum_eq_of_submodule_lem_2 (u := u) fun i => by rw [hs]; exact Submodule.subset_span ⟨i, rfl⟩
  obtain ⟨d, hd⟩ := matrix_sum_eq_of_submodule_lem_2 (u := e) fun j => by rw [← hs]; exact Submodule.subset_span ⟨j, rfl⟩
  have hcd : c * d = 1 := matrix_linear_eq_of_lin_indep_matrix_lem_2 he fun i => by rw [← sum_eq_of_matrix_lem_106 hc hd i, lin_indep_matrix_sum_eq_lem]
  obtain ⟨N', hle, core_arithmetic_prop_lem_2620, -⟩ := hM.level N (Finset.univ.image fun p : Fin r × Fin s => c p.1 p.2)
  have h_le_hyp_2026 : ∀ i j, c i j ∈ N'.1 := fun i j => core_arithmetic_prop_lem_2620 _ (Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, rfl⟩)
  have hR : WittSubspaceNs60 N' ν e := matrix_linear_prop_of_matrix_sum_lem_10 hle hr hc h_le_hyp_2026
  have h_step_hyp_2712 : WittSubspaceNs266 fun b => MatrixLinearNs1310 b.1 (ν b) e := by
    have h1 := matrix_linear_eq_lem_8412 hM.both (fun p : Fin r × Fin s => fun b => b.1 (c p.1 p.2) ≤ 1)
      fun p => matrix_linear_eq_zero_lem_1272 _
    have h2 := matrix_linear_eq_lem_8412 hM.both (fun p : Fin s × Fin r => fun b => b.1 (d p.1 p.2) ≤ 1)
      fun p => matrix_linear_eq_zero_lem_1272 _
    obtain ⟨x, hx, hp⟩ := hM.both _ _ ha (hM.both _ _ h1 h2)
    refine ⟨x, hx, fun b hb => ?_⟩
    obtain ⟨hu, hc1, core_arithmetic_eq_lem_3242⟩ := hp b hb
    exact matrix_linear_prop_of_matrix_sum_lem_18 hu hc hcd (fun i j => hc1 (i, j)) fun i j => core_arithmetic_eq_lem_3242 (i, j)
  refine ⟨⟨N', hR⟩, h_step_hyp_2712, ⟨N', fun b b' h_step_hyp_50286 => ?_⟩, ?_⟩
  · obtain ⟨γ, hm⟩ := hM.conj N' b b' h_step_hyp_50286
    show matrixLinearDef_900 (convex_measure_eq_lem_7024 Ω (ν b) e) = matrixLinearDef_900 (convex_measure_eq_lem_7024 Ω (ν b') e)
    rw [matrix_linear_eq_lem_13520 hR γ hm]
  · obtain ⟨x, hx, hp⟩ := h_step_hyp_2712
    refine ⟨x, hx, fun b hb => ?_⟩
    show matrixLinearDef_900 (convex_measure_eq_lem_7024 Ω (ν b) e) = 0
    have h1 := (hN b.1).matrix_prod_eq_lem_10 (ν b) r e 1 (hp b hb)
    rw [show (fun i => ∑ j, (1 : Matrix (Fin r) (Fin r) Ω) i j • e j) = e from funext (lin_indep_matrix_sum_eq_lem e)] at h1
    rw [h1, Matrix.det_one, map_one, matrix_linear_eq_zero_lem_146]

theorem matrix_linear_eq_of_lin_indep_submodule_lem_4 (hN : ∀ b : Valuation Ω ℝ≥0, IsContCompactNormExistsPred Ω V V b) {ν : ArtinGaloisDefsNs6 L t → V → ℝ≥0}
    {W : Submodule Ω V} (hl : ∀ b : ArtinGaloisDefsNs6 L t, AbelianHeightsNs22 b.1 (ν b) W) {r s : ℕ} {e : Fin r → V} {f : Fin s → V}
    (he : LinearIndependent Ω e) (hf : LinearIndependent Ω f) (artin_galois_eq_lem_7136 : Submodule.span Ω (Set.range e) = W)
    (polynomial_rings_eq_of_mvpoly_poly_lem_1140 : Submodule.span Ω (Set.range f) = W) :
    ∃ x : Ω, x ≠ 0 ∧ ∀ b : ArtinGaloisDefsNs6 L t, matrixLinearDef_900 (convex_measure_eq_lem_7024 Ω (ν b) e) = matrixLinearDef_900 (b.1 x) + matrixLinearDef_900 (convex_measure_eq_lem_7024 Ω (ν b) f) := by
  have hrs : s = r := by
    have h1 := finrank_span_eq_card he
    have h2 := finrank_span_eq_card hf
    rw [artin_galois_eq_lem_7136] at h1
    rw [polynomial_rings_eq_of_mvpoly_poly_lem_1140] at h2
    simpa using h2.symm.trans h1
  subst hrs
  have hfe : ∀ i, f i ∈ Submodule.span Ω (Set.range e) := fun i => by
    rw [artin_galois_eq_lem_7136, ← polynomial_rings_eq_of_mvpoly_poly_lem_1140]; exact Submodule.subset_span ⟨i, rfl⟩
  obtain ⟨M, hM⟩ := matrix_sum_eq_of_submodule_lem_2 (u := f) fun i => by rw [polynomial_rings_eq_of_mvpoly_poly_lem_1140, ← artin_galois_eq_lem_7136]; exact Submodule.subset_span ⟨i, rfl⟩
  refine ⟨M.det, det_ne_zero_of_fin_place_matrix_lem he hM hfe, fun b => ?_⟩
  obtain ⟨q, u, artin_galois_eq_lem_9628, hu⟩ := hl b
  have hq : q = s := by
    have h1 := finrank_span_eq_card hf
    rw [polynomial_rings_eq_of_mvpoly_poly_lem_1140, AbelianHeightsNs22.finrank_matrix_eq_lem hu artin_galois_eq_lem_9628] at h1
    simpa using h1
  subst hq
  obtain ⟨Q, hQ⟩ := matrix_sum_eq_of_submodule_lem_2 (u := u) fun i => by rw [artin_galois_eq_lem_9628, ← polynomial_rings_eq_of_mvpoly_poly_lem_1140]; exact Submodule.subset_span ⟨i, rfl⟩
  have h_ne_zero_hyp_604 : Q.det ≠ 0 := det_ne_zero_of_fin_place_matrix_lem hf hQ fun i => by
    rw [polynomial_rings_eq_of_mvpoly_poly_lem_1140, ← artin_galois_eq_lem_9628]; exact Submodule.subset_span ⟨i, rfl⟩
  have h1 := (hN b.1).matrix_prod_eq_lem_10 (ν b) _ u (M * Q) hu
  have h2 := (hN b.1).matrix_prod_eq_lem_10 (ν b) _ u Q hu
  rw [← funext (sum_eq_of_matrix_lem_106 hM hQ)] at h1
  rw [← funext hQ] at h2
  rw [h1, h2, Matrix.det_mul, map_mul, artin_galois_le_lem_1172 ((b.1.ne_zero_iff).mpr (det_ne_zero_of_fin_place_matrix_lem he hM hfe))
    ((b.1.ne_zero_iff).mpr h_ne_zero_hyp_604)]

end IsPrimeSpectrumIdealNormIdealExistsPred50

end Arithmetic2.CoreArithmeticNs3662.MatrixLinearLocalNs4

namespace Arithmetic2.CoreArithmeticNs3662

open Module
open scoped NNReal

theorem matrix_linear_eq_lem_1648 : IsArtinGaloisEqPred994 := by
  intro hN hM _ L Ω _ _ _ t hb V V' V'' _ _ _ _ _ _ ν r e hA he
  have h_step_hyp_50254 : ∀ b : Valuation Ω ℝ≥0, IsContCompactNormExistsPred Ω V V b := hN Ω V V
  have hML := hM L Ω t hb
  have hfin : FiniteDimensional Ω (Submodule.span Ω (Set.range e)) :=
    FiniteDimensional.span_of_finite Ω (Set.finite_range e)
  obtain ⟨hi, mvpoly_poly_submodule_exists_lem_6⟩ := lin_indep_submodule_eq_lem_10 (Submodule.span Ω (Set.range e))
  obtain ⟨h_step_hyp_58844, h_step_hyp_15296, h_sum_hyp_216⟩ := MatrixLinearLocalNs4.matrix_linear_exists_of_lin_indep_lem_12 h_step_hyp_50254 hML hA he
  obtain ⟨-, -, h_finite_hyp_88⟩ := MatrixLinearLocalNs4.matrix_linear_exists_of_lin_indep_lem_12 h_step_hyp_50254 hML (mvpoly_poly_submodule_exists_lem_6 ▸ hA) hi
  obtain ⟨x, hx, hxe⟩ := MatrixLinearLocalNs4.matrix_linear_eq_of_lin_indep_submodule_lem_4 h_step_hyp_50254 hA.1 he hi rfl mvpoly_poly_submodule_exists_lem_6
  have hp := hML.product x hx
  have h_eq_hyp_9734 : (fun b => matrixLinearDef_900 (convex_measure_eq_lem_7024 Ω (ν b) e)) =
      (fun b : ArtinGaloisDefsNs6 L t => matrixLinearDef_900 (b.1 x)) + fun b => matrixLinearDef_900 (convex_measure_eq_lem_7024 Ω (ν b) (ArtinGaloisStruct12 (Submodule.span Ω (Set.range e)))) :=
    funext hxe
  refine ⟨h_sum_hyp_216, ?_, h_step_hyp_58844, h_step_hyp_15296⟩
  unfold submoduleDef_78
  rw [h_eq_hyp_9734, hML.val_fld_2324.add _ _ hp.1 h_finite_hyp_88, hp.2, zero_add]

end Arithmetic2.CoreArithmeticNs3662
