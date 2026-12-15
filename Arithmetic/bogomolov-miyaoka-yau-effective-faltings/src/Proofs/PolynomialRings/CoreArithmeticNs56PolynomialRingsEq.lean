import Proofs.MatrixLinear.MilnorWoodAbsEventuallyPred14

noncomputable section

open Set Topology

namespace Arithmetic2.MilnorWood.CoreArithmeticNs56
open Hyperbolic (Space2 matrixNormSumDef)

section h_step_hyp_11114
variable {X E E' S I I' : Type*} [TopologicalSpace X] [TopologicalSpace E] [TopologicalSpace E']
  [TopologicalSpace S] [TopologicalSpace I] [TopologicalSpace I']

private theorem polynomial_rings_eq_of_cont_lem_2 {q : E → S} {y : X → S} (hy : Continuous y) {x : X}
    (h : IsEvenlyCovered q (y x) I) :
    IsEvenlyCovered (fun z : {z : X × E // y z.1 = q z.2} => z.1.1) x I := by
  obtain ⟨hI, U, hxU, hU, h_mem_hyp_3974, H, hH⟩ := h
  have hmem : ∀ z : (fun z : {z : X × E // y z.1 = q z.2} => z.1.1) ⁻¹' (y ⁻¹' U), z.1.1.2 ∈ q ⁻¹' U :=
    fun z => by
      have h1 : y z.1.1.1 ∈ U := z.2
      rw [mem_preimage, ← z.1.2]
      exact h1
  have h_step_hyp_16948 : ∀ w : (y ⁻¹' U) × I, y w.1.1 = q (H.symm (⟨y w.1.1, w.1.2⟩, w.2)).1 := fun w => by
    rw [← hH, H.apply_symm_apply]
  refine ⟨hI, y ⁻¹' U, hxU, hU.preimage hy,
    hU.preimage (hy.comp (continuous_fst.comp continuous_subtype_val)), ?_⟩
  refine ⟨?_, ?_⟩
  · exact
      { toFun z := (⟨z.1.1.1, z.2⟩, (H ⟨z.1.1.2, hmem z⟩).2)
        invFun w := ⟨⟨(w.1.1, (H.symm (⟨y w.1.1, w.1.2⟩, w.2)).1), h_step_hyp_16948 w⟩, w.1.2⟩
        left_inv z := by
          have he : ((⟨y z.1.1.1, z.2⟩, (H ⟨z.1.1.2, hmem z⟩).2) : U × I) = H ⟨z.1.1.2, hmem z⟩ :=
            Prod.ext (Subtype.ext ((hH _).trans z.1.2.symm).symm) rfl
          apply Subtype.ext; apply Subtype.ext
          simp only [he, Homeomorph.symm_apply_apply]
        right_inv w := by
          have he : (⟨(H.symm (⟨y w.1.1, w.1.2⟩, w.2)).1, hmem ⟨⟨(w.1.1, (H.symm (⟨y w.1.1, w.1.2⟩, w.2)).1), h_step_hyp_16948 w⟩,
              w.1.2⟩⟩ : q ⁻¹' U) = H.symm (⟨y w.1.1, w.1.2⟩, w.2) := rfl
          simp only [he, Homeomorph.apply_symm_apply]
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }
  · intro; rfl

private theorem polynomial_rings_eq_lem_4040 {q : E → S} {q' : E' → S} {s : S}
    (h : IsEvenlyCovered q s I) (h' : IsEvenlyCovered q' s I') :
    IsEvenlyCovered (fun p : {p : E × E' // q p.1 = q' p.2} => q p.1.1) s (I × I') := by
  obtain ⟨hI, U, hsU, hU, h_mem_hyp_3974, H, hH⟩ := h
  obtain ⟨hI', U', h_eq_hyp_8542, hU', h_log_hyp_408, H', h_lt_hyp_1960⟩ := h'
  have hopen : IsOpen ((fun p : {p : E × E' // q p.1 = q' p.2} => q p.1.1) ⁻¹' (U ∩ U')) := by
    have : (fun p : {p : E × E' // q p.1 = q' p.2} => q p.1.1) ⁻¹' (U ∩ U') =
        (fun p : {p : E × E' // q p.1 = q' p.2} => p.1.1) ⁻¹' (q ⁻¹' U) ∩
          (fun p : {p : E × E' // q p.1 = q' p.2} => p.1.2) ⁻¹' (q' ⁻¹' U') := by
      ext p
      simp only [mem_preimage, mem_inter_iff, p.2]
    rw [this]
    exact (h_mem_hyp_3974.preimage (by fun_prop)).inter (h_log_hyp_408.preimage (by fun_prop))
  have h_mem_hyp_2002 : ∀ p : (fun p : {p : E × E' // q p.1 = q' p.2} => q p.1.1) ⁻¹' (U ∩ U'), p.1.1.2 ∈ q' ⁻¹' U' :=
    fun p => by
      have h1 : q p.1.1.1 ∈ U ∩ U' := p.2
      rw [mem_preimage, ← p.1.2]
      exact h1.2
  have hq : ∀ w : (U ∩ U' : Set S) × (I × I'), q (H.symm (⟨w.1.1, w.1.2.1⟩, w.2.1)).1 = w.1.1 := fun w => by
    rw [← hH, H.apply_symm_apply]
  have hq' : ∀ w : (U ∩ U' : Set S) × (I × I'), q' (H'.symm (⟨w.1.1, w.1.2.2⟩, w.2.2)).1 = w.1.1 := fun w => by
    rw [← h_lt_hyp_1960, H'.apply_symm_apply]
  have hc : Continuous fun p : (fun p : {p : E × E' // q p.1 = q' p.2} => q p.1.1) ⁻¹' (U ∩ U') =>
      (⟨p.1.1.1, p.2.1⟩ : q ⁻¹' U) := by fun_prop
  have hc' : Continuous fun p : (fun p : {p : E × E' // q p.1 = q' p.2} => q p.1.1) ⁻¹' (U ∩ U') =>
      (⟨p.1.1.2, h_mem_hyp_2002 p⟩ : q' ⁻¹' U') := by fun_prop
  have h_le_hyp_2628 : Continuous fun p : (fun p : {p : E × E' // q p.1 = q' p.2} => q p.1.1) ⁻¹' (U ∩ U') => q p.1.1.1 := by
    exact (continuous_subtype_val.comp (H.continuous.comp hc).fst).congr fun p => hH _
  refine ⟨inferInstance, U ∩ U', ⟨hsU, h_eq_hyp_8542⟩, hU.inter hU', hopen, ?_⟩
  refine ⟨?_, ?_⟩
  · exact
      { toFun p := (⟨q p.1.1.1, p.2⟩, ((H ⟨p.1.1.1, p.2.1⟩).2, (H' ⟨p.1.1.2, h_mem_hyp_2002 p⟩).2))
        invFun w := ⟨⟨((H.symm (⟨w.1.1, w.1.2.1⟩, w.2.1)).1, (H'.symm (⟨w.1.1, w.1.2.2⟩, w.2.2)).1),
          (hq w).trans (hq' w).symm⟩, by
            show q (H.symm (⟨w.1.1, w.1.2.1⟩, w.2.1)).1 ∈ U ∩ U'
            rw [hq w]; exact w.1.2⟩
        left_inv p := by
          have he : ((⟨q p.1.1.1, p.2.1⟩, (H ⟨p.1.1.1, p.2.1⟩).2) : U × I) = H ⟨p.1.1.1, p.2.1⟩ :=
            Prod.ext (Subtype.ext (hH ⟨p.1.1.1, p.2.1⟩).symm) rfl
          have matrix_linear_eq_zero_lem_1192 : ((⟨q p.1.1.1, p.2.2⟩, (H' ⟨p.1.1.2, h_mem_hyp_2002 p⟩).2) : U' × I') = H' ⟨p.1.1.2, h_mem_hyp_2002 p⟩ :=
            Prod.ext (Subtype.ext ((h_lt_hyp_1960 _).trans p.1.2.symm).symm) rfl
          apply Subtype.ext; apply Subtype.ext
          simp only [he, matrix_linear_eq_zero_lem_1192, Homeomorph.symm_apply_apply]
        right_inv w := by
          refine Prod.ext (Subtype.ext (hq w)) ?_
          have h1 := congrArg Prod.snd (H.apply_symm_apply (⟨w.1.1, w.1.2.1⟩, w.2.1))
          have h2 := congrArg Prod.snd (H'.apply_symm_apply (⟨w.1.1, w.1.2.2⟩, w.2.2))
          exact Prod.ext h1 h2
        continuous_toFun :=
          (h_le_hyp_2628.subtype_mk _).prodMk ((H.continuous.comp hc).snd.prodMk (H'.continuous.comp hc').snd)
        continuous_invFun := by fun_prop }
  · intro; rfl

end h_step_hyp_11114

section h_step_hyp_26874
variable {X : Type} [TopologicalSpace X] {n d : ℕ}

private def polynomialRingsDef_1124 (E E' : MatrixLinearNs654 d) : MatrixLinearNs654 d where
  E := {p : E.E × E'.E // E.q p.1 = E'.q p.2}
  q p := E.q p.1.1
  deg := E.deg * E'.deg
  deg_pos := Nat.mul_pos E.deg_pos E'.deg_pos
  covering y hy := (polynomial_rings_eq_lem_4040 (E.covering y hy) (E'.covering y hy)).to_isEvenlyCovered_preimage
  card y hy := by
    have himage : Subtype.val '' ((fun p : {p : E.E × E'.E // E.q p.1 = E'.q p.2} => E.q p.1.1) ⁻¹' {y}) =
        (E.q ⁻¹' {y}) ×ˢ (E'.q ⁻¹' {y}) := by
      ext p
      constructor
      · rintro ⟨p, hp, rfl⟩
        simp only [mem_preimage, mem_singleton_iff] at hp
        exact ⟨hp, show E'.q p.1.2 = y from p.2.symm.trans hp⟩
      · rintro ⟨hp, hp'⟩
        simp only [mem_preimage, mem_singleton_iff] at hp hp'
        exact ⟨⟨p, hp.trans hp'.symm⟩, hp, rfl⟩
    rw [← Subtype.val_injective.encard_image, himage, encard_prod, E.card y hy, E'.card y hy]
    push_cast
    rfl

private theorem polynomial_rings_prop_lem_1670 (U : MatrixLinearNs626 X n) {y : X → Space2 (d + 2)} (hy : U.IsContInjEqZeroPred y) (E : MatrixLinearNs654 (d + 2)) :
    U.AbelianHeightsNs8 (E.proj y) E.deg := by
  refine ⟨fun x _ => (polynomial_rings_eq_of_cont_lem_2 hy.1 (E.covering (y x) (hy.2.1 x).1)).to_isEvenlyCovered_preimage,
    fun x _ => ?_⟩
  have hinj : InjOn (fun z : E.Over y => z.1.2) (E.proj y ⁻¹' {x}) := by
    intro z hz w hw h
    simp only [mem_preimage, mem_singleton_iff, MatrixLinearNs654.proj] at hz hw
    exact Subtype.ext (Prod.ext (hz.trans hw.symm) h)
  have himage : (fun z : E.Over y => z.1.2) '' (E.proj y ⁻¹' {x}) = E.q ⁻¹' {y x} := by
    ext e
    constructor
    · rintro ⟨z, hz, rfl⟩
      simp only [mem_preimage, mem_singleton_iff, MatrixLinearNs654.proj] at hz ⊢
      rw [← z.2, hz]
    · intro he
      exact ⟨⟨(x, e), (mem_singleton_iff.1 he).symm⟩, rfl, rfl⟩
  rw [← hinj.encard_image, himage, E.card _ (hy.2.1 x).1]

private theorem sum_mem_lem_28 (absDef_164 : IsMvpolyPolyProdExistsPred2) (U : MatrixLinearNs626 X n) (hU : U.IsMvpolyPolyAbsNeZeroPred2) {ι : Type*} (s : Finset ι)
    (B : ι → X → ℝ) (h : ∀ i ∈ s, U.MatrixLinearNs220 (B i)) : U.MatrixLinearNs220 (∑ i ∈ s, B i) := by
  classical
  obtain ⟨-, -, -, -, -, witt_subspace_eq_zero_lem_174, -, matrix_linear_le_lem_250, -⟩ := absDef_164 n X U hU
  induction s using Finset.induction_on with
  | empty => simpa using witt_subspace_eq_zero_lem_174
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact matrix_linear_le_lem_250 _ _ (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private theorem polynomial_rings_eq_lem_5256 (absDef_164 : IsMvpolyPolyProdExistsPred2) (U : MatrixLinearNs626 X n) (hU : U.IsMvpolyPolyAbsNeZeroPred2) {f g : X → ℂ}
    (hf : U.MatrixLinearNs1264 f) (hg : U.MatrixLinearNs1264 g) : U.MatrixLinearNs1264 fun x => f x - g x := by
  obtain ⟨matrix_linear_eq_of_mvpoly_poly_lem_444, h_eq_hyp_6194, heq, -⟩ := absDef_164 n X U hU
  have hc : U.MatrixLinearNs1264 fun _ => (-1 : ℂ) := heq _ _ (matrix_linear_eq_of_mvpoly_poly_lem_444 (MvPolynomial.C (-1))) fun x _ => by simp
  exact heq _ _ (h_eq_hyp_6194 _ _ hf (h_eq_hyp_6194 _ _ hc hg).2).1 fun x _ => by simp [sub_eq_add_neg]

private theorem tensor_liouville_lt_lem_26 {U : MatrixLinearNs626 X n} {y : X → Space2 (d + 2)} (hy : U.IsContInjEqZeroPred y) (x : X) : 0 < matrixNormSumDef (y x) := by
  have h1 : ‖y x 1‖ ^ 2 ≤ matrixNormSumDef (y x) :=
    Finset.single_le_sum (f := fun i => ‖y x i‖ ^ 2) (fun i _ => by positivity) (Finset.mem_univ 1)
  rw [(hy.2.1 x).2.2, norm_one, one_pow] at h1
  linarith

private theorem log_norm_ne_lem {U : MatrixLinearNs626 X n} {y : X → Space2 (d + 2)} (hy : U.IsContInjEqZeroPred y) : U.MatrixLinearNs220 (IsSuppAbsLePred y) :=
  ⟨d + 2, fun i x => y x i, hy.2.2, fun x _ => ⟨tensor_liouville_lt_lem_26 hy x, rfl⟩⟩

private theorem log_norm_eq_lem_26 (absDef_164 : IsMvpolyPolyProdExistsPred2) {U : MatrixLinearNs626 X n} (hU : U.IsMvpolyPolyAbsNeZeroPred2) {y : X → Space2 (d + 2)}
    (hy : U.IsContInjEqZeroPred y) {i j : Fin (d + 2)} (hij : i ≠ j) :
    U.MatrixLinearNs220 fun x => Real.log (‖y x i - y x j‖ ^ 2) := by
  refine ⟨1, fun _ x => y x i - y x j, fun _ => polynomial_rings_eq_lem_5256 absDef_164 U hU (hy.2.2 i) (hy.2.2 j), fun x _ => ?_⟩
  have hsq : MilnorWood.cont_measurable_norm_eq_lem (fun (_ : Fin 1) x => y x i - y x j) x = ‖y x i - y x j‖ ^ 2 := by
    simp [MilnorWood.cont_measurable_norm_eq_lem, matrixNormSumDef]
  rw [hsq]
  exact ⟨pow_pos (norm_pos_iff.2 (sub_ne_zero.2 ((hy.2.1 x).1.ne hij))) 2, rfl⟩

private theorem log_norm_le_lem_10 {U : MatrixLinearNs626 X n} {y : X → Space2 (d + 2)} (hy : U.IsContInjEqZeroPred y) (x : X)
    {i j : Fin (d + 2)} (hij : i ≠ j) : 0 ≤ IsSuppAbsLePred y x - Real.log (‖y x i - y x j‖ ^ 2) + Real.log 2 := by
  have hN := tensor_liouville_lt_lem_26 hy x
  have ha : 0 < ‖y x i - y x j‖ ^ 2 := pow_pos (norm_pos_iff.2 (sub_ne_zero.2 ((hy.2.1 x).1.ne hij))) 2
  have h_step_hyp_18170 : ‖y x i‖ ^ 2 + ‖y x j‖ ^ 2 ≤ matrixNormSumDef (y x) := by
    rw [← Finset.sum_pair (f := fun k => ‖y x k‖ ^ 2) hij]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun k _ _ => by positivity
  have h_eq_hyp_6180 : ‖y x i - y x j‖ ≤ ‖y x i‖ + ‖y x j‖ := norm_sub_le _ _
  have hle : ‖y x i - y x j‖ ^ 2 ≤ 2 * matrixNormSumDef (y x) := by
    nlinarith [norm_nonneg (y x i - y x j), sq_nonneg (‖y x i‖ - ‖y x j‖)]
  have diff_on_diff_exists_lem_8 := Real.log_le_log ha hle
  rw [Real.log_mul two_ne_zero hN.ne'] at diff_on_diff_exists_lem_8
  simp only [IsSuppAbsLePred]
  linarith

private theorem polynomial_rings_prop_lem_292 (absDef_164 : IsMvpolyPolyProdExistsPred2) {U : MatrixLinearNs626 X n} (hU : U.IsMvpolyPolyAbsNeZeroPred2) {y : X → Space2 (d + 2)}
    (hy : U.IsContInjEqZeroPred y) : U.MatrixLinearNs48 (matrixLinearDef_20 y) := by
  refine ⟨∑ i : Fin (d + 2), ∑ j ∈ Finset.univ.erase i, IsSuppAbsLePred y, ∑ i : Fin (d + 2), ∑ j ∈ Finset.univ.erase i,
    fun x => Real.log (‖y x i - y x j‖ ^ 2),
    sum_mem_lem_28 absDef_164 U hU _ _ fun i _ => sum_mem_lem_28 absDef_164 U hU _ _ fun j _ => log_norm_ne_lem hy,
    sum_mem_lem_28 absDef_164 U hU _ _ fun i _ => sum_mem_lem_28 absDef_164 U hU _ _ fun j hj =>
      log_norm_eq_lem_26 absDef_164 hU hy (Finset.ne_of_mem_erase hj).symm, ?_⟩
  funext x
  simp only [matrixLinearDef_20, Pi.sub_apply, Finset.sum_apply, Finset.sum_sub_distrib]

private theorem log_sum_mem_lem_34 {U : MatrixLinearNs626 X n} {y : X → Space2 (d + 2)} (hy : U.IsContInjEqZeroPred y) : U.Le 0 (matrixLinearDef_20 y) := by
  refine ⟨∑ i : Fin (d + 2), ∑ j ∈ Finset.univ.erase i, Real.log 2, fun x _ => ?_⟩
  simp only [Pi.zero_apply, matrixLinearDef_20, ← Finset.sum_add_distrib]
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j hj =>
    log_norm_le_lem_10 hy x (Finset.ne_of_mem_erase hj).symm

end h_step_hyp_26874

theorem polynomial_rings_eq_lem_260 : IsMatrixLinearEqPred1174 := by
  intro l n d X _ U y hU hy
  have absDef_164 := l.matrix_linear_prop_of_norm_lem_16
  refine ⟨log_norm_ne_lem hy, polynomial_rings_prop_lem_292 absDef_164 hU hy, log_sum_mem_lem_34 hy,
    fun V J h_mem_hyp_1362 => ⟨hy.1, hy.2.1, fun i => h_mem_hyp_1362.2.2.2.1 _ (hy.2.2 i)⟩,
    fun E => ⟨continuous_fst.comp continuous_subtype_val, polynomial_rings_prop_lem_1670 U hy E⟩, ?_⟩
  intro X' _ π e hπ h_ideal_hyp_106
  refine ⟨⟨hy.1.comp h_ideal_hyp_106, fun x => hy.2.1 (π x), fun i => (l.cover n X X' U π e hU hπ).2.2.2.1 _ (hy.2.2 i)⟩, ?_⟩
  rintro E ⟨E₀, ι, h_step_hyp_53436, h_step_hyp_19336, hinj⟩
  refine ⟨polynomialRingsDef_1124 E₀ E, fun z => ⟨(ι z.1.1, z.1.2), (h_step_hyp_19336 z.1.1).trans z.2⟩, ?_, fun z => h_step_hyp_19336 z.1.1, ?_⟩
  · exact (((h_step_hyp_53436.comp (continuous_fst.comp continuous_subtype_val)).prodMk
      (continuous_snd.comp continuous_subtype_val))).subtype_mk _
  · intro z w h
    have h_step_hyp_41238 : π z.1.1 = π w.1.1 := congrArg Prod.fst h
    have hzw := congrArg Prod.snd h
    have hι : ι z.1.1 = ι w.1.1 := congrArg (fun p : (polynomialRingsDef_1124 E₀ E).E => p.1.1) hzw
    have hE : z.1.2 = w.1.2 := congrArg (fun p : (polynomialRingsDef_1124 E₀ E).E => p.1.2) hzw
    exact Subtype.ext (Prod.ext (hinj (Prod.ext h_step_hyp_41238 hι)) hE)

end Arithmetic2.MilnorWood.CoreArithmeticNs56
