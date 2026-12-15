import Proofs.CoreArithmetic.WittSubspaceNs1120CoreArithmeticEqPart2

noncomputable section

open scoped LaurentSeries
open HahnSeries (single)

namespace Arithmetic2.MilnorWood.CoreArithmeticNs2162.WittSubspaceNs1120
open Genus PolynomialRingsNs50

variable {R : Type} [CommRing R] {g n : ℕ}

private lemma combinatorics_graph_eq_of_coeff_lem_6 (p : ℕ → R) (a : R) (y : R⸨X⸩) : value_2 p (a • y) = a * value_2 p y := by
  have hfin : (Function.support fun l : ℕ => y.coeff (-(l : ℤ)) * p l).Finite := by
    refine (Finset.range ((-y.order).toNat + 1)).finite_toSet.subset fun l hl => ?_
    simp only [Function.mem_support, Finset.coe_range, Set.mem_Iio] at hl ⊢
    by_contra hlt
    apply hl
    rw [HahnSeries.coeff_eq_zero_of_lt_order, zero_mul]
    omega
  simp only [value_2, HahnSeries.coeff_smul, smul_eq_mul, mul_assoc]
  exact (mul_finsum' _ _ hfin).symm

private lemma core_arithmetic_eq_of_coeff_lem_6 {μ : Rˣ} {σ : R⸨X⸩ ≃ₐ[R] R⸨X⸩}
    (hσ : ∀ y k, (σ y).coeff k = (μ ^ k : Rˣ) * y.coeff k) (p : ℕ → R) (y : R⸨X⸩) :
    value_2 (fun j => (μ : R) ^ j * p j) (σ y) = value_2 p y := by
  simp only [value_2, hσ]
  refine finsum_congr fun l => ?_
  have h : ((μ ^ (-(l : ℤ)) : Rˣ) : R) * (μ : R) ^ l = 1 := by
    rw [zpow_neg, zpow_natCast, ← Units.val_pow_eq_pow_val, Units.inv_mul]
  linear_combination (y.coeff (-(l : ℤ)) * p l) * h

private lemma CoreArithmeticNs2430.CoreArithmeticNs2712.mvpoly_poly_coeff_eventually_lem {C C' : CoreArithmeticNs2430 R g} {μ : Rˣ} {σ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (h : C.CoreArithmeticNs2712 μ C')
    (hσ : ∀ y k, (σ y).coeff k = (μ ^ k : Rˣ) * y.coeff k) (j : ℕ) : C'.f j = (μ : R) ^ j • σ (C.f j) := by
  ext k
  have h := h.2 j (k + j)
  simp only [CoreArithmeticNs2430.c, add_sub_cancel_right] at h
  rw [h, HahnSeries.coeff_smul, hσ, smul_eq_mul, zpow_add, zpow_natCast, Units.val_mul,
    Units.val_pow_eq_pow_val]
  ring

private lemma core_arithmetic_eq_of_coeff_lem_14 {C C' : CoreArithmeticNs2430 R g} {μ : Rˣ} {σ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (h : C.CoreArithmeticNs2712 μ C')
    (hσ : ∀ y k, (σ y).coeff k = (μ ^ k : Rˣ) * y.coeff k) {p : ℕ → R} (hp : IsWittSubspacePropPred52 C p) :
    IsWittSubspacePropPred52 C' (fun j => (μ : R) ^ j * p j) := by
  refine ⟨by simp [hp.1], fun j hj => by show (μ : R) ^ j * p j = 0; rw [hp.2.1 j (h.1 ▸ hj), mul_zero], fun a b => ?_⟩
  rw [CoreArithmeticNs2430.CoreArithmeticNs2712.mvpoly_poly_coeff_eventually_lem h hσ a, CoreArithmeticNs2430.CoreArithmeticNs2712.mvpoly_poly_coeff_eventually_lem h hσ b, ← HahnSeries.C_mul_eq_smul,
    ← HahnSeries.C_mul_eq_smul]
  have hm : HahnSeries.C ((μ : R) ^ a) * σ (C.f a) * (HahnSeries.C ((μ : R) ^ b) * σ (C.f b)) =
      HahnSeries.C ((μ : R) ^ a * (μ : R) ^ b) * σ (C.f a * C.f b) := by
    rw [map_mul, map_mul]
    ring
  rw [hm, HahnSeries.C_mul_eq_smul, combinatorics_graph_eq_of_coeff_lem_6, core_arithmetic_eq_of_coeff_lem_6 hσ, ← hp.2.2 a b]
  ring

private lemma SchemesCurvesNs12.core_arithmetic_iff_lem_256 {M M' : SchemesCurvesNs12 R g n} {μ : Rˣ} :
    M.CoreArithmeticNs2712 μ M' ↔ M.toCoreArithmeticNs2430.CoreArithmeticNs2712 μ M'.toCoreArithmeticNs2430 ∧ ∀ i j, M'.val i j = (μ : R) ^ j * M.val i j := by
  constructor
  · rintro ⟨hg, he⟩
    refine ⟨⟨hg, fun j w => he (Sum.inl (j, w))⟩, fun i j => ?_⟩
    simpa [SchemesCurvesNs12.wittSubspaceDef_20, WittSubspaceNs16.mvpolyPolyIdealDef] using he (Sum.inr (i, j))
  · rintro ⟨⟨hg, hc⟩, core_arithmetic_eq_lem_15176⟩
    refine ⟨hg, ?_⟩
    rintro (⟨j, w⟩ | ⟨i, j⟩)
    · exact hc j w
    · simpa [SchemesCurvesNs12.wittSubspaceDef_20, WittSubspaceNs16.mvpolyPolyIdealDef] using core_arithmetic_eq_lem_15176 i j

private lemma CoreArithmeticNs2430.CoreArithmeticNs2712.convex_measure_mem_lem_14 {C C' C'' : CoreArithmeticNs2430 R g} {μ : Rˣ} (h' : C.CoreArithmeticNs2712 μ C')
    (h'' : C.CoreArithmeticNs2712 μ C'') : C' = C'' := by
  obtain ⟨G', f'⟩ := C'
  obtain ⟨G'', f''⟩ := C''
  obtain ⟨hg', hc'⟩ := h'
  obtain ⟨h_step_hyp_62804, prop_fld_290⟩ := h''
  have hf : f' = f'' := by
    funext j
    ext k
    have h1 := hc' j (k + j)
    have h2 := prop_fld_290 j (k + j)
    simp only [CoreArithmeticNs2430.c, add_sub_cancel_right] at h1 h2
    rw [h1, h2]
  simp only at hg' h_step_hyp_62804
  subst hf
  rw [hg', h_step_hyp_62804]

private lemma SchemesCurvesNs12.CoreArithmeticNs2712.convex_measure_mem_lem_14 {M M' M'' : SchemesCurvesNs12 R g n} {μ : Rˣ} (h' : M.CoreArithmeticNs2712 μ M')
    (h'' : M.CoreArithmeticNs2712 μ M'') : M' = M'' := by
  obtain ⟨C', v'⟩ := M'
  obtain ⟨C'', v''⟩ := M''
  rw [SchemesCurvesNs12.core_arithmetic_iff_lem_256] at h' h''
  have hc : C' = C'' := CoreArithmeticNs2430.CoreArithmeticNs2712.convex_measure_mem_lem_14 h'.1 h''.1
  subst hc
  have core_arithmetic_eq_lem_15176 : v' = v'' := by
    funext i j
    exact (h'.2 i j).trans (h''.2 i j).symm
  subst core_arithmetic_eq_lem_15176
  rfl

private lemma core_arithmetic_mem_lem_70 (a : R) (x : R⸨X⸩) (j : ℕ) : (a • x) ^ j = a ^ j • x ^ j := by
  rw [← HahnSeries.C_mul_eq_smul, ← HahnSeries.C_mul_eq_smul, mul_pow, map_pow]

private lemma core_arithmetic_mem_lem_218 (A : Subalgebra R R⸨X⸩) (a : R) {x : R⸨X⸩} (hx : x ∈ A) : a • x ∈ A := by
  rw [← HahnSeries.C_mul_eq_smul]
  refine A.mul_mem ?_ hx
  have h : (algebraMap R R⸨X⸩ a) = HahnSeries.C a := by
    rw [HahnSeries.algebraMap_apply']
    simp
  exact h ▸ A.algebraMap_mem a

private lemma SchemesCurvesNs12.polynomial_rings_prop_lem_1794 (pl : CoreArithmeticStruct500) (cells : ConvexMeasureNs20) {M : SchemesCurvesNs12 R g n} (hM : M.CoreArithmeticModelNs) :
    M.MatrixLinearNs62 M 1 AlgEquiv.refl := by
  refine ⟨⟨(cells.core_arithmetic_eq_lem_24118.val_fld_4804 R).1, ?_⟩, fun i j => ?_⟩
  · ext y
    simp
  · exact (((pl R g M.toCoreArithmeticNs2430 hM.1).2 (M.val i) (hM.2 i)).2.1 j).symm

private lemma SchemesCurvesNs12.core_arithmetic_lt_of_matrix_lem (pl : CoreArithmeticStruct500) (cells : ConvexMeasureNs20) {M : SchemesCurvesNs12 R g n} (hM : M.CoreArithmeticModelNs) (μ : Rˣ) :
    ∃ M' Φ, M'.CoreArithmeticModelNs ∧ M.CoreArithmeticNs2712 μ M' ∧ M.MatrixLinearNs62 M' μ Φ ∧ ∀ S, M.IsForm S → M'.IsForm S := by
  obtain ⟨C', Φ, hC', mvpoly_poly_supp_mem_lem_114, hiso, hΦ, -, hN, hE⟩ := (cells.core_arithmetic_eq_lem_24118.val_fld_5560 R g M.toCoreArithmeticNs2430 hM.1).2.2.2.2.1 μ
  have core_arithmetic_eq_lem_15176 : (⟨C', fun i j => (μ : R) ^ j * M.val i j⟩ : SchemesCurvesNs12 R g n).CoreArithmeticModelNs :=
    ⟨hC', fun i => core_arithmetic_eq_of_coeff_lem_14 mvpoly_poly_supp_mem_lem_114 hΦ (hM.2 i)⟩
  refine ⟨⟨C', fun i j => (μ : R) ^ j * M.val i j⟩, Φ, core_arithmetic_eq_lem_15176, SchemesCurvesNs12.core_arithmetic_iff_lem_256.2 ⟨mvpoly_poly_supp_mem_lem_114, fun _ _ => rfl⟩,
    ⟨hiso, fun i j => ?_⟩, fun S hS => ⟨⟨hC', hE hS.1.2.1, hN hS.1.2.2.1, mvpoly_poly_supp_mem_lem_114.1.trans hS.1.2.2.2⟩, core_arithmetic_eq_lem_15176⟩⟩
  change M.val i j = value_2 (fun j => (μ : R) ^ j * M.val i j) (Φ (M.f j))
  rw [core_arithmetic_eq_of_coeff_lem_6 hΦ]
  exact (((pl R g _ hM.1).2 _ (hM.2 i)).2.1 j).symm

private lemma SchemesCurvesNs12.MatrixLinearNs62.symm (pl : CoreArithmeticStruct500) (cells : ConvexMeasureNs20) {M D : SchemesCurvesNs12 R g n} (hM : M.CoreArithmeticModelNs)
    (hD : D.CoreArithmeticModelNs) {μ : Rˣ} {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (h : M.MatrixLinearNs62 D μ Φ) : D.MatrixLinearNs62 M μ⁻¹ Φ.symm := by
  refine ⟨⟨(((cells.core_arithmetic_eq_lem_24118.val_fld_4804 R).2 μ).2 Φ h.1.1).1, ?_⟩, fun i j => ?_⟩
  · rw [← h.1.2, Subalgebra.map_map]
    ext y
    simp
  · have hy : Φ.symm (D.f j) ∈ M.ring := by
      have hf : D.f j ∈ D.ring := Algebra.subset_adjoin ⟨j, rfl⟩
      rw [← h.1.2] at hf
      obtain ⟨x, hx, hxe⟩ := Subalgebra.mem_map.1 hf
      have : x = Φ.symm (D.f j) := by
        rw [← hxe]
        simp
      exact this ▸ hx
    have hF := (((pl R g M.toCoreArithmeticNs2430 hM.1).2 (M.val i) (hM.2 i)).2.2.2.2.2 D.toCoreArithmeticNs2430 μ Φ hD.1 h.1).2
      (D.val i) (hD.2 i) (h.2 i) _ hy
    rw [hF, AlgEquiv.apply_symm_apply, ((pl R g D.toCoreArithmeticNs2430 hD.1).2 (D.val i) (hD.2 i)).2.1 j]

private lemma SchemesCurvesNs12.MatrixLinearNs62.core_arithmetic_prop_lem_38 (pl : CoreArithmeticStruct500) (cells : ConvexMeasureNs20) {M D : SchemesCurvesNs12 R g n} (hM : M.CoreArithmeticModelNs)
    (hD : D.CoreArithmeticModelNs) {μ : Rˣ} {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (h : M.MatrixLinearNs62 D μ Φ) (hg : M.ArtinGaloisNs20) : D.ArtinGaloisNs20 := by
  intro L _ _ ρ
  refine ⟨fun _ => ⟨?_, ?_⟩, fun _ => ⟨(), by simp⟩⟩
  · obtain ⟨Φ', h_step_hyp_48670, hcomm⟩ := (((cells.core_arithmetic_eq_lem_24118.val_fld_4804 R).2 μ).2 Φ h.1.1).2.2.1 L ρ
    have h_step_hyp_48018 := ((cells.core_arithmetic_eq_lem_24118.val_fld_5560 R g M.toCoreArithmeticNs2430 hM.1).2.2.2.2.2.1 L ρ).2.2.2.2 D.toCoreArithmeticNs2430 μ Φ Φ'
      hD.1 h.1 h_step_hyp_48670 hcomm
    have hic : IsIntegrallyClosed (M.toCoreArithmeticNs2430.map ρ).ring := ((hg L ρ).1 ⟨(), by simp⟩).1
    change IsIntegrallyClosed (D.toCoreArithmeticNs2430.map ρ).ring
    rw [← h_step_hyp_48018.2]
    exact IsIntegrallyClosed.of_equiv (AlgEquiv.subalgebraMap Φ' (M.toCoreArithmeticNs2430.map ρ).ring).toRingEquiv
  · intro i j hij
    have hinj : Function.Injective (M.map ρ).val := ((hg L ρ).1 ⟨(), by simp⟩).2
    apply hinj
    change ρ ∘ M.val i = ρ ∘ M.val j
    change ρ ∘ D.val i = ρ ∘ D.val j at hij
    funext k
    simp only [Function.comp_apply, h.2 i k, h.2 j k]
    rw [← ((pl R g D.toCoreArithmeticNs2430 hD.1).2 (D.val i) (hD.2 i)).2.2.2.2.1 L ρ |>.2,
      ← ((pl R g D.toCoreArithmeticNs2430 hD.1).2 (D.val j) (hD.2 j)).2.2.2.2.1 L ρ |>.2, hij]

private lemma SchemesCurvesNs12.MatrixLinearNs62.schemes_curves_prop_lem_1272 (pl : CoreArithmeticStruct500) {M D : SchemesCurvesNs12 R g n} (hM : M.CoreArithmeticModelNs)
    (hD : D.CoreArithmeticModelNs) {μ : Rˣ} {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (h : M.MatrixLinearNs62 D μ Φ) (hb : M.ArtinGaloisNs2700) : D.ArtinGaloisNs2700 := by
  obtain ⟨T, hT, h_step_hyp_1460⟩ := hb
  have hc := h.1.1 (-1) T (fun m hm => hT.2 m (by simpa using hm))
  refine ⟨(μ : R) • Φ T, ⟨?_, fun m hm => ?_⟩, fun j hj => ⟨?_, fun i => ?_⟩⟩
  · have h1 : (-((1 : ℕ) : ℤ)) = -1 := by simp
    rw [HahnSeries.coeff_smul, h1, hc.2, smul_eq_mul, show T.coeff (-1) = 1 by simpa using hT.1, mul_one,
      ← Units.val_mul, zpow_neg_one, mul_inv_cancel, Units.val_one]
  · rw [HahnSeries.coeff_smul, hc.1 m (by simpa using hm), smul_zero]
  · rw [core_arithmetic_mem_lem_70, ← map_pow]
    refine core_arithmetic_mem_lem_218 _ _ ?_
    rw [← h.1.2]
    exact Subalgebra.mem_map.2 ⟨_, (h_step_hyp_1460 j hj).1, rfl⟩
  · rw [core_arithmetic_mem_lem_70, ← map_pow, combinatorics_graph_eq_of_coeff_lem_6,
      ← (((pl R g M.toCoreArithmeticNs2430 hM.1).2 (M.val i) (hM.2 i)).2.2.2.2.2 D.toCoreArithmeticNs2430 μ Φ hD.1 h.1).2
        (D.val i) (hD.2 i) (h.2 i) _ (h_step_hyp_1460 j hj).1, (h_step_hyp_1460 j hj).2 i, mul_zero]

private lemma SchemesCurvesNs12.MatrixLinearNs62.trans (pl : CoreArithmeticStruct500) (cells : ConvexMeasureNs20) {M D D' : SchemesCurvesNs12 R g n}
    (hD : D.CoreArithmeticModelNs) (hD' : D'.CoreArithmeticModelNs) {μ ν : Rˣ} {Φ Ψ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (h : M.MatrixLinearNs62 D μ Φ) (h' : D.MatrixLinearNs62 D' ν Ψ) :
    M.MatrixLinearNs62 D' (μ * ν) (Φ.trans Ψ) := by
  refine ⟨⟨(((cells.core_arithmetic_eq_lem_24118.val_fld_4804 R).2 μ).2 Φ h.1.1).2.1 ν Ψ h'.1.1, ?_⟩, fun i j => ?_⟩
  · rw [← h'.1.2, ← h.1.2, Subalgebra.map_map]
    congr 1
  · have hy : Φ (M.f j) ∈ D.ring := by
      rw [← h.1.2]
      exact Subalgebra.mem_map.2 ⟨_, Algebra.subset_adjoin ⟨j, rfl⟩, rfl⟩
    rw [h.2 i j, AlgEquiv.trans_apply]
    exact (((pl R g D.toCoreArithmeticNs2430 hD.1).2 (D.val i) (hD.2 i)).2.2.2.2.2 D'.toCoreArithmeticNs2430 ν Ψ hD'.1 h'.1).2
      (D'.val i) (hD'.2 i) (h'.2 i) _ hy

private lemma core_arithmetic_eq_lem_21502 (Ψ : R⸨X⸩ ≃ₐ[R] R⸨X⸩) (r : R) (y : R⸨X⸩) : Ψ (r • y) = r • Ψ y := by
  rw [← HahnSeries.C_mul_eq_smul, ← HahnSeries.C_mul_eq_smul, map_mul]
  congr 1
  have h : (algebraMap R R⸨X⸩ r) = HahnSeries.C r := by
    rw [HahnSeries.algebraMap_apply']
    simp
  rw [← h]
  exact Ψ.commutes r

private lemma SchemesCurvesNs12.CoreArithmeticNs3540.tensorLiouvilleDef_6 (cells : ConvexMeasureNs20) {M M' D D' : SchemesCurvesNs12 R g n} (hM : M.CoreArithmeticModelNs)
    {μ : Rˣ} {S : Finset ℕ} {b : Fin (2 * g) → R} (hM' : M.CoreArithmeticNs2712 μ M') (hD' : D.CoreArithmeticNs2712 μ D')
    (hs : M.CoreArithmeticNs3540 S b D) : ∃ b', M'.CoreArithmeticNs3540 S b' D' := by
  obtain ⟨⟨⟨polynomial_rings_eq_lem_496, -, h_mem_hyp_3828, -⟩, hN, h_step_hyp_5298⟩, h_step_hyp_43102, Φ, ⟨hiso, zmodDef_48⟩, matrix_eq_lem_224⟩ := hs
  rw [SchemesCurvesNs12.core_arithmetic_iff_lem_256] at hM' hD'
  obtain ⟨C₁, mvpolyPolyNormDef_2, -, hC₁, h_step_hyp_11786, h_cont_hyp_42, -, -, -⟩ := (cells.core_arithmetic_eq_lem_24118.val_fld_5560 R g M.toCoreArithmeticNs2430 hM.1).2.2.2.2.1 μ
  obtain ⟨D₁, h_eq_hyp_2356, h_step_hyp_22944, h_le_hyp_11480, h_step_hyp_25884, h_step_hyp_29972, h_step_hyp_39548, h_eq_hyp_3928, -⟩ :=
    (cells.core_arithmetic_eq_lem_24118.val_fld_5560 R g D.toCoreArithmeticNs2430 h_step_hyp_43102.1).2.2.2.2.1 μ
  obtain rfl := CoreArithmeticNs2430.CoreArithmeticNs2712.convex_measure_mem_lem_14 hM'.1 hC₁
  obtain rfl := CoreArithmeticNs2430.CoreArithmeticNs2712.convex_measure_mem_lem_14 hD'.1 h_le_hyp_11480
  have h_eq_hyp_9320 := cells.core_arithmetic_eq_lem_24118.val_fld_4804 R
  have hsymm := ((h_eq_hyp_9320.2 μ).2 mvpolyPolyNormDef_2 h_step_hyp_11786.1).1
  have h1 := ((h_eq_hyp_9320.2 1).2 Φ hiso.1).2.1 μ h_eq_hyp_2356 h_step_hyp_25884.1
  have h2 := ((h_eq_hyp_9320.2 μ⁻¹).2 mvpolyPolyNormDef_2.symm hsymm).2.1 _ _ h1
  rw [one_mul, inv_mul_cancel] at h2
  have hf := CoreArithmeticNs2430.CoreArithmeticNs2712.mvpoly_poly_coeff_eventually_lem hM'.1 h_cont_hyp_42
  have h_step_hyp_46538 : ∀ i, D'.val i = fun j => (μ : R) ^ j * D.val i j := fun i => funext (hD'.2 i)
  have core_arithmetic_eq_of_matrix_lem_590 : M'.polynomial_rings_eq_lem_74 (fun h : Fin (2 * g) => (μ : R) ^ (2 * g - h.1) * b h) =
      (μ : R) ^ (2 * g) • mvpolyPolyNormDef_2 (M.polynomial_rings_eq_lem_74 b) := by
    simp only [CoreArithmeticNs2430.polynomial_rings_eq_lem_74, hf, map_add, map_sum, core_arithmetic_eq_lem_21502, smul_add, Finset.smul_sum, smul_smul]
    congr 1
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [mul_right_comm, ← pow_add, Nat.sub_add_cancel h.2.le]
  have h_eq_hyp_6194 : M'.ring.map (mvpolyPolyNormDef_2.symm.trans (Φ.trans h_eq_hyp_2356) : R⸨X⸩ →ₐ[R] R⸨X⸩) = D'.ring := by
    rw [← h_step_hyp_25884.2, ← hiso.2, ← h_step_hyp_11786.2, Subalgebra.map_map, Subalgebra.map_map]
    congr 1
    ext y
    simp
  have h_eq_hyp_2982 : (mvpolyPolyNormDef_2.symm.trans (Φ.trans h_eq_hyp_2356)) (M'.polynomial_rings_eq_lem_74 fun h : Fin (2 * g) => (μ : R) ^ (2 * g - h.1) * b h) =
      single (-(2 * g : ℕ) : ℤ) 1 := by
    rw [core_arithmetic_eq_of_matrix_lem_590, AlgEquiv.trans_apply, AlgEquiv.trans_apply, core_arithmetic_eq_lem_21502, AlgEquiv.symm_apply_apply,
      core_arithmetic_eq_lem_21502, matrix_eq_lem_224, core_arithmetic_eq_lem_21502]
    ext k
    rw [HahnSeries.coeff_smul, h_step_hyp_29972, smul_eq_mul, HahnSeries.coeff_single]
    split_ifs with hk
    · subst hk
      rw [mul_one, ← Units.val_pow_eq_pow_val, ← Units.val_mul, zpow_neg, zpow_natCast,
        mul_inv_cancel, Units.val_one]
    · simp
  have h_mem_hyp_2736 : D'.CoreArithmeticModelNs := ⟨h_step_hyp_22944, fun i => by rw [h_step_hyp_46538 i]; exact core_arithmetic_eq_of_coeff_lem_14 hD'.1 h_step_hyp_29972 (h_step_hyp_43102.2 i)⟩
  refine ⟨fun h => (μ : R) ^ (2 * g - h.1) * b h,
    ⟨⟨fun h hh => ?_, h_step_hyp_22944, by rw [hD'.1.1, h_mem_hyp_3828], mvpolyPolyNormDef_2.symm.trans (Φ.trans h_eq_hyp_2356), ⟨h2, h_eq_hyp_6194⟩, h_eq_hyp_2982⟩, h_eq_hyp_3928 hN,
      by rw [h_step_hyp_39548]; exact h_step_hyp_5298⟩, h_mem_hyp_2736, mvpolyPolyNormDef_2.symm.trans (Φ.trans h_eq_hyp_2356), ⟨⟨h2, h_eq_hyp_6194⟩, fun i j => ?_⟩, h_eq_hyp_2982⟩
  · simp [polynomial_rings_eq_lem_496 h (hM'.1.1 ▸ hh)]
  · rw [hM'.2 i j, hf j, AlgEquiv.trans_apply, AlgEquiv.trans_apply, core_arithmetic_eq_lem_21502, AlgEquiv.symm_apply_apply,
      core_arithmetic_eq_lem_21502, core_arithmetic_eq_lem_21502, h_step_hyp_46538 i, combinatorics_graph_eq_of_coeff_lem_6, core_arithmetic_eq_of_coeff_lem_6 h_step_hyp_29972, ← zmodDef_48 i j]

private lemma SchemesCurvesNs12.core_arithmetic_exists_lem_84 (pl : CoreArithmeticStruct500) (cells : ConvexMeasureNs20) {M : SchemesCurvesNs12 R g n} (hg : 0 < g)
    (hM : M.CoreArithmeticModelNs) (hs : IsUnit (small g : R)) {S : Finset ℕ} {b : Fin (2 * g) → R} {C' : CoreArithmeticNs2430 R g}
    (hC : M.toCoreArithmeticNs2430.CoreArithmeticNs3540 S b C') : ∃! p, M.CoreArithmeticNs3540 S b ⟨C', p⟩ := by
  obtain ⟨h_ne_zero_hyp_806, hMp⟩ := hM
  have hC' := hC
  obtain ⟨⟨-, h_step_hyp_35444, -, h_step_hyp_15704, h_step_hyp_31732, h_step_hyp_41370⟩, -, -⟩ := hC'
  have h2g : IsUnit ((2 * g : ℕ) : R) := by
    refine isUnit_of_dvd_unit (Nat.cast_dvd_cast (Nat.dvd_factorial (by omega) ?_)) hs
    calc 2 * g ≤ 4 * g + 2 := by omega
      _ ≤ (4 * g + 2) ^ 4 := Nat.le_self_pow (by norm_num) _
  have h_eq_hyp_9320 := cells.core_arithmetic_eq_lem_24118.val_fld_4804 R
  have hsymm := (((h_eq_hyp_9320.2 1).2 h_step_hyp_15704 h_step_hyp_31732.1).1)
  have hmonic : CoreArithmeticEchelonNs2 (2 * g) (M.polynomial_rings_eq_lem_74 b) := by
    have hy : M.polynomial_rings_eq_lem_74 b = h_step_hyp_15704.symm (single (-(2 * g : ℕ) : ℤ) 1) := by
      rw [← h_step_hyp_41370, AlgEquiv.symm_apply_apply]
    have hz : ∀ m < (-(2 * g : ℕ) : ℤ), (single (-(2 * g : ℕ) : ℤ) (1 : R)).coeff m = 0 := fun m hm => by
      simp only [HahnSeries.coeff_single]
      split_ifs with h
      · omega
      · rfl
    have h1 := hsymm _ _ hz
    refine ⟨?_, fun m hm => ?_⟩
    · rw [hy, h1.2]
      simp
    · rw [hy]
      exact h1.1 m hm
  obtain ⟨h_step_hyp_7118, -, huniq⟩ := cells.core_arithmetic_eq_lem_24118.root R (2 * g) (M.polynomial_rings_eq_lem_74 b) (by omega) h2g hmonic
  have matrix_linear_exists_lem_288 := fun i => ((pl R g M.toCoreArithmeticNs2430 h_ne_zero_hyp_806).2 (M.val i) (hMp i)).2.2.2.2.2 C' 1 h_step_hyp_15704 h_step_hyp_35444 h_step_hyp_31732
  choose p hp hpu using fun i => (matrix_linear_exists_lem_288 i).1
  refine ⟨p, ⟨hC, ⟨h_step_hyp_35444, fun i => (hp i).1⟩, h_step_hyp_15704, ⟨h_step_hyp_31732, fun i j => (hp i).2 j⟩, h_step_hyp_41370⟩, ?_⟩
  rintro q ⟨-, hqv, h_mem_hyp_1050, h_step_hyp_11250, h_step_hyp_36882⟩
  have e1 := huniq h_mem_hyp_1050 ⟨h_step_hyp_11250.1.1, h_step_hyp_36882⟩
  have e0 := huniq h_step_hyp_15704 ⟨h_step_hyp_31732.1, h_step_hyp_41370⟩
  have e : h_mem_hyp_1050 = h_step_hyp_15704 := e1.trans e0.symm
  subst e
  funext i
  exact hpu i (q i) ⟨hqv.2 i, h_step_hyp_11250.2 i⟩

private lemma SchemesCurvesNs12.MatrixLinearNs62.map (pl : CoreArithmeticStruct500) (cells : ConvexMeasureNs20) {M D : SchemesCurvesNs12 R g n} (hM : M.CoreArithmeticModelNs)
    (hD : D.CoreArithmeticModelNs) {μ : Rˣ} {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (h : M.MatrixLinearNs62 D μ Φ) {R' : Type} [CommRing R'] (ρ : R →+* R') :
    ∃ Φ' : R'⸨X⸩ ≃ₐ[R'] R'⸨X⸩, (M.map ρ).MatrixLinearNs62 (D.map ρ) (Units.map (ρ : R →* R') μ) Φ' ∧
      ∀ y : R⸨X⸩, Φ' (y.map ρ) = (Φ y).map ρ := by
  obtain ⟨h_ne_zero_hyp_806, -⟩ := hM
  obtain ⟨h_step_hyp_3686, h_step_hyp_15138⟩ := hD
  obtain ⟨Φ', h_step_hyp_48670, hcomm⟩ := (((cells.core_arithmetic_eq_lem_24118.val_fld_4804 R).2 μ).2 Φ h.1.1).2.2.1 R' ρ
  have h_step_hyp_48018 := ((cells.core_arithmetic_eq_lem_24118.val_fld_5560 R g M.toCoreArithmeticNs2430 h_ne_zero_hyp_806).2.2.2.2.2.1 R' ρ).2.2.2.2 D.toCoreArithmeticNs2430 μ Φ Φ' h_step_hyp_3686
    h.1 h_step_hyp_48670 hcomm
  refine ⟨Φ', ⟨h_step_hyp_48018, fun i j => ?_⟩, hcomm⟩
  show ρ (M.val i j) = value_2 (ρ ∘ D.val i) (Φ' ((M.f j).map ρ))
  rw [hcomm, (((pl R g D.toCoreArithmeticNs2430 h_step_hyp_3686).2 (D.val i) (h_step_hyp_15138 i)).2.2.2.2.1 R' ρ).2, h.2 i j]

private lemma SchemesCurvesNs12.artin_galois_prop_lem_444 (pl : CoreArithmeticStruct500) (cells : ConvexMeasureNs20) {M : SchemesCurvesNs12 R g n} (hM : M.CoreArithmeticModelNs)
    {R' : Type} [CommRing R'] (ρ : R →+* R') : (M.map ρ).CoreArithmeticModelNs := by
  obtain ⟨hC, hp⟩ := hM
  exact ⟨((cells.core_arithmetic_eq_lem_24118.val_fld_5560 R g M.toCoreArithmeticNs2430 hC).2.2.2.2.2.1 R' ρ).1,
    fun i => (((pl R g M.toCoreArithmeticNs2430 hC).2 (M.val i) (hp i)).2.2.2.2.1 R' ρ).1⟩

private lemma CoreArithmeticNs2430.core_arithmetic_eq_lem_14874 (C : CoreArithmeticNs2430 R g) {a : ℕ} (b : Fin a → R) {R' : Type} [CommRing R'] (ρ : R →+* R') :
    (C.map ρ).polynomial_rings_eq_lem_74 (ρ ∘ b) = (C.polynomial_rings_eq_lem_74 b).map ρ := by
  ext k
  simp [CoreArithmeticNs2430.polynomial_rings_eq_lem_74, CoreArithmeticNs2430.map, HahnSeries.map]

private lemma SchemesCurvesNs12.CoreArithmeticNs3540.map (pl : CoreArithmeticStruct500) (cells : ConvexMeasureNs20) {M D : SchemesCurvesNs12 R g n} (hM : M.CoreArithmeticModelNs)
    {S : Finset ℕ} {b : Fin (2 * g) → R} (hs : M.CoreArithmeticNs3540 S b D) {R' : Type} [CommRing R'] (ρ : R →+* R') :
    (M.map ρ).CoreArithmeticNs3540 S (ρ ∘ b) (D.map ρ) := by
  obtain ⟨⟨⟨polynomial_rings_eq_lem_496, h_step_hyp_43102, h_mem_hyp_3828, -⟩, hN, h_step_hyp_5298⟩, h_step_hyp_46538, Φ, hiso, matrix_eq_lem_224⟩ := hs
  obtain ⟨Φ', h_step_hyp_48018, hcomm⟩ := SchemesCurvesNs12.MatrixLinearNs62.map pl cells hM h_step_hyp_46538 hiso ρ
  rw [map_one] at h_step_hyp_48018
  have hD := (cells.core_arithmetic_eq_lem_24118.val_fld_5560 R g D.toCoreArithmeticNs2430 h_step_hyp_43102).2.2.2.2.2.1 R' ρ
  have core_arithmetic_eq_of_matrix_lem_590 : Φ' ((M.map ρ).toCoreArithmeticNs2430.polynomial_rings_eq_lem_74 (ρ ∘ b)) = single (-(2 * g : ℕ) : ℤ) 1 := by
    rw [show (M.map ρ).toCoreArithmeticNs2430 = M.toCoreArithmeticNs2430.map ρ from rfl, CoreArithmeticNs2430.core_arithmetic_eq_lem_14874, hcomm, matrix_eq_lem_224]
    ext k
    simp [HahnSeries.map, HahnSeries.coeff_single]
  refine ⟨⟨⟨fun h hh => ?_, hD.1, h_mem_hyp_3828, Φ', h_step_hyp_48018.1, core_arithmetic_eq_of_matrix_lem_590⟩, hD.2.2.1 hN, ?_⟩,
    SchemesCurvesNs12.artin_galois_prop_lem_444 pl cells h_step_hyp_46538 ρ, Φ', h_step_hyp_48018, core_arithmetic_eq_of_matrix_lem_590⟩
  · show ρ (b h) = 0
    rw [polynomial_rings_eq_lem_496 h hh, map_zero]
  · show IsUnit (D.toCoreArithmeticNs2430.map ρ).matrix_linear_eq_lem_128
    rw [hD.2.1]
    exact h_step_hyp_5298.map ρ

theorem core_arithmetic_eq_lem_20854 : IsCoreArithmeticEqPred2742 := by
  intro core_arithmetic_eq_lem_11594 pl R _ g n M hg hM
  have cells := core_arithmetic_eq_lem_11594.cells
  refine ⟨SchemesCurvesNs12.polynomial_rings_prop_lem_1794 pl cells hM, SchemesCurvesNs12.core_arithmetic_lt_of_matrix_lem pl cells hM, fun _ _ _ => SchemesCurvesNs12.CoreArithmeticNs2712.convex_measure_mem_lem_14,
    fun D μ Φ hD h => ⟨SchemesCurvesNs12.MatrixLinearNs62.symm pl cells hM hD h, SchemesCurvesNs12.MatrixLinearNs62.core_arithmetic_prop_lem_38 pl cells hM hD h,
      SchemesCurvesNs12.MatrixLinearNs62.schemes_curves_prop_lem_1272 pl hM hD h, fun D' ν Ψ hD' h' => SchemesCurvesNs12.MatrixLinearNs62.trans pl cells hD hD' h h'⟩,
    fun _ _ _ _ _ _ hM' hD' hs => SchemesCurvesNs12.CoreArithmeticNs3540.tensorLiouvilleDef_6 cells hM hM' hD' hs,
    fun hs _ _ _ hC => SchemesCurvesNs12.core_arithmetic_exists_lem_84 pl cells hg hM hs hC,
    fun R' _ ρ => ⟨SchemesCurvesNs12.artin_galois_prop_lem_444 pl cells hM ρ, fun _ _ _ hs => SchemesCurvesNs12.CoreArithmeticNs3540.map pl cells hM hs ρ,
      fun D μ Φ hD h => (SchemesCurvesNs12.MatrixLinearNs62.map pl cells hM hD h ρ).imp fun _ h => h.1⟩⟩

end Arithmetic2.MilnorWood.CoreArithmeticNs2162.WittSubspaceNs1120
