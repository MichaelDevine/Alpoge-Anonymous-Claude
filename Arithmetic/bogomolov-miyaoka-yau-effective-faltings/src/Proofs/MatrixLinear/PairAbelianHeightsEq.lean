import Proofs.MatrixLinear.MatrixLinearNs400ArtinGaloisEq

namespace Arithmetic2.CoreArithmeticNs3662.Pair

open Module MatrixLinearNs400

theorem abelian_heights_eq_lem_2828 : AbelianHeightsNs546 := by
  intro hL hS k F F' _ _ _ _ _ _ _ X X' g U matrix_eq_zero_lem_168 hdim E E' hE h_exp_le_hyp_114
  classical
  have hM := hL.val_eq_lem_308
  have hA := hL.artinGaloisDef_482
  have hC := hL.val_fld_270
  have hV := hL.val_fld_4816
  obtain ⟨n, p, hp, hp1, hp2⟩ := hS k F F' X X' g U matrix_eq_zero_lem_168 hdim
  have : Module.Finite k U := Module.finite_of_finrank_pos (by omega)
  have := hL.val_fld_5518 k F
  have := hL.val_fld_5518 k F'
  have hfin : ((E.support : Set (Place k F)) ∪ {P | P.nat_deg_exists_lem p.1 ≠ 0}).Finite :=
    (Finset.finite_toSet _).union (hL.val_fld_6160 k F p.1 hp1)
  obtain ⟨x, hx⟩ := hfin.infinite_compl.nonempty
  simp only [Set.mem_compl_iff, Set.mem_union, Finset.mem_coe, Finsupp.mem_support_iff, ne_eq,
    Set.mem_ofPred_eq, not_or, not_not] at hx
  obtain ⟨h_step_hyp_10822, hpx⟩ := hx
  have h_step_hyp_15146 : ∀ u ∈ U, x.suppSumProdDef 0 u.1 := fun u hu => by
    simpa [h_step_hyp_10822] using (hL.val_fld_2362 k F E u.1).mp (hE (Submodule.mem_map_of_mem hu)) x
  let μ : U →ₗ[k] k :=
    { toFun := fun u => x.val (u : F × F').1
      map_add' := fun u v => by
        simp only [Submodule.coe_add, Prod.fst_add]
        exact x.artin_galois_mem_lem_22 hM hA hC hV (h_step_hyp_15146 u u.2) (h_step_hyp_15146 v v.2)
      map_smul' := fun c u => by
        simp only [Submodule.coe_smul, Prod.smul_fst, RingHom.id_apply, smul_eq_mul]
        exact val_eq_of_prime_spectrum_ideal_lem hL x (h_step_hyp_15146 u u.2) c }
  have h_step_hyp_45388 : x.val p.1 ≠ 0 := matrix_linear_ne_zero_lem_826 hL x hp1 hpx
  have key : ∀ (y : Place k F') (w : F') (a b : k), (∀ u ∈ U, y.suppSumProdDef 0 (u.2 * w)) →
      (∀ u ∈ U, a * y.val (u.2 * w) = b * x.val u.1) → b = 0 := by
    intro y w a b hw hab
    have h := (matrix_linear_mem_of_submodule_lem_218 hL U x y w a b (fun u hu => ⟨h_step_hyp_15146 u hu, hw u hu⟩) hab n p hp).2.2
    rw [hp2, zero_mul, artin_galois_eq_zero_lem_6 hL, mul_zero] at h
    exact pow_eq_zero_iff'.mp ((mul_eq_zero.mp h.symm).resolve_right h_step_hyp_45388) |>.1
  have h_ne_zero_hyp_732 : ∃ u0 : U, μ u0 ≠ 0 := by
    by_contra hno
    push Not at hno
    have sumDef_200 : Place k F' := Classical.arbitrary _
    have h := key sumDef_200 0 0 1 (fun u _ => by rw [mul_zero]; exact sumDef_200.matrix_linear_le_lem_2294 0)
      (fun u hu => by rw [zero_mul, one_mul]; exact (hno ⟨u, hu⟩).symm)
    exact one_ne_zero h
  obtain ⟨u0, hu0⟩ := h_ne_zero_hyp_732
  have hsurj : Function.Surjective μ := fun c =>
    ⟨(c / μ u0) • u0, by rw [map_smul, smul_eq_mul, div_mul_cancel₀ c hu0]⟩
  have hrank := LinearMap.finrank_range_add_finrank_ker μ
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self] at hrank
  have h_finrank_hyp_14 : finrank k ((LinearMap.ker μ).map U.subtype) = finrank k (LinearMap.ker μ) :=
    ((LinearMap.ker μ).equivMapOfInjective U.subtype U.injective_subtype).finrank_eq.symm
  have hmem : ∀ v ∈ (LinearMap.ker μ).map U.subtype, v ∈ U ∧ x.val v.1 = 0 := by
    intro v core_arithmetic_eq_lem_15176
    obtain ⟨u, hu, rfl⟩ := Submodule.mem_map.mp core_arithmetic_eq_lem_15176
    exact ⟨u.2, LinearMap.mem_ker.mp hu⟩
  have h_mem_hyp_2002 : ∀ v (core_arithmetic_eq_lem_15176 : v ∈ U), μ ⟨v, core_arithmetic_eq_lem_15176⟩ = 0 → v ∈ (LinearMap.ker μ).map U.subtype :=
    fun v core_arithmetic_eq_lem_15176 h0 => Submodule.mem_map.mpr ⟨⟨v, core_arithmetic_eq_lem_15176⟩, LinearMap.mem_ker.mpr h0, rfl⟩
  have hd : SchemesCurvesNs8.deg_ne_lem (Finsupp.single x (1 : ℤ) : SchemesCurvesNs8 k F) = 1 := by
    unfold SchemesCurvesNs8.deg_ne_lem
    exact Finsupp.sum_single_index rfl
  refine ⟨(LinearMap.ker μ).map U.subtype, Submodule.map_subtype_le _ _, E - Finsupp.single x 1,
    by omega, by rw [SchemesCurvesNs8.tot_deg_le_of_mvpoly_poly_lem_258, hd]; ring, ?_, ?_⟩
  · intro f hf
    obtain ⟨v, core_arithmetic_eq_lem_15176, rfl⟩ := Submodule.mem_map.mp hf
    obtain ⟨hvU, abs_sum_le_lem_246⟩ := hmem v core_arithmetic_eq_lem_15176
    rw [hL.val_fld_2362 k F]
    intro P
    by_cases hP : P = x
    · rw [hP]
      simpa [h_step_hyp_10822] using matrix_linear_prop_lem_2376 hL x (h_step_hyp_15146 v hvU) abs_sum_le_lem_246
    · have h1 := (hL.val_fld_2362 k F E v.1).mp (hE (Submodule.mem_map_of_mem hvU)) P
      simpa [Finsupp.single_apply, hP, Ne.symm hP] using h1
  · refine ⟨le_trans (Submodule.map_mono (Submodule.map_subtype_le _ _)) h_exp_le_hyp_114.1, fun y => ?_⟩
    by_contra hno
    push Not at hno
    obtain ⟨v0, abs_sum_le_lem_246, h_eq_hyp_4962, h_step_hyp_38286⟩ := h_exp_le_hyp_114.2 y
    obtain ⟨polynomial_rings_lt_lem_158, h_step_hyp_17606, rfl⟩ := Submodule.mem_map.mp abs_sum_le_lem_246
    simp only [LinearMap.snd_apply] at h_eq_hyp_4962 h_step_hyp_38286
    have coreArithmeticDef_1500 := y.matrix_linear_ne_zero_lem_230 hL.val_fld_3306
    set z : F' := y.polynomial_rings_exists_lem_18 ^ (E' y) with hz
    have h_step_hyp_16570 : z ≠ 0 := zpow_ne_zero _ coreArithmeticDef_1500
    have h_step_hyp_34020 : y.nat_deg_exists_lem z = E' y := by
      rw [hz, y.artin_galois_eq_zero_lem_668 hM coreArithmeticDef_1500, y.matrix_linear_exists_lem_1188 hL.val_fld_3306, mul_one]
    have h_step_hyp_3286 : ∀ u ∈ U, y.suppSumProdDef 0 (u.2 * z) := fun u hu => by
      have h1 := (hL.val_fld_2362 k F' E' u.2).mp (h_exp_le_hyp_114.1 (Submodule.mem_map_of_mem hu)) y
      simpa using y.matrix_linear_le_lem_176 hM h1 (Or.inr h_step_hyp_34020.ge)
    let lam : U →ₗ[k] k :=
      { toFun := fun u => y.val ((u : F × F').2 * z)
        map_add' := fun u v => by
          simp only [Submodule.coe_add, Prod.snd_add, add_mul]
          exact y.artin_galois_mem_lem_22 hM hA hC hV (h_step_hyp_3286 u u.2) (h_step_hyp_3286 v v.2)
        map_smul' := fun c u => by
          simp only [Submodule.coe_smul, Prod.smul_snd, smul_mul_assoc, RingHom.id_apply,
            smul_eq_mul]
          exact val_eq_of_prime_spectrum_ideal_lem hL y (h_step_hyp_3286 u u.2) c }
    have h_le_hyp_9244 : ∀ u : U, (u : F × F') ∈ (LinearMap.ker μ).map U.subtype → lam u = 0 := by
      intro u hu
      change y.val ((u : F × F').2 * z) = 0
      by_cases h0 : (u : F × F').2 = 0
      · rw [h0, zero_mul, artin_galois_eq_zero_lem_6 hL]
      · apply matrix_linear_eq_zero_lem_1140 hL
        have coeff_ne_zero_of_val_lem := hno _ (Submodule.mem_map_of_mem hu) h0
        have IsSumExistsPred28 := (hL.val_fld_2362 k F' E' (u : F × F').2).mp
          (h_exp_le_hyp_114.1 (Submodule.mem_map_of_mem u.2)) y
        rw [y.matrix_linear_iff_lem_570 h0] at IsSumExistsPred28
        simp only [LinearMap.snd_apply] at coeff_ne_zero_of_val_lem
        refine Or.inr ?_
        rw [hM k F' y _ _ h0 h_step_hyp_16570, h_step_hyp_34020]
        omega
    have h_le_hyp_11608 : y.val (polynomial_rings_lt_lem_158.2 * z) ≠ 0 := by
      apply matrix_linear_ne_zero_lem_826 hL y (mul_ne_zero h_eq_hyp_4962 h_step_hyp_16570)
      rw [hM k F' y _ _ h_eq_hyp_4962 h_step_hyp_16570, h_step_hyp_34020, h_step_hyp_38286]
      ring
    have hab : ∀ u ∈ U, μ u0 * y.val (u.2 * z) = lam u0 * x.val u.1 := by
      intro u hu
      have h1 : μ (μ u0 • ⟨u, hu⟩ - μ ⟨u, hu⟩ • u0) = 0 := by
        rw [map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm, sub_self]
      have h2 := h_le_hyp_9244 _ (h_mem_hyp_2002 _ (Submodule.coe_mem (μ u0 • ⟨u, hu⟩ - μ ⟨u, hu⟩ • u0)) h1)
      rw [map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul, sub_eq_zero] at h2
      have e1 : lam ⟨u, hu⟩ = y.val (u.2 * z) := rfl
      have e2 : μ ⟨u, hu⟩ = x.val u.1 := rfl
      rw [e1, e2] at h2
      rw [h2, mul_comm]
    have hb := key y z (μ u0) (lam u0) h_step_hyp_3286 hab
    have h3 := hab polynomial_rings_lt_lem_158 h_step_hyp_17606
    rw [hb, zero_mul] at h3
    exact h_le_hyp_11608 ((mul_eq_zero.mp h3).resolve_left hu0)

end Arithmetic2.CoreArithmeticNs3662.Pair
