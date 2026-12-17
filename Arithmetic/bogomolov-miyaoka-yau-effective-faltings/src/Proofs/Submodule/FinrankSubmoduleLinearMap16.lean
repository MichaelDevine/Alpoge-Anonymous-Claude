import Proofs.Submodule.SubmoduleEqZero

namespace aux_sym_5167.AuxNs6291.Pair

open Module AuxNs1136

theorem aux_decl_945 : AuxNs6565 := by
  intro hL hS k F F' _ _ _ _ _ _ _ X X' g U aux_sym_5952 hdim E E' hE h_step_42058
  classical
  have hM := hL.aux_sym_7194
  have hA := hL.aux_sym_3120
  have hC := hL.fld_124
  have hV := hL.aux_sym_7926
  obtain ⟨n, p, hp, hp1, hp2⟩ := hS k F F' X X' g U aux_sym_5952 hdim
  have : Module.Finite k U := Module.finite_of_finrank_pos (by omega)
  have := hL.fld_2430 k F
  have := hL.fld_2430 k F'
  have hfin : ((E.support : Set (aux_sym_9762 k F)) ∪ {P | P.aux_sym_61 p.1 ≠ 0}).Finite :=
    (Finset.finite_toSet _).union (hL.fld_2726 k F p.1 hp1)
  obtain ⟨x, hx⟩ := hfin.infinite_compl.nonempty
  simp only [Set.mem_compl_iff, Set.mem_union, Finset.mem_coe, Finsupp.mem_support_iff, ne_eq,
    Set.mem_ofPred_eq, not_or, not_not] at hx
  obtain ⟨h_step_9502, hpx⟩ := hx
  have h_step_13377 : ∀ u ∈ U, x.aux_decl_218 0 u.1 := fun u hu => by
    simpa [h_step_9502] using (hL.aux_sym_3971 k F E u.1).mp (hE (Submodule.mem_map_of_mem hu)) x
  let μ : U →ₗ[k] k :=
    { toFun := fun u => x.val (u : F × F').1
      map_add' := fun u v => by
        simp only [Submodule.coe_add, Prod.fst_add]
        exact x.aux_lem_530 hM hA hC hV (h_step_13377 u u.2) (h_step_13377 v v.2)
      map_smul' := fun c u => by
        simp only [Submodule.coe_smul, Prod.smul_fst, RingHom.id_apply, smul_eq_mul]
        exact aux_lem_119 hL x (h_step_13377 u u.2) c }
  have h_step_40064 : x.val p.1 ≠ 0 := aux_ne_zero_lem_1126 hL x hp1 hpx
  have key : ∀ (y : aux_sym_9762 k F') (w : F') (a b : k), (∀ u ∈ U, y.aux_decl_218 0 (u.2 * w)) →
      (∀ u ∈ U, a * y.val (u.2 * w) = b * x.val u.1) → b = 0 := by
    intro y w a b hw hab
    have h := (eq_of_submodule_lem_51 hL U x y w a b (fun u hu => ⟨h_step_13377 u hu, hw u hu⟩) hab n p hp).2.2
    rw [hp2, zero_mul, aux_sym_290 hL, mul_zero] at h
    exact pow_eq_zero_iff'.mp ((mul_eq_zero.mp h.symm).resolve_right h_step_40064) |>.1
  have h_step_21124 : ∃ u0 : U, μ u0 ≠ 0 := by
    by_contra hno
    push Not at hno
    have aux_sym_3129 : aux_sym_9762 k F' := Classical.arbitrary _
    have h := key aux_sym_3129 0 0 1 (fun u _ => by rw [mul_zero]; exact aux_sym_3129.aux_sym_10205 0)
      (fun u hu => by rw [zero_mul, one_mul]; exact (hno ⟨u, hu⟩).symm)
    exact one_ne_zero h
  obtain ⟨u0, hu0⟩ := h_step_21124
  have hsurj : Function.Surjective μ := fun c =>
    ⟨(c / μ u0) • u0, by rw [map_smul, smul_eq_mul, div_mul_cancel₀ c hu0]⟩
  have hrank := LinearMap.finrank_range_add_finrank_ker μ
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self] at hrank
  have h_step_17988 : finrank k ((LinearMap.ker μ).map U.subtype) = finrank k (LinearMap.ker μ) :=
    ((LinearMap.ker μ).equivMapOfInjective U.subtype U.injective_subtype).finrank_eq.symm
  have hmem : ∀ v ∈ (LinearMap.ker μ).map U.subtype, v ∈ U ∧ x.val v.1 = 0 := by
    intro v aux_sym_6589
    obtain ⟨u, hu, rfl⟩ := Submodule.mem_map.mp aux_sym_6589
    exact ⟨u.2, LinearMap.mem_ker.mp hu⟩
  have h_step_25680 : ∀ v (aux_sym_6589 : v ∈ U), μ ⟨v, aux_sym_6589⟩ = 0 → v ∈ (LinearMap.ker μ).map U.subtype :=
    fun v aux_sym_6589 h0 => Submodule.mem_map.mpr ⟨⟨v, aux_sym_6589⟩, LinearMap.mem_ker.mpr h0, rfl⟩
  have hd : AuxNs84.aux_sym_377 (Finsupp.single x (1 : ℤ) : AuxNs84 k F) = 1 := by
    unfold AuxNs84.aux_sym_377
    exact Finsupp.sum_single_index rfl
  refine ⟨(LinearMap.ker μ).map U.subtype, Submodule.map_subtype_le _ _, E - Finsupp.single x 1,
    by omega, by rw [AuxNs84.aux_lem_22815, hd]; ring, ?_, ?_⟩
  · intro f hf
    obtain ⟨v, aux_sym_6589, rfl⟩ := Submodule.mem_map.mp hf
    obtain ⟨hvU, aux_sym_10642⟩ := hmem v aux_sym_6589
    rw [hL.aux_sym_3971 k F]
    intro P
    by_cases hP : P = x
    · rw [hP]
      simpa [h_step_9502] using aux_lem_30682 hL x (h_step_13377 v hvU) aux_sym_10642
    · have h1 := (hL.aux_sym_3971 k F E v.1).mp (hE (Submodule.mem_map_of_mem hvU)) P
      simpa [Finsupp.single_apply, hP, Ne.symm hP] using h1
  · refine ⟨le_trans (Submodule.map_mono (Submodule.map_subtype_le _ _)) h_step_42058.1, fun y => ?_⟩
    by_contra hno
    push Not at hno
    obtain ⟨v0, aux_sym_10642, h_step_28753, h_step_33809⟩ := h_step_42058.2 y
    obtain ⟨aux_sym_6643, h_step_15517, rfl⟩ := Submodule.mem_map.mp aux_sym_10642
    simp only [LinearMap.snd_apply] at h_step_28753 h_step_33809
    have aux_sym_5649 := y.aux_ne_zero_lem_266 hL.fld_1474
    set z : F' := y.aux_sym_350 ^ (E' y) with hz
    have h_step_14590 : z ≠ 0 := zpow_ne_zero _ aux_sym_5649
    have h_step_29976 : y.aux_sym_61 z = E' y := by
      rw [hz, y.aux_eq_lem_11419 hM aux_sym_5649, y.aux_eq_lem_12895 hL.fld_1474, mul_one]
    have h_step_2846 : ∀ u ∈ U, y.aux_decl_218 0 (u.2 * z) := fun u hu => by
      have h1 := (hL.aux_sym_3971 k F' E' u.2).mp (h_step_42058.1 (Submodule.mem_map_of_mem hu)) y
      simpa using y.aux_sym_1014 hM h1 (Or.inr h_step_29976.ge)
    let lam : U →ₗ[k] k :=
      { toFun := fun u => y.val ((u : F × F').2 * z)
        map_add' := fun u v => by
          simp only [Submodule.coe_add, Prod.snd_add, add_mul]
          exact y.aux_lem_530 hM hA hC hV (h_step_2846 u u.2) (h_step_2846 v v.2)
        map_smul' := fun c u => by
          simp only [Submodule.coe_smul, Prod.smul_snd, smul_mul_assoc, RingHom.id_apply,
            smul_eq_mul]
          exact aux_lem_119 hL y (h_step_2846 u u.2) c }
    have h_step_32984 : ∀ u : U, (u : F × F') ∈ (LinearMap.ker μ).map U.subtype → lam u = 0 := by
      intro u hu
      change y.val ((u : F × F').2 * z) = 0
      by_cases h0 : (u : F × F').2 = 0
      · rw [h0, zero_mul, aux_sym_290 hL]
      · apply aux_eq_zero_lem_1451 hL
        have aux_sym_8036 := hno _ (Submodule.mem_map_of_mem hu) h0
        have aux_sym_1561 := (hL.aux_sym_3971 k F' E' (u : F × F').2).mp
          (h_step_42058.1 (Submodule.mem_map_of_mem u.2)) y
        rw [y.aux_iff_lem_967 h0] at aux_sym_1561
        simp only [LinearMap.snd_apply] at aux_sym_8036
        refine Or.inr ?_
        rw [hM k F' y _ _ h0 h_step_14590, h_step_29976]
        omega
    have h_step_41741 : y.val (aux_sym_6643.2 * z) ≠ 0 := by
      apply aux_ne_zero_lem_1126 hL y (mul_ne_zero h_step_28753 h_step_14590)
      rw [hM k F' y _ _ h_step_28753 h_step_14590, h_step_29976, h_step_33809]
      ring
    have hab : ∀ u ∈ U, μ u0 * y.val (u.2 * z) = lam u0 * x.val u.1 := by
      intro u hu
      have h1 : μ (μ u0 • ⟨u, hu⟩ - μ ⟨u, hu⟩ • u0) = 0 := by
        rw [map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm, sub_self]
      have h2 := h_step_32984 _ (h_step_25680 _ (Submodule.coe_mem (μ u0 • ⟨u, hu⟩ - μ ⟨u, hu⟩ • u0)) h1)
      rw [map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul, sub_eq_zero] at h2
      have e1 : lam ⟨u, hu⟩ = y.val (u.2 * z) := rfl
      have e2 : μ ⟨u, hu⟩ = x.val u.1 := rfl
      rw [e1, e2] at h2
      rw [h2, mul_comm]
    have hb := key y z (μ u0) (lam u0) h_step_2846 hab
    have h3 := hab aux_sym_6643 h_step_15517
    rw [hb, zero_mul] at h3
    exact h_step_41741 ((mul_eq_zero.mp h3).resolve_left hu0)

end aux_sym_5167.AuxNs6291.Pair
