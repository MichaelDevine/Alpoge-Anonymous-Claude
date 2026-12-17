import Proofs.Galois.GaloisIntermediateFieldValuation4
import Proofs.Submodule.SubmoduleLocalRingAlgHom
import Proofs.IntermediateField.IntermediateFieldPolyAlgHomEq5
import Proofs.IntermediateField.IntermediateFieldSubmoduleAlgHom5

noncomputable section

namespace aux_sym_5167.AuxNs6291.Pair

open Module Polynomial

namespace AuxNs2863

variable {k F F' : Type} [Field k] [Field F] [Field F'] [Algebra k F] [Algebra k F']

theorem eq_zero_of_intermediate_field_submodule_lem
    (hfin : ∀ y : F', (∀ c : k, y ≠ algebraMap k F' c) →
      FiniteDimensional (IntermediateField.adjoin k {y}) F')
    {U : Submodule k (F × F')} (hsep : ∀ n : ℕ, ∀ p ∈ U ^ n, p.2 = 0 → p.1 = 0)
    {s : F × F'} (hs : s ∈ U) (hs1 : s.1 ≠ 0) {x : F × F'} (hx : x ∈ submoduleSubalgebraDef_3 U hs)
    (hx1 : Transcendental k x.1) {t : F × F'} (ht : t ∈ submoduleSubalgebraDef_3 U hs) (h1 : t.1 = 0) :
    t.2 = 0 := by
  have aux_sym_8159 : ∀ r : k[X], aeval x r ∈ submoduleSubalgebraDef_3 U hs := fun r =>
    Algebra.adjoin_le (Set.singleton_subset_iff.mpr hx) (aeval_mem_adjoin_singleton k x)
  have hfst : ∀ w : F × F', w.1 = AlgHom.fst k F F' w := fun _ => rfl
  have hsnd : ∀ w : F × F', w.2 = AlgHom.snd k F F' w := fun _ => rfl
  have hx2 : Transcendental k x.2 := by
    rintro ⟨r, hr0, hr⟩
    refine hx1 ⟨r, hr0, ?_⟩
    have h := aux_eq_zero_lem_952 hsep hs hs1 (aux_sym_8159 r)
      (by rw [hsnd, ← aeval_algHom_apply]; exact hr)
    rwa [hfst, ← aeval_algHom_apply] at h
  by_contra aux_sym_4050
  have hnc : ∀ c : k, x.2 ≠ algebraMap k F' c := fun c h => hx2 (h ▸ isAlgebraic_algebraMap c)
  obtain ⟨d, c, hd, hc0, hsum⟩ := aux_lem_4896 (hfin x.2 hnc) aux_sym_4050
  let z : F × F' := ∑ i ∈ Finset.range d, aeval x (c i) * t ^ i
  have hz : z ∈ submoduleSubalgebraDef_3 U hs :=
    Subalgebra.sum_mem _ fun i _ => Subalgebra.mul_mem _ (aux_sym_8159 _) (Subalgebra.pow_mem _ ht _)
  have hz2 : z.2 = 0 := by
    rw [← hsum, hsnd, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, map_pow, ← aeval_algHom_apply]
    rfl
  have aux_sym_10234 : z.1 = aeval x.1 (c 0) := by
    rw [hfst, map_sum, Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr hd)]
    · rw [map_mul, map_pow, pow_zero, mul_one, ← aeval_algHom_apply]
      rfl
    · intro i _ hi
      rw [map_mul, map_pow]
      change _ * t.1 ^ i = 0
      rw [h1, zero_pow hi, mul_zero]
  have h := aux_eq_zero_lem_952 hsep hs hs1 hz hz2
  rw [aux_sym_10234] at h
  exact hx1 ⟨c 0, hc0, h⟩

end AuxNs2863

open AuxNs2863 in
theorem aux_lem_24244 : AuxNs5005 := by
  intro hC hB k F F' _ _ _ _ _ _ _ X X' g U aux_sym_5952 hdim
  by_contra aux_sym_8036
  have hsep : ∀ n : ℕ, ∀ p ∈ U ^ n, p.2 = 0 → p.1 = 0 := fun n p hp h2 =>
    by_contra fun h1 => aux_sym_8036 ⟨n, p, hp, h1, h2⟩
  have : IsAlgClosed k := AuxNs699.fld_78 (k := k) (F := F)
  have hpos : 0 < finrank k U := by omega
  have h_step_3390 : ∀ u ∈ U, u.1 = 0 → u = 0 := fun u hu h => aux_sym_5952.inj u hu (Or.inl h)
  have h_step_36169 : ∀ u ∈ U, u.2 = 0 → u = 0 := fun u hu h => aux_sym_5952.inj u hu (Or.inr h)
  obtain ⟨s, hs, hs0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := U) (by
    rintro rfl
    rw [finrank_bot] at hpos
    exact lt_irrefl 0 hpos)
  have hs1 : s.1 ≠ 0 := fun h => hs0 (h_step_3390 s hs h)
  have aux_sym_4074 : s.2 ≠ 0 := fun h => hs0 (h_step_36169 s hs h)
  have hx : ∃ x ∈ U, Transcendental k (x * s⁻¹).1 := by
    by_contra aux_sym_3246
    have hle : U ≤ Submodule.span k {s} := by
      intro u hu
      have halg : IsAlgebraic k (u * s⁻¹).1 := not_not.mp fun h => aux_sym_3246 ⟨u, hu, h⟩
      obtain ⟨c, hc⟩ := alg_hom_eq_lem_393 halg
      have h0 : u - c • s = 0 := h_step_3390 _ (U.sub_mem hu (U.smul_mem c hs)) (by
        rw [Prod.fst_sub, Prod.smul_fst, Algebra.smul_def, ← hc, Prod.fst_mul, Prod.fst_inv,
          inv_mul_cancel_right₀ hs1, sub_self])
      rw [sub_eq_zero.mp h0]
      exact Submodule.smul_mem _ c (Submodule.mem_span_singleton_self s)
    have h := Submodule.finrank_mono hle
    rw [finrank_span_singleton hs0] at h
    omega
  obtain ⟨x, hxU, hxt⟩ := hx
  have hfin : ∀ y : F', (∀ c : k, y ≠ algebraMap k F' c) →
      FiniteDimensional (IntermediateField.adjoin k {y}) F' := fun y hy =>
    (hC.aux_sym_5160 k F' y hy).1
  have hiff : ∀ n : ℕ, ∀ a ∈ U ^ n, a.1 = 0 ↔ a.2 = 0 := by
    intro n a ha
    refine ⟨fun h1 => ?_, hsep n a ha⟩
    have hx' : x * s⁻¹ ^ 1 ∈ submoduleSubalgebraDef_3 U hs :=
      aux_mem_lem_1187 hs hs1 aux_sym_4074 (by rwa [pow_one])
    rw [pow_one] at hx'
    have h := eq_zero_of_intermediate_field_submodule_lem hfin hsep hs hs1 hx' hxt
      (aux_mem_lem_1187 hs hs1 aux_sym_4074 ha) (by rw [Prod.fst_mul, h1, zero_mul])
    rw [Prod.snd_mul, Prod.pow_snd, Prod.snd_inv] at h
    exact (mul_eq_zero.mp h).resolve_right (pow_ne_zero _ (inv_ne_zero aux_sym_4074))
  have h_step_41984 : finrank k (U.map (LinearMap.fst k F F')) = finrank k U := by
    have h := LinearMap.finrank_range_of_inj (f := (LinearMap.fst k F F').comp U.subtype)
      fun a b hab => Subtype.ext (sub_eq_zero.mp (h_step_3390 _ (U.sub_mem a.2 b.2)
        (by rw [Prod.fst_sub]; exact sub_eq_zero.mpr hab)))
    rwa [LinearMap.range_comp, Submodule.range_subtype] at h
  have h_step_33295 : finrank k (U.map (LinearMap.snd k F F')) = finrank k U := by
    have h := LinearMap.finrank_range_of_inj (f := (LinearMap.snd k F F').comp U.subtype)
      fun a b hab => Subtype.ext (sub_eq_zero.mp (h_step_36169 _ (U.sub_mem a.2 b.2)
        (by rw [Prod.snd_sub]; exact sub_eq_zero.mpr hab)))
    rwa [LinearMap.range_comp, Submodule.range_subtype] at h
  have h_step_40436 : ((2 : ℤ) • X.K + 0).aux_sym_377 = 4 * (g : ℤ) - 4 := by
    rw [add_zero, AuxNs84.aux_lem_9692, hC.fld_1093 k F X, aux_sym_5952.aux_sym_2928.1]
    ring
  have h_step_23302 : ((2 : ℤ) • X'.K + 0).aux_sym_377 = 4 * (g : ℤ) - 4 := by
    rw [add_zero, AuxNs84.aux_lem_9692, hC.fld_1093 k F' X', aux_sym_5952.aux_sym_2928.2]
    ring
  have h_step_22516 : U.map (LinearMap.fst k F F') ≤ aux_sym_2217 k ((2 : ℤ) • X.K + 0) := by
    rintro _ ⟨u, hu, rfl⟩
    exact (Submodule.mem_prod.mp (aux_sym_5952.le hu)).1
  have h_step_22545 : U.map (LinearMap.snd k F F') ≤ aux_sym_2217 k ((2 : ℤ) • X'.K + 0) := by
    rintro _ ⟨u, hu, rfl⟩
    exact (Submodule.mem_prod.mp (aux_sym_5952.le hu)).2
  have h_step_5188 := hB k F _ _ h_step_22516 (by rw [h_step_40436, h_step_41984]; omega) (by rw [h_step_41984]; omega)
  have h_step_14454 := hB k F' _ _ h_step_22545 (by rw [h_step_23302, h_step_33295]; omega) (by rw [h_step_33295]; omega)
  have hG : ∀ {p : F × F'}, p ∈ submoduleAlgHomSubalgebraDef U → (p.1 = 0 ↔ p.2 = 0) := fun hp =>
    aux_iff_lem_1990 hiff hp
  have h_step_12731 : Function.Surjective ((AlgHom.fst k F F').comp (submoduleAlgHomSubalgebraDef U).val) := by
    refine surjective_of_intermediate_field_alg_hom_lem _ _ ?_ h_step_5188 ?_
    · intro p hp hp1
      have hp2 : p.2 ≠ 0 := fun h => hp1 ((hG hp).mpr h)
      exact ⟨p⁻¹, aux_mem_lem_296 hp hp1 hp2, rfl⟩
    · rintro f ⟨_, ⟨u, hu, rfl⟩, _, ⟨u', hu', rfl⟩, rfl⟩
      by_cases h : u'.1 = 0
      · exact ⟨0, (submoduleAlgHomSubalgebraDef U).zero_mem, by simp [h]⟩
      · have h2 : u'.2 ≠ 0 := fun h2 => h (by rw [h_step_36169 u' hu' h2]; rfl)
        exact ⟨_, aux_mem_lem_363 hu hu' h h2, rfl⟩
  have h_step_20865 : Function.Surjective ((AlgHom.snd k F F').comp (submoduleAlgHomSubalgebraDef U).val) := by
    refine surjective_of_intermediate_field_alg_hom_lem _ _ ?_ h_step_14454 ?_
    · intro p hp hp2
      have hp1 : p.1 ≠ 0 := fun h => hp2 ((hG hp).mp h)
      exact ⟨p⁻¹, aux_mem_lem_296 hp hp1 hp2, rfl⟩
    · rintro f ⟨_, ⟨u, hu, rfl⟩, _, ⟨u', hu', rfl⟩, rfl⟩
      by_cases h : u'.2 = 0
      · exact ⟨0, (submoduleAlgHomSubalgebraDef U).zero_mem, by simp [h]⟩
      · have h1 : u'.1 ≠ 0 := fun h1 => h (by rw [h_step_3390 u' hu' h1]; rfl)
        exact ⟨_, aux_mem_lem_363 hu hu' h1 h, rfl⟩
  have h_step_6050 : Function.Injective ((AlgHom.fst k F F').comp (submoduleAlgHomSubalgebraDef U).val) := by
    refine (injective_iff_map_eq_zero _).mpr fun p hp => ?_
    change (p : F × F').1 = 0 at hp
    exact Subtype.ext (Prod.ext hp ((hG p.2).mp hp))
  have aux_sym_6989 : Function.Injective ((AlgHom.snd k F F').comp (submoduleAlgHomSubalgebraDef U).val) := by
    refine (injective_iff_map_eq_zero _).mpr fun p hp => ?_
    change (p : F × F').2 = 0 at hp
    exact Subtype.ext (Prod.ext ((hG p.2).mpr hp) hp)
  exact aux_sym_5952.aux_sym_6434.false
    ((AlgEquiv.ofBijective _ ⟨h_step_6050, h_step_12731⟩).symm.trans (AlgEquiv.ofBijective _ ⟨aux_sym_6989, h_step_20865⟩))

end aux_sym_5167.AuxNs6291.Pair
