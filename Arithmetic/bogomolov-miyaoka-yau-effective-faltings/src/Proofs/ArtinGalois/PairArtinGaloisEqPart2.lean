import Proofs.ArtinGalois.PairBirational
import Proofs.MatrixLinear.CoreArithmeticNs3662MatrixLinearLe
import Proofs.ArtinGalois.ArtinGaloisNs1246ArtinGaloisEq
import Proofs.ArtinGalois.ArtinGaloisNs1246Submodule144

noncomputable section

namespace Arithmetic2.CoreArithmeticNs3662.Pair

open Module Polynomial

namespace ArtinGaloisNs1246

variable {k F F' : Type} [Field k] [Field F] [Field F'] [Algebra k F] [Algebra k F']

theorem artin_galois_eq_zero_of_submodule_lem_6
    (hfin : ∀ y : F', (∀ c : k, y ≠ algebraMap k F' c) →
      FiniteDimensional (IntermediateField.adjoin k {y}) F')
    {U : Submodule k (F × F')} (hsep : ∀ n : ℕ, ∀ p ∈ U ^ n, p.2 = 0 → p.1 = 0)
    {s : F × F'} (hs : s ∈ U) (hs1 : s.1 ≠ 0) {x : F × F'} (hx : x ∈ submoduleDef_144 U hs)
    (hx1 : Transcendental k x.1) {t : F × F'} (ht : t ∈ submoduleDef_144 U hs) (h1 : t.1 = 0) :
    t.2 = 0 := by
  have matrix_linear_eq_of_mvpoly_poly_lem_444 : ∀ r : k[X], aeval x r ∈ submoduleDef_144 U hs := fun r =>
    Algebra.adjoin_le (Set.singleton_subset_iff.mpr hx) (aeval_mem_adjoin_singleton k x)
  have hfst : ∀ w : F × F', w.1 = AlgHom.fst k F F' w := fun _ => rfl
  have hsnd : ∀ w : F × F', w.2 = AlgHom.snd k F F' w := fun _ => rfl
  have hx2 : Transcendental k x.2 := by
    rintro ⟨r, hr0, hr⟩
    refine hx1 ⟨r, hr0, ?_⟩
    have h := artin_galois_eq_zero_lem_408 hsep hs hs1 (matrix_linear_eq_of_mvpoly_poly_lem_444 r)
      (by rw [hsnd, ← aeval_algHom_apply]; exact hr)
    rwa [hfst, ← aeval_algHom_apply] at h
  by_contra polynomial_rings_eq_lem_2624
  have hnc : ∀ c : k, x.2 ≠ algebraMap k F' c := fun c h => hx2 (h ▸ isAlgebraic_algebraMap c)
  obtain ⟨d, c, hd, hc0, hsum⟩ := mvpoly_poly_sum_exists_lem_16 (hfin x.2 hnc) polynomial_rings_eq_lem_2624
  let z : F × F' := ∑ i ∈ Finset.range d, aeval x (c i) * t ^ i
  have hz : z ∈ submoduleDef_144 U hs :=
    Subalgebra.sum_mem _ fun i _ => Subalgebra.mul_mem _ (matrix_linear_eq_of_mvpoly_poly_lem_444 _) (Subalgebra.pow_mem _ ht _)
  have hz2 : z.2 = 0 := by
    rw [← hsum, hsnd, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, map_pow, ← aeval_algHom_apply]
    rfl
  have matrix_linear_eq_lem_13028 : z.1 = aeval x.1 (c 0) := by
    rw [hfst, map_sum, Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr hd)]
    · rw [map_mul, map_pow, pow_zero, mul_one, ← aeval_algHom_apply]
      rfl
    · intro i _ hi
      rw [map_mul, map_pow]
      change _ * t.1 ^ i = 0
      rw [h1, zero_pow hi, mul_zero]
  have h := artin_galois_eq_zero_lem_408 hsep hs hs1 hz hz2
  rw [matrix_linear_eq_lem_13028] at h
  exact hx1 ⟨c 0, hc0, h⟩

end ArtinGaloisNs1246

open ArtinGaloisNs1246 in
theorem artin_galois_eq_lem_7600 : PolynomialRingsBoundsNs4 := by
  intro hC hB k F F' _ _ _ _ _ _ _ X X' g U matrix_eq_zero_lem_168 hdim
  by_contra coeff_ne_zero_of_val_lem
  have hsep : ∀ n : ℕ, ∀ p ∈ U ^ n, p.2 = 0 → p.1 = 0 := fun n p hp h2 =>
    by_contra fun h1 => coeff_ne_zero_of_val_lem ⟨n, p, hp, h1, h2⟩
  have : IsAlgClosed k := MatrixLinearNs232.val_fld_182 (k := k) (F := F)
  have hpos : 0 < finrank k U := by omega
  have h_inj_hyp_16 : ∀ u ∈ U, u.1 = 0 → u = 0 := fun u hu h => matrix_eq_zero_lem_168.inj u hu (Or.inl h)
  have h_inj_hyp_214 : ∀ u ∈ U, u.2 = 0 → u = 0 := fun u hu h => matrix_eq_zero_lem_168.inj u hu (Or.inr h)
  obtain ⟨s, hs, hs0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := U) (by
    rintro rfl
    rw [finrank_bot] at hpos
    exact lt_irrefl 0 hpos)
  have hs1 : s.1 ≠ 0 := fun h => hs0 (h_inj_hyp_16 s hs h)
  have det_eq_lem_132 : s.2 ≠ 0 := fun h => hs0 (h_inj_hyp_214 s hs h)
  have hx : ∃ x ∈ U, Transcendental k (x * s⁻¹).1 := by
    by_contra core_arithmetic_eq_lem_7230
    have hle : U ≤ Submodule.span k {s} := by
      intro u hu
      have halg : IsAlgebraic k (u * s⁻¹).1 := not_not.mp fun h => core_arithmetic_eq_lem_7230 ⟨u, hu, h⟩
      obtain ⟨c, hc⟩ := artin_galois_eq_lem_9998 halg
      have h0 : u - c • s = 0 := h_inj_hyp_16 _ (U.sub_mem hu (U.smul_mem c hs)) (by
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
    (hC.artinGaloisDef_748 k F' y hy).1
  have hiff : ∀ n : ℕ, ∀ a ∈ U ^ n, a.1 = 0 ↔ a.2 = 0 := by
    intro n a ha
    refine ⟨fun h1 => ?_, hsep n a ha⟩
    have hx' : x * s⁻¹ ^ 1 ∈ submoduleDef_144 U hs :=
      artin_galois_mem_lem_588 hs hs1 det_eq_lem_132 (by rwa [pow_one])
    rw [pow_one] at hx'
    have h := artin_galois_eq_zero_of_submodule_lem_6 hfin hsep hs hs1 hx' hxt
      (artin_galois_mem_lem_588 hs hs1 det_eq_lem_132 ha) (by rw [Prod.fst_mul, h1, zero_mul])
    rw [Prod.snd_mul, Prod.pow_snd, Prod.snd_inv] at h
    exact (mul_eq_zero.mp h).resolve_right (pow_ne_zero _ (inv_ne_zero det_eq_lem_132))
  have h_finrank_hyp_46 : finrank k (U.map (LinearMap.fst k F F')) = finrank k U := by
    have h := LinearMap.finrank_range_of_inj (f := (LinearMap.fst k F F').comp U.subtype)
      fun a b hab => Subtype.ext (sub_eq_zero.mp (h_inj_hyp_16 _ (U.sub_mem a.2 b.2)
        (by rw [Prod.fst_sub]; exact sub_eq_zero.mpr hab)))
    rwa [LinearMap.range_comp, Submodule.range_subtype] at h
  have h_finrank_hyp_34 : finrank k (U.map (LinearMap.snd k F F')) = finrank k U := by
    have h := LinearMap.finrank_range_of_inj (f := (LinearMap.snd k F F').comp U.subtype)
      fun a b hab => Subtype.ext (sub_eq_zero.mp (h_inj_hyp_214 _ (U.sub_mem a.2 b.2)
        (by rw [Prod.snd_sub]; exact sub_eq_zero.mpr hab)))
    rwa [LinearMap.range_comp, Submodule.range_subtype] at h
  have h_nat_deg_hyp_56 : ((2 : ℤ) • X.K + 0).deg_ne_lem = 4 * (g : ℤ) - 4 := by
    rw [add_zero, SchemesCurvesNs8.matrix_linear_le_lem_708, hC.val_fld_2456 k F X, matrix_eq_zero_lem_168.genus.1]
    ring
  have h_le_hyp_6498 : ((2 : ℤ) • X'.K + 0).deg_ne_lem = 4 * (g : ℤ) - 4 := by
    rw [add_zero, SchemesCurvesNs8.matrix_linear_le_lem_708, hC.val_fld_2456 k F' X', matrix_eq_zero_lem_168.genus.2]
    ring
  have h_val_hyp_138 : U.map (LinearMap.fst k F F') ≤ matrixDef_200 k ((2 : ℤ) • X.K + 0) := by
    rintro _ ⟨u, hu, rfl⟩
    exact (Submodule.mem_prod.mp (matrix_eq_zero_lem_168.le hu)).1
  have h_sum_hyp_116 : U.map (LinearMap.snd k F F') ≤ matrixDef_200 k ((2 : ℤ) • X'.K + 0) := by
    rintro _ ⟨u, hu, rfl⟩
    exact (Submodule.mem_prod.mp (matrix_eq_zero_lem_168.le hu)).2
  have h_step_hyp_5926 := hB k F _ _ h_val_hyp_138 (by rw [h_nat_deg_hyp_56, h_finrank_hyp_46]; omega) (by rw [h_finrank_hyp_46]; omega)
  have h_step_hyp_16422 := hB k F' _ _ h_sum_hyp_116 (by rw [h_le_hyp_6498, h_finrank_hyp_34]; omega) (by rw [h_finrank_hyp_34]; omega)
  have hG : ∀ {p : F × F'}, p ∈ artinGaloisDef_1376 U → (p.1 = 0 ↔ p.2 = 0) := fun hp =>
    artin_galois_iff_lem_834 hiff hp
  have h_surj_hyp_16 : Function.Surjective ((AlgHom.fst k F F').comp (artinGaloisDef_1376 U).val) := by
    refine surj_prop_lem_50 _ _ ?_ h_step_hyp_5926 ?_
    · intro p hp hp1
      have hp2 : p.2 ≠ 0 := fun h => hp1 ((hG hp).mpr h)
      exact ⟨p⁻¹, artin_galois_mem_lem_152 hp hp1 hp2, rfl⟩
    · rintro f ⟨_, ⟨u, hu, rfl⟩, _, ⟨u', hu', rfl⟩, rfl⟩
      by_cases h : u'.1 = 0
      · exact ⟨0, (artinGaloisDef_1376 U).zero_mem, by simp [h]⟩
      · have h2 : u'.2 ≠ 0 := fun h2 => h (by rw [h_inj_hyp_214 u' hu' h2]; rfl)
        exact ⟨_, artin_galois_mem_lem_200 hu hu' h h2, rfl⟩
  have h_surj_hyp_26 : Function.Surjective ((AlgHom.snd k F F').comp (artinGaloisDef_1376 U).val) := by
    refine surj_prop_lem_50 _ _ ?_ h_step_hyp_16422 ?_
    · intro p hp hp2
      have hp1 : p.1 ≠ 0 := fun h => hp2 ((hG hp).mp h)
      exact ⟨p⁻¹, artin_galois_mem_lem_152 hp hp1 hp2, rfl⟩
    · rintro f ⟨_, ⟨u, hu, rfl⟩, _, ⟨u', hu', rfl⟩, rfl⟩
      by_cases h : u'.2 = 0
      · exact ⟨0, (artinGaloisDef_1376 U).zero_mem, by simp [h]⟩
      · have h1 : u'.1 ≠ 0 := fun h1 => h (by rw [h_inj_hyp_16 u' hu' h1]; rfl)
        exact ⟨_, artin_galois_mem_lem_200 hu hu' h1 h, rfl⟩
  have h_inj_hyp_44 : Function.Injective ((AlgHom.fst k F F').comp (artinGaloisDef_1376 U).val) := by
    refine (injective_iff_map_eq_zero _).mpr fun p hp => ?_
    change (p : F × F').1 = 0 at hp
    exact Subtype.ext (Prod.ext hp ((hG p.2).mp hp))
  have polynomial_rings_exists_lem_526 : Function.Injective ((AlgHom.snd k F F').comp (artinGaloisDef_1376 U).val) := by
    refine (injective_iff_map_eq_zero _).mpr fun p hp => ?_
    change (p : F × F').2 = 0 at hp
    exact Subtype.ext (Prod.ext ((hG p.2).mpr hp) hp)
  exact matrix_eq_zero_lem_168.IsMatrixLePred24.false
    ((AlgEquiv.ofBijective _ ⟨h_inj_hyp_44, h_surj_hyp_16⟩).symm.trans (AlgEquiv.ofBijective _ ⟨polynomial_rings_exists_lem_526, h_surj_hyp_26⟩))

end Arithmetic2.CoreArithmeticNs3662.Pair
