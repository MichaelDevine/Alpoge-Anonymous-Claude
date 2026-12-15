import Mathlib
import Proofs.WittSubspace.GMvpolyPolySupp
import Proofs.MatrixLinear.MatrixLinearLocNsLocMatrixLinearLe
import Proofs.ArtinGalois.ArtinGaloisConvNsConvArtinGalois942

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AbelianHeightsNs446.L.ArtinGaloisNs2578

open Polynomial IntermediateField

noncomputable section

section Val

variable {F E : Type} [Field F] [CharZero F] [Field E] [Algebra F E]

theorem artin_galois_ne_zero_lem_386 {l : E} (hl : Transcendental F l) : l ≠ 0 := by
  rintro rfl; exact hl isAlgebraic_zero

theorem artin_galois_exists_lem_930 {l : E} (hl : Transcendental F l) : l ≠ 1 := by
  rintro rfl; exact hl isAlgebraic_one

theorem matrix_linear_eq_lem_10 {w : AddValuation E (WithTop ℤ)} {x : E} (hx : x ≠ 0) : ∃ z : ℤ, w x = z := by
  obtain ⟨z, hz⟩ := WithTop.ne_top_iff_exists.1 (fun h => hx ((AddValuation.top_iff w).1 h))
  exact ⟨z, hz.symm⟩

open scoped IntermediateField.algebraAdjoinAdjoin in
open IsDedekindDomain in
theorem convex_measure_lt_lem_242 {l : E} (hl : Transcendental F l) (hK : FiniteDimensional F⟮l⟯ E) :
    ∃ (w : AddValuation E (WithTop ℤ)) (π : E), AbelianHeightsNs446.G.IsWittSubspacePropPred56 (κ := F) l w π ∧ 0 < w l := by
  classical
  let A := Algebra.adjoin F {l}
  have hsurj : Function.Surjective
      (aeval (⟨l, Algebra.self_mem_adjoin_singleton F l⟩ : A) : F[X] →ₐ[F] A) := by
    rintro ⟨a, ha⟩
    have ha' : a ∈ Algebra.adjoin F {l} := ha
    rw [Algebra.adjoin_singleton_eq_range_aeval] at ha'
    obtain ⟨p, rfl⟩ := ha'
    exact ⟨p, Subtype.ext (by simp [Polynomial.aeval_subalgebra_coe])⟩
  haveI : IsPrincipalIdealRing A := IsPrincipalIdealRing.of_surjective _ hsurj
  haveI : CharZero E := charZero_of_injective_algebraMap (algebraMap F E).injective
  haveI : IsDedekindDomain (integralClosure A E) := integralClosure.isDedekindDomain A F⟮l⟯ E
  haveI : IsFractionRing (integralClosure A E) E :=
    integralClosure.isFractionRing_of_finite_extension F⟮l⟯ E
  have h_ne_zero_hyp_608 : l ≠ 0 := artin_galois_ne_zero_lem_386 hl
  let abelianHeightsDef_64 : A := ⟨l, Algebra.self_mem_adjoin_singleton F l⟩
  let h_le_hyp_10052 : integralClosure A E := ⟨l, isIntegral_algebraMap (R := A) (x := abelianHeightsDef_64)⟩
  have h_eq_hyp_2426 : ¬ IsUnit h_le_hyp_10052 := by
    rintro ⟨u, hu⟩
    have hmul : ((u⁻¹ : (integralClosure A E)ˣ) : integralClosure A E) * h_le_hyp_10052 = 1 := by
      rw [← hu]; exact u.inv_mul
    have hmulE : (((u⁻¹ : (integralClosure A E)ˣ) : integralClosure A E) : E) * l = 1 :=
      congrArg Subtype.val hmul
    have h_eq_hyp_8668 : (((u⁻¹ : (integralClosure A E)ˣ) : integralClosure A E) : E) = l⁻¹ :=
      eq_inv_of_mul_eq_one_left hmulE
    have h_step_hyp_57042 : IsIntegral A (l⁻¹) := h_eq_hyp_8668 ▸ (((u⁻¹ : (integralClosure A E)ˣ) :
      integralClosure A E)).2
    let y : F⟮l⟯ := (AdjoinSimple.gen F l)⁻¹
    have h_submodule_mem_hyp_62 : (IsScalarTower.toAlgHom A F⟮l⟯ E) y = l⁻¹ := by
      simp [y, AdjoinSimple.coe_gen]
    have hyI : IsIntegral A y :=
      (isIntegral_algHom_iff (IsScalarTower.toAlgHom A F⟮l⟯ E)
        (algebraMap F⟮l⟯ E).injective).1 (h_submodule_mem_hyp_62 ▸ h_step_hyp_57042)
    obtain ⟨a, ha⟩ := IsIntegrallyClosed.isIntegral_iff.1 hyI
    have h_mem_hyp_4078 : (a : E) = l⁻¹ := by
      rw [← h_submodule_mem_hyp_62, ← ha]; rfl
    have h_mem_hyp_2806 : (a : E) ∈ Algebra.adjoin F {l} := a.2
    rw [Algebra.adjoin_singleton_eq_range_aeval] at h_mem_hyp_2806
    obtain ⟨p, hp⟩ := h_mem_hyp_2806
    have h1 : l ^ 1 * aeval l p = aeval l⁻¹ (Polynomial.C (1 : F)) := by
      rw [pow_one, show (aeval l) p = (a : E) from hp, h_mem_hyp_4078, mul_inv_cancel₀ h_ne_zero_hyp_608]; simp
    have hp0 := AbelianHeightsNs446.M.ArtinGaloisConvNs.artin_galois_eq_zero_lem_192 hl h_ne_zero_hyp_608 Nat.one_pos p _ h1
    rw [hp0, map_zero, mul_zero] at h1
    simp at h1
  obtain ⟨P, h_step_hyp_2918, h_le_hyp_7330⟩ := Ideal.exists_le_maximal (Ideal.span {h_le_hyp_10052})
    (by rwa [Ne, Ideal.span_singleton_eq_top])
  have h_mem_hyp_2538 : h_le_hyp_10052 ∈ P := h_le_hyp_7330 (Ideal.mem_span_singleton_self h_le_hyp_10052)
  let v : HeightOneSpectrum (integralClosure A E) := ⟨P, h_step_hyp_2918.isPrime, fun h => by
    rw [h, Ideal.mem_bot] at h_mem_hyp_2538
    exact h_ne_zero_hyp_608 (congrArg Subtype.val h_mem_hyp_2538)⟩
  have h_eq_hyp_76 : ∀ a : A, v.valuation E (a : E) ≤ 1 := fun a =>
    v.valuation_le_one (K := E) (⟨(a : E), isIntegral_algebraMap (R := A) (x := a)⟩ :
      integralClosure A E)
  obtain ⟨π, hπ⟩ := v.valuation_exists_uniformizer E
  have h_step_hyp_914 : v.valuation E l < 1 := (v.valuation_lt_one_iff_mem (K := E) h_le_hyp_10052).2 h_mem_hyp_2538
  have h_val_ne_zero_hyp : v.valuation E l ≠ 0 := by
    rw [Ne, map_eq_zero]; exact h_ne_zero_hyp_608
  refine ⟨AbelianHeightsNs446.M.ArtinGaloisConvNs.absDef_22 (v.valuation E), π, ⟨fun c hc => ?_, ?_, ?_⟩, ?_⟩
  · have h1 := h_eq_hyp_76 (algebraMap F A c)
    have h2 := h_eq_hyp_76 (algebraMap F A c⁻¹)
    simp only [Subalgebra.coe_algebraMap] at h1 h2
    have hm : v.valuation E (algebraMap F E c) * v.valuation E (algebraMap F E c⁻¹) = 1 := by
      rw [← map_mul, ← map_mul, mul_inv_cancel₀ hc, map_one, map_one]
    have : v.valuation E (algebraMap F E c) = 1 :=
      le_antisymm h1 (hm ▸ mul_le_of_le_one_right' h2)
    rw [AbelianHeightsNs446.M.ArtinGaloisConvNs.artin_galois_iff_lem_800, AbelianHeightsNs446.M.ArtinGaloisConvNs.IsArtinGaloisEqZeroPred16, this]; simp
  · rw [AbelianHeightsNs446.M.ArtinGaloisConvNs.artin_galois_iff_lem_498]
    exact h_eq_hyp_76 abelianHeightsDef_64
  · rw [AbelianHeightsNs446.M.ArtinGaloisConvNs.artin_galois_iff_lem_800, AbelianHeightsNs446.M.ArtinGaloisConvNs.IsArtinGaloisEqZeroPred16, hπ]; simp
  · rw [AbelianHeightsNs446.M.ArtinGaloisConvNs.artin_galois_iff_lem_800, AbelianHeightsNs446.M.ArtinGaloisConvNs.IsArtinGaloisEqZeroPred16, if_neg h_val_ne_zero_hyp]
    have : (v.valuation E l).log < 0 := (WithZero.log_lt_iff_lt_exp h_val_ne_zero_hyp).2 (by simpa using h_step_hyp_914)
    exact_mod_cast (by omega : (0 : ℤ) < -(v.valuation E l).log)

variable {l : E} {w : AddValuation E (WithTop ℤ)} {h_eq_hyp_8246 : E}

theorem nat_deg_exists_lem_16 (hw : AbelianHeightsNs446.G.IsWittSubspacePropPred56 (κ := F) l w h_eq_hyp_8246) {wl : ℕ} (hwl : w l = ((wl : ℤ) : WithTop ℤ))
    (h_lt_hyp_2196 : 0 < wl) (p : F[X]) (hp : p ≠ 0) :
    ∃ k ≤ p.natDegree, w (aeval l p) = (((k * wl : ℕ) : ℤ) : WithTop ℤ) := by
  obtain ⟨q, hq, hnd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd p hp 0
  simp only [map_zero, sub_zero] at hq hnd
  have polynomial_rings_eq_lem_1442 : q.coeff 0 ≠ 0 := fun h => hnd (X_dvd_iff.2 h)
  have h_ne_zero_hyp_142 : q ≠ 0 := fun h => polynomial_rings_eq_lem_1442 (by simp [h])
  set k := rootMultiplicity 0 p
  have hwq : w (aeval l q) = 0 := by
    have e1 : aeval l q = algebraMap F E (q.coeff 0) + l * aeval l q.divX := by
      nth_rewrite 1 [← X_mul_divX_add q]
      rw [map_add, map_mul, aeval_X, aeval_C]; ring
    rw [e1, AddValuation.map_add_eq_of_lt_left, hw.1 _ polynomial_rings_eq_lem_1442]
    rw [hw.1 _ polynomial_rings_eq_lem_1442, AddValuation.map_mul, hwl]
    have h2 := AbelianHeightsNs446.G.MatrixLinearLocNs.matrix_linear_le_lem_2344 w l hw.1 hw.2.1 q.divX
    have h3 : (0 : WithTop ℤ) < ((wl : ℤ) : WithTop ℤ) := by exact_mod_cast h_lt_hyp_2196
    exact lt_of_lt_of_le h3 (le_add_of_nonneg_right h2)
  refine ⟨k, ?_, ?_⟩
  · have := congrArg natDegree hq
    rw [natDegree_mul (pow_ne_zero _ X_ne_zero) h_ne_zero_hyp_142, natDegree_X_pow] at this
    omega
  · rw [hq, map_mul, map_pow, aeval_X, AddValuation.map_mul, AddValuation.map_pow, hwq, add_zero,
      hwl, ← WithTop.coe_nsmul]
    norm_cast

theorem artin_galois_eq_lem_4232 (hw : AbelianHeightsNs446.G.IsWittSubspacePropPred56 (κ := F) l w h_eq_hyp_8246) {wl : ℕ} (hwl : w l = ((wl : ℤ) : WithTop ℤ))
    (h_lt_hyp_2196 : 0 < wl) (c : E) (hc : c ∈ F⟮l⟯) (hc0 : c ≠ 0) :
    ∃ z : ℤ, w c = ((z * wl : ℤ) : WithTop ℤ) := by
  obtain ⟨r, s, rfl⟩ := (mem_adjoin_simple_iff F c).1 hc
  have hs : aeval l s ≠ 0 := fun h => hc0 (by rw [h, div_zero])
  have hr : aeval l r ≠ 0 := fun h => hc0 (by rw [h, zero_div])
  have hr0 : r ≠ 0 := fun h => hr (by rw [h, map_zero])
  have hs0 : s ≠ 0 := fun h => hs (by rw [h, map_zero])
  obtain ⟨a, -, ha⟩ := nat_deg_exists_lem_16 hw hwl h_lt_hyp_2196 r hr0
  obtain ⟨b, -, hb⟩ := nat_deg_exists_lem_16 hw hwl h_lt_hyp_2196 s hs0
  refine ⟨(a : ℤ) - b, ?_⟩
  rw [AddValuation.map_div, ha, hb, ← WithTop.LinearOrderedAddCommGroup.coe_sub]
  congr 1
  push_cast; ring

theorem ideal_le_of_prime_lem (hw : AbelianHeightsNs446.G.IsWittSubspacePropPred56 (κ := F) l w h_eq_hyp_8246) {wl : ℕ}
    (hwl : w l = ((wl : ℤ) : WithTop ℤ)) (h_lt_hyp_2196 : 0 < wl) (K0 : IntermediateField F⟮l⟯ E) :
    ∃ e : ℕ, 0 < e ∧ (∀ x ∈ K0, x ≠ 0 → ∃ k : ℤ, w x = (((e : ℤ) * k : ℤ) : WithTop ℤ)) ∧
      ∃ π ∈ K0, π ≠ 0 ∧ w π = ((e : ℤ) : WithTop ℤ) := by
  classical
  have h_ne_zero_hyp_608 : l ≠ 0 := fun h => by
    rw [h, AddValuation.map_zero] at hwl; exact WithTop.top_ne_coe hwl
  have h_eq_hyp_1922 : l ∈ K0 := by
    have := K0.algebraMap_mem (AdjoinSimple.gen F l)
    simpa [AdjoinSimple.coe_gen] using this
  have hex : ∃ n : ℕ, 0 < n ∧ ∃ x ∈ K0, x ≠ 0 ∧ w x = ((n : ℤ) : WithTop ℤ) :=
    ⟨wl, h_lt_hyp_2196, l, h_eq_hyp_1922, h_ne_zero_hyp_608, hwl⟩
  obtain ⟨he0, π, h_step_hyp_30932, nat_deg_lt_fld_2, hπ⟩ := Nat.find_spec hex
  set e := Nat.find hex with he
  refine ⟨e, he0, ?_, π, h_step_hyp_30932, nat_deg_lt_fld_2, hπ⟩
  intro x hx hx0
  obtain ⟨witt_subspace_eq_lem_2366, hm⟩ := matrix_linear_eq_lem_10 (w := w) hx0
  set q := witt_subspace_eq_lem_2366 / (e : ℤ)
  set r := witt_subspace_eq_lem_2366 % (e : ℤ)
  have hr0 : 0 ≤ r := Int.emod_nonneg _ (by exact_mod_cast he0.ne')
  have hr1 : r < e := Int.emod_lt_of_pos _ (by exact_mod_cast he0)
  have hqr : witt_subspace_eq_lem_2366 = e * q + r := (Int.mul_ediv_add_emod witt_subspace_eq_lem_2366 e).symm
  set a := q.toNat
  set b := (-q).toNat
  have hab : q = a - b := (Int.toNat_sub_toNat_neg q).symm
  set x' := x * π ^ b * (π ^ a)⁻¹
  have h_step_hyp_33866 : x' ∈ K0 := K0.mul_mem (K0.mul_mem hx (pow_mem h_step_hyp_30932 b)) (K0.inv_mem (pow_mem h_step_hyp_30932 a))
  have h_log_height_le_hyp_4 : x' ≠ 0 := mul_ne_zero (mul_ne_zero hx0 (pow_ne_zero _ nat_deg_lt_fld_2)) (inv_ne_zero (pow_ne_zero _ nat_deg_lt_fld_2))
  have hwx' : w x' = ((r : ℤ) : WithTop ℤ) := by
    simp only [x', AddValuation.map_mul, AddValuation.map_inv, AddValuation.map_pow, hm, hπ,
      ← WithTop.coe_nsmul, ← WithTop.LinearOrderedAddCommGroup.coe_neg, ← WithTop.coe_add]
    congr 1
    simp only [nsmul_eq_mul]
    rw [hqr, hab]; ring
  by_contra coeff_ne_zero_of_val_lem
  apply coeff_ne_zero_of_val_lem
  refine ⟨q, ?_⟩
  have h_finrank_lt_hyp_28 : r = 0 := by
    by_contra hr
    have hrp : 0 < r.toNat := by omega
    have := Nat.find_min hex (show r.toNat < e by omega)
    exact this ⟨hrp, x', h_step_hyp_33866, h_log_height_le_hyp_4, by rw [hwx', Int.toNat_of_nonneg hr0]⟩
  rw [hm, hqr, h_finrank_lt_hyp_28, add_zero]

theorem finrank_le_lem_18 (hw : AbelianHeightsNs446.G.IsWittSubspacePropPred56 (κ := F) l w h_eq_hyp_8246) {wl : ℕ}
    (hwl : w l = ((wl : ℤ) : WithTop ℤ)) (h_lt_hyp_2196 : 0 < wl) (K0 : IntermediateField F⟮l⟯ E)
    [FiniteDimensional F⟮l⟯ K0] (e : ℕ) (he0 : 0 < e)
    (zmodDef_48 : ∀ x ∈ K0, x ≠ 0 → ∃ k : ℤ, w x = (((e : ℤ) * k : ℤ) : WithTop ℤ))
    (π : E) (h_step_hyp_30932 : π ∈ K0) (nat_deg_lt_fld_2 : π ≠ 0) (hπ : w π = ((e : ℤ) : WithTop ℤ)) :
    wl ≤ e * Module.finrank F⟮l⟯ K0 := by
  classical
  have h_eq_hyp_1922 : l ∈ K0 := by
    have := K0.algebraMap_mem (AdjoinSimple.gen F l)
    simpa [AdjoinSimple.coe_gen] using this
  have h_ne_zero_hyp_608 : l ≠ 0 := fun h => by
    rw [h, AddValuation.map_zero] at hwl; exact WithTop.top_ne_coe hwl
  obtain ⟨kl, artin_galois_exists_lem_838⟩ := zmodDef_48 l h_eq_hyp_1922 h_ne_zero_hyp_608
  rw [hwl] at artin_galois_exists_lem_838
  have h_val_hyp_170 : (wl : ℤ) = e * kl := WithTop.coe_inj.1 artin_galois_exists_lem_838
  set k := wl / e
  have hwk : wl = e * k := by
    have : (e : ℤ) ∣ wl := ⟨kl, h_val_hyp_170⟩
    exact (Nat.mul_div_cancel' (Int.natCast_dvd_natCast.1 this)).symm
  let h_step_hyp_58136 : K0 := ⟨π, h_step_hyp_30932⟩
  have hli : LinearIndependent F⟮l⟯ (fun j : Fin k => h_step_hyp_58136 ^ (j : ℕ)) := by
    rw [linearIndependent_iff']
    intro s g hsum i hi
    by_contra hgi
    let t : Fin k → E := fun j => algebraMap F⟮l⟯ E (g j) * π ^ (j : ℕ)
    have h_sum_mem_hyp_140 : ∑ j ∈ s, t j = 0 := by
      have := congrArg (fun z : K0 => (z : E)) hsum
      simpa [t, Algebra.smul_def] using this
    have hvt : ∀ j, g j ≠ 0 → ∃ z : ℤ, w (t j) = ((e * (k * z + j) : ℤ) : WithTop ℤ) := by
      intro j hj
      have h_le_hyp_1368 : algebraMap F⟮l⟯ E (g j) ≠ 0 := by simpa using hj
      obtain ⟨z, hz⟩ := artin_galois_eq_lem_4232 hw hwl h_lt_hyp_2196 _ (by simp) h_le_hyp_1368
      refine ⟨z, ?_⟩
      simp only [t, AddValuation.map_mul, AddValuation.map_pow, hz, hπ, ← WithTop.coe_nsmul,
        ← WithTop.coe_add]
      congr 1
      rw [nsmul_eq_mul, hwk]; push_cast; ring
    let s' := s.filter (fun j => g j ≠ 0)
    have hs' : s'.Nonempty := ⟨i, Finset.mem_filter.2 ⟨hi, hgi⟩⟩
    obtain ⟨ideal_zmod_eventually_lem, hj0, artin_galois_exists_of_submodule_matrix_lem⟩ := s'.exists_min_image (fun j => w (t j)) hs'
    have h_eq_hyp_5216 := (Finset.mem_filter.1 hj0).1
    have h_eq_hyp_3894 := (Finset.mem_filter.1 hj0).2
    obtain ⟨z0, h_step_hyp_21172⟩ := hvt ideal_zmod_eventually_lem h_eq_hyp_3894
    have htop : w (t ideal_zmod_eventually_lem) ≠ ⊤ := by rw [h_step_hyp_21172]; exact WithTop.coe_ne_top
    have key : w (∑ j ∈ s, t j) = w (t ideal_zmod_eventually_lem) := by
      rw [← Finset.add_sum_erase s t h_eq_hyp_5216]
      apply AddValuation.map_add_eq_of_lt_left
      refine AddValuation.map_lt_sum w htop fun j hj => ?_
      have hjs := Finset.mem_of_mem_erase hj
      have h_eq_hyp_7040 := Finset.ne_of_mem_erase hj
      by_cases h_ne_zero_hyp_298 : g j = 0
      · have : t j = 0 := by simp [t, h_ne_zero_hyp_298]
        rw [this, AddValuation.map_zero]; exact lt_top_iff_ne_top.2 htop
      · have hle := artin_galois_exists_of_submodule_matrix_lem j (Finset.mem_filter.2 ⟨hjs, h_ne_zero_hyp_298⟩)
        refine lt_of_le_of_ne hle fun heq => h_eq_hyp_7040 ?_
        obtain ⟨matrix_linear_mem_lem_1776, matrix_linear_eq_lem_13028⟩ := hvt j h_ne_zero_hyp_298
        rw [h_step_hyp_21172, matrix_linear_eq_lem_13028, WithTop.coe_inj] at heq
        have h2 : (k : ℤ) * z0 + ideal_zmod_eventually_lem = k * matrix_linear_mem_lem_1776 + j :=
          mul_left_cancel₀ (by exact_mod_cast he0.ne') heq
        have h_lt_hyp_910 : ((ideal_zmod_eventually_lem : ℕ) : ℤ) < k := by exact_mod_cast ideal_zmod_eventually_lem.2
        have hjk : ((j : ℕ) : ℤ) < k := by exact_mod_cast j.2
        have m1 : ((k : ℤ) * z0 + ideal_zmod_eventually_lem) % k = ideal_zmod_eventually_lem := by
          rw [add_comm, Int.add_mul_emod_self_left]; exact Int.emod_eq_of_lt (by positivity) h_lt_hyp_910
        have log_sum_prod_exists_lem : ((k : ℤ) * matrix_linear_mem_lem_1776 + j) % k = j := by
          rw [add_comm, Int.add_mul_emod_self_left]; exact Int.emod_eq_of_lt (by positivity) hjk
        rw [h2, log_sum_prod_exists_lem] at m1
        exact Fin.ext (by exact_mod_cast m1)
    rw [h_sum_mem_hyp_140, AddValuation.map_zero] at key
    exact htop key.symm
  have := hli.fintype_card_le_finrank
  rw [Fintype.card_fin] at this
  rw [hwk]
  exact Nat.mul_le_mul_left e this


theorem polynomial_rings_prop_lem_1192 {l x : E}
    (hx : ∀ V : ValuationSubring E, (∀ c : F, algebraMap F E c ∈ V) → l ∈ V → x ∈ V) :
    IsIntegral (Algebra.adjoin F {l}) x := by
  have h := iInf_valuationSubring_superset (K := E) (s := Set.range (algebraMap F E) ∪ {l})
  have hmem : x ∈ (⨅ V : {V : ValuationSubring E //
      Set.range (algebraMap F E) ∪ {l} ⊆ V.toSubring}, V.1.toSubring) := by
    rw [Subring.mem_iInf]
    rintro ⟨V, hV⟩
    exact hx V (fun c => hV (Or.inl ⟨c, rfl⟩)) (hV (Or.inr rfl))
  rw [h, ← Algebra.adjoin_eq_ring_closure] at hmem
  exact hmem

theorem nat_deg_le_lem_18 {l : E} (hl : Transcendental F l) (n : ℕ) (p q : F[X])
    (h : l⁻¹ ^ n * aeval l p = aeval l⁻¹ q) : p.natDegree ≤ n := by
  have h_ne_zero_hyp_608 := artin_galois_ne_zero_lem_386 hl
  by_cases hp : p = 0
  · simp [hp]
  set d := q.natDegree
  letI : Invertible l⁻¹ := invertibleOfNonzero (inv_ne_zero h_ne_zero_hyp_608)
  have hr := eval₂_reflect_mul_pow (algebraMap F E) l⁻¹ d q le_rfl
  rw [invOf_eq_inv, inv_inv] at hr
  have hr' : aeval l (q.reflect d) = l ^ d * aeval l⁻¹ q := by
    rw [aeval_def, aeval_def, ← hr, mul_comm (l ^ d), mul_assoc, ← mul_pow, inv_mul_cancel₀ h_ne_zero_hyp_608,
      one_pow, mul_one]
  have key : aeval l (X ^ d * p) = aeval l (X ^ n * q.reflect d) := by
    rw [map_mul, map_mul, map_pow, map_pow, aeval_X, hr', ← h,
      show l ^ n * (l ^ d * (l⁻¹ ^ n * aeval l p)) = (l ^ n * l⁻¹ ^ n) * (l ^ d * aeval l p) by ring,
      ← mul_pow, mul_inv_cancel₀ h_ne_zero_hyp_608, one_pow, one_mul]
  have hinj := (transcendental_iff_injective.1 hl) key
  have h1 := congrArg natDegree hinj
  rw [natDegree_X_pow_mul d hp] at h1
  have h2 : (X ^ n * q.reflect d).natDegree ≤ n + d := by
    refine (natDegree_mul_le).trans (add_le_add (natDegree_X_pow_le n) ?_)
    have := natDegree_reflect_le (N := d) (p := q); simpa [d] using this
  omega

open scoped IntermediateField.algebraAdjoinAdjoin in
theorem poly_ideal_mem_lem (s : E) : IsPrincipalIdealRing (Algebra.adjoin F {s}) := by
  have hsurj : Function.Surjective
      (aeval (⟨s, Algebra.self_mem_adjoin_singleton F s⟩ : Algebra.adjoin F {s}) :
        F[X] →ₐ[F] Algebra.adjoin F {s}) := by
    rintro ⟨a, ha⟩
    have ha' : a ∈ Algebra.adjoin F {s} := ha
    rw [Algebra.adjoin_singleton_eq_range_aeval] at ha'
    obtain ⟨p, rfl⟩ := ha'
    exact ⟨p, Subtype.ext (by simp [Polynomial.aeval_subalgebra_coe])⟩
  exact IsPrincipalIdealRing.of_surjective _ hsurj

open scoped IntermediateField.algebraAdjoinAdjoin in
theorem coeff_eq_lem_262 {s : E} (z : E) (hint : IsIntegral (Algebra.adjoin F {s}) z) (i : ℕ) :
    ∃ p : F[X], (((minpoly F⟮s⟯ z).coeff i : F⟮s⟯) : E) = aeval s p := by
  haveI := poly_ideal_mem_lem (F := F) s
  rw [minpoly.isIntegrallyClosed_eq_field_fractions' F⟮s⟯ hint, coeff_map]
  set c := (minpoly (Algebra.adjoin F {s}) z).coeff i
  have hc : (c : E) ∈ (aeval s : F[X] →ₐ[F] E).range := by
    rw [← Algebra.adjoin_singleton_eq_range_aeval]; exact c.2
  obtain ⟨p, hp⟩ := hc
  exact ⟨p, by rw [show (aeval s) p = (c : E) from hp]; rfl⟩

open scoped IntermediateField.algebraAdjoinAdjoin in
theorem artin_galois_le_of_val_lem (hl : Transcendental F l) (hw : AbelianHeightsNs446.G.IsWittSubspacePropPred56 (κ := F) l w h_eq_hyp_8246) {wl : ℕ}
    (hwl : w l = ((wl : ℤ) : WithTop ℤ)) (h_lt_hyp_2196 : 0 < wl) (γ : E) (h_le_hyp_8336 : γ ≠ 0)
    (hint : IsIntegral (Algebra.adjoin F {l}) γ)
    (hint' : IsIntegral (Algebra.adjoin F {l⁻¹}) (l⁻¹ ^ 2 * γ))
    (a : ℕ) (h_step_hyp_36414 : w γ = (((a * wl : ℕ) : ℤ) : WithTop ℤ)) :
    a ≤ 2 * (minpoly F⟮l⟯ γ).natDegree := by
  classical
  have h_ne_zero_hyp_608 := artin_galois_ne_zero_lem_386 hl
  haveI := poly_ideal_mem_lem (F := F) l
  set μ := minpoly F⟮l⟯ γ
  have h_step_hyp_13628 : IsIntegral F⟮l⟯ γ := hint.tower_top
  have hc0 : μ.coeff 0 ≠ 0 := minpoly.coeff_zero_ne_zero h_step_hyp_13628 h_le_hyp_8336
  obtain ⟨p0, hp0⟩ := coeff_eq_lem_262 γ hint 0
  have h_le_hyp_11894 : 0 ≤ w γ := by rw [h_step_hyp_36414]; exact_mod_cast Nat.zero_le _
  have IsSumExistsPred28 : w γ ≤ w ((μ.coeff 0 : F⟮l⟯) : E) := by
    have matrix_linear_eq_of_mvpoly_poly_lem_12 := minpoly.aeval F⟮l⟯ γ
    rw [aeval_eq_sum_range, Finset.sum_range_succ'] at matrix_linear_eq_of_mvpoly_poly_lem_12
    have e1 : ((μ.coeff 0 : F⟮l⟯) : E) =
        -∑ i ∈ Finset.range μ.natDegree, μ.coeff (i + 1) • γ ^ (i + 1) := by
      rw [eq_neg_iff_add_eq_zero, add_comm, ← matrix_linear_eq_of_mvpoly_poly_lem_12]
      simp [Algebra.smul_def, μ]
    rw [e1, AddValuation.map_neg]
    apply AddValuation.map_le_sum
    intro i _
    rw [Algebra.smul_def, AddValuation.map_mul, AddValuation.map_pow]
    obtain ⟨pi, hpi⟩ := coeff_eq_lem_262 γ hint (i + 1)
    have h1 : 0 ≤ w (algebraMap F⟮l⟯ E (μ.coeff (i + 1))) := by
      rw [show algebraMap F⟮l⟯ E (μ.coeff (i + 1)) = ((μ.coeff (i + 1) : F⟮l⟯) : E) from rfl, hpi]
      exact AbelianHeightsNs446.G.MatrixLinearLocNs.matrix_linear_le_lem_2344 w l hw.1 hw.2.1 pi
    rw [succ_nsmul]
    exact le_add_of_nonneg_of_le h1 (le_add_of_nonneg_left (nsmul_nonneg h_le_hyp_11894 i))
  set g : F⟮l⟯ := (AdjoinSimple.gen F l)⁻¹ ^ 2
  have hg0 : g ≠ 0 := pow_ne_zero _ (inv_ne_zero (fun h => h_ne_zero_hyp_608 (by
    have := congrArg (fun z : F⟮l⟯ => (z : E)) h; simpa [AdjoinSimple.coe_gen] using this)))
  have polynomial_rings_eq_of_mvpoly_poly_lem_560 : g • γ = l⁻¹ ^ 2 * γ := by
    simp [g, Algebra.smul_def, AdjoinSimple.coe_gen]
  have hμ' : minpoly F⟮l⟯ (g • γ) = μ.scaleRoots g := IsIntegrallyClosed.minpoly_smul hg0 h_step_hyp_13628
  have h_step_hyp_51576 : F⟮l⁻¹⟯ = F⟮l⟯ := le_antisymm
    (adjoin_simple_le_iff.2 (inv_mem (mem_adjoin_simple_self F l)))
    (adjoin_simple_le_iff.2 (by simpa using inv_mem (mem_adjoin_simple_self F l⁻¹)))
  have matrix_linear_mem_lem_1702 : ∀ (PolynomialRingsNs1186 MatrixLinearNs1124 : IntermediateField F E), PolynomialRingsNs1186 = MatrixLinearNs1124 → ∀ z : E,
      (((minpoly PolynomialRingsNs1186 z).coeff 0 : PolynomialRingsNs1186) : E) = (((minpoly MatrixLinearNs1124 z).coeff 0 : MatrixLinearNs1124) : E) := by
    rintro PolynomialRingsNs1186 MatrixLinearNs1124 rfl z; rfl
  obtain ⟨q0, polynomial_rings_eq_lem_1442⟩ := coeff_eq_lem_262 (l⁻¹ ^ 2 * γ) hint' 0
  have hrel : l⁻¹ ^ (2 * μ.natDegree) * aeval l p0 = aeval l⁻¹ q0 := by
    rw [← polynomial_rings_eq_lem_1442, matrix_linear_mem_lem_1702 _ _ h_step_hyp_51576, ← polynomial_rings_eq_of_mvpoly_poly_lem_560, hμ', coeff_scaleRoots, Nat.sub_zero, IntermediateField.coe_mul,
      hp0, IntermediateField.coe_pow]
    simp only [g, IntermediateField.coe_pow, IntermediateField.coe_inv, AdjoinSimple.coe_gen]
    ring
  have IsPolyCoeffNatDegLePred6 := nat_deg_le_lem_18 hl _ p0 q0 hrel
  have h_ne_zero_hyp_286 : p0 ≠ 0 := by
    rintro rfl
    apply hc0
    have : ((μ.coeff 0 : F⟮l⟯) : E) = 0 := by rw [hp0, map_zero]
    exact_mod_cast this
  obtain ⟨k, hk, hwk⟩ := nat_deg_exists_lem_16 hw hwl h_lt_hyp_2196 p0 h_ne_zero_hyp_286
  rw [hp0, hwk, h_step_hyp_36414] at IsSumExistsPred28
  have h3 : a * wl ≤ k * wl := by exact_mod_cast IsSumExistsPred28
  have := Nat.le_of_mul_le_mul_right h3 h_lt_hyp_2196
  omega

end Val

end

end AbelianHeightsNs446.L.ArtinGaloisNs2578
