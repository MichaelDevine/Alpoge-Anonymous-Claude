import Proofs.CoreArithmetic.CoreArithmeticNs3800CoreArithmetic2200

noncomputable section

open scoped LaurentSeries
open IsLocalRing

namespace Arithmetic2.MilnorWood.Genus.PolynomialRingsNs50.MatrixLinearNs2110

open Arithmetic2.MilnorWood.Genus Arithmetic2.MilnorWood.Genus.PolynomialRingsNs50.CoreArithmeticNs3800

variable {O K : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field K] [Algebra O K]
  [IsFractionRing O K]


theorem submodule_exists_lem_8 {g : ℕ} (C : CoreArithmeticNs2430 K g) (hg : 0 < g)
    (hy : ∀ j ∈ Set.Icc (2 * g) (4 * g), ∃ y ∈ C.ring, CoreArithmeticEchelonNs2 j y ∧ ConvexMeasureNs78 (algebraMap O K).range y)
    (Cb : CoreArithmeticNs2430 (ResidueField O) g) (h_step_hyp_9860 : Cb.CoreArithmeticModelNs) (h_eq_hyp_6296 : Cb.PolynomialRingsNs34) (h_step_hyp_3260 : Cb.ring = core_arithmetic_le_lem_82 C.ring)
    (j N : ℕ) (hj : j ∉ Cb.card_le_of_prime_lem_16) (h_le_hyp_8252 : j ≤ N) (hN : 2 * g ≤ N + 1) :
    ∃ e : O⸨X⸩, e.map (algebraMap O K) ∈ C.ring ∧ (∀ n < -(N : ℤ), e.coeff n = 0) ∧
      ∀ i ∉ Cb.card_le_of_prime_lem_16, i ≤ N → e.coeff (-(i : ℤ)) = if i = j then 1 else 0 := by
  classical
  set T : Finset ℕ := (Finset.range (N + 1)).filter (· ∉ Cb.card_le_of_prime_lem_16) with hT
  have hlift : ∀ l : T, ∃ y : O⸨X⸩, y.map (algebraMap O K) ∈ C.ring ∧ y.map (residue O) = Cb.f l ∧
      ∀ n < -(N : ℤ), y.coeff n = 0 := by
    intro l
    have hl := Finset.mem_filter.1 l.2
    have h_log_ne_zero_hyp := Finset.mem_range.1 hl.1
    refine core_arithmetic_prop_lem_1474 C hg hy ?_ N hN ?_
    · rw [← h_step_hyp_3260]; exact Algebra.subset_adjoin ⟨l, rfl⟩
    · intro n hn
      have := h_eq_hyp_6296 l (n + l) (by omega)
      simpa [CoreArithmeticNs2430.c] using this
  choose y hyA hyr h_le_hyp_5110 using hlift
  let M : Matrix T T O := Matrix.of fun l i => (y l).coeff (-(i : ℤ))
  have hMr : M.map (residue O) = 1 := by
    ext l i
    simp only [M, Matrix.map_apply, Matrix.of_apply, Matrix.one_apply]
    have := congrArg (fun z => HahnSeries.coeff z (-((i : ℕ) : ℤ))) (hyr l)
    simp only [HahnSeries.map_coeff] at this
    rw [this, h_step_hyp_9860.mvpoly_poly_submodule_exists_lem_28 l (Finset.mem_filter.1 l.2).2 i (Finset.mem_filter.1 i.2).2]
    by_cases h : l = i
    · subst h; simp
    · have h' : (i : ℕ) ≠ l := fun e => h (Subtype.ext e.symm)
      simp [h, h']
  have diff_det_eq_of_matrix_lem_6 : IsUnit M.det := by
    have h1 : residue O M.det = 1 := by
      rw [RingHom.map_det, RingHom.mapMatrix_apply, hMr, Matrix.det_one]
    exact (IsLocalRing.residue_ne_zero_iff_isUnit _).1 (by rw [h1]; exact one_ne_zero)
  have hinv : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M diff_det_eq_of_matrix_lem_6
  let artinGaloisDef_534 : T := ⟨j, Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hj⟩⟩
  have h_step_hyp_40776 : ∀ n, (∑ l, HahnSeries.C (M⁻¹ artinGaloisDef_534 l) * y l).coeff n = ∑ l, M⁻¹ artinGaloisDef_534 l * (y l).coeff n := by
    intro n
    rw [HahnSeries.coeff_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul]
  refine ⟨∑ l, HahnSeries.C (M⁻¹ artinGaloisDef_534 l) * y l, ?_, ?_, ?_⟩
  · have : (∑ l, HahnSeries.C (M⁻¹ artinGaloisDef_534 l) * y l).map (algebraMap O K) =
        ∑ l, HahnSeries.C (algebraMap O K (M⁻¹ artinGaloisDef_534 l)) * (y l).map (algebraMap O K) := by
      change coreArithmeticDef_2200 (algebraMap O K) _ = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [map_mul]
      congr 1
      exact HahnSeries.map_C _ _
    rw [this]
    refine Subalgebra.sum_mem _ fun l _ => Subalgebra.mul_mem _ ?_ (hyA l)
    rw [HahnSeries.C_apply, ← matrix_linear_le_lem_1900]
    exact Subalgebra.algebraMap_mem _ _
  · intro n hn
    rw [h_step_hyp_40776]
    exact Finset.sum_eq_zero fun l _ => by rw [h_le_hyp_5110 l n hn, mul_zero]
  · intro i hi convexMeasureDef_912
    have h_mem_hyp_4128 : i ∈ T := Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hi⟩
    rw [h_step_hyp_40776]
    have := congrFun (congrFun hinv artinGaloisDef_534) ⟨i, h_mem_hyp_4128⟩
    rw [Matrix.mul_apply] at this
    simp only [M, Matrix.of_apply] at this
    rw [this, Matrix.one_apply]
    by_cases h : i = j
    · subst h; simp [artinGaloisDef_534]
    · have h' : artinGaloisDef_534 ≠ ⟨i, h_mem_hyp_4128⟩ := fun e => h (congrArg Subtype.val e).symm
      simp [h, h']


private theorem matrix_linear_eq_of_inj_card_lem {g : ℕ} (G : Finset ℕ) (hG : G.card = g) (h_mem_hyp_3442 : ∀ i ∈ G, 1 ≤ i ∧ i < 2 * g) :
    (∀ a : Fin g, Nat.nth (· ∉ G) a ∉ G ∧ Nat.nth (· ∉ G) a < 2 * g) ∧
    Function.Injective (fun a : Fin g => Nat.nth (· ∉ G) a) ∧
    ∀ i < 2 * g, i ∉ G → ∃ a : Fin g, Nat.nth (· ∉ G) a = i := by
  classical
  have hinf : (Set.ofPred (· ∉ G)).Infinite := by
    have : Set.ofPred (· ∉ G) = (↑G : Set ℕ)ᶜ := rfl
    rw [this]; exact G.finite_toSet.infinite_compl
  have h_card_hyp_132 : Nat.count (· ∉ G) (2 * g) = g := by
    rw [Nat.count_eq_card_filter_range, Finset.filter_not, Finset.card_sdiff]
    have hsub : G ⊆ Finset.range (2 * g) := fun i hi => Finset.mem_range.2 (h_mem_hyp_3442 i hi).2
    have : Finset.filter (· ∈ G) (Finset.range (2 * g)) = G := by
      ext i; simp only [Finset.mem_filter, Finset.mem_range]
      exact ⟨fun h => h.2, fun h => ⟨(h_mem_hyp_3442 i h).2, h⟩⟩
    rw [this, Finset.card_range, Finset.inter_eq_left.2 hsub, hG]
    omega
  refine ⟨fun a => ⟨Nat.nth_mem_of_infinite hinf a, Nat.nth_lt_of_lt_count (by rw [h_card_hyp_132]; exact a.2)⟩,
    fun a b h => Fin.ext (Nat.nth_injective hinf h), fun i hi h_le_hyp_4752 => ?_⟩
  refine ⟨⟨Nat.count (· ∉ G) i, ?_⟩, Nat.nth_count h_le_hyp_4752⟩
  rw [← h_card_hyp_132]; exact Nat.count_strict_mono h_le_hyp_4752 hi

private theorem matrix_linear_eq_of_coeff_sum_lem {R : Type} [CommRing R] {g : ℕ} (D : CoreArithmeticNs2430 R g) (hD : D.CoreArithmeticModelNs)
    (hb : ∀ y : R⸨X⸩, y ∈ D.ring ↔ y = ∑ᶠ l : ℕ, y.coeff (-(l : ℤ)) • D.f l) {y : R⸨X⸩} (hy : y ∈ D.ring) (j : ℕ)
    (hyc : ∀ l ∉ D.card_le_of_prime_lem_16, y.coeff (-(l : ℤ)) = if l = j then 1 else 0) (hj : j ∉ D.card_le_of_prime_lem_16) : y = D.f j := by
  rw [(hb y).1 hy, finsum_eq_single _ j]
  · rw [hyc j hj, if_pos rfl, one_smul]
  · intro l hl
    by_cases h_eq_hyp_7112 : l ∈ D.card_le_of_prime_lem_16
    · rw [hD.zero l h_eq_hyp_7112, smul_zero]
    · rw [hyc l h_eq_hyp_7112, if_neg hl, zero_smul]

private theorem submodule_mem_of_coeff_sum_lem {g : ℕ} {C : CoreArithmeticNs2430 K g} (hg : 0 < g) (hC : C.CoreArithmeticModelNs)
    (hb : ∀ y : K⸨X⸩, y ∈ C.ring ↔ y = ∑ᶠ l : ℕ, y.coeff (-(l : ℤ)) • C.f l)
    (hsurj : ∀ i < 2 * g, i ∉ C.card_le_of_prime_lem_16 → ∃ a : Fin g, Nat.nth (· ∉ C.card_le_of_prime_lem_16) a = i)
    {y : K⸨X⸩} (hy : y ∈ C.ring) (polynomial_rings_le_of_mvpoly_poly_lem_152 : ∀ n < -((2 * g - 1 : ℕ) : ℤ), y.coeff n = 0) :
    y ∈ Submodule.span K (Set.range fun a : Fin g => C.f (Nat.nth (· ∉ C.card_le_of_prime_lem_16) a)) := by
  classical
  rw [(hb y).1 hy, finsum_eq_sum_of_support_subset _ (s := Finset.range (2 * g))]
  · refine Submodule.sum_mem _ fun l hl => ?_
    have hl := Finset.mem_range.1 hl
    by_cases h_eq_hyp_7112 : l ∈ C.card_le_of_prime_lem_16
    · rw [hC.zero l h_eq_hyp_7112, smul_zero]; exact Submodule.zero_mem _
    · obtain ⟨a, ha⟩ := hsurj l hl h_eq_hyp_7112
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, by simp [ha]⟩)
  · intro l hl
    simp only [Function.mem_support] at hl
    simp only [Finset.coe_range, Set.mem_Iio]
    by_contra h
    exact hl (by rw [polynomial_rings_le_of_mvpoly_poly_lem_152 _ (by omega), zero_smul])

private theorem coeff_eq_lem_218 {R : Type} [CommRing R] (σ : O →+* R) (S : Finset ℕ) {e : O⸨X⸩} {j N : ℕ}
    (h_le_hyp_8252 : j ≤ N) (heN : ∀ n < -(N : ℤ), e.coeff n = 0)
    (artin_galois_eq_lem_7246 : ∀ i ∉ S, i ≤ N → e.coeff (-(i : ℤ)) = if i = j then 1 else 0) :
    ∀ l ∉ S, (e.map σ).coeff (-(l : ℤ)) = if l = j then 1 else 0 := by
  intro l hl
  simp only [HahnSeries.map_coeff]
  by_cases h_log_ne_zero_hyp : l ≤ N
  · rw [artin_galois_eq_lem_7246 l hl h_log_ne_zero_hyp]; split_ifs <;> simp
  · rw [heN _ (by omega), if_neg (by omega), map_zero]

theorem matrix_linear_eq_lem_4420 (hS : WittSubspaceNs56) {g : ℕ} (C : CoreArithmeticNs2430 K g) (hg : 0 < g) (hC : C.CoreArithmeticModelNs)
    (hy : ∀ j ∈ Set.Icc (2 * g) (4 * g), ∃ y ∈ C.ring, CoreArithmeticEchelonNs2 j y ∧ ConvexMeasureNs78 (algebraMap O K).range y)
    (Cb : CoreArithmeticNs2430 (ResidueField O) g) (h_step_hyp_9860 : Cb.CoreArithmeticModelNs) (h_eq_hyp_6296 : Cb.PolynomialRingsNs34) (h_step_hyp_3260 : Cb.ring = core_arithmetic_le_lem_82 C.ring) :
    ∃ C' : CoreArithmeticNs2430 K g, C'.CoreArithmeticModelNs ∧ C'.card_le_of_prime_lem_16 = Cb.card_le_of_prime_lem_16 ∧ C'.ring = C.ring ∧
      ∀ j, ∃ y : O⸨X⸩, y.map (algebraMap O K) = C'.f j ∧ y.map (residue O) = Cb.f j := by
  classical
  set S := Cb.card_le_of_prime_lem_16 with h_step_hyp_43226
  obtain ⟨h_step_hyp_20084, h_step_hyp_35730, h_step_hyp_49470⟩ := matrix_linear_eq_of_inj_card_lem S h_step_hyp_9860.card h_step_hyp_9860.range
  obtain ⟨h_mem_hyp_1054, h_inj_hyp_346, h_step_hyp_30180⟩ := matrix_linear_eq_of_inj_card_lem C.card_le_of_prime_lem_16 hC.card hC.range
  have h_mem_hyp_2310 := (hS.val_fld_5560 K g C hC).1
  have hE : ∀ b : Fin g, ∃ e : O⸨X⸩, e.map (algebraMap O K) ∈ C.ring ∧
      (∀ n < -((2 * g - 1 : ℕ) : ℤ), e.coeff n = 0) ∧
      ∀ i ∉ S, i ≤ 2 * g - 1 → e.coeff (-(i : ℤ)) = if i = Nat.nth (· ∉ S) b then 1 else 0 := fun b =>
    submodule_exists_lem_8 C hg hy Cb h_step_hyp_9860 h_eq_hyp_6296 h_step_hyp_3260 _ _ (h_step_hyp_20084 b).1 (by have := (h_step_hyp_20084 b).2; omega) (by omega)
  choose e h_step_hyp_44916 heN artin_galois_eq_lem_7246 using hE
  set E : Fin g → K⸨X⸩ := fun b => (e b).map (algebraMap O K) with h_step_hyp_46612
  have h_closed_hyp_24 : ∀ b, ∀ l ∉ S, (E b).coeff (-(l : ℤ)) = if l = Nat.nth (· ∉ S) b then 1 else 0 := fun b =>
    coeff_eq_lem_218 _ S (by have := (h_step_hyp_20084 b).2; omega) (heN b) (artin_galois_eq_lem_7246 b)
  set V := Submodule.span K (Set.range fun a : Fin g => C.f (Nat.nth (· ∉ C.card_le_of_prime_lem_16) a)) with hV
  have h_le_hyp_11556 : Submodule.span K (Set.range E) ≤ V := by
    rw [Submodule.span_le]
    rintro _ ⟨b, rfl⟩
    refine submodule_mem_of_coeff_sum_lem hg hC h_mem_hyp_2310 h_step_hyp_30180 (h_step_hyp_44916 b) fun n hn => ?_
    simp only [h_step_hyp_46612, HahnSeries.map_coeff, heN b n hn, map_zero]
  have h_lin_indep_hyp_76 : LinearIndependent K E := by
    rw [Fintype.linearIndependent_iff]
    intro β hβ b
    have := congrArg (fun z : K⸨X⸩ => z.coeff (-((Nat.nth (· ∉ S) b : ℕ) : ℤ))) hβ
    simp only [HahnSeries.coeff_sum, HahnSeries.coeff_smul, smul_eq_mul, HahnSeries.coeff_zero] at this
    rw [Finset.sum_eq_single b] at this
    · rw [h_closed_hyp_24 b _ (h_step_hyp_20084 b).1, if_pos rfl, mul_one] at this; exact this
    · intro b' _ hb'
      rw [h_closed_hyp_24 b' _ (h_step_hyp_20084 b).1, if_neg (fun h => hb' (h_step_hyp_35730 h).symm), mul_zero]
    · simp
  have h_mem_hyp_2074 : Submodule.span K (Set.range E) = V := by
    have : FiniteDimensional K V := FiniteDimensional.span_of_finite K (Set.finite_range _)
    refine Submodule.eq_of_le_of_finrank_le h_le_hyp_11556 ?_
    rw [finrank_span_eq_card h_lin_indep_hyp_76]
    exact finrank_range_le_card (R := K) (fun a : Fin g => C.f (Nat.nth (· ∉ C.card_le_of_prime_lem_16) a))
  have hunit : IsUnit (C.mvpolyPolyMatrixDef_90 (AlgEquiv.refl : K⸨X⸩ ≃ₐ[K] K⸨X⸩) S) := by
    rw [isUnit_iff_ne_zero]
    intro h0
    obtain ⟨v, abs_sum_le_lem_246, core_arithmetic_eq_lem_15176⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h0
    apply abs_sum_le_lem_246
    set w := ∑ a, v a • C.f (Nat.nth (· ∉ C.card_le_of_prime_lem_16) a) with hw
    have hwV : w ∈ Submodule.span K (Set.range E) := by
      rw [h_mem_hyp_2074]
      exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
    obtain ⟨β, hβ⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 hwV
    have h_ne_zero_hyp_1696 : β = 0 := by
      funext b
      have h1 := congrFun core_arithmetic_eq_lem_15176 b
      simp only [Matrix.vecMul, dotProduct, CoreArithmeticNs2430.mvpolyPolyMatrixDef_90, Matrix.of_apply, AlgEquiv.coe_refl, id_eq,
        Pi.zero_apply] at h1
      have h2 := congrArg (fun z : K⸨X⸩ => z.coeff (-((Nat.nth (· ∉ S) b : ℕ) : ℤ))) hβ
      simp only [hw, HahnSeries.coeff_sum, HahnSeries.coeff_smul, smul_eq_mul] at h2
      rw [Finset.sum_eq_single b] at h2
      · rw [h_closed_hyp_24 b _ (h_step_hyp_20084 b).1, if_pos rfl, mul_one] at h2
        rw [h2]
        simpa using h1
      · intro b' _ hb'
        rw [h_closed_hyp_24 b' _ (h_step_hyp_20084 b).1, if_neg (fun h => hb' (h_step_hyp_35730 h).symm), mul_zero]
      · simp
    have hw0 : w = 0 := by rw [← hβ, h_ne_zero_hyp_1696]; simp
    funext a
    have := congrArg (fun z : K⸨X⸩ => z.coeff (-((Nat.nth (· ∉ C.card_le_of_prime_lem_16) a : ℕ) : ℤ))) hw0
    simp only [hw, HahnSeries.coeff_sum, HahnSeries.coeff_smul, smul_eq_mul, HahnSeries.coeff_zero] at this
    rw [Finset.sum_eq_single a] at this
    · rw [hC.mvpoly_poly_submodule_exists_lem_28 _ (h_mem_hyp_1054 a).1 _ (h_mem_hyp_1054 a).1, if_pos rfl, mul_one] at this; exact this
    · intro a' _ ha'
      rw [hC.mvpoly_poly_submodule_exists_lem_28 _ (h_mem_hyp_1054 a').1 _ (h_mem_hyp_1054 a).1, if_neg (fun h => ha' (h_inj_hyp_346 h).symm), mul_zero]
    · simp
  obtain ⟨C', hC', h_step_hyp_30238, hiso⟩ := (hS.move K g C 1 AlgEquiv.refl S hC (hS.val_fld_4804 K).1
    ⟨h_step_hyp_9860.card, h_step_hyp_9860.range⟩).1 hunit
  have h_eq_hyp_6194 : C'.ring = C.ring := by
    rw [← hiso.2]
    ext x
    simp [Subalgebra.mem_map]
  have h_eq_hyp_3788 := (hS.val_fld_5560 K g C' hC').1
  have h_eq_hyp_7764 := (hS.val_fld_5560 (ResidueField O) g Cb h_step_hyp_9860).1
  refine ⟨C', hC', h_step_hyp_30238, h_eq_hyp_6194, fun j => ?_⟩
  by_cases hj : j ∈ S
  · refine ⟨0, ?_, ?_⟩
    · rw [hC'.zero j (h_step_hyp_30238 ▸ hj)]; ext; simp
    · rw [h_step_hyp_9860.zero j hj]; ext; simp
  · obtain ⟨e, h_step_hyp_44916, heN, artin_galois_eq_lem_7246⟩ := submodule_exists_lem_8 C hg hy Cb h_step_hyp_9860 h_eq_hyp_6296 h_step_hyp_3260 j (max j (2 * g - 1)) hj
      (le_max_left _ _) (by omega)
    refine ⟨e, ?_, ?_⟩
    · refine matrix_linear_eq_of_coeff_sum_lem C' hC' h_eq_hyp_3788 (h_eq_hyp_6194 ▸ h_step_hyp_44916) j ?_ (h_step_hyp_30238 ▸ hj)
      rw [h_step_hyp_30238]
      exact coeff_eq_lem_218 _ S (le_max_left _ _) heN artin_galois_eq_lem_7246
    · refine matrix_linear_eq_of_coeff_sum_lem Cb h_step_hyp_9860 h_eq_hyp_7764 (h_step_hyp_3260 ▸ ⟨e, h_step_hyp_44916, rfl⟩) j ?_ hj
      exact coeff_eq_lem_218 _ S (le_max_left _ _) heN artin_galois_eq_lem_7246

end Arithmetic2.MilnorWood.Genus.PolynomialRingsNs50.MatrixLinearNs2110
