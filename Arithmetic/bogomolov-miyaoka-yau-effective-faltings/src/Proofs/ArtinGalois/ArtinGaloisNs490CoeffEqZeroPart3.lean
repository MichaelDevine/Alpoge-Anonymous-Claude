import Proofs.WittSubspace.ArtinGaloisNs490FinrankEq

noncomputable section

namespace Arithmetic2.MilnorWood.ArtinGaloisNs490

open NumberField Module Polynomial MeasureTheory Height IntermediateField Filter
open scoped LaurentSeries ENNReal Real
open Arithmetic2.MilnorWood.Field Arithmetic2.MilnorWood.Genus

namespace ArtinGaloisNs1496

theorem coeff_eq_zero_lem_180 {k : Type} [Field k] (s : PowerSeries k)
    (hs : PowerSeries.constantCoeff s ≠ 0) :
    (HahnSeries.ofPowerSeries ℤ k s).order = 0 ∧
      (HahnSeries.ofPowerSeries ℤ k s).coeff 0 = PowerSeries.constantCoeff s := by
  have hc : (HahnSeries.ofPowerSeries ℤ k s).coeff 0 = PowerSeries.constantCoeff s := by
    have := HahnSeries.ofPowerSeries_apply_coeff (Γ := ℤ) s 0
    simpa using this
  have hc' : (HahnSeries.ofPowerSeries ℤ k s).coeff 0 ≠ 0 := by rw [hc]; exact hs
  refine ⟨le_antisymm (HahnSeries.order_le_of_coeff_ne_zero hc') ?_, hc⟩
  have coeff_ne_zero_of_val_lem : HahnSeries.ofPowerSeries ℤ k s ≠ 0 := fun h => hc' (by rw [h]; rfl)
  by_contra hlt
  push Not at hlt
  obtain ⟨i, hi, hci⟩ := (HahnSeries.order_lt_iff_exists coeff_ne_zero_of_val_lem).1 hlt
  apply hci
  rw [HahnSeries.ofPowerSeries_apply]
  apply HahnSeries.embDomain_of_notMem_range
  rintro ⟨n, hn⟩
  simp at hn
  omega

def polyDef (k : Type) [Field k] : k[X] →ₐ[k] k⸨X⸩ :=
  Polynomial.aeval (HahnSeries.single 1 1)

theorem artin_galois_eq_lem_110 {k : Type} [Field k] (p : k[X]) :
    polyDef k p = HahnSeries.ofPowerSeries ℤ k (p : PowerSeries k) := by
  have e : (polyDef k : k[X] →+* k⸨X⸩) =
      (HahnSeries.ofPowerSeries ℤ k).comp Polynomial.coeToPowerSeries.ringHom := by
    apply Polynomial.ringHom_ext
    · intro a
      simp [polyDef, LaurentSeries.algebraMap_apply]
    · simp [polyDef]
  exact DFunLike.congr_fun e p

def shift {k : Type} [Field k] (a : k) : k[X] →ₐ[k] k⸨X⸩ :=
  (polyDef k).comp (Polynomial.aeval (X + C a))

theorem witt_teichmuller_poly_eq_lem_2 {k : Type} [Field k] (a : k) :
    shift a X = algebraMap k k⸨X⸩ a + HahnSeries.single 1 1 := by
  simp [shift, artin_galois_eq_lem_110, Polynomial.coe_X, Polynomial.coe_C,
    LaurentSeries.algebraMap_apply, add_comm]

theorem polynomial_rings_eventually_of_mvpoly_poly_lem_4 {k K : Type} [Field k] [Field K] [Algebra k K] (j : K →ₐ[k] k⸨X⸩) (x : K)
    (a : k) (hj : j x = algebraMap k k⸨X⸩ a + HahnSeries.single 1 1) (p : k[X])
    (hp : p.eval a ≠ 0) : (j (aeval x p)).order = 0 ∧ (j (aeval x p)).coeff 0 = p.eval a := by
  have e : j (aeval x p) =
      HahnSeries.ofPowerSeries ℤ k ((aeval (X + C a) p : k[X]) : PowerSeries k) := by
    rw [← Polynomial.aeval_algHom_apply, hj, ← witt_teichmuller_poly_eq_lem_2, Polynomial.aeval_algHom_apply,
      Polynomial.aeval_X_left_apply, shift, AlgHom.comp_apply, artin_galois_eq_lem_110]
  have h0 : PowerSeries.constantCoeff ((aeval (X + C a) p : k[X]) : PowerSeries k) =
      p.eval a := by
    rw [Polynomial.constantCoeff_coe, coeff_zero_eq_eval_zero, ← comp_eq_aeval, eval_comp]
    simp
  rw [e, ← h0]
  exact coeff_eq_zero_lem_180 _ (by rw [h0]; exact hp)

theorem finrank_eq_lem_194 {k E K' : Type} [Field k] [Field E] [Field K'] [Algebra k E] [Algebra E K']
    [Algebra k K'] [IsScalarTower k E K'] (x : E) :
    finrank k⟮algebraMap E K' x⟯ K' = finrank k⟮x⟯ E * finrank E K' := by
  let φ := IsScalarTower.toAlgHom k E K'
  have mvpoly_poly_coeff_eq_lem_106 : k⟮x⟯.map φ = k⟮algebraMap E K' x⟯ := by
    rw [IntermediateField.adjoin_map, Set.image_singleton]; rfl
  rw [Module.finrank_mul_finrank]
  let i : k⟮x⟯ ≃+* k⟮algebraMap E K' x⟯ :=
    ((k⟮x⟯.equivMap φ).trans (IntermediateField.equivOfEq mvpoly_poly_coeff_eq_lem_106)).toRingEquiv
  exact (Algebra.finrank_eq_of_equiv_equiv i (RingEquiv.refl K') (by ext; rfl)).symm

theorem witt_subspace_eq_of_mvpoly_poly_lem_66 {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (z : A) (p : ℤ[X]) :
    φ (aeval z p) = aeval (φ z) p :=
  (Polynomial.aeval_algHom_apply φ.toIntAlgHom z p).symm

theorem nat_deg_eq_lem_112 {k : Type} [Field k] :
    ((X ^ 3 - 2 : ℤ[X]).map (Int.castRingHom k)).natDegree = 3 := by
  have : ((X ^ 3 - 2 : ℤ[X]).map (Int.castRingHom k)) = X ^ 3 - C 2 := by
    simp [map_ofNat C 2]
  rw [this, natDegree_X_pow_sub_C]

theorem nat_deg_eq_lem_206 {k : Type} [Field k] (n : ℕ) (hn : 0 < n) :
    ((artin_galois_eq_lem_34 n).map (Int.castRingHom k)).natDegree = n := by
  have : ((artin_galois_eq_lem_34 n).map (Int.castRingHom k)) = (X - C 3) ^ n + 1 := by
    simp [artin_galois_eq_lem_34, map_ofNat C 3]
  rw [this]
  have hm : ((X - C (3 : k)) ^ n).natDegree = n := by
    rw [natDegree_pow, natDegree_X_sub_C, mul_one]
  rw [natDegree_add_eq_left_of_natDegree_lt (by rw [hm, natDegree_one]; exact hn), hm]

theorem artin_galois_prop_of_separable_lem_2 {k E : Type} [Field k] [PerfectField k] [Field E] [Algebra k E]
    (h_step_hyp_36616 : IsWittSubspaceExistsPred152) (h_step_hyp_57932 : PolynomialRingsNs74) (h_step_hyp_1046 : ArtinGaloisNs840) (h_step_hyp_56954 : WittSubspaceStruct160)
    (h_step_hyp_29316 : IsCoeffExistsPred24) (h_step_hyp_56836 : ArtinGaloisNs1106) (n : ℕ) (hn : 0 < n) (N : ℤ)
    (hN : ∀ (κ : Type) [Field κ], (N : κ) ≠ 0 →
      (10 : κ) ≠ 0 ∧ (((X ^ 3 - 2) * artin_galois_eq_lem_34 n).map (Int.castRingHom κ)).Separable)
    (hk : (N : k) ≠ 0) (x y : E)
    (hxy : WittSubspaceNs232 ((X ^ 3 - 2 : ℤ[X]).map (Int.castRingHom k)) x y)
    (a b c : k) (hb : b ≠ 0) (hc : c ≠ 0) (hab : b ^ 2 = a ^ 3 - 2)
    (hac : c ^ 2 = aeval a (artin_galois_eq_lem_34 n)) :
    ∃ (K' : Type) (_ : Field K') (_ : Algebra E K') (_ : Algebra k K')
      (_ : IsScalarTower k E K') (w : K') (j : K' →ₐ[k] k⸨X⸩),
      ArtinGaloisNs490.IsFinrankEqPred 2 (aeval x (artin_galois_eq_lem_34 n)) w ∧
      (algebraMap E K' y) ^ 2 = (algebraMap E K' x) ^ 3 - 2 ∧
      w ^ 2 = aeval (algebraMap E K' x) (artin_galois_eq_lem_34 n) ∧
      IsCoeffNeZeroPred4 j (algebraMap E K' x) (algebraMap E K' y) a b ∧ IsCoeffNeZeroPred4 j (algebraMap E K' x) w a c ∧
      finrank k⟮algebraMap E K' x⟯ K' = 4 ∧ IsFinrankEventuallyPred k K' (n + 1) := by
  obtain ⟨h_step_hyp_48100, hsep⟩ := hN k hk
  have h2 : (2 : k) ≠ 0 := fun h => h_step_hyp_48100 (by rw [show (10 : k) = 5 * 2 by norm_num, h, mul_zero])
  set G := (X ^ 3 - 2 : ℤ[X]).map (Int.castRingHom k) with hG
  set H := (artin_galois_eq_lem_34 n).map (Int.castRingHom k) with hH
  have hGH : (G * H).Separable := by rw [hG, hH, ← Polynomial.map_mul]; exact hsep
  have h_supp_le_hyp_2 : G.natDegree = 3 := nat_deg_eq_lem_112
  have h_tot_deg_hyp_2 : 0 < H.natDegree := by rw [hH, nat_deg_eq_lem_206 n hn]; exact hn
  have h_step_hyp_45232 : ∀ (A : Type) [CommRing A] [Algebra k A] (z : A),
      aeval z H = aeval z (artin_galois_eq_lem_34 n) := by
    intro A _ _ z; rw [hH, ← algebraMap_int_eq, aeval_map_algebraMap]
  have h_ne_zero_hyp_1812 : aeval x G = x ^ 3 - 2 := by
    rw [hG, ← algebraMap_int_eq, aeval_map_algebraMap]; simp [map_ofNat]
  have h_step_hyp_56518 : ArtinGaloisNs2296 2 (aeval x (artin_galois_eq_lem_34 n)) := by
    rw [← h_step_hyp_45232]; exact (h_step_hyp_56836 k E E G H x y inferInstance h2 hGH h_supp_le_hyp_2 h_tot_deg_hyp_2 hxy).1
  obtain ⟨K', _, _, w, hw⟩ := h_step_hyp_56954 E 2 (aeval x (artin_galois_eq_lem_34 n)) two_pos h_step_hyp_56518
  letI : Algebra k K' := ((algebraMap E K').comp (algebraMap k E)).toAlgebra
  haveI : IsScalarTower k E K' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have h_lt_hyp_2122 : 0 < G.natDegree := by rw [h_supp_le_hyp_2]; norm_num
  obtain ⟨j, hj⟩ := h_step_hyp_36616 k E G x y h2 hGH.of_mul_left h_lt_hyp_2122 hxy a b hb (by rw [hab, hG]; simp)
  have h_analytic_hyp_18 : H.eval a = c ^ 2 := by rw [← coe_aeval_eq_eval, h_step_hyp_45232, hac]
  obtain ⟨h_step_hyp_30152, h_step_hyp_40776⟩ := polynomial_rings_eventually_of_mvpoly_poly_lem_4 j x a hj.1 H (by rw [h_analytic_hyp_18]; exact pow_ne_zero 2 hc)
  rw [h_step_hyp_45232] at h_step_hyp_30152 h_step_hyp_40776
  obtain ⟨j', h_step_hyp_5460, h_step_hyp_48262, h_step_hyp_61824⟩ := h_step_hyp_29316 k E K' 2 (aeval x (artin_galois_eq_lem_34 n)) w j c
    (by exact_mod_cast h2) hw hc h_step_hyp_30152 (by rw [h_step_hyp_40776, h_analytic_hyp_18])
  have hfin : finrank k⟮algebraMap E K' x⟯ K' = 4 := by
    rw [finrank_eq_lem_194, (h_step_hyp_57932 k E G x y h2 hGH.of_mul_left h_lt_hyp_2122 hxy).1, hw.2.2]
  have hfd : FiniteDimensional k⟮algebraMap E K' x⟯ K' :=
    Module.finite_of_finrank_pos (by rw [hfin]; norm_num)
  have hunif : ∃ t, (j' t).order = 1 := by
    refine ⟨algebraMap E K' x - algebraMap k K' a, ?_⟩
    rw [map_sub, h_step_hyp_5460, hj.1, AlgHom.commutes, add_sub_cancel_left,
      HahnSeries.order_single one_ne_zero]
  obtain ⟨g, hg⟩ := h_step_hyp_1046 k K' (algebraMap E K' x) j' hfd hunif
  have hwH : ArtinGaloisNs490.IsFinrankEqPred 2 (aeval x H) w := by rw [h_step_hyp_45232]; exact hw
  have hgn := (h_step_hyp_56836 k E K' G H x y inferInstance h2 hGH h_supp_le_hyp_2 h_tot_deg_hyp_2 hxy).2 w g hwH hg
  rw [hH, nat_deg_eq_lem_206 n hn] at hgn
  have hy2 : (algebraMap E K' y) ^ 2 = (algebraMap E K' x) ^ 3 - 2 := by
    rw [← map_pow, hxy.2.1, h_ne_zero_hyp_1812, map_sub, map_pow, map_ofNat]
  have core_arithmetic_exists_lem_718 : w ^ 2 = aeval (algebraMap E K' x) (artin_galois_eq_lem_34 n) := by
    rw [hw.1, witt_subspace_eq_of_mvpoly_poly_lem_66]
  have h_step_hyp_12314 : IsCoeffNeZeroPred4 j' (algebraMap E K' x) (algebraMap E K' y) a b :=
    ⟨by rw [h_step_hyp_5460]; exact hj.1, by rw [h_step_hyp_5460]; exact hj.2.1, by rw [h_step_hyp_5460]; exact hj.2.2.1, hb⟩
  have h_step_hyp_33814 : IsCoeffNeZeroPred4 j' (algebraMap E K' x) w a c := ⟨by rw [h_step_hyp_5460]; exact hj.1, h_step_hyp_48262, h_step_hyp_61824, hc⟩
  exact ⟨K', inferInstance, inferInstance, inferInstance, inferInstance, w, j', hw, hy2, core_arithmetic_exists_lem_718,
    h_step_hyp_12314, h_step_hyp_33814, hfin, hgn ▸ hg⟩

end ArtinGaloisNs1496

theorem ArtinGaloisNs1496 : IsWittSubspaceEqPred508 := by
  intro hB h_step_hyp_1046 h_step_hyp_56954 h_step_hyp_29316 h_step_hyp_10792 h_step_hyp_1830 h_step_hyp_11826 h_step_hyp_56836 n hn
  obtain ⟨N, val_fld_4070, hN⟩ := h_step_hyp_11826 n hn
  refine ⟨N, val_fld_4070, ?_⟩
  intro F _ _ a b c hb hc hab hac
  obtain ⟨E, _, _, x, y, hxy⟩ := hB.val_fld_3602 F ((X ^ 3 - 2 : ℤ[X]).map (Int.castRingHom F))
  have hNF : (N : F) ≠ 0 := by exact_mod_cast val_fld_4070
  obtain ⟨K', _, _, _, _, w, j, hw, hy2, core_arithmetic_exists_lem_718, h_step_hyp_12314, h_step_hyp_33814, hfin, hgen⟩ :=
    ArtinGaloisNs1496.artin_galois_prop_of_separable_lem_2 hB.val_fld_1300 hB.normal h_step_hyp_1046 h_step_hyp_56954 h_step_hyp_29316 h_step_hyp_56836 n hn N hN hNF
      x y hxy a b c hb hc hab hac
  refine ⟨K', inferInstance, inferInstance, algebraMap E K' x, algebraMap E K' y, w, j, hy2, core_arithmetic_exists_lem_718,
    h_step_hyp_12314, h_step_hyp_33814, hfin, hgen, ?_⟩
  intro v core_arithmetic_eq_lem_15176
  have h_diff_on_diff_eventually_hyp : ∀ (κ : Type) [Field κ], (N : κ) ≠ 0 → (2 : κ) ≠ 0 ∧
      ((X ^ 3 - 2 : ℤ[X]).map (Int.castRingHom κ)).Separable ∧
      0 < ((X ^ 3 - 2 : ℤ[X]).map (Int.castRingHom κ)).natDegree := by
    intro κ _ hκ
    obtain ⟨h_step_hyp_48100, hsep⟩ := hN κ hκ
    refine ⟨fun h => h_step_hyp_48100 (by rw [show (10 : κ) = 5 * 2 by norm_num, h, mul_zero]), ?_, ?_⟩
    · rw [Polynomial.map_mul] at hsep; exact hsep.of_mul_left
    · rw [ArtinGaloisNs1496.nat_deg_eq_lem_112]; norm_num
  obtain ⟨V, κ, L, _, _, _, ρ, hx, hy, h_step_hyp_50496, h_ne_zero_hyp_710, h_step_hyp_26672, h_step_hyp_40516⟩ :=
    h_step_hyp_10792 F E (X ^ 3 - 2) N x y v h_diff_on_diff_eventually_hyp core_arithmetic_eq_lem_15176 hxy
  obtain ⟨h_step_hyp_48100, -⟩ := hN κ h_ne_zero_hyp_710
  have h5 : (5 : κ) ≠ 0 := fun h => h_step_hyp_48100 (by rw [show (10 : κ) = 2 * 5 by norm_num, h, mul_zero])
  have h31 : (1 : κ) ^ 2 = aeval (3 : κ) (artin_galois_eq_lem_34 n) := by
    rw [artin_galois_eq_lem_34, map_add, map_pow, map_sub, aeval_X, map_ofNat, map_one, sub_self,
      zero_pow hn.ne', zero_add, one_pow]
  obtain ⟨L', _, _, _, _, w', ideal_zmod_eventually_lem, hw', -, -, -, -, -, h_step_hyp_48908⟩ :=
    ArtinGaloisNs1496.artin_galois_prop_of_separable_lem_2 hB.val_fld_1300 hB.normal h_step_hyp_1046 h_step_hyp_56954 h_step_hyp_29316 h_step_hyp_56836 n hn N hN h_ne_zero_hyp_710
      (ρ ⟨x, hx⟩) (ρ ⟨y, hy⟩) h_step_hyp_40516 3 5 1 h5 one_ne_zero (by norm_num) h31
  let f : V := aeval (⟨x, hx⟩ : V) (artin_galois_eq_lem_34 n)
  have hf : (f : E) = aeval x (artin_galois_eq_lem_34 n) := ArtinGaloisNs1496.witt_subspace_eq_of_mvpoly_poly_lem_66 V.subtype _ _
  have h_step_hyp_8116 : ρ f = aeval (ρ ⟨x, hx⟩) (artin_galois_eq_lem_34 n) := ArtinGaloisNs1496.witt_subspace_eq_of_mvpoly_poly_lem_66 ρ _ _
  exact h_step_hyp_1830 F E K' κ L L' v.1 V ρ ⟨x, hx⟩ f (n + 1) 2 w w' two_pos h_step_hyp_26672 (hf ▸ hw)
    (h_step_hyp_8116 ▸ hw') h_step_hyp_48908

end Arithmetic2.MilnorWood.ArtinGaloisNs490
