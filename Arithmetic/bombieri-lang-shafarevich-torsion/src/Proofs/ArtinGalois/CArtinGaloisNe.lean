import Proofs.PolynomialRings.PolynomialRingsNsPolynomialRingsEq
import Proofs.ArtinGalois.CMatrixLinearNs2330
set_option autoImplicit false

namespace ArtinGaloisNs2890.C
open PolynomialRingsNs IntermediateField
noncomputable section
variable {k Φ E L : Type} [Field k] [IsAlgClosed k] [CharZero k] [Field Φ] [Algebra k Φ] [MatrixLinearNs232 k Φ]
  [Field E] [Algebra k E] [MatrixLinearNs232 k E] [Field L] [Algebra k L] [MatrixLinearNs232 k L]

theorem artin_galois_ne_zero_lem_388 [Algebra E L] [IsScalarTower k E L] : ∃ T : L →ₗ[E] E, ∀ (v : Place k L) (w : L), w ≠ 0 → v.nat_deg_exists_lem w = 0 →
    (∀ v', v' ≠ v → tensor_liouville_le_lem_2 (IsScalarTower.toAlgHom k E L) v' = tensor_liouville_le_lem_2 (IsScalarTower.toAlgHom k E L) v → v'.ArtinGaloisNs3068 w 1) →
      T w ≠ 0 ∧ v.nat_deg_exists_lem (algebraMap E L (T w)) = 0 := by
  classical
  have e0 : Module.finrank E L = artinGaloisDef_56 (IsScalarTower.toAlgHom k E L) := Algebra.finrank_eq_of_equiv_equiv
    (IsScalarTower.toAlgHom k E L).equivFieldRange.toRingEquiv (RingEquiv.refl L) (RingHom.ext fun _ => rfl)
  haveI : FiniteDimensional E L := Module.finite_of_finrank_pos (e0 ▸ artin_galois_lt_lem_434 _)
  haveI : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  let M := IntermediateField.normalClosure E L (AlgebraicClosure L)
  haveI : IsGalois E M := {}
  haveI : MatrixLinearNs232 k M := by
    obtain ⟨t, h1, -⟩ := MatrixLinearNs232.out (k := k) (Φ := E)
    have := (MatrixLinearStruct102 (k := k) (Φ := E)).1
    have : Algebra.EssFiniteType k M := .comp k E M
    have h2 : Transcendental k (algebraMap E M t) := (transcendental_algebraMap_iff (algebraMap E M).injective).2 h1
    refine ⟨_, h2, matrix_linear_finite_lem_2 ?_ h2⟩
    rw [← trdeg_add_eq k E, trdeg_eq_zero (R := E) (A := M), add_zero]
    exact MatrixLinearStruct102.2
  let ψ : (M ≃ₐ[E] M) → (L →ₐ[k] M) := fun σ =>
    ((σ : M →ₐ[E] M).comp (IsScalarTower.toAlgHom E L M)).restrictScalars k
  have p2 : ∀ σ, (ψ σ).comp (IsScalarTower.toAlgHom k E L) = IsScalarTower.toAlgHom k E M := fun σ =>
    AlgHom.ext ((σ : M →ₐ[E] M).comp (IsScalarTower.toAlgHom E L M)).commutes
  refine ⟨Algebra.trace E M ∘ₗ (IsScalarTower.toAlgHom E L M).toLinearMap, fun v w polynomial_rings_lt_lem_158 h0 h => ?_⟩
  obtain ⟨c, hc⟩ := v.abelian_heights_prop_of_mvpoly_poly_lem_34 ((artin_galois_iff_lem_36 v le_rfl).2 h0.ge)
  have c0 : c ≠ 0 := fun e => by
    rw [e, map_zero, sub_zero, v.artin_galois_iff_lem_16 polynomial_rings_lt_lem_158] at hc
    omega
  obtain ⟨W, rfl⟩ := surj_eq_lem_28 (ψ 1) v
  have h1 := Place.ArtinGaloisNs3068.core_arithmetic_prop_lem_8 (v := W) (s := Finset.univ) (n := 1) (u := fun σ => ψ σ (w - algebraMap k L
      (if tensor_liouville_le_lem_2 (ψ σ) W = tensor_liouville_le_lem_2 (ψ 1) W then c else 0))) fun σ _ => (artin_galois_iff_lem_674 _ _ _).2 (by
    split_ifs with e
    · rwa [e]
    · rw [map_zero, sub_zero]
      exact h _ e (by rw [← artin_galois_eq_lem_1292, ← artin_galois_eq_lem_1292, p2, p2]))
  have h2 : ∑ σ, ψ σ w = ψ 1 (algebraMap E L (Algebra.trace E M (algebraMap L M w))) :=
    (trace_eq_sum_automorphisms (K := E) (algebraMap L M w)).symm.trans (AlgHom.congr_fun (p2 1) _).symm
  simp only [map_sub, AlgHom.commutes, Finset.sum_sub_distrib] at h1
  rw [h2, ← map_sum, ← (ψ 1).commutes, ← map_sub, artin_galois_iff_lem_674, ← Finset.sum_filter, Finset.sum_const] at h1
  have h3 : (Finset.univ.filter fun σ => tensor_liouville_le_lem_2 (ψ σ) W = tensor_liouville_le_lem_2 (ψ 1) W).card • c ≠ 0 :=
    smul_ne_zero (Finset.card_ne_zero.2 ⟨1, by simp⟩) c0
  change Algebra.trace E M (algebraMap L M w) ≠ 0 ∧ Place.nat_deg_exists_lem _ (algebraMap E L (Algebra.trace E M (algebraMap L M w))) = 0
  generalize Algebra.trace E M (algebraMap L M w) = t at h1
  have h4 : ¬ (tensor_liouville_le_lem_2 (ψ 1) W).ArtinGaloisNs3068 (algebraMap E L t) 1 := fun e => 
    h3 ((tensor_liouville_le_lem_2 (ψ 1) W).artin_galois_iff_lem_154.1 (by simpa only [sub_sub_cancel] using e.core_arithmetic_prop_lem_12 h1))
  have h5 := (artin_galois_iff_lem_36 _ le_rfl).1 (PolynomialRingsNs1680.polynomial_rings_ne_zero_lem_236 h1)
  rw [Place.artin_galois_iff_lem_442, not_or] at h4
  exact ⟨fun e => h4.1 (by rw [e, map_zero]), by omega⟩

variable {O : Place k Φ} {a b x : Φ}
theorem zmodZmodDef (hb : b ≠ 0) (h : O.ArtinGaloisNs3068 a (O.nat_deg_exists_lem b)) : ∃ c : k, O.ArtinGaloisNs3068 (a - c • b) (O.nat_deg_exists_lem b + 1) := by
  obtain ⟨α, hα⟩ := O.abelian_heights_prop_of_mvpoly_poly_lem_34 (u := a * b⁻¹) (by simpa using h.mul (O.artin_galois_iff_lem_220 b⁻¹))
  have h2 := hα.mul (O.artin_galois_iff_lem_220 b)
  rw [sub_mul, inv_mul_cancel_right₀ hb, ← Algebra.smul_def, add_comm] at h2
  exact ⟨α, h2⟩
theorem MatrixLinearNs2330.le (h : MatrixLinearNs2330 O a) : O.nat_deg_exists_lem a ≤ 0 := by_contra fun n => by
  obtain ⟨c, rfl⟩ := h.const (not_le.1 n).le
  simp at n
omit [IsAlgClosed k] [CharZero k] [MatrixLinearNs232 k Φ] in
theorem MatrixLinearNs2330.mul (h : MatrixLinearNs2330 O a) (h' : MatrixLinearNs2330 O b) : MatrixLinearNs2330 O (a * b) := fun v core_arithmetic_eq_lem_15176 => (h v core_arithmetic_eq_lem_15176).mul (h' v core_arithmetic_eq_lem_15176)
omit [IsAlgClosed k] [CharZero k] [MatrixLinearNs232 k Φ] in
theorem MatrixLinearNs2330.pow (h : MatrixLinearNs2330 O a) (n : ℕ) : MatrixLinearNs2330 O (a ^ n) := fun v core_arithmetic_eq_lem_15176 => by simpa using (h v core_arithmetic_eq_lem_15176).pow n
omit [IsAlgClosed k] [CharZero k] [MatrixLinearNs232 k Φ] in
theorem ArtinGaloisNs144.core_arithmetic_prop_lem_12 (h : ArtinGaloisNs144 O x) (c : k) : ArtinGaloisNs144 O (x - algebraMap k Φ c) ∧ O.nat_deg_exists_lem (x - algebraMap k Φ c) = O.nat_deg_exists_lem x ∧
    x - algebraMap k Φ c ≠ 0 := by
  obtain ⟨h1, h2⟩ := h.mvpolyPolyIdealDef_66 one_ne_zero (-c)
  rw [one_smul, map_neg, ← sub_eq_add_neg] at h1 h2
  exact ⟨h1, h2, fun e => by simpa [e] using h1.neg⟩
theorem ArtinGaloisNs144.clear (h : ArtinGaloisNs144 O x) (u : Φ) : ∃ p, p ≠ 0 ∧ MatrixLinearNs2330 O p ∧ MatrixLinearNs2330 O (p * u) ∧ O.nat_deg_exists_lem x ∣ O.nat_deg_exists_lem p := by
  classical
  choose! c hc using fun v (core_arithmetic_eq_lem_15176 : v ≠ O) => v.abelian_heights_prop_of_mvpoly_poly_lem_34 (h.reg v core_arithmetic_eq_lem_15176)
  have linear_recurrence_eq_lem_476 := fun v => pow_ne_zero (-v.nat_deg_exists_lem u).toNat (h.core_arithmetic_prop_lem_12 (c v)).2.2
  have linear_recurrence_eq_lem_486 : ∀ (s : Finset (Place k Φ)), MatrixLinearNs2330 O (∏ v ∈ s, (x - algebraMap k Φ (c v)) ^ (-v.nat_deg_exists_lem u).toNat) := fun s v core_arithmetic_eq_lem_15176 => by
    simpa using Place.ArtinGaloisNs3068.sum_prod_mem_of_mvpoly_poly_lem (s := s) (n := fun _ => 0) fun w _ => (h.core_arithmetic_prop_lem_12 (c w)).1.reg.pow _ v core_arithmetic_eq_lem_15176
  refine ⟨_, Finset.prod_ne_zero_iff.2 fun v _ => linear_recurrence_eq_lem_476 v, linear_recurrence_eq_lem_486 (abs_ne_zero_lem_46 u).toFinset, fun v core_arithmetic_eq_lem_15176 => ?_, ?_⟩
  · by_cases e : v.nat_deg_exists_lem u = 0
    · exact (linear_recurrence_eq_lem_486 _ v core_arithmetic_eq_lem_15176).mul ((artin_galois_iff_lem_36 v le_rfl).2 e.ge)
    rw [← Finset.mul_prod_erase _ _ ((abs_ne_zero_lem_46 u).mem_toFinset.2 e)]
    exact ((((hc v core_arithmetic_eq_lem_15176).pow _).mul (linear_recurrence_eq_lem_486 _ v core_arithmetic_eq_lem_15176)).mul (v.artin_galois_iff_lem_220 u)).mono (by omega)
  · rw [O.sum_prod_mem_lem_162 _ _ fun v _ => linear_recurrence_eq_lem_476 v]
    exact Finset.dvd_sum fun v _ => by rw [O.artin_galois_eq_lem_18, (h.core_arithmetic_prop_lem_12 _).2.1]; exact dvd_mul_left _ _
theorem ArtinGaloisNs144.mvpoly_poly_exists_lem_126 (h : ArtinGaloisNs144 O x) {v : Place k Φ} (core_arithmetic_eq_lem_15176 : v ≠ O) {u : Φ} (hu : v.ArtinGaloisNs3068 u 0) :
    ∃ s, s ≠ 0 ∧ v.nat_deg_exists_lem s = 0 ∧ MatrixLinearNs2330 O s ∧ MatrixLinearNs2330 O (u * s) := by
  obtain ⟨b, s, h1, h2, h3, rfl⟩ := v.matrix_linear_eq_lem_4940 (O.sum_iff_lem_90 h.neg.ne) (h.reg v core_arithmetic_eq_lem_15176) hu
  have h4 : MatrixLinearNs2330 O s := fun w hw => w.matrix_linear_prop_lem_794 (h.reg w hw) h2
  have h5 : ¬ v.ArtinGaloisNs3068 s 1 := fun e => by simpa [Place.artin_galois_iff_lem_442] using e.core_arithmetic_prop_lem_12 h3
  have core_arithmetic_eq_lem_23628 := (artin_galois_iff_lem_36 v le_rfl).1 (h4 v core_arithmetic_eq_lem_15176)
  rw [Place.artin_galois_iff_lem_442, not_or] at h5
  exact ⟨s, h5.1, by omega, h4, fun w hw => w.matrix_linear_prop_lem_794 (h.reg w hw) h1⟩
theorem ArtinGaloisNs144.artin_galois_exists_lem_670 (h : ArtinGaloisNs144 O x) {v : Place k Φ} (core_arithmetic_eq_lem_15176 : v ≠ O) (n : ℕ) (u : Φ) (s : Finset (Place k Φ)) :
    ∃ b, b ≠ 0 ∧ MatrixLinearNs2330 O b ∧ v.nat_deg_exists_lem b = n ∧ ∀ w ∈ s, w ≠ O → w ≠ v → w.ArtinGaloisNs3068 (u * b) 0 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨s, a1, a2, -, a3⟩ := h.mvpoly_poly_exists_lem_126 core_arithmetic_eq_lem_15176 ((v.artin_galois_iff_lem_220 v.deriv_norm_eventually_lem).mono (by simp))
    exact ⟨_, pow_ne_zero n (mul_ne_zero v.artin_galois_ne_zero_lem_320 a1), a3.pow n,
      by simp [v.artin_galois_ne_zero_lem_4 v.artin_galois_ne_zero_lem_320 a1, a2], by simp⟩
  | insert w s _ ih =>
    obtain ⟨b, matrix_linear_eq_lem_4104, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516⟩ := ih
    by_cases e : w ≠ O ∧ w ≠ v
    swap
    · exact ⟨b, matrix_linear_eq_lem_4104, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, Finset.forall_mem_insert _ _ _ |>.2 ⟨fun p q => absurd ⟨p, q⟩ e, polynomial_rings_eq_lem_3516⟩⟩
    obtain ⟨t, t1, t2⟩ : ∃ t, v.ArtinGaloisNs3068 t 0 ∧ ¬ w.ArtinGaloisNs3068 t 0 := by_contra fun n =>
      e.2 (Place.abs_le_lem_12 fun t a => by_contra fun b => n ⟨t, a, b⟩).symm
    obtain ⟨r, a1, a2, a3, polynomial_rings_le_lem_1128⟩ := h.mvpoly_poly_exists_lem_126 core_arithmetic_eq_lem_15176 t1
    have polynomial_rings_le_lem_1056 : w.ArtinGaloisNs3068 r 1 := Place.ArtinGaloisNs3068.polynomial_rings_eq_lem_18 (m := -1) (polynomial_rings_le_lem_1128 w e.1) t2
    refine ⟨_, mul_ne_zero matrix_linear_eq_lem_4104 (pow_ne_zero (-w.nat_deg_exists_lem (u * b)).toNat a1), mvpoly_poly_eq_lem_1986.mul (a3.pow _),
      by rw [v.artin_galois_ne_zero_lem_4 matrix_linear_eq_lem_4104 (pow_ne_zero _ a1), v.artin_galois_eq_lem_18, a2, polynomial_rings_eq_lem_4406, mul_zero, add_zero], fun z hz p q => ?_⟩
    rw [← mul_assoc]
    rcases Finset.mem_insert.1 hz with rfl | hz
    · exact ((z.artin_galois_iff_lem_220 _).mul (polynomial_rings_le_lem_1056.pow _)).mono (by omega)
    · exact (polynomial_rings_eq_lem_3516 z hz p q).mul (a3.pow _ z p)

theorem ArtinGaloisNs144.artin_galois_ne_zero_lem_402 (h : ArtinGaloisNs144 O x) : ∃ D : Derivation k Φ Φ, D ≠ 0 ∧ O.artin_galois_ne_zero_lem_402 D = 1 - O.nat_deg_exists_lem x ∧
    ∀ (v : Place k Φ) (c : k), v.ArtinGaloisNs3068 (x - algebraMap k Φ c) 1 → v.artin_galois_ne_zero_lem_402 D = 1 - v.nat_deg_exists_lem (x - algebraMap k Φ c) := by
  obtain ⟨D, d0, d1⟩ := PolynomialRingsNs1680.polynomial_rings_ne_zero_lem_522 (O.sum_iff_lem_90 h.neg.ne)
  refine ⟨D, d0, ?_, fun v c e => ?_⟩
  · have := (O.polynomial_rings_ne_zero_lem_440 d0 h.neg.ne).2
    rw [d1, O.artin_galois_eq_zero_lem_10] at this
    omega
  · rw [v.artin_galois_iff_lem_16 (h.core_arithmetic_prop_lem_12 c).2.2] at e
    have := (v.polynomial_rings_ne_zero_lem_440 d0 (u := x - algebraMap k Φ c) (by omega)).2
    rw [map_sub, d1, D.map_algebraMap, sub_zero, v.artin_galois_eq_zero_lem_10] at this
    omega

theorem abelian_heights_eq_lem_3072 (h : ArtinGaloisNs144 O x) {l : ℕ} (hl : ∀ a, a ≠ 0 → MatrixLinearNs2330 O a → O.nat_deg_exists_lem a ≠ -l) : polynomial_rings_prop_of_mvpoly_poly_lem_412 k Φ ≤ 1 - l := by
  classical
  have core_arithmetic_eq_lem_9912 := O.sum_iff_lem_90 h.neg.ne
  have x0 : x ≠ 0 := fun e => by simpa [e] using h.neg
  haveI := matrix_linear_eq_lem_1434 core_arithmetic_eq_lem_9912
  haveI : MatrixLinearNs232 k k⟮x⟯ := finrank_sum_iff_lem (t := AdjoinSimple.gen k x)
    ((transcendental_algebraMap_iff (algebraMap k⟮x⟯ Φ).injective).1 core_arithmetic_eq_lem_9912) (lift_injective _ (by
      rw [lift_adjoin_simple, lift_top]; rfl))
  obtain ⟨m, hm⟩ : ∃ m : ℕ, O.nat_deg_exists_lem x = -m := ⟨(-O.nat_deg_exists_lem x).toNat, by have := h.neg; omega⟩
  have m0 : 0 < m := by have := h.neg; omega
  haveI : NeZero m := ⟨m0.ne'⟩
  have fr : Module.finrank k⟮x⟯ Φ = m := by
    have := h.reg.convex_measure_eq_lem_3452
    unfold deg_ne_lem at this
    omega
  obtain ⟨T, hT⟩ := artin_galois_ne_zero_lem_388 (k := k) (E := k⟮x⟯) (L := Φ)
  obtain ⟨g, hg⟩ : ∃ g : k⟮x⟯, algebraMap _ Φ g = x := ⟨AdjoinSimple.gen k x, rfl⟩
  generalize k⟮x⟯ = F at *
  have ap : ∀ j : ZMod m, ∃ ω, (ω ≠ 0 ∧ MatrixLinearNs2330 O ω ∧ ((O.nat_deg_exists_lem ω : ℤ) : ZMod m) = j) ∧
      ∀ a, a ≠ 0 ∧ MatrixLinearNs2330 O a ∧ ((O.nat_deg_exists_lem a : ℤ) : ZMod m) = j → O.nat_deg_exists_lem a ≤ O.nat_deg_exists_lem ω := fun j => by
    obtain ⟨n, rfl⟩ := ZMod.intCast_surjective j
    obtain ⟨p, p0, -, p1, q, p2⟩ := h.clear (O.deriv_norm_eventually_lem ^ n)
    have u0 := zpow_ne_zero n O.artin_galois_ne_zero_lem_320
    obtain ⟨_, ⟨ω, a, rfl⟩, b⟩ := Int.exists_greatest_of_bdd
      (P := fun r => ∃ a, (a ≠ 0 ∧ MatrixLinearNs2330 O a ∧ ((O.nat_deg_exists_lem a : ℤ) : ZMod m) = n) ∧ O.nat_deg_exists_lem a = r)
      ⟨0, fun _ ⟨_, a, e⟩ => e ▸ a.2.1.le⟩ ⟨_, _, ⟨mul_ne_zero p0 u0, p1, by simp [O.artin_galois_ne_zero_lem_4 p0 u0, p2, hm]⟩, rfl⟩
    exact ⟨ω, a, fun c d => b _ ⟨c, d, rfl⟩⟩
  choose ω abelianHeightsDef_260 complexAnalyticDef_38 using ap
  have sh : ∀ (n : ℤ) j, (n : ZMod m) = j → n ≤ O.nat_deg_exists_lem (ω j) → ∃ r : ℕ, O.nat_deg_exists_lem (x ^ r * ω j) = n := fun n j e le => by
    obtain ⟨q, hq⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ m).1 (e.trans (abelianHeightsDef_260 j).2.2.symm)
    obtain ⟨r, rfl⟩ := Int.eq_ofNat_of_zero_le (nonneg_of_mul_nonneg_right (hq ▸ sub_nonneg.2 le) (Nat.cast_pos.2 m0))
    exact ⟨r, by rw [O.artin_galois_ne_zero_lem_4 (pow_ne_zero _ x0) (abelianHeightsDef_260 j).1, O.artin_galois_eq_lem_18, hm]; linarith⟩
  have t1 : ∀ w, w ≠ 0 → ((O.nat_deg_exists_lem w : ℤ) : ZMod m) = 0 → T w ≠ 0 ∧ O.nat_deg_exists_lem (algebraMap F Φ (T w)) = O.nat_deg_exists_lem w := by
    intro w polynomial_rings_lt_lem_158 e
    obtain ⟨r, hr⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ m).1 e
    have z0 := zpow_ne_zero r x0
    obtain ⟨a1, a2⟩ := hT O (g ^ r • w) (by rw [Algebra.smul_def, map_zpow₀, hg]; exact mul_ne_zero z0 polynomial_rings_lt_lem_158)
      (by rw [Algebra.smul_def, map_zpow₀, hg, O.artin_galois_ne_zero_lem_4 z0 polynomial_rings_lt_lem_158, O.artin_galois_eq_zero_lem_668, hm, hr]; ring) fun v core_arithmetic_eq_lem_15176 e => by
        have a := (artin_galois_iff_lem_436 (IsScalarTower.toAlgHom k F Φ) v g).1 (hg.symm ▸ h.reg v core_arithmetic_eq_lem_15176 :  v.ArtinGaloisNs3068 (algebraMap F Φ g) 0)
        rw [e, ← artin_galois_iff_lem_436, artin_galois_iff_lem_36 _ le_rfl] at a
        exact absurd (hg ▸ a : 0 ≤ O.nat_deg_exists_lem x) h.neg.not_ge
    rw [map_smul, smul_eq_mul] at a1 a2
    have a3 := right_ne_zero_of_mul a1
    rw [map_mul, map_zpow₀, hg, O.artin_galois_ne_zero_lem_4 z0 ((map_ne_zero _).2 a3), O.artin_galois_eq_zero_lem_668, hm] at a2
    exact ⟨a3, by linarith⟩
  obtain ⟨i, hi⟩ : ∃ i, i = ((-l : ℤ) : ZMod m) := ⟨_, rfl⟩
  have key : ∀ u, u ≠ 0 → (∀ j, j ≠ i → T (u * ω j) = 0) →
      T (u * ω i) ≠ 0 ∧ O.nat_deg_exists_lem (algebraMap F Φ (T (u * ω i))) = O.nat_deg_exists_lem u + O.nat_deg_exists_lem (ω i) := fun u u0 e => by
    have a := t1 (u * ω (-(O.nat_deg_exists_lem u : ℤ))) (mul_ne_zero u0 (abelianHeightsDef_260 _).1) (by simp [O.artin_galois_ne_zero_lem_4 u0 (abelianHeightsDef_260 _).1, (abelianHeightsDef_260 _).2.2])
    rwa [O.artin_galois_ne_zero_lem_4 u0 (abelianHeightsDef_260 _).1, show -((O.nat_deg_exists_lem u : ℤ) : ZMod m) = i from by_contra fun n => a.1 (e _ n)] at a
  obtain ⟨u, u0, u1, core_arithmetic_eq_lem_20322⟩ : ∃ u, u ≠ 0 ∧ (∀ j, j ≠ i → T (u * ω j) = 0) ∧ T (u * ω i) = 1 := by
    obtain ⟨u, a, u0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (LinearMap.ker_ne_bot_of_finrank_lt
      (f := LinearMap.pi fun j : {j // j ≠ i} => T ∘ₗ LinearMap.mulRight F (ω j)) (by simp [fr, m0]))
    have b : ∀ j, j ≠ i → T (u * ω j) = 0 := fun j n => congrFun a ⟨j, n⟩
    have c := (key u u0 b).1
    exact ⟨(T (u * ω i))⁻¹ • u, smul_ne_zero (inv_ne_zero c) u0, fun j n => by rw [smul_mul_assoc, map_smul, b j n, smul_zero],
      by rw [smul_mul_assoc, map_smul, smul_eq_mul, inv_mul_cancel₀ c]⟩
  have wittMvpolyPolyDef_84 := (key u u0 u1).2
  rw [core_arithmetic_eq_lem_20322, map_one, O.artin_galois_eq_zero_lem_10] at wittMvpolyPolyDef_84
  have u4 : O.nat_deg_exists_lem (ω i) ≤ -l - m := by
    have a : O.nat_deg_exists_lem (ω i) < -l := by_contra fun n =>
      let ⟨r, e⟩ := sh _ i hi.symm (not_lt.1 n)
      hl _ (mul_ne_zero (pow_ne_zero r x0) (abelianHeightsDef_260 i).1) ((h.reg.pow r).mul (abelianHeightsDef_260 i).2.1) e
    have := Int.le_of_dvd (sub_pos.2 a) ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ m).1 ((abelianHeightsDef_260 i).2.2.trans hi))
    omega
  have sp : ∀ (N : ℕ) b, MatrixLinearNs2330 O b → O.ArtinGaloisNs3068 b (1 - N) → MatrixLinearNs2330 O (algebraMap F Φ (T (u * b))) := by
    intro N
    induction N with
    | zero =>
      intro b r e
      rw [(O.artin_galois_iff_lem_442.1 e).resolve_right (by have := r.le; omega), mul_zero, map_zero, map_zero]
      exact fun v _ => v.matrix_linear_eq_lem_12404 _
    | succ N ih =>
      intro b r e
      by_cases e' : O.ArtinGaloisNs3068 b (1 - N)
      · exact ih b r e'
      rw [Place.artin_galois_iff_lem_442, not_or] at e'
      obtain ⟨n, hn⟩ := sh _ _ rfl (complexAnalyticDef_38 _ b ⟨e'.1, r, rfl⟩)
      generalize ((O.nat_deg_exists_lem b : ℤ) : ZMod m) = j at hn
      obtain ⟨c, hc⟩ := zmodZmodDef (mul_ne_zero (pow_ne_zero n x0) (abelianHeightsDef_260 j).1) (hn ▸ O.artin_galois_iff_lem_220 b)
      have a := ih _ (fun v core_arithmetic_eq_lem_15176 => (r v core_arithmetic_eq_lem_15176).core_arithmetic_prop_lem_12 (((h.reg.pow n).mul (abelianHeightsDef_260 j).2.1 v core_arithmetic_eq_lem_15176).smul c))
        (hc.mono (by rw [O.artin_galois_iff_lem_16 e'.1] at e; omega))
      have q : u * b = u * (b - c • (x ^ n * ω j)) + (algebraMap k F c * g ^ n) • (u * ω j) := by
        rw [Algebra.smul_def, Algebra.smul_def, map_mul, map_pow, hg, ← IsScalarTower.algebraMap_apply]; ring
      rw [q, map_add, map_smul, map_add, smul_eq_mul, map_mul (algebraMap F Φ), map_mul (algebraMap F Φ), map_pow, hg,
        ← IsScalarTower.algebraMap_apply]
      refine fun v core_arithmetic_eq_lem_15176 => (a v core_arithmetic_eq_lem_15176).add (((v.artin_galois_eq_lem_1500 c).mul (h.reg.pow n v core_arithmetic_eq_lem_15176)).mul (n := 0) ?_)
      by_cases matrix_eq_lem_2552 : j = i
      · rw [matrix_eq_lem_2552, core_arithmetic_eq_lem_20322, map_one]; exact v.matrix_linear_eq_lem_7612
      · rw [u1 j matrix_eq_lem_2552, map_zero]; exact v.matrix_linear_eq_lem_12404 _
  obtain ⟨D, d0, d1, d2⟩ := h.artin_galois_ne_zero_lem_402
  have loc : ∀ v, v ≠ O → v.artin_galois_ne_zero_lem_402 D ≤ v.nat_deg_exists_lem u := fun v core_arithmetic_eq_lem_15176 => by_contra fun n => by
    obtain ⟨c, hc⟩ := v.abelian_heights_prop_of_mvpoly_poly_lem_34 (h.reg v core_arithmetic_eq_lem_15176)
    have p0 := (h.core_arithmetic_prop_lem_12 c).2.2
    have e : algebraMap F Φ (g - algebraMap k F c) = x - algebraMap k Φ c := by
      rw [map_sub, hg, ← IsScalarTower.algebraMap_apply]
    obtain ⟨b, matrix_linear_eq_lem_4104, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516⟩ := h.artin_galois_exists_lem_670 core_arithmetic_eq_lem_15176 (-v.nat_deg_exists_lem (x - algebraMap k Φ c) - v.nat_deg_exists_lem u).toNat u (abs_ne_zero_lem_46 u).toFinset
    rw [d2 v c hc] at n
    obtain ⟨a1, a2⟩ := hT v ((g - algebraMap k F c) • (u * b))
      (by rw [Algebra.smul_def, e]; exact mul_ne_zero p0 (mul_ne_zero u0 matrix_linear_eq_lem_4104))
      (by rw [Algebra.smul_def, e, v.artin_galois_ne_zero_lem_4 p0 (mul_ne_zero u0 matrix_linear_eq_lem_4104), v.artin_galois_ne_zero_lem_4 u0 matrix_linear_eq_lem_4104, polynomial_rings_eq_lem_4406]; omega) fun w hw q => by
        have a := (artin_galois_iff_lem_674 (IsScalarTower.toAlgHom k F Φ) v _).1 (e.symm ▸ hc : v.ArtinGaloisNs3068 (algebraMap F Φ _) 1)
        rw [← q, ← artin_galois_iff_lem_674] at a
        have a' : w.ArtinGaloisNs3068 (x - algebraMap k Φ c) 1 := e ▸ a
        have h_mem_hyp_434 : w ≠ O := fun z => by
          rw [z, O.artin_galois_iff_lem_16 p0, (h.core_arithmetic_prop_lem_12 c).2.1] at a'
          omega
        rw [Algebra.smul_def, e]
        refine a'.mul (n := 0) ?_
        by_cases z : w.nat_deg_exists_lem u = 0
        · exact ((artin_galois_iff_lem_36 w le_rfl).2 z.ge).mul (mvpoly_poly_eq_lem_1986 w h_mem_hyp_434)
        · exact polynomial_rings_eq_lem_3516 w ((abs_ne_zero_lem_46 u).mem_toFinset.2 z) h_mem_hyp_434 hw
    have a3 := hc.mul (sp (1 - O.nat_deg_exists_lem b).toNat b mvpoly_poly_eq_lem_1986 ((O.artin_galois_iff_lem_220 b).mono (by omega)) v core_arithmetic_eq_lem_15176)
    rw [← e, ← map_mul, ← smul_eq_mul, ← map_smul T, v.artin_galois_iff_lem_16 ((map_ne_zero _).2 a1)] at a3
    omega
  have f1 : Function.HasFiniteSupport fun v : Place k Φ => v.nat_deg_exists_lem u := abs_ne_zero_lem_46 u
  have f2 : Function.HasFiniteSupport fun v : Place k Φ => if v = O then 1 - (l : ℤ) else 0 :=
    (Set.finite_singleton O).subset fun v core_arithmetic_eq_lem_15176 => by_contra fun n => core_arithmetic_eq_lem_15176 (if_neg n)
  rw [polynomial_rings_eq_of_sum_lem_6 d0]
  refine (finsum_le_finsum' (abs_ne_zero_lem_58 D) (f1.add f2) fun v => ?_).trans (le_of_eq ?_)
  · change _ ≤ v.nat_deg_exists_lem u + ite _ _ _
    split_ifs with e
    · rw [e]; omega
    · simpa using loc v e
  · exact (finsum_add_distrib f1 f2).trans (by rw [artin_galois_eq_zero_of_sum_lem_28, zero_add, finsum_eq_single _ O fun v core_arithmetic_eq_lem_15176 => if_neg core_arithmetic_eq_lem_15176, if_pos rfl])

theorem artin_galois_eq_lem_10402 (h : ArtinGaloisNs144 O x) (h1 : O.nat_deg_exists_lem x = -1) : polynomial_rings_prop_of_mvpoly_poly_lem_412 k Φ = 2 := by
  obtain ⟨D, d0, d1, d2⟩ := h.artin_galois_ne_zero_lem_402
  rw [polynomial_rings_eq_of_sum_lem_6 d0, finsum_eq_single _ O fun v core_arithmetic_eq_lem_15176 => ?_, d1, h1]
  · rfl
  obtain ⟨c, hc⟩ := v.abelian_heights_prop_of_mvpoly_poly_lem_34 (h.reg v core_arithmetic_eq_lem_15176)
  obtain ⟨T, t1, t2⟩ := sum_iff_lem_92 (k := k) (x - algebraMap k Φ c)
  rw [(h.core_arithmetic_prop_lem_12 c).1.reg.convex_measure_eq_lem_3452, (h.core_arithmetic_prop_lem_12 c).2.1, h1] at t2
  rw [d2 v c hc]
  rw [v.artin_galois_iff_lem_16 (h.core_arithmetic_prop_lem_12 c).2.2] at hc
  have := Finset.single_le_sum (fun w hw => ((t1 w).1 hw).le) ((t1 v).2 hc)
  omega

end
end ArtinGaloisNs2890.C
