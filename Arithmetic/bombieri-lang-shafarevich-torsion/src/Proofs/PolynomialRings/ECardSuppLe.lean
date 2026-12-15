import Mathlib
import Proofs.PolynomialRings.EPolynomialRingsLe
import Proofs.PolynomialRings.GCoeffSumMem
import Proofs.ArtinGalois.EPolyEq290

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AbelianHeightsNs446.E

namespace ArtinGaloisNs2746

open MvPolynomial AbelianHeightsNs446.G

theorem card_supp_le_of_mvpoly_poly_lem_30 (p : MvPolynomial (Fin 10) ℤ) (D : ℕ) (hp : p.totalDegree ≤ D) :
    p.support.card ≤ (D + 1) ^ 10 := by
  classical
  have h := Finset.card_le_card_of_injOn
    (fun d : Fin 10 →₀ ℕ => fun i : Fin 10 => (⟨min (d i) D, by omega⟩ : Fin (D + 1)))
    (s := p.support) (t := Finset.univ) (fun _ _ => by simp) ?_
  · simpa [Finset.card_univ, Fintype.card_fun] using h
  · intro d hd d' hd' h_diff_on_diff_hyp_6
    ext i
    have := congrFun h_diff_on_diff_hyp_6 i
    simp only [Fin.mk.injEq] at this
    have h1 : d i ≤ D :=
      le_trans (ArtinGaloisCoreNs6.polynomial_rings_eq_zero_lem_248 d i) (le_trans (le_totalDegree (Finset.mem_coe.mp hd)) hp)
    have h2 : d' i ≤ D :=
      le_trans (ArtinGaloisCoreNs6.polynomial_rings_eq_zero_lem_248 d' i) (le_trans (le_totalDegree (Finset.mem_coe.mp hd')) hp)
    omega

theorem card_supp_le_of_mvpoly_poly_lem_32 (p : MvPolynomial (Fin 10) ℤ) (B : ℕ) (hB : ∀ mon, |p.coeff mon| ≤ (B : ℤ)) :
    mvpolyPolySuppDef_6 p ≤ p.support.card * B := by
  unfold mvpolyPolySuppDef_6
  rw [← smul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun d _ => ?_
  have := hB d
  rw [← Int.natCast_natAbs] at this
  exact_mod_cast this

theorem polynomial_rings_le_lem_1254 (δ n c : ℕ) (hc : c ≤ δ) : c * δ ^ n ≤ δ ^ (n + 1) := by
  rw [pow_succ']; exact Nat.mul_le_mul_right _ hc

theorem polynomial_rings_le_lem_190 (δ : ℕ) (hδ : 1 ≤ δ) {a b : ℕ} (h : a ≤ b) : δ ^ a ≤ δ ^ b :=
  Nat.pow_le_pow_right hδ h

theorem polynomial_rings_le_lem_34 (z δ : ℕ) (hz : z ≤ 10) (hδ : 1024 ≤ δ) :
    (δ ^ 14 * 3 + 1) * 10 + polynomialRingsDef_1036 z δ 3 * (2 * ((δ ^ 2 * 3 + 3) * mvpolyPolyDef_1386 δ) + polynomialRingsDef_1036 z δ 3) ≤
      δ ^ 20000 := by
  have h1 : 1 ≤ δ := by omega
  have p1 : ∀ n, 1 ≤ δ ^ n := fun n => Nat.one_le_pow _ _ (by omega)
  have hk : mvpolyPolyDef_1386 δ ≤ δ ^ 14 := by
    unfold mvpolyPolyDef_1386 rho
    have : 11 ^ 10 ≤ δ ^ 4 := le_trans (by norm_num) (Nat.pow_le_pow_left hδ 4)
    calc 11 ^ 10 * δ ^ 10 ≤ δ ^ 4 * δ ^ 10 := Nat.mul_le_mul_right _ this
      _ = δ ^ 14 := by ring
  have h_norm_lt_hyp_10 : 4 * δ ^ 14 ≤ δ ^ 15 := polynomial_rings_le_lem_1254 δ 14 4 (by omega)
  have hA2 : mvpolyPolyDef_1386 δ * 3 + 1 ≤ δ ^ 15 := by have := p1 14; omega
  have val_fld_2980 : (mvpolyPolyDef_1386 δ * 3 + 1) ^ z ≤ δ ^ 150 :=
    calc (mvpolyPolyDef_1386 δ * 3 + 1) ^ z ≤ (δ ^ 15) ^ z := Nat.pow_le_pow_left hA2 z
      _ ≤ (δ ^ 15) ^ 10 := Nat.pow_le_pow_right (p1 15) hz
      _ = δ ^ 150 := by rw [← pow_mul]
  have val_fld_5760 : mvpolyPolyDef_1386 δ + 1 ≤ δ ^ 15 := by have := p1 14; omega
  have val_fld_918 : (mvpolyPolyDef_1386 δ * 3 + 1) ^ z * (mvpolyPolyDef_1386 δ + 1) ≤ δ ^ 165 :=
    calc _ ≤ δ ^ 150 * δ ^ 15 := Nat.mul_le_mul val_fld_2980 val_fld_5760
      _ = δ ^ 165 := by rw [← pow_add]
  have h_le_hyp_15290 : δ ^ 14 * 3 + 1 ≤ δ ^ 15 := by have := p1 14; omega
  have h_step_hyp_17852 : 10 * (δ ^ 14 * 3 + 1) ^ 10 ≤ δ ^ 151 :=
    calc 10 * (δ ^ 14 * 3 + 1) ^ 10 ≤ 10 * (δ ^ 15) ^ 10 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h_le_hyp_15290 10)
      _ = 10 * δ ^ 150 := by rw [← pow_mul]
      _ ≤ δ ^ 151 := polynomial_rings_le_lem_1254 δ 150 10 (by omega)
  have h_le_hyp_1094 : polynomialRingsDef_1036 z δ 3 ≤ δ ^ 166 := by
    unfold polynomialRingsDef_1036
    have a := polynomial_rings_le_lem_190 δ h1 (show 151 ≤ 165 by norm_num)
    have b : 2 * δ ^ 165 ≤ δ ^ 166 := polynomial_rings_le_lem_1254 δ 165 2 (by omega)
    omega
  have h_le_hyp_13660 : δ ^ 2 * 3 + 3 ≤ δ ^ 3 := by
    have := p1 2
    have : 6 * δ ^ 2 ≤ δ ^ 3 := polynomial_rings_le_lem_1254 δ 2 6 (by omega)
    omega
  have h_le_hyp_14286 : (δ ^ 2 * 3 + 3) * mvpolyPolyDef_1386 δ ≤ δ ^ 17 :=
    calc _ ≤ δ ^ 3 * δ ^ 14 := Nat.mul_le_mul h_le_hyp_13660 hk
      _ = δ ^ 17 := by rw [← pow_add]
  have hS : 2 * ((δ ^ 2 * 3 + 3) * mvpolyPolyDef_1386 δ) + polynomialRingsDef_1036 z δ 3 ≤ δ ^ 167 := by
    have a := polynomial_rings_le_lem_190 δ h1 (show 17 ≤ 166 by norm_num)
    have b : 3 * δ ^ 166 ≤ δ ^ 167 := polynomial_rings_le_lem_1254 δ 166 3 (by omega)
    omega
  have hE : polynomialRingsDef_1036 z δ 3 * (2 * ((δ ^ 2 * 3 + 3) * mvpolyPolyDef_1386 δ) + polynomialRingsDef_1036 z δ 3) ≤ δ ^ 333 :=
    calc _ ≤ δ ^ 166 * δ ^ 167 := Nat.mul_le_mul h_le_hyp_1094 hS
      _ = δ ^ 333 := by rw [← pow_add]
  have hD : (δ ^ 14 * 3 + 1) * 10 ≤ δ ^ 16 := by
    have : 10 * δ ^ 15 ≤ δ ^ 16 := polynomial_rings_le_lem_1254 δ 15 10 (by omega)
    have := h_le_hyp_15290
    nlinarith
  have a := polynomial_rings_le_lem_190 δ h1 (show 16 ≤ 333 by norm_num)
  have b : 2 * δ ^ 333 ≤ δ ^ 334 := polynomial_rings_le_lem_1254 δ 333 2 (by omega)
  have c := polynomial_rings_le_lem_190 δ h1 (show 334 ≤ 20000 by norm_num)
  omega

theorem mvpoly_poly_eq_lem_782 : abelianHeightsDef_526 ℤ = C 2 * (X 0 * X 0 * X 1) + (C (-2) * (X 0 * X 1) + C (-1)) := by
  unfold abelianHeightsDef_526 abelianHeightsDef_498 abelianHeightsDef_204
  simp only [map_neg, map_ofNat, map_one]
  ring

theorem mvpoly_poly_eq_lem_330 {σ : Type} (i : σ) : mvpolyPolySuppDef_6 (X i : MvPolynomial σ ℤ) = 1 := by
  rw [X, ArtinGaloisCoreNs6.mvpoly_poly_supp_le_lem_116]; rfl

theorem mvpoly_poly_le_lem_150 : mvpolyPolySuppDef_6 (abelianHeightsDef_526 ℤ) ≤ 5 := by
  rw [mvpoly_poly_eq_lem_782]
  have hX : ∀ i : Fin 5, mvpolyPolySuppDef_6 (X i : MvPolynomial (Fin 5) ℤ) ≤ 1 := fun i => (mvpoly_poly_eq_lem_330 i).le
  have m1 : mvpolyPolySuppDef_6 (X 0 * X 0 * X 1 : MvPolynomial (Fin 5) ℤ) ≤ 1 := by
    refine le_trans (ArtinGaloisCoreNs6.poly_le_lem_24 _ _) ?_
    refine le_trans (Nat.mul_le_mul (le_trans (ArtinGaloisCoreNs6.poly_le_lem_24 _ _)
      (Nat.mul_le_mul (hX 0) (hX 0))) (hX 1)) (by norm_num)
  have log_sum_prod_exists_lem : mvpolyPolySuppDef_6 (X 0 * X 1 : MvPolynomial (Fin 5) ℤ) ≤ 1 :=
    le_trans (ArtinGaloisCoreNs6.poly_le_lem_24 _ _) (le_trans (Nat.mul_le_mul (hX 0) (hX 1)) (by norm_num))
  refine le_trans (ArtinGaloisCoreNs6.polynomial_rings_le_of_mvpoly_poly_lem_184 _ _) ?_
  refine le_trans (Nat.add_le_add (ArtinGaloisCoreNs6.poly_le_lem_24 _ _) (ArtinGaloisCoreNs6.polynomial_rings_le_of_mvpoly_poly_lem_184 _ _)) ?_
  refine le_trans (Nat.add_le_add (Nat.mul_le_mul (le_of_eq (ArtinGaloisCoreNs6.mvpoly_poly_le_lem_98 _)) m1)
    (Nat.add_le_add (ArtinGaloisCoreNs6.poly_le_lem_24 _ _) (le_of_eq (ArtinGaloisCoreNs6.mvpoly_poly_le_lem_98 _)))) ?_
  refine le_trans (Nat.add_le_add_left (Nat.add_le_add_right
    (Nat.mul_le_mul (le_of_eq (ArtinGaloisCoreNs6.mvpoly_poly_le_lem_98 _)) log_sum_prod_exists_lem) _) _) ?_
  norm_num

theorem tot_deg_le_lem_200 : (abelianHeightsDef_526 ℤ).totalDegree ≤ 3 := by
  rw [mvpoly_poly_eq_lem_782]
  refine le_trans (totalDegree_add _ _) (max_le ?_ (le_trans (totalDegree_add _ _) (max_le ?_ ?_)))
  · refine le_trans (totalDegree_mul _ _) ?_
    rw [totalDegree_C, zero_add]
    refine le_trans (totalDegree_mul _ _) ?_
    refine le_trans (Nat.add_le_add_right (totalDegree_mul _ _) _) ?_
    simp [totalDegree_X]
  · refine le_trans (totalDegree_mul _ _) ?_
    rw [totalDegree_C, zero_add]
    refine le_trans (totalDegree_mul _ _) ?_
    simp [totalDegree_X]
  · simp

end ArtinGaloisNs2746

open MvPolynomial AbelianHeightsNs446.G ArtinGaloisNs2746 in
theorem polynomial_rings_eq_lem_6280 (h5 : MvpolyPolyTotDegStruct38) : MvpolyPolyStruct192 := by
  classical
  intro F _ _ y q hy hq ht z δ ξ lam mu m hδ hst h_step_hyp_32344 MvpolyPolyStruct378 _ _ η hgen
  obtain ⟨hz, combinatorics_graph_ne_zero_lem_98, hx, h_eq_hyp_6180, hm⟩ := hst
  have hdesc : ∀ G : MvPolynomial (Fin 10) ℤ, aeval η G = 0 → aeval ξ G = 0 := fun G h => by
    have := hgen.2.2.2.2.2.2 (map (algebraMap ℤ ℚ) G) (by rwa [aeval_map_algebraMap])
    rwa [aeval_map_algebraMap] at this
  have h_eq_hyp_3178 : (fun i : Fin 5 => aeval ξ (lam (Fin.castAdd 5 i))) = y := by
    funext i; rw [hx]; exact Fin.append_left y q i
  have h_eq_hyp_4006 : (fun i : Fin 5 => aeval ξ (lam (Fin.natAdd 5 i))) = q := by
    funext i; rw [hx]; exact Fin.append_right y q i
  have key : ∀ V : MvPolynomial (Fin 10) ℤ, V.totalDegree ≤ 3 → mvpolyPolySuppDef_6 V ≤ 2 ^ (δ ^ 2 * 3 + 3) →
      aeval ξ V = 0 → aeval η V = 0 := by
    intro V h_mem_hyp_2414 h_supp_subset_hyp_32 h_mem_hyp_2106
    by_contra h_mem_hyp_1964
    obtain ⟨b, polynomial_rings_eq_lem_496, hb, hsum⟩ := h5 F MvpolyPolyStruct378 z δ 3 (δ ^ 2 * 3 + 3) ξ m η V hz hδ (by norm_num)
      (by omega) h_eq_hyp_6180 hgen h_mem_hyp_2414 h_supp_subset_hyp_32 h_mem_hyp_1964
    have h1 : aeval η (∑ i : Fin (mvpolyPolyDef_1386 δ + 1), b i * V ^ (i : ℕ)) = 0 := by
      rw [map_sum]; simpa only [map_mul, map_pow] using hsum
    have h2 := hdesc _ h1
    rw [map_sum, Fin.sum_univ_succ] at h2
    simp only [map_mul, map_pow, h_mem_hyp_2106, Fin.val_zero, pow_zero, mul_one, Fin.val_succ,
      zero_pow (Nat.succ_ne_zero _), mul_zero, Finset.sum_const_zero, add_zero] at h2
    refine h_step_hyp_32344 (b 0) polynomial_rings_eq_lem_496 (hb 0).1 ⟨?_, ?_⟩ h2
    · unfold ConvexMeasureNs86
      exact le_trans (hb 0).2.1 (le_trans (Nat.mul_le_mul_right _
        (Nat.pow_le_pow_right (by omega) (show 14 ≤ 19999 by norm_num)))
        (by rw [mul_comm]; exact polynomial_rings_le_lem_1254 δ 19999 3 (by omega)))
    · have hc := card_supp_le_of_mvpoly_poly_lem_30 (b 0) (δ ^ 14 * 3) (hb 0).2.1
      have hn := card_supp_le_of_mvpoly_poly_lem_32 (b 0) _ (hb 0).2.2
      have he := polynomial_rings_le_lem_34 z δ hz hδ
      unfold IsWittSubspaceExistsPred74 at hn
      unfold ConvexMeasureNs86
      have deriv_coeff_nat_deg_le_lem_6 : (δ ^ 14 * 3 + 1) ^ 10 ≤ 2 ^ ((δ ^ 14 * 3 + 1) * 10) := by
        rw [pow_mul]; exact Nat.pow_le_pow_left (Nat.lt_two_pow_self).le 10
      calc mvpolyPolySuppDef_6 (b 0) ≤ (δ ^ 14 * 3 + 1) ^ 10 * 2 ^ (polynomialRingsDef_1036 z δ 3 *
            (2 * ((δ ^ 2 * 3 + 3) * mvpolyPolyDef_1386 δ) + polynomialRingsDef_1036 z δ 3)) :=
            le_trans hn (Nat.mul_le_mul_right _ hc)
        _ ≤ 2 ^ ((δ ^ 14 * 3 + 1) * 10) * 2 ^ (polynomialRingsDef_1036 z δ 3 *
            (2 * ((δ ^ 2 * 3 + 3) * mvpolyPolyDef_1386 δ) + polynomialRingsDef_1036 z δ 3)) := Nat.mul_le_mul_right _ deriv_coeff_nat_deg_le_lem_6
        _ ≤ 2 ^ (δ ^ 20000) := by
            rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) he
  have hbound : ∀ P : Fin 5 → MvPolynomial (Fin 10) ℤ, (∀ i, ∃ j, P i = lam j) →
      (bind₁ P (abelianHeightsDef_526 ℤ)).totalDegree ≤ 3 ∧ mvpolyPolySuppDef_6 (bind₁ P (abelianHeightsDef_526 ℤ)) ≤ 2 ^ (δ ^ 2 * 3 + 3) := by
    intro P hP
    have IsPolyCoeffNatDegLePred6 : ∀ i, (P i).totalDegree ≤ 1 := fun i => by
      obtain ⟨j, hj⟩ := hP i; rw [hj]; exact (combinatorics_graph_ne_zero_lem_98.1 j).1.totalDegree_le
    have h_step_hyp_16176 : ∀ i, mvpolyPolySuppDef_6 (P i) ≤ 2 ^ (δ ^ 2) := fun i => by
      obtain ⟨j, hj⟩ := hP i; rw [hj]; exact (combinatorics_graph_ne_zero_lem_98.1 j).2
    obtain ⟨hs1, det_eq_lem_132⟩ := supp_coeff_sum_mem_lem_48 (Fin 5) (Fin 10) (abelianHeightsDef_526 ℤ) P
    refine ⟨le_trans (det_eq_lem_132 IsPolyCoeffNatDegLePred6) tot_deg_le_lem_200, le_trans (hs1 _ Nat.one_le_two_pow h_step_hyp_16176) ?_⟩
    calc mvpolyPolySuppDef_6 (abelianHeightsDef_526 ℤ) * (2 ^ (δ ^ 2)) ^ (abelianHeightsDef_526 ℤ).totalDegree ≤ 8 * (2 ^ (δ ^ 2)) ^ 3 :=
          Nat.mul_le_mul (le_trans mvpoly_poly_le_lem_150 (by norm_num))
            (Nat.pow_le_pow_right Nat.one_le_two_pow tot_deg_le_lem_200)
      _ = 2 ^ (δ ^ 2 * 3 + 3) := by rw [← pow_mul]; ring
  have hyr : aeval (mvpolyPolyMvpolyDef_70 lam η) (abelianHeightsDef_526 ℤ) = 0 := by
    obtain ⟨core_arithmetic_eq_lem_3242, hn1⟩ := hbound (fun i => lam (Fin.castAdd 5 i)) (fun i => ⟨_, rfl⟩)
    have := key _ core_arithmetic_eq_lem_3242 hn1 (by rw [aeval_bind₁, h_eq_hyp_3178]; exact hy.1)
    rwa [aeval_bind₁] at this
  have hqr : aeval (mvpolyPolyMvpolyDef_294 lam η) (abelianHeightsDef_526 ℤ) = 0 := by
    obtain ⟨core_arithmetic_eq_lem_3242, hn1⟩ := hbound (fun i => lam (Fin.natAdd 5 i)) (fun i => ⟨_, rfl⟩)
    have := key _ core_arithmetic_eq_lem_3242 hn1 (by rw [aeval_bind₁, h_eq_hyp_4006]; exact hq.1)
    rwa [aeval_bind₁] at this
  refine ⟨hyr, hqr, ?_, ?_, ?_, ?_⟩
  · intro h0
    have h1 : aeval η (lam (Fin.natAdd 5 (0 : Fin 5)) - lam (Fin.castAdd 5 (0 : Fin 5))) = 0 := by
      rw [map_sub]; exact h0
    have h2 := hdesc _ h1
    rw [map_sub, hx, hx] at h2
    apply ht
    have e1 : mvpolyPolyDef_302 y q (Fin.natAdd 5 (0 : Fin 5)) = q 0 := Fin.append_right y q 0
    have e2 : mvpolyPolyDef_302 y q (Fin.castAdd 5 (0 : Fin 5)) = y 0 := Fin.append_left y q 0
    rw [← e1, ← e2]; exact h2
  · intro h0
    have h1 : aeval η (bind₁ (fun i => lam (Fin.castAdd 5 i)) (MatrixLinearNs90 ℤ)) = 0 := by
      rw [aeval_bind₁]; exact h0
    have h2 := hdesc _ h1
    rw [aeval_bind₁, h_eq_hyp_3178] at h2
    exact hy.2 h2
  · intro h0
    have h1 : aeval η (bind₁ (fun i => lam (Fin.natAdd 5 i)) (MatrixLinearNs90 ℤ)) = 0 := by
      rw [aeval_bind₁]; exact h0
    have h2 := hdesc _ h1
    rw [aeval_bind₁, h_eq_hyp_4006] at h2
    exact hq.2 h2
  · intro h0
    have h2 := hdesc _ h0
    unfold CoreArithmeticNs182 at h2
    rw [map_prod] at h2
    exact (Finset.prod_ne_zero_iff.mpr fun j hj => (hm j (Finset.mem_filter.mp hj).2).2) h2

end AbelianHeightsNs446.E
