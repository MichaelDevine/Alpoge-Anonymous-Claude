import Mathlib
import Proofs.AbelianHeights.AbelianHeightsGenNsGenArtinGaloisNs912
import Proofs.PolynomialRings.GCoeffSumMem

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace AbelianHeightsNs446.MatrixLinearNs1640.AbelianHeightsGenNs

open AbelianHeightsNs446.MatrixLinearNs1640 AbelianHeightsNs446.MatrixLinearNs1640.A AbelianHeightsNs446.G MvPolynomial

noncomputable section

lemma mvpoly_poly_eq_lem_330 {σ : Type} (s : σ) : mvpolyPolySuppDef_6 (X s : MvPolynomial σ ℤ) = 1 := by
  rw [X, ArtinGaloisCoreNs6.mvpoly_poly_supp_le_lem_116]; rfl

lemma polynomial_rings_le_of_mvpoly_poly_lem_120 {σ : Type} (a b c : MvPolynomial σ ℤ) : mvpolyPolySuppDef_6 (a * b * c) ≤ mvpolyPolySuppDef_6 a * mvpolyPolySuppDef_6 b * mvpolyPolySuppDef_6 c :=
  (ArtinGaloisCoreNs6.poly_le_lem_24 _ _).trans (Nat.mul_le_mul_right _ (ArtinGaloisCoreNs6.poly_le_lem_24 _ _))

lemma polynomial_rings_le_lem_1904 (i : Fin 4) : mvpolyPolySuppDef_6 (abelianHeightsDef_16 i) ≤ 6 := by
  have h1 : mvpolyPolySuppDef_6 (C 3 * abelianHeightsDef_482 i ^ 2) ≤ 3 := by
    refine (ArtinGaloisCoreNs6.poly_le_lem_24 _ _).trans ?_
    rw [ArtinGaloisCoreNs6.mvpoly_poly_le_lem_98]
    have := ArtinGaloisCoreNs6.abs_le_of_mvpoly_poly_lem_8 (abelianHeightsDef_482 i) 2
    rw [abelianHeightsDef_482, mvpoly_poly_eq_lem_330, one_pow] at this
    rw [abelianHeightsDef_482]; simpa using Nat.mul_le_mul_left 3 this
  have h2 : mvpolyPolySuppDef_6 (C 2 * abelianHeightsDef_106 (MatrixLinearNs1012 i) * abelianHeightsDef_482 i) ≤ 2 := by
    refine (polynomial_rings_le_of_mvpoly_poly_lem_120 _ _ _).trans ?_
    rw [ArtinGaloisCoreNs6.mvpoly_poly_le_lem_98, abelianHeightsDef_106, abelianHeightsDef_482, mvpoly_poly_eq_lem_330, mvpoly_poly_eq_lem_330]; simp
  have h3 : mvpolyPolySuppDef_6 (abelianHeightsDef_106 (IsAbelianHeightsLtPred32 i)) ≤ 1 := by rw [abelianHeightsDef_106, mvpoly_poly_eq_lem_330]
  unfold abelianHeightsDef_16
  refine (ArtinGaloisCoreNs6.polynomial_rings_le_of_mvpoly_poly_lem_184 _ _).trans ?_
  refine (Nat.add_le_add_right (ArtinGaloisCoreNs6.polynomial_rings_le_of_mvpoly_poly_lem_184 _ _) _).trans ?_
  omega

lemma tot_deg_le_lem_14 (i : Fin 4) : (abelianHeightsDef_16 i).totalDegree ≤ 2 := by
  unfold abelianHeightsDef_16 abelianHeightsDef_482 abelianHeightsDef_106
  refine (totalDegree_add _ _).trans (max_le ((totalDegree_add _ _).trans (max_le ?_ ?_)) ?_)
  · refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C]
    refine (Nat.zero_add _).le.trans ((totalDegree_pow _ _).trans ?_)
    rw [totalDegree_X]
  · refine (totalDegree_mul _ _).trans ?_
    refine (Nat.add_le_add_right (totalDegree_mul _ _) _).trans ?_
    rw [totalDegree_C, totalDegree_X, totalDegree_X]
  · rw [totalDegree_X]; omega

lemma deriv_sum_eq_lem (v : Fin 4 → ℤ) (P : ArtinGaloisNs912) :
    sumDef_396 v P = ∑ i, C (v i) * (C 2 * abelianHeightsDef_334 i * pderiv (Sum.inl (Fin.castAdd 4 i)) P +
      abelianHeightsDef_16 i * pderiv (Sum.inl (Fin.natAdd 4 i)) P) := by
  simp only [sumDef_396, sum_mem_lem_1734, Derivation.smul_apply, derivDef_74, Derivation.add_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [zsmul_eq_mul, ← eq_intCast C]

lemma tot_deg_sum_le_lem_4 (v : Fin 4 → ℤ) (P : ArtinGaloisNs912) :
    mvpolyPolySuppDef_6 (sumDef_396 v P) ≤ 8 * (∑ i, (v i).natAbs) * P.totalDegree * mvpolyPolySuppDef_6 P ∧
      (sumDef_396 v P).totalDegree ≤ P.totalDegree + 2 := by
  have hp := AbelianHeightsNs446.G.deriv_supp_coeff_mem_lem
  rw [deriv_sum_eq_lem]
  constructor
  · refine (ArtinGaloisCoreNs6.sum_le_of_mvpoly_poly_lem_46 _ _).trans ?_
    rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    refine (ArtinGaloisCoreNs6.poly_le_lem_24 _ _).trans ?_
    rw [ArtinGaloisCoreNs6.mvpoly_poly_le_lem_98]
    have ha : mvpolyPolySuppDef_6 (C 2 * abelianHeightsDef_334 i * pderiv (Sum.inl (Fin.castAdd 4 i)) P) ≤
        2 * (P.totalDegree * mvpolyPolySuppDef_6 P) := by
      refine (polynomial_rings_le_of_mvpoly_poly_lem_120 _ _ _).trans ?_
      rw [ArtinGaloisCoreNs6.mvpoly_poly_le_lem_98, abelianHeightsDef_334, mvpoly_poly_eq_lem_330]
      simpa using Nat.mul_le_mul_left 2 (hp _ (Sum.inl (Fin.castAdd 4 i)) P).1
    have hb : mvpolyPolySuppDef_6 (abelianHeightsDef_16 i * pderiv (Sum.inl (Fin.natAdd 4 i)) P) ≤
        6 * (P.totalDegree * mvpolyPolySuppDef_6 P) :=
      (ArtinGaloisCoreNs6.poly_le_lem_24 _ _).trans
        (Nat.mul_le_mul (polynomial_rings_le_lem_1904 i) (hp _ (Sum.inl (Fin.natAdd 4 i)) P).1)
    have := Nat.mul_le_mul_left (v i).natAbs ((ArtinGaloisCoreNs6.polynomial_rings_le_of_mvpoly_poly_lem_184 _ _).trans (Nat.add_le_add ha hb))
    calc (v i).natAbs * mvpolyPolySuppDef_6 _ ≤ (v i).natAbs * (2 * (P.totalDegree * mvpolyPolySuppDef_6 P) +
          6 * (P.totalDegree * mvpolyPolySuppDef_6 P)) := this
      _ = 8 * (v i).natAbs * P.totalDegree * mvpolyPolySuppDef_6 P := by ring
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ => ?_)
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, Nat.zero_add]
    refine (totalDegree_add _ _).trans (max_le ?_ ?_)
    · refine (totalDegree_mul _ _).trans ?_
      refine (Nat.add_le_add_right (totalDegree_mul _ _) _).trans ?_
      rw [totalDegree_C, abelianHeightsDef_334, totalDegree_X]
      have := (hp _ (Sum.inl (Fin.castAdd 4 i)) P).2
      omega
    · refine (totalDegree_mul _ _).trans ?_
      have := (hp _ (Sum.inl (Fin.natAdd 4 i)) P).2
      have := tot_deg_le_lem_14 i
      omega

lemma deriv_tot_deg_le_of_mvpoly_poly_lem_36 (v : Fin 4 → ℤ) (P : ArtinGaloisNs912) (j : ℕ) :
    ((⇑(sumDef_396 v))^[j] P).totalDegree ≤ P.totalDegree + 2 * j ∧
      mvpolyPolySuppDef_6 ((⇑(sumDef_396 v))^[j] P) ≤
        mvpolyPolySuppDef_6 P * (8 * (∑ i, (v i).natAbs) * (P.totalDegree + 2 * j)) ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    obtain ⟨h1, h2⟩ := tot_deg_sum_le_lem_4 v ((⇑(sumDef_396 v))^[j] P)
    refine ⟨by omega, h1.trans ?_⟩
    set S := 8 * ∑ i, (v i).natAbs
    set Q := (⇑(sumDef_396 v))^[j] P
    have hc : S * (P.totalDegree + 2 * j) ≤ S * (P.totalDegree + 2 * (j + 1)) :=
      Nat.mul_le_mul_left _ (by omega)
    calc S * Q.totalDegree * mvpolyPolySuppDef_6 Q
        ≤ S * (P.totalDegree + 2 * j) * (mvpolyPolySuppDef_6 P * (S * (P.totalDegree + 2 * j)) ^ j) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ ih.1) ih.2
      _ = mvpolyPolySuppDef_6 P * (S * (P.totalDegree + 2 * j)) ^ (j + 1) := by ring
      _ ≤ mvpolyPolySuppDef_6 P * (S * (P.totalDegree + 2 * (j + 1))) ^ (j + 1) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hc _)

lemma mvpoly_poly_tot_deg_le_lem_122 {s : MvPolynomial (Fin 9) ℤ} (h : IsMvpolyPolyMvpolyExistsPred18 s) : mvpolyPolySuppDef_6 s ≤ 1 ∧ s.totalDegree ≤ 1 := by
  rcases h with rfl | ⟨j, rfl⟩
  · simp [mvpolyPolySuppDef_6]
  · rw [mvpoly_poly_eq_lem_330, totalDegree_X]; simp

lemma tot_deg_le_of_mvpoly_poly_lem_78 {σ τ : Type} (lam : σ → MvPolynomial τ ℤ)
    (hl : ∀ s, mvpolyPolySuppDef_6 (lam s) ≤ 1 ∧ (lam s).totalDegree ≤ 1) (P : MvPolynomial σ ℤ) :
    mvpolyPolySuppDef_6 (bind₁ lam P) ≤ mvpolyPolySuppDef_6 P ∧ (bind₁ lam P).totalDegree ≤ P.totalDegree := by
  obtain ⟨h1, h2⟩ := AbelianHeightsNs446.G.supp_coeff_sum_mem_lem_48 σ τ P lam
  refine ⟨?_, h2 fun i => (hl i).2⟩
  simpa using h1 1 le_rfl fun i => (hl i).1

lemma tot_deg_le_of_mvpoly_poly_lem_254 (D T : ℕ) (F : MvPolynomial (Fin 4) ℤ) (IsPolyCoeffNatDegLePred6 : ∀ i, F.degreeOf i < D)
    (hc : ∀ m, |F.coeff m| ≤ 2 ^ T) :
    (rename wittSubspaceDef_314 F).totalDegree ≤ 4 * D ∧ mvpolyPolySuppDef_6 (rename wittSubspaceDef_314 F) ≤ D ^ 4 * 2 ^ T := by
  have hr : rename wittSubspaceDef_314 F = bind₁ (fun i => X (wittSubspaceDef_314 i)) F := by
    have := bind₁_rename (X : Fin 8 ⊕ Fin 9 → ArtinGaloisNs912) wittSubspaceDef_314 F
    rw [bind₁_X_left, AlgHom.id_apply] at this
    exact this
  obtain ⟨hn, hd⟩ := tot_deg_le_of_mvpoly_poly_lem_78 (fun i => (X (wittSubspaceDef_314 i) : ArtinGaloisNs912))
    (fun s => by rw [mvpoly_poly_eq_lem_330, totalDegree_X]; simp) F
  rw [hr]
  have hm : ∀ m ∈ F.support, ∀ i, m i < D := fun m hm i =>
    lt_of_le_of_lt (monomial_le_degreeOf i hm) (IsPolyCoeffNatDegLePred6 i)
  constructor
  · refine hd.trans ?_
    unfold totalDegree
    refine Finset.sup_le fun m hmem => ?_
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_four]
    have := hm m hmem
    have h0 := this 0; have h1 := this 1; have h2 := this 2; have h3 := this 3
    omega
  · refine hn.trans ?_
    unfold mvpolyPolySuppDef_6
    have hsub : F.support ⊆ (Fintype.piFinset fun _ : Fin 4 => Finset.range D).map
        Finsupp.equivFunOnFinite.symm.toEmbedding := by
      intro m hmem
      rw [Finset.mem_map]
      refine ⟨Finsupp.equivFunOnFinite m, ?_, by simp⟩
      rw [Fintype.mem_piFinset]
      intro i
      simpa using hm m hmem i
    have hcard : F.support.card ≤ D ^ 4 := by
      refine (Finset.card_le_card hsub).trans ?_
      rw [Finset.card_map, Fintype.card_piFinset]
      simp
    calc ∑ m ∈ F.support, (F.coeff m).natAbs ≤ ∑ _m ∈ F.support, 2 ^ T := by
          refine Finset.sum_le_sum fun m _ => ?_
          have := hc m
          have h' : ((F.coeff m).natAbs : ℤ) ≤ 2 ^ T := by rw [Int.natCast_natAbs]; exact this
          exact_mod_cast h'
      _ = F.support.card * 2 ^ T := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ D ^ 4 * 2 ^ T := Nat.mul_le_mul_right _ hcard

theorem tot_deg_sum_le_of_mvpoly_poly_lem (D T k : ℕ) (F : MvPolynomial (Fin 4) ℤ) (IsPolyCoeffNatDegLePred6 : ∀ i, F.degreeOf i < D)
    (hc : ∀ m, |F.coeff m| ≤ 2 ^ T) (v : Fin 4 → ℤ) (lam : Fin 8 ⊕ Fin 9 → MvPolynomial (Fin 9) ℤ)
    (hl : ∀ s, IsMvpolyPolyMvpolyExistsPred18 (lam s)) :
    (bind₁ lam ((⇑(sumDef_396 v))^[k] (rename wittSubspaceDef_314 F))).totalDegree ≤ 4 * D + 2 * k ∧
      mvpolyPolySuppDef_6 (bind₁ lam ((⇑(sumDef_396 v))^[k] (rename wittSubspaceDef_314 F))) ≤
        D ^ 4 * 2 ^ T * (8 * (∑ i, (v i).natAbs) * (4 * D + 2 * k)) ^ k := by
  obtain ⟨core_arithmetic_exists_lem_828, core_arithmetic_le_lem_1142⟩ := tot_deg_le_of_mvpoly_poly_lem_254 D T F IsPolyCoeffNatDegLePred6 hc
  obtain ⟨core_arithmetic_eq_lem_3242, hn1⟩ := deriv_tot_deg_le_of_mvpoly_poly_lem_36 v (rename wittSubspaceDef_314 F) k
  obtain ⟨hn2, has_deriv_eq_lem_62⟩ := tot_deg_le_of_mvpoly_poly_lem_78 lam (fun s => mvpoly_poly_tot_deg_le_lem_122 (hl s)) ((⇑(sumDef_396 v))^[k] (rename wittSubspaceDef_314 F))
  refine ⟨has_deriv_eq_lem_62.trans (by omega), hn2.trans (hn1.trans (Nat.mul_le_mul core_arithmetic_le_lem_1142 (Nat.pow_le_pow_left ?_ _)))⟩
  exact Nat.mul_le_mul_left _ (by omega)

end

end AbelianHeightsNs446.MatrixLinearNs1640.AbelianHeightsGenNs
