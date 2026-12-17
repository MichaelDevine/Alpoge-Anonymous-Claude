import Mathlib
import Proofs.Weierstrass.WeierstrassNumberFieldDerivation
import Proofs.MvPolynomial.MvpolyFinsetCoeffEq6

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace aux_sym_8266.aux_sym_6392.AuxNs1963

open aux_sym_8266.aux_sym_6392 aux_sym_8266.aux_sym_6392.A aux_sym_8266.G MvPolynomial

noncomputable section

lemma aux_eq_lem_2334 {σ : Type} (s : σ) : aux_sym_1060 (X s : MvPolynomial σ ℤ) = 1 := by
  rw [X, AuxNs4928.aux_eq_lem_10134]; rfl

lemma le_of_mvpoly_lem_124 {σ : Type} (a b c : MvPolynomial σ ℤ) : aux_sym_1060 (a * b * c) ≤ aux_sym_1060 a * aux_sym_1060 b * aux_sym_1060 c :=
  (AuxNs4928.aux_le_lem_3409 _ _).trans (Nat.mul_le_mul_right _ (AuxNs4928.aux_le_lem_3409 _ _))

lemma aux_le_lem_10385 (i : Fin 4) : aux_sym_1060 (aux_sym_403 i) ≤ 6 := by
  have h1 : aux_sym_1060 (C 3 * aux_sym_6084 i ^ 2) ≤ 3 := by
    refine (AuxNs4928.aux_le_lem_3409 _ _).trans ?_
    rw [AuxNs4928.mvpoly_eq_lem_60]
    have := AuxNs4928.le_of_mvpoly_lem_127 (aux_sym_6084 i) 2
    rw [aux_sym_6084, aux_eq_lem_2334, one_pow] at this
    rw [aux_sym_6084]; simpa using Nat.mul_le_mul_left 3 this
  have h2 : aux_sym_1060 (C 2 * aux_sym_1291 (aux_sym_3866 i) * aux_sym_6084 i) ≤ 2 := by
    refine (le_of_mvpoly_lem_124 _ _ _).trans ?_
    rw [AuxNs4928.mvpoly_eq_lem_60, aux_sym_1291, aux_sym_6084, aux_eq_lem_2334, aux_eq_lem_2334]; simp
  have h3 : aux_sym_1060 (aux_sym_1291 (aux_sym_7616 i)) ≤ 1 := by rw [aux_sym_1291, aux_eq_lem_2334]
  unfold aux_sym_403
  refine (AuxNs4928.aux_le_lem_10031 _ _).trans ?_
  refine (Nat.add_le_add_right (AuxNs4928.aux_le_lem_10031 _ _) _).trans ?_
  omega

lemma mvpoly_le_lem_32 (i : Fin 4) : (aux_sym_403 i).totalDegree ≤ 2 := by
  unfold aux_sym_403 aux_sym_6084 aux_sym_1291
  refine (totalDegree_add _ _).trans (max_le ((totalDegree_add _ _).trans (max_le ?_ ?_)) ?_)
  · refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C]
    refine (Nat.zero_add _).le.trans ((totalDegree_pow _ _).trans ?_)
    rw [totalDegree_X]
  · refine (totalDegree_mul _ _).trans ?_
    refine (Nat.add_le_add_right (totalDegree_mul _ _) _).trans ?_
    rw [totalDegree_C, totalDegree_X, totalDegree_X]
  · rw [totalDegree_X]; omega

lemma mvpoly_sum_eq_lem (v : Fin 4 → ℤ) (P : aux_sym_3135) :
    derivationSumDef_10 v P = ∑ i, C (v i) * (C 2 * aux_sym_3897 i * pderiv (Sum.inl (Fin.castAdd 4 i)) P +
      aux_sym_403 i * pderiv (Sum.inl (Fin.natAdd 4 i)) P) := by
  simp only [derivationSumDef_10, sum_eq_of_derivation_finset_lem_15, Derivation.smul_apply, aux_sym_5989, Derivation.add_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [zsmul_eq_mul, ← eq_intCast C]

lemma mvpoly_sum_le_lem_8 (v : Fin 4 → ℤ) (P : aux_sym_3135) :
    aux_sym_1060 (derivationSumDef_10 v P) ≤ 8 * (∑ i, (v i).natAbs) * P.totalDegree * aux_sym_1060 P ∧
      (derivationSumDef_10 v P).totalDegree ≤ P.totalDegree + 2 := by
  have hp := aux_sym_8266.G.aux_lem_11785
  rw [mvpoly_sum_eq_lem]
  constructor
  · refine (AuxNs4928.sum_le_of_mvpoly_finset_lem_12 _ _).trans ?_
    rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    refine (AuxNs4928.aux_le_lem_3409 _ _).trans ?_
    rw [AuxNs4928.mvpoly_eq_lem_60]
    have ha : aux_sym_1060 (C 2 * aux_sym_3897 i * pderiv (Sum.inl (Fin.castAdd 4 i)) P) ≤
        2 * (P.totalDegree * aux_sym_1060 P) := by
      refine (le_of_mvpoly_lem_124 _ _ _).trans ?_
      rw [AuxNs4928.mvpoly_eq_lem_60, aux_sym_3897, aux_eq_lem_2334]
      simpa using Nat.mul_le_mul_left 2 (hp _ (Sum.inl (Fin.castAdd 4 i)) P).1
    have hb : aux_sym_1060 (aux_sym_403 i * pderiv (Sum.inl (Fin.natAdd 4 i)) P) ≤
        6 * (P.totalDegree * aux_sym_1060 P) :=
      (AuxNs4928.aux_le_lem_3409 _ _).trans
        (Nat.mul_le_mul (aux_le_lem_10385 i) (hp _ (Sum.inl (Fin.natAdd 4 i)) P).1)
    have := Nat.mul_le_mul_left (v i).natAbs ((AuxNs4928.aux_le_lem_10031 _ _).trans (Nat.add_le_add ha hb))
    calc (v i).natAbs * aux_sym_1060 _ ≤ (v i).natAbs * (2 * (P.totalDegree * aux_sym_1060 P) +
          6 * (P.totalDegree * aux_sym_1060 P)) := this
      _ = 8 * (v i).natAbs * P.totalDegree * aux_sym_1060 P := by ring
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ => ?_)
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, Nat.zero_add]
    refine (totalDegree_add _ _).trans (max_le ?_ ?_)
    · refine (totalDegree_mul _ _).trans ?_
      refine (Nat.add_le_add_right (totalDegree_mul _ _) _).trans ?_
      rw [totalDegree_C, aux_sym_3897, totalDegree_X]
      have := (hp _ (Sum.inl (Fin.castAdd 4 i)) P).2
      omega
    · refine (totalDegree_mul _ _).trans ?_
      have := (hp _ (Sum.inl (Fin.natAdd 4 i)) P).2
      have := mvpoly_le_lem_32 i
      omega

lemma mvpoly_le_lem_252 (v : Fin 4 → ℤ) (P : aux_sym_3135) (j : ℕ) :
    ((⇑(derivationSumDef_10 v))^[j] P).totalDegree ≤ P.totalDegree + 2 * j ∧
      aux_sym_1060 ((⇑(derivationSumDef_10 v))^[j] P) ≤
        aux_sym_1060 P * (8 * (∑ i, (v i).natAbs) * (P.totalDegree + 2 * j)) ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    obtain ⟨h1, h2⟩ := mvpoly_sum_le_lem_8 v ((⇑(derivationSumDef_10 v))^[j] P)
    refine ⟨by omega, h1.trans ?_⟩
    set S := 8 * ∑ i, (v i).natAbs
    set Q := (⇑(derivationSumDef_10 v))^[j] P
    have hc : S * (P.totalDegree + 2 * j) ≤ S * (P.totalDegree + 2 * (j + 1)) :=
      Nat.mul_le_mul_left _ (by omega)
    calc S * Q.totalDegree * aux_sym_1060 Q
        ≤ S * (P.totalDegree + 2 * j) * (aux_sym_1060 P * (S * (P.totalDegree + 2 * j)) ^ j) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ ih.1) ih.2
      _ = aux_sym_1060 P * (S * (P.totalDegree + 2 * j)) ^ (j + 1) := by ring
      _ ≤ aux_sym_1060 P * (S * (P.totalDegree + 2 * (j + 1))) ^ (j + 1) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hc _)

lemma mvpoly_le_lem_172 {s : MvPolynomial (Fin 9) ℤ} (h : auxDef_13952 s) : aux_sym_1060 s ≤ 1 ∧ s.totalDegree ≤ 1 := by
  rcases h with rfl | ⟨j, rfl⟩
  · simp [aux_sym_1060]
  · rw [aux_eq_lem_2334, totalDegree_X]; simp

lemma mvpoly_le_lem_79 {σ τ : Type} (lam : σ → MvPolynomial τ ℤ)
    (hl : ∀ s, aux_sym_1060 (lam s) ≤ 1 ∧ (lam s).totalDegree ≤ 1) (P : MvPolynomial σ ℤ) :
    aux_sym_1060 (bind₁ lam P) ≤ aux_sym_1060 P ∧ (bind₁ lam P).totalDegree ≤ P.totalDegree := by
  obtain ⟨h1, h2⟩ := aux_sym_8266.G.aux_lem_28126 σ τ P lam
  refine ⟨?_, h2 fun i => (hl i).2⟩
  simpa using h1 1 le_rfl fun i => (hl i).1

lemma mvpoly_le_of_coeff_lem_3 (D T : ℕ) (F : MvPolynomial (Fin 4) ℤ) (aux_sym_8921 : ∀ i, F.degreeOf i < D)
    (hc : ∀ m, |F.coeff m| ≤ 2 ^ T) :
    (rename auxDef_3839 F).totalDegree ≤ 4 * D ∧ aux_sym_1060 (rename auxDef_3839 F) ≤ D ^ 4 * 2 ^ T := by
  have hr : rename auxDef_3839 F = bind₁ (fun i => X (auxDef_3839 i)) F := by
    have := bind₁_rename (X : Fin 8 ⊕ Fin 9 → aux_sym_3135) auxDef_3839 F
    rw [bind₁_X_left, AlgHom.id_apply] at this
    exact this
  obtain ⟨hn, hd⟩ := mvpoly_le_lem_79 (fun i => (X (auxDef_3839 i) : aux_sym_3135))
    (fun s => by rw [aux_eq_lem_2334, totalDegree_X]; simp) F
  rw [hr]
  have hm : ∀ m ∈ F.support, ∀ i, m i < D := fun m hm i =>
    lt_of_le_of_lt (monomial_le_degreeOf i hm) (aux_sym_8921 i)
  constructor
  · refine hd.trans ?_
    unfold totalDegree
    refine Finset.sup_le fun m hmem => ?_
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_four]
    have := hm m hmem
    have h0 := this 0; have h1 := this 1; have h2 := this 2; have h3 := this 3
    omega
  · refine hn.trans ?_
    unfold aux_sym_1060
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

theorem mvpoly_sum_le_of_coeff_lem (D T k : ℕ) (F : MvPolynomial (Fin 4) ℤ) (aux_sym_8921 : ∀ i, F.degreeOf i < D)
    (hc : ∀ m, |F.coeff m| ≤ 2 ^ T) (v : Fin 4 → ℤ) (lam : Fin 8 ⊕ Fin 9 → MvPolynomial (Fin 9) ℤ)
    (hl : ∀ s, auxDef_13952 (lam s)) :
    (bind₁ lam ((⇑(derivationSumDef_10 v))^[k] (rename auxDef_3839 F))).totalDegree ≤ 4 * D + 2 * k ∧
      aux_sym_1060 (bind₁ lam ((⇑(derivationSumDef_10 v))^[k] (rename auxDef_3839 F))) ≤
        D ^ 4 * 2 ^ T * (8 * (∑ i, (v i).natAbs) * (4 * D + 2 * k)) ^ k := by
  obtain ⟨aux_sym_6653, aux_sym_1930⟩ := mvpoly_le_of_coeff_lem_3 D T F aux_sym_8921 hc
  obtain ⟨aux_sym_1538, hn1⟩ := mvpoly_le_lem_252 v (rename auxDef_3839 F) k
  obtain ⟨hn2, aux_sym_5488⟩ := mvpoly_le_lem_79 lam (fun s => mvpoly_le_lem_172 (hl s)) ((⇑(derivationSumDef_10 v))^[k] (rename auxDef_3839 F))
  refine ⟨aux_sym_5488.trans (by omega), hn2.trans (hn1.trans (Nat.mul_le_mul aux_sym_1930 (Nat.pow_le_pow_left ?_ _)))⟩
  exact Nat.mul_le_mul_left _ (by omega)

end

end aux_sym_8266.aux_sym_6392.AuxNs1963
