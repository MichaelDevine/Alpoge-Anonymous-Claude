import Proofs.AbelianHeights.AbelianHeightsNs284AbelianHeights194

noncomputable section
namespace Arithmetic2.AbelianHeightsStateNs.AbelianHeightsNs284
open MvPolynomial

private def mvpolyPolyDef_324 {r D : ℕ} (α : Fin r → Fin (D + 1)) : Fin r →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => (α i : ℕ)

private lemma inj_eq_lem_206 {r D : ℕ} : Function.Injective (mvpolyPolyDef_324 (r := r) (D := D)) := by
  intro α β h
  funext i
  apply Fin.ext
  have := DFunLike.congr_fun h i
  simpa [mvpolyPolyDef_324] using this

private def mvpolyPolyDef_528 {F : Type} [Field F] {r D : ℕ} (u : (Fin r → Fin (D + 1)) × Fin (D + 1) → F) :
    MvPolynomial (Fin r) (Polynomial F) :=
  ∑ c, monomial (mvpolyPolyDef_324 c.1) (Polynomial.monomial (c.2 : ℕ) (u c))

private lemma coeff_sum_eq_lem_30 {F : Type} [Field F] {r D : ℕ}
    (u : (Fin r → Fin (D + 1)) × Fin (D + 1) → F) (α : Fin r →₀ ℕ) (k : ℕ) :
    ((mvpolyPolyDef_528 u).coeff α).coeff k = ∑ c, if mvpolyPolyDef_324 c.1 = α ∧ (c.2 : ℕ) = k then u c else 0 := by
  unfold mvpolyPolyDef_528
  rw [coeff_sum, Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [coeff_monomial]
  split_ifs with h1 h2 h2 <;> simp_all [Polynomial.coeff_monomial]

private lemma sum_exists_lem_344 {ι M : Type} [Fintype ι] [AddCommMonoid M] (p : ι → Prop) [DecidablePred p]
    (u : ι → M) (h : ∀ a b, p a → p b → a = b) :
    (∑ c, if p c then u c else 0) = 0 ∨ ∃ c, (∑ c, if p c then u c else 0) = u c := by
  by_cases hc : ∃ c, p c
  · obtain ⟨c, hc⟩ := hc
    refine Or.inr ⟨c, ?_⟩
    rw [Finset.sum_eq_single c (fun b _ hb => ite_eq_right fun hp => hb (h b c hp hc)) (by simp), ite_eq_left hc]
  · exact Or.inl (Finset.sum_eq_zero fun c _ => ite_eq_right fun hp => hc ⟨c, hp⟩)

private lemma polynomial_rings_eq_lem_2596 {r D : ℕ} (α : Fin r →₀ ℕ) (k : ℕ) (a b : (Fin r → Fin (D + 1)) × Fin (D + 1)) :
    (mvpolyPolyDef_324 a.1 = α ∧ (a.2 : ℕ) = k) → (mvpolyPolyDef_324 b.1 = α ∧ (b.2 : ℕ) = k) → a = b := by
  rintro ⟨h1, h2⟩ ⟨h3, h4⟩
  exact Prod.ext (inj_eq_lem_206 (h1.trans h3.symm)) (Fin.ext (h2.trans h4.symm))

private lemma coeff_exists_lem_60 {F : Type} [Field F] {r D : ℕ}
    (u : (Fin r → Fin (D + 1)) × Fin (D + 1) → F) (α : Fin r →₀ ℕ) (k : ℕ) :
    ((mvpolyPolyDef_528 u).coeff α).coeff k = 0 ∨ ∃ c, ((mvpolyPolyDef_528 u).coeff α).coeff k = u c := by
  rw [coeff_sum_eq_lem_30]
  exact sum_exists_lem_344 _ u (polynomial_rings_eq_lem_2596 α k)

private lemma polynomial_rings_ne_zero_lem_362 {F : Type} [Field F] {r D : ℕ}
    (u : (Fin r → Fin (D + 1)) × Fin (D + 1) → F) (hu : u ≠ 0) : mvpolyPolyDef_528 u ≠ 0 := by
  obtain ⟨c, hc⟩ := Function.ne_iff.mp hu
  intro h0
  apply hc
  have h := coeff_sum_eq_lem_30 u (mvpolyPolyDef_324 c.1) c.2
  rw [Finset.sum_eq_single c (fun b _ hb => ite_eq_right fun hp => hb (polynomial_rings_eq_lem_2596 _ _ b c hp ⟨rfl, rfl⟩))
    (by simp), ite_eq_left ⟨rfl, rfl⟩, h0] at h
  simpa using h.symm

private def tensor_liouville_eq_lem_678 {F : Type} [Field F] {r D : ℕ} (f : Fin r → MvPolynomial (Fin r) F) (j : Fin r)
    (c : (Fin r → Fin (D + 1)) × Fin (D + 1)) : MvPolynomial (Fin r) F :=
  (∏ i, f i ^ (c.1 i : ℕ)) * X j ^ (c.2 : ℕ)

private lemma poly_sum_eq_of_mvpoly_lem_2 {F : Type} [Field F] {r D : ℕ} (f : Fin r → MvPolynomial (Fin r) F) (j : Fin r)
    (u : (Fin r → Fin (D + 1)) × Fin (D + 1) → F) :
    eval₂ (Polynomial.aeval (X j)).toRingHom f (mvpolyPolyDef_528 u) = ∑ c, C (u c) * tensor_liouville_eq_lem_678 f j c := by
  unfold mvpolyPolyDef_528 tensor_liouville_eq_lem_678
  rw [eval₂_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [eval₂_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
  simp [mvpolyPolyDef_324, Polynomial.aeval_monomial, algebraMap_eq]
  ring

private lemma tot_deg_le_of_mvpoly_poly_lem_170 {F : Type} [Field F] {r n : ℕ} (f : Fin r → MvPolynomial (Fin r) F)
    (j : Fin r) (hn : 1 ≤ n) (IsPolyCoeffNatDegLePred6 : ∀ i, (f i).totalDegree ≤ n)
    (c : (Fin r → Fin (abelianHeightsDef_194 r n + 1)) × Fin (abelianHeightsDef_194 r n + 1)) :
    (tensor_liouville_eq_lem_678 f j c).totalDegree ≤ IsSuppCoeffNatDegLePred r n := by
  unfold tensor_liouville_eq_lem_678 IsSuppCoeffNatDegLePred
  have norm_le_lem_26 : (c.2 : ℕ) ≤ abelianHeightsDef_194 r n := Nat.lt_succ_iff.mp c.2.isLt
  have mvpoly_poly_tot_deg_le_lem_206 : (∏ i, f i ^ (c.1 i : ℕ)).totalDegree ≤ r * (abelianHeightsDef_194 r n * n) := by
    refine (totalDegree_finsetProd _ _).trans ?_
    have : ∀ i ∈ (Finset.univ : Finset (Fin r)), (f i ^ (c.1 i : ℕ)).totalDegree ≤ abelianHeightsDef_194 r n * n := by
      intro i _
      exact (totalDegree_pow _ _).trans
        (Nat.mul_le_mul (Nat.lt_succ_iff.mp (c.1 i).isLt) (IsPolyCoeffNatDegLePred6 i))
    simpa using Finset.sum_le_sum this
  have hX : (X j ^ (c.2 : ℕ) : MvPolynomial (Fin r) F).totalDegree ≤ abelianHeightsDef_194 r n := by
    rw [totalDegree_X_pow]; exact norm_le_lem_26
  have hD : abelianHeightsDef_194 r n ≤ n * abelianHeightsDef_194 r n := Nat.le_mul_of_pos_left _ hn
  refine (totalDegree_mul _ _).trans ?_
  calc _ ≤ r * (abelianHeightsDef_194 r n * n) + n * abelianHeightsDef_194 r n := Nat.add_le_add mvpoly_poly_tot_deg_le_lem_206 (hX.trans hD)
    _ = (r + 1) * n * abelianHeightsDef_194 r n := by ring

private lemma coeff_eq_zero_of_mvpoly_poly_lem_10 {F : Type} [Field F] {r n : ℕ} (f : Fin r → MvPolynomial (Fin r) F)
    (j : Fin r) (hn : 1 ≤ n) (IsPolyCoeffNatDegLePred6 : ∀ i, (f i).totalDegree ≤ n)
    (c : (Fin r → Fin (abelianHeightsDef_194 r n + 1)) × Fin (abelianHeightsDef_194 r n + 1)) (γ : Fin r →₀ ℕ) (i : Fin r)
    (hi : IsSuppCoeffNatDegLePred r n < γ i) : (tensor_liouville_eq_lem_678 f j c).coeff γ = 0 := by
  apply coeff_eq_zero_of_totalDegree_lt
  have hmem : i ∈ γ.support := Finsupp.mem_support_iff.mpr (by omega)
  exact (tot_deg_le_of_mvpoly_poly_lem_170 f j hn IsPolyCoeffNatDegLePred6 c).trans_lt
    (hi.trans_le (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hmem))

private lemma sum_eq_zero_of_mvpoly_poly_lem_20 {F : Type} [Field F] {r n : ℕ} (f : Fin r → MvPolynomial (Fin r) F)
    (j : Fin r) (hn : 1 ≤ n) (IsPolyCoeffNatDegLePred6 : ∀ i, (f i).totalDegree ≤ n)
    (u : (Fin r → Fin (abelianHeightsDef_194 r n + 1)) × Fin (abelianHeightsDef_194 r n + 1) → F)
    (h_det_hyp_42 : (matrixMvpolyPolyDef_2 f j (abelianHeightsDef_194 r n) (IsSuppCoeffNatDegLePred r n)).mulVec u = 0) :
    ∑ c, C (u c) * tensor_liouville_eq_lem_678 f j c = 0 := by
  ext γ
  simp only [coeff_sum, coeff_C_mul]
  suffices hs : ∑ c, u c * (tensor_liouville_eq_lem_678 f j c).coeff γ = 0 by rw [hs]; simp
  by_cases prod_prop_lem : ∀ i, γ i ≤ IsSuppCoeffNatDegLePred r n
  · let γ' : Fin r → Fin (IsSuppCoeffNatDegLePred r n + 1) := fun i => ⟨γ i, Nat.lt_succ_of_le (prod_prop_lem i)⟩
    have hγ : Finsupp.equivFunOnFinite.symm (fun i => (γ' i : ℕ)) = γ := by
      ext i; simp [γ']
    have h := congrFun h_det_hyp_42 γ'
    simp only [Matrix.mulVec, dotProduct, matrixMvpolyPolyDef_2, Matrix.of_apply, Pi.zero_apply, hγ] at h
    rw [← h]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [mul_comm]; rfl
  · push Not at prod_prop_lem
    obtain ⟨i, hi⟩ := prod_prop_lem
    exact Finset.sum_eq_zero fun c _ => by rw [coeff_eq_zero_of_mvpoly_poly_lem_10 f j hn IsPolyCoeffNatDegLePred6 c γ i hi, mul_zero]

theorem card_eq_lem_110 : IsAbelianHeightsEqPred156 := by
  intro h_step_hyp_33864 hKM h_ne_zero_hyp_538 F _ r n f a j hn IsPolyCoeffNatDegLePred6 matrix_linear_eq_of_mvpoly_poly_lem_12 h_step_hyp_5298
  have hcard : Fintype.card (Fin r → Fin (IsSuppCoeffNatDegLePred r n + 1)) = coreArithmeticDef_404 r n := by
    simp [coreArithmeticDef_404]
  obtain ⟨m, u, hm, hu, h_det_hyp_42, artin_galois_exists_of_submodule_matrix_lem⟩ := hKM _ _ F (matrixMvpolyPolyDef_2 f j (abelianHeightsDef_194 r n) (IsSuppCoeffNatDegLePred r n)) (h_step_hyp_33864 r n hn)
  have hP : eval₂ (Polynomial.aeval (X j)).toRingHom f (mvpolyPolyDef_528 u) = 0 := by
    rw [poly_sum_eq_of_mvpoly_lem_2]; exact sum_eq_zero_of_mvpoly_poly_lem_20 f j hn IsPolyCoeffNatDegLePred6 u h_det_hyp_42
  obtain ⟨α, hα, witt_subspace_prop_of_mvpoly_poly_lem_138⟩ := h_ne_zero_hyp_538 (Fin r) F f (X j) a (mvpolyPolyDef_528 u) (polynomial_rings_ne_zero_lem_362 u hu) matrix_linear_eq_of_mvpoly_poly_lem_12 h_step_hyp_5298 hP
  refine ⟨(mvpolyPolyDef_528 u).coeff α, hα, by simpa using witt_subspace_prop_of_mvpoly_poly_lem_138, fun k => ?_⟩
  rcases coeff_exists_lem_60 u α k with h | ⟨c, hc⟩
  · exact Or.inl h
  · rw [hc]
    rcases artin_galois_exists_of_submodule_matrix_lem c with h | ⟨polynomial_rings_eq_lem_4394, det_ne_zero_of_lin_indep_lem, h⟩
    · exact Or.inl h
    · exact Or.inr ⟨m, polynomial_rings_eq_lem_4394, det_ne_zero_of_lin_indep_lem, hcard ▸ hm, h⟩

end Arithmetic2.AbelianHeightsStateNs.AbelianHeightsNs284
