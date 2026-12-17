import Proofs.NumberField.NumberFieldMvpolyPoly93

noncomputable section
namespace aux_sym_5167.AuxNs409.AuxNs3282
open MvPolynomial

private def finsuppDef_13 {r D : ℕ} (α : Fin r → Fin (D + 1)) : Fin r →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => (α i : ℕ)

private lemma aux_injective_lem_159 {r D : ℕ} : Function.Injective (finsuppDef_13 (r := r) (D := D)) := by
  intro α β h
  funext i
  apply Fin.ext
  have := DFunLike.congr_fun h i
  simpa [finsuppDef_13] using this

private def mvpolyPolySumDef_3 {F : Type} [Field F] {r D : ℕ} (u : (Fin r → Fin (D + 1)) × Fin (D + 1) → F) :
    MvPolynomial (Fin r) (Polynomial F) :=
  ∑ c, monomial (finsuppDef_13 c.1) (Polynomial.monomial (c.2 : ℕ) (u c))

private lemma coeff_sum_eq_lem_28 {F : Type} [Field F] {r D : ℕ}
    (u : (Fin r → Fin (D + 1)) × Fin (D + 1) → F) (α : Fin r →₀ ℕ) (k : ℕ) :
    ((mvpolyPolySumDef_3 u).coeff α).coeff k = ∑ c, if finsuppDef_13 c.1 = α ∧ (c.2 : ℕ) = k then u c else 0 := by
  unfold mvpolyPolySumDef_3
  rw [coeff_sum, Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [coeff_monomial]
  split_ifs with h1 h2 h2 <;> simp_all [Polynomial.coeff_monomial]

private lemma sum_eq_zero_lem_47 {ι M : Type} [Fintype ι] [AddCommMonoid M] (p : ι → Prop) [DecidablePred p]
    (u : ι → M) (h : ∀ a b, p a → p b → a = b) :
    (∑ c, if p c then u c else 0) = 0 ∨ ∃ c, (∑ c, if p c then u c else 0) = u c := by
  by_cases hc : ∃ c, p c
  · obtain ⟨c, hc⟩ := hc
    refine Or.inr ⟨c, ?_⟩
    rw [Finset.sum_eq_single c (fun b _ hb => ite_eq_right fun hp => hb (h b c hp hc)) (by simp), ite_eq_left hc]
  · exact Or.inl (Finset.sum_eq_zero fun c _ => ite_eq_right fun hp => hc ⟨c, hp⟩)

private lemma aux_eq_lem_5862 {r D : ℕ} (α : Fin r →₀ ℕ) (k : ℕ) (a b : (Fin r → Fin (D + 1)) × Fin (D + 1)) :
    (finsuppDef_13 a.1 = α ∧ (a.2 : ℕ) = k) → (finsuppDef_13 b.1 = α ∧ (b.2 : ℕ) = k) → a = b := by
  rintro ⟨h1, h2⟩ ⟨h3, h4⟩
  exact Prod.ext (aux_injective_lem_159 (h1.trans h3.symm)) (Fin.ext (h2.trans h4.symm))

private lemma aux_sym_7462 {F : Type} [Field F] {r D : ℕ}
    (u : (Fin r → Fin (D + 1)) × Fin (D + 1) → F) (α : Fin r →₀ ℕ) (k : ℕ) :
    ((mvpolyPolySumDef_3 u).coeff α).coeff k = 0 ∨ ∃ c, ((mvpolyPolySumDef_3 u).coeff α).coeff k = u c := by
  rw [coeff_sum_eq_lem_28]
  exact sum_eq_zero_lem_47 _ u (aux_eq_lem_5862 α k)

private lemma aux_ne_zero_lem_889 {F : Type} [Field F] {r D : ℕ}
    (u : (Fin r → Fin (D + 1)) × Fin (D + 1) → F) (hu : u ≠ 0) : mvpolyPolySumDef_3 u ≠ 0 := by
  obtain ⟨c, hc⟩ := Function.ne_iff.mp hu
  intro h0
  apply hc
  have h := coeff_sum_eq_lem_28 u (finsuppDef_13 c.1) c.2
  rw [Finset.sum_eq_single c (fun b _ hb => ite_eq_right fun hp => hb (aux_eq_lem_5862 _ _ b c hp ⟨rfl, rfl⟩))
    (by simp), ite_eq_left ⟨rfl, rfl⟩, h0] at h
  simpa using h.symm

private def aux_decl_832 {F : Type} [Field F] {r D : ℕ} (f : Fin r → MvPolynomial (Fin r) F) (j : Fin r)
    (c : (Fin r → Fin (D + 1)) × Fin (D + 1)) : MvPolynomial (Fin r) F :=
  (∏ i, f i ^ (c.1 i : ℕ)) * X j ^ (c.2 : ℕ)

private lemma poly_aeval_eq_of_mvpoly_lem_19 {F : Type} [Field F] {r D : ℕ} (f : Fin r → MvPolynomial (Fin r) F) (j : Fin r)
    (u : (Fin r → Fin (D + 1)) × Fin (D + 1) → F) :
    eval₂ (Polynomial.aeval (X j)).toRingHom f (mvpolyPolySumDef_3 u) = ∑ c, C (u c) * aux_decl_832 f j c := by
  unfold mvpolyPolySumDef_3 aux_decl_832
  rw [eval₂_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [eval₂_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
  simp [finsuppDef_13, Polynomial.aeval_monomial, algebraMap_eq]
  ring

private lemma mvpoly_le_lem_155 {F : Type} [Field F] {r n : ℕ} (f : Fin r → MvPolynomial (Fin r) F)
    (j : Fin r) (hn : 1 ≤ n) (aux_sym_8921 : ∀ i, (f i).totalDegree ≤ n)
    (c : (Fin r → Fin (auxDef_2815 r n + 1)) × Fin (auxDef_2815 r n + 1)) :
    (aux_decl_832 f j c).totalDegree ≤ auxDef_811 r n := by
  unfold aux_decl_832 auxDef_811
  have aux_sym_514 : (c.2 : ℕ) ≤ auxDef_2815 r n := Nat.lt_succ_iff.mp c.2.isLt
  have aux_sym_8200 : (∏ i, f i ^ (c.1 i : ℕ)).totalDegree ≤ r * (auxDef_2815 r n * n) := by
    refine (totalDegree_finsetProd _ _).trans ?_
    have : ∀ i ∈ (Finset.univ : Finset (Fin r)), (f i ^ (c.1 i : ℕ)).totalDegree ≤ auxDef_2815 r n * n := by
      intro i _
      exact (totalDegree_pow _ _).trans
        (Nat.mul_le_mul (Nat.lt_succ_iff.mp (c.1 i).isLt) (aux_sym_8921 i))
    simpa using Finset.sum_le_sum this
  have hX : (X j ^ (c.2 : ℕ) : MvPolynomial (Fin r) F).totalDegree ≤ auxDef_2815 r n := by
    rw [totalDegree_X_pow]; exact aux_sym_514
  have hD : auxDef_2815 r n ≤ n * auxDef_2815 r n := Nat.le_mul_of_pos_left _ hn
  refine (totalDegree_mul _ _).trans ?_
  calc _ ≤ r * (auxDef_2815 r n * n) + n * auxDef_2815 r n := Nat.add_le_add aux_sym_8200 (hX.trans hD)
    _ = (r + 1) * n * auxDef_2815 r n := by ring

private lemma coeff_eq_zero_of_mvpoly_lem_4 {F : Type} [Field F] {r n : ℕ} (f : Fin r → MvPolynomial (Fin r) F)
    (j : Fin r) (hn : 1 ≤ n) (aux_sym_8921 : ∀ i, (f i).totalDegree ≤ n)
    (c : (Fin r → Fin (auxDef_2815 r n + 1)) × Fin (auxDef_2815 r n + 1)) (γ : Fin r →₀ ℕ) (i : Fin r)
    (hi : auxDef_811 r n < γ i) : (aux_decl_832 f j c).coeff γ = 0 := by
  apply coeff_eq_zero_of_totalDegree_lt
  have hmem : i ∈ γ.support := Finsupp.mem_support_iff.mpr (by omega)
  exact (mvpoly_le_lem_155 f j hn aux_sym_8921 c).trans_lt
    (hi.trans_le (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hmem))

private lemma sum_eq_zero_of_mvpoly_matrix_lem_2 {F : Type} [Field F] {r n : ℕ} (f : Fin r → MvPolynomial (Fin r) F)
    (j : Fin r) (hn : 1 ≤ n) (aux_sym_8921 : ∀ i, (f i).totalDegree ≤ n)
    (u : (Fin r → Fin (auxDef_2815 r n + 1)) × Fin (auxDef_2815 r n + 1) → F)
    (h_step_19339 : (mvpolyMatrixCoeffDef f j (auxDef_2815 r n) (auxDef_811 r n)).mulVec u = 0) :
    ∑ c, C (u c) * aux_decl_832 f j c = 0 := by
  ext γ
  simp only [coeff_sum, coeff_C_mul]
  suffices hs : ∑ c, u c * (aux_decl_832 f j c).coeff γ = 0 by rw [hs]; simp
  by_cases aux_sym_903 : ∀ i, γ i ≤ auxDef_811 r n
  · let γ' : Fin r → Fin (auxDef_811 r n + 1) := fun i => ⟨γ i, Nat.lt_succ_of_le (aux_sym_903 i)⟩
    have hγ : Finsupp.equivFunOnFinite.symm (fun i => (γ' i : ℕ)) = γ := by
      ext i; simp [γ']
    have h := congrFun h_step_19339 γ'
    simp only [Matrix.mulVec, dotProduct, mvpolyMatrixCoeffDef, Matrix.of_apply, Pi.zero_apply, hγ] at h
    rw [← h]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [mul_comm]; rfl
  · push Not at aux_sym_903
    obtain ⟨i, hi⟩ := aux_sym_903
    exact Finset.sum_eq_zero fun c _ => by rw [coeff_eq_zero_of_mvpoly_lem_4 f j hn aux_sym_8921 c γ i hi, mul_zero]

theorem aux_lem_5902 : auxDef_2082 := by
  intro h_step_29835 hKM h_step_15425 F _ r n f a j hn aux_sym_8921 aux_sym_398 h_step_4656
  have hcard : Fintype.card (Fin r → Fin (auxDef_811 r n + 1)) = auxDef_1875 r n := by
    simp [auxDef_1875]
  obtain ⟨m, u, hm, hu, h_step_19339, aux_sym_2099⟩ := hKM _ _ F (mvpolyMatrixCoeffDef f j (auxDef_2815 r n) (auxDef_811 r n)) (h_step_29835 r n hn)
  have hP : eval₂ (Polynomial.aeval (X j)).toRingHom f (mvpolyPolySumDef_3 u) = 0 := by
    rw [poly_aeval_eq_of_mvpoly_lem_19]; exact sum_eq_zero_of_mvpoly_matrix_lem_2 f j hn aux_sym_8921 u h_step_19339
  obtain ⟨α, hα, aux_sym_5102⟩ := h_step_15425 (Fin r) F f (X j) a (mvpolyPolySumDef_3 u) (aux_ne_zero_lem_889 u hu) aux_sym_398 h_step_4656 hP
  refine ⟨(mvpolyPolySumDef_3 u).coeff α, hα, by simpa using aux_sym_5102, fun k => ?_⟩
  rcases aux_sym_7462 u α k with h | ⟨c, hc⟩
  · exact Or.inl h
  · rw [hc]
    rcases aux_sym_2099 c with h | ⟨aux_sym_6674, aux_sym_3327, h⟩
    · exact Or.inl h
    · exact Or.inr ⟨m, aux_sym_6674, aux_sym_3327, hcard ▸ hm, h⟩

end aux_sym_5167.AuxNs409.AuxNs3282
