import Proofs.PolynomialRings.ArtinGaloisGeneratorsNsPolynomialRingsIff

namespace Arithmetic2.CoreArithmeticNs3662.ArtinGaloisNs2148.ArtinGaloisGeneratorsNs

open Arithmetic2.CoreArithmeticNs3662 Arithmetic2.CoreArithmeticNs3662.ArtinGaloisNs2148 Polynomial Module

section WittSubspaceNs360

variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k]

theorem artin_galois_le_lem_1568 (h : LinearRecurrenceNs64) (Q Pinf : Place k (RatFunc k))
    (huniq : ∀ Q : Place k (RatFunc k), Q.nat_deg_exists_lem RatFunc.X = -1 → Q = Pinf) (hQ : Q ≠ Pinf) :
    0 ≤ Q.nat_deg_exists_lem RatFunc.X := by
  have : MatrixLinearNs232 k (RatFunc k) := (h.val_fld_5754 k).1
  rcases (h.val_fld_166 k).1 Q with ⟨c, hc⟩ | hX
  · have IsSumExistsPred28 : Q.suppSumProdDef 0 (RatFunc.X - algebraMap k (RatFunc k) c + algebraMap k (RatFunc k) c) :=
      h.artinGaloisDef_482 k _ Q 0 _ _ (Or.inr (by rw [hc]; omega)) (Q.artin_galois_eq_lem_1500 h.val_fld_270 c)
    rw [sub_add_cancel] at IsSumExistsPred28
    exact (Q.matrix_linear_iff_lem_570 RatFunc.X_ne_zero).mp IsSumExistsPred28
  · exact absurd (huniq Q hX) hQ

variable {F : Type} [Field F] [Algebra k F] [Algebra (RatFunc k) F]
  [IsScalarTower k (RatFunc k) F] [FiniteDimensional (RatFunc k) F] [MatrixLinearNs232 k F]
  {a b : ℕ} {c : ℕ × ℕ → k}

theorem polynomial_rings_eq_lem_5426 (h : LinearRecurrenceNs64) (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b)
    (hc : c (b, 0) ≠ 0) (hle : finrank (RatFunc k) F ≤ a) {y : F}
    (heq : y ^ a + ∑ p ∈ IsPolynomialRingsLePred a b,
      algebraMap k F (c p) * algebraMap (RatFunc k) F RatFunc.X ^ p.1 * y ^ p.2 = 0) :
    ∃ P : Place k F, P.nat_deg_exists_lem (algebraMap (RatFunc k) F RatFunc.X) = -a ∧ P.nat_deg_exists_lem y = -b ∧
      ∀ Q : Place k F, Q ≠ P →
        Q.suppSumProdDef 0 (algebraMap (RatFunc k) F RatFunc.X) ∧ Q.suppSumProdDef 0 y := by
  classical
  have : MatrixLinearNs232 k (RatFunc k) := (h.val_fld_5754 k).1
  set x := algebraMap (RatFunc k) F RatFunc.X with h_step_hyp_6264
  have hx : x ≠ 0 := (_root_.map_ne_zero _).mpr RatFunc.X_ne_zero
  obtain ⟨Pinf, h_sum_le_hyp_18, huniq⟩ := (h.val_fld_166 k).2.2
  obtain ⟨S, hS, hsum⟩ := h.val_fld_6272 k (RatFunc k) F Pinf
  have h_step_hyp_30152 : ∀ Q : Place k F,
      Q.nat_deg_exists_lem x = (Q.matrix_linear_ne_zero_lem_412 (RatFunc k) : ℤ) * (Q.IsPolynomialRingsLePred (RatFunc k)).nat_deg_exists_lem RatFunc.X :=
    fun Q => h.val_fld_3882 k _ F Q _ RatFunc.X_ne_zero
  have hpos : 0 < finrank (RatFunc k) F := Module.finrank_pos
  obtain ⟨P, h_step_hyp_36616, h_sum_eq_zero_hyp⟩ : ∃ P ∈ S, 0 < P.matrix_linear_ne_zero_lem_412 (RatFunc k) := by
    by_contra hno
    have : ∑ Q ∈ S, Q.matrix_linear_ne_zero_lem_412 (RatFunc k) = 0 :=
      Finset.sum_eq_zero fun Q hQ => Nat.eq_zero_of_not_pos fun hp => hno ⟨Q, hQ, hp⟩
    omega
  set e := P.matrix_linear_ne_zero_lem_412 (RatFunc k) with h_step_hyp_55846
  have hPx : P.nat_deg_exists_lem x = -(e : ℤ) := by
    rw [h_step_hyp_30152, (hS P).2 h_step_hyp_36616, h_sum_le_hyp_18]
    ring
  have hrel := polynomial_rings_eq_of_coprime_sum_lem h ha hb hab hc hx heq P (by omega)
  rw [hPx] at hrel
  have hdvd : a ∣ e := by
    have : (a : ℤ) ∣ ((b * e : ℕ) : ℤ) := ⟨-P.nat_deg_exists_lem y, by push_cast; linarith⟩
    exact hab.dvd_of_dvd_mul_left (Int.natCast_dvd_natCast.mp this)
  have h_finrank_le_hyp_22 : e ≤ finrank (RatFunc k) F :=
    hsum ▸ Finset.single_le_sum (f := fun Q : Place k F => Q.matrix_linear_ne_zero_lem_412 (RatFunc k))
      (fun _ _ => Nat.zero_le _) h_step_hyp_36616
  have he : e = a := le_antisymm (h_finrank_le_hyp_22.trans hle) (Nat.le_of_dvd h_sum_eq_zero_hyp hdvd)
  refine ⟨P, by rw [hPx, he], ?_, fun Q hQ => ?_⟩
  · rw [he] at hrel
    have ha' : (0 : ℤ) < a := by exact_mod_cast ha
    nlinarith
  · have hxQ : 0 ≤ Q.nat_deg_exists_lem x := by
      rw [h_step_hyp_30152]
      by_cases h_eq_hyp_9456 : Q.IsPolynomialRingsLePred (RatFunc k) = Pinf
      · have h_lt_hyp_898 := (hS Q).1 h_eq_hyp_9456
        have h_step_hyp_18170 : e + Q.matrix_linear_ne_zero_lem_412 (RatFunc k) ≤ finrank (RatFunc k) F := by
          rw [← hsum, h_step_hyp_55846, ← Finset.sum_pair (Ne.symm hQ)]
          refine Finset.sum_le_sum_of_subset fun R hR => ?_
          rcases Finset.mem_insert.mp hR with rfl | hR
          · exact h_step_hyp_36616
          · rw [Finset.mem_singleton.mp hR]
            exact h_lt_hyp_898
        have : Q.matrix_linear_ne_zero_lem_412 (RatFunc k) = 0 := by omega
        simp [this]
      · exact mul_nonneg (by positivity) (artin_galois_le_lem_1568 h _ Pinf huniq h_eq_hyp_9456)
    exact ⟨Or.inr hxQ, polynomial_rings_prop_of_sum_lem_28 h hx heq Q hxQ⟩

end WittSubspaceNs360

section Generators

variable {k : Type} [Field k] {L : Type} [Field L] [Algebra (RatFunc k) L] [Algebra k L]
  [IsScalarTower k (RatFunc k) L]

theorem artin_galois_eq_lem_5068 (y : L) :
    IntermediateField.adjoin k {algebraMap (RatFunc k) (IntermediateField.adjoin (RatFunc k) {y})
      RatFunc.X, IntermediateField.AdjoinSimple.gen (RatFunc k) y} = ⊤ := by
  set F := IntermediateField.adjoin (RatFunc k) {y}
  set x := algebraMap (RatFunc k) F RatFunc.X
  set A := IntermediateField.adjoin k {x, IntermediateField.AdjoinSimple.gen (RatFunc k) y}
  have hxA : Algebra.adjoin k {x} ≤ A.toSubalgebra :=
    Algebra.adjoin_le (Set.singleton_subset_iff.mpr (IntermediateField.subset_adjoin k _ (by simp)))
  have matrix_linear_eq_of_mvpoly_poly_lem_444 : ∀ q : k[X], algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) q) ∈ A := by
    intro q
    let φ : k[X] →ₐ[k] F :=
      (IsScalarTower.toAlgHom k (RatFunc k) F).comp (IsScalarTower.toAlgHom k k[X] (RatFunc k))
    have hφ : algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) q) = aeval x q := by
      calc algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) q) = φ (aeval X q) := by
            rw [aeval_X_left_apply]
            rfl
        _ = aeval (φ X) q := (aeval_algHom_apply φ X q).symm
        _ = aeval x q := by simp [φ, x, RatFunc.algebraMap_X]
    rw [hφ]
    exact hxA (aeval_mem_adjoin_singleton k x)
  have hK : ∀ f : RatFunc k, algebraMap (RatFunc k) F f ∈ A := by
    intro f
    rw [← RatFunc.num_div_denom f, map_div₀]
    exact A.div_mem (matrix_linear_eq_of_mvpoly_poly_lem_444 _) (matrix_linear_eq_of_mvpoly_poly_lem_444 _)
  rw [eq_top_iff]
  rintro ⟨z, hz⟩ -
  induction hz using IntermediateField.adjoin_induction with
  | mem w hw =>
    rw [Set.mem_singleton_iff] at hw
    subst hw
    exact IntermediateField.subset_adjoin k _ (Or.inr rfl)
  | algebraMap f => exact hK f
  | add w₁ w₂ _ _ h₁ h₂ => exact A.add_mem h₁ h₂
  | inv w _ h₁ => exact A.inv_mem h₁
  | mul w₁ w₂ _ _ h₁ h₂ => exact A.mul_mem h₁ h₂

end Generators

end Arithmetic2.CoreArithmeticNs3662.ArtinGaloisNs2148.ArtinGaloisGeneratorsNs

namespace Arithmetic2.CoreArithmeticNs3662.ArtinGaloisNs2148

open Arithmetic2.CoreArithmeticNs3662 ArtinGaloisGeneratorsNs Polynomial Module

theorem artin_galois_eq_lem_2540 : IsSchemeEqPred16 := by
  intro h k _ _ _ a b c ha hb hab hc
  have : MatrixLinearNs232 k (RatFunc k) := (h.val_fld_5754 k).1
  set p : (RatFunc k)[X] := X ^ a + ∑ q ∈ IsPolynomialRingsLePred a b,
    C (algebraMap k (RatFunc k) (c q) * RatFunc.X ^ q.1) * X ^ q.2 with hp
  have IsPolyCoeffNatDegLePred6 : (∑ q ∈ IsPolynomialRingsLePred a b,
      C (algebraMap k (RatFunc k) (c q) * RatFunc.X ^ q.1) * (X : (RatFunc k)[X]) ^ q.2).degree
        < (a : WithBot ℕ) := by
    refine lt_of_le_of_lt (degree_sum_le _ _) ?_
    rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
    intro q hq
    exact lt_of_le_of_lt (degree_C_mul_X_pow_le _ _)
      (by exact_mod_cast (polynomial_rings_iff_lem_72.mp hq).1.2)
  have hpdeg : p.degree = a := by
    rw [hp, degree_add_eq_left_of_degree_lt (by rwa [degree_X_pow]), degree_X_pow]
  have hp0 : p ≠ 0 := by
    intro h0
    rw [h0, degree_zero] at hpdeg
    exact WithBot.bot_ne_coe hpdeg
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_aeval_eq_zero (AlgebraicClosure (RatFunc k)) p
    (by rw [hpdeg]; exact_mod_cast (by omega : a ≠ 0))
  have hint : IsIntegral (RatFunc k) y := Algebra.IsIntegral.isIntegral y
  have : FiniteDimensional (RatFunc k) (IntermediateField.adjoin (RatFunc k) {y}) :=
    IntermediateField.adjoin.finiteDimensional hint
  have : MatrixLinearNs232 k (IntermediateField.adjoin (RatFunc k) {y}) :=
    h.val_fld_6360 k (RatFunc k) _
  set y' := IntermediateField.AdjoinSimple.gen (RatFunc k) y
  have hpy : aeval y' p = 0 := by
    apply (algebraMap (IntermediateField.adjoin (RatFunc k) {y})
      (AlgebraicClosure (RatFunc k))).injective
    rw [← aeval_algebraMap_apply, IntermediateField.AdjoinSimple.algebraMap_gen, hy, map_zero]
  have heq : y' ^ a + ∑ q ∈ IsPolynomialRingsLePred a b, algebraMap k _ (c q) *
      algebraMap (RatFunc k) _ RatFunc.X ^ q.1 * y' ^ q.2 = 0 := by
    rw [← hpy, hp]
    simp [map_sum, IsScalarTower.algebraMap_apply k (RatFunc k)
      (IntermediateField.adjoin (RatFunc k) {y})]
  have hle : finrank (RatFunc k) (IntermediateField.adjoin (RatFunc k) {y}) ≤ a := by
    rw [IntermediateField.adjoin.finrank hint]
    exact natDegree_le_of_degree_le ((minpoly.degree_le_of_ne_zero _ y hp0 hy).trans hpdeg.le)
  obtain ⟨P, hPx, h_step_hyp_38010, hreg⟩ := polynomial_rings_eq_lem_5426 h (by omega) (by omega) hab hc hle heq
  exact ⟨_, inferInstance, inferInstance, inferInstance, _, y', P,
    ⟨by rw [mvpoly_poly_sum_mem_lem_18]; exact heq, artin_galois_eq_lem_5068 y, ⟨hPx, h_step_hyp_38010⟩, hreg⟩⟩

end Arithmetic2.CoreArithmeticNs3662.ArtinGaloisNs2148
