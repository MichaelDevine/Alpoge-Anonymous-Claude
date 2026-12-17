import Proofs.MvPolynomial.MvpolyAlgHomCoprimeIff

namespace aux_sym_5167.AuxNs6291.AuxNs4657.AuxNs5852

open aux_sym_5167.AuxNs6291 aux_sym_5167.AuxNs6291.AuxNs4657 Polynomial Module

section AuxNs2209

variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k]

theorem aux_le_lem_4528 (h : AuxNs2638) (Q Pinf : aux_sym_9762 k (RatFunc k))
    (huniq : ∀ Q : aux_sym_9762 k (RatFunc k), Q.aux_sym_61 RatFunc.X = -1 → Q = Pinf) (hQ : Q ≠ Pinf) :
    0 ≤ Q.aux_sym_61 RatFunc.X := by
  have : AuxNs699 k (RatFunc k) := (h.fld_2544 k).1
  rcases (h.aux_sym_675 k).1 Q with ⟨c, hc⟩ | hX
  · have aux_sym_1561 : Q.aux_decl_218 0 (RatFunc.X - algebraMap k (RatFunc k) c + algebraMap k (RatFunc k) c) :=
      h.aux_sym_3120 k _ Q 0 _ _ (Or.inr (by rw [hc]; omega)) (Q.aux_sym_1816 h.fld_124 c)
    rw [sub_add_cancel] at aux_sym_1561
    exact (Q.aux_iff_lem_967 RatFunc.X_ne_zero).mp aux_sym_1561
  · exact absurd (huniq Q hX) hQ

variable {F : Type} [Field F] [Algebra k F] [Algebra (RatFunc k) F]
  [IsScalarTower k (RatFunc k) F] [FiniteDimensional (RatFunc k) F] [AuxNs699 k F]
  {a b : ℕ} {c : ℕ × ℕ → k}

theorem aux_lem_24376 (h : AuxNs2638) (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b)
    (hc : c (b, 0) ≠ 0) (hle : finrank (RatFunc k) F ≤ a) {y : F}
    (heq : y ^ a + ∑ p ∈ aux_sym_277 a b,
      algebraMap k F (c p) * algebraMap (RatFunc k) F RatFunc.X ^ p.1 * y ^ p.2 = 0) :
    ∃ P : aux_sym_9762 k F, P.aux_sym_61 (algebraMap (RatFunc k) F RatFunc.X) = -a ∧ P.aux_sym_61 y = -b ∧
      ∀ Q : aux_sym_9762 k F, Q ≠ P →
        Q.aux_decl_218 0 (algebraMap (RatFunc k) F RatFunc.X) ∧ Q.aux_decl_218 0 y := by
  classical
  have : AuxNs699 k (RatFunc k) := (h.fld_2544 k).1
  set x := algebraMap (RatFunc k) F RatFunc.X with h_step_5469
  have hx : x ≠ 0 := (_root_.map_ne_zero _).mpr RatFunc.X_ne_zero
  obtain ⟨Pinf, h_step_7312, huniq⟩ := (h.aux_sym_675 k).2.2
  obtain ⟨S, hS, hsum⟩ := h.fld_2777 k (RatFunc k) F Pinf
  have h_step_26621 : ∀ Q : aux_sym_9762 k F,
      Q.aux_sym_61 x = (Q.aux_sym_5212 (RatFunc k) : ℤ) * (Q.aux_sym_277 (RatFunc k)).aux_sym_61 RatFunc.X :=
    fun Q => h.fld_1711 k _ F Q _ RatFunc.X_ne_zero
  have hpos : 0 < finrank (RatFunc k) F := Module.finrank_pos
  obtain ⟨P, h_step_32314, h_step_5122⟩ : ∃ P ∈ S, 0 < P.aux_sym_5212 (RatFunc k) := by
    by_contra hno
    have : ∑ Q ∈ S, Q.aux_sym_5212 (RatFunc k) = 0 :=
      Finset.sum_eq_zero fun Q hQ => Nat.eq_zero_of_not_pos fun hp => hno ⟨Q, hQ, hp⟩
    omega
  set e := P.aux_sym_5212 (RatFunc k) with h_step_49467
  have hPx : P.aux_sym_61 x = -(e : ℤ) := by
    rw [h_step_26621, (hS P).2 h_step_32314, h_step_7312]
    ring
  have hrel := eq_of_alg_hom_coprime_lem h ha hb hab hc hx heq P (by omega)
  rw [hPx] at hrel
  have hdvd : a ∣ e := by
    have : (a : ℤ) ∣ ((b * e : ℕ) : ℤ) := ⟨-P.aux_sym_61 y, by push_cast; linarith⟩
    exact hab.dvd_of_dvd_mul_left (Int.natCast_dvd_natCast.mp this)
  have h_step_7173 : e ≤ finrank (RatFunc k) F :=
    hsum ▸ Finset.single_le_sum (f := fun Q : aux_sym_9762 k F => Q.aux_sym_5212 (RatFunc k))
      (fun _ _ => Nat.zero_le _) h_step_32314
  have he : e = a := le_antisymm (h_step_7173.trans hle) (Nat.le_of_dvd h_step_5122 hdvd)
  refine ⟨P, by rw [hPx, he], ?_, fun Q hQ => ?_⟩
  · rw [he] at hrel
    have ha' : (0 : ℤ) < a := by exact_mod_cast ha
    nlinarith
  · have hxQ : 0 ≤ Q.aux_sym_61 x := by
      rw [h_step_26621]
      by_cases h_step_53993 : Q.aux_sym_277 (RatFunc k) = Pinf
      · have h_step_22712 := (hS Q).1 h_step_53993
        have h_step_16059 : e + Q.aux_sym_5212 (RatFunc k) ≤ finrank (RatFunc k) F := by
          rw [← hsum, h_step_49467, ← Finset.sum_pair (Ne.symm hQ)]
          refine Finset.sum_le_sum_of_subset fun R hR => ?_
          rcases Finset.mem_insert.mp hR with rfl | hR
          · exact h_step_32314
          · rw [Finset.mem_singleton.mp hR]
            exact h_step_22712
        have : Q.aux_sym_5212 (RatFunc k) = 0 := by omega
        simp [this]
      · exact mul_nonneg (by positivity) (aux_le_lem_4528 h _ Pinf huniq h_step_53993)
    exact ⟨Or.inr hxQ, of_alg_hom_sum_lem_6 h hx heq Q hxQ⟩

end AuxNs2209

section Generators

variable {k : Type} [Field k] {L : Type} [Field L] [Algebra (RatFunc k) L] [Algebra k L]
  [IsScalarTower k (RatFunc k) L]

theorem aux_sym_5582 (y : L) :
    IntermediateField.adjoin k {algebraMap (RatFunc k) (IntermediateField.adjoin (RatFunc k) {y})
      RatFunc.X, IntermediateField.AdjoinSimple.gen (RatFunc k) y} = ⊤ := by
  set F := IntermediateField.adjoin (RatFunc k) {y}
  set x := algebraMap (RatFunc k) F RatFunc.X
  set A := IntermediateField.adjoin k {x, IntermediateField.AdjoinSimple.gen (RatFunc k) y}
  have hxA : Algebra.adjoin k {x} ≤ A.toSubalgebra :=
    Algebra.adjoin_le (Set.singleton_subset_iff.mpr (IntermediateField.subset_adjoin k _ (by simp)))
  have aux_sym_8159 : ∀ q : k[X], algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) q) ∈ A := by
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
    exact A.div_mem (aux_sym_8159 _) (aux_sym_8159 _)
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

end aux_sym_5167.AuxNs6291.AuxNs4657.AuxNs5852

namespace aux_sym_5167.AuxNs6291.AuxNs4657

open aux_sym_5167.AuxNs6291 AuxNs5852 Polynomial Module

theorem aux_lem_8249 : auxDef_10603 := by
  intro h k _ _ _ a b c ha hb hab hc
  have : AuxNs699 k (RatFunc k) := (h.fld_2544 k).1
  set p : (RatFunc k)[X] := X ^ a + ∑ q ∈ aux_sym_277 a b,
    C (algebraMap k (RatFunc k) (c q) * RatFunc.X ^ q.1) * X ^ q.2 with hp
  have aux_sym_8921 : (∑ q ∈ aux_sym_277 a b,
      C (algebraMap k (RatFunc k) (c q) * RatFunc.X ^ q.1) * (X : (RatFunc k)[X]) ^ q.2).degree
        < (a : WithBot ℕ) := by
    refine lt_of_le_of_lt (degree_sum_le _ _) ?_
    rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
    intro q hq
    exact lt_of_le_of_lt (degree_C_mul_X_pow_le _ _)
      (by exact_mod_cast (aux_iff_lem_332.mp hq).1.2)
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
  have : AuxNs699 k (IntermediateField.adjoin (RatFunc k) {y}) :=
    h.fld_2813 k (RatFunc k) _
  set y' := IntermediateField.AdjoinSimple.gen (RatFunc k) y
  have hpy : aeval y' p = 0 := by
    apply (algebraMap (IntermediateField.adjoin (RatFunc k) {y})
      (AlgebraicClosure (RatFunc k))).injective
    rw [← aeval_algebraMap_apply, IntermediateField.AdjoinSimple.algebraMap_gen, hy, map_zero]
  have heq : y' ^ a + ∑ q ∈ aux_sym_277 a b, algebraMap k _ (c q) *
      algebraMap (RatFunc k) _ RatFunc.X ^ q.1 * y' ^ q.2 = 0 := by
    rw [← hpy, hp]
    simp [map_sum, IsScalarTower.algebraMap_apply k (RatFunc k)
      (IntermediateField.adjoin (RatFunc k) {y})]
  have hle : finrank (RatFunc k) (IntermediateField.adjoin (RatFunc k) {y}) ≤ a := by
    rw [IntermediateField.adjoin.finrank hint]
    exact natDegree_le_of_degree_le ((minpoly.degree_le_of_ne_zero _ y hp0 hy).trans hpdeg.le)
  obtain ⟨P, hPx, h_step_33559, hreg⟩ := aux_lem_24376 h (by omega) (by omega) hab hc hle heq
  exact ⟨_, inferInstance, inferInstance, inferInstance, _, y', P,
    ⟨by rw [mvpoly_alg_hom_mem_lem_4]; exact heq, aux_sym_5582 y, ⟨hPx, h_step_33559⟩, hreg⟩⟩

end aux_sym_5167.AuxNs6291.AuxNs4657
