import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly130

section

noncomputable section
namespace aux_sym_4781.aux_sym_8528
open MvPolynomial
variable {σ : Type}

private theorem eq_of_mvpoly_lem_282 (P : MvPolynomial σ ℤ) : mvpolyCoeffSumDef_18 P = aux_sym_4781.mvpolyCoeffSumDef_18 P := rfl

theorem mvpoly_aeval_le_lem_19 {τ : Type} {X b : ℕ} (Q : σ → MvPolynomial τ ℤ)
    (hQ : ∀ i, aux_sym_270 X b (Q i)) (m : σ →₀ ℕ) (c : ℤ) :
    (aeval Q (monomial m c)).totalDegree ≤ b * m.degree ∧
      mvpolyCoeffSumDef_18 (aeval Q (monomial m c)) ≤ c.natAbs * X ^ (b * m.degree) := by
  rw [aeval_monomial, algebraMap_eq, Finsupp.prod, Finsupp.degree_apply, Finset.mul_sum]
  constructor
  · refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    refine (totalDegree_finsetProd _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    exact (totalDegree_pow _ _).trans (by rw [mul_comm b]; exact Nat.mul_le_mul_left _ (hQ i).1)
  · rw [eq_of_mvpoly_lem_282, ← Finset.prod_pow_eq_pow_sum]
    simp_rw [pow_mul]
    refine (aux_sym_4781.le_of_mvpoly_lem_131 _ _).trans ?_
    rw [aux_sym_4781.mvpoly_lem_55]
    refine Nat.mul_le_mul_left _ ((aux_sym_4781.prod_le_of_mvpoly_finset_lem_3 _ _).trans ?_)
    exact Finset.prod_le_prod fun i _ =>
      (aux_sym_4781.le_of_mvpoly_lem_84 _ _).trans (Nat.pow_le_pow_left (hQ i).2 _)

theorem aux_lem_28497 : mvpolyAevalDef_75 := by
  intro σ X a b P P' hX
  have h_step_54353 : 0 < X := by omega
  refine ⟨fun ⟨hd, hn⟩ hab => ⟨hd.trans hab, hn.trans (Nat.pow_le_pow_right h_step_54353 hab)⟩,
    fun ⟨hd, hn⟩ => ⟨(totalDegree_neg P).trans_le hd, (aux_sym_4781.eq_of_mvpoly_lem_133 P).trans_le hn⟩,
    fun ⟨hd, hn⟩ ⟨hd', hn'⟩ => ⟨?_, ?_⟩, fun ⟨hd, hn⟩ ⟨hd', hn'⟩ => ⟨?_, ?_⟩,
    fun i ⟨hd, hn⟩ => ?_, fun τ Q ⟨hd, hn⟩ hQ => ?_⟩
  · exact (totalDegree_add _ _).trans ((max_le_max hd hd').trans (Nat.le_succ _))
  · calc aux_sym_4781.mvpolyCoeffSumDef_18 (P + P') ≤ X ^ max a b + X ^ max a b :=
          (aux_sym_4781.le_of_mvpoly_lem_32 _ _).trans (Nat.add_le_add
            (hn.trans (Nat.pow_le_pow_right h_step_54353 (le_max_left a b)))
            (hn'.trans (Nat.pow_le_pow_right h_step_54353 (le_max_right a b))))
      _ ≤ X ^ (max a b + 1) := by rw [← two_mul, pow_succ, mul_comm]; gcongr
  · exact (totalDegree_mul _ _).trans (Nat.add_le_add hd hd')
  · exact (aux_sym_4781.le_of_mvpoly_lem_131 _ _).trans ((Nat.mul_le_mul hn hn').trans_eq (pow_add _ _ _).symm)
  · have hsum : pderiv i P =
        ∑ m ∈ P.support, monomial (m - Finsupp.single i 1) (P.coeff m * (m i : ℤ)) := by
      conv_lhs => rw [P.as_sum]
      simp only [map_sum, pderiv_monomial]
    rw [hsum]
    constructor
    · refine totalDegree_finsetSum_le fun m hm => (totalDegree_monomial_le _ _).trans ?_
      exact (Finsupp.degree_mono tsub_le_self).trans ((le_totalDegree hm).trans (by omega))
    · refine (aux_sym_4781.sum_le_of_mvpoly_finset_lem_16 _ _).trans ?_
      calc ∑ m ∈ P.support, aux_sym_4781.mvpolyCoeffSumDef_18 (monomial (m - Finsupp.single i 1) (P.coeff m * m i))
          ≤ ∑ m ∈ P.support, (P.coeff m).natAbs * b := by
            refine Finset.sum_le_sum fun m hm => ?_
            rw [aux_sym_4781.aux_lem_10125, Int.natAbs_mul, Int.natAbs_natCast]
            exact Nat.mul_le_mul_left _
              ((Finsupp.le_degree i m).trans ((le_totalDegree hm).trans hd))
        _ = mvpolyCoeffSumDef_18 P * b := (Finset.sum_mul ..).symm
        _ ≤ X ^ b * X ^ b := Nat.mul_le_mul hn (aux_sym_4781.aux_le_lem_5716 hX b)
        _ = X ^ (2 * b) := by rw [two_mul, pow_add]
  · have hm : ∀ m ∈ P.support, b * m.degree ≤ a * b := fun m hm => by
      rw [mul_comm a]; exact Nat.mul_le_mul_left _ ((le_totalDegree hm).trans hd)
    rw [P.as_sum, map_sum]
    constructor
    · exact totalDegree_finsetSum_le fun m hm' =>
        ((mvpoly_aeval_le_lem_19 Q hQ m _).1.trans (hm m hm')).trans (Nat.le_add_left _ _)
    · refine (aux_sym_4781.sum_le_of_mvpoly_finset_lem_16 _ _).trans ?_
      calc ∑ m ∈ P.support, aux_sym_4781.mvpolyCoeffSumDef_18 (aeval Q (monomial m (P.coeff m)))
          ≤ ∑ m ∈ P.support, (P.coeff m).natAbs * X ^ (a * b) :=
            Finset.sum_le_sum fun m hm' => (mvpoly_aeval_le_lem_19 Q hQ m _).2.trans
              (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right h_step_54353 (hm m hm')))
        _ = mvpolyCoeffSumDef_18 P * X ^ (a * b) := (Finset.sum_mul ..).symm
        _ ≤ X ^ (a + a * b) := (Nat.mul_le_mul_right _ hn).trans_eq (pow_add _ _ _).symm

theorem aux_le_lem_9889 {X X' b b' : ℕ} (hX : 1 ≤ X) (h_step_26865 : X ≤ X') (hb : b ≤ b') :
    X ^ b ≤ X' ^ b' :=
  pow_le_pow h_step_26865 (hX.trans h_step_26865) hb

theorem aux_sym_270.mono {X X' b b' : ℕ} {σ : Type} {P : MvPolynomial σ ℤ} (h : aux_sym_270 X b P) (hX : 1 ≤ X)
    (h_step_26865 : X ≤ X') (hb : b ≤ b') : aux_sym_270 X' b' P :=
  ⟨h.1.trans hb, h.2.trans (aux_le_lem_9889 hX h_step_26865 hb)⟩

theorem AuxNs6277.mono {X X' b b' : ℕ} {σ : Type} {q : Polynomial (MvPolynomial σ ℤ)}
    (h : AuxNs6277 X b q) (hX : 1 ≤ X) (h_step_26865 : X ≤ X') (hb : b ≤ b') : AuxNs6277 X' b' q :=
  ⟨h.1.trans hb, fun k => (h.2 k).mono hX h_step_26865 hb⟩

def AuxNs343.mono {X X' b b' s r d : ℕ} {a : Fin d → ℚ} (S : AuxNs343 X b s r a) (hX : 1 ≤ X)
    (h_step_26865 : X ≤ X')
    (hb : b ≤ b') : AuxNs343 X' b' s r a where
  left := S.left
  right := S.right
  inv := ⟨S.inv.1, S.inv.2.1, fun i j => (S.inv.2.2.1 i j).trans (aux_le_lem_9889 hX h_step_26865 hb),
    fun i j => (S.inv.2.2.2 i j).trans (aux_le_lem_9889 hX h_step_26865 hb)⟩
  scale := S.scale
  fld_286 := ⟨S.fld_286.1, S.fld_286.2.trans (aux_le_lem_9889 hX h_step_26865 hb)⟩
  eqn := S.eqn
  poly_fld_5 := fun i => ⟨(S.poly_fld_5 i).1, (S.poly_fld_5 i).2.1.mono hX h_step_26865 hb, (S.poly_fld_5 i).2.2⟩

theorem aux_lem_31361 : auxDef_6122 :=
  ⟨fun _ _ _ _ _ _ _ _ S hX h_step_26865 hb => ⟨S.mono (by omega) h_step_26865 hb, rfl⟩,
    fun _ _ _ _ _ _ hX h_step_26865 hκ ⟨H, h0, hs, he⟩ => ⟨H, h0, hs.mono (by omega) h_step_26865 hκ, he⟩⟩

end aux_sym_4781.aux_sym_8528
