import Proofs.ArtinGalois.WittSubspaceNs940MvpolyPoly380

section

noncomputable section
namespace ExplicitBounds.WittSubspaceNs940
open MvPolynomial
variable {σ : Type}

private theorem mvpoly_poly_deg_le_lem_24 (P : MvPolynomial σ ℤ) : mvpolyPolySuppDef_48 P = ExplicitBounds.mvpolyPolySuppDef_48 P := rfl

theorem tot_deg_le_of_mvpoly_poly_lem_138 {τ : Type} {X b : ℕ} (Q : σ → MvPolynomial τ ℤ)
    (hQ : ∀ i, ConvexMeasurePermNs X b (Q i)) (m : σ →₀ ℕ) (c : ℤ) :
    (aeval Q (monomial m c)).totalDegree ≤ b * m.degree ∧
      mvpolyPolySuppDef_48 (aeval Q (monomial m c)) ≤ c.natAbs * X ^ (b * m.degree) := by
  rw [aeval_monomial, algebraMap_eq, Finsupp.prod, Finsupp.degree_apply, Finset.mul_sum]
  constructor
  · refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    refine (totalDegree_finsetProd _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    exact (totalDegree_pow _ _).trans (by rw [mul_comm b]; exact Nat.mul_le_mul_left _ (hQ i).1)
  · rw [mvpoly_poly_deg_le_lem_24, ← Finset.prod_pow_eq_pow_sum]
    simp_rw [pow_mul]
    refine (ExplicitBounds.mvpoly_poly_le_lem_272 _ _).trans ?_
    rw [ExplicitBounds.mvpoly_poly_supp_le_lem_40]
    refine Nat.mul_le_mul_left _ ((ExplicitBounds.prod_le_of_mvpoly_poly_lem_6 _ _).trans ?_)
    exact Finset.prod_le_prod fun i _ =>
      (ExplicitBounds.mvpoly_poly_le_lem_182 _ _).trans (Nat.pow_le_pow_left (hQ i).2 _)

theorem polynomial_rings_lt_lem_240 : MvpolyPolyDerivStruct30 := by
  intro σ X a b P P' hX
  have h_step_hyp_61424 : 0 < X := by omega
  refine ⟨fun ⟨hd, hn⟩ hab => ⟨hd.trans hab, hn.trans (Nat.pow_le_pow_right h_step_hyp_61424 hab)⟩,
    fun ⟨hd, hn⟩ => ⟨(totalDegree_neg P).trans_le hd, (ExplicitBounds.mvpoly_poly_supp_le_lem_90 P).trans_le hn⟩,
    fun ⟨hd, hn⟩ ⟨hd', hn'⟩ => ⟨?_, ?_⟩, fun ⟨hd, hn⟩ ⟨hd', hn'⟩ => ⟨?_, ?_⟩,
    fun i ⟨hd, hn⟩ => ?_, fun τ Q ⟨hd, hn⟩ hQ => ?_⟩
  · exact (totalDegree_add _ _).trans ((max_le_max hd hd').trans (Nat.le_succ _))
  · calc ExplicitBounds.mvpolyPolySuppDef_48 (P + P') ≤ X ^ max a b + X ^ max a b :=
          (ExplicitBounds.mvpoly_poly_supp_le_lem_46 _ _).trans (Nat.add_le_add
            (hn.trans (Nat.pow_le_pow_right h_step_hyp_61424 (le_max_left a b)))
            (hn'.trans (Nat.pow_le_pow_right h_step_hyp_61424 (le_max_right a b))))
      _ ≤ X ^ (max a b + 1) := by rw [← two_mul, pow_succ, mul_comm]; gcongr
  · exact (totalDegree_mul _ _).trans (Nat.add_le_add hd hd')
  · exact (ExplicitBounds.mvpoly_poly_le_lem_272 _ _).trans ((Nat.mul_le_mul hn hn').trans_eq (pow_add _ _ _).symm)
  · have hsum : pderiv i P =
        ∑ m ∈ P.support, monomial (m - Finsupp.single i 1) (P.coeff m * (m i : ℤ)) := by
      conv_lhs => rw [P.as_sum]
      simp only [map_sum, pderiv_monomial]
    rw [hsum]
    constructor
    · refine totalDegree_finsetSum_le fun m hm => (totalDegree_monomial_le _ _).trans ?_
      exact (Finsupp.degree_mono tsub_le_self).trans ((le_totalDegree hm).trans (by omega))
    · refine (ExplicitBounds.sum_le_of_mvpoly_poly_lem_54 _ _).trans ?_
      calc ∑ m ∈ P.support, ExplicitBounds.mvpolyPolySuppDef_48 (monomial (m - Finsupp.single i 1) (P.coeff m * m i))
          ≤ ∑ m ∈ P.support, (P.coeff m).natAbs * b := by
            refine Finset.sum_le_sum fun m hm => ?_
            rw [ExplicitBounds.mvpoly_poly_supp_eq_zero_lem_6, Int.natAbs_mul, Int.natAbs_natCast]
            exact Nat.mul_le_mul_left _
              ((Finsupp.le_degree i m).trans ((le_totalDegree hm).trans hd))
        _ = mvpolyPolySuppDef_48 P * b := (Finset.sum_mul ..).symm
        _ ≤ X ^ b * X ^ b := Nat.mul_le_mul hn (ExplicitBounds.abs_le_lem_1302 hX b)
        _ = X ^ (2 * b) := by rw [two_mul, pow_add]
  · have hm : ∀ m ∈ P.support, b * m.degree ≤ a * b := fun m hm => by
      rw [mul_comm a]; exact Nat.mul_le_mul_left _ ((le_totalDegree hm).trans hd)
    rw [P.as_sum, map_sum]
    constructor
    · exact totalDegree_finsetSum_le fun m hm' =>
        ((tot_deg_le_of_mvpoly_poly_lem_138 Q hQ m _).1.trans (hm m hm')).trans (Nat.le_add_left _ _)
    · refine (ExplicitBounds.sum_le_of_mvpoly_poly_lem_54 _ _).trans ?_
      calc ∑ m ∈ P.support, ExplicitBounds.mvpolyPolySuppDef_48 (aeval Q (monomial m (P.coeff m)))
          ≤ ∑ m ∈ P.support, (P.coeff m).natAbs * X ^ (a * b) :=
            Finset.sum_le_sum fun m hm' => (tot_deg_le_of_mvpoly_poly_lem_138 Q hQ m _).2.trans
              (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right h_step_hyp_61424 (hm m hm')))
        _ = mvpolyPolySuppDef_48 P * X ^ (a * b) := (Finset.sum_mul ..).symm
        _ ≤ X ^ (a + a * b) := (Nat.mul_le_mul_right _ hn).trans_eq (pow_add _ _ _).symm

theorem polynomial_rings_le_lem_1810 {X X' b b' : ℕ} (hX : 1 ≤ X) (h_step_hyp_30444 : X ≤ X') (hb : b ≤ b') :
    X ^ b ≤ X' ^ b' :=
  pow_le_pow h_step_hyp_30444 (hX.trans h_step_hyp_30444) hb

theorem ConvexMeasurePermNs.mono {X X' b b' : ℕ} {σ : Type} {P : MvPolynomial σ ℤ} (h : ConvexMeasurePermNs X b P) (hX : 1 ≤ X)
    (h_step_hyp_30444 : X ≤ X') (hb : b ≤ b') : ConvexMeasurePermNs X' b' P :=
  ⟨h.1.trans hb, h.2.trans (polynomial_rings_le_lem_1810 hX h_step_hyp_30444 hb)⟩

theorem MatrixLinearNs2674.mono {X X' b b' : ℕ} {σ : Type} {q : Polynomial (MvPolynomial σ ℤ)}
    (h : MatrixLinearNs2674 X b q) (hX : 1 ≤ X) (h_step_hyp_30444 : X ≤ X') (hb : b ≤ b') : MatrixLinearNs2674 X' b' q :=
  ⟨h.1.trans hb, fun k => (h.2 k).mono hX h_step_hyp_30444 hb⟩

def MatrixLinearStateNs.mono {X X' b b' s r d : ℕ} {a : Fin d → ℚ} (S : MatrixLinearStateNs X b s r a) (hX : 1 ≤ X)
    (h_step_hyp_30444 : X ≤ X')
    (hb : b ≤ b') : MatrixLinearStateNs X' b' s r a where
  left := S.left
  right := S.right
  inv := ⟨S.inv.1, S.inv.2.1, fun i j => (S.inv.2.2.1 i j).trans (polynomial_rings_le_lem_1810 hX h_step_hyp_30444 hb),
    fun i j => (S.inv.2.2.2 i j).trans (polynomial_rings_le_lem_1810 hX h_step_hyp_30444 hb)⟩
  scale := S.scale
  prop_fld_222 := ⟨S.prop_fld_222.1, S.prop_fld_222.2.trans (polynomial_rings_le_lem_1810 hX h_step_hyp_30444 hb)⟩
  eqn := S.eqn
  prop_fld_488 := fun i => ⟨(S.prop_fld_488 i).1, (S.prop_fld_488 i).2.1.mono hX h_step_hyp_30444 hb, (S.prop_fld_488 i).2.2⟩

theorem polynomial_rings_eq_lem_6968 : IsAbsExistsPred172 :=
  ⟨fun _ _ _ _ _ _ _ _ S hX h_step_hyp_30444 hb => ⟨S.mono (by omega) h_step_hyp_30444 hb, rfl⟩,
    fun _ _ _ _ _ _ hX h_step_hyp_30444 hκ ⟨H, h0, hs, he⟩ => ⟨H, h0, hs.mono (by omega) h_step_hyp_30444 hκ, he⟩⟩

end ExplicitBounds.WittSubspaceNs940
