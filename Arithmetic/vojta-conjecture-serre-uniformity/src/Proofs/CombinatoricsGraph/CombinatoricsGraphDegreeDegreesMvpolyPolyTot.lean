module
public import Proofs.MatrixLinear.PolynomialRingsLinearNsLinearSumEq566

@[expose] public section

noncomputable section
namespace Arithmetic2.Variants.PolynomialRingsNs2322.PolynomialRingsNs74.ArtinGaloisRelationNs.CombinatoricsGraphDegreesNs
open MvPolynomial Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.V.WittSubspaceNs66
open Fintype (card)
open Arithmetic2.Variants.PolynomialRingsNs2322.PolynomialRingsNs74.ArtinGaloisRelationNs.PolynomialRingsLinearNs

section Degrees
variable {γ σ k : Type} [Fintype γ] [Fintype σ] [DecidableEq σ] [Field k] {s r : ℕ} (𝒮 : MatrixLinearNs598 γ s (σ ⊕ Fin r))
  (coreArithmeticDef_926 : γ → k)

omit [Fintype γ] in
theorem mvpoly_poly_tot_deg_le_lem_12 (b : MvPolynomial (γ ⊕ Fin s) ℤ) :
    (eval₂Hom (Int.castRingHom (MvPolynomial (Option (Fin s)) k))
      (Sum.elim (fun g => C (coreArithmeticDef_926 g)) (fun i => X (some i))) b).totalDegree ≤ b.totalDegree := by
  rw [coe_eval₂Hom, eval₂_eq]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun d hd => ?_)
  refine (totalDegree_mul _ _).trans ?_
  have h1 : ((Int.castRingHom (MvPolynomial (Option (Fin s)) k)) (b.coeff d)).totalDegree = 0 := by
    rw [eq_intCast, ← map_intCast (C : k →+* MvPolynomial (Option (Fin s)) k), totalDegree_C]
  rw [h1, zero_add]
  refine (totalDegree_finsetProd _ _).trans ((Finset.sum_le_sum fun i _ => totalDegree_pow _ _).trans ?_)
  refine le_trans (Finset.sum_le_sum fun i _ => ?_) (le_totalDegree hd)
  show _ ≤ d i
  calc d i * (Sum.elim (fun g => C (coreArithmeticDef_926 g)) (fun i => (X (some i) : MvPolynomial (Option (Fin s)) k)) i).totalDegree
      ≤ d i * 1 := by
        gcongr
        rcases i with g | i
        · simp
        · simp [totalDegree_X]
    _ = d i := mul_one _

omit [Fintype γ] in
theorem tot_deg_le_of_mvpoly_poly_lem_340 (h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) (e : ℕ)
    (he : ∀ n, h.coeff n ≠ 0 → n + (h.coeff n).totalDegree ≤ e) : (subst coreArithmeticDef_926 h).totalDegree ≤ e := by
  rw [subst, Polynomial.eval₂_eq_sum, Polynomial.sum_def]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun n hn => ?_)
  refine (totalDegree_mul _ _).trans ?_
  have hn' := he n (Polynomial.mem_support_iff.mp hn)
  have := mvpoly_poly_tot_deg_le_lem_12 coreArithmeticDef_926 (h.coeff n)
  have hX : ((X none : MvPolynomial (Option (Fin s)) k) ^ n).totalDegree ≤ n :=
    (totalDegree_pow _ _).trans (by simp [totalDegree_X])
  omega

omit [Fintype γ] in
theorem tot_deg_le_of_mvpoly_poly_lem_148 {g : ℕ} {h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)}
    (hh : PolynomialRingsNs1488 g h) : (subst coreArithmeticDef_926 h).totalDegree ≤ 2 * g := by
  refine tot_deg_le_of_mvpoly_poly_lem_340 coreArithmeticDef_926 h _ fun n hn => ?_
  have h1 : n ≤ g := (Polynomial.le_natDegree_of_ne_zero hn).trans hh.1
  have h2 := (hh.2 n).1
  omega

omit [Fintype γ] in
theorem poly_deriv_le_of_mvpoly_lem_14 {g : ℕ} {h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)}
    (hh : PolynomialRingsNs1488 g h) : (subst coreArithmeticDef_926 (Polynomial.derivative h)).totalDegree ≤ 2 * g := by
  refine tot_deg_le_of_mvpoly_poly_lem_340 coreArithmeticDef_926 _ _ fun n hn => ?_
  rw [Polynomial.coeff_derivative] at hn ⊢
  have hn1 : h.coeff (n + 1) ≠ 0 := fun h0 => hn (by simp [h0])
  have h1 : n + 1 ≤ g := (Polynomial.le_natDegree_of_ne_zero hn1).trans hh.1
  have h2 : (h.coeff (n + 1) * ((n : MvPolynomial (γ ⊕ Fin s) ℤ) + 1)).totalDegree ≤ g := by
    refine (totalDegree_mul _ _).trans ?_
    have : ((n : MvPolynomial (γ ⊕ Fin s) ℤ) + 1).totalDegree = 0 := by
      rw [show ((n : MvPolynomial (γ ⊕ Fin s) ℤ) + 1) = C ((n : ℤ) + 1) by simp, totalDegree_C]
    rw [this, add_zero]
    exact (hh.2 (n + 1)).1
  omega

theorem deriv_tot_deg_le_of_mvpoly_poly_lem_30 {τ : Type} (m : τ) (b : MvPolynomial τ ℤ) :
    (pderiv m b).totalDegree ≤ b.totalDegree := by
  classical
  conv_lhs => rw [b.as_sum]
  rw [map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun d hd => ?_)
  rw [pderiv_monomial]
  refine (totalDegree_monomial_le _ _).trans (le_trans ?_ (le_totalDegree hd))
  change Finsupp.degree (d - Finsupp.single m 1) ≤ Finsupp.degree d
  exact Finsupp.degree_mono tsub_le_self

omit [Fintype γ] in
theorem poly_deriv_eq_of_mvpoly_lem_50 (h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) (m : γ ⊕ Fin s) (n : ℕ) :
    (h.sum fun n b => Polynomial.monomial n (pderiv m b)).coeff n = pderiv m (h.coeff n) := by
  rw [Polynomial.sum_def, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with hn
  · rfl
  · rw [Polynomial.notMem_support_iff.mp hn, map_zero]

omit [Fintype γ] in
theorem poly_deriv_le_of_mvpoly_lem_10 {g : ℕ} {h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)} (hh : PolynomialRingsNs1488 g h)
    (m : γ ⊕ Fin s) : (subst coreArithmeticDef_926 (h.sum fun n b => Polynomial.monomial n (pderiv m b))).totalDegree ≤ 2 * g := by
  refine tot_deg_le_of_mvpoly_poly_lem_340 coreArithmeticDef_926 _ _ fun n hn => ?_
  rw [poly_deriv_eq_of_mvpoly_lem_50] at hn ⊢
  have hn1 : h.coeff n ≠ 0 := fun h0 => hn (by simp [h0])
  have h1 : n ≤ g := (Polynomial.le_natDegree_of_ne_zero hn1).trans hh.1
  have h2 := (deriv_tot_deg_le_of_mvpoly_poly_lem_30 m (h.coeff n)).trans (hh.2 n).1
  omega

theorem tot_deg_le_of_mvpoly_poly_lem_294 {g : ℕ} {h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)} (hh : PolynomialRingsNs1488 g h)
    (ζ : γ ⊕ Fin s → k) : (mvpolyPolyDerivDef_66 coreArithmeticDef_926 ζ h).totalDegree ≤ 2 * g := by
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m _ => ?_)
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  exact poly_deriv_le_of_mvpoly_lem_10 coreArithmeticDef_926 hh m

omit [Fintype σ] [DecidableEq σ] in
theorem tot_deg_le_of_mvpoly_poly_lem_350 {g : ℕ} (hW : PolynomialRingsNs1488 g 𝒮.W) {h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)}
    (hh : PolynomialRingsNs1488 g h) (ζ : γ ⊕ Fin s → k) : (mvpolyPolyMvpolyDef_386 𝒮 coreArithmeticDef_926 ζ h).totalDegree ≤ 4 * g := by
  refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
  · refine (totalDegree_mul _ _).trans ?_
    have := tot_deg_le_of_mvpoly_poly_lem_294 coreArithmeticDef_926 hh ζ
    have := poly_deriv_le_of_mvpoly_lem_14 coreArithmeticDef_926 hW
    omega
  · refine (totalDegree_mul _ _).trans ?_
    have := poly_deriv_le_of_mvpoly_lem_14 coreArithmeticDef_926 hh
    have := tot_deg_le_of_mvpoly_poly_lem_294 coreArithmeticDef_926 hW ζ
    omega

omit [Fintype γ] [DecidableEq σ] in
theorem tot_deg_le_lem_156 {g : ℕ} (hW : PolynomialRingsNs1488 g 𝒮.W) (hB : PolynomialRingsNs1488 g 𝒮.B)
    (hA : ∀ l, PolynomialRingsNs1488 g (𝒮.A l)) : (mvpolyPolyDerivDef_64 𝒮 coreArithmeticDef_926).totalDegree ≤ (card (σ ⊕ Fin r) + 2) * (2 * g) := by
  refine (totalDegree_mul _ _).trans ?_
  have h1 := totalDegree_mul (subst coreArithmeticDef_926 (Polynomial.derivative 𝒮.W)) (subst coreArithmeticDef_926 𝒮.B)
  have h2 := poly_deriv_le_of_mvpoly_lem_14 coreArithmeticDef_926 hW
  have h3 := tot_deg_le_of_mvpoly_poly_lem_148 coreArithmeticDef_926 hB
  have h4 : (∏ l, subst coreArithmeticDef_926 (𝒮.A l)).totalDegree ≤ card (σ ⊕ Fin r) * (2 * g) := by
    refine (totalDegree_finsetProd _ _).trans ?_
    refine (Finset.sum_le_sum fun l _ => tot_deg_le_of_mvpoly_poly_lem_148 coreArithmeticDef_926 (hA l)).trans ?_
    simp
  nlinarith

theorem tot_deg_le_lem_208 {g : ℕ} (hW : PolynomialRingsNs1488 g 𝒮.W) (hB : PolynomialRingsNs1488 g 𝒮.B)
    (hA : ∀ l, PolynomialRingsNs1488 g (𝒮.A l)) (ζ : γ ⊕ Fin s → k) (l : σ ⊕ Fin r) :
    (mvpolyPolyMvpolyDef_30 𝒮 coreArithmeticDef_926 ζ l).totalDegree ≤ (card (σ ⊕ Fin r) + 2) * (2 * g) := by
  have hN : 1 ≤ card (σ ⊕ Fin r) := Fintype.card_pos_iff.mpr ⟨l⟩
  obtain ⟨N, hN'⟩ : ∃ N, card (σ ⊕ Fin r) = N + 1 := ⟨_, (Nat.sub_add_cancel hN).symm⟩
  refine (totalDegree_mul _ _).trans ?_
  have h1 : (mvpolyPolyMvpolyDef_386 𝒮 coreArithmeticDef_926 ζ (𝒮.A l) * subst coreArithmeticDef_926 𝒮.B - mvpolyPolyMvpolyDef_386 𝒮 coreArithmeticDef_926 ζ 𝒮.B * subst coreArithmeticDef_926 (𝒮.A l)).totalDegree ≤
      6 * g := by
    refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
    · refine (totalDegree_mul _ _).trans ?_
      have := tot_deg_le_of_mvpoly_poly_lem_350 𝒮 coreArithmeticDef_926 hW (hA l) ζ
      have := tot_deg_le_of_mvpoly_poly_lem_148 coreArithmeticDef_926 hB
      omega
    · refine (totalDegree_mul _ _).trans ?_
      have := tot_deg_le_of_mvpoly_poly_lem_350 𝒮 coreArithmeticDef_926 hW hB ζ
      have := tot_deg_le_of_mvpoly_poly_lem_148 coreArithmeticDef_926 (hA l)
      omega
  have h2 : (∏ l' ∈ Finset.univ.erase l, subst coreArithmeticDef_926 (𝒮.A l')).totalDegree ≤ N * (2 * g) := by
    refine (totalDegree_finsetProd _ _).trans ?_
    refine (Finset.sum_le_sum fun l' _ => tot_deg_le_of_mvpoly_poly_lem_148 coreArithmeticDef_926 (hA l')).trans ?_
    rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ l), Finset.card_univ, hN', smul_eq_mul]
    simp
  rw [hN']
  nlinarith

theorem tot_deg_le_lem_212 {g : ℕ} (hW : PolynomialRingsNs1488 g 𝒮.W) (hB : PolynomialRingsNs1488 g 𝒮.B)
    (hA : ∀ l, PolynomialRingsNs1488 g (𝒮.A l)) (I : Fin s → σ ⊕ Fin r) :
    (mvpolyPolyMatrixDef_142 𝒮 coreArithmeticDef_926 I).totalDegree ≤ s * ((card (σ ⊕ Fin r) + 2) * (2 * g)) := by
  rw [mvpolyPolyMatrixDef_142, Matrix.det_apply']
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun π _ => ?_)
  refine (totalDegree_mul _ _).trans ?_
  have h0 : ((Equiv.Perm.sign π : ℤ) : MvPolynomial (Option (Fin s)) k).totalDegree = 0 := by
    rw [← map_intCast (C : k →+* MvPolynomial (Option (Fin s)) k), totalDegree_C]
  rw [h0, zero_add]
  refine (totalDegree_finsetProd _ _).trans ?_
  refine (Finset.sum_le_sum fun i _ => tot_deg_le_lem_208 𝒮 coreArithmeticDef_926 hW hB hA _ _).trans ?_
  simp

theorem combinatorics_graph_le_lem_1122 {a g s N : ℕ} (hs : s ≤ a) (hN : N ≤ a) :
    (N + 2) * (2 * g) + s * ((N + 2) * (2 * g)) ≤ coreArithmeticDef_1626 a g := by
  have h1 : (N + 2) * (2 * g) + s * ((N + 2) * (2 * g)) = (s + 1) * (N + 2) * (2 * g) := by ring
  have h2 : (s + 1) * (N + 2) * (2 * g) ≤ (a + 2) * (a + 2) * ((g + 2) * (g + 2)) := by
    gcongr
    · omega
    · omega
    · nlinarith
  have h3 : (a + 2) * (g + 2) ≤ (a + g + 2) ^ 2 := by nlinarith
  have h4 : (a + 2) * (a + 2) * ((g + 2) * (g + 2)) ≤ (a + g + 2) ^ 4 := by
    calc (a + 2) * (a + 2) * ((g + 2) * (g + 2)) = ((a + 2) * (g + 2)) ^ 2 := by ring
      _ ≤ ((a + g + 2) ^ 2) ^ 2 := Nat.pow_le_pow_left h3 2
      _ = (a + g + 2) ^ 4 := by ring
  have h5 : (a + g + 2) ^ 4 ≤ (a + g + 2) ^ (a + 10) ^ 2 :=
    Nat.pow_le_pow_right (by omega) (by nlinarith)
  rw [h1]
  exact h2.trans (h4.trans (h5.trans (le_of_eq rfl)))

theorem tot_deg_le_of_mvpoly_poly_lem_278 {ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ} {a g : ℕ} (hg : 𝒮.PolynomialRingsNs10 ρ g) (hs : s ≤ card σ)
    (ha : card σ + r ≤ a) (IsHasSumEqPred : γ → k) (I : Fin s → σ ⊕ Fin r) (l : σ ⊕ Fin r) :
    (subst coreArithmeticDef_926 𝒮.W).totalDegree ≤ coreArithmeticDef_1626 a g ∧ (mvpolyPolyDerivDef_64 𝒮 coreArithmeticDef_926 * mvpolyPolyMatrixDef_142 𝒮 coreArithmeticDef_926 I).totalDegree ≤ coreArithmeticDef_1626 a g ∧
      (IsMvpolyPolySumNeZeroPred6 𝒮 coreArithmeticDef_926 IsHasSumEqPred I l).totalDegree ≤ coreArithmeticDef_1626 a g := by
  obtain ⟨-, hW, hB, hA, -⟩ := hg
  have hN : card (σ ⊕ Fin r) ≤ a := by simp only [Fintype.card_sum, Fintype.card_fin]; omega
  have h_le_hyp_5482 := combinatorics_graph_le_lem_1122 (g := g) (hs.trans (by omega)) hN
  have hD := tot_deg_le_lem_156 𝒮 coreArithmeticDef_926 hW hB hA
  have hM := fun I => tot_deg_le_lem_212 𝒮 coreArithmeticDef_926 hW hB hA I
  have hL := fun ζ l => tot_deg_le_lem_208 𝒮 coreArithmeticDef_926 hW hB hA ζ l
  refine ⟨?_, ?_, ?_⟩
  · refine (tot_deg_le_of_mvpoly_poly_lem_148 coreArithmeticDef_926 hW).trans (le_trans ?_ h_le_hyp_5482)
    nlinarith
  · exact (totalDegree_mul _ _).trans ((add_le_add hD (hM I)).trans h_le_hyp_5482)
  · refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
    · exact (totalDegree_mul _ _).trans ((add_le_add (hL _ l) (hM I)).trans h_le_hyp_5482)
    · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ => ?_)
      exact (totalDegree_mul _ _).trans ((add_le_add (hL _ (I i)) (hM _)).trans h_le_hyp_5482)
end Degrees
end Arithmetic2.Variants.PolynomialRingsNs2322.PolynomialRingsNs74.ArtinGaloisRelationNs.CombinatoricsGraphDegreesNs
