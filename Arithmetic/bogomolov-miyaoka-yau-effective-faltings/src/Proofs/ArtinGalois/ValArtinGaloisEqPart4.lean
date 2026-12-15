import Proofs.ArtinGalois.ArtinGaloisNs2050MvpolyPolyMem

noncomputable section

namespace Arithmetic2.Parshin.Val

open Module CoreArithmeticNs3662 IntermediateField Polynomial
open scoped Classical

namespace ArtinGaloisNs2050

theorem artin_galois_eq_lem_9208 {L K : Type} [Field L] [Field K] [Algebra L K] [FiniteDimensional L K]
    (φ : K) : Algebra.trace L K φ = -(LinearMap.mulLeft L φ).charpoly.nextCoeff := by
  rw [Algebra.trace_apply, LinearMap.trace_eq_matrix_trace L (Module.finBasis L K),
    Matrix.trace_eq_neg_charpoly_nextCoeff, LinearMap.charpoly_toMatrix]
  rfl

end ArtinGaloisNs2050

open ArtinGaloisNs2050 in
theorem artin_galois_eq_lem_9242 : IsArtinGaloisEqPred792 := by
  intro hC hO hT k K _ _ _ _ X s b hb φ hφ c hc
  obtain ⟨hx, hfin, -, -, hy⟩ := hO k K X s b hb
  have : IsAlgClosed k := MatrixLinearNs232.val_fld_182 (k := k) (F := K)
  have : CharZero k := MatrixLinearNs232.val_fld_5046 (k := k) (F := K)
  have h_step_hyp_28892 : k⟮X.x⟯ ≠ ⊥ := by
    intro h
    have hmem : X.x ∈ k⟮X.x⟯ := mem_adjoin_simple_self k X.x
    rw [h, IntermediateField.mem_bot] at hmem
    obtain ⟨a, ha⟩ := hmem
    exact hx (ha ▸ isAlgebraic_algebraMap a)
  obtain ⟨prop_fld_2202, -⟩ := hC.val_fld_4124 k K k⟮X.x⟯ h_step_hyp_28892
  set L := k⟮X.x⟯ with hL
  set g : L := AdjoinSimple.gen k X.x with h_step_hyp_50890
  have hg : algebraMap L K g = X.x := AdjoinSimple.algebraMap_gen k X.x
  have hxc : ∀ a : k, X.x - algebraMap k K a ≠ 0 := fun a h =>
    hx (by rw [sub_eq_zero.mp h]; exact isAlgebraic_algebraMap a)
  have mvpoly_poly_coeff_eq_lem_106 : algebraMap L K (g - algebraMap k L c) = X.x - algebraMap k K c := by
    rw [map_sub, hg, ← IsScalarTower.algebraMap_apply]
  have matrix_linear_mem_lem_2216 : g - algebraMap k L c ≠ 0 := by
    intro h
    apply hxc c
    rw [← mvpoly_poly_coeff_eq_lem_106, h, map_zero]
  have : MatrixLinearNs232 k (RatFunc k) := (hC.val_fld_5754 k).1
  obtain ⟨-, hex, -⟩ := hC.val_fld_166 k
  let e := RatFunc.algEquivOfTranscendental X.x hx
  have heX : e RatFunc.X = g := by
    rw [← RatFunc.algEquivOfTranscendental_symm_gen X.x hx]
    exact e.apply_symm_apply _
  let ψ : CoreArithmeticValuesNs2 k (RatFunc k) L := ⟨e.toRingEquiv, RingEquiv.refl k, fun a => e.commutes a⟩
  obtain ⟨P₀, hP₀, huniq⟩ := hex c
  set P : Place k L := P₀.convex_measure_le_lem_14 ψ with h_step_hyp_50862
  have hPc : P.nat_deg_exists_lem (g - algebraMap k L c) = 1 := by
    have h := (hC.val_fld_4910 k (RatFunc k) L ψ P₀ (RatFunc.X - algebraMap k (RatFunc k) c)).1
    have h' : ψ.σ (RatFunc.X - algebraMap k (RatFunc k) c) = g - algebraMap k L c := by
      show e (RatFunc.X - algebraMap k (RatFunc k) c) = _
      rw [map_sub, heX, AlgEquiv.commutes]
    rw [h', hP₀] at h
    exact h
  have h_step_hyp_63342 : ∀ P' : Place k L, P'.nat_deg_exists_lem (g - algebraMap k L c) = 1 → P' = P := by
    intro P' hP'
    have h := (hC.val_fld_4910 k L (RatFunc k) ψ.symm P' (g - algebraMap k L c)).1
    have h' : ψ.symm.σ (g - algebraMap k L c) = RatFunc.X - algebraMap k (RatFunc k) c := by
      show e.symm (g - algebraMap k L c) = _
      rw [map_sub, AlgEquiv.commutes, h_step_hyp_50890, RatFunc.algEquivOfTranscendental_symm_gen]
    rw [h', hP'] at h
    calc P' = (P'.convex_measure_le_lem_14 ψ.symm).convex_measure_le_lem_14 ψ := (Place.bij_eq_lem_28 ψ P').symm
      _ = P := by rw [huniq _ h]
  have h_step_hyp_8128 : ∀ Q : Place k K, Q.suppSumProdDef 1 (X.x - algebraMap k K c) → Q.IsPolynomialRingsLePred L = P ∧ Q.matrix_linear_ne_zero_lem_412 L = 1 := by
    intro Q hQ
    obtain ⟨-, -, hK, hK0, -⟩ := (hy Q).2 c hQ
    have h1 : Q.nat_deg_exists_lem (X.x - algebraMap k K c) = 1 := by
      have := hK0 hc
      omega
    have h2 := hC.val_fld_3882 k L K Q _ matrix_linear_mem_lem_2216
    rw [mvpoly_poly_coeff_eq_lem_106, h1] at h2
    have hr : ((Q.matrix_linear_ne_zero_lem_412 L : ℕ) : ℤ) = 1 := Int.eq_one_of_mul_eq_one_right (by positivity) h2.symm
    have ho : (Q.IsPolynomialRingsLePred L).nat_deg_exists_lem (g - algebraMap k L c) = 1 := by
      rw [hr, one_mul] at h2
      exact h2.symm
    exact ⟨h_step_hyp_63342 _ ho, by exact_mod_cast hr⟩
  have mvpoly_poly_ideal_exists_lem_42 : ∀ Q : Place k K, Q.IsPolynomialRingsLePred L = P → Q.suppSumProdDef 1 (X.x - algebraMap k K c) := by
    intro Q hQ
    have h2 := hC.val_fld_3882 k L K Q _ matrix_linear_mem_lem_2216
    rw [mvpoly_poly_coeff_eq_lem_106, hQ, hPc, mul_one] at h2
    refine Or.inr ?_
    rw [h2]
    rcases Nat.eq_zero_or_pos (Q.matrix_linear_ne_zero_lem_412 L) with h0 | h0
    · exfalso
      rw [h0, Nat.cast_zero] at h2
      have hi : Q.suppSumProdDef 0 (X.x - algebraMap k K c)⁻¹ := Q.core_arithmetic_ne_zero_lem_790 hC (hxc c) h2
      have h_le_hyp_14212 : (X.x - algebraMap k K c)⁻¹ ∈ Q.R := (hC.val_fld_892 k K Q _).2 hi
      have hPR : (g - algebraMap k L c)⁻¹ ∈ P.R := by
        rw [← hQ]
        show (g - algebraMap k L c)⁻¹ ∈ Q.R.comap (algebraMap L K)
        rw [ValuationSubring.mem_comap, map_inv₀, mvpoly_poly_coeff_eq_lem_106]
        exact h_le_hyp_14212
      have IsSumExistsPred28 := (hC.val_fld_892 k L P _).1 hPR
      rw [P.matrix_linear_iff_lem_570 (inv_ne_zero matrix_linear_mem_lem_2216), P.artin_galois_eq_lem_9850 hC.val_eq_lem_308 matrix_linear_mem_lem_2216, hPc] at IsSumExistsPred28
      omega
    · exact_mod_cast h0
  have hreg : ∀ Q : Place k K, Q.IsPolynomialRingsLePred L = P → Q.suppSumProdDef 0 φ := fun Q hQ =>
    hφ Q ((hy Q).2 c (mvpoly_poly_ideal_exists_lem_42 Q hQ)).1
  obtain ⟨S, hS, h_step_hyp_40776, matrix_linear_eq_of_mvpoly_poly_lem_444⟩ := hC.val_fld_3166 k L K P φ hreg
  obtain ⟨S', hS', hsum⟩ := hC.val_fld_6272 k L K P
  have val_fld_6544 : S' = S := Finset.ext fun Q => by rw [← hS', hS]
  have h_sum_eq_zero_hyp : ∀ Q ∈ S, Q.matrix_linear_ne_zero_lem_412 L = 1 := fun Q hQ => (h_step_hyp_8128 Q (mvpoly_poly_ideal_exists_lem_42 Q ((hS Q).2 hQ))).2
  have hcard : S.card = finrank L K := by
    rw [← hsum, val_fld_6544, Finset.card_eq_sum_ones]
    exact Finset.sum_congr rfl fun Q hQ => (h_sum_eq_zero_hyp Q hQ).symm
  have IsPolyCoeffNatDegLePred6 : (LinearMap.mulLeft L φ).charpoly.natDegree = finrank L K :=
    LinearMap.charpoly_natDegree _
  have hpos : 0 < finrank L K := Module.finrank_pos
  have mvpoly_poly_tot_deg_le_lem_206 : ∏ Q ∈ S, (Polynomial.X - C (Q.val φ)) ^ Q.matrix_linear_ne_zero_lem_412 L = ∏ Q ∈ S, (Polynomial.X - C (Q.val φ)) :=
    Finset.prod_congr rfl fun Q hQ => by rw [h_sum_eq_zero_hyp Q hQ, pow_one]
  rw [mvpoly_poly_tot_deg_le_lem_206, IsPolyCoeffNatDegLePred6] at matrix_linear_eq_of_mvpoly_poly_lem_444
  have matrix_linear_eq_lem_10524 := congrArg (fun p => p.coeff (finrank L K - 1)) matrix_linear_eq_of_mvpoly_poly_lem_444
  simp only [finsetSum_coeff, coeff_C_mul_X_pow] at matrix_linear_eq_lem_10524
  have hlt : finrank L K - 1 < finrank L K + 1 := by omega
  simp only [Finset.sum_ite_eq, Finset.mem_range, hlt, ↓reduceIte] at matrix_linear_eq_lem_10524
  have hnd : (∏ Q ∈ S, (Polynomial.X - C (Q.val φ))).natDegree = finrank L K := by
    rw [natDegree_finsetProd_X_sub_C_eq_card, hcard]
  have hnc := prod_X_sub_C_nextCoeff (s := S) (fun Q => Q.val φ)
  rw [nextCoeff_of_natDegree_pos (by omega), hnd] at hnc
  have matrix_linear_mem_lem_1702 := artin_galois_eq_lem_9208 (L := L) φ
  rw [nextCoeff_of_natDegree_pos (by omega), IsPolyCoeffNatDegLePred6] at matrix_linear_mem_lem_1702
  have hIs : aeval g (mvpoly_poly_eq_lem_4 X φ) = Algebra.trace L K φ := (hT k K X φ hφ).1
  calc (mvpoly_poly_eq_lem_4 X φ).eval c = P.val (aeval g (mvpoly_poly_eq_lem_4 X φ)) := (mvpoly_poly_mem_lem_304 hC P (Or.inr hPc.ge) _).symm
    _ = P.val (-(LinearMap.mulLeft L φ).charpoly.coeff (finrank L K - 1)) := by rw [hIs, matrix_linear_mem_lem_1702]
    _ = -P.val ((LinearMap.mulLeft L φ).charpoly.coeff (finrank L K - 1)) := P.artin_galois_mem_lem_6 hC (h_step_hyp_40776 _)
    _ = ∑ Q ∈ S, Q.val φ := by rw [matrix_linear_eq_lem_10524, hnc, neg_neg]
    _ = ∑ᶠ (y : Place k K) (_ : y.suppSumProdDef 1 (X.x - algebraMap k K c)), y.val φ :=
      (finsum_cond_eq_sum_of_cond_iff _ fun {Q} _ =>
        ⟨fun h => (hS Q).1 (h_step_hyp_8128 Q h).1, fun h => mvpoly_poly_ideal_exists_lem_42 Q ((hS Q).2 h)⟩).symm

end Arithmetic2.Parshin.Val
