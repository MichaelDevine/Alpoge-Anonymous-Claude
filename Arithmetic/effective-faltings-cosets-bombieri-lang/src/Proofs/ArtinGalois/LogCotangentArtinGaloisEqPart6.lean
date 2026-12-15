module
public import Proofs.PolynomialRings.MatrixLinearNs708PolynomialRingsLe

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open MvPolynomial Arithmetic2.V.EffectiveForm

namespace ArtinGaloisNs2970

private theorem artin_galois_eq_lem_6694 {E L τ : Type} [CommRing E] [CommRing L] [Algebra E L] {m : ℕ} {e : E}
    (h : Exceptional m fun _ : Unit => e) (y : τ → L) : AlgOfSize m y (algebraMap E L e) := by
  obtain ⟨μ, hμ, hb, hz⟩ := h
  refine ⟨rename (fun _ : Unit => (none : Option τ)) μ, fun h => hμ ?_, hb.rename _, ?_⟩
  · exact rename_injective _ (fun a b _ => Subsingleton.elim a b) (by rw [h, map_zero])
  · rw [aeval_rename]
    have : ((fun o : Option τ => o.elim (algebraMap E L e) y) ∘ fun _ : Unit => (none : Option τ)) =
        algebraMap E L ∘ fun _ => e := rfl
    rw [this, aeval_algebraMap_apply, hz, map_zero]

theorem polynomial_rings_prop_of_poly_coeff_lem_8 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (hT : PolynomialRingsNs54 G) (hRS : IsPolyCoeffNatDegNeZeroPred4 G) {S : MatrixLinearNs708} {g : ℕ} {θ : S.k}
    (hS : S.PolynomialRingsNs1340 g θ) {Ω C : Type} [Field Ω] [CharZero Ω] [Algebra S.k Ω] [Algebra S.E Ω]
    [IsScalarTower S.k S.E Ω] [Field C] [Algebra C Ω] {P : S.G.CoreArithmeticNs62 Ω} {o : Fin (S.r + 1)}
    {ξ : Fin (S.r + 1) → Ω} (Γ : S.PolynomialRingsNs1844 g θ P o ξ C) {s : S.G.CoreArithmeticNs62 S.E} {artinGaloisDef_1116 : Fin (S.r + 1) → S.E}
    (hs : s.ConvexMeasureNs74 artinGaloisDef_1116) (core_arithmetic_eq_lem_9086 : ∀ l, Exceptional (G^[4] g) fun _ : Unit => artinGaloisDef_1116 l) {h_eq_hyp_7248 : Fin (S.r + 1)}
    {x : Fin (S.r + 1) → Ω} (hx : (P - S.const Ω s).ConvexMeasureNs74 x) (hxo : x h_eq_hyp_7248 = 1)
    (R : Polynomial (MvPolynomial (Fin (S.r + 1)) ℤ)) (hR : PolynomialRingsNs1488 (G^[2] g) R)
    (h_step_hyp_14068 : aeval x R.leadingCoeff ≠ 0) {z : Ω} (hz : R.eval₂ (aeval x).toRingHom z = 0)
    (hzC : IsAlgebraic (gen fun i => algebraMap C Ω (Γ.u i)) z) :
    AlgOfSize (G^[19] g) (fun i => algebraMap C Ω (Γ.u i)) z := by
  classical
  have log_height_finrank_le_lem_62 : PolynomialRingsNs10.WittSubspaceNs60 G := hT.1.2.1
  set u' : Fin Γ.a → Ω := fun i => algebraMap C Ω (Γ.u i)
  set v : Fin Γ.a ⊕ Γ.T → Ω := Sum.elim u' fun t : Γ.T => ξ t with hv'
  have core_arithmetic_eq_lem_15176 : AlgebraicIndependent ℚ v := Γ.basis.1
  have hcard := Γ.card
  have hTcard : Γ.T.card ≤ S.r + 1 := by simpa using Finset.card_le_univ Γ.T
  have hmono : ∀ i j, i ≤ j → G^[i] g ≤ G^[j] g := fun i j hij => hG.core_arithmetic_le_lem_2330 hij le_rfl
  have hg : ∀ i, g ≤ G^[i] g := fun i => hG.core_arithmetic_le_lem_262 i g
  have h_le_hyp_566 := S.G.polynomial_rings_eq_lem_3870 S.homogeneous (IsScalarTower.toAlgHom S.k S.E Ω) hs
  obtain ⟨-, w, -, hw, hws⟩ := S.polynomial_rings_exists_lem_704 log_height_finrank_le_lem_62 (hg 4) hS core_arithmetic_eq_lem_15176 Γ.convex_measure_prop_lem_1812 h_le_hyp_566
    (fun l => (Γ.size l).mono (hg 4)) fun l => by
      simpa using artin_galois_eq_lem_6694 (L := Ω) (core_arithmetic_eq_lem_9086 l) v
  obtain ⟨c, hc, hxw⟩ := hw.artin_galois_ne_zero_lem_280 hx
  have hw0 : w h_eq_hyp_7248 ≠ 0 := by
    intro h0
    have := congrFun hxw h_eq_hyp_7248
    simp [h0, hxo] at this
  have hxl : ∀ l, x l = w l / w h_eq_hyp_7248 := by
    intro l
    have h1 := congrFun hxw l
    have h2 := congrFun hxw h_eq_hyp_7248
    simp only [Pi.smul_apply, smul_eq_mul, hxo] at h1 h2
    rw [h1, eq_div_iff hw0]
    linear_combination (-(w l)) * h2
  have h_eq_hyp_7698 : 1 ≤ G^[5] g := (by omega : 1 ≤ g).trans (hg 5)
  have hxs : ∀ l, AlgOfSize (G^[6] g) v (x l) := by
    intro l
    have := MatrixLinearNs708.artin_galois_prop_lem_2760 log_height_finrank_le_lem_62 core_arithmetic_eq_lem_15176 w hws (a := X l) (b := X h_eq_hyp_7248) ((mvpoly_poly_inj_le_lem_8 l).mono h_eq_hyp_7698)
      ((mvpoly_poly_inj_le_lem_8 h_eq_hyp_7248).mono h_eq_hyp_7698) (by simpa using hw0)
    rw [hxl l, show G^[6] g = G (G^[5] g) from Function.iterate_succ_apply' G 5 g]
    simpa using this
  have hcoeff : ∀ k, AlgOfSize (G^[7] g) v (aeval x (R.coeff k)) := by
    intro k
    have := MatrixLinearNs708.artin_galois_prop_lem_2760 log_height_finrank_le_lem_62 core_arithmetic_eq_lem_15176 x hxs ((hR.2 k).mono (hmono 2 6 (by norm_num))) (mvpoly_poly_eq_lem_34 _)
      (by simp)
    rw [show G^[7] g = G (G^[6] g) from Function.iterate_succ_apply' G 6 g]
    simpa using this
  let E : ArtinGaloisNs758 := { K := Ω, τ := Fin Γ.a ⊕ Γ.T, y := v, indep := core_arithmetic_eq_lem_15176 }
  have h_card_hyp_162 : Fintype.card (Fin Γ.a ⊕ Γ.T) ≤ G^[7] g := by
    simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_coe]
    have := hg 7
    omega
  have h_step_hyp_32862 : R.map (aeval x).toRingHom ≠ 0 := by
    intro h0
    apply h_step_hyp_14068
    have := congrArg (fun p => Polynomial.coeff p R.natDegree) h0
    simpa [Polynomial.coeff_map] using this
  have hzs : AlgOfSize (G^[8] g) v z := by
    have := hRS E (G^[7] g) (R.map (aeval x).toRingHom) z h_card_hyp_162 h_step_hyp_32862
      ((Polynomial.natDegree_map_le).trans (hR.1.trans (hmono 2 7 (by norm_num))))
      (fun i => by simpa [Polynomial.coeff_map] using hcoeff i) (by rw [Polynomial.eval_map]; exact hz)
    rwa [show G^[8] g = G (G^[7] g) from Function.iterate_succ_apply' G 7 g]
  have hui : ∀ i, AlgOfSize (G^[8] g) v (u' i) := by
    intro i
    refine ⟨X none - X (some (Sum.inl i)), sub_ne_zero.2 fun h => by simpa using X_injective h, ?_, by simp [hv']⟩
    have h2 : 2 ≤ G^[8] g := by
      rw [Function.iterate_succ_apply']
      exact ((by omega : 2 ≤ G^[7] g + 2).trans (Nat.le_self_pow (by omega) _)).trans (hG.2 _)
    exact ((mvpoly_poly_inj_le_lem_8 _).core_arithmetic_prop_lem_12 (mvpoly_poly_inj_le_lem_8 _)).mono h2
  have h_lin_indep_not_hyp := hT.1.2.2.1 E (G^[8] g) (Option (Fin Γ.a)) (fun o => o.elim z u')
    ⟨(h_card_hyp_162.trans (hmono 7 8 (by norm_num))), by
      rw [Fintype.card_option, Fintype.card_fin]
      have := hg 8
      omega, fun o => by
      rcases o with _ | i
      · exact hzs
      · exact hui i⟩
    (fun hind => (AlgebraicIndependent.option_iff.1 hind).2
      (IntermediateField.isAlgebraic_adjoin_iff.1 hzC))
  exact Exceptional.mono ((show G (G^[8] g) = G^[9] g from (Function.iterate_succ_apply' G 8 g).symm) ▸
    hmono 9 19 (by norm_num)) h_lin_indep_not_hyp

end ArtinGaloisNs2970

end Corollaries.LogCotangent
