module
public import Proofs.MatrixLinear.ArtinGaloisNs1256MatrixLinear1596
public import Proofs.CoreArithmetic.EffectiveFormWittSubspaceLe
public import Proofs.PolynomialRings.ArtinGaloisNs1256WeightedMvpolyPolySupp

@[expose] public section

noncomputable section
namespace Arithmetic2.ArtinGaloisNs1256
namespace PolynomialRingsMainNs

open Arithmetic2.V.EffectiveForm Arithmetic2.PolynomialRingsLiftNs
open scoped Nat

section Main

theorem mvpoly_poly_exists_lem_280 {G G' : ℕ → ℕ} (hL : Lift G G') (hN : IsMvpolyPolyIdealExistsPred64 G) {g : ℕ} {τ κ : Type} [Fintype
    τ]
    [Fintype κ] (f : κ → MvPolynomial τ ℤ) (hc : Fintype.card τ + Fintype.card κ ≤ G^[6] g)
    (hb : ∀ j, Bounded2 (G^[6] g) (f j)) (hz : ∀ x : τ → ℂ, ∃ j,
        MvPolynomial.aeval x (f j) ≠ 0) {k : Type}
    [Field k] (hk : ((G' g)! : k) ≠ 0) (y : τ → k) : ∃ j, MvPolynomial.aeval y (f j) ≠ 0 := by
  by_contra hy
  push Not at hy
  have hmem := hN (G^[6] g) τ κ f hc hb hz
  have det_exists_lem_30 : Ideal.span (Set.range f) ≤ RingHom.ker (MvPolynomial.aeval y).toRingHom :=
    Ideal.span_le.2 (by rintro _ ⟨j, rfl⟩; exact hy j)
  have h0 : ((G (G^[6] g))! : k) = 0 := by
    have := det_exists_lem_30 hmem
    rw [RingHom.mem_ker] at this
    simpa using this
  have hle : G (G^[6] g) ≤ G' g := Lift.le hL (i := 7) (Function.iterate_succ_apply' G 6 g).symm.le
      (by norm_num)
  obtain ⟨c, hc'⟩ := Nat.factorial_dvd_factorial hle
  exact hk (by rw [hc', Nat.cast_mul, h0, zero_mul])

theorem abelian_heights_le_lem_248 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) {g c a b : ℕ} (hc : c ≤ g) (ha : a ≤ g) (hb : b ≤ g) :
    a * ((g + 1) * g + 1) ^ c + b * ((g + 1) * g + 1) ^ c + 1 + ((g + 1) * 2 ^ g +
      (1 + a * ((g + 1) * g + 1) ^ c) * (1 + b * ((g + 1) * g + 1) ^ c) + 1) ≤ G^[6] g ∧ g + 2 ≤
          G^[6] g := by
  generalize hM : ((g + 1) * g + 1) ^ c = M
  have h0 : (g + 1) * g + 1 ≤ G^[1] g := by
    rw [Function.iterate_one]
    refine le_trans ?_ ((Nat.pow_le_pow_right (by omega) (by omega : 2 ≤ g + 2)).trans (hG.2 g))
    nlinarith
  have hM2 : M ≤ G^[2] g := hM ▸ CoreArithmeticNs3170.artin_galois_le_of_nat_deg_lem hG h0 (hc.trans (CoreArithmeticNs3170.core_arithmetic_le_lem_262 hG 1 g))
  have hg2 : g ≤ G^[2] g := CoreArithmeticNs3170.core_arithmetic_le_lem_262 hG 2 g
  have h_le_hyp_15442 : g * M ≤ G^[3] g := CoreArithmeticNs3170.tensor_liouville_le_lem_8 hG hg2 hM2
  have h1 : 1 ≤ G^[3] g := le_trans (by norm_num) (CoreArithmeticNs3170.up hG (CoreArithmeticNs3170.core_arithmetic_le_lem_2840 hG g) (by norm_num
      : 2 ≤ 3))
  have h_le_hyp_3404 : 1 + g * M ≤ G^[4] g := CoreArithmeticNs3170.log_le_lem_14 hG h1 h_le_hyp_15442
  have hsq : (1 + g * M) * (1 + g * M) ≤ G^[5] g := CoreArithmeticNs3170.tensor_liouville_le_lem_8 hG h_le_hyp_3404 h_le_hyp_3404
  have h2g : 2 ^ g ≤ G^[1] g := CoreArithmeticNs3170.core_arithmetic_le_lem_770 hG (i := 0) le_rfl
  have hg1 : g + 1 ≤ G^[1] g := by rw [Function.iterate_one]; have := CoreArithmeticNs3170.witt_subspace_le_lem_236 hG g; omega
  have hP : (g + 1) * 2 ^ g ≤ G^[2] g := CoreArithmeticNs3170.tensor_liouville_le_lem_8 hG hg1 h2g
  have hab : (1 + a * M) * (1 + b * M) ≤ (1 + g * M) * (1 + g * M) :=
    Nat.mul_le_mul (by nlinarith) (by nlinarith)
  have haM : a * M ≤ g * M := Nat.mul_le_mul_right _ ha
  have h_step_hyp_49306 : b * M ≤ g * M := Nat.mul_le_mul_right _ hb
  have h_step_hyp_48100 : 10 ≤ G^[5] g := le_trans (by norm_num) (CoreArithmeticNs3170.up hG (CoreArithmeticNs3170.core_arithmetic_le_lem_2840 hG g) (by
      norm_num : 2 ≤ 5))
  have h_step_hyp_45552 : 10 * G^[5] g ≤ G^[6] g := CoreArithmeticNs3170.tensor_liouville_le_lem_8 hG h_step_hyp_48100 le_rfl
  have e1 : g * M ≤ G^[5] g := CoreArithmeticNs3170.up hG h_le_hyp_15442 (by norm_num)
  have e2 : (g + 1) * 2 ^ g ≤ G^[5] g := CoreArithmeticNs3170.up hG hP (by norm_num)
  have matrix_linear_eq_lem_9940 : g ≤ G^[5] g := CoreArithmeticNs3170.up hG hg2 (by norm_num)
  constructor <;> linarith

theorem tot_deg_le_of_mvpoly_poly_lem_306 {σ : Type*} {k : Type*} [Field k] (ω : k) (P : MvPolynomial (Option σ)
    ℤ) :
    (spec σ ω P).totalDegree ≤ P.totalDegree := by
  refine mvpoly_poly_tot_deg_eq_lem_26.mvpoly_poly_supp_le_lem_80 _ (fun o => ?_) (fun c => ?_) P
  · cases o with
    | none => exact (MvPolynomial.totalDegree_C ω).le.trans (Nat.zero_le _)
    | some s => exact (MvPolynomial.totalDegree_X s).le
  · rw [eq_intCast, show ((c : MvPolynomial σ k)) = MvPolynomial.C (c : k) by simp,
      MvPolynomial.totalDegree_C]

theorem polynomial_rings_prop_of_mvpoly_poly_lem_694 {G G' : ℕ → ℕ} (hL : Lift G G') (hN : IsMvpolyPolyIdealExistsPred64 G) {g : ℕ} {σ : Type}
    [Fintype σ]
    {Φ : Polynomial ℤ} {W : Polynomial (MvPolynomial (Option σ) ℤ)} (hσ : Fintype.card σ ≤ g)
    (h_step_hyp_29972 : Φ.natDegree ≤ g) (h_cont_hyp_42 : ∀ i,
        (Φ.coeff i).natAbs ≤ 2 ^ g) (h_step_hyp_59764 : W.Monic) (h_step_hyp_44912 : PolynomialRingsNs1488 g W)
    (hC : ∀ ω : ℂ, Polynomial.aeval ω Φ = 0 → Irreducible (W.map (spec σ ω)))
    {k : Type} [Field k] {ω : k} (hk : ((G' g)! : k) ≠ 0) (h_poly_hyp_100 : Polynomial.aeval ω Φ = 0)
    {A B : Polynomial (MvPolynomial σ k)} (hA : A.Monic) (hB : B.Monic) (hAB : A * B = W.map (spec
        σ ω))
    (h_step_hyp_22504 : (0 < A.natDegree ∧ 0 < B.natDegree) ∨ A.natDegree + B.natDegree = 0)
    (hAD : ∀ j, (A.coeff j).totalDegree ≤ (g + 1) * g) (hBD : ∀ j,
        (B.coeff j).totalDegree ≤ (g + 1) * g) :
    False := by
  classical
  have hab : A.natDegree + B.natDegree = W.natDegree := by
    rw [← h_step_hyp_59764.natDegree_map (spec σ ω), ← hAB, hA.natDegree_mul hB]
  have h_nat_deg_le_hyp_114 := h_step_hyp_44912.1
  have h_le_hyp_8424 : A.natDegree ≤ g := by omega
  have hbg : B.natDegree ≤ g := by omega
  let y : MvpolyPolyStruct332 σ ((g + 1) * g) A.natDegree B.natDegree → k := fun u => match u with
    | none => ω
    | some (Sum.inl (j, e)) => (A.coeff j).coeff (mono e)
    | some (Sum.inr (j, e)) => (B.coeff j).coeff (mono e)
  have h_mvpoly_poly_hyp_4 : ∀ x, MvPolynomial.aeval y (eqns Φ W x) = 0 := by
    refine (mvpoly_poly_iff_lem_162 Φ W y).2 ⟨h_poly_hyp_100, ?_⟩
    rw [← hAB]
    exact congrArg₂ (· * ·) (polynomial_rings_eq_of_mvpoly_poly_lem_1376 hA hAD) (polynomial_rings_eq_of_mvpoly_poly_lem_1376 hB hBD)
  have hz : ∀ x : MvpolyPolyStruct332 σ ((g + 1) * g) A.natDegree B.natDegree → ℂ,
      ∃ j, MvPolynomial.aeval x (eqns Φ W j) ≠ 0 := by
    intro x
    by_contra hx
    push Not at hx
    obtain ⟨h_diff_hyp_60, hWx⟩ := (mvpoly_poly_iff_lem_162 Φ W x).1 hx
    obtain ⟨hgA, h_sum_le_hyp_20⟩ := nat_deg_eq_lem_122 (D := (g + 1) * g) A.natDegree fun j e => x (some (Sum.inl
        (j, e)))
    obtain ⟨hgB, h_step_hyp_38314⟩ := nat_deg_eq_lem_122 (D := (g + 1) * g) B.natDegree fun j e => x (some (Sum.inr
        (j, e)))
    exact irred_not_of_poly_nat_deg_lem hgA hgB hWx.symm (by rw [h_sum_le_hyp_20, h_step_hyp_38314]; exact h_step_hyp_22504) (hC _ h_diff_hyp_60)
  obtain ⟨hs1, det_eq_lem_132⟩ := abelian_heights_le_lem_248 hL.1 hσ h_le_hyp_8424 hbg
  have val_fld_2744 : (W.natDegree + 1) * 2 ^ g ≤ (g + 1) * 2 ^ g := Nat.mul_le_mul_right _ (by omega)
  have hb : ∀ j, Bounded2 (G^[6] g) (eqns Φ W j) := fun j => by
    obtain ⟨h1, h2⟩ := polynomial_rings_prop_of_mvpoly_poly_lem_424 (D := (g + 1) * g) (a := A.natDegree) (b := B.natDegree) Φ W
        h_step_hyp_44912 h_step_hyp_29972 h_cont_hyp_42 j
    refine ⟨h1.trans det_eq_lem_132, h2.trans (le_trans ?_ Nat.lt_two_pow_self.le)⟩
    linarith [Nat.zero_le (A.natDegree * ((g + 1) * g + 1) ^ Fintype.card σ),
      Nat.zero_le (B.natDegree * ((g + 1) * g + 1) ^ Fintype.card σ)]
  have hcard : Fintype.card (MvpolyPolyStruct332 σ ((g + 1) * g) A.natDegree B.natDegree) +
      Fintype.card (Option (mvpolyPolyDef_754 (D := (g + 1) * g) (a := A.natDegree) (b := B.natDegree)
          W)) ≤ G^[6] g := by
    have h1 := polynomial_rings_prop_of_mvpoly_poly_lem_28 (D := (g + 1) * g) (a := A.natDegree) (b := B.natDegree) W
    have h2 := polynomial_rings_prop_of_mvpoly_poly_lem_640 (D := (g + 1) * g) (a := A.natDegree) (b := B.natDegree) W h_step_hyp_44912
    simp only [Fintype.card_option, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
        Fintype.card_fun,
      Fintype.card_coe]
    linarith [Nat.zero_le (A.natDegree * ((g + 1) * g + 1) ^ Fintype.card σ),
      Nat.zero_le (B.natDegree * ((g + 1) * g + 1) ^ Fintype.card σ)]
  obtain ⟨j, hj⟩ := mvpoly_poly_exists_lem_280 hL hN (eqns Φ W) hcard hb hz hk y
  exact hj (h_mvpoly_poly_hyp_4 j)

end Main

end PolynomialRingsMainNs

open PolynomialRingsMainNs in
theorem polynomial_rings_eq_lem_6824 : IsMatrixLinearEqPred640 := by
  intro G G' hL hN g σ _ Φ W hσ h_step_hyp_29972 h_cont_hyp_42 h_step_hyp_59764 h_step_hyp_44912 hC k _ ω hk h_poly_hyp_100
  classical
  by_contra hirr
  have h_mem_hyp_1310 : (W.map (spec σ ω)).Monic := h_step_hyp_59764.map _
  obtain ⟨A, B, hA, hB, hAB, h_step_hyp_22504⟩ := poly_nat_deg_eq_zero_of_irred_lem h_mem_hyp_1310 hirr
  have hn : (W.map (spec σ ω)).natDegree = W.natDegree := h_step_hyp_59764.natDegree_map _
  have h_tot_deg_le_hyp : ∀ i ≤ (W.map (spec σ ω)).natDegree,
      ((W.map (spec σ ω)).coeff i).totalDegree + (g + 1) * i ≤
      (g + 1) * (W.map (spec σ ω)).natDegree := by
    intro i hi
    rw [hn] at hi ⊢
    rw [Polynomial.coeff_map]
    rcases hi.lt_or_eq with hi | rfl
    · have h1 := (tot_deg_le_of_mvpoly_poly_lem_306 ω (W.coeff i)).trans (h_step_hyp_44912.2 i).1
      have h2 := Nat.mul_le_mul_left (g + 1) (Nat.succ_le_of_lt hi)
      nlinarith
    · rw [h_step_hyp_59764.coeff_natDegree, map_one, MvPolynomial.totalDegree_one]
      omega
  have hAD := coeff_nat_deg_le_of_mvpoly_poly_lem_2 (Nat.succ_pos g) hA hB hAB h_tot_deg_le_hyp
  have hBD := coeff_nat_deg_le_of_mvpoly_poly_lem_2 (Nat.succ_pos g) hB hA (by rw [mul_comm, hAB]) h_tot_deg_le_hyp
  have hab : A.natDegree + B.natDegree = W.natDegree := by rw [← hn, ← hAB, hA.natDegree_mul hB]
  have h_nat_deg_le_hyp_114 := h_step_hyp_44912.1
  exact polynomial_rings_prop_of_mvpoly_poly_lem_694 hL hN hσ h_step_hyp_29972 h_cont_hyp_42 h_step_hyp_59764 h_step_hyp_44912 hC hk h_poly_hyp_100 hA hB hAB h_step_hyp_22504
    (fun j => (hAD j).trans (Nat.mul_le_mul_left _ (by omega)))
    (fun j => (hBD j).trans (Nat.mul_le_mul_left _ (by omega)))

end Arithmetic2.ArtinGaloisNs1256
