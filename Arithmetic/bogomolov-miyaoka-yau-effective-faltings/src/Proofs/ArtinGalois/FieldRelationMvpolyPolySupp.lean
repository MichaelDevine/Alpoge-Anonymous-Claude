module
public import Proofs.PolynomialRings.FieldSized2
public import Proofs.PolynomialRings.MatrixLinearNs2526SumLe1204

@[expose] public section

noncomputable section
namespace Arithmetic2.V.EffectiveForm.Field
open Finset MvPolynomial

section Relation
variable {K ι : Type} [Field K] [CharZero K] {κ : IntermediateField ℚ K}

open Classical in
private def IsMvpolyPolySuppLtPred (W : Polynomial (MvPolynomial ι κ)) : Finset K :=
  (range W.natDegree).biUnion fun k => (W.coeff k).support.image fun d => ((W.coeff k).coeff d : K)

private theorem coeff_mem_of_mvpoly_poly_lem_64 {W : Polynomial (MvPolynomial ι κ)} {k : ℕ}
    {d : ι →₀ ℕ} (hk : k < W.natDegree) (hd : d ∈ (W.coeff k).support) :
    ((W.coeff k).coeff d : K) ∈ IsMvpolyPolySuppLtPred W := by
  classical
  unfold IsMvpolyPolySuppLtPred
  exact mem_biUnion.mpr ⟨k, mem_range.mpr hk, mem_image_of_mem _ hd⟩

private theorem coeff_nat_deg_exists_of_mvpoly_poly_lem {W : Polynomial (MvPolynomial ι κ)} {a : K}
    (ha : a ∈ IsMvpolyPolySuppLtPred W) :
    ∃ k < W.natDegree, ∃ d, ((W.coeff k).coeff d : K) = a := by
  classical
  unfold IsMvpolyPolySuppLtPred at ha
  simp only [mem_biUnion, mem_range, mem_image] at ha
  obtain ⟨k, hk, d, -, rfl⟩ := ha
  exact ⟨k, hk, d, rfl⟩

private theorem card_supp_le_of_mvpoly_poly_lem_10 (W : Polynomial (MvPolynomial ι κ)) :
    (IsMvpolyPolySuppLtPred W).card ≤ ∑ k ∈ range W.natDegree, (W.coeff k).support.card := by
  classical
  unfold IsMvpolyPolySuppLtPred
  exact card_biUnion_le.trans (sum_le_sum fun _ _ => card_image_le)

private theorem artin_galois_prop_of_mvpoly_poly_lem_378 {F : Type} [Field F] {y : ι → K} {ρ : K}
    {W : Polynomial (MvPolynomial ι κ)} (hW : W.Monic)
    (hρ : W.eval₂ (aeval y).toRingHom ρ = 0) (z : Arithmetic2.V.CoreArithmeticNs62 K F)
    (hSA : ∀ a ∈ IsMvpolyPolySuppLtPred W, a ∈ z.A) (hy : ∀ i, y i ∈ z.A) (h_le_hyp_9082 : ρ ∈ z.A)
    (w : AbsoluteValue F ℝ) (μ : ℝ) (hμ : 1 ≤ μ)
    (h_step_hyp_60128 : ∀ a ∈ IsMvpolyPolySuppLtPred W, w (z.val a) ≤ μ) (hwy : ∀ i, w (z.val (y i)) ≤ 1) :
    w (z.val ρ) ≤ ((∑ k ∈ range W.natDegree, (W.coeff k).support.card + 1 : ℕ) : ℝ) * μ ∧
      (IsNonarchimedean w → w (z.val ρ) ≤ μ) := by
  classical
  set n := W.natDegree
  have zmodDef_48 : ∀ (x : K) (hx : x ∈ z.A), z.val x = z.φ ⟨x, hx⟩ := fun x hx => by
    simp [Arithmetic2.V.CoreArithmeticNs62.val, hx]
  have h_step_hyp_61688 : ∀ k d, ((W.coeff k).coeff d : K) ∈ z.A := by
    intro k d
    by_cases hd : d ∈ (W.coeff k).support
    · rcases lt_or_ge k n with hk | hk
      · exact hSA _ (coeff_mem_of_mvpoly_poly_lem_64 hk hd)
      rcases hk.eq_or_lt with h | h
      · rw [← h, hW.coeff_natDegree, coeff_one]
        split_ifs
        exacts [z.A.one_mem, z.A.zero_mem]
      · rw [W.coeff_eq_zero_of_natDegree_lt h]
        simp [z.A.zero_mem]
    · rw [notMem_support_iff.mp hd]
      exact z.A.zero_mem
  have mvpoly_poly_tot_deg_le_lem_206 : ∀ d : ι →₀ ℕ, w (∏ i ∈ d.support, z.φ ((⟨y i, hy i⟩ : z.A) ^ d i)) ≤ 1 :=
    fun d => prod_induction _ (fun t => w t ≤ 1)
      (fun a b ha hb => by
        rw [w.map_mul]
        exact (mul_le_mul ha hb (w.nonneg _) zero_le_one).trans (mul_one 1).le)
      (by rw [w.map_one]) fun i _ => by
        rw [map_pow, w.map_pow, ← zmodDef_48]
        exact pow_le_one₀ (w.nonneg _) (hwy i)
  have h_abs_hyp_36 : ∀ k < n, ∀ d ∈ (W.coeff k).support,
      w (z.φ ((⟨_, h_step_hyp_61688 k d⟩ : z.A) * ∏ i ∈ d.support, (⟨y i, hy i⟩ : z.A) ^ d i)) ≤ μ := by
    intro k hk d hd
    rw [map_mul, w.map_mul, map_prod, ← zmodDef_48]
    exact (mul_le_mul (h_step_hyp_60128 _ (coeff_mem_of_mvpoly_poly_lem_64 hk hd)) (mvpoly_poly_tot_deg_le_lem_206 d) (w.nonneg _)
      (by linarith)).trans (mul_one μ).le
  let b : ℕ → z.A := fun k => ∑ d ∈ (W.coeff k).support,
    (⟨_, h_step_hyp_61688 k d⟩ : z.A) * ∏ i ∈ d.support, (⟨y i, hy i⟩ : z.A) ^ d i
  have hb : ∀ k, (b k : K) = aeval y (W.coeff k) := by
    intro k
    rw [aeval_def, eval₂_eq]
    push_cast [b]
    rfl
  have hbw : ∀ k < n, w (z.φ (b k)) ≤ (W.coeff k).support.card * μ := by
    intro k hk
    rw [map_sum]
    refine (w.sum_le _ _).trans ((sum_le_sum fun d hd => h_abs_hyp_36 k hk d hd).trans_eq ?_)
    rw [sum_const, nsmul_eq_mul]
  have h_sum_hyp_188 : ρ ^ n + ∑ k ∈ range n, aeval y (W.coeff k) * ρ ^ k = 0 := by
    rw [Polynomial.eval₂_eq_sum_range, sum_range_succ, hW.coeff_natDegree, map_one, one_mul,
      add_comm] at hρ
    exact hρ
  have h_sum_mem_hyp_16 : (⟨ρ, h_le_hyp_9082⟩ : z.A) ^ n + ∑ k ∈ range n, b k * (⟨ρ, h_le_hyp_9082⟩ : z.A) ^ k = 0 := by
    apply Subtype.val_injective
    push_cast
    rw [← h_sum_hyp_188]
    simp only [hb]
  have h_sum_eq_hyp_40 : z.val ρ ^ n + ∑ k ∈ range n, z.φ (b k) * z.val ρ ^ k = 0 := by
    rw [zmodDef_48 ρ h_le_hyp_9082]
    simpa only [map_add, map_pow, map_sum, map_mul, map_zero] using congrArg z.φ h_sum_mem_hyp_16
  refine ⟨(Arithmetic2.V.MatrixLinearNs2526.sum_le_lem_1204 w n _ _ h_sum_eq_hyp_40).trans (max_le ?_ ?_), fun hw =>
    Arithmetic2.V.MatrixLinearNs2526.polynomial_rings_le_of_sum_lem_6 w hw n _ _ hμ (fun k hk => ?_) h_sum_eq_hyp_40⟩
  · push_cast
    nlinarith [sum_nonneg fun k (_ : k ∈ range n) =>
      Nat.cast_nonneg (α := ℝ) (W.coeff k).support.card]
  · push_cast
    rw [add_mul, one_mul, sum_mul]
    nlinarith [sum_le_sum fun k hk => hbw k (mem_range.mp hk)]
  · rw [map_sum]
    exact Arithmetic2.V.MatrixLinearNs2526.sum_le_lem_1244 hw _ _ (by linarith)
      (h_abs_hyp_36 k (mem_range.mp hk))

end Relation

private theorem card_supp_le_of_mvpoly_poly_lem_42 {R ι : Type} [CommSemiring R] [Fintype ι]
    {P : MvPolynomial ι R} {D : ℕ} (h : P.totalDegree ≤ D) :
    P.support.card ≤ (D + 1) ^ Fintype.card ι := by
  classical
  calc P.support.card ≤ (Fintype.piFinset fun _ : ι => range (D + 1)).card := by
        refine card_le_card_of_injOn (fun d i => d i) (fun d hd => ?_) fun d _ d' _ h_diff_on_diff_hyp_6 => ?_
        · simp only [mem_coe, Fintype.mem_piFinset, mem_range]
          exact fun i => Nat.lt_succ_of_le ((le_degreeOf_of_mem_support i (mem_coe.mp hd)).trans
            ((degreeOf_le_totalDegree P i).trans h))
        · exact DFunLike.ext d d' (congrFun h_diff_on_diff_hyp_6)
    _ = (D + 1) ^ Fintype.card ι := by simp

private theorem artin_galois_prop_lem_3028 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ}
    (h : AlgOfSize g y x) (hg : g ≤ g') : AlgOfSize g' y x := by
  obtain ⟨H, hH, ⟨IsPolyCoeffNatDegLePred6, hsum⟩, matrix_linear_eq_of_mvpoly_poly_lem_12⟩ := h
  exact ⟨H, hH, ⟨IsPolyCoeffNatDegLePred6.trans hg, hsum.trans (Nat.pow_le_pow_right two_pos hg)⟩, matrix_linear_eq_of_mvpoly_poly_lem_12⟩

private theorem witt_subspace_le_lem_132 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) : id ≤ G := fun b =>
  (Nat.le_add_right b 2).trans ((Nat.le_self_pow (by omega) _).trans (hG.2 b))

private theorem artin_galois_le_lem_1202 {G G' : ℕ → ℕ} (hG : Lift G G') (b : ℕ) :
    G (G b) ≤ G' b :=
  calc G (G b) = G^[2] b := rfl
    _ ≤ G^[97] (G^[2] b) := Function.id_le_iterate_of_id_le (witt_subspace_le_lem_132 hG.1) 97 _
    _ = G^[99] b := (Function.iterate_add_apply G 97 2 b).symm
    _ ≤ G' b := hG.2 b

private theorem artin_galois_le_lem_2386 {G G' : ℕ → ℕ} (hG : Lift G G') {g n D m : ℕ} (hn : n ≤ G g)
    (hD : D ≤ G g) (hm : m ≤ g) : n * (D + 1) ^ m + 1 ≤ G' g := by
  have hg : g ≤ G g := witt_subspace_le_lem_132 hG.1 g
  have hpos : 1 ≤ (G g + 1) ^ g := Nat.one_le_pow _ _ (Nat.succ_pos _)
  calc n * (D + 1) ^ m + 1 ≤ G g * (G g + 1) ^ g + 1 := by
        gcongr
        omega
    _ ≤ (G g + 1) ^ (g + 1) := by rw [pow_succ]; nlinarith
    _ ≤ (G g + 2) ^ (G g + 2) :=
        (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))
    _ ≤ G (G g) := hG.1.2 _
    _ ≤ G' g := artin_galois_le_lem_1202 hG g

theorem coeff_eq_lem_964 : PolynomialRingsNs1752 := by
  classical
  intro G G' hG hL E g γ ι _ _ c y ρ hc hy hρ hint
  obtain ⟨W, hW, IsPolyCoeffNatDegLePred6, hcoeff, h_lt_hyp_2096⟩ := hL.2.2.2.2.2.2.2.2.2.2.1 E g γ ι c y ρ hc hy hρ hint
  have h_le_hyp_2206 : ∑ k ∈ range W.natDegree, (W.coeff k).support.card + 1 ≤ G' g := by
    refine le_trans ?_ (artin_galois_le_lem_2386 hG IsPolyCoeffNatDegLePred6 le_rfl hy.2.1)
    gcongr
    refine (sum_le_sum fun k _ => card_supp_le_of_mvpoly_poly_lem_42 (hcoeff k).1).trans ?_
    rw [sum_const, card_range, smul_eq_mul]
  have hGG' : G g ≤ G' g := (witt_subspace_le_lem_132 hG.1 _).trans (artin_galois_le_lem_1202 hG g)
  refine ⟨IsMvpolyPolySuppLtPred W, ⟨(card_supp_le_of_mvpoly_poly_lem_10 W).trans (by omega),
    fun a ha => ?_⟩, fun a ha => ?_, fun F _ z hSA hyA h_le_hyp_9082 w μ hμ h_step_hyp_60128 hwy => ?_⟩
  · obtain ⟨k, -, d, rfl⟩ := coeff_nat_deg_exists_of_mvpoly_poly_lem ha
    exact artin_galois_prop_lem_3028 ((hcoeff k).2 d) hGG'
  · obtain ⟨k, -, d, rfl⟩ := coeff_nat_deg_exists_of_mvpoly_poly_lem ha
    exact ((W.coeff k).coeff d).2
  obtain ⟨h, hna⟩ := artin_galois_prop_of_mvpoly_poly_lem_378 hW h_lt_hyp_2096 z hSA hyA h_le_hyp_9082 w μ hμ h_step_hyp_60128 hwy
  exact ⟨h.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast h_le_hyp_2206) (by linarith)), hna⟩

end Arithmetic2.V.EffectiveForm.Field
