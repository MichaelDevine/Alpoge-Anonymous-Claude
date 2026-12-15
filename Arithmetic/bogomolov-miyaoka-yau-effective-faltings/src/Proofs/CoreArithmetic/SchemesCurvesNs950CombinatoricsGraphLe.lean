module
public import Proofs.MatrixLinear.SchemesCurvesNs950SumEq530
public import Proofs.ArtinGalois.EffectiveFormArtinGaloisNs758

@[expose] public section

noncomputable section
namespace Arithmetic2.CompleteVarieties.SchemesCurvesNs950
open Arithmetic2.CompleteVarieties Arithmetic2.V.EffectiveForm

private theorem combinatorics_graph_le_lem_1332 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (b : ℕ) : b ≤ G b :=
  (Nat.le_add_right b 2).trans ((le_self_pow (by omega) (by omega)).trans (hG.2 b))

private theorem combinatorics_graph_le_lem_1586 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) {i j : ℕ} (h : i ≤ j) (b : ℕ) :
    G^[i] b ≤ G^[j] b :=
  Function.monotone_iterate_of_id_le (combinatorics_graph_le_lem_1332 hG) h b

private theorem core_arithmetic_prop_lem_1010 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : AlgOfSize g y x) : AlgOfSize g' y x := by
  obtain ⟨H, hH, hb, hz⟩ := hx
  exact ⟨H, hH, ⟨hb.1.trans h, hb.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩, hz⟩

private theorem sum_eq_lem_1888 {n : ℕ} {K : Type} [Field K] [CharZero K] {τ : Fin n → K}
    {deriv_sum_eq_of_coeff_lem : Module.Basis (Fin n) K (Derivation ℚ K K)}
    (diff_deriv_eq_lem_12 : ∀ a b, deriv_sum_eq_of_coeff_lem b (τ a) = if a = b then 1 else 0)
    (D : Derivation ℚ K K) (x : K) : D x = ∑ j, deriv_sum_eq_of_coeff_lem j x * D (τ j) := by
  conv_lhs => rw [sum_eq_lem_2550 diff_deriv_eq_lem_12 D]
  rw [← Derivation.coeFn_coe, Derivation.coe_sum_linearMap, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Derivation.coeFn_coe, Derivation.smul_apply, smul_eq_mul, mul_comm]

theorem core_arithmetic_prop_lem_1166 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (hL : PolynomialRingsNs10.CoreArithmeticNs134 G) {K : Type} [Field K]
    [CharZero K] {n g : ℕ} {τ : Fin n → K} (hτ : AlgebraicIndependent ℚ τ) (hn : n ≤ g)
    {deriv_sum_eq_of_coeff_lem : Module.Basis (Fin n) K (Derivation ℚ K K)}
    (diff_deriv_eq_lem_12 : ∀ a b, deriv_sum_eq_of_coeff_lem b (τ a) = if a = b then 1 else 0)
    {y : Fin n → K} (hy : ∀ i, AlgOfSize g τ (y i)) (d : Fin n → Derivation ℚ K K)
    (hd : ∀ i l, d l (y i) = if i = l then 1 else 0) (l j : Fin n) :
    AlgOfSize (G^[6] g) τ (d l (τ j)) := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | core_arithmetic_le_lem_1142
  · exact l.elim0
  let E : ArtinGaloisNs758 := { K := K, τ := Fin n, y := τ, indep := hτ }
  have val_fld_2938 : ∀ b, b ≤ G b := combinatorics_graph_le_lem_1332 hG
  have hng : ∀ i, n ≤ G^[i] g := fun i => hn.trans (combinatorics_graph_le_lem_1586 hG (Nat.zero_le i) g)
  have hconst : ∀ m : ℤ, m.natAbs ≤ 1 → AlgOfSize (G g) τ (m : K) := fun m hm =>
    (hL.1 E g _ _ (hy ⟨0, core_arithmetic_le_lem_1142⟩) (hy ⟨0, core_arithmetic_le_lem_1142⟩)).2.2.2.2.2 m (hm.trans Nat.one_le_two_pow)
  have h0 : AlgOfSize (G g) τ (0 : K) := by simpa using hconst 0 (by norm_num)
  have h1 : AlgOfSize (G g) τ (1 : K) := by simpa using hconst 1 (by norm_num)
  have h_step_hyp_1538 : ∀ i k, AlgOfSize (G (G g)) τ (deriv_sum_eq_of_coeff_lem k (y i)) := by
    intro i k
    have sumDef_588 : E.ConvexMeasureNs1988 (G g) (fun a => deriv_sum_eq_of_coeff_lem k (E.y a)) := by
      refine ⟨?_, ?_, fun a => ?_⟩
      · change Fintype.card (Fin n) ≤ G g
        rw [Fintype.card_fin]; exact hng 1
      · rw [Fintype.card_fin]; exact hng 1
      · change AlgOfSize (G g) τ (deriv_sum_eq_of_coeff_lem k (τ a))
        rw [diff_deriv_eq_lem_12 a k]
        split_ifs
        exacts [h1, h0]
    exact hL.2.2.2.2.2.2.2.1 E (G g) (deriv_sum_eq_of_coeff_lem k) (y i) sumDef_588 (core_arithmetic_prop_lem_1010 (val_fld_2938 g) (hy i))
  set M : Matrix (Fin n) (Fin n) K := Matrix.of fun i k => deriv_sum_eq_of_coeff_lem k (y i)
  have hMN : M * Matrix.of (fun k l => d l (τ k)) = 1 := by
    ext i l'
    rw [Matrix.mul_apply, Matrix.one_apply, ← hd i l', sum_eq_lem_1888 diff_deriv_eq_lem_12 (d l') (y i)]
    rfl
  have zmodDef_48 : d l (τ j) = (M.det)⁻¹ * (M.updateRow l (Pi.single j 1)).det := by
    have h := congrFun (congrFun (Matrix.inv_eq_right_inv hMN) j) l
    rw [Matrix.of_apply] at h
    rw [← h, Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul,
      Matrix.adjugate_apply]
  have diff_det_eq_of_matrix_lem_6 : AlgOfSize (G (G (G g))) τ M.det :=
    (hL.2.1 E (G (G g)) (Fin n)).2 M (by rw [Fintype.card_fin]; exact hng 2) fun i k => h_step_hyp_1538 i k
  have h_det_eq_hyp_6 : AlgOfSize (G (G (G g))) τ (M.updateRow l (Pi.single j 1)).det := by
    refine (hL.2.1 E (G (G g)) (Fin n)).2 _ (by rw [Fintype.card_fin]; exact hng 2) fun i k => ?_
    rw [Matrix.updateRow_apply]
    split_ifs
    · rw [Pi.single_apply]
      split_ifs
      exacts [core_arithmetic_prop_lem_1010 (val_fld_2938 _) h1, core_arithmetic_prop_lem_1010 (val_fld_2938 _) h0]
    · exact h_step_hyp_1538 i k
  have hinv : AlgOfSize (G (G (G (G g)))) τ (M.det)⁻¹ := (hL.1 E _ _ _ diff_det_eq_of_matrix_lem_6 diff_det_eq_of_matrix_lem_6).2.2.2.1
  have mvpoly_poly_tot_deg_le_lem_206 :
      AlgOfSize (G (G (G (G (G g))))) τ ((M.det)⁻¹ * (M.updateRow l (Pi.single j 1)).det) :=
    (hL.1 E _ _ _ hinv (core_arithmetic_prop_lem_1010 (val_fld_2938 _) h_det_eq_hyp_6)).2.1
  rw [zmodDef_48]
  exact core_arithmetic_prop_lem_1010 (combinatorics_graph_le_lem_1586 hG (by norm_num : 5 ≤ 6) g) mvpoly_poly_tot_deg_le_lem_206

end Arithmetic2.CompleteVarieties.SchemesCurvesNs950
