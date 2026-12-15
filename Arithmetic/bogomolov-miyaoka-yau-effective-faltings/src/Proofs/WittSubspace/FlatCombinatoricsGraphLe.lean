import Proofs.WittSubspace.FlatMatrixLinearStruct290
import Proofs.PolynomialRings.FlatWittSubspaceDegrees
import Proofs.CoreArithmetic.Data2LogAbsEq

open scoped BigOperators
noncomputable section
namespace Arithmetic2.Flat
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial NumberField WittSubspaceNs70 Arithmetic2.AllDegreesForm Module

namespace WittSubspaceNs664

theorem combinatorics_graph_le_lem_848 (k Q : ℕ) (θ L : ℝ) (hk : 3 ≤ k) (hL : 1 ≤ L)
    (hθ : (((100 * wittSubspaceDef_548 k * (Q + 1)) ^ 2 : ℕ) : ℝ) * L ≤ θ)
    (q : ℕ) (hq : 2 ≤ q) (h_le_hyp_12064 : (q : ℝ) ≤ 2 * ((wittSubspaceDef_548 k : ℝ) * θ) ^ 10) :
    (Q : ℝ) * (20 * k ^ 4 * Real.log q + 2 * L) ≤ wittSubspaceDef_548 k * θ := by
  set K : ℝ := ((wittSubspaceDef_548 k : ℕ) : ℝ) with hK
  have hK1 : (1000 : ℝ) * (k : ℝ) ^ 4 = K := by simp [hK, wittSubspaceDef_548]
  have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have h_ideal_norm_ideal_lt_hyp_12 : (81000 : ℝ) ≤ K := by rw [← hK1]; nlinarith [pow_le_pow_left₀ (by norm_num) hk' 4]
  set s : ℝ := 100 * K * (Q + 1) with hs
  have hθs : s ^ 2 * L ≤ θ := by rw [hs, hK]; exact_mod_cast hθ
  have det_eq_lem_132 : 0 ≤ s ^ 2 := sq_nonneg _
  have h_step_hyp_27092 : s ^ 2 ≤ θ := le_trans (le_mul_of_one_le_right det_eq_lem_132 hL) hθs
  have hQ : (0 : ℝ) ≤ Q := Nat.cast_nonneg Q
  have hs1 : 100 * K ≤ s := by rw [hs]; nlinarith
  set r : ℝ := Real.sqrt θ with hr
  have h_ne_zero_hyp_2022 : 0 ≤ θ := le_trans (sq_nonneg _) h_step_hyp_27092
  have norm_le_lem_480 : r ^ 2 = θ := Real.sq_sqrt h_ne_zero_hyp_2022
  have hsr : s ≤ r := Real.le_sqrt_of_sq_le h_step_hyp_27092
  have hr0 : 0 < r := by linarith
  have h_le_hyp_2330 : K * θ ≤ r ^ 3 := by rw [← norm_le_lem_480]; nlinarith
  have polynomial_rings_eq_lem_1442 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have diff_on_diff_exists_lem_8 : Real.log q ≤ 31 * r := by
    have e1 : Real.log q ≤ Real.log (2 * (K * θ) ^ 10) := Real.log_le_log polynomial_rings_eq_lem_1442 h_le_hyp_12064
    have h_lt_hyp_858 : 0 < K * θ := lt_of_lt_of_le (by positivity) (show K * θ ≥ K * s ^ 2 by
      exact mul_le_mul_of_nonneg_left h_step_hyp_27092 (by linarith)) |>.trans_le' (by positivity)
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at e1
    have e2 : Real.log (K * θ) ≤ Real.log (r ^ 3) := Real.log_le_log h_lt_hyp_858 h_le_hyp_2330
    rw [Real.log_pow] at e2
    have matrix_linear_eq_lem_9940 := Real.log_le_sub_one_of_pos hr0
    have h2 : Real.log 2 ≤ 1 := (Real.log_two_lt_d9).le.trans (by norm_num)
    push_cast at e1 e2
    nlinarith
  have h_eq_hyp_6570 : (Q : ℝ) * (100 * K) ≤ r := by nlinarith
  have h_le_hyp_14904 : (620 : ℝ) * (k : ℝ) ^ 4 ≤ K := by rw [← hK1]; nlinarith [pow_nonneg (show (0 : ℝ) ≤ k by linarith) 4]
  have A : (Q : ℝ) * (20 * k ^ 4 * Real.log q) ≤ θ / 100 := by
    calc (Q : ℝ) * (20 * k ^ 4 * Real.log q) ≤ Q * (20 * k ^ 4 * (31 * r)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left diff_on_diff_exists_lem_8 (by positivity)) hQ
      _ = (620 * (k : ℝ) ^ 4) * (Q * r) := by ring
      _ ≤ K * (Q * r) := mul_le_mul_of_nonneg_right h_le_hyp_14904 (by positivity)
      _ = (Q * (100 * K)) * r / 100 := by ring
      _ ≤ r * r / 100 := by gcongr
      _ = θ / 100 := by rw [← norm_le_lem_480]; ring
  have hQs : (Q : ℝ) ≤ s ^ 2 := by nlinarith
  have B : (Q : ℝ) * L ≤ θ := le_trans (mul_le_mul_of_nonneg_right hQs (by linarith)) hθs
  have : (Q : ℝ) * (20 * k ^ 4 * Real.log q + 2 * L) = Q * (20 * k ^ 4 * Real.log q) + 2 * (Q * L) := by ring
  rw [this]
  nlinarith

theorem matrix_linear_eq_of_mvpoly_poly_lem_46 {σ' R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) {w : σ' → ℕ}
    {P : MvPolynomial σ' ℤ} {D : ℕ} (hP : P.IsWeightedHomogeneous w D) (u : S) (s : σ' → R) :
    aeval (fun l => u ^ w l * φ (s l)) P = u ^ D * φ (aeval s P) := by
  conv_lhs => rw [P.as_sum]
  conv_rhs => rw [P.as_sum]
  simp only [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hw : Finsupp.weight w m = D := hP (mem_support_iff.1 hm)
  rw [Finsupp.weight_apply, Finsupp.sum] at hw
  simp only [aeval_monomial, Finsupp.prod, mul_pow, Finset.prod_mul_distrib, ← pow_mul,
    Finset.prod_pow_eq_pow_sum, map_mul, map_prod, map_pow, eq_intCast, map_intCast, ← hw, smul_eq_mul]
  simp only [mul_comm (m _) (w _)]
  ring

theorem mvpoly_poly_prop_lem_288 {σ' : Type} (j : ℕ) (s : σ') :
    WittSubspaceNs890.WittSubspaceDegreesNs4 ((j : MvPolynomial σ' ℤ) * X s) j := fun m => by
  classical
  rw [← map_natCast (C : ℤ →+* MvPolynomial σ' ℤ), coeff_C_mul, coeff_X']
  split_ifs <;> simp

theorem card_prop_of_mvpoly_poly_lem_2 {ι κ Φ Ψ : Type} [Fintype Φ] (k j : ℕ) (ρ : κ → MvPolynomial ι ℤ) (Λ : Φ → MvPolynomial ι ℤ)
    (μ : Φ → Ψ → MvPolynomial ι ℤ) (use : Φ → Finset Ψ) (x : Fin 2 → ι)
    (hρ : ∀ i, WittSubspaceNs890.WittSubspaceDegreesNs4 (ρ i) (2 ^ k)) (hΛ : ∀ f, WittSubspaceNs890.WittSubspaceDegreesNs4 (Λ f) (2 ^ k))
    (hμ : ∀ f, ∀ ψ ∈ use f, WittSubspaceNs890.WittSubspaceDegreesNs4 (μ f ψ) (2 ^ k)) (r : (κ ⊕ Unit ⊕ Φ × Ψ × Bool) ⊕ Bool ⊕ Φ × Ψ) :
    WittSubspaceNs890.WittSubspaceDegreesNs4 (mvpolyPolyAbsDef_10 ρ Λ μ use x j r) ((2 * Fintype.card Φ + 3) * 2 ^ k * (j + 3)) := by
  have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have hb : 1 ≤ (2 * Fintype.card Φ + 3) * 2 ^ k := Nat.one_le_iff_ne_zero.2 (by positivity)
  rcases r with i | b | ⟨f, ψ⟩
  · exact ((WittSubspaceNs890.card_prop_of_mvpoly_poly_lem_8 k ρ Λ μ use hρ hΛ hμ i).rename Sum.inl_injective).mono
      (Nat.le_mul_of_pos_right _ (by omega))
  · cases b
    · exact (((WittSubspaceNs890.mvpoly_poly_coeff_le_lem_134 _).core_arithmetic_prop_lem_12 (WittSubspaceNs890.mvpoly_poly_coeff_le_lem_134 _)).core_arithmetic_prop_lem_12
        (mvpoly_poly_prop_lem_288 j _)).mono (by nlinarith)
    · exact (((WittSubspaceNs890.mvpoly_poly_coeff_le_lem_134 _).core_arithmetic_prop_lem_12 ((WittSubspaceNs890.mvpoly_poly_coeff_le_lem_134 _).polynomial_rings_prop_of_mvpoly_poly_lem_10 _)).core_arithmetic_prop_lem_12
        ((WittSubspaceNs890.mvpoly_poly_coeff_le_lem_134 _).polynomial_rings_prop_of_mvpoly_poly_lem_10 _)).mono (by nlinarith)
  · simp only [mvpolyPolyAbsDef_10]
    split_ifs with hψ
    · exact (((WittSubspaceNs890.mvpoly_poly_coeff_le_lem_134 _).polynomial_rings_prop_of_mvpoly_poly_lem_10 _).core_arithmetic_prop_lem_12
        (((hμ f ψ hψ).rename (Sum.inl_injective.comp Sum.inl_injective)).polynomial_rings_prop_of_mvpoly_poly_lem_10 _)).mono (by nlinarith)
    · exact fun m => by simp; positivity

theorem tot_deg_le_of_mvpoly_poly_lem_198 {ι κ Φ Ψ : Type} [Fintype Φ] (k j : ℕ) (ρ : κ → MvPolynomial ι ℤ) (Λ : Φ → MvPolynomial ι ℤ)
    (μ : Φ → Ψ → MvPolynomial ι ℤ) (use : Φ → Finset Ψ) (x : Fin 2 → ι) (hρ : ∀ i, (ρ i).totalDegree ≤ k)
    (hΛ : ∀ f, (Λ f).totalDegree ≤ k) (hμ : ∀ f, ∀ ψ ∈ use f, (μ f ψ).totalDegree ≤ k)
    (r : (κ ⊕ Unit ⊕ Φ × Ψ × Bool) ⊕ Bool ⊕ Φ × Ψ) : (mvpolyPolyAbsDef_10 ρ Λ μ use x j r).totalDegree ≤ k + 3 := by
  have h_step_hyp_30444 : ∀ s t : MvpolyPolyAbsStruct14 ι Φ Ψ, (X s * X t : MvPolynomial (MvpolyPolyAbsStruct14 ι Φ Ψ) ℤ).totalDegree ≤ 2 := fun s t =>
    WittSubspaceNs890.tot_deg_le_of_mvpoly_poly_lem_246 s (by rw [totalDegree_X])
  have hX : ∀ s : MvpolyPolyAbsStruct14 ι Φ Ψ, (X s : MvPolynomial (MvpolyPolyAbsStruct14 ι Φ Ψ) ℤ).totalDegree ≤ 1 := fun s => by rw [totalDegree_X]
  have h_step_hyp_38690 : ∀ s : MvpolyPolyAbsStruct14 ι Φ Ψ, ((j : MvPolynomial (MvpolyPolyAbsStruct14 ι Φ Ψ) ℤ) * X s).totalDegree ≤ 1 := fun s => by
    rw [← map_natCast (C : ℤ →+* MvPolynomial (MvpolyPolyAbsStruct14 ι Φ Ψ) ℤ)]
    exact (totalDegree_mul _ _).trans (by rw [totalDegree_C, totalDegree_X])
  rcases r with i | b | ⟨f, ψ⟩
  · exact (totalDegree_rename_le _ _).trans (WittSubspaceNs890.tot_deg_le_of_mvpoly_poly_lem_62 k ρ Λ μ use hρ hΛ hμ i)
  · cases b
    · exact (totalDegree_sub _ _).trans (max_le ((totalDegree_sub _ _).trans (max_le ((hX _).trans (by omega))
        ((hX _).trans (by omega)))) ((h_step_hyp_38690 _).trans (by omega)))
    · exact (totalDegree_sub _ _).trans (max_le ((totalDegree_sub _ _).trans (max_le ((hX _).trans (by omega))
        ((h_step_hyp_30444 _ _).trans (by omega)))) ((h_step_hyp_30444 _ _).trans (by omega)))
  · simp only [mvpolyPolyAbsDef_10]
    split_ifs with hψ
    · exact (totalDegree_sub _ _).trans (max_le ((h_step_hyp_30444 _ _).trans (by omega))
        ((WittSubspaceNs890.tot_deg_le_of_mvpoly_poly_lem_246 _ ((totalDegree_rename_le _ _).trans (hμ f ψ hψ))).trans (by omega)))
    · simp

theorem witt_subspace_le_lem_260 (k Q : ℕ) (θ L : ℝ) (hk : 3 ≤ k) (hL : 1 ≤ L)
    (hθ : (((100 * wittSubspaceDef_548 k * (Q + 1)) ^ 2 : ℕ) : ℝ) * L ≤ θ) (y : ℝ) (hy : y ≤ 4 * k + 3 * L) :
    (Q : ℝ) * y ≤ wittSubspaceDef_548 k * θ := by
  have h_le_hyp_532 : Q * (4 * k + 3) ≤ 100 * wittSubspaceDef_548 k * (Q + 1) := by
    have h4 : k ≤ k ^ 4 := Nat.le_self_pow (by norm_num) k
    have : wittSubspaceDef_548 k = 1000 * k ^ 4 := rfl
    rw [this]; nlinarith
  have hs1 : 1 ≤ 100 * wittSubspaceDef_548 k * (Q + 1) := Nat.one_le_iff_ne_zero.2 (by
    have : 0 < wittSubspaceDef_548 k := by show 0 < 1000 * k ^ 4; exact Nat.mul_pos (by norm_num) (pow_pos (by omega) 4)
    positivity)
  set s : ℕ := 100 * wittSubspaceDef_548 k * (Q + 1) with hs
  have hss : s ≤ s ^ 2 := Nat.le_self_pow (by norm_num) s
  have hQs : ((Q * (4 * k + 3) : ℕ) : ℝ) ≤ ((s ^ 2 : ℕ) : ℝ) := by exact_mod_cast h_le_hyp_532.trans hss
  push_cast at hQs
  have hQ : (0 : ℝ) ≤ Q := Nat.cast_nonneg Q
  have core_arithmetic_exists_lem_758 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have h_ne_zero_hyp_2022 : 0 ≤ θ := le_trans (by positivity) hθ
  have hK : (1 : ℝ) ≤ wittSubspaceDef_548 k := by exact_mod_cast (show 1 ≤ wittSubspaceDef_548 k from Nat.one_le_iff_ne_zero.2 (by
    show 1000 * k ^ 4 ≠ 0; positivity))
  calc (Q : ℝ) * y ≤ Q * (4 * k + 3 * L) := mul_le_mul_of_nonneg_left hy hQ
    _ ≤ Q * ((4 * k + 3) * L) := mul_le_mul_of_nonneg_left (by nlinarith) hQ
    _ = (Q * (4 * k + 3)) * L := by ring
    _ ≤ ((s ^ 2 : ℕ) : ℝ) * L := mul_le_mul_of_nonneg_right (by push_cast; exact hQs) (by linarith)
    _ ≤ θ := hθ
    _ ≤ wittSubspaceDef_548 k * θ := le_mul_of_one_le_left h_ne_zero_hyp_2022 hK

end WittSubspaceNs664

set_option maxHeartbeats 1000000 in
theorem witt_subspace_le_lem_936 : WittSubspaceNs664 := by
  intro h_step_hyp_38640 h_step_hyp_46920 h_step_hyp_7826 h_step_hyp_47012 h_step_hyp_1218 E n a B hE hn ha h_step_hyp_10860
  intro F _ _ ι κ Φ Ψ _ _ _ _ k c x hι hκ h_step_hyp_3484 hak hx sumDef_264
  by_contra hlt
  push_neg at hlt
  have prop_fld_1940 : 3 ≤ k := ha.trans hak
  have h_step_hyp_674 : Fintype.card Φ ≤ k := by
    have : Fintype.card Φ ≤ Fintype.card Φ * (Fintype.card Ψ + 1) := Nat.le_mul_of_pos_right _ (by omega)
    omega
  obtain ⟨H⟩ := h_step_hyp_38640 F ι κ Φ Ψ n k c hn h_step_hyp_674
  obtain ⟨j, a₁, M₁, β, hj, ha₁, hM₁, hβ, h_step_hyp_31596, h_step_hyp_30382, h_step_hyp_9064, h_le_hyp_7538, zmodDef_48⟩ := h_step_hyp_7826 F ι κ Φ Ψ n k c H x hn prop_fld_1940 h_step_hyp_674 hx
  set k' : ℕ := wittSubspaceDef_548 k with hk'
  set J : ℝ := (k' : ℝ) * c.θ with matrix_eq_zero_lem_168
  set t : ℝ := c.θ / J with ht
  have core_arithmetic_eq_lem_3242 : (1 : ℝ) ≤ 1 + Real.log (finrank ℚ F) := by
    have : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
    linarith [Real.log_nonneg this]
  have hLE : (1 : ℝ) ≤ (1 + Real.log (finrank ℚ F)) ^ E := one_le_pow₀ core_arithmetic_eq_lem_3242
  have h_step_hyp_56518 : ((wittSubspaceDef_1022 B k : ℕ) : ℝ) * (1 + Real.log (finrank ℚ F)) ≤ c.θ :=
    le_trans (mul_le_mul_of_nonneg_left (le_self_pow₀ core_arithmetic_eq_lem_3242 (by omega)) (by positivity)) hlt
  have h_le_hyp_8846 : (((100 * wittSubspaceDef_548 k * (B (wittSubspaceDef_548 k) + 1)) ^ 2 : ℕ) : ℝ) ≤ c.θ :=
    le_trans (le_mul_of_one_le_right (by positivity) hLE) hlt
  have h_le_hyp_2688 : (1 : ℝ) ≤ k' := by
    have : 1 ≤ k' := by
      have h4 : 1 ≤ k ^ 4 := Nat.one_le_pow _ _ (by omega)
      show 1 ≤ 1000 * k ^ 4; omega
    exact_mod_cast this
  have h_le_hyp_10488 : (1 : ℝ) ≤ c.θ := le_trans (by
    have : 1 ≤ (100 * wittSubspaceDef_548 k * (B (wittSubspaceDef_548 k) + 1)) ^ 2 := Nat.one_le_pow _ _
      (Nat.mul_pos (Nat.mul_pos (by norm_num) (Nat.mul_pos (by norm_num) (pow_pos (by omega) 4)))
        (Nat.succ_pos _))
    exact_mod_cast this) h_le_hyp_8846
  have h_ne_zero_hyp_2022 : 0 < c.θ := by linarith
  have h_lt_hyp_1466 : 0 < J := by positivity
  have core_arithmetic_eq_lem_1284 : t = 1 / k' := by rw [ht, matrix_eq_zero_lem_168]; field_simp
  have matrix_linear_exists_lem_1318 : 0 ≤ t := by rw [core_arithmetic_eq_lem_1284]; positivity
  let τ : MvpolyPolyAbsStruct14 ι Φ Ψ → ℝ := Sum.elim
    (Sum.elim (fun l => c.w l * t) (Sum.elim (fun i : Fin 4 => if i = 1 then t else 1 / 4)
      (Sum.elim (fun _ => 1 / 4) (fun y : Φ × Ψ × Bool => bif y.2.2 then 1 / 4 else
        ((10 * k ^ 3 - c.E - c.lam y.1 + min (c.mu y.1 y.2.1) (k ^ 2) : ℕ) : ℝ) * t))))
    (Sum.elim (fun i : Fin 5 => if i = 0 then t else if i = 3 then t / 2 else 1 / 4)
      (fun f => ((13 * k ^ 4 + 10 * k ^ 3 - c.E - c.lam f : ℕ) : ℝ) * t))
  let pl : ℕ → MvpolyPolyAbsStruct14 ι Φ Ψ := fun i => if i = 0 then .inl (.inr (.inl 0)) else .inr (.inl 0)
  let IsMvpolyPolyLtPred22 : ℕ → 𝓞 F := fun i => if i = 0 then H.U else a₁
  let g : ℕ → ℕ := fun i => if i = 0 then 1 else 60 * k ^ 4
  let γ : ℕ → ℝ := fun i => if i = 0 then (((10 * k ^ 3 : ℕ) : ℝ) + 1) * t else
    (((13 * k ^ 4 + 10 * k ^ 3 : ℕ) : ℝ) + 1 + k + ((60 * k ^ 4 : ℕ) + k) / 2) * t
  set Θ : 𝓞 F := ∑ f, H.y f * aeval c.z (c.Λ f) with hΘ
  set MatrixLinearNs2340 : 𝓞 F := H.M * Θ * H.U * a₁ * M₁ * β with hMb
  have h_step_hyp_54414 := Arithmetic2.AllDegreesForm.PolynomialRingsNs232.Data2.finrank_lt_lem_14 F
  have h_step_hyp_4898 : ∀ f, c.E + c.lam f + 1 ≤ 10 * k ^ 3 := fun f => by
    have h1 := c.size.2.1
    have h2 := (c.lead f).1.2.2.2
    have h3 : k ≤ k ^ 3 := Nat.le_self_pow (by norm_num) k
    have h23 : k ^ 2 ≤ k ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
    omega
  have h_le_hyp_14932 : k ≤ k ^ 4 := Nat.le_self_pow (by norm_num) k
  have h_step_hyp_16450 : k' = 1000 * k ^ 4 := rfl
  have hk12 : k ≤ k ^ 2 := Nat.le_self_pow (by norm_num) k
  have h_le_hyp_12632 : k ^ 2 ≤ k ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h_le_hyp_10450 : k ^ 3 ≤ k ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h_le_hyp_780 : (3 : ℝ) ≤ k := by exact_mod_cast prop_fld_1940
  have h_le_hyp_1226 : (k' : ℝ) = 1000 * (k : ℝ) ^ 4 := by rw [h_step_hyp_16450]; push_cast; ring
  have h_le_hyp_13654 : (k : ℝ) ^ 3 ≤ (k : ℝ) ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have htJ : t * J = c.θ := by rw [ht]; field_simp
  have h_le_hyp_782 : c.θ ≤ J := by rw [matrix_eq_zero_lem_168]; exact le_mul_of_one_le_left h_ne_zero_hyp_2022.le h_le_hyp_2688
  have h_le_hyp_9690 : (1 : ℝ) ≤ (k : ℝ) ^ 4 := one_le_pow₀ (by linarith)
  have deriv_coeff_nat_deg_le_lem_6 : ∀ m : ℕ, 3 * (k : ℝ) ^ m * c.θ ≤ (k : ℝ) ^ (m + 1) * c.θ := fun m => by
    apply mul_le_mul_of_nonneg_right _ h_ne_zero_hyp_2022.le
    rw [pow_succ, mul_comm 3]; exact mul_le_mul_of_nonneg_left h_le_hyp_780 (by positivity)
  have hp0 := deriv_coeff_nat_deg_le_lem_6 0
  have hp1 := deriv_coeff_nat_deg_le_lem_6 1
  have hp2 := deriv_coeff_nat_deg_le_lem_6 2
  have hp3 := deriv_coeff_nat_deg_le_lem_6 3
  norm_num at hp0 hp1 hp2 hp3
  have matrix_eq_lem_1888 : idealFinrankLogDef_2 n F ≤ c.θ / 8 := by linarith [hx.2.1]
  have h_card_hyp_100 : Fintype.card (MvpolyPolyAbsStruct14 ι Φ Ψ) ≤ 7 * a := by
    simp only [MvpolyPolyAbsStruct14, Ext, Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
    nlinarith [h_step_hyp_3484]
  have h_step_hyp_8424 : Fintype.card ((κ ⊕ Unit ⊕ Φ × Ψ × Bool) ⊕ Bool ⊕ Φ × Ψ) ≤ 7 * a := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, Fintype.card_unit]
    nlinarith [h_step_hyp_3484]
  have h_sum_hyp_130 : B k' ≤ wittSubspaceDef_1022 B k := by
    unfold wittSubspaceDef_1022
    calc B k' ≤ B k' + 1 := Nat.le_succ _
      _ ≤ 100 * k' * (B k' + 1) := Nat.le_mul_of_pos_left _ (by omega)
      _ ≤ _ := Nat.le_self_pow (by norm_num) _
  have h_le_hyp_8136 : (B k' : ℝ) * (1 + Real.log (finrank ℚ F)) ^ E ≤ J := by
    have := (Nat.cast_le (α := ℝ)).2 h_sum_hyp_130
    calc (B k' : ℝ) * (1 + Real.log (finrank ℚ F)) ^ E
        ≤ (wittSubspaceDef_1022 B k : ℝ) * (1 + Real.log (finrank ℚ F)) ^ E :=
          mul_le_mul_of_nonneg_right this (by positivity)
      _ ≤ c.θ := hlt
      _ ≤ J := h_le_hyp_782
  have key : ∀ r : ℝ, 1 / 8 ≤ r → r ≤ k' / 4 → idealFinrankLogDef_2 n F ≤ r * t * J ∧ r * t ≤ 1 / 4 := by
    intro r h1 h2
    constructor
    · rw [mul_assoc, htJ]; have := mul_le_mul_of_nonneg_right h1 h_ne_zero_hyp_2022.le; linarith
    · rw [core_arithmetic_eq_lem_1284, mul_one_div, div_le_iff₀ (by linarith)]; linarith
  have h_step_hyp_40064 : ∀ r : ℕ, 1 ≤ r → r ≤ 250 * k ^ 4 → idealFinrankLogDef_2 n F ≤ r * t * J ∧ r * t ≤ 1 / 4 := by
    intro r h1 h2
    refine key r (by have : (1 : ℝ) ≤ r := by exact_mod_cast h1
                     linarith) ?_
    have : (r : ℝ) ≤ 250 * (k : ℝ) ^ 4 := by exact_mod_cast h2
    rw [h_le_hyp_1226]; linarith
  have h_lt_hyp_1738 : (k' : ℝ) / 4 * t = 1 / 4 := by rw [core_arithmetic_eq_lem_1284]; field_simp
  have hτ : ∀ l, idealFinrankLogDef_2 n F ≤ τ l * J ∧ τ l ≤ 1 / 4 := by
    have h_step_hyp_27294 : idealFinrankLogDef_2 n F ≤ 1 / 4 * J ∧ (1 / 4 : ℝ) ≤ 1 / 4 := by
      have := key (k' / 4) (by rw [h_le_hyp_1226]; linarith) le_rfl
      rwa [h_lt_hyp_1738] at this
    rintro ((l | i | y | ⟨f, ψ, b⟩) | i | f)
    · have h1 := (c.size.2.2 l).1
      have h2 := (c.size.2.2 l).2.1
      exact h_step_hyp_40064 (c.w l) h1 (by omega)
    · show idealFinrankLogDef_2 n F ≤ (if i = 1 then t else 1 / 4) * J ∧ (if i = 1 then t else 1 / 4) ≤ 1 / 4
      split_ifs
      · simpa using h_step_hyp_40064 1 le_rfl (by omega)
      · exact h_step_hyp_27294
    · exact h_step_hyp_27294
    · cases b
      · have h_step_hyp_48128 := h_step_hyp_4898 f
        exact h_step_hyp_40064 (10 * k ^ 3 - c.E - c.lam f + min (c.mu f ψ) (k ^ 2)) (by omega)
          (by have := Nat.min_le_right (c.mu f ψ) (k ^ 2); omega)
      · exact h_step_hyp_27294
    · show idealFinrankLogDef_2 n F ≤ (if i = 0 then t else if i = 3 then t / 2 else 1 / 4) * J ∧
        (if i = 0 then t else if i = 3 then t / 2 else 1 / 4) ≤ 1 / 4
      split_ifs
      · simpa using h_step_hyp_40064 1 le_rfl (by omega)
      · have := key (1 / 2) (by norm_num) (by rw [h_le_hyp_1226]; linarith)
        rwa [one_div_mul_eq_div] at this
      · exact h_step_hyp_27294
    · have h_step_hyp_48128 := h_step_hyp_4898 f
      exact h_step_hyp_40064 (13 * k ^ 4 + 10 * k ^ 3 - c.E - c.lam f) (by omega) (by omega)
  have coeff_ne_zero_of_val_lem := H.ne
  have h_ne_zero_hyp_1216 : MatrixLinearNs2340 ≠ 0 := by
    simp only [hMb]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero coeff_ne_zero_of_val_lem.2.2.1 coeff_ne_zero_of_val_lem.2.2.2) coeff_ne_zero_of_val_lem.2.1) ha₁) hM₁) hβ
  have h_step_hyp_53656 : ∀ y : 𝓞 F, y ≠ 0 → logNorm y ≤ logHeightFinrankDef_2 y := fun y hy => (h_step_hyp_54414 y y hy hy).2.1
  have h_le_hyp_14068 : logNorm H.U ≤ 14 * k ^ 3 * c.θ := (h_step_hyp_53656 _ coeff_ne_zero_of_val_lem.2.1).trans H.small.2.2.2.1
  have h_le_hyp_14750 : logNorm a₁ ≤ 2 * c.θ := (h_step_hyp_53656 _ ha₁).trans h_step_hyp_30382
  have h_mem_hyp_1966 : ∀ combinatoricsGraphDef_306 < 2, g combinatoricsGraphDef_306 ≤ k' ∧ IsMvpolyPolyLtPred22 combinatoricsGraphDef_306 ∣ MatrixLinearNs2340 ∧ logNorm (IsMvpolyPolyLtPred22 combinatoricsGraphDef_306) ≤ J / 4 ∧ 0 ≤ γ combinatoricsGraphDef_306 ∧
      γ combinatoricsGraphDef_306 + 1 / k' ≤ g combinatoricsGraphDef_306 * (logNorm (IsMvpolyPolyLtPred22 combinatoricsGraphDef_306) / J) := by
    intro combinatoricsGraphDef_306 h_step_hyp_38906
    have h_le_hyp_7954 : J = k' * c.θ := matrix_eq_zero_lem_168
    have h_eq_hyp_4966 : (1 : ℝ) / k' = c.θ / J := by rw [h_le_hyp_7954]; field_simp
    interval_cases combinatoricsGraphDef_306
    · simp only [g, IsMvpolyPolyLtPred22, γ, if_pos rfl]
      refine ⟨by omega, ⟨H.M * Θ * a₁ * M₁ * β, by rw [hMb]; ring⟩, ?_, by positivity, ?_⟩
      · rw [h_le_hyp_7954, h_le_hyp_1226]; linarith
      · have hp := H.place.2
        rw [← core_arithmetic_eq_lem_1284, ht, Nat.cast_one, one_mul]
        rw [show (((10 * k ^ 3 : ℕ) : ℝ) + 1) * (c.θ / J) + c.θ / J = (((10 * k ^ 3 : ℕ) : ℝ) + 2) * c.θ / J by ring]
        apply div_le_div_of_nonneg_right _ h_lt_hyp_1466.le
        push_cast at hp ⊢; linarith
    · simp only [g, IsMvpolyPolyLtPred22, γ, if_neg one_ne_zero]
      refine ⟨by omega, ⟨H.M * Θ * H.U * M₁ * β, by rw [hMb]; ring⟩, ?_, by positivity, ?_⟩
      · rw [h_le_hyp_7954, h_le_hyp_1226]; linarith
      · rw [h_eq_hyp_4966, ht]
        rw [show ((((13 * k ^ 4 + 10 * k ^ 3 : ℕ) : ℝ) + 1 + k + ((60 * k ^ 4 : ℕ) + k) / 2) * (c.θ / J) + c.θ / J)
          = ((((13 * k ^ 4 + 10 * k ^ 3 : ℕ) : ℝ) + 2 + k + ((60 * k ^ 4 : ℕ) + k) / 2) * c.θ) / J by ring]
        rw [show ((60 * k ^ 4 : ℕ) : ℝ) * (logNorm a₁ / J) = (((60 * k ^ 4 : ℕ) : ℝ) * logNorm a₁) / J by ring]
        apply div_le_div_of_nonneg_right _ h_lt_hyp_1466.le
        push_cast
        have := mul_le_mul_of_nonneg_left h_step_hyp_31596 (show (0 : ℝ) ≤ 60 * (k : ℝ) ^ 4 by positivity)
        linarith
  have h_le_hyp_14366 : logNorm MatrixLinearNs2340 ≤ k' * J := by
    have e1 := (h_step_hyp_54414 _ _ coeff_ne_zero_of_val_lem.2.2.1 coeff_ne_zero_of_val_lem.2.2.2).2.2.1
    have n1 := mul_ne_zero coeff_ne_zero_of_val_lem.2.2.1 coeff_ne_zero_of_val_lem.2.2.2
    have e2 := (h_step_hyp_54414 _ _ n1 coeff_ne_zero_of_val_lem.2.1).2.2.1
    have polynomial_rings_not_lem_24 := mul_ne_zero n1 coeff_ne_zero_of_val_lem.2.1
    have matrix_linear_eq_lem_9940 := (h_step_hyp_54414 _ _ polynomial_rings_not_lem_24 ha₁).2.2.1
    have convexMeasureDef_106 := mul_ne_zero polynomial_rings_not_lem_24 ha₁
    have matrix_linear_eq_lem_662 := (h_step_hyp_54414 _ _ convexMeasureDef_106 hM₁).2.2.1
    have polynomial_rings_le_lem_1608 := mul_ne_zero convexMeasureDef_106 hM₁
    have matrix_linear_eq_lem_8308 := (h_step_hyp_54414 _ _ polynomial_rings_le_lem_1608 hβ).2.2.1
    have mvpoly_poly_eq_lem_1986 := (h_step_hyp_53656 _ coeff_ne_zero_of_val_lem.2.2.1).trans H.small.2.2.1
    have polynomial_rings_eq_lem_4406 := H.small.2.2.2.2
    have polynomial_rings_exists_lem_690 := (h_step_hyp_53656 _ hM₁).trans h_step_hyp_9064
    have core_arithmetic_le_lem_4402 := (h_step_hyp_53656 _ hβ).trans h_le_hyp_7538
    rw [hMb, matrix_linear_eq_lem_8308, matrix_linear_eq_lem_662, matrix_linear_eq_lem_9940, e2, e1]
    have : (k' : ℝ) * J = 1000 * (k : ℝ) ^ 4 * (1000 * (k : ℝ) ^ 4 * c.θ) := by rw [matrix_eq_zero_lem_168, h_le_hyp_1226]
    rw [this]
    have hsum : logNorm H.M + logNorm Θ + logNorm H.U + logNorm a₁ + logNorm M₁ + logNorm β ≤
        1000 * (k : ℝ) ^ 4 * c.θ := by linarith
    refine hsum.trans ?_
    have h_deriv_hyp_28 : 0 ≤ 1000 * (k : ℝ) ^ 4 * c.θ := by positivity
    exact le_mul_of_one_le_left h_deriv_hyp_28 (by linarith)
  have h_eq_hyp_5490 := h_step_hyp_10860 F (MvpolyPolyAbsStruct14 ι Φ Ψ) ((κ ⊕ Unit ⊕ Φ × Ψ × Bool) ⊕ Bool ⊕ Φ × Ψ) 2 k' J h_card_hyp_100 h_step_hyp_8424 (by omega)
    (by omega) h_le_hyp_8136
  obtain ⟨q, hq, h_le_hyp_12064, hq'⟩ := h_eq_hyp_5490 pl IsMvpolyPolyLtPred22 g τ γ MatrixLinearNs2340 (by linarith) hτ h_mem_hyp_1966 h_ne_zero_hyp_1216 h_le_hyp_14366
  obtain ⟨hlq, h_step_hyp_36530⟩ := WittSubspaceNs890.log_le_lem_1062 k (B (wittSubspaceDef_548 k)) c.θ prop_fld_1940 h_le_hyp_8846 q hq.two_le h_le_hyp_12064
  have h_log_lt_hyp_62 : 0 < Real.log q := Real.log_pos (by exact_mod_cast hq.one_lt)
  set i : ℕ := ⌊c.θ / Real.log q⌋₊ with hi
  have h_le_hyp_134 : (i : ℝ) * Real.log q ≤ c.θ := by
    have := Nat.floor_le (div_nonneg h_ne_zero_hyp_2022.le h_log_lt_hyp_62.le)
    rw [← hi] at this
    exact (le_div_iff₀ h_log_lt_hyp_62).1 this
  have h_le_hyp_6762 : c.θ ≤ (i + 1) * Real.log q := by
    have := Nat.lt_floor_add_one (c.θ / Real.log q)
    rw [← hi] at this
    exact ((div_le_iff₀ h_log_lt_hyp_62).1 this.le)
  have matrix_linear_eq_zero_lem_1390 : 0 < i := Nat.floor_pos.2 ((one_le_div h_log_lt_hyp_62).2 hlq)
  obtain ⟨Y, e, h_step_hyp_62232, h_eq_hyp_98, ⟨h_step_hyp_10654, h_mem_hyp_2276⟩, h_step_hyp_18690, ⟨h_step_hyp_52078, h_dvd_hyp_70⟩, ⟨h_step_hyp_61644, h_step_hyp_35896⟩, h_step_hyp_21052, h_le_hyp_12136, h_step_hyp_41998⟩ :=
    zmodDef_48 q i hq.two_le h_le_hyp_134 h_le_hyp_6762 matrix_linear_eq_zero_lem_1390
  have matrix_linear_exists_lem_288 : ∀ l, SumStruct134 n (Y l) ∧ e l * Real.log q ≤ τ l * J ∧
      ((B k' : ℕ) : ℝ) * (logHeightFinrankDef_2 (Y l) - e l * Real.log q) ≤ J := by
    have h_sum_hyp_8 := WittSubspaceNs664.combinatorics_graph_le_lem_848 k (B k') c.θ (1 + Real.log (finrank ℚ F)) prop_fld_1940 core_arithmetic_eq_lem_3242 h_step_hyp_56518 q hq.two_le h_le_hyp_12064
    have h_step_hyp_48920 : ∀ l, e l * Real.log q ≤ 1 / 4 * J := fun l => by
      have := (h_le_hyp_12136 l).2.1
      have h_le_hyp_11654 : 0 ≤ (k : ℝ) ^ 4 * c.θ := by positivity
      rw [matrix_eq_zero_lem_168, h_le_hyp_1226]; linarith
    have h_step_hyp_42784 : ∀ (r : ℕ) l, e l = r * i → e l * Real.log q ≤ r * t * J := fun r l hr => by
      rw [hr, mul_assoc, htJ]; push_cast
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h_le_hyp_134 (by positivity)
    intro l
    obtain ⟨hf, h_le_hyp_4608, hlh⟩ := h_le_hyp_12136 l
    refine ⟨hf, ?_, ?_⟩
    · rcases l with ((l | i' | y | ⟨f, ψ, b⟩) | i' | f)
      · exact h_step_hyp_42784 (c.w l) _ (h_step_hyp_62232 l).2
      · show _ ≤ (if i' = 1 then t else 1 / 4) * J
        split_ifs with h1
        · subst h1; simpa using h_step_hyp_42784 1 _ (by rw [h_mem_hyp_2276, one_mul])
        · exact h_step_hyp_48920 _
      · exact h_step_hyp_48920 _
      · cases b
        · exact h_step_hyp_42784 _ _ (h_step_hyp_18690 f ψ)
        · exact h_step_hyp_48920 _
      · show _ ≤ (if i' = 0 then t else if i' = 3 then t / 2 else 1 / 4) * J
        split_ifs with h0 h3
        · subst h0; simpa using h_step_hyp_42784 1 _ (by rw [h_dvd_hyp_70, one_mul])
        · subst h3
          rw [h_step_hyp_35896]
          have h2 : ((i / 2 : ℕ) : ℝ) ≤ (i : ℝ) / 2 := Nat.cast_div_le
          have : t / 2 * J = c.θ / 2 := by rw [div_mul_eq_mul_div, htJ]
          rw [this]
          nlinarith
        · exact h_step_hyp_48920 _
      · exact h_step_hyp_42784 _ _ (h_step_hyp_21052 f).2
    · calc ((B k' : ℕ) : ℝ) * (logHeightFinrankDef_2 (Y l) - e l * Real.log q)
          ≤ (B k' : ℝ) * (20 * k ^ 4 * Real.log q + 2 * (1 + Real.log (finrank ℚ F))) :=
            mul_le_mul_of_nonneg_left hlh (by positivity)
        _ ≤ k' * c.θ := h_sum_hyp_8
  have h_step_hyp_30148 : ∀ r, ArtinGaloisNs60 k' (B k') J (mvpolyPolyAbsDef_10 c.ρ c.Λ c.μ c.use x j r) := by
    intro r
    have h_mem_hyp_3336 : ∀ i, WittSubspaceNs890.WittSubspaceDegreesNs4 (c.ρ i) (2 ^ k) := fun i m => by
      obtain ⟨D, hD⟩ := (c.rel i).1
      have := hD.2.1 m; push_cast; exact this
    have h_cont_hyp_170 : ∀ f, WittSubspaceNs890.WittSubspaceDegreesNs4 (c.Λ f) (2 ^ k) := fun f m => by
      have := (c.lead f).1.2.1 m; push_cast; exact this
    have h_step_hyp_6602 : ∀ f, ∀ ψ ∈ c.use f, WittSubspaceNs890.WittSubspaceDegreesNs4 (c.μ f ψ) (2 ^ k) := fun f ψ hψ m => by
      have := (c.term f ψ hψ).1.2.1 m; push_cast; exact this
    refine ⟨(WittSubspaceNs664.tot_deg_le_of_mvpoly_poly_lem_198 k j _ _ _ _ x (fun i => ?_) (fun f => (c.lead f).1.1)
      (fun f ψ hψ => (c.term f ψ hψ).1.1) r).trans (by omega), fun m => ?_⟩
    · obtain ⟨D, hD⟩ := (c.rel i).1; exact hD.1
    have hc := WittSubspaceNs664.card_prop_of_mvpoly_poly_lem_2 k j _ _ _ _ x h_mem_hyp_3336 h_cont_hyp_170 h_step_hyp_6602 r m
    have hA : 1 ≤ (2 * Fintype.card Φ + 3) * 2 ^ k := Nat.one_le_iff_ne_zero.2 (by positivity)
    have combinatorics_graph_ne_zero_lem_98 := WittSubspaceNs890.log_le_of_abs_lem_24 (by nlinarith) hc
    refine le_trans (mul_le_mul_of_nonneg_left combinatorics_graph_ne_zero_lem_98 (Nat.cast_nonneg _)) ?_
    apply WittSubspaceNs664.witt_subspace_le_lem_260 k (B k') c.θ (1 + Real.log (finrank ℚ F)) prop_fld_1940 core_arithmetic_eq_lem_3242 h_step_hyp_56518
    have core_arithmetic_exists_lem_828 : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
    have hA' : (1 : ℝ) ≤ ((2 * Fintype.card Φ + 3) * 2 ^ k : ℕ) := by exact_mod_cast hA
    push_cast
    rw [Real.log_mul (by positivity) (by positivity)]
    have e1 : Real.log ((2 * Fintype.card Φ + 3) * 2 ^ k) ≤ 4 * k := by
      refine le_trans (Real.log_le_log (by positivity) ?_) (WittSubspaceNs890.log_le_lem_448 k prop_fld_1940)
      push_cast
      have : (Fintype.card Φ : ℝ) ≤ k := by exact_mod_cast h_step_hyp_674
      have h2 : (0 : ℝ) < 2 ^ k := by positivity
      nlinarith
    have e2 : Real.log ((j : ℝ) + 3) ≤ 3 * (1 + Real.log (finrank ℚ F)) := by
      have hj' : (j : ℝ) ≤ 4 * finrank ℚ F := by exact_mod_cast hj
      have h_dvd_hyp_98 : Real.log ((j : ℝ) + 3) ≤ Real.log (8 * finrank ℚ F) :=
        Real.log_le_log (by positivity) (by linarith)
      rw [Real.log_mul (by norm_num) (by positivity), show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow] at h_dvd_hyp_98
      have h2 : Real.log 2 ≤ 1 := (Real.log_two_lt_d9).le.trans (by norm_num)
      have h_ne_zero_hyp_608 := Real.log_nonneg core_arithmetic_exists_lem_828
      push_cast at h_dvd_hyp_98
      linarith
    linarith
  obtain ⟨p, hp, σ, hpq, h_mem_hyp_2508, hkp, h_step_hyp_14332⟩ := hq' Y e (mvpolyPolyAbsDef_10 c.ρ c.Λ c.μ c.use x j) matrix_linear_exists_lem_288
    (fun r => ⟨h_step_hyp_30148 r, h_step_hyp_41998 r⟩) (fun combinatoricsGraphDef_306 h_step_hyp_38906 => by interval_cases combinatoricsGraphDef_306 <;> simp [pl, IsMvpolyPolyLtPred22, h_eq_hyp_98, h_step_hyp_52078])
  obtain ⟨sumDef_142, h_ideal_mem_hyp_54⟩ : ∃ sumDef_142 : WittSubspaceNs46 p, (q : WittSubspaceNs46 p) * sumDef_142 = 1 := by
    have coeff_ne_zero_of_val_lem : ((q : ℕ) : MatrixLinearNs370.AlgClosureLoc6 p) ≠ 0 := by
      rw [Ne, CharP.cast_eq_zero_iff (MatrixLinearNs370.AlgClosureLoc6 p) p q]
      intro hd
      exact hpq ((Nat.prime_dvd_prime_iff_eq hp.out hq).1 hd)
    have hu : IsUnit (q : WittSubspaceNs46 p) := WittVector.isUnit_of_coeff_zero_ne_zero _ (by
      have := map_natCast (WittVector.constantCoeff (p := p) (R := MatrixLinearNs370.AlgClosureLoc6 p)) q
      rw [show (q : WittSubspaceNs46 p).coeff 0 = WittVector.constantCoeff (q : WittSubspaceNs46 p) from rfl, this]
      exact coeff_ne_zero_of_val_lem)
    exact hu.exists_right_inv
  let z' : MvpolyPolyAbsStruct14 ι Φ Ψ → WittSubspaceNs46 p := fun l => sumDef_142 ^ e l * σ (Y l)
  have hz' : ∀ l, (q : WittSubspaceNs46 p) ^ e l * z' l = σ (Y l) := fun l => by
    simp only [z', ← mul_assoc, ← mul_pow, h_ideal_mem_hyp_54, one_pow, one_mul]
  have hK := h_step_hyp_14332 z' hz'
  obtain ⟨h, δ, infPlaceFinPlaceDiscrDef, hhom, hδ, hmem⟩ := sumDef_264 p (by
    have h4 : k ≤ k ^ 4 := Nat.le_self_pow (by norm_num) k
    have : wittSubspaceDef_548 k = 1000 * k ^ 4 := rfl
    omega)
  have hkk' : k + 3 ≤ k' := by
    have h4 : k ≤ k ^ 4 := Nat.le_self_pow (by norm_num) k
    have : wittSubspaceDef_548 k = 1000 * k ^ 4 := rfl
    omega
  obtain ⟨h_step_hyp_14296, h_step_hyp_32232⟩ := h_step_hyp_47012 F ι κ Φ Ψ p n k k' (10 * k ^ 3) (13 * k ^ 4 + 10 * k ^ 3) j c x pl g τ γ t h hn hkk' matrix_linear_exists_lem_1318
    (by simp [pl]) (by simp [g]) (by simp [γ]) (fun l => rfl) (by simp [τ])
    (fun f ψ => by
      have hle : (10 * k ^ 3 - c.E - c.lam f + min (c.mu f ψ) (k ^ 2)) + c.E + c.lam f ≤ 10 * k ^ 3 + c.mu f ψ := by
        have := h_step_hyp_4898 f; omega
      have hle' := (Nat.cast_le (α := ℝ)).2 hle
      push_cast at hle'
      show ((10 * k ^ 3 - c.E - c.lam f + min (c.mu f ψ) (k ^ 2) : ℕ) : ℝ) * t ≤ _
      exact mul_le_mul_of_nonneg_right (by push_cast at hle' ⊢; linarith) matrix_linear_exists_lem_1318)
    (fun f => by
      have hle : (13 * k ^ 4 + 10 * k ^ 3 - c.E - c.lam f) + c.lam f ≤ 13 * k ^ 4 + 10 * k ^ 3 := by
        have := h_step_hyp_4898 f; omega
      have hle' := (Nat.cast_le (α := ℝ)).2 hle
      push_cast at hle'
      show ((13 * k ^ 4 + 10 * k ^ 3 - c.E - c.lam f : ℕ) : ℝ) * t ≤ _
      exact mul_le_mul_of_nonneg_right (by push_cast at hle' ⊢; linarith) matrix_linear_exists_lem_1318)
    hmem
  let core_arithmetic_le_lem_2118 : Fin 6 → MvpolyPolyAbsStruct14 ι Φ Ψ :=
    ![.inl (.inl (x 0)), .inl (.inl (x 1)), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inl 3)]
  have h2 := h_step_hyp_1218 p n k (2 * k + 2) k' (60 * k ^ 4) j δ (MvpolyPolyAbsStruct14 ι Φ Ψ) _ core_arithmetic_le_lem_2118 (.inr (.inl false)) (.inr (.inl true))
    (mvpolyPolyAbsDef_10 c.ρ c.Λ c.μ c.use x j) pl g τ γ (omega c.Λ) ((((13 * k ^ 4 + 10 * k ^ 3 : ℕ) : ℝ) + 1) * t) h hn infPlaceFinPlaceDiscrDef hhom
    hδ (by
      have h4 : k ≤ k ^ 4 := Nat.le_self_pow (by norm_num) k
      have : wittSubspaceDef_548 k = 1000 * k ^ 4 := rfl
      omega) rfl rfl (by simp [pl, core_arithmetic_le_lem_2118]) (by simp [g]) h_step_hyp_14296 (by
      apply le_of_eq
      simp [τ, γ, core_arithmetic_le_lem_2118]
      ring) h_step_hyp_32232
  have h0 := hK _ h2
  rw [(h_step_hyp_46920 p n k' (MvpolyPolyAbsStruct14 ι Φ Ψ) _ (mvpolyPolyAbsDef_10 c.ρ c.Λ c.μ c.use x j) z' hn).1] at h0
  have hu : IsUnit (aeval z' (omega c.Λ * X (core_arithmetic_le_lem_2118 2) ^ k * X (core_arithmetic_le_lem_2118 5) ^ (60 * k ^ 4 + k))) := by
    have h_step_hyp_27348 : IsUnit sumDef_142 := ⟨⟨sumDef_142, q, by rw [mul_comm]; exact h_ideal_mem_hyp_54, h_ideal_mem_hyp_54⟩, rfl⟩
    have h_eq_hyp_9842 := h_mem_hyp_2508
    simp only [hMb, map_mul] at h_eq_hyp_9842
    have uβ := isUnit_of_mul_isUnit_right h_eq_hyp_9842
    have r1 := isUnit_of_mul_isUnit_left h_eq_hyp_9842
    have h_eq_hyp_148 := isUnit_of_mul_isUnit_right r1
    have r2 := isUnit_of_mul_isUnit_left r1
    have matrixLinearDef_96 := isUnit_of_mul_isUnit_right r2
    have matrix_linear_le_lem_238 := isUnit_of_mul_isUnit_left r2
    have matrix_linear_le_lem_1950 := isUnit_of_mul_isUnit_left matrix_linear_le_lem_238
    have IsArtinGaloisEventuallyPred10 := isUnit_of_mul_isUnit_left matrix_linear_le_lem_1950
    have h_eq_hyp_5070 := isUnit_of_mul_isUnit_right matrix_linear_le_lem_1950
    have h_abs_hyp_36 : ∀ f, z' (.inr (.inr f)) * aeval (z' ∘ Sum.inl ∘ Sum.inl) (c.Λ f) =
        sumDef_142 ^ ((13 * k ^ 4 + 10 * k ^ 3 - c.E) * i) * σ (β * (H.y f * aeval c.z (c.Λ f))) := by
      intro f
      have hcomp : (z' ∘ Sum.inl ∘ Sum.inl) = fun l => (sumDef_142 ^ i) ^ c.w l * σ (c.z l) := by
        funext l
        simp only [Function.comp, z', (h_step_hyp_62232 l).1, (h_step_hyp_62232 l).2, ← pow_mul, mul_comm i]
      rw [hcomp, WittSubspaceNs664.matrix_linear_eq_of_mvpoly_poly_lem_46 σ (c.lead f).1.2.2.1]
      simp only [z', (h_step_hyp_21052 f).1, (h_step_hyp_21052 f).2, map_mul]
      have h_step_hyp_48128 := h_step_hyp_4898 f
      have hsplit : (13 * k ^ 4 + 10 * k ^ 3 - c.E) * i = (13 * k ^ 4 + 10 * k ^ 3 - c.E - c.lam f) * i + i * c.lam f := by
        rw [mul_comm i, ← add_mul]; congr 1; omega
      rw [hsplit, pow_add, pow_mul sumDef_142 i]
      ring
    have h_step_hyp_61992 : aeval z' (omega c.Λ) =
        z' (.inl (.inr (.inl 1))) * (sumDef_142 ^ ((13 * k ^ 4 + 10 * k ^ 3 - c.E) * i) * σ (β * Θ)) := by
      simp only [omega, map_mul, map_sum, aeval_X, aeval_rename, h_abs_hyp_36]
      congr 1
      rw [← Finset.mul_sum]
      congr 1
      rw [map_sum, Finset.mul_sum]
      simp only [map_mul]
    rw [map_mul, map_mul, map_pow, map_pow, aeval_X, aeval_X, h_step_hyp_61992]
    refine ((IsUnit.mul ?_ (h_step_hyp_27348.pow _ |>.mul ?_)).mul ?_).mul ?_
    · exact (h_step_hyp_27348.pow _).mul (by rw [h_step_hyp_10654]; exact IsArtinGaloisEventuallyPred10)
    · rw [map_mul]; exact uβ.mul h_eq_hyp_5070
    · exact ((h_step_hyp_27348.pow _).mul (by show IsUnit (σ (Y (.inr (.inl 0)))); rw [h_step_hyp_52078]; exact matrixLinearDef_96)).pow _
    · exact ((h_step_hyp_27348.pow _).mul (by show IsUnit (σ (Y (.inr (.inl 3)))); rw [h_step_hyp_61644]; exact h_eq_hyp_148)).pow _
  have hc := (hu.map (WittVector.constantCoeff (p := p) (R := MatrixLinearNs370.AlgClosureLoc6 p))).ne_zero
  exact pow_ne_zero _ hc h0

end Arithmetic2.Flat
