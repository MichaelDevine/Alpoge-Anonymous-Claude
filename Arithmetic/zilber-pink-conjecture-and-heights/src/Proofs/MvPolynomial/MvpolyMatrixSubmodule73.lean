import Proofs.MvPolynomial.MvpolyMatrixDet218
import Proofs.MvPolynomial.MvpolyPolyMatrix226

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_10278.AuxNs3009.H
export aux_sym_6671.aux_sym_7303 (aux_sym_1830 AuxNs173 finrankSubmoduleComplexDef_6 AuxNs188 aux_sym_10453 auxDef_3761 auxDef_502 traceSubmoduleDef auxDef_388 submoduleRingHomComplexDef_3 aux_sym_9070 AuxNs223 AuxNs2654 complexDef_293 auxDef_12252 auxDef_8730 auxDef_6616 AuxStruct302 auxDef_1129 detDef_6 auxDef_12462 linIndepComplexDef_14)
open MvPolynomial Matrix W W.AuxNs3346 aux_sym_7188.A Filter Topology
variable {A κ : Type} [Fintype κ] {Y : Set A} {z : A → κ → ℂ} {σ τ : Type} {d : ℕ}

theorem aux_sym_1439 [Fintype τ] [DecidableEq τ] (M : Option τ × κ → ℕ) (D : ℕ) (hM : ∀ i, M i ≤ D) (w : aux_sym_10920 (Option τ) d → ℂ) {B : ℝ}
    (hw : ∀ μ, aux_sym_1830 B (w μ)) (ν : κ →₀ ℕ) : aux_sym_1830 (Fintype.card (aux_sym_10920 (Option τ) d) + (d + d * (Fintype.card κ * D)) + B)
      ((aeval (L (M ·)) (pderiv none (G w))).coeff ν) := by
  choose c c1 c2 using fun μ : aux_sym_10920 _ d => mvpoly_card_le_of_option_lem_2 M D hM μ ν
  obtain ⟨φ, hφ⟩ : ∃ φ : MvPolynomial (Option τ) ℂ →ₗ[ℂ] ℂ, ∀ F, φ F = (aeval (L (M ·)) (pderiv none F)).coeff ν :=
    ⟨lcoeff ℂ ν ∘ₗ (aeval (L (M ·))).toLinearMap ∘ₗ (pderiv none).toLinearMap, fun _ => rfl⟩
  have ex : ∀ x : ℝ, x ≤ Real.exp x := fun x => by linarith [Real.add_one_le_exp x]
  have := aux_sym_7303.P.aux_sym_378 (B' := Fintype.card (aux_sym_10920 (Option τ) d) + (d + d * (Fintype.card κ * D))) Finset.univ (fun μ => c μ) w
    (fun μ _ => hw μ) ((Finset.sum_le_card_nsmul _ _ (d * (Fintype.card κ * D + 1) ^ d : ℝ) fun μ _ => by
      rw [Int.cast_natCast, Nat.abs_cast]; exact_mod_cast c1 μ).trans (by
      rw [Finset.card_univ, nsmul_eq_mul, Real.exp_add, Real.exp_add, Real.exp_nat_mul]
      gcongr
      exacts [ex _, ex _, Real.add_one_le_exp _]))
  rw [← hφ, eq_of_mvpoly_linear_map_lem_2]
  simpa only [hφ, c2, Int.cast_natCast, dotProduct] using this
theorem aux_sym_8430 [Fintype τ] [DecidableEq τ] {e Δ Q N : ℕ} {B : ℝ} (h : aux_sym_10453 Y 1 z e Δ Q B) (hB : 0 ≤ B) (hQ : d ≤ Q) (M : Option τ × κ → ℕ)
    (D : ℕ) (hM : ∀ i, M i ≤ D) (hN : Fintype.card (aux_sym_10920 (Option τ) d) = N) (v : aux_sym_10920 _ d → ℂ) (aux_sym_6589 : aux_sym_3505 Y z (M ·) (G v))
    (φ : _ →ₗ[ℂ] ℂ) (h0 : φ (G v) ≠ 0) : ∃ v : aux_sym_10920 _ d → ℂ, aux_sym_3505 Y z (M ·) (G v) ∧ φ (G v) ≠ 0 ∧ ∀ ν,
      aux_sym_1830 (N + (d + d * (Fintype.card κ * D)) + N * (d * (Fintype.card κ * D + B) + N)) ((aeval (L (M ·)) (pderiv none (G v))).coeff ν) := by
  obtain ⟨S, sY, s1, s2⟩ := h.aux_sym_8060
  choose! l aux_sym_7933 l1 using s1
  have ex : ∀ x : ℝ, x ≤ Real.exp x := fun x => by linarith [Real.add_one_le_exp x]
  have zc : ∀ y ∈ S, l y • z y ∈ aux_sym_1100 Y 1 z := fun y hy P hP => hP _ ⟨y, sY hy, l y, by simp [_root_.funext_iff]⟩
  have sp := aux_sym_7303.P.aux_sym_6646 S _ (fun y (μ : aux_sym_10920 _ d) => eval (aux_decl_188 (M ·) (l y • z y)) (aux_sym_1403 μ)) (d * (Fintype.card κ * D + B)) N
    (by positivity) (fun y μ => by
      rw [aux_sym_1403, eval_monomial, one_mul, Finsupp.prod_pow]
      refine aux_sym_7303.P.mono (aux_sym_7303.P.aux_decl_100 _ _ (fun o => μ.1 o * (Fintype.card κ * D + B)) fun o _ => aux_sym_7303.P.pow ?_ _) ?_
      · simpa [aux_decl_188] using aux_sym_7303.P.aux_sym_378 Finset.univ (fun i => M (o, i)) _ (fun i _ => l1 y y.2 i) (le_trans (by
          simpa using Finset.sum_le_card_nsmul Finset.univ (fun i => (M (o, i) : ℝ)) D fun i _ => Nat.cast_le.2 (hM _))
          (ex (Fintype.card κ * D)))
      · rw [← Finset.sum_mul, ← Nat.cast_sum, sum_eq_lem_648])
    ((Submodule.finrank_le _).trans (by simpa using hN.le)) v fun y => (eval_eq_of_complex_lem_8 _ v).symm.trans (aux_sym_6589 _ (zc y y.2))
  rw [eq_of_mvpoly_linear_map_lem_2] at h0
  obtain ⟨w, ⟨aux_sym_3055, aux_sym_2416⟩, aux_sym_6643⟩ := aux_sym_357 sp h0
  rw [← eq_of_mvpoly_linear_map_lem_2] at aux_sym_6643
  refine ⟨w, aux_iff_lem_1993.1 ((eval_iff_of_mvpoly_complex_lem_4 (aeval_of_mvpoly_complex_lem_5 _ (of_complex_lem_204 w))).2 (s2 d hQ _ (aeval_of_mvpoly_complex_lem_5 _ (of_complex_lem_204 w)) fun y hy => ?_)), aux_sym_6643, fun ν => ?_⟩
  · have := (eval_eq_of_complex_lem_8 _ w).trans (aux_sym_3055 ⟨y, hy⟩)
    rw [eq_of_complex_lem_498, aux_eq_lem_10476 (of_complex_lem_204 w)] at this
    rw [aeval_eval_eq_of_mvpoly_lem_8]
    exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ (aux_sym_7933 y hy))
  · have := aux_sym_1439 M D hM w aux_sym_2416 ν
    rwa [hN] at this
theorem aux_sym_8622 : auxDef_12252 := by
  classical
  refine fun e => ⟨((e + 1) ^ (e + 1) + 1) * (e + 2) * 9, fun A κ _ Y z Δ B hB h hs => ?_⟩
  generalize hE : (e + 1) ^ (e + 1) = E at h ⊢
  obtain ⟨d, hδ⟩ : ∃ d, (e + 1) * (Δ * (e + 1) ^ e) = d := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N, Fintype.card (aux_sym_10920 (Option (Fin (e + 1))) d) = N := ⟨_, rfl⟩
  have d1 : d + 1 ≤ (Δ + 2) ^ (E + 1) := by
    have : E < (Δ + 2) ^ E := Nat.lt_pow_self (by omega)
    rw [← hδ, mul_left_comm, ← pow_succ', hE, pow_succ]
    nlinarith
  have d2 : ∀ j ≤ e + 2, (d + 1) ^ j ≤ (Δ + 2) ^ ((E + 1) * (e + 2)) := fun j hj =>
    (Nat.pow_le_pow_right (by omega) hj).trans (by rw [pow_mul]; exact Nat.pow_le_pow_left d1 _)
  have d3 := (hN ▸ card_le_lem_83 _ d).trans (d2 _ (by simp))
  have aux_sym_5663 := d2 1 (by omega)
  have aux_sym_6133 := (Nat.pow_le_pow_left (by omega : d - 1 + 1 ≤ d + 1) e).trans (d2 e (by omega))
  have aux_sym_7310 : Δ + 2 ≤ (Δ + 2) ^ ((E + 1) * (e + 2)) := Nat.le_self_pow (by positivity) _
  have c0 : (0 : ℝ) ≤ Fintype.card κ := Nat.cast_nonneg _
  have aux_sym_1531 : (0 : ℝ) ≤ Δ := Nat.cast_nonneg _
  have aux_sym_3055 : (Δ + Fintype.card κ + B + 2 : ℝ) ≤ (Δ + Fintype.card κ + B + 2) ^ ((E + 1) * (e + 2)) :=
    le_self_pow₀ (by linarith) (by positivity)
  have aux_sym_2416 : (((Δ + 2) ^ ((E + 1) * (e + 2)) : ℕ) : ℝ) ≤ (Δ + Fintype.card κ + B + 2) ^ ((E + 1) * (e + 2)) := by
    push_cast
    exact pow_le_pow_left₀ (by positivity) (by linarith) _
  rw [pow_mul] at h
  rw [pow_mul, pow_mul (_ : ℝ)]
  generalize (Δ + 2) ^ ((E + 1) * (e + 2)) = U at *
  generalize (Δ + Fintype.card κ + B + 2 : ℝ) ^ ((E + 1) * (e + 2)) = W at *
  have aux_sym_10939 : U + U * U ≤ U ^ 9 := le_trans (by nlinarith [Nat.mul_le_mul_right (U * U) (show 2 ≤ U by omega)])
    (Nat.pow_le_pow_right (by omega) (by omega : 3 ≤ 9))
  rw [pow_one] at aux_sym_5663
  have hW := aux_sym_373 N d _ B W (Nat.cast_nonneg _) (Nat.cast_nonneg _) c0 hB (le_trans (Nat.cast_le.2 d3) aux_sym_2416)
    (le_trans (Nat.cast_le.2 (by omega : d ≤ U)) aux_sym_2416) (by linarith) (by linarith) (by linarith)
  choose 𝒟 e1 e2 using fun y : Y => show ∃ 𝒟 : MvPolynomial κ ℂ, eval (z y) 𝒟 ≠ 0 ∧ 𝒟.IsHomogeneous (d - 1) ∧
      (∀ μ, aux_sym_1830 (W ^ 9) (𝒟.coeff μ)) ∧ ∀ k f i (P Q : MvPolynomial κ ℂ), Int Y Set.univ k f z → P.IsHomogeneous (i + k) →
      Q.IsHomogeneous i → (∃ y ∈ Y, eval (z y) Q ≠ 0) → (∀ y ∈ Y, f y * eval (z y) Q = eval (z y) P) → ∃ R : MvPolynomial κ ℂ,
      R.IsHomogeneous (d - 1 + k) ∧ ∀ y ∈ Y, eval (z y) Q ≠ 0 → f y * eval (z y) 𝒟 = eval (z y) R by
    obtain ⟨Φ, p1, p2, aux_sym_838, aux_sym_2364, aux_sym_7726⟩ := hs y y.2
    have : IsDomain (aux_sym_7723 Y 1 z) := aux_lem_17630 h.aux_sym_4779 ⟨y, y.2⟩
    rw [← mvpoly_complex_eq_zero_lem_5, ← p2] at aux_sym_7726
    obtain ⟨M, m1, aux_sym_1112, aux_sym_9946, aux_sym_3185, v, aux_sym_8362, aux_sym_4723⟩ := aux_sym_216 h.deg p1 aux_sym_2364 aux_sym_7726 (p2 ▸ aux_sym_838) (fun P hP => hP _ ⟨y, y.2, 1, by simp [p2]⟩) hδ hN
    obtain ⟨w, t1, t2, aux_sym_9222⟩ := aux_sym_8430 h hB (by omega) M _ m1 hN v aux_sym_8362 _ aux_sym_4723
    exact ⟨_, by rw [aeval_eval_eq_of_mvpoly_lem_8, ← p2, ← aux_eq_lem_9860]; exact t2, aeval_of_mvpoly_complex_lem_5 _ (of_complex_lem_204 w).pderiv, fun μ => aux_sym_7303.P.mono (aux_sym_9222 μ) (by push_cast; exact hW),
      mvpoly_complex_ne_zero_of_option_lem_4 aux_sym_1112 aux_sym_9946 aux_sym_3185 (of_complex_lem_204 w) t1⟩
  obtain ⟨m, m1, I, ⟨J, aux_sym_7167⟩, aux_sym_4350⟩ := complex_sum_ne_zero_of_lin_indep_lem (fun y q : Y => eval (z y) (𝒟 q)) (Δ * (d - 1 + 1) ^ e) fun r J aux_sym_5952 =>
    h.deg (d - 1) r (fun i => 𝒟 (J i)) (fun i => (e2 (J i)).1) aux_sym_5952
  refine ⟨d - 1, m, 𝒟 ∘ J, le_trans (add_le_add (by omega) (m1.trans (Nat.mul_le_mul (by omega) aux_sym_6133))) aux_sym_10939, fun y hy => ?_,
    fun j => e2 (J j)⟩
  obtain ⟨c, hc⟩ := aux_sym_4350 J aux_sym_7167 ⟨y, hy⟩
  obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero ((hc ⟨y, hy⟩).symm.trans_ne (e1 ⟨y, hy⟩))
  exact ⟨j, right_ne_zero_of_mul hj⟩

end aux_sym_6671.aux_sym_10278.AuxNs3009.H
