import Proofs.Polynomial.PolyMatrixLinearMapLe4
import Proofs.MvPolynomial.MvpolyPolyMatrixLe26
import Proofs.Matrix.MatrixDetFinrank23

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.AuxNs5415
open aux_sym_6671 AuxNs4961 Matrix Metric aux_sym_2639 aux_sym_2639.aux_sym_4937
local notation "w250094" => (Polynomial.X : Polynomial ℕ)

theorem le_of_complex_norm_lem_3 {R a k c₁ c₂ : ℕ} (aux_sym_8675 : aux_sym_6058 R) (aux_sym_10256 : F.aux_sym_3740) {D : AuxStruct54} {C : D.AuxNs171} (c : aux_sym_298.AuxStruct68 D) (st : aux_sym_2926 (fun _ : True => aux_decl_567 c) k)
    (aux_sym_1945 : aux_sym_3268 (fun h : auxDef_3471 => aux_sym_3265 (D := D) h) c₁ c₂) (_ : c₁ ≤ R) (_ : c₂ ≤ R) (pr : auxDef_8541 D R) (aux_sym_9551 : aux_sym_3388.detComplexDerivDef_7 a R C)
    (aux_sym_3044 : auxDef_6426 ℂ a c.B) (aux_sym_3129 : ‖D.y₀‖ ≤ a) : ∃ k₁ ≤ A 30 R, 1 ≤ k₁ ∧ aux_sym_3402 C k k₁ R := by
  have : R ≤ R := le_rfl
  have aux_sym_7579 : (0 : ℝ) < R := Nat.cast_pos.2 (lt_of_lt_of_le (by decide) aux_sym_8675)
  obtain ⟨e, e1, he⟩ := aeval_eval_le_lem (((aux_sym_3095 * (R * (1 + R * (1 + aux_sym_3095))) ^ R + 1 + 3) ^ c₁ + 2) ^ c₂ +
    (aux_sym_3095 * (R * (1 + R * (1 + aux_sym_3095))) ^ R + 1 + 3) ^ c₁ + (1 + R * (1 + aux_sym_3095)) + R * (aux_sym_3095 + R))
  simp only [map_add, map_mul, map_pow, map_natCast, map_ofNat, map_one, Polynomial.aeval_X] at he
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_natCast, Polynomial.eval_X, Polynomial.eval_ofNat,
    Polynomial.eval_one, Nat.cast_id] at e1
  refine ⟨e + 1, AuxNs4961.ad aux_sym_8675 (e1.trans (by repeat' first | exact aux_sym_151 ‹_› | exact up ‹_› | exact aux_sym_2745 aux_sym_8675 (by decide) | with_reducible first | apply AuxNs4961.ad aux_sym_8675 | apply aux_sym_255 aux_sym_8675 | apply aux_sym_9569 aux_sym_8675 | apply aux_sym_3081 aux_sym_8675)) (aux_sym_2745 aux_sym_8675 (by decide)), e.succ_pos, fun y V B X aux_sym_7098 o d aux_sym_5471 aux_sym_6369 dp => ?_⟩
  replace he := (he X aux_sym_5471).trans (pow_le_pow_right₀ (by linarith) (e.le_add_right 1))
  generalize X ^ (e + 1) = Z at he ⊢
  obtain ⟨v, v2⟩ := ((aux_sym_10256 D V y o).2.1 B).1 d
  obtain ⟨K, v1, s0⟩ : ∃ K : ℕ, (∀ i j, |(v i j : ℝ)| ≤ K) ∧ K ≤ X * (R * (1 + R * (1 + X))) ^ R + 1 :=
    ⟨_, fun i j => (pr V y B v o v2 i j).trans (Nat.le_ceil _), (Nat.ceil_lt_add_one (mul_nonneg B.cast_nonneg aux_sym_3388.aux_lt_lem_489.le)).le.trans (by
      unfold aux_sym_3388.aux_sym_68; gcongr)⟩
  obtain ⟨n, t, t1, t2, aux_sym_9222, aux_sym_8421⟩ := aux_sym_1945 V y K o (aux_lem_3944 o d.1 (fun i j => by exact_mod_cast v1 i j) v2.2)
  generalize X * (R * (1 + R * (1 + X))) ^ R + 1 = P at s0 he
  have s1 : (((K + 3) ^ c₁ : ℕ) : ℝ) ≤ (P + 3) ^ c₁ := by push_cast; gcongr
  have s2 : ((((K + 3) ^ c₁ + 2) ^ c₂ : ℕ) : ℝ) ≤ ((P + 3) ^ c₁ + 2) ^ c₂ := by push_cast; gcongr
  generalize (K + 3) ^ c₁ = B₂ at s1 s2 t2
  generalize (B₂ + 2) ^ c₂ = Y at s2 t2
  have aux_sym_4813 : 0 ≤ R * (X + R) := mul_nonneg aux_sym_7579.le (by linarith)
  have aux_sym_2697 := norm_nonneg y
  have aux_sym_6329 : (0 : ℝ) ≤ B₂ := B₂.cast_nonneg
  have h_step_12797 : (0 : ℝ) ≤ Y := Y.cast_nonneg
  have h_step_5113 := Real.add_one_le_exp Z
  refine ⟨Y, by linarith, st _ _ V y _ Y n t (by linarith) o (by linarith) (by linarith) t1 (fun l => ⟨(t2 l).1, fun i =>
    le_trans (by exact_mod_cast (t2 l).2.1 i) (by linarith : (B₂ : ℝ) ≤ _), (t2 l).2.2⟩) aux_sym_9222 aux_sym_8421 fun g aux_sym_5026 hg => ?_⟩
  obtain ⟨i₀, I, -, -, aux_sym_1323, aux_sym_1492, aux_sym_4257⟩ := aux_sym_9551 c aux_sym_3044 _ ⟨aux_sym_10665.P.aux_sym_4150, aux_sym_3129⟩ g _ aux_sym_5026 rfl
  have r : (Real.exp Z)⁻¹ ≤ (aux_sym_3388.aux_sym_7311 C (g *ᵥ D.y₀) / R) ^ R := by
    rw [hg, ← Real.exp_neg]
    refine (Real.exp_le_exp.2 (by linarith : -Z ≤ R * (-X - R))).trans ((Real.exp_nat_mul _ _).trans_le
      (pow_le_pow_left₀ (Real.exp_pos _).le ?_ _))
    rw [Real.exp_sub]
    exact div_le_div₀ ((Real.exp_pos _).le.trans dp) dp aux_sym_7579 (by linarith [Real.add_one_le_exp (R : ℝ)])
  exact ⟨i₀, I, aux_sym_1323.mono (ball_subset_ball r), fun v m => (aux_sym_1492 v (ball_subset_ball r m)).2, r.trans aux_sym_4257⟩

theorem aux_lem_27832 {D : AuxStruct54} {R : ℕ} (s : aux_sym_2788 D R) : AuxNs4961.aux_sym_1601 D R :=
  ⟨s.2.1.1, fun i j k => Int.ofNat_le.1 ((Int.natCast_natAbs _).trans_le (s.2.1.2 i j k))⟩

theorem aux_lem_29878 (aux_sym_1524 : aux_sym_9078.F.auxDef_11238) (aux_sym_10256 : F.aux_sym_3740) (fr : AuxNs301.auxDef_595) (el : AuxNs301.auxDef_3471) (ke : AuxNs301.auxDef_3462) (pi : AuxNs301.auxDef_1770) (aux_sym_4847 : auxDef_2585)
    {F : ℕ → ℕ} {S : aux_sym_10109} (g : AuxStruct114 F)
    (nm : AuxNs3439 F S) (cn : aux_sym_3388.auxDef_10560 F) (ch : aux_sym_3388.auxDef_11976 F) (aux_sym_2891 : aux_sym_3388.auxDef_3535 F) (p0 : auxDef_6750 F) (aux_sym_2765 : aux_sym_3388.aux_sym_9774 F S) (aux_sym_9551 : aux_sym_3388.auxDef_9166 F S) :
    auxDef_6747 S (aux_sym_8270 F) := fun D R b s l => by
  have aux_sym_8675 := s.1
  have aux_sym_9054 := s.2.1.1
  have s' := aux_sym_3388.aux_lem_3922 g s
  obtain ⟨c, aux_sym_3044, -⟩ := (aux_sym_3388.AuxNs1431.at ch g s 0 1).1
  obtain ⟨k, aux_sym_5336, st⟩ := le_of_norm_lem_17 (s' 9).1 c (s' 9).2.1.1 ((aux_decl_57 c).trans (s' 9).2.1.1) (of_complex_lem_213 (s' 1) c aux_sym_3044 (aux_sym_3388.aux_le_lem_3118 g R))
    (aux_sym_3388.AuxNs1431.at cn g s 0 9).2 fun i j => (K.AuxNs366.aux_sym_1298 _ _ (aux_sym_3044 (i, j, ()))).1.trans (by
      exact_mod_cast (AuxNs4961.ad (s' 1).1 (j := 0) le_rfl (aux_sym_2745 (s' 1).1 (by decide))).trans (aux_sym_3388.aux_le_lem_3118 g R))
  obtain ⟨c₁, a1, h1⟩ := pi ke D _ (s' 2).1 (aux_lem_27832 (s' 2)) (aux_sym_3388.AuxNs1431.at p0 g s 0 2)
  obtain ⟨c₂, a2, h2⟩ := el D _ (s' 2).1 (aux_lem_27832 (s' 2)) ((aux_sym_4847 _ _ (s' 1).1 (le_trans (show _ ≤ A 9 R from by repeat' first | exact aux_sym_151 ‹_› | exact up ‹_› | exact aux_sym_2745 aux_sym_8675 (by decide) | with_reducible first | apply AuxNs4961.ad aux_sym_8675 | apply mu aux_sym_8675 | apply aux_sym_9569 aux_sym_8675 | apply aux_sym_3081 aux_sym_8675) (g.le R))).imp
    fun _ h => ⟨h.1.trans (aux_sym_3388.aux_le_lem_3118 g R), h.2⟩)
  obtain ⟨k₁, aux_sym_5555, aux_sym_3657, nd⟩ := le_of_complex_norm_lem_3 (s' 9).1 aux_sym_10256 c st (aux_lem_26665 h1 h2) (a1.trans (aux_sym_3388.aux_le_lem_3118 g R)) (a2.trans (aux_sym_3388.aux_le_lem_3118 g R))
    (aux_sym_3388.AuxNs1431.at (aux_lem_32602 g aux_sym_2891) g s 0 9) (aux_sym_3388.AuxNs1431.at aux_sym_9551 g s 1 9) aux_sym_3044 (aux_sym_3388.AuxNs1431.at aux_sym_2891 g s 0 1).2.1
  exact (le_of_det_lem_16 (s' 13).1 aux_sym_1524 (fun e => (fr e).2.1) (aux_sym_5336.trans (aux_sym_3388.aux_le_lem_3118 g R)) (aux_sym_5555.trans (aux_sym_3388.aux_le_lem_3118 g R)) aux_sym_3657 (s' 13).2.1.1
    ((aux_sym_9569 aux_sym_8675 (det_le_lem_20 aux_sym_8675 (aux_lem_27832 s)) (aux_sym_2745 aux_sym_8675 (by decide))).trans (aux_sym_3388.aux_le_lem_3118 g R (i := 0)))
    ((nm.nm D 3 R s ⟨three_pos, dvd_rfl, le_trans (by decide) aux_sym_8675⟩).r.trans (J.aux_lem_28344 g (a := 1) (by decide) R)) (aux_sym_3388.AuxNs1431.at aux_sym_2765 g s 0 9) nd).imp
      fun _ h => ⟨h.1.trans ((aux_sym_3388.aux_le_lem_3118 g R (k := 18)).trans (aux_sym_3388.aux_le_lem_3286 g l)), h.2⟩
end aux_sym_4729.AuxNs5415
