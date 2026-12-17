import Proofs.General.AuxLeLemmas211
import Proofs.Galois.GaloisIntermediateFieldDerivation9

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace aux_sym_6671.aux_sym_7188.H.X
open MvPolynomial W V K
open MvpolyPolyNs67 (aux_sym_924)
open aux_sym_9078.F (aux_sym_4014)
theorem aux_lem_32389 {aux_sym_6930 : ℕ} (aux_sym_8675 : aux_sym_4729.aux_sym_6058 aux_sym_6930) {e c₁ c₂ c₃ h_step_17870 : ℕ} {c₄ : ℝ} (_ : e ≤ aux_sym_6930) (_ : c₁ ≤ aux_sym_6930) (_ : c₂ ≤ aux_sym_6930) (_ : c₃ ≤ aux_sym_6930) (s : |c₄| ≤ aux_sym_6930) (_ : h_step_17870 ≤ aux_sym_6930) :
    aux_sym_4729.aux_sym_5247.aux_sym_5800 (aux_sym_4729.A 30 aux_sym_6930) fun x => aux_sym_5404 (aux_sym_8407 e ((x + 2) ^ c₁ + x)) (aux_sym_6691 c₂ c₃ h_step_17870 ((x + 2) ^ c₁ + x)) |c₄| ((x + 2) ^ c₁ + x) := by
  obtain ⟨Y, hy, e⟩ : ∃ Y, aux_sym_4729.aux_sym_5247.aux_sym_5800 (aux_sym_4729.A 3 aux_sym_6930) Y ∧ ∀ x, (x + 2) ^ c₁ + x = Y x := ⟨_, by
    show aux_sym_4729.aux_sym_5247.aux_sym_5800 _ fun x => (x + 2) ^ c₁ + x
    repeat' first | (with_reducible first | apply aux_sym_4729.aux_sym_5247.aux_decl_77 aux_sym_8675 | apply aux_sym_4729.aux_sym_5247.pm aux_sym_8675 | apply aux_sym_4729.aux_sym_5247.aux_sym_9569 aux_sym_8675 | exact aux_sym_4729.aux_sym_5247.aux_sym_9339 aux_sym_8675 | exact aux_sym_4729.aux_sym_5247.aux_decl_233 aux_sym_8675 | exact aux_sym_4729.aux_sym_5247.aux_decl_287 aux_sym_8675 | exact aux_sym_4729.aux_sym_5247.aux_sym_838 aux_sym_8675 | apply aux_sym_4729.aux_sym_5247.aux_sym_2030 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_3081 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.ad aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_255 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_9569 aux_sym_8675 | (apply aux_sym_4729.AuxNs4961.aux_sym_151; assumption) | assumption) | exact aux_sym_4729.AuxNs4961.aux_sym_2745 aux_sym_8675 (by decide), fun _ => rfl⟩
  simp only [e, aux_sym_8407, aux_sym_6691, aux_sym_5404]
  repeat' first | (with_reducible first | apply aux_sym_4729.aux_sym_5247.aux_decl_77 aux_sym_8675 | apply aux_sym_4729.aux_sym_5247.pm aux_sym_8675 | apply aux_sym_4729.aux_sym_5247.aux_sym_9569 aux_sym_8675 | exact aux_sym_4729.aux_sym_5247.aux_sym_9339 aux_sym_8675 | exact hy.mono (aux_sym_4729.AuxNs4961.aux_le_lem_8047 (by decide)) | exact aux_sym_4729.aux_sym_5247.aux_sym_297 aux_sym_8675 s | exact aux_sym_4729.aux_sym_5247.aux_decl_233 aux_sym_8675 | exact aux_sym_4729.aux_sym_5247.aux_decl_287 aux_sym_8675 | exact aux_sym_4729.aux_sym_5247.aux_sym_838 aux_sym_8675 | apply aux_sym_4729.aux_sym_5247.aux_sym_2030 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_3081 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.ad aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_255 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_9569 aux_sym_8675 | (apply aux_sym_4729.AuxNs4961.aux_sym_151; assumption) | assumption) | exact aux_sym_4729.AuxNs4961.aux_sym_2745 aux_sym_8675 (by decide)
end aux_sym_6671.aux_sym_7188.H.X
namespace aux_sym_6671.aux_sym_7188.H.X
open MvPolynomial W V K
open MvpolyPolyNs67 (aux_sym_924)
open aux_sym_9078.F (aux_sym_4014)
theorem aux_lem_21659 {aux_sym_6930 : ℕ} (aux_sym_8675 : aux_sym_4729.aux_sym_6058 aux_sym_6930) (aux_sym_2103 : complexDef_243) (aux_sym_3501 : derivationDef_32) {n : ℕ} (h0 : n ≤ aux_sym_6930) (cl : ∀ e ≤ n, ∃ c : ℝ, |c| ≤ aux_sym_6930 ∧ AuxNs2220 e c) (rk : ∃ c ≤ aux_sym_6930, aux_sym_9784 c)
    (aux_sym_638 : ∃ c ≤ aux_sym_6930, aux_sym_4729.aux_sym_5247.aux_sym_2926 (fun h : complexOptionDef_14 => h n) c) (pt : ∀ e ≤ n, ∃ c ≤ aux_sym_6930, AuxNs5672 e c) (aux_sym_4565 : ∃ c ≤ aux_sym_6930, aux_sym_4729.aux_sym_5247.aux_sym_2926 (fun h : H.auxDef_3254 => h n) c) :
    ∃ c ≤ aux_sym_4729.A 30 aux_sym_6930, aux_sym_4729.aux_sym_5247.aux_sym_2926 (fun h : auxDef_9567 => h n) c := by
  choose! c₃ s₃ pt using pt
  choose! c₄ s₄ cl using cl
  obtain ⟨h_step_17870, s₅, rk⟩ := rk
  obtain ⟨c₁, s₁, aux_sym_4565⟩ := aux_sym_4565
  obtain ⟨c₂, s₂, aux_sym_638⟩ := aux_sym_638
  replace rk := fun D => rk D
  replace aux_sym_4565 := fun D => aux_sym_4565 D
  replace aux_sym_638 := fun D => aux_sym_638 D
  obtain ⟨c, s₀, hc⟩ : ∃ c ≤ aux_sym_4729.A 30 aux_sym_6930, ∀ e ≤ n, c₁ ≤ c ∧ ∀ x : ℝ, x ≥ 0 → |aux_sym_5404 (aux_sym_8407 e ((x + 2) ^ c₁ + x)) (aux_sym_6691 c₂ (c₃ e) h_step_17870 ((x + 2) ^ c₁ + x)) |c₄ e|
      ((x + 2) ^ c₁ + x)| ≤ (x + 2) ^ c := ⟨_, le_rfl, fun e l => ⟨aux_sym_4729.AuxNs4961.aux_sym_151 s₁, aux_lem_32389 aux_sym_8675 (l.trans h0) s₁ s₂ (s₃ e l) (s₄ e l) s₅⟩⟩
  refine ⟨c, s₀, fun D D' r r' M M' w w' z z' Δ β β' lam h_step_53604 B L ν hn hn' hM hM' aux_sym_9577 h_step_43083 h_step_5294 E E' la la' => ?_⟩
  have en : aux_decl_190 D ≤ n := ((Nat.div_le_self _ _).trans (Matrix.rank_le_width _)).trans hn
  clear s₀ s₁ s₂ s₃ s₄ s₅ h0 aux_sym_8675
  obtain ⟨h1, h2⟩ := hc (aux_decl_190 D) (((Nat.div_le_self _ _).trans (Matrix.rank_le_width _)).trans hn)
  obtain ⟨Q, A, q, d, l⟩ := aux_sym_4565 D r M w z Δ hn hM E β lam B aux_sym_9577 (aux_sym_1290 la (Nat.pow_le_pow_right (by omega) h1))
  obtain ⟨Q', A', q', d', l'⟩ := aux_sym_4565 D' r' M' w' z' Δ hn' hM' E' β' h_step_53604 B aux_sym_9577 (aux_sym_1290 la' (Nat.pow_le_pow_right (by omega) h1))
  obtain ⟨cd, k⟩ := ex aux_sym_2103 la.1
  obtain ⟨h_step_32550, k'⟩ := ex aux_sym_2103 la'.1
  have p0 : 0 ≤ Real.log (L * ν) := by exact_mod_cast Real.log_natCast_nonneg (L * ν)
  have p1 : ((L * ν : ℕ) : ℝ) = Real.exp (Real.log (L * ν)) := by rw [Real.exp_log (by positivity), Nat.cast_mul]
  generalize Real.log (L * ν) = u at *
  have aux_sym_1531 : (0 : ℝ) ≤ Δ := Δ.cast_nonneg
  have p2 : (Δ + B + 2) ^ c₁ ≤ (Δ + B + u + 2) ^ c₁ := pow_le_pow_left₀ (by positivity) (by linarith) _
  have aux_sym_838 : 0 ≤ (Δ + B + 2) ^ c₁ := by positivity
  replace h2 := (le_abs_self _).trans (h2 (Δ + B + u) (by positivity))
  generalize (Δ + B + 2) ^ c₁ = B₁ at *
  obtain ⟨aux_sym_2778, y2, h_step_28263⟩ : B₁ ≤ (Δ + B + u + 2) ^ c₁ + (Δ + B + u) ∧ Δ ≤ (Δ + B + u + 2) ^ c₁ + (Δ + B + u) ∧
    u ≤ (Δ + B + u + 2) ^ c₁ + (Δ + B + u) := ⟨by linarith, by linarith, by linarith⟩
  generalize (Δ + B + u + 2) ^ c₁ + (Δ + B + u) = Y at *
  have aux_sym_9215 : ∀ {a : ℕ}, a ≤ Δ → (a : ℝ) ≤ Y := fun h => (Nat.cast_le.2 h).trans y2
  have h_step_20990 : aux_sym_2118 Y (L * ν) := ⟨p0.trans h_step_28263, p1.trans_le (Real.exp_le_exp.2 h_step_28263)⟩
  have h_step_31393 : ((Q + Q' : ℕ) : ℝ) ≤ Y + Y := (Nat.cast_add _ _).trans_le (add_le_add (l.d0.2.2.trans aux_sym_2778) (l'.d0.2.2.trans aux_sym_2778))
  have aux_sym_9856 := aux_sym_9215 (le_self_add.trans E.pos.2.2.2.2)
  have h_step_17866 := aux_sym_9215 (le_self_add.trans E'.pos.2.2.2.2)
  have h_step_34923 : ∀ a : ℕ, ((a * w : ℕ) : ℝ) ≤ a * Y := fun a => (Nat.cast_mul _ _).trans_le (mul_le_mul_of_nonneg_left aux_sym_9856 a.cast_nonneg)
  have x1 : aux_sym_2118 (aux_sym_8407 (aux_decl_190 D) Y) _ := ((h_step_20990.le (Nat.le_mul_of_pos_left ν h_step_43083)).mul ((aux_sym_2118.aux_sym_111 h_step_31393).pow ((Nat.cast_succ r').trans_le
    (add_le_add_left (aux_sym_9215 (le_add_self.trans E'.pos.2.2.2.2)) 1)))).pow (h_step_34923 _)
  have aux_sym_9368 : aux_sym_2118 (aux_sym_6691 c₂ (c₃ (aux_decl_190 D)) h_step_17870 Y) _ := ((aux_sym_2118.aux_decl_157 h_step_31393).add (((((aux_sym_2118.aux_decl_157 y2).add ((aux_sym_2118.aux_decl_157 (aux_sym_9215 hM')).mul ((aux_sym_2118.aux_decl_157 (aux_sym_9215 hM)).mul
    (h_step_20990.le (Nat.le_mul_of_pos_right L h_step_5294))))).add (.aux_decl_157 aux_sym_9856)).aux_sym_105.pow le_rfl).aux_sym_105.pow le_rfl)).aux_sym_105.pow (h_step_34923 _)
  have aux_sym_7014 := x1.1
  have aux_sym_619 := aux_sym_9368.1
  have aux_sym_2634 := h_step_20990.1
  have aux_sym_6603 := abs_nonneg (c₄ (aux_decl_190 D))
  refine ⟨_, ?_, aux_sym_3091.mono (aux_sym_3091.mul (aux_sym_3091.pow (aux_sym_3091.mul x1.aux_decl_106 l.d0.2.1) w') (aux_sym_3091.pow l'.d0.2.1 w)) (.trans ?_ h2), fun π J T co i =>
    aux_lem_11839 (aux_lem_15705 aux_sym_3501 k k' E E' (pt _ en) (cl _ en) rk l l' (dvd_mul_left _ M') (Nat.pow_pos (Nat.succ_pos _)) (fun a y f v _ e => e ▸
      (aux_sym_638 D' r' M' w' z' Δ hn' hM' E' A' _ w a y l'.lin.1 (Nat.mul_pos E'.pos.2.1 (Nat.mul_pos E.pos.2.1 h_step_43083)) (dvd_mul_right _ _) f v).2.2)
      rfl x1 aux_sym_9368 T co i) (.trans ?_ h2)⟩
  · exact mul_ne_zero (pow_ne_zero _ (mul_ne_zero (Nat.cast_ne_zero.2 (Nat.pow_pos (Nat.mul_pos h_step_5294 (Nat.pow_pos (Nat.factorial_pos _)))).ne')
      l.d0.1)) (pow_ne_zero _ l'.d0.1)
  · exact (add_le_add (mul_le_mul h_step_17866 (by linarith) (by linarith) aux_sym_2634) (mul_le_mul aux_sym_9856 aux_sym_2778 aux_sym_838 aux_sym_2634)).trans
      ((le_add_of_nonneg_right (mul_nonneg aux_sym_6603 aux_sym_2634)).trans (le_add_of_nonneg_right (mul_nonneg aux_sym_2634 aux_sym_2634)))
  · exact add_le_add (add_le_add (add_le_add (mul_le_mul h_step_17866 (by linarith) (by linarith) aux_sym_2634) (mul_le_mul aux_sym_9856 aux_sym_2778 aux_sym_838 aux_sym_2634))
      (mul_le_mul (le_abs_self _) aux_sym_9856 w.cast_nonneg aux_sym_6603)) (mul_le_mul aux_sym_9856 aux_sym_2778 aux_sym_838 aux_sym_2634)
end aux_sym_6671.aux_sym_7188.H.X
