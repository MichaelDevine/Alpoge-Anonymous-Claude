import Proofs.General.AuxLeLemmas211
import Proofs.MvPolynomial.MvpolyMatrixDetEq82

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace aux_sym_6671.aux_sym_7188.H.aux_sym_7296
open MvPolynomial W V K Matrix AuxNs1994
open MvpolyPolyNs67 (aux_sym_924 aux_lem_9000)
open AuxNs3346 (aux_lem_33095)
open aux_sym_9078.F (aux_sym_4014)
theorem aux_lem_27910 {aux_sym_6930 : ℕ} (aux_sym_8675 : aux_sym_4729.aux_sym_6058 aux_sym_6930) {e a b c : ℕ} (_ : e ≤ aux_sym_6930) (_ : a ≤ aux_sym_6930) (_ : b ≤ aux_sym_6930) (_ : c ≤ aux_sym_6930) : aux_sym_4729.aux_sym_5247.aux_sym_5800 (aux_sym_4729.A 20 aux_sym_6930) fun x => aux_sym_3597 e a b c x := by
  simp only [aux_sym_3597, aux_sym_5404, aux_sym_154]
  repeat' first | (with_reducible first | apply aux_sym_4729.aux_sym_5247.aux_decl_77 aux_sym_8675 | apply aux_sym_4729.aux_sym_5247.pm aux_sym_8675 | apply aux_sym_4729.aux_sym_5247.aux_sym_9569 aux_sym_8675 | exact aux_sym_4729.aux_sym_5247.aux_sym_9339 aux_sym_8675 | exact aux_sym_4729.aux_sym_5247.aux_decl_233 aux_sym_8675 | exact aux_sym_4729.aux_sym_5247.aux_decl_287 aux_sym_8675 | exact aux_sym_4729.aux_sym_5247.aux_sym_838 aux_sym_8675 | apply aux_sym_4729.aux_sym_5247.aux_sym_2030 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_3081 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.ad aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_255 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_9569 aux_sym_8675 | (apply aux_sym_4729.AuxNs4961.aux_sym_151; assumption) | assumption) | exact aux_sym_4729.AuxNs4961.aux_sym_2745 aux_sym_8675 (by decide)
theorem aux_lem_32919 {aux_sym_6930 : ℕ} (aux_sym_8675 : aux_sym_4729.aux_sym_6058 aux_sym_6930) {a b : ℕ} (_ : a ≤ aux_sym_6930) (_ : b ≤ aux_sym_4729.A 20 aux_sym_6930) : aux_sym_4729.aux_sym_5247.aux_sym_5800 (aux_sym_4729.A 21 aux_sym_6930) fun x => ((x + 3) ^ a + 1 + x + 2) ^ b := by
  repeat' first | (with_reducible first | apply aux_sym_4729.aux_sym_5247.aux_decl_77 aux_sym_8675 | apply aux_sym_4729.aux_sym_5247.pm aux_sym_8675 | apply aux_sym_4729.aux_sym_5247.aux_sym_9569 aux_sym_8675 | exact aux_sym_4729.aux_sym_5247.aux_sym_9339 aux_sym_8675 | exact aux_sym_4729.aux_sym_5247.aux_decl_233 aux_sym_8675 | exact aux_sym_4729.aux_sym_5247.aux_decl_287 aux_sym_8675 | exact aux_sym_4729.aux_sym_5247.aux_sym_838 aux_sym_8675 | apply aux_sym_4729.aux_sym_5247.aux_sym_2030 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_3081 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.ad aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_255 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_9569 aux_sym_8675 | (apply aux_sym_4729.AuxNs4961.aux_sym_151; assumption) | assumption) | exact aux_sym_4729.AuxNs4961.aux_sym_2745 aux_sym_8675 (by decide)
end aux_sym_6671.aux_sym_7188.H.aux_sym_7296
namespace aux_sym_6671.aux_sym_7188.H.aux_sym_7296
open MvPolynomial W V K Matrix AuxNs1994
open MvpolyPolyNs67 (aux_sym_924 aux_lem_9000)
open AuxNs3346 (aux_lem_33095)
open aux_sym_9078.F (aux_sym_4014)
set_option maxHeartbeats 800000 in
theorem aux_le_lem_4563 {aux_sym_6930 : ℕ} (aux_sym_8675 : aux_sym_4729.aux_sym_6058 aux_sym_6930) (bs : auxDef_369) (aux_sym_1028 : complexDef_243) (pr : aux_sym_10278.compactDef_4) (aux_sym_9054 : mvpolyIdealComplexDef_3) (aux_sym_5420 : complexNormDef_34) {n : ℕ} (h0 : n ≤ aux_sym_6930)
    (aux_sym_8248 : ∀ e ≤ n, ∃ c ≤ aux_sym_6930, aux_sym_4729.aux_sym_5247.aux_sym_2926 (fun h : mvpolyComplexDerivDef_5 => h e) c) (ch : ∃ c ≤ aux_sym_6930, aux_sym_4729.aux_sym_5247.aux_sym_2926 (fun h : aux_sym_7188.auxDef_11963 => h n) c)
    (aux_sym_8801 : ∃ c ≤ aux_sym_6930, aux_sym_4729.aux_sym_5247.aux_sym_2926 (fun h : complexOptionDef_14 => h n) c) (aux_sym_6360 : ∀ e ≤ n, ∃ c ≤ aux_sym_6930, aux_sym_4729.aux_sym_5247.aux_sym_2926 (fun h : auxDef_1208 => h e (e + 2)) c) :
    ∃ c ≤ aux_sym_4729.A 21 aux_sym_6930, aux_sym_4729.aux_sym_5247.aux_sym_2926 (fun h : H.auxDef_3254 => h n) c := by
  classical
  obtain ⟨c₁, s₁, ch⟩ := ch
  obtain ⟨c₃, s₃, aux_sym_8801⟩ := aux_sym_8801
  choose! c₂ s₂ aux_sym_8248 using aux_sym_8248
  choose! c₄ s₄ aux_sym_6360 using aux_sym_6360
  replace ch := fun D => ch D
  replace aux_sym_8801 := fun D => aux_sym_8801 D
  obtain ⟨h_step_17870, s₅, h₅⟩ : ∃ c ≤ aux_sym_4729.A 20 aux_sym_6930, ∀ e ≤ n, ∀ x : ℝ, x ≥ 0 → |aux_sym_3597 e (c₂ e) c₃ (c₄ e) x| ≤ (x + 2) ^ c :=
    ⟨_, le_rfl, fun e l => aux_lem_27910 aux_sym_8675 (l.trans h0) (s₂ e l) s₃ (s₄ e l)⟩
  obtain ⟨c, s₆, h₆, l₁⟩ : ∃ c ≤ aux_sym_4729.A 21 aux_sym_6930, (∀ x : ℝ, x ≥ 0 → |((x + 3) ^ c₁ + 1 + x + 2) ^ h_step_17870| ≤ (x + 2) ^ c) ∧ c₁ ≤ c :=
    ⟨_, le_rfl, aux_lem_32919 aux_sym_8675 s₁ s₅, aux_sym_4729.AuxNs4961.aux_sym_151 s₁⟩
  refine ⟨c, s₆, fun D r M w z Δ hn hM E β lam B aux_sym_9577 ⟨l1, aux_sym_7933, S, aux_sym_1247, aux_sym_2187⟩ => ?_⟩
  have en : aux_decl_190 D ≤ n := ((Nat.div_le_self _ _).trans (Matrix.rank_le_width _)).trans hn
  clear s₁ s₂ s₃ s₄ s₅ s₆ h0 aux_sym_8675
  obtain ⟨cd, cc⟩ := ex aux_sym_1028 l1
  obtain ⟨s, P, ⟨⟨A₀, a1, a2⟩, ⟨d₁, h_step_39544, h_step_52523, aux_sym_8050⟩, p1, p2, aux_sym_838, aux_sym_2364, aux_sym_5928⟩, ⟨h, -, -, aux_sym_7726⟩, d₂, h_step_3826, h_step_21098, h_step_44167⟩ := ch D r M w z Δ hn hM E β lam
    B aux_sym_9577 ⟨l1, aux_sym_7933, S, ⟨aux_sym_1247.1, fun k u => aux_sym_1247.2 k (u.trans (Nat.pow_le_pow_right (by omega) l₁))⟩, aux_sym_2187⟩ {D.y₀} (by simpa using aux_sym_10665.P.aux_sym_4150)
  obtain ⟨Y, aux_sym_2778, y2, h_step_28263⟩ : ∃ Y : ℕ, (Δ + B + Real.log (1 + ({D.y₀} : Finset _).card) + 2) ^ c₁ ≤ Y ∧ Δ ≤ Y ∧
      aux_sym_3597 (aux_decl_190 D) (c₂ (aux_decl_190 D)) c₃ (c₄ (aux_decl_190 D)) Y ≤ (Δ + B + 2) ^ c := by
    have a := Real.log_le_sub_one_of_pos (two_pos (α := ℝ))
    have b := Real.log_nonneg (one_le_two (α := ℝ))
    refine ⟨⌈((Δ : ℝ) + B + 3) ^ c₁⌉₊ + Δ, ?_, Nat.le_add_left _ _, (le_abs_self _).trans ((h₅ _ ((Nat.div_le_self _ _).trans
      ((rank_le_width _).trans hn)) _ (Nat.cast_nonneg _)).trans (le_trans ?_ ((le_abs_self _).trans (h₆ _ (by positivity)))))⟩
    · rw [Finset.card_singleton, Nat.cast_one, one_add_one_eq_two, Nat.cast_add]
      exact (pow_le_pow_left₀ (by positivity) (by linarith) _).trans ((Nat.le_ceil _).trans (le_add_of_nonneg_right Δ.cast_nonneg))
    · rw [Nat.cast_add]
      exact pow_le_pow_left₀ (by positivity) (by linarith [Nat.ceil_lt_add_one (show 0 ≤ ((Δ : ℝ) + B + 3) ^ c₁ by positivity)]) _
  generalize (Δ + B + Real.log (1 + ({D.y₀} : Finset _).card) + 2) ^ c₁ = B₁ at *
  generalize ((Δ : ℝ) + B + 2) ^ c = F at *
  clear h₅ h₆ ch aux_sym_1247 aux_sym_2187
  obtain ⟨-, M0, -, aux_sym_6643, wr'⟩ := E.pos
  replace aux_sym_2364 := aux_sym_2364 _ (Finset.mem_singleton_self _)
  obtain ⟨p, p0, aux_sym_8279, aux_sym_9678, aux_sym_9482⟩ := aux_sym_8476 p2 (fun z => aux_sym_2364 (by rw [z, map_zero])) aux_sym_838
  obtain ⟨U, q₀, u1, aux_sym_8753, aux_sym_10939, u4⟩ := aux_sym_8248 _ en p Y (Y + Y) p0 (aux_sym_8279.trans (Nat.cast_le.1 (p1.trans aux_sym_2778))) (by positivity)
    fun μ => aux_sym_3091.mono (aux_sym_9678 μ) (by linarith)
  obtain ⟨q, hq⟩ := aux_sym_287 aux_sym_10939
  obtain ⟨T, T', t1, t2, aux_sym_9222, aux_sym_8421⟩ := aux_sym_7739 U u1 (c := (Y + 2) ^ c₂ (aux_decl_190 D)) (Nat.one_le_pow _ _ (by omega)) fun i j => by
    exact_mod_cast aux_sym_8753 i j
  have mm : ∀ {a b c : ℕ} (X : Matrix (Fin a) (Fin b) ℤ) (X' : Matrix (Fin b) (Fin c) ℤ) (v : Fin c → ℂ),
      X.map Int.cast *ᵥ X'.map Int.cast *ᵥ v = (X * X').map Int.cast *ᵥ v := fun X X' v =>
    (mulVec_mulVec _ _ _).trans (congrArg (· *ᵥ v) (Matrix.map_mul (f := Int.castRingHom ℂ)).symm)
  have aux_sym_7635 : ∀ v : _ → ℂ, T.map Int.cast *ᵥ T'.map Int.cast *ᵥ v = v := fun v => by
    rw [mm, t1, Matrix.map_one _ Int.cast_zero Int.cast_one, one_mulVec]
  obtain ⟨A, aux_sym_6480, e1⟩ : ∃ A : Fin (aux_decl_190 D + 1) → Fin r → ℂ, (∀ j i, A j i ∈ aux_sym_4014) ∧ ∀ y, aux_sym_10768 z A y = T'.map Int.cast *ᵥ s y :=
    ⟨fun j i => (T' * A₀) j i, fun _ _ => intCast_mem _ _, fun y => ((congrArg _ (a2 y)).trans (mm T' A₀ _)).symm⟩
  have e2 : ∀ y, s y = T.map Int.cast *ᵥ aux_sym_10768 z A y := fun y => by rw [e1, aux_sym_7635]
  have aux_sym_8790 : ∀ y ∈ D.X, aux_decl_357 D β (aux_sym_10768 z A) y = aux_decl_357 D β s y := fun y m => by
    rw [funext e2, det_eq_of_matrix_complex_lem_3 cc (fun j => (of_complex_lem_505 E A j).1.1) _ m, ← Int.cast_det, t2, Int.cast_one, one_mul]
  have aux_sym_3415 : (0 : ℝ) ≤ Y := Y.cast_nonneg
  have aux_sym_1612 : w * (aux_decl_190 D + 1) + 1 ≤ Y * (aux_decl_190 D + 1) + 1 := Nat.succ_le_succ (Nat.mul_le_mul_right _ (by omega))
  have aux_sym_10653 : (r : ℝ) ≤ Y := Nat.cast_le.2 (by omega)
  have n1 : (0 : ℝ) ≤ aux_decl_190 D * (Y + 2) ^ c₂ (aux_decl_190 D) + (Y + (Y + Y) + 2) ^ c₂ (aux_decl_190 D) := by positivity
  have aux_sym_6544 : (0 : ℝ) ≤ Y + (Y * (aux_decl_190 D + 1) + 1) * (aux_decl_190 D + 1 + (Y + 2) ^ c₂ (aux_decl_190 D)) := by positivity
  have up : ∀ k a, k ≤ Y * (aux_decl_190 D + 1) + 1 → AuxNs188 D.X B₁ k a s → AuxNs188 D.X (aux_sym_5404 (aux_decl_190 D) (c₂ (aux_decl_190 D)) Y) k a (aux_sym_10768 z A) := fun k a l u => by
    have := (aux_lem_9000 _ _ _ _ _ _ k 1 a s (aux_sym_10768 z A) one_pos u).1 fun j => of_complex_lem_418 (aux_lem_12944 (T j) fun i => (aux_sym_9222 j i).1)
      fun y _ => congrFun (e2 y) j
    rw [mul_one, Fintype.card_fin] at this
    refine aux_lem_33095 this (le_add_of_nonneg_of_le n1 (add_le_add aux_sym_2778 ?_))
    push_cast
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast l) (by positivity)
  replace aux_sym_8050 := fun i => up _ _ (Nat.le_add_left _ _) (aux_sym_8050 i)
  replace h_step_44167 := of_complex_lem_418 (up _ _ aux_sym_1612 h_step_44167) fun y m => congrArg (fun t => d₂ * (lam * t ^ w)) (aux_sym_8790 y m)
  have aux_sym_4494 : aux_sym_929 z A := fun i => aux_lem_25233 (aux_sym_8050 i) h_step_39544
  have aux_sym_6904 := of_complex_lem_757 lam (aux_sym_7250 (of_complex_lem_468 pr E l1 A) w)
  have aux_sym_5581 : ∀ {B d}, aux_sym_1830 B d → d ∈ aux_sym_4014 := fun h => complex_mem_lem_37 ⟨_, h.1⟩
  have aux_sym_3389 : 0 ≤ aux_sym_5404 (aux_decl_190 D) (c₂ (aux_decl_190 D)) Y := add_nonneg n1 aux_sym_6544
  have sz : ∀ j, aux_sym_1601 (aux_sym_5404 (aux_decl_190 D) (c₂ (aux_decl_190 D)) Y) (aux_sym_154 (aux_decl_190 D) (c₂ (aux_decl_190 D)) c₃ Y) (q j) := fun j => (hq j).2.1.le
    (by push_cast; exact le_add_of_nonneg_right aux_sym_6544) ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
  have h_step_35739 : Y * (aux_decl_190 D + 1) + 1 ≤ aux_sym_154 (aux_decl_190 D) (c₂ (aux_decl_190 D)) c₃ Y := (Nat.le_add_left _ _).trans (Nat.le_add_right _ _)
  have aux_sym_6863 : ∀ k ≤ Y * (aux_decl_190 D + 1) + 1, (Δ + M + k + 2) ^ c₃ ≤ aux_sym_154 (aux_decl_190 D) (c₂ (aux_decl_190 D)) c₃ Y := fun k l =>
    (Nat.pow_le_pow_left (Nat.add_le_add_right (add_le_add (add_le_add y2 (hM.trans y2)) l) 2) _).trans (Nat.le_add_left _ _)
  rw [aux_sym_3597, show aux_sym_154 (aux_decl_190 D) (c₂ (aux_decl_190 D)) c₃ (Y : ℝ) = (aux_sym_154 (aux_decl_190 D) (c₂ (aux_decl_190 D)) c₃ Y : ℕ) by simp [aux_sym_154]] at h_step_28263
  generalize aux_sym_154 (aux_decl_190 D) (c₂ (aux_decl_190 D)) c₃ Y = Q at *
  generalize aux_sym_5404 (aux_decl_190 D) (c₂ (aux_decl_190 D)) Y = B₃ at *
  have aux_sym_638 := fun y (v : AuxNs2107 D.X (fun x (o : Option _) => o.elim (lam * aux_decl_357 D β (aux_sym_10768 z A) x ^ w) (z x)) y) k (t : aux_sym_4014) (o : Option _) f =>
    aux_sym_8801 D r M w z Δ hn hM E A M k (fun x => t * o.elim (lam * aux_decl_357 D β (aux_sym_10768 z A) x ^ w) (z x)) y aux_sym_4494 M0 dvd_rfl f
      (v.aux_decl_448 1 (fun o' : Option _ => o'.elim (C t * X o) fun j => ∑ i, C ⟨_, aux_sym_6480 j i⟩ * X (some i)) 0 (by simp) v.1 fun x m =>
        ⟨m, by simp, fun o' => by
          cases o' <;> simp only [Option.elim_none, Option.elim_some, map_sum, map_mul, aeval_C, aeval_X, map_one, one_pow, div_one] <;> rfl⟩)
  have f1 : ∀ (t : ℂ) i, D.AuxStruct153 M (w * 1) fun x => t * z x i := fun t i => of_complex_lem_757 t ((mul_one w).symm ▸ E.aux_sym_4243 i)
  have aux_sym_6713 : ∀ y, AuxNs2107 D.X (fun x (o : Option _) => o.elim (lam * aux_decl_357 D β (aux_sym_10768 z A) x ^ w) (z x)) y → lam * aux_decl_357 D β (aux_sym_10768 z A) y ^ w ≠ 0 :=
    fun y v u => mul_ne_zero aux_sym_7933 (pow_ne_zero w (aux_sym_8790 _ aux_sym_10665.P.aux_sym_4150 ▸ right_ne_zero_of_mul (aux_sym_7726 _ aux_sym_10665.P.aux_sym_4150 ▸ aux_sym_2364)))
      ((aeval_X _ none).symm.trans (v.2 (X none) ((aeval_X _ none).trans u) _ aux_sym_10665.P.aux_sym_4150))
  have := AuxNs6496.aux_sym_5078
  have := AuxNs6496.aux_sym_3979 (Option (Fin r)) aux_sym_4014
  obtain ⟨y₀, v₀⟩ : ∃ y, AuxNs2107 D.X (fun x (o : Option _) => o.elim (lam * aux_decl_357 D β (aux_sym_10768 z A) x ^ w) (z x)) y :=
    cc.aux_sym_9042 _ (eval_of_mvpoly_complex_lem_15 (algebraMap aux_sym_4014 ℂ) fun o : Option _ => o.rec aux_sym_6904.1.1 fun i => (E.aux_sym_4243 i).1.1)
  obtain ⟨s0, ind, aux_sym_6612⟩ := aux_sym_638 y₀ v₀ _ ⟨_, aux_sym_5581 h_step_21098⟩ none (of_complex_lem_757 _ aux_sym_6904)
  have al : ∀ i o, aux_sym_9152 Q (aux_sym_10778 (aux_sym_10768 z A y₀)) (aux_sym_5163 w z β A lam d₁ d₂ i y₀ o) ∧ aux_sym_9090 B₃ Q (aux_sym_5163 w z β A lam d₁ d₂ i y₀ o) (aux_sym_10778 (aux_sym_10768 z A y₀)) := by
    rintro i (_ | _ | j)
    · have a := of_complex_lem_456 h_step_44167 v₀.1 s0
      exact ⟨aux_lem_13630 (aux_sym_6612 (aux_lem_1672 a)).1 (aux_sym_6863 _ aux_sym_1612), a.le le_rfl (aux_sym_1612.trans h_step_35739)⟩
    · have a := of_complex_lem_456 (aux_sym_8050 i) v₀.1 s0
      have b := ((aux_sym_638 y₀ v₀ 1 ⟨_, aux_sym_5581 h_step_52523⟩ (some i) (f1 _ i)).2.2 (aux_lem_1672 a)).1
      rw [pow_one] at a b
      exact ⟨aux_lem_13630 b (aux_sym_6863 _ (Nat.le_add_left _ _)), a.le le_rfl ((Nat.le_add_left _ _).trans h_step_35739)⟩
    · exact ⟨aux_lem_13630 (aux_lem_23542 j).1 ((Nat.le_add_left _ _).trans h_step_35739), (aux_lem_23542 j).2.le aux_sym_3389 ((Nat.le_add_left _ _).trans h_step_35739)⟩
  have aux_sym_543 := div_ne_zero (mul_ne_zero h_step_3826 (aux_sym_6713 y₀ v₀)) (pow_ne_zero (w * (aux_decl_190 D + 1) + 1) s0)
  have aux_sym_3836 : IsCoveringMapOn (fun p : D.X × ℂˣ => (p.2 : ℂ) • aux_sym_10768 z A p.1) {x | eval (T.map Int.cast *ᵥ x) P ≠ 0} := by
    simp only [e1, ← mulVec_smul]
    exact aux_sym_5928.homeomorph_comp ⟨⟨(T'.map Int.cast *ᵥ ·), (T.map Int.cast *ᵥ ·), aux_sym_7635, fun v => by
      beta_reduce; rw [mm, mul_eq_one_comm.1 t1, Matrix.map_one _ Int.cast_zero Int.cast_one, one_mulVec]⟩,
      continuous_const.matrix_mulVec continuous_id, continuous_const.matrix_mulVec continuous_id⟩
  choose d d0 d1 d2 using fun i => aux_sym_6360 _ en _ (aux_sym_5163 w z β A lam d₁ d₂ i y₀) (some ∘ some) (some none) none q Q w B₃ (by simp)
    ⟨⟨Nat.succ_pos'.trans_le h_step_35739, ((Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans (Nat.le_of_succ_le aux_sym_1612)).trans h_step_35739, aux_sym_3389⟩, ⟨ind, aux_sym_543⟩, al i,
      fun j => ⟨sz j, ne_zero_of_mvpoly_lem_32 ind (hq j).1, fun v c u => by rw [(hq j).2.2.2, u]; fin_cases c <;> simp⟩,
      aux_sym_5950 bs aux_sym_9054 pr aux_sym_5420 cc E aux_sym_4494 aux_sym_3836 (fun y m l u o => u (by
        rw [mulVec_smul, ← e2]
        exact (AuxNs6544.aux_lem_30646 (RingHom.id ℂ) p2 l _).trans (mul_eq_zero_of_right _ ((aux_sym_7726 y m).trans (by rw [← aux_sym_8790 y m, o, mul_zero]))))) (C := (Y + 2) ^ c₂ (aux_decl_190 D)) (fun x u => by
        obtain ⟨ρ, ψ, a, b, c, e, f⟩ := u4 x fun j => left_ne_zero_of_mul ((hq j).2.2.2 x ▸ u j)
        refine ⟨ρ - x, ψ, fun j => ?_, b, c, fun v m o => e v m ((aux_sym_9482 _).trans ((congrArg (eval · P) (aux_sym_8421 (Fin.cons 1 (ψ v))).symm).trans o)),
          by simpa only [norm_prod, Pi.sub_apply, norm_sub_rev (ρ _)] using f⟩
        rw [(hq j).2.2.2, show x + Pi.single j ((ρ - x) j) = Function.update x j (ρ j) from funext fun i => by
          by_cases y : i = j <;> simp [y], a, zero_mul]) (ne_zero_of_option_lem aux_sym_6480 (aux_sym_5581 h_step_52523) (aux_sym_5581 h_step_21098) v₀ s0) aux_sym_543 fun o => (al i o).2⟩
  have aux_sym_9087 : 0 ≤ (Q + B₃ + 2) ^ c₄ (aux_decl_190 D) := by positivity
  generalize (Q + B₃ + 2) ^ c₄ (aux_decl_190 D) = B₄ at *
  have aux_sym_7089 := mul_nonneg aux_sym_3415 aux_sym_9087
  have aux_sym_9284 : (0 : ℝ) ≤ Q := Q.cast_nonneg
  have d3 : ∀ I : Finset (Fin r), aux_sym_1830 (Y * B₄) (∏ i ∈ I, d i) := fun I => aux_sym_3091.mono (aux_sym_3091.aux_decl_100 I d _ fun i _ => d1 i) (by
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right ((Nat.cast_le.2 (I.card_le_univ.trans_eq (Fintype.card_fin r))).trans aux_sym_10653) aux_sym_9087)
  have li := fun j => (aux_lem_9000 _ _ _ D.X _ _ 1 1 _ s z one_pos (of_complex_lem_418 (aux_lem_12944 (T' j) fun i => (aux_sym_9222 j i).2) fun y _ =>
    congrFun (e1 y) j)).1 fun j => of_complex_lem_418 (aux_lem_12944 (A₀ j) (a1 j)) fun y _ => congrFun (a2 y) j
  simp only [Fintype.card_fin, Nat.cast_add, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat, one_mul] at li
  have aux_sym_4226 : (0 : ℝ) ≤ aux_decl_190 D + 1 + (aux_decl_190 D + 1).factorial * ((Y + 2) ^ c₂ (aux_decl_190 D)) ^ (aux_decl_190 D + 1) := by positivity
  generalize (aux_decl_190 D + 1 + (aux_decl_190 D + 1).factorial * ((Y + 2) ^ c₂ (aux_decl_190 D)) ^ (aux_decl_190 D + 1) : ℝ) = h_step_50884 at *
  refine ⟨Q, A, q, d₁ * (∏ i, d i) * d₂, ⟨mul_ne_zero (mul_ne_zero h_step_39544 (Finset.prod_ne_zero_iff.2 fun i _ => d0 i)) h_step_3826,
    aux_sym_3091.mono (aux_sym_3091.mul (aux_sym_3091.mul h_step_52523 (d3 _)) h_step_21098) (by linarith), by linarith⟩, ⟨aux_sym_4494, aux_sym_6480, fun j => aux_lem_33095 (li j) (by linarith)⟩,
    aux_lem_33095 (of_complex_lem_418 (of_complex_lem_274 h_step_44167 (aux_sym_3091.mul h_step_52523 (d3 _))) fun _ _ => mul_assoc _ _ _) (by linarith),
    fun j => ⟨(sz j).1, (hq j).2.2.1⟩, fun y v => ?_⟩
  obtain ⟨s1, aux_sym_6283, -⟩ := aux_sym_638 y v _ 1 none (of_complex_lem_757 _ aux_sym_6904)
  have g1 := aux_sym_6713 y v
  refine ⟨g1, s1, fun j => ne_zero_of_mvpoly_lem_32 aux_sym_6283 (hq j).1, fun i => ⟨?_, ?_⟩⟩
  · have a := (isIntegral_algebraMap (x := (⟨_, le_sup_left (a := aux_sym_4014) (inv_mem (aux_sym_5581 h_step_52523))⟩ : aux_decl_203 (aux_sym_10778 (aux_sym_10768 z A y))))).mul
      (aux_lem_1672 (of_complex_lem_456 (aux_sym_8050 i) v.1 s1))
    have b := ((aux_sym_638 y v 1 1 (some i) (f1 _ i)).2.2 ((congrArg (IsIntegral _) (show d₁⁻¹ * (d₁ * z y i / _) = 1 * z y i / _ by
      rw [← mul_div_assoc, ← mul_assoc, inv_mul_cancel₀ h_step_39544])).mp a)).1
    rw [pow_one] at b
    exact aux_lem_13630 (one_mul (z y i) ▸ b :) (aux_sym_6863 _ (Nat.le_add_left _ _))
  · obtain ⟨φ, h_step_7997, h_step_48764⟩ := v₀.aux_decl_416 v
    have h_step_24336 : ∀ j, φ (aux_sym_10768 z A y₀ j) = aux_sym_10768 z A y j := fun j => (map_sum φ _ _).trans (Finset.sum_congr rfl fun k _ => by
      rw [map_mul, h_step_7997 _ (aux_sym_6480 j k)]; exact congrArg _ (h_step_48764 (some k)))
    have a := aux_lem_10854 (of_ring_hom_complex_lem_72 (d2 i) φ h_step_7997) (aux_sym_3091.mul (aux_sym_3091.mul h_step_21098 (d3 (Finset.univ.erase i))) h_step_21098)
    rw [show φ ∘ aux_sym_5163 w z β A lam d₁ d₂ i y₀ ∘ some ∘ some = aux_sym_10778 (aux_sym_10768 z A y) from funext fun j => (map_div₀ φ _ _).trans (congrArg₂ _ (h_step_24336 _) (h_step_24336 _))] at a
    refine aux_sym_5371 ((congrArg (aux_sym_5128 q _ _ w) ?_).mp a) (by linarith)
    change _ * φ (d i * (d₁ * z y₀ i / _ / (d₂ * _ / _ ^ _))) = _
    rw [map_mul, map_div₀, map_div₀, map_div₀, map_pow, map_mul, map_mul φ d₂, h_step_24336, h_step_7997 _ (aux_sym_5581 h_step_52523), h_step_7997 _ (aux_sym_5581 h_step_21098), h_step_7997 _ (aux_sym_5581 (d1 i)),
      show φ (z y₀ i) = z y i from h_step_48764 (some i), show φ (lam * _) = lam * aux_decl_357 D β (aux_sym_10768 z A) y ^ w from h_step_48764 none,
      ← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
    generalize lam * aux_decl_357 D β (aux_sym_10768 z A) y ^ w = G, aux_sym_10768 z A y 0 = t at g1 s1
    field_simp
    ring
end aux_sym_6671.aux_sym_7188.H.aux_sym_7296
