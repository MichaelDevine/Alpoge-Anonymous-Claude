import Proofs.NumberField.NumberFieldMatrixDet60
import Proofs.Polynomial.PolyMatrixDetEq52
import Proofs.Matrix.MatrixSubmoduleLinearMapMem4
import Proofs.Matrix.MatrixSubgroupFinset

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace aux_sym_6671.aux_sym_6929.aux_sym_7326
open Matrix Finset
open L (aux_sym_10576 aux_sym_2332)
open aux_sym_10278 (aux_sym_8639)
open W (aux_sym_816 aux_sym_1372)
open scoped Matrix.Norms.Frobenius

theorem aux_lem_987 {n : ℕ} {L : MatrixSumStruct n} {R : Type} [CommRing R] {g : aux_sym_5046 n R} (h : aux_sym_10576 L g) (j : ℕ) : aux_sym_10576 L (g ^ j) := by
  induction j with
  | zero => exact fun x => by simp
  | succ j i => rw [pow_succ]; exact i.mul h
theorem aux_sym_9570 (D : AuxStruct54) {E : aux_sym_5046 D.n ℤ} {a₀ : aux_sym_3583 D.n ℚ} (h : (Int.castRingHom ℚ).mapMatrix E = ad D.L ℚ a₀) :
    ∃ a, aux_sym_7755 a = ((aux_sym_9261 D.L ℤ).det : ℚ) • a₀ := by
  have k : aux_sym_9261 D.L ℚ = (Int.castRingHom ℚ).mapMatrix (aux_sym_9261 D.L ℤ) := rfl
  have b : aux_sym_7755 (fun i => (D.L.c i * E).trace) = aux_sym_9261 D.L ℚ *ᵥ a₀ := funext fun i => by
    have := L.trace_eq_lem_82 (L := D.L) (Pi.single i 1) a₀
    rw [single_one_dotProduct, ← h, show ad D.L ℚ (Pi.single i 1) = (Int.castRingHom ℚ).mapMatrix (D.L.c i) from
      (Fintype.linearCombination_apply_single ℚ _ i 1).trans (one_smul _ _), ← map_mul] at this
    exact (AddMonoidHom.map_trace (Int.castRingHom ℚ) _).trans this.symm
  refine ⟨(aux_sym_9261 D.L ℤ).adjugate *ᵥ fun i => (D.L.c i * E).trace, (funext fun i => (Int.castRingHom ℚ).map_mulVec _ _ i).trans ?_⟩
  change (Int.castRingHom ℚ).mapMatrix _ *ᵥ aux_sym_7755 _ = _
  rw [b, mulVec_mulVec, k, ← map_mul, adjugate_mul, map_zsmul, map_one, smul_mulVec, one_mulVec, Int.cast_smul_eq_zsmul]

theorem aux_sym_5452 : auxDef_4130 := by
  intro n
  obtain ⟨w, aux_sym_6643, aux_sym_3055, hw⟩ := aux_lem_12151 n
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = n + 1 := ⟨_, rfl⟩
  obtain ⟨s, hs'⟩ : ∃ s : ℕ, (s : ℝ) = ∑ k ∈ range (n + 1), |(w k : ℝ)| :=
    ⟨∑ k ∈ range (n + 1), (w k).natAbs, by simp [Nat.cast_natAbs]⟩
  obtain ⟨K, hK⟩ : ∃ K : ℕ, (K : ℝ) = 6 * m ^ 2 * m * (s ^ 2 + 1) := ⟨6 * m ^ 2 * m * (s ^ 2 + 1), by push_cast; rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : ℕ, (B : ℝ) = (1 + 6 * m ^ 2) ^ n * n := ⟨(1 + 6 * m ^ 2) ^ n * n, by push_cast; rfl⟩
  refine ⟨(3 + (K + B)) * 2, fun D nn y hy g h => ?_⟩
  have aux_sym_6281 : (D.n : ℝ) + 1 ≤ m := by rw [hm]; exact_mod_cast Nat.succ_le_succ nn
  have m1 : (1 : ℝ) ≤ m := le_trans (le_add_of_nonneg_left D.n.cast_nonneg) aux_sym_6281
  have p : y ∈ aux_sym_8060 D.L := connectedComponentIn_subset _ _ hy
  obtain ⟨φ, tr, adj, nil⟩ := aux_decl_26 (P := -(aux_sym_9261 D.L ℝ * aux_sym_2332 D.L y)) p.2
  have tt := L.aux_eq_lem_5418 p.1
  have a1 : ∀ v, φ (-ad D.L ℝ (aux_sym_2332 D.L y *ᵥ v)) = (φ (ad D.L ℝ v))ᵀ := fun v => adj _ _ (by
    rw [(L.aux_lem_19859 p.1).aux_eq_lem_13733 tt, neg_mul_neg, mul_neg, ← mul_assoc _ (aux_sym_9261 _ _), L.aux_eq_lem_351, neg_mul, neg_neg, mul_assoc, ← mul_assoc (aux_sym_2332 _ _),
      ← mul_assoc (aux_sym_2332 _ _), tt, one_mul, mul_assoc])
  have a2 : ∀ v, aux_sym_8639 D y v = ‖φ (ad D.L ℝ v)‖ ^ 2 := fun v => by
    rw [aux_sym_1914, ← a1, ← map_mul, tr, mul_neg, trace_neg, ← L.trace_eq_lem_82, mulVec_mulVec, ← dotProduct_neg, ← neg_mulVec]; rfl
  have a3 : ∀ G G', aux_sym_10576 D.L G → G * G' = 1 → φ (aux_sym_2332 D.L y * G' * aux_sym_2332 D.L y) = (φ G)ᵀ := fun G G' a e => adj _ _ (by
    have := congrArg (· * G') (a.aux_sym_9261 e)
    simp only [mul_assoc _ G, e, mul_one] at this
    rw [mul_neg, ← mul_assoc Gᵀ, this, neg_mul, mul_assoc, ← mul_assoc (aux_sym_2332 _ _), ← mul_assoc (aux_sym_2332 _ _), tt, one_mul, mul_assoc])
  have aux_sym_1850 : ∀ g : aux_sym_5566 D.n, aux_sym_1372 g.1 * aux_sym_1372 g⁻¹.1 = 1 := fun g => (L.aux_eq_lem_15563 _ _).symm.trans ((congrArg aux_sym_4062 g.mul_inv).trans L.aux_eq_lem_4667)
  have hG : aux_sym_10576 D.L (aux_sym_1372 g.1) := L.aux_eq_lem_6556 h
  rw [a2]
  obtain ⟨ε, hε⟩ : ∃ ε, ε = ‖φ (ad D.L ℝ (aux_sym_816 g.1 y - y))‖ := ⟨_, rfl⟩
  have ε0 : 0 ≤ ε := hε ▸ norm_nonneg _
  have gp : ε ≤ 1 → ‖φ (aux_sym_1372 g.1) * (φ (aux_sym_1372 g.1))ᵀ - 1‖ ≤ 6 * m ^ 2 * ε := by
    have aux_sym_5344 : ∀ x, φ (aux_sym_2332 D.L x) = 1 + (2 : ℝ) • φ (ad D.L ℝ x) ^ 2 := fun x => by rw [aux_sym_2332, map_add, map_one, map_smul, map_pow]
    rw [hε]
    refine aux_sym_10411 aux_sym_6281 (J := φ (ad D.L ℝ y)) (by rw [← a1, L.aux_eq_lem_13542, map_neg]) (aux_sym_5344 y) (by rw [← map_mul, tt, map_one]) ?_
    rw [← map_add, ← L.aux_sym_5935, add_sub_cancel, ← aux_sym_5344, ← a3 _ _ hG (aux_sym_1850 g), ← map_mul, ← map_mul, ← mul_assoc, ← mul_assoc, ← hG.aux_sym_2332 (aux_sym_1850 g)]
    rfl
  rw [← hε]
  refine ⟨fun e j aux_sym_5035 => ?_, fun Z ⟨γ, l, e⟩ aux_sym_10448 => ?_⟩
  · have e1 : ε ≤ 1 := by nlinarith
    have e2 : aux_sym_1372 (g ^ j).1 = aux_sym_1372 g.1 ^ j := (congrArg aux_sym_1372 (Units.val_pow_eq_pow_val _ _)).trans (map_pow (Rat.castHom ℝ).mapMatrix _ _)
    have := norm_le_lem_196 ((gp e1).trans (mul_le_of_le_one_right (by positivity) e1)) j
    rw [← map_pow, ← e2, aux_sym_1914, ← a3 _ _ (e2 ▸ aux_lem_987 hG j) (aux_sym_1850 _), ← map_mul, tr, trace_mul_comm] at this
    refine this.trans (le_trans (b := (B : ℝ)) ?_ (Nat.cast_le.2 (show B ≤ (3 + (K + B)) * 2 by omega)))
    rw [hB]
    exact mul_le_mul (pow_le_pow_right₀ (le_add_of_nonneg_right (by positivity)) aux_sym_5035) (by exact_mod_cast nn) (by positivity) (by positivity)
  obtain ⟨d, hd⟩ : ∃ d : ℝ, d = (aux_sym_9261 D.L ℤ).det.natAbs := ⟨_, rfl⟩
  have d0 : 0 ≤ d := hd ▸ Nat.cast_nonneg _
  have aux_sym_8455 : (0 : ℝ) ≤ Z := Nat.cast_nonneg _
  obtain ⟨Y, hY⟩ : ∃ Y, Y = Z + d + 2 := ⟨_, rfl⟩
  rw [← hd, ← hY, pow_mul, ← mul_pow, sq_lt_one_iff₀ (by rw [hY]; positivity), pow_add, mul_assoc] at aux_sym_10448
  have aux_sym_5336 : Y ^ 3 * (K * ε) < 1 := by
    refine lt_of_le_of_lt ?_ aux_sym_10448
    have : (K : ℝ) ≤ Y ^ (K + B) := le_trans (b := 2 ^ (K + B)) (by exact_mod_cast (Nat.le_add_right K B).trans Nat.lt_two_pow_self.le)
      (pow_le_pow_left₀ two_pos.le (by linarith) _)
    have : 0 ≤ Y := by linarith
    gcongr
  obtain ⟨η, hη⟩ : ∃ η, η = 6 * m ^ 2 * ε := ⟨_, rfl⟩
  rw [hK, show 6 * m ^ 2 * m * (s ^ 2 + 1) * ε = (s ^ 2 + 1) * (η * m) by rw [hη]; ring] at aux_sym_5336
  have aux_sym_5940 : ε ≤ η := hη ▸ le_mul_of_one_le_left ε0 (by nlinarith)
  have h_step_17050 : η ≤ η * m := le_mul_of_one_le_right (ε0.trans aux_sym_5940) m1
  have h_step_25330 : 0 ≤ η * m := (ε0.trans aux_sym_5940).trans h_step_17050
  have h_step_31012 : η * m ≤ 1 := ((le_mul_of_one_le_left h_step_25330 (by nlinarith [sq_nonneg (s : ℝ)])).trans
    (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by linarith)))).trans aux_sym_5336.le
  replace gp := hη ▸ gp (by linarith)
  choose T hT using (((L.aux_lem_8125 D 3).1 γ).1 l).2
  have e0 : γ.1 = 1 + 3 • of T := Matrix.ext fun i j => (eq_add_of_sub_eq' (hT i j)).trans (congrArg _ (nsmul_eq_mul _ _).symm)
  obtain ⟨N, hN⟩ : ∃ N, N = (Int.castRingHom ℚ).mapMatrix (3 • of T) := ⟨_, rfl⟩
  have e1 : g.1 = 1 + N := by rw [← e, hN, ← map_one (Int.castRingHom ℚ).mapMatrix, ← map_add, ← e0]; rfl
  have e2 : φ (aux_sym_1372 g.1) = 1 + φ (aux_sym_1372 N) := by
    rw [← map_one φ, ← map_add, e1]; exact congrArg φ ((map_add (Rat.castHom ℝ).mapMatrix _ _).trans (congrArg (· + _) (map_one _)))
  have n1 : IsNilpotent N := hN ▸ ((nil _ (small (gp.trans (h_step_17050.trans h_step_31012)) (e2.trans (congrArg _ ((congrArg φ (Matrix.ext fun i j => by
    simp [hN, aux_sym_1372])).trans (map_smul _ _ _)))))).smul 3).map _
  have aux_sym_6544 := aux_sym_7514 aux_sym_6281 gp e2 (isNilpotent_trace_of_isNilpotent ((n1.map (Rat.castHom ℝ).mapMatrix).map φ)).eq_zero
  have aux_sym_1186 := pow_eq_zero_of_le nn (eq_zero_of_matrix_lem_53 n1)
  obtain ⟨f1, f2, aux_sym_2616⟩ := submodule_sum_eq_zero_lem (w := fun k => w k) aux_sym_1186 (by simp [aux_sym_6643]) (by simpa using aux_sym_3055)
  obtain ⟨a₀, ha⟩ := L.eq_of_matrix_lem_467 D.mem (hw _ (L.aux_sym_5248 D.L ℚ) N _ aux_sym_1186 rfl (e1 ▸ aux_lem_987 h.1))
  obtain ⟨a, aux_sym_10896⟩ := aux_sym_9570 D (E := ∑ k ∈ range (n + 1), w k • (3 • of T) ^ k) (a₀ := a₀) (by
    simp only [map_sum, map_zsmul, map_pow, ← hN, ← ha, Int.cast_smul_eq_zsmul])
  have aux_sym_7858 := (congrArg (ad D.L ℚ) aux_sym_10896).trans (L.aux_sym_8511 _ _)
  rw [← ha] at aux_sym_7858
  refine ⟨a, aux_sym_7858 ▸ f1.smul _, aux_sym_7858 ▸ Submodule.smul_mem _ _ (by simpa only [Units.val_pow_eq_pow_val, e1] using aux_sym_2616), ?_, fun z => ?_⟩
  · have aux_sym_755 : φ (ad D.L ℝ (aux_sym_8218 (aux_sym_7755 a))) = ((aux_sym_9261 D.L ℤ).det : ℝ) • ∑ k ∈ range (n + 1), (w k : ℝ) • φ (aux_sym_1372 N) ^ k := by
      rw [L.aux_eq_lem_11692, aux_sym_7858]
      change φ ((Rat.castHom ℝ).mapMatrix _) = _
      simp only [Int.cast_smul_eq_zsmul, map_zsmul, map_sum, map_pow]
      rfl
    have := pow_le_pow_left₀ (norm_nonneg _) (aux_sym_480 (A := φ (aux_sym_1372 N)) (w := fun k => w k) (by nlinarith [norm_nonneg (φ (aux_sym_1372 N))]) (by simp [aux_sym_6643])
      (range (n + 1))) 2
    rw [← hs', mul_pow] at this
    rw [a2, aux_sym_755, norm_smul, mul_pow, Real.norm_eq_abs, ← Int.cast_abs, ← Nat.cast_natAbs, ← hd, ← mul_assoc]
    refine lt_of_le_of_lt (mul_le_mul ?_ (this.trans (mul_le_mul (by linarith) aux_sym_6544 (sq_nonneg _) (by positivity))) (sq_nonneg _)
      (pow_nonneg (by linarith) _)) aux_sym_5336
    rw [pow_succ' Y]
    exact mul_le_mul (by linarith) (pow_le_pow_left₀ d0 (by linarith) _) (sq_nonneg _) (by linarith)
  · rw [z, show aux_sym_7755 (0 : aux_sym_3583 D.n ℤ) = 0 from funext fun _ => Int.cast_zero, L.aux_eq_zero_lem_1359] at aux_sym_7858
    have := f2 ((smul_eq_zero.1 aux_sym_7858.symm).resolve_left fun z => L.det_ne_zero_lem_7 (R := ℚ) D.mem ((Int.cast_det _).symm.trans z))
    exact Units.ext (by rw [e1, this, add_zero, Units.val_one])
end aux_sym_6671.aux_sym_6929.aux_sym_7326
