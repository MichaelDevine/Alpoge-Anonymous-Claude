import Proofs.General.AuxLemmas597
import Proofs.General.CardLe3
import Proofs.General.AuxLemmas33
import Proofs.Topology.FilterLogNnrealEq

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 NumberField aux_sym_349
open aux_sym_5167.E (auxDef_263 AuxNs6477 aux_sym_10349 auxDef_1178 zmodDef_125)
open aux_sym_5167.E.AuxStruct286 (aux_sym_387 aux_sym_7135 AuxNs163 aux_sym_6278 nnrealDef_157)
open aux_sym_5167.G (aux_sym_788 AuxStruct196)

variable {ι : Type} [Finite ι] [DecidableEq ι]

private theorem sum_le_of_nnreal_lem_17 {n : ℕ} {dep : ι → ℕ} (h_step_32633 : ∀ l, dep l ≤ n) (κ : ℝ)
    (hκ : 0 ≤ κ) (s t : aux_sym_788 dep → ℝ≥0) (β : aux_sym_788 dep) (hβ : 1 / 2 ≤ s β ∨ 1 / 2 ≤ t β) :
    κ / 4 ≤ ∑ x, ∑ y, (G.wt (n := n) dep s t x : ℝ) * aux_decl_156 (AuxStruct196 dep) n κ x y * G.wt dep s t y := by
  have hnn : ∀ x y, 0 ≤ (G.wt (n := n) dep s t x : ℝ) * aux_decl_156 (AuxStruct196 dep) n κ x y * G.wt dep s t y := by
    intro x y
    have : 0 ≤ aux_decl_156 (AuxStruct196 dep) n κ x y := by
      unfold aux_decl_156
      split_ifs <;> positivity
    positivity
  have hj : G.aux_sym_788.aux_decl_404 β < n := G.aux_lt_lem_1127 h_step_32633 β
  have key : ∀ (b : Bool) (u : ℝ≥0), 1 / 2 ≤ u → (u = if b then t β else s β) →
      κ / 4 ≤ ∑ x, ∑ y, (G.wt (n := n) dep s t x : ℝ) * aux_decl_156 (AuxStruct196 dep) n κ x y * G.wt dep s t y := by
    intro b u hu aux_sym_1520
    set x₀ : AuxStruct196 dep × Fin n := ((β, b), ⟨G.aux_sym_788.aux_decl_404 β, hj⟩)
    have hw : (G.wt (n := n) dep s t x₀ : ℝ) = u := by
      cases b <;> simp [x₀, G.wt, aux_sym_1520]
    have hg : aux_decl_156 (AuxStruct196 dep) n κ x₀ x₀ = ((G.aux_sym_788.aux_decl_404 β : ℕ) + 1) * κ := by
      simp [aux_decl_156, x₀]
    have hu' : (1 / 2 : ℝ) ≤ u := by exact_mod_cast hu
    have hj1 : (1 : ℝ) ≤ (G.aux_sym_788.aux_decl_404 β : ℕ) + 1 := by
      linarith [(Nat.cast_nonneg _ : (0 : ℝ) ≤ (G.aux_sym_788.aux_decl_404 β : ℕ))]
    calc κ / 4 ≤ (u : ℝ) * (((G.aux_sym_788.aux_decl_404 β : ℕ) + 1) * κ) * u := by
          have h1 : κ ≤ ((G.aux_sym_788.aux_decl_404 β : ℕ) + 1) * κ := le_mul_of_one_le_left hκ hj1
          nlinarith [mul_le_mul hu' hu' (by norm_num) (by linarith)]
      _ = (G.wt (n := n) dep s t x₀ : ℝ) * aux_decl_156 (AuxStruct196 dep) n κ x₀ x₀ * G.wt dep s t x₀ := by
          rw [hw, hg]
      _ ≤ ∑ y, (G.wt (n := n) dep s t x₀ : ℝ) * aux_decl_156 (AuxStruct196 dep) n κ x₀ y * G.wt dep s t y :=
          Finset.single_le_sum (fun y _ => hnn x₀ y) (Finset.mem_univ _)
      _ ≤ _ := Finset.single_le_sum (f := fun x => ∑ y, (G.wt (n := n) dep s t x : ℝ) *
            aux_decl_156 (AuxStruct196 dep) n κ x y * G.wt dep s t y)
            (fun x _ => Finset.sum_nonneg fun y _ => hnn x y)
            (Finset.mem_univ _)
  rcases hβ with h | h
  · exact key false (s β) h rfl
  · exact key true (t β) h rfl

private theorem aux_le_lem_1461 {L : Type*} [aux_sym_7861 L] (w : aux_sym_6440 L) (x x' : ℝ) :
    AuxStruct315.aux_decl_247 (w.step x) (w.step x') ≤ |AuxStruct315.val (w.step x) - AuxStruct315.val (w.step x')| := by
  rcases le_total x x' with h | h
  · rw [AuxStruct315.aux_eq_lem_10867, AuxStruct315.aux_eq_lem_3923 (w.anti h)]
    exact le_abs_self _
  · rw [AuxStruct315.aux_eq_lem_3923 (w.anti h), abs_sub_comm]
    exact le_abs_self _

theorem aux_lem_21300 : auxDef_5421 := by
  intro h_step_29355 _ _ h_step_46882 A n ι _ _ K dep τ a hK hS N c z s t y l b h hN hw hy hl
  obtain ⟨-, -, -, -, -, -, -, -, -, -, h_step_38920, h_step_44478, h_step_44574, -⟩ := aux_sym_5167.E.AuxNs1675.aux_lem_32880
  obtain ⟨h_step_28517, h_step_10557⟩ := hy
  obtain ⟨h_step_2235, aux_sym_8921⟩ := (h_step_46882 K hK).step c y l h_step_28517
  have aux_sym_6910 := hK.aux_sym_9855
  refine ⟨h_step_2235, ?_, ?_⟩
  · have h_step_40367 : (100 : ℝ) ≤ K.D₀ := by
      have := hK.aux_le_lem_2126 (i := 0) (j := 60) (by norm_num)
      rw [pow_zero, mul_one] at this
      exact this.trans (hK.aux_sym_1946.trans hK.low.2.2.1)
    push_cast
    linarith
  refine (h_step_29355 K.S).mono h_step_10557 (by push_cast; nlinarith [hK.aux_le_lem_9047]) fun P hP hPR E hE => ?_
  obtain ⟨hF, hT⟩ := hPR
  have h_step_42058 : zmodDef_125 ((P.1 : ℕ) ^ n) a.F E ((90 : ℕ) * K.π) := by exact_mod_cast hE
  have hdy := hT E h_step_42058
  have hU : AuxNs2909 (fun ω α => E α ω) := hE.1
  have aux_sym_5952 := (K.S.cont P hP).aux_sym_5969
  set w := K.S.aux_sym_283 (auxDef_5215 K dep z) (G.wt dep s t) P E with h_step_21501
  have aux_sym_4595 : K.S.aux_sym_283 (auxDef_5215 K dep z) ((N : ℝ≥0) • G.wt dep s t) P E = (N : ℝ≥0) • w :=
    aux_sym_5952.smul E _ _ _ hU hF
  have h_step_7190 : (0 : ℝ≥0) < N := by exact_mod_cast hN
  set y' : A.M.F := (N : ℝ≥0)⁻¹ • y with h_step_7367
  have hd : dist (A.auxDef_6224 P y') w ≤ K.aux_sym_5656 52 := by
    have hw' : w = (N : ℝ≥0)⁻¹ • ((N : ℝ≥0) • w) := (inv_smul_smul₀ h_step_7190.ne' w).symm
    rw [h_step_7367, AuxStruct6.eq_of_nnreal_lem_449, hw', ← aux_sym_4595, aux_sym_10020.dist_eq_of_nnreal_lem]
    calc (((N : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) *
          dist (A.auxDef_6224 P y) (K.S.aux_sym_283 (auxDef_5215 K dep z) ((N : ℝ≥0) • G.wt dep s t) P E)
        ≤ (((N : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) * (N * K.aux_sym_5656 52) :=
          mul_le_mul_of_nonneg_left hdy (by positivity)
      _ = K.aux_sym_5656 52 := by
        have : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
        push_cast
        field_simp
  have hnorm : w.aux_decl_3 = ProbabilityTheory.gaussianReal 0 (aux_sym_2804 w ^ 2).toNNReal :=
    aux_sym_5952.normal E _ _ hU hF
  set v : ℝ≥0 := (aux_sym_2804 w ^ 2).toNNReal with h_step_46596
  have aux_sym_6589 : K.lam ^ 2 / 12 ≤ (v : ℝ) := by
    have h_step_8739 : aux_sym_2804 w ^ 2 =
        ∑ x, ∑ y, (G.wt (n := n) dep s t x : ℝ) * aux_decl_156 (AuxStruct196 dep) n K.S.κ x y * G.wt dep s t y := by
      rw [← aux_sym_10020.aux_sym_2604]
      exact aux_sym_5952.gram E _ _ _ hU hF
    obtain ⟨β, hβ⟩ := hw.2
    have hq4 := sum_le_of_nnreal_lem_17 (fun l => (hS.fld_1694 l).2) K.S.κ K.S.fld_2906 s t β hβ
    rw [h_step_46596, Real.coe_toNNReal _ (sq_nonneg _), h_step_8739]
    obtain ⟨aux_sym_5336, -⟩ := hK.aux_sym_10288
    linarith
  have aux_sym_10642 : (0 : ℝ) < v := lt_of_lt_of_le (by positivity) aux_sym_6589
  have h_step_33717 : 0 < v := by exact_mod_cast aux_sym_10642
  have hsq : K.lam / 2 ≤ Real.sqrt v * Real.sqrt (2 * Real.pi) := by
    rw [← Real.sqrt_mul aux_sym_10642.le]
    apply Real.le_sqrt_of_sq_le
    nlinarith [Real.pi_gt_three]
  have h_step_12763 : K.lam / 2 ≤ Real.sqrt (2 * Real.pi * v) := by
    rw [mul_comm (2 * Real.pi), Real.sqrt_mul aux_sym_10642.le]
    exact hsq
  have aux_sym_5024 : y'.step ((l : ℝ) / N) = y.step l := by
    rw [h_step_7367, aux_sym_6440.aux_sym_10291 (inv_ne_zero h_step_7190.ne')]
    congr 1
    have : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
    push_cast
    field_simp
  have hr := hK.aux_lt_lem_457 35
  have hR := h_step_44574 _ (A.auxDef_6224 P y') w v (K.aux_sym_5656 52) (K.aux_sym_5656 35) ((l : ℝ) / N) h_step_33717 hr hnorm hd
  rw [AuxStruct6.aux_sym_4084, aux_sym_5024] at hR
  have hshift : AuxStruct315.aux_decl_247 (w.step ((l : ℝ) / N)) (w.step b) ≤ 2 * h / K.lam := by
    refine (aux_le_lem_1461 w _ _).trans ?_
    rw [h_step_44478 _ w v h_step_33717 hnorm, h_step_44478 _ w v h_step_33717 hnorm]
    refine (h_step_38920 _ _ _ (Real.sqrt_pos.2 aux_sym_10642)).trans ?_
    have hh : 0 ≤ h := (abs_nonneg _).trans hl
    rw [div_le_div_iff₀ (lt_of_lt_of_le (by positivity) hsq) aux_sym_6910]
    nlinarith [mul_le_mul_of_nonneg_left hsq hh, mul_le_mul_of_nonneg_right hl aux_sym_6910.le]
  have h_step_28292 : K.aux_sym_5656 52 / K.aux_sym_5656 35 = 1 / (K.Q : ℝ) ^ 17 := by
    rw [div_eq_div_iff hr.ne' (hK.aux_lt_lem_883 17).ne',
      ← hK.aux_eq_lem_9808 (a := 17) (i := 35) (j := 52) rfl]
    ring
  have h_step_49918 : 2 * (K.aux_sym_5656 52 / K.aux_sym_5656 35) ^ 2 = 2 / (K.Q : ℝ) ^ 34 := by
    rw [h_step_28292, div_pow, one_pow, ← pow_mul]
    ring
  have h_step_3470 : 2 * K.aux_sym_5656 35 / Real.sqrt (2 * Real.pi * v) ≤ 4 / (K.Q : ℝ) ^ 35 := by
    rw [div_le_div_iff₀ (lt_of_lt_of_le (by positivity) h_step_12763) (hK.aux_lt_lem_883 35)]
    have h1 := hK.aux_eq_lem_9808 (a := 35) (i := 0) (j := 35) rfl
    rw [aux_sym_190.AuxNs2514.aux_eq_lem_16061] at h1
    linarith
  have h_step_41736 : 2 / (K.Q : ℝ) ^ 34 + 4 / (K.Q : ℝ) ^ 35 ≤ 1 / (K.Q : ℝ) ^ 32 := by
    have h32 := hK.aux_lt_lem_883 32
    have h_step_9980 : (K.Q : ℝ) ^ 34 = (K.Q : ℝ) ^ 2 * (K.Q : ℝ) ^ 32 := by ring
    have h_step_41536 : (K.Q : ℝ) ^ 35 = (K.Q : ℝ) ^ 3 * (K.Q : ℝ) ^ 32 := by ring
    have h_step_21208 : (10000 : ℝ) ≤ (K.Q : ℝ) ^ 2 :=
      calc (10000 : ℝ) = 100 * 100 := by norm_num
        _ ≤ (K.Q : ℝ) * K.Q := mul_le_mul hK.aux_le_lem_3416 hK.aux_le_lem_3416 (by norm_num) hK.aux_lt_lem_1298.le
        _ = (K.Q : ℝ) ^ 2 := by ring
    have h_step_48140 : (1000000 : ℝ) ≤ (K.Q : ℝ) ^ 3 :=
      calc (1000000 : ℝ) = 10000 * 100 := by norm_num
        _ ≤ (K.Q : ℝ) ^ 2 * K.Q := mul_le_mul h_step_21208 hK.aux_le_lem_3416 (by norm_num) (by positivity)
        _ = (K.Q : ℝ) ^ 3 := by ring
    rw [h_step_9980, h_step_41536, ← div_div, ← div_div, ← add_div]
    refine div_le_div_of_nonneg_right ?_ h32.le
    have : 2 / (K.Q : ℝ) ^ 2 ≤ 2 / 10000 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) h_step_21208
    have : 4 / (K.Q : ℝ) ^ 3 ≤ 4 / 1000000 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) h_step_48140
    linarith
  change AuxStruct315.aux_decl_247 (A.aux_sym_27 P (y.step l)) (w.step b) ≤ 1 / (K.Q : ℝ) ^ 32 + 2 * h / K.lam
  calc AuxStruct315.aux_decl_247 (A.aux_sym_27 P (y.step l)) (w.step b)
      ≤ AuxStruct315.aux_decl_247 (A.aux_sym_27 P (y.step l)) (w.step ((l : ℝ) / N)) +
          AuxStruct315.aux_decl_247 (w.step ((l : ℝ) / N)) (w.step b) :=
        AuxStruct315.aux_le_lem_7107 _ _ _
    _ ≤ 1 / (K.Q : ℝ) ^ 32 + 2 * h / K.lam := by linarith

end aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388
