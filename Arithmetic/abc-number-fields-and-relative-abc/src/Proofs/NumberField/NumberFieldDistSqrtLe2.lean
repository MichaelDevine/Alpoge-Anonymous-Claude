import Proofs.General.AuxLemmas1399
import Proofs.General.CardLe14
import Proofs.General.AuxLemmas1356
import Proofs.Topology.FilterNnrealLt

section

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

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 NumberField aux_sym_349

private theorem aux_le_lem_7228 {L : Type*} [Lattice L] [AuxStruct315 L] (a a' b b' : L) :
    AuxStruct315.aux_decl_247 (a ⊔ a') (b ⊔ b') ≤ AuxStruct315.aux_decl_247 a b + AuxStruct315.aux_decl_247 a' b' := by
  have right := AuxStruct315.aux_le_lem_9554 a' b' b
  rw [sup_comm a', sup_comm b'] at right
  linarith [AuxStruct315.aux_le_lem_7107 (a ⊔ a') (b ⊔ a') (b ⊔ b'), AuxStruct315.aux_le_lem_9554 a b a']

private theorem aux_le_lem_6183 {L : Type*} [Lattice L] [AuxStruct315 L] (a a' b b' : L) :
    AuxStruct315.aux_decl_247 (a ⊓ a') (b ⊓ b') ≤ AuxStruct315.aux_decl_247 a b + AuxStruct315.aux_decl_247 a' b' := by
  have right := AuxStruct315.aux_le_lem_9678 a' b' b
  rw [inf_comm a', inf_comm b'] at right
  linarith [AuxStruct315.aux_le_lem_7107 (a ⊓ a') (b ⊓ a') (b ⊓ b'), AuxStruct315.aux_le_lem_9678 a b a']

private theorem aux_le_lem_5470 {A : AuxStruct6} {n : ℕ} {K : aux_sym_190 A n} (hK : K.AuxNs2514) {c c' : ℕ} {X : ℝ}
    (hX : X ≤ ((c : ℝ) + c') * K.D₀) (hcc : c + c' ≤ K.Q ^ 9) :
    2 * X / (1 / (K.Q : ℝ) ^ 60) ≤ K.μ := by
  have h_step_35289 : (c : ℝ) + c' ≤ (K.Q : ℝ) ^ 9 := by exact_mod_cast hcc
  have hD := hK.aux_lt_lem_780
  have hq := hK.aux_lt_lem_883 60
  have h_step_256 := hK.aux_le_lem_2126 (i := 9) (j := 20) (by norm_num)
  have h_step_46337 := (hK.aux_lt_lem_883 9).le
  have e1 : (K.Q : ℝ) ^ 20 * K.D₀ ≤ K.μ / (K.Q : ℝ) ^ 60 :=
    calc (K.Q : ℝ) ^ 20 * K.D₀ ≤ K.S.η * K.μ := hK.aux_le_lem_1147
      _ ≤ 1 / (K.Q : ℝ) ^ 60 * K.μ := mul_le_mul_of_nonneg_right hK.tr.2 hK.aux_le_lem_9047
      _ = K.μ / (K.Q : ℝ) ^ 60 := by ring
  have e2 : (K.Q : ℝ) ^ 20 * K.D₀ * (K.Q : ℝ) ^ 60 ≤ K.μ := (le_div_iff₀ hq).1 e1
  have aux_sym_7858 : 2 * X ≤ (K.Q : ℝ) ^ 20 * K.D₀ := by
    have aux_sym_755 : 2 * (((c : ℝ) + c') * K.D₀) ≤ (K.Q : ℝ) ^ 20 * K.D₀ := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by linarith) hD.le
    linarith
  rw [div_div_eq_mul_div, div_one]
  exact (mul_le_mul_of_nonneg_right aux_sym_7858 hq.le).trans e2

theorem aux_lem_29892 : auxDef_8841 := by
  intro aux_sym_4862 A n ι _ _ K dep τ a hK _ T T' U U' ϱ h_step_25787 c c' hT
  have aux_sym_1167 := aux_sym_4862 K.S
  obtain ⟨h_step_51267, aux_sym_3391, aux_sym_4469⟩ := hT
  have hD := hK.aux_lt_lem_780
  have hμ := hK.aux_le_lem_9047
  refine ⟨fun h_step_2350 hc => ?_, fun hT' hcc => ?_⟩
  · have hc' : (c : ℝ) ≤ c' := by exact_mod_cast hc
    exact ⟨h_step_51267, aux_sym_3391.trans (mul_le_mul_of_nonneg_right hc' hD.le),
      aux_sym_1167.mono aux_sym_4469 (mul_le_mul_of_nonneg_right hc' hμ) fun P _ hP E hE => (hP E hE).trans h_step_2350⟩
  obtain ⟨h_step_21062, h_step_47367, h_step_5355⟩ := hT'
  obtain ⟨hsum, hsup, hinf, bsup, h_step_11869⟩ := K.S.aux_sym_8186.box.sup T T' h_step_51267 h_step_21062
  have hε : (0 : ℝ) < 1 / (K.Q : ℝ) ^ 60 := by
    have := hK.aux_lt_lem_883 60
    positivity
  have hX : 4 - A.aux_sym_377 T - A.aux_sym_377 T' ≤ ((c : ℝ) + c') * K.D₀ := by linarith
  have h_step_40890 := aux_le_lem_5470 hK hX hcc
  have count : (c : ℝ) * K.μ + c' * K.μ + 2 * (4 - A.aux_sym_377 T - A.aux_sym_377 T') / (1 / (K.Q : ℝ) ^ 60) ≤
      ((c + c' + 1 : ℕ) : ℝ) * K.μ := by
    push_cast
    linarith
  have h_step_43459 := aux_sym_1167.and (aux_sym_1167.and aux_sym_4469 h_step_5355) (aux_sym_1167.fld_937 bsup hsum hε)
  have h_step_31289 := aux_sym_1167.and (aux_sym_1167.and aux_sym_4469 h_step_5355) (aux_sym_1167.fld_937 h_step_11869 hsum hε)
  refine ⟨⟨AuxStruct6.aux_lem_28282 h_step_51267 h_step_21062, ?_, aux_sym_1167.mono h_step_43459 count fun P _ hP E hE => ?_⟩,
    ⟨AuxStruct6.aux_lem_2807 h_step_51267 h_step_21062, ?_, aux_sym_1167.mono h_step_31289 count fun P _ hP E hE => ?_⟩⟩
  · push_cast
    linarith
  · linarith [aux_le_lem_7228 (A.aux_sym_27 P T) (A.aux_sym_27 P T') (U P E) (U' P E),
      AuxStruct315.aux_le_lem_7107 (A.aux_sym_27 P (T ⊔ T')) (A.aux_sym_27 P T ⊔ A.aux_sym_27 P T') (U P E ⊔ U' P E),
      hP.1.1 E hE, hP.1.2 E hE, hP.2]
  · push_cast
    linarith
  · linarith [aux_le_lem_6183 (A.aux_sym_27 P T) (A.aux_sym_27 P T') (U P E) (U' P E),
      AuxStruct315.aux_le_lem_7107 (A.aux_sym_27 P (T ⊓ T')) (A.aux_sym_27 P T ⊓ A.aux_sym_27 P T') (U P E ⊓ U' P E),
      hP.1.1 E hE, hP.1.2 E hE, hP.2]

end aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 NumberField aux_sym_349
open aux_sym_5167.E (auxDef_263 AuxNs6477 aux_sym_10349 auxDef_1178 zmodDef_125)
open aux_sym_5167.E.AuxStruct286 (aux_sym_387 nnrealDef_157)
open aux_sym_5167.G (aux_sym_788 AuxStruct196)

variable {A : AuxStruct6} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : aux_sym_190 A n}
  {dep : ι → ℕ} {τ : ι → ℝ≥0}

private theorem nnreal_lem_65 (hR : AuxNs5326) (hF : AuxNs4971) {a : AuxNs97 K dep τ} (hK : K.AuxNs2514)
    (V : a.AuxNs3819) {g : aux_sym_4202} {z : ι → K.C → ℤ} {s t : aux_sym_788 dep → ℝ≥0} (hst : ∀ β, s β ≤ 1 ∧ t β ≤ 1)
    (hoff : aux_sym_10349 (auxDef_1178 g a.F) (aux_sym_387 (auxDef_1630 K dep z) a.F) K.π) :
    K.aux_sym_8586 a.F (auxDef_5215 K dep z) (((1 : ℕ) : ℝ≥0) • G.wt dep s t) (g • V.x s t) ((1 : ℕ) * K.aux_sym_5656 52)
      90 1 := by
  obtain ⟨h₀, -, -, aux_sym_3375, -⟩ := (hF K).2 dep z 0
  rw [h₀, zero_add] at aux_sym_3375
  have h_step_18213 : aux_sym_10349 (auxDef_1178 g a.F) (aux_sym_387 (auxDef_1630 K dep z) a.F) (((1 : ℕ) : ℝ) * K.π) := by
    rwa [Nat.cast_one, one_mul]
  have h₁ := (hR K hK a.F (K.aux_sym_6674 (AuxStruct196 dep))).carry a.F (auxDef_1630 K dep z) (auxDef_5215 K dep z) g
    (G.wt dep s t) (V.x s t) (K.aux_sym_5656 60) 99 1 1 a.aux_sym_662.1 h_step_18213 aux_sym_3375 (V.rep s t hst).2.1
  have h₂ := (hR K hK a.F (auxDef_5215 K dep z)).mono _ _ _ _ _ 90 _ 1 h₁
    (hK.aux_le_lem_9100 (i := 52) (j := 60) (by norm_num)) (by norm_num) le_rfl
  simpa using h₂

private theorem of_nnreal_lem_292 (hS : nnrealDef_225) {a : AuxNs97 K dep τ} (hK : K.AuxNs2514)
    (h_step_54327 : AuxNs38 K dep τ) (V : a.AuxNs3819) {g : aux_sym_4202} {z : ι → K.C → ℤ} {s t : aux_sym_788 dep → ℝ≥0} (l : ℤ)
    (hw : nnrealDef_157 s t)
    (h : K.aux_sym_8586 a.F (auxDef_5215 K dep z) (((1 : ℕ) : ℝ≥0) • G.wt dep s t) (g • V.x s t)
      ((1 : ℕ) * K.aux_sym_5656 52) 90 1) :
    a.AuxNs915 (A.aux_decl_657 g ((V.x s t).step l)) (aux_sym_4865 K z s t l) (1 / (K.Q : ℝ) ^ 32) 3 := by
  have h₁ := hS a hK h_step_54327 1 1 z s t (g • V.x s t) l (l : ℝ) 0 one_pos hw h (by simp)
  have e : (1 / (K.Q : ℝ) ^ 32 + 2 * 0 / K.lam) = 1 / (K.Q : ℝ) ^ 32 := by simp
  rw [e] at h₁
  exact h₁

theorem aux_lem_20956 : auxDef_11218 := by
  intro hR hF hP hS hO A n ι _ _ K dep τ a hK h_step_54327 V
  have aux_sym_864 : ∀ (g : aux_sym_4202) z s t (l : ℤ), nnrealDef_157 s t →
      aux_sym_10349 (auxDef_1178 g a.F) (aux_sym_387 (auxDef_1630 K dep z) a.F) K.π →
      a.AuxNs915 (A.aux_decl_657 g ((V.x s t).step l)) (aux_sym_4865 K z s t l) (1 / (K.Q : ℝ) ^ 32) 3 ∧
      (s ≤ t → a.AuxNs915 (A.aux_decl_657 g ((V.x s t).step l)) (aux_sym_4865 K 0 s t l) (1 / (K.Q : ℝ) ^ 32) 3) := by
    intro g z s t l hw hoff
    have hrp := nnreal_lem_65 hR hF hK V hw.1 hoff
    refine ⟨of_nnreal_lem_292 hS hK h_step_54327 V l hw hrp, fun hle => of_nnreal_lem_292 hS hK h_step_54327 V l hw ?_⟩
    exact hP K hK a.F z 0 s t _ _ _ _ _ (fun β => Or.inl (hle β)) hrp
  have hadm : ∀ x, a.AuxNs149 x → expDef_79 K a.q a.aux_sym_9930 2 x.y := fun x hx l I =>
    (hx.1 l I).trans (by gcongr; norm_num)
  refine ⟨aux_sym_864, fun x hx => ⟨(aux_sym_864 (a.mv x.y) x.y x.s x.t _ hx.2 (a.fld_1858 x.y (hadm x hx))).1,
    ?_⟩⟩
  have hrp := nnreal_lem_65 hR hF hK V hx.2.1 (a.fld_1858 x.y (hadm x hx))
  have h_step_3053 := V.aux_sym_3054 x.s x.t x.β
  have hb : |((V.aux_sym_5807 x.s x.t x.β : ℤ) : ℝ) / ((1 : ℕ) : ℝ) - x.β * K.sig| ≤ 2 * K.aux_sym_5656 4 := by
    rw [Nat.cast_one, div_one, abs_le]
    constructor <;> linarith [h_step_3053.1, h_step_3053.2]
  have h₁ := hS a hK h_step_54327 1 1 x.y x.s x.t _ _ _ _ one_pos hx.2 hrp hb
  have e : 2 * (2 * K.aux_sym_5656 4) / K.lam = 4 / (K.Q : ℝ) ^ 4 := by
    rw [aux_sym_190.AuxNs2514.aux_eq_lem_12762]
    field_simp [hK.aux_sym_9855.ne', (hK.aux_lt_lem_883 4).ne']
    ring
  have h32 : 1 / (K.Q : ℝ) ^ 32 ≤ 1 / (K.Q : ℝ) ^ 4 :=
    one_div_le_one_div_of_le (hK.aux_lt_lem_883 4) (hK.aux_le_lem_42 (by norm_num))
  have hle : 1 / (K.Q : ℝ) ^ 32 + 2 * (2 * K.aux_sym_5656 4) / K.lam ≤ 5 / (K.Q : ℝ) ^ 4 := by
    rw [e]
    have : 1 / (K.Q : ℝ) ^ 4 + 4 / (K.Q : ℝ) ^ 4 = 5 / (K.Q : ℝ) ^ 4 := by ring
    linarith
  exact (hO a hK h_step_54327 _ (V.val x) _ (V.aux_sym_3124 x) _ _ _ _ h₁).1 hle le_rfl

end aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020

namespace AuxNs1772

theorem aux_le_lem_2336 (A : AuxStruct6) (T : A.M.Sub Unit) : aux_sym_2804 (aux_sym_6440.aux_sym_294 T).aux_sym_2728 ≤ 1 := by
  have hm : aux_sym_4249.aux_sym_127 (A.M.Sub Unit) = 1 := A.aux_sym_127
  have h₁ := aux_sym_6440.aux_le_lem_2853 hm (aux_sym_6440.aux_sym_294 T)
  have h₂ : aux_sym_2804 (aux_sym_6440.aux_sym_294 T) ^ 2 ≤ 1 := (aux_sym_6440.aux_eq_lem_10643 T).trans_le ((aux_sym_6440.aux_sym_630 T).trans_eq hm)
  exact h₁.trans ((sq_le_one_iff₀ (aux_sym_6881 _)).1 h₂)

theorem aux_lem_8927 {A : AuxStruct6} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : aux_sym_190 A n}
    {dep : ι → ℕ} {τ : ι → ℝ≥0} (a : AuxNs97 K dep τ) {z : ι → K.C → ℤ} (hz : a.aux_sym_7570 z) :
    expDef_79 K a.q a.aux_sym_9930 2 z := fun l I =>
  (hz l I).trans (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))

end AuxNs1772

open AuxNs1772

theorem aux_lem_8325 : auxDef_8748 := by
  intro aux_sym_6500 aux_sym_2777 aux_sym_9893 aux_sym_10065 A n ι _ _ K dep τ a hK hS V z x hz hx aux_sym_2965
  have aux_sym_8186 := aux_sym_2777 K hK
  have aux_sym_10918 := aux_sym_6500 K.S a.F
  obtain ⟨h_step_33896, aux_sym_8921, h_step_17052⟩ := aux_sym_10065 a hK hS V x hx aux_sym_2965
  have h_step_20049 : K.aux_sym_7899 (((1 : ℕ) : ℝ≥0) • aux_sym_6440.aux_sym_294 (x.eval V.val)) :=
    (aux_sym_8186.ind 1 _ 0 h_step_33896 aux_sym_8921 hK.aux_le_lem_9556 (aux_sym_8186.mono 0 1 0 aux_sym_8186.zero zero_le_one)).1
  have h_step_27897 := aux_sym_8186.mv (a.mv z)⁻¹ _ h_step_20049.1
  have hmid := h_step_27897.2.2.2.2 h_step_20049
  have hinv := ((aux_sym_9893 K).2 dep z 0).2.2.1
  have h_step_1037 := ((aux_sym_9893 K).2 dep (-z) 0).2.2.2.1.1
  have h_step_29594 : K.S.auxDef_12039 a.F (((1 : ℕ) : ℝ≥0) • aux_sym_6440.aux_sym_294 (x.eval V.val))
      (((1 : ℕ) : ℝ) / (K.Q : ℝ) ^ 15) (10 * K.π + K.π) ((K.Q : ℝ) ^ 10 * K.μ) :=
    aux_sym_10918.mono _ _ _ _ _ _ _ (h_step_17052 1) le_rfl (by linarith [hK.aux_sym_10912.1])
      (mul_le_mul_of_nonneg_right (hK.aux_le_lem_42 (by norm_num)) hK.aux_le_lem_9047)
  have h_step_45126 := aux_sym_10918.move (auxDef_1630 K dep z) (auxDef_1630 K dep (-z)) (a.mv z) _ _ _ _ _ a.aux_sym_662.1
    (a.fld_1858 z (aux_lem_8927 a hz)) h_step_1037 hinv h_step_29594
  have htop := a.top _ _ hmid (by positivity) h_step_45126
  have hvol : (A.aux_sym_68 a.q).aux_sym_10069 (a.mv z • a.Λ) = 0 := (A.aux_eq_lem_12039 a.q (a.mv z) a.Λ).1.trans a.aux_sym_10069
  have h₃ := K.S.aux_sym_8186.twist.ind a.q (a.mv z • a.Λ) (x.eval V.val) ((1 : ℕ) : ℝ≥0) hvol
  have h₁ := (K.S.aux_sym_8186.twist.inv a.q (a.mv z) a.Λ).2 _ hmid.1
  rw [smul_inv_smul, h₃] at h₁
  have hΨ : a.auxDef_140 z (x.eval V.val) =
      -A.logDef_120 a.q a.Λ ((a.mv z)⁻¹ • ((1 : ℕ) : ℝ≥0) • aux_sym_6440.aux_sym_294 (x.eval V.val)) := by
    rw [← h₁]
    simp [AuxNs97.auxDef_140]
  have hn : aux_sym_2804 ((a.mv z)⁻¹ • ((1 : ℕ) : ℝ≥0) • aux_sym_6440.aux_sym_294 (x.eval V.val)).aux_sym_2728 ≤ 1 := by
    rw [h_step_27897.2.1, aux_sym_6440.eq_of_nnreal_lem_268, aux_eq_lem_14871]
    simpa using aux_le_lem_2336 A (x.eval V.val)
  have aux_sym_5952 := hK.aux_lt_lem_956
  have e₁ : K.aux_sym_5656 10 * K.J * aux_sym_2804 ((a.mv z)⁻¹ • ((1 : ℕ) : ℝ≥0) • aux_sym_6440.aux_sym_294 (x.eval V.val)).aux_sym_2728 ≤
      K.aux_sym_5656 10 * K.J := mul_le_of_le_one_right (mul_nonneg (hK.aux_lt_lem_457 10).le aux_sym_5952.le) hn
  have e₂ : (K.Q : ℝ) ^ 11 * K.lam * K.J * (((1 : ℕ) : ℝ) / (K.Q : ℝ) ^ 15) = K.aux_sym_5656 4 * K.J := by
    have := hK.aux_lt_lem_883 15
    have := hK.aux_lt_lem_883 4
    simp only [aux_sym_190.aux_sym_5656, aux_sym_190.lam, Nat.cast_one]
    field_simp
  have e₃ : K.aux_sym_5656 10 + K.aux_sym_5656 4 + K.aux_sym_5656 40 ≤ K.aux_sym_5656 2 := by
    linarith [hK.aux_le_lem_9100 (i := 3) (j := 10) (by norm_num), hK.aux_le_lem_9100 (i := 3) (j := 4) (by norm_num),
      hK.aux_le_lem_9100 (i := 3) (j := 40) (by norm_num), hK.aux_le_lem_760 (i := 2) (j := 3) (by norm_num),
      hK.aux_lt_lem_457 3]
  have e₄ := mul_le_mul_of_nonneg_right e₃ aux_sym_5952.le
  rw [hΨ]
  linarith

end aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388

end

end
