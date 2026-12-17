import Proofs.General.LogNnrealCardDefs
import Proofs.General.CardLe6
import Proofs.Topology.FilterLogNnrealEq

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.E.AuxStruct286
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_5167.E.aux_sym_96 aux_sym_5167.E.AuxNs124
open aux_sym_5167.G (aux_sym_788 AuxStruct196)

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem zmod_lem_45 (hH : zmodDef_167) {dep : ι → ℕ} (N : ℕ) [NeZero N] (z : ι → ℤ) (F : AuxStruct196 dep → auxDef_263)
    (E : AuxStruct196 dep → aux_sym_1797 → ZMod N) (p : ℝ) (hE : zmodDef_125 N F E p) :
    zmodDef_125 N (G.aux_sym_53 dep z F) (fun α ω => G.auxDef_2897 (dep := dep) (fun l => (z l : ZMod N)) (fun α => E α ω) α) p :=
  hH N F E p (G.aux_sym_53 dep z F) (G.auxDef_2897 fun l => (z l : ZMod N)) hE (G.aux_surjective_lem_70 _) fun ω => by
    funext ⟨β, b⟩
    cases b <;> simp [G.auxDef_2897, G.aux_sym_53]

theorem zmod_eq_lem_146 {dep : ι → ℕ} {N q : ℕ} (hq : IsUnit (q : ZMod N)) (aux_sym_9930 : ι → ℕ) (z : ι → ℤ)
    (E : AuxStruct196 dep → aux_sym_1797 → ZMod N) :
    aux_decl_774 q aux_sym_9930 z E = fun α ω => ((if α.2 then hq.unit ^ aux_sym_9930 (G.aux_sym_788.aux_sym_73 α.1) else 1 : (ZMod N)ˣ) : ZMod N) *
      G.auxDef_2897 (dep := dep) (fun l => (z l : ZMod N)) (fun α => E α ω) α := by
  funext ⟨β, b⟩ ω
  cases b <;> simp [aux_decl_774, G.auxDef_2897, G.aux_sym_53]

theorem sum_le_of_nnreal_lem_17 {n : ℕ} {dep : ι → ℕ} (h_step_32633 : ∀ l, dep l ≤ n) (κ : ℝ) (hκ : 0 ≤ κ)
    (s t : aux_sym_788 dep → ℝ≥0) (β : aux_sym_788 dep) (hβ : 1 / 2 ≤ s β ∨ 1 / 2 ≤ t β) :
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
    calc κ / 4 ≤ (u : ℝ) * (((G.aux_sym_788.aux_decl_404 β : ℕ) + 1) * κ) * u := by
          have h1 : κ ≤ ((G.aux_sym_788.aux_decl_404 β : ℕ) + 1) * κ := le_mul_of_one_le_left hκ (by linarith [(Nat.cast_nonneg _ : (0 : ℝ) ≤ (G.aux_sym_788.aux_decl_404 β : ℕ))])
          nlinarith [mul_le_mul hu' hu' (by norm_num) (by linarith)]
      _ = (G.wt (n := n) dep s t x₀ : ℝ) * aux_decl_156 (AuxStruct196 dep) n κ x₀ x₀ * G.wt dep s t x₀ := by rw [hw, hg]
      _ ≤ ∑ y, (G.wt (n := n) dep s t x₀ : ℝ) * aux_decl_156 (AuxStruct196 dep) n κ x₀ y * G.wt dep s t y :=
          Finset.single_le_sum (fun y _ => hnn x₀ y) (Finset.mem_univ _)
      _ ≤ _ := Finset.single_le_sum (f := fun x => ∑ y, (G.wt (n := n) dep s t x : ℝ) * aux_decl_156 (AuxStruct196 dep) n κ x y *
            G.wt dep s t y) (fun x _ => Finset.sum_nonneg fun y _ => hnn x y) (Finset.mem_univ _)
  rcases hβ with h | h
  · exact key false (s β) h rfl
  · exact key true (t β) h rfl

theorem aux_le_lem_1461 {L : Type*} [aux_sym_7861 L] (w : aux_sym_6440 L) (x x' : ℝ) :
    AuxStruct315.aux_decl_247 (w.step x) (w.step x') ≤ |AuxStruct315.val (w.step x) - AuxStruct315.val (w.step x')| := by
  rcases le_total x x' with h | h
  · rw [AuxStruct315.aux_eq_lem_10867, AuxStruct315.aux_eq_lem_3923 (w.anti h)]
    exact le_abs_self _
  · rw [AuxStruct315.aux_eq_lem_3923 (w.anti h), abs_sub_comm]
    exact le_abs_self _

theorem aux_lem_21300 : auxDef_5421 := by
  intro aux_sym_8572 aux_sym_7541 h_step_46882 aux_sym_7421 A d n ι _ _ K dep τ a hK hS N c z s t y l b h hN hw hy hl
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hH, -⟩ := aux_sym_8572.var
  obtain ⟨-, -, -, -, -, -, -, -, -, h_step_38920, h_step_44478, -, h_step_42370⟩ := aux_sym_8572.steps
  have hM := h_step_46882 K hK
  have hG := aux_sym_7541 K dep τ hK hS
  obtain ⟨h_step_28517, B, hB, hT⟩ := hy
  obtain ⟨h_step_2235, aux_sym_8921⟩ := hM.step c y l h_step_28517
  have aux_sym_6910 := hK.aux_sym_9855
  have hQ := hK.aux_lt_lem_1298
  unfold AuxNs97.AuxNs915 AuxNs1460.AuxNs6603
  refine ⟨h_step_2235, ?_, insert a.q B, ?_, fun P hP h_step_55255 => ?_⟩
  · have h_step_40367 : (100 : ℝ) ≤ K.D₀ := by
      have := hK.aux_le_lem_2126 (i := 0) (j := 60) (by norm_num)
      rw [pow_zero, mul_one] at this
      exact this.trans (hK.aux_sym_1946.trans hK.low.2.2.1)
    push_cast
    linarith
  · calc ((insert a.q B).card : ℝ) ≤ B.card + 1 := by exact_mod_cast Finset.card_insert_le _ _
      _ ≤ c * K.μ + 1 := by linarith
      _ ≤ ((c + 2 : ℕ) : ℝ) * K.μ := by push_cast; nlinarith [hK.aux_le_lem_3133]
  rw [Finset.mem_insert, not_or] at h_step_55255
  refine ⟨h_step_55255.1, fun E hE => ?_⟩
  set E' : AuxStruct196 dep → aux_sym_1797 → ZMod ((P : ℕ) ^ n) := fun α ω => G.auxDef_2897 (dep := dep) (fun l => (z l : ZMod ((P : ℕ) ^ n))) (fun α => E α ω) α with h_step_37010
  have h_step_42058 : zmodDef_125 ((P : ℕ) ^ n) (G.aux_sym_53 dep z a.F) E' (90 * K.π) := zmod_lem_45 hH _ z a.F E _ hE
  have hdy : dist (A.auxDef_6224 P y) (K.S.ζ P E' ((N : ℝ≥0) • G.wt dep s t)) ≤ N * K.aux_sym_5656 52 :=
    hT P hP h_step_55255.2 E' (by exact_mod_cast h_step_42058)
  have aux_sym_8036 : (a.q : ℕ) ≠ (P : ℕ) := fun e => h_step_55255.1 (Subtype.ext e.symm)
  have hq : IsUnit ((a.q : ℕ) : ZMod ((P : ℕ) ^ n)) :=
    (ZMod.isUnit_iff_coprime _ _).2 (Nat.Coprime.pow_right _ ((Nat.coprime_primes a.q.2 P.2).2 aux_sym_8036))
  have h_step_3475 : AuxNs2909 fun ω α => aux_decl_774 (a.q : ℕ) a.aux_sym_9930 z E α ω := (aux_sym_7421 _ _ a.aux_sym_9930 z E hq).1 hE.1
  have hunit : K.S.ζ P (aux_decl_774 (a.q : ℕ) a.aux_sym_9930 z E) (G.wt dep s t) = K.S.ζ P E' (G.wt dep s t) := by
    rw [zmod_eq_lem_146 hq]
    exact K.S.unit P hP E' _ _ h_step_42058.1
  set w := K.S.ζ' P (aux_decl_774 (a.q : ℕ) a.aux_sym_9930 z E) (G.wt dep s t) with h_step_21501
  have h_step_42453 : dist w (K.S.ζ P E' (G.wt dep s t)) ≤ K.S.aux_sym_4936 * ∑ x, (G.wt (n := n) dep s t x : ℝ) := by
    rw [← hunit]
    exact K.S.aux_sym_3679 P hP _ _ h_step_3475
  have h_step_7190 : (0 : ℝ≥0) < N := by exact_mod_cast hN
  set y' : A.M.F := (N : ℝ≥0)⁻¹ • y with h_step_7367
  have hzs : K.S.ζ P E' (G.wt dep s t) = (N : ℝ≥0)⁻¹ • K.S.ζ P E' ((N : ℝ≥0) • G.wt dep s t) := by
    rw [← (K.S.aux_sym_9699 P hP).smul E' _ _ h_step_42058.1, inv_smul_smul₀ h_step_7190.ne']
  have aux_sym_1538 : dist (A.auxDef_6224 P y') (K.S.ζ P E' (G.wt dep s t)) ≤ K.aux_sym_5656 52 := by
    rw [hzs, h_step_7367, aux_sym_279.eq_of_nnreal_lem_449, aux_sym_10020.dist_eq_of_nnreal_lem]
    calc (((N : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) * dist (A.auxDef_6224 P y) (K.S.ζ P E' ((N : ℝ≥0) • G.wt dep s t))
        ≤ (((N : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) * (N * K.aux_sym_5656 52) := mul_le_mul_of_nonneg_left hdy (by positivity)
      _ = K.aux_sym_5656 52 := by
        have : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
        push_cast
        field_simp
  set e := K.aux_sym_5656 52 + K.S.aux_sym_4936 * ∑ x, (G.wt (n := n) dep s t x : ℝ) with h_step_43349
  have aux_sym_5488 : dist (A.auxDef_6224 P y') w ≤ e := by
    calc dist (A.auxDef_6224 P y') w ≤ dist (A.auxDef_6224 P y') (K.S.ζ P E' (G.wt dep s t)) + dist (K.S.ζ P E' (G.wt dep s t)) w :=
          dist_triangle _ _ _
      _ ≤ e := by rw [dist_comm] at h_step_42453; linarith
  have hex := K.S.exact P hP
  have hnorm : w.aux_decl_3 = ProbabilityTheory.gaussianReal 0 (aux_sym_2804 w ^ 2).toNNReal := hex.normal _ _ h_step_3475
  set v : ℝ≥0 := (aux_sym_2804 w ^ 2).toNNReal with h_step_46596
  have aux_sym_6589 : K.lam ^ 2 / 12 ≤ (v : ℝ) := by
    obtain ⟨κ₁, l₁, hz⟩ := hex.zeta
    have h_step_8739 : aux_sym_2804 w ^ 2 = ∑ x, ∑ y, (G.wt (n := n) dep s t x : ℝ) * aux_decl_156 (AuxStruct196 dep) n K.S.κ' x y * G.wt dep s t y := by
      rw [← aux_sym_10020.aux_sym_2604]
      exact hz.gram _ _ _ h_step_3475
    obtain ⟨β, hβ⟩ := hw.2
    have hq4 := sum_le_of_nnreal_lem_17 (fun l => (hS.fld_1694 l).2) K.S.κ' (K.S.fld_2906.trans hK.aux_sym_10288.2.1) s t β hβ
    rw [h_step_46596, Real.coe_toNNReal _ (sq_nonneg _), h_step_8739]
    obtain ⟨aux_sym_5336, aux_sym_5555, -⟩ := hK.aux_sym_10288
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
  have hR := h_step_42370 A P y' w v e (K.aux_sym_5656 35) ((l : ℝ) / N) h_step_33717 hr hnorm aux_sym_5488
  rw [aux_sym_5024] at hR
  have hshift : AuxStruct315.aux_decl_247 (w.step ((l : ℝ) / N)) (w.step b) ≤ 2 * h / K.lam := by
    refine (aux_le_lem_1461 w _ _).trans ?_
    rw [h_step_44478 _ w v h_step_33717 hnorm, h_step_44478 _ w v h_step_33717 hnorm]
    refine (h_step_38920 _ _ _ (Real.sqrt_pos.2 aux_sym_10642)).trans ?_
    have hh : 0 ≤ h := (abs_nonneg _).trans hl
    rw [div_le_div_iff₀ (lt_of_lt_of_le (by positivity) hsq) aux_sym_6910]
    nlinarith [mul_le_mul_of_nonneg_left hsq hh, mul_le_mul_of_nonneg_right hl aux_sym_6910.le]
  have he : e ≤ 2 * K.aux_sym_5656 52 := by
    have hs := (hG.nnreal_fld_5 1 s t hw.1).2
    have h_step_14821 : 100 * K.aux_sym_5656 60 ≤ K.aux_sym_5656 52 := hK.aux_le_lem_760 (by norm_num)
    have h_step_8187 := hK.aux_le_lem_5674
    have hX : K.S.aux_sym_4936 * (K.Q : ℝ) ≤ K.aux_sym_5656 60 := by
      refine le_trans ?_ hK.aux_sym_4936.2
      have : (K.Q : ℝ) ≤ (K.Q : ℝ) ^ 2 := by nlinarith
      exact mul_le_mul_of_nonneg_left this hK.aux_sym_4936.1
    have : K.S.aux_sym_4936 * ∑ x, (G.wt (n := n) dep s t x : ℝ) ≤ K.S.aux_sym_4936 * (2 * K.Q) := mul_le_mul_of_nonneg_left hs hK.aux_sym_4936.1
    rw [h_step_43349]
    linarith [(hK.aux_lt_lem_457 60).le]
  have h_step_28292 : e / K.aux_sym_5656 35 ≤ 2 / (K.Q : ℝ) ^ 17 := by
    rw [div_le_div_iff₀ hr (hK.aux_lt_lem_883 17)]
    have := hK.aux_eq_lem_9808 (a := 17) (i := 35) (j := 52) rfl
    have h2 := mul_le_mul_of_nonneg_right he (hK.aux_lt_lem_883 17).le
    linarith
  have h_step_49918 : 2 * (e / K.aux_sym_5656 35) ^ 2 ≤ 8 / (K.Q : ℝ) ^ 34 := by
    have he0 : 0 ≤ e / K.aux_sym_5656 35 := div_nonneg (le_trans dist_nonneg aux_sym_5488) hr.le
    have h1 := pow_le_pow_left₀ he0 h_step_28292 2
    have h2 : (2 / (K.Q : ℝ) ^ 17) ^ 2 = 4 / (K.Q : ℝ) ^ 34 := by rw [div_pow, ← pow_mul]; norm_num
    rw [h2] at h1
    have h3 : 8 / (K.Q : ℝ) ^ 34 = 2 * (4 / (K.Q : ℝ) ^ 34) := by ring
    rw [h3]
    linarith
  have h_step_3470 : 2 * K.aux_sym_5656 35 / Real.sqrt (2 * Real.pi * v) ≤ 4 / (K.Q : ℝ) ^ 35 := by
    rw [div_le_div_iff₀ (lt_of_lt_of_le (by positivity) h_step_12763) (hK.aux_lt_lem_883 35)]
    have h1 := hK.aux_eq_lem_9808 (a := 35) (i := 0) (j := 35) rfl
    rw [aux_sym_190.AuxNs2514.aux_eq_lem_16061] at h1
    linarith
  have h_step_41736 : 8 / (K.Q : ℝ) ^ 34 + 4 / (K.Q : ℝ) ^ 35 ≤ 1 / (K.Q : ℝ) ^ 32 := by
    have h32 := hK.aux_lt_lem_883 32
    have h_step_9980 : (K.Q : ℝ) ^ 34 = (K.Q : ℝ) ^ 2 * (K.Q : ℝ) ^ 32 := by ring
    have h_step_41536 : (K.Q : ℝ) ^ 35 = (K.Q : ℝ) ^ 3 * (K.Q : ℝ) ^ 32 := by ring
    have h_step_21208 : (10000 : ℝ) ≤ (K.Q : ℝ) ^ 2 :=
      calc (10000 : ℝ) = 100 * 100 := by norm_num
        _ ≤ (K.Q : ℝ) * K.Q := mul_le_mul hK.aux_le_lem_3416 hK.aux_le_lem_3416 (by norm_num) hQ.le
        _ = (K.Q : ℝ) ^ 2 := by ring
    have h_step_48140 : (1000000 : ℝ) ≤ (K.Q : ℝ) ^ 3 :=
      calc (1000000 : ℝ) = 10000 * 100 := by norm_num
        _ ≤ (K.Q : ℝ) ^ 2 * K.Q := mul_le_mul h_step_21208 hK.aux_le_lem_3416 (by norm_num) (by positivity)
        _ = (K.Q : ℝ) ^ 3 := by ring
    rw [h_step_9980, h_step_41536, ← div_div, ← div_div, ← add_div]
    refine div_le_div_of_nonneg_right ?_ h32.le
    have : 8 / (K.Q : ℝ) ^ 2 ≤ 8 / 10000 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) h_step_21208
    have : 4 / (K.Q : ℝ) ^ 3 ≤ 4 / 1000000 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) h_step_48140
    linarith
  show AuxStruct315.aux_decl_247 (A.red P (y.step l)) (w.step b) ≤ 1 / (K.Q : ℝ) ^ 32 + 2 * h / K.lam
  calc AuxStruct315.aux_decl_247 (A.red P (y.step l)) (w.step b)
      ≤ AuxStruct315.aux_decl_247 (A.red P (y.step l)) (w.step ((l : ℝ) / N)) + AuxStruct315.aux_decl_247 (w.step ((l : ℝ) / N)) (w.step b) :=
        AuxStruct315.aux_le_lem_7107 _ _ _
    _ ≤ 1 / (K.Q : ℝ) ^ 32 + 2 * h / K.lam := by linarith

end aux_sym_5167.E.AuxStruct286
