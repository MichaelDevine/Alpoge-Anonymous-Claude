module

public import Proofs.Measure.MeasureZmodEventuallyLe19
public import Proofs.Measure.MeasureZmodEventuallyEq7

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs284
open aux_sym_10020

variable {A : aux_sym_279} {d : AuxNs273 A} {C : ℝ} {n C₀ : ℕ}

theorem aux_lem_20571 {s : Sc} {𝒮 : AuxStruct302 A n C₀ s} {x} {z ε ε' D D' : ℝ}
    (h : zmodDef_297 d 𝒮 x z ε D) (hε : ε ≤ ε') (hD : D ≤ D') : zmodDef_297 d 𝒮 x z ε' D' := fun L hL => by
  obtain ⟨y, hy, hl⟩ := h L hL
  exact ⟨y, hy.mono le_rfl hD, hl.mono hε hε⟩

theorem log_le_lem_347 {z : ℝ} (hz : 0 ≤ z) :
    1 ≤ expDef_26 z ∧ z / 2 - 1 ≤ Real.log (expDef_26 z) ∧ Real.log (expDef_26 z) ≤ z / 2 := by
  have h1 : (1 : ℝ) ≤ Real.exp (z / 2) := Real.one_le_exp (by linarith)
  have hQ : (1 : ℝ) ≤ expDef_26 z :=
    by exact_mod_cast Nat.le_floor (by exact_mod_cast h1 : ((1 : ℕ) : ℝ) ≤ _)
  have below : Real.exp (z / 2) < expDef_26 z + 1 := Nat.lt_floor_add_one _
  have e2 := Real.add_one_le_exp (1 : ℝ)
  refine ⟨by exact_mod_cast hQ, ?_, ?_⟩
  · rw [Real.le_log_iff_exp_le (by linarith), Real.exp_sub, div_le_iff₀ (Real.exp_pos 1)]
    nlinarith
  · exact (Real.log_le_log (one_pos.trans_le hQ) (Nat.floor_le (by linarith))).trans_eq
      (Real.log_exp _)

variable (hA : aux_decl_646 d C) (h₀ : 10 ≤ C₀)
include hA h₀

theorem aux_sym_166 : ∀ᶠ s : Sc in aux_decl_282, ∀ (𝒮 : AuxStruct302 A n C₀ s) x (y : A.M.F) (L : aux_sym_1797 → ℤ)
    (z ς e ε D : ℝ), (∀ p, Eqv (x p) ∧ Le (x p) (aux_sym_9505 (𝒮 p).W)) → s.AuxNs4597 n C₀ ≤ z →
    AuxNs131 s.J z L → IsRat d y (s.t + 1) D → AuxNs1031 𝒮 ς e y x L → ς ≤ ε → e + s.aux_sym_1530 1 ≤ ε →
    zmodDef_297 d 𝒮 x z ε D := by
  filter_upwards [AuxNs131.aux_sym_1480 n (C₀ := C₀) (by omega), eventually_le_lem_57 (A := A) (n := n) h₀ 1]
    with s aux_sym_1480 aux_sym_3679 𝒮 x y L z ς e ε D hx hz hL hy lift h_step_43546 he L' hL'
  obtain ⟨g, hg⟩ := hL.conj hL'
  exact ⟨g • y, hy.g hA g, (aux_sym_3679 𝒮 ς e _ x _ L' hx (aux_sym_1480 z L' hz hL') hg
    (lift.g (fun p => (hx p).1) hL.aux_decl_367 g)).mono h_step_43546 he⟩

theorem eventually_dist_le_lem_24 (C₁ : ℕ) : ∃ C' : ℕ, ∀ᶠ s : Sc in aux_decl_282, ∀ (𝒮 : AuxStruct302 A n C₀ s) (j : ℕ)
    (α z ς e ε D : ℝ) (L : aux_sym_1797 → ℤ) (w : A.M.F) (u : ∀ p, (𝒮 p).W.M.F), j < n →
    α ∈ Set.Icc (0 : ℝ) 1 → s.AuxNs4597 n C₀ ≤ z → AuxNs131 s.J z L → IsRat d w (s.lam ^ C₁) D →
    D ≤ 2 * s.J ^ 2 → (AuxNs6603 ς fun p => dist (A.auxDef_6224 p.1 w) ((𝒮 p).aux_decl_62 (u p)) ≤ e) →
    (∀ p E, aux_sym_7357 s E L → dist (aux_decl_921 L (u p)) ((𝒮 p).T.aux_sym_10526 j α E) ≤ s.aux_sym_1530 1) →
    ς + s.aux_sym_1530 1 ≤ ε → e + 4 * s.aux_sym_1530 1 ≤ ε → ε ≤ 1 / 2 →
    zmodDef_297 d 𝒮 (fun p => (𝒮 p).T.aux_sym_10526 j α) z ε (D + s.lam ^ C') := by
  obtain ⟨C', hC'⟩ := eventually_dist_le_lem_13 (n := n) hA h₀ (C₁ + 1)
  refine ⟨C', ?_⟩
  filter_upwards [hC', eventually_eq_zero_lem_3 (n := n) hA h₀ 1, aux_sym_166 (n := n) hA h₀,
    AuxNs131.aux_sym_1480 n (C₀ := C₀) (by omega), eventually_lt_lem_7, eventually_le_lem_19 1, eventually_lem_24, aux_lem_1510 (n + 1)]
    with s proj clip move aux_sym_1480 ⟨_, _, tpos, anti⟩ hl aux_sym_3054 ht 𝒮 j α z ς e ε D L w u hj hα hz hL hw hD
      aux_sym_3679 hpr h_step_43546 he hε
  obtain ⟨w', hw', -, red⟩ := proj 𝒮 L w _ D u hL.aux_decl_367 hw (pow_le_pow_right₀ hl C₁.le_succ) hD
  have small : s.aux_sym_1530 (C₁ + 1) ≤ s.aux_sym_1530 1 := anti (by omega)
  have lift : AuxNs1031 𝒮 (ς + s.aux_sym_1530 (C₁ + 1)) (e + s.aux_sym_1530 (C₁ + 1) + s.aux_sym_1530 1) w'
      (fun p => (𝒮 p).T.aux_sym_10526 j α) L := AuxNs6603.mono (aux_sym_3679.aux_decl_400 red) le_rfl fun p ⟨h₁, h₂⟩ E hE => by
    have h₃ := hpr p E hE
    rw [← (𝒮 p).dist_eq_lem_118] at h₃
    linarith [dist_triangle (A.auxDef_6224 p.1 w') ((𝒮 p).aux_decl_62 (aux_decl_921 L (u p)))
      ((𝒮 p).aux_decl_62 ((𝒮 p).T.aux_sym_10526 j α E))]
  have one : √(n * aux_sym_197 s.aux_sym_36) ≤ 1 := by
    have hu : s.t⁻¹ * s.t = 1 := inv_mul_cancel₀ (by linarith)
    have : (n : ℝ) * s.t⁻¹ ^ 2 ≤ 1 := by nlinarith [inv_pos.2 (by linarith : 0 < s.t)]
    exact Real.sqrt_le_one.2 ((mul_le_mul_of_nonneg_left aux_sym_3054.aux_sym_5122 n.cast_nonneg).trans this)
  obtain ⟨y, hy, aux_sym_4173⟩ := clip 𝒮 _ _ _ _ w' _ L (fun p E hE => ⟨((𝒮 p).T.aux_sym_8891 j hj α hα E hE).1,
    (aux_le_lem_896 _ hj hα (by linarith [aux_sym_3054.fld_1878, aux_sym_3054.pos]) hE).trans one,
    ((aux_lem_23104 _ hj hα).aux_sym_3123 E hE).aux_sym_181⟩) (aux_sym_1480 z L hz hL) (by linarith) (by linarith [tpos 1]) hw' lift
  exact move 𝒮 _ y L z _ _ ε _ (fun p => ⟨(aux_lem_23104 _ hj hα).eqv, aux_lem_10294 _ hj hα⟩) hz hL hy aux_sym_4173
    (by linarith) (by linarith)

set_option maxHeartbeats 400000 in
theorem aux_decl_394 (C₁ : ℝ) (κ : ℕ) : ∃ C' : ℕ, ∀ᶠ s : Sc in aux_decl_282, ∀ (𝒮 : AuxStruct302 A n C₀ s) (j k : ℕ),
    j < n → 5 ≤ k → k ≤ 2 * s.t ^ κ → ∀ α z ε₁ ε₂ D₁ D₂ : ℝ, 30 * s.AuxNs4597 n C₀ ≤ z →
    z ≤ C₁ * s.J → 1 / 2 ≤ α → α ≤ 1 →
    zmodDef_297 d 𝒮 (fun p => (𝒮 p).T.aux_sym_10526 j α) (z / 2 + s.AuxNs4597 n C₀) ε₁ D₁ →
    zmodDef_297 d 𝒮 (fun p => (𝒮 p).T.G j) (z - Real.log (expDef_26 z)) ε₂ D₂ →
    k * (ε₁ + ε₂) ≤ √(aux_sym_197 s.aux_sym_36) / (16 * √n * √s.t) → D₁ ≤ s.J ^ 2 / 2 → D₂ ≤ s.J ^ 2 / 2 →
    zmodDef_297 d 𝒮 (fun p => (𝒮 p).T.aux_sym_10526 j (α - 1 / k)) z
      (ε₁ + ε₂ + 2 * s.aux_sym_36 * √(aux_sym_197 s.aux_sym_36) / k + s.aux_sym_5656 (κ + 5))
      (D₁ + D₂ + s.AuxNs336 * Real.log (expDef_26 z) + s.lam ^ C') := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨0, Filter.Eventually.of_forall fun s 𝒮 j k hj => absurd hj j.not_lt_zero⟩
  obtain ⟨C₂, fibre⟩ := aux_lem_28257 hA h₀ C₁ κ
  obtain ⟨C₃, aux_sym_9506⟩ := eventually_dist_le_lem_24 (n := n) hA h₀ 4
  refine ⟨C₂ + C₃ + 1, ?_⟩
  filter_upwards [fibre, aux_sym_9506, eventually_log_le_lem n (C₀ := C₀) (by omega), zmod_eventually_le_lem_9 n h₀ 1,
    AuxNs131.aux_sym_1480 n (C₀ := C₀) (by omega), eventually_le_lem_64 hn κ, eventually_lem_24, eventually_le_lem_35, eventually_le_lem_43, eventually_lt_lem_7,
    eventually_le_lem_48 16 (κ + 5), aux_lem_1510 4, aux_lem_28924 2 κ, eventually_le_lem_19 2, eventually_le_lem_51 (2 * C₁) 1, eventually_le_lem_51 2 C₂, eventually_le_lem_14 4,
    eventually_le_lem_39 n (C₀ := C₀) (by omega)]
    with s fibre aux_sym_9506 vars loc aux_sym_1480 ⟨b₁, _, _⟩ aux_sym_3054 h_step_12413 sl ⟨_, _, h_step_47159, _⟩ h_step_23842 ht hlt hl hJC hJ2
      aux_sym_5952 h_step_54901 𝒮 j k hj hk aux_sym_7550 α z ε₁ ε₂ D₁ D₂ hz hzJ hα hα' h_step_23623 h_step_32705 hε h_step_41229 h_step_1551
  have h_step_18726 : 0 ≤ z := by linarith [h_step_54901.1]
  obtain ⟨h_step_8187, -, h_step_6071⟩ := log_le_lem_347 h_step_18726
  have h_step_6634 : 0 ≤ Real.log (expDef_26 z) := Real.log_nonneg (by exact_mod_cast h_step_8187)
  have hk' : (5 : ℝ) ≤ k := by exact_mod_cast hk
  have hk₀ : 1 / (k : ℝ) ≤ 1 / 5 := by gcongr
  have hk₁ : 1 / (k : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by positivity, by linarith⟩
  have hα₁ : α - 1 / k ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith [hk₁.1]⟩
  obtain ⟨l', hl'⟩ := exists_of_finset_lem_3 (2 * ⌊Real.exp (z - Real.log (expDef_26 z))⌋₊ + 1)
    {expDef_77 (z / 2 + s.AuxNs4597 n C₀) 0}
  have V := vars z 0 l' hz fun e => hl' (Finset.mem_singleton.2 e.symm)
  dsimp only at V
  obtain ⟨hL, shift, hat⟩ := V
  have aux_sym_7779 := aux_lem_12322 (J := s.J) (z := z / 2 + s.AuxNs4597 n C₀) (by linarith) (by linarith) 0
  have sY := aux_lem_12322 (J := s.J) (z := z - Real.log (expDef_26 z)) (by linarith) (by linarith) l'
  obtain ⟨y₁, r₁, l₁⟩ := h_step_23623 _ aux_sym_7779
  obtain ⟨y₂, r₂, l₂⟩ := h_step_32705 _ sY
  generalize aux_decl_140 (z / 2 + s.AuxNs4597 n C₀) 0 = X at *
  generalize aux_decl_140 (z - Real.log (expDef_26 z)) l' = Y at *
  choose g hg using fun v : Fin k => shift (aux_sym_118 k v) (by
    rw [aux_sym_118, Int.cast_neg, abs_neg, Int.cast_natCast, abs_of_nonneg v.1.cast_nonneg]
    exact (show ((v : ℕ) : ℝ) ≤ k by exact_mod_cast v.2.le).trans (aux_sym_7550.trans hlt))
  choose E' h_step_8013 h_step_47024 h_step_37805 using hat
  choose E₁ E₂ u₁₂ aux_sym_3679 proj using fun p : aux_sym_4191 C₀ s.J => loc p (𝒮 p).W ((𝒮 p).T.aux_sym_10526 j (α - 1 / k))
    ((𝒮 p).T.aux_sym_10526 j (1 / k)) _ _ _ (E' p) (aux_lem_23104 _ hj hα₁) (aux_lem_23104 _ hj hk₁) (aux_lem_10294 _ hj hα₁)
    (aux_lem_10294 _ hj hk₁) aux_sym_7779.aux_decl_367 sY.aux_decl_367 (aux_sym_1480 z _ (by linarith) hL) (h_step_8013 p) (h_step_47024 p) (h_step_37805 p)
  let U : AuxStruct10 d 𝒮 j k α ε₁ ε₂ D₁ D₂ := ⟨X, Y, aux_sym_7779.aux_decl_367, sY.aux_decl_367, y₁, y₂, r₁, r₂, l₁, l₂, g, E₁, E₂,
    u₁₂, fun p v => of_zmod_lem_96 (by linarith) (u₁₂ p) (aux_sym_3679 p) (hg v)⟩
  obtain ⟨w, hw, red⟩ := fibre 𝒮 j k (expDef_26 z) α ε₁ ε₂ D₁ D₂ U hj hk aux_sym_7550 h_step_8187 (by linarith) hα hα'
    hε h_step_41229 h_step_1551
  have hε₀ : ε₁ + ε₂ ≤ 1 / 80 := by
    by_contra h
    nlinarith [hε.trans b₁]
  have hN : 0 ≤ 2 * s.aux_sym_36 * √(aux_sym_197 s.aux_sym_36) / k := by have := aux_sym_3054.pos; positivity
  have aux_sym_8421 : s.t⁻¹ ≤ 1 / 4 := by rw [one_div]; gcongr
  have hN' : 2 * s.aux_sym_36 * √(aux_sym_197 s.aux_sym_36) / k ≤ 1 / 8 := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith [aux_sym_3054.small, aux_sym_3054.pos, h_step_12413.2, Real.sqrt_nonneg (aux_sym_197 s.aux_sym_36)]
  have aux_sym_3326 : s.aux_sym_5656 (κ + 5) ≤ 1 / 4 :=
    (pow_le_of_le_one (by positivity) (by linarith) (by omega)).trans aux_sym_8421
  have hD : D₁ + D₂ + s.AuxNs336 * Real.log (expDef_26 z) + s.lam ^ C₂ ≤ 2 * s.J ^ 2 := by
    have h₁ := mul_le_mul (show s.AuxNs336 ≤ s.lam from sl.2) (show Real.log (expDef_26 z) ≤ C₁ * s.J by
      linarith) h_step_6634 (by linarith)
    rw [pow_one] at hJC
    nlinarith
  change AuxNs6603 _ (fun p => dist (A.auxDef_6224 p.1 w) ((𝒮 p).aux_decl_62 ((𝒮 p).T.aux_sym_10526 j (α - 1 / k)
    (aux_decl_292 (E₁ p) (E₂ p) (expDef_26 z)) ⊞₂ (𝒮 p).T.aux_sym_10526 j (1 / k) (E₂ p))) ≤ _) at red
  have h_step_31185 := aux_sym_9506 𝒮 j (α - 1 / k) z (ε₁ + ε₂ + 3 * s.aux_sym_1530 1)
    (ε₁ + ε₂ + 12 * s.aux_sym_1530 1 + 2 * s.aux_sym_36 * √(aux_sym_197 s.aux_sym_36) / k)
    (ε₁ + ε₂ + 2 * s.aux_sym_36 * √(aux_sym_197 s.aux_sym_36) / k + s.aux_sym_5656 (κ + 5)) _ _ w _ hj hα₁ (by linarith) hL hw hD red
    proj (by linarith only [h_step_23842, h_step_47159 1, hN]) (by linarith only [h_step_23842, hN])
    (by linarith only [hε₀, hN', aux_sym_3326])
  exact aux_lem_20571 h_step_31185 le_rfl (by linarith [aux_le_lem_10 hl C₂ C₃])

end aux_sym_4249.aux_sym_1256.AuxNs284
