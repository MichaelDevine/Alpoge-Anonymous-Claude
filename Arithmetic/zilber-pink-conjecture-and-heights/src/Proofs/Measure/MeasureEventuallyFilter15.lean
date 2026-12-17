module
public import Proofs.Measure.MeasureZmodEventuallyLe19
public import Proofs.Measure.MeasureZmodEventuallyEq7
public import Proofs.Measure.MeasurePrimeEventuallyDefs2
public import Proofs.Measure.MeasureZmodEventuallyEq3
public import Proofs.Measure.MeasureZmodEventuallyLe8
public import Proofs.Measure.MeasureEventuallyFilter29

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs284
variable [aux_sym_5167.aux_sym_2357.AuxNs34]
open aux_sym_10020
variable {A : aux_sym_279} {d : AuxNs273 A} {C : ℝ} {n C₀ : ℕ}
theorem _root_.aux_sym_5167.aux_sym_2357.aux_lem_20571 {s : Sc} {𝒮 : aux_sym_5167.aux_sym_2357.AuxStruct302 A n C₀ s} {x} {z ε ε' D D' : ℝ} (h : aux_sym_5167.aux_sym_2357.zmodDef_297 d 𝒮 x z ε D) (hε : ε ≤ ε')
    (hD : D ≤ D') : aux_sym_5167.aux_sym_2357.zmodDef_297 d 𝒮 x z ε' D' := fun L hL =>
  let ⟨y, hy, hl⟩ := h L hL
  ⟨y, hy.mono le_rfl hD, hl.mono hε hε⟩
variable (hA : aux_decl_646 d C) (h₀ : 10 ≤ C₀)
include hA h₀
theorem _root_.aux_sym_5167.aux_sym_2357.aux_sym_166
    [aux_sym_5167.aux_sym_2357.aux_sym_5701 (n : ℝ)] [aux_sym_5167.aux_sym_2357.aux_sym_5701 (C₀ : ℝ)] : ∀ᶠ s : Sc in aux_sym_5167.aux_sym_2357.aux_decl_282, ∀ (𝒮 : aux_sym_5167.aux_sym_2357.AuxStruct302 A n C₀ s) x (y : A.M.F) (L : aux_sym_1797 → ℤ) (z ς e ε D : ℝ),
    (∀ p, Eqv (x p) ∧ Le (x p) (aux_sym_9505 (𝒮 p).W)) → s.AuxNs4597 n C₀ ≤ z → AuxNs131 s.J z L → IsRat d y ((aux_sym_5167.aux_sym_2357.aux_decl_268 s) + 1) D →
    aux_sym_5167.aux_sym_2357.AuxNs1031 𝒮 ς e y x L → ς ≤ ε → e + s.aux_sym_1530 1 ≤ ε → aux_sym_5167.aux_sym_2357.zmodDef_297 d 𝒮 x z ε D := by
  filter_upwards [aux_sym_5167.aux_sym_2357.eventually_le_lem_57 (A := A) (n := n) h₀ 1 (aux_sym_5167.aux_sym_2357.aux_sym_326 (by intro _ _; omega)),
    aux_sym_5167.aux_sym_2357.eventually_le_lem_62 n (C₀ := C₀) (by omega)]
    with s aux_sym_3679 aux_sym_1480 𝒮 x y L z ς e ε D hx hz hL hy hl h_step_43546 he L' hL'
  obtain ⟨g, hg⟩ := hL.conj hL'
  exact ⟨g • y, hy.g hA g,
    (aux_sym_3679 𝒮 ς e _ x _ L' hx (aux_sym_1480 z L' hz hL') hg (hl.g (fun p => (hx p).1) hL.aux_decl_367 g)).mono h_step_43546 he⟩
theorem _root_.aux_sym_5167.aux_sym_2357.eventually_dist_le_lem_24 (C₁ : ℕ)
    [aux_sym_5167.aux_sym_2357.aux_sym_5701 (n : ℝ)] [aux_sym_5167.aux_sym_2357.aux_sym_5701 (C₀ : ℝ)] [aux_sym_5167.aux_sym_2357.aux_sym_5701 (C : ℝ)] (h_step_16647 : 30 * C₁ + 79 ≤ aux_sym_5167.aux_sym_2357.AuxNs34.be) : ∃ C' : ℕ, C' = 30 * C₁ + 77 ∧ (∀ᶠ s : Sc in aux_sym_5167.aux_sym_2357.aux_decl_282, ∀ (𝒮 : aux_sym_5167.aux_sym_2357.AuxStruct302 A n C₀ s) (j : ℕ) (α z ς e ε D : ℝ) (L : aux_sym_1797 → ℤ)
    (w : A.M.F) (u : ∀ p, (𝒮 p).W.M.F), j < n → α ∈ Set.Icc (0 : ℝ) 1 → s.AuxNs4597 n C₀ ≤ z → AuxNs131 s.J z L →
    IsRat d w (s.lam ^ C₁) D → D ≤ 2 * s.J ^ 2 → (AuxNs6603 ς fun p => dist (A.auxDef_6224 p.1 w) ((𝒮 p).aux_decl_62 (u p)) ≤ e) →
    (∀ p E, aux_sym_7357 s E L → dist (aux_decl_921 L (u p)) ((𝒮 p).T.aux_sym_10526 j α E) ≤ s.aux_sym_1530 1) →
    ς + s.aux_sym_1530 1 ≤ ε → e + 4 * s.aux_sym_1530 1 ≤ ε → ε ≤ 1 / 2 →
    aux_sym_5167.aux_sym_2357.zmodDef_297 d 𝒮 (fun p => (𝒮 p).T.aux_sym_10526 j α) z ε (D + s.lam ^ C')) := by
  obtain ⟨C', h_step_21568, h_step_23906⟩ := aux_sym_5167.aux_sym_2357.eventually_dist_le_lem_13 (n := n) hA h₀ (C₁ + 1) (aux_sym_5167.aux_sym_2357.aux_sym_326 (by intro _ _; omega))
  refine ⟨C', by omega, ?_⟩
  filter_upwards [h_step_23906,
    aux_sym_5167.aux_sym_2357.eventually_eq_zero_lem_3 (n := n) hA h₀ 1 (aux_sym_5167.aux_sym_2357.aux_sym_326 (by intro _ _; omega)),
    aux_sym_5167.aux_sym_2357.aux_sym_166 (n := n) hA h₀,
    aux_sym_5167.aux_sym_2357.eventually_le_lem_62 n (C₀ := C₀) (by omega),
    aux_sym_5167.aux_sym_2357.eventually_lt_lem_7,
    aux_sym_5167.aux_sym_2357.eventually_lem_24,
    aux_sym_5167.aux_sym_2357.eventually_le_lem_54 n 0 1 (aux_sym_5167.aux_sym_2357.aux_le_lem_3223 (n : ℝ)),
    aux_sym_5167.aux_sym_2357.eventually_le_lem_19 1 (aux_sym_5167.aux_sym_2357.aux_le_lem_720 (by norm_num))]
    with s h_step_23906 h_step_23054 aux_sym_6778 aux_sym_1480 ⟨_, aux_sym_5656, pos, anti⟩ hw hn hl 𝒮 j α z ς e ε D L w u hj hα hz hL aux_sym_8683 hD aux_sym_3679 hu h_step_43546 he hε
  clear h_step_16647 h_step_21568
  have aux_sym_1530 : s.aux_sym_1530 (C₁ + 1) ≤ s.aux_sym_1530 1 := anti (by omega)
  have hw₀ : 0 ≤ aux_sym_197 (aux_sym_5167.aux_sym_2357.aux_sym_36 s) := by linarith [hw.fld_1878, hw.pos]
  obtain ⟨w', h_step_32952, -, h_step_23599⟩ := h_step_23906 𝒮 L w _ D u hL.aux_decl_367 aux_sym_8683 (pow_le_pow_right₀ hl (by omega)) hD
  have lift : aux_sym_5167.aux_sym_2357.AuxNs1031 𝒮 (ς + s.aux_sym_1530 1) (e + 2 * s.aux_sym_1530 1) w' (fun p => (𝒮 p).T.aux_sym_10526 j α) L :=
    (aux_sym_3679.aux_decl_400 h_step_23599).mono (by linarith) fun p ⟨h₁, h₂⟩ E hE => by
      have h₃ := hu p E hE
      rw [← (𝒮 p).dist_eq_lem_118] at h₃
      linarith [dist_triangle (A.auxDef_6224 p.1 w') ((𝒮 p).aux_decl_62 (aux_decl_921 L (u p))) ((𝒮 p).aux_decl_62 ((𝒮 p).T.aux_sym_10526 j α E))]
  have unit : √(n * aux_sym_197 (aux_sym_5167.aux_sym_2357.aux_sym_36 s)) ≤ 1 := by
    have h₁ : (aux_sym_5167.aux_sym_2357.aux_sym_5656 s) 1 ≤ 1 := by simpa [aux_sym_5167.aux_sym_2357.aux_sym_5656] using aux_sym_5656 (Nat.zero_le 1)
    have h₂ : n * aux_sym_197 (aux_sym_5167.aux_sym_2357.aux_sym_36 s) ≤ n * (aux_sym_5167.aux_sym_2357.aux_sym_5656 s) 2 := by gcongr; exact hw.aux_sym_5122
    rw [pow_zero, mul_one] at hn
    exact Real.sqrt_le_one.2 (by linarith)
  obtain ⟨y, hy, hlift⟩ := h_step_23054 𝒮 _ _ _ _ w' _ L (fun p E hE => ⟨((𝒮 p).T.aux_sym_8891 j hj α hα E hE).1,
    (aux_le_lem_896 _ hj hα hw₀ hE).trans unit, ((aux_lem_23104 _ hj hα).aux_sym_3123 E hE).aux_sym_181⟩) (aux_sym_1480 z L hz hL) (by linarith)
    (by linarith [pos 1]) h_step_32952 lift
  exact aux_sym_6778 𝒮 _ y L z _ _ ε _ (fun p => ⟨(aux_lem_23104 _ hj hα).eqv, aux_lem_10294 _ hj hα⟩) hz hL hy hlift h_step_43546 (by linarith)
theorem _root_.aux_sym_5167.aux_sym_2357.aux_decl_394 (C₁ : ℝ) (κ : ℕ)
    [aux_sym_5167.aux_sym_2357.aux_sym_5701 (n : ℝ)] [aux_sym_5167.aux_sym_2357.aux_sym_5701 (C₀ : ℝ)] [aux_sym_5167.aux_sym_2357.aux_sym_5701 (C₁ : ℝ)] [aux_sym_5167.aux_sym_2357.aux_sym_5701 (C : ℝ)] (h_step_10728 : κ + 6 ≤ aux_sym_5167.aux_sym_2357.AuxNs34.al) : ∃ C' : ℕ, C' = 219 ∧ (∀ᶠ s : Sc in aux_sym_5167.aux_sym_2357.aux_decl_282, ∀ (𝒮 : aux_sym_5167.aux_sym_2357.AuxStruct302 A n C₀ s) (j k : ℕ), j < n → 5 ≤ k →
    k ≤ 2 * (aux_sym_5167.aux_sym_2357.aux_decl_268 s) ^ κ → ∀ α z ε₁ ε₂ D₁ D₂ : ℝ, 30 * s.AuxNs4597 n C₀ ≤ z → z ≤ C₁ * s.J → 1 / 2 ≤ α → α ≤ 1 →
    aux_sym_5167.aux_sym_2357.zmodDef_297 d 𝒮 (fun p => (𝒮 p).T.aux_sym_10526 j α) (z / 2 + s.AuxNs4597 n C₀) ε₁ D₁ →
    aux_sym_5167.aux_sym_2357.zmodDef_297 d 𝒮 (fun p => (𝒮 p).T.G j) (z - Real.log (expDef_26 z)) ε₂ D₂ →
    k * (ε₁ + ε₂) ≤ √(aux_sym_197 (aux_sym_5167.aux_sym_2357.aux_sym_36 s)) / (16 * √n * √(aux_sym_5167.aux_sym_2357.aux_decl_268 s)) → D₁ ≤ s.J ^ 2 / 2 → D₂ ≤ s.J ^ 2 / 2 →
    aux_sym_5167.aux_sym_2357.zmodDef_297 d 𝒮 (fun p => (𝒮 p).T.aux_sym_10526 j (α - 1 / k)) z (ε₁ + ε₂ + 2 * (aux_sym_5167.aux_sym_2357.aux_sym_36 s) * √(aux_sym_197 (aux_sym_5167.aux_sym_2357.aux_sym_36 s)) / k + (aux_sym_5167.aux_sym_2357.aux_sym_5656 s) (κ + 5))
      (D₁ + D₂ + (aux_sym_5167.aux_sym_2357.AuxNs336 s) * Real.log (expDef_26 z) + s.lam ^ C')) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨_, rfl, .of_forall fun _ _ _ _ hj => absurd hj (Nat.not_lt_zero _)⟩
  obtain ⟨c₁, h_step_21568, h_step_23817⟩ := aux_sym_5167.aux_sym_2357.aux_lem_28257 (n := n) hA h₀ C₁ κ (aux_sym_5167.aux_sym_2357.aux_sym_326 (by intro _ _; omega))
  obtain ⟨c₂, h_step_5753, h_step_1963⟩ := aux_sym_5167.aux_sym_2357.eventually_dist_le_lem_24 (n := n) hA h₀ 4 (aux_sym_5167.aux_sym_2357.aux_sym_326 (by intro _ _; omega))
  refine ⟨c₁ + c₂ + 1, by omega, ?_⟩
  filter_upwards [h_step_23817,
    h_step_1963,
    aux_sym_5167.aux_sym_2357.eventually_log_le_lem n (C₀ := C₀) (by omega),
    aux_sym_5167.aux_sym_2357.zmod_eventually_le_lem_9 n h₀ 1 (aux_sym_5167.aux_sym_2357.aux_sym_326 (by intro _ _; omega)),
    aux_sym_5167.aux_sym_2357.eventually_le_lem_62 n (C₀ := C₀) (by omega),
    aux_sym_5167.aux_sym_2357.eventually_le_lem_39 n (C₀ := C₀) (by omega),
    aux_sym_5167.aux_sym_2357.eventually_le_lem_64 (n := n) hn κ (aux_sym_5167.aux_sym_2357.aux_sym_326 (by intro _ _; omega)),
    aux_sym_5167.aux_sym_2357.eventually_le_lem_35,
    aux_sym_5167.aux_sym_2357.eventually_lem_24,
    aux_sym_5167.aux_sym_2357.eventually_le_lem_43,
    aux_sym_5167.aux_sym_2357.eventually_le_lem_48 16 (κ + 5) (aux_sym_5167.aux_sym_2357.aux_le_lem_720 (by norm_num)) (aux_sym_5167.aux_sym_2357.aux_sym_326 (by intro _ _; omega)),
    aux_sym_5167.aux_sym_2357.eventually_lt_lem_7,
    aux_sym_5167.aux_sym_2357.aux_lem_28924 2 κ (aux_sym_5167.aux_sym_2357.aux_le_lem_720 (by norm_num)) (aux_sym_5167.aux_sym_2357.aux_sym_326 (by intro _ _; omega)),
    aux_sym_5167.aux_sym_2357.eventually_le_lem_51 2 c₁ (aux_sym_5167.aux_sym_2357.aux_le_lem_720 (by norm_num)) (aux_sym_5167.aux_sym_2357.aux_sym_326 (by intro _ _; omega)),
    aux_sym_5167.aux_sym_2357.eventually_le_lem_51 (2 * C₁) 1 (aux_sym_5167.aux_sym_2357.aux_le_lem_4433 C₁) (aux_sym_5167.aux_sym_2357.aux_sym_326 (by intro _ _; omega)),
    aux_sym_5167.aux_sym_2357.eventually_lem_13,
    aux_sym_5167.aux_sym_2357.aux_lem_1510 8 (aux_sym_5167.aux_sym_2357.aux_le_lem_720 (by norm_num)),
    aux_sym_5167.aux_sym_2357.eventually_lt_lem_8 h₀]
    with s h_step_23817 h_step_1963 h_step_11800 hloc aux_sym_1480 ⟨hΔ, _⟩ ⟨aux_sym_3816, _⟩ ⟨_, h_step_12413⟩ hw ⟨_, slope⟩ hti ⟨_, aux_sym_5656, pos, _⟩ hκ hc₁ hC₁
      ⟨_, aux_sym_3877, h_step_17263⟩ ht h_step_38524 𝒮 j k hj hk aux_sym_7550 α z ε₁ ε₂ D₁ D₂ hz hzJ hα hα' h₁ h₂ hε h_step_41229 h_step_1551
  clear h_step_10728 h_step_21568 h_step_5753
  have hk' : (5 : ℝ) ≤ k := by exact_mod_cast hk
  have aux_sym_5952 : 8 ≤ s.J := ht.trans (aux_sym_3877.trans h_step_17263)
  obtain ⟨hQ, -, aux_sym_5417⟩ := log_le_lem_347 (show 0 ≤ z by linarith)
  have hk₀ : (0 : ℝ) ≤ 1 / k := by positivity
  have hk₁ : (1 : ℝ) / k ≤ 1 / 5 := by gcongr
  have m₁ : α - 1 / k ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have m₂ : (1 : ℝ) / k ∈ Set.Icc (0 : ℝ) 1 := ⟨hk₀, by linarith⟩
  have aux_sym_7779 := aux_lem_12322 (J := s.J) (z := z / 2 + s.AuxNs4597 n C₀) (by linarith) (by linarith) 0
  have sY := aux_lem_12322 (J := s.J) (z := z - Real.log (expDef_26 z)) (by linarith) (by linarith) 1
  obtain ⟨aux_sym_829, hg, h_step_42058⟩ := h_step_11800 z 0 1 hz fun h => zero_ne_one (congrArg Prod.snd h)
  choose g hg using fun v : Fin k => hg (aux_sym_118 k v) (by
    simpa [aux_sym_118] using (Nat.cast_le.2 v.2.le).trans (aux_sym_7550.trans hκ))
  choose E' h_step_42058 using h_step_42058
  choose E₁ E₂ aux_sym_4795 aux_sym_3679 hu using fun p => hloc p (𝒮 p).W ((𝒮 p).T.aux_sym_10526 j (α - 1 / k)) ((𝒮 p).T.aux_sym_10526 j (1 / k)) _ _
    (expDef_26 z) (E' p) (aux_lem_23104 _ hj m₁) (aux_lem_23104 _ hj m₂) (aux_lem_10294 _ hj m₁) (aux_lem_10294 _ hj m₂) aux_sym_7779.aux_decl_367 sY.aux_decl_367
    (aux_sym_1480 z _ (by linarith) aux_sym_829) (h_step_42058 p).1 (h_step_42058 p).2.1 (h_step_42058 p).2.2
  obtain ⟨y₁, r₁, l₁⟩ := h₁ _ aux_sym_7779
  obtain ⟨y₂, r₂, l₂⟩ := h₂ _ sY
  obtain ⟨w, aux_sym_8683, h_step_23599⟩ := h_step_23817 𝒮 j k (expDef_26 z) α ε₁ ε₂ D₁ D₂ ⟨_, _, aux_sym_7779.aux_decl_367, sY.aux_decl_367, y₁, y₂, r₁, r₂, l₁, l₂, g, E₁, E₂,
    aux_sym_4795, fun p v => of_zmod_lem_96 (by linarith) (aux_sym_4795 p) (aux_sym_3679 p) (hg v)⟩ hj hk aux_sym_7550 hQ (by linarith) hα hα' hε h_step_41229 h_step_1551
  have hw₁ : 0 ≤ 2 * (aux_sym_5167.aux_sym_2357.aux_sym_36 s) * √(aux_sym_197 (aux_sym_5167.aux_sym_2357.aux_sym_36 s)) / k := by have := hw.pos; positivity
  refine aux_sym_5167.aux_sym_2357.aux_lem_20571 (h_step_1963 𝒮 j _ z _ _ _ _ _ w _ hj m₁ (by linarith) aux_sym_829 aux_sym_8683 ?_ h_step_23599 hu (by linarith [pos 1])
    (by linarith) ?_) le_rfl (by linarith [aux_le_lem_10 (show 2 ≤ s.lam by linarith) c₁ c₂])
  · have h₃ : (aux_sym_5167.aux_sym_2357.AuxNs336 s) * Real.log (expDef_26 z) ≤ s.lam * (C₁ * s.J) :=
      mul_le_mul slope (by linarith) (Real.log_natCast_nonneg _) (by linarith)
    have h₄ : 2 * C₁ * s.lam ^ 1 * s.J ≤ s.J * s.J := by gcongr
    nlinarith
  · have inv : (aux_sym_5167.aux_sym_2357.aux_decl_268 s)⁻¹ ≤ 8⁻¹ := by gcongr
    have h₃ : (aux_sym_5167.aux_sym_2357.aux_sym_5656 s) (κ + 5) ≤ (aux_sym_5167.aux_sym_2357.aux_decl_268 s)⁻¹ := by simpa [aux_sym_5167.aux_sym_2357.aux_sym_5656] using aux_sym_5656 (show 1 ≤ κ + 5 by omega)
    have h₄ := le_mul_of_one_le_left (add_nonneg          (aux_le_lem_1687 l₁ h_step_38524) (aux_le_lem_1687 l₂ h_step_38524))
      (show (1 : ℝ) ≤ k by linarith)
    have h₅ : 2 * (aux_sym_5167.aux_sym_2357.aux_sym_36 s) * √(aux_sym_197 (aux_sym_5167.aux_sym_2357.aux_sym_36 s)) / k ≤ 2 * (1 / 4) * 8⁻¹ / 1 := by
      gcongr
      exacts [hw.small.le, h_step_12413.trans inv, by linarith]
    linarith
end aux_sym_4249.aux_sym_1256.AuxNs284
