module
public import Proofs.NumberField.NumberFieldPlaceMvpoly87
public import Proofs.NumberField.NumberFieldFinrankNorm4
public import Proofs.NumberField.NumberFieldDerivation
public import Proofs.NumberField.NumberFieldMvpolyLog6
public import Proofs.General.AuxLeLemmas21

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_6159
open aux_sym_4157 NumberField Height MvPolynomial Module aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.AuxNs1934 aux_sym_5167.V.AuxNs1934.AuxNs228
open aux_sym_5167.V.aux_sym_956 aux_sym_5167.AuxNs416 aux_sym_5167.AuxNs890 Real

namespace AuxNs4844

variable {F : Type} [Field F] [NumberField F]

theorem sum_eq_lem_693 {f : aux_sym_9762 F → ℝ} {S : Set (aux_sym_9762 F)} (hS : S.Finite)
    (h : ∀ w, w ∉ S → f w = 0) :
    ∑ᶠ w, f w = ∑ w ∈ hS.toFinset, f w :=
  finsum_eq_sum_of_support_subset f fun w hw => by
    rw [Set.Finite.coe_toFinset]
    by_contra hn
    exact hw (h w hn)

theorem norm_log_eq_lem (hPL : AuxNs1230) {ι : Type} [Fintype ι] (y : ι → F) :
    (fun w : aux_sym_9762 F => Real.log (⨆ i, w.norm (y i))).support.Finite ∧
      ∑ᶠ w : aux_sym_9762 F, Real.log (⨆ i, w.norm (y i)) = logHeight y := by
  obtain ⟨hm, -, hp, -, hH⟩ := hPL F
  by_cases hy : y = 0
  · have h0 : ∀ w : aux_sym_9762 F, Real.log (⨆ i, w.norm (y i)) = 0 := fun w => by
      have : ∀ i, w.norm (y i) = 0 := fun i => (hm w (y i) (y i)).2.2.2.1.mpr (by simp [hy])
      simp [this]
    refine ⟨Set.finite_empty.subset fun w hw => (hw (h0 w)).elim, ?_⟩
    rw [finsum_congr h0, finsum_zero, hy, logHeight_zero]
  · refine ⟨?_, (hH ι y hy).symm⟩
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hy
    have : Nonempty ι := ⟨i₀⟩
    refine (Set.finite_iUnion fun i : {i // y i ≠ 0} => (hp (y i) i.2).1).subset fun w hw => ?_
    by_contra hn
    have hn' : ∀ i, y i ≠ 0 → w.norm (y i) = 1 := fun i hi => by
      by_contra h
      exact hn (Set.mem_iUnion.mpr ⟨⟨i, hi⟩, h⟩)
    apply hw
    have hle : ∀ i, w.norm (y i) ≤ 1 := fun i => by
      by_cases hi : y i = 0
      · rw [(hm w (y i) (y i)).2.2.2.1.mpr hi]
        exact zero_le_one
      · exact (hn' i hi).le
    have h1 : (⨆ i, w.norm (y i)) = 1 :=
      le_antisymm (ciSup_le hle) (le_ciSup_of_le (Set.finite_range _).bddAbove i₀ (hn' i₀ hi₀).ge)
    simp [h1]

theorem log_lem_65 (hPL : AuxNs1230) (R : ℕ+) :
    (fun w : aux_sym_9762 F => Real.log (w.bound R)).support.Finite := by
  obtain ⟨-, -, hp, -⟩ := hPL F
  have hR : ((R : ℕ) : F) ≠ 0 := Nat.cast_ne_zero.mpr R.ne_zero
  exact (hp _ hR).1.subset fun w hw h1 =>
    hw (by simp only [aux_sym_9762.bound, h1, inv_one, max_self, Real.log_one])

theorem finrank_sum_eq_lem_6 (hC : AuxNs6103.numberFieldFinrankAevalDef_3) (P : Pair) (y : Fin (P.M + 1) → F) :
    ∑ᶠ w, numberFieldDef_215 P y w = finrank ℚ F * P.logSumDef_13 y := by
  classical
  have hsub : (fun w => numberFieldDef_215 P y w).support ⊆ Set.range Sum.inr := fun w hw => by
    by_contra hn
    apply hw
    show numberFieldDef_215 P y w = 0
    unfold numberFieldDef_215
    exact ite_eq_right_of_eq_false _ _ (eq_false fun ⟨v, aux_sym_6589, _⟩ => hn ⟨v, aux_sym_6589.symm⟩)
  have hd : (finrank ℚ F : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr finrank_pos.ne'
  have h_step_36715 : ∀ s : ℝ, (finrank ℚ F : ℝ) * (s / finrank ℚ F) = s := fun s => by field_simp
  rw [← finsum_mem_univ, finsum_mem_inter_support_eq _ Set.univ (Set.range Sum.inr)
      (by rw [Set.univ_inter]; exact (Set.inter_eq_right.mpr hsub).symm), finsum_mem_range Sum.inr_injective,
    (hC P F y).1, h_step_36715]
  refine finsum_congr fun v => ?_
  rw [finsum_eq_if]
  by_cases h : AuxNs6103.numberFieldPlaceAevalDef_2 P y v
  · have h' : ∃ v', (Sum.inr v : aux_sym_9762 F) = .inr v' ∧ AuxNs6103.numberFieldPlaceAevalDef_2 P y v' := ⟨v, rfl, h⟩
    unfold numberFieldDef_215
    rw [ite_eq_left_of_eq_true _ _ (eq_true h'), ite_eq_left_of_eq_true _ _ (eq_true h)]
    rfl
  · have h' : ¬ ∃ v', (Sum.inr v : aux_sym_9762 F) = .inr v' ∧ AuxNs6103.numberFieldPlaceAevalDef_2 P y v' := by
      rintro ⟨v', aux_sym_6589, h''⟩
      cases aux_sym_6589
      exact h h''
    unfold numberFieldDef_215
    rw [ite_eq_right_of_eq_false _ _ (eq_false h'), ite_eq_right_of_eq_false _ _ (eq_false h)]

theorem of_aeval_lem_12 (hC : AuxNs6103.numberFieldFinrankAevalDef_3) (P : Pair) (y : Fin (P.M + 1) → F)
    (h : ∃ j, aeval y (P.g j) ≠ 0) : (fun w => numberFieldDef_215 P y w).support.Finite :=
  (((hC P F y).2.2 h).image Sum.inr).subset fun w hw => by
    classical
    by_contra hn
    apply hw
    show numberFieldDef_215 P y w = 0
    unfold numberFieldDef_215
    exact ite_eq_right_of_eq_false _ _ (eq_false fun ⟨v, aux_sym_6589, hm⟩ => hn ⟨v, hm, aux_sym_6589.symm⟩)

omit [NumberField F] in
theorem aux_ne_zero_lem_11 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (hS : AuxNs32.AuxNs263 G) {g : ℕ} {P : Pair}
    {T : Fin P.n → Fin (P.M + 1)} (hP : auxDef_4018 g P T) {z : AuxStruct13 P.K F}
    (hz : auxDef_12161 (G (G g)) (P.x ∘ T) z) : ∃ j, aeval (z.val ∘ P.x) (P.g j) ≠ 0 := by
  obtain ⟨j, hj⟩ := P.proper
  refine ⟨j, ?_⟩
  have hg : g ≤ G (G g) := (hG.aux_sym_117 g).le.trans (hG.aux_sym_117 (G g)).le
  have hx : ∀ b, P.x b ∈ z.A := fun b => hz _ (AuxNs5360.aux_sym_10705 hg (hP.2.2.1 b))
  have hq : AuxNs6360 g P.x (aeval P.x (P.g j)) :=
    ⟨P.g j, 1, hP.2.2.2 j, ⟨by simp, by simp [MvPolynomial.support_one, Nat.one_le_two_pow]⟩, by simp, by simp⟩
  have ha : aux_sym_9536 (G g) (P.x ∘ T) (aeval P.x (P.g j)) :=
    (hS.2.1 ⟨P.K, Fin P.n, P.x ∘ T, hP.2.1⟩ g (Fin (P.M + 1))).1 P.x _ hP.2.2.1 hq
  have := (AuxNs5360.aux_lem_253 hG hS hP.2.1 hz ha hj).2.2.2
  rwa [(aux_sym_7242.aeval_eq_lem_158 z P.x hx (P.g j)).2] at this

end AuxNs4844

namespace AuxNs4844

theorem aux_lem_11 {G G' : ℕ → ℕ} (hL : Lift G G') (g : ℕ) :
    g ≤ G^[3] g ∧ G (G^[3] g) ≤ G' g ∧ 2 * (g + 1) * G g ≤ G^[3] g ∧ 2 * (g + 1) * g ≤ G' g ∧
      G g ≤ G' g ∧ G (G g) ≤ G' g ∧ 2 * (G (G^[3] g)).factorial + 1 ≤ G' g := by
  have hG := hL.1
  have a1 : 2 ≤ G^[1] g := by
    have := hG.aux_le_lem_2123 g
    simp only [Function.iterate_one]
    omega
  have a2 : g + 1 ≤ G^[1] g := hG.aux_le_lem_9459 1 g
  have a3 : 2 * (g + 1) ≤ G^[2] g := hG.aux_sym_351 a1 a2
  have aux_sym_6438 : G g ≤ G^[2] g := hG.up (i := 1) (by simp) (by norm_num)
  have aux_sym_6135 : g ≤ G^[2] g := hG.aux_sym_582 2 g
  have aux_sym_8407 : G (G^[3] g) ≤ G^[4] g := (Function.iterate_succ_apply' G 3 g).ge
  have aux_sym_6691 : (G (G^[3] g)).factorial ≤ G^[5] g := hG.aux_le_lem_55 aux_sym_8407
  have aux_sym_5404 : 2 ≤ G^[5] g := hG.up a1 (by norm_num)
  have aux_sym_9087 : 2 * (G (G^[3] g)).factorial ≤ G^[6] g := hG.aux_sym_351 aux_sym_5404 aux_sym_6691
  have aux_sym_7089 : 1 ≤ G^[6] g := hG.up (le_trans (by norm_num : 1 ≤ 2) a1) (by norm_num)
  exact ⟨hG.aux_sym_582 3 g, hL.le aux_sym_8407 (by norm_num), hG.aux_sym_351 a3 aux_sym_6438, hL.le (hG.aux_sym_351 a3 aux_sym_6135) (by norm_num),
    hL.le (i := 1) (by simp) (by norm_num), hL.le (i := 2) (Function.iterate_succ_apply' G 1 g).ge (by norm_num),
    hL.le (hG.aux_sym_266 aux_sym_9087 aux_sym_7089) (by norm_num)⟩

end AuxNs4844

open AuxNs4844 in
theorem aux_lem_19930 : AuxNs4844 := by
  intro hPL hC G G' hL hS h_step_32314 h_step_44322 e err h_step_49295 g P T m k N f h_step_43326 hD hf aux_sym_706 F _ _ z hz
  have hG := hL.1
  obtain ⟨hg1, h_step_48824, hc1, aux_sym_514, h_step_2695, h_step_39004, hfac⟩ := aux_lem_11 hL g
  generalize G^[3] g = g₁ at hg1 h_step_48824 hc1 hfac
  obtain ⟨-, hb, -, hN, -⟩ := hPL F
  have h_step_19002 : ∀ {l : ℕ}, l ≤ G' g → auxDef_12161 l (P.x ∘ T) z := fun hl =>
    AuxNs5360.aux_lem_19923 (hl.trans (Nat.le_add_left _ _)) hz
  have h_step_53638 : auxDef_12992 g₁ P T m k f :=
    ⟨aux_sym_7242.aux_sym_9639 hg1 h_step_43326.1, h_step_43326.2.1.trans hg1, fun i => aux_sym_7242.aux_sym_3880 hg1 (h_step_43326.2.2 i)⟩
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
  set a1 : aux_sym_9762 F → ℝ := fun w => Real.log (⨆ i, w.norm (z.val (f i)))
  set a2 : aux_sym_9762 F → ℝ := fun w => Real.log (⨆ b, w.norm (z.val (P.x b)))
  set c : aux_sym_9762 F → ℝ := fun w =>
    ∑ i, log⁺ (w.norm (z.val (f i))) + 2 * m * ∑ l, log⁺ (w.norm (z.val (P.x (T l))))
  set mt : aux_sym_9762 F → ℝ := fun w => numberFieldDef_215 P (z.val ∘ P.x) w
  set B : aux_sym_9762 F → ℝ := fun w => Real.log (w.bound (aux_decl_18 (G g₁)))
  have hloc : ∀ w : aux_sym_9762 F, ∃ u, AuxNs564 (G g₁) P T u ∧ a1 w - k * a2 w ≤
      m * (Real.log (w.norm (z.val (P.aux_sym_10671 u))) - normDef_23 w (z.val ∘ u) + mt w) + B w +
        c w / ((g₁ : ℝ) + 1) := fun w => h_step_44322 g₁ P T m k N f h_step_53638 hD hf aux_sym_706 F z w (h_step_19002 h_step_48824)
  obtain ⟨-, h_step_3501⟩ := h_step_32314 g P T m k N f h_step_43326 hD
  obtain ⟨hcf, hcs⟩ := h_step_3501 F z (h_step_19002 h_step_2695)
  have hcs' : ∑ᶠ w, c w ≤ G g * (finrank ℚ F + logHeight (z.val ∘ P.x)) := hcs
  have aux_sym_4153 : a1.support.Finite ∧ ∑ᶠ w, a1 w = logHeight (z.val ∘ f) := norm_log_eq_lem hPL (z.val ∘ f)
  have aux_sym_2090 : a2.support.Finite ∧ ∑ᶠ w, a2 w = logHeight (z.val ∘ P.x) := norm_log_eq_lem hPL (z.val ∘ P.x)
  have h_step_25932 : mt.support.Finite := of_aeval_lem_12 hC P _ (aux_ne_zero_lem_11 hG hS h_step_43326.1 (h_step_19002 h_step_39004))
  have h_step_27344 : ∑ᶠ w, mt w = finrank ℚ F * P.logSumDef_13 (z.val ∘ P.x) := finrank_sum_eq_lem_6 hC P _
  have hBf : B.support.Finite := log_lem_65 hPL _
  have hX : 0 ≤ logHeight (z.val ∘ P.x) := by
    refine AuxNs5360.aux_le_lem_113 hPL _ 0 ?_
    show z.val (P.x 0) = 1
    rw [P.x_zero, aux_sym_7242.aux_sym_6400 z (one_mem _)]
    exact map_one z.φ
  set S := a1.support ∪ a2.support ∪ c.support ∪ mt.support ∪ B.support with hSd
  have h_step_24276 : S.Finite := (((aux_sym_4153.1.union aux_sym_2090.1).union hcf).union h_step_25932).union hBf
  have h_step_18726 : ∀ w, w ∉ S → a1 w = 0 ∧ a2 w = 0 ∧ c w = 0 ∧ mt w = 0 ∧ B w = 0 := fun w hw => by
    simp only [hSd, Set.mem_union, Function.mem_support, not_or, not_not] at hw
    tauto
  have e1 : ∑ w ∈ h_step_24276.toFinset, a1 w = logHeight (z.val ∘ f) := by
    rw [← sum_eq_lem_693 h_step_24276 fun w hw => (h_step_18726 w hw).1]
    exact aux_sym_4153.2
  have e2 : ∑ w ∈ h_step_24276.toFinset, a2 w = logHeight (z.val ∘ P.x) := by
    rw [← sum_eq_lem_693 h_step_24276 fun w hw => (h_step_18726 w hw).2.1]
    exact aux_sym_2090.2
  have aux_sym_7858 : ∑ w ∈ h_step_24276.toFinset, c w ≤ G g * (finrank ℚ F + logHeight (z.val ∘ P.x)) := by
    rw [← sum_eq_lem_693 h_step_24276 fun w hw => (h_step_18726 w hw).2.2.1]
    exact hcs'
  have aux_sym_755 : ∑ w ∈ h_step_24276.toFinset, mt w = finrank ℚ F * P.logSumDef_13 (z.val ∘ P.x) := by
    rw [← sum_eq_lem_693 h_step_24276 fun w hw => (h_step_18726 w hw).2.2.2.1]
    exact h_step_27344
  have aux_sym_6595 : ∑ w ∈ h_step_24276.toFinset, B w = 2 * finrank ℚ F * Real.log ((G g₁).factorial : ℝ) := by
    rw [← sum_eq_lem_693 h_step_24276 fun w hw => (h_step_18726 w hw).2.2.2.2]
    exact hN _
  have hg0 : (0 : ℝ) < g + 1 := by positivity
  have ha : (G g : ℝ) / (g₁ + 1) ≤ 1 / (2 * (g + 1)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : ((2 * (g + 1) * G g : ℕ) : ℝ) ≤ g₁ := by exact_mod_cast hc1
    push_cast at this
    nlinarith
  have ha0 : 0 ≤ (G g : ℝ) / (g₁ + 1) := by positivity
  have hgp : (1 : ℝ) ≤ G' g := by
    have := (hG.aux_sym_117 g).trans_le h_step_2695
    exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (by omega))
  have h_step_6520 : 1 / (2 * ((g : ℝ) + 1)) ≤ 1 := by
    rw [div_le_one (by positivity)]
    have := (Nat.cast_nonneg g : (0 : ℝ) ≤ g)
    linarith
  set aux_sym_9083 := logHeight (z.val ∘ f)
  set X := logHeight (z.val ∘ P.x)
  set aux_sym_6077 := P.logSumDef_13 (z.val ∘ P.x)
  set d : ℝ := (finrank ℚ F : ℝ)
  set E := err (G' g) (finrank ℚ F) (Real.log |(discr F : ℝ)|)
  set a : ℝ := (G g : ℝ) / (g₁ + 1)
  have h_step_52772 : (∑ w ∈ h_step_24276.toFinset, c w) / ((g₁ : ℝ) + 1) ≤ a * d + a * X := by
    have : a * ((g₁ : ℝ) + 1) = G g := div_mul_cancel₀ _ (by positivity)
    rw [div_le_iff₀ (by positivity)]
    calc ∑ w ∈ h_step_24276.toFinset, c w ≤ G g * (d + X) := aux_sym_7858
      _ = (a * ((g₁ : ℝ) + 1)) * (d + X) := by rw [this]
      _ = (a * d + a * X) * ((g₁ : ℝ) + 1) := by ring
  have h_step_51493 : a * X ≤ 1 / (2 * (g + 1)) * X := mul_le_mul_of_nonneg_right ha hX
  have h_step_37235 : X / d * d = X := div_mul_cancel₀ X hd.ne'
  rcases Nat.eq_zero_or_pos m with h0 | h_step_8699
  ·
    right
    have hm0 : (m : ℝ) = 0 := by exact_mod_cast h0
    have hsum : ∑ w ∈ h_step_24276.toFinset, (a1 w - k * a2 w) ≤
        ∑ w ∈ h_step_24276.toFinset, (B w + c w / ((g₁ : ℝ) + 1)) :=
      Finset.sum_le_sum fun w _ => by
        obtain ⟨u, -, hw⟩ := hloc w
        rw [hm0, zero_mul, zero_add] at hw
        exact hw
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div, e1, e2, aux_sym_6595] at hsum
    have aux_sym_5417 : Real.log ((G g₁).factorial : ℝ) ≤ (G g₁).factorial := by
      have := Real.log_le_sub_one_of_pos (x := ((G g₁).factorial : ℝ)) (by positivity)
      linarith
    have h_step_5764 : 2 * ((G g₁).factorial : ℝ) + 1 ≤ G' g := by exact_mod_cast hfac
    have hdl : d * (2 * Real.log ((G g₁).factorial : ℝ)) ≤ d * (2 * (G g₁).factorial) :=
      mul_le_mul_of_nonneg_left (by linarith) hd.le
    have h_step_21593 : a * d ≤ 1 * d := mul_le_mul_of_nonneg_right (ha.trans h_step_6520) hd.le
    have hfd : d * (2 * (G g₁).factorial + 1) ≤ d * G' g := mul_le_mul_of_nonneg_left h_step_5764 hd.le
    have hX2 : 1 / (2 * ((g : ℝ) + 1)) * X ≤ 1 / (g + 1) * X := by
      refine mul_le_mul_of_nonneg_right ?_ hX
      rw [div_le_div_iff₀ (by positivity) hg0]
      linarith
    have key : aux_sym_9083 ≤ (k + 1 / (g + 1)) * X + G' g * d := by linarith
    simp only [hm0, zero_mul, zero_div, zero_add]
    rw [div_le_iff₀ hd]
    calc aux_sym_9083 ≤ (k + 1 / (g + 1)) * X + G' g * d := key
      _ = (k + 1 / (g + 1)) * (X / d * d) + G' g * d := by rw [h_step_37235]
      _ = _ := by ring
  ·
    have hM1 : (1 : ℝ) ≤ m := by exact_mod_cast h_step_8699
    have hM : (0 : ℝ) < m := by linarith
    rcases h_step_49295 (G' g) P T (aux_sym_7242.aux_sym_9639 ((hG.aux_sym_117 g).le.trans h_step_2695) h_step_43326.1) hD F z
      (AuxNs5360.aux_lem_19923 (Nat.le_add_right _ _) hz) with hex | aux_sym_6822
    · exact Or.inl hex
    right
    set ℓ : aux_sym_9762 F → ℝ := fun w => (a1 w - k * a2 w - c w / ((g₁ : ℝ) + 1)) / m - mt w with h_step_45010
    have h_step_6812 : ∀ w, w ∉ S → ℓ w = 0 := fun w hw => by
      obtain ⟨h1, h2, h3, h4, -⟩ := h_step_18726 w hw
      simp only [h_step_45010, h1, h2, h3, h4]
      ring
    have h_step_5917 : ℓ.support.Finite := h_step_24276.subset fun w hw => by
      by_contra hn
      exact hw (h_step_6812 w hn)
    have hbound : ∀ w : aux_sym_9762 F, ∃ u : Fin P.n → P.K, (∀ i, aux_sym_9536 (G' g) (P.x ∘ T) (u i)) ∧
        P.aux_sym_10671 u ≠ 0 ∧ ℓ w ≤ Real.log (w.norm (z.val (P.aux_sym_10671 u))) - normDef_23 w (z.val ∘ u) +
          Real.log (w.bound (aux_decl_18 (G' g))) := by
      intro w
      obtain ⟨u, ⟨hu, aux_sym_5952⟩, hw⟩ := hloc w
      refine ⟨u, fun i => AuxNs5360.aux_sym_10705 h_step_48824 (hu i), aux_sym_5952, ?_⟩
      have hB1 : 1 ≤ w.bound (aux_decl_18 (G g₁)) := (hb w _ 1).1
      have hB0 : 0 ≤ B w := Real.log_nonneg hB1
      have h_step_45557 : B w ≤ Real.log (w.bound (aux_decl_18 (G' g))) :=
        Real.log_le_log (by linarith) (AuxNs5360.aux_le_lem_3410 hPL w h_step_48824)
      have aux_sym_6184 : Real.log (w.bound (aux_decl_18 (G' g))) ≤ Real.log (w.bound (aux_decl_18 (G' g))) * m :=
        le_mul_of_one_le_right (hB0.trans h_step_45557) hM1
      simp only [h_step_45010]
      rw [sub_le_iff_le_add, div_le_iff₀ hM]
      linarith
    have hl := aux_sym_6822 ℓ h_step_5917 hbound
    rw [sum_eq_lem_693 h_step_24276 h_step_6812] at hl
    have hsplit : ∑ w ∈ h_step_24276.toFinset, ℓ w =
        (aux_sym_9083 - k * X - (∑ w ∈ h_step_24276.toFinset, c w) / ((g₁ : ℝ) + 1)) / m - d * aux_sym_6077 := by
      rw [← e1, ← e2, ← aux_sym_755]
      simp only [h_step_45010, Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.mul_sum]
    rw [hsplit] at hl
    have aux_sym_1323 : aux_sym_9083 - k * X - (∑ w ∈ h_step_24276.toFinset, c w) / ((g₁ : ℝ) + 1) ≤
        (d * aux_sym_6077 + 1 / ((G' g : ℝ) + 1) * X + E) * m := by
      rw [← div_le_iff₀ hM]
      linarith
    have hb' : (m : ℝ) / ((G' g : ℝ) + 1) ≤ 1 / (2 * (g + 1)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h1 : ((2 * (g + 1) * g : ℕ) : ℝ) ≤ G' g := by exact_mod_cast aux_sym_514
      have h2 : (m : ℝ) ≤ g := by exact_mod_cast (by have := h_step_43326.2.1; omega : m ≤ g)
      push_cast at h1
      nlinarith [mul_le_mul_of_nonneg_right h2 (by positivity : (0 : ℝ) ≤ 2 * ((g : ℝ) + 1))]
    have h_step_46079 : (m : ℝ) / ((G' g : ℝ) + 1) * X ≤ 1 / (2 * (g + 1)) * X := mul_le_mul_of_nonneg_right hb' hX
    have h_step_16289 : 1 / ((G' g : ℝ) + 1) * X * m = (m : ℝ) / ((G' g : ℝ) + 1) * X := by ring
    have h_step_21593 : a * d ≤ G' g * d := mul_le_mul_of_nonneg_right ((ha.trans h_step_6520).trans hgp) hd.le
    have hh : 1 / (2 * ((g : ℝ) + 1)) + 1 / (2 * ((g : ℝ) + 1)) = 1 / (g + 1) := by
      rw [← add_div, div_eq_div_iff (by positivity) hg0.ne']
      ring
    have h_step_22540 : 1 / (2 * ((g : ℝ) + 1)) * X + 1 / (2 * ((g : ℝ) + 1)) * X = 1 / (g + 1) * X := by
      rw [← add_mul, hh]
    have key : aux_sym_9083 ≤ m * aux_sym_6077 * d + (k + 1 / (g + 1)) * X + m * E + G' g * d := by linarith
    have h_step_337 : m * E / d * d = m * E := div_mul_cancel₀ _ hd.ne'
    rw [div_le_iff₀ hd]
    calc aux_sym_9083 ≤ m * aux_sym_6077 * d + (k + 1 / (g + 1)) * X + m * E + G' g * d := key
      _ = m * aux_sym_6077 * d + (k + 1 / (g + 1)) * (X / d * d) + m * E / d * d + G' g * d := by rw [h_step_37235, h_step_337]
      _ = _ := by ring

end aux_sym_5167.aux_sym_6159
