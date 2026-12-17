module
public import Proofs.Matrix.MatrixComplexNorm21
public import Proofs.Matrix.MatrixDetLinearMap8
public import Proofs.Finset.FinsetMod11

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open Matrix Complex

variable {g : ℕ}

open aux_sym_5167.AuxStruct51

private theorem aux_lem_9158 {M d : ℕ} {G F : aux_sym_765 g} (hG : G ∈ aux_sym_7552 g M)
    (Γ : AuxStruct158 g M) (hΓ : Γ.aux_decl_258 G = F) (hF : AuxNs6355 d F) : AuxNs6355 d G := by
  obtain ⟨D, H, hH, rfl⟩ := aux_lem_2139 g M G hG
  set H' : ℕ → aux_sym_765 g := fun e => if e < D then H e else 0 with h_step_47210
  have h_step_27640 : ∀ e, AuxNs6355 e (H' e) := fun e => by
    by_cases he : e < D
    · simpa [h_step_47210, he] using (hH e).2
    · simpa [h_step_47210, he] using aux_lem_19906 (g := g) e
  have hsum : ∑ e ∈ Finset.range D, H e = ∑ e ∈ Finset.range (max D (d + 1)), H' e := by
    rw [← Finset.sum_range_add_sum_Ico _ (le_max_left D (d + 1)),
      Finset.sum_eq_zero (s := Finset.Ico D _) fun e he => by
        simp [h_step_47210, not_lt.2 (Finset.mem_Ico.1 he).1], add_zero]
    exact Finset.sum_congr rfl fun e he => by simp [h_step_47210, Finset.mem_range.1 he]
  set K : ℕ → aux_sym_765 g := fun e => Γ.aux_decl_258 (H' e) + (-1 : ℂ) • (if e = d then F else 0) with hK
  have hKf : ∀ e, AuxNs6355 e (K e) := fun e => by
    refine (Γ.aux_lem_20358 (h_step_27640 e)).add (AuxNs6355.smul ?_ _)
    split_ifs with h
    · subst h
      exact hF
    · exact aux_lem_19906 e
  have h_step_46136 : ∑ e ∈ Finset.range (max D (d + 1)), K e = 0 := by
    have hd : d ∈ Finset.range (max D (d + 1)) := Finset.mem_range.2 (lt_max_of_lt_right (Nat.lt_succ_self d))
    simp only [hK, Finset.sum_add_distrib, ← map_sum, ← hsum, hΓ, neg_one_smul]
    rw [Finset.sum_neg_distrib, Finset.sum_ite_eq']
    simp [hd]
  have hK0 := eq_zero_of_finset_sum_lem_5 hKf h_step_46136
  rw [hsum, Finset.sum_eq_single d]
  · exact h_step_27640 d
  · intro e he hed
    apply Γ.aux_injective_lem_330
    have h0 := hK0 e (Finset.mem_range.1 he)
    simpa [hK, hed] using h0
  · intro hd
    exact absurd (Finset.mem_range.2 (lt_max_of_lt_right (Nat.lt_succ_self d))) hd

private theorem aux_lem_26900 {M d : ℕ} {G : aux_sym_765 g} (hG : G ∈ submoduleDef_18 g M d) :
    AuxNs6355 d G := by
  induction hG using Submodule.span_induction with
  | mem x hx => exact hx.2
  | zero => exact aux_lem_19906 d
  | add x y _ _ hx hy => exact hx.add hy
  | smul a x _ hx => exact hx.smul a

private theorem norm_le_lem_211 {M d : ℕ}
    (hb : ∀ F : aux_sym_765 g, F ∈ aux_sym_7552 g M → AuxNs6355 d F →
      ∃ C : ℝ, ∀ x : aux_sym_1936 g, ‖F.1 x‖ ≤ C * ‖fun a => (aux_sym_3115 M a).1 x‖ ^ d)
    {G : aux_sym_765 g} (hG : G ∈ submoduleDef_18 g M d) :
    ∃ C : ℝ, ∀ x : aux_sym_1936 g, ‖G.1 x‖ ≤ C * ‖fun a => (aux_sym_3115 M a).1 x‖ ^ d := by
  induction hG using Submodule.span_induction with
  | mem F hF => exact hb F hF.1 hF.2
  | zero => exact ⟨0, fun x => by
      rw [show (0 : aux_sym_765 g).1 x = 0 from rfl, norm_zero, zero_mul]⟩
  | add F G _ _ hF hG =>
    obtain ⟨C, hC⟩ := hF
    obtain ⟨D, hD⟩ := hG
    refine ⟨C + D, fun x => ?_⟩
    show ‖F.1 x + G.1 x‖ ≤ _
    rw [add_mul]
    exact (norm_add_le _ _).trans (add_le_add (hC x) (hD x))
  | smul a F _ hF =>
    obtain ⟨C, hC⟩ := hF
    refine ⟨‖a‖ * C, fun x => ?_⟩
    show ‖a * F.1 x‖ ≤ _
    rw [norm_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hC x) (norm_nonneg a)

private theorem finset_eq_lem {M d : ℕ} {F : aux_sym_765 g}
    (hF : F ∈ submoduleDef_18 g M d) : ∃ T : Finset (aux_sym_765 g), (∀ G ∈ T, G ∈ submoduleDef_18 g M d) ∧
      ∀ Γ : AuxStruct158 g M, ∃ G ∈ T, Γ.aux_decl_258 G = F := by
  classical
  obtain ⟨n, a, P, rfl⟩ := Submodule.mem_span_set'.1 hF
  have hS : ∀ i, ∃ S : Finset (aux_sym_765 g), (∀ G ∈ S, G ∈ submoduleDef_18 g M d) ∧
      ∀ Γ : AuxStruct158 g M, ∃ G ∈ S, Γ.aux_decl_258 G = (P i).1 := by
    intro i
    obtain ⟨hPR, h_step_28935⟩ := (P i).2
    obtain ⟨S, hSR, hS⟩ := finset_eq_lem_170 hPR
    refine ⟨S.filter fun G => AuxNs6355 d G, fun G hG => ?_, fun Γ => ?_⟩
    · obtain ⟨h_step_39906, h_step_43943⟩ := Finset.mem_filter.1 hG
      exact Submodule.subset_span ⟨hSR G h_step_39906, h_step_43943⟩
    · obtain ⟨G, h_step_39906, h_step_52251⟩ := hS Γ
      exact ⟨G, Finset.mem_filter.2 ⟨h_step_39906, aux_lem_9158 (hSR G h_step_39906) Γ h_step_52251 h_step_28935⟩, h_step_52251⟩
  choose S h_step_24674 hS using hS
  refine ⟨(Fintype.piFinset S).image fun G => ∑ i, a i • G i, fun G hG => ?_, fun Γ => ?_⟩
  · obtain ⟨G', hG', rfl⟩ := Finset.mem_image.1 hG
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (h_step_24674 i _ (Fintype.mem_piFinset.1 hG' i))
  · choose G h_step_39906 h_step_52251 using fun i => hS i Γ
    refine ⟨∑ i, a i • G i, Finset.mem_image.2 ⟨G, Fintype.mem_piFinset.2 h_step_39906, rfl⟩, ?_⟩
    simp only [map_sum, map_smul, h_step_52251]

theorem norm_ne_zero_lem_5 {g M : ℕ} {c : ℝ} (hL : AuxNs805 g c M) :
    ∀ (d : ℕ) (F : aux_sym_765 g), F ∈ submoduleDef_18 g M d → F ≠ 0 →
      ∃ (Γ : AuxStruct158 g M) (G : aux_sym_765 g) (x₀ : aux_sym_1936 g) (S : ℝ),
        G ∈ submoduleDef_18 g M d ∧ Γ.aux_decl_258 G = F ∧ x₀.1 none = 1 ∧ AuxNs1503 c (matrixDef_67 x₀.1) ∧ G.1 x₀ ≠ 0 ∧
        S / 2 * ‖fun a => (aux_sym_3115 M a).1 x₀‖ ^ d ≤ ‖G.1 x₀‖ ∧
        ∀ y : aux_sym_1936 g, ‖G.1 y‖ ≤ S * ‖fun a => (aux_sym_3115 M a).1 y‖ ^ d := by
  classical
  intro d F hF hF0
  have h_step_23599 : AuxNs4809 g M c := hL.aux_lem_20195 le_rfl
  have hden : ∀ x : aux_sym_1936 g, 0 ≤ ‖fun a => (aux_sym_3115 M a).1 x‖ ^ d := fun x => by positivity
  have h_step_28292 : ∀ G ∈ submoduleDef_18 g M d, BddAbove (Set.range fun x : aux_sym_1936 g =>
      ‖G.1 x‖ / ‖fun a => (aux_sym_3115 M a).1 x‖ ^ d) ∧ ∀ x : aux_sym_1936 g,
      ‖G.1 x‖ = ‖G.1 x‖ / ‖fun a => (aux_sym_3115 M a).1 x‖ ^ d * ‖fun a => (aux_sym_3115 M a).1 x‖ ^ d := by
    intro G hG
    obtain ⟨C, hC⟩ := norm_le_lem_211 (norm_le_lem_166 hL d) hG
    refine ⟨⟨max C 0, ?_⟩, fun x => ?_⟩
    · rintro _ ⟨x, rfl⟩
      dsimp only
      rcases (hden x).eq_or_lt with hx | hx
      · rw [← hx, div_zero]
        exact le_max_right _ _
      · exact (div_le_iff₀ hx).2 ((hC x).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hx.le))
    · rcases (hden x).eq_or_lt with hx | hx
      · have h1 := hC x
        rw [← hx, mul_zero] at h1
        rw [← hx, mul_zero]
        exact le_antisymm h1 (norm_nonneg _)
      · rw [div_mul_cancel₀ _ hx.ne']
  let s : aux_sym_765 g → ℝ := fun G => ⨆ x : aux_sym_1936 g, ‖G.1 x‖ / ‖fun a => (aux_sym_3115 M a).1 x‖ ^ d
  have hs : ∀ G ∈ submoduleDef_18 g M d, ∀ x : aux_sym_1936 g,
      ‖G.1 x‖ ≤ s G * ‖fun a => (aux_sym_3115 M a).1 x‖ ^ d :=
    fun G hG x => ((h_step_28292 G hG).2 x).trans_le
      (mul_le_mul_of_nonneg_right (le_ciSup (h_step_28292 G hG).1 x) (hden x))
  obtain ⟨T, h_step_16097, hT⟩ := finset_eq_lem hF
  set T' := T.filter fun G => ∃ Γ : AuxStruct158 g M, Γ.aux_decl_258 G = F with hT'
  have hmem : ∀ (Γ : AuxStruct158 g M) (G : aux_sym_765 g), G ∈ T → Γ.aux_decl_258 G = F → G ∈ T' :=
    fun Γ G hG h_step_52251 => Finset.mem_filter.2 ⟨hG, Γ, h_step_52251⟩
  obtain ⟨t, ht⟩ := complex_nonempty_lem (g := g)
  let x₁ : aux_sym_1936 g := ⟨fun o => o.elim 0 t, ht⟩
  have : Nonempty (aux_sym_1936 g) := ⟨x₁⟩
  obtain ⟨Γ₀, -⟩ := h_step_23599 (matrixDef_67 x₁.1) x₁.2
  obtain ⟨G₀, h_step_53234, h_step_45787⟩ := hT Γ₀
  have aux_sym_8036 : T'.Nonempty := ⟨G₀, hmem Γ₀ G₀ h_step_53234 h_step_45787⟩
  obtain ⟨G₁, hG₁, hS⟩ := Finset.exists_mem_eq_sup' aux_sym_8036 s
  set S := T'.sup' aux_sym_8036 s with h_step_38171
  have hle : ∀ G ∈ T', s G ≤ S := fun G hG => Finset.le_sup' s hG
  obtain ⟨y₀, hy₀⟩ : ∃ y : aux_sym_1936 g, G₀.1 y ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply hF0
    have h0 : G₀ = 0 := Subtype.ext (funext fun y => (hcon y).trans rfl)
    rw [← h_step_45787, h0, map_zero]
  have h_step_49122 : 0 < S := by
    have h_step_26902 := h_step_16097 G₀ h_step_53234
    have hpos : 0 < ‖G₀.1 y₀‖ := norm_pos_iff.2 hy₀
    have aux_sym_6653 : 0 < ‖fun a => (aux_sym_3115 M a).1 y₀‖ ^ d := by
      refine (hden y₀).lt_of_ne fun h0 => hpos.ne' ?_
      rw [(h_step_28292 G₀ h_step_26902).2 y₀, ← h0, mul_zero]
    calc 0 < ‖G₀.1 y₀‖ / ‖fun a => (aux_sym_3115 M a).1 y₀‖ ^ d := div_pos hpos aux_sym_6653
      _ ≤ s G₀ := le_ciSup (h_step_28292 G₀ h_step_26902).1 y₀
      _ ≤ S := hle G₀ (hmem Γ₀ G₀ h_step_53234 h_step_45787)
  obtain ⟨y, hy⟩ : ∃ y : aux_sym_1936 g, S / 2 < ‖G₁.1 y‖ / ‖fun a => (aux_sym_3115 M a).1 y‖ ^ d :=
    exists_lt_of_lt_ciSup (show S / 2 < s G₁ by rw [← hS]; exact half_lt_self h_step_49122)
  obtain ⟨Γ₁, h_step_29188⟩ := (Finset.mem_filter.1 hG₁).2
  have h_step_30707 := h_step_16097 G₁ (Finset.mem_filter.1 hG₁).1
  have hy2 : S / 2 * ‖fun a => (aux_sym_3115 M a).1 y‖ ^ d ≤ ‖G₁.1 y‖ :=
    (mul_le_mul_of_nonneg_right hy.le (hden y)).trans_eq ((h_step_28292 G₁ h_step_30707).2 y).symm
  have hy1 : G₁.1 y ≠ 0 := by
    intro h0
    rw [h0, norm_zero, zero_div] at hy
    linarith
  obtain ⟨Γ', h_step_55945⟩ := h_step_23599 (matrixDef_67 y.1) y.2
  obtain ⟨G, h_step_13020, h_step_52251⟩ := hT (Γ'.linearMapFinsetSumDef Γ₁)
  have h_step_16868 : Γ'.aux_decl_258 G = G₁ :=
    Γ₁.aux_injective_lem_330 (by rw [← AuxStruct158.aux_eq_lem_16436, h_step_52251, h_step_29188])
  have h_step_22058 := h_step_16097 G h_step_13020
  obtain ⟨f, hf⟩ := aux_lem_26900 h_step_22058
  let y' : aux_sym_1936 g := ⟨Γ'.map y.1, Γ'.mapsTo y.2⟩
  have h_step_45588 : matrixDef_67 y'.1 = Γ'.act (matrixDef_67 y.1) := Γ'.fld_2967 y
  obtain ⟨x₀, h_step_39754, h_step_37370⟩ := eq_of_matrix_complex_lem_290 (τ := matrixDef_67 y'.1) y'.2 1
  have h_step_17485 : G.1 y' = G₁.1 y := by
    rw [← h_step_16868]
    rfl
  have hθ : (fun a => (aux_sym_3115 M a).1 y') = y'.1 none • fun a => (aux_sym_3115 M a).1 x₀ := by
    funext a
    rw [Pi.smul_apply, smul_eq_mul, aux_eq_lem_710, aux_eq_lem_710, h_step_39754, h_step_37370, one_mul]
  have h_step_44246 : G.1 y' = y'.1 none ^ d * G.1 x₀ := by
    rw [hf y', hf x₀, h_step_39754, h_step_37370, one_pow, one_mul]
  have h_step_48548 : y'.1 none ^ d * G.1 x₀ ≠ 0 := h_step_44246 ▸ h_step_17485 ▸ hy1
  have hκ : 0 < ‖y'.1 none‖ ^ d := by
    rw [← norm_pow]
    exact norm_pos_iff.2 (left_ne_zero_of_mul h_step_48548)
  have h1 : S / 2 * ‖fun a => (aux_sym_3115 M a).1 y'‖ ^ d ≤ ‖G.1 y'‖ := by
    rw [h_step_17485, show ‖fun a => (aux_sym_3115 M a).1 y'‖ = ‖fun a => (aux_sym_3115 M a).1 y‖ from
      Γ'.norm_eq_lem_29 y]
    exact hy2
  refine ⟨Γ'.linearMapFinsetSumDef Γ₁, G, x₀, S, h_step_22058, h_step_52251, h_step_37370, ?_, right_ne_zero_of_mul h_step_48548, ?_, fun z => ?_⟩
  · rw [h_step_39754, h_step_45588]
    exact h_step_55945
  · refine le_of_mul_le_mul_left ?_ hκ
    calc ‖y'.1 none‖ ^ d * (S / 2 * ‖fun a => (aux_sym_3115 M a).1 x₀‖ ^ d)
        = S / 2 * ‖fun a => (aux_sym_3115 M a).1 y'‖ ^ d := by
          rw [hθ, norm_smul, mul_pow]
          ring
      _ ≤ ‖G.1 y'‖ := h1
      _ = ‖y'.1 none‖ ^ d * ‖G.1 x₀‖ := by rw [h_step_44246, norm_mul, norm_pow]
  · exact (hs G h_step_22058 z).trans (mul_le_mul_of_nonneg_right (hle G (hmem _ G h_step_13020 h_step_52251)) (hden z))

theorem norm_ne_zero_lem_12 (h : auxDef_358) (g : ℕ) : ∃ (c : ℝ) (M₀ : ℕ), 0 < c ∧
    ∀ M : ℕ, M₀ ≤ M → 0 < M → 4 ∣ M → ∀ (d : ℕ) (F : aux_sym_765 g), F ∈ submoduleDef_18 g M d → F ≠ 0 →
      ∃ (Γ : AuxStruct158 g M) (G : aux_sym_765 g) (x₀ : aux_sym_1936 g) (S : ℝ),
        G ∈ submoduleDef_18 g M d ∧ Γ.aux_decl_258 G = F ∧ x₀.1 none = 1 ∧ AuxNs1503 c (matrixDef_67 x₀.1) ∧ G.1 x₀ ≠ 0 ∧
        S / 2 * ‖fun a => (aux_sym_3115 M a).1 x₀‖ ^ d ≤ ‖G.1 x₀‖ ∧
        ∀ y : aux_sym_1936 g, ‖G.1 y‖ ≤ S * ‖fun a => (aux_sym_3115 M a).1 y‖ ^ d := by
  obtain ⟨c, M₀, hL⟩ := aux_le_lem_2818 h g
  have hc : 0 < c := (hL (4 * (M₀ + 1)) (by omega) (by omega) (dvd_mul_right 4 _)).aux_lem_7816
  exact ⟨c, M₀, hc, fun M h_step_24407 hM h4 => norm_ne_zero_lem_5 (hL M h_step_24407 hM h4)⟩

end aux_sym_5167.aux_sym_6953
