module
public import Proofs.Matrix.MatrixRingHomAlgHomLe
public import Proofs.Matrix.MatrixComplexNormLe2
public import Proofs.Matrix.MatrixDetLinearMap8
public import Proofs.Derivation.DerivationMatrixRingHom2
public import Proofs.Finset.FinsetMod11

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open Matrix Complex

variable {g : ℕ}

open aux_sym_5167.AuxStruct51

private theorem aux_lem_15478 {M d : ℕ} {G F : aux_sym_765 g} (hG : G ∈ aux_sym_7552 g M)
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

private theorem norm_le_lem_203 {M d : ℕ} {G : aux_sym_765 g} (hG : G ∈ algHomSubalgebraComplexDef g M)
    (hd : AuxNs6355 d G) {c : ℝ} (hc : 0 < c) : ∃ K : ℝ, 0 ≤ K ∧ ∀ y : aux_sym_1936 g,
      AuxNs1503 c (matrixDef_67 y.1) → ‖G.1 y‖ ≤ K * ‖y.1 none‖ ^ d := by
  obtain ⟨C, D, hC⟩ := norm_le_lem_216 hG hc
  obtain ⟨f, hf⟩ := hd
  refine ⟨max C 0 * 2 ^ D, by positivity, fun y hy => ?_⟩
  obtain ⟨z, h_step_412, aux_sym_10234⟩ := eq_of_matrix_complex_lem_290 hy.1 1
  have h1 := hC z (h_step_412 ▸ hy)
  rw [hf z, aux_sym_10234, h_step_412, one_pow, one_mul, norm_one] at h1
  rw [hf y, norm_mul, norm_pow, mul_comm]
  gcongr
  calc ‖f (matrixDef_67 y.1)‖ ≤ C * (1 + 1) ^ D := h1
    _ ≤ max C 0 * 2 ^ D := by
      norm_num

theorem norm_le_lem_166 {g M : ℕ} {c : ℝ} (hL : AuxNs805 g c M) :
    ∀ (d : ℕ) (F : aux_sym_765 g), F ∈ aux_sym_7552 g M → AuxNs6355 d F →
      ∃ C : ℝ, ∀ x : aux_sym_1936 g, ‖F.1 x‖ ≤ C * ‖fun a => (aux_sym_3115 M a).1 x‖ ^ d := by
  have hc := hL.aux_lem_7816
  have hM := hL.aux_sym_233
  have hA := hL.aux_lem_2385
  intro d F hF h_step_55963
  set c₀ : ℝ := 1 / 2 with h_step_39304
  have hc₀ : 0 < c₀ := by norm_num [h_step_39304]
  obtain ⟨S, hSR, hS⟩ := finset_eq_lem_170 hF
  have hK : ∀ G ∈ S, ∃ K : ℝ, 0 ≤ K ∧ (AuxNs6355 d G → ∀ y : aux_sym_1936 g,
      AuxNs1503 c (matrixDef_67 y.1) → ‖G.1 y‖ ≤ K * ‖y.1 none‖ ^ d) := by
    intro G hG
    by_cases hd : AuxNs6355 d G
    · obtain ⟨K, hK0, hK⟩ :=
        norm_le_lem_203 (aux_le_lem_7236 g M (hSR G hG)) hd hc
      exact ⟨K, hK0, fun _ => hK⟩
    · exact ⟨0, le_rfl, fun h => absurd h hd⟩
  choose K hK0 hK using hK
  have h_step_1239 : 0 ≤ ∑ G ∈ S.attach, K G.1 G.2 := Finset.sum_nonneg fun G _ => hK0 G.1 G.2
  refine ⟨(∑ G ∈ S.attach, K G.1 G.2) * c₀⁻¹ ^ d, fun x => ?_⟩
  obtain ⟨Γ, hΓ⟩ := hL.aux_lem_20195 le_rfl (matrixDef_67 x.1) x.2
  obtain ⟨G, h_step_39906, h_step_52251⟩ := hS Γ
  have h_step_43943 := aux_lem_15478 (hSR G h_step_39906) Γ h_step_52251 h_step_55963
  let x' : aux_sym_1936 g := ⟨Γ.map x.1, Γ.mapsTo x.2⟩
  have hx' : matrixDef_67 x'.1 = Γ.act (matrixDef_67 x.1) := Γ.fld_2967 x
  have h_step_36299 : F.1 x = G.1 x' := by
    rw [← h_step_52251]
    rfl
  have hb := hK G h_step_39906 h_step_43943 x' (hx' ▸ hΓ)
  obtain ⟨a, ha⟩ := matrix_complex_le_lem_18 hM hA _ hΓ
  have hn : ‖fun a => (aux_sym_3115 M a).1 x'‖ = ‖fun a => (aux_sym_3115 M a).1 x‖ := Γ.norm_eq_lem_29 x
  have hκ : ‖x'.1 none‖ ≤ c₀⁻¹ * ‖fun a => (aux_sym_3115 M a).1 x‖ := by
    have h1 : ‖(aux_sym_3115 M a).1 x'‖ ≤ ‖fun a => (aux_sym_3115 M a).1 x'‖ :=
      norm_le_pi_norm (fun a => (aux_sym_3115 M a).1 x') a
    rw [aux_eq_lem_710, norm_mul, hx', hn] at h1
    rw [le_inv_mul_iff₀ hc₀]
    calc c₀ * ‖x'.1 none‖ ≤ ‖matrixComplexDef_138 M (Γ.act (matrixDef_67 x.1)) a‖ * ‖x'.1 none‖ := by gcongr
      _ ≤ _ := by rw [mul_comm]; exact h1
  have hKG : K G h_step_39906 ≤ ∑ G ∈ S.attach, K G.1 G.2 :=
    Finset.single_le_sum (f := fun G : S => K G.1 G.2) (fun G _ => hK0 G.1 G.2) (Finset.mem_attach S ⟨G, h_step_39906⟩)
  rw [h_step_36299]
  calc ‖G.1 x'‖ ≤ K G h_step_39906 * ‖x'.1 none‖ ^ d := hb
    _ ≤ (∑ G ∈ S.attach, K G.1 G.2) * (c₀⁻¹ * ‖fun a => (aux_sym_3115 M a).1 x‖) ^ d := by gcongr
    _ = _ := by rw [mul_pow, mul_assoc]

theorem norm_le_lem_134 (h : auxDef_358) (g : ℕ) : ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → 0 < M → 4 ∣ M →
    ∀ (d : ℕ) (F : aux_sym_765 g), F ∈ aux_sym_7552 g M → AuxNs6355 d F →
      ∃ C : ℝ, ∀ x : aux_sym_1936 g, ‖F.1 x‖ ≤ C * ‖fun a => (aux_sym_3115 M a).1 x‖ ^ d := by
  obtain ⟨c, M₀, h_step_7816⟩ := aux_le_lem_2818 h g
  exact ⟨M₀, fun M h_step_24407 hM h4 => norm_le_lem_166 (h_step_7816 M h_step_24407 hM h4)⟩

end aux_sym_5167.aux_sym_6953
