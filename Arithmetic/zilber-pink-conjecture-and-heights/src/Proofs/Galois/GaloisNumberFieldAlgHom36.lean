module
public import Proofs.Galois.GaloisNumberFieldAlgHom44
public import Proofs.Measure.MeasureGaloisNumberField343
public import Proofs.NumberField.NumberFieldZmodFinset3
public import Proofs.Galois.GaloisNumberFieldAlgHomLt4
public import Proofs.Galois.GaloisNumberFieldAlgHom43

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open scoped NNReal BigOperators NumberField
noncomputable section
namespace aux_sym_9833.Field.AuxNs6046
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833.Field.AuxNs305

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {D : Type} [Fintype D] [DecidableEq D]
  {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ} (G : AuxNs6046 b c)

def optionDef_5 (k : ℕ) : Option (Fin k ⊕ Fin (G.n - k)) → ℕ
  | none => k
  | some (.inl a) => a
  | some (.inr b) => k + 1 + b

def nnrealOptionDef_2 {g : aux_sym_6503} {n : ℕ} {τ₀ τ₁ : L ≃ₐ[ℚ] L} {ϑ : ℝ} (C : AuxNs423 g n G.n τ₀ τ₁ ϑ) (k : ℕ) :
    Option (Fin k ⊕ Fin (G.n - k)) × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0 :=
  fun i => (C.S (G.n - G.optionDef_5 k i.1) i.2).aux_sym_3831

def optionDef_89 (k : ℕ) (v : aux_sym_1797 → 𝓞 L) : Option (Fin k ⊕ Fin (G.n - k)) → aux_sym_1797 → 𝓞 L :=
  fun α => α.elim v fun β => G.auxDef_4538 k (G.optionDef_5 k (some β))

def optionDef_72 (c₀ : ℤ) (k : ℕ) (v : aux_sym_1797 → 𝓞 L) : Option (Fin k ⊕ Fin (G.n - k)) → aux_sym_1797 → 𝓞 L :=
  fun α => α.elim v fun β => G.auxDef_2327 c₀ k (G.optionDef_5 k (some β))

theorem dist_eq_zero_lem_11 (hR : aux_sym_9833.Field.AuxNs305.zmodDistExpDef L) : ∃ c : ℕ, ∀ (w : aux_sym_9833.Field.AuxNs305.AuxNs1686 L) (sc : AuxStruct286) (g : aux_sym_6503) (p₀ : aux_sym_360 L)
    (τ₀ τ₁ : L ≃ₐ[ℚ] L) (G : AuxNs6046 (w.aux_decl_33 1) w.aux_sym_9065)
    (C : AuxNs423 g sc.n G.n τ₀ τ₁ (((G.q₀ : ℕ) : ℝ) * (1 - 1 / sc.T))) (G₀ e₀ ε₀ : ℝ),
    G.AuxNs1035 w c sc g p₀ τ₀ τ₁ G₀ e₀ ε₀ → ∀ k < G.n,
    (∀ x x' : w.W.M.F, w.AuxNs6522 sc (G.nnrealOptionDef_2 C k) (G.optionDef_89 k (w.algHomDef_175 1 (G.X k))) x →
      w.AuxNs6522 sc (G.nnrealOptionDef_2 C k) (G.optionDef_89 k (G.aux_sym_7269 k)) x' →
      dist ((w.aux_sym_195 p₀).aux_sym_344 (g.β.toNNReal • x')) ((w.aux_sym_195 p₀).aux_sym_344 (g.β.toNNReal • x)) ≤ g.β / sc.T) ∧
    ∀ c' : ℤ, (c' = 0 ∨ c' = 1) →
    ∀ x x' : w.W.M.F, w.AuxNs6522 sc (G.nnrealOptionDef_2 C k) (G.optionDef_72 c' k (w.algHomDef_175 1 (G.X k))) x →
      w.AuxNs6522 sc (G.nnrealOptionDef_2 C k) (G.optionDef_72 c' k (G.small (G.aux_sym_6888 c') k)) x' →
      dist ((w.aux_sym_195 p₀).aux_sym_344 (g.β.toNNReal • x')) ((w.aux_sym_195 p₀).aux_sym_344 (g.β.toNNReal • x)) ≤ g.β / sc.T := by
  classical
  obtain ⟨c₀, H⟩ := hR
  refine ⟨c₀, fun w sc g p₀ τ₀ τ₁ G C G₀ e₀ ε₀ hF k hk => ?_⟩
  obtain ⟨aux_sym_3336, hj0⟩ : ∃ j : Fin (G.n - k), (j : ℕ) = 0 := ⟨⟨0, by omega⟩, rfl⟩
  have hr : G.n - 1 - k < G.n := by omega
  have aux_sym_2971 : G.n - G.optionDef_5 k none = G.n - 1 - k + 1 := by simp only [optionDef_5]; omega
  have h_step_38518 : G.n - G.optionDef_5 k (some (.inr aux_sym_3336)) = G.n - 1 - k := by simp only [optionDef_5, hj0]; omega
  have hP : ((p₀.1.P : ℕ) : ℝ) = ((G.q₀ : ℕ) : ℝ) := by rw [hF.fld_14]
  have h_step_44540 : ((p₀.1.P : ℕ) : ℝ) ≤ sc.T := by rw [hP]; exact hF.fld_2985
  have hcard : (Fintype.card w.D : ℝ) * Fintype.card (Option (Fin k ⊕ Fin (G.n - k))) ≤ sc.T := by
    rw [Fintype.card_option, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin,
      show k + (G.n - k) + 1 = G.n + 1 by omega]
    have h := hF.card_le
    have hd : (0 : ℝ) ≤ Fintype.card w.D := by positivity
    push_cast
    nlinarith
  have hw1 : ∀ i, C.l (G.n - 1 - k) ≤ i → i < C.l (G.n - 1 - k) + C.Lw (G.n - 1 - k) →
      (C.S (G.n - G.optionDef_5 k none) (algHomDef_267 G.n τ₀ τ₁ (G.n - 1 - k))).f i =
        (C.S (G.n - G.optionDef_5 k (some (.inr aux_sym_3336))) (algHomDef_267 G.n τ₀ τ₁ (G.n - 1 - k))).f i + 1 := by
    intro i h1 h2
    rw [aux_sym_2971, h_step_38518, C.aux_sym_2959 _ hr i, if_pos ⟨h1, h2⟩]
  have aux_sym_5848 : ∀ i, (i < C.l (G.n - 1 - k) ∨ C.l (G.n - 1 - k) + C.Lw (G.n - 1 - k) ≤ i) →
      (C.S (G.n - G.optionDef_5 k none) (algHomDef_267 G.n τ₀ τ₁ (G.n - 1 - k))).f i =
        (C.S (G.n - G.optionDef_5 k (some (.inr aux_sym_3336))) (algHomDef_267 G.n τ₀ τ₁ (G.n - 1 - k))).f i := by
    intro i h
    rw [aux_sym_2971, h_step_38518, C.aux_sym_2959 _ hr i, if_neg (by omega), add_zero]
  have h_step_3053 : Real.exp ((C.Lw (G.n - 1 - k) : ℝ) * g.η) ≤ ((p₀.1.P : ℕ) : ℝ) * (1 - 1 / sc.T) := by
    rw [hP]; exact C.aux_sym_6851 _ hr
  have h_step_12431 : ∀ τ', τ' ≠ algHomDef_267 G.n τ₀ τ₁ (G.n - 1 - k) → ∀ i,
      (C.S (G.n - G.optionDef_5 k none) τ').f i = (C.S (G.n - G.optionDef_5 k (some (.inr aux_sym_3336))) τ').f i := by
    intro τ' hτ' i
    rw [aux_sym_2971, h_step_38518, C.fld_2627 _ hr τ' hτ']
  have h_step_49950 : p₀.1.ι (algHomDef_267 G.n τ₀ τ₁ (G.n - 1 - k) • (0 : 𝓞 L)) = 0 := by rw [_root_.smul_zero, map_zero]
  have h_step_54353 : ∀ Y : aux_sym_1797 → 𝓞 L, aux_sym_297 (fun o => w.algHomDef_175 1 (G.X k) o ≠ w.algHomDef_175 1 (G.X k) o + (0 : 𝓞 L) * Y o) ≤
      sc.τ / 4 := by
    intro Y
    rw [aux_sym_1069.aux_eq_zero_lem_86 fun o h => h (by simp)]
    linarith [sc.aux_sym_3445]
  have h_step_7013 : Loc (w.algHomDef_175 1 (G.X k)) :=
    (AuxNs4789.aux_lem_2022 G hk).1.comp (fun t => aux_sym_1850 (w.aux_decl_33 1) t.1)
  have h_step_4223 := AuxNs4789.aux_lem_2022 G hk
  have h_step_48926 : p₀.1.ι (algHomDef_267 G.n τ₀ τ₁ (G.n - 1 - k) • ((G.s : ℕ) : 𝓞 L)) = 0 := by
    have h1 : algHomDef_267 G.n τ₀ τ₁ (G.n - 1 - k) • ((G.s : ℕ) : 𝓞 L) = ((G.s : ℕ) : 𝓞 L) :=
      map_natCast (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) (algHomDef_267 G.n τ₀ τ₁ (G.n - 1 - k))) G.s
    rw [h1, map_natCast, CharP.cast_eq_zero_iff (aux_sym_7243 p₀.1.P) (p₀.1.P : ℕ), hF.fld_14]
    exact dvd_pow_self _ (by have := G.aux_sym_5529; omega)
  refine ⟨fun x x' hx hx' => ?_, fun c' hc' x x' hx hx' => ?_⟩
  · have h_step_17507 : ∀ v : aux_sym_1797 → 𝓞 L, G.optionDef_89 k v = fun α => α.elim v fun γ => w.algHomDef_175 1 (AuxNs4789.auxDef_832 G k γ) := by
      intro v
      funext α
      rcases α with _ | a | j
      · rfl
      · exact (AuxNs4789.aux_eq_lem_15629 G hk (.inl a)).symm
      · exact (AuxNs4789.aux_eq_lem_15629 G hk (.inr j)).symm
    have h_step_37464 : Loc (G.aux_sym_7269 k) := by
      rw [← G.aux_eq_lem_1288 hk.le]
      exact (G.aux_lem_26744 hk.le).1.comp (aux_sym_1850 (w.aux_decl_33 1))
    have h_step_32799 : aux_sym_297 (fun o => G.aux_sym_7269 k o ≠ w.algHomDef_175 1 (G.X k) o +
        ((G.s : ℕ) : 𝓞 L) * w.algHomDef_175 1 (AuxNs4789.auxDef_832 G k (.inr aux_sym_3336)) o) ≤ sc.τ / 4 := by
      have e : w.algHomDef_175 1 (AuxNs4789.auxDef_832 G k (.inr aux_sym_3336)) = G.aux_sym_7269 (k + 1) := by
        show (fun ω => aux_sym_1850 (w.aux_decl_33 1) (AuxNs4789.auxDef_832 G k (.inr aux_sym_3336) ω)) = _
        rw [AuxNs4789.aux_eq_lem_15629 G hk]
        simp only [AuxNs4789.aux_sym_204, Sum.elim_inr, hj0, add_zero, AuxNs6046.auxDef_4538]
        rw [if_neg (by omega)]
      rw [e]
      exact (G.aux_le_lem_6784 hk).trans (AuxNs4789.card_le_lem_49 hF)
    rw [h_step_17507] at hx hx'
    rw [dist_comm]
    exact H w sc g hF.aux_sym_7415 p₀ h_step_44540 (Fin k) (Fin (G.n - k)) aux_sym_3336 hcard (algHomDef_267 G.n τ₀ τ₁ (G.n - 1 - k))
      (fun i => C.S (G.n - G.optionDef_5 k i.1) i.2) (fun _ _ => C.aux_sym_5963 _ _ _) (fun _ _ => C.aux_sym_1246 _ _ _)
      (C.l (G.n - 1 - k)) (C.Lw (G.n - 1 - k)) hw1 aux_sym_5848 h_step_3053 h_step_12431
      (G.aux_sym_10933 k) (AuxNs4789.auxDef_7395 G k) (AuxNs4789.auxDef_12692 G k) (G.X k) (AuxNs4789.low G k) (AuxNs4789.high G k)
      (AuxNs4789.exp_card_le_lem_4 hF k) (AuxNs4789.exp_card_le_lem_5 hF k) h_step_4223
      (AuxNs4789.auxDef_6721 G k) (AuxNs4789.auxDef_832 G k) (AuxNs4789.aux_lem_26109 G hk) (AuxNs4789.aux_lem_16670 G hk)
      (AuxNs4789.aux_lem_26070 G hk) (fun γ => ⟨AuxNs4789.aux_le_lem_9304 hF hk γ, AuxNs4789.log_card_le_lem_100 hF hk γ⟩)
      (fun P hP => AuxNs4789.alg_hom_zmod_exists_lem_6 hF hk hP) (AuxNs4789.aux_le_lem_10539 hF hk aux_sym_3336 hj0) (AuxNs4789.log_card_le_lem_68 hF k)
      0 ((G.s : ℕ) : 𝓞 L) h_step_49950 h_step_48926 (AuxNs4789.number_field_log_le_lem hF) (AuxNs4789.number_field_log_le_lem_2 hF hk)
      (w.algHomDef_175 1 (G.X k)) (G.aux_sym_7269 k) h_step_7013 h_step_37464 (h_step_54353 _) h_step_32799 x x' hx hx'
  · have vS : ∀ v : aux_sym_1797 → 𝓞 L, G.optionDef_72 c' k v =
        fun α => α.elim v fun γ => w.algHomDef_175 1 (AuxNs4789.auxDef_13575 G c' k γ) := by
      intro v
      funext α
      rcases α with _ | a | j
      · rfl
      · exact (AuxNs4789.aux_eq_lem_15391 G hc' hk (.inl a)).symm
      · exact (AuxNs4789.aux_eq_lem_15391 G hc' hk (.inr j)).symm
    have h_step_44607 : Loc (G.small (G.aux_sym_6888 c') k) := by
      rw [← G.aux_eq_lem_9434 hc' hk]
      exact (G.aux_lem_4717 hc' hk).1.comp (aux_sym_1850 (w.aux_decl_33 1))
    have h_step_53680 : p₀.1.ι (algHomDef_267 G.n τ₀ τ₁ (G.n - 1 - k) •
        (if k + 1 < G.n then G.π k else G.π k * (c' : 𝓞 L))) = 0 := by
      split_ifs
      · exact hF.fld_2202 k hk
      · rw [smul_mul', map_mul, hF.fld_2202 k hk, zero_mul]
    have h_step_33278 : aux_sym_297 (fun o => G.small (G.aux_sym_6888 c') k o ≠ w.algHomDef_175 1 (G.X k) o +
        (if k + 1 < G.n then G.π k else G.π k * (c' : 𝓞 L)) * w.algHomDef_175 1 (AuxNs4789.auxDef_13575 G c' k (.inr aux_sym_3336)) o) ≤
        sc.τ / 4 := by
      have e : w.algHomDef_175 1 (AuxNs4789.auxDef_13575 G c' k (.inr aux_sym_3336)) = G.auxDef_2327 c' k (k + 1) := by
        show (fun ω => aux_sym_1850 (w.aux_decl_33 1) (AuxNs4789.auxDef_13575 G c' k (.inr aux_sym_3336) ω)) = _
        rw [AuxNs4789.aux_eq_lem_15391 G hc' hk]
        simp only [AuxNs4789.aux_sym_204, Sum.elim_inr, hj0, add_zero]
      rw [e]
      refine le_trans (AuxNs325.aux_le_lem_3747 fun o h => ?_) ((G.aux_le_lem_5651 hc' hk).trans (AuxNs4789.aux_le_lem_8017 hF))
      by_cases h1 : k + 1 < G.n
      · simp only [AuxNs6046.auxDef_2327, if_neg (show ¬ k + 1 < k by omega), if_neg (show k + 1 ≠ G.n by omega),
          if_pos h1] at h
        exact h
      · have h2 : k + 1 = G.n := by omega
        simp only [AuxNs6046.auxDef_2327,  if_neg (show ¬ k + 1 < k by omega), if_pos h2, if_neg h1] at h
        have e2 : G.small (G.aux_sym_6888 c') (k + 1) o = (c' : 𝓞 L) * aux_sym_1850 (w.aux_decl_33 1) (G.R o) := by
          simp only [AuxNs6046.small, show G.n - (k + 1) = 0 by omega, AuxNs6046.auxDef_10113, AuxNs6046.aux_sym_6888]
        rw [e2]
        intro h'
        apply h
        rw [h']
        ring
    rw [vS] at hx hx'
    rw [dist_comm]
    exact H w sc g hF.aux_sym_7415 p₀ h_step_44540 (Fin k) (Fin (G.n - k)) aux_sym_3336 hcard (algHomDef_267 G.n τ₀ τ₁ (G.n - 1 - k))
      (fun i => C.S (G.n - G.optionDef_5 k i.1) i.2) (fun _ _ => C.aux_sym_5963 _ _ _) (fun _ _ => C.aux_sym_1246 _ _ _)
      (C.l (G.n - 1 - k)) (C.Lw (G.n - 1 - k)) hw1 aux_sym_5848 h_step_3053 h_step_12431
      (G.aux_sym_10933 k) (AuxNs4789.auxDef_7395 G k) (AuxNs4789.auxDef_12692 G k) (G.X k) (AuxNs4789.low G k) (AuxNs4789.high G k)
      (AuxNs4789.exp_card_le_lem_4 hF k) (AuxNs4789.exp_card_le_lem_5 hF k) h_step_4223
      (AuxNs4789.auxDef_11316 G k) (AuxNs4789.auxDef_13575 G c' k) (AuxNs4789.aux_lem_6838 G hc' hk) (AuxNs4789.aux_lem_33543 G c' hk)
      (AuxNs4789.aux_lem_15486 G c' hk)
      (fun γ => ⟨AuxNs4789.aux_le_lem_10299 hF hk γ, AuxNs4789.log_card_le_lem_35 hF hk γ⟩)
      (fun P hP => AuxNs4789.alg_hom_zmod_exists_lem_5 hF hc' hk hP) (AuxNs4789.aux_le_lem_5429 hF hk aux_sym_3336 hj0) (AuxNs4789.log_card_le_lem_68 hF k)
      0 (if k + 1 < G.n then G.π k else G.π k * (c' : 𝓞 L)) h_step_49950 h_step_53680 (AuxNs4789.number_field_log_le_lem hF)
      (AuxNs4789.number_field_log_le_lem_3 hF hk hc')
      (w.algHomDef_175 1 (G.X k)) (G.small (G.aux_sym_6888 c') k) h_step_7013 h_step_44607 (h_step_54353 _) h_step_33278 x x' hx hx'

end aux_sym_9833.Field.AuxNs6046
