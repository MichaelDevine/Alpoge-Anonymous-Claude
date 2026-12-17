module
public import Proofs.Measure.MeasureGaloisNumberField329
public import Proofs.Measure.MeasurableMeasureGalois14
public import Proofs.Measure.MeasureGaloisNumberField267
public import Proofs.Measure.MeasureGaloisNumberFieldLe374
public import Proofs.Measure.MeasureGaloisNumberFieldLe360

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal

namespace aux_sym_9833.Field.AuxNs305.AuxNs6869.MeasureGaloisNs104
open aux_sym_9833 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305 aux_sym_9833.Field.AuxNs305.AuxNs6869

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem of_alg_hom_nnreal_lem_22 {g : aux_sym_6503} {ν : Type} {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {x y : ν}
    {τ : L ≃ₐ[ℚ] L} {lo hi : ℝ} (h : auxDef_6478 (g := g) a x y τ lo hi) (hβ : 0 < g.β) (hη : 0 < g.η)
    (hhi : hi ≤ lo) (hi' : ℝ) : auxDef_6478 (g := g) a x y τ lo hi' := by
  obtain ⟨A, B, h1, h2, h3, h4, h5⟩ := h
  refine ⟨A, B, h1, h2, h3, h4, fun i => ?_⟩
  obtain ⟨e1, e2, aux_sym_7858, aux_sym_755⟩ := h5 i
  refine ⟨e1, e2, aux_sym_7858, fun aux_sym_8036 => ?_⟩
  obtain ⟨l1, aux_sym_1247⟩ := aux_sym_755 aux_sym_8036
  have hlt : expDef_47 g i < expDef_47 g (i + 1) := by
    unfold expDef_47
    have hi : (i : ℝ) * g.η < ((i + 1 : ℕ) : ℝ) * g.η := by push_cast; nlinarith
    exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr hi) hβ
  exact absurd (aux_sym_1247.trans (hhi.trans l1)) (not_le.mpr hlt)

theorem eq_of_finset_lem_194 {κ : Type} {Ps : Finset (aux_sym_360 L)} {n : ℕ} (p : Ps) (j : ℕ) (α : κ) :
    finsetDef_309 (n := n) p (j + 1) α = Sum.inr (p, α, ⟨j % (2 * n + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩) := by
  simp [finsetDef_309]

theorem eq_of_finset_lem_195 {κ : Type} {Ps : Finset (aux_sym_360 L)} {n : ℕ} (p : Ps) {j j' : ℕ} {α α' : κ}
    (hj : j ≤ 2 * n + 1) (hj' : j' ≤ 2 * n + 1) (h : finsetDef_309 (n := n) p j α = finsetDef_309 p j' α') :
    j = j' ∧ α = α' := by
  unfold finsetDef_309 at h
  split_ifs at h with h1 h2 h2 <;>
    simp only [Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq, Fin.mk.injEq, true_and, reduceCtorEq] at h
  all_goals first
    | exact ⟨by omega, h⟩
    | (obtain ⟨hα, hm⟩ := h
       rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hm
       exact ⟨by omega, hα⟩)

end aux_sym_9833.Field.AuxNs305.AuxNs6869.MeasureGaloisNs104

namespace aux_sym_9833.Field.AuxNs305.AuxNs6869
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
theorem alg_hom_finset_le_lem_5 (hH : expNnrealDef_4 L) : ∃ h_step_9426 : ℕ, 10 ≤ h_step_9426 ∧ ∀ c₂ : ℕ, h_step_9426 ≤ c₂ → ∀ cF : ℕ, c₂ ≤ cF → ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (w : AuxNs1686 L) (sc : AuxStruct286) (g : aux_sym_6503) (σ : L ≃ₐ[ℚ] L) (κ : Type) [Fintype κ] [DecidableEq κ]
      (iA aux_sym_6470 : κ → ℕ) (S : κ → AuxNs38 g) (q : κ → ℕ) [∀ α, NeZero (q α)]
      (J : ∀ α, w.AuxNs3532 sc (q α) (fun τ' => (algHomDef_44 σ (g.aux_sym_4361 (iA α) (aux_sym_6470 α)) (S α) τ').aux_sym_3831))
      (Θ : κ → Type) [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)] [∀ α, Nonempty (Θ α)]
      (X : ∀ α, aux_sym_1797 → aux_sym_8728 w.D (q α)) (V : ∀ α, aux_sym_1797 → Θ α) (Ps : Finset (aux_sym_360 L)) (s : κ → aux_sym_360 L → ℝ),
      AuxNs4173 w c sc g σ iA aux_sym_6470 S q X V Ps s →
      σ ≠ 1 →
    ∀ U : AlgHomFinsetStruct w c c₂ cF sc g σ iA aux_sym_6470 S q J X V Ps, letI := U.lv.h_step_30265; ∀ p (hp : p ∈ Ps),
      (w.aux_sym_195 p).b (U.lv.Λ.aux_sym_283 U.lv.aux_sym_1614)
          ((w.aux_sym_195 p).aux_sym_344 (nnrealDef_101 w p (fun α => U.lv.aux_sym_1614 (finsetDef_309 ⟨p, hp⟩ 0 α)) fun α => (s α p).toNNReal)) ≤
        (w.aux_sym_195 p).b (U.lv.Λ.aux_sym_283 U.lv.aux_sym_1614)
          ((w.aux_sym_195 p).aux_sym_344 (nnrealDef_101 w p (fun α => U.lv.aux_sym_1614 (finsetDef_309 ⟨p, hp⟩ sc.n α)) fun α => (s α p).toNNReal)) +
        ∑ α, (sc.n : ℝ) * (16 * Real.log (g.β * sc.T ^ 61) * (5 * expDef_47 g (iA α) / (aux_sym_1974 p : ℝ)) +
          g.β * (sc.T ^ 50)⁻¹) := by
  obtain ⟨h_step_56038, -, h_step_7145⟩ := aux_decl_44 hH
  refine ⟨max 10 h_step_56038, le_max_left _ _, fun c₂ hc₂ cF hcF => ?_⟩
  have h_step_9147 : h_step_56038 ≤ c₂ := (le_max_right _ _).trans hc₂
  have h_step_36329 : 10 ≤ c₂ := (le_max_left _ _).trans hc₂
  obtain ⟨c₁, h₁⟩ := alg_hom_finset_le_lem_18 (L := L) c₂ cF
  obtain ⟨c₃, h₃⟩ := alg_hom_finset_le_lem_19 (L := L) c₂ cF
  obtain ⟨c₄, h₄⟩ := alg_hom_finset_le_lem_17 (L := L) c₂ cF
  obtain ⟨h_step_17870, h₅⟩ := alg_hom_finset_le_lem_15 (L := L) c₂ cF h_step_36329
  obtain ⟨c₆, h₆⟩ := alg_hom_finset_le_lem (L := L) c₂ cF h_step_36329
  refine ⟨max (max c₁ c₃) (max c₄ (max h_step_17870 c₆)), ?_⟩
  intro c hc w sc g σ κ _ _ iA aux_sym_6470 S q _ J Θ _ _ _ X V Ps s hyp hσ U
  letI := U.lv.h_step_30265
  intro p hp
  have hc₁ : c₁ ≤ c := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hc
  have hc₃ : c₃ ≤ c := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hc
  have hc₄ : c₄ ≤ c := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hc
  have h_step_26086 : h_step_17870 ≤ c := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hc
  have h_step_48336 : c₆ ≤ c := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hc
  have hcard := h₅ c h_step_26086 w sc g σ κ iA aux_sym_6470 S q J Θ X V Ps s hyp U
  have h_step_14260 := h₆ c h_step_48336 w sc g σ κ iA aux_sym_6470 S q J Θ X V Ps s hyp U
  have h_step_22432 := U.fld_97 p hp
  have h_step_17854 : (100 : ℝ) ≤ sc.T := (U.ctx p hp).fld_1559
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := by linarith
  have h_step_41466 : (0 : ℝ) < sc.T := by linarith
  have h_step_18690 : sc.T ^ 39 ≤ g.β := by
    have h3 := (U.ctx p hp).aux_sym_7415.1.2.2.2.1
    rw [(U.ctx p hp).T_eq, ← pow_mul] at h3
    exact (pow_le_pow_right₀ aux_sym_9572 (by omega)).trans h3
  have h_step_49034 : 0 < g.β := lt_of_lt_of_le (by positivity) h_step_18690
  have h_step_6479 : 0 < g.η := lt_of_lt_of_le (inv_pos.mpr h_step_41466) (U.ctx p hp).eta
  let aux_sym_5409 : Ps := ⟨p, hp⟩
  let st : κ → ℝ≥0 := fun α => (s α p).toNNReal
  let F : (κ → finsetDef_376 κ Ps sc.n) → ℝ := fun pos =>
    (w.aux_sym_195 p).b (U.lv.Λ.aux_sym_283 U.lv.aux_sym_1614) (nnrealDef_74 w p U.lv.aux_sym_1614 pos st)
  let aux_sym_4185 : κ → ℝ := fun α => 16 * Real.log (g.β * sc.T ^ 61) * (5 * expDef_47 g (iA α) / (aux_sym_1974 p : ℝ)) +
    g.β * (sc.T ^ 50)⁻¹
  have aux_sym_5024 : ∀ j < sc.n, ∀ (α₀ : κ) (pos : κ → finsetDef_376 κ Ps sc.n), Function.Injective pos →
      pos α₀ = finsetDef_309 aux_sym_5409 j α₀ → finsetDef_309 aux_sym_5409 (j + 1) α₀ ∉ Set.range pos →
      F pos ≤ F (Function.update pos α₀ (finsetDef_309 aux_sym_5409 (j + 1) α₀)) + aux_sym_4185 α₀ := by
    intro j hj α₀ pos hinj hpos hy
    have h_step_20804 : 4 ≤ aux_sym_1974 p := by
      have h_step_17156 := (hyp.aux_sym_5528 p hp).2.2.2 α₀
      have he : 1 ≤ Real.exp (((aux_sym_6470 α₀ : ℝ) - iA α₀) * g.η) :=
        Real.one_le_exp (mul_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr (hyp.tiles α₀).1)) h_step_6479.le)
      have h4 : (4 : ℝ) ≤ (aux_sym_1974 p : ℝ) := by simp only [aux_sym_1974]; linarith
      exact_mod_cast h4
    have h_step_11224 := (h₄ c hc₄ w sc g σ κ iA aux_sym_6470 S q J Θ X V Ps s hyp U p hp hσ α₀).1 j hj
    have h_step_41741 : 0 ≤ 5 * expDef_47 g (iA α₀) / (aux_sym_1974 p : ℝ) :=
      div_nonneg (mul_nonneg (by norm_num) (mul_nonneg h_step_49034.le (Real.exp_pos _).le)) (Nat.cast_nonneg _)
    obtain ⟨hi, h_step_55113, hhi⟩ : ∃ hi : ℝ, auxDef_6478 (g := logDef_70 g sc.T) (algHomNnrealFinsetDef_2 g σ sc.n iA aux_sym_6470 S)
        (finsetDef_309 aux_sym_5409 j α₀) (finsetDef_309 aux_sym_5409 (j + 1) α₀) σ g.β hi ∧ hi ≤ 5 * expDef_47 g (iA α₀) / (aux_sym_1974 p : ℝ) := by
      rcases Nat.eq_zero_or_pos (aux_sym_8334 g (iA α₀) (aux_sym_1974 p)) with h0 | h0
      · refine ⟨0, MeasureGaloisNs104.of_alg_hom_nnreal_lem_22 h_step_11224 h_step_49034 h_step_6479 ?_ 0, h_step_41741⟩
        rw [h0]
        simp [expDef_47]
      · exact ⟨_, h_step_11224, (aux_le_lem_7585 g (iA α₀) (aux_sym_1974 p) h_step_20804).2 h0⟩
    have h_step_52402 : (U.ctx p hp).AuxNs421 (finsetDef_61 (Ps := Ps) g sc.T sc.n q (finsetDef_309 aux_sym_5409 (j + 1) α₀)) := by
      rw [MeasureGaloisNs104.eq_of_finset_lem_194]
      exact h₁ c hc₁ w sc g σ κ iA aux_sym_6470 S q J Θ X V Ps s hyp U p hp α₀ _
    have hsucc : (finsetDef_61 (Ps := Ps) g sc.T sc.n q (finsetDef_309 aux_sym_5409 (j + 1) α₀) : ℝ) * (U.ctx p hp).Γ ≤
        finsetDef_61 (Ps := Ps) g sc.T sc.n q (finsetDef_309 aux_sym_5409 j α₀) := by
      exact_mod_cast h₃ c hc₃ w sc g σ κ iA aux_sym_6470 S q J Θ X V Ps s hyp U p hp α₀ j (by omega)
    have aux_sym_5417 := (h_step_22432.2 (finsetDef_309 aux_sym_5409 j α₀)).2.2
    have hxy : finsetDef_309 aux_sym_5409 j α₀ ≠ finsetDef_309 aux_sym_5409 (j + 1) α₀ := fun h =>
      absurd (MeasureGaloisNs104.eq_of_finset_lem_195 (n := sc.n) aux_sym_5409 (by omega) (by omega) h).1 (by omega)
    have hst : ∀ α, (st α : ℝ) ≤ (logDef_70 g sc.T).β * sc.T := fun α => by
      simp only [st, Real.coe_toNNReal']
      exact max_le (hyp.weights α p).2 (mul_nonneg h_step_49034.le h_step_41466.le)
    have hd := h_step_7145 c₂ h_step_9147 cF hcF w U.sc₂ (logDef_70 g sc.T) sc.T σ p κ (U.ctx p hp) (finsetDef_376 κ Ps sc.n)
      (finsetDef_61 (Ps := Ps) g sc.T sc.n q) (algHomNnrealFinsetDef_2 g σ sc.n iA aux_sym_6470 S) (U.sc₂.T ^ 5)⁻¹ U.lv.Λ le_rfl h_step_22432
      hcard U.lv.aux_sym_1614 (AuxNs2909.aux_decl_90 (E := fun o γ => U.lv.aux_sym_1614 γ o) (E' := fun o α => V α o) U.lv.fld_2415) h_step_14260
      (finsetDef_309 aux_sym_5409 j α₀) (finsetDef_309 aux_sym_5409 (j + 1) α₀) g.β hi (5 * expDef_47 g (iA α₀) / (aux_sym_1974 p : ℝ)) hxy hσ h_step_18690
      h_step_55113 le_rfl hhi h_step_41741 h_step_52402 hsucc aux_sym_5417 pos hinj α₀ hpos hy st hst
    have hz : sc.T ^ (-50 : ℤ) = (sc.T ^ 50)⁻¹ := by rw [zpow_neg]; norm_cast
    have h_step_11827 : (logDef_70 g sc.T).β = g.β := rfl
    rw [h_step_11827, hz] at hd
    simp only [F, aux_sym_4185]
    linarith
  let h_step_20668 : ℕ → Finset κ → κ → finsetDef_376 κ Ps sc.n := fun j M α =>
    if α ∈ M then finsetDef_309 aux_sym_5409 (j + 1) α else finsetDef_309 aux_sym_5409 j α
  have h_step_47950 : ∀ j M, j < sc.n → Function.Injective (h_step_20668 j M) := by
    intro j M hj α α' h
    simp only [h_step_20668] at h
    split_ifs at h <;> exact (MeasureGaloisNs104.eq_of_finset_lem_195 (n := sc.n) aux_sym_5409 (by omega) (by omega) h).2
  have h_step_29544 : ∀ j < sc.n, ∀ M : Finset κ, F (h_step_20668 j ∅) ≤ F (h_step_20668 j M) + ∑ α ∈ M, aux_sym_4185 α := by
    intro j hj M
    refine Finset.induction_on M (by simp) ?_
    intro a M ha ih
    have h_step_28212 : Function.update (h_step_20668 j M) a (finsetDef_309 aux_sym_5409 (j + 1) a) = h_step_20668 j (insert a M) := by
      funext α
      by_cases h : α = a
      · subst h
        simp [h_step_20668]
      · simp [h_step_20668, Function.update_of_ne h, Finset.mem_insert, h]
    have hpa : h_step_20668 j M a = finsetDef_309 aux_sym_5409 j a := by simp [h_step_20668, ha]
    have hy : finsetDef_309 aux_sym_5409 (j + 1) a ∉ Set.range (h_step_20668 j M) := by
      rintro ⟨α, hα⟩
      simp only [h_step_20668] at hα
      split_ifs at hα with h_step_48535
      · obtain ⟨-, rfl⟩ := MeasureGaloisNs104.eq_of_finset_lem_195 (n := sc.n) aux_sym_5409 (by omega) (by omega) hα
        exact ha h_step_48535
      · exact absurd (MeasureGaloisNs104.eq_of_finset_lem_195 (n := sc.n) aux_sym_5409 (by omega) (by omega) hα).1 (by omega)
    have h1 := aux_sym_5024 j hj a (h_step_20668 j M) (h_step_47950 j M hj) hpa hy
    rw [h_step_28212] at h1
    rw [Finset.sum_insert ha]
    linarith
  have h_step_35972 : ∀ j ≤ sc.n, F (h_step_20668 0 ∅) ≤ F (h_step_20668 j ∅) + (j : ℝ) * ∑ α, aux_sym_4185 α := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have h1 := ih (by omega)
      have h2 := h_step_29544 j (by omega) Finset.univ
      have h3 : h_step_20668 j Finset.univ = h_step_20668 (j + 1) ∅ := by
        funext α
        simp [h_step_20668]
      rw [h3] at h2
      have h4 : ((j + 1 : ℕ) : ℝ) * ∑ α, aux_sym_4185 α = (j : ℝ) * ∑ α, aux_sym_4185 α + ∑ α, aux_sym_4185 α := by
        push_cast
        ring
      rw [h4]
      linarith
  have hfin := h_step_35972 sc.n le_rfl
  have h0 : h_step_20668 0 ∅ = fun α => finsetDef_309 aux_sym_5409 0 α := by
    funext α
    simp [h_step_20668]
  have hn : h_step_20668 sc.n ∅ = fun α => finsetDef_309 aux_sym_5409 sc.n α := by
    funext α
    simp [h_step_20668]
  rw [h0, hn] at hfin
  rw [← Finset.mul_sum]
  exact hfin

end aux_sym_9833.Field.AuxNs305.AuxNs6869
