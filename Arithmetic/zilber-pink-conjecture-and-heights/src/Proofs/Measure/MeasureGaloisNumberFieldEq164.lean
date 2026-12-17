module
public import Proofs.Measure.MeasureGaloisNumberField329
public import Proofs.Measure.MeasurableMeasureGalois14
public import Proofs.Measure.MeasureGaloisNumberFieldLe396
public import Proofs.Measure.MeasureGaloisNumberFieldLe374
public import Proofs.Measure.MeasureGaloisNumberFieldLe416
public import Proofs.Galois.GaloisNumberFieldRingHomLe4
public import Proofs.Measure.MeasureZmodPrime156

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal

namespace aux_sym_9833.Field.AuxNs305.AuxNs6869.MeasureGaloisNs154
open aux_sym_9833 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305 aux_sym_9833.Field.AuxNs305.AuxNs6869

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem eq_of_finset_lem_303 {κ : Type} {Ps : Finset (aux_sym_360 L)} {n : ℕ} (p : Ps) {j j' : ℕ} {α α' : κ}
    (h : (finsetDef_309 p j α : finsetDef_376 κ Ps n) = finsetDef_309 p j' α') : α = α' := by
  unfold finsetDef_309 at h
  split_ifs at h <;> simp_all

theorem of_finset_lem_233 {κ : Type} {Ps : Finset (aux_sym_360 L)} {n : ℕ} (p : Ps) {j : ℕ} (hj : j ≠ 0) (α : κ) :
    (finsetDef_309 p j α : finsetDef_376 κ Ps n) =
      Sum.inr (p, α, ⟨(j - 1) % (2 * n + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩) := if_neg hj

theorem ne_of_finset_lem_4 {κ : Type} {Ps : Finset (aux_sym_360 L)} {n : ℕ} (p : Ps) {j : ℕ} (hj : j ≤ 2 * n) (α : κ) :
    (finsetDef_309 p j α : finsetDef_376 κ Ps n) ≠ finsetDef_309 p (j + 1) α := by
  intro h
  rw [of_finset_lem_233 p (Nat.succ_ne_zero j)] at h
  by_cases h0 : j = 0
  · subst h0
    simp [finsetDef_309] at h
  · rw [of_finset_lem_233 p h0] at h
    simp only [Sum.inr.injEq, Prod.mk.injEq, Fin.mk.injEq, true_and] at h
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h
    omega

theorem card_le_of_finset_lem_79 {κ ν : Type} [Fintype κ] [DecidableEq κ] (F : (κ → ν) → ℝ) (a b : κ → ν) (ε : ℝ)
    (h : ∀ (M : Finset κ) (α₀ : κ), α₀ ∉ M →
      F (fun α => if α ∈ M then b α else a α) ≤
        F (Function.update (fun α => if α ∈ M then b α else a α) α₀ (b α₀)) + ε) :
    F a ≤ F b + Fintype.card κ * ε := by
  have key : ∀ M : Finset κ, F a ≤ F (fun α => if α ∈ M then b α else a α) + M.card * ε := by
    intro M
    induction M using Finset.induction_on with
    | empty => simp
    | insert x M hx ih =>
      have h1 := h M x hx
      have e : Function.update (fun α => if α ∈ M then b α else a α) x (b x) =
          fun α => if α ∈ insert x M then b α else a α := by
        funext α
        by_cases hα : α = x
        · subst hα; simp
        · simp [Function.update, hα]
      rw [e] at h1
      rw [Finset.card_insert_of_notMem hx]
      push_cast
      linarith
  have := key Finset.univ
  simpa using this

theorem aux_le_lem_8404 (G : ℕ → ℝ) (n k : ℕ) (ε : ℝ) (h : ∀ j, n ≤ j → j < n + k → G j ≤ G (j + 1) + ε) :
    G n ≤ G (n + k) + k * ε := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 := ih (fun j hj hjk => h j hj (by omega))
    have h2 := h (n + k) (by omega) (by omega)
    show G n ≤ G (n + k + 1) + ((k + 1 : ℕ) : ℝ) * ε
    push_cast
    linarith

theorem exp_le_lem_106 (β η a t P : ℝ) (f : ℕ) (hβ : 0 < β) (hf : 1 ≤ f) (hP : 0 < P)
    (h_step_17156 : 16 * Real.exp ((t - a) * η) ≤ P) :
    P ^ (f - 1) * (β * Real.exp (t * η)) ≤ P ^ f * (β * Real.exp (a * η)) / 2 := by
  have hA : 0 ≤ P ^ (f - 1) * (β * Real.exp (a * η)) := by positivity
  have he : Real.exp (t * η) = Real.exp (a * η) * Real.exp ((t - a) * η) := by
    rw [← Real.exp_add]; ring_nf
  have hPf : P ^ f = P ^ (f - 1) * P := by rw [← pow_succ]; congr 1; omega
  rw [he, hPf]
  have h2 : Real.exp ((t - a) * η) ≤ P / 2 := by linarith [Real.exp_pos ((t - a) * η)]
  calc P ^ (f - 1) * (β * (Real.exp (a * η) * Real.exp ((t - a) * η)))
      = (P ^ (f - 1) * (β * Real.exp (a * η))) * Real.exp ((t - a) * η) := by ring
    _ ≤ (P ^ (f - 1) * (β * Real.exp (a * η))) * (P / 2) := mul_le_mul_of_nonneg_left h2 hA
    _ = P ^ (f - 1) * P * (β * Real.exp (a * η)) / 2 := by ring

theorem aux_le_lem_2827 (x y P : ℝ) (f : ℕ) (hx : 0 ≤ x) (hf : 1 ≤ f) (hP : 0 < P) (h : 4 * x / P ≤ y) :
    P ^ (f - 1) * x ≤ P ^ f * y / 2 := by
  have hPf : P ^ f = P ^ (f - 1) * P := by rw [← pow_succ]; congr 1; omega
  have hq : 0 ≤ P ^ (f - 1) := by positivity
  have h' : 4 * x ≤ y * P := by rwa [div_le_iff₀ hP] at h
  rw [hPf]
  nlinarith [mul_le_mul_of_nonneg_left h' hq, mul_nonneg hq hx]

theorem aux_le_lem_1574 (g : aux_sym_6503) {i i' : ℕ} (h : i ≤ i') : expDef_47 g i ≤ expDef_47 g i' := by
  unfold expDef_47
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2
    (mul_le_mul_of_nonneg_right (Nat.cast_le.2 h) g.fld_2681.le)) g.fld_2271.le

theorem aux_le_lem_6146 (g : aux_sym_6503) (i : ℕ) : g.β ≤ expDef_47 g i := by
  have := aux_le_lem_1574 g (Nat.zero_le i)
  simpa [expDef_47] using this

theorem exp_eq_lem_44 (g : aux_sym_6503) (i : ℕ) : Real.exp (-g.η) * expDef_47 g (i + 1) = expDef_47 g i := by
  unfold expDef_47
  rw [mul_left_comm, ← Real.exp_add]
  congr 2
  push_cast
  ring

end aux_sym_9833.Field.AuxNs305.AuxNs6869.MeasureGaloisNs154

namespace aux_sym_9833.Field.AuxNs305.AuxNs6869
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
theorem alg_hom_finset_le_lem_11 (hH : expNnrealDef_4 L) : ∃ h_step_9426 : ℕ, 10 ≤ h_step_9426 ∧ ∀ c₂ : ℕ, h_step_9426 ≤ c₂ → ∀ cF : ℕ, c₂ ≤ cF → ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (w : AuxNs1686 L) (sc : AuxStruct286) (g : aux_sym_6503) (σ : L ≃ₐ[ℚ] L) (κ : Type) [Fintype κ] [DecidableEq κ]
      (iA aux_sym_6470 : κ → ℕ) (S : κ → AuxNs38 g) (q : κ → ℕ) [∀ α, NeZero (q α)]
      (J : ∀ α, w.AuxNs3532 sc (q α) (fun τ' => (algHomDef_44 σ (g.aux_sym_4361 (iA α) (aux_sym_6470 α)) (S α) τ').aux_sym_3831))
      (Θ : κ → Type) [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)] [∀ α, Nonempty (Θ α)]
      (X : ∀ α, aux_sym_1797 → aux_sym_8728 w.D (q α)) (V : ∀ α, aux_sym_1797 → Θ α) (Ps : Finset (aux_sym_360 L)) (s : κ → aux_sym_360 L → ℝ),
      AuxNs4173 w c sc g σ iA aux_sym_6470 S q X V Ps s →
      σ ≠ 1 →
    ∀ U : AlgHomFinsetStruct w c c₂ cF sc g σ iA aux_sym_6470 S q J X V Ps, letI := U.lv.h_step_30265; ∀ p (hp : p ∈ Ps),
      aux_sym_6129 (w.auxDef_6224 p (U.lv.Λ.aux_sym_283 U.lv.aux_sym_1614))
               (w.auxDef_6224 p ((U.ctx p hp).U.aux_sym_10815 _ ((U.ctx p hp).aux_lem_28808 fun α => (U.fld_97 p hp).2 _)
                 fun α => U.lv.aux_sym_1614 (finsetDef_309 ⟨p, hp⟩ sc.n α))) ≤
        aux_sym_6129 (w.auxDef_6224 p (U.lv.Λ.aux_sym_283 U.lv.aux_sym_1614))
          (w.auxDef_6224 p ((U.ctx p hp).U.aux_sym_10815 _ ((U.ctx p hp).aux_lem_28808 fun α => (U.fld_97 p hp).2 _)
            fun α => U.lv.aux_sym_1614 (finsetDef_309 ⟨p, hp⟩ (2 * sc.n + 1) α))) +
        (sc.n + 1) * Fintype.card κ * (sc.T ^ 30)⁻¹ := by

  obtain ⟨aux_sym_10311, h_step_54585, hA⟩ := alg_hom_exp_ne_zero_lem_8 hH
  obtain ⟨aux_sym_519, h_step_30259, hB⟩ := alg_hom_exp_ne_zero_lem_6 hH
  refine ⟨max aux_sym_10311 aux_sym_519, le_trans (by norm_num) (le_trans h_step_54585 (le_max_left _ _)), ?_⟩
  intro c₂ hc₂ cF hcF
  obtain ⟨c1, h1⟩ := alg_hom_finset_le_lem_18 (L := L) c₂ cF
  obtain ⟨c2, h2⟩ := alg_hom_finset_le_lem_19 (L := L) c₂ cF
  obtain ⟨aux_sym_10146, h3⟩ := alg_hom_finset_le_lem_17 (L := L) c₂ cF
  obtain ⟨aux_sym_10046, h4⟩ := MeasureGaloisNs185.alg_hom_finset_le_lem_9 hH c₂ cF
  refine ⟨max (max c1 c2) (max aux_sym_10146 aux_sym_10046), ?_⟩
  intro c hc w sc g σ κ _ _ iA aux_sym_6470 S q _ J Θ _ _ _ X V Ps s hyp hσ U
  intro p hp
  letI := U.lv.h_step_30265
  have hc1 : c1 ≤ c := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hc
  have aux_sym_514 : c2 ≤ c := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hc
  have hc3 : aux_sym_10146 ≤ c := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hc
  have h_step_8279 : aux_sym_10046 ≤ c := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hc
  have aux_sym_7077 := h4 c h_step_8279 w sc g σ κ iA aux_sym_6470 S q J Θ X V Ps s hyp U
  have h_step_22432 := U.fld_97 p hp
  have h_step_2835 : (U.ctx p hp).iA = iA := U.fld_1811 p hp
  have h_step_17529 := h3 c hc3 w sc g σ κ iA aux_sym_6470 S q J Θ X V Ps s hyp U p hp hσ
  have hn1 : 1 ≤ sc.n := sc.aux_sym_1418
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := by linarith [sc.aux_sym_5686]
  have h_step_27655 : Real.exp (g.K * g.η) ≤ sc.T := hyp.aux_sym_7415.1.2.2.1
  have hf := GaloisNumberFieldNs8.aux_le_lem_5162 p
  have h_step_5230 : (0 : ℝ) < aux_sym_1974 p := by exact_mod_cast p.1.P.2.pos
  have h_step_8187 : (1 : ℝ) ≤ aux_sym_11017 p := one_le_pow₀ (by exact_mod_cast p.1.P.2.one_lt.le)
  have hunif : AuxNs2909 (fun o γ => U.lv.aux_sym_1614 γ o) := (aux_sym_4249.aux_sym_1256.AuxNs2796.aux_lem_16389 U.lv.fld_2415).1
  have hε : sc.T ^ (-30 : ℤ) = (sc.T ^ 30)⁻¹ := by rw [zpow_neg]; norm_cast
  have h_step_52402 : ∀ k, k ≠ 0 → k ≤ 2 * sc.n + 1 → ∀ α,
      (U.ctx p hp).AuxNs421 (finsetDef_61 (Ps := Ps) g sc.T sc.n q (finsetDef_309 ⟨p, hp⟩ k α)) := by
    intro k hk _ α
    rw [MeasureGaloisNs154.of_finset_lem_233 _ hk]
    exact h1 c hc1 w sc g σ κ iA aux_sym_6470 S q J Θ X V Ps s hyp U p hp α _
  have h_step_35056 : ∀ i, i ≤ g.K → expDef_47 g i ≤ g.β * sc.T ^ 2 := by
    intro i hi
    unfold expDef_47
    refine mul_le_mul_of_nonneg_left ?_ g.fld_2271.le
    calc Real.exp (i * g.η) ≤ Real.exp (g.K * g.η) :=
          Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hi) g.fld_2681.le)
      _ ≤ sc.T := h_step_27655
      _ ≤ sc.T ^ 2 := by nlinarith
  have h_step_17156 : ∀ α : κ, (16 : ℝ) ≤ aux_sym_1974 p := by
    intro α
    have h := (hyp.aux_sym_5528 p hp).2.2.2 α
    have : (1 : ℝ) ≤ Real.exp ((aux_sym_6470 α - iA α : ℝ) * g.η) :=
      Real.one_le_exp (mul_nonneg (sub_nonneg.2 (Nat.cast_le.2 (hyp.tiles α).1)) g.fld_2681.le)
    linarith
  let F : (κ → finsetDef_376 κ Ps sc.n) → ℝ := fun pos =>
    aux_sym_6129 (w.auxDef_6224 p (U.lv.Λ.aux_sym_283 U.lv.aux_sym_1614))
      (w.auxDef_6224 p ((U.ctx p hp).U.aux_sym_10815 (fun α => finsetDef_61 (Ps := Ps) g sc.T sc.n q (pos α))
        ((U.ctx p hp).aux_lem_28808 fun α => h_step_22432.2 (pos α)) fun α => U.lv.aux_sym_1614 (pos α)))
  have h_step_21305 : ∀ j, sc.n ≤ j → j < sc.n + (sc.n + 1) →
      F (fun α => finsetDef_309 ⟨p, hp⟩ j α) ≤
        F (fun α => finsetDef_309 ⟨p, hp⟩ (j + 1) α) + Fintype.card κ * (sc.T ^ 30)⁻¹ := by
    intro j hj1 hj2
    apply MeasureGaloisNs154.card_le_of_finset_lem_79
    intro M α₀ hα₀
    have hj0 : j ≠ 0 := by omega
    have hxy := MeasureGaloisNs154.ne_of_finset_lem_4 (κ := κ) (Ps := Ps) (n := sc.n) ⟨p, hp⟩
      (by omega : j ≤ 2 * sc.n) α₀
    have hinj : Function.Injective (fun α => if α ∈ M then finsetDef_309 ⟨p, hp⟩ (j + 1) α
        else (finsetDef_309 ⟨p, hp⟩ j α : finsetDef_376 κ Ps sc.n)) := by
      intro α α' h
      simp only at h
      split_ifs at h <;> exact MeasureGaloisNs154.eq_of_finset_lem_303 _ h
    have hy : (finsetDef_309 ⟨p, hp⟩ (j + 1) α₀ : finsetDef_376 κ Ps sc.n) ∉ Set.range (fun α => if α ∈ M then
        finsetDef_309 ⟨p, hp⟩ (j + 1) α else (finsetDef_309 ⟨p, hp⟩ j α : finsetDef_376 κ Ps sc.n)) := by
      rintro ⟨α, hα⟩
      have e : α = α₀ := by
        simp only at hα
        split_ifs at hα <;> exact MeasureGaloisNs154.eq_of_finset_lem_303 _ hα
      subst e
      simp only [hα₀, if_false] at hα
      exact hxy hα
    have hpos : (fun α => if α ∈ M then finsetDef_309 ⟨p, hp⟩ (j + 1) α
        else (finsetDef_309 ⟨p, hp⟩ j α : finsetDef_376 κ Ps sc.n)) α₀ = finsetDef_309 ⟨p, hp⟩ j α₀ := by
      simp [hα₀]
    have h_step_49122 : ∀ α, (U.ctx p hp).AuxNs421 (finsetDef_61 (Ps := Ps) g sc.T sc.n q ((fun α => if α ∈ M then
        finsetDef_309 ⟨p, hp⟩ (j + 1) α else (finsetDef_309 ⟨p, hp⟩ j α : finsetDef_376 κ Ps sc.n)) α)) := by
      intro α
      simp only
      split_ifs
      · exact h_step_52402 (j + 1) (by omega) (by omega) α
      · exact h_step_52402 j hj0 (by omega) α
    have hΓ : (finsetDef_61 (Ps := Ps) g sc.T sc.n q (finsetDef_309 ⟨p, hp⟩ (j + 1) α₀) : ℝ) * (U.ctx p hp).Γ ≤
        finsetDef_61 (Ps := Ps) g sc.T sc.n q (finsetDef_309 ⟨p, hp⟩ j α₀) := by
      exact_mod_cast h2 c aux_sym_514 w sc g σ κ iA aux_sym_6470 S q J Θ X V Ps s hyp U p hp α₀ j (by omega)
    have h_step_19489 : ∀ m μ, (nnrealDef_131 (logDef_70 g sc.T) ((U.ctx p hp).iA α₀) (aux_sym_11017 p) m μ : ℝ) ≠ 0 →
        expDef_47 g (iA α₀ + 1) ≤ μ ∧ μ ≤ expDef_47 g (iA α₀) * aux_sym_11017 p * Real.exp (-g.η) := by
      intro m μ hm
      have hP := (exp_log_ne_zero_lem_15 (logDef_70 g sc.T) ((U.ctx p hp).iA α₀) h_step_8187).2.2.2 m μ
        (fun h => hm (by rw [h, NNReal.coe_zero]))
      rw [h_step_2835] at hP
      exact ⟨hP.1.le, hP.2⟩
    have h_step_54627 : 0 ≤ expDef_47 g (iA α₀) := le_trans g.fld_2271.le (MeasureGaloisNs154.aux_le_lem_6146 g _)
    rcases Nat.lt_or_ge j (sc.n + 1) with hjn | hjn
    ·
      have hj : j = sc.n := by omega
      subst hj
      have := hA c₂ (le_trans (le_max_left _ _) hc₂) cF hcF w U.sc₂ (logDef_70 g sc.T) sc.T σ p κ (U.ctx p hp)
        (finsetDef_376 κ Ps sc.n) (finsetDef_61 (Ps := Ps) g sc.T sc.n q) (algHomNnrealFinsetDef_2 g σ sc.n iA aux_sym_6470 S) _ U.lv.Λ le_rfl
        h_step_22432 aux_sym_7077.1 U.lv.aux_sym_1614 hunif aux_sym_7077.2
        (finsetDef_309 ⟨p, hp⟩ sc.n α₀) (finsetDef_309 ⟨p, hp⟩ (sc.n + 1) α₀) (expDef_47 g (iA α₀)) (expDef_47 g (aux_sym_6470 α₀))
        hxy hσ (MeasureGaloisNs154.aux_le_lem_6146 g _) (MeasureGaloisNs154.aux_le_lem_1574 g (hyp.tiles α₀).1)
        (h_step_35056 _ (hyp.tiles α₀).2)
        (h_step_52402 _ hj0 (by omega) α₀) (h_step_52402 _ (by omega) (by omega) α₀) hΓ
        _ hinj h_step_49122 α₀ hpos hy _ _ h_step_19489 (h_step_17529 α₀).2.1
        (MeasureGaloisNs154.aux_le_lem_1574 g (Nat.le_succ _))
        (by
          have := MeasureGaloisNs154.exp_le_lem_106 g.β g.η (iA α₀) (aux_sym_6470 α₀) (aux_sym_1974 p) (ringHomDef_152 p) g.fld_2271 hf h_step_5230
            ((hyp.aux_sym_5528 p hp).2.2.2 α₀)
          unfold expDef_47 aux_sym_11017
          exact this)
        (le_of_eq (by show _ = Real.exp (-g.η) * _ * _; ring))
      rw [hε] at this
      exact this
    ·
      obtain ⟨r, hr⟩ : ∃ r, j = sc.n + 1 + r := ⟨j - (sc.n + 1), by omega⟩
      subst hr
      have hrn : r < sc.n := by omega
      have hO := (h_step_17529 α₀).2.2 r hrn
      rw [show sc.n + 2 + r = sc.n + 1 + r + 1 by ring] at hO
      have h_step_20804 : 4 ≤ aux_sym_1974 p := by
        have := h_step_17156 α₀
        exact_mod_cast (by linarith : (4 : ℝ) ≤ aux_sym_1974 p)
      have h_step_52682 := aux_le_lem_7585 g (iA α₀) (aux_sym_1974 p) h_step_20804
      have := hB c₂ (le_trans (le_max_right _ _) hc₂) cF hcF w U.sc₂ (logDef_70 g sc.T) sc.T σ p κ (U.ctx p hp)
        (finsetDef_376 κ Ps sc.n) (finsetDef_61 (Ps := Ps) g sc.T sc.n q) (algHomNnrealFinsetDef_2 g σ sc.n iA aux_sym_6470 S) _ U.lv.Λ le_rfl
        h_step_22432 aux_sym_7077.1 U.lv.aux_sym_1614 hunif aux_sym_7077.2
        (finsetDef_309 ⟨p, hp⟩ (sc.n + 1 + r) α₀) (finsetDef_309 ⟨p, hp⟩ (sc.n + 1 + r + 1) α₀)
        (expDef_47 g (aux_sym_8334 g (iA α₀) (aux_sym_1974 p))) (expDef_47 g (iA α₀))
        hxy hσ (MeasureGaloisNs154.aux_le_lem_6146 g _) (MeasureGaloisNs154.aux_le_lem_1574 g (Nat.sub_le _ _))
        (h_step_35056 _ ((hyp.tiles α₀).1.trans (hyp.tiles α₀).2))
        (h_step_52402 _ hj0 (by omega) α₀) (h_step_52402 _ (by omega) (by omega) α₀) hΓ
        _ hinj h_step_49122 α₀ hpos hy _ _ h_step_19489 hO
        (le_of_eq (MeasureGaloisNs154.exp_eq_lem_44 g (iA α₀)).symm)
        (mul_le_of_le_one_right (mul_nonneg h_step_54627 (by linarith))
          (Real.exp_le_one_iff.2 (by linarith [g.fld_2681, (logDef_70 g sc.T).fld_2681])))
        (by
          have := MeasureGaloisNs154.aux_le_lem_2827 (expDef_47 g (iA α₀)) (expDef_47 g (aux_sym_8334 g (iA α₀) (aux_sym_1974 p))) (aux_sym_1974 p) (ringHomDef_152 p)
            h_step_54627 hf h_step_5230 h_step_52682.1
          unfold aux_sym_11017
          rw [mul_comm (expDef_47 g (iA α₀))]
          exact this)
      rw [hε] at this
      exact this
  have hch := MeasureGaloisNs154.aux_le_lem_8404 (fun j => F (fun α => finsetDef_309 ⟨p, hp⟩ j α)) sc.n (sc.n + 1) _ h_step_21305
  rw [show sc.n + (sc.n + 1) = 2 * sc.n + 1 by ring] at hch
  have e : ((sc.n + 1 : ℕ) : ℝ) * (Fintype.card κ * (sc.T ^ 30)⁻¹) =
      (sc.n + 1) * Fintype.card κ * (sc.T ^ 30)⁻¹ := by push_cast; ring
  rw [e] at hch
  exact hch

end aux_sym_9833.Field.AuxNs305.AuxNs6869
