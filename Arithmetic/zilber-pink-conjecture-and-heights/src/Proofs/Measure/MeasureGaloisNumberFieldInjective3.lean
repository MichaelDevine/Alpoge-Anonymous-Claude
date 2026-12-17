module
public import Proofs.Measure.MeasureGaloisNumberFieldEq164
public import Proofs.Measure.MeasureGaloisNumberFieldEqZero60
public import Proofs.Measure.MeasureGaloisNumberFieldLe346
public import Proofs.Measure.MeasureGaloisNumberFieldLe388
public import Proofs.Measure.MeasureIntegralGalois16
public import Proofs.Measure.MeasureGaloisNumberFieldLe374
public import Proofs.Measure.MeasureGaloisNumberFieldLe360
public import Proofs.Measure.MeasureGaloisNumberFieldEqZero49
public import Proofs.Measure.MeasureGaloisNumberField283
public import Proofs.Measure.MeasureGaloisNumberFieldLe335
public import Proofs.Measure.MeasureGaloisNumberFieldLe406
public import Proofs.Measure.MeasureGaloisNumberFieldLe316

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_9833.Field.AuxNs305.AuxNs6869.MeasureGaloisNs84
open aux_sym_4249 aux_sym_9833.Field.AuxNs305.AuxNs6869

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem injective_of_finset_lem_3 {κ : Type} {Ps : Finset (aux_sym_360 L)} {n : ℕ} (p : Ps) (j : ℕ) :
    Function.Injective fun α : κ => (finsetDef_309 p j α : finsetDef_376 κ Ps n) := by
  intro a b h
  simp only [finsetDef_309] at h
  split_ifs at h with hj
  · exact Sum.inl_injective h
  · simpa using h

theorem ne_of_finset_lem_7 {κ : Type} {Ps : Finset (aux_sym_360 L)} {n : ℕ} (hn : 1 ≤ n) (p : Ps) (a b : κ) :
    (finsetDef_309 p n a : finsetDef_376 κ Ps n) ≠ finsetDef_309 p (2 * n + 1) b := by
  simp only [finsetDef_309, if_neg (show n ≠ 0 by omega), if_neg (show 2 * n + 1 ≠ 0 by omega)]
  intro h
  simp only [Sum.inr.injEq, Prod.mk.injEq, Fin.mk.injEq] at h
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h
  omega

theorem eq_of_finset_lem_181 {κ : Type} {Ps : Finset (aux_sym_360 L)} {n : ℕ} (p : Ps) (a : κ) :
    (finsetDef_309 p (2 * n + 1) a : finsetDef_376 κ Ps n) = Sum.inr (p, a, Fin.last (2 * n)) := by
  simp only [finsetDef_309, if_neg (show 2 * n + 1 ≠ 0 by omega)]
  congr
  simp [Nat.mod_eq_of_lt (show 2 * n < 2 * n + 1 by omega)]

theorem eq_of_finset_lem_137 {κ : Type} {Ps : Finset (aux_sym_360 L)} {n : ℕ} (hn : 1 ≤ n) (p : Ps) (a : κ) :
    (finsetDef_309 p n a : finsetDef_376 κ Ps n) = Sum.inr (p, a, ⟨(n - 1) % (2 * n + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩) := by
  simp only [finsetDef_309, if_neg (show n ≠ 0 by omega)]

end aux_sym_9833.Field.AuxNs305.AuxNs6869.MeasureGaloisNs84

namespace aux_sym_9833.Field.AuxNs305.AuxNs6869
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
theorem alg_hom_finset_le_lem_7 (hH : expNnrealDef_4 L) : ∃ h_step_9426 : ℕ, 10 ≤ h_step_9426 ∧ ∀ c₂ : ℕ, h_step_9426 ≤ c₂ → ∀ cF : ℕ, c₂ ≤ cF → ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (w : AuxNs1686 L) (sc : AuxStruct286) (g : aux_sym_6503) (σ : L ≃ₐ[ℚ] L) (κ : Type) [Fintype κ] [DecidableEq κ]
      (iA aux_sym_6470 : κ → ℕ) (S : κ → AuxNs38 g) (q : κ → ℕ) [∀ α, NeZero (q α)]
      (J : ∀ α, w.AuxNs3532 sc (q α) (fun τ' => (algHomDef_44 σ (g.aux_sym_4361 (iA α) (aux_sym_6470 α)) (S α) τ').aux_sym_3831))
      (Θ : κ → Type) [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)] [∀ α, Nonempty (Θ α)]
      (X : ∀ α, aux_sym_1797 → aux_sym_8728 w.D (q α)) (V : ∀ α, aux_sym_1797 → Θ α) (Ps : Finset (aux_sym_360 L)) (s : κ → aux_sym_360 L → ℝ),
      AuxNs4173 w c sc g σ iA aux_sym_6470 S q X V Ps s →
      σ ≠ 1 →
    ∀ U : AlgHomFinsetStruct w c c₂ cF sc g σ iA aux_sym_6470 S q J X V Ps, letI := U.lv.h_step_30265; ∀ p (hp : p ∈ Ps),
      (w.aux_sym_195 p).b (U.lv.Λ.aux_sym_283 U.lv.aux_sym_1614)
          ((w.aux_sym_195 p).aux_sym_344 (nnrealDef_101 w p (fun α => U.lv.aux_sym_1614 (finsetDef_309 ⟨p, hp⟩ sc.n α)) fun α => (s α p).toNNReal)) ≤
        ∑ α, s α p * (Real.log (aux_sym_1974 p : ℝ) + 3 * g.η) + g.β / (4 * sc.T) := by
  classical
  obtain ⟨a₁, ha₁, h₁⟩ := alg_hom_finset_le_lem_11 hH
  obtain ⟨a₂, ha₂, h₂⟩ := aux_sym_1223 hH
  obtain ⟨a₃, ha₃, h₃⟩ := aux_sym_229 hH
  obtain ⟨a₄, h₄⟩ := alg_hom_nnreal_le_lem_7 hH
  refine ⟨a₁ + a₂ + a₃ + a₄, by omega, fun c₂ hc₂ cF hcF => ?_⟩
  have h_step_42554 : 10 ≤ c₂ := by omega
  obtain ⟨b₁, hb₁⟩ := h₁ c₂ (by omega) cF hcF
  obtain ⟨b₂, hb₂⟩ := alg_hom_finset_le_lem_22 (L := L) c₂ cF
  obtain ⟨b₃, h_step_49465⟩ := alg_hom_finset_le_lem_21 (L := L) c₂ cF h_step_42554
  obtain ⟨b₄, h_step_11590⟩ := alg_hom_finset_le_lem_15 (L := L) c₂ cF h_step_42554
  obtain ⟨h_step_42786, h_step_41033⟩ := alg_hom_finset_le_lem (L := L) c₂ cF h_step_42554
  obtain ⟨b₆, h_step_44475⟩ := alg_hom_finset_le_lem_18 (L := L) c₂ cF
  obtain ⟨h_step_55852, h_step_27611⟩ := MeasureGaloisNs93.aux_sym_6813 (L := L) c₂ cF h_step_42554
  obtain ⟨b₈, h_step_54017⟩ := MeasureGaloisNs157.aux_le_lem_8834 (L := L) c₂ cF h_step_42554
  refine ⟨b₁ + b₂ + b₃ + b₄ + h_step_42786 + b₆ + h_step_55852 + b₈ + 1, ?_⟩
  intro c hc w sc g σ κ _ _ iA aux_sym_6470 S q _ J Θ _ _ _ X V Ps s hyp hσ U
  intro p hp
  letI := U.lv.h_step_30265
  have hn : 1 ≤ sc.n := sc.aux_sym_1418
  set P : Ps := ⟨p, hp⟩ with hP
  set K := U.ctx p hp with hK
  set pos : κ → finsetDef_376 κ Ps sc.n := fun α => finsetDef_309 P sc.n α with hpos
  set aux_sym_8806 : κ → finsetDef_376 κ Ps sc.n := fun α => finsetDef_309 P (2 * sc.n + 1) α with hft
  have h_step_38699 : Function.Injective pos := MeasureGaloisNs84.injective_of_finset_lem_3 P sc.n
  have h_step_15081 : Function.Injective aux_sym_8806 := MeasureGaloisNs84.injective_of_finset_lem_3 P (2 * sc.n + 1)
  have hdisj : ∀ a b, pos a ≠ aux_sym_8806 b := fun a b => MeasureGaloisNs84.ne_of_finset_lem_7 hn P a b
  have aux_sym_11019 : ∀ a, U.lv.Λ.part (aux_sym_8806 a) = 0 := fun a => by
    rw [show aux_sym_8806 a = _ from MeasureGaloisNs84.eq_of_finset_lem_181 P a]
    exact U.lv.aux_sym_1223 P a
  have hF := fun a => hb₂ c (by omega) w sc g σ κ iA aux_sym_6470 S q J Θ X V Ps s hyp U p hp a
  have hc1 : 1 ≤ c := by omega
  have h_step_49552 : (100 : ℝ) ≤ sc.T := K.fld_1559
  have aux_sym_4786 : (0 : ℝ) < sc.T := by linarith
  have h_step_49283 : sc.T ≤ g.β := (le_self_pow₀ (by linarith) (by omega)).trans hyp.aux_sym_7415.1.2.2.2.1
  have h_step_45916 : (0 : ℝ) ≤ g.β := by linarith
  have hx : 1 < auxDef_9944 g sc.T := by
    unfold auxDef_9944
    have h1 : (1 : ℝ) < g.β * sc.T := by nlinarith
    calc (1 : ℝ) < g.β * sc.T := h1
      _ ≤ (g.β * sc.T) ^ 3 := le_self_pow₀ h1.le (by norm_num)
  have hP2 : 2 ≤ aux_sym_1974 p := (p.1.P).2.two_le
  have h_step_52647 := aux_le_lem_10037 hP2 hx
  have h_step_44099 : 0 < aux_sym_3226 (aux_sym_1974 p) (auxDef_9944 g sc.T) := by
    have : (0 : ℝ) < aux_sym_3226 (aux_sym_1974 p) (auxDef_9944 g sc.T) := by linarith [h_step_52647.1]
    exact_mod_cast this
  set s₀ := auxDef_3200 (aux_sym_1974 p) (auxDef_9944 g sc.T) sc.n with hs₀
  set ω := auxDef_10094 (aux_sym_1974 p) (auxDef_9944 g sc.T) sc.n with hω
  have hPs : aux_sym_1974 p ∣ s₀ := by
    simp only [hs₀, auxDef_3200]
    exact dvd_pow h_step_52647.2.2 (by omega)
  have h_step_46620 : s₀ ∣ ω := by
    simp only [hs₀, hω, auxDef_10094]
    exact dvd_mul_right _ _
  have h_step_2164 : ω ≠ 0 := by
    simp only [hω, auxDef_10094, auxDef_3200]
    positivity
  haveI : NeZero ω := ⟨h_step_2164⟩
  obtain ⟨W, hW⟩ := MeasureGaloisNs124.aux_lem_31689 U ω
  have h_step_36681 : AuxNs2909 (fun o γ => U.lv.aux_sym_1614 γ o) := MeasureGaloisNs124.aux_lem_20566 U
  have aux_sym_7077 := h_step_11590 c (by omega) w sc g σ κ iA aux_sym_6470 S q J Θ X V Ps s hyp U
  have hnr := h_step_41033 c (by omega) w sc g σ κ iA aux_sym_6470 S q J Θ X V Ps s hyp U
  have h_step_42445 : ∀ α, K.logCardDef_6 (finsetDef_61 (Ps := Ps) g sc.T sc.n q (pos α)) := fun α => (hF α).2.2.2.2.1
  have h_step_28440 : ∀ α, K.logCardDef_6 (finsetDef_61 (Ps := Ps) g sc.T sc.n q (aux_sym_8806 α)) := fun α => (hF α).2.2.2.2.2.1
  have h_step_52402 : ∀ α, K.AuxNs421 (finsetDef_61 (Ps := Ps) g sc.T sc.n q (pos α)) := fun α => by
    have e : pos α = Sum.inr (P, α, ⟨(sc.n - 1) % (2 * sc.n + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩) :=
      MeasureGaloisNs84.eq_of_finset_lem_137 hn P α
    rw [e]
    exact h_step_44475 c (by omega) w sc g σ κ iA aux_sym_6470 S q J Θ X V Ps s hyp U p hp α _
  have hom := fun α => (h_step_49465 c (by omega) w sc g σ κ iA aux_sym_6470 S q J Θ X V Ps s hyp U p hp α).1
  have e1 := hb₁ c (by omega) w sc g σ κ iA aux_sym_6470 S q J Θ X V Ps s hyp hσ U p hp
  have e2 := h₂ c₂ (by omega) cF hcF w U.sc₂ (logDef_70 g sc.T) sc.T σ p κ K (finsetDef_376 κ Ps sc.n)
    (finsetDef_61 (Ps := Ps) g sc.T sc.n q) (algHomNnrealFinsetDef_2 g σ sc.n iA aux_sym_6470 S) ((U.sc₂.T ^ 5)⁻¹) U.lv.Λ le_rfl (U.fld_97 p hp)
    aux_sym_7077 U.lv.aux_sym_1614 h_step_36681 hnr pos aux_sym_8806 h_step_38699 h_step_15081 hdisj aux_sym_11019 s₀ hPs (fun α => ⟨(hF α).2.2.1, (hF α).2.2.2.1⟩)
    h_step_42445 h_step_28440 (fun α => (hF α).2.2.2.2.2.2.1) (fun α => by exact_mod_cast (hF α).2.2.2.2.2.2.2.1)
    (fun α => by exact_mod_cast (hF α).2.2.2.2.2.2.2.2) ω W hW h_step_46620 hom
  set s' : κ → ℝ≥0 := fun α => (s α p).toNNReal with hs'
  set aux_sym_3442 : ℝ≥0 := Finset.univ.sup s' with h_step_10875
  set t : κ → ℝ≥0 := fun α => s' α / aux_sym_3442 with ht'
  have hle : ∀ α, s' α ≤ aux_sym_3442 := fun α => Finset.le_sup (f := s') (Finset.mem_univ α)
  have ht : ∀ α, t α ≤ 1 := fun α => div_le_one_of_le₀ (hle α) (by positivity)
  have hst : s' = aux_sym_3442 • t := by
    funext α
    simp only [Pi.smul_apply, smul_eq_mul, ht']
    by_cases h0 : aux_sym_3442 = 0
    · have h := hle α
      rw [h0] at h ⊢
      simpa using le_antisymm h (zero_le)
    · rw [mul_div_cancel₀ _ h0]
  have h_step_25114 : (aux_sym_3442 : ℝ) ≤ g.β * sc.T := by
    have h : aux_sym_3442 ≤ (g.β * sc.T).toNNReal :=
      Finset.sup_le fun α _ => Real.toNNReal_le_toNNReal (hyp.weights α p).2
    have h' := NNReal.coe_le_coe.mpr h
    rwa [Real.coe_toNNReal _ (by positivity)] at h'
  set u := w.auxDef_6224 p (K.U.aux_sym_10815 (fun α => finsetDef_61 (Ps := Ps) g sc.T sc.n q (pos α)) (K.aux_lem_28808 h_step_42445)
    fun α => U.lv.aux_sym_1614 (pos α)) with hu
  set h_step_41578 : ℝ := (sc.n + 1) * Fintype.card κ * (sc.T ^ 30)⁻¹ +
    2 * Fintype.card κ * (4 * U.sc₂.T ^ (-9 : ℤ)) * aux_sym_2804 (w.auxDef_6224 p (U.lv.Λ.aux_sym_283 U.lv.aux_sym_1614)) with h_step_48948
  have h_step_49042 : 0 ≤ h_step_41578 := by
    have : (0 : ℝ) ≤ U.sc₂.T := by rw [U.inner.1.2.2.2.2]; positivity
    have h_step_256 : (0 : ℝ) ≤ U.sc₂.T ^ (-9 : ℤ) := zpow_nonneg this _
    have : (0 : ℝ) ≤ aux_sym_2804 (w.auxDef_6224 p (U.lv.Λ.aux_sym_283 U.lv.aux_sym_1614)) := dist_nonneg
    positivity
  have hchain : aux_sym_6129 (w.auxDef_6224 p (U.lv.Λ.aux_sym_283 U.lv.aux_sym_1614)) u ≤
      aux_sym_6129 u (w.auxDef_6224 p (U.lv.Λ.aux_sym_283 (auxDef_5517 w U.lv.aux_sym_1614 pos W))) + h_step_41578 := by
    have := e1; have := e2; simp only [h_step_48948]; linarith
  set υ : ℝ := ∑ α, (t α : ℝ) * (integralNnrealFinsetDef_3 1 (nnrealDef_131 (logDef_70 g sc.T) (K.iA α) (aux_sym_11017 p)) -
    U.sc₂.T ^ (-4 : ℤ)) with h_step_11329
  have h_step_711 : AuxNs2909 (fun o α => U.lv.aux_sym_1614 (pos α) o) := MeasureGaloisNs124.aux_lem_1595 U h_step_38699
  have hM := h₄ c₂ (by omega) cF w U.sc₂ (logDef_70 g sc.T) sc.T σ p κ K
    (fun α => finsetDef_61 (Ps := Ps) g sc.T sc.n q (pos α)) (K.aux_lem_28808 h_step_42445) h_step_52402
    (fun α => U.lv.aux_sym_1614 (pos α)) h_step_711 t ht
  have aux_sym_7858 := h₃ c₂ (by omega) cF hcF w U.sc₂ (logDef_70 g sc.T) sc.T σ p κ K (finsetDef_376 κ Ps sc.n)
    (finsetDef_61 (Ps := Ps) g sc.T sc.n q) (algHomNnrealFinsetDef_2 g σ sc.n iA aux_sym_6470 S) ((U.sc₂.T ^ 5)⁻¹) U.lv.Λ le_rfl (U.fld_97 p hp)
    aux_sym_7077 U.lv.aux_sym_1614 h_step_36681 hnr pos h_step_38699 (K.aux_lem_28808 h_step_42445) ω W hW (hPs.trans h_step_46620) hom u (Or.inr rfl) t ht h_step_41578 υ
    h_step_49042 hchain hM
  have hR := MeasureGaloisNs21.ring_hom_log_le_lem p
  have h_step_1806 := h_step_27611 c (by omega) w sc g σ κ iA aux_sym_6470 S q J Θ X V Ps s hyp U p hp
  rw [← h_step_48948] at h_step_1806
  have aux_sym_8119 := h_step_54017 c (by omega) w sc g σ κ iA aux_sym_6470 S q J Θ X V Ps s hyp U (aux_sym_3442 : ℝ) (NNReal.coe_nonneg aux_sym_3442) h_step_25114
  have h_step_42243 : ∀ α, Real.log (aux_sym_11017 p) - 3 * g.η ≤
      integralNnrealFinsetDef_3 1 (nnrealDef_131 (logDef_70 g sc.T) (K.iA α) (aux_sym_11017 p)) := fun α =>
    (exp_log_ne_zero_lem_15 (logDef_70 g sc.T) (K.iA α) hR.1).1
  have he0 : (0 : ℝ) ≤ U.sc₂.T ^ (-4 : ℤ) := zpow_nonneg (by rw [U.inner.1.2.2.2.2]; positivity) _
  have hIp : aux_sym_6129 (w.auxDef_6224 p (U.lv.Λ.aux_sym_283 U.lv.aux_sym_1614)) (nnrealDef_53 w p U.lv.aux_sym_1614 pos t) ≤
      ∑ α, (t α : ℝ) * (Real.log (aux_sym_1974 p : ℝ) + 3 * g.η) + sc.T ^ (-10 : ℤ) := by
    have hsum : ∑ α, (t α : ℝ) * Real.log (Nat.card (𝓞 L ⧸ RingHom.ker p.1.ι)) - υ ≤
        ∑ α, (t α : ℝ) * (Real.log (aux_sym_1974 p : ℝ) + 3 * g.η) + Fintype.card κ * U.sc₂.T ^ (-4 : ℤ) := by
      rw [h_step_11329, ← Finset.sum_sub_distrib]
      calc _ ≤ ∑ α : κ, ((t α : ℝ) * (Real.log (aux_sym_1974 p : ℝ) + 3 * g.η) + U.sc₂.T ^ (-4 : ℤ)) :=
            Finset.sum_le_sum fun α _ => by
              have h1 := mul_le_mul_of_nonneg_left (h_step_42243 α) (NNReal.coe_nonneg (t α))
              have h2 : (t α : ℝ) * U.sc₂.T ^ (-4 : ℤ) ≤ U.sc₂.T ^ (-4 : ℤ) :=
                mul_le_of_le_one_left he0 (by exact_mod_cast ht α)
              rw [hR.2]
              nlinarith
        _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    linarith
  have hB := AuxNs3867.le_of_nnreal_lem_93 w p (fun α => U.lv.aux_sym_1614 (pos α)) h_step_711 (U.lv.Λ.aux_sym_283 U.lv.aux_sym_1614) s' t aux_sym_3442 hst
  have h_step_10244 : (aux_sym_3442 : ℝ) * ∑ α, (t α : ℝ) * (Real.log (aux_sym_1974 p : ℝ) + 3 * g.η) =
      ∑ α, s α p * (Real.log (aux_sym_1974 p : ℝ) + 3 * g.η) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    have h := congrArg (fun f => ((f α : ℝ≥0) : ℝ)) hst
    simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul, hs', Real.coe_toNNReal _ (hyp.weights α p).1] at h
    rw [← mul_assoc, ← h]
  have hs0 : (0 : ℝ) ≤ aux_sym_3442 := NNReal.coe_nonneg aux_sym_3442
  calc _ ≤ (aux_sym_3442 : ℝ) * aux_sym_6129 (w.auxDef_6224 p (U.lv.Λ.aux_sym_283 U.lv.aux_sym_1614)) (nnrealDef_53 w p U.lv.aux_sym_1614 pos t) +
          2 * aux_sym_2804 (U.lv.Λ.aux_sym_283 U.lv.aux_sym_1614).aux_sym_2728 := hB
    _ ≤ (aux_sym_3442 : ℝ) * (∑ α, (t α : ℝ) * (Real.log (aux_sym_1974 p : ℝ) + 3 * g.η) + sc.T ^ (-10 : ℤ)) +
          2 * aux_sym_2804 (U.lv.Λ.aux_sym_283 U.lv.aux_sym_1614).aux_sym_2728 := by gcongr
    _ = ∑ α, s α p * (Real.log (aux_sym_1974 p : ℝ) + 3 * g.η) +
          ((aux_sym_3442 : ℝ) * sc.T ^ (-10 : ℤ) + 2 * aux_sym_2804 (U.lv.Λ.aux_sym_283 U.lv.aux_sym_1614).aux_sym_2728) := by
      rw [mul_add, h_step_10244]; ring
    _ ≤ _ := by linarith

end aux_sym_9833.Field.AuxNs305.AuxNs6869
