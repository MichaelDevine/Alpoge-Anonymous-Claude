module
public import Proofs.Measure.MeasureGaloisNumberFieldDefs14
public import Proofs.Measure.MeasureGaloisNumberFieldLe398
public import Proofs.Measure.MeasureGaloisNumberFieldEq131
public import Proofs.Measure.MeasureGaloisNumberFieldEq146
public import Proofs.Measure.MeasurableMeasureLogLe6

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_9833.Field.AuxNs305.AuxNs6869
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace AuxNs3621

variable {w : AuxNs1686 L} {c : ℕ} {sc : AuxStruct286} {g : aux_sym_6503} {σ : L ≃ₐ[ℚ] L} {κ : Type} [Fintype κ] [DecidableEq κ]
  {iA aux_sym_6470 : κ → ℕ} {S : κ → AuxNs38 g} {q : κ → ℕ} [∀ α, NeZero (q α)] {Θ : κ → Type} [∀ α, Fintype (Θ α)]
  [∀ α, DecidableEq (Θ α)] {X : ∀ α, aux_sym_1797 → aux_sym_8728 w.D (q α)} {V : ∀ α, aux_sym_1797 → Θ α} {Ps : Finset (aux_sym_360 L)}
  {s : κ → aux_sym_360 L → ℝ}

theorem aux_sym_10951 (h : AuxNs4173 w c sc g σ iA aux_sym_6470 S q X V Ps s) :
    1 ≤ g.β ∧ (Fintype.card w.D : ℝ) ≤ w.aux_sym_9065 ∧ 100 ≤ w.aux_sym_9065 ∧ w.aux_sym_9065 ^ 10 ≤ sc.T := by
  obtain ⟨⟨⟨_, _⟩, hW⟩, h_step_8035⟩ := h.aux_sym_7415
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := by linarith [sc.aux_sym_5686]
  exact ⟨(one_le_pow₀ aux_sym_9572).trans hW.2.2.1, w.card_le_lem_138, w.fld_2853.hundred, h_step_8035.2.2⟩

theorem card_le_lem_24 (h : AuxNs4173 w c sc g σ iA aux_sym_6470 S q X V Ps s) :
    (Fintype.card w.D : ℝ) ≤ sc.T ∧ (Fintype.card w.D : ℝ) ^ 2 * 100 ≤ sc.T := by
  obtain ⟨_, h_step_40507, h_step_11013, aux_sym_6765⟩ := aux_sym_10951 h
  have aux_sym_9303 : (1 : ℝ) ≤ w.aux_sym_9065 := by linarith
  have aux_sym_6653 : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
  refine ⟨h_step_40507.trans ((le_self_pow₀ aux_sym_9303 (by norm_num)).trans aux_sym_6765), ?_⟩
  have h_step_21241 : (100 : ℝ) ≤ w.aux_sym_9065 ^ 8 := h_step_11013.trans (le_self_pow₀ aux_sym_9303 (by norm_num))
  have h2 : (Fintype.card w.D : ℝ) ^ 2 ≤ w.aux_sym_9065 ^ 2 := pow_le_pow_left₀ aux_sym_6653 h_step_40507 2
  calc (Fintype.card w.D : ℝ) ^ 2 * 100 ≤ w.aux_sym_9065 ^ 2 * w.aux_sym_9065 ^ 8 :=
        mul_le_mul h2 h_step_21241 (by norm_num) (by positivity)
    _ = w.aux_sym_9065 ^ 10 := by ring
    _ ≤ sc.T := aux_sym_6765

theorem aux_le_lem_7812 (h : AuxNs4173 w c sc g σ iA aux_sym_6470 S q X V Ps s) :
    (Fintype.card (finsetDef_376 κ Ps sc.n) : ℝ) ≤ sc.T ^ 4 / 2 := by
  obtain ⟨_, h_step_40507, h_step_11013, aux_sym_6765⟩ := aux_sym_10951 h
  have hT : (10 : ℝ) ^ 20 ≤ sc.T := by
    have : (100 : ℝ) ^ 10 ≤ w.aux_sym_9065 ^ 10 := pow_le_pow_left₀ (by norm_num) h_step_11013 10
    nlinarith
  have hd : (Module.finrank ℚ L : ℝ) ≤ sc.T ^ ((1 : ℝ) / 10) := by
    rw [← w.finrank_card_eq_lem]
    have h_step_14704 : (0 : ℝ) ≤ w.aux_sym_9065 := by linarith
    have hc : w.aux_sym_9065 = (w.aux_sym_9065 ^ 10) ^ ((1 : ℝ) / 10) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul h_step_14704]; norm_num
    calc (Fintype.card w.D : ℝ) ≤ w.aux_sym_9065 := h_step_40507
      _ = (w.aux_sym_9065 ^ 10) ^ ((1 : ℝ) / 10) := hc
      _ ≤ sc.T ^ ((1 : ℝ) / 10) := Real.rpow_le_rpow (by positivity) aux_sym_6765 (by norm_num)
  exact h.card_le_of_finrank_lem hT hd (MeasurableMeasureNs95.log_le_lem_146 sc).2.2

end AuxNs3621

theorem alg_hom_finset_le_lem_21 :
  ∀ c₂ cF : ℕ, 10 ≤ c₂ → ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (w : AuxNs1686 L) (sc : AuxStruct286) (g : aux_sym_6503) (σ : L ≃ₐ[ℚ] L) (κ : Type) [Fintype κ] [DecidableEq κ]
      (iA aux_sym_6470 : κ → ℕ) (S : κ → AuxNs38 g) (q : κ → ℕ) [∀ α, NeZero (q α)]
      (J : ∀ α, w.AuxNs3532 sc (q α) (fun τ' => (algHomDef_44 σ (g.aux_sym_4361 (iA α) (aux_sym_6470 α)) (S α) τ').aux_sym_3831))
      (Θ : κ → Type) [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)] [∀ α, Nonempty (Θ α)]
      (X : ∀ α, aux_sym_1797 → aux_sym_8728 w.D (q α)) (V : ∀ α, aux_sym_1797 → Θ α) (Ps : Finset (aux_sym_360 L)) (s : κ → aux_sym_360 L → ℝ),
      AuxNs4173 w c sc g σ iA aux_sym_6470 S q X V Ps s →
    ∀ U : AlgHomFinsetStruct w c c₂ cF sc g σ iA aux_sym_6470 S q J X V Ps, ∀ p (hp : p ∈ Ps), ∀ α : κ,
      (Fintype.card w.D : ℝ) * (auxDef_10094 (aux_sym_1974 p) (auxDef_9944 g sc.T) sc.n : ℕ) ≤
          U.sc₂.τ * (finsetDef_61 (Ps := Ps) g sc.T sc.n q (finsetDef_309 ⟨p, hp⟩ sc.n α) : ℕ) / 4 ∧
        (Fintype.card w.D : ℝ) * ((U.ctx p hp).Γ : ℕ) ≤ U.sc₂.τ * (q α : ℕ) / 4 := by
  intro c₂ cF _
  refine ⟨20, fun c hc w sc g σ κ _ _ iA aux_sym_6470 S q _ J Θ _ _ _ X V Ps s h U p hp α => ?_⟩
  obtain ⟨h_step_10953, -, -, -⟩ := AuxNs3621.aux_sym_10951 h
  obtain ⟨h_step_53920, -⟩ := AuxNs3621.card_le_lem_24 h
  obtain ⟨-, -, ⟨-, hτ, -⟩, -⟩ := U.inner
  set n := sc.n with hn
  set d : ℝ := (Fintype.card w.D : ℝ) with hd
  have aux_sym_6653 : 0 ≤ d := Nat.cast_nonneg _
  have hT : (100 : ℝ) ≤ sc.T := sc.aux_sym_5686
  have h_step_45916 : 0 < g.β := g.fld_2271
  set B : ℝ := g.β * sc.T with hB
  have h_step_39657 : sc.T ≤ B := le_mul_of_one_le_left (by linarith) h_step_10953
  have h_step_47962 : g.β ≤ B := le_mul_of_one_le_right h_step_45916.le (by linarith)
  have hB1 : (1 : ℝ) ≤ B := by linarith
  have hB0 : (0 : ℝ) < B := by linarith
  have h_step_33835 : d ≤ B := h_step_53920.trans h_step_39657
  have hP : ((aux_sym_1974 p : ℕ) : ℝ) ≤ sc.T := h.aux_sym_8688 p hp
  have hP2 : 2 ≤ aux_sym_1974 p := (p.1.P).2.two_le
  have hx : 1 < auxDef_9944 g sc.T := by
    show 1 < (g.β * sc.T) ^ 3
    exact one_lt_pow₀ (by linarith) (by norm_num)
  obtain ⟨h_step_48548, h_step_40205, -⟩ := aux_le_lem_10037 hP2 hx
  set G := aux_sym_3226 (aux_sym_1974 p) (auxDef_9944 g sc.T) with hG
  have aux_sym_4939 : (1 : ℝ) ≤ G := hx.le.trans h_step_48548
  have h_step_41509 : (0 : ℝ) < G := by linarith
  have h_step_16681 : (G : ℝ) ≤ B ^ 4 := by
    have h3 : ((aux_sym_1974 p : ℕ) : ℝ) * auxDef_9944 g sc.T ≤ B * B ^ 3 :=
      mul_le_mul (hP.trans h_step_39657) le_rfl (by unfold auxDef_9944; positivity) hB0.le
    have : (B : ℝ) * B ^ 3 = B ^ 4 := by ring
    linarith
  have hY : (1 : ℝ) ≤ sc.Y ^ n := one_le_pow₀ (by linarith [(MeasurableMeasureNs95.log_le_lem_146 sc).1])
  have hq : ∀ k : ℕ, k ≤ c * (n + 1) → B ^ k ≤ (q α : ℝ) := by
    intro k hk
    calc B ^ k ≤ B ^ (c * (n + 1)) := pow_le_pow_right₀ hB1 hk
      _ ≤ sc.Y ^ n * B ^ (c * (n + 1)) := le_mul_of_one_le_left (by positivity) hY
      _ ≤ (q α : ℝ) := h.side α
  have aux_sym_7077 : 8 * n + 19 ≤ c * (n + 1) := by
    have := Nat.mul_le_mul_right (n + 1) hc
    omega
  have h_step_44397 : 4 * d * g.β ≤ 4 * B ^ 2 := by
    have := mul_le_mul h_step_33835 h_step_47962 h_step_45916.le hB0.le
    nlinarith
  have h_step_31128 : 0 ≤ U.sc₂.τ := (inv_nonneg.mpr h_step_45916.le).trans hτ
  refine ⟨?_, ?_⟩
  · have h_step_16365 : finsetDef_61 (Ps := Ps) g sc.T sc.n q (finsetDef_309 ⟨p, hp⟩ sc.n α) =
        auxDef_6767 (aux_sym_1974 p) (auxDef_9944 g sc.T) sc.n (q α) sc.n := by
      have aux_sym_1930 : sc.n ≠ 0 := by have := sc.aux_sym_1418; omega
      have hm : (sc.n - 1) % (2 * sc.n + 1) + 1 = sc.n := by
        rw [Nat.mod_eq_of_lt (by omega)]; omega
      simp [finsetDef_309, aux_sym_1930, finsetDef_61, hm]
    rw [h_step_16365]
    have hb := (aux_le_lem_581 (aux_sym_1974 p) (auxDef_9944 g sc.T) sc.n (q α) sc.n).2
    simp only [auxDef_3200, Nat.cast_pow] at hb
    rw [← hG, ← hn] at hb
    set aux_sym_4689 : ℝ := (auxDef_6767 (aux_sym_1974 p) (auxDef_9944 g sc.T) sc.n (q α) sc.n : ℝ) with h_step_51968
    have h1 : (G : ℝ) ^ (2 * n + 4) ≤ B ^ (8 * n + 16) := by
      calc (G : ℝ) ^ (2 * n + 4) ≤ (B ^ 4) ^ (2 * n + 4) := pow_le_pow_left₀ h_step_41509.le h_step_16681 _
        _ = B ^ (8 * n + 16) := by rw [← pow_mul]; ring_nf
    have h2 : (G : ℝ) ^ (2 * n + 3) ≤ B ^ (8 * n + 18) := by
      calc (G : ℝ) ^ (2 * n + 3) ≤ (G : ℝ) ^ (2 * n + 4) := pow_le_pow_right₀ aux_sym_4939 (by omega)
        _ ≤ B ^ (8 * n + 16) := h1
        _ ≤ B ^ (8 * n + 18) := pow_le_pow_right₀ hB1 (by omega)
    have h_step_2030 : 4 * d * g.β * (G : ℝ) ^ (2 * n + 4) + (G : ℝ) ^ (2 * n + 3) ≤ (q α : ℝ) := by
      have e1 : 4 * d * g.β * (G : ℝ) ^ (2 * n + 4) ≤ 4 * B ^ 2 * B ^ (8 * n + 16) :=
        mul_le_mul h_step_44397 h1 (by positivity) (by positivity)
      have e2 : (4 : ℝ) * B ^ 2 * B ^ (8 * n + 16) + B ^ (8 * n + 18) ≤ B ^ (8 * n + 19) := by
        have : B ^ (8 * n + 19) = B * B ^ (8 * n + 18) := by ring
        have : (4 : ℝ) * B ^ 2 * B ^ (8 * n + 16) = 4 * B ^ (8 * n + 18) := by ring
        have : (0 : ℝ) ≤ B ^ (8 * n + 18) := by positivity
        nlinarith
      linarith [hq (8 * n + 19) aux_sym_7077]
    have hsplit : (G : ℝ) ^ (n + 3) * (G : ℝ) ^ n = (G : ℝ) ^ (2 * n + 3) := by ring
    have h_step_1739 : 4 * d * g.β * (G : ℝ) ^ (n + 4) ≤ aux_sym_4689 := by
      have : 4 * d * g.β * (G : ℝ) ^ (n + 4) * (G : ℝ) ^ n ≤ aux_sym_4689 * (G : ℝ) ^ n := by
        have : 4 * d * g.β * (G : ℝ) ^ (n + 4) * (G : ℝ) ^ n = 4 * d * g.β * (G : ℝ) ^ (2 * n + 4) := by ring
        linarith
      exact le_of_mul_le_mul_right this (by positivity)
    have hom : ((auxDef_10094 (aux_sym_1974 p) (auxDef_9944 g sc.T) sc.n : ℕ) : ℝ) = (G : ℝ) ^ (n + 4) := by
      simp only [auxDef_10094, auxDef_3200, Nat.cast_mul, Nat.cast_pow]; rw [← hG, ← hn]; ring
    rw [hom]
    calc d * (G : ℝ) ^ (n + 4) = g.β⁻¹ * (d * g.β * (G : ℝ) ^ (n + 4)) := by field_simp
      _ ≤ U.sc₂.τ * (aux_sym_4689 / 4) := mul_le_mul hτ (by linarith) (by positivity) h_step_31128
      _ = U.sc₂.τ * aux_sym_4689 / 4 := by ring
  · rw [U.fld_1713 p hp, ← hG]
    have h_step_2030 : 4 * d * g.β * (G : ℝ) ≤ (q α : ℝ) := by
      have e1 : 4 * d * g.β * (G : ℝ) ≤ 4 * B ^ 2 * B ^ 4 := mul_le_mul h_step_44397 h_step_16681 h_step_41509.le (by positivity)
      have e2 : (4 : ℝ) * B ^ 2 * B ^ 4 ≤ B ^ 7 := by
        have : B ^ 7 = B * B ^ 6 := by ring
        have : (4 : ℝ) * B ^ 2 * B ^ 4 = 4 * B ^ 6 := by ring
        have : (0 : ℝ) ≤ B ^ 6 := by positivity
        nlinarith
      linarith [hq 7 (by omega)]
    calc d * (G : ℝ) = g.β⁻¹ * (d * g.β * (G : ℝ)) := by field_simp
      _ ≤ U.sc₂.τ * ((q α : ℝ) / 4) := mul_le_mul hτ (by linarith) (by positivity) h_step_31128
      _ = U.sc₂.τ * (q α : ℝ) / 4 := by ring

theorem alg_hom_finset_le_lem_15 :
  ∀ c₂ cF : ℕ, 10 ≤ c₂ → ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (w : AuxNs1686 L) (sc : AuxStruct286) (g : aux_sym_6503) (σ : L ≃ₐ[ℚ] L) (κ : Type) [Fintype κ] [DecidableEq κ]
      (iA aux_sym_6470 : κ → ℕ) (S : κ → AuxNs38 g) (q : κ → ℕ) [∀ α, NeZero (q α)]
      (J : ∀ α, w.AuxNs3532 sc (q α) (fun τ' => (algHomDef_44 σ (g.aux_sym_4361 (iA α) (aux_sym_6470 α)) (S α) τ').aux_sym_3831))
      (Θ : κ → Type) [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)] [∀ α, Nonempty (Θ α)]
      (X : ∀ α, aux_sym_1797 → aux_sym_8728 w.D (q α)) (V : ∀ α, aux_sym_1797 → Θ α) (Ps : Finset (aux_sym_360 L)) (s : κ → aux_sym_360 L → ℝ),
      AuxNs4173 w c sc g σ iA aux_sym_6470 S q X V Ps s →
    ∀ U : AlgHomFinsetStruct w c c₂ cF sc g σ iA aux_sym_6470 S q J X V Ps,
      (Fintype.card (finsetDef_376 κ Ps sc.n) : ℝ) ≤ sc.T ^ 4 := by
  intro c₂ cF _
  refine ⟨0, fun c _ w sc g σ κ _ _ iA aux_sym_6470 S q _ J Θ _ _ _ X V Ps s h U => ?_⟩
  have h4 : (0 : ℝ) ≤ sc.T ^ 4 := by have := sc.aux_sym_5686; positivity
  linarith [AuxNs3621.aux_le_lem_7812 h]

open Classical in
theorem alg_hom_finset_le_lem :
  ∀ c₂ cF : ℕ, 10 ≤ c₂ → ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (w : AuxNs1686 L) (sc : AuxStruct286) (g : aux_sym_6503) (σ : L ≃ₐ[ℚ] L) (κ : Type) [Fintype κ] [DecidableEq κ]
      (iA aux_sym_6470 : κ → ℕ) (S : κ → AuxNs38 g) (q : κ → ℕ) [∀ α, NeZero (q α)]
      (J : ∀ α, w.AuxNs3532 sc (q α) (fun τ' => (algHomDef_44 σ (g.aux_sym_4361 (iA α) (aux_sym_6470 α)) (S α) τ').aux_sym_3831))
      (Θ : κ → Type) [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)] [∀ α, Nonempty (Θ α)]
      (X : ∀ α, aux_sym_1797 → aux_sym_8728 w.D (q α)) (V : ∀ α, aux_sym_1797 → Θ α) (Ps : Finset (aux_sym_360 L)) (s : κ → aux_sym_360 L → ℝ),
      AuxNs4173 w c sc g σ iA aux_sym_6470 S q X V Ps s →
    ∀ U : AlgHomFinsetStruct w c c₂ cF sc g σ iA aux_sym_6470 S q J X V Ps, letI := U.lv.h_step_30265;
      aux_sym_2804 (U.lv.Λ.aux_sym_283 U.lv.aux_sym_1614) ^ 2 ≤ sc.T ^ 6 := by
  intro c₂ cF _
  refine ⟨0, fun c _ w sc g σ κ _ _ iA aux_sym_6470 S q _ J Θ _ _ _ X V Ps s h U => ?_⟩
  letI := U.lv.h_step_30265
  obtain ⟨-, h_step_35692⟩ := AuxNs3621.card_le_lem_24 h
  obtain ⟨⟨-, hn₂, -, h_step_2773, -⟩, -⟩ := U.inner
  have hX : AuxNs2909 (fun t γ => U.lv.aux_sym_1614 γ t) :=
    aux_sym_1069.aux_sym_9113 (E := fun t γ => U.lv.aux_sym_1614 γ t) (E' := fun t α => V α t) U.lv.fld_2415
  have hγ : ∀ γ, AuxNs2909 (U.lv.aux_sym_1614 γ) := (aux_iff_lem_1763.mp hX).1
  rw [(AuxNs896.AuxStruct302.finset_sum_eq_of_alg_hom_lem_5 U.lv.Λ U.lv.aux_sym_1614 hX).2.2.2]
  have hT : (100 : ℝ) ≤ sc.T := sc.aux_sym_5686
  obtain ⟨-, h_step_5984, -⟩ := MeasurableMeasureNs95.log_le_lem_146 sc
  have h_step_55831 : 0 ≤ (sc.n : ℝ) * Real.log sc.Y := by positivity
  have hM : 2 * (Fintype.card w.D : ℝ) ^ 2 * sc.n * Real.log sc.Y + 1 ≤ sc.T ^ 2 := by
    have e1 : (Fintype.card w.D : ℝ) ^ 2 * ((sc.n : ℝ) * Real.log sc.Y) ≤ (sc.T / 100) * sc.T :=
      mul_le_mul (by linarith) sc.log_fld_46 h_step_55831 (by linarith)
    nlinarith
  calc ∑ γ, aux_sym_2804 (U.lv.Λ.part γ (U.lv.aux_sym_1614 γ)) ^ 2 ≤ ∑ h_step_26639 : finsetDef_376 κ Ps sc.n, sc.T ^ 2 := by
        refine Finset.sum_le_sum fun γ _ => ?_
        have := U.lv.Λ.aux_sym_9005 γ (U.lv.aux_sym_1614 γ) (hγ γ)
        rw [hn₂, h_step_2773] at this
        linarith
    _ = (Fintype.card (finsetDef_376 κ Ps sc.n) : ℝ) * sc.T ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ sc.T ^ 4 / 2 * sc.T ^ 2 := by
        have := AuxNs3621.aux_le_lem_7812 h
        have : (0 : ℝ) ≤ sc.T ^ 2 := by positivity
        nlinarith
    _ ≤ sc.T ^ 6 := by
        have : (0 : ℝ) ≤ sc.T ^ 6 := by positivity
        nlinarith

end aux_sym_9833.Field.AuxNs305.AuxNs6869
