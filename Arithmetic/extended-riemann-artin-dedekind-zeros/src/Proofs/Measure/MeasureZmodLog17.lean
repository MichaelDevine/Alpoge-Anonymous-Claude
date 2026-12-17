module

public import Proofs.Measure.MeasureZmodNnreal15
public import Proofs.Measure.MeasureDistLogLe14
public import Proofs.Measure.MeasureDistLogDefs
public import Proofs.Measure.MeasureZmodDistLe2
public import Proofs.Metric.ZmodDistLog2
public import Proofs.Prime.PrimeLogNnrealEq
public import Proofs.Metric.DistSqrtNnrealLe

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs124.AuxNs6573

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.aux_sym_5838 aux_sym_10207.AuxNs124

private theorem finset_of_card_lem_2 {w : aux_sym_9833.AuxNs1686} {σ : Type} [Fintype σ] (x : σ → w.A.M.F)
    {T G e : ℝ} (c₁ : ℕ) (hT : 100 ≤ T) (h_step_41943 : T ^ (c₁ + 3) ≤ G) (hcard : (Fintype.card σ : ℝ) ≤ T)
    (he : e ≤ (T ^ (c₁ + 3))⁻¹) (hx0 : ∀ i, (x i).aux_sym_181 = 0) (hx : ∀ i, w.aux_sym_49 (x i) G G e) :
    w.aux_sym_49 (aux_sym_4518 Finset.univ x) (8 * G ^ 2) (10 ^ 6 * G ^ 6) (T ^ (c₁ + 1))⁻¹ := by
  classical
  have aux_sym_9572 : (1 : ℝ) ≤ T := by linarith
  have aux_sym_4786 : (0 : ℝ) < T := by linarith
  have h_step_13241 : T ≤ T ^ (c₁ + 3) := le_self_pow₀ aux_sym_9572 (by omega)
  have h_step_157 : T ≤ G := h_step_13241.trans h_step_41943
  have h_step_41509 : 0 < G := by linarith
  have hpos : 0 < T ^ (c₁ + 3) := by positivity
  obtain ⟨e₀, he₀⟩ : ∃ e₀ : ℝ, e₀ = (T ^ (c₁ + 3))⁻¹ := ⟨_, rfl⟩
  have h_step_47883 : 0 < e₀ := by rw [he₀]; positivity
  have h_step_14258 : e₀ ≤ 1 := by rw [he₀]; exact inv_le_one_of_one_le₀ (one_le_pow₀ aux_sym_9572)
  obtain ⟨N, h_step_50861⟩ : ∃ N : ℕ, N = Fintype.card σ + 1 := ⟨_, rfl⟩
  have hN1 : (1 : ℝ) ≤ N := by
    rw [h_step_50861]; push_cast; linarith [(Nat.cast_nonneg (Fintype.card σ) : (0 : ℝ) ≤ _)]
  have hN2 : (N : ℝ) ≤ 2 * T := by rw [h_step_50861]; push_cast; linarith
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = N * (G + 2) := ⟨_, rfl⟩
  have hS0 : 0 < S := by rw [hS]; positivity
  have h_step_43592 : S ≤ 4 * G ^ 2 := by
    rw [hS]
    calc (N : ℝ) * (G + 2) ≤ (2 * G) * (2 * G) := by gcongr <;> linarith
      _ = 4 * G ^ 2 := by ring
  have hS1 : 1 ≤ S := by rw [hS]; nlinarith
  have aux_sym_5417 : Real.log (2 * S / e₀) ≤ 8 * G ^ 3 := by
    have hq : 2 * S / e₀ = 2 * S * T ^ (c₁ + 3) := by rw [he₀, div_inv_eq_mul]
    rw [hq]
    have h1 := Real.log_le_sub_one_of_pos (show 0 < 2 * S * T ^ (c₁ + 3) by positivity)
    have h2 : 2 * S * T ^ (c₁ + 3) ≤ 2 * (4 * G ^ 2) * G := by gcongr
    nlinarith
  have h_step_46413 : 0 ≤ Real.log (2 * S / e₀) := by
    apply Real.log_nonneg
    rw [le_div_iff₀ h_step_47883]
    linarith
  obtain ⟨ω, -, -, hΛ, -⟩ := log_sum_iff_lem (x := max (10 ^ 6)
      (8 * S * (N : ℝ) ^ 3 * ((N : ℝ) * G + 2000 * N * S * Real.log (2 * S / e₀)) / (1 / 2 : ℝ) ^ 3))
      (le_max_left _ _)
  have hsum := (w.dist_log_le_of_nnreal_lem_2 Finset.univ (N := N) (by rw [h_step_50861]; simp) (by rw [h_step_50861]; omega) x
    (fun _ => 1) ω (R₀ := G) (B₀ := G) (e₀ := e₀) (e₁ := 1 / 2) (S := S) (fun i _ => hx0 i)
    (fun i _ => AuxNs1686.aux_sym_49.mono w (hx i) le_rfl le_rfl (he.trans he₀.symm.le)) (fun _ _ => le_rfl)
    (by linarith) h_step_41509.le h_step_47883 h_step_14258 (by norm_num) hS ((le_max_right _ _).trans hΛ)).1
  simp only [one_smul] at hsum
  refine AuxNs1686.aux_sym_49.mono w hsum (by linarith) ?_ ?_
  · have h_step_41074 : (N : ℝ) ≤ 2 * G := by linarith
    have h1 : (N : ℝ) * G ≤ 2 * G ^ 6     := by
      have : G ^ 2 ≤ G ^ 6 := pow_le_pow_right₀ (by linarith) (by norm_num)
      nlinarith
    have h2 : 2000 * (N : ℝ) * S * Real.log (2 * S / e₀) ≤ 2000 * (2 * G) * (4 * G ^ 2) * (8 * G ^ 3) := by
      gcongr
    nlinarith
  · have hp : T ^ (c₁ + 3) = T ^ (c₁ + 1) * T ^ 2 := by rw [← pow_add]
    have hp0 : 0 < T ^ (c₁ + 1) := by positivity
    calc 20 * (N : ℝ) * e₀ ≤ 20 * (2 * T) * e₀ := by gcongr
      _ = (T ^ (c₁ + 1))⁻¹ * (40 / T) := by rw [he₀, hp]; field_simp; ring
      _ ≤ (T ^ (c₁ + 1))⁻¹ * 1 := by
          gcongr
          rw [div_le_one aux_sym_4786]; linarith
      _ = (T ^ (c₁ + 1))⁻¹ := mul_one _

private theorem aux_le_lem_1376 {c c₁ : ℕ} (hc : c₁ + 5 ≤ c) {sc : AuxStruct286} {g : aux_sym_6503} (hR : AuxNs1240 c sc g)
    (hG : (g.β * sc.T) ^ c ≤ sc.G) : sc.T ^ (c₁ + 5) ≤ sc.G ∧ sc.e ≤ (sc.T ^ (c₁ + 3))⁻¹ := by
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := by linarith [sc.aux_sym_5686]
  unfold AuxNs1240 aux_sym_4585 at hR
  obtain ⟨⟨he, -⟩, -, -, hβ, -⟩ := hR
  have h_step_10953 : 1 ≤ g.β := (one_le_pow₀ aux_sym_9572).trans hβ
  have h1 : sc.T ^ (c₁ + 5) ≤ sc.T ^ c := pow_le_pow_right₀ aux_sym_9572 hc
  have h2 : sc.T ^ c ≤ (g.β * sc.T) ^ c :=
    pow_le_pow_left₀ (by linarith) (le_mul_of_one_le_left (by linarith) h_step_10953) c
  refine ⟨h1.trans (h2.trans hG), he.trans ?_⟩
  exact inv_anti₀ (by positivity) (pow_le_pow_right₀ aux_sym_9572 (by omega))

private theorem of_nnreal_card_lem_4 {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {Pl h_step_43816 σ : Type} [Fintype σ] [DecidableEq σ]
    (e : aux_sym_6449 Pl h_step_43816 σ) {Q : σ → ℕ} [∀ α, NeZero (Q α)] {st : σ → ℕ → ℝ → ℝ≥0}
    (J : ∀ α, w.AuxNs3805 sc (Q α) (st α)) (u : ℤ) (c₁ : ℕ) (hT : 100 ≤ sc.T) (h_step_41943 : sc.T ^ (c₁ + 3) ≤ sc.G)
    (hcard : (Fintype.card σ : ℝ) ≤ sc.T) (he : sc.e ≤ (sc.T ^ (c₁ + 3))⁻¹) (X : aux_sym_1797 → Box Q) (hX : AuxNs2909 X) :
    w.aux_sym_49 ((zmodDef_145 e (fun α => (J α).toAuxStruct96.toAuxStruct302) u).Y X) (8 * sc.G ^ 2) (10 ^ 6 * sc.G ^ 6)
      (sc.T ^ (c₁ + 1))⁻¹ := by
  classical
  have hY : AuxNs2909 fun o => e.aux_sym_4519 u (X o) := AuxNs207.aux_lem_24513 (e.aux_lem_9120 u) X hX
  have aux_sym_8282 : ∀ α, AuxNs2909 fun o => e.aux_sym_4519 u (X o) α :=
    ((aux_iff_lem_1763 (E := fun α o => e.aux_sym_4519 u (X o) α)).mp hY).1
  exact finset_of_card_lem_2 (fun α => (J α).Y fun o => e.aux_sym_4519 u (X o) α) c₁ hT h_step_41943 hcard he
    (fun α => (J α).mean _ (aux_sym_8282 α)) (fun α => (J α).approx _ (aux_sym_8282 α))

private theorem card_le_lem_69 {sc : AuxStruct286} {σ : Type} [Fintype σ]
    (h : (Fintype.card σ : ℝ) ≤ sc.T ^ ((1 : ℝ) / 100)) : (Fintype.card σ : ℝ) ≤ sc.T := by
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := by linarith [sc.aux_sym_5686]
  refine h.trans ?_
  simpa using Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (show (1 : ℝ) / 100 ≤ 1 by norm_num)

theorem nnreal_le_lem_17 (hS : expNnrealDef_4) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : aux_sym_9833.AuxNs1686) (sc : AuxStruct286) (g : aux_sym_6503), AuxNs1240 c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl h_step_43816 σ : Type} [Fintype Pl] [Fintype h_step_43816] [Fintype σ] [DecidableEq σ] (e : aux_sym_6449 Pl h_step_43816 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      AuxNs5511 c sc g e st m l L q₀ N Q H →
    ∀ (J : ∀ α, w.AuxNs3805 sc (Q α) (st α)) (u : ℤ), (|u| : ℝ) ≤ H →
      AuxNs207.AuxNs243 (zmodDef_145 e (fun α => (J α).toAuxStruct96.toAuxStruct302) u) (sc.G ^ 4) (sc.G ^ 20) (sc.T ^ c₁)⁻¹ := by
  refine ⟨c₁ + 5, ?_⟩
  intro c hc w sc g hR hG Pl h_step_43816 σ _ _ _ _ e st m l L q₀ N Q _ _ H hC J u _ X hX
  have hT := sc.aux_sym_5686
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := by linarith
  obtain ⟨h_step_50336, he⟩ := aux_le_lem_1376 hc hR hG
  have h_step_41943 : sc.T ^ (c₁ + 3) ≤ sc.G := (pow_le_pow_right₀ aux_sym_9572 (by omega)).trans h_step_50336
  have hG : 100 ≤ sc.G := (le_self_pow₀ aux_sym_9572 (by omega)).trans h_step_41943 |>.trans' hT
  have h := of_nnreal_card_lem_4 e J u c₁ hT h_step_41943 (card_le_lem_69 hC.card_le) he X hX
  refine AuxNs1686.aux_sym_49.mono w h ?_ ?_ ?_
  · have aux_sym_7803 : 100 ≤ sc.G ^ 2 := by nlinarith
    have h4 : sc.G ^ 4 = sc.G ^ 2 * sc.G ^ 2 := by ring
    rw [h4]
    nlinarith
  · have h_step_24143 : (100 : ℝ) ^ 14 ≤ sc.G ^ 14 := pow_le_pow_left₀ (by norm_num) hG 14
    have aux_sym_10106 : 0 ≤ sc.G ^ 6 := by positivity
    have : sc.G ^ 20 = sc.G ^ 6 * sc.G ^ 14 := by ring
    rw [this]
    nlinarith
  · exact inv_anti₀ (by positivity) (pow_le_pow_right₀ aux_sym_9572 (by omega))

theorem nnreal_le_lem_2 (hS : expNnrealDef_4) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : aux_sym_9833.AuxNs1686) (sc : AuxStruct286) (g : aux_sym_6503), AuxNs1240 c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl h_step_43816 σ : Type} [Fintype Pl] [Fintype h_step_43816] [Fintype σ] [DecidableEq σ] (e : aux_sym_6449 Pl h_step_43816 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      AuxNs5511 c sc g e st m l L q₀ N Q H →
    ∀ (J : ∀ α, w.AuxNs3805 sc (Q α) (st α)) (u : ℤ), (|u| : ℝ) ≤ H →
      AuxNs207.AuxNs243 (AuxNs1530.zmodDef_263 e (fun α => (J α).toAuxStruct96.toAuxStruct302) u N) (sc.G ^ 4) (sc.G ^ 20) (sc.T ^ c₁)⁻¹ := by
  classical
  refine ⟨c₁ + 5, ?_⟩
  intro c hc w sc g hR hG Pl h_step_43816 σ _ _ _ _ e st m l L q₀ N Q _ _ aux_sym_8618 hC J u _ X hX
  have hT := sc.aux_sym_5686
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := by linarith
  have aux_sym_4786 : (0 : ℝ) < sc.T := by linarith
  obtain ⟨h_step_50336, he⟩ := aux_le_lem_1376 hc hR hG
  have h_step_41943 : sc.T ^ (c₁ + 3) ≤ sc.G := (pow_le_pow_right₀ aux_sym_9572 (by omega)).trans h_step_50336
  have h_step_20670 : sc.T ^ 5 ≤ sc.G := (pow_le_pow_right₀ aux_sym_9572 (by omega)).trans h_step_50336
  have h_step_2142 : sc.T ≤ sc.G := (le_self_pow₀ aux_sym_9572 (by omega)).trans h_step_20670
  have h_step_46964 : (10 : ℝ) ^ 10 ≤ sc.G := by
    refine le_trans ?_ h_step_20670
    calc (10 : ℝ) ^ 10 = 100 ^ 5 := by norm_num
      _ ≤ sc.T ^ 5 := pow_le_pow_left₀ (by norm_num) hT 5
  have hcard := card_le_lem_69 hC.card_le
  have hAdd : AuxNs2909 fun o => zmodDef_292 (X o).1 (X o).2 := AuxNs207.aux_lem_24513 aux_lem_29417 X hX
  have hA := of_nnreal_card_lem_4 e J u c₁ hT h_step_41943 hcard he _ hAdd
  have hfst : AuxNs2909 fun o => (X o).1 := AuxNs207.aux_lem_24513 AuxNs207.aux_lem_22755 X hX
  have hH : H (fun o => (X o).1) ≤ sc.T ^ 2 := by
    have h1 := aux_sym_9833.log_card_le_lem_38 hfst.1
    have h_step_12139 : (Fintype.card (aux_sym_5838.Box Q) : ℝ) = ∏ α, (Q α : ℝ) := by
      simp [aux_sym_5838.Box, Fintype.card_pi, ZMod.card]
    have h2 : Real.log (∏ α, (Q α : ℝ)) = ∑ α, Real.log (Q α) :=
      Real.log_prod (fun α _ => by exact_mod_cast (NeZero.ne (Q α)))
    have h3 : ∑ α, Real.log (Q α) ≤ Fintype.card σ * (sc.T / 100) := by
      have := Finset.sum_le_card_nsmul Finset.univ (fun α => Real.log (Q α)) (sc.T / 100)
        (fun α _ => hC.log_fld_21 α)
      simpa [nsmul_eq_mul] using this
    rw [h_step_12139, h2] at h1
    have h4 : (Fintype.card σ : ℝ) * (sc.T / 100) ≤ sc.T * (sc.T / 100) := by gcongr
    nlinarith
  have h_step_41509 : 0 < sc.G := by linarith
  have aux_sym_4939 : 1 ≤ sc.G := by linarith
  have aux_sym_7114 : sc.G ≤ sc.G ^ 3 := le_self_pow₀ aux_sym_4939 (by norm_num)
  obtain ⟨ω, -, -, hΛ, -⟩ := log_sum_iff_lem (x := max (10 ^ 6) ((sc.G ^ 24) ^ 140)) (le_max_left _ _)
  have hr : AuxNs207.AuxNs1723.AuxNs1240 (sc.G ^ 24) (sc.G ^ 3) (1 / (4 * sc.G ^ 3)) := by
    refine ⟨by linarith, le_of_eq (by ring), le_rfl, ?_, ⟨ω, (le_max_right _ _).trans hΛ⟩⟩
    rw [div_le_one (by positivity)]
    linarith
  have hB := AuxNs207.AuxNs1723.log_of_nnreal_lem_2 hr hA (by nlinarith) (by
      have h_step_36220 : (4 * 10 ^ 6 : ℝ) ≤ sc.G ^ 18 :=
        le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) h_step_46964 18)
      have : sc.G ^ 24 = sc.G ^ 6 * sc.G ^ 18 := by ring
      rw [this]
      nlinarith [pow_pos h_step_41509 6])
    1 (by simpa using one_le_pow₀ aux_sym_4939) hfst.1 (σ := sc.T) aux_sym_9572 (by linarith) hH (η := 1 / sc.G ^ 24) le_rfl
    (div_le_one_of_le₀ (one_le_pow₀ aux_sym_4939) (by positivity))
  simp only [NNReal.coe_one, one_mul] at hB
  refine AuxNs1686.aux_sym_49.mono w hB ?_ ?_ ?_
  ·
    have hq : sc.T / (1 / (4 * sc.G ^ 3)) = 4 * sc.T * sc.G ^ 3 := by rw [one_div, div_inv_eq_mul]; ring
    have h_step_46111 : Real.log sc.G ≤ sc.G := (Real.log_le_sub_one_of_pos h_step_41509).trans (by linarith)
    have h5 : 4 * sc.T * sc.G ^ 3 ≤ sc.G ^ 5 := by
      have : sc.G ^ 5 = sc.G * sc.G * sc.G ^ 3 := by ring
      rw [this]
      gcongr
      linarith
    have hl : Real.log (sc.T / (1 / (4 * sc.G ^ 3))) ≤ 5 * sc.G := by
      rw [hq]
      calc Real.log (4 * sc.T * sc.G ^ 3) ≤ Real.log (sc.G ^ 5) := Real.log_le_log (by positivity) h5
        _ = 5 * Real.log sc.G := by rw [Real.log_pow]; norm_num
        _ ≤ 5 * sc.G := by linarith
    have h_step_17229 : 0 ≤ 1 + Real.log (sc.T / (1 / (4 * sc.G ^ 3))) := by
      have : 0 ≤ Real.log (sc.T / (1 / (4 * sc.G ^ 3))) := by
        rw [hq]; apply Real.log_nonneg; nlinarith [one_le_pow₀ (n := 3) aux_sym_4939]
      linarith
    have hR1 : 20 * sc.T * (1 + Real.log (sc.T / (1 / (4 * sc.G ^ 3)))) ≤ 20 * sc.G * (6 * sc.G) := by
      gcongr
      linarith
    have hη : 1 / sc.G ^ 24 ≤ 1 := div_le_one_of_le₀ (one_le_pow₀ aux_sym_4939) (by positivity)
    have aux_sym_7803 : 1000 ≤ sc.G ^ 2 := by nlinarith
    have h4 : sc.G ^ 4 = sc.G ^ 2 * sc.G ^ 2 := by ring
    rw [h4]
    nlinarith
  ·
    have h_step_46111 : Real.log sc.G ≤ sc.G := (Real.log_le_sub_one_of_pos h_step_41509).trans (by linarith)
    have hl : Real.log (sc.G ^ 24) ≤ 24 * sc.G := by rw [Real.log_pow]; push_cast; linarith
    have h7 : (10 : ℝ) ^ 9 ≤ sc.G ^ 7 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) h_step_46964 7)
    have h_step_45095 : 0 ≤ sc.G ^ 13 := by positivity
    have e1 : 10 ^ 6 * sc.G ^ 6 ≤ 10 ^ 6 * sc.G ^ 13 := by
      gcongr
      · norm_num
    have e2 : 2 * 10 ^ 6 * (sc.G ^ 3) ^ 4 * Real.log (sc.G ^ 24) ≤ 2 * 10 ^ 6 * (sc.G ^ 3) ^ 4 * (24 * sc.G) := by
      gcongr
    have aux_sym_7858 : (2 * 10 ^ 6 * (sc.G ^ 3) ^ 4 * (24 * sc.G) : ℝ) = 48 * 10 ^ 6 * sc.G ^ 13 := by ring
    have aux_sym_755 : sc.G ^ 20 = sc.G ^ 13 * sc.G ^ 7 := by ring
    rw [aux_sym_755]
    nlinarith
  ·
    have ht : 0 < (sc.T ^ c₁)⁻¹ := by positivity
    have e1 : (sc.T ^ (c₁ + 1))⁻¹ ≤ (sc.T ^ c₁)⁻¹ * 100⁻¹ := by
      rw [pow_succ, mul_inv]
      exact mul_le_mul_of_nonneg_left (inv_anti₀ (by norm_num) hT) ht.le
    have e2 : 1 / sc.G ≤ (sc.T ^ c₁)⁻¹ * 100⁻¹ := by
      rw [one_div]
      refine (inv_anti₀ (by positivity) h_step_50336).trans ?_
      rw [pow_add, mul_inv]
      refine mul_le_mul_of_nonneg_left (inv_anti₀ (by norm_num) ?_) ht.le
      exact hT.trans (le_self_pow₀ aux_sym_9572 (by norm_num))
    have aux_sym_7858 : 1 / (4 * sc.G ^ 3) ≤ 1 / sc.G := one_div_le_one_div_of_le h_step_41509 (by linarith)
    have aux_sym_755 : 1 / sc.G ^ 24 ≤ 1 / sc.G := one_div_le_one_div_of_le h_step_41509 (le_self_pow₀ aux_sym_4939 (by norm_num))
    linarith

end aux_sym_10207.AuxNs124.AuxNs6573
