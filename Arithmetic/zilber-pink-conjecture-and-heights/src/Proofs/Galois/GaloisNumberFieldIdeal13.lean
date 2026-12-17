module
public import Proofs.Measure.MeasurableMeasureGalois14
public import Proofs.Galois.GaloisNumberFieldDist27
public import Proofs.Measure.MeasureGaloisNumberField347
public import Proofs.Galois.GaloisNumberFieldIdeal15
public import Proofs.Galois.GaloisNumberFieldAlgHomNeZero2
public import Proofs.Galois.GaloisNumberFieldAlgHomLe56
public import Proofs.Galois.GaloisNumberFieldIdealLe10
public import Proofs.Galois.GaloisNumberFieldAlgHom42
public import Proofs.Measure.MeasurableMeasureIntegrable152
public import Proofs.Measure.MeasureZmodDistLe78

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace aux_sym_9833.Field.AuxNs305
open aux_sym_4249 aux_sym_10020 aux_sym_4249.aux_sym_1256 aux_sym_9833.Field

private theorem of_galois_number_field_lem_8 {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : AuxNs1686 L)
    (aux_sym_5829 : L ≃ₐ[ℚ] L) {q q' : ℕ} (U : aux_sym_1797 → aux_sym_8728 w.D q) (Y : aux_sym_1797 → aux_sym_8728 w.D q') (π : 𝓞 L) :
    w.auxDef_6287 aux_sym_5829 U (fun o => -(π * w.algHomDef_175 aux_sym_5829 Y o)) =
      fun ω => U ω - zmodDef_268 (w.aux_decl_33 aux_sym_5829) q (π * aux_sym_1850 (w.aux_decl_33 aux_sym_5829) (Y ω)) := by
  funext ω j
  simp [auxDef_3892, zmodDef_268, sub_eq_add_neg]

private theorem aux_le_lem_8799 (sc : AuxStruct286) : 1 ≤ sc.Y := by
  obtain ⟨P, hP⟩ : sc.ω.S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have := sc.ω.aux_sym_7409
    rw [h, Finset.sum_empty] at this
    norm_num at this
  have h7 : (7 : ℝ) ≤ (P : ℕ) := by exact_mod_cast sc.ω.aux_sym_9979 P hP
  linarith [(sc.aux_sym_7862 P hP).2]

private theorem aux_le_lem_770 {c : ℕ} {sc : AuxStruct286} {g : aux_sym_6503} (hR : AuxNs1240 c sc g) : sc.T ≤ g.β * sc.T := by
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := by linarith [sc.aux_sym_5686]
  have hβ : 1 ≤ g.β := (one_le_pow₀ aux_sym_9572).trans hR.2.2.2.1
  nlinarith

private theorem aux_le_lem_1105 {c c' : ℕ} (hcc : c ≤ c') {sc : AuxStruct286} {g : aux_sym_6503} (hR : AuxNs1240 c' sc g) {q0 : ℝ}
    (hq : sc.Y ^ sc.n * (g.β * sc.T) ^ c' ≤ q0) : sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ q0 := by
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := by linarith [sc.aux_sym_5686]
  have h_step_45884 : 1 ≤ g.β * sc.T := aux_sym_9572.trans (aux_le_lem_770 hR)
  have hY : 0 ≤ sc.Y ^ sc.n := pow_nonneg (zero_le_one.trans (aux_le_lem_8799 sc)) _
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h_step_45884 hcc) hY).trans hq

private theorem aux_le_lem_8037 {x y T : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1 / 2) (hT : 0 ≤ T) :
    aux_sym_2300 x T ≤ aux_sym_2300 y T := by
  unfold aux_sym_2300
  apply Real.sqrt_le_sqrt
  have hb : Real.binEntropy x ≤ Real.binEntropy y :=
    Real.binEntropy_strictMonoOn.monotoneOn ⟨hx, by norm_num; linarith⟩ ⟨hx.trans hxy, by norm_num; linarith⟩ hxy
  have := mul_le_mul_of_nonneg_right hxy hT
  linarith

private theorem aux_le_lem_6165 {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : Real.binEntropy x ≤ 3 * √x := by
  have hb := aux_le_lem_4596 h0 h1
  have hr : x ^ ((3 : ℝ) / 4) ≤ √x := by
    rw [Real.sqrt_eq_rpow]
    rcases h0.eq_or_lt with h | h
    · subst h; rw [Real.zero_rpow (by norm_num), Real.zero_rpow (by norm_num)]
    · exact Real.rpow_le_rpow_of_exponent_ge h h1 (by norm_num)
  linarith

private theorem aux_le_lem_1023 {T τ : ℝ} (hT : 100 ≤ T) (h0 : 0 ≤ τ) (hτ : τ ≤ 30 * (T ^ 40)⁻¹) :
    aux_sym_2300 τ (2 * T) ≤ 5 * (T ^ 10)⁻¹ := by
  have aux_sym_4786 : 0 < T := by linarith
  set u : ℝ := (T ^ 10)⁻¹ with hu
  have hu0 : 0 < u := by positivity
  have h_step_26069 : (T ^ 40)⁻¹ = u ^ 4 := by rw [hu, inv_pow, ← pow_mul]
  rw [h_step_26069] at hτ
  have h_step_53901 : 100 ≤ T ^ 10 := le_trans hT (le_self_pow₀ (by linarith) (by norm_num))
  have hu1 : u ≤ 1 / 100 := by
    rw [hu]; exact inv_le_of_inv_le₀ (by norm_num) (by norm_num; linarith)
  have h_step_3958 : u ^ 2 * T ≤ 1 / 60 := by
    have h_step_9170 : u ^ 2 * T = (T ^ 19)⁻¹ := by
      rw [hu]; field_simp
    rw [h_step_9170]
    have : (60 : ℝ) ≤ T ^ 19 := le_trans (by linarith) (le_self_pow₀ (by linarith : (1 : ℝ) ≤ T) (by norm_num))
    exact inv_le_of_inv_le₀ (by norm_num) (by rw [one_div, inv_inv]; exact this)
  have hτ1 : τ ≤ 1 := by nlinarith [pow_le_pow_left₀ hu0.le hu1 4]
  have hsq : √τ ≤ 6 * u ^ 2 := by
    rw [Real.sqrt_le_left (by positivity)]
    calc τ ≤ 30 * u ^ 4 := hτ
      _ ≤ (6 * u ^ 2) ^ 2 := by nlinarith [pow_pos hu0 4]
  have h_step_24100 : Real.binEntropy τ ≤ 18 * u ^ 2 := by
    have := aux_le_lem_6165 h0 hτ1
    linarith
  have aux_sym_8385 : τ * (2 * T) ≤ u ^ 2 := by
    calc τ * (2 * T) ≤ 30 * u ^ 4 * (2 * T) := mul_le_mul_of_nonneg_right hτ (by linarith)
      _ = u ^ 2 * (60 * (u ^ 2 * T)) := by ring
      _ ≤ u ^ 2 * 1 := by gcongr; linarith
      _ = u ^ 2 := by ring
  unfold aux_sym_2300
  rw [Real.sqrt_le_left (by positivity)]
  nlinarith

private theorem aux_le_lem_6357 {T β s₀ k z e Φ F η : ℝ} (hT : 100 ≤ T) (hβ : 0 < β) (aux_sym_6142 : 0 ≤ k) (hk : k ≤ T)
    (hz : z ≤ T) (hs0 : 0 ≤ s₀) (hs : s₀ ≤ β * T) (he : e = (T ^ 30)⁻¹) (h_step_6692 : 0 ≤ Φ)
    (hΦ : Φ ≤ 5 * (T ^ 10)⁻¹) (hF0 : 0 ≤ F) (hF : F ≤ 5 * (T ^ 10)⁻¹) (hη : η = k * β / T ^ 3) :
    k * s₀ * (10000 * √(2 * T) * (e + Φ) + 400 * e * T ^ 2) + 3 * T * (η + k * s₀ * (20 * e + 20 * Φ)) +
        k * (70 * e + 40 * Φ) * (10 * s₀ * √(k * z)) + k * s₀ * (200 * k * e * T) + 3 * T * (k * s₀ * (2 * F)) ≤
      k * β / (2 * T) := by
  have aux_sym_4786 : 0 < T := by linarith
  have aux_sym_9572 : (1 : ℝ) ≤ T := by linarith
  set A : ℝ := (T ^ 10)⁻¹ with hA
  have h_step_37854 : 0 < A := by positivity
  have he0 : 0 ≤ e := by rw [he]; positivity
  have h_step_39651 : e ≤ A := by
    rw [he, hA]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ aux_sym_9572 (by norm_num))
  have aux_sym_5308 : A * T ^ 3 ≤ 1e-14 := by
    have h : A * T ^ 3 = (T ^ 7)⁻¹ := by rw [hA]; field_simp
    have h7 : (1e14 : ℝ) ≤ T ^ 7 := by
      calc (1e14 : ℝ) = 100 ^ 7 := by norm_num
        _ ≤ T ^ 7 := pow_le_pow_left₀ (by norm_num) hT 7
    rw [h]
    calc (T ^ 7)⁻¹ ≤ (1e14 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h7
      _ = 1e-14 := by norm_num
  have h_step_12838 : A * T ^ 4 ≤ 1e-12 := by
    have h : A * T ^ 4 = (T ^ 6)⁻¹ := by rw [hA]; field_simp
    have aux_sym_10106 : (1e12 : ℝ) ≤ T ^ 6 := by
      calc (1e12 : ℝ) = 100 ^ 6 := by norm_num
        _ ≤ T ^ 6 := pow_le_pow_left₀ (by norm_num) hT 6
    rw [h]
    calc (T ^ 6)⁻¹ ≤ (1e12 : ℝ)⁻¹ := inv_anti₀ (by norm_num) aux_sym_10106
      _ = 1e-12 := by norm_num
  have aux_sym_4074 : √(2 * T) ≤ T := by
    rw [Real.sqrt_le_left aux_sym_4786.le]; nlinarith
  have h_step_49685 : √(k * z) ≤ T := by
    rw [Real.sqrt_le_left aux_sym_4786.le]
    nlinarith [mul_le_mul_of_nonneg_left hz aux_sym_6142, mul_le_mul_of_nonneg_right hk aux_sym_4786.le]
  have h_step_45884 : 0 ≤ β * T := by positivity
  have h_step_9490 : 0 ≤ k * (β * T) := mul_nonneg aux_sym_6142 h_step_45884
  have aux_sym_1427 : k * s₀ ≤ k * (β * T) := mul_le_mul_of_nonneg_left hs aux_sym_6142
  have h_step_53651 : 0 ≤ k * s₀ := mul_nonneg aux_sym_6142 hs0
  have h1 : k * s₀ * (10000 * √(2 * T) * (e + Φ) + 400 * e * T ^ 2) ≤
      k * β * (60000 * (A * T ^ 2) + 400 * (A * T ^ 3)) := by
    have aux_sym_7472 : 10000 * √(2 * T) * (e + Φ) + 400 * e * T ^ 2 ≤ 10000 * T * (6 * A) + 400 * A * T ^ 2 := by
      have a1 : √(2 * T) * (e + Φ) ≤ T * (6 * A) :=
        mul_le_mul aux_sym_4074 (by linarith) (by linarith) aux_sym_4786.le
      have a2 : e * T ^ 2 ≤ A * T ^ 2 := mul_le_mul_of_nonneg_right h_step_39651 (by positivity)
      nlinarith
    have h_step_5343 : 0 ≤ 10000 * √(2 * T) * (e + Φ) + 400 * e * T ^ 2 := by
      have := Real.sqrt_nonneg (2 * T)
      have : 0 ≤ √(2 * T) * (e + Φ) := mul_nonneg this (by linarith)
      nlinarith [sq_nonneg T]
    calc _ ≤ k * (β * T) * (10000 * T * (6 * A) + 400 * A * T ^ 2) := mul_le_mul aux_sym_1427 aux_sym_7472 h_step_5343 h_step_9490
      _ = k * β * (60000 * (A * T ^ 2) + 400 * (A * T ^ 3)) := by ring
  have h2 : 3 * T * (η + k * s₀ * (20 * e + 20 * Φ)) ≤ k * β * (3 / T ^ 2 + 360 * (A * T ^ 2)) := by
    have aux_sym_7472 : k * s₀ * (20 * e + 20 * Φ) ≤ k * (β * T) * (120 * A) :=
      mul_le_mul aux_sym_1427 (by linarith) (by linarith) h_step_9490
    have aux_sym_600 : 3 * T * η = k * β * (3 / T ^ 2) := by rw [hη]; field_simp
    calc 3 * T * (η + k * s₀ * (20 * e + 20 * Φ)) = 3 * T * η + 3 * T * (k * s₀ * (20 * e + 20 * Φ)) := by ring
      _ ≤ k * β * (3 / T ^ 2) + 3 * T * (k * (β * T) * (120 * A)) := by
          rw [aux_sym_600]; gcongr
      _ = k * β * (3 / T ^ 2 + 360 * (A * T ^ 2)) := by ring
  have h3 : k * (70 * e + 40 * Φ) * (10 * s₀ * √(k * z)) ≤ k * β * (2700 * (A * T ^ 2)) := by
    have a1 : k * (70 * e + 40 * Φ) ≤ k * (270 * A) := mul_le_mul_of_nonneg_left (by linarith) aux_sym_6142
    have a2 : 10 * s₀ * √(k * z) ≤ 10 * (β * T) * T :=
      mul_le_mul (by linarith) h_step_49685 (Real.sqrt_nonneg _) (by positivity)
    calc _ ≤ k * (270 * A) * (10 * (β * T) * T) :=
          mul_le_mul a1 a2 (by positivity) (by positivity)
      _ = k * β * (2700 * (A * T ^ 2)) := by ring
  have h4 : k * s₀ * (200 * k * e * T) ≤ k * β * (200 * (A * T ^ 3)) := by
    have a1 : 200 * k * e * T ≤ 200 * T * A * T := by
      have := mul_le_mul hk h_step_39651 he0 aux_sym_4786.le
      nlinarith
    calc _ ≤ k * (β * T) * (200 * T * A * T) := mul_le_mul aux_sym_1427 a1 (by positivity) h_step_9490
      _ = k * β * (200 * (A * T ^ 3)) := by ring
  have h5 : 3 * T * (k * s₀ * (2 * F)) ≤ k * β * (30 * (A * T ^ 2)) := by
    have a1 : k * s₀ * (2 * F) ≤ k * (β * T) * (10 * A) := mul_le_mul aux_sym_1427 (by linarith) (by linarith) h_step_9490
    calc _ ≤ 3 * T * (k * (β * T) * (10 * A)) := by gcongr
      _ = k * β * (30 * (A * T ^ 2)) := by ring
  have h_step_42392 : 3 / T ^ 2 + 63090 * (A * T ^ 2) + 600 * (A * T ^ 3) ≤ 1 / (2 * T) := by
    rw [le_div_iff₀ (by positivity)]
    have hx : (3 / T ^ 2 + 63090 * (A * T ^ 2) + 600 * (A * T ^ 3)) * (2 * T) =
        6 / T + 126180 * (A * T ^ 3) + 1200 * (A * T ^ 4) := by field_simp; ring
    rw [hx]
    have aux_sym_10106 : 6 / T ≤ 6 / 100 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hT
    nlinarith
  have h_step_55275 : 0 ≤ k * β := mul_nonneg aux_sym_6142 hβ.le
  calc _ ≤ k * β * (60000 * (A * T ^ 2) + 400 * (A * T ^ 3)) + k * β * (3 / T ^ 2 + 360 * (A * T ^ 2)) +
        k * β * (2700 * (A * T ^ 2)) + k * β * (200 * (A * T ^ 3)) + k * β * (30 * (A * T ^ 2)) := by
        linarith
    _ = k * β * (3 / T ^ 2 + 63090 * (A * T ^ 2) + 600 * (A * T ^ 3)) := by ring
    _ ≤ k * β * (1 / (2 * T)) := mul_le_mul_of_nonneg_left h_step_42392 h_step_55275
    _ = k * β / (2 * T) := by ring

theorem log_sqrt_lem (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (hH : expNnrealDef_4 L)
    (hS : distLogDef_4 L) : ∃ c : ℕ, ∀ (w : AuxNs1686 L) (sc : AuxStruct286) (g : aux_sym_6503), w.AuxNs3444 c sc g →
    ∀ (aux_sym_5829 : L ≃ₐ[ℚ] L) (σ : Type) [Fintype σ] [DecidableEq σ], (Fintype.card σ : ℝ) ≤ sc.T →
    ∀ (S : σ → AuxNs38 g), (∀ α i, (S α).f i ≤ sc.n) → ∀ (hi : σ → ℝ), (∀ α, (S α).AuxNs1162 (hi α)) →
    ∀ (q : σ → ℕ) [∀ α, NeZero (q α)] (z : ℝ), (∀ α, sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ q α) →
      (∀ α, (Fintype.card w.D : ℝ) * Real.log (q α) ≤ z) → z ≤ sc.T →
    ∀ (J : ∀ α, w.AuxNs3805 sc aux_sym_5829 (q α) (S α).aux_sym_3831),
    ∀ (Ω : σ → ℕ), (∀ α, 1 ≤ Ω α) → (∀ α, sc.T ^ c ≤ Ω α) → (∀ α, (Ω α : ℝ) * sc.T ^ c ≤ q α) →
    ∀ (p : aux_sym_360 L), ((p.1.P : ℕ) : ℝ) ≤ sc.T →
    ∀ (π : 𝓞 L), p.1.ι π = 0 → π ≠ 0 → NumberField.house (π : L) ≤ sc.T → NumberField.house ((π : L)⁻¹) ≤ sc.T →
    ∀ (𝔫 : Ideal (𝓞 L)), 𝔫 ≠ ⊥ → 𝔫 ≤ Ideal.span {π} →
      (∀ α, sc.T ^ c * (Ideal.absNorm 𝔫 : ℝ) ^ ((1 : ℝ) / Fintype.card w.D) ≤ Ω α) →
    ∀ (s : σ → ℝ) (aux_sym_3442 : ℝ), (∀ α, s α = 0 ∨ g.β / sc.T ≤ s α ∧ s α ≤ g.β * sc.T) → (∀ α, s α ≤ aux_sym_3442) →
      0 ≤ aux_sym_3442 → aux_sym_3442 ≤ g.β * sc.T →
    ∀ (h_step_2921 : σ → Type) [∀ α, Fintype (h_step_2921 α)] [∀ α, Nonempty (h_step_2921 α)] [∀ α, DecidableEq (h_step_2921 α)],
      (∀ α, Real.log (Fintype.card (h_step_2921 α)) ≤ z) →
    ∃ (Θ : Type) (_ : Fintype Θ) (_ : Nonempty Θ) (r : (aux_sym_1797 → Θ) → w.W.M.F),
      Eqv r ∧ (∀ G, AuxNs2909 G → AuxNs3846 (r G)) ∧
      ∀ (X : ∀ α, aux_sym_1797 → aux_sym_8728 w.D (q α)) (Rx : ∀ α, aux_sym_1797 → h_step_2921 α) (G : aux_sym_1797 → Θ),
        AuxNs2909 (aux_sym_352 (aux_sym_352 (fun ω α => X α ω) (fun ω α => Rx α ω)) G) →
        ∑ α, ((S α).aux_sym_5421 (hi α) (s α) (p.1.P : ℕ) - g.β / (2 * sc.T)) ≤
            (w.aux_sym_195 p).b (w.nnrealFinsetDef J X) ((w.aux_sym_195 p).aux_sym_344 ((aux_sym_4518 Finset.univ fun α =>
              (s α).toNNReal • aux_sym_9505 w.W
                (fun ω => (Ideal.Quotient.mk 𝔫 (w.algHomDef_175 aux_sym_5829 (X α) ω), auxDef_12181 (Ω α) (X α ω), Rx α ω))) ⊞₂ r G)) ∧
          aux_sym_2804 ((aux_sym_4518 Finset.univ fun α => (s α).toNNReal • aux_sym_9505 w.W
                  (fun ω => (Ideal.Quotient.mk 𝔫 (w.algHomDef_175 aux_sym_5829 (X α) ω), auxDef_12181 (Ω α) (X α ω), Rx α ω))) ⊞₂ r G) ≤
            10 * aux_sym_3442 * Real.sqrt (Fintype.card σ * z) ∧
          aux_sym_2804 (r G) ≤ 10 * aux_sym_3442 * Real.sqrt (Fintype.card σ * z) := by
  classical
  obtain ⟨cS, h_step_3026⟩ := dist_card_lem L hS
  obtain ⟨cH, h_step_36301⟩ := log_card_eq_zero_lem_4 L hH cS
  refine ⟨cH + 12 * cS + 316, ?_⟩
  intro w sc g hR aux_sym_5829 σ _ _ hcard S hf hi h_step_26655 q _ z hq hqz h_step_36618 J Ω h_step_12600 h_step_50877 h_step_27604 p hP π h_step_29517 aux_sym_5293 h_step_36673 h_step_16268
    𝔫 h_step_32601 h_step_42977 h_step_4663 s aux_sym_3442 hs h_step_35520 h_step_35554 h_step_3108 h_step_2921 _ _ _ h_step_27208
  have hT : 100 ≤ sc.T := sc.aux_sym_5686
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := by linarith
  have h_step_2868 : w.AuxNs3444 cH sc g := AuxNs1686.AuxNs3444.mono w (by omega) hR
  have hW : w.aux_sym_9065 ^ 10 ≤ sc.T := hR.2.2.2
  have hc : w.aux_sym_9065 ≤ sc.T := by
    rcases le_or_gt w.aux_sym_9065 1 with h | h
    · linarith
    · exact (le_self_pow₀ h.le (by norm_num)).trans hW
  have h_step_7959 : ∀ α, (Fintype.card w.D : ℝ) * Real.log (q α) ≤ sc.T := fun α => (hqz α).trans h_step_36618
  have h_step_370 : ∀ α, sc.Y ^ sc.n * (g.β * sc.T) ^ cH ≤ q α := fun α => aux_le_lem_1105 (by omega) hR.1 (hq α)
  obtain ⟨ST⟩ := h_step_36301 w sc g h_step_2868 aux_sym_5829 σ hcard S hf hi h_step_26655 q h_step_370 h_step_7959 J p hP s hs
  set s₀ : ℝ≥0 := aux_sym_3442.toNNReal with h_step_50689
  have h_step_3835 : (s₀ : ℝ) = aux_sym_3442 := Real.coe_toNNReal _ h_step_35554
  have hs₀ : ∀ α, s α ≤ s₀ := fun α => by rw [h_step_3835]; exact h_step_35520 α
  have h_step_55897 : (s₀ : ℝ) ≤ g.β * sc.T := by rw [h_step_3835]; exact h_step_3108
  have hspec := of_nnreal_lem_212 ST s₀
  refine ⟨ST.AuxNs4832, inferInstance, inferInstance, nnrealDef_171 ST s₀, hspec.1, fun G hG => (hspec.2 G hG).1, ?_⟩
  intro X Rx G hU
  have hU' : AuxNs2909 (aux_sym_352 (aux_sym_352 (fun ω α => X α ω) (fun ω α => Rx α ω)) G) := hU
  have hη : ∀ (U : ∀ α, aux_sym_1797 → aux_sym_8728 w.D (ST.aux_sym_2186 α)) (aux_sym_3093 : ∀ α, aux_sym_1797 → aux_sym_8728 w.D (ST.D α * ST.h ^ 2)),
      AuxNs2909 (fun ω α => (U α ω, aux_sym_3093 α ω)) →
      dist ((w.aux_sym_195 p).aux_sym_344 (w.nnrealFinsetDef_6 ST.aux_sym_2264 (fun α => (s α).toNNReal) U ⊞₂
          w.nnrealFinsetDef_6 ST.aux_sym_1681 (fun α => (s α).toNNReal) aux_sym_3093))
        ((w.aux_sym_195 p).aux_sym_344 (w.nnrealFinsetDef_6 ST.aux_sym_2264 (fun α => (s α).toNNReal)
            (fun α ω => U α ω - zmodDef_268 (w.aux_decl_33 aux_sym_5829) (ST.aux_sym_2186 α) (π * aux_sym_1850 (w.aux_decl_33 aux_sym_5829) (aux_sym_3093 α ω))) ⊞₂
          w.nnrealFinsetDef_6 ST.aux_sym_1681 (fun α => (s α).toNNReal) aux_sym_3093)) ≤ Fintype.card σ * g.β / sc.T ^ 3 := by
    intro U aux_sym_3093 hUY
    have h := h_step_3026 w sc g aux_sym_5829 S hi q J p s ST h_step_26655 hf hP hcard hs π h_step_29517 aux_sym_5293 h_step_36673 h_step_16268 U aux_sym_3093 hUY
    have e : (fun α => w.auxDef_6287 aux_sym_5829 (U α) fun o => -(π * w.algHomDef_175 aux_sym_5829 (aux_sym_3093 α) o)) =
        fun α ω => U α ω - zmodDef_268 (w.aux_decl_33 aux_sym_5829) (ST.aux_sym_2186 α) (π * aux_sym_1850 (w.aux_decl_33 aux_sym_5829) (aux_sym_3093 α ω)) :=
      funext fun α => of_galois_number_field_lem_8 w aux_sym_5829 (U α) (aux_sym_3093 α) π
    rw [e] at h
    exact h
  obtain ⟨Y₀, X'', h_step_27866, hXe, h_step_20283⟩ :=
    card_sum_le_of_dist_lem_2 ST h_step_26655 hf hP hcard hs hs₀ h_step_55897 hqz h_step_36618 hW π h_step_29517 aux_sym_5293 h_step_36673 h_step_16268 hη _ _ G hU'
  have h_step_17864 : ∀ α, sc.T ^ 50 * (Ideal.absNorm 𝔫 : ℝ) ^ ((1 : ℝ) / Fintype.card w.D) ≤ Ω α := fun α =>
    le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ aux_sym_9572 (by omega))
      (Real.rpow_nonneg (Nat.cast_nonneg _) _)) (h_step_4663 α)
  have h_step_11005 : ∀ α, (Ω α : ℝ) * sc.T ^ 50 ≤ ST.D α := by
    intro α
    have h1 := h_step_27604 α
    have h2 := ST.fld_2672 α
    have h3 : sc.T ^ (cH + 12 * cS + 316) =
        sc.T ^ (12 * cS + 265) * (sc.T ^ 50 * sc.T ^ (cH + 1)) := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    have hA : 0 < sc.T ^ (12 * cS + 265) := by positivity
    have hC : sc.T ≤ sc.T ^ (cH + 1) := le_self_pow₀ aux_sym_9572 (by omega)
    have h_step_16064 : (0 : ℝ) ≤ Ω α := Nat.cast_nonneg _
    have hB : 0 ≤ sc.T ^ 50 := by positivity
    rw [h3] at h1
    have h4 : (Ω α : ℝ) * (sc.T ^ 50 * sc.T ^ (cH + 1)) ≤ 2 * ST.D α := by
      have : sc.T ^ (12 * cS + 265) * ((Ω α : ℝ) * (sc.T ^ 50 * sc.T ^ (cH + 1))) ≤
          sc.T ^ (12 * cS + 265) * (2 * ST.D α) := by nlinarith
      exact le_of_mul_le_mul_left this hA
    have h5 : (Ω α : ℝ) * sc.T ^ 50 * 100 ≤ (Ω α : ℝ) * (sc.T ^ 50 * sc.T ^ (cH + 1)) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) hB) h_step_16064
    nlinarith
  have aux_sym_9899 := finset_card_le_of_log_lem_4 ST hc h_step_26655 hf hP hcard hs hs₀ h_step_55897 hqz h_step_36618 π h_step_29517 aux_sym_5293 h_step_36673 h_step_16268 𝔫 h_step_32601 h_step_42977 Ω h_step_12600
    h_step_17864 h_step_11005 h_step_27208 _ _ G Y₀ X'' h_step_27866 hXe
  have hnorm := finset_card_le_of_log_lem_3 ST h_step_26655 hf hP hcard hs hs₀ h_step_55897 hqz h_step_36618 𝔫 Ω h_step_12600 h_step_27208 _ _ G hU'
  refine ⟨?_, by rw [← h_step_3835]; exact hnorm.1, by rw [← h_step_3835]; exact hnorm.2⟩
  have h_step_9445 : ∀ α, (S α).aux_sym_5421 (hi α) (s α) (p.1.P : ℕ) = s α * (integralNnrealFinsetDef sc.n (S α).aux_sym_3831
      (nnrealFinsetIndicatorDef_10 g (S α) (hi α) (s α) (p.1.P : ℕ) (s α) 0) -
        integralNnrealFinsetDef_3 sc.n (nnrealFinsetIndicatorDef_10 g (S α) (hi α) (s α) (p.1.P : ℕ) (s α) 1)) := by
    intro α
    rcases hs α with h0 | ⟨h1, _⟩
    · rw [h0, zero_mul]
      unfold AuxNs38.aux_sym_5421
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [min_eq_right (mul_nonneg (Nat.cast_nonneg _) (mul_pos g.fld_2271 (Real.exp_pos _)).le)]
      ring
    · have hpos : 0 < s α := lt_of_lt_of_le (div_pos g.fld_2271 (by linarith)) h1
      exact AuxNs589.aux_lem_23968 (S α) (hi α) hpos.le (p.1.P : ℕ) hpos sc.n (hf α)
  have h_step_6692 : 0 ≤ auxDef_1282 ST := Real.sqrt_nonneg _
  have h_step_28140 : 0 ≤ ST.aux_sym_5316.τ := ST.aux_sym_5316.aux_sym_3445.le
  have h_step_26069 : 0 < (sc.T ^ 40)⁻¹ := by positivity
  have h_step_33934 : (sc.T ^ 40)⁻¹ ≤ 1 / 1000 := by
    rw [inv_le_comm₀ (by positivity) (by norm_num)]
    calc (1 / 1000 : ℝ)⁻¹ = 1000 := by norm_num
      _ ≤ sc.T ^ 2 := by nlinarith
      _ ≤ sc.T ^ 40 := pow_le_pow_right₀ aux_sym_9572 (by norm_num)
  have hΦ : auxDef_1282 ST ≤ 5 * (sc.T ^ 10)⁻¹ := by
    unfold auxDef_1282
    rw [ST.fld_1516.2.2.2.2]
    have ht := ST.τ''.2.2.1
    calc aux_sym_2300 (2 * (4 * (sc.T ^ 40)⁻¹) + 2 * ST.aux_sym_5316.τ) (2 * sc.T) ≤ aux_sym_2300 (30 * (sc.T ^ 40)⁻¹) (2 * sc.T) :=
          aux_le_lem_8037 (by positivity) (by linarith) (by linarith) (by linarith)
      _ ≤ 5 * (sc.T ^ 10)⁻¹ := aux_le_lem_1023 hT (by positivity) le_rfl
  have hF := aux_le_lem_1023 hT (by positivity : (0 : ℝ) ≤ 30 * (sc.T ^ 40)⁻¹) le_rfl
  have hF0 : 0 ≤ aux_sym_2300 (30 * (sc.T ^ 40)⁻¹) (2 * sc.T) := Real.sqrt_nonneg _
  have h_step_1806 := aux_le_lem_6357 hT g.fld_2271 (Nat.cast_nonneg _) hcard h_step_36618 s₀.2 h_step_55897 ST.e'' h_step_6692 hΦ hF0 hF
    (η := Fintype.card σ * g.β / sc.T ^ 3) rfl
  have hsum : ∑ α, ((S α).aux_sym_5421 (hi α) (s α) (p.1.P : ℕ) - g.β / (2 * sc.T)) =
      ∑ α, s α * (integralNnrealFinsetDef sc.n (S α).aux_sym_3831 (nnrealFinsetIndicatorDef_10 g (S α) (hi α) (s α) (p.1.P : ℕ) (s α) 0) -
        integralNnrealFinsetDef_3 sc.n (nnrealFinsetIndicatorDef_10 g (S α) (hi α) (s α) (p.1.P : ℕ) (s α) 1)) -
          Fintype.card σ * g.β / (2 * sc.T) := by
    rw [Finset.sum_sub_distrib]
    simp_rw [h_step_9445]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  rw [hsum]
  refine le_trans ?_ aux_sym_9899
  have key : ∀ (A B aux_sym_10280 E2 aux_sym_2639 aux_sym_6929 aux_sym_3065 R : ℝ), A - aux_sym_10280 - E2 - aux_sym_2639 ≤ B → aux_sym_10280 + E2 + aux_sym_2639 + aux_sym_6929 + aux_sym_3065 ≤ R →
      A - R ≤ B - aux_sym_6929 - aux_sym_3065 := by
    intros; linarith
  exact key _ _ _ _ _ _ _ _ h_step_20283 h_step_1806

end aux_sym_9833.Field.AuxNs305
