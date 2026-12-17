module
public import Proofs.Measure.MeasureGaloisNumberField343
public import Proofs.Measure.MeasureGaloisNumberField273
public import Proofs.Measure.MeasureGaloisNumberFieldDefs12
public import Proofs.Measure.MeasureIntegralGalois4
public import Proofs.Measure.MeasurableExpNnreal2
public import Proofs.Finset.LogFinsetCardNonempty2
public import Proofs.Galois.GaloisNumberFieldAlgHom42
public import Proofs.Galois.GaloisNumberFieldLe2
public import Proofs.Galois.GaloisNumberFieldFinrankLe15
public import Proofs.Measure.MeasureGaloisNumberFieldLe372
public import Proofs.Measure.MeasureGaloisNumberFieldLe411
public import Proofs.Galois.GaloisNumberFieldDistEq16
public import Proofs.Galois.GaloisNumberFieldNnreal16

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace aux_sym_9833.Field.AuxNs305
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833.Field


theorem AuxNs3303.log_le_lem_435 {s₀ : AuxStruct286} {g : aux_sym_6503} {c₁ : ℕ} (hc₁ : 100 ≤ c₁) (hr : AuxNs1240 c₁ s₀ g) :
    Real.log (g.β * s₀.G) ≤ s₀.T := by
  have hT : (100 : ℝ) ≤ s₀.T := s₀.aux_sym_5686
  have h_step_41509 : 0 < s₀.G := by linarith [s₀.aux_sym_10381]
  have h_step_45916 : 0 < g.β := g.fld_2271
  have hΛ : (g.β * s₀.T) ^ c₁ ≤ s₀.Y ^ 2 := hr.2.2.2.2.2.1.trans s₀.aux_le_lem_5138
  have h_step_33655 : 0 < s₀.Y := by linarith [s₀.aux_le_lem_6323]
  have h1 := Real.log_le_log (pow_pos (mul_pos h_step_45916 (by linarith)) c₁) hΛ
  rw [Real.log_pow, Real.log_pow, Real.log_mul h_step_45916.ne' (by linarith)] at h1
  push_cast at h1
  have h_step_8625 : 0 ≤ Real.log s₀.T := Real.log_nonneg (by linarith)
  have hY := s₀.log_le_lem_36
  have hc : (100 : ℝ) ≤ c₁ := by exact_mod_cast hc₁
  have h_step_23409 := s₀.log_le_lem_92
  rw [Real.log_div h_step_41509.ne' s₀.aux_sym_1729.ne'] at h_step_23409
  have he1 : s₀.e ≤ 1 := le_trans s₀.aux_sym_2272 (by rw [div_le_one (by linarith)]; linarith)
  have he : Real.log s₀.e ≤ 0 := Real.log_nonpos s₀.aux_sym_1729.le he1
  rw [Real.log_mul h_step_45916.ne' h_step_41509.ne']
  have h_step_14040 : 0 ≤ (c₁ : ℝ) * Real.log s₀.T := mul_nonneg (by positivity) h_step_8625
  have h_step_18580 : 100 * Real.log g.β ≤ 2 * s₀.T := by
    rcases le_or_gt 0 (Real.log g.β) with hb | hb
    · nlinarith [mul_le_mul_of_nonneg_right hc hb]
    · linarith
  linarith

theorem exp_card_eq_zero_lem (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (hH : expNnrealDef_4 L)
    (hC : distLogSqrtDef_2 L) (hR : zmodDistExpDef L) (h_step_17198 : galoisNumberFieldAlgHomDef_7 L) :
    ∃ c : ℕ, ∀ (w : AuxNs1686 L) (sc sc₁ : AuxStruct286) (g : aux_sym_6503),
      sc₁.n = 1 → sc₁.ω = sc.ω → sc₁.T = sc.T → sc₁.e = sc.e → sc₁.τ = sc.τ → sc₁.G = sc.G →
      sc₁.lo = sc.lo → sc₁.Y = sc.Y → w.AuxNs3444 c sc g → sc.T⁻¹ ≤ g.η →
    ∀ (σ : L ≃ₐ[ℚ] L) (q₀ : Nat.Primes) (p₀ : aux_sym_360 L), p₀.1.P = q₀ → (q₀ : ℕ) ∈ primeDef_167 L →
      (q₀ : ℝ) ≤ sc.T →
    ∀ (κ : Type) [Fintype κ] [DecidableEq κ], (Fintype.card κ : ℝ) ≤ sc.T →
    ∀ (Lp : ℕ) (aux_sym_8806 : κ → AuxStruct14 g Lp) (iA aux_sym_6470 : κ → ℕ), g.K ≤ 2 * Lp →
      Real.exp (Lp * g.η) ≤ q₀ * (1 - 1 / sc.T) →
      (∀ α, Lp ≤ iA α ∧ iA α ≤ aux_sym_6470 α ∧ aux_sym_6470 α ≤ g.K) →
      (∀ α i, iA α ≤ i → i < aux_sym_6470 α → (aux_sym_8806 α).aux_sym_8806 i = 1) → (∀ α i, aux_sym_6470 α ≤ i → (aux_sym_8806 α).aux_sym_8806 i = 0) →
      (∀ α, (aux_sym_8806 α).n ≤ sc.n) →
    let d : ℝ := Fintype.card w.D
    let hi : κ → ℝ := fun α => g.β * Real.exp (iA α * g.η)
    let top : κ → ℝ := fun α => g.β * Real.exp (aux_sym_6470 α * g.η)
    ∀ (Qs : Finset Nat.Primes),
      (∀ Q ∈ Qs, aux_sym_8606 L Q ∧ Q ≠ q₀ ∧ (Q : ℝ) ≤ sc.T ∧ ∀ α, 3 * top α ≤ Q * hi α) →
    let N₀ : ℕ := ∏ Q ∈ Qs, (Q : ℕ)
    ∀ (u v' : κ → ℕ) (v₁ : ℕ) (aux_sym_3147 : κ → ℕ) [∀ α, NeZero (aux_sym_3147 α)] (aux_sym_9753 : ℕ) [NeZero aux_sym_9753] (z : ℝ),
      (∀ α, aux_sym_3147 α = w.m0 * N₀ * u α * v₁) → (∀ α, aux_sym_9753 = aux_sym_3147 α * v' α) →
      (∀ α, sc.T ^ c * (q₀ : ℝ) ^ ((((aux_sym_8806 α).n : ℝ) + 1) / d) ≤ u α) → sc.T ^ c ≤ (v₁ : ℝ) →
      sc.Y ^ sc.n * (g.β * sc.T) ^ (c * (sc.n + 2)) ≤ N₀ →
      d * Real.log aux_sym_9753 ≤ z → z ≤ sc.T →
    ∀ (aux_sym_4873 : ∀ α, w.AuxNs3805 sc₁ 1 (aux_sym_3147 α) (g.nnrealFinsetIndicatorDef_9 (iA α) (aux_sym_6470 α)))
      (JB : ∀ α, w.AuxNs3805 sc σ aux_sym_9753 ((aux_sym_8806 α).nnrealFinsetIndicatorDef (iA α))) (R aux_sym_2868 aux_sym_2374 ε : ℝ),
      w.AuxNs5885 aux_sym_4873 R aux_sym_2868 ε → w.AuxNs5885 JB R aux_sym_2374 ε → 1 ≤ R → R ^ c ≤ g.β → aux_sym_2868 ≤ sc.G → aux_sym_2374 ≤ sc.G →
      0 ≤ ε → ε ≤ 1 →
    ∀ (Ps : Finset (aux_sym_360 L)),
      (∀ p ∈ Ps, (∀ x : 𝓞 L, p.1.ι (σ • x) = p.1.ι x ^ (p.1.P : ℕ)) ∧ w.aux_sym_9065 < (p.1.P : ℕ) ∧
        ((p.1.P : ℕ) : ℝ) ^ Fintype.card w.D ≤ sc.T ∧ (∀ α, 16 * top α ≤ (p.1.P : ℕ) * hi α) ∧
        p.1.P ∉ Qs) →
    ∀ (s : κ → aux_sym_360 L → ℝ) (aux_sym_3442 : aux_sym_360 L → ℝ),
      (∀ α p, s α p = 0 ∨ g.β / sc.T ≤ s α p ∧ s α p ≤ g.β * sc.T) → (∀ α p, s α p ≤ aux_sym_3442 p) →
      (∀ p, 0 ≤ aux_sym_3442 p) →
    ∀ a₂ : ℝ, g.β / sc.T ≤ a₂ → a₂ ≤ g.β * sc.T → (∀ α, top α ≤ a₂) →
      ∑ p ∈ Ps, w.logCardDef_9 p * ∑ α,
          ((g.aux_sym_4361 (iA α) (aux_sym_6470 α)).aux_sym_5421 (top α) (s α p) p.1.P +
            ((aux_sym_8806 α).auxDef_13255 (iA α)).aux_sym_5421 (hi α) (s α p) p.1.P - s α p * Real.log (p.1.P : ℕ)) ≤
        aux_sym_2868 + aux_sym_2374 - (1 - g.η) * Real.log N₀ * ∑ α, (top α - hi α) +
          ∑ p ∈ Ps, w.logCardDef_9 p * ∑ α, (3 * g.β / sc.T + 10 ^ 4 * w.aux_sym_9065 ^ 2 * ε * aux_sym_3442 p * Real.sqrt z +
            3 * g.η * s α p + c * sc.n * Real.log (g.β * sc.T) * hi α / (p.1.P : ℕ)) +
          Fintype.card κ * (10 ^ 4 * w.aux_sym_9065 ^ 2 * ε * a₂ * Real.sqrt z * Real.log N₀ + a₂ + 10 * g.β) := by
  classical
  obtain ⟨aux_sym_6769, h_step_23767⟩ := aux_sym_7425.aux_le_lem_9062 hC
  obtain ⟨cG, h_step_45988⟩ := aux_sym_7425.dist_exp_eq_zero_lem hH hR h_step_17198
  obtain ⟨c₁, h_step_34596, h_step_30337, hc₁⟩ : ∃ c₁ : ℕ, aux_sym_6769 ≤ c₁ ∧ cG ≤ c₁ ∧ 100 ≤ c₁ :=
    ⟨aux_sym_6769 + cG + 100, by omega, by omega, by omega⟩
  obtain ⟨k, hk⟩ : ∃ k : ℕ, k = 20 * c₁ + 2 := ⟨_, rfl⟩
  obtain ⟨c', hI'⟩ := le_of_galois_number_field_lem L c₁ 20 (by omega) (by norm_num)
  obtain ⟨c'', h_step_53395⟩ := le_of_galois_number_field_lem L c₁ k (by omega) (by omega)
  obtain ⟨A, hA⟩ : ∃ A : ℕ, A = 1000 * (aux_sym_6769 + 2) * (k + 2) * (c₁ + 2) := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : ℕ, B = k * c₁ := ⟨_, rfl⟩
  refine ⟨c' + c'' + A + B + 20 * c₁ + 2, ?_⟩
  intro w sc sc₁ g h1 hω hT he hτ hG hlo hY h_step_5876 hη σ q₀ p₀ hp₀ h_step_11244 hq₀ κ _ _ hκ Lp aux_sym_8806 iA aux_sym_6470 hK h_step_12244 h_step_2835
    h_step_51384 h_step_39667 h_step_27759 d hi top Qs hQs N₀ u v' v₁ aux_sym_3147 _ aux_sym_9753 _ z h_step_290 h_step_40234 hu hv₁ hN₀ hz h_step_36618 aux_sym_4873 JB R aux_sym_2868 aux_sym_2374 ε h_step_13420 h_step_55255
    hR1 h_step_28626 hDA h_step_35767 hε0 aux_sym_3785 Ps hPs s aux_sym_3442 hs h_step_10875 h_step_15372 a₂ ha₂ h_step_33355 htop
  have h_step_54585 : 1000 * (aux_sym_6769 + 2) * (k + 2) * (c₁ + 2) ≤ c' + c'' + A + B + 20 * c₁ + 2 := by rw [← hA]; omega
  have h_step_30259 : k * c₁ + 1 ≤ c' + c'' + A + B + 20 * c₁ + 2 := by rw [← hB]; omega
  obtain ⟨sc', h_step_715⟩ := hI' w sc g (AuxNs1686.AuxNs3444.mono w (by omega) h_step_5876)
  obtain ⟨aux_sym_5316, h_step_40944⟩ := h_step_53395 w sc g (AuxNs1686.AuxNs3444.mono w (by omega) h_step_5876)
  have aux_sym_3753 : ∀ s₀ : AuxStruct286, Real.log s₀.Y ≤ s₀.T := fun s₀ => by
    have h0 := s₀.log_fld_46
    have hn : (1 : ℝ) ≤ s₀.n := by exact_mod_cast s₀.aux_sym_1418
    have h_step_33655 : 0 ≤ Real.log s₀.Y := Real.log_nonneg (by linarith [s₀.aux_le_lem_6323])
    have h2 := mul_le_mul_of_nonneg_right hn h_step_33655
    linarith
  let aux_sym_1257 : AuxStruct286 := { sc' with n := 1, aux_sym_1418 := le_rfl, log_fld_46 := by simpa using aux_sym_3753 sc' }
  let aux_sym_10786 : AuxStruct286 := { aux_sym_5316 with n := 1, aux_sym_1418 := le_rfl, log_fld_46 := by simpa using aux_sym_3753 aux_sym_5316 }
  have h_step_44204 : (1 : ℝ) ≤ sc'.T := by linarith [sc'.aux_sym_5686]
  have hN1 : (1 : ℝ) ≤ sc'.T ^ c₁ := one_le_pow₀ h_step_44204
  let D : aux_sym_7425 w (c' + c'' + A + B + 20 * c₁ + 2) c₁ k κ aux_sym_3147 aux_sym_9753 :=
    { sc := sc, sc₁ := sc₁, g := g, n₁ := h1, ω₁ := hω, T₁ := hT, e₁ := he, τ₁ := hτ, G₁ := hG, lo₁ := hlo,
      Y₁ := hY, aux_sym_7415 := h_step_5876, fld_2507 := hη, σ := σ, q₀ := q₀, p₀ := p₀, fld_739 := hp₀, fld_364 := h_step_11244,
      fld_2985 := hq₀, card_le := hκ, Lp := Lp, aux_sym_8806 := aux_sym_8806, iA := iA, aux_sym_6470 := aux_sym_6470, aux_sym_8480 := hK, exp_fld_15 := h_step_12244,
      tiles := h_step_2835, fld_478 := h_step_51384, fld_1446 := h_step_39667, fld_350 := h_step_27759, Qs := Qs, fld_1685 := hQs, u := u, v' := v',
      v₁ := v₁, z := z, fld_1219 := h_step_290, fld_713 := h_step_40234, fld_2973 := hu, fld_1641 := hv₁, fld_2682 := hN₀, log_card_fld_2 := hz,
      aux_sym_7790 := h_step_36618, aux_sym_4873 := aux_sym_4873, JB := JB, R := R, aux_sym_2868 := aux_sym_2868, aux_sym_2374 := aux_sym_2374, ε := ε, fld_2269 := h_step_13420, fld_2788 := h_step_55255,
      fld_1170 := hR1, fld_1215 := h_step_28626, fld_2223 := hDA, fld_1637 := h_step_35767, fld_412 := hε0, aux_sym_4997 := aux_sym_3785, Ps := Ps,
      fld_2683 := hPs, s := s, aux_sym_3442 := aux_sym_3442, aux_sym_2501 := hs, aux_sym_842 := h_step_10875, fld_1562 := h_step_15372, a₂ := a₂,
      fld_720 := ha₂, fld_1901 := h_step_33355, exp_fld_2 := htop, sc' := sc', aux_sym_1257 := aux_sym_1257, aux_sym_5316 := aux_sym_5316, aux_sym_10786 := aux_sym_10786,
      inner' := h_step_715, fld_2165 := h_step_40944, n₁' := rfl, ω₁' := rfl, T₁' := rfl, e₁' := rfl, τ₁' := rfl,
      aux_sym_3778 := rfl, fld_640 := rfl, Y₁' := rfl, fld_873 := rfl, fld_367 := rfl, fld_1499 := rfl, fld_2801 := rfl, fld_2200 := rfl,
      fld_2457 := rfl, fld_273 := rfl, fld_36 := rfl, N := ⌈sc'.T ^ c₁⌉₊,
      aux_sym_2120 := Nat.ceil_pos.mpr (by linarith), aux_sym_3267 := Nat.le_ceil _,
      aux_sym_9794 := (Nat.ceil_lt_add_one (by linarith)).le }
  obtain ⟨E, -, -, hE, -⟩ := aux_sym_4249.aux_sym_1256.aux_lem_31689 (κ × Fin D.N → aux_sym_8728 w.D aux_sym_9753) ∅
  let X : κ × Fin D.N → aux_sym_1797 → aux_sym_8728 w.D aux_sym_9753 := fun i o => E o i
  have hX : AuxNs2909 fun o i => X i o := hE
  obtain ⟨aux_sym_10926, aux_sym_2552, hyA, h_step_8017, h_step_43301, h_step_17361, h_step_33835, h_step_6070⟩ := h_step_23767 D h_step_34596 (by omega) X hX
  obtain ⟨ŷ, aux_sym_4990, aux_sym_2771, _, Z, aux_sym_5944, h_step_6541, h_step_15099, h_step_21243, h_step_35869, hS1, hS2, aux_sym_6639, h_step_49188, hcap, hip, h_step_14260⟩ :=
    h_step_45988 D h_step_30337 (by omega) h_step_30259 X hX
  obtain ⟨B₁, B₂, h_step_47988, hB₁, h_step_11226, hB₂, hΦ₁, hΦ₂, h_step_11503⟩ := AuxNs3303.aux_lem_14989 D hc₁ (by omega) hX
  have h_step_7056 : (1 : ℝ) ≤ D.aux_sym_5316.T := by linarith [D.aux_sym_5316.aux_sym_5686]
  have h_step_18879 : 1 ≤ w.aux_sym_9065 := by
    obtain ⟨-, -, m₀, -, -, hm0, aux_sym_2239, -⟩ := h_step_5876.2.2.1
    have : (1 : ℝ) ≤ m₀ := by exact_mod_cast hm0
    linarith
  have h_step_7596 : (1 : ℝ) ≤ D.sc'.T := h_step_44204
  have aux_sym_3331 : (1 : ℝ) ≤ D.N := by exact_mod_cast D.aux_sym_2120
  set R₁ : ℝ := (D.N * D.R * D.sc'.T) ^ aux_sym_6769 with hR₁
  have h_step_43757 : 1 ≤ R₁ :=
    one_le_pow₀ (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le aux_sym_3331 D.fld_1170) h_step_7596)
  set aux_sym_5292 : ℝ := max R₁ (D.aux_sym_5316.T ^ (c₁ + 110)) with hRs
  set AuxStruct50 : ℝ := max (max (D.N * D.aux_sym_2868 + R₁) (D.N * D.aux_sym_2374 + R₁)) (D.g.β * D.aux_sym_5316.T ^ c₁) with h_step_1429
  have h_step_22812 : 0 ≤ D.aux_sym_2868 := AuxNs5885.aux_sym_189 w D.fld_2269
  have h_step_7026 : 0 ≤ D.aux_sym_2374 := AuxNs5885.aux_sym_189 w D.fld_2788
  have h_step_49307 : 1 ≤ aux_sym_5292 := le_max_of_le_left h_step_43757
  have h_step_17555 : ∀ j : ℕ, 0 ≤ D.aux_sym_5316.T ^ j := fun j => pow_nonneg (by linarith) j
  have h_step_45916 : 0 ≤ D.g.β := D.g.fld_2271.le
  have h_step_55384 : aux_sym_5292 ≤ R₁ + D.aux_sym_5316.T ^ (c₁ + 110) :=
    max_le (le_add_of_nonneg_right (h_step_17555 _)) (le_add_of_nonneg_left (by linarith))
  have h_step_27672 : 0 ≤ AuxStruct50 := le_max_of_le_right (mul_nonneg h_step_45916 (h_step_17555 _))
  have h_step_24590 : AuxStruct50 ≤ D.N * D.sc.G + R₁ + D.g.β * D.aux_sym_5316.T ^ c₁ := by
    have hA' := mul_le_mul_of_nonneg_left D.fld_2223 (Nat.cast_nonneg D.N)
    have hB' := mul_le_mul_of_nonneg_left D.fld_1637 (Nat.cast_nonneg D.N)
    have h_step_45884 := mul_nonneg h_step_45916 (h_step_17555 c₁)
    have h_step_41509 : 0 ≤ (D.N : ℝ) * D.sc.G := mul_nonneg (Nat.cast_nonneg _) (by linarith [D.sc.aux_sym_5686, D.sc.aux_sym_10381])
    refine max_le (max_le ?_ ?_) ?_ <;> linarith
  have h_step_15936 : ∀ {x : w.W.M.F} {R₀ B₀ e R₂ B₃ : ℝ}, w.aux_sym_49 x R₀ B₀ e → R₀ ≤ R₂ → B₀ ≤ B₃ →
      w.aux_sym_49 x R₂ B₃ e := fun ⟨y, hy, hd⟩ hR hB => ⟨y, hy.mono hR hB, hd⟩
  have hδ : (0 : ℝ) < (D.aux_sym_5316.T ^ 20)⁻¹ := inv_pos.mpr (pow_pos (by linarith) _)
  have hδ1 : (D.aux_sym_5316.T ^ 20)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ h_step_7056)
  have hρ : (0 : ℝ) < (⌈D.aux_sym_5316.T ^ 10⌉₊ : ℝ) := Nat.cast_pos.mpr (Nat.ceil_pos.mpr (pow_pos (by linarith) _))
  have h_step_46413 : 0 ≤ Real.log (100 * aux_sym_5292 / (D.aux_sym_5316.T ^ 20)⁻¹) := by
    apply Real.log_nonneg
    rw [div_inv_eq_mul]
    exact one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ h_step_7056)
  have h_step_43594 : D.aux_sym_5316.T ^ (c₁ + 110) ≤ 22 * aux_sym_5292 + 56 := by
    have := le_max_right R₁ (D.aux_sym_5316.T ^ (c₁ + 110)); linarith
  have h_step_8194 : D.aux_sym_5316.T ^ cG ≤ D.aux_sym_5316.T ^ (c₁ + 110) := pow_le_pow_right₀ h_step_7056 (by omega)
  have h_step_34363 : ∃ S₁ : w.W.M.F, w.IsRat S₁ (22 * aux_sym_5292 + 56)
      (2 * AuxStruct50 + 2 * B₁ + 100 * w.aux_sym_9065 * aux_sym_5292 * Real.log (100 * aux_sym_5292 / (D.aux_sym_5316.T ^ 20)⁻¹)) ∧
      auxDef_10762 S₁ ∧ dist S₁ aux_sym_4990 ≤ (D.aux_sym_5316.T ^ 20)⁻¹ := by
    obtain ⟨S₁, hS₁, h_step_17771⟩ := h_step_49188
    refine ⟨S₁, hS₁.mono (by linarith) ?_, Ext.AuxNs1526.aux_sym_6757 hS₁.fin, h_step_17771⟩
    have h1 : D.g.β * D.aux_sym_5316.T ^ cG ≤ AuxStruct50 :=
      le_max_of_le_right (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h_step_7056 h_step_30337) h_step_45916)
    have h2 : 0 ≤ 100 * (w.aux_sym_9065 : ℝ) * aux_sym_5292 * Real.log (100 * aux_sym_5292 / (D.aux_sym_5316.T ^ 20)⁻¹) :=
      mul_nonneg (mul_nonneg (by linarith) (by linarith)) h_step_46413
    linarith
  have hFa : ∃ f : w.W.M.F, w.IsRat f (22 * aux_sym_5292 + 56) B₂ ∧ auxDef_10762 f ∧
      dist f ((⌈D.aux_sym_5316.T ^ 10⌉₊ : ℝ).toNNReal • D.aux_sym_3981 X) ≤ (D.aux_sym_5316.T ^ 20)⁻¹ := by
    obtain ⟨f, hf, aux_sym_7270⟩ := h_step_11503
    exact ⟨f, hf.mono h_step_43594 le_rfl, Ext.AuxNs1526.aux_sym_6757 hf.fin, aux_sym_7270⟩
  have h_step_44414 : w.aux_sym_7532 (D.ν X) aux_sym_10926 ≤ D.N * (D.aux_sym_2868 - ∑ p ∈ D.Ps ∪ D.P₂, w.logCardDef_9 p * ∑ α,
      ((D.g.aux_sym_4361 (D.iA α) (D.aux_sym_6470 α)).aux_sym_5421 (D.g.β * Real.exp (D.aux_sym_6470 α * D.g.η)) (D.aux_sym_4639 α p) (p.1.P : ℕ) -
        (D.g.β / D.sc'.T + 400 * w.aux_sym_9065 * D.ε * D.auxDef_821 p * Real.sqrt D.z))) +
      (D.N * D.R * D.sc'.T * Real.log (D.g.β * D.sc'.G)) ^ aux_sym_6769 := by simpa only [sub_sub] using h_step_43301
  have h_step_10717 : w.aux_sym_7532 (D.ν X) aux_sym_2552 ≤ D.N * (D.aux_sym_2374 - ∑ p ∈ D.Ps ∪ D.P₂, w.logCardDef_9 p * ∑ α,
      (((D.aux_sym_8806 α).auxDef_13255 (D.iA α)).aux_sym_5421 (D.g.β * Real.exp (D.iA α * D.g.η)) (D.aux_sym_4639 α p) (p.1.P : ℕ) -
        (D.g.β / D.sc'.T + 400 * w.aux_sym_9065 * D.ε * D.auxDef_821 p * Real.sqrt D.z))) +
      (D.N * D.R * D.sc'.T * Real.log (D.g.β * D.sc'.G)) ^ aux_sym_6769 := by simpa only [sub_sub] using h_step_6070
  have h_step_12700 : 0 ≤ 4 * (w.aux_sym_9065 : ℝ) * (D.ε + 1 / D.sc'.T) * Real.sqrt (Fintype.card κ * D.N) :=
    mul_nonneg (mul_nonneg (by positivity) (add_nonneg D.fld_412 (one_div_nonneg.mpr (by linarith))))
      (Real.sqrt_nonneg _)
  have h_step_8988 : 0 ≤ (D.aux_sym_5316.T ^ 5)⁻¹ * Real.sqrt (Fintype.card κ * D.N) :=
    mul_nonneg (inv_nonneg.mpr (h_step_17555 5)) (Real.sqrt_nonneg _)
  have h_step_20626 := D.of_dist_exp_lem hX (hyA.mono (le_max_left _ _) (le_max_of_le_left (le_max_left _ _)))
    (h_step_17361.mono (le_max_left _ _) (le_max_of_le_left (le_max_right _ _))) h_step_44414 h_step_10717 h_step_8017 h_step_33835
    (h_step_15936 hΦ₁ (le_max_right _ _) le_rfl) (h_step_15936 hΦ₂ (le_max_right _ _) le_rfl) aux_sym_5944 ⟨h_step_6541, h_step_15099, h_step_21243⟩ h_step_35869
    ⟨hS1, hS2, aux_sym_6639⟩ h_step_34363 hFa hcap hip h_step_14260 h_step_49307 h_step_27672 h_step_47988 h_step_11226 hδ hδ1 hδ hδ1 hρ h_step_12700 h_step_8988
  have hG' : Real.log (D.g.β * D.sc'.G) ≤ D.sc'.T := AuxNs3303.log_le_lem_435 hc₁ h_step_715.2.2.2.2.2.2.2.2.2.2.2.2.1
  exact D.of_exp_log_lem_3 (aux_sym_8248 := w.distSumDef (D.ν X)) h_step_34596 (by omega) h_step_54585 rfl rfl (Nat.le_ceil _) h_step_47988 hB₁ h_step_11226 hB₂
    h_step_8988 le_rfl (aux_sym_9833.Field.AuxNs305.aux_le_lem_9430 _) (D.sqrt_card_le_lem_5 hX) hG' (fun p hp α => D.exp_le_lem_51 hp α)
    D.log_sum_eq_lem_11 D.aux_lem_27319 hc₁ h_step_49307 h_step_55384 h_step_27672 h_step_24590 h_step_20626

end aux_sym_9833.Field.AuxNs305
