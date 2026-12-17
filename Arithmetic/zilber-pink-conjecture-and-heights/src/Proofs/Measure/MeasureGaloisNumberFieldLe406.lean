module
public import Proofs.Measure.MeasureGaloisNumberFieldEq164
import Proofs.Measure.MeasureGaloisNumberFieldLe360
import Proofs.Measure.MeasureIntegrableGalois3
import Proofs.Finset.LogFinsetCardNonempty2

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_9833.Field.AuxNs305.AuxNs6869.MeasureGaloisNs93
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305 aux_sym_9833.Field.AuxNs305.AuxNs6869

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {w : AuxNs1686 L} {c c₂ cF : ℕ} {sc : AuxStruct286} {g : aux_sym_6503} {σ : L ≃ₐ[ℚ] L} {κ : Type} [Fintype κ] [DecidableEq κ]
  {iA aux_sym_6470 : κ → ℕ} {S : κ → AuxNs38 g} {q : κ → ℕ} [∀ α, NeZero (q α)]
  {J : ∀ α, w.AuxNs3532 sc (q α) (fun τ' => (algHomDef_44 σ (g.aux_sym_4361 (iA α) (aux_sym_6470 α)) (S α) τ').aux_sym_3831)}
  {Θ : κ → Type} [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)] {X : ∀ α, aux_sym_1797 → aux_sym_8728 w.D (q α)}
  {V : ∀ α, aux_sym_1797 → Θ α} {Ps : Finset (aux_sym_360 L)}

open Classical in
theorem aux_sym_6813 : ∀ c₂ cF : ℕ, 10 ≤ c₂ → ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (w : AuxNs1686 L) (sc : AuxStruct286) (g : aux_sym_6503) (σ : L ≃ₐ[ℚ] L) (κ : Type) [Fintype κ] [DecidableEq κ]
      (iA aux_sym_6470 : κ → ℕ) (S : κ → AuxNs38 g) (q : κ → ℕ) [∀ α, NeZero (q α)]
      (J : ∀ α, w.AuxNs3532 sc (q α) (fun τ' => (algHomDef_44 σ (g.aux_sym_4361 (iA α) (aux_sym_6470 α)) (S α) τ').aux_sym_3831))
      (Θ : κ → Type) [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)] [∀ α, Nonempty (Θ α)]
      (X : ∀ α, aux_sym_1797 → aux_sym_8728 w.D (q α)) (V : ∀ α, aux_sym_1797 → Θ α) (Ps : Finset (aux_sym_360 L)) (s : κ → aux_sym_360 L → ℝ),
      AuxNs4173 w c sc g σ iA aux_sym_6470 S q X V Ps s →
    ∀ U : AlgHomFinsetStruct w c c₂ cF sc g σ iA aux_sym_6470 S q J X V Ps, letI := U.lv.h_step_30265; ∀ p (hp : p ∈ Ps),
      sc.T * √(2 * ((sc.n + 1) * Fintype.card κ * (sc.T ^ 30)⁻¹ +
          2 * Fintype.card κ * (4 * U.sc₂.T ^ (-9 : ℤ)) * aux_sym_2804 (w.auxDef_6224 p (U.lv.Λ.aux_sym_283 U.lv.aux_sym_1614))) +
          U.sc₂.T ^ (-10 : ℤ)) + U.sc₂.T ^ (-10 : ℤ) + Fintype.card κ * U.sc₂.T ^ (-4 : ℤ) ≤
        sc.T ^ (-10 : ℤ) := by
  intro c₂ cF hc₂
  obtain ⟨c₀, hc₀⟩ := alg_hom_finset_le_lem (L := L) c₂ cF hc₂
  refine ⟨c₀, fun c hc w sc g σ κ _ _ iA aux_sym_6470 S q _ J Θ _ _ _ X V Ps s H U p hp => ?_⟩
  letI := U.lv.h_step_30265
  have hN2 := hc₀ c hc w sc g σ κ iA aux_sym_6470 S q J Θ X V Ps s H U
  have aux_sym_10464 : U.sc₂.T = sc.T ^ 30 := U.inner.1.2.2.2.2
  set T := sc.T with h_step_53689
  set N := aux_sym_2804 (w.auxDef_6224 p (U.lv.Λ.aux_sym_283 U.lv.aux_sym_1614)) with h_step_50861
  set k : ℝ := (Fintype.card κ : ℝ) with h_step_4589
  have h_step_49552 : (100 : ℝ) ≤ T := sc.aux_sym_5686
  have aux_sym_4786 : 0 < T := by linarith
  have hk : k ≤ T := H.card
  have aux_sym_6142 : 0 ≤ k := by positivity
  have hn : (sc.n : ℝ) ≤ T := sc.aux_le_lem_10431
  have aux_sym_1930 : (0 : ℝ) ≤ sc.n := by positivity
  have hNe : N = aux_sym_2804 (U.lv.Λ.aux_sym_283 U.lv.aux_sym_1614) := (aux_sym_9833.Field.AuxStruct6.aux_eq_lem_3563 (h := w.toAuxStruct6) p _).2
  have aux_sym_6804 : 0 ≤ N := by rw [hNe]; exact dist_nonneg
  have hN : N ≤ T ^ 3 := by
    rw [hNe]
    have h0 : 0 ≤ aux_sym_2804 (U.lv.Λ.aux_sym_283 U.lv.aux_sym_1614) := dist_nonneg
    by_contra hlt
    push_neg at hlt
    have : (T ^ 3) ^ 2 < aux_sym_2804 (U.lv.Λ.aux_sym_283 U.lv.aux_sym_1614) ^ 2 := by
      have h3 : 0 ≤ T ^ 3 := by positivity
      nlinarith
    have aux_sym_10106 : (T ^ 3) ^ 2 = T ^ 6 := by ring
    linarith
  set a : ℝ := T⁻¹ with h_step_39045
  have ha0 : 0 < a := inv_pos.mpr aux_sym_4786
  have h_step_31216 : T * a = 1 := mul_inv_cancel₀ aux_sym_4786.ne'
  have aux_sym_4153 : a ≤ 1 / 100 := by
    rw [h_step_39045, one_div]; exact inv_anti₀ (by norm_num) h_step_49552
  have h_step_24842 : a ≤ 1 := by linarith
  have hz : ∀ m : ℕ, (T ^ 30) ^ (-(m : ℤ)) = a ^ (30 * m) := by
    intro m
    rw [zpow_neg, zpow_natCast, ← pow_mul, h_step_39045, inv_pow]
  have aux_sym_1340 : U.sc₂.T ^ (-9 : ℤ) = a ^ 270 := by rw [aux_sym_10464]; exact hz 9
  have aux_sym_10327 : U.sc₂.T ^ (-10 : ℤ) = a ^ 300 := by rw [aux_sym_10464]; exact hz 10
  have aux_sym_755 : U.sc₂.T ^ (-4 : ℤ) = a ^ 120 := by rw [aux_sym_10464]; exact hz 4
  have h_step_13922 : (T ^ 30)⁻¹ = a ^ 30 := by rw [h_step_39045, inv_pow]
  have aux_sym_3783 : T ^ (-10 : ℤ) = a ^ 10 := by
    rw [show (-10 : ℤ) = -((10 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast, h_step_39045, inv_pow]
  rw [aux_sym_1340, aux_sym_10327, aux_sym_755, h_step_13922, aux_sym_3783]
  have hle : ∀ i j : ℕ, i ≤ j → a ^ j ≤ a ^ i := fun i j hij => pow_le_pow_of_le_one ha0.le h_step_24842 hij
  have h1 : ((sc.n : ℝ) + 1) * k * a ^ 30 ≤ 2 * a ^ 28 := by
    calc ((sc.n : ℝ) + 1) * k * a ^ 30 ≤ (2 * T) * T * a ^ 30 := by
          gcongr
          linarith
      _ = 2 * (T * a) ^ 2 * a ^ 28 := by ring
      _ = 2 * a ^ 28 := by rw [h_step_31216]; ring
  have h2 : 2 * k * (4 * a ^ 270) * N ≤ a ^ 28 := by
    calc 2 * k * (4 * a ^ 270) * N ≤ 2 * T * (4 * a ^ 270) * T ^ 3 := by gcongr
      _ = 8 * (T * a) ^ 4 * (a ^ 28 * a ^ 238) := by ring
      _ ≤ 8 * 1 * (a ^ 28 * a ^ 1) := by
          rw [h_step_31216, one_pow]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hle 1 238 (by norm_num)) (by positivity))
            (by norm_num)
      _ ≤ a ^ 28 := by
          have : 0 ≤ a ^ 28 := by positivity
          rw [pow_one]; nlinarith
  have h3 : a ^ 300 ≤ a ^ 28 := hle 28 300 (by norm_num)
  have hA : 2 * (((sc.n : ℝ) + 1) * k * a ^ 30 + 2 * k * (4 * a ^ 270) * N) + a ^ 300 ≤ (3 * a ^ 14) ^ 2 := by
    have : (3 * a ^ 14) ^ 2 = 9 * a ^ 28 := by ring
    have : 0 ≤ a ^ 28 := by positivity
    nlinarith
  have hS : √(2 * (((sc.n : ℝ) + 1) * k * a ^ 30 + 2 * k * (4 * a ^ 270) * N) + a ^ 300) ≤ 3 * a ^ 14 :=
    (Real.sqrt_le_sqrt hA).trans_eq (Real.sqrt_sq (by positivity))
  have hTS : T * √(2 * (((sc.n : ℝ) + 1) * k * a ^ 30 + 2 * k * (4 * a ^ 270) * N) + a ^ 300) ≤ 3 * a ^ 13 := by
    calc _ ≤ T * (3 * a ^ 14) := by gcongr
      _ = 3 * (T * a) * a ^ 13 := by ring
      _ = 3 * a ^ 13 := by rw [h_step_31216]; ring
  have h4 : a ^ 300 ≤ a ^ 13 := hle 13 300 (by norm_num)
  have h5 : k * a ^ 120 ≤ a ^ 13 := by
    calc k * a ^ 120 ≤ T * a ^ 120 := by gcongr
      _ = (T * a) * a ^ 119 := by ring
      _ = a ^ 119 := by rw [h_step_31216]; ring
      _ ≤ a ^ 13 := hle 13 119 (by norm_num)
  have aux_sym_10106 : 5 * a ^ 13 ≤ a ^ 10 := by
    have e : a ^ 13 = a ^ 10 * a ^ 3 := by ring
    have : a ^ 3 ≤ a ^ 1 := hle 1 3 (by norm_num)
    have : 0 ≤ a ^ 10 := by positivity
    rw [e, pow_one] at *
    nlinarith
  linarith

end aux_sym_9833.Field.AuxNs305.AuxNs6869.MeasureGaloisNs93
