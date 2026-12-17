module
public import Proofs.Measure.MeasureGaloisNumberField364
public import Proofs.Measure.MeasurableMeasureNnrealLe3

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace aux_sym_9833.Field.AuxNs305
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

private theorem aux_lem_23443 (w : AuxNs1686 L) (ω : AuxNs26) {S : ℝ} (hS : 0 ≤ S) (n : ℕ) (V : Fin 2 → aux_sym_1797 → 𝓞 L) :
    w.AuxNs3528 ω S n 0 V 0 0 := by
  refine ⟨0, fun _ => 0, (Ext.IsRat.aux_sym_256).mono (pow_nonneg hS 3) le_rfl, fun _ => le_rfl, by simp, ?_⟩
  intro P hP E hE
  have h7 : 7 ≤ (P : ℕ) := ω.aux_sym_9979 P hP
  have hz : w.aux_sym_345.aux_decl_413 P n ((0 : Nat.Primes → Fin 2 → ℕ → ℝ → ℝ≥0) P) E = 0 := w.aux_sym_345.nnreal_eq_zero_of_zmod_lem P h7 hE.1
  rw [hz]
  change aux_sym_2804 (w.aux_sym_27 P 0) ≤ 0
  unfold AuxNs1686.aux_sym_27
  split_ifs
  · rw [(AuxStruct6.aux_eq_lem_3563 _ _ 0).2, aux_eq_zero_lem_2150]
  · rw [aux_eq_zero_lem_2150]

private theorem of_nnreal_lem_72 {w : AuxNs1686 L} {ω : AuxNs26} {S : ℝ} {n : ℕ} {a : Nat.Primes → Fin 2 → ℕ → ℝ → ℝ≥0}
    {V : Fin 2 → aux_sym_1797 → 𝓞 L} {B B' e e' : ℝ} (h : w.AuxNs3528 ω S n a V B e) (hB : B ≤ B') (he : e ≤ e') :
    w.AuxNs3528 ω S n a V B' e' := by
  obtain ⟨y, f, hy, hf, hs, hd⟩ := h
  exact ⟨y, f, hy.mono le_rfl hB, hf, hs.trans he, hd⟩

theorem AuxNs1686.of_measurable_lem_38 (w : AuxNs1686 L) {ω : AuxNs26} {S G : ℝ} (hreg : w.AuxNs6363 ω S G) {n : ℕ}
    {V : Fin 2 → aux_sym_1797 → 𝓞 L} {γ : ℝ → ℝ} (h_step_23577 : Measurable γ) (hγ : ∀ μ, γ μ ≤ 1) {e : ℝ} (he₀ : 0 ≤ e)
    (he : e ≤ 1) {N i₀ : ℕ} (hi₀ : i₀ + 1 ≤ n) (hz : ∀ r < N, ∀ i, i₀ ≤ i → ∀ μ, aux_sym_338 γ e r i μ = 0)
    (hN : 4 * (N : ℝ) + 2 ≤ S) {h : ℝ} (hh : 0 ≤ h) (hG : N * (h + S ^ 30) ≤ G) (hswap : w.nnrealDef_144 ω S G n V)
    (aux_sym_5024 : ∀ r < N, ∀ B e', 0 ≤ B → B ≤ G → e' ≤ 4 * r / S →
      w.AuxNs3528 ω S n (fun _ => ![aux_sym_338 γ e r, aux_sym_338 γ e r]) V B e' →
        w.AuxNs3528 ω S n (fun _ => ![auxDef_4841 γ e (aux_sym_338 γ e r), auxDef_2225 e (aux_sym_338 γ e r)]) V (B + h) (e' + 2 / S)) :
    w.AuxNs3528 ω S n (fun _ => ![aux_sym_338 γ e N, aux_sym_338 γ e N]) V (N * (h + S ^ 30)) (4 * N / S) := by
  have hS : (0 : ℝ) < S := by linarith [hreg.1.1]
  have hT : 0 ≤ h + S ^ 30 := add_nonneg hh (pow_nonneg hS.le 30)
  have key : ∀ r, r ≤ N →
      w.AuxNs3528 ω S n (fun _ => ![aux_sym_338 γ e r, aux_sym_338 γ e r]) V (r * (h + S ^ 30)) (4 * r / S) := by
    intro r
    induction r with
    | zero =>
      intro _
      have h0 : (fun _ : Nat.Primes => ![aux_sym_338 γ e 0, aux_sym_338 γ e 0]) = 0 := by
        rw [aux_sym_7464]
        funext P k
        fin_cases k <;> rfl
      rw [h0]
      exact of_nnreal_lem_72 (aux_lem_23443 w ω hS.le n V) (by simp) (by simp)
    | succ r ih =>
      intro hr
      have hrN : r < N := by omega
      have hr1 : (r : ℝ) + 1 ≤ N := by exact_mod_cast hrN
      have hB0 : 0 ≤ (r : ℝ) * (h + S ^ 30) := mul_nonneg (Nat.cast_nonneg r) hT
      have hBN : (r : ℝ) * (h + S ^ 30) + h + S ^ 30 ≤ N * (h + S ^ 30) := by
        have := mul_le_mul_of_nonneg_right hr1 hT
        linarith
      have h_step_52864 : 0 ≤ S ^ 30 := pow_nonneg hS.le 30
      have h1 := ih (by omega)
      have h2 := aux_sym_5024 r hrN _ _ hB0 (by linarith) le_rfl h1
      have hzr := hz r hrN
      have aux_sym_7917 : ∀ i μ, ((auxDef_4841 γ e (aux_sym_338 γ e r) i μ : ℝ≥0) : ℝ) ≤ S := by
        intro i μ
        rw [nnreal_eq_lem_32]
        refine (AuxNs5789.aux_le_lem_3768 (fun j => AuxNs5789.aux_le_lem_10187 (hγ μ) he₀ r j) (hγ μ) he₀ (by positivity) i).trans ?_
        linarith
      have he1 : 4 * (r : ℝ) / S + 2 / S ≤ 1 := by
        rw [← add_div, div_le_one hS]
        linarith
      have h3 := hswap _ _ _ _ (of_measurable_lem_45 h_step_23577 hγ he₀ hi₀ hzr) (of_measurable_lem_30 h_step_23577 hγ he₀ hi₀ hzr) aux_sym_7917
        (aux_le_lem_9494 he₀ r) (by linarith) he1 h2
      rw [aux_eq_lem_7961] at h3
      exact of_nnreal_lem_72 h3 (le_of_eq (by push_cast; ring)) (le_of_eq (by push_cast; ring))
  exact key N le_rfl

theorem AuxNs1686.of_measurable_lem_41 (w : AuxNs1686 L) {ω : AuxNs26} {S G : ℝ} (hreg : w.AuxNs6363 ω S G) {n : ℕ}
    {V : Fin 2 → aux_sym_1797 → 𝓞 L} {γ : ℝ → ℝ} (h_step_23577 : Measurable γ) (hγ : ∀ μ, γ μ ≤ 1) {e : ℝ} (he₀ : 0 ≤ e)
    (he : e ≤ 1) {N i₀ : ℕ} (hi₀ : i₀ + 1 ≤ n) (hz : ∀ r < N, ∀ i, i₀ ≤ i → ∀ μ, aux_sym_338 γ e r i μ = 0)
    (hN : 4 * (N : ℝ) + 2 ≤ S) {h : ℝ} (hh : 0 ≤ h) (hG : N * (h + S ^ 30) ≤ G) (hswap : w.nnrealDef_144 ω S G n V)
    {β : L ≃ₐ[ℚ] L} {q : ℕ} [NeZero q] (h_step_20195 : w.nnrealDef_229 ω S G n V β q)
    (aux_sym_5024 : ∀ r < N, ∀ B e', 0 ≤ B → B ≤ G → e' ≤ 4 * r / S →
      w.AuxNs3528 ω S n (fun _ => ![aux_sym_338 γ e r, aux_sym_338 γ e r]) V B e' →
        w.AuxNs3528 ω S n (fun _ => ![auxDef_4841 γ e (aux_sym_338 γ e r), auxDef_2225 e (aux_sym_338 γ e r)]) V (B + h) (e' + 2 / S)) :
    w.AuxNs346 ω S n (fun _ (_ : Unit) => aux_sym_338 γ e N) β (fun _ : Unit => q) (N * (h + S ^ 30) + S ^ 30)
      ((4 * N + 1) / S) := by
  have hS : (0 : ℝ) < S := by linarith [hreg.1.1]
  have hA := w.of_measurable_lem_38 hreg h_step_23577 hγ he₀ he hi₀ hz hN hh hG hswap aux_sym_5024
  have hst : AuxNs5949 n (aux_sym_338 γ e N) := of_measurable_lem_21 h_step_23577 hγ he₀ hi₀ (aux_eq_zero_lem_2075 he₀ hz)
  have aux_sym_7917 : ∀ i μ, ((aux_sym_338 γ e N i μ : ℝ≥0) : ℝ) ≤ S := by
    intro i μ
    rw [nnreal_eq_lem_60]
    have := AuxNs5789.aux_le_lem_10187 (hγ μ) he₀ N i
    linarith
  have he1 : 4 * (N : ℝ) / S ≤ 1 := by
    rw [div_le_one hS]
    linarith
  have hx := h_step_20195 _ _ _ _ hst hst aux_sym_7917 le_rfl hG he1 hA
  rw [add_div]
  exact hx

end aux_sym_9833.Field.AuxNs305
