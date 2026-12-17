import Proofs.General.AuxLeLemmas211
import Proofs.MvPolynomial.MvpolyPolyMatrixLe22

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace aux_sym_6671.aux_sym_7188.K
open Matrix MvPolynomial W W.AuxNs3346 A Filter Topology
theorem aux_lem_5187 {aux_sym_6930 : ℕ} (aux_sym_8675 : aux_sym_4729.aux_sym_6058 aux_sym_6930) {n : ℕ} (_ : n ≤ aux_sym_6930) : aux_sym_4729.aux_sym_5247.aux_sym_5800 (aux_sym_4729.A 10 aux_sym_6930) fun x => aux_sym_6666 n x := by
  simp only [aux_sym_6666]
  repeat' first | (with_reducible first | apply aux_sym_4729.aux_sym_5247.aux_decl_77 aux_sym_8675 | apply aux_sym_4729.aux_sym_5247.pm aux_sym_8675 | apply aux_sym_4729.aux_sym_5247.aux_sym_9569 aux_sym_8675 | exact aux_sym_4729.aux_sym_5247.aux_sym_9339 aux_sym_8675 | exact aux_sym_4729.aux_sym_5247.aux_decl_233 aux_sym_8675 | exact aux_sym_4729.aux_sym_5247.aux_decl_287 aux_sym_8675 | exact aux_sym_4729.aux_sym_5247.aux_sym_838 aux_sym_8675 | apply aux_sym_4729.aux_sym_5247.aux_sym_2030 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_3081 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.ad aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_255 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_9569 aux_sym_8675 | (apply aux_sym_4729.AuxNs4961.aux_sym_151; assumption) | assumption) | exact aux_sym_4729.AuxNs4961.aux_sym_2745 aux_sym_8675 (by decide)
theorem aux_lem_12043 {aux_sym_6930 : ℕ} (aux_sym_8675 : aux_sym_4729.aux_sym_6058 aux_sym_6930) {e : ℕ} (_ : e ≤ aux_sym_6930) {Y : ℝ → ℝ} (hy : aux_sym_4729.aux_sym_5247.aux_sym_5800 (aux_sym_4729.A 10 aux_sym_6930) Y) : aux_sym_4729.aux_sym_5247.aux_sym_5800 (aux_sym_4729.A 22 aux_sym_6930) fun x => aux_decl_452 e (Y x) := by
  simp only [aux_decl_452]
  repeat' first | (with_reducible first | apply aux_sym_4729.aux_sym_5247.aux_decl_77 aux_sym_8675 | apply aux_sym_4729.aux_sym_5247.pm aux_sym_8675 | apply aux_sym_4729.aux_sym_5247.aux_sym_9569 aux_sym_8675 | exact aux_sym_4729.aux_sym_5247.aux_sym_9339 aux_sym_8675 | exact hy.mono (aux_sym_4729.AuxNs4961.aux_le_lem_8047 (by decide)) | exact aux_sym_4729.aux_sym_5247.aux_decl_233 aux_sym_8675 | exact aux_sym_4729.aux_sym_5247.aux_decl_287 aux_sym_8675 | exact aux_sym_4729.aux_sym_5247.aux_sym_838 aux_sym_8675 | apply aux_sym_4729.aux_sym_5247.aux_sym_2030 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_3081 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.ad aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_255 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_9569 aux_sym_8675 | (apply aux_sym_4729.AuxNs4961.aux_sym_151; assumption) | assumption) | exact aux_sym_4729.AuxNs4961.aux_sym_2745 aux_sym_8675 (by decide)
theorem aux_lem_11286 {aux_sym_6930 : ℕ} (aux_sym_8675 : aux_sym_4729.aux_sym_6058 aux_sym_6930) {e : ℕ} (_ : e ≤ aux_sym_6930) {N Y B : ℝ → ℝ} (hn : aux_sym_4729.aux_sym_5247.aux_sym_5800 (aux_sym_4729.A 29 aux_sym_6930) N) (hy : aux_sym_4729.aux_sym_5247.aux_sym_5800 (aux_sym_4729.A 29 aux_sym_6930) Y) (hb : aux_sym_4729.aux_sym_5247.aux_sym_5800 (aux_sym_4729.A 29 aux_sym_6930) B) :
    aux_sym_4729.aux_sym_5247.aux_sym_5800 (aux_sym_4729.A 40 aux_sym_6930) fun x => aux_sym_9087 e (N x) (Y x) (B x) := by
  simp only [aux_sym_9087]
  repeat' first | (with_reducible first | apply aux_sym_4729.aux_sym_5247.aux_decl_77 aux_sym_8675 | apply aux_sym_4729.aux_sym_5247.pm aux_sym_8675 | apply aux_sym_4729.aux_sym_5247.aux_sym_9569 aux_sym_8675 | exact aux_sym_4729.aux_sym_5247.aux_sym_9339 aux_sym_8675 | exact hy.mono (aux_sym_4729.AuxNs4961.aux_le_lem_8047 (by decide)) | exact hn.mono (aux_sym_4729.AuxNs4961.aux_le_lem_8047 (by decide)) | exact hb.mono (aux_sym_4729.AuxNs4961.aux_le_lem_8047 (by decide)) | exact aux_sym_4729.aux_sym_5247.aux_decl_233 aux_sym_8675 | exact aux_sym_4729.aux_sym_5247.aux_decl_287 aux_sym_8675 | exact aux_sym_4729.aux_sym_5247.aux_sym_838 aux_sym_8675 | apply aux_sym_4729.aux_sym_5247.aux_sym_2030 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_3081 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.ad aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_255 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_9569 aux_sym_8675 | (apply aux_sym_4729.AuxNs4961.aux_sym_151; assumption) | assumption) | exact aux_sym_4729.AuxNs4961.aux_sym_2745 aux_sym_8675 (by decide)
theorem aux_lem_23195 {aux_sym_6930 : ℕ} (aux_sym_8675 : aux_sym_4729.aux_sym_6058 aux_sym_6930) {e : ℕ} (l : e ≤ aux_sym_6930) {Y : ℝ → ℝ} (hy : aux_sym_4729.aux_sym_5247.aux_sym_5800 (aux_sym_4729.A 10 aux_sym_6930) Y) :
    aux_sym_4729.aux_sym_5247.aux_sym_5800 (aux_sym_4729.A 43 aux_sym_6930) (fun x => Y x * (Y x * (e + 1) ^ e * Y x)) ∧ aux_sym_4729.aux_sym_5247.aux_sym_5800 (aux_sym_4729.A 43 aux_sym_6930) fun x => aux_sym_7089 e (Y x) x x := by
  simp only [aux_sym_7089]
  constructor <;> repeat' first | (with_reducible first | apply aux_sym_4729.aux_sym_5247.aux_decl_77 aux_sym_8675 | apply aux_sym_4729.aux_sym_5247.pm aux_sym_8675 | apply aux_sym_4729.aux_sym_5247.aux_sym_9569 aux_sym_8675 | exact aux_sym_4729.aux_sym_5247.aux_sym_9339 aux_sym_8675 | exact hy.mono (aux_sym_4729.AuxNs4961.aux_le_lem_8047 (by decide)) | exact (aux_lem_12043 aux_sym_8675 l hy).mono (aux_sym_4729.AuxNs4961.aux_le_lem_8047 (by decide)) | apply aux_lem_11286 aux_sym_8675 l | exact aux_sym_4729.aux_sym_5247.aux_decl_233 aux_sym_8675 | exact aux_sym_4729.aux_sym_5247.aux_decl_287 aux_sym_8675 | exact aux_sym_4729.aux_sym_5247.aux_sym_838 aux_sym_8675 | apply aux_sym_4729.aux_sym_5247.aux_sym_2030 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_3081 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.ad aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_255 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_9569 aux_sym_8675 | (apply aux_sym_4729.AuxNs4961.aux_sym_151; assumption) | assumption) | exact aux_sym_4729.AuxNs4961.aux_sym_2745 aux_sym_8675 (by decide)
end aux_sym_6671.aux_sym_7188.K
namespace aux_sym_6671.aux_sym_7188.K
open Matrix MvPolynomial W W.AuxNs3346 A Filter Topology
theorem aux_le_lem_6316 {aux_sym_6930 : ℕ} (aux_sym_8675 : aux_sym_4729.aux_sym_6058 aux_sym_6930) (bs : auxDef_369) (aux_sym_2103 : complexDef_243) (pr : aux_sym_10278.compactDef_4) (aux_sym_9054 : mvpolyIdealComplexDef_3) (aux_sym_5928 : auxDef_10081) (sd : complexDerivDef_6) {n : ℕ} (h0 : n ≤ aux_sym_6930) :
    ∃ c ≤ aux_sym_4729.A 43 aux_sym_6930, aux_sym_4729.aux_sym_5247.aux_sym_2926 (fun h : aux_sym_7188.auxDef_11963 => h n) c := by
  obtain ⟨k, h1, hk⟩ : ∃ c ≤ aux_sym_4729.A 43 aux_sym_6930, ∀ e ≤ n, (∀ x : ℝ, x ≥ 0 → |aux_sym_6666 n x * (aux_sym_6666 n x * (e + 1) ^ e * aux_sym_6666 n x)| ≤ (x + 2) ^ c) ∧
      ∀ x : ℝ, x ≥ 0 → |aux_sym_7089 e (aux_sym_6666 n x) x x| ≤ (x + 2) ^ c := ⟨_, le_rfl, fun e l => aux_lem_23195 aux_sym_8675 (l.trans h0) (aux_lem_5187 aux_sym_8675 h0)⟩
  refine ⟨k, h1, fun D r M w z Δ hn hM E β lam B aux_sym_9577 hL Ξ h_step_53136 => ?_⟩
  clear h1
  obtain ⟨cd, c⟩ := ex aux_sym_2103 hL.1
  obtain ⟨aux_sym_3129, aux_sym_2778, y2, h_step_28263, aux_sym_9215⟩ := aux_le_lem_1693 E hn hM
  have e1 : ((aux_sym_6666 n Δ : ℕ) : ℝ) = aux_sym_6666 n (Δ : ℝ) := by simp [aux_sym_6666]
  have h_step_43083 : 0 ≤ Real.log (1 + Ξ.card) := Real.log_nonneg (by simp)
  have aux_sym_1531 : (0 : ℝ) ≤ Δ := Nat.cast_nonneg _
  refine c.aux_sym_7565 E bs aux_sym_9054 pr sd aux_sym_5928 aux_sym_9577 hL aux_sym_2778 y2 h_step_28263 aux_sym_9215 ?_ Ξ h_step_53136 (le_trans ?_ ((le_abs_self _).trans ((hk _ aux_sym_3129).2 _ (by positivity))))
  · have := (le_abs_self _).trans ((hk _ aux_sym_3129).1 _ aux_sym_1531)
    rw [← e1] at this
    exact_mod_cast this
  · have h1 : aux_sym_6666 n (Δ : ℝ) ≤ aux_sym_6666 n (Δ + B + Real.log (1 + Ξ.card)) := by
      simp only [aux_sym_6666]
      gcongr <;> linarith
    have h2 : 0 ≤ aux_sym_6666 n (Δ : ℝ) := e1 ▸ Nat.cast_nonneg _
    rw [e1]
    generalize aux_sym_6666 n (Δ : ℝ) = a, aux_sym_6666 n (Δ + B + Real.log (1 + Ξ.card)) = b at h1 h2
    have h3 := h2.trans h1
    simp only [aux_sym_7089, aux_sym_9087, aux_decl_452]
    gcongr <;> linarith
end aux_sym_6671.aux_sym_7188.K
