import Proofs.General.AuxModule143
import Proofs.WittVector.WittMvpolyLinearMapEq

open MvPolynomial

namespace aux_sym_4781.AuxNs2032.AuxNs5978
open aux_sym_5167
open aux_sym_4249.AuxNs4096.aux_sym_9450

private theorem of_mvpoly_lem_279 {ι : Type} (p : ℕ) [Fact p.Prime] (K : Type) [Field K]
    (m : ℕ) (z : ι → ℤ)
    (f : MvPolynomial ι K) :
    ev K (fun _ : ι => m + 1) (wittDef_21 p K z) (aux_sym_2528 p _ K f) = aeval (fun l => (z l : K) ^ p ^ m) f := by
  have h : (ev K (fun _ : ι => m + 1) (wittDef_21 p K z)).comp (aux_sym_2528 p _ K) = aeval
      (fun l => (z l : K) ^ p ^ m) := by
    refine algHom_ext fun l => ?_
    rw [AlgHom.comp_apply, aux_sym_2528, aeval_X, aeval_X, map_pow, Nat.add_sub_cancel]
    congr 1
    simp only [aux_sym_3790, WittVector.coeff_mk, Nat.zero_lt_succ, ↓reduceDIte]
    exact (aux_lem_23598 (wittDef_21 p K z) _).trans (coeff_eq_lem_134 z l)
  exact DFunLike.congr_fun h f

private theorem of_coprime_log_lem (hS : auxDef_12640) (hT : coprimeLogEvalDef) (h_step_41930 : primeDef_143)
    {j r m D N κ k B a b c : ℕ} (hj : 0 < j) (hr : 0 < r) (hm : 1 ≤ m) (hDN : 2 * D ≤ N)
        (hG : AuxNs4035 j r m D N)
    (hk : auxDef_5837 r N κ ≤ k) (hB : 2 ≤ B) (hC : AuxNs5881 r m D N κ)
    (h_step_9538 : AuxStruct12 (auxDef_13443 r) (Fin 3) (aux_sym_9762 r) (m + 1) 2 k B B)
    (ha : 0 < a) (hab : a ≤ b) (aux_sym_8282 : a.Coprime b) (hc : a + b = c) (hBc : (B : ℝ) ≤ Real.log c)
    (h_step_3470 : Real.log (aux_sym_4157.aux_sym_9553 (a * b * c)) ≤ (1 - 1 / j) * Real.log c) : False := by
  have hL : 2 ≤ Real.log c := le_trans (by exact_mod_cast hB) hBc
  have hc0 : (0 : ℝ) < c := by exact_mod_cast (show 0 < c by omega)
  have h_step_8279 : 4 ≤ c := by
    have h1 : Real.exp 2 ≤ c := by
      rw [← Real.exp_log hc0]
      exact Real.exp_le_exp.2 hL
    have h2 : (2 : ℝ) + 1 < Real.exp 2 := Real.add_one_lt_exp (by norm_num)
    have h3 : (3 : ℝ) < c := by linarith
    have h4 : 3 < c := by exact_mod_cast h3
    omega
  obtain ⟨z, τ, hza, hzb, hτ, hrel, hst⟩ := hT j r m D N κ k a b c hj hr hDN hG hk ha hab
      aux_sym_8282 hc h_step_8279 h_step_3470
  have aux_sym_6640 : r ^ 2 + 1 ≤ k := by
    have h1 : r ^ 2 + 1 ≤ (r + 2) ^ 3 := by nlinarith [Nat.zero_le r]
    have h2 : (r + 2) ^ 3 ≤ (r + 2) ^ 3 * (N + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos N)
    unfold auxDef_5837 at hk
    linarith
  have h_step_53081 : (1 : ℝ) ≤ k := by exact_mod_cast le_trans (Nat.le_add_left 1 _) aux_sym_6640
  have h_step_16026 := hS r k B (4 * Real.log c) aux_sym_6640 (by linarith)
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by omega)
  have hbc : (b : ℝ) ≤ c := by exact_mod_cast (show b ≤ c by omega)
  have aux_sym_7333 : ((b : ℤ) * c) ≠ 0 :=
    mul_ne_zero (by exact_mod_cast (show b ≠ 0 by omega)) (by exact_mod_cast (show c ≠ 0 by omega))
  have h_step_47385 : aux_sym_5167.aux_sym_17 ((b : ℤ) * c) ≤ k * (4 * Real.log c) := by
    have e : max 1 |(((b : ℤ) * c : ℤ) : ℝ)| = (b : ℝ) * c := by
      push_cast
      rw [abs_of_nonneg (by positivity)]
      exact max_eq_right (by nlinarith)
    have hlb : Real.log b ≤ Real.log c := Real.log_le_log (by linarith) hbc
    unfold aux_sym_5167.aux_sym_17
    rw [e, Real.log_mul (by positivity) (by positivity)]
    nlinarith
  obtain ⟨p, hp, h_step_41104, hkp, hF⟩ := h_step_9538 (4 * Real.log c) z (aux_sym_282 r) (aux_sym_195 r)
      (aux_sym_203 r m D κ) τ
    (auxDef_13068 D N κ τ) ((b : ℤ) * c) (by linarith) (fun l => ⟨(hτ l).2.1, (hτ l).2.2⟩)
    (fun i => ⟨h_step_16026.1 i, hrel i⟩)
    (fun s hs => by
      obtain ⟨h1, h2, h3, h4⟩ := hst s hs
      exact ⟨fun f => ⟨h_step_16026.2 s f, (h1 f).1, (h1 f).2.1, by linarith [(h1 f).2.2]⟩, h2, h3, h4⟩)
    aux_sym_7333 h_step_47385
  have hK := h_step_41930 p r m D N κ k τ hC hm hDN hk hkp (fun l => ⟨(hτ l).1, (hτ l).2.2⟩)
  have h0 := hF _ hK
  rw [of_mvpoly_lem_279] at h0
  simp only [map_pow, map_mul, map_add, aeval_X, hza, hzb] at h0
  have hpb : ¬ (p : ℤ) ∣ b := fun h => h_step_41104 (dvd_mul_of_dvd_left h _)
  have hpc : ¬ (p : ℤ) ∣ c := fun h => h_step_41104 (dvd_mul_of_dvd_right h _)
  have h_step_44602 : ((b : ℤ) : aux_sym_4249.aux_sym_1256.aux_sym_7932 p) ≠ 0 := mt
      (CharP.intCast_eq_zero_iff (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) p _).1 hpb
  have h_step_55273 : ((a : ℤ) : aux_sym_4249.aux_sym_1256.aux_sym_7932 p) ^ p ^ m +
      ((b : ℤ) : aux_sym_4249.aux_sym_1256.aux_sym_7932 p) ^ p ^ m ≠ 0 := by
    have e : (a : ℤ) + b = c := by exact_mod_cast hc
    rw [← add_pow_char_pow, ← Int.cast_add, e]
    exact pow_ne_zero _ (mt (CharP.intCast_eq_zero_iff (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) p _).1 hpc)
  exact pow_ne_zero _ (mul_ne_zero (pow_ne_zero _ h_step_44602) h_step_55273) h0

theorem aux_lem_13077 : auxDef_300 := by
  intro hS hT h_step_41930 j r m D N κ k B hj hr hm hDN hG hk hB hC h_step_9538 a b c ha hb aux_sym_8282 hc hBc
  by_contra h_step_17129
  have h_step_3470 := not_lt.1 h_step_17129
  rcases le_total a b with hab | hba
  · exact of_coprime_log_lem hS hT h_step_41930 hj hr hm hDN hG hk hB hC h_step_9538 ha hab aux_sym_8282 hc hBc h_step_3470
  · refine of_coprime_log_lem hS hT h_step_41930 hj hr hm hDN hG hk hB hC h_step_9538 hb hba aux_sym_8282.symm (by omega) hBc ?_
    rwa [mul_comm b a]

end aux_sym_4781.AuxNs2032.AuxNs5978
