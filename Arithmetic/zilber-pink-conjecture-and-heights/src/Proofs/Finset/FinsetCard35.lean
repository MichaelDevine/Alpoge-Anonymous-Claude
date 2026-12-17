module
public import Proofs.Finset.FinsetCardOption87
public import Proofs.Finset.FinsetCardSumLe20
public import Proofs.ZMod.ZmodFinsetCardLe13
import Proofs.Finset.FinsetCardLe22
import Proofs.Finset.FinsetCardLe20

@[expose] public section

namespace aux_sym_4249.AuxNs385
open Finset aux_sym_10366 Classical
open aux_sym_6343 (zmodDef)
open W (F)
open Comp (aux_sym_9419 aux_sym_8261 aux_sym_7789 aux_sym_845 aux_lt_lem_699 aux_injective_lem_145 aux_sym_4844)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

def aux_sym_9877 (x C K v w : ℕ) : AuxNs6451 := ⟨3, C * K * v * aux_sym_6360 w, C * K * v * aux_sym_6360 w, 0, x * v⟩

def aux_sym_2901 (x c c₂ C : ℕ) : Prop := ∀ (V : Val) (aux_sym_2504 : Frame) (T h i₀ i₁ v₀ K n : ℕ), auxDef_835 V aux_sym_2504 x C T h i₀ i₁ v₀ K n →
  ∀ (i W W' N k τ w : ℕ) (p : AuxNs6451), i₀ ≤ i → i + 3 ≤ i₁ → N ≤ 2 ^ k → 2 * k ≤ τ → C * (τ + 1) ≤ w → n ∣ w →
    48 * n ≤ w → 2 ^ (T / 2 + C) ≤ W → C * (W * N) ≤ 2 ^ T → T ≤ N * w → v₀ ≤ W * N * w → c * W ≤ c₂ * W' →
    aux_sym_207 aux_sym_2504 T h (i + 3) p W' (c₂ * N) (τ + C) w → aux_sym_207 aux_sym_2504 T h i (aux_sym_9877 x C K (W * N * w) w + p) W N τ (x * w)

private lemma aux_eq_lem_3155 (a b c : ℕ) : a + (b + c) = a + c + b := by
  omega

theorem aux_sym_50 (e : ℕ) : ∃ x c c₂ C : ℕ, 2 ≤ c ∧ c ^ e ≤ x ∧ 2 ≤ c₂ ∧ c₂ ^ 2 ≤ 2 ^ C ∧ x ≤ C ∧ aux_sym_2901 x c c₂ C := by
  obtain ⟨l, hl, aux_sym_8344⟩ := AuxNs57.card_le_lem_287
  obtain ⟨x, j, hxj, hx⟩ := AuxNs57.aux_le_lem_10567 e l
  obtain ⟨C₁, aux_sym_6091⟩ := @transfer Val.aux_sym_209 (x + 1) (2 * (x + 2)) (by omega)
  obtain ⟨C₂, HI⟩ := @aux_le_lem_1430 Val.aux_sym_209 x C₁
  obtain ⟨C, aux_sym_9197, aux_sym_2752, aux_sym_2909⟩ : ∃ C, (l * (j + 1) * 2 ^ j * 64) ^ 2 ≤ C ∧ 8 * (x + 2) + j + (C₂ + 1) ≤ C ∧
      400000 * (C₂ + 1 + 2) + (C₂ + 1) * (2 * (1000 * (x + 3) ^ 2) + 6) + 5 * (l * 8 ^ j * 64) ≤ C :=
    ⟨_, le_max_left _ _, (le_max_left _ _).trans (le_max_right _ _), (le_max_right _ _).trans (le_max_right _ _)⟩
  have aux_sym_2961 : 1 ≤ l ^ 2 * (j + 1) ^ 5 := Nat.one_le_iff_ne_zero.2 (by positivity)
  have aux_sym_7560 : 1 ≤ l * (j + 1) * 2 ^ j := Nat.one_le_iff_ne_zero.2 (by positivity)
  refine ⟨x, 64 * l ^ 2 * (j + 1) ^ 5, l * (j + 1) * 2 ^ j * 64, C,
    (by norm_num : 2 ≤ 64 * 1).trans (by rw [mul_assoc]; exact Nat.mul_le_mul_left 64 aux_sym_2961), hx,
    (by norm_num : 2 ≤ 1 * 64).trans (Nat.mul_le_mul_right 64 aux_sym_7560),
    aux_sym_9197.trans Nat.lt_two_pow_self.le, by omega, ?_⟩
  intro V aux_sym_2504 T h i₀ i₁ v₀ K n aux_sym_6649 i W W' N k τ w p hi₀ hi₁ h_step_35146 h_step_36527 h_step_29593 h_step_36821 h_step_17377 hW h_step_38877 h_step_37502 hv₀ h_step_37944 HP
  obtain ⟨h_step_53365, hΔ, h_step_44833, aux_sym_1930, h_step_29166, hK0, C₀, C₀', β, φ, h_step_49029, h_step_3908, h1, h2, h3, hD⟩ := aux_sym_6649
  have hN1 : 1 ≤ N := Nat.pos_of_ne_zero (by rintro rfl; simp at h_step_37502; omega)
  have aux_sym_4620 : W ≤ 2 ^ T := le_trans (calc W = 1 * (W * 1) := by ring
    _ ≤ C * (W * N) := by gcongr; omega) h_step_38877
  have aux_sym_10464 : T / 2 + C ≤ T := (Nat.pow_le_pow_iff_right (by norm_num)).1 (hW.trans aux_sym_4620)
  have h_step_41414 : C ≤ W := Nat.lt_two_pow_self.le.trans ((Nat.pow_le_pow_right (by norm_num) (by omega)).trans hW)
  have hw1 : 1 ≤ w := by omega
  have hlg : 1 ≤ aux_sym_6360 w := Nat.one_le_pow _ _ (Nat.succ_pos _)
  have hws : w ≤ K * w * aux_sym_6360 w := calc w = 1 * w * 1 := by ring
    _ ≤ K * w * aux_sym_6360 w := by gcongr; omega
  have hQ : ∀ i', i₀ ≤ i' → i' < i₁ → ∀ x' ≤ x + 1, aux_sym_5642 aux_sym_2504.D i' (auxDef_6937 K (x + 1) C₀ C₀' β w) x' w (K * w * aux_sym_6360 w) :=
    fun i' a b x' hx' => h_step_49029.2 V aux_sym_2504.D i' w x' (h_step_3908 i' a b) hD h_step_36821 h_step_17377 hx'
  have hI := HI V aux_sym_2504.D i _ w _
    (AuxNs57.aux_lem_29913 (aux_lem_8234 (hQ i hi₀ (by omega) x (by omega)) hws) (by gcongr; omega))
    fun x' hx' => aux_sym_6091 V aux_sym_2504.D (i + 1) _ x' w _ hx' (aux_lem_1345 (hQ (i + 1) (by omega) (by omega) x' hx') hx' hws)
  have h_step_53491 : (C₂ + 1) * (τ + 1) ≤ w := (Nat.mul_le_mul_right _ (by omega)).trans h_step_29593
  have h_step_21241 : 8 * (τ + 1) ≤ w := (Nat.mul_le_mul_right _ (by omega)).trans h_step_29593
  have h_step_19812 : τ + C₂ + 1 ≤ w := by
    have := Nat.le_mul_of_pos_left τ (show 0 < C by omega)
    rw [Nat.mul_succ] at h_step_29593; omega
  have h_step_41961 : C ≤ 2 ^ T * W * N := h_step_41414.trans (calc W = 1 * W * 1 := by ring
    _ ≤ 2 ^ T * W * N := by gcongr; exact Nat.one_le_two_pow)
  have h_step_17833 := AuxNs57.aux_lem_12239 (K := K) (β := β) (by omega) hw1 h_step_41961
    (h1.trans (le_of_le_of_eq (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left C₀ hv₀)) (by ring))) h2 h3
  have aux_sym_6869 := AuxNs57.aux_lem_13769 (U := C * K * (W * N * w) * aux_sym_6360 w) aux_sym_2909 hw1 hws
    (AuxNs57.aux_le_lem_4 (by omega) hW (by omega) h_step_37502) (by ring)
  intro Q J AuxStruct224 Kv _ _ _ _ aux_sym_9943 h_step_21458 h_step_12115 h_step_15930
  have H := AuxNs57.aux_decl_615 (E := C₂ + 1) (σ := 2 ^ T * W * N / (8 * (x + 2))) hI
    (h_step_53365.aux_sym_60 hi₀ (by omega) hi₁) Q J AuxStruct224 aux_sym_9943 h_step_21458 h_step_35146 h_step_12115 h_step_36527 (by omega) (by omega) h_step_53491
    (le_of_eq_of_le (by ring) ((Nat.mul_le_mul_right _ (show C₂ + 1 ≤ C by omega)).trans h_step_38877))
    (AuxNs57.aux_lem_10133 h_step_17833 (le_of_eq_of_le (by ring) (Nat.mul_le_mul_right _ (show C₂ + 1 ≤ C by omega))))
    (Nat.mul_div_le _ _) (hΔ.trans (le_of_le_of_eq (Nat.mul_le_mul_right _ hv₀) (by ring))) le_rfl
    fun J' _ hJ' => aux_sym_8344 (i := i + 3) (τ := τ + C₂) (p := p) Q J' aux_sym_9943
      (hJ'.trans (Nat.mul_le_mul_right N hxj)) h_step_35146 ((Nat.pow_le_pow_right (by norm_num) (by omega)).trans hW) aux_sym_4620
      (by omega) h_step_37502 h_step_19812 (by omega) (by omega) h_step_37944 HP
  refine AuxNs57.of_card_lem_79 (by simpa using h_step_15930) (AuxNs57.aux_sym_2596 H (aux_eq_lem_3155 3 p.aux_sym_2 0) ?_ ?_
    (show 0 + (p.α + 0) ≤ 0 + p.α by omega) ?_)
  · exact (aux_eq_lem_3155 _ _ _).trans_le (Nat.add_le_add_right aux_sym_6869.1 _)
  · exact (aux_eq_lem_3155 _ _ _).trans_le (Nat.add_le_add_right aux_sym_6869.2 _)
  · exact le_of_eq (show W * (N * (x * w)) + (p.S + 0) = x * (W * N * w) + p.S by ring)

end
end aux_sym_4249.AuxNs385
