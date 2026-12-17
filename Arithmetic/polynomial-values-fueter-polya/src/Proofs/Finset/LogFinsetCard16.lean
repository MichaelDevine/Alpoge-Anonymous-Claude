module

public import Proofs.Finset.FinsetCard8
public import Proofs.Finset.FinsetCardEq
import Proofs.Finset.LogFinsetCardLe9
import Proofs.Finset.LogFinsetCardLe12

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

def auxDef_11363 (C K L v u : ℕ) : AuxNs6451 :=
  ⟨3 * L, C * K * L * v * aux_sym_6360 u, C * K * L * v * aux_sym_6360 u, 0, C * L * v⟩

def AuxNs5263 (x C C' : ℕ) : Prop := ∀ (V : Val) (aux_sym_2504 : Frame) (T h i₀ i₁ v₀ K n : ℕ), auxDef_835 V aux_sym_2504 x C T h i₀ i₁ v₀ K n →
  ∀ (i W N k τ w L v : ℕ), i₀ ≤ i → i + 3 * L ≤ i₁ → L = Nat.log 2 k + 1 → N ≤ 2 ^ k → C' * (τ + k + T) ^ 5 ≤ w →
    n ∣ w → W * 2 ^ k * (x ^ L * w) ≤ v → 2 ^ (T / 2 + C') * 2 ^ k * (x ^ L * w) ≤ v → C' * v₀ ≤ v →
    C' * v ≤ 2 ^ T → aux_sym_207 aux_sym_2504 T h i (auxDef_11363 C' K L v (x ^ L * w)) W N τ (x ^ L * w)

theorem aux_sym_8070 {x c c₂ C : ℕ} (h1 : 2 ≤ c) (h2 : c ^ 8 ≤ x) (h3 : c₂ ^ 2 ≤ 2 ^ C) (h4 : x ≤ C) (h5 : 2 ≤ c₂)
    (H : aux_sym_2901 x c c₂ C) :
    ∃ C', AuxNs5263 x C C' := by
  obtain ⟨A, hA⟩ : ∃ A, A = C + 5 * 10 ^ 15 + 2004 * (2 * C + 7) ^ 2 := ⟨_, rfl⟩
  refine ⟨(8 * C + 28) ^ 5 + C * (2 * C + 12) + 2 * A + 3 * C + 48, ?_⟩
  generalize hC' : (8 * C + 28) ^ 5 + C * (2 * C + 12) + 2 * A + 3 * C + 48 = C'
  intro V aux_sym_2504 T h i₀ i₁ v₀ K n E i W N k τ w L v hi hi' hL hN hw hn hW aux_sym_6589 hv₀ hT
  obtain ⟨hF, -, aux_sym_8380, -, -, K0, -⟩ := id E
  have hx : 64 * c ≤ x :=
    calc 64 * c ≤ c ^ 7 * c := Nat.mul_le_mul_right _ (le_trans (by norm_num) (Nat.pow_le_pow_left h1 7))
      _ ≤ x := by rwa [← pow_succ]
  obtain ⟨S, hS⟩ : ∃ S, S = τ + k + T := ⟨_, rfl⟩
  rw [← hS] at hw
  have aux_sym_7415 : ∀ a ≤ C', a * S ≤ w := fun a ha => (Nat.mul_le_mul ha (Nat.le_self_pow (by norm_num) S)).trans hw
  have aux_sym_2308 : C ≤ C * S := Nat.le_mul_of_pos_right _ (by omega)
  have tags : (τ + 2 * (k + 2 * C + 5) + 2 * (k + 2 * C + 5) + 4) ^ 5 ≤ w :=
    calc _ ≤ ((8 * C + 28) * S) ^ 5 := Nat.pow_le_pow_left (by rw [add_mul, mul_assoc]; omega) 5
      _ ≤ C' * S ^ 5 := by rw [mul_pow]; exact Nat.mul_le_mul_right _ (by omega)
      _ ≤ w := hw
  have addr : C * (k + 2 * C + 5 + 6) ≤ w :=
    calc _ ≤ C * ((2 * C + 12) * S) := Nat.mul_le_mul_left _ (by rw [add_mul, mul_assoc]; omega)
      _ ≤ w := by rw [← mul_assoc]; exact aux_sym_7415 _ (by omega)
  have many : 2 ^ (T / 2 + C) * 2 ^ (k + 2 * C + 5) * (x ^ L * w) ≤ v := by
    refine le_trans (Nat.mul_le_mul_right _ ?_) aux_sym_6589
    rw [← pow_add, ← pow_add]
    exact Nat.pow_le_pow_right two_pos (by omega)
  obtain ⟨y, hy⟩ : ∃ y, y = K * v * aux_sym_6360 (x ^ L * w) := ⟨_, rfl⟩
  have aux_sym_3417 : v ≤ y := hy ▸ (Nat.le_mul_of_pos_left _ K0).trans (Nat.le_mul_of_pos_right _ (AuxNs5106.aux_lt_lem_1002 _))
  have all := AuxNs5106.aux_lem_11 (M := A * y) H E hx (by omega) (by omega) ((Nat.le_self_pow two_ne_zero c₂).trans h3)
    ((Nat.mul_le_mul_right _ (by omega)).trans hv₀) ((Nat.mul_le_mul_right _ (by omega)).trans hT)
    (B := k + 2 * C + 5) (by omega) (Nat.le_add_left _ τ) tags addr hn
    ((Nat.mul_le_mul_left _ (by omega)).trans (aux_sym_7415 48 (by omega))) many
    (hy ▸ Nat.mul_le_mul_right _ (by omega)) (Nat.mul_le_mul (by omega) aux_sym_3417) L i W N k τ hi hi' hN
    (by have := Nat.lt_pow_succ_log_self one_lt_two k; rw [hL]; omega) (by omega) (by omega) le_rfl hW
  have aux_sym_4185 : (L + 1) * (A * y) ≤ C' * K * L * v * aux_sym_6360 (x ^ L * w) :=
    calc (L + 1) * (A * y) ≤ 2 * L * (A * y) := Nat.mul_le_mul_right _ (by omega)
      _ = 2 * A * (L * y) := by ring
      _ ≤ C' * (L * y) := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by rw [hy]; ring
  exact AuxNs5106.aux_lem_25252 all ⟨le_rfl, aux_sym_4185, aux_sym_4185, le_rfl, Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))⟩
    (hF.aux_sym_60 hi (by omega) hi')

def logDef_52 (x C C' : ℕ) : Prop := ∀ (V : Val) (aux_sym_2504 : Frame) (T h i₀ i₁ v₀ K n : ℕ), auxDef_835 V aux_sym_2504 x C T h i₀ i₁ v₀ K n →
  ∀ (i N τ u v L : ℕ), i₀ ≤ i → i + 3 * L ≤ i₁ → L = Nat.log 2 T + 1 → (τ + T) ^ C' ≤ u → N * u ≤ v →
    2 ^ (3 * T / 4 + C') * u ≤ v → C' * v₀ ≤ v → C' * v ≤ 2 ^ T →
    aux_sym_9382 aux_sym_2504 T h i (auxDef_11363 C' K L v u + ⟨0, 0, 0, v / u * (τ + T) ^ 11, 0⟩) N τ u

theorem aux_exists_lem_247 {x C C' : ℕ} (h1 : 2 ≤ x) (H : AuxNs5263 x C C') : ∃ C'', logDef_52 x C C'' := by
  refine ⟨10 ^ 6 * C' + 10 ^ 19 + 2 * x, ?_⟩
  generalize hC'' : 10 ^ 6 * C' + 10 ^ 19 + 2 * x = C''
  intro V aux_sym_2504 T h i₀ i₁ v₀ K n E i N τ u v L hi hi' hL hu hN aux_sym_6589 hv₀ hT
  obtain ⟨hF, -, aux_sym_8380, n0, aux_sym_10039, K0, -⟩ := id E
  have aux_sym_9569 : ∀ e ≤ C'', (τ + T) ^ e ≤ u := fun e he => (Nat.pow_le_pow_right (by omega) he).trans hu
  have u0 : 0 < u := aux_sym_9569 0 (by omega)
  have aux_sym_4414 : v / u * u ≤ v := Nat.div_mul_le_self v u
  have aux_sym_4774 : v / u ≤ v := Nat.div_le_self v u
  have small : ∀ a ≤ C'', a * v ≤ 2 ^ T := fun a ha => (Nat.mul_le_mul_right _ ha).trans hT
  have aux_sym_7269 : ∀ e ≤ 3 * T / 4 + C'', 2 ^ e * u ≤ v := fun e he =>
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right two_pos he)).trans aux_sym_6589
  obtain ⟨W, k, hk, hW, red⟩ := AuxNs5106.aux_sym_648 (V := V) (aux_sym_2504 := aux_sym_2504) (h := h) (i := i) aux_sym_8380
    ((Nat.le_div_iff_mul_le u0).2 hN) ((Nat.le_div_iff_mul_le u0).2 (aux_sym_7269 _ (by omega)))
    (by have := small 16 (by omega); omega) (aux_sym_9569 12 (by omega)) aux_sym_4414 (by have := small 1 (by omega); omega)
  have hL' : Nat.log 2 k + 1 ≤ L := hL ▸ Nat.succ_le_succ (Nat.log_mono_right (by omega))
  obtain ⟨w, aux_sym_3055, aux_sym_2416, aux_sym_9490, aux_sym_4648⟩ := AuxNs5106.le_of_log_lem_44 (x := x) (C := C') (u := u) (by omega) (by omega) n0 aux_sym_10039 (hL ▸ hL')
    ((Nat.pow_le_pow_left (Nat.le_add_left T τ) _).trans (aux_sym_9569 _ (by omega)))
  generalize hl : Nat.log 2 k + 1 = l at hL' aux_sym_2416 aux_sym_9490
  have inner := H V aux_sym_2504 T h i₀ i₁ v₀ K n E i W (2 ^ k) k k w l (49152 * v) hi (by omega) hl.symm le_rfl
    ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 5)).trans aux_sym_4648) aux_sym_3055
    (calc W * 2 ^ k * (x ^ l * w) ≤ 24576 * (v / u) * (2 * u) := Nat.mul_le_mul hW aux_sym_9490
      _ = 49152 * (v / u * u) := by ring
      _ ≤ 49152 * v := by omega)
    (calc 2 ^ (T / 2 + C') * 2 ^ k * (x ^ l * w) ≤ 2 ^ (T / 2 + C') * 2 ^ k * (2 * u) := Nat.mul_le_mul_left _ aux_sym_9490
      _ = 2 ^ (T / 2 + C' + k + 1) * u := by ring
      _ ≤ v := aux_sym_7269 _ (by omega)
      _ ≤ 49152 * v := by omega)
    (((Nat.mul_le_mul_right _ (by omega)).trans hv₀).trans (by omega))
    (by rw [← mul_assoc]; exact small _ (by omega))
  have out := red _ (hF.aux_sym_60 hi (by omega) (show i + 3 * l ≤ i₁ by omega)) (AuxNs5106.aux_lem_1040 inner le_rfl le_rfl le_rfl aux_sym_2416)
  have aux_sym_3417 : v ≤ K * L * v * aux_sym_6360 u :=
    (Nat.le_mul_of_pos_left _ (Nat.mul_pos K0 (by omega))).trans (Nat.le_mul_of_pos_right _ (AuxNs5106.aux_lt_lem_1002 u))
  have aux_sym_4185 : C' * K * l * (49152 * v) * aux_sym_6360 (x ^ l * w) + 10 ^ 19 * v ≤ C'' * K * L * v * aux_sym_6360 u + 0 :=
    calc C' * K * l * (49152 * v) * aux_sym_6360 (x ^ l * w) + 10 ^ 19 * v
        ≤ C' * K * L * (49152 * v) * (8 * aux_sym_6360 u) + 10 ^ 19 * (K * L * v * aux_sym_6360 u) := by
          gcongr; exact (AuxNs5106.aux_le_lem_1915 aux_sym_9490).trans (AuxNs5106.aux_le_lem_5781 u)
      _ = (393216 * C' + 10 ^ 19) * (K * L * v * aux_sym_6360 u) := by ring
      _ ≤ C'' * (K * L * v * aux_sym_6360 u) := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by ring
  refine AuxNs5106.aux_lem_4395 out ⟨?_, aux_sym_4185, aux_sym_4185, le_rfl, ?_⟩ (hF.aux_sym_60 hi (by omega) hi')
  · show 3 * l + 0 ≤ 3 * L + 0
    omega
  · calc C' * l * (49152 * v) + 0 = 49152 * C' * l * v := by ring
      _ ≤ C'' * L * v := by gcongr; omega

end
end aux_sym_4249.AuxNs385
