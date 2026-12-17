import Proofs.Sheaf.SheafNumberFieldDerivation
import Proofs.General.AuxLeLemmas76

noncomputable section
namespace aux_sym_5167.AuxNs2703
open aux_sym_4157 aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.AuxNs1303 aux_sym_5167.AuxNs5494.AuxNs535

namespace AuxNs4814

variable {P a b u v k g x : ℕ}

theorem aux_le_lem_4003 (hP : 2 ≤ P) (ha : a ≤ P ^ u) (hb : b ≤ P ^ v) (hu : 1 ≤ u) (aux_sym_6589 : 1 ≤ v) :
    a + b ≤ P ^ (u + v) := by
  have h1 : 2 ≤ P ^ u := hP.trans (Nat.le_self_pow (by omega) P)
  have h2 : 2 ≤ P ^ v := hP.trans (Nat.le_self_pow (by omega) P)
  rw [pow_add]
  nlinarith

theorem aux_le_lem_9205 (ha : a ≤ P ^ u) (hb : b ≤ P ^ v) : a * b ≤ P ^ (u + v) := by
  rw [pow_add]
  exact Nat.mul_le_mul ha hb

theorem aux_le_lem_183 (ha : a ≤ P ^ u) (k : ℕ) : a ^ k ≤ P ^ (u * k) := by
  rw [pow_mul]
  exact Nat.pow_le_pow_left ha k

theorem aux_le_lem_8099 (hP : 2 ≤ P) {h y : ℕ} (ha : a ≤ aux_sym_8097 h y) : a ≤ P ^ aux_sym_8097 h y :=
  ha.trans (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hP _))

theorem aux_le_lem_348 (hP : 2 ≤ P) {h y : ℕ} (ha : a ≤ aux_sym_8097 h y) : 2 ^ a ≤ P ^ aux_sym_8097 h y :=
  (Nat.pow_le_pow_right (by norm_num) ha).trans (Nat.pow_le_pow_left hP _)

theorem aux_le_lem_5702 (h y : ℕ) : 1 ≤ aux_sym_8097 (h + 1) y := by
  change 1 ≤ 2 ^ aux_sym_8097 h y
  exact Nat.one_le_two_pow

theorem aux_le_lem_6593 (hP : 2 ≤ P) {h y y' z : ℕ} (ha : a ≤ P ^ aux_sym_8097 (h + 1) y)
    (hb : b ≤ P ^ aux_sym_8097 (h + 1) y') (hyz : y + 1 ≤ z) (h_step_21101 : y' + 1 ≤ z) : a + b ≤ P ^ aux_sym_8097 (h + 1) z :=
  (aux_le_lem_4003 hP ha hb (aux_le_lem_5702 h y) (aux_le_lem_5702 h y')).trans
    (Nat.pow_le_pow_right (by omega) (aux_le_lem_5650 le_rfl le_rfl hyz h_step_21101))

theorem aux_le_lem_6768 (hP : 2 ≤ P) {h y y' z : ℕ} (ha : a ≤ P ^ aux_sym_8097 (h + 1) y)
    (hb : b ≤ P ^ aux_sym_8097 (h + 1) y') (hyz : y + 1 ≤ z) (h_step_21101 : y' + 1 ≤ z) : a * b ≤ P ^ aux_sym_8097 (h + 1) z :=
  (aux_le_lem_9205 ha hb).trans (Nat.pow_le_pow_right (by omega) (aux_le_lem_5650 le_rfl le_rfl hyz h_step_21101))

theorem aux_le_lem_7094 (hP : 2 ≤ P) {h y y' z : ℕ} (ha : a ≤ P ^ aux_sym_8097 (h + 2) y) (hk : k ≤ aux_sym_8097 (h + 2) y')
    (hyz : y + 1 ≤ z) (h_step_21101 : y' + 1 ≤ z) : a ^ k ≤ P ^ aux_sym_8097 (h + 2) z :=
  (aux_le_lem_183 ha k).trans (Nat.pow_le_pow_right (by omega)
    ((Nat.mul_le_mul_left _ hk).trans (aux_le_lem_4157 le_rfl le_rfl hyz h_step_21101)))

theorem aux_le_lem_814 (h a b : ℕ) : aux_sym_8097 (h + 1) a + aux_sym_8097 (h + 1) b ≤ aux_sym_8097 (h + 1) (a + b + 1) :=
  aux_le_lem_5650 le_rfl le_rfl (by omega) (by omega)

theorem log_le_lem_791 {p e : ℕ} (h : p ≤ 2 ^ e) : Nat.log 2 p ≤ e :=
  (Nat.log_mono_right h).trans_eq (Nat.log_pow (by norm_num) e)

theorem aux_eq_lem_7848 (N : ℕ+) (S : ℕ) : ((aux_sym_7170 N S : ℕ+) : ℕ) = ((N : ℕ) * (2 ^ S).factorial) ^ S := by
  simp only [aux_sym_7170, PNat.pow_coe, PNat.mul_coe]
  try rfl

theorem aux_le_lem_7453 {N : ℕ+} {e : ℕ} (hN : (N : ℕ) ≤ 2 ^ e) (S : ℕ) :
    ((aux_sym_7170 N S : ℕ+) : ℕ) ≤ 2 ^ ((e + S * 2 ^ S) * S) := by
  rw [aux_eq_lem_7848, pow_mul, pow_add, pow_mul]
  exact Nat.pow_le_pow_left (Nat.mul_le_mul hN (Nat.factorial_le_pow _)) S

theorem aux_le_lem_6936 {A B C D : ℕ+} {a b c d : ℕ} (n : ℕ) (hA : (A : ℕ) ≤ 2 ^ a) (hB : (B : ℕ) ≤ 2 ^ b)
    (hC : (C : ℕ) ≤ 2 ^ c) (hD : (D : ℕ) ≤ 2 ^ d) : ((A * (B ^ n * C) * D : ℕ+) : ℕ) ≤ 2 ^ (a + (b * n + c) + d) := by
  simp only [PNat.mul_coe, PNat.pow_coe]
  rw [pow_add, pow_add, pow_add, pow_mul]
  exact Nat.mul_le_mul (Nat.mul_le_mul hA (Nat.mul_le_mul (Nat.pow_le_pow_left hB n) hC)) hD

theorem aux_eq_lem_2878 (hX : aux_sym_217 g + aux_sym_4185 (g + 1) 2 = x) : x = (10 ^ 10 + 10 ^ 6) * (g + 2) ^ 2 := by
  rw [← hX, aux_sym_217, aux_sym_4185]
  ring

theorem aux_le_lem_6633 (hX : aux_sym_217 g + aux_sym_4185 (g + 1) 2 = x) :
    10 ^ 6 ≤ x ∧ g + 1 ≤ x ∧ ∀ a, g ≤ a → x + 3 * a + 100 ≤ 10 ^ 11 * (a + 1) ^ 2 := by
  have e := aux_eq_lem_2878 hX
  have hp : g + 2 ≤ (g + 2) ^ 2 := Nat.le_self_pow (by norm_num) _
  refine ⟨by rw [e]; nlinarith, by rw [e]; nlinarith, fun a ha => ?_⟩
  have h1 : (g + 2) ^ 2 ≤ 4 * (a + 1) ^ 2 := by nlinarith
  have h2 : 3 * a + 100 ≤ 100 * (a + 1) ^ 2 := by nlinarith
  rw [e]
  generalize (g + 2) ^ 2 = p at h1 ⊢
  generalize (a + 1) ^ 2 = s at h1 h2 ⊢
  linarith

theorem aux_le_lem_1607 (hX : aux_sym_217 g + aux_sym_4185 (g + 1) 2 = x) :
    10 ^ 15 ≤ aux_sym_8097 2 x ∧ (0 + 11) ^ (2 * 9) ≤ aux_sym_8097 2 x := by
  have h := (aux_le_lem_6633 hX).1
  have h_step_504 : 2 ^ 64 ≤ aux_sym_8097 1 x := Nat.pow_le_pow_right (n := 2) (by norm_num) (show 64 ≤ x by omega)
  exact ⟨aux_le_lem_7227 (h := 1) ((by norm_num : 10 ^ 15 ≤ 2 ^ 64).trans h_step_504) (by norm_num) le_rfl,
    aux_le_lem_7227 (h := 1) ((by norm_num : (0 + 11) ^ (2 * 9) ≤ 2 ^ 64).trans h_step_504) (by norm_num) le_rfl⟩

theorem aux_le_lem_979 (hX : aux_sym_217 g + aux_sym_4185 (g + 1) 2 = x) : g + 1 + aux_sym_4185 (g + 1) 5 ≤ aux_sym_8097 1 x := by
  have e := aux_eq_lem_2878 hX
  have hm : g + 2 < 2 ^ (g + 2) := Nat.lt_two_pow_self
  have h1 : 1000 * (g + 2) ≤ 2 ^ (10 + (g + 2)) := by
    rw [pow_add]
    exact Nat.mul_le_mul (by norm_num) hm.le
  have h5 : (1000 * (g + 2)) ^ 5 ≤ 2 ^ ((10 + (g + 2)) * 5) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left h1 5
  have hg : g + 1 ≤ (1000 * (g + 2)) ^ 5 := le_trans (by omega) (Nat.le_self_pow (by norm_num) _)
  have hsum : g + 1 + (1000 * (g + 2)) ^ 5 ≤ 2 ^ ((10 + (g + 2)) * 5 + 1) := by
    have e2 : 2 ^ ((10 + (g + 2)) * 5 + 1) = 2 ^ ((10 + (g + 2)) * 5) * 2 := pow_succ _ _
    omega
  have hx : (10 + (g + 2)) * 5 + 1 ≤ x := by rw [e]; nlinarith
  change g + 1 + (1000 * (g + 1 + 1)) ^ 5 ≤ 2 ^ x
  exact hsum.trans (Nat.pow_le_pow_right (by norm_num) hx)

theorem aux_le_lem_4884 (hX : aux_sym_217 g + aux_sym_4185 (g + 1) 2 = x) : size (g + 1 + aux_sym_4185 (g + 1) 5) ≤ aux_sym_8097 3 x :=
  (aux_le_lem_1455 2 (aux_le_lem_979 hX)).trans_eq (aux_eq_lem_6912 1 x 2)

theorem aux_eq_lem_3840 (hX : aux_sym_217 g + aux_sym_4185 (g + 1) 2 = x) : auxDef_13656 g = aux_sym_8097 2 x := by
  rw [auxDef_13656, hX]
  rfl

theorem aux_lem_550 (hX : aux_sym_217 g + aux_sym_4185 (g + 1) 2 = x) : aux_decl_128 g ≤ aux_sym_8097 3 (x + 1) := by
  rw [aux_decl_128, aux_eq_lem_3840 hX]
  exact aux_le_lem_7991 (aux_le_lem_7339 le_rfl le_rfl)

theorem aux_le_lem_5918 (hX : aux_sym_217 g + aux_sym_4185 (g + 1) 2 = x) (hk : k ≤ 5) :
    size (aux_decl_128 g + aux_sym_4185 (aux_decl_128 g) k) ≤ aux_sym_8097 5 (x + 7) := by
  have hR := aux_lem_550 hX
  have aux_sym_10106 := (aux_le_lem_6633 hX).1
  generalize aux_decl_128 g = R at hR ⊢
  rw [aux_sym_4185]
  have hR1 : R + 1 ≤ aux_sym_8097 3 (x + 2) := aux_le_lem_7339 hR le_rfl
  have h_step_47979 : 1000 ≤ aux_sym_8097 3 x := aux_le_lem_8338 (by omega)
  have hm : 1000 * (R + 1) ≤ aux_sym_8097 3 (x + 3) := aux_le_lem_4157 h_step_47979 hR1 (by omega) (by omega)
  have aux_sym_3668 := aux_le_lem_4157 hm hm (by omega : x + 3 + 1 ≤ x + 4) (by omega)
  have h_step_12318 := aux_le_lem_4157 aux_sym_3668 aux_sym_3668 (by omega : x + 4 + 1 ≤ x + 5) (by omega)
  have h_step_21979 : (1000 * (R + 1)) ^ 5 ≤ aux_sym_8097 3 (x + 6) := by
    calc (1000 * (R + 1)) ^ 5 = 1000 * (R + 1) * (1000 * (R + 1)) * (1000 * (R + 1) * (1000 * (R + 1))) *
          (1000 * (R + 1)) := by ring
      _ ≤ aux_sym_8097 3 (x + 6) := aux_le_lem_4157 h_step_12318 hm (by omega) (by omega)
  have aux_sym_1068 : (1000 * (R + 1)) ^ k ≤ aux_sym_8097 3 (x + 6) := (Nat.pow_le_pow_right (by omega) hk).trans h_step_21979
  have hs : R + (1000 * (R + 1)) ^ k ≤ aux_sym_8097 3 (x + 7) := aux_le_lem_5650 hR aux_sym_1068 (by omega) (by omega)
  exact (aux_le_lem_1455 2 hs).trans_eq (aux_eq_lem_6912 3 (x + 7) 2)

theorem aux_le_lem_6675 (hX : aux_sym_217 g + aux_sym_4185 (g + 1) 2 = x) : ((auxDef_14163 g : ℕ+) : ℕ) ≤ 2 ^ aux_sym_8097 4 (x + 2) := by
  rw [auxDef_14163]
  refine (aux_le_lem_7453 (e := 0) (by simp) _).trans (Nat.pow_le_pow_right (by norm_num) ?_)
  have hS := aux_le_lem_4884 hX
  generalize size (g + 1 + aux_sym_4185 (g + 1) 5) = S at hS ⊢
  have aux_sym_2784 : S ≤ aux_sym_8097 4 x := aux_le_lem_7227 hS (by norm_num) le_rfl
  have h2 : 2 ^ S ≤ aux_sym_8097 4 x := aux_le_lem_7991 hS
  rw [Nat.zero_add]
  exact aux_le_lem_4157 (aux_le_lem_4157 (z := x + 1) aux_sym_2784 h2 (by omega) (by omega)) aux_sym_2784 (by omega) (by omega)

theorem aux_le_lem_7212 {e S y : ℕ} (he : e ≤ aux_sym_8097 6 y) (hS : S ≤ aux_sym_8097 5 y) : (e + S * 2 ^ S) * S ≤ aux_sym_8097 6 (y + 3) := by
  have h_step_12023 : S ≤ aux_sym_8097 6 y := aux_le_lem_7227 hS (by norm_num) le_rfl
  have h2 : 2 ^ S ≤ aux_sym_8097 6 y := aux_le_lem_7991 hS
  have h3 : S * 2 ^ S ≤ aux_sym_8097 6 (y + 1) := aux_le_lem_4157 h_step_12023 h2 (by omega) (by omega)
  have h4 : e + S * 2 ^ S ≤ aux_sym_8097 6 (y + 2) := aux_le_lem_5650 he h3 (by omega) (by omega)
  exact aux_le_lem_4157 h4 h_step_12023 (by omega) (by omega)

theorem log_le_lem_562 (hX : aux_sym_217 g + aux_sym_4185 (g + 1) 2 = x) : Nat.log 2 (aux_sym_9147 g : ℕ) ≤ aux_sym_8097 6 (x + 13) := by
  have hC := aux_le_lem_6675 hX
  have hg := (aux_le_lem_6633 hX).2.1
  have aux_sym_2784 := aux_le_lem_5918 hX (k := 4) (by norm_num)
  have aux_sym_4548 := aux_le_lem_5918 hX (k := 5) (by norm_num)
  have hS0 : size (g + 1 + aux_sym_4185 (g + 1) 5) ≤ aux_sym_8097 5 (x + 7) :=
    aux_le_lem_7227 (aux_le_lem_4884 hX) (by norm_num) (by omega)
  have h_step_17493 : aux_sym_8097 4 (x + 2) ≤ aux_sym_8097 6 (x + 7) := aux_le_lem_7227 le_rfl (by norm_num) (by omega)
  apply log_le_lem_791
  rw [aux_sym_9147]
  refine (aux_le_lem_6936 (g + 1) (aux_le_lem_7453 hC _) hC (aux_le_lem_7453 hC _) (aux_le_lem_7453 hC _)).trans
    (Nat.pow_le_pow_right (by norm_num) ?_)
  have aux_sym_755 := aux_le_lem_7212 h_step_17493 aux_sym_2784
  have aux_sym_6595 := aux_le_lem_7212 h_step_17493 aux_sym_4548
  have e0 := aux_le_lem_7212 h_step_17493 hS0
  have h_step_21196 : aux_sym_8097 4 (x + 2) * (g + 1) ≤ aux_sym_8097 6 (x + 8) :=
    aux_le_lem_4157 h_step_17493 (aux_le_lem_8338 (y := x) (by omega)) (by omega) (by omega)
  exact aux_le_lem_5650 (aux_le_lem_5650 (z := x + 12) aux_sym_755 (aux_le_lem_5650 (z := x + 11) h_step_21196 aux_sym_6595 (by omega) (by omega))
    (by omega) (by omega)) e0 (by omega) (by omega)

theorem aux_le_lem_15 (hX : aux_sym_217 g + aux_sym_4185 (g + 1) 2 = x) :
    size (aux_decl_128 g + aux_sym_4185 (aux_decl_128 g) 3) + 2 * Nat.log 2 (aux_sym_9147 g : ℕ) + 4 ≤ aux_sym_8097 6 (x + 16) := by
  have aux_sym_10106 := (aux_le_lem_6633 hX).1
  have h1 : size (aux_decl_128 g + aux_sym_4185 (aux_decl_128 g) 3) ≤ aux_sym_8097 6 (x + 7) :=
    aux_le_lem_7227 (aux_le_lem_5918 hX (k := 3) (by norm_num)) (by norm_num) le_rfl
  have h2 : 2 * Nat.log 2 (aux_sym_9147 g : ℕ) ≤ aux_sym_8097 6 (x + 14) :=
    aux_le_lem_4157 (aux_le_lem_8338 (y := x) (by omega)) (log_le_lem_562 hX) (by omega) (by omega)
  have h3 := aux_le_lem_5650 h1 h2 (by omega : x + 7 + 1 ≤ x + 15) (by omega)
  exact aux_le_lem_5650 h3 (aux_le_lem_8338 (by omega) : 4 ≤ aux_sym_8097 6 x) (by omega) (by omega)

theorem aux_le_lem_9274 (hX : aux_sym_217 g + aux_sym_4185 (g + 1) 2 = x) (n : ℕ) :
    2 ^ (logDef_55 g n + 1) ≤ (n + 2) ^ aux_sym_8097 2 (x + 1) := by
  have h2 : 2 ≤ n + 2 := by omega
  have hl : 2 ^ Nat.log 2 (n + 1) ≤ n + 1 := Nat.pow_log_le_self 2 (by omega)
  have aux_sym_7560 : 2 ^ (Nat.log 2 (n + 1) + 1 + 1) ≤ (n + 2) ^ 2 := by
    rw [pow_succ, pow_succ]
    nlinarith
  have hx : 2 ≤ x := by have := (aux_le_lem_6633 hX).1; omega
  rw [logDef_55, aux_eq_lem_3840 hX, Nat.add_assoc, pow_add]
  refine (Nat.mul_le_mul (aux_le_lem_348 h2 le_rfl) aux_sym_7560).trans ?_
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by omega) (aux_le_lem_5650 (h := 1) le_rfl (aux_le_lem_8338 hx) le_rfl le_rfl)

theorem aux_le_lem_4204 (hF : AuxNs391.auxDef_8382) (hX : aux_sym_217 g + aux_sym_4185 (g + 1) 2 = x) (n : ℕ) :
    10 ^ 15 * (auxDef_5015 (AuxNs391.aux_sym_6031 0)^[9] g (logDef_55 g n) + 1) ^ 5 ≤ (n + 2) ^ aux_sym_8097 2 (x + 10) := by
  obtain ⟨aux_sym_10106, hg, -⟩ := aux_le_lem_6633 hX
  obtain ⟨h_step_8262, hE⟩ := aux_le_lem_1607 hX
  have hP : 2 ≤ n + 2 := by omega
  have hβ : 2 ^ logDef_55 g n ≤ (n + 2) ^ aux_sym_8097 2 (x + 1) :=
    (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ _)).trans (aux_le_lem_9274 hX n)
  have hG := (hF 0).2.1 9 (2 ^ logDef_55 g n)
  rw [auxDef_5015]
  generalize 2 ^ logDef_55 g n = B at hβ hG ⊢
  generalize (0 + 11) ^ (2 * 9) = E at hE hG
  generalize (AuxNs391.aux_sym_6031 0)^[9] B = F at hG ⊢
  have hT : ∀ {c : ℕ}, c ≤ x → c ≤ (n + 2) ^ aux_sym_8097 2 x := fun h => aux_le_lem_8099 hP (aux_le_lem_8338 h)
  have h1 : 0 + B + 2 ≤ (n + 2) ^ aux_sym_8097 2 (x + 2) := by
    rw [Nat.zero_add]
    exact aux_le_lem_6593 (h := 1) hP hβ (hT (by omega)) (by omega) (by omega)
  have h2 : F ≤ (n + 2) ^ aux_sym_8097 2 (x + 3) := hG.trans (aux_le_lem_7094 (h := 0) hP h1 hE (by omega) (by omega))
  have h3 : B * F ≤ (n + 2) ^ aux_sym_8097 2 (x + 4) := aux_le_lem_6768 (h := 1) hP hβ h2 (by omega) (by omega)
  have h4 : 1 + B * F ≤ (n + 2) ^ aux_sym_8097 2 (x + 5) :=
    aux_le_lem_6593 (h := 1) hP (hT (by omega)) h3 (by omega) (by omega)
  have h5 : B * (1 + B * F) ≤ (n + 2) ^ aux_sym_8097 2 (x + 6) := aux_le_lem_6768 (h := 1) hP hβ h4 (by omega) (by omega)
  have h_step_25839 : g + B * (1 + B * F) ≤ (n + 2) ^ aux_sym_8097 2 (x + 7) :=
    aux_le_lem_6593 (h := 1) hP (hT (by omega)) h5 (by omega) (by omega)
  have h7 : g + B * (1 + B * F) + 1 ≤ (n + 2) ^ aux_sym_8097 2 (x + 8) :=
    aux_le_lem_6593 (h := 1) hP h_step_25839 (hT (by omega)) (by omega) (by omega)
  have h_step_21241 : (g + B * (1 + B * F) + 1) ^ 5 ≤ (n + 2) ^ aux_sym_8097 2 (x + 9) :=
    aux_le_lem_7094 (h := 0) hP h7 (aux_le_lem_8338 (by omega) : 5 ≤ aux_sym_8097 2 x) (by omega) (by omega)
  exact aux_le_lem_6768 (h := 1) hP (aux_le_lem_8099 hP h_step_8262) h_step_21241 (by omega) (by omega)

theorem aux_le_lem_8443 {a y : ℕ} (h : 3 * a + 20 ≤ y) : 10 ^ 4 * (a + 1) ^ 3 ≤ aux_sym_8097 1 y := by
  have h1 : a + 1 ≤ 2 ^ (a + 1) := Nat.lt_two_pow_self.le
  change 10 ^ 4 * (a + 1) ^ 3 ≤ 2 ^ y
  calc 10 ^ 4 * (a + 1) ^ 3 ≤ 2 ^ 14 * (2 ^ (a + 1)) ^ 3 :=
        Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_left h1 3)
    _ = 2 ^ (14 + (a + 1) * 3) := by rw [← pow_mul, ← pow_add]
    _ ≤ 2 ^ y := Nat.pow_le_pow_right (by norm_num) (by omega)

end AuxNs4814

open AuxNs4814 in
theorem aux_lem_16492 : AuxNs2703.AuxNs4814 := by
  intro hF g n d c
  obtain ⟨x, hX⟩ : ∃ x, aux_sym_217 g + aux_sym_4185 (g + 1) 2 = x := ⟨_, rfl⟩
  have hc : c ≤ aux_sym_8097 6 (x + 16) := aux_le_lem_15 hX
  have hP : 2 ≤ n + 2 := by omega
  obtain ⟨aux_sym_10106, -, h_step_4520⟩ := aux_le_lem_6633 hX
  have aux_sym_3753 : 1 ≤ (n + 2) ^ aux_sym_8097 2 x := aux_le_lem_8099 hP (aux_le_lem_5702 1 x)
  refine ⟨?_, ?_, ?_⟩
  · have hA := aux_le_lem_4204 hF hX n
    have hr := h_step_4520 g le_rfl
    rw [aux_decl_761, auxDef_4884]
    generalize 10 ^ 15 * (auxDef_5015 (AuxNs391.aux_sym_6031 0)^[9] g (logDef_55 g n) + 1) ^ 5 = A at hA ⊢
    have hB : aux_sym_8097 3 (x + 16) ≤ (n + 2) ^ aux_sym_8097 2 (x + 16) := aux_le_lem_348 hP le_rfl
    have hc3 : c ≤ aux_sym_8097 3 (aux_sym_8097 3 (x + 16)) := hc.trans_eq (aux_eq_lem_6912 3 (x + 16) 3).symm
    have hs : A + aux_sym_8097 3 (x + 16) + 1 ≤ (n + 2) ^ aux_sym_8097 2 (x + 18) :=
      aux_le_lem_6593 (h := 1) hP (aux_le_lem_6593 (h := 1) (z := x + 17) hP hA hB (by omega) (by omega)) aux_sym_3753
        (by omega) (by omega)
    have hx : x + 18 ≤ 10 ^ 11 * (g + 1) ^ 2 := by linarith
    calc aux_sym_8097 3 A + c ≤ aux_sym_8097 3 A + aux_sym_8097 3 (aux_sym_8097 3 (x + 16)) := Nat.add_le_add_left hc3 _
      _ ≤ aux_sym_8097 3 (A + aux_sym_8097 3 (x + 16) + 1) := aux_le_lem_814 2 _ _
      _ ≤ _ := aux_le_lem_1455 3 (hs.trans (Nat.pow_le_pow_right (by omega) (aux_le_lem_1455 2 hx)))
  · have hr := h_step_4520 (g + d) (by omega)
    obtain ⟨y, hY⟩ : ∃ y, x + 3 * (g + d) + 20 = y := ⟨_, rfl⟩
    have hu : 2 ^ (10 ^ 4 * (g + d + 1) ^ 3) ≤ aux_sym_8097 2 y := aux_le_lem_7991 (aux_le_lem_8443 (by omega))
    have hβ : 2 ^ (logDef_55 g n + 1) ≤ (n + 2) ^ aux_sym_8097 2 (y + 1) :=
      (aux_le_lem_9274 hX n).trans (Nat.pow_le_pow_right (by omega) (aux_le_lem_1455 2 (by omega)))
    have hdc : (d + 1) * c ≤ aux_sym_8097 6 (y + 17) :=
      aux_le_lem_4157 (aux_le_lem_8338 (y := y) (by omega)) (hc.trans (aux_le_lem_1455 6 (show x + 16 ≤ y + 16 by omega)))
        (by omega) (by omega)
    have hB : aux_sym_8097 3 (y + 17) ≤ (n + 2) ^ aux_sym_8097 2 (y + 17) := aux_le_lem_348 hP le_rfl
    have h_step_12345 : 1 ≤ (n + 2) ^ aux_sym_8097 2 y := aux_le_lem_8099 hP (aux_le_lem_5702 1 y)
    have hy : y + 19 ≤ 10 ^ 11 * (g + d + 1) ^ 2 := by linarith
    rw [auxDef_2572, auxDef_4884]
    generalize 10 ^ 4 * (g + d + 1) ^ 3 = u at hu ⊢
    generalize logDef_55 g n = β at hβ ⊢
    have hq : 2 ^ (2 ^ u * (β + 1)) ≤ (n + 2) ^ aux_sym_8097 2 (y + 2) := by
      rw [Nat.mul_comm (2 ^ u), pow_mul]
      exact aux_le_lem_7094 (h := 0) hP hβ hu (by omega) (by omega)
    have hs : 2 ^ (2 ^ u * (β + 1)) + aux_sym_8097 3 (y + 17) + 1 ≤ (n + 2) ^ aux_sym_8097 2 (y + 19) :=
      aux_le_lem_6593 (h := 1) hP (aux_le_lem_6593 (h := 1) (z := y + 18) hP hq hB (by omega) (by omega)) h_step_12345
        (by omega) (by omega)
    have e : aux_sym_8097 4 (2 ^ u * (β + 1)) = aux_sym_8097 3 (2 ^ (2 ^ u * (β + 1))) := (aux_eq_lem_6912 1 _ 3).symm
    calc aux_sym_8097 4 (2 ^ u * (β + 1)) + (d + 1) * c
        ≤ aux_sym_8097 3 (2 ^ (2 ^ u * (β + 1))) + aux_sym_8097 3 (aux_sym_8097 3 (y + 17)) :=
          Nat.add_le_add e.le (hdc.trans_eq (aux_eq_lem_6912 3 (y + 17) 3).symm)
      _ ≤ aux_sym_8097 3 (2 ^ (2 ^ u * (β + 1)) + aux_sym_8097 3 (y + 17) + 1) := aux_le_lem_814 2 _ _
      _ ≤ _ := aux_le_lem_1455 3 (hs.trans (Nat.pow_le_pow_right (by omega) (aux_le_lem_1455 2 hy)))
  · rw [auxDef_4884, auxDef_14213]
    obtain ⟨s, hs⟩ : ∃ s, (g + d + 1) ^ 2 = s := ⟨_, rfl⟩
    have hs1 : g + 1 ≤ s := by
      rw [← hs]
      exact le_trans (by omega) (Nat.le_self_pow (by norm_num) _)
    rw [hs]
    have hY : g + 1 ≤ aux_sym_8097 2 (10 ^ 11 * s) := aux_le_lem_8338 (by linarith)
    have hm : (g + 1) * aux_sym_8097 2 (10 ^ 11 * s) ≤ aux_sym_8097 2 (10 ^ 11 * s + 1) :=
      aux_le_lem_4157 (h := 0) hY le_rfl le_rfl le_rfl
    have aux_sym_5944 : 10 ^ 11 * s + 1 ≤ 10 ^ 12 * s := by linarith
    have hg2 : g + 2 ≤ 2 ^ (g + 1) := Nat.lt_two_pow_self
    have h3 : (g + 2) ^ aux_sym_8097 2 (10 ^ 11 * s) ≤ aux_sym_8097 3 (10 ^ 12 * s) := by
      change _ ≤ 2 ^ aux_sym_8097 2 (10 ^ 12 * s)
      calc (g + 2) ^ aux_sym_8097 2 (10 ^ 11 * s) ≤ (2 ^ (g + 1)) ^ aux_sym_8097 2 (10 ^ 11 * s) := Nat.pow_le_pow_left hg2 _
        _ = 2 ^ ((g + 1) * aux_sym_8097 2 (10 ^ 11 * s)) := (pow_mul 2 (g + 1) _).symm
        _ ≤ 2 ^ aux_sym_8097 2 (10 ^ 12 * s) := Nat.pow_le_pow_right (by norm_num) (hm.trans (aux_le_lem_1455 2 aux_sym_5944))
    exact (aux_le_lem_1455 3 h3).trans_eq (aux_eq_lem_6912 3 _ 3)

end aux_sym_5167.AuxNs2703
