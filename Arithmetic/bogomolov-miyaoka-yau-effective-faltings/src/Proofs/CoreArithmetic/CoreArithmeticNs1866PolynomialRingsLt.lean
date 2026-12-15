import Proofs.WittSubspace.ConeConvexMeasureNs16
import Proofs.ArtinGalois.ConePlace

namespace Arithmetic2.MilnorWood.Cone.CoreArithmeticNs1866
open Arithmetic2.V.EffectiveForm

private theorem polynomial_rings_lt_lem_234 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (b : ℕ) : b < G b := by
  have : b + 2 ≤ (b + 2) ^ (b + 2) := Nat.le_self_pow (by omega) _
  have := hG.2 b; omega

private theorem core_arithmetic_le_lem_262 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (i b : ℕ) : b ≤ G^[i] b := by
  induction i with
  | zero => exact le_rfl
  | succ i ih => rw [Function.iterate_succ_apply']; exact ih.trans (polynomial_rings_lt_lem_234 hG _).le

private theorem combinatorics_graph_le_lem_1586 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) {i j b b' : ℕ} (hij : i ≤ j) (hb : b ≤ b') :
    G^[i] b ≤ G^[j] b' := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [Function.iterate_add_apply]
  exact hG.1.iterate i (hb.trans (core_arithmetic_le_lem_262 hG k b'))

private theorem abelian_heights_le_lem_4 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) {i j b x : ℕ} (hx : x ≤ G^[i] b) (hij : i ≤ j) : x ≤ G^[j] b :=
  hx.trans (combinatorics_graph_le_lem_1586 hG hij le_rfl)

private theorem core_arithmetic_le_lem_1470 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) {i b x y : ℕ} (hx : x ≤ G^[i] b + 2) (hy : y ≤ G^[i] b + 2) :
    x ^ y ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  exact ((Nat.pow_le_pow_left hx y).trans (Nat.pow_le_pow_right (by omega) hy)).trans (hG.2 _)

private theorem artin_galois_le_of_nat_deg_lem {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) {i b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[i] b) :
    x ^ y ≤ G^[i + 1] b := core_arithmetic_le_lem_1470 hG (by omega) (by omega)

private theorem tensor_liouville_le_lem_8 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) {i b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[i] b) :
    x * y ≤ G^[i + 1] b :=
  le_trans (by nlinarith [Nat.mul_le_mul hx hy]) (core_arithmetic_le_lem_1470 hG (i := i) (b := b) (y := 2) le_rfl (by omega))

private theorem log_le_lem_14 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) {i b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[i] b) :
    x + y ≤ G^[i + 1] b :=
  le_trans (by nlinarith) (core_arithmetic_le_lem_1470 hG (i := i) (b := b) (y := 2) le_rfl (by omega))

private theorem core_arithmetic_le_lem_62 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) {i b x : ℕ} (hx : x ≤ G^[i] b) :
    x.factorial ≤ G^[i + 1] b :=
  x.factorial_le_pow.trans (artin_galois_le_of_nat_deg_lem hG hx hx)

private theorem abelian_heights_le_lem_2 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) {i b x : ℕ} (hx : x ≤ G^[i] b) : G x ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  exact hG.1 hx

private theorem core_arithmetic_le_lem_6184 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) {s : ℕ} (hs : 1 ≤ s) : s + 5 ≤ G s := by
  refine le_trans ?_ (hG.2 s)
  have h2 : (s + 2) ^ 2 ≤ (s + 2) ^ (s + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  nlinarith

theorem core_arithmetic_le_lem_1374 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) {Q : System} {s n i : ℕ} (hQ : Q.PolynomialRingsNs10 s) (hn : n ≤ s)
    (hi : i ≤ (n + 3) * Q.W) (hW : 0 < Q.W) :
    0 < (s * ((n + 5) * Q.E + 1) * Q.artinGaloisDef_40 s + (n + 5) * Q.E + 1) * Q.W ∧
    0 < (s * ((n + 5) * Q.E + 1) * Q.artinGaloisDef_40 s + i) * Q.W ∧
    s * ((s * ((n + 5) * Q.E + 1) * Q.artinGaloisDef_40 s + (n + 5) * Q.E + 1) * Q.W) ≤
      (s + 1) * ((s * ((n + 5) * Q.E + 1) * Q.artinGaloisDef_40 s + i) * Q.W) ∧
    (s * ((n + 5) * Q.E + 1) * Q.artinGaloisDef_40 s + (n + 5) * Q.E + 1) * Q.W ≤ G^[10] s ∧
    G (s + Q.W + (s * ((n + 5) * Q.E + 1) * Q.artinGaloisDef_40 s + i) * Q.W) ≤ G^[10] s ∧
    ∀ L ≤ G^[11] s, (s * ((n + 5) * Q.E + 1) * Q.artinGaloisDef_40 s + (n + 5) * Q.E + 1) * Q.W * L +
      (s * ((n + 5) * Q.E + 1) * Q.artinGaloisDef_40 s + i) * Q.W * L + L ≤ G^[14] s := by
  obtain ⟨log_height_finrank_log_le_lem_8, -⟩ := hQ
  have hWs : Q.W ≤ s := by omega
  have h_supp_mem_hyp_60 : Q.N ≤ s := by omega
  have h_step_hyp_53932 : Q.E ≤ s := by omega
  have hs1 : 1 ≤ s := by omega
  have h_lt_hyp_1682 : 0 < Q.artinGaloisDef_40 s := Nat.mul_pos hW (Nat.factorial_pos _)
  set K := (n + 5) * Q.E + 1 with hK
  set lv := Q.artinGaloisDef_40 s with hlv
  have artin_galois_eq_lem_1364 : s + 5 ≤ G^[1] s := core_arithmetic_le_lem_6184 hG hs1
  have l1 : ∀ x, x ≤ s + 5 → x ≤ G^[1] s := fun x hx => hx.trans artin_galois_eq_lem_1364
  have hA1 : (Q.N + 1) ^ (s + 1) ≤ G^[2] s := artin_galois_le_of_nat_deg_lem hG (l1 _ (by omega)) (l1 _ (by omega))
  have hA2 : (Q.N + 1) ^ (s + 1) * (s + 1) ≤ G^[3] s := tensor_liouville_le_lem_8 hG hA1 (abelian_heights_le_lem_4 hG (l1 _ (by omega)) (by norm_num))
  have val_fld_2980 : ((Q.N + 1) ^ (s + 1) * (s + 1)).factorial ≤ G^[4] s := core_arithmetic_le_lem_62 hG hA2
  have hL : lv ≤ G^[5] s := tensor_liouville_le_lem_8 hG (abelian_heights_le_lem_4 hG (l1 _ (by omega)) (by norm_num)) val_fld_2980
  have hK1 : (n + 5) * Q.E ≤ G^[2] s := tensor_liouville_le_lem_8 hG (l1 _ (by omega)) (l1 _ (by omega))
  have hK2 : K ≤ G^[3] s := log_le_lem_14 hG hK1 (abelian_heights_le_lem_4 hG (l1 _ (by omega)) (by norm_num))
  have matrix_eq_zero_lem_168 : s * K ≤ G^[4] s := tensor_liouville_le_lem_8 hG (abelian_heights_le_lem_4 hG (l1 _ (by omega)) (by norm_num)) hK2
  have h_le_hyp_7098 : s * K * lv ≤ G^[6] s := tensor_liouville_le_lem_8 hG (abelian_heights_le_lem_4 hG matrix_eq_zero_lem_168 (by norm_num)) hL
  have hM1 : s * K * lv + (n + 5) * Q.E + 1 ≤ G^[7] s := by
    have := log_le_lem_14 hG h_le_hyp_7098 (abelian_heights_le_lem_4 hG hK2 (by norm_num))
    rw [hK] at this; omega
  have hM : (s * K * lv + (n + 5) * Q.E + 1) * Q.W ≤ G^[8] s :=
    tensor_liouville_le_lem_8 hG hM1 (abelian_heights_le_lem_4 hG (l1 _ (by omega)) (by norm_num))
  have norm_le_lem_352 : i ≤ G^[6] s := abelian_heights_le_lem_4 hG (hi.trans (tensor_liouville_le_lem_8 hG (l1 _ (by omega)) (l1 _ (by omega)))) (by norm_num)
  have he : (s * K * lv + i) * Q.W ≤ G^[8] s :=
    tensor_liouville_le_lem_8 hG (log_le_lem_14 hG h_le_hyp_7098 norm_le_lem_352) (abelian_heights_le_lem_4 hG (l1 _ (by omega)) (by norm_num))
  have h_step_hyp_26304 : s + Q.W + (s * K * lv + i) * Q.W ≤ G^[9] s :=
    log_le_lem_14 hG (abelian_heights_le_lem_4 hG (log_le_lem_14 hG (l1 _ (by omega)) (l1 _ (by omega))) (by norm_num)) he
  refine ⟨Nat.mul_pos (by omega) hW, Nat.mul_pos ?_ hW, ?_, abelian_heights_le_lem_4 hG hM (by norm_num), abelian_heights_le_lem_2 hG h_step_hyp_26304, ?_⟩
  · have : 0 < s * K * lv := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) h_lt_hyp_1682
    omega
  · have h1 : s * K ≤ s * K * lv := Nat.le_mul_of_pos_right _ h_lt_hyp_1682
    have h2 : s * (s * K * lv + (n + 5) * Q.E + 1) ≤ (s + 1) * (s * K * lv + i) := by
      have : s * (s * K * lv + (n + 5) * Q.E + 1) = s * (s * K * lv) + s * K := by rw [hK]; ring
      rw [this]; nlinarith
    calc s * ((s * K * lv + (n + 5) * Q.E + 1) * Q.W) = s * (s * K * lv + (n + 5) * Q.E + 1) * Q.W := by ring
      _ ≤ (s + 1) * (s * K * lv + i) * Q.W := Nat.mul_le_mul_right _ h2
      _ = (s + 1) * ((s * K * lv + i) * Q.W) := by ring
  · intro L val_fld_4274
    have h_eq_hyp_9442 := abelian_heights_le_lem_4 hG hM (show 8 ≤ 11 by norm_num)
    have h_le_hyp_10362 := abelian_heights_le_lem_4 hG he (show 8 ≤ 11 by norm_num)
    have := log_le_lem_14 hG (log_le_lem_14 hG (tensor_liouville_le_lem_8 hG h_eq_hyp_9442 val_fld_4274) (tensor_liouville_le_lem_8 hG h_le_hyp_10362 val_fld_4274)) (abelian_heights_le_lem_4 hG val_fld_4274 (show 11 ≤ 13 by norm_num))
    exact this

end Arithmetic2.MilnorWood.Cone.CoreArithmeticNs1866
