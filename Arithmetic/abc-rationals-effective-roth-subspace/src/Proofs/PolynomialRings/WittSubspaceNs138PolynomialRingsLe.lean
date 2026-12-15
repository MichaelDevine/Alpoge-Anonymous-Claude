import Proofs.WittSubspace.WittSubspaceNs138WittSubspace498
import Proofs.WittSubspace.WittSubspaceNs60SubstitutionMvpolyPolyEq

noncomputable section
namespace ExplicitBounds.PolynomialRingsNs1930.WittSubspaceNs138
open Arithmetic2 PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial NumberField Module
open Arithmetic2.WittSubspaceNs70 (logHeightFinrankDef_2 discrLogAbsDef_6)
open Fintype (card)

private theorem polynomial_rings_le_lem_1038 {y i j x z : ℕ} (hy : 2 ≤ y) (hx : x ≤ y ^ i) (hz : z ≤ y ^ j) :
    x + z ≤ y ^ (max i j + 1) := by
  have h1 : y ^ i ≤ y ^ max i j := Nat.pow_le_pow_right (by omega) (le_max_left i j)
  have h2 : y ^ j ≤ y ^ max i j := Nat.pow_le_pow_right (by omega) (le_max_right i j)
  calc x + z ≤ y ^ max i j * 2 := by omega
    _ ≤ y ^ max i j * y := Nat.mul_le_mul_left _ hy
    _ = y ^ (max i j + 1) := (pow_succ y _).symm

private theorem polynomial_rings_le_lem_466 {y x K : ℕ} (hy : 2 ≤ y) (N : ℕ) (hK : N + 3 ≤ K)
    (hx : x ≤ 8 * y ^ N) : x ≤ y ^ K := by
  have h : 2 ^ 3 ≤ y ^ 3 := Nat.pow_le_pow_left hy 3
  calc x ≤ y ^ N * 2 ^ 3 := by omega
    _ ≤ y ^ N * y ^ 3 := Nat.mul_le_mul_left _ h
    _ = y ^ (N + 3) := (pow_add y N 3).symm
    _ ≤ y ^ K := Nat.pow_le_pow_right (by omega) hK

private theorem core_arithmetic_le_lem_5840 {y i j x z : ℕ} (hx : x ≤ y ^ i) (hz : z ≤ y ^ j) :
    x * z ≤ y ^ (i + j) := by
  rw [pow_add]
  exact Nat.mul_le_mul hx hz

private theorem core_arithmetic_le_lem_158 {y i x : ℕ} (hx : x ≤ y ^ i) (c : ℕ) : x ^ c ≤ y ^ (i * c) := by
  rw [pow_mul]
  exact Nat.pow_le_pow_left hx c

private theorem polynomial_rings_le_lem_1922 {y : ℕ} (hy : 2 ≤ y) (x : ℕ) : x ≤ y ^ x :=
  (Nat.lt_pow_self (by omega)).le

private theorem core_arithmetic_le_lem_1690 {y i j x : ℕ} (hy : 1 ≤ y) (hx : x ≤ y ^ i) (h : i ≤ j) :
    x ≤ y ^ j :=
  hx.trans (Nat.pow_le_pow_right hy h)

private theorem polynomial_rings_le_lem_1532 {y : ℕ} (hy : 2 ≤ y) (m : ℕ) : m.factorial ≤ y ^ (m * m) :=
  (Nat.factorial_le_pow m).trans ((Nat.pow_le_pow_left (polynomial_rings_le_lem_1922 hy m) m).trans_eq
    (pow_mul y m m).symm)

private theorem polynomial_rings_le_lem_54 {a : ℕ} {G : ℕ → ℕ} (hG : WittSubspaceNs1180 a G) {Z x c : ℕ}
    (hx : x ≤ (Z + 2) ^ c) (hc : c ≤ (a + 10) ^ 2) : x ≤ G Z :=
  hx.trans ((Nat.pow_le_pow_left (by omega) c).trans
    ((Nat.pow_le_pow_right (by omega) hc).trans (hG.2 Z)))

private theorem abelian_heights_le_lem_120 {a : ℕ} {G : ℕ → ℕ} (hG : WittSubspaceNs1180 a G) (x : ℕ) : x < G x :=
  polynomial_rings_le_lem_54 hG (x := x + 1) (c := 1) (by rw [pow_one]; omega) (Nat.one_le_pow _ _ (by omega))

set_option maxHeartbeats 400000 in
private theorem core_arithmetic_le_lem_6780 {a z d k b a' κ E m ArtinGaloisNs2926 c₀ N₂ Gg CoreArithmeticNs1036 MatrixLinearNs2698 W₀ MatrixLinearNs1132 T A S₀ M : ℕ}
    (hz : 100 ≤ z) (hd : d ≤ z) (hk : k ≤ z) (hb : b ≤ z) (ha' : a' ≤ z) (hκ : κ ≤ z) (hE : E ≤ z)
    (hm : m ≤ z) (h_le_hyp_2696 : ArtinGaloisNs2926 ≤ z) (hc₀ : c₀ ≤ z) (hN₂ : N₂ ≤ z) (h_le_hyp_724 : Gg ≤ z) (h_tendsto_hyp_40 : CoreArithmeticNs1036 ≤ z)
    (hGX : MatrixLinearNs2698 ≤ z) (h_step_hyp_49882 : W₀ = κ * k + ArtinGaloisNs2926 + 2) (h_mem_hyp_3346 : MatrixLinearNs1132 = Gg * (k + 1) + 2 * d)
    (hT : T = k + b * k + (d + 1 + E) * MatrixLinearNs1132 + 2 * W₀) (hA : A = c₀ * T + 1 + a' * W₀ + d * a' * W₀)
    (h_eq_hyp_2056 : S₀ = 4 * d * A * (4 * W₀ * d + 1) ^ a)
    (hM : M = (S₀ + d + 2) * CoreArithmeticNs1036 + (k + 2 + T) + (S₀ + d + 2) + N₂ +
      (k + d * (2 * MatrixLinearNs1132 + W₀ + m * W₀ + 1) + m * m)) :
    4 + 1 + (ArtinGaloisNs2926 + 1) + (8 * E * d ^ 2 + 1) + (N₂ + 1 + (M + 3) * MatrixLinearNs2698) + 3 ≤
      (z + 2) ^ (32 + 10 * a) := by
  have hy : 2 ≤ z + 2 := by omega
  have hy1 : 1 ≤ z + 2 := by omega
  have polynomial_rings_eq_lem_6110 : ∀ x, x ≤ z + 2 → x ≤ (z + 2) ^ 1 := fun x h => by rw [pow_one]; exact h
  have up : ∀ {x i : ℕ}, x ≤ (z + 2) ^ i → ∀ j, i ≤ j → x ≤ (z + 2) ^ j :=
    fun h j hij => core_arithmetic_le_lem_1690 hy1 h hij
  have h_norm_lt_hyp_44 := polynomial_rings_eq_lem_6110 d (by omega)
  have h_step_hyp_56120 := polynomial_rings_eq_lem_6110 k (by omega)
  have h_eq_hyp_5398 := polynomial_rings_eq_lem_6110 (k + 1) (by omega)
  have hbz := polynomial_rings_eq_lem_6110 b (by omega)
  have h_eq_hyp_7546 := polynomial_rings_eq_lem_6110 a' (by omega)
  have h_eq_hyp_7334 := polynomial_rings_eq_lem_6110 κ (by omega)
  have h_eq_hyp_752 := polynomial_rings_eq_lem_6110 E (by omega)
  have h_norm_le_hyp_160 := polynomial_rings_eq_lem_6110 m (by omega)
  have h_eq_hyp_5310 := polynomial_rings_eq_lem_6110 ArtinGaloisNs2926 (by omega)
  have h_eq_hyp_6962 := polynomial_rings_eq_lem_6110 c₀ (by omega)
  have h_step_hyp_62912 := polynomial_rings_eq_lem_6110 N₂ (by omega)
  have h_eq_hyp_8658 := polynomial_rings_eq_lem_6110 Gg (by omega)
  have h_eq_hyp_8216 := polynomial_rings_eq_lem_6110 CoreArithmeticNs1036 (by omega)
  have h_eq_hyp_5484 := polynomial_rings_eq_lem_6110 MatrixLinearNs2698 (by omega)
  have h_eq_hyp_3140 := polynomial_rings_eq_lem_6110 2 (by omega)
  have h_step_hyp_33992 := polynomial_rings_eq_lem_6110 4 (by omega)
  have h_eq_hyp_6814 := polynomial_rings_eq_lem_6110 8 (by omega)
  have h_eq_hyp_2000 := polynomial_rings_eq_lem_6110 1 (by omega)
  have hW : W₀ ≤ (z + 2) ^ 5 := by
    have h1 := up (core_arithmetic_le_lem_5840 h_eq_hyp_7334 h_step_hyp_56120) 2 (by norm_num)
    have h2 := up h_eq_hyp_5310 2 (by norm_num)
    have h3 := up h_eq_hyp_3140 2 (by norm_num)
    exact polynomial_rings_le_lem_466 hy 2 (by omega) (by rw [h_step_hyp_49882]; linarith)
  have hP : MatrixLinearNs1132 ≤ (z + 2) ^ 5 := by
    have h1 := up (core_arithmetic_le_lem_5840 h_eq_hyp_8658 h_eq_hyp_5398) 2 (by norm_num)
    have h2 := up (core_arithmetic_le_lem_5840 h_eq_hyp_3140 h_norm_lt_hyp_44) 2 (by norm_num)
    exact polynomial_rings_le_lem_466 hy 2 (by omega) (by rw [h_mem_hyp_3346]; linarith)
  have hD1 : d + 1 + E ≤ (z + 2) ^ 4 := polynomial_rings_le_lem_466 hy 1 (by omega) (by linarith)
  have h_step_hyp_26376 : T ≤ (z + 2) ^ 12 := by
    have h1 := up h_step_hyp_56120 9 (by norm_num)
    have h2 := up (core_arithmetic_le_lem_5840 hbz h_step_hyp_56120) 9 (by norm_num)
    have h3 := up (core_arithmetic_le_lem_5840 hD1 hP) 9 (by norm_num)
    have h4 := up (core_arithmetic_le_lem_5840 h_eq_hyp_3140 hW) 9 (by norm_num)
    exact polynomial_rings_le_lem_466 hy 9 (by omega) (by rw [hT]; linarith)
  have h_step_hyp_46682 : A ≤ (z + 2) ^ 16 := by
    have h1 := up (core_arithmetic_le_lem_5840 h_eq_hyp_6962 h_step_hyp_26376) 13 (by norm_num)
    have h2 := up h_eq_hyp_2000 13 (by norm_num)
    have h3 := up (core_arithmetic_le_lem_5840 h_eq_hyp_7546 hW) 13 (by norm_num)
    have h4 := up (core_arithmetic_le_lem_5840 (core_arithmetic_le_lem_5840 h_norm_lt_hyp_44 h_eq_hyp_7546) hW) 13 (by norm_num)
    exact polynomial_rings_le_lem_466 hy 13 (by omega) (by rw [hA]; linarith)
  have hV : 4 * W₀ * d + 1 ≤ (z + 2) ^ 10 := by
    have h1 := up (core_arithmetic_le_lem_5840 (core_arithmetic_le_lem_5840 h_step_hyp_33992 hW) h_norm_lt_hyp_44) 7 (by norm_num)
    have h2 := up h_eq_hyp_2000 7 (by norm_num)
    exact polynomial_rings_le_lem_466 hy 7 (by omega) (by linarith)
  have h_le_hyp_3548 : S₀ ≤ (z + 2) ^ (18 + 10 * a) := by
    rw [h_eq_hyp_2056]
    exact up (core_arithmetic_le_lem_5840 (core_arithmetic_le_lem_5840 (core_arithmetic_le_lem_5840 h_step_hyp_33992 h_norm_lt_hyp_44) h_step_hyp_46682) (core_arithmetic_le_lem_158 hV a))
      _ (by omega)
  have h_le_hyp_14140 : S₀ + d + 2 ≤ (z + 2) ^ (21 + 10 * a) := by
    have h2 := up h_norm_lt_hyp_44 (18 + 10 * a) (by omega)
    have h3 := up h_eq_hyp_3140 (18 + 10 * a) (by omega)
    exact polynomial_rings_le_lem_466 hy (18 + 10 * a) (by omega) (by linarith)
  have h_le_hyp_14638 : k + 2 + T ≤ (z + 2) ^ 15 := by
    have h1 := up h_step_hyp_56120 12 (by norm_num)
    have h2 := up h_eq_hyp_3140 12 (by norm_num)
    exact polynomial_rings_le_lem_466 hy 12 (by omega) (by linarith)
  have h_step_hyp_42336 : k + d * (2 * MatrixLinearNs1132 + W₀ + m * W₀ + 1) + m * m ≤ (z + 2) ^ 16 := by
    have core_arithmetic_prop_lem_2620 : 2 * MatrixLinearNs1132 + W₀ + m * W₀ + 1 ≤ (z + 2) ^ 9 := by
      have h1 := up (core_arithmetic_le_lem_5840 h_eq_hyp_3140 hP) 6 (by norm_num)
      have h2 := up hW 6 (by norm_num)
      have h3 := up (core_arithmetic_le_lem_5840 h_norm_le_hyp_160 hW) 6 (by norm_num)
      have h4 := up h_eq_hyp_2000 6 (by norm_num)
      exact polynomial_rings_le_lem_466 hy 6 (by omega) (by linarith)
    have h1 := up (core_arithmetic_le_lem_5840 h_norm_lt_hyp_44 core_arithmetic_prop_lem_2620) 13 (by norm_num)
    have h2 := up h_step_hyp_56120 13 (by norm_num)
    have h3 := up (core_arithmetic_le_lem_5840 h_norm_le_hyp_160 h_norm_le_hyp_160) 13 (by norm_num)
    exact polynomial_rings_le_lem_466 hy 13 (by omega) (by linarith)
  have h_ne_zero_hyp_434 : M ≤ (z + 2) ^ (25 + 10 * a) := by
    have h1 := up (core_arithmetic_le_lem_5840 h_le_hyp_14140 h_eq_hyp_8216) (22 + 10 * a) (by omega)
    have h2 := up h_le_hyp_14638 (22 + 10 * a) (by omega)
    have h3 := up h_le_hyp_14140 (22 + 10 * a) (by omega)
    have h4 := up h_step_hyp_62912 (22 + 10 * a) (by omega)
    have h5 := up h_step_hyp_42336 (22 + 10 * a) (by omega)
    exact polynomial_rings_le_lem_466 hy (22 + 10 * a) (by omega) (by rw [hM]; linarith)
  have hM3 : M + 3 ≤ (z + 2) ^ (28 + 10 * a) := by
    have h1 := up (polynomial_rings_eq_lem_6110 3 (by omega)) (25 + 10 * a) (by omega)
    exact polynomial_rings_le_lem_466 hy (25 + 10 * a) (by omega) (by linarith)
  have h1 := up (core_arithmetic_le_lem_5840 hM3 h_eq_hyp_5484) (29 + 10 * a) (by omega)
  have h2 := up h_step_hyp_33992 (29 + 10 * a) (by omega)
  have h3 := up h_eq_hyp_2000 (29 + 10 * a) (by omega)
  have h4 := up (polynomial_rings_eq_lem_6110 (ArtinGaloisNs2926 + 1) (by omega)) (29 + 10 * a) (by omega)
  have h5 := up (core_arithmetic_le_lem_5840 (core_arithmetic_le_lem_5840 h_eq_hyp_6814 h_eq_hyp_752) (core_arithmetic_le_lem_158 h_norm_lt_hyp_44 2))
    (29 + 10 * a) (by omega)
  have core_arithmetic_eq_lem_23628 := up (polynomial_rings_eq_lem_6110 (N₂ + 1) (by omega)) (29 + 10 * a) (by omega)
  have h7 := up (polynomial_rings_eq_lem_6110 3 (by omega)) (29 + 10 * a) (by omega)
  exact polynomial_rings_le_lem_466 hy (29 + 10 * a) (by omega) (by linarith)

set_option maxHeartbeats 1000000 in
theorem polynomial_rings_eq_lem_478 : IsWittSubspaceLePred122 := by
  intro a G G' core_arithmetic_exists_lem_630 h_finrank_le_hyp_142 wide algebra short bound γ α β σ _ _ _ _ den num e u n k d b a' κ E g Q
    r₁ h_step_hyp_17474 hn hsize hden hnum hr₁
  classical
  have hF : WittSubspaceNs1180 a G := core_arithmetic_exists_lem_630.1
  have hlt : ∀ x, x < G x := abelian_heights_le_lem_120 hF
  have hmono : Monotone G := hF.1
  have hg1 : 1 ≤ g := by omega
  set r : ℝ := min r₁ 1 with h_step_hyp_7974
  have h_ne_zero_hyp_604 : (0 : ℝ) ≤ Q := Nat.cast_nonneg Q
  have hr : 1 ≤ ((Q + 1 : ℕ) : ℝ) * r := by
    push_cast
    rcases min_cases r₁ 1 with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h_step_hyp_7974, h] <;> linarith
  have hr1 : r ≤ 1 := min_le_right _ _
  have hr0 : 0 < r := lt_of_not_ge fun h => by
    have := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (Q + 1) : (0 : ℝ) ≤ ((Q + 1 : ℕ) : ℝ))
    linarith
  let _ : Fintype (WittSubspaceNs86.PolynomialRingsNormsNs2.CardDegStruct σ κ) :=
    @Fintype.ofFinite _ (Finsupp.finite_of_degree_eq κ).to_subtype
  set m : ℕ := Fintype.card (WittSubspaceNs86.PolynomialRingsNormsNs2.CardDegStruct σ κ) with hm
  have h_step_hyp_34698 : m ≤ (κ + 1) ^ Fintype.card σ := WittSubspaceNs86.PolynomialRingsNormsNs2.card_deg_le_lem_6 σ κ
  set c₀ := (algebra d g n k b a' κ E hn).choose with hc₀
  have h_le_hyp_8882 : c₀ ≤ G (d + g + n + k + b + a' + κ + E) :=
    (algebra d g n k b a' κ E hn).choose_spec.1
  set ArtinGaloisNs2926 : ℕ := G (d + m) with h_le_hyp_2696
  have h_le_hyp_9172 : (short d (WittSubspaceNs86.PolynomialRingsNormsNs2.CardDegStruct σ κ)).choose ≤ ArtinGaloisNs2926 :=
    (short d (WittSubspaceNs86.PolynomialRingsNormsNs2.CardDegStruct σ κ)).choose_spec.1
  set N₂ : ℕ := G (g + 1) with hN₂
  set W₀ : ℕ := κ * k + ArtinGaloisNs2926 + 2 with h_step_hyp_49882
  set MatrixLinearNs1132 : ℕ := G g * (k + 1) + 2 * d with h_mem_hyp_3346
  set T : ℕ := k + b * k + (d + 1 + E) * MatrixLinearNs1132 + 2 * W₀ with hT
  set A : ℕ := c₀ * T + 1 + a' * W₀ + d * a' * W₀ with hA
  set Γ : ℕ → ℕ := fun j => 4 * A * (Q + 1) * (4 * W₀ * d * (Q + 1) + 1) ^ j with hΓ
  have h_step_hyp_60140 : ∀ j, (A : ℝ) + W₀ * d * ∑ i ∈ Finset.range j, (Γ i : ℝ) ≤ r / 4 * Γ j :=
    WittSubspaceNs86.PolynomialRingsNormsNs2.sum_le_lem_1278 A W₀ d (Q + 1) hr
  set h_step_hyp_8606 : ℕ := ∑ j ∈ Finset.range d, Γ j with h_le_hyp_496
  set K₁ : ℕ := k + d * (2 * MatrixLinearNs1132 + W₀ + m * W₀ + m.factorial) with hK₁
  set k₀ : ℕ := G (d + g + n + k + b + a' + κ + E + h_step_hyp_8606) with hk₀
  set k' : ℕ := k₀ + k + 2 + T + h_step_hyp_8606 + N₂ + K₁ with hk'
  have h_lt_hyp_1530 : 0 < k' := by omega
  set ρ' := (wide d (WittSubspaceNs612.WittSubspaceNs60.MvpolyPolyAbsStruct12 α β (WittSubspaceNs86.PolynomialRingsNormsNs2.CardDegStruct σ κ))
    (β ⊕ Bool ⊕ (WittSubspaceNs86.PolynomialRingsNormsNs2.CardDegStruct σ κ) ×
        (WittSubspaceNs86.PolynomialRingsNormsNs2.CardDegStruct σ κ)) n (d + 1) k' hn h_lt_hyp_1530).choose with h_le_hyp_10960
  have h_eq_hyp_8320 := (wide d (WittSubspaceNs612.WittSubspaceNs60.MvpolyPolyAbsStruct12 α β (WittSubspaceNs86.PolynomialRingsNormsNs2.CardDegStruct σ
      κ))
    (β ⊕ Bool ⊕ (WittSubspaceNs86.PolynomialRingsNormsNs2.CardDegStruct σ κ) ×
        (WittSubspaceNs86.PolynomialRingsNormsNs2.CardDegStruct σ κ)) n (d + 1) k' hn h_lt_hyp_1530).choose_spec.1
  set X : ℕ := d + Fintype.card (WittSubspaceNs612.WittSubspaceNs60.MvpolyPolyAbsStruct12 α β
      (WittSubspaceNs86.PolynomialRingsNormsNs2.CardDegStruct σ κ)) +
    Fintype.card (β ⊕ Bool ⊕ (WittSubspaceNs86.PolynomialRingsNormsNs2.CardDegStruct σ κ) ×
        (WittSubspaceNs86.PolynomialRingsNormsNs2.CardDegStruct σ κ)) + n +
    (d + 1) with hX
  set R : ℕ := 4 * (Q + 1) * (ArtinGaloisNs2926 + 1) + (8 * E * d ^ 2 + 1) + (N₂ + 1) * (k' + 2) ^ G X with hR
  have h_eq_hyp_8782 : R ≤ (Q + 2) ^ G' g := by
    have hsq : 20 * a + 100 ≤ (a + 10) ^ 2 := by nlinarith only [Nat.zero_le (a * a)]
    have h_le_hyp_10414 : ∀ c, c ≤ 20 * a + 100 → c ≤ (a + 10) ^ 2 := fun c hc => hc.trans hsq
    have hda : d ≤ a := by omega
    have h_step_hyp_40506 : Fintype.card σ ≤ a := by omega
    have matrix_linear_le_lem_662 : g ≤ G g := (hlt g).le
    have h12 : G g ≤ G (G g) := (hlt _).le
    have h23 : G (G g) ≤ G (G (G g)) := (hlt _).le
    have ideal_iff_lem_88 : m ≤ (g + 2) ^ a := h_step_hyp_34698.trans ((Nat.pow_le_pow_left (by omega) _).trans
      (Nat.pow_le_pow_right (by omega) h_step_hyp_40506))
    have hm1 : m ≤ G g := polynomial_rings_le_lem_54 hF ideal_iff_lem_88 (h_le_hyp_10414 _ (by omega))
    have hdm : d + m ≤ G g :=
      polynomial_rings_le_lem_54 hF (polynomial_rings_le_lem_1038 (by omega) (hda.trans (polynomial_rings_le_lem_1922 (by omega) a)) ideal_iff_lem_88)
        (h_le_hyp_10414 _ (by omega))
    have hy0 : d + g + n + k + b + a' + κ + E ≤ G g :=
      polynomial_rings_le_lem_54 hF (c := 2) (by nlinarith only [hsize, Nat.zero_le (g * g)]) (h_le_hyp_10414 _ (by omega))
    have h_le_hyp_8084 : ArtinGaloisNs2926 ≤ G (G g) := hmono hdm
    have h_le_hyp_11702 : c₀ ≤ G (G g) := h_le_hyp_8882.trans (hmono hy0)
    have h_tendsto_hyp_40 : G (d + g + n + k + b + a' + κ + E) ≤ G (G g) := hmono hy0
    have h_le_hyp_12230 : N₂ ≤ G (G g) :=
      hmono (polynomial_rings_le_lem_54 hF (c := 1) (by rw [pow_one]; omega) (h_le_hyp_10414 _ (by omega)))
    have hX2 : X ≤ G (G g) := by
      refine polynomial_rings_le_lem_54 hF (Z := G g) (c := 3) ?_ (h_le_hyp_10414 _ (by omega))
      rw [hX]
      simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, ← hm]
      have hmm := Nat.mul_le_mul hm1 hm1
      have hca : Fintype.card α ≤ G g := by omega
      have hcb : Fintype.card β ≤ G g := by omega
      have matrix_linear_eq_lem_5466 : d ≤ G g := by omega
      have hng : n ≤ G g := by omega
      nlinarith only [hmm, hm1, hca, hcb, matrix_linear_eq_lem_5466, hng]
    have hGX : G X ≤ G (G (G g)) := hmono hX2
    set z := G (G (G g)) with hz
    have h_le_hyp_10926 : 100 ≤ z := polynomial_rings_le_lem_54 hF (Z := G (G g)) (c := 7)
      (le_trans (by norm_num) (Nat.pow_le_pow_left (by omega : 2 ≤ G (G g) + 2) 7))
      (h_le_hyp_10414 _ (by omega))
    obtain ⟨S₀, h_eq_hyp_2056⟩ : ∃ S, S = 4 * d * A * (4 * W₀ * d + 1) ^ a := ⟨_, rfl⟩
    obtain ⟨M, hM⟩ : ∃ M, M = (S₀ + d + 2) * G (d + g + n + k + b + a' + κ + E) + (k + 2 + T) +
        (S₀ + d + 2) + N₂ + (k + d * (2 * MatrixLinearNs1132 + W₀ + m * W₀ + 1) + m * m) := ⟨_, rfl⟩
    obtain ⟨e₃, h_le_hyp_8948⟩ : ∃ e, e = 4 + 1 + (ArtinGaloisNs2926 + 1) + (8 * E * d ^ 2 + 1) + (N₂ + 1 + (M + 3) * G X) :=
      ⟨_, rfl⟩
    have h_le_hyp_5476 : e₃ + 3 ≤ (z + 2) ^ (32 + 10 * a) := by
      rw [h_le_hyp_8948]
      exact core_arithmetic_le_lem_6780 h_le_hyp_10926 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hGX h_step_hyp_49882 h_mem_hyp_3346 hT hA h_eq_hyp_2056 hM
    have core_arithmetic_le_of_exp_norm_lem : G z ≤ G' g :=
      (Function.monotone_iterate_of_id_le (fun x => (hlt x).le) (by norm_num : 4 ≤ 9) g).trans
        (core_arithmetic_exists_lem_630.2 g)
    have hfin : e₃ + 3 ≤ G' g := (polynomial_rings_le_lem_54 hF h_le_hyp_5476 (h_le_hyp_10414 _ (by omega))).trans core_arithmetic_le_of_exp_norm_lem
    have hB : 2 ≤ Q + 2 := by omega
    have hB1 : 1 ≤ Q + 2 := by omega
    have h_step_hyp_18422 : Q + 1 ≤ (Q + 2) ^ 1 := by rw [pow_one]; omega
    have h_le_hyp_496 : h_step_hyp_8606 ≤ S₀ * (Q + 1) ^ (d + 1) := by
      have h_le_hyp_5932 : ∀ j < d, Γ j ≤ 4 * A * (4 * W₀ * d + 1) ^ a * (Q + 1) ^ (d + 1) := by
        intro j hj
        have hx : 4 * W₀ * d * (Q + 1) + 1 ≤ (4 * W₀ * d + 1) * (Q + 1) := by
          rw [add_mul, one_mul]
          exact Nat.add_le_add_left (by omega) _
        have h1 : (4 * W₀ * d * (Q + 1) + 1) ^ j ≤ ((4 * W₀ * d + 1) * (Q + 1)) ^ d :=
          (Nat.pow_le_pow_left hx j).trans (Nat.pow_le_pow_right (by positivity) hj.le)
        have h2 : ((4 * W₀ * d + 1) * (Q + 1)) ^ d ≤ (4 * W₀ * d + 1) ^ a * (Q + 1) ^ d := by
          rw [mul_pow]
          exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) hda)
        calc Γ j = 4 * A * (Q + 1) * (4 * W₀ * d * (Q + 1) + 1) ^ j := rfl
          _ ≤ 4 * A * (Q + 1) * ((4 * W₀ * d + 1) ^ a * (Q + 1) ^ d) :=
            Nat.mul_le_mul_left _ (h1.trans h2)
          _ = 4 * A * (4 * W₀ * d + 1) ^ a * (Q + 1) ^ (d + 1) := by ring
      calc h_step_hyp_8606 ≤ ∑ j ∈ Finset.range d, 4 * A * (4 * W₀ * d + 1) ^ a * (Q + 1) ^ (d + 1) :=
            Finset.sum_le_sum fun j hj => h_le_hyp_5932 j (Finset.mem_range.mp hj)
        _ = S₀ * (Q + 1) ^ (d + 1) := by
            rw [Finset.sum_const, Finset.card_range, smul_eq_mul, h_eq_hyp_2056]
            ring
    have he₁ : h_step_hyp_8606 + 2 ≤ (Q + 2) ^ (S₀ + d + 2) := by
      have h1 := h_le_hyp_496.trans (core_arithmetic_le_lem_5840 (polynomial_rings_le_lem_1922 hB S₀) (core_arithmetic_le_lem_158 h_step_hyp_18422 (d + 1)))
      have h2 : 2 ≤ (Q + 2) ^ 1 := by rw [pow_one]; omega
      exact core_arithmetic_le_lem_1690 hB1 (polynomial_rings_le_lem_1038 hB h1 h2) (by omega)
    have hk₀ : k₀ ≤ (Q + 2) ^ ((S₀ + d + 2) * G (d + g + n + k + b + a' + κ + E)) := by
      rw [pow_mul]
      exact (h_finrank_le_hyp_142 (d + g + n + k + b + a' + κ + E) h_step_hyp_8606).trans (Nat.pow_le_pow_left he₁ _)
    have hK : K₁ ≤ (Q + 2) ^ (k + d * (2 * MatrixLinearNs1132 + W₀ + m * W₀ + 1) + m * m) := by
      have hf : 1 ≤ m.factorial := Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero m)
      have h1 : K₁ ≤ (k + d * (2 * MatrixLinearNs1132 + W₀ + m * W₀ + 1)) * m.factorial := by
        have h2 := Nat.mul_le_mul_left k hf
        have h3 := Nat.mul_le_mul_left (d * (2 * MatrixLinearNs1132 + W₀ + m * W₀)) hf
        rw [hK₁]
        nlinarith only [h2, h3]
      exact h1.trans (core_arithmetic_le_lem_5840 (polynomial_rings_le_lem_1922 hB _) (polynomial_rings_le_lem_1532 hB m))
    have h_le_hyp_5016 : k' + 2 ≤ (Q + 2) ^ (M + 3) := by
      have hM2 : S₀ + d + 2 ≤ M := by rw [hM]; omega
      have h1 := core_arithmetic_le_lem_1690 (j := M) hB1 hk₀ (by rw [hM]; omega)
      have h2 := core_arithmetic_le_lem_1690 (j := M) hB1 (polynomial_rings_le_lem_1922 hB (k + 2 + T)) (by rw [hM]; omega)
      have h3 := core_arithmetic_le_lem_1690 hB1 he₁ hM2
      have h4 := core_arithmetic_le_lem_1690 (j := M) hB1 (polynomial_rings_le_lem_1922 hB N₂) (by rw [hM]; omega)
      have h5 := core_arithmetic_le_lem_1690 (j := M) hB1 hK (by rw [hM]; omega)
      have core_arithmetic_eq_lem_23628 := core_arithmetic_le_lem_1690 (j := M) hB1 (show 2 ≤ (Q + 2) ^ 1 by rw [pow_one]; omega) (by omega)
      exact polynomial_rings_le_lem_466 hB M le_rfl (by rw [hk']; linarith only [h1, h2, h3, h4, h5, core_arithmetic_eq_lem_23628])
    have h_le_hyp_8554 : R ≤ (Q + 2) ^ (e₃ + 3) := by
      have h1 := core_arithmetic_le_lem_1690 (j := e₃) hB1 (core_arithmetic_le_lem_5840 (core_arithmetic_le_lem_5840 (polynomial_rings_le_lem_1922 hB 4) h_step_hyp_18422)
        (polynomial_rings_le_lem_1922 hB (ArtinGaloisNs2926 + 1))) (by rw [h_le_hyp_8948]; omega)
      have h2 := core_arithmetic_le_lem_1690 (j := e₃) hB1 (polynomial_rings_le_lem_1922 hB (8 * E * d ^ 2 + 1))
        (by rw [h_le_hyp_8948]; omega)
      have h3 := core_arithmetic_le_lem_1690 (j := e₃) hB1 (core_arithmetic_le_lem_5840 (polynomial_rings_le_lem_1922 hB (N₂ + 1))
        (core_arithmetic_le_lem_158 h_le_hyp_5016 (G X))) (by rw [h_le_hyp_8948]; omega)
      exact polynomial_rings_le_lem_466 hB e₃ le_rfl ((Nat.add_le_add (Nat.add_le_add h1 h2) h3).trans
        (by linarith only [Nat.zero_le ((Q + 2) ^ e₃)]))
    exact h_le_hyp_8554.trans (Nat.pow_le_pow_right hB1 hfin)
  have h_lt_hyp_1404 : 0 < R := by rw [hR]; positivity
  have h_lt_hyp_346 : (0 : ℝ) < R := Nat.cast_pos.mpr h_lt_hyp_1404
  have h_eq_hyp_1778 : (R : ℝ) = 4 * (Q + 1) * (ArtinGaloisNs2926 + 1) + (8 * E * d ^ 2 + 1) +
      (N₂ + 1) * ((k' : ℝ) + 2) ^ G X := by
    rw [hR]
    push_cast
    ring
  have h_le_hyp_10986 : (0 : ℝ) ≤ (k' : ℝ) + 2 := by have := Nat.cast_nonneg (α := ℝ) k'; linarith
  have h_lt_hyp_2194 : 0 < ρ' := pos_of_mul_pos_right (one_pos.trans_le h_eq_hyp_8320) (pow_nonneg h_le_hyp_10986 _)
  set ρ : ℝ := 1 / R with hρ
  have h_lt_hyp_894 : 0 < ρ := by rw [hρ]; exact one_div_pos.mpr h_lt_hyp_346
  have hR₁ : (0 : ℝ) ≤ 4 * (Q + 1) * (ArtinGaloisNs2926 + 1) := by positivity
  have hR₂ : (0 : ℝ) ≤ 8 * E * d ^ 2 := by positivity
  have h_le_hyp_12424 : (0 : ℝ) ≤ (N₂ + 1) * ((k' : ℝ) + 2) ^ G X :=
    mul_nonneg (by have := Nat.cast_nonneg (α := ℝ) N₂; linarith) (pow_nonneg h_le_hyp_10986 _)
  have h_le_hyp_10326 : ρ ≤ 1 := by
    rw [hρ, div_le_one h_lt_hyp_346, h_eq_hyp_1778]
    linarith
  have h_step_hyp_47754 : ρ ≤ r / (4 * (ArtinGaloisNs2926 + 1)) := by
    rw [hρ, div_le_div_iff₀ h_lt_hyp_346 (by positivity), one_mul]
    have h_step_hyp_53540 : (4 * (Q + 1) * (ArtinGaloisNs2926 + 1) : ℝ) ≤ R := by rw [h_eq_hyp_1778]; linarith
    have h1 : r * (4 * (Q + 1) * (ArtinGaloisNs2926 + 1)) ≤ r * R := mul_le_mul_of_nonneg_left h_step_hyp_53540 hr0.le
    have h2 : (1 : ℝ) ≤ (Q + 1) * r := by exact_mod_cast hr
    have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 4 * (ArtinGaloisNs2926 + 1))
    linarith
  have h_step_hyp_31890 : ρ ≤ 1 / (8 * E * d ^ 2 + 1) := by
    rw [hρ]
    refine one_div_le_one_div_of_le (by positivity) ?_
    rw [h_eq_hyp_1778]
    linarith
  have h_le_hyp_12874 : ρ ≤ ρ' / (N₂ + 1) := by
    rw [hρ, div_le_div_iff₀ h_lt_hyp_346 (by positivity), one_mul]
    have h1 : ((N₂ + 1) * ((k' : ℝ) + 2) ^ G X : ℝ) ≤ R := by rw [h_eq_hyp_1778]; linarith
    have h2 := mul_le_mul_of_nonneg_left h1 h_lt_hyp_2194.le
    have h3 := mul_le_mul_of_nonneg_left h_eq_hyp_8320 (by positivity : (0 : ℝ) ≤ N₂ + 1)
    linarith
  refine ⟨ρ, ?_, witt_subspace_prop_of_mvpoly_poly_lem_184 WittSubspaceNs612.WittSubspaceNs60.witt_subspace_eq_lem_1452 hlt wide algebra
    short bound den num e u hn hg1 (by omega) (by omega) hden hnum hr0 hr1 (min_le_left _ _) h_le_hyp_9172
    h_step_hyp_49882 h_mem_hyp_3346 hT hA h_step_hyp_60140 hK₁ le_rfl h_lt_hyp_1530 h_lt_hyp_894 h_le_hyp_10326 h_step_hyp_47754 h_step_hyp_31890 h_le_hyp_12874⟩
  rw [hρ, mul_one_div, le_div_iff₀ h_lt_hyp_346, one_mul]
  exact_mod_cast h_eq_hyp_8782

end ExplicitBounds.PolynomialRingsNs1930.WittSubspaceNs138
