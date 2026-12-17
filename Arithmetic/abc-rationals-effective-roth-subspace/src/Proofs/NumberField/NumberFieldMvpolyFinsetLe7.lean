import Proofs.WittVector.WittNumberFieldMvpoly57
import Proofs.NumberField.NumberFieldPlaceMvpolyEq36

noncomputable section
namespace aux_sym_4781.aux_sym_9190.AuxNs896
open aux_sym_5167 aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial NumberField Module
open aux_sym_5167.aux_sym_349 (aux_sym_2211 aux_sym_7133)
open Fintype (card)

private theorem aux_le_lem_5692 {y i j x z : ℕ} (hy : 2 ≤ y) (hx : x ≤ y ^ i) (hz : z ≤ y ^ j) :
    x + z ≤ y ^ (max i j + 1) := by
  have h1 : y ^ i ≤ y ^ max i j := Nat.pow_le_pow_right (by omega) (le_max_left i j)
  have h2 : y ^ j ≤ y ^ max i j := Nat.pow_le_pow_right (by omega) (le_max_right i j)
  calc x + z ≤ y ^ max i j * 2 := by omega
    _ ≤ y ^ max i j * y := Nat.mul_le_mul_left _ hy
    _ = y ^ (max i j + 1) := (pow_succ y _).symm

private theorem aux_le_lem_2574 {y x K : ℕ} (hy : 2 ≤ y) (N : ℕ) (hK : N + 3 ≤ K)
    (hx : x ≤ 8 * y ^ N) : x ≤ y ^ K := by
  have h : 2 ^ 3 ≤ y ^ 3 := Nat.pow_le_pow_left hy 3
  calc x ≤ y ^ N * 2 ^ 3 := by omega
    _ ≤ y ^ N * y ^ 3 := Nat.mul_le_mul_left _ h
    _ = y ^ (N + 3) := (pow_add y N 3).symm
    _ ≤ y ^ K := Nat.pow_le_pow_right (by omega) hK

private theorem aux_le_lem_9205 {y i j x z : ℕ} (hx : x ≤ y ^ i) (hz : z ≤ y ^ j) :
    x * z ≤ y ^ (i + j) := by
  rw [pow_add]
  exact Nat.mul_le_mul hx hz

private theorem aux_le_lem_183 {y i x : ℕ} (hx : x ≤ y ^ i) (c : ℕ) : x ^ c ≤ y ^ (i * c) := by
  rw [pow_mul]
  exact Nat.pow_le_pow_left hx c

private theorem aux_le_lem_10504 {y : ℕ} (hy : 2 ≤ y) (x : ℕ) : x ≤ y ^ x :=
  (Nat.lt_pow_self (by omega)).le

private theorem aux_le_lem_2470 {y i j x : ℕ} (hy : 1 ≤ y) (hx : x ≤ y ^ i) (h : i ≤ j) :
    x ≤ y ^ j :=
  hx.trans (Nat.pow_le_pow_right hy h)

private theorem aux_le_lem_8439 {y : ℕ} (hy : 2 ≤ y) (m : ℕ) : m.factorial ≤ y ^ (m * m) :=
  (Nat.factorial_le_pow m).trans ((Nat.pow_le_pow_left (aux_le_lem_10504 hy m) m).trans_eq
    (pow_mul y m m).symm)

private theorem aux_le_lem_253 {a : ℕ} {G : ℕ → ℕ} (hG : AuxNs6762 a G) {Z x c : ℕ}
    (hx : x ≤ (Z + 2) ^ c) (hc : c ≤ (a + 10) ^ 2) : x ≤ G Z :=
  hx.trans ((Nat.pow_le_pow_left (by omega) c).trans
    ((Nat.pow_le_pow_right (by omega) hc).trans (hG.2 Z)))

private theorem aux_lem_3255 {a : ℕ} {G : ℕ → ℕ} (hG : AuxNs6762 a G) (x : ℕ) : x < G x :=
  aux_le_lem_253 hG (x := x + 1) (c := 1) (by rw [pow_one]; omega) (Nat.one_le_pow _ _ (by omega))

set_option maxHeartbeats 400000 in
private theorem aux_lem_33159 {a z d k b a' κ E m aux_sym_10149 c₀ N₂ Gg aux_sym_2617 aux_sym_10074 W₀ aux_sym_4373 T A S₀ M : ℕ}
    (hz : 100 ≤ z) (hd : d ≤ z) (hk : k ≤ z) (hb : b ≤ z) (ha' : a' ≤ z) (hκ : κ ≤ z) (hE : E ≤ z)
    (hm : m ≤ z) (h_step_9951 : aux_sym_10149 ≤ z) (hc₀ : c₀ ≤ z) (hN₂ : N₂ ≤ z) (h_step_2695 : Gg ≤ z) (h_step_17485 : aux_sym_2617 ≤ z)
    (hGX : aux_sym_10074 ≤ z) (h_step_44149 : W₀ = κ * k + aux_sym_10149 + 2) (h_step_43576 : aux_sym_4373 = Gg * (k + 1) + 2 * d)
    (hT : T = k + b * k + (d + 1 + E) * aux_sym_4373 + 2 * W₀) (hA : A = c₀ * T + 1 + a' * W₀ + d * a' * W₀)
    (h_step_11691 : S₀ = 4 * d * A * (4 * W₀ * d + 1) ^ a)
    (hM : M = (S₀ + d + 2) * aux_sym_2617 + (k + 2 + T) + (S₀ + d + 2) + N₂ +
      (k + d * (2 * aux_sym_4373 + W₀ + m * W₀ + 1) + m * m)) :
    4 + 1 + (aux_sym_10149 + 1) + (8 * E * d ^ 2 + 1) + (N₂ + 1 + (M + 3) * aux_sym_10074) + 3 ≤
      (z + 2) ^ (32 + 10 * a) := by
  have hy : 2 ≤ z + 2 := by omega
  have hy1 : 1 ≤ z + 2 := by omega
  have aux_sym_9077 : ∀ x, x ≤ z + 2 → x ≤ (z + 2) ^ 1 := fun x h => by rw [pow_one]; exact h
  have up : ∀ {x i : ℕ}, x ≤ (z + 2) ^ i → ∀ j, i ≤ j → x ≤ (z + 2) ^ j :=
    fun h j hij => aux_le_lem_2470 hy1 h hij
  have h_step_24935 := aux_sym_9077 d (by omega)
  have h_step_49685 := aux_sym_9077 k (by omega)
  have h_step_31111 := aux_sym_9077 (k + 1) (by omega)
  have hbz := aux_sym_9077 b (by omega)
  have h_step_43236 := aux_sym_9077 a' (by omega)
  have h_step_41994 := aux_sym_9077 κ (by omega)
  have h_step_4522 := aux_sym_9077 E (by omega)
  have h_step_51707 := aux_sym_9077 m (by omega)
  have h_step_30659 := aux_sym_9077 aux_sym_10149 (by omega)
  have h_step_39929 := aux_sym_9077 c₀ (by omega)
  have h_step_55697 := aux_sym_9077 N₂ (by omega)
  have h_step_49445 := aux_sym_9077 Gg (by omega)
  have h_step_47117 := aux_sym_9077 aux_sym_2617 (by omega)
  have h_step_31575 := aux_sym_9077 aux_sym_10074 (by omega)
  have h_step_17944 := aux_sym_9077 2 (by omega)
  have h_step_29955 := aux_sym_9077 4 (by omega)
  have h_step_39084 := aux_sym_9077 8 (by omega)
  have h_step_11251 := aux_sym_9077 1 (by omega)
  have hW : W₀ ≤ (z + 2) ^ 5 := by
    have h1 := up (aux_le_lem_9205 h_step_41994 h_step_49685) 2 (by norm_num)
    have h2 := up h_step_30659 2 (by norm_num)
    have h3 := up h_step_17944 2 (by norm_num)
    exact aux_le_lem_2574 hy 2 (by omega) (by rw [h_step_44149]; linarith)
  have hP : aux_sym_4373 ≤ (z + 2) ^ 5 := by
    have h1 := up (aux_le_lem_9205 h_step_49445 h_step_31111) 2 (by norm_num)
    have h2 := up (aux_le_lem_9205 h_step_17944 h_step_24935) 2 (by norm_num)
    exact aux_le_lem_2574 hy 2 (by omega) (by rw [h_step_43576]; linarith)
  have hD1 : d + 1 + E ≤ (z + 2) ^ 4 := aux_le_lem_2574 hy 1 (by omega) (by linarith)
  have h_step_23329 : T ≤ (z + 2) ^ 12 := by
    have h1 := up h_step_49685 9 (by norm_num)
    have h2 := up (aux_le_lem_9205 hbz h_step_49685) 9 (by norm_num)
    have h3 := up (aux_le_lem_9205 hD1 hP) 9 (by norm_num)
    have h4 := up (aux_le_lem_9205 h_step_17944 hW) 9 (by norm_num)
    exact aux_le_lem_2574 hy 9 (by omega) (by rw [hT]; linarith)
  have h_step_41257 : A ≤ (z + 2) ^ 16 := by
    have h1 := up (aux_le_lem_9205 h_step_39929 h_step_23329) 13 (by norm_num)
    have h2 := up h_step_11251 13 (by norm_num)
    have h3 := up (aux_le_lem_9205 h_step_43236 hW) 13 (by norm_num)
    have h4 := up (aux_le_lem_9205 (aux_le_lem_9205 h_step_24935 h_step_43236) hW) 13 (by norm_num)
    exact aux_le_lem_2574 hy 13 (by omega) (by rw [hA]; linarith)
  have hV : 4 * W₀ * d + 1 ≤ (z + 2) ^ 10 := by
    have h1 := up (aux_le_lem_9205 (aux_le_lem_9205 h_step_29955 hW) h_step_24935) 7 (by norm_num)
    have h2 := up h_step_11251 7 (by norm_num)
    exact aux_le_lem_2574 hy 7 (by omega) (by linarith)
  have h_step_12928 : S₀ ≤ (z + 2) ^ (18 + 10 * a) := by
    rw [h_step_11691]
    exact up (aux_le_lem_9205 (aux_le_lem_9205 (aux_le_lem_9205 h_step_29955 h_step_24935) h_step_41257) (aux_le_lem_183 hV a))
      _ (by omega)
  have h_step_51099 : S₀ + d + 2 ≤ (z + 2) ^ (21 + 10 * a) := by
    have h2 := up h_step_24935 (18 + 10 * a) (by omega)
    have h3 := up h_step_17944 (18 + 10 * a) (by omega)
    exact aux_le_lem_2574 hy (18 + 10 * a) (by omega) (by linarith)
  have h_step_52992 : k + 2 + T ≤ (z + 2) ^ 15 := by
    have h1 := up h_step_49685 12 (by norm_num)
    have h2 := up h_step_17944 12 (by norm_num)
    exact aux_le_lem_2574 hy 12 (by omega) (by linarith)
  have h_step_37356 : k + d * (2 * aux_sym_4373 + W₀ + m * W₀ + 1) + m * m ≤ (z + 2) ^ 16 := by
    have aux_sym_7472 : 2 * aux_sym_4373 + W₀ + m * W₀ + 1 ≤ (z + 2) ^ 9 := by
      have h1 := up (aux_le_lem_9205 h_step_17944 hP) 6 (by norm_num)
      have h2 := up hW 6 (by norm_num)
      have h3 := up (aux_le_lem_9205 h_step_51707 hW) 6 (by norm_num)
      have h4 := up h_step_11251 6 (by norm_num)
      exact aux_le_lem_2574 hy 6 (by omega) (by linarith)
    have h1 := up (aux_le_lem_9205 h_step_24935 aux_sym_7472) 13 (by norm_num)
    have h2 := up h_step_49685 13 (by norm_num)
    have h3 := up (aux_le_lem_9205 h_step_51707 h_step_51707) 13 (by norm_num)
    exact aux_le_lem_2574 hy 13 (by omega) (by linarith)
  have h_step_12873 : M ≤ (z + 2) ^ (25 + 10 * a) := by
    have h1 := up (aux_le_lem_9205 h_step_51099 h_step_47117) (22 + 10 * a) (by omega)
    have h2 := up h_step_52992 (22 + 10 * a) (by omega)
    have h3 := up h_step_51099 (22 + 10 * a) (by omega)
    have h4 := up h_step_55697 (22 + 10 * a) (by omega)
    have h5 := up h_step_37356 (22 + 10 * a) (by omega)
    exact aux_le_lem_2574 hy (22 + 10 * a) (by omega) (by rw [hM]; linarith)
  have hM3 : M + 3 ≤ (z + 2) ^ (28 + 10 * a) := by
    have h1 := up (aux_sym_9077 3 (by omega)) (25 + 10 * a) (by omega)
    exact aux_le_lem_2574 hy (25 + 10 * a) (by omega) (by linarith)
  have h1 := up (aux_le_lem_9205 hM3 h_step_31575) (29 + 10 * a) (by omega)
  have h2 := up h_step_29955 (29 + 10 * a) (by omega)
  have h3 := up h_step_11251 (29 + 10 * a) (by omega)
  have h4 := up (aux_sym_9077 (aux_sym_10149 + 1) (by omega)) (29 + 10 * a) (by omega)
  have h5 := up (aux_le_lem_9205 (aux_le_lem_9205 h_step_39084 h_step_4522) (aux_le_lem_183 h_step_24935 2))
    (29 + 10 * a) (by omega)
  have aux_sym_10106 := up (aux_sym_9077 (N₂ + 1) (by omega)) (29 + 10 * a) (by omega)
  have h7 := up (aux_sym_9077 3 (by omega)) (29 + 10 * a) (by omega)
  exact aux_le_lem_2574 hy (29 + 10 * a) (by omega) (by linarith)

set_option maxHeartbeats 1000000 in
theorem aux_lem_2369 : auxDef_7955 := by
  intro a G G' aux_sym_5024 h_step_47766 wide algebra short bound γ α β σ _ _ _ _ den num e u n k d b a' κ E g Q
    r₁ h_step_15412 hn hsize hden hnum hr₁
  classical
  have hF : AuxNs6762 a G := aux_sym_5024.1
  have hlt : ∀ x, x < G x := aux_lem_3255 hF
  have hmono : Monotone G := hF.1
  have hg1 : 1 ≤ g := by omega
  set r : ℝ := min r₁ 1 with h_step_7004
  have h_step_17208 : (0 : ℝ) ≤ Q := Nat.cast_nonneg Q
  have hr : 1 ≤ ((Q + 1 : ℕ) : ℝ) * r := by
    push_cast
    rcases min_cases r₁ 1 with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h_step_7004, h] <;> linarith
  have hr1 : r ≤ 1 := min_le_right _ _
  have hr0 : 0 < r := lt_of_not_ge fun h => by
    have := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (Q + 1) : (0 : ℝ) ≤ ((Q + 1 : ℕ) : ℝ))
    linarith
  let _ : Fintype (AuxNs508.AuxNs986.auxDef_3300 σ κ) :=
    @Fintype.ofFinite _ (Finsupp.finite_of_degree_eq κ).to_subtype
  set m : ℕ := Fintype.card (AuxNs508.AuxNs986.auxDef_3300 σ κ) with hm
  have h_step_30578 : m ≤ (κ + 1) ^ Fintype.card σ := AuxNs508.AuxNs986.card_le_lem_298 σ κ
  set c₀ := (algebra d g n k b a' κ E hn).choose with hc₀
  have h_step_31822 : c₀ ≤ G (d + g + n + k + b + a' + κ + E) :=
    (algebra d g n k b a' κ E hn).choose_spec.1
  set aux_sym_10149 : ℕ := G (d + m) with h_step_9951
  have h_step_32698 : (short d (AuxNs508.AuxNs986.auxDef_3300 σ κ)).choose ≤ aux_sym_10149 :=
    (short d (AuxNs508.AuxNs986.auxDef_3300 σ κ)).choose_spec.1
  set N₂ : ℕ := G (g + 1) with hN₂
  set W₀ : ℕ := κ * k + aux_sym_10149 + 2 with h_step_44149
  set aux_sym_4373 : ℕ := G g * (k + 1) + 2 * d with h_step_43576
  set T : ℕ := k + b * k + (d + 1 + E) * aux_sym_4373 + 2 * W₀ with hT
  set A : ℕ := c₀ * T + 1 + a' * W₀ + d * a' * W₀ with hA
  set Γ : ℕ → ℕ := fun j => 4 * A * (Q + 1) * (4 * W₀ * d * (Q + 1) + 1) ^ j with hΓ
  have h_step_53244 : ∀ j, (A : ℝ) + W₀ * d * ∑ i ∈ Finset.range j, (Γ i : ℝ) ≤ r / 4 * Γ j :=
    AuxNs508.AuxNs986.aux_lem_27651 A W₀ d (Q + 1) hr
  set h_step_7577 : ℕ := ∑ j ∈ Finset.range d, Γ j with h_step_1760
  set K₁ : ℕ := k + d * (2 * aux_sym_4373 + W₀ + m * W₀ + m.factorial) with hK₁
  set k₀ : ℕ := G (d + g + n + k + b + a' + κ + E + h_step_7577) with hk₀
  set k' : ℕ := k₀ + k + 2 + T + h_step_7577 + N₂ + K₁ with hk'
  have h_step_37228 : 0 < k' := by omega
  set ρ' := (wide d (aux_sym_5681.aux_sym_309.auxDef_3118 α β (AuxNs508.AuxNs986.auxDef_3300 σ κ))
    (β ⊕ Bool ⊕ (AuxNs508.AuxNs986.auxDef_3300 σ κ) ×
        (AuxNs508.AuxNs986.auxDef_3300 σ κ)) n (d + 1) k' hn h_step_37228).choose with h_step_39170
  have h_step_47755 := (wide d (aux_sym_5681.aux_sym_309.auxDef_3118 α β (AuxNs508.AuxNs986.auxDef_3300 σ
      κ))
    (β ⊕ Bool ⊕ (AuxNs508.AuxNs986.auxDef_3300 σ κ) ×
        (AuxNs508.AuxNs986.auxDef_3300 σ κ)) n (d + 1) k' hn h_step_37228).choose_spec.1
  set X : ℕ := d + Fintype.card (aux_sym_5681.aux_sym_309.auxDef_3118 α β
      (AuxNs508.AuxNs986.auxDef_3300 σ κ)) +
    Fintype.card (β ⊕ Bool ⊕ (AuxNs508.AuxNs986.auxDef_3300 σ κ) ×
        (AuxNs508.AuxNs986.auxDef_3300 σ κ)) + n +
    (d + 1) with hX
  set R : ℕ := 4 * (Q + 1) * (aux_sym_10149 + 1) + (8 * E * d ^ 2 + 1) + (N₂ + 1) * (k' + 2) ^ G X with hR
  have h_step_50127 : R ≤ (Q + 2) ^ G' g := by
    have hsq : 20 * a + 100 ≤ (a + 10) ^ 2 := by nlinarith only [Nat.zero_le (a * a)]
    have h_step_37110 : ∀ c, c ≤ 20 * a + 100 → c ≤ (a + 10) ^ 2 := fun c hc => hc.trans hsq
    have hda : d ≤ a := by omega
    have h_step_35766 : Fintype.card σ ≤ a := by omega
    have aux_sym_3145 : g ≤ G g := (hlt g).le
    have h12 : G g ≤ G (G g) := (hlt _).le
    have h23 : G (G g) ≤ G (G (G g)) := (hlt _).le
    have aux_sym_6613 : m ≤ (g + 2) ^ a := h_step_30578.trans ((Nat.pow_le_pow_left (by omega) _).trans
      (Nat.pow_le_pow_right (by omega) h_step_35766))
    have hm1 : m ≤ G g := aux_le_lem_253 hF aux_sym_6613 (h_step_37110 _ (by omega))
    have hdm : d + m ≤ G g :=
      aux_le_lem_253 hF (aux_le_lem_5692 (by omega) (hda.trans (aux_le_lem_10504 (by omega) a)) aux_sym_6613)
        (h_step_37110 _ (by omega))
    have hy0 : d + g + n + k + b + a' + κ + E ≤ G g :=
      aux_le_lem_253 hF (c := 2) (by nlinarith only [hsize, Nat.zero_le (g * g)]) (h_step_37110 _ (by omega))
    have h_step_28992 : aux_sym_10149 ≤ G (G g) := hmono hdm
    have h_step_42088 : c₀ ≤ G (G g) := h_step_31822.trans (hmono hy0)
    have h_step_17485 : G (d + g + n + k + b + a' + κ + E) ≤ G (G g) := hmono hy0
    have h_step_43966 : N₂ ≤ G (G g) :=
      hmono (aux_le_lem_253 hF (c := 1) (by rw [pow_one]; omega) (h_step_37110 _ (by omega)))
    have hX2 : X ≤ G (G g) := by
      refine aux_le_lem_253 hF (Z := G g) (c := 3) ?_ (h_step_37110 _ (by omega))
      rw [hX]
      simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, ← hm]
      have hmm := Nat.mul_le_mul hm1 hm1
      have hca : Fintype.card α ≤ G g := by omega
      have hcb : Fintype.card β ≤ G g := by omega
      have aux_sym_4448 : d ≤ G g := by omega
      have hng : n ≤ G g := by omega
      nlinarith only [hmm, hm1, hca, hcb, aux_sym_4448, hng]
    have hGX : G X ≤ G (G (G g)) := hmono hX2
    set z := G (G (G g)) with hz
    have h_step_39070 : 100 ≤ z := aux_le_lem_253 hF (Z := G (G g)) (c := 7)
      (le_trans (by norm_num) (Nat.pow_le_pow_left (by omega : 2 ≤ G (G g) + 2) 7))
      (h_step_37110 _ (by omega))
    obtain ⟨S₀, h_step_11691⟩ : ∃ S, S = 4 * d * A * (4 * W₀ * d + 1) ^ a := ⟨_, rfl⟩
    obtain ⟨M, hM⟩ : ∃ M, M = (S₀ + d + 2) * G (d + g + n + k + b + a' + κ + E) + (k + 2 + T) +
        (S₀ + d + 2) + N₂ + (k + d * (2 * aux_sym_4373 + W₀ + m * W₀ + 1) + m * m) := ⟨_, rfl⟩
    obtain ⟨e₃, h_step_32022⟩ : ∃ e, e = 4 + 1 + (aux_sym_10149 + 1) + (8 * E * d ^ 2 + 1) + (N₂ + 1 + (M + 3) * G X) :=
      ⟨_, rfl⟩
    have h_step_19699 : e₃ + 3 ≤ (z + 2) ^ (32 + 10 * a) := by
      rw [h_step_32022]
      exact aux_lem_33159 h_step_39070 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hGX h_step_44149 h_step_43576 hT hA h_step_11691 hM
    have aux_sym_6565 : G z ≤ G' g :=
      (Function.monotone_iterate_of_id_le (fun x => (hlt x).le) (by norm_num : 4 ≤ 9) g).trans
        (aux_sym_5024.2 g)
    have hfin : e₃ + 3 ≤ G' g := (aux_le_lem_253 hF h_step_19699 (h_step_37110 _ (by omega))).trans aux_sym_6565
    have hB : 2 ≤ Q + 2 := by omega
    have hB1 : 1 ≤ Q + 2 := by omega
    have h_step_16276 : Q + 1 ≤ (Q + 2) ^ 1 := by rw [pow_one]; omega
    have h_step_1760 : h_step_7577 ≤ S₀ * (Q + 1) ^ (d + 1) := by
      have h_step_21296 : ∀ j < d, Γ j ≤ 4 * A * (4 * W₀ * d + 1) ^ a * (Q + 1) ^ (d + 1) := by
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
      calc h_step_7577 ≤ ∑ j ∈ Finset.range d, 4 * A * (4 * W₀ * d + 1) ^ a * (Q + 1) ^ (d + 1) :=
            Finset.sum_le_sum fun j hj => h_step_21296 j (Finset.mem_range.mp hj)
        _ = S₀ * (Q + 1) ^ (d + 1) := by
            rw [Finset.sum_const, Finset.card_range, smul_eq_mul, h_step_11691]
            ring
    have he₁ : h_step_7577 + 2 ≤ (Q + 2) ^ (S₀ + d + 2) := by
      have h1 := h_step_1760.trans (aux_le_lem_9205 (aux_le_lem_10504 hB S₀) (aux_le_lem_183 h_step_16276 (d + 1)))
      have h2 : 2 ≤ (Q + 2) ^ 1 := by rw [pow_one]; omega
      exact aux_le_lem_2470 hB1 (aux_le_lem_5692 hB h1 h2) (by omega)
    have hk₀ : k₀ ≤ (Q + 2) ^ ((S₀ + d + 2) * G (d + g + n + k + b + a' + κ + E)) := by
      rw [pow_mul]
      exact (h_step_47766 (d + g + n + k + b + a' + κ + E) h_step_7577).trans (Nat.pow_le_pow_left he₁ _)
    have hK : K₁ ≤ (Q + 2) ^ (k + d * (2 * aux_sym_4373 + W₀ + m * W₀ + 1) + m * m) := by
      have hf : 1 ≤ m.factorial := Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero m)
      have h1 : K₁ ≤ (k + d * (2 * aux_sym_4373 + W₀ + m * W₀ + 1)) * m.factorial := by
        have h2 := Nat.mul_le_mul_left k hf
        have h3 := Nat.mul_le_mul_left (d * (2 * aux_sym_4373 + W₀ + m * W₀)) hf
        rw [hK₁]
        nlinarith only [h2, h3]
      exact h1.trans (aux_le_lem_9205 (aux_le_lem_10504 hB _) (aux_le_lem_8439 hB m))
    have h_step_18001 : k' + 2 ≤ (Q + 2) ^ (M + 3) := by
      have hM2 : S₀ + d + 2 ≤ M := by rw [hM]; omega
      have h1 := aux_le_lem_2470 (j := M) hB1 hk₀ (by rw [hM]; omega)
      have h2 := aux_le_lem_2470 (j := M) hB1 (aux_le_lem_10504 hB (k + 2 + T)) (by rw [hM]; omega)
      have h3 := aux_le_lem_2470 hB1 he₁ hM2
      have h4 := aux_le_lem_2470 (j := M) hB1 (aux_le_lem_10504 hB N₂) (by rw [hM]; omega)
      have h5 := aux_le_lem_2470 (j := M) hB1 hK (by rw [hM]; omega)
      have aux_sym_10106 := aux_le_lem_2470 (j := M) hB1 (show 2 ≤ (Q + 2) ^ 1 by rw [pow_one]; omega) (by omega)
      exact aux_le_lem_2574 hB M le_rfl (by rw [hk']; linarith only [h1, h2, h3, h4, h5, aux_sym_10106])
    have h_step_30675 : R ≤ (Q + 2) ^ (e₃ + 3) := by
      have h1 := aux_le_lem_2470 (j := e₃) hB1 (aux_le_lem_9205 (aux_le_lem_9205 (aux_le_lem_10504 hB 4) h_step_16276)
        (aux_le_lem_10504 hB (aux_sym_10149 + 1))) (by rw [h_step_32022]; omega)
      have h2 := aux_le_lem_2470 (j := e₃) hB1 (aux_le_lem_10504 hB (8 * E * d ^ 2 + 1))
        (by rw [h_step_32022]; omega)
      have h3 := aux_le_lem_2470 (j := e₃) hB1 (aux_le_lem_9205 (aux_le_lem_10504 hB (N₂ + 1))
        (aux_le_lem_183 h_step_18001 (G X))) (by rw [h_step_32022]; omega)
      exact aux_le_lem_2574 hB e₃ le_rfl ((Nat.add_le_add (Nat.add_le_add h1 h2) h3).trans
        (by linarith only [Nat.zero_le ((Q + 2) ^ e₃)]))
    exact h_step_30675.trans (Nat.pow_le_pow_right hB1 hfin)
  have h_step_34253 : 0 < R := by rw [hR]; positivity
  have h_step_8789 : (0 : ℝ) < R := Nat.cast_pos.mpr h_step_34253
  have h_step_10213 : (R : ℝ) = 4 * (Q + 1) * (aux_sym_10149 + 1) + (8 * E * d ^ 2 + 1) +
      (N₂ + 1) * ((k' : ℝ) + 2) ^ G X := by
    rw [hR]
    push_cast
    ring
  have h_step_39287 : (0 : ℝ) ≤ (k' : ℝ) + 2 := by have := Nat.cast_nonneg (α := ℝ) k'; linarith
  have h_step_53667 : 0 < ρ' := pos_of_mul_pos_right (one_pos.trans_le h_step_47755) (pow_nonneg h_step_39287 _)
  set ρ : ℝ := 1 / R with hρ
  have h_step_22640 : 0 < ρ := by rw [hρ]; exact one_div_pos.mpr h_step_8789
  have hR₁ : (0 : ℝ) ≤ 4 * (Q + 1) * (aux_sym_10149 + 1) := by positivity
  have hR₂ : (0 : ℝ) ≤ 8 * E * d ^ 2 := by positivity
  have h_step_44588 : (0 : ℝ) ≤ (N₂ + 1) * ((k' : ℝ) + 2) ^ G X :=
    mul_nonneg (by have := Nat.cast_nonneg (α := ℝ) N₂; linarith) (pow_nonneg h_step_39287 _)
  have h_step_36804 : ρ ≤ 1 := by
    rw [hρ, div_le_one h_step_8789, h_step_10213]
    linarith
  have h_step_42259 : ρ ≤ r / (4 * (aux_sym_10149 + 1)) := by
    rw [hρ, div_le_div_iff₀ h_step_8789 (by positivity), one_mul]
    have h_step_47396 : (4 * (Q + 1) * (aux_sym_10149 + 1) : ℝ) ≤ R := by rw [h_step_10213]; linarith
    have h1 : r * (4 * (Q + 1) * (aux_sym_10149 + 1)) ≤ r * R := mul_le_mul_of_nonneg_left h_step_47396 hr0.le
    have h2 : (1 : ℝ) ≤ (Q + 1) * r := by exact_mod_cast hr
    have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 4 * (aux_sym_10149 + 1))
    linarith
  have h_step_28124 : ρ ≤ 1 / (8 * E * d ^ 2 + 1) := by
    rw [hρ]
    refine one_div_le_one_div_of_le (by positivity) ?_
    rw [h_step_10213]
    linarith
  have h_step_46271 : ρ ≤ ρ' / (N₂ + 1) := by
    rw [hρ, div_le_div_iff₀ h_step_8789 (by positivity), one_mul]
    have h1 : ((N₂ + 1) * ((k' : ℝ) + 2) ^ G X : ℝ) ≤ R := by rw [h_step_10213]; linarith
    have h2 := mul_le_mul_of_nonneg_left h1 h_step_53667.le
    have h3 := mul_le_mul_of_nonneg_left h_step_47755 (by positivity : (0 : ℝ) ≤ N₂ + 1)
    linarith
  refine ⟨ρ, ?_, witt_number_field_ne_zero_of_mvpoly_lem_2 aux_sym_5681.aux_sym_309.aux_lem_13675 hlt wide algebra
    short bound den num e u hn hg1 (by omega) (by omega) hden hnum hr0 hr1 (min_le_left _ _) h_step_32698
    h_step_44149 h_step_43576 hT hA h_step_53244 hK₁ le_rfl h_step_37228 h_step_22640 h_step_36804 h_step_42259 h_step_28124 h_step_46271⟩
  rw [hρ, mul_one_div, le_div_iff₀ h_step_8789, one_mul]
  exact_mod_cast h_step_50127

end aux_sym_4781.aux_sym_9190.AuxNs896
