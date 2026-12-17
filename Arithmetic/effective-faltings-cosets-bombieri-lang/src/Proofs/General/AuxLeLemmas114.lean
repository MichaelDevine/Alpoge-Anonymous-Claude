import Proofs.Prime.CoprimeLogCard

namespace aux_sym_5167.aux_sym_6479
open E

section auxDef_2810
variable {x y a b : ℕ}
private theorem aux_lem_563 (h : x ≤ 2 ^ a) (h' : y ≤ 2 ^ b) : x * y ≤ 2 ^ (a + b) :=
  (Nat.mul_le_mul h h').trans_eq (pow_add 2 a b).symm
private theorem aux_lem_194 (h : x ≤ 2 ^ a) (k : ℕ) : x ^ k ≤ 2 ^ (a * k) :=
  (Nat.pow_le_pow_left h k).trans_eq (pow_mul 2 a k).symm
private theorem aux_lem_32471 (h : x ≤ 2 ^ a) (hab : a ≤ b) : x ≤ 2 ^ b := h.trans (Nat.pow_le_pow_right two_pos hab)
private theorem aux_lem_398 (h : x ≤ 2 ^ a) (h' : y ≤ 2 ^ b) (hab : b ≤ a) : x + y ≤ 2 ^ (a + 1) := by
  have := aux_lem_32471 h' hab
  rw [pow_succ]
  omega
private theorem aux_le_lem_44 (h : x ≤ 2 ^ a) : x + 1 ≤ 2 ^ (a + 1) := aux_lem_398 h (b := 0) le_rfl (Nat.zero_le a)
end auxDef_2810

theorem aux_le_lem_6104 {b n k B κ ε : ℕ} (hB : b + 3 ≤ B) (hn : 4 ≤ n) (hnb : n ≤ b) (hk : k ≤ 2 ^ κ)
    (hε : 2 * κ + b * b + 3 * b + 60 ≤ ε) : aux_sym_5792.aux_decl_712 b n k ≤ 2 ^ (19 * (n ^ 2 * B * ε * B)) := by
  have aux_sym_6691 : 2 * b ≤ 2 ^ b := by
    obtain ⟨c, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
    have : c < 2 ^ c := Nat.lt_two_pow_self
    rw [pow_succ]
    omega
  have h_step_51536 : 2 * b ≤ 2 ^ ε := aux_lem_32471 aux_sym_6691 (by omega)
  have hE : 100 * (b + 1) * k * (10 ^ 4 * b ^ 2 * (2 * b) ^ b * k + 1) ≤ 2 ^ ε :=
    aux_lem_32471 (aux_lem_563 (aux_lem_563 (aux_lem_563 (show 100 ≤ 2 ^ 7 by norm_num) (show b + 1 ≤ 2 ^ b by omega)) hk)
      (aux_le_lem_44 (aux_lem_563 (aux_lem_563 (aux_lem_563 (show 10 ^ 4 ≤ 2 ^ 14 by norm_num) (aux_lem_194 (show b ≤ 2 ^ b by omega) 2))
        (aux_lem_194 aux_sym_6691 b)) hk))) (by omega)
  simp only [aux_sym_5792.aux_decl_712]
  generalize 100 * (b + 1) * k * (10 ^ 4 * b ^ 2 * (2 * b) ^ b * k + 1) = E at hE
  have h_step_22500 : n ≤ 2 ^ ε := by omega
  have hA : 4 * n * (5 + (b + 2) * E + 2 * b) ≤ 2 ^ (4 * ε) := by
    have h₁ : (b + 2) * E ≤ 2 ^ (ε + ε) := aux_lem_563 (by omega) hE
    have h₂ : 5 + (b + 2) * E ≤ 2 ^ (ε + ε + 1) :=
      (add_comm _ _).trans_le (aux_lem_398 h₁ (show 5 ≤ 2 ^ 3 by norm_num) (by omega))
    exact aux_lem_32471 (aux_lem_563 (aux_lem_563 (show 4 ≤ 2 ^ 2 by norm_num) h_step_22500) (aux_lem_398 h₂ h_step_51536 (by omega))) (by omega)
  generalize 4 * n * (5 + (b + 2) * E + 2 * b) = A at hA
  have aux_sym_7269 : 16 * ε ≤ n ^ 2 * B * ε :=
    Nat.mul_le_mul_right ε ((Nat.pow_le_pow_left hn 2).trans (Nat.le_mul_of_pos_right _ (by omega)))
  have hH : (3 ^ (25 + b) * E ^ (b + 2)) ^ (8 * n ^ 2) ≤ 2 ^ (8 * (n ^ 2 * B * ε)) := by
    refine aux_lem_32471 (aux_lem_194 (aux_lem_563 (aux_lem_194 (show 3 ≤ 2 ^ 2 by norm_num) _) (aux_lem_194 hE _)) _) ?_
    have h₁ : 2 * (25 + b) + ε * (b + 2) ≤ ε * B :=
      le_trans (by rw [show b + 3 = b + 2 + 1 from rfl, mul_add_one]; omega) (Nat.mul_le_mul_left ε hB)
    exact (Nat.mul_le_mul_right _ h₁).trans_eq (by ring)
  generalize (3 ^ (25 + b) * E ^ (b + 2)) ^ (8 * n ^ 2) = H at hH
  generalize n ^ 2 * B * ε = W at aux_sym_7269 hH
  have hY : 7 * n * H * b * E ^ 3 * A ^ 2 ≤ 2 ^ (9 * W) :=
    aux_lem_32471 (aux_lem_563 (aux_lem_563 (aux_lem_563 (aux_lem_563 (aux_lem_563 (show 7 ≤ 2 ^ 3 by norm_num) h_step_22500) hH) (show b ≤ 2 ^ ε by omega))
      (aux_lem_194 hE 3)) (aux_lem_194 hA 2)) (by omega)
  have h₁ : 9 * W * (2 * b) ≤ 18 * (W * B) := (Nat.mul_le_mul_left _ (show 2 * b ≤ 2 * B by omega)).trans_eq (by ring)
  have h₂ : W ≤ W * B := Nat.le_mul_of_pos_right _ (by omega)
  exact aux_lem_32471 (aux_lem_398 (aux_lem_563 (aux_lem_563 (aux_lem_563 (aux_lem_563 (aux_lem_563 (show 100 ≤ 2 ^ 7 by norm_num)
    (show b ≤ 2 ^ ε by omega)) h_step_22500) (aux_lem_194 hE 3)) hA) (aux_lem_194 hY (2 * b))) (show 100 ≤ 2 ^ 7 by norm_num) (by omega))
    (by omega)

theorem aux_le_lem_6538 {n : ℕ} (hn : 65 ≤ n) : 200 * AuxNs6906.auxDef_13677 n ≤ 2 ^ 24 * (n * n * n) := by
  have q : 65 * n ≤ n * n := Nat.mul_le_mul_right n hn
  have hb : AuxNs6906.auxDef_12698 n ≤ 112 * (n * n) := by
    have h₁ : (108 * n + 72) * (n + 1) = 108 * (n * n) + 180 * n + 72 := by ring
    have h₂ : aux_sym_5687 2000 n ≤ n + 2000 := by unfold aux_sym_5687; omega
    unfold AuxNs6906.auxDef_12698
    omega
  have hc : AuxNs6906.auxDef_1777 n ≤ 233 * n := by unfold AuxNs6906.auxDef_1777; omega
  have h₁ : AuxNs6906.auxDef_12698 n * AuxNs6906.auxDef_1777 n ≤ 26096 * (n * n * n) := (Nat.mul_le_mul hb hc).trans_eq (by ring)
  have h₂ : n * n ≤ n * n * n := Nat.le_mul_of_pos_right _ (by omega)
  unfold AuxNs6906.auxDef_13677
  omega

theorem aux_le_lem_3978 {a n k u : ℕ} (hn : 65 ≤ n) (ha : 0 < a) (hu : n ≤ u) (han : a * n ≤ 1803 * u)
    (hk : k ≤ 2 ^ (48 * u)) : auxDef_10945 a 2 n k + 2 ≤ 2 ^ (2 ^ 103 * (u ^ 4 * n ^ 5)) := by
  have aux_sym_10153 : 65 * u ≤ u * u := Nat.mul_le_mul_right u (hn.trans hu)
  have aux_sym_7587 := aux_lem_194 hk 8
  simp only [auxDef_10945, auxDef_13421, aux_sym_3224, auxDef_10039, AuxNs258.aux_sym_4564]
  have hR : auxDef_11267 ((4 * 2 + 2) * a) 2 n (1000 * k ^ 8) ≤ 2 ^ (1160642560 * (u * u)) := by
    have h₁ : 2 * (1000 * k ^ 8) + 2 ≤ 2 ^ (385 * u) :=
      aux_lem_32471 (aux_lem_398 (aux_lem_563 (show 2 ≤ 2 ^ 1 by norm_num) (aux_lem_563 (show 1000 ≤ 2 ^ 10 by norm_num) aux_sym_7587))
        (show 2 ≤ 2 ^ 1 by norm_num) (by omega)) (by omega)
    have h₂ : (4 * 2 + 14) * ((2 * 2 + 3) * ((4 * 2 + 2) * a) * n) + 10 * (2 + 2) ≤ 3014656 * u := by
      have : (2 * 2 + 3) * ((4 * 2 + 2) * a) * n = 70 * (a * n) := by ring
      omega
    exact aux_lem_32471 (aux_lem_194 h₁ _) ((Nat.mul_le_mul_left _ h₂).trans_eq (by ring))
  generalize auxDef_11267 ((4 * 2 + 2) * a) 2 n (1000 * k ^ 8) = R at hR
  obtain ⟨b, hb, b₁, b₂⟩ : ∃ b, (2 * 2 + 3) * ((4 * 2 + 2) * a) * n = b ∧ n ≤ b ∧ b + 3 ≤ 2 ^ 17 * u := by
    have : n ≤ a * n := Nat.le_mul_of_pos_left n ha
    exact ⟨70 * (a * n), by ring, by omega, by omega⟩
  rw [hb]
  have aux_sym_1749 : b * b ≤ 2 ^ 34 * (u * u) :=
    (Nat.mul_le_mul (show b ≤ 2 ^ 17 * u by omega) (show b ≤ 2 ^ 17 * u by omega)).trans_eq (by ring)
  have hF := aux_le_lem_6104 (κ := 2 ^ 33 * (u * u)) (ε := 2 ^ 36 * (u * u)) (k := 20 * R ^ 4) b₂ (by omega) b₁
    (aux_lem_32471 (aux_lem_563 (show 20 ≤ 2 ^ 5 by norm_num) (aux_lem_194 hR 4)) (by omega)) (by omega)
  generalize aux_sym_5792.aux_decl_712 b n (20 * R ^ 4) = F at hF
  rw [show n ^ 2 * (2 ^ 17 * u) * (2 ^ 36 * (u * u)) * (2 ^ 17 * u) = 2 ^ 70 * (u * u * (u * u * n ^ 2)) by ring] at hF
  have w₁ : u * u ≤ u * u * (u * u * n ^ 2) := Nat.le_mul_of_pos_right _ (Nat.mul_pos (by omega) (by positivity))
  have w₂ : u * u * (u * u * n ^ 2) * (n * n * n) = u ^ 4 * n ^ 5 := by ring
  generalize u * u * (u * u * n ^ 2) = W at hF w₁ w₂
  have hQ : 100 * (2 * R * F) ^ 3 ≤ 2 ^ (2 ^ 76 * W) :=
    aux_lem_32471 (aux_lem_563 (show 100 ≤ 2 ^ 7 by norm_num) (aux_lem_194 (aux_lem_563 (aux_lem_563 (show 2 ≤ 2 ^ 1 by norm_num) hR) hF) 3))
      (by omega)
  have w₃ : W ≤ u ^ 4 * n ^ 5 := w₂ ▸ Nat.le_mul_of_pos_right _ (by positivity)
  have hL : (100 * (2 * R * F) ^ 3) ^ (200 * AuxNs6906.auxDef_13677 n) ≤ 2 ^ (2 ^ 100 * (u ^ 4 * n ^ 5)) :=
    aux_lem_32471 (aux_lem_194 hQ _) ((Nat.mul_le_mul_left _ (aux_le_lem_6538 hn)).trans_eq (by rw [← w₂]; ring))
  generalize u ^ 4 * n ^ 5 = V at w₃ hL
  exact aux_lem_32471 (aux_lem_398 (aux_lem_194 (aux_lem_563 (aux_lem_563 (show 10 ^ 4 ≤ 2 ^ 14 by norm_num) aux_sym_7587)
    (aux_le_lem_44 (aux_lem_563 (aux_le_lem_44 hL) hR))) 2) (show 2 ≤ 2 ^ 1 by norm_num) (by omega)) (by omega)

theorem aux_sym_4853 : AuxNs1088 := by
  intro hS j hj
  have hk := hS j hj
  have h_step_40303 : 64 ≤ depth j := (show 64 = 2 ^ 6 from rfl).trans_le
    (Nat.pow_le_pow_right two_pos (show 6 ≤ auxDef_1745 j by unfold auxDef_1745; omega))
  have aux_sym_5558 : depth j ^ 9 ≤ 2 ^ (auxDef_1745 j * 9) := aux_lem_194 le_rfl 9
  have h_step_11793 : (depth j + 1) ^ 9 ≤ 2 ^ (1 + auxDef_1745 j * 9) := by
    have h := Nat.pow_le_pow_left (show 64 * (depth j + 1) ≤ 65 * depth j by omega) 9
    rw [mul_pow, mul_pow] at h
    refine le_trans ?_ (aux_lem_563 (show 2 ≤ 2 ^ 1 by norm_num) aux_sym_5558)
    omega
  have aux_sym_5151 : j ^ 4 ≤ 2 ^ (14 + j / 11 * 4) := by
    have h₁ : j / 11 < 2 ^ (j / 11) := Nat.lt_two_pow_self
    refine (Nat.pow_le_pow_left (show j ≤ 11 * 2 ^ (j / 11) by omega) 4).trans ?_
    rw [mul_pow]
    exact aux_lem_563 (by norm_num) (aux_lem_194 le_rfl 4)
  have main := aux_le_lem_3978 (a := 3 * aux_decl_356 j + 5) (n := depth j + 1) (u := j * (depth j + 1)) (k := size j)
    (by omega) (by omega) (Nat.le_mul_of_pos_left _ (by omega))
    ((Nat.mul_le_mul_right _ (show 3 * aux_decl_356 j + 5 ≤ 1803 * j by unfold aux_decl_356; omega)).trans_eq (mul_assoc _ _ _))
    (hk.trans_eq (by rw [mul_assoc]))
  refine aux_lem_32471 main ?_
  rw [show (j * (depth j + 1)) ^ 4 * (depth j + 1) ^ 5 = j ^ 4 * (depth j + 1) ^ 9 by ring]
  exact aux_lem_32471 (b := 36 * j + 107) (aux_lem_563 (le_refl (2 ^ 103)) (aux_lem_563 aux_sym_5151 h_step_11793)) (by unfold auxDef_1745; omega)

end aux_sym_5167.aux_sym_6479
