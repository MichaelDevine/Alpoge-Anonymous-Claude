import Proofs.MvPolynomial.MvpolyMatrixLinIndep5

section

noncomputable section
namespace aux_sym_4781.aux_sym_2335.AuxStruct14.AuxNs4440
open aux_sym_5167 aux_sym_5167.V aux_sym_5167.V.AuxNs5038 MvPolynomial Height
open Fintype (card)

theorem aux_lem_30828 {σ : Type} {X b b' : ℕ} {P : MvPolynomial σ ℤ} (hX : 1 ≤ X) (hb : b ≤ b')
    (h : aux_sym_8528.aux_sym_270 X b P) :
    aux_sym_8528.aux_sym_270 X b' P :=
  ⟨h.1.trans hb, h.2.trans (Nat.pow_le_pow_right hX hb)⟩

theorem aux_lem_23 (A L : ℕ) (h : A ≤ L) : 2 * (2 ^ 2 ^ L + 2 ^ A) + 2 ≤ 2 ^ 2 ^ (L + 2) := by
  have h1 : 2 ^ A ≤ 2 ^ 2 ^ L :=
    Nat.pow_le_pow_right (by norm_num) (h.trans (Nat.lt_two_pow_self (n := L)).le)
  have h2 : 2 ^ 2 ^ (L + 2) = (2 ^ 2 ^ L) ^ 4 := by
    rw [pow_add, pow_mul]
    norm_num
  have hu : 2 ≤ 2 ^ 2 ^ L := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ 2 ^ L := Nat.pow_le_pow_right (by norm_num) Nat.one_le_two_pow
  rw [h2]
  generalize 2 ^ 2 ^ L = u at h1 hu ⊢
  have h3 : 8 ≤ u ^ 3 := by
    calc 8 = 2 ^ 3 := by norm_num
      _ ≤ u ^ 3 := Nat.pow_le_pow_left hu 3
  have h4 : u ^ 4 = u ^ 3 * u := by ring
  rw [h4]
  nlinarith

theorem aux_le_lem_9471 (A : ℕ) : A + 1 ≤ 2 ^ (4 * A + 4) :=
  calc A + 1 ≤ 2 ^ A := Nat.lt_two_pow_self (n := A)
    _ ≤ 2 ^ (4 * A + 4) := Nat.pow_le_pow_right (by norm_num) (by omega)

theorem aux_le_lem_7792 (A L : ℕ) : 2 * A + 1 ≤ auxDef_6723 A L := by
  unfold auxDef_6723 aux_sym_9190.AuxNs4048.auxDef_4408
  have hK := aux_le_lem_9471 A
  generalize 2 ^ (4 * A + 4) = K at hK ⊢
  have h3 : K + 1 ≤ (K + 1) ^ 3 := Nat.le_self_pow (by norm_num) _
  calc 2 * A + 1 ≤ 10 ^ 12 * (K + 1) := by omega
    _ ≤ 10 ^ 12 * (K + 1) ^ 3 := Nat.mul_le_mul_left _ h3
    _ = 10 ^ 12 * (K + 1) ^ 3 * 1 * 1 := by ring
    _ ≤ 10 ^ 12 * (K + 1) ^ 3 * 1 * (L + 2 + 1) := Nat.mul_le_mul_left _ (by omega)

theorem aux_le_lem_2119 (A L m : ℕ) : 2 * A ^ 2 ≤ (m + 2) ^ 2 ^ 2 ^ auxDef_6723 A L := by
  have h1 := aux_le_lem_7792 A L
  have h2 : auxDef_6723 A L ≤ 2 ^ 2 ^ auxDef_6723 A L := by
    generalize auxDef_6723 A L = n
    exact (Nat.lt_two_pow_self (n := n)).le.trans
      (Nat.pow_le_pow_right (by norm_num) (Nat.lt_two_pow_self (n := n)).le)
  generalize 2 ^ 2 ^ auxDef_6723 A L = N at h2
  have hA : A ≤ 2 ^ A := (Nat.lt_two_pow_self (n := A)).le
  calc 2 * A ^ 2 ≤ 2 * (2 ^ A) ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hA 2)
    _ = 2 ^ (2 * A + 1) := by ring
    _ ≤ 2 ^ N := Nat.pow_le_pow_right (by norm_num) (h1.trans h2)
    _ ≤ (m + 2) ^ N := Nat.pow_le_pow_left (by omega) N

theorem le_of_log_lem_58 {A L m X : ℕ} {J : ℝ} (hX : 2 ≤ X)
    (aux_sym_5952 : ((m + 2) ^ 2 ^ 2 ^ auxDef_6723 A L : ℕ) * Real.log X ≤ J) : (A : ℝ) ^ 2 ≤ J := by
  have h1 : 2 * A ^ 2 ≤ (m + 2) ^ 2 ^ 2 ^ auxDef_6723 A L := aux_le_lem_2119 A L m
  have hl : Real.log 2 ≤ Real.log X := Real.log_le_log (by norm_num) (by exact_mod_cast hX)
  have h2 := Real.log_two_gt_d9
  generalize (m + 2) ^ 2 ^ 2 ^ auxDef_6723 A L = T at h1 aux_sym_5952
  have h_step_48525 : 2 * (A : ℝ) ^ 2 ≤ T := by exact_mod_cast h1
  have hT : (0 : ℝ) ≤ T := Nat.cast_nonneg T
  have h_step_17229 : (0 : ℝ) ≤ Real.log 2 := by linarith
  nlinarith [mul_le_mul h_step_48525 hl h_step_17229 hT, sq_nonneg (A : ℝ)]

theorem aux_sym_5031 {A n : ℕ} {J : ℝ} (hA : 1 ≤ A) (aux_sym_5952 : 1 ≤ J) (hn : n ≤ A + 1) :
    (n : ℝ) * (((2 ^ A + 2 : ℕ) : ℝ) * (A * (2 ^ A * J) + 1)) ≤
        ((2 ^ (4 * A + 4) : ℕ) : ℝ) * J := by
  have h1 : ((A + 1 : ℕ) : ℝ) ≤ ((2 ^ A : ℕ) : ℝ) := by exact_mod_cast Nat.lt_two_pow_self (n := A)
  have h2 : ((2 : ℕ) : ℝ) ≤ ((2 ^ A : ℕ) : ℝ) := by
    exact_mod_cast (show 2 ≤ 2 ^ A from (Nat.pow_le_pow_right (by norm_num) hA : 2 ^ 1 ≤ 2 ^ A))
  have hn' : (n : ℝ) ≤ (A : ℝ) + 1 := by exact_mod_cast hn
  push_cast at h1 h2 ⊢
  have e : (2 : ℝ) ^ (4 * A + 4) = ((2 : ℝ) ^ A) ^ 4 * 16 := by ring
  rw [e]
  generalize (2 : ℝ) ^ A = a at h1 h2 ⊢
  have hA' : (0 : ℝ) ≤ A := Nat.cast_nonneg A
  have aux_sym_1930 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h3 : (a + 2) * (A * (a * J) + 1) ≤ 2 * a * (2 * a ^ 2 * J) := by
    have : A * (a * J) + 1 ≤ 2 * a ^ 2 * J := by
      have haJ : 0 ≤ a * J := mul_nonneg (by linarith) (by linarith)
      have t1 : (A : ℝ) * (a * J) ≤ a * (a * J) := mul_le_mul_of_nonneg_right (by linarith) haJ
      have t2 : J ≤ a * J := le_mul_of_one_le_left (by linarith) (by linarith)
      have aux_sym_9222 : a * J ≤ a * (a * J) := le_mul_of_one_le_left haJ (by linarith)
      have aux_sym_8421 : a * (a * J) = a ^ 2 * J := by ring
      linarith
    have : a + 2 ≤ 2 * a := by linarith
    apply mul_le_mul <;> nlinarith
  calc (n : ℝ) * ((a + 2) * (A * (a * J) + 1)) ≤ a * (2 * a * (2 * a ^ 2 * J)) := by
        apply mul_le_mul (by linarith) h3 (by positivity) (by linarith)
    _ ≤ a ^ 4 * 16 * J := by nlinarith [sq_nonneg a, pow_pos (show (0:ℝ) < a by linarith) 4]

theorem aux_lem_7485 {s κ m : ℕ} {J : ℝ} (t : Fin s → ℚ) (a : Fin s) (hκ : 1 ≤ κ) (aux_sym_5952 : 0 ≤ J)
    (ha : t a = 0) :
    aux_sym_8528.mvpolyDef_267 κ m J t := by
  classical
  refine ⟨X a, X_ne_zero a, ⟨?_, fun d => ?_⟩, by simpa using ha⟩
  · rw [totalDegree_X]; exact hκ
  · rw [MvPolynomial.X, coeff_monomial]
    split_ifs <;> simp [aux_sym_5167.aux_sym_17, aux_sym_5952]

end aux_sym_4781.aux_sym_2335.AuxStruct14.AuxNs4440

namespace aux_sym_4781.aux_sym_2335.AuxStruct14
open aux_sym_5167 aux_sym_5167.V aux_sym_5167.V.AuxNs5038 MvPolynomial Height
open Fintype (card)

theorem aux_lem_16786 : AuxNs4440 := by
  intro aux_sym_2690 aux_sym_5421 mono height aux_sym_2624
  intro A L m X s ι Φ _ _ e ρ y ξ J hA h_step_42221 hs hX hρ het hξ hy aux_sym_5952
  classical
  have aux_sym_5417 : 0 ≤ Real.log X := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ X))
  have h_step_35628 : 0 ≤ J := le_trans (mul_nonneg (Nat.cast_nonneg _) aux_sym_5417) aux_sym_5952
  by_cases hz : ∃ a, y (e a) = 0
  · obtain ⟨a, ha⟩ := hz
    exact Or.inr (AuxNs4440.aux_lem_7485 (y ∘ e) a Nat.one_le_two_pow h_step_35628 ha)
  push_neg at hz
  obtain ⟨v, r, ρ', x, V, f, aux_sym_6589, hr, hsr, h_step_39170, h_step_4656, hx0, htan, hxe, hf, hP⟩ :=
    aux_sym_2690 X (2 ^ 2 ^ L) (2 ^ A) s ι Φ e ρ y ξ hX hρ het hξ hz
  by_cases hF : mvpolyAevalDef_53 ξ y v (2 * J)
  · exact Or.inl ⟨v, aux_sym_6589, hF⟩
  right
  have h_step_34743 : s ≤ card ι := by simpa using Fintype.card_le_of_embedding e
  have hA1 : 1 ≤ A := by omega
  have hsq := AuxNs4440.le_of_log_lem_58 (A := A) (L := L) (m := m) hX aux_sym_5952
  have hJ1 : 1 ≤ J := le_trans (one_le_pow₀ (by exact_mod_cast hA1)) hsq
  have aux_sym_4074 : (s : ℝ) ^ 2 ≤ J :=
    le_trans (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast (by omega : s ≤ A)) 2) hsq
  have hg := aux_sym_5421 s {i // aeval y (ξ i) ≠ 0} (fun i => aeval y (ξ i.1))
    (Matrix.of fun a i => aux_sym_6637 y (v a) (ξ i.1)) (2 * J) (fun i => i.2) hF
  have hxf : x ∘ f = fun i => aeval y (ξ i.1) := funext fun i => (hf i).1
  have h_step_4081 : V.submatrix id f = Matrix.of fun a i => aux_sym_6637 y (v a) (ξ i.1) := by
    ext a i
    simp [(hf i).2 a]
  have hg' : aux_sym_9190.AuxNs4048.matrixDetLogDef (x ∘ f) (V.submatrix id f) (2 * J - (s : ℝ) ^ 2) :=
      by
    rw [hxf, h_step_4081]
    exact hg
  have h_step_6662 : aux_sym_9190.AuxNs4048.matrixDetLogDef x V (J / ((1 : ℕ) : ℝ)) :=
    mono (Fin s) _ _ f x V _ _ (by rw [Nat.cast_one, div_one]; linarith) hg'
  have hb : ∀ l, logHeight₁ (x l) ≤ ((2 ^ A + 2 : ℕ) : ℝ) * (A * (2 ^ A * J) + 1) := by
    intro l
    obtain ⟨P, hPb, hPx⟩ := hP l
    rw [hPx]
    refine (height _ ι y P _ hPb hy).trans ?_
    have h_step_44439 : (card ι : ℝ) ≤ A := by exact_mod_cast (by omega : card ι ≤ A)
    have h0 : (0 : ℝ) ≤ 2 ^ A * J := by positivity
    gcongr
  have hsum : ∑ l, logHeight₁ (x l) ≤ ((2 ^ (4 * A + 4) : ℕ) : ℝ) * J :=
    calc ∑ l, logHeight₁ (x l) ≤ ∑ _l : Fin s ⊕ Fin r,
          ((2 ^ A + 2 : ℕ) : ℝ) * (A * (2 ^ A * J) + 1) :=
          Finset.sum_le_sum fun l _ => hb l
      _ = ((s + r : ℕ) : ℝ) * (((2 ^ A + 2 : ℕ) : ℝ) * (A * (2 ^ A * J) + 1)) := by simp
      _ ≤ _ := AuxNs4440.aux_sym_5031 hA1 hJ1 (by omega)
  have hrel := aux_sym_2624 (2 ^ (4 * A + 4)) 1 (L + 2) m one_pos Nat.one_le_two_pow s r X ρ' x V J hs hr
    ((hsr.trans (by omega)).trans (AuxNs4440.aux_le_lem_9471 A)) hX
    (fun i => ⟨AuxNs4440.aux_lem_30828 (by omega) (AuxNs4440.aux_lem_23 A L h_step_42221) (h_step_39170 i).1,
        (h_step_39170 i).2⟩)
    h_step_4656 hx0 htan aux_sym_5952 hsum h_step_6662
  have hxy : (fun i => x (.inl i)) = y ∘ e := funext hxe
  rw [hxy] at hrel
  exact hrel

end aux_sym_4781.aux_sym_2335.AuxStruct14
