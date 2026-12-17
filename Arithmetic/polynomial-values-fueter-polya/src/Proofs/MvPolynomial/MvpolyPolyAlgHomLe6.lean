module
public import Proofs.MvPolynomial.MvpolyPolyAlgHom51
public import Proofs.Derivation.DerivationMvpolyPoly50
public import Proofs.MvPolynomial.MvpolyPolyMatrix131
public import Proofs.Polynomial.PolyFinsetCoeffLe5

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs288.AuxNs4518
namespace AuxNs2583
open MvPolynomial
open scoped Polynomial

theorem aux_le_lem_7090 (k : ℕ) (e₁ A G y w V s : ℝ) (he₁ : 0 < e₁) (hA : 0 ≤ A) (hG : 0 ≤ G)
    (hy : 1 ≤ y) (h_step_55440 : 2 * G / e₁ ≤ y) (hw : 1 ≤ w) (hV : 0 ≤ V)
    (h : e₁ * |s| * y ^ k ≤ A * y ^ (k - 1) * w ^ (k - 1) * V + G * y ^ (k - 1) * (1 + |s|))
    (hk : 1 ≤ k) :
    |s| * y ≤ 2 * (A + G) / e₁ * w ^ (k - 1) * (1 + V) := by
  have hyk : y ^ k = y ^ (k - 1) * y := by rw [← pow_succ]; congr 1; omega
  have hy0 : 0 < y ^ (k - 1) := by positivity
  have h_step_17485 : G ≤ e₁ * y / 2 := by rw [div_le_iff₀ he₁] at h_step_55440; linarith
  have hs := abs_nonneg s
  have hw1 : 1 ≤ w ^ (k - 1) := one_le_pow₀ hw
  have key : e₁ / 2 * (|s| * y) ≤ A * w ^ (k - 1) * V + G := by
    have h2 : y ^ (k - 1) * (e₁ / 2 * (|s| * y)) ≤ y ^ (k - 1) * (A * w ^ (k - 1) * V + G) := by
      rw [hyk] at h
      nlinarith [mul_le_mul_of_nonneg_left h_step_17485 (mul_nonneg hy0.le hs)]
    exact le_of_mul_le_mul_left h2 hy0
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ he₁]
  nlinarith [mul_nonneg hA (mul_nonneg (sub_nonneg.2 hw1) hV), mul_nonneg hG (sub_nonneg.2 hw1),
    mul_nonneg hG hV, mul_nonneg (mul_nonneg hG (sub_nonneg.2 hw1)) hV, mul_nonneg hA hV]

theorem aux_le_lem_4808 (k L : ℕ) (ε₀ K y V : ℝ) (hL : ε₀ * L ≤ 1 / 2) (hK : 0 ≤ K)
    (hy : 1 ≤ y) (hV : 0 ≤ V) (h : y ≤ K * (y ^ ε₀) ^ L * (1 + V) ^ (2 * k + 1)) :
    y ≤ K ^ 2 * (1 + V) ^ (4 * k + 2) := by
  have hy0 : 0 < y := by linarith
  have hw : (y ^ ε₀) ^ L ≤ Real.sqrt y := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hy0.le, Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hy hL
  have hX : 0 ≤ (1 + V) ^ (2 * k + 1) := by positivity
  have h1 : Real.sqrt y * Real.sqrt y ≤ K * Real.sqrt y * (1 + V) ^ (2 * k + 1) := by
    rw [Real.mul_self_sqrt hy0.le]
    calc y ≤ K * (y ^ ε₀) ^ L * (1 + V) ^ (2 * k + 1) := h
      _ ≤ K * Real.sqrt y * (1 + V) ^ (2 * k + 1) := by gcongr
  have hsq : 0 < Real.sqrt y := Real.sqrt_pos.2 hy0
  have h2 : Real.sqrt y ≤ K * (1 + V) ^ (2 * k + 1) := by
    have : Real.sqrt y * Real.sqrt y ≤ Real.sqrt y * (K * (1 + V) ^ (2 * k + 1)) := by linarith
    exact le_of_mul_le_mul_left this hsq
  have h3 := mul_self_le_mul_self hsq.le h2
  rw [Real.mul_self_sqrt hy0.le] at h3
  calc y ≤ K * (1 + V) ^ (2 * k + 1) * (K * (1 + V) ^ (2 * k + 1)) := h3
    _ = K ^ 2 * (1 + V) ^ (4 * k + 2) := by ring

theorem aux_le_lem_5008 (k : ℕ) (ε ε₀ h_step_53212 h_step_31676 y V s : ℝ) (hε₀ : 0 < ε₀)
    (hε : ε₀ * (k - 1 : ℕ) * (4 * k + 2) ≤ ε) (h_step_20587 : 0 ≤ h_step_53212) (h_step_10432 : 0 ≤ h_step_31676) (hy : 1 ≤ y)
    (hV : 0 ≤ V)
    (hyV : y ≤ h_step_31676 * (1 + V) ^ (4 * k + 2)) (hs : |s| * y ≤ h_step_53212 * (y ^ ε₀) ^ (k - 1) * (1 + V)) :
    |s| * y ≤ h_step_53212 * h_step_31676 ^ (ε₀ * (k - 1 : ℕ)) * (1 + V) ^ (1 + ε) := by
  have hy0 : 0 ≤ y := by linarith
  have hV1 : 1 ≤ 1 + V := by linarith
  have he : 0 ≤ ε₀ * (k - 1 : ℕ) := by positivity
  have h1 : (y ^ ε₀) ^ (k - 1) ≤ h_step_31676 ^ (ε₀ * (k - 1 : ℕ)) * (1 + V) ^ ε := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hy0]
    calc y ^ (ε₀ * (k - 1 : ℕ)) ≤ (h_step_31676 * (1 + V) ^ (4 * k + 2)) ^ (ε₀ * (k - 1 : ℕ)) :=
          Real.rpow_le_rpow hy0 hyV he
      _ = h_step_31676 ^ (ε₀ * (k - 1 : ℕ)) * (1 + V) ^ ((4 * k + 2 : ℕ) * (ε₀ * (k - 1 : ℕ))) := by
          rw [Real.mul_rpow h_step_10432 (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
      _ ≤ h_step_31676 ^ (ε₀ * (k - 1 : ℕ)) * (1 + V) ^ ε := by
          have h4 :
              ((4 * k + 2 : ℕ) : ℝ) * (ε₀ * (k - 1 : ℕ)) = ε₀ * (k - 1 : ℕ) * (4 * k + 2) := by
            push_cast; ring
          gcongr
          linarith
  calc |s| * y ≤ h_step_53212 * (y ^ ε₀) ^ (k - 1) * (1 + V) := hs
    _ ≤ h_step_53212 * (h_step_31676 ^ (ε₀ * (k - 1 : ℕ)) * (1 + V) ^ ε) * (1 + V) := by gcongr
    _ = h_step_53212 * h_step_31676 ^ (ε₀ * (k - 1 : ℕ)) * (1 + V) ^ (1 + ε) := by
      rw [Real.rpow_add (by linarith), Real.rpow_one]; ring

theorem finset_sum_le_lem_56 (D i : ℕ) (c : ℕ → ℝ) (T V s : ℝ) (hT : 0 ≤ T)
    (hc : ∀ n, |c n| ≤ T ^ n * V) :
    |∑ n ∈ Finset.range (D + 1), ((n + i).choose i : ℝ) * c (n + i) * (-s) ^ n| ≤
      (∑ n ∈ Finset.range (D + 1), ((n + i).choose i : ℝ)) * T ^ i * V * (1 + T * |s|) ^ D := by
  have hV : 0 ≤ V := le_trans (abs_nonneg _) ((hc 0).trans (by simp))
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_le_sum fun n hn => ?_
  have h_step_25156 : n ≤ D := Nat.lt_succ_iff.1 (Finset.mem_range.1 hn)
  have hTs : 0 ≤ T * |s| := by positivity
  have h1 : (T * |s|) ^ n ≤ (1 + T * |s|) ^ D :=
    (pow_le_pow_left₀ hTs (by linarith) n).trans (pow_le_pow_right₀ (by linarith) h_step_25156)
  rw [abs_mul, abs_mul, abs_pow, abs_neg, Nat.abs_cast]
  have h2 : |c (n + i)| * |s| ^ n ≤ T ^ i * V * (1 + T * |s|) ^ D := by
    calc |c (n + i)| * |s| ^ n ≤ T ^ (n + i) * V * |s| ^ n := by gcongr; exact hc _
      _ = T ^ i * V * (T * |s|) ^ n := by ring
      _ ≤ T ^ i * V * (1 + T * |s|) ^ D := by gcongr
  calc ((n + i).choose i : ℝ) * |c (n + i)| * |s| ^ n
      = ((n + i).choose i : ℝ) * (|c (n + i)| * |s| ^ n) := by ring
    _ ≤ ((n + i).choose i : ℝ) * (T ^ i * V * (1 + T * |s|) ^ D) := by gcongr
    _ = ((n + i).choose i : ℝ) * T ^ i * V * (1 + T * |s|) ^ D := by ring

theorem aux_le_lem_4964 (i k : ℕ) (e₂ M aux_sym_2985 h_step_53212 y w V s : ℝ) (he₂ : 0 < e₂) (hM : 0 ≤ M) (h_step_53928 : 0 ≤ aux_sym_2985)
    (hy : 1 ≤ y) (hw : 1 ≤ w) (hV : 0 ≤ V) (hk : 1 ≤ k)
    (hs : |s| * y ≤ h_step_53212 * w ^ (k - 1) * (1 + V))
    (h : e₂ * y ^ (i + 1) ≤ M * (aux_sym_2985 * y * w) ^ i * V * (1 + aux_sym_2985 * y * w * |s|) ^ (2 * k)) :
    y ≤ M * aux_sym_2985 ^ i * (1 + aux_sym_2985 * h_step_53212) ^ (2 * k) / e₂ * w ^ (i + k * (2 * k)) *
      (1 + V) ^ (2 * k + 1) := by
  have hwk : w * w ^ (k - 1) = w ^ k := by rw [← pow_succ']; congr 1; omega
  have h_step_19330 : 1 ≤ w ^ k := one_le_pow₀ hw
  have aux_sym_5944 : 1 + aux_sym_2985 * y * w * |s| ≤ (1 + aux_sym_2985 * h_step_53212) * w ^ k * (1 + V) := by
    have : aux_sym_2985 * y * w * |s| ≤ aux_sym_2985 * h_step_53212 * w ^ k * (1 + V) := by
      calc aux_sym_2985 * y * w * |s| = aux_sym_2985 * w * (|s| * y) := by ring
        _ ≤ aux_sym_2985 * w * (h_step_53212 * w ^ (k - 1) * (1 + V)) := by gcongr
        _ = aux_sym_2985 * h_step_53212 * (w * w ^ (k - 1)) * (1 + V) := by ring
        _ = aux_sym_2985 * h_step_53212 * w ^ k * (1 + V) := by rw [hwk]
    nlinarith [mul_le_mul h_step_19330 (le_refl (1 + V)) (by linarith) (by linarith : (0:ℝ) ≤ w ^ k)]
  have h_step_1054 : 0 ≤ 1 + aux_sym_2985 * y * w * |s| := by positivity
  have aux_sym_5406 : (1 + aux_sym_2985 * y * w * |s|) ^ (2 * k) ≤
      (1 + aux_sym_2985 * h_step_53212) ^ (2 * k) * w ^ (k * (2 * k)) * (1 + V) ^ (2 * k) := by
    calc (1 + aux_sym_2985 * y * w * |s|) ^ (2 * k) ≤ ((1 + aux_sym_2985 * h_step_53212) * w ^ k * (1 + V)) ^ (2 * k) := by gcongr
      _ = _ := by rw [mul_pow, mul_pow, ← pow_mul]
  have hy0 : 0 < y ^ i := by positivity
  have h2 : y ^ i * (e₂ * y) ≤ y ^ i * (M * aux_sym_2985 ^ i * (1 + aux_sym_2985 * h_step_53212) ^ (2 * k) *
      w ^ (i + k * (2 * k)) * (1 + V) ^ (2 * k + 1)) := by
    have hV1 : V ≤ 1 + V := by linarith
    calc y ^ i * (e₂ * y) = e₂ * y ^ (i + 1) := by ring
      _ ≤ M * (aux_sym_2985 * y * w) ^ i * V * (1 + aux_sym_2985 * y * w * |s|) ^ (2 * k) := h
      _ ≤ M * (aux_sym_2985 * y * w) ^ i * (1 + V) *
          ((1 + aux_sym_2985 * h_step_53212) ^ (2 * k) * w ^ (k * (2 * k)) * (1 + V) ^ (2 * k)) := by gcongr
      _ = _ := by ring
  have h3 := le_of_mul_le_mul_left h2 hy0
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ he₂]
  linarith

end AuxNs2583

open MvPolynomial AuxNs2583 in
theorem aux_sym_4941 : auxDef_12212 := by
  intro h_step_39245 f k a b ε hk hε h_step_6354
  obtain ⟨F, a', b', h_step_55599, h_step_20863, hsupp, ⟨mk, h_step_36434, h_step_40862, h_step_45975⟩, ⟨aux_sym_3, h_step_48963, hmi⟩⟩ := h_step_6354
  have aux_sym_6640 : 1 ≤ k := by omega
  have hpj : (aux_sym_7892 F (aux_sym_3 0)).coeff (aux_sym_3 1) = F.coeff aux_sym_3 := coeff_eq_of_mvpoly_lem_10 F aux_sym_3
  have h_step_9154 : F.coeff aux_sym_3 ≠ 0 := mem_support_iff.1 h_step_48963
  have hp0 : aux_sym_7892 F (aux_sym_3 0) ≠ 0 := fun h => h_step_9154 (by rw [← hpj, h, Polynomial.coeff_zero])
  have hpd : aux_sym_3 1 ≤ (aux_sym_7892 F (aux_sym_3 0)).natDegree :=
    Polynomial.le_natDegree_of_ne_zero (by rw [hpj]; exact h_step_9154)
  obtain ⟨e₀, R₀, he₀, hR₀, aux_sym_8976⟩ := poly_eval_le_lem _ hp0
  have hD : ∀ m ∈ F.support, m 0 ≤ 2 * k := fun m hm => by
    rcases (hsupp m hm).1 with h | h <;> omega
  set i := aux_sym_3 0 with hi
  set L := i + k * (2 * k) with hL
  set ε₀ : ℝ := min (1 / (2 * ((L : ℝ) + 1))) (ε / ((4 * k + 2) * k)) with h_step_18137
  have h_step_53081 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hε₀ : 0 < ε₀ := lt_min (by positivity) (by positivity)
  have h_step_33528 : ε₀ ≤ 1 := (min_le_left _ _).trans (by
    rw [div_le_one (by positivity)]; have : (0 : ℝ) ≤ L := by positivity
    linarith)
  have h_step_54211 : ε₀ * L ≤ 1 / 2 := by
    have h1 : ε₀ * (2 * ((L : ℝ) + 1)) ≤ 1 := by
      have := mul_le_mul_of_nonneg_right (min_le_left (1 / (2 * ((L : ℝ) + 1)))
        (ε / ((4 * k + 2) * k))) (by positivity : (0 : ℝ) ≤ 2 * ((L : ℝ) + 1))
      rwa [div_mul_cancel₀ _ (by positivity)] at this
    nlinarith
  have h_step_14655 : ε₀ * (k - 1 : ℕ) * (4 * k + 2) ≤ ε := by
    have h1 : ε₀ * ((4 * k + 2) * k) ≤ ε := by
      have := mul_le_mul_of_nonneg_right (min_le_right (1 / (2 * ((L : ℝ) + 1)))
        (ε / ((4 * k + 2) * k))) (by positivity : (0 : ℝ) ≤ (4 * k + 2) * k)
      rwa [div_mul_cancel₀ _ (by positivity)] at this
    have h2 : ((k - 1 : ℕ) : ℝ) ≤ k := by exact_mod_cast Nat.sub_le k 1
    nlinarith
  obtain ⟨H, C₀, hH, hC₀, h_step_24630⟩ := h_step_39245 f ε₀ hε₀
  set δ := a' - a with h_step_52427
  have aux_sym_6035 : 0 < |δ| := abs_pos.2 (sub_ne_zero.2 h_step_55599)
  set α := a' / (a' - a) with hα
  set β := 1 / (a' - a) with hβ
  set κ := |δ| / 2 with hκ
  set K₁ := 2 + |a| + κ with hK₁
  set K₃ := 2 * |α| + |β| * K₁ with hK₃
  set aux_sym_2985 := C₀ * K₁ * K₃ with h_step_53928
  set h_step_28539 := 1 + κ + |b| + |δ| + |b'| with h_step_11115
  set γ := F.coeff mk with hγ
  have h_step_29846 : γ ≠ 0 := mem_support_iff.1 h_step_36434
  set e₁ := k * |γ| * (|δ| / 4) ^ k with he₁
  set aux_sym_4033 := ∑ m ∈ F.support, |F.coeff m| * ((m 0).choose (k - 1) : ℝ) with h_step_2522
  set G := aux_sym_4033 * h_step_28539 ^ (k - 1) with hG
  set h_step_53212 := 2 * (aux_sym_2985 ^ (k - 1) + G) / e₁ with h_step_20587
  set M := ∑ n ∈ Finset.range (2 * k + 1), ((n + i).choose i : ℝ) with hM
  set e₂ := e₀ * (|δ| / 4) ^ (i + 1) with he₂
  set h_step_31676 := M * aux_sym_2985 ^ i * (1 + aux_sym_2985 * h_step_53212) ^ (2 * k) / e₂ with h_step_10432
  set c := max (max 1 (4 * |b'| / |δ|)) (max (2 * G / e₁) (4 * R₀ / |δ|)) with hc
  have h_step_18868 : 0 < κ := by positivity
  have h_step_3150 : 1 ≤ K₁ := by have := abs_nonneg a; linarith
  have hc1 : 1 ≤ c := le_max_of_le_left (le_max_left _ _)
  have hcb : 4 * |b'| / |δ| ≤ c := (le_max_right _ _).trans (le_max_left _ _)
  have aux_sym_4071 : 2 * G / e₁ ≤ c := (le_max_left _ _).trans (le_max_right _ _)
  have hcR : 4 * R₀ / |δ| ≤ c := (le_max_right _ _).trans (le_max_right _ _)
  have h_step_25182 : 0 < e₁ :=
    mul_pos (mul_pos (Nat.cast_pos.2 (by omega)) (abs_pos.2 h_step_29846)) (pow_pos (div_pos aux_sym_6035 four_pos) k)
  have h_step_20872 : 0 < e₂ := mul_pos he₀ (pow_pos (div_pos aux_sym_6035 four_pos) _)
  have h_step_15698 : 0 ≤ C₀ := by linarith
  have h_step_15086 : 0 ≤ K₃ := by have := abs_nonneg α; have := abs_nonneg β; positivity
  have h_step_22594 : 0 ≤ aux_sym_2985 := mul_nonneg (mul_nonneg h_step_15698 (by linarith)) h_step_15086
  have h_step_36412 : 1 ≤ h_step_28539 := by
    have := abs_nonneg b; have := abs_nonneg b'; have := abs_nonneg δ; linarith
  have h_step_23316 : 0 ≤ aux_sym_4033 := Finset.sum_nonneg fun m _ => by positivity
  have h_step_41509 : 0 ≤ G := mul_nonneg h_step_23316 (pow_nonneg (by linarith) _)
  have h_step_41296 : 0 ≤ h_step_53212 := div_nonneg (by have := pow_nonneg h_step_22594 (k - 1); linarith) h_step_25182.le
  have aux_sym_7333 : 0 ≤ M := Finset.sum_nonneg fun n _ => by positivity
  have h_step_50217 : 0 ≤ h_step_31676 := div_nonneg (mul_nonneg (mul_nonneg aux_sym_7333 (pow_nonneg h_step_22594 _))
    (pow_nonneg (by have := mul_nonneg h_step_22594 h_step_41296; linarith) _)) h_step_20872.le
  clear_value c h_step_31676 e₂ M h_step_53212 G aux_sym_4033 e₁ γ h_step_28539 aux_sym_2985 K₃ K₁ κ β α δ ε₀ L
  refine ⟨H, max (h_step_31676 ^ 2) (h_step_53212 * (h_step_31676 ^ 2) ^ (ε₀ * (k - 1 : ℕ))), hH, κ, c, h_step_18868, by linarith, ?_⟩
  intro z hz h_step_21811
  obtain ⟨aux_sym_10234, hz2⟩ := hz
  simp only [Rat.cast_intCast, Rat.cast_one, Real.rpow_one] at aux_sym_10234 hz2
  set x : ℝ := (z.1 : ℝ) with hx
  set y : ℝ := (z.2 : ℝ) with hy
  set V := |(val f z : ℝ)| with hV
  have hV0 : 0 ≤ V := abs_nonneg _
  have hy1 : 1 ≤ y := hc1.trans hz2.le
  have hyb : 4 * |b'| / |δ| ≤ y := hcb.trans hz2.le
  have h_step_55440 : 2 * G / e₁ ≤ y := aux_sym_4071.trans hz2.le
  have hyR : 4 * R₀ / |δ| ≤ y := hcR.trans hz2.le
  have hxa : |x - a * y| ≤ κ * y := aux_sym_10234
  have h_step_47162 : |x| ≤ (|a| + κ) * y := by
    have h1 : |x| ≤ |x - a * y| + |a * y| := by
      have := abs_add_le (x - a * y) (a * y); rwa [sub_add_cancel] at this
    rw [abs_mul, abs_of_pos (by linarith : (0 : ℝ) < y)] at h1
    linarith
  set s := x - a * y - b with hs
  set t := x - a' * y - b' with ht
  set w := y ^ ε₀ with hw
  have hw1 : 1 ≤ w := Real.one_le_rpow hy1 hε₀.le
  set φ := aeval (aux_sym_215 x y α β) (map (algebraMap ℚ ℝ) f) with h_step_6776
  clear_value w t s V y x
  have hφ : φ = aeval ![Polynomial.X + Polynomial.C s, Polynomial.C t] F := by
    rw [h_step_6776, h_step_20863, hα, hβ, hs, ht]; exact poly_aeval_of_mvpoly_lem_2 a a' b b' x y h_step_55599 F
  have aux_sym_2965 : aux_decl_53 z ≤ K₁ * y := by
    have : aux_decl_53 z = 1 + |x| + |y| := by rw [hx, hy]; rfl
    rw [this, abs_of_pos (by linarith : (0 : ℝ) < y), hK₁]
    linarith
  have h_step_45645 : 0 ≤ aux_decl_53 z := by unfold aux_decl_53; positivity
  have h_step_37697 : aux_decl_53 z ^ ε₀ ≤ K₁ * w := by
    calc aux_decl_53 z ^ ε₀ ≤ (K₁ * y) ^ ε₀ := Real.rpow_le_rpow h_step_45645 aux_sym_2965 hε₀.le
      _ = K₁ ^ ε₀ * w := by rw [hw]; exact Real.mul_rpow (by linarith) (by linarith)
      _ ≤ K₁ * w := by
        gcongr
        calc K₁ ^ ε₀ ≤ K₁ ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le h_step_3150 h_step_33528
          _ = K₁ := Real.rpow_one K₁
  have hPQ : |α| * (1 + |y|) + |β| * (1 + |x|) ≤ K₃ * y := by
    rw [abs_of_pos (by linarith : (0 : ℝ) < y)]
    have h1 : 1 + |x| ≤ K₁ * y := by rw [hK₁]; linarith
    have h2 := mul_le_mul_of_nonneg_left h1 (abs_nonneg β)
    have h3 : |α| * (1 + y) ≤ |α| * (2 * y) :=
      mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg α)
    rw [hK₃]; linarith
  have aux_sym_4786 : 0 ≤ C₀ * aux_decl_53 z ^ ε₀ * (|α| * (1 + |y|) + |β| * (1 + |x|)) := by positivity
  have hT : C₀ * aux_decl_53 z ^ ε₀ * (|α| * (1 + |y|) + |β| * (1 + |x|)) ≤ aux_sym_2985 * y * w := by
    calc C₀ * aux_decl_53 z ^ ε₀ * (|α| * (1 + |y|) + |β| * (1 + |x|)) ≤ C₀ * (K₁ * w) * (K₃ * y) := by
          gcongr
      _ = aux_sym_2985 * y * w := by rw [h_step_53928]; ring
  have h_step_36023 : ∀ n, |φ.coeff n| ≤ (aux_sym_2985 * y * w) ^ n * V := fun n => by
    refine (coeff_aeval_le_of_mvpoly_lem x y α β (C₀ * aux_decl_53 z ^ ε₀) (1 + |y|) (1 + |x|) V _
      (fun i j => ?_) n).trans ?_
    · rw [hx, hy, mvpoly_alg_hom_lem_6, hV]; exact h_step_24630 z h_step_21811 i j
    · exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ aux_sym_4786 hT n) hV0
  have aux_sym_3086 : |s| ≤ h_step_28539 * y := by
    have h1 : |s| ≤ |x - a * y| + |b| := by rw [hs]; exact abs_sub _ _
    have h2 := mul_le_mul_of_nonneg_left hy1 (abs_nonneg b)
    have h3 := mul_nonneg (abs_nonneg δ) (by linarith : (0 : ℝ) ≤ y)
    have h4 := mul_nonneg (abs_nonneg b') (by linarith : (0 : ℝ) ≤ y)
    rw [h_step_11115]; linarith
  have h_step_26994 : x - a * y - δ * y - b' = t := by rw [h_step_52427, ht]; ring
  have aux_sym_2116 : |t| ≤ h_step_28539 * y := by
    rw [← h_step_26994]
    have h1 : |x - a * y - δ * y - b'| ≤ |x - a * y| + |δ * y| + |b'| := by
      have := abs_sub (x - a * y - δ * y) b'
      have := abs_sub (x - a * y) (δ * y)
      linarith
    rw [abs_mul, abs_of_pos (by linarith : (0 : ℝ) < y)] at h1
    have h2 := mul_le_mul_of_nonneg_left hy1 (abs_nonneg b')
    have h3 := mul_nonneg (abs_nonneg b) (by linarith : (0 : ℝ) ≤ y)
    rw [h_step_11115]; linarith
  have aux_sym_10947 : |δ| / 4 * y ≤ |t| := by
    have h1 : |δ * y| ≤ |x - a * y| + |t| + |b'| := by
      have : δ * y = (x - a * y) - t - b' := by rw [← h_step_26994]; ring
      rw [this]
      have := abs_sub ((x - a * y) - t) b'
      have := abs_sub (x - a * y) t
      linarith
    rw [abs_mul, abs_of_pos (by linarith : (0 : ℝ) < y)] at h1
    rw [div_le_iff₀ aux_sym_6035] at hyb
    rw [hκ] at hxa
    linarith
  have hR1 : 1 ≤ h_step_28539 * y := one_le_mul_of_one_le_of_one_le h_step_36412 hy1
  have hlead := poly_coeff_le_of_mvpoly_lem_4 F k aux_sym_6640 hsupp mk h_step_40862 h_step_45975 s t (h_step_28539 * y) hR1 aux_sym_3086 aux_sym_2116
  rw [← hφ, ← hγ, ← h_step_2522] at hlead
  have h_step_26523 : e₁ * |s| * y ^ k ≤ aux_sym_2985 ^ (k - 1) * y ^ (k - 1) * w ^ (k - 1) * V +
      G * y ^ (k - 1) * (1 + |s|) := by
    have h1 : e₁ * |s| * y ^ k ≤ |k * γ * s * t ^ k| := by
      rw [abs_mul, abs_mul, abs_mul, abs_pow, Nat.abs_cast]
      calc e₁ * |s| * y ^ k = k * |γ| * |s| * (|δ| / 4 * y) ^ k := by rw [he₁, mul_pow]; ring
        _ ≤ k * |γ| * |s| * |t| ^ k := by gcongr
    have h2 : |k * γ * s * t ^ k| ≤ |φ.coeff (k - 1)| + aux_sym_4033 * (h_step_28539 * y) ^ (k - 1) * (1 + |s|) := by
      have := abs_sub_abs_le_abs_sub (k * γ * s * t ^ k) (φ.coeff (k - 1))
      rw [abs_sub_comm] at this
      linarith
    calc e₁ * |s| * y ^ k ≤ (aux_sym_2985 * y * w) ^ (k - 1) * V + aux_sym_4033 * (h_step_28539 * y) ^ (k - 1) * (1 + |s|) := by
          linarith [h_step_36023 (k - 1)]
      _ = _ := by rw [hG, mul_pow, mul_pow, mul_pow]; ring
  have h_step_31760 := aux_le_lem_7090 k e₁ (aux_sym_2985 ^ (k - 1)) G y w V s h_step_25182 (pow_nonneg h_step_22594 _) h_step_41509
    hy1 h_step_55440 hw1 hV0 h_step_26523 aux_sym_6640
  rw [← h_step_20587] at h_step_31760
  have h_step_6065 := poly_finset_eq_of_mvpoly_lem_3 F s t i (2 * k) hD
  rw [← hφ] at h_step_6065
  have hsum := finset_sum_le_lem_56 (2 * k) i (fun n => φ.coeff n) (aux_sym_2985 * y * w) V s
    (mul_nonneg (mul_nonneg h_step_22594 (by linarith)) (by linarith)) h_step_36023
  rw [← h_step_6065, ← hM] at hsum
  have h_step_41314 : R₀ ≤ |t| := by
    rw [div_le_iff₀ aux_sym_6035] at hyR
    linarith
  have aux_sym_799 : 1 ≤ |t| := hR₀.trans h_step_41314
  have aux_sym_8921 : i + 1 ≤ (aux_sym_7892 F i).natDegree := by omega
  have h3 : e₂ * y ^ (i + 1) ≤ e₀ * |t| ^ (aux_sym_7892 F i).natDegree := by
    calc e₂ * y ^ (i + 1) = e₀ * (|δ| / 4 * y) ^ (i + 1) := by rw [he₂, mul_pow]; ring
      _ ≤ e₀ * |t| ^ (i + 1) := by gcongr
      _ ≤ e₀ * |t| ^ (aux_sym_7892 F i).natDegree := by gcongr
  have h_step_48856 := aux_le_lem_4964 i k e₂ M aux_sym_2985 h_step_53212 y w V s h_step_20872 aux_sym_7333 h_step_22594 hy1 hw1 hV0 aux_sym_6640 h_step_31760
    (h3.trans ((aux_sym_8976 t h_step_41314).trans hsum))
  rw [← h_step_10432, ← hL, hw] at h_step_48856
  rw [hw] at h_step_31760
  have hyV := aux_le_lem_4808 k L ε₀ h_step_31676 y V h_step_54211 h_step_50217 hy1 hV0 h_step_48856
  have h_step_7101 :=
    aux_le_lem_5008 k ε ε₀ h_step_53212 (h_step_31676 ^ 2) y V s hε₀ h_step_14655 h_step_41296 (by positivity) hy1 hV0 hyV h_step_31760
  have h_step_10907 : 0 ≤ (1 + V) ^ (4 * k + 2) := by positivity
  have hpow2 : 0 ≤ (1 + V) ^ (1 + ε) := by positivity
  exact ⟨hyV.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) h_step_10907),
    h_step_7101.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hpow2)⟩

end aux_sym_5167.AuxNs288.AuxNs4518
