import Proofs.NumberField.NumberFieldMvpolyCard12

section

noncomputable section
namespace aux_sym_5167.AuxNs477
open aux_sym_5167.aux_sym_349

private theorem aux_le_lem_8687 {T q s u r l K' h o A N : ℝ} (hT : 8 ≤ T) (hq : 3 ≤ q) (hs : 0 ≤ s)
    (hu : 1 ≤ u)
    (hr : r = 6 * q * u) (hl : l = 6 * u * (q + 1) * (s + 1)) (hK : 4 * q ≤ K') (hh : 0 < h)
    (ho : 0 ≤ o)
    (h_step_35954 : 3 * (K' * (T * (l - (2 * s + 1)))) * o ≤ h) (hA : A ≤ q * h + o)
    (hN : N ≤ (q - 2 - 1 / u) * h) :
    (K' * (T * (l - (2 * s + 1))) + 2 * T * (l + s)) * (h + o)
        - T * ((r - 1) * l - (s + 1) * r) / r * (q * h - A + o) + h ≤
      T * (l - (2 * s + 1)) * (K' * (h - o) + (1 - 2 / r) * A - N - o) := by
  have hu0 : 0 < u := by linarith
  replace hK : 12 ≤ K' := by linarith
  have hr0 : 0 < r := by rw [hr]; positivity
  have aux_sym_4352 : 2 ≤ r := by rw [hr]; nlinarith
  have h4 : 4 ≤ u * (q + 1) := by nlinarith
  have h_step_48288 : 24 * (s + 1) ≤ l := by
    rw [hl]; nlinarith [mul_le_mul_of_nonneg_right h4 (by linarith : (0:ℝ) ≤ s + 1)]
  have aux_sym_4786 : 0 ≤ T := by linarith
  set G := T * (l - (2 * s + 1)) with hG
  have h_step_41509 : 0 ≤ G := mul_nonneg aux_sym_4786 (by linarith)
  set c := T * s + T * (l - 4 * s - 2) / r with hc
  have hc0 : 0 ≤ c := add_nonneg (mul_nonneg aux_sym_4786 hs)
      (div_nonneg (mul_nonneg aux_sym_4786 (by linarith)) hr0.le)
  have hA' : c * A ≤ c * (q * h + o) := mul_le_mul_of_nonneg_left hA hc0
  have hN' : G * N ≤ G * ((q - 2 - 1 / u) * h) := mul_le_mul_of_nonneg_left hN h_step_41509
  have h3 : G * (1 - 2 / r) * (q * h + o) - G * ((q - 2 - 1 / u) * h) - G * o =
      G * (2 + 2 / (3 * u)) * h - 2 * G * o / r := by
    rw [hr]; field_simp; ring
  have h5 : G * (2 / (3 * u)) = T * (4 * (q + 1) * (s + 1)) - T * (2 * (2 * s + 1)) / (3 * u) := by
    rw [hG, hl]; field_simp; ring
  have aux_sym_10106 : T * (2 * (2 * s + 1)) / (3 * u) ≤ T * (2 * (2 * s + 1)) / 3 :=
    div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)
  have h7 : 13 * T ≤ G * (2 + 2 / (3 * u)) - 2 * T * (l + s) := by
    have e : G * (2 + 2 / (3 * u)) = 2 * G + G * (2 / (3 * u)) := by ring
    rw [e, h5, hG]
    nlinarith [mul_nonneg (mul_nonneg aux_sym_4786 (by linarith : (0:ℝ) ≤ q - 3))
        (by linarith : (0:ℝ) ≤ s + 1),
      mul_nonneg aux_sym_4786 hs]
  have h_step_21241 : 13 * T * h ≤ (G * (2 + 2 / (3 * u)) - 2 * T * (l + s)) * h :=
    mul_le_mul_of_nonneg_right h7 hh.le
  have h_step_256 : 2 * G * o / r ≤ G * o := by
    rw [div_le_iff₀ hr0]; nlinarith [mul_nonneg h_step_41509 ho]
  have h_step_42554 : 2 * T * (l + s) * o ≤ 3 * G * o := by
    apply mul_le_mul_of_nonneg_right _ ho; rw [hG]; nlinarith
  have h_step_11541 : 12 * G * o ≤ K' * G * o := by
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK h_step_41509) ho
  have e : G * (K' * (h - o) + (1 - 2 / r) * A - N - o) -
      ((K' * G + 2 * T * (l + s)) * (h + o)
        - (T * (l - (s + 1)) - T * l / r) * (q * h - A + o) + h) =
      (c * (q * h + o) - c * A) + (G * ((q - 2 - 1 / u) * h) - G * N) +
      (G * (1 - 2 / r) * (q * h + o) - G * ((q - 2 - 1 / u) * h) - G * o) - 2 * K' * G * o
        - 2 * T * (l + s) * (h + o) - h := by
    rw [hc, hG]; ring
  have hgr : T * ((r - 1) * l - (s + 1) * r) / r = T * (l - (s + 1)) - T * l / r := by
    field_simp; ring
  rw [hgr]
  rw [h3] at e
  have h_step_6216 : 8 * h ≤ T * h := mul_le_mul_of_nonneg_right hT hh.le
  linarith

private theorem aux_le_lem_9094 {K D g q h o A : ℝ} (hg : 0 ≤ g)
    (h_step_18697 : g * (q * h + o) ≤ K * (h + o))
    (hD : 0 ≤ D) (h_step_5250 : 0 ≤ h + o) (h_step_37854 : 0 ≤ A) :
    0 ≤ (K + D) * (h + o) - g * (q * h - A + o) := by
  have h1 : g * (q * h - A + o) ≤ g * (q * h + o) := mul_le_mul_of_nonneg_left (by linarith) hg
  nlinarith [mul_nonneg hD h_step_5250]

private theorem aux_lem_16620 {q r : ℕ} {h o A J : ℝ} (w : AuxNs4792 r → ℝ) (hq : 2 ≤ q)
    (hr : 0 < r)
    (aux_sym_5952 : 0 < J) (ho : 0 ≤ o) : auxDef_3049 q r (auxDef_10494 q r h o A J w) = (h + o) / J := by
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have e1 : auxDef_10494 q r h o A J w AuxNs4792.aux_sym_1845 = (h + o) / J := by simp [auxDef_10494]
  have e2 : auxDef_10494 q r h o A J w AuxNs4792.aux_decl_84 = (h + o) / J := by simp [auxDef_10494]
  have aux_sym_7858 : auxDef_10494 q r h o A J w AuxNs4792.beta = (q * h - A + o) / (r * J) := by simp [auxDef_10494]
  have aux_sym_755 : auxDef_10494 q r h o A J w AuxNs4792.aux_sym_216 = (A + o) / J := by simp [auxDef_10494]
  have hb : ((r : ℝ) * ((q * h - A + o) / (r * J)) + (A + o) / J) / q ≤ (h + o) / J := by
    rw [show (r : ℝ) * ((q * h - A + o) / (r * J)) + (A + o) / J = (q * h + 2 * o) / J by
      field_simp; ring]
    rw [div_div, div_le_div_iff₀ (by positivity) aux_sym_5952]
    nlinarith [mul_nonneg ho aux_sym_5952.le]
  rw [auxDef_3049, e1, e2, aux_sym_7858, aux_sym_755, max_eq_left hb, max_self]

theorem aux_lem_24046 : auxDef_10115 := by
  intro d q t s m κ h o A N w hd hq hh ho h_step_35954 h_step_37854 hA hN
  have hr0 : 0 < auxDef_4097 q t := by unfold auxDef_4097; positivity
  have aux_sym_4352 : 2 ≤ auxDef_4097 q t := by unfold auxDef_4097; nlinarith
  have h_step_33788 : 6 * (s + 1) ≤ auxDef_3824 s q t := by
    have : 6 * 1 * 1 * (s + 1) ≤ 6 * (t + 1) * (q + 1) * (s + 1) := by gcongr <;> omega
    unfold auxDef_3824; omega
  have aux_sym_8119 : 2 * s + 1 ≤ auxDef_3824 s q t := by omega
  have h_step_32379 : (s + 1) * auxDef_4097 q t ≤ (auxDef_4097 q t - 1) * auxDef_3824 s q t := by
    calc (s + 1) * auxDef_4097 q t ≤ auxDef_3824 s q t := by
          unfold auxDef_4097 auxDef_3824
          calc (s + 1) * (6 * q * (t + 1)) = 6 * (t + 1) * q * (s + 1) := by ring
            _ ≤ 6 * (t + 1) * (q + 1) * (s + 1) := by gcongr; omega
      _ ≤ (auxDef_4097 q t - 1) * auxDef_3824 s q t := Nat.le_mul_of_pos_left _ (by omega)
  have hP : 4 * q ≤ auxDef_2895 q m := by unfold auxDef_2895; nlinarith
  have hk : 10 * (2 * auxDef_2895 q m + 9 * d * q) ≤ auxDef_2581 s m κ d q t := by
    have h_step_49406 : 1 ≤ d * q := by nlinarith
    have h1 : 100 * d * q * auxDef_2895 q m ≤ auxDef_2581 s m κ d q t := by
      unfold auxDef_2581 aux_decl_644
      calc 100 * d * q * auxDef_2895 q m = 100 * d * q * 1 * (auxDef_2895 q m + 0 + 0 + 0) := by ring
        _ ≤ _ := by gcongr <;> first | exact Nat.one_le_pow _ _ hr0 | exact Nat.zero_le _
    nlinarith [Nat.mul_le_mul h_step_49406 (show 12 ≤ auxDef_2895 q m by omega)]
  set l := auxDef_3824 s q t with hl
  set T : ℝ := (aux_sym_4230 m : ℝ) with hT
  set K' : ℝ := (auxDef_2895 q m : ℝ) with hK'
  have h_step_44833 : 8 ≤ T := by rw [hT, aux_sym_4230]; push_cast; nlinarith
                                    [sq_nonneg (m : ℝ), (Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  have hrR : (auxDef_4097 q t : ℝ) = 6 * q * ((t : ℝ) + 1) := by rw [auxDef_4097]; push_cast; ring
  have h_step_35672 : (l : ℝ) = 6 * ((t : ℝ) + 1) * (q + 1) * (s + 1) := by
    rw [hl, auxDef_3824]; push_cast; ring
  have hG : (auxDef_11499 s l m : ℝ) = T * (l - (2 * s + 1)) := by
    rw [auxDef_11499, Nat.cast_mul, Nat.cast_sub aux_sym_8119]; push_cast; ring
  have hg : (auxDef_7454 (auxDef_4097 q t) s l m : ℝ) =
      T * ((auxDef_4097 q t - 1) * l - (s + 1) * auxDef_4097 q t) := by
    rw [auxDef_7454, Nat.cast_mul, Nat.cast_sub h_step_32379, Nat.cast_mul, Nat.cast_mul,
        Nat.cast_sub (by omega : 1 ≤ auxDef_4097 q t)]
    push_cast; ring
  have hK : (auxDef_10147 q s l m : ℝ) = K' * (T * (l - (2 * s + 1))) := by rw [auxDef_10147, Nat.cast_mul, hG]
  have hD : (auxDef_79 s l m : ℝ) = 2 * T * (l + s) := by rw [auxDef_79]; push_cast; ring
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hq' : (3 : ℝ) ≤ q := by exact_mod_cast hq
  have hr' : (0 : ℝ) < auxDef_4097 q t := by exact_mod_cast hr0
  have aux_sym_5952 : 0 < aux_decl_797 d q m h := by unfold aux_decl_797; positivity
  have hW := aux_lem_16620 (h := h) (A := A) w (by omega : 2 ≤ q) hr0 aux_sym_5952 ho
  have hS : auxDef_13068 d q (auxDef_4097 q t) s l m κ
      (auxDef_10494 q (auxDef_4097 q t) h o A (aux_decl_797 d q m h) w) 0 =
      d / aux_decl_797 d q m h * ((auxDef_10147 q s l m + auxDef_79 s l m) * (h + o)
        - auxDef_7454 (auxDef_4097 q t) s l m / (auxDef_4097 q t : ℝ) * (q * h - A + o)) := by
    rw [auxDef_13068, hW]; simp only [auxDef_10494]; simp
    field_simp
  have h_step_2231 : (l : ℝ) ≤ 4 * (l - (2 * s + 1)) := by
    have : ((6 * (s + 1) : ℕ) : ℝ) ≤ l := by exact_mod_cast h_step_33788
    push_cast at this; linarith
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have aux_sym_4786 : (0 : ℝ) ≤ T := by linarith
  have h_step_41509 : 0 ≤ T * ((l : ℝ) - (2 * s + 1)) := mul_nonneg aux_sym_4786 (by linarith)
  have hP' : 4 * (q : ℝ) ≤ K' := by rw [hK']; exact_mod_cast hP
  have hgl : (auxDef_7454 (auxDef_4097 q t) s l m : ℝ) / auxDef_4097 q t ≤ T * l := by
    rw [div_le_iff₀ hr']
    have : auxDef_7454 (auxDef_4097 q t) s l m ≤ aux_sym_4230 m * (l * auxDef_4097 q t) := by
      unfold auxDef_7454
      exact Nat.mul_le_mul_left _ ((Nat.sub_le _ _).trans
          (by rw [Nat.mul_comm l]; exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)))
    have : (auxDef_7454 (auxDef_4097 q t) s l m : ℝ) ≤ aux_sym_4230 m * (l * auxDef_4097 q t) := by exact_mod_cast this
    rw [hT]; linarith
  have h_step_30731 : 0 ≤ (q : ℝ) * h + o := by positivity
  have hX : 0 ≤ ((auxDef_10147 q s l m : ℝ) + auxDef_79 s l m) * (h + o)
      - auxDef_7454 (auxDef_4097 q t) s l m / (auxDef_4097 q t : ℝ) * (q * h - A + o) := by
    apply aux_le_lem_9094 (by positivity) _ (by positivity) (by positivity) h_step_37854
    rw [hK]
    have e1 := mul_le_mul_of_nonneg_right hgl h_step_30731
    have e2 := mul_le_mul_of_nonneg_right h_step_2231 aux_sym_4786
    have aux_sym_7858 := mul_le_mul_of_nonneg_right hP' (mul_nonneg h_step_41509 hh.le)
    have aux_sym_755 := mul_le_mul_of_nonneg_right (show (4 : ℝ) ≤ K' by linarith) (mul_nonneg h_step_41509 ho)
    have aux_sym_6595 := mul_le_mul_of_nonneg_right e2 h_step_30731
    linarith only [e1, aux_sym_7858, aux_sym_755, aux_sym_6595]
  refine ⟨by rw [hS]; exact mul_nonneg (by positivity) hX, ?_⟩
  have h_step_53081 : (10 * (2 * K' + 9 * d * q) : ℝ) ≤ auxDef_2581 s m κ d q t := by
    rw [hK']; exact_mod_cast hk
  have h_step_28776 : 1 / (auxDef_2581 s m κ d q t : ℝ) ≤ d / aux_decl_797 d q m h * h := by
    rw [show (d : ℝ) / aux_decl_797 d q m h * h = 1 / (10 * (2 * K' + 9 * d * q)) by
      unfold aux_decl_797; rw [hK']; field_simp]
    exact one_div_le_one_div_of_le (by positivity) h_step_53081
  have h_step_17886 : 3 * (K' * (T * (l - (2 * s + 1)))) * o ≤ h := by
    rw [hK] at h_step_35954; linarith only [h_step_35954, mul_nonneg (Nat.cast_nonneg d : (0 : ℝ) ≤ d) ho]
  have key := aux_le_lem_8687 (u := (t : ℝ) + 1) h_step_44833 hq' hs0
      (by linarith [(Nat.cast_nonneg t : (0 : ℝ) ≤ t)])
    hrR h_step_35672 hP' hh ho h_step_17886 hA hN
  have h_step_11957 : 0 ≤ (d : ℝ) / aux_decl_797 d q m h := by positivity
  have aux_sym_4918 := mul_le_mul_of_nonneg_left key h_step_11957
  rw [hS, hK, hD, hG, hg]
  calc _ ≤ (d : ℝ) / aux_decl_797 d q m h * ((K' * (T * (l - (2 * s + 1))) + 2 * T * (l + s)) * (h + o) -
          T * ((auxDef_4097 q t - 1) * l - (s + 1) * auxDef_4097 q t) / auxDef_4097 q t * (q * h - A + o)) +
          d / aux_decl_797 d q m h * h := by gcongr
    _ = (d : ℝ) / aux_decl_797 d q m h * ((K' * (T * (l - (2 * s + 1))) + 2 * T * (l + s)) * (h + o) -
          T * ((auxDef_4097 q t - 1) * l - (s + 1) * auxDef_4097 q t) / auxDef_4097 q t *
              (q * h - A + o) + h) := by ring
    _ ≤ _ := aux_sym_4918
    _ = _ := by ring

end aux_sym_5167.AuxNs477
