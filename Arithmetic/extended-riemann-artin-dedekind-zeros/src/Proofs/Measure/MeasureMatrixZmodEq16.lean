module

public import Proofs.Measure.MeasureZmodFilter11
public import Proofs.Measure.MeasureZmodDistLe2
public import Proofs.Measure.MeasureZmodNnrealLe
public import Proofs.Measure.MeasurableMeasurePrime6
public import Proofs.Metric.DistNnrealFinset18

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.aux_sym_86.AuxNs4733

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs829 aux_sym_10207.Filter aux_sym_10207.AuxNs207 aux_sym_10207.aux_sym_86

variable {w : aux_sym_9833.AuxNs1686}

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ}


private theorem aux_eq_lem_14659 {R : Type*} [CommRing R] {r : ℕ} (Z : Fin (r + 1) → R) : aux_sym_8814 (0 : R) Z = Z := by
  have h : matrixDef_314 r (0 : R) = 1 := by
    ext i l
    simp only [matrixDef_314, Matrix.one_apply]
    by_cases aux_sym_5033 : i = l
    · subst aux_sym_5033; simp
    · simp only [aux_sym_5033, ite_false]
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne aux_sym_5033) with h | h
      · rw [zero_pow (by omega), mul_zero]
      · rw [Nat.choose_eq_zero_of_lt h, Nat.cast_zero, zero_mul]
  simp only [aux_sym_8814, h, Matrix.one_mulVec]

private theorem finset_of_zmod_nnreal_lem_6 (P : Nat.Primes) (h7 : 7 ≤ (P : ℕ)) (n : ℕ) {a' : Φ × Fin (r + 1) → ℕ → ℝ → ℝ≥0}
    (ha : ∀ α, AuxNs5949 n (a' α)) {E : aux_sym_1797 → Φ × Fin (r + 1) → ZMod ((P : ℕ) ^ n)} (hE : AuxNs2909 E) :
    (w.core P).aux_decl_62 (aux_sym_8110 P n (fun φ l => a' (φ, l)) E (some 0)) =
      aux_sym_4518 Finset.univ fun α => w.aux_decl_194 P n (a' α) (fun o => E o α) := by
  simp only [AuxNs1686.aux_decl_194, h7, aux_sym_8110, zmodDef_159, zmodDef_34, Int.cast_zero, aux_eq_lem_14659, aux_sym_9833.Cone.aux_decl_413, dite_true]
  rw [← Core.eq_of_finset_lem_235]
  congr 1
  have h_step_23314 := aux_lem_23252 (E := fun α o => E o α) hE
  obtain ⟨K, hK, hmem, -⟩ := aux_mem_lem_1470 (aux_lem_722 (E := fun α o => E o α) hE)
    (x := fun α => zmodPrimeNnrealDef_6 (w.sys P h7) n (a' α) (fun o => E o α))
    fun α => ⟨(aux_sym_9833.Cone.aux_sym_460 (w.sys P h7) (ha α)).aux_sym_3123 _ (h_step_23314 α),
      (aux_sym_9833.Cone.aux_sym_460 (w.sys P h7) (ha α)).eqv.aux_sym_35 (h_step_23314 α)⟩
  rw [← Finset.univ_product_univ, aux_sym_9833.Cone.AuxNs2022.eq_of_finset_lem_400 hK _ _ hmem]

private theorem aux_le_lem_1722 {G k T c' N' S L H : ℝ} (hG : 100 ≤ G) (h_step_515 : k ≤ G) (aux_sym_4786 : 0 ≤ T)
    (h_step_41943 : T ≤ G) (hc' : c' ≤ k) (hN1 : 1 ≤ N') (hN' : N' ≤ 2 * k) (hS : S = N' * (G + 2))
    (hL : L ≤ 2 * S * T ^ 2) (h_step_14704 : 0 ≤ L) (hH : H = N' * G + 2000 * N' * S * L) :
    c' * (2 * S) ≤ G ^ 4 ∧ c' * H ≤ G ^ 30 ∧ 8 * S * N' ^ 3 * H * T ^ 3 ≤ G ^ 20 := by
  have h_step_41509 : 0 ≤ G := by linarith
  have aux_sym_6804 : 0 ≤ N' := by linarith
  have h_step_41074 : N' ≤ 2 * G := by linarith
  have hS0 : 0 ≤ S := by rw [hS]; positivity
  have aux_sym_2784 : S ≤ 4 * G ^ 2 := by
    rw [hS]
    calc N' * (G + 2) ≤ (2 * G) * (2 * G) := mul_le_mul h_step_41074 (by linarith) (by linarith) (by linarith)
      _ = 4 * G ^ 2 := by ring
  have aux_sym_10464 : T ^ 2 ≤ G ^ 2 := pow_le_pow_left₀ aux_sym_4786 h_step_41943 2
  have aux_sym_7802 : L ≤ 8 * G ^ 4 := by
    calc L ≤ 2 * S * T ^ 2 := hL
      _ ≤ 2 * (4 * G ^ 2) * G ^ 2 := by gcongr
      _ = 8 * G ^ 4 := by ring
  have aux_sym_7803 : G ≤ G ^ 2 := by nlinarith
  have h_step_15045 : ∀ m : ℕ, 1 ≤ G ^ m := fun m => one_le_pow₀ (by linarith)
  have h_step_8519 : 0 ≤ H := by rw [hH]; positivity
  have h_step_36246 : H ≤ 128002 * G ^ 7 := by
    rw [hH]
    have h1 : N' * G ≤ 2 * G * G := mul_le_mul_of_nonneg_right h_step_41074 h_step_41509
    have h2 : 2000 * N' * S * L ≤ 2000 * (2 * G) * (4 * G ^ 2) * (8 * G ^ 4) := by gcongr
    have h3 : G * G ≤ G ^ 7 := by
      have : G ^ 7 = G * G * G ^ 5 := by ring
      rw [this]; exact le_mul_of_one_le_right (by positivity) (h_step_15045 5)
    nlinarith
  refine ⟨?_, ?_, ?_⟩
  · calc c' * (2 * S) ≤ G * (2 * (4 * G ^ 2)) := mul_le_mul (hc'.trans h_step_515) (by linarith) (by positivity) h_step_41509
      _ = 8 * G ^ 3 := by ring
      _ ≤ G * G ^ 3 := by gcongr; linarith
      _ = G ^ 4 := by ring
  · calc c' * H ≤ G * (128002 * G ^ 7) := mul_le_mul (hc'.trans h_step_515) h_step_36246 h_step_8519 h_step_41509
      _ = 128002 * G ^ 8 := by ring
      _ ≤ G ^ 22 * G ^ 8 := by
          gcongr
          calc (128002 : ℝ) ≤ 100 ^ 22 := by norm_num
            _ ≤ G ^ 22 := pow_le_pow_left₀ (by norm_num) hG 22
      _ = G ^ 30 := by ring
  · have aux_sym_4271 : N' ^ 3 ≤ (2 * G) ^ 3 := pow_le_pow_left₀ aux_sym_6804 h_step_41074 3
    have aux_sym_9278 : T ^ 3 ≤ G ^ 3 := pow_le_pow_left₀ aux_sym_4786 h_step_41943 3
    calc 8 * S * N' ^ 3 * H * T ^ 3 ≤ 8 * (4 * G ^ 2) * (2 * G) ^ 3 * (128002 * G ^ 7) * G ^ 3 := by gcongr
      _ = 32768512 * G ^ 15 := by ring
      _ ≤ G ^ 5 * G ^ 15 := by
          gcongr
          calc (32768512 : ℝ) ≤ 100 ^ 5 := by norm_num
            _ ≤ G ^ 5 := pow_le_pow_left₀ (by norm_num) hG 5
      _ = G ^ 20 := by ring

theorem of_log_nnreal_lem_2 {sc : AuxStruct286} (aux_sym_9897 : aux_sym_7357.auxDef_12108 sc) (q₀ : ℕ) [NeZero q₀] (c' : ℝ≥0)
    (hc' : (c' : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) {a' : Φ × Fin (r + 1) → ℕ → ℝ → ℝ≥0}
    (hst' : ∀ α, AuxNs5949 sc.n (a' α)) (ha' : ∀ α m μ, a' α m μ ≤ 1) (J' : ∀ α, w.AuxNs3805 sc q₀ (a' α))
    (hnm : (Fintype.card (Φ × Fin (r + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    (hq₀ : 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * q₀) (hlq : ∀ _ : Φ × Fin (r + 1), Real.log q₀ ≤ sc.T ^ (1 / 1000 : ℝ)) :
    aux_sym_142.auxDef_258 sc (sc.τ / sc.T) (AuxStruct302.smul c' (AuxStruct302.aux_decl_151 fun α => (J' α).toAuxStruct96.toAuxStruct302))
      (fun P E => c' • aux_sym_8110 P sc.n (fun φ l => a' (φ, l)) E (some 0)) (aux_sym_7357.aux_decl_302 sc 6) ∧
    AuxNs207.AuxNs243 (AuxStruct302.smul c' (AuxStruct302.aux_decl_151 fun α => (J' α).toAuxStruct96.toAuxStruct302)) (sc.G ^ 4) (sc.G ^ 30) (1 / sc.T) := by
  obtain ⟨h_step_962, -, h_step_14050⟩ := aux_sym_9897
  have aux_sym_4786 : 0 < sc.T := lt_of_lt_of_le (by norm_num) sc.aux_sym_5686
  have aux_sym_9572 : 1 ≤ sc.T := le_trans (by norm_num) sc.aux_sym_5686
  set k : ℝ := sc.T ^ (1 / 1000 : ℝ) with hk
  have aux_sym_6142 : 0 ≤ k := Real.rpow_nonneg aux_sym_4786.le _
  have h_step_35489 : sc.T = k ^ 1000 := by
    rw [hk, ← Real.rpow_natCast, ← Real.rpow_mul aux_sym_4786.le]; norm_num
  have h_step_49552 : sc.T ^ (1 / 100 : ℝ) = k ^ 10 := by
    rw [hk, ← Real.rpow_natCast, ← Real.rpow_mul aux_sym_4786.le]; norm_num
  have h_step_45680 : (10 : ℝ) ^ 5 ≤ k := by
    have h := Real.rpow_le_rpow (by positivity) h_step_962 (by norm_num : (0 : ℝ) ≤ 1 / 1000)
    have h2 : ((10 : ℝ) ^ 5000) ^ (1 / 1000 : ℝ) = 10 ^ 5 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    rw [h2] at h; exact h
  clear h_step_962
  have aux_sym_6640 : 1 ≤ k := le_trans (by norm_num) h_step_45680
  have h_step_33949 : k ≤ sc.T := by rw [h_step_35489]; exact le_self_pow₀ aux_sym_6640 (by norm_num)
  have h_step_41943 : sc.T ≤ sc.G := sc.aux_sym_10381
  have h_step_515 : k ≤ sc.G := h_step_33949.trans h_step_41943
  have h_step_298 : (100 : ℝ) ≤ sc.G := sc.aux_sym_5686.trans h_step_41943
  have h_step_41509 : 0 < sc.G := by linarith
  have aux_sym_4939 : 1 ≤ sc.G := by linarith
  have h_step_40498 : 50 * k ^ 11 ≤ sc.T := by
    rw [h_step_35489]
    have h1 : (50 : ℝ) ≤ k ^ 989 := (by linarith : (50 : ℝ) ≤ k).trans (le_self_pow₀ aux_sym_6640 (by norm_num))
    calc 50 * k ^ 11 ≤ k ^ 989 * k ^ 11 := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = k ^ 1000 := by ring
  set u : ℝ := 1 / sc.T with hu
  have hu0 : 0 < u := by positivity
  have h_step_73 : sc.T * u = 1 := by rw [hu]; field_simp
  have he0 := sc.aux_sym_1729
  have h_step_8547 : sc.e ≤ u ^ 2 := by
    rw [Real.rpow_neg aux_sym_4786.le, show ((20 : ℝ)) = ((20 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h_step_14050
    rw [hu, div_pow, one_pow, one_div]
    exact h_step_14050.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ aux_sym_9572 (by norm_num)))
  have hku : 50 * k ^ 11 * u ≤ 1 := by
    have := mul_le_mul_of_nonneg_right h_step_40498 hu0.le
    linarith
  have h_step_7873 : k ≤ k ^ 11 := le_self_pow₀ aux_sym_6640 (by norm_num)
  have h_step_78 : 50 * k * u ≤ 1 := by nlinarith
  have aux_sym_969 : k ^ 2 ≤ k ^ 11 := pow_le_pow_right₀ aux_sym_6640 (by norm_num)
  have h_step_45754 : 50 * k ^ 2 * u ≤ 1 := by nlinarith
  have hu1 : u ≤ 1 := by nlinarith
  have h_step_1806 : (k ^ 10)⁻¹ ≤ aux_sym_7357.aux_decl_302 sc 6 := by
    unfold aux_sym_7357.aux_decl_302
    rw [← h_step_49552, ← Real.rpow_neg aux_sym_4786.le]
    exact Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
  have h_step_9904 : 2 * k * u ≤ (k ^ 10)⁻¹ := by
    have h_step_23066 : 0 < k ^ 10 := by positivity
    rw [le_inv_comm₀ (by positivity) h_step_23066]
    · rw [inv_eq_one_div, le_div_iff₀ (by positivity)]
      nlinarith
  set N : ℕ := Fintype.card (Φ × Fin (r + 1)) with h_step_50861
  have hN1 : (1 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by push_cast; linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
  have hN2 : ((N + 1 : ℕ) : ℝ) ≤ 2 * k := by push_cast; linarith
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = ((N + 1 : ℕ) : ℝ) * (sc.G + 2) := ⟨_, rfl⟩
  have hS0 : 0 < S := by rw [hS]; positivity
  obtain ⟨H, hH⟩ : ∃ H : ℝ, H = ((N + 1 : ℕ) : ℝ) * sc.G +
      2000 * ((N + 1 : ℕ) : ℝ) * S * Real.log (2 * S / u ^ 2) := ⟨_, rfl⟩
  have h_step_14704 : 0 ≤ Real.log (2 * S / u ^ 2) := by
    apply Real.log_nonneg
    rw [le_div_iff₀ (by positivity)]
    have : u ^ 2 ≤ 1 := pow_le_one₀ hu0.le hu1
    have : 1 ≤ S := by rw [hS]; nlinarith
    linarith
  have hL : Real.log (2 * S / u ^ 2) ≤ 2 * S * sc.T ^ 2 := by
    have h1 := Real.log_le_sub_one_of_pos (by positivity : 0 < 2 * S / u ^ 2)
    have h2 : 2 * S / u ^ 2 = 2 * S * sc.T ^ 2 := by rw [hu]; field_simp
    linarith
  obtain ⟨h_step_42370, h_step_3066, h_step_12207⟩ := aux_le_lem_1722 h_step_298 h_step_515 aux_sym_4786.le h_step_41943 hc' hN1 hN2 hS hL h_step_14704 hH
  have hΛ : 8 * S * ((N + 1 : ℕ) : ℝ) ^ 3 * (((N + 1 : ℕ) : ℝ) * sc.G +
      2000 * ((N + 1 : ℕ) : ℝ) * S * Real.log (2 * S / u ^ 2)) / u ^ 3 ≤ sc.ω.Λ := by
    rw [← hH]
    refine le_trans ?_ sc.fld_1990
    have h3 : 8 * S * ((N + 1 : ℕ) : ℝ) ^ 3 * H / u ^ 3 = 8 * S * ((N + 1 : ℕ) : ℝ) ^ 3 * H * sc.T ^ 3 := by
      rw [hu]; field_simp
    rw [h3]
    refine h_step_12207.trans (pow_le_pow_left₀ h_step_41509.le ?_ 20)
    rw [le_div_iff₀ he0]
    have : sc.e ≤ 1 := h_step_8547.trans (pow_le_one₀ hu0.le hu1)
    exact (mul_le_mul_of_nonneg_left this h_step_41509.le).trans (le_of_eq (mul_one _))
  have key : ∀ X : aux_sym_1797 → Φ × Fin (r + 1) → ZMod q₀, AuxNs2909 X →
      w.aux_sym_49 (aux_sym_4518 Finset.univ fun α => (J' α).Y fun o => X o α) (2 * S) H (20 * ((N + 1 : ℕ) : ℝ) * u ^ 2) ∧
      sc.ω.AuxNs6603 u fun P => dist (w.A.auxDef_6224 P (aux_sym_4518 Finset.univ fun α => (J' α).Y fun o => X o α))
        (aux_sym_4518 Finset.univ fun α => w.A.auxDef_6224 P ((J' α).Y fun o => X o α)) ≤ 20 * ((N + 1 : ℕ) : ℝ) * u ^ 2 + u := by
    intro X hX
    have h_step_6166 : ∀ α, AuxNs2909 fun o => X o α := fun α => aux_lem_23252 (E := fun α o => X o α) hX α
    have hx : ∀ α ∈ (Finset.univ : Finset (Φ × Fin (r + 1))), w.aux_sym_49 ((J' α).Y fun o => X o α) sc.G sc.G (u ^ 2) :=
      fun α _ => AuxNs1686.aux_sym_49.mono (w := w) ((J' α).approx _ (h_step_6166 α)) le_rfl le_rfl h_step_8547
    obtain ⟨h_step_35244, h_step_455⟩ := w.dist_log_le_of_nnreal_lem_2 Finset.univ (N := N + 1) (by rw [Finset.card_univ]; omega) (by omega)
      (fun α => (J' α).Y fun o => X o α) (fun _ => 1) sc.ω (fun α _ => (J' α).mean _ (h_step_6166 α)) hx
      (fun _ _ => le_rfl) aux_sym_4939 h_step_41509.le (by positivity) (pow_le_one₀ hu0.le hu1) hu0 hS hΛ
    simp only [one_smul] at h_step_35244 h_step_455
    rw [← hH] at h_step_35244
    exact ⟨h_step_35244, h_step_455⟩
  refine ⟨?_, ?_⟩
  · intro X hX
    have h_step_6166 : ∀ α, AuxNs2909 fun o => X o α := fun α => aux_lem_23252 (E := fun α o => X o α) hX α
    obtain ⟨-, h_step_455⟩ := key X hX
    have h_step_33781 := AuxNs26.mem_of_finset_lem_74 sc.ω (Finset.univ : Finset (Φ × Fin (r + 1))) (fun _ => sc.e)
      (fun α P => ∀ E : aux_sym_1797 → ZMod ((P : ℕ) ^ sc.n), AuxNs2068 sc.τ E (aux_sym_1850 fun o => X o α) →
        dist (w.A.auxDef_6224 P ((J' α).Y fun o => X o α)) (w.aux_decl_194 P sc.n (a' α) E) ≤ sc.e)
      fun α _ => (J' α).names _ (h_step_6166 α)
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h_step_33781
    have h_step_35146 : (N : ℝ) ≤ k := hnm
    have h_step_29987 : (N : ℝ) * sc.e + u ≤ aux_sym_7357.aux_decl_302 sc 6 := by
      refine le_trans ?_ (h_step_9904.trans h_step_1806)
      have h1 : (N : ℝ) * sc.e ≤ k * u ^ 2 := mul_le_mul h_step_35146 h_step_8547 he0.le aux_sym_6142
      have h2 : u ^ 2 ≤ u := pow_le_of_le_one hu0.le hu1 (by norm_num)
      have h3 : k * u ^ 2 ≤ k * u := mul_le_mul_of_nonneg_left h2 aux_sym_6142
      have h4 : u ≤ k * u := le_mul_of_one_le_left hu0.le aux_sym_6640
      linarith
    refine AuxNs26.AuxNs6603.mono sc.ω (AuxNs26.AuxNs6603.aux_decl_400 sc.ω h_step_33781 h_step_455) h_step_29987 ?_
    rintro P hP ⟨hn, hm⟩ E hE h_step_37732
    have h7 : 7 ≤ (P : ℕ) := sc.ω.aux_sym_9979 P hP
    have h_step_23314 := aux_lem_23252 (E := fun α o => E o α) hE
    change dist (w.A.auxDef_6224 P (c' • aux_sym_4518 Finset.univ fun α => (J' α).Y fun o => X o α))
      ((w.core P).aux_decl_62 (c' • aux_sym_8110 P sc.n (fun φ l => a' (φ, l)) E (some 0))) ≤ aux_sym_7357.aux_decl_302 sc 6
    rw [aux_sym_279.eq_of_nnreal_lem_449, Core.eq_of_nnreal_lem_250, finset_of_zmod_nnreal_lem_6 P h7 sc.n hst' hE, aux_sym_10020.dist_eq_of_nnreal_lem]
    have hd : dist (w.A.auxDef_6224 P (aux_sym_4518 Finset.univ fun α => (J' α).Y fun o => X o α))
        (aux_sym_4518 Finset.univ fun α => w.aux_decl_194 P sc.n (a' α) (fun o => E o α)) ≤
        (20 * ((N + 1 : ℕ) : ℝ) * u ^ 2 + u) + N * sc.e := by
      refine (dist_triangle _ (aux_sym_4518 Finset.univ fun α => w.A.auxDef_6224 P ((J' α).Y fun o => X o α)) _).trans
        (add_le_add hm ((dist_sum_le_of_finset_lem_2 _ _ _).trans ?_))
      calc ∑ α ∈ Finset.univ, dist (w.A.auxDef_6224 P ((J' α).Y fun o => X o α)) (w.aux_decl_194 P sc.n (a' α) (fun o => E o α))
          ≤ ∑ _α ∈ (Finset.univ : Finset (Φ × Fin (r + 1))), sc.e := by
            gcongr with α hα
            exact hn α (Finset.mem_univ α) _ ⟨h_step_23314 α, (h_step_37732 α).trans (div_le_self sc.aux_sym_3445.le aux_sym_9572)⟩
        _ = N * sc.e := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hX2 : (20 * ((N + 1 : ℕ) : ℝ) * u ^ 2 + u) + N * sc.e ≤ 2 * u := by
      have h1 : 20 * ((N + 1 : ℕ) : ℝ) * u ^ 2 ≤ 20 * (2 * k) * u ^ 2 := by gcongr
      have h2 : (N : ℝ) * sc.e ≤ k * u ^ 2 := mul_le_mul h_step_35146 h_step_8547 he0.le aux_sym_6142
      have h5 : 50 * (k * u ^ 2) ≤ u := by
        calc 50 * (k * u ^ 2) = (50 * k * u) * u := by ring
          _ ≤ 1 * u := mul_le_mul_of_nonneg_right h_step_78 hu0.le
          _ = u := one_mul u
      have aux_sym_10106 : 20 * (2 * k) * u ^ 2 = 40 * (k * u ^ 2) := by ring
      linarith
    calc (c' : ℝ) * dist _ _ ≤ k * (2 * u) :=
          mul_le_mul hc' (hd.trans hX2) dist_nonneg aux_sym_6142
      _ = 2 * k * u := by ring
      _ ≤ aux_sym_7357.aux_decl_302 sc 6 := h_step_9904.trans h_step_1806
  · intro X hX
    obtain ⟨h_step_35244, -⟩ := key X hX
    have h := AuxNs1686.aux_sym_49.smul w h_step_35244 c'
    change w.aux_sym_49 (c' • aux_sym_4518 Finset.univ fun α => (J' α).Y fun o => X o α) (sc.G ^ 4) (sc.G ^ 30) (1 / sc.T)
    refine AuxNs1686.aux_sym_49.mono (w := w) h h_step_42370 h_step_3066 ?_
    rw [← hu]
    calc (c' : ℝ) * (20 * ((N + 1 : ℕ) : ℝ) * u ^ 2) ≤ k * (20 * (2 * k) * u ^ 2) := by gcongr
      _ = 40 * k ^ 2 * u * u := by ring
      _ ≤ 1 * u := by
          apply mul_le_mul_of_nonneg_right _ hu0.le
          linarith
      _ = u := one_mul u

end aux_sym_10207.aux_sym_86.AuxNs4733
