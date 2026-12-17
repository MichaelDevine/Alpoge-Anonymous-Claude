module

public import Proofs.Measure.MeasureGaloisNumberField172
public import Proofs.Measure.MeasureZmodDist35
public import Proofs.Measure.MeasureLogNnreal6
public import Proofs.Measure.MeasureZmodDistDefs2
public import Proofs.Measure.MeasureZmodDistLe7
public import Proofs.Measure.MeasureZmodNnreal18
public import Proofs.Measure.MeasureZmodDistLe2
public import Proofs.Measure.MeasureZmodPrime68
public import Proofs.Measure.MeasureZmodNnrealLe
public import Proofs.Metric.ZmodDistLogEq5
public import Proofs.Measure.MeasurableMeasureIntegrableLe53

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace aux_sym_10207.AuxNs214

open aux_sym_9833 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace aux_sym_264

theorem zmod_lem_126 {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ} [∀ α, NeZero (q α)]
    {X : (α : σ) → aux_sym_1797 → ZMod (q α)} (hX : AuxNs2909 fun o α => X α o) (P : Nat.Primes) (n : ℕ) {τ : ℝ}
    (hτ : τ ≤ 1) (hq : ∀ α, ((P : ℕ) : ℝ) ^ n ≤ τ * q α) :
    ∃ E : σ → aux_sym_1797 → ZMod ((P : ℕ) ^ n), AuxNs2909 (fun o α => E α o) ∧
      ∀ α, aux_sym_297 (fun o => E α o ≠ aux_sym_4713 ((P : ℕ) ^ n) (aux_sym_1850 (X α)) o) ≤ τ := by
  obtain ⟨aux_sym_7621, hIX⟩ := hX.1
  have hP0 : (0 : ℝ) < ((P : ℕ) : ℝ) := Nat.cast_pos.2 P.2.pos
  have aux_sym_1714 : ∀ α, (P : ℕ) ^ n ≤ q α := by
    intro α
    have aux_sym_2439 : (0 : ℝ) ≤ q α := Nat.cast_nonneg _
    have h1 : τ * q α ≤ q α := by nlinarith
    have : ((P : ℕ) : ℝ) ^ n ≤ q α := (hq α).trans h1
    exact_mod_cast this
  obtain ⟨E, Q, h_step_4984, -, hpr⟩ := aux_sym_9833.zmod_le_lem_13 hX (Z := fun _ : aux_sym_1797 => ()) ⟨∅, fun _ _ _ => rfl⟩
    (of_finset_lem_76 hIX (I' := ∅) (fun _ _ _ => rfl) (Finset.disjoint_empty_right _)) aux_sym_1714
  let e : ((α : σ) → ZMod ((P : ℕ) ^ n) × Fin (q α / (P : ℕ) ^ n)) ≃
      ((α : σ) → ZMod ((P : ℕ) ^ n)) × ((α : σ) → Fin (q α / (P : ℕ) ^ n)) :=
    { toFun := fun r => (fun α => (r α).1, fun α => (r α).2)
      invFun := fun r α => (r.1 α, r.2 α)
      left_inv := fun r => rfl
      right_inv := fun r => rfl }
  have hE : AuxNs2909 (aux_sym_352 (fun o α => E α o) (fun o α => Q α o)) := aux_sym_1069.aux_lem_17925 h_step_4984 e
  refine ⟨E, aux_sym_1069.aux_sym_9113 hE, fun α => ?_⟩
  have hsub : {o | E α o ≠ aux_sym_4713 ((P : ℕ) ^ n) (aux_sym_1850 (X α)) o} ⊆
      {o | aux_sym_1850 (X α) o ≠ aux_sym_1850 (E α) o + (((P : ℕ) ^ n : ℕ) : ℤ) * ((Q α o : ℕ) : ℤ)} := by
    intro o ho heq
    apply ho
    simp only [aux_sym_4713]
    rw [heq]
    simp only [aux_sym_4249.aux_sym_1256.aux_sym_1850, Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val, ZMod.natCast_self,
      zero_mul, add_zero]
  have aux_sym_2439 : (0 : ℝ) < q α := Nat.cast_pos.2 (NeZero.pos (q α))
  calc aux_sym_297 (fun o => E α o ≠ aux_sym_4713 ((P : ℕ) ^ n) (aux_sym_1850 (X α)) o)
      ≤ aux_sym_297 (fun o => aux_sym_1850 (X α) o ≠ aux_sym_1850 (E α) o + (((P : ℕ) ^ n : ℕ) : ℤ) * ((Q α o : ℕ) : ℤ)) :=
        measureReal_mono hsub
    _ ≤ (((P : ℕ) ^ n : ℕ) : ℝ) / q α := hpr α
    _ ≤ τ := by
      rw [div_le_iff₀ aux_sym_2439]
      push_cast
      exact hq α

theorem aux_sym_1658 {N G e Λ : ℝ} (hN : 1 ≤ N) (h_step_41074 : N ≤ G) (hG : 100 ≤ G) (he : 0 < e) (he1 : e ≤ 1)
    (hΛ : (G / e) ^ 20 ≤ Λ) :
    8 * (N * (G + 2)) * N ^ 3 * (N * G + 2000 * N * (N * (G + 2)) * Real.log (2 * (N * (G + 2)) / e)) / e ^ 3
      ≤ Λ := by
  set S := N * (G + 2) with hS
  have hS0 : 0 < S := by positivity
  have aux_sym_6639 : 3 ≤ S := by nlinarith
  have hS2 : S ≤ 2 * G ^ 2 := by
    have h1 : N * (G + 2) ≤ G * (G + 2) := mul_le_mul_of_nonneg_right h_step_41074 (by linarith)
    nlinarith
  have hx : 0 < 2 * S / e := by positivity
  have h_step_14704 : 0 ≤ Real.log (2 * S / e) := Real.log_nonneg (by rw [le_div_iff₀ he]; nlinarith)
  have hL : Real.log (2 * S / e) ≤ 4 * G ^ 2 / e := by
    have h1 : Real.log (2 * S / e) ≤ 2 * S / e := (Real.log_le_sub_one_of_pos hx).trans (by linarith)
    exact h1.trans (div_le_div_of_nonneg_right (by linarith) he.le)
  have aux_sym_4271 : N ^ 3 ≤ G ^ 3 := pow_le_pow_left₀ (by linarith) h_step_41074 3
  have h_step_41509 : 0 ≤ G := by linarith
  have aux_sym_6163 : G ^ 2 ≤ G ^ 5 / e := by
    have h1 : G ^ 2 ≤ G ^ 5 := pow_le_pow_right₀ (by linarith) (by norm_num)
    exact h1.trans (le_div_self (by positivity) he he1)
  have hH : N * G + 2000 * N * S * Real.log (2 * S / e) ≤ 16001 * (G ^ 5 / e) := by
    have h1 : N * G ≤ G ^ 2 := by nlinarith
    have h2 : 2000 * N * S * Real.log (2 * S / e) ≤ 2000 * G * (2 * G ^ 2) * (4 * G ^ 2 / e) :=
      mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left h_step_41074 (by norm_num)) hS2 hS0.le (by positivity)) hL h_step_14704
        (by positivity)
    have h3 : 2000 * G * (2 * G ^ 2) * (4 * G ^ 2 / e) = 16000 * (G ^ 5 / e) := by ring
    linarith
  have h_step_8519 : 0 ≤ N * G + 2000 * N * S * Real.log (2 * S / e) := by positivity
  have hP : 8 * S * N ^ 3 * (N * G + 2000 * N * S * Real.log (2 * S / e)) ≤
      8 * (2 * G ^ 2) * G ^ 3 * (16001 * (G ^ 5 / e)) :=
    mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hS2 (by norm_num)) aux_sym_4271 (by positivity) (by positivity)) hH
      h_step_8519 (by positivity)
  have h_step_46964 : (256016 : ℝ) ≤ G ^ 10 :=
    le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hG 10)
  have h_step_50953 : e ^ 20 ≤ e ^ 4 := pow_le_pow_of_le_one he.le he1 (by norm_num)
  refine le_trans ?_ hΛ
  calc 8 * S * N ^ 3 * (N * G + 2000 * N * S * Real.log (2 * S / e)) / e ^ 3
      ≤ 8 * (2 * G ^ 2) * G ^ 3 * (16001 * (G ^ 5 / e)) / e ^ 3 :=
        div_le_div_of_nonneg_right hP (by positivity)
    _ = 256016 * G ^ 10 / e ^ 4 := by field_simp; ring
    _ ≤ (G / e) ^ 20 := by
      rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
      calc 256016 * G ^ 10 * e ^ 20 ≤ 256016 * G ^ 10 * e ^ 4 :=
            mul_le_mul_of_nonneg_left h_step_50953 (by positivity)
        _ ≤ G ^ 10 * G ^ 10 * e ^ 4 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h_step_46964 (by positivity)) (by positivity)
        _ = G ^ 20 * e ^ 4 := by ring

theorem aux_le_lem_6633 {S : ℝ} (hS : 100 ≤ S) (j k : ℕ) (hjk : j + 5 ≤ k) : 22 * S * S⁻¹ ^ k ≤ S⁻¹ ^ j := by
  have hS0 : 0 < S := by linarith
  have hu0 : 0 < S⁻¹ := inv_pos.2 hS0
  have hu : S⁻¹ ≤ 100⁻¹ := inv_anti₀ (by norm_num) hS
  obtain ⟨t, rfl⟩ : ∃ t, k = j + 4 + 1 + t := ⟨k - (j + 5), by omega⟩
  have h_step_13458 : S * S⁻¹ = 1 := mul_inv_cancel₀ hS0.ne'
  have h4 : S⁻¹ ^ 4 ≤ 100⁻¹ ^ 4 := pow_le_pow_left₀ hu0.le hu 4
  have ht : S⁻¹ ^ t ≤ 1 := pow_le_one₀ hu0.le (hu.trans (by norm_num))
  have hj : 0 ≤ S⁻¹ ^ j := by positivity
  have e1 : 22 * S * S⁻¹ ^ (j + 4 + 1 + t) = 22 * (S * S⁻¹) * S⁻¹ ^ j * S⁻¹ ^ 4 * S⁻¹ ^ t := by ring
  rw [e1, h_step_13458]
  have h_step_20334 : 22 * S⁻¹ ^ 4 ≤ 1 := by nlinarith
  calc 22 * 1 * S⁻¹ ^ j * S⁻¹ ^ 4 * S⁻¹ ^ t ≤ 22 * 1 * S⁻¹ ^ j * S⁻¹ ^ 4 * 1 := by gcongr
    _ = S⁻¹ ^ j * (22 * S⁻¹ ^ 4) := by ring
    _ ≤ S⁻¹ ^ j * 1 := mul_le_mul_of_nonneg_left h_step_20334 hj
    _ = S⁻¹ ^ j := mul_one _

end aux_sym_264

theorem of_nnreal_card_lem_8 {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {S G : ℝ} (hreg : AuxNs6363 sc.ω S G) (hST : S ≤ sc.T)
    (h_step_6125 : sc.e ≤ S⁻¹ ^ 14) (h_step_32063 : sc.τ ≤ aux_sym_358 S) {σ : Type} [Fintype σ]
    [DecidableEq σ] [Nonempty σ] {q : σ → ℕ} [∀ α, NeZero (q α)] (hq : AuxNs2627 sc.ω S sc.n q)
    {a : σ → ℕ → ℝ → ℝ≥0} (ha : AuxNs2219 sc.ω S sc.n fun _ => a) (J : ∀ α, w.AuxNs3805 sc (q α) (a α))
    {R D ε : ℝ} (hR : R ≤ S ^ 7) (hD : D ≤ G) (hε : 0 ≤ ε) (hε₁ : ε ≤ 1) (h : w.AuxNs5885 J R D ε)
    {c₀ : ℝ≥0} (hc₀ : (c₀ : ℝ) = (Fintype.card σ : ℝ) ^ (-(1 / 2 : ℝ))) :
    w.AuxNs346 sc.ω S sc.n (fun _ α => c₀ • a α) q (c₀ * D) (ε + 1 / S) := by
  classical
  intro X hX
  have hS : (100 : ℝ) ≤ S := hreg.1
  have hS0 : (0 : ℝ) < S := by linarith
  have h_step_44574 : (Fintype.card σ : ℝ) ≤ S := ha.2.1
  have hN1 : (1 : ℝ) ≤ Fintype.card σ := by exact_mod_cast Fintype.card_pos
  have hT := sc.aux_sym_5686
  have h_step_41943 := sc.aux_sym_10381
  have hep := sc.aux_sym_1729
  have he1 : sc.e ≤ 1 := sc.aux_sym_2272.trans (by rw [div_le_one (by linarith)]; linarith)
  have hτ1 : sc.τ ≤ 1 := sc.fld_2523.trans
    (pow_le_one₀ (div_nonneg hep.le (by linarith)) ((div_le_self hep.le (by linarith)).trans he1))
  have h_step_38468 : sc.τ ≤ 4 * aux_sym_358 S := by
    have : 0 ≤ aux_sym_9833.aux_sym_358 S := by unfold aux_sym_9833.aux_sym_358; positivity
    linarith
  have h_step_6166 : ∀ α, AuxNs2909 (X α) := aux_sym_9833.of_zmod_lem_169 hX
  have h_step_36896 : (0 : ℝ) ≤ c₀ := c₀.2
  have h_step_19800 : (c₀ : ℝ) ≤ 1 := by
    rw [hc₀]; exact Real.rpow_le_one_of_one_le_of_nonpos hN1 (by norm_num)
  have h_step_10704 : (c₀ : ℝ) * Real.sqrt (Fintype.card σ) = 1 := by
    rw [hc₀, Real.sqrt_eq_rpow, ← Real.rpow_add (by linarith)]; norm_num
  obtain ⟨y, hy, hyx⟩ := h X hX
  have hyr : IsRat w.d (c₀ • y) (c₀ * R) (c₀ * D) := hy.smul w.aux_sym_8186 c₀
  have hst : AuxNs2219 sc.ω S sc.n fun (_ : Nat.Primes) α => c₀ • a α := by
    refine ⟨fun P _ => ⟨fun α => (J α).aux_sym_3831.smul c₀, fun α m μ => ?_⟩, ha.2.1, ha.2.2⟩
    have h1 : ((a α m μ : ℝ≥0) : ℝ) ≤ 1 := by exact_mod_cast (J α).le_one m μ
    have h2 : (0 : ℝ) ≤ a α m μ := (a α m μ).2
    show ((c₀ * a α m μ : ℝ≥0) : ℝ) ≤ S
    push_cast
    nlinarith
  have ht := aux_sym_9833.aux_lem_33213 (by linarith) hst hq hX
  have hex : ∀ P : Nat.Primes, ∃ E : σ → aux_sym_1797 → ZMod ((P : ℕ) ^ sc.n), P ∈ sc.ω.S →
      AuxNs2909 (fun o α => E α o) ∧ ∀ α, aux_sym_297 (fun o => E α o ≠ aux_sym_4713 ((P : ℕ) ^ sc.n) (aux_sym_1850 (X α)) o) ≤ sc.τ := by
    intro P
    by_cases hP : P ∈ sc.ω.S
    · have h_step_43370 : ((P : ℕ) : ℝ) ≤ sc.Y := (sc.aux_sym_7862 P hP).2
      have hq' : ∀ α, ((P : ℕ) : ℝ) ^ sc.n ≤ sc.τ * q α := by
        intro α
        have h1 : ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n := pow_le_pow_left₀ (Nat.cast_nonneg _) h_step_43370 _
        have h2 : 0 ≤ sc.Y ^ sc.n := le_trans (by positivity) h1
        have h3 := (J α).hat
        linarith
      obtain ⟨E, aux_sym_4735, aux_sym_2947⟩ := aux_sym_264.zmod_lem_126 hX P sc.n hτ1 hq'
      exact ⟨E, fun _ => ⟨aux_sym_4735, aux_sym_2947⟩⟩
    · exact ⟨fun _ _ => 0, fun h' => absurd h' hP⟩
  choose E hE using hex
  have h_step_455 := (w.dist_log_le_of_nnreal_lem_2 Finset.univ (le_of_eq Finset.card_univ) Fintype.card_pos
    (fun α => (J α).Y (X α)) (fun _ => 1) sc.ω (fun α _ => (J α).mean _ (h_step_6166 α))
    (fun α _ => (J α).approx _ (h_step_6166 α)) (fun _ _ => le_rfl) (by linarith) (by linarith) hep he1 hep rfl
    (aux_sym_264.aux_sym_1658 hN1 (by linarith) (by linarith) hep he1 sc.fld_1990)).2
  simp only [one_smul] at h_step_455
  have h_step_33781 := AuxNs26.mem_of_finset_lem_74 (ω := sc.ω) Finset.univ (fun _ => sc.e)
    (fun α P => ∀ E' : aux_sym_1797 → ZMod ((P : ℕ) ^ sc.n), AuxNs2068 sc.τ E' (aux_sym_1850 (X α)) →
      dist (w.A.auxDef_6224 P ((J α).Y (X α))) (w.aux_decl_194 P sc.n (a α) E') ≤ sc.e)
    fun α _ => (J α).names (X α) (h_step_6166 α)
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h_step_33781
  have hRS : (c₀ : ℝ) * R ≤ S ^ 7 := by
    rcases le_total 0 R with h_step_12408 | h_step_12408
    · calc (c₀ : ℝ) * R ≤ 1 * R := mul_le_mul_of_nonneg_right h_step_19800 h_step_12408
        _ = R := one_mul R
        _ ≤ S ^ 7 := hR
    · have h1 : (c₀ : ℝ) * R ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h_step_36896 h_step_12408
      have h2 : (0 : ℝ) ≤ S ^ 7 := by positivity
      linarith
  have h_step_11716 : (Fintype.card σ + 1 : ℝ) * sc.e ≤ 22 * S * S⁻¹ ^ 14 :=
    mul_le_mul (by linarith) h_step_6125 hep.le (by positivity)
  have h_step_18520 : (21 * Fintype.card σ + 1 : ℝ) * sc.e ≤ 22 * S * S⁻¹ ^ 14 :=
    mul_le_mul (by linarith) h_step_6125 hep.le (by positivity)
  have h_step_29987 : (Fintype.card σ : ℝ) * sc.e + sc.e ≤ S⁻¹ ^ 9 := by
    have h1 := aux_sym_264.aux_le_lem_6633 hS 9 14 (by norm_num)
    have e1 : (Fintype.card σ + 1 : ℝ) * sc.e = Fintype.card σ * sc.e + sc.e := by ring
    linarith
  have h_step_41736 : 20 * (Fintype.card σ : ℝ) * sc.e + sc.e + Fintype.card σ * sc.e ≤ S⁻¹ ^ 2 := by
    have h1 := aux_sym_264.aux_le_lem_6633 hS 2 14 (by norm_num)
    have e1 : (21 * Fintype.card σ + 1 : ℝ) * sc.e = 20 * Fintype.card σ * sc.e + sc.e + Fintype.card σ * sc.e := by
      ring
    linarith
  refine w.of_zmod_dist_lem_12 hreg ht hyr hRS E (fun P hP => ⟨(hE P hP).1, fun α => ((hE P hP).2 α).trans h_step_38468⟩)
    (g := fun _ => ε) (fun _ => hε) (e := ε) (by linarith) (AuxNs26.sum_le_lem_401 (ω := sc.ω) fun _ _ => le_rfl) ?_
  refine AuxNs26.AuxNs6603.mono (ω := sc.ω) (AuxNs26.AuxNs6603.aux_decl_400 (ω := sc.ω) h_step_33781 h_step_455) h_step_29987 ?_
  rintro P hP ⟨hn, hm⟩
  have h_step_11403 := hE P hP
  have h_step_23314 := aux_sym_9833.aux_lem_23252 h_step_11403.1
  have hyx' : dist y (aux_sym_4518 Finset.univ fun α => (J α).Y (X α)) ≤ ε * Real.sqrt (Fintype.card σ) := hyx
  have hsum : dist (aux_sym_4518 Finset.univ fun α => w.A.auxDef_6224 P ((J α).Y (X α)))
      (aux_sym_4518 Finset.univ fun α => w.aux_decl_194 P sc.n (a α) (E P α)) ≤ Fintype.card σ * sc.e := by
    refine (dist_sum_le_of_finset_lem_2 _ _ _).trans ?_
    calc ∑ α, dist (w.A.auxDef_6224 P ((J α).Y (X α))) (w.aux_decl_194 P sc.n (a α) (E P α)) ≤ ∑ _α : σ, sc.e :=
          Finset.sum_le_sum fun α _ => hn α (Finset.mem_univ _) (E P α) ⟨h_step_23314 α, h_step_11403.2 α⟩
      _ = Fintype.card σ * sc.e := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h_step_2030 : dist (w.A.auxDef_6224 P y) (aux_sym_4518 Finset.univ fun α => w.aux_decl_194 P sc.n (a α) (E P α)) ≤
      ε * Real.sqrt (Fintype.card σ) + (20 * Fintype.card σ * sc.e + sc.e) + Fintype.card σ * sc.e :=
    (dist_triangle4 _ (w.A.auxDef_6224 P (aux_sym_4518 Finset.univ fun α => (J α).Y (X α)))
      (aux_sym_4518 Finset.univ fun α => w.A.auxDef_6224 P ((J α).Y (X α))) _).trans
      (add_le_add (add_le_add ((aux_sym_4249.aux_sym_1256.aux_lem_20003 P y _).trans hyx') hm) hsum)
  have aux_sym_903 : w.aux_decl_413 P sc.n (fun α => c₀ • a α) (E P) =
      c₀ • aux_sym_4518 Finset.univ fun α => w.aux_decl_194 P sc.n (a α) (E P α) := by
    unfold aux_sym_9833.AuxNs1686.aux_decl_413
    rw [eq_of_nnreal_finset_lem_15]
    congr 1
    funext α
    exact w.eq_of_zmod_nnreal_lem_55 P (J α).aux_sym_3831 c₀ (h_step_23314 α)
  show dist (w.A.auxDef_6224 P (c₀ • y)) (w.aux_decl_413 P sc.n (fun α => c₀ • a α) (E P)) ≤ ε + S⁻¹ ^ 2
  rw [aux_sym_4249.aux_sym_279.eq_of_nnreal_lem_449, aux_sym_903, aux_sym_4249.aux_sym_10020.dist_eq_of_nnreal_lem]
  have h_step_17208 : 0 ≤ 20 * (Fintype.card σ : ℝ) * sc.e + sc.e + Fintype.card σ * sc.e := by positivity
  have h_step_32356 : (c₀ : ℝ) * (20 * Fintype.card σ * sc.e + sc.e + Fintype.card σ * sc.e) ≤
      20 * Fintype.card σ * sc.e + sc.e + Fintype.card σ * sc.e := mul_le_of_le_one_left h_step_17208 h_step_19800
  calc (c₀ : ℝ) * dist (w.A.auxDef_6224 P y) (aux_sym_4518 Finset.univ fun α => w.aux_decl_194 P sc.n (a α) (E P α))
      ≤ c₀ * (ε * Real.sqrt (Fintype.card σ) + (20 * Fintype.card σ * sc.e + sc.e + Fintype.card σ * sc.e)) := by
        refine mul_le_mul_of_nonneg_left ?_ h_step_36896
        linarith
    _ = ε * (c₀ * Real.sqrt (Fintype.card σ)) +
          c₀ * (20 * Fintype.card σ * sc.e + sc.e + Fintype.card σ * sc.e) := by ring
    _ ≤ ε + S⁻¹ ^ 2 := by rw [h_step_10704]; linarith

end aux_sym_10207.AuxNs214
