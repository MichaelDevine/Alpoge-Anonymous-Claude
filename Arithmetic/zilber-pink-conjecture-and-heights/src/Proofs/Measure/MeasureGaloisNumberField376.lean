module
public import Proofs.Measure.MeasureGaloisNumberField375
public import Proofs.Measure.MeasureGaloisNumberFieldDefs12
public import Proofs.Measure.MeasureZmodPrime172
public import Proofs.Measure.MeasureGaloisNumberField263
public import Proofs.Galois.GaloisNumberFieldFinrankLt3
public import Proofs.Measure.MeasureGaloisNumberFieldLe364
public import Proofs.General.LogSqrtLe6
public import Proofs.General.LogSqrtLe17
public import Proofs.Measure.MeasureGaloisNumberFieldEq146

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace aux_sym_9833.Field.AuxNs305
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833.Field

namespace AuxNs1686
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : AuxNs1686 L)

set_option maxHeartbeats 800000 in
theorem sqrt_card_of_log_lem_6 {sc : AuxStruct286} {β : L ≃ₐ[ℚ] L} {σ : Type} [Fintype σ] [DecidableEq σ]
    {q : σ → ℕ} [∀ α, NeZero (q α)] [Nonempty σ] {S B e' r z : ℝ} {s : Nat.Primes → σ → ℕ → ℝ → ℝ≥0}
    {a : σ → ℕ → ℝ → ℝ≥0}
    (h_step_3908 : w.AuxNs346 sc.ω S sc.n s β q B e') (J : ∀ α, w.AuxNs3805 sc β (q α) (a α))
    (hst : ∀ P ∈ sc.ω.S, ∀ α, AuxNs5949 sc.n (s P α)) (hs : ∀ P α m μ, s P α m μ ≤ 1) (hr : 0 ≤ r)
    (hd : ∀ P ∈ sc.ω.S, ∑ α, Cone.aux_sym_6029 (P : ℕ) sc.n (s P α) (a α) ≤ r ^ 2)
    (hz : ∀ P ∈ sc.ω.S, sc.n * Real.log P ≤ z)
    (hτ : sc.τ ≤ aux_sym_358 S) (hS : 1 ≤ S) (hR : S ^ 3 ≤ sc.G) (hB : B ^ 2 ≤ sc.ω.Λ) (aux_sym_7719 : e' ≤ 1)
    (hN : 10 * (Fintype.card σ : ℝ) ≤ sc.T) (hc : w.aux_sym_9065 ≤ sc.T)
    (X : ∀ α, aux_sym_1797 → aux_sym_8728 w.D (q α)) (hX : AuxNs2909 (fun o α => X α o)) :
    w.aux_sym_49 (w.nnrealFinsetDef J X) (S ^ 3) B
      (Real.sqrt (r ^ 2 + 10 ^ 4 * (Fintype.card σ : ℝ) ^ 2 * (e' + sc.e) * z)) := by
  classical
  set N : ℕ := Fintype.card σ
  have h_step_7190 : 0 < N := Fintype.card_pos
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast h_step_7190
  have he0 : 0 < sc.e := sc.aux_sym_1729
  have hT : 100 ≤ sc.T := sc.aux_sym_5686
  have h_step_14050 : sc.e ≤ 1 / sc.T := sc.aux_sym_2272
  have he1 : sc.e ≤ 1 / 100 := h_step_14050.trans (one_div_le_one_div_of_le (by norm_num) hT)
  have hNe : (N : ℝ) * sc.e ≤ 1 / 10 := by
    have h1 : (N : ℝ) * sc.e ≤ N * (1 / sc.T) := mul_le_mul_of_nonneg_left h_step_14050 (by positivity)
    have h2 : (N : ℝ) * (1 / sc.T) ≤ 1 / 10 := by
      rw [mul_one_div, div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    linarith
  have hG : 100 ≤ sc.G := hT.trans sc.aux_sym_10381
  have h_step_41074 : 10 * (N : ℝ) ≤ sc.G := hN.trans sc.aux_sym_10381
  have hτ1 : sc.τ ≤ 1 := by
    have h := sc.fld_2523
    have h0 : 0 ≤ sc.e / sc.T := div_nonneg he0.le (by linarith)
    have h1 : sc.e / sc.T ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    calc sc.τ ≤ (sc.e / sc.T) ^ 4 := h
      _ ≤ 1 := pow_le_one₀ h0 h1
  have aux_sym_1538 : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.card_le_lem_2
  have hdc : (Fintype.card w.D : ℝ) ≤ w.aux_sym_9065 := w.card_le_lem_138
  have aux_sym_4071 : w.aux_sym_9065 ≤ sc.G := hc.trans sc.aux_sym_10381
  have h_step_21523 : (Fintype.card w.D : ℝ) ≤ sc.G := hdc.trans aux_sym_4071
  have hc0 : 0 ≤ w.aux_sym_9065 := by linarith
  have h_step_6166 : ∀ α, AuxNs2909 (X α) := fun α => (aux_iff_lem_1763.mp hX).1 α
  have hIn : w.AuxStruct101 sc.ω := (J (Classical.arbitrary σ)).aux_sym_1790
  obtain ⟨y, f, hy, aux_sym_706, hfm, hfy⟩ := h_step_3908 X hX
  have he'0 : 0 ≤ e' :=
    le_trans (Finset.sum_nonneg fun P _ => mul_nonneg (sc.ω.nonneg P) (aux_sym_706 P)) hfm
  set I : ℝ := N * sc.G + w.aux_sym_9065 * N * (N * (sc.G + 2)) * Real.log (2 * (N * (sc.G + 2)) / sc.e) with h_step_23368
  have hI : sc.e * I ≤ sc.G ^ 7 := LogSqrtNs12.aux_sym_33 hG he0 he1 hN1 h_step_41074 hc0 aux_sym_4071
  have hI0 : 0 ≤ I := by
    have hq : 1 ≤ 2 * (N * (sc.G + 2)) / sc.e := by
      rw [le_div_iff₀ he0]; nlinarith
    have := Real.log_nonneg hq
    positivity
  obtain ⟨h_step_33555, hcomm⟩ := w.dist_log_le_of_nnreal_lem_2 Finset.univ (N := N) le_rfl h_step_7190
    (fun α => (J α).Y (X α)) (fun _ => 1) sc.ω hIn (R₀ := sc.G) (B₀ := sc.G) (e₀ := sc.e) (e₁ := sc.e / 4)
    (S := N * (sc.G + 2)) (fun α _ => ((J α).aux_sym_3123 _ (h_step_6166 α)).aux_sym_181) (fun α _ => (J α).approx _ (h_step_6166 α))
    (fun _ _ => le_rfl) (by linarith) (by linarith) he0 (by linarith) (by positivity) rfl
    (LogSqrtNs12.aux_le_lem_5500 hG he0 he1 hN1 h_step_41074 sc.fld_1990 (by linarith) h_step_21523 hI0 hI)
  simp only [one_smul] at h_step_33555 hcomm
  obtain ⟨P₀, hP₀⟩ : sc.ω.S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have := sc.ω.aux_sym_7409
    rw [h, Finset.sum_empty] at this
    exact zero_ne_one this
  have aux_sym_10234 : 1 ≤ z := by
    have h7 : (7 : ℝ) ≤ (P₀ : ℕ) := by exact_mod_cast sc.ω.aux_sym_9979 P₀ hP₀
    have aux_sym_5417 : 1 ≤ Real.log (P₀ : ℕ) := by
      rw [Real.le_log_iff_exp_le (by linarith)]
      linarith [Real.exp_one_lt_d9]
    have hn : (1 : ℝ) ≤ sc.n := by exact_mod_cast sc.aux_sym_1418
    nlinarith [hz P₀ hP₀]
  set r₁ := min r (Real.sqrt (N * z)) with hr₁
  set η := (2 * e' + sc.e) + r₁ + N * sc.e + (20 * N * sc.e + sc.e / 4) with hη
  have hM1 := AuxNs26.le_of_sum_lem_38 sc.ω aux_sym_706 (K := 2 * e' + sc.e) (by linarith) hfm
  have hM2 := AuxNs26.mem_of_finset_lem_74 sc.ω Finset.univ (fun _ => sc.e) _
    (fun α _ => (J α).names (X α) (h_step_6166 α))
  have h_step_49001 : sc.ω.AuxNs6603 (e' / (2 * e' + sc.e) + ∑ _α : σ, sc.e + sc.e / 4)
      fun P => dist (w.aux_sym_27 P y) (w.aux_sym_27 P (w.nnrealFinsetDef J X)) ≤ η := by
    refine AuxNs26.AuxNs6603.mono sc.ω (AuxNs26.AuxNs6603.aux_decl_400 sc.ω (AuxNs26.AuxNs6603.aux_decl_400 sc.ω hM1 hM2) hcomm) le_rfl ?_
    rintro P hP ⟨⟨hfP, h_step_33781⟩, h_step_48520⟩
    have hSp : P ∈ w.aux_sym_5458 := hIn (Finset.mem_coe.mpr hP)
    have h_step_7542 : 7 ≤ (P : ℕ) := sc.ω.aux_sym_9979 P hP
    have h_step_43370 : (P : ℝ) ≤ sc.Y := (sc.aux_sym_7862 P hP).2
    have h_step_33655 : (0 : ℝ) ≤ sc.Y := le_trans (by positivity) h_step_43370
    have h_step_43576 : ∀ α, ((P : ℕ) : ℝ) ^ sc.n ≤ sc.τ * q α / 10 := fun α => by
      have h1 : ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n := pow_le_pow_left₀ (by positivity) h_step_43370 _
      have h2 := (J α).hat
      have h3 : sc.Y ^ sc.n ≤ (Fintype.card w.D : ℝ) * sc.Y ^ sc.n :=
        le_mul_of_one_le_left (pow_nonneg h_step_33655 _) aux_sym_1538
      linarith
    have aux_sym_2439 : ∀ α, (0 : ℝ) < q α := fun α => by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (q α))
    have hm : ∀ α, (P : ℕ) ^ sc.n ≤ q α := fun α => by
      have h := h_step_43576 α
      have h' : ((P : ℕ) : ℝ) ^ sc.n ≤ q α := by nlinarith [aux_sym_2439 α, sc.aux_sym_3445]
      exact_mod_cast h'
    obtain ⟨E, h_step_50981, h_step_25703⟩ := zmod_le_lem_6 w (β := β) hX hSp (n := sc.n) hm
    have h_step_24262 : ∀ α, aux_sym_297 (fun o => E α o ≠ w.aux_sym_3555 P sc.n (aux_sym_1850 (w.aux_decl_33 β) (X α o))) ≤ sc.τ := fun α => by
      refine (h_step_25703 α).trans ?_
      rw [div_le_iff₀ (aux_sym_2439 α)]
      push_cast
      nlinarith [h_step_43576 α, sc.aux_sym_3445, aux_sym_2439 α]
    have h_step_36301 : w.AuxNs1163 P sc.n (aux_sym_358 S) E (fun α o => aux_sym_1850 (w.aux_decl_33 β) (X α o)) :=
      ⟨h_step_50981, fun α => (h_step_24262 α).trans hτ⟩
    have hIs : ∀ α, w.AuxNs4512 P sc.n sc.τ (E α) (fun o => aux_sym_1850 (w.aux_decl_33 β) (X α o)) :=
      fun α => ⟨(aux_iff_lem_1763.mp h_step_50981).1 α, h_step_24262 α⟩
    have h1 : dist (w.aux_sym_27 P y) (w.aux_sym_345.aux_decl_413 P sc.n (s P) E) ≤ f P := hfy P hP E h_step_36301
    have h2 : dist (w.aux_sym_345.aux_decl_413 P sc.n (s P) E) (w.aux_sym_345.aux_decl_413 P sc.n a E) ≤ r₁ := by
      have hsq := w.dist_sum_eq_of_zmod_lem h_step_7542 (hst P hP) (fun α => (J α).aux_sym_3831) h_step_50981
      have hdist : dist (w.aux_sym_345.aux_decl_413 P sc.n (s P) E) (w.aux_sym_345.aux_decl_413 P sc.n a E) =
          Real.sqrt (∑ α, Cone.aux_sym_6029 (P : ℕ) sc.n (s P α) (a α)) := by
        rw [← hsq, Real.sqrt_sq dist_nonneg]
      rw [hdist]
      refine le_min ?_ ?_
      · calc Real.sqrt (∑ α, Cone.aux_sym_6029 (P : ℕ) sc.n (s P α) (a α)) ≤ Real.sqrt (r ^ 2) :=
              Real.sqrt_le_sqrt (hd P hP)
          _ = r := Real.sqrt_sq hr
      · refine Real.sqrt_le_sqrt ?_
        calc ∑ α, Cone.aux_sym_6029 (P : ℕ) sc.n (s P α) (a α) ≤ ∑ _α : σ, (sc.n * Real.log (P : ℕ) : ℝ) :=
              Finset.sum_le_sum fun α _ => Cone.log_le_of_prime_nnreal_lem _ _ (hs P α) (J α).le_one
          _ = N * (sc.n * Real.log (P : ℕ)) := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          _ ≤ N * z := mul_le_mul_of_nonneg_left (hz P hP) (by positivity)
    have h3 : dist (w.aux_sym_345.aux_decl_413 P sc.n a E) (aux_sym_4518 Finset.univ fun α => w.aux_sym_27 P ((J α).Y (X α))) ≤
        N * sc.e := by
      calc dist (w.aux_sym_345.aux_decl_413 P sc.n a E) (aux_sym_4518 Finset.univ fun α => w.aux_sym_27 P ((J α).Y (X α)))
          ≤ ∑ α ∈ Finset.univ, dist (w.aux_sym_345.aux_decl_194 P sc.n (a α) (E α)) (w.aux_sym_27 P ((J α).Y (X α))) :=
            dist_sum_le_of_finset_lem_2 _ _ _
        _ ≤ ∑ _α ∈ (Finset.univ : Finset σ), sc.e := Finset.sum_le_sum fun α _ => by
            exact (dist_comm _ _).trans_le (h_step_33781 α (Finset.mem_univ α) (E α) (hIs α))
        _ = N * sc.e := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have h4 : dist (aux_sym_4518 Finset.univ fun α => w.aux_sym_27 P ((J α).Y (X α))) (w.aux_sym_27 P (w.nnrealFinsetDef J X)) ≤
        20 * N * sc.e + sc.e / 4 := by
      rw [dist_comm]; exact h_step_48520
    have h2' : @dist ((w.A.res P).M.F) _ (w.aux_sym_345.aux_decl_413 P sc.n (s P) E) (w.aux_sym_345.aux_decl_413 P sc.n a E) ≤ r₁ := h2
    have h_step_54981 : @dist ((w.A.res P).M.F) _ (w.aux_sym_345.aux_decl_413 P sc.n a E)
        (aux_sym_4518 Finset.univ fun α => w.aux_sym_27 P ((J α).Y (X α))) ≤ N * sc.e := h3
    have h_step_35581 := dist_triangle4 (w.aux_sym_27 P y) (w.aux_sym_345.aux_decl_413 P sc.n (s P) E) (w.aux_sym_345.aux_decl_413 P sc.n a E)
      (aux_sym_4518 Finset.univ fun α => w.aux_sym_27 P ((J α).Y (X α)))
    have h_step_45668 := dist_triangle (w.aux_sym_27 P y) (aux_sym_4518 Finset.univ fun α => w.aux_sym_27 P ((J α).Y (X α)))
      (w.aux_sym_27 P (w.nnrealFinsetDef J X))
    rw [hη]
    linarith
  have h_step_37034 : ∑ _α : σ, sc.e = N * sc.e := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h_step_6520 : e' / (2 * e' + sc.e) ≤ 1 / 2 := by
    rw [div_le_iff₀ (by linarith)]; linarith
  have h_step_43002 := LogSqrtNs12.aux_le_lem_4203 hG he0 he1 hN1 h_step_41074 sc.fld_1990 hB (by linarith) h_step_21523 hc0 aux_sym_4071 hI0 hI
  have hε : (e' / (2 * e' + sc.e) + ∑ _α : σ, sc.e + sc.e / 4) +
      (Fintype.card w.D : ℝ) * (B + I + w.aux_sym_9065 * (2 * (N * (sc.G + 2)) + 1) *
        (2 * (2 * (N * (sc.G + 2)) + 1) / (sc.e / 64))) /
        (sc.e ^ 2 / (512 * (2 * (N * (sc.G + 2)) + 1)) * sc.ω.Λ) < 1 := by
    rw [h_step_37034]; linarith
  have hx : w.aux_sym_49 y (S ^ 3) B 0 := ⟨y, hy, by simp⟩
  have aux_sym_6639 : S ^ 3 + 2 * (sc.e / 64) ≤ 2 * (N * (sc.G + 2)) + 1 := by
    have h : sc.G + 2 ≤ N * (sc.G + 2) := le_mul_of_one_le_left (by linarith) hN1
    linarith only [hR, h, he1, he0, hG]
  have h_step_26914 : 2 * (N * (sc.G + 2)) + 2 * (sc.e / 64) ≤ 2 * (N * (sc.G + 2)) + 1 := by linarith
  have hK : 0 < sc.e ^ 2 / (512 * (2 * (N * (sc.G + 2)) + 1)) := by positivity
  have key := w.dist_sqrt_le_lem_4 hx h_step_33555 (by positivity) aux_sym_6639 h_step_26914 hK sc.ω hIn h_step_49001 hε
  have h_step_26957 : Real.sqrt (8 * (2 * (N * (sc.G + 2)) + 1) * (sc.e ^ 2 / (512 * (2 * (N * (sc.G + 2)) + 1)))) =
      sc.e / 8 := by
    have hpos : (0 : ℝ) < 2 * (N * (sc.G + 2)) + 1 := by positivity
    rw [show 8 * (2 * (N * (sc.G + 2)) + 1) * (sc.e ^ 2 / (512 * (2 * (N * (sc.G + 2)) + 1))) = (sc.e / 8) ^ 2 by
      field_simp; ring]
    exact Real.sqrt_sq (by positivity)
  rw [h_step_26957] at key
  have h_step_41138 : 0 ≤ r₁ := le_min hr (Real.sqrt_nonneg _)
  refine ⟨y, hy, ?_⟩
  calc dist y (w.nnrealFinsetDef J X) ≤ r₁ + (2 * e' + 63 * N * sc.e) := by
        have hk : dist y (w.nnrealFinsetDef J X) ≤ η + 2 * (0 + 20 * N * sc.e + 4 * (sc.e / 64)) + sc.e / 8 := key
        rw [hη] at hk
        have h_step_47568 : sc.e ≤ N * sc.e := le_mul_of_one_le_left he0.le hN1
        linarith
    _ ≤ Real.sqrt (r ^ 2 + 10 ^ 4 * (N : ℝ) ^ 2 * (e' + sc.e) * z) :=
        sqrt_le_lem_92 h_step_41138 (min_le_left _ _) (min_le_right _ _) hN1 aux_sym_10234 he0 he1 hNe he'0 aux_sym_7719

end AuxNs1686

end aux_sym_9833.Field.AuxNs305
