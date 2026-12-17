module
public import Proofs.Measure.MeasureLogNnreal21
public import Proofs.Measure.MeasureNnreal16
public import Proofs.Measure.MeasureZmodNnreal34
public import Proofs.Measure.MeasureZmodDistLe73
public import Proofs.Measure.MeasureZmodDistLe78
public import Proofs.Measure.MeasureZmodNnreal37
public import Proofs.Measure.MeasureDistLog11
public import Proofs.Measure.MeasureZmodNnrealEq11
public import Proofs.Measure.MeasureIntegrableIntegralEq77
public import Proofs.Measure.MeasureSqrtNnrealEq2
public import Proofs.Measure.MeasureZmodDist63
public import Proofs.Measure.MeasureZmodDistLe82
public import Proofs.Measure.MeasureDistLogLe25

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

variable {σ : Type} [Fintype σ] [DecidableEq σ]

private theorem dist_le_lem_132 {X : Type} [MetricSpace X] [aux_sym_10020 X] [AuxNs355 X] (u v a b c d : X) :
    dist ((((u ⊞₂ a) ⊞₂ b) ⊞₂ c) ⊞₂ d) ((((v ⊞₂ a) ⊞₂ b) ⊞₂ c) ⊞₂ d) ≤ dist u v := by
  have h1 := dist_lem_19 (((u ⊞₂ a) ⊞₂ b) ⊞₂ c) d (((v ⊞₂ a) ⊞₂ b) ⊞₂ c) d
  have h2 := dist_lem_19 ((u ⊞₂ a) ⊞₂ b) c ((v ⊞₂ a) ⊞₂ b) c
  have h3 := dist_lem_19 (u ⊞₂ a) b (v ⊞₂ a) b
  have h4 := dist_lem_19 u a v a
  simp only [dist_self, add_zero] at h1 h2 h3 h4
  linarith

theorem AuxNs1686.AuxNs346.split {w : AuxNs1686} {ω : AuxNs26} {S G : ℝ} (hreg : AuxNs6363 ω S G) {n : ℕ}
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} (ha : AuxNs2219 ω S n a) (hσ : 2 * (Fintype.card σ : ℝ) ≤ S)
    {q q' : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] (hq : AuxNs2627 ω S n q) (hq' : AuxNs2627 ω S n q')
    (h_step_55426 : ∀ α, (q' α : ℝ) * S ^ 20 ≤ q α) {θ : ℝ≥0} (hθ : (θ : ℝ) ≤ S) {B e : ℝ} (hB : B ≤ 3 * G) (he : e ≤ 5 / 2)
    (h : w.AuxNs346 ω S n a q B e) :
    w.AuxNs346 ω S n (fun P => Sum.elim (fun α i μ => min (a P α i μ) θ) (fun α i μ => a P α i μ - θ))
      (Sum.elim q q') (B + S ^ 30) (e + 1 / S) := by
  classical
  have h_step_4953 : (100 : ℝ) ≤ S := hreg.1
  have hS0 : (0 : ℝ) < S := by linarith
  have hcard : (Fintype.card σ : ℝ) ≤ S := by
    have := (Nat.cast_nonneg (Fintype.card σ) : (0 : ℝ) ≤ _); linarith
  have h_step_13495 : 0 ≤ aux_sym_358 S := by unfold aux_sym_358; positivity
  have h_step_4159 : aux_sym_358 S ≤ 1 / 10 := by
    have hinv : S⁻¹ ≤ 1 / 100 := by rw [inv_le_comm₀ hS0 (by norm_num)]; linarith
    unfold aux_sym_358
    calc S⁻¹ ^ 20 ≤ S⁻¹ ^ 1 := pow_le_pow_of_le_one (by positivity) (by linarith) (by norm_num)
      _ ≤ 1 / 10 := by rw [pow_one]; linarith
  obtain ⟨T, hTS⟩ : ∃ T : ℝ≥0, (T : ℝ) = S := ⟨S.toNNReal, Real.coe_toNNReal _ hS0.le⟩
  obtain ⟨Z, X', I, I', hd, h_step_24688, h_step_42346, h_step_5212, hXI, hIX⟩ := AuxStruct11.aux_lem_24768 q q'
  have h_step_18853 : AuxNs2909 Z := (aux_sym_3104.1 h_step_24688).1
  have h_step_45997 : AuxNs2909 X' := (aux_sym_3104.1 h_step_24688).2.1
  have hst' := AuxStruct11.of_nnreal_card_lem_6 ha hσ θ
  have h_step_9430 := AuxStruct11.aux_lem_4101 hq hq'
  refine AuxNs1686.of_nnreal_lem_119 hst' (AuxStruct11.of_zmod_lem_67 h_step_24688) ?_
  obtain ⟨y₀, f₀, hy₀, hf₀, h_step_24555, h_step_27967⟩ :=
    h (fun α => aux_sym_76 (fun o => Z o α) (aux_sym_1850 fun o => X' o α)) (AuxStruct11.aux_lem_15142 h_step_24688)
  have h_step_29535 := AuxStruct11.zmod_log_le_lem_3 h_step_18853 hS0.le (fun α => (hq α).1) hcard
  have h_step_37984 := AuxStruct11.zmod_log_le_lem_3 h_step_45997 hS0.le (fun α => (hq' α).1) hcard
  have h_step_29385 : H (aux_sym_9859 I) ≤ S ^ 2 := (aux_le_lem_9674 h_step_18853.1 h_step_5212).trans h_step_29535.1
  have h_step_54156 : H (aux_sym_9859 I') ≤ S ^ 2 := (aux_le_lem_9674 h_step_45997.1 hIX).trans h_step_37984.1
  obtain ⟨y, hy, h_step_50292⟩ := w.dist_le_of_nnreal_finset_lem hreg hy₀ hB h_step_18853.1 h_step_45997.1 h_step_29535.1 h_step_37984.1 h_step_29385 h_step_54156 hθ hTS.le
  have key : ∀ P ∈ ω.S, ∃ E : σ ⊕ σ → aux_sym_1797 → ZMod ((P : ℕ) ^ n),
      AuxNs1163 (4 * aux_sym_358 S) E (fun β => aux_sym_1850 (AuxStruct11.zmodDef_81 Z X' β)) ∧
      (dist (w.A.auxDef_6224 P y) ((((w.A.auxDef_6224 P y₀ ⊞₂ θ • aux_sym_9505 (w.A.res P) X') ⊞₂ T • aux_sym_9505 (w.A.res P) Z) ⊞₂
          T • finsetDef_215 (w.A.res P) I) ⊞₂ θ • finsetDef_215 (w.A.res P) I') ≤ S⁻¹ ^ 8 →
        dist (w.A.auxDef_6224 P y) (w.aux_decl_413 P n (Sum.elim (fun α i μ => min (a P α i μ) θ)
          (fun α i μ => a P α i μ - θ)) E) ≤ f₀ P + S⁻¹ ^ 2) := by
    intro P hP
    have h_step_7542 : 7 ≤ (P : ℕ) := ω.aux_sym_9979 P hP
    have h_step_3379 : ∀ α, 4 * (((P : ℕ) ^ n : ℕ) : ℝ) * S ^ 20 ≤ q α := fun α => by
      rw [Nat.cast_pow]; exact (hq α).2 P hP
    have h_step_35802 : ∀ α, 4 * (((P : ℕ) ^ n : ℕ) : ℝ) * S ^ 20 ≤ q' α := fun α => by
      rw [Nat.cast_pow]; exact (hq' α).2 P hP
    have h_step_29987 : ∀ α, (((P : ℕ) ^ n : ℕ) : ℝ) / q α ≤ aux_sym_358 S / 4 := fun α =>
      AuxStruct11.aux_le_lem_8768 hS0 (Nat.cast_nonneg _) (h_step_3379 α)
    have h_step_589 : ∀ α, (((P : ℕ) ^ n : ℕ) : ℝ) / q' α ≤ aux_sym_358 S / 4 := fun α =>
      AuxStruct11.aux_le_lem_8768 hS0 (Nat.cast_nonneg _) (h_step_35802 α)
    have h_step_40849 : ∀ α, (q' α : ℝ) / q α ≤ aux_sym_358 S := fun α =>
      AuxStruct11.aux_le_lem_5010 hS0 (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (q' α))) (h_step_55426 α)
    obtain ⟨F, F', Q, Q', hU, h_step_27221, h_step_55304⟩ := AuxStruct11.zmod_le_lem_30 h_step_24688
      (fun α => AuxStruct11.aux_le_lem_891 h_step_4953 (h_step_3379 α)) (fun α => AuxStruct11.aux_le_lem_891 h_step_4953 (h_step_35802 α))
    have h_step_4308 := AuxStruct11.of_zmod_lem_136 hU h_step_27221 h_step_55304 (t := 4 * aux_sym_358 S) (fun α => (h_step_29987 α).trans (by linarith))
      (fun α => (h_step_589 α).trans (by linarith))
    refine ⟨_, h_step_4308, fun h_step_52168 => ?_⟩
    obtain ⟨-, -, htP⟩ := aux_lem_33213 (by linarith) ha hq (AuxStruct11.aux_lem_15142 h_step_24688)
    obtain ⟨h_step_47097, h_step_37541, h_step_56121, E'', h_step_311⟩ := htP P hP
    obtain ⟨aux_sym_10045, h_step_27417⟩ := AuxStruct11.le_of_zmod_lem_43 h_step_24688 hU h_step_27221 h_step_55304
    have h_step_660 : 0 ≤ (n : ℝ) * Real.log P :=
      mul_nonneg (Nat.cast_nonneg n) (Real.log_nonneg (by exact_mod_cast (Nat.Prime.one_lt P.2).le))
    have h_step_29808 : ∀ t h : ℝ, 0 ≤ aux_sym_406 t h := fun t h => Real.sqrt_nonneg _
    have h1 : dist (w.A.auxDef_6224 P y₀) (w.aux_decl_413 P n (a P) (fun α o => F o α + F' o α)) ≤ f₀ P + S⁻¹ ^ 4 := by
      have h_step_45830 : ∀ α, aux_sym_297 (fun o => E'' α o ≠ F o α + F' o α) ≤ aux_sym_358 S + (aux_sym_358 S / 4 + aux_sym_358 S / 4 + aux_sym_358 S) :=
        fun α => (AuxStruct11.aux_le_lem_6000 (E'' α) (aux_sym_4713 _ (aux_sym_1850 (aux_sym_76 (fun o => Z o α) (aux_sym_1850 fun o => X' o α))))
          (fun o => F o α + F' o α)).trans
            (add_le_add (h_step_311.2 α) ((h_step_27417 α).trans (by linarith [h_step_29987 α, h_step_589 α, h_step_40849 α])))
      have h_step_54295 := w.dist_log_le_of_zmod_lem P h_step_47097 h_step_37541 h_step_311.1 aux_sym_10045 (by positivity)
        (by linarith) h_step_45830
      have h_step_54248 : dist (w.aux_decl_413 P n (a P) E'') (w.aux_decl_413 P n (a P) (fun α o => F o α + F' o α)) ≤ S⁻¹ ^ 4 := by
        refine h_step_54295.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcard (by linarith))
          (h_step_29808 _ _)).trans ?_)
        exact aux_le_lem_2922 h_step_4953 (by positivity) (by linarith) h_step_660 h_step_56121
      calc dist (w.A.auxDef_6224 P y₀) (w.aux_decl_413 P n (a P) (fun α o => F o α + F' o α))
          ≤ dist (w.A.auxDef_6224 P y₀) (w.aux_decl_413 P n (a P) E'') +
              dist (w.aux_decl_413 P n (a P) E'') (w.aux_decl_413 P n (a P) (fun α o => F o α + F' o α)) := dist_triangle _ _ _
        _ ≤ f₀ P + S⁻¹ ^ 4 := add_le_add (h_step_27967 P hP E'' h_step_311) h_step_54248
    have h_step_7463 : AuxNs2909 (aux_sym_352 F Q) := (aux_sym_3104.1 hU).1
    have h_step_18449 : AuxNs2909 (aux_sym_352 F' Q') := (aux_sym_3104.1 hU).2.1
    have h_step_44536 : ∑ α, (((P : ℕ) ^ n : ℕ) : ℝ) / q α ≤ S⁻¹ ^ 19 :=
      (Finset.sum_le_sum fun α _ => h_step_29987 α).trans (by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        exact AuxStruct11.aux_le_lem_9532 h_step_4953 (Nat.cast_nonneg _) hcard)
    have h_step_9505 : ∑ α, (((P : ℕ) ^ n : ℕ) : ℝ) / q' α ≤ S⁻¹ ^ 19 :=
      (Finset.sum_le_sum fun α _ => h_step_589 α).trans (by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        exact AuxStruct11.aux_le_lem_9532 h_step_4953 (Nat.cast_nonneg _) hcard)
    have h_step_41095 : S⁻¹ ^ 19 ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by linarith))
    have h_step_47768 : 0 ≤ Real.log (Fintype.card ((α : σ) → ZMod (q α))) :=
      Real.log_nonneg (by exact_mod_cast Fintype.card_pos)
    have h_step_35217 : 0 ≤ Real.log (Fintype.card ((α : σ) → ZMod (q' α))) :=
      Real.log_nonneg (by exact_mod_cast Fintype.card_pos)
    have hη : dist (aux_sym_9505 (w.core P).W' Z) (aux_sym_9505 (w.core P).W' (aux_sym_352 F Q)) ≤ S⁻¹ ^ 6 :=
      (AuxStruct11.dist_log_le_of_zmod_lem_2 _ h_step_18853 h_step_7463 h_step_27221 (h_step_44536.trans h_step_41095)).trans
        (AuxStruct11.aux_le_lem_8708 h_step_4953 (Finset.sum_nonneg fun α _ => by positivity) h_step_44536 h_step_47768 h_step_29535.2)
    have aux_sym_600 : dist (aux_sym_9505 (w.core P).W' X') (aux_sym_9505 (w.core P).W' (aux_sym_352 F' Q')) ≤ S⁻¹ ^ 6 :=
      (AuxStruct11.dist_log_le_of_zmod_lem_2 _ h_step_45997 h_step_18449 h_step_55304 (h_step_9505.trans h_step_41095)).trans
        (AuxStruct11.aux_le_lem_8708 h_step_4953 (Finset.sum_nonneg fun α _ => by positivity) h_step_9505 h_step_35217 h_step_37984.2)
    have h_step_24761 : ∀ α i μ, a P α i μ ≤ T := fun α i μ => by
      rw [← NNReal.coe_le_coe, hTS]; exact h_step_37541 α i μ
    have h3 := w.dist_log_le_of_zmod_lem_7 P h_step_7542 (θ := θ) h_step_47097 (fun α μ => h_step_24761 α 0 μ) h_step_24761 hd h_step_18853.1 h_step_45997.1 h_step_42346 h_step_5212 hXI hIX hU hη aux_sym_600
      (f := fun β z => (((z β).val : ℕ) : ZMod ((P : ℕ) ^ n)))
      (f' := fun β z => (((z β).val : ℕ) : ZMod ((P : ℕ) ^ n))) (τ' := aux_sym_358 S / 4) (by positivity)
      (by linarith)
      (fun α => (AuxStruct11.zmod_le_lem_37 h_step_27221 α).trans (h_step_29987 α))
      (fun α => (AuxStruct11.zmod_le_lem_37 h_step_55304 α).trans (h_step_589 α))
    have h4 : 4 * S * Fintype.card σ * aux_sym_406 (2 * (aux_sym_358 S / 4)) (n * Real.log P) ≤ S⁻¹ ^ 4 := by
      refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcard (by linarith)) (h_step_29808 _ _)).trans ?_
      exact aux_le_lem_2922 h_step_4953 (by positivity) (by linarith) h_step_660 h_step_56121
    have hsplit : w.aux_decl_413 P n (Sum.elim (fun α i μ => min (a P α i μ) θ) (fun α i μ => a P α i μ - θ))
        (fun β => Sum.elim (fun α o => F o α) (fun α o => F' o α) β) =
        w.aux_decl_413 P n (fun α i μ => min (a P α i μ) θ) (fun α o => F o α) ⊞₂
          w.aux_decl_413 P n (fun α i μ => a P α i μ - θ) (fun α o => F' o α) :=
      AuxNs1686.eq_of_zmod_nnreal_lem_35 w P h_step_7542 (hst'.1 P hP).1 h_step_4308.1
    rw [hsplit]
    have h2 := dist_le_lem_132 (w.A.auxDef_6224 P y₀) (w.aux_decl_413 P n (a P) (fun α o => F o α + F' o α))
      (θ • aux_sym_9505 (w.A.res P) X') (T • aux_sym_9505 (w.A.res P) Z) (T • finsetDef_215 (w.A.res P) I) (θ • finsetDef_215 (w.A.res P) I')
    have hfin := AuxStruct11.aux_sym_6813 (f := f₀ P) h_step_4953 θ.2 hθ
    have h_step_50466 := dist_triangle4 (w.A.auxDef_6224 P y)
      ((((w.A.auxDef_6224 P y₀ ⊞₂ θ • aux_sym_9505 (w.A.res P) X') ⊞₂ T • aux_sym_9505 (w.A.res P) Z) ⊞₂ T • finsetDef_215 (w.A.res P) I) ⊞₂
        θ • finsetDef_215 (w.A.res P) I')
      ((((w.aux_decl_413 P n (a P) (fun α o => F o α + F' o α) ⊞₂ θ • aux_sym_9505 (w.A.res P) X') ⊞₂ T • aux_sym_9505 (w.A.res P) Z) ⊞₂
        T • finsetDef_215 (w.A.res P) I) ⊞₂ θ • finsetDef_215 (w.A.res P) I')
      (w.aux_decl_413 P n (fun α i μ => min (a P α i μ) θ) (fun α o => F o α) ⊞₂
          w.aux_decl_413 P n (fun α i μ => a P α i μ - θ) (fun α o => F' o α))
    rw [hTS] at h3
    have h5 := h_step_50466.trans (add_le_add (add_le_add h_step_52168 h2) h3)
    have aux_sym_10106 := h5.trans (add_le_add (add_le_add le_rfl h1) (add_le_add le_rfl (mul_le_mul_of_nonneg_left h4 (by norm_num))))
    exact aux_sym_10106.trans hfin
  choose! E hE aux_sym_446 using key
  refine w.of_zmod_dist_lem_12 hreg (aux_lem_33213 (by linarith) hst' h_step_9430 (AuxStruct11.of_zmod_lem_67 h_step_24688)) hy le_rfl E hE
    hf₀ (by linarith) h_step_24555 ?_
  exact AuxNs26.AuxNs6603.mono ω h_step_50292 le_rfl fun P hP hg => aux_sym_446 P hP hg

end aux_sym_9833
