module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlaceLe24
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPolyLe22
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace63
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPoly40
import Proofs.NumberField.NumberFieldFinrankIdealLe7

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module aux_sym_4157 Polynomial IntermediateField aux_sym_6463.V AuxNs4718
open scoped Polynomial.Bivariate

namespace aux_sym_5167.aux_sym_3096

variable {hT : AuxStruct81} {s : AuxNs1294} {d : ℕ} {Ω : Type}

private theorem AuxStruct253.of_number_field_place_lem_2 {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {n : ℕ}
    {E : Submodule F K} {Λ : Submodule (𝓞 F) K} {N : InfinitePlace F → K → ℝ} {Q Q' : ℝ} {f : Fin n → K}
    {lam : Fin n → ℝ} (h : AuxStruct253 E Λ N Q f lam) (hQ : Q ≤ Q') (hN : ∀ v t, 0 ≤ N v t) :
    AuxStruct253 E Λ N Q' f lam := by
  obtain ⟨N₀, hN₀, h_step_38679, hc⟩ := h.index
  exact
    { linearIndependent := h.linearIndependent
      span_eq := h.span_eq
      mem := h.mem
      index := ⟨N₀, hN₀, h_step_38679.trans hQ, hc⟩
      norm_le := h.norm_le
      aux_sym_9849 := fun v c a => (h.aux_sym_9849 v c a).trans (mul_le_mul_of_nonneg_right hQ (hN v _)) }

theorem AuxNs1083.of_exp_lem_18 (V : AuxNs1083 hT s d Ω) (o : Ω) {B : ℝ} (hB : 0 ≤ B)
    (hQ : V.aux_sym_7170 * ((discr (V.X o).F).natAbs : ℝ) ^ V.aux_sym_7170 ≤ Real.exp B)
    (h : ∀ a, V.lam o ⟨AuxNs175.aux_decl_324 s.σ.g s.σ.two_le, a⟩ ≤ Real.exp B)
    (h' : ∀ a, Real.exp (-B) ≤ V.lam o ⟨AuxNs175.aux_decl_225 s.σ.g s.σ.two_le, a⟩) : (V.X o).AuxNs154 B := by
  set C := V.C o
  have hN : ∀ k v t, 0 ≤ (C.aux_sym_2690 hT).norm s.aux_sym_4591 k v t := fun _ _ _ => AuxNs6782.norm_le_lem_4 _
  have h4 := (V.reduced o (AuxNs175.aux_decl_324 s.σ.g s.σ.two_le)).of_number_field_place_lem_2 hQ (hN _)
  have h_step_21241 := (V.reduced o (AuxNs175.aux_decl_225 s.σ.g s.σ.two_le)).of_number_field_place_lem_2 hQ (hN _)
  refine ⟨_, _, _, _, _, _, _, _, _, h4, h_step_21241, fun l hl => ?_, fun t ht => ?_, fun v t _ => hN _ v t,
    fun v t ht => ?_, h, h'⟩
  · have hb := AuxNs3311.aux_eq_lem_15319 C (V.admissible o) hl hT 4
    refine ⟨fun t ht => hb ▸ AuxNs6782.aux_iff_lem_59.1 ht l, fun t ht => ?_⟩
    rw [← hb] at ht
    exact AuxNs6782.mem_of_submodule_lem_67 h4.span_eq h4.mem ht
  · exact AuxNs6782.prod_mem_lem_30 ht (prod_mem_lem_2 fun i => AuxNs6782.aux_mem_lem_1398 (ht i))
  · calc _ ≤ ∏ i, (C.aux_sym_2690 hT).norm s.aux_sym_4591 4 v (t i) := AuxNs6782.norm_prod_le_lem t
      _ ≤ _ := le_mul_of_one_le_left (Finset.prod_nonneg fun i _ => hN _ v _) (Real.one_le_exp hB)

theorem AuxStruct320.aux_le_lem_8243 (h_step_50015 : numberFieldPlaceMvpolyDef_12) (hT : AuxStruct81) (hs : s.AuxNs670)
    (V : AuxStruct320 s d Ω) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ρ > (0 : ℝ), ∀ o, (V.X o).size ≤ ρ * V.J o → (V.X o).AuxNs154 (δ * V.J o) := by
  obtain ⟨W, rfl⟩ := V.aux_eq_lem_7066 hT
  obtain ⟨ρ₁, h_step_44265, h₁⟩ := W.exp_le_lem_76 h_step_50015 hs hδ
  obtain ⟨ρ₂, h_step_49900, h₂⟩ := W.exp_le_lem_34 h_step_50015 hs hδ
  set L : ℝ := (W.aux_sym_7170 : ℝ)
  have hL : 0 ≤ L := Nat.cast_nonneg _
  have aux_sym_5417 : 0 ≤ Real.log (L + 1) := Real.log_nonneg (by linarith)
  set h_step_45275 := δ / (L + Real.log (L + 1) + 1)
  have h_step_829 : 0 < h_step_45275 := div_pos hδ (by positivity)
  have h_step_32688 : h_step_45275 * (L + Real.log (L + 1)) ≤ δ := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  refine ⟨min ρ₁ (min ρ₂ h_step_45275), lt_min h_step_44265 (lt_min h_step_49900 h_step_829), fun o ho => ?_⟩
  have aux_sym_5952 := W.aux_sym_95 o
  have hs₁ := ho.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (by linarith))
  have hs₂ := ho.trans (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _)) (by linarith))
  have hs₃ := ho.trans (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_right _ _)) (by linarith))
  have hsize := (W.X o).aux_le_lem_10575
  have hD : 1 + Real.log |(discr (W.X o).F : ℝ)| ≤ (W.X o).size := log_le_of_finset_lem_5 _
  have hpos : (0 : ℝ) < ((discr (W.X o).F).natAbs : ℝ) := by
    exact_mod_cast Int.natAbs_pos.2 (discr_ne_zero (W.X o).F)
  have h_step_41001 : Real.log ((discr (W.X o).F).natAbs : ℝ) ≤ h_step_45275 * W.J o := by
    rw [Nat.cast_natAbs]
    push_cast
    linarith
  refine W.of_exp_lem_18 o (by positivity) ?_ (h₁ o hs₁) (h₂ o hs₂)
  calc L * ((discr (W.X o).F).natAbs : ℝ) ^ W.aux_sym_7170
      ≤ Real.exp (Real.log (L + 1)) * Real.exp (L * Real.log ((discr (W.X o).F).natAbs : ℝ)) := by
        rw [Real.exp_log (by linarith), ← Real.log_rpow hpos, Real.exp_log (by positivity), Real.rpow_natCast]
        exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = Real.exp (Real.log (L + 1) + L * Real.log ((discr (W.X o).F).natAbs : ℝ)) := (Real.exp_add _ _).symm
    _ ≤ Real.exp (δ * W.J o) := by
        apply Real.exp_le_exp.2
        have h1 : Real.log (L + 1) ≤ Real.log (L + 1) * (h_step_45275 * W.J o) :=
          le_mul_of_one_le_right aux_sym_5417 (by linarith)
        have h2 : L * Real.log ((discr (W.X o).F).natAbs : ℝ) ≤ L * (h_step_45275 * W.J o) :=
          mul_le_mul_of_nonneg_left h_step_41001 hL
        nlinarith

theorem aux_lem_17984 (h_step_50015 : numberFieldPlaceMvpolyDef_12) (hT : AuxStruct81) : AuxNs42 := by
  intro g d hg δ hδ
  refine ⟨auxDef_3974 g, ?_⟩
  by_contra H
  have H' : ∀ n : ℕ, ∃ X : aux_sym_2482 g d, X.auxDef_12194 (auxDef_3974 g) ∧ ∃ (J : ℝ) (e : Fin (aux_sym_8316 g d) → X.K),
      X.AuxNs63 J e ∧ X.size ≤ 1 / ((n : ℝ) + 1) * J ∧ ¬X.AuxNs154 (δ * J) := by
    intro n
    by_contra hn
    push Not at hn
    exact H ⟨1 / ((n : ℝ) + 1), by positivity, fun X hX J e he hs => hn X hX J e he hs⟩
  choose X hX J e he hs hnb using H'
  have hJ₀ : ∀ n, 0 ≤ J n := fun n =>
    (mul_nonneg_iff_of_pos_left (by positivity)).1 (zero_le_one.trans ((X n).aux_le_lem_10575.trans (hs n)))
  have aux_sym_5952 : ∀ n, (X n).size ≤ J n := fun n =>
    (hs n).trans (mul_le_of_le_one_left (hJ₀ n) (div_le_one_of_le₀ (by linarith [n.cast_nonneg (α := ℝ)])
      (by positivity)))
  obtain ⟨ρ, hρ, hb⟩ := aux_le_lem_4682 hg
    (fun _ _ hs' _ V => AuxStruct320.aux_le_lem_8243 h_step_50015 hT hs' V hδ) X J e hX aux_sym_5952 he
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hρ
  exact hnb n (hb n ((hs n).trans (mul_le_mul_of_nonneg_right hn.le (hJ₀ n))))

end aux_sym_5167.aux_sym_3096
