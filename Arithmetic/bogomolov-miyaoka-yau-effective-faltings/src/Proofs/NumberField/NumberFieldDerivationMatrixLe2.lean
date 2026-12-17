import Proofs.NumberField.NumberFieldPlaceMatrix18
import Proofs.General.AuxModule63
import Proofs.NumberField.NumberFieldMatrixDet24

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxNs1402

open Module AuxNs6291 NumberField AuxNs5946 AuxNs9 aux_sym_3661
open scoped Classical

variable {K : Type} [Field K] [Algebra aux_sym_7787 K] {X : Frame aux_sym_7787 K} {s r : ℕ} {b : Fin s → aux_sym_7787}

theorem aux_le_lem_901 {v : aux_sym_7787 → ℝ} {N w : ℕ} {f : Fin r → K} {a c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (h : ∀ Q : Fin r → aux_sym_9762 aux_sym_7787 K, (∀ j, (Q j).aux_decl_218 0 X.x) → a * det_aux v X b w f Q ≤ c) : a * iSupDef_4 v X b N w f ≤ c := by
  rw [iSupDef_4, Real.mul_iSup_of_nonneg ha]
  exact Real.iSup_le (fun Q => h _ fun j => (Q.2 j).1) hc

theorem det_sum_eq_of_matrix_lem_23 [AuxNs699 aux_sym_7787 K] (c : AuxNs2638) (eq : finsetEvalSumDef_2) (hb : AuxNs364 X b) (v : AbsoluteValue aux_sym_7787 ℝ) {w : ℕ}
    (hw : 0 < w) {f : Fin r → K} (hf : ∀ j, f j ∈ X.R w 0) (γ : Matrix (Fin r) (Fin r) aux_sym_7787) {Q : Fin r → aux_sym_9762 aux_sym_7787 K}
    (hQ : ∀ j, (Q j).aux_decl_218 0 X.x) : det_aux v X b w (fun i => ∑ j, γ i j • f j) Q = v γ.det * det_aux v X b w f Q := by
  unfold det_aux
  by_cases h : ∃ j, (Q j).val X.x ∈ Set.range b
  · obtain ⟨j, l, hl⟩ := h
    have h0 : (⨅ l, v ((Q j).val X.x - b l)) = 0 := le_antisymm
      ((ciInf_le (Set.finite_range _).bddBelow l).trans_eq (by rw [hl, sub_self, map_zero]))
      (Real.iInf_nonneg fun l => v.nonneg _)
    rw [Finset.prod_eq_zero (Finset.mem_univ j) (by rw [h0]; exact zero_pow hw.ne'), mul_zero, mul_zero, mul_zero]
  rw [← mul_assoc, ← map_mul, ← Matrix.det_mul]
  congr 3
  ext i j
  rw [Matrix.mul_apply, Matrix.of_apply, AuxNs3629.sum_lem_4 c (Q j) f (γ i) fun k =>
    (eq K X s b hb w (f k) (hf k) (Q j) (hQ j) fun e => h ⟨j, e⟩).1]
  simp

theorem aux_lem_33068 (G : aux_sym_3661.AuxStruct184) : logDef_84 := by
  intro g N₀
  have fl := AuxNs4393 G.val G.aux_sym_7165 (AuxNs4144 G.aux_sym_5632 G.val G.fld_2074.eq aux_lem_3594)
  obtain ⟨c, hc⟩ : ∃ c : ℕ, c = (33 * N₀ ^ 2).factorial ^ (33 * N₀ ^ 2 + 1) := ⟨_, rfl⟩
  obtain ⟨c', hc'⟩ : ∃ c : ℕ, c = N₀.factorial ^ (N₀ ^ 2 * 32 + 1) := ⟨_, rfl⟩
  have c0 : c ≠ 0 := hc ▸ pow_ne_zero _ (Nat.factorial_ne_zero _)
  have h_step_5013 : c' ≠ 0 := hc' ▸ pow_ne_zero _ (Nat.factorial_ne_zero _)
  refine ⟨(c ^ 3 * c') ^ dim g 32, by positivity, fun F K _ _ _ _ _ _ n C X s b v y hP aux_sym_6589 hS a ha => ?_⟩
  have hN := Nat.le_self_pow two_ne_zero N₀
  have one : ∀ (w : ℕ) φ, 0 < w → w ≤ 32 → φ ∈ X.R w 0 ∧ aux_sym_3628 v X b (33 * N₀ ^ 2) w φ → (c : aux_sym_7787) • φ ∈ X.R w 0 ∧
      ∀ V : ValuationSubring K, algHomDef_30 V v → ∃ d ∈ V, ∃ u ∈ Finset.univ.image fun i => X.x - algebraMap aux_sym_7787 K (b i),
        (c : aux_sym_7787) • φ = d * (X.D u / u) ^ w := fun w φ h0 h1 h => ⟨Submodule.smul_mem _ _ h.1, fun V hV => by
    obtain ⟨i, hi⟩ := fl N₀ _ w K X s b hP.branch hP.le (by nlinarith) h0 v aux_sym_6589 φ h.1 h.2 V hV
    have hD : X.D (X.x - algebraMap aux_sym_7787 K (b i)) = 1 := by rw [map_sub, X.hD, X.D.map_algebraMap, sub_zero]
    have hu : X.x - algebraMap aux_sym_7787 K (b i) ≠ 0 := fun e => by simp [e] at hD
    refine ⟨_, hi, _, Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩, ?_⟩
    rw [hD, mul_assoc, ← mul_pow, mul_one_div_cancel hu, one_pow, mul_one, Algebra.smul_def, map_natCast, hc]
    push_cast
    rfl⟩
  obtain ⟨e, γ, he, hγ, hy⟩ := hS (fun i => (c : aux_sym_7787) • a i) _ fun i => ⟨one 7 _ (by omega) (by omega) (ha i).1,
    one 7 _ (by omega) (by omega) (ha i).2.1, one 17 _ (by omega) (by omega) (ha i).2.2⟩
  have q0 : (c : aux_sym_7787) ≠ 0 := Nat.cast_ne_zero.2 c0
  have p0 := v.pos q0
  have p1 : 0 < v c' := v.pos (Nat.cast_ne_zero.2 h_step_5013)
  have hw : (fun i => aux_decl_357 X (a i)) = fun i => ∑ j, (((c : aux_sym_7787) ^ 3)⁻¹ • γ) i j • e j := funext fun i => by
    simp only [Matrix.smul_apply, smul_assoc, ← Finset.smul_sum, ← hγ]
    rw [eq_inv_smul_iff₀ (pow_ne_zero 3 q0)]
    simp only [aux_decl_357, Prod.smul_fst, Prod.smul_snd, Derivation.map_smul]
    simp only [Algebra.smul_def, map_pow]
    ring
  refine aux_le_lem_901 (Real.exp_pos _).le one_pos.le fun Q hQ => ?_
  have h := (G.fld_1256 K X s b hP.branch v 32 _ e 1 (v c')⁻¹ (by omega) (by positivity) (fun j => (he j).1)
    (fun i Q hQ ρ hρ hb => by
      have h := G.fld_2074.fin K X s b hP.branch v N₀ 32 aux_sym_6589 (le_self_add.trans hP.le) _ (he i).1 (he i).2 Q hQ ρ hρ hb
      simp only [Matrix.one_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
      rwa [← one_div, le_div_iff₀' p1, hc', Nat.cast_pow, map_pow]) Q hQ).2 aux_sym_6589
  rw [Matrix.det_one, map_one, one_mul] at h
  rw [hw, det_sum_eq_of_matrix_lem_23 G.aux_sym_5632 G.fld_2074.eq hP.branch v (w := 32) (by omega) (fun j => (he j).1) _ hQ, Matrix.det_smul, Real.exp_add,
    Real.exp_log (v.pos (Nat.cast_ne_zero.2 (by positivity)))]
  simp only [Nat.cast_pow, Nat.cast_mul, map_mul, map_pow, map_inv₀, Fintype.card_fin]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (by positivity)) (by positivity)).trans
    (hy.trans_eq' ?_)
  rw [mul_pow, inv_pow, inv_pow]
  field_simp

end aux_sym_5167.AuxNs6225.AuxNs1402
