module

public import Proofs.Measure.MeasureGaloisNumberField61
public import Proofs.Galois.GaloisNumberFieldAlgHomLe21
public import Proofs.Galois.GaloisNumberFieldAlgHom17
public import Proofs.Galois.GaloisNumberFieldAlgHomEqZero2
public import Proofs.Measure.MeasureGaloisNumberField201
public import Proofs.Measure.MeasurableMeasureGalois3
public import Proofs.Measure.MeasurableMeasureIntegrableEq32
public import Proofs.Galois.GaloisNumberFieldNnreal13
public import Proofs.Galois.GaloisNumberFieldAlgHomLe29
public import Proofs.Galois.GaloisNumberFieldAlgHomLe23

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace aux_sym_10207.AuxNs601

open aux_sym_9833 aux_sym_9833.Field aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem of_alg_hom_lem_22 (E : AuxNs3964 L) {m : ℕ} {s Λ : ℝ} (σ : (L ≃ₐ[ℚ] L) × ℕ → ℕ → ℝ)
    (hA : 0 < (E.A : ℝ)) (h_step_41279 : ∀ V j, 0 ≤ σ V j) (hσ : ∀ V j, σ V j ≤ ((m / 2 : ℕ) : ℝ) * Λ / E.P)
    (h_step_44322 : ((m / 2 : ℕ) : ℝ) * Λ / E.P ≤ E.A) (hs : ((m / 2 : ℕ) : ℝ) * Λ / E.P ≤ s)
    (h_step_23016 : aux_sym_4209.aux_sym_7508 E.g m (E.aux_sym_8338 (E.algHomDef_114 σ (m / 2)))) :
    E.auxDef_13387 m s (E.algHomDef_114 σ (m / 2)) := by
  classical
  have aux_sym_6589 : ∀ τ j d, ((E.algHomDef_114 σ (m / 2) τ j d : ℝ≥0) : ℝ) =
      if j < E.aux_sym_7328 ∧ E.auxDef_12773 (τ, j) = (τ, j) ∧ d < m / 2 then σ (τ, j) d / (E.A : ℝ) else 0 := by
    intro τ j d
    unfold AuxNs3964.algHomDef_114
    split_ifs with h
    · exact Real.coe_toNNReal _ (div_nonneg (h_step_41279 _ _) hA.le)
    · rfl
  refine ⟨fun τ j d => ?_, fun τ j d hd => ?_, fun τ j d => ?_, h_step_23016, ?_⟩
  · rw [← NNReal.coe_le_coe, aux_sym_6589, NNReal.coe_one]
    split_ifs
    · rw [div_le_one hA]
      exact (hσ _ _).trans h_step_44322
    · norm_num
  · unfold AuxNs3964.algHomDef_114
    rw [if_neg]
    rintro ⟨-, -, h⟩
    have := Nat.div_le_self m 2
    omega
  · rw [aux_sym_6589]
    split_ifs
    · rw [mul_div_cancel₀ _ hA.ne']
      exact (hσ _ _).trans hs
    · rw [mul_zero]
      exact ((h_step_41279 (τ, j) d).trans (hσ _ _)).trans hs
  · refine ⟨fun τ j => if j < E.aux_sym_7328 ∧ E.auxDef_12773 (τ, j) = (τ, j) then m / 2 else 0, fun τ j => ?_,
      fun τ k μ => ?_, fun V => ?_⟩
    · dsimp only
      split_ifs
      · exact Nat.div_le_self m 2
      · exact Nat.zero_le _
    · unfold AuxNs3964.aux_sym_8338 AuxNs3964.aux_sym_205
      dsimp only
      refine Finset.sum_le_sum fun j _ => ?_
      by_cases hj : j < E.aux_sym_7328 ∧ E.auxDef_12773 (τ, j) = (τ, j) ∧ k < m / 2
      · rw [if_pos (show k < (if j < E.aux_sym_7328 ∧ E.auxDef_12773 (τ, j) = (τ, j) then m / 2 else 0) by
          rw [if_pos ⟨hj.1, hj.2.1⟩]; exact hj.2.2)]
        have h1 : E.algHomDef_114 σ (m / 2) τ j k ≤ 1 := by
          rw [← NNReal.coe_le_coe, aux_sym_6589, if_pos hj, NNReal.coe_one, div_le_one hA]
          exact (hσ _ _).trans h_step_44322
        calc E.algHomDef_114 σ (m / 2) τ j k * (E.aux_sym_3794 j).indicator 1 μ
            ≤ 1 * (E.aux_sym_3794 j).indicator 1 μ := mul_le_mul_of_nonneg_right h1 bot_le
          _ = _ := one_mul _
      · have h0 : E.algHomDef_114 σ (m / 2) τ j k = 0 := by rw [← NNReal.coe_eq_zero, aux_sym_6589, if_neg hj]
        rw [h0, zero_mul]
        exact bot_le
    · unfold AuxNs3964.algHomFinsetSumDef_4
      dsimp only
      calc ∑ x ∈ (Finset.univ ×ˢ Finset.range E.aux_sym_7328).filter (fun x => E.auxDef_12773 x = V),
            (if x.2 < E.aux_sym_7328 ∧ E.auxDef_12773 (x.1, x.2) = (x.1, x.2) then m / 2 else 0)
          ≤ ∑ x ∈ (Finset.univ ×ˢ Finset.range E.aux_sym_7328).filter (fun x => E.auxDef_12773 x = V),
              (if x = V then m / 2 else 0) := by
            refine Finset.sum_le_sum fun x hx => ?_
            have hxV := (Finset.mem_filter.1 hx).2
            split_ifs with h1 h2
            · exact le_refl _
            · exact absurd (by rw [← hxV]; exact h1.2.symm) h2
            · exact Nat.zero_le _
            · exact le_refl _
        _ ≤ m / 2 := by
            rw [Finset.sum_ite_eq']
            split_ifs
            · exact le_refl _
            · exact Nat.zero_le _

theorem le_of_alg_hom_lem_52 (E : AuxNs3964 L) {s : ℝ} {v : AuxNs3964.AuxNs4072 L} (hs : 0 ≤ s)
    (aux_sym_6589 : ∀ τ j d, (E.A : ℝ) * v τ j d ≤ s) (τ : L ≃ₐ[ℚ] L) (k : ℕ) (μ : ℝ) :
    (E.A : ℝ) * (E.aux_sym_8338 v τ k μ : ℝ) ≤ s := by
  classical
  by_cases h : ∃ j ∈ Finset.range E.aux_sym_7328, μ ∈ E.aux_sym_3794 j
  · obtain ⟨j, hj, hμ⟩ := h
    have he : E.aux_sym_8338 v τ k μ = v τ j k := by
      unfold AuxNs3964.aux_sym_8338
      rw [Finset.sum_eq_single_of_mem j hj]
      · rw [Set.indicator_of_mem hμ, Pi.one_apply, mul_one]
      · intro j' _ aux_sym_8036
        have hn : μ ∉ E.aux_sym_3794 j' := fun h' => aux_sym_8036 (AuxNs3964.AuxNs5495.MeasurableMeasureNs74.aux_eq_lem_14158 E h' hμ)
        rw [Set.indicator_of_notMem hn, mul_zero]
    rw [he]
    exact aux_sym_6589 τ j k
  · push_neg at h
    have he : E.aux_sym_8338 v τ k μ = 0 := by
      unfold AuxNs3964.aux_sym_8338
      refine Finset.sum_eq_zero fun j hj => ?_
      rw [Set.indicator_of_notMem (h j hj), mul_zero]
    rw [he, NNReal.coe_zero, mul_zero]
    exact hs

end aux_sym_10207.AuxNs601

end

namespace aux_sym_10207.AuxNs4097

open aux_sym_9833 aux_sym_9833.Field aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem aux_sym_153 (hH : aux_sym_9833.Field.AuxNs305.expNnrealDef_4 L) :
    ∀ (k' : ℕ) (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ h_step_22687 : ℕ, c₀ ≤ h_step_22687 → ∀ (aux_sym_10075 aux_sym_1105 c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (AuxStruct101 : aux_sym_2318 L β₀ A a c B) (R : AuxNs3715 AuxStruct101 K₀ Q cH aux_sym_10075 h_step_22687 aux_sym_1105), x₀ ≤ AuxStruct101.x →
    ∀ p : R.supp, (∀ k, (R.L' p).AuxNs2627 AuxStruct101.aux_sym_3042 ((R.L' p).aux_sym_205 ((R.L' p).flat AuxStruct101.a₀ (R.S k))) AuxStruct101.q) ∧
    ∀ b : Fin AuxStruct101.I, ∃ v : AuxNs3964.AuxNs4072 L,
      (R.L' p).auxDef_13387 AuxStruct101.aux_sym_3042 (AuxStruct101.aux_sym_2818 p.1) v ∧
      (R.L' p).AuxNs2658 AuxStruct101.aux_sym_3042 (AuxStruct101.aux_sym_3042 / 2) ((R.L' p).Z ^ k')⁻¹ ((R.L' p).aux_sym_8338 v) ∧
      (∀ τ j μ, ((R.L' p).A : ℝ) * ((R.L' p).aux_sym_8338 v τ j μ : ℝ) ≤ AuxStruct101.aux_sym_2818 p.1) ∧
      ∀ (X : R.AuxStruct203 → aux_sym_1797 → aux_sym_8728 AuxStruct101.w.D AuxStruct101.q) (aux_sym_7894 : Fin AuxStruct101.I → aux_sym_1797 → aux_sym_8728 AuxStruct101.w.D R.q'), R.auxDef_12946 X aux_sym_7894 →
        haveI := AuxStruct101.fld_337
        ((R.L' p).A : ℝ) * sumDef_210 AuxStruct101.aux_sym_3042 ((R.L' p).aux_sym_8338 v) + (R.L' p).AuxStruct7 (R.finsetSumDef_23 p.1 p.2 b) -
            AuxStruct101.aux_sym_2818 p.1 * AuxStruct101.x ^ (-8 : ℝ) / 2 ≤
          ∑ k ∈ Finset.univ.filter (fun k => R.auxDef_8728 k = b),
            (R.fld_382 p.1).b (R.ℛ.aux_sym_3555 ((R.L' p).aux_sym_205 ((R.L' p).flat AuxStruct101.a₀ (R.S k))) AuxStruct101.q (X k))
              ((R.fld_382 p.1).aux_sym_344 ((R.L' p).A • R.ℛ.aux_sym_3555 ((R.L' p).aux_sym_8338 v) AuxStruct101.q (X k))) := by
  classical
  intro k' β₀ A a K₀ Q cH
  obtain ⟨aux_sym_2016, hI⟩ := AuxNs3964.index hH 1 k'
  obtain ⟨c₁, h₁⟩ := AuxNs3715.aux_lem_53 (L := L) β₀ A a K₀ Q cH
  obtain ⟨c₂, h₂⟩ := AuxNs601.alg_hom_ne_zero_lem_41 (L := L) β₀ A a K₀ Q cH
  obtain ⟨c₃, h₃⟩ := AuxNs601.alg_hom_le_lem_44 hH k' β₀ A a K₀ Q cH
  refine ⟨max (max aux_sym_2016 c₁) (max c₂ c₃), fun h_step_22687 hc aux_sym_10075 aux_sym_1105 c B => ?_⟩
  obtain ⟨x₁, hx₁⟩ := h₁ h_step_22687 (le_trans (by omega) hc) aux_sym_10075 aux_sym_1105 c B
  obtain ⟨x₂, hx₂⟩ := h₂ h_step_22687 (le_trans (by omega) hc) aux_sym_10075 aux_sym_1105 c B
  obtain ⟨x₃, hx₃⟩ := h₃ h_step_22687 (le_trans (by omega) hc) aux_sym_10075 aux_sym_1105 c B
  refine ⟨max (max x₁ x₂) (max x₃ 1), fun AuxStruct101 R hx p => ?_⟩
  have hx1 : x₁ ≤ AuxStruct101.x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hx2 : x₂ ≤ AuxStruct101.x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hx3 : x₃ ≤ AuxStruct101.x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have h_step_28230 : (1 : ℝ) ≤ AuxStruct101.x := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx
  obtain ⟨h_step_18674, h_step_27016, -, -, h_step_12497, -, h_step_52402, -, -, -, h_step_41452, -⟩ := hx₁ AuxStruct101 R hx1
  obtain ⟨hm1, h_step_38147, h_step_37854, h_step_48763, hpc⟩ := hx₂ AuxStruct101 R hx2 p
  have h_step_1921 : (R.L' p).AuxNs149 aux_sym_2016 := AuxNs3964.AuxNs149.mono (le_trans (by omega) hc) (R.fld_1504 p.1 p.2)
  have hmn : AuxStruct101.aux_sym_3042 ≤ (R.L' p).sc.n := by exact_mod_cast h_step_38147.trans (R.L' p).aux_sym_10437
  have h_step_16459 : 1 ≤ AuxStruct101.aux_sym_3042 := le_trans hm1 (Nat.div_le_self _ _)
  have hM : ∀ (b : Fin AuxStruct101.I) (τ : L ≃ₐ[ℚ] L) (u : ℝ), ∑ i ∈ Finset.range ((R.L' p).aux_sym_7328 + 1),
      ∑ k : {k : R.AuxStruct203 // R.auxDef_8728 k = b}, R.S k.1 ((R.L' p).aux_sym_2504 ^ i * τ) (u + i * Real.log (R.L' p).P) ≤
        (AuxStruct101.aux_sym_3042 : ℝ) / 2 := by
    intro b τ u
    calc _ = ∑ i ∈ Finset.range ((R.L' p).aux_sym_7328 + 1), ∑ k ∈ Finset.univ.filter (fun k => R.auxDef_8728 k = b),
          R.S k ((R.L' p).aux_sym_2504 ^ i * τ) (u + i * Real.log (R.L' p).P) :=
          Finset.sum_congr rfl fun i _ => (GaloisNumberFieldNs48.finset_sum_eq_lem_28 R.auxDef_8728 b
            (fun k => R.S k ((R.L' p).aux_sym_2504 ^ i * τ) (u + i * Real.log (R.L' p).P))).symm
      _ ≤ _ := h_step_27016 p b τ u
  have aux_sym_7333 : (0 : ℝ) ≤ (AuxStruct101.aux_sym_3042 : ℝ) / 2 := by positivity
  have h_step_48416 : ∀ (k : R.AuxStruct203) (τ : L ≃ₐ[ℚ] L) (j : ℕ), (R.L' p).flat AuxStruct101.a₀ (R.S k) τ j ≤ AuxStruct101.aux_sym_3042 / 2 := by
    intro k τ j
    have h : ((R.L' p).flat AuxStruct101.a₀ (R.S k) τ j : ℝ) ≤ (AuxStruct101.aux_sym_3042 : ℝ) / 2 :=
      GaloisNumberFieldNs48.le_of_alg_hom_log_lem (h_step_18674 p (R.auxDef_8728 k)) aux_sym_7333 (hM (R.auxDef_8728 k)) ⟨k, rfl⟩ τ j
    refine (Nat.le_div_iff_mul_le (by norm_num)).2 ?_
    exact_mod_cast (by linarith : ((R.L' p).flat AuxStruct101.a₀ (R.S k) τ j : ℝ) * 2 ≤ AuxStruct101.aux_sym_3042)
  have h_step_34073 : ∀ k, (R.L' p).AuxNs2627 AuxStruct101.aux_sym_3042 ((R.L' p).aux_sym_205 ((R.L' p).flat AuxStruct101.a₀ (R.S k))) AuxStruct101.q := fun k =>
    ⟨h_step_16459, hmn, h_step_38147, AuxNs3964.AuxNs3630.aux_sym_7704 (R.L' p) (fun τ j => (h_step_48416 k τ j).trans (Nat.div_le_self _ _)), h_step_12497⟩
  refine ⟨h_step_34073, fun b => ?_⟩
  have hh : 0 < AuxStruct101.h := lt_of_lt_of_le (pow_pos (by linarith [R.aux_sym_5516]) _) R.fld_2191
  have ha₀ : 0 ≤ AuxStruct101.a₀ := by
    show 0 ≤ AuxStruct101.h * AuxStruct101.x
    exact mul_nonneg hh.le (by linarith)
  have h_step_24673 : 0 ≤ 2 * AuxStruct101.a₀ := by linarith
  have hcard : (Fintype.card {k : R.AuxStruct203 // R.auxDef_8728 k = b} : ℝ) ≤ (R.L' p).Z ^ 1 := by
    rw [pow_one]
    exact le_trans (by exact_mod_cast Fintype.card_subtype_le _) h_step_41452
  have hdisj : ∀ k k' : {k : R.AuxStruct203 // R.auxDef_8728 k = b}, k ≠ k' → ∀ τ j,
      (R.L' p).flat AuxStruct101.a₀ (R.S k.1) τ j = 0 ∨ (R.L' p).flat AuxStruct101.a₀ (R.S k'.1) τ j = 0 := by
    intro k k' h_step_3248 τ j
    by_cases h : (R.L' p).flat AuxStruct101.a₀ (R.S k.1) τ j = 0
    · exact Or.inl h
    · exact Or.inr (GaloisNumberFieldNs48.eq_zero_of_alg_hom_lem_13 (h_step_18674 p b) h_step_3248 τ j h)
  have h_step_41141 : ∀ k : {k : R.AuxStruct203 // R.auxDef_8728 k = b}, ∀ x y : (L ≃ₐ[ℚ] L) × ℕ,
      (R.L' p).flat AuxStruct101.a₀ (R.S k.1) x.1 x.2 ≠ 0 → (R.L' p).flat AuxStruct101.a₀ (R.S k.1) y.1 y.2 ≠ 0 →
        (R.L' p).auxDef_12773 x = (R.L' p).auxDef_12773 y → x = y :=
    fun k x y hx hy ht => AuxNs3964.eq_of_alg_hom_lem_83 (h_step_18674 p b) k hx hy ht
  have h_step_1105 : ∀ V, (R.L' p).algHomFinsetSumDef_4
      (AuxNs3964.sumDef_185 fun k : {k : R.AuxStruct203 // R.auxDef_8728 k = b} => (R.L' p).flat AuxStruct101.a₀ (R.S k.1)) V ≤
        AuxStruct101.aux_sym_3042 / 2 := by
    intro V
    have h : ((R.L' p).algHomFinsetSumDef_4
        (AuxNs3964.sumDef_185 fun k : {k : R.AuxStruct203 // R.auxDef_8728 k = b} => (R.L' p).flat AuxStruct101.a₀ (R.S k.1)) V : ℝ) ≤
          (AuxStruct101.aux_sym_3042 : ℝ) / 2 := GaloisNumberFieldNs48.aux_sym_2897 (h_step_18674 p b) (hM b) V
    refine (Nat.le_div_iff_mul_le (by norm_num)).2 ?_
    exact_mod_cast (by linarith : ((R.L' p).algHomFinsetSumDef_4
      (AuxNs3964.sumDef_185  fun k : {k : R.AuxStruct203 // R.auxDef_8728 k = b} => (R.L' p).flat AuxStruct101.a₀ (R.S k.1)) V : ℝ) * 2 ≤
        AuxStruct101.aux_sym_3042)
  obtain ⟨σ, h_step_41279, h_step_2280, h_step_23016, h_step_51779, h_step_7688⟩ := hI (R.L' p) h_step_1921 (ι := {k : R.AuxStruct203 // R.auxDef_8728 k = b})
    (AuxStruct101.aux_sym_3042 / 2) AuxStruct101.aux_sym_3042 (AuxStruct101.aux_sym_3042 / 2) (fun k => (R.L' p).flat AuxStruct101.a₀ (R.S k.1)) (2 * AuxStruct101.a₀) hcard hm1
    (Nat.div_le_self _ _) (Nat.div_le_self _ _) h_step_38147 hmn (fun k τ j => h_step_48416 k.1 τ j)
    (fun k τ j h => (hpc k.1 τ j h).1) hdisj h_step_41141 h_step_1105 (fun k τ j h => (hpc k.1 τ j h).2) h_step_48763 h_step_24673
  have hP : (0 : ℝ) < (R.L' p).P := by
    have h5 : 5 ≤ (R.L' p).P := (R.L' p).aux_sym_10850
    exact_mod_cast (by omega : 0 < (R.L' p).P)
  have hs : ((AuxStruct101.aux_sym_3042 / 2 : ℕ) : ℝ) * (2 * AuxStruct101.a₀) / (R.L' p).P ≤ AuxStruct101.aux_sym_2818 p.1 := by
    have h2 : ((AuxStruct101.aux_sym_3042 / 2 : ℕ) : ℝ) * 2 ≤ AuxStruct101.aux_sym_3042 := by exact_mod_cast Nat.div_mul_le_self AuxStruct101.aux_sym_3042 2
    show _ ≤ (AuxStruct101.aux_sym_3042 : ℝ) * AuxStruct101.a₀ / (R.L' p).P
    rw [div_le_div_iff_of_pos_right hP]
    nlinarith
  have h_step_4975 := AuxNs601.of_alg_hom_lem_22 (R.L' p) σ h_step_37854 h_step_41279 h_step_2280 h_step_48763 hs h_step_23016
  refine ⟨(R.L' p).algHomDef_114 σ (AuxStruct101.aux_sym_3042 / 2), h_step_4975, h_step_51779,
    AuxNs601.le_of_alg_hom_lem_52 (R.L' p) (le_trans (le_trans (h_step_41279 (1, 0) 0) (h_step_2280 _ _)) hs) h_step_4975.2.2.1,
    fun X aux_sym_7894 h_step_4137 => ?_⟩
  haveI := AuxStruct101.fld_337
  have h_step_6856 : ∀ k, AuxNs2909 (X k) := by
    have h1 : AuxNs2909 fun o k => X k o := (aux_sym_3104.1 h_step_4137).1
    exact ((aux_iff_lem_1763 (E := X)).1 h1).1
  obtain ⟨aux_sym_2679, h_step_54353, -⟩ := aux_lem_9289 (aux_sym_8728 AuxStruct101.w.D AuxStruct101.q) (AuxNs325.aux_lem_10750 ())
  have h_step_2394 : (R.L' p).AuxNs2627 AuxStruct101.aux_sym_3042 ((R.L' p).aux_sym_8338 ((R.L' p).algHomDef_114 σ (AuxStruct101.aux_sym_3042 / 2))) AuxStruct101.q :=
    ⟨h_step_16459, hmn, h_step_38147, h_step_23016, h_step_12497⟩
  have h_step_29177 : (R.L' p).auxDef_6628 AuxStruct101.aux_sym_3042 (2 * (AuxStruct101.aux_sym_3042 / 2)) AuxStruct101.q := by
    have h := ((h_step_52402 p).1)
    refine ⟨h.1, le_trans ?_ h.2.1, h.2.2⟩
    gcongr
    · have h5 : 5 ≤ (R.L' p).P := (R.L' p).aux_sym_10850
      exact_mod_cast (by omega : 1 ≤ (R.L' p).P)
    · exact Nat.mul_div_le AuxStruct101.aux_sym_3042 2
  have hm := h_step_7688 AuxStruct101.q aux_sym_2679 h_step_12497 h_step_29177 (h_step_52402 p).2.2.2 h_step_54353
  have hl := hx₃ AuxStruct101 R hx3 p b σ h_step_41279 h_step_2280 aux_sym_2679 h_step_54353
  have hsum : (∑ k ∈ Finset.univ.filter (fun k => R.auxDef_8728 k = b),
      (R.fld_382 p.1).b (R.ℛ.aux_sym_3555 ((R.L' p).aux_sym_205 ((R.L' p).flat AuxStruct101.a₀ (R.S k))) AuxStruct101.q (X k))
        ((R.fld_382 p.1).aux_sym_344 ((R.L' p).A • R.ℛ.aux_sym_3555 ((R.L' p).aux_sym_8338 ((R.L' p).algHomDef_114 σ (AuxStruct101.aux_sym_3042 / 2))) AuxStruct101.q (X k)))) =
      ∑ k : {k : R.AuxStruct203 // R.auxDef_8728 k = b},
        (R.L' p).S.b ((R.L' p).ℛ.aux_sym_3555 ((R.L' p).aux_sym_205 ((R.L' p).flat AuxStruct101.a₀ (R.S k.1))) AuxStruct101.q aux_sym_2679)
          ((R.L' p).S.aux_sym_344 ((R.L' p).A • (R.L' p).ℛ.aux_sym_3555 ((R.L' p).aux_sym_8338 ((R.L' p).algHomDef_114 σ (AuxStruct101.aux_sym_3042 / 2))) AuxStruct101.q aux_sym_2679)) := by
    rw [GaloisNumberFieldNs48.finset_sum_eq_lem_28 R.auxDef_8728 b]
    refine Finset.sum_congr rfl fun k _ => ?_
    exact aux_decl_3 (R.L' p) (h_step_34073 k.1) h_step_2394 (R.L' p).A h_step_54353 (h_step_6856 k.1)
  have hidx : (R.L' p).AuxStruct7 (R.finsetSumDef_23 p.1 p.2 b) = (R.L' p).AuxStruct7
      (AuxNs3964.sumDef_185 fun k : {k : R.AuxStruct203 // R.auxDef_8728 k = b} => (R.L' p).flat AuxStruct101.a₀ (R.S k.1)) := by
    congr 1
    funext τ j
    exact GaloisNumberFieldNs48.finset_sum_eq_lem_28 R.auxDef_8728 b _
  rw [hidx, hsum]
  refine le_trans ?_ hm
  linarith [hl]

end aux_sym_10207.AuxNs4097
