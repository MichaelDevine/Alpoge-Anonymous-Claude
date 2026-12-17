module
public import Proofs.Measure.MeasureGaloisNumberField286
public import Proofs.Measure.MeasureGaloisNumberField367
public import Proofs.Measure.MeasureGaloisNumberField298
public import Proofs.Measure.MeasureGaloisNumberField343
public import Proofs.Measure.MeasureGaloisNumberFieldDefs16
public import Proofs.Measure.MeasureGaloisNumberFieldLe306
public import Proofs.Measure.MeasureGaloisNumberField285
public import Proofs.Measure.MeasureGaloisNumberFieldEq133
public import Proofs.Measure.MeasureGaloisNumberField277
public import Proofs.Measure.MeasureGaloisNumberFieldLe389

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace aux_sym_9833.Field.AuxNs305.AuxNs6869

open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10033 aux_sym_9833 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305 aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs2624

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

variable {w : AuxNs1686 L} {c cF : ℕ} {sc : AuxStruct286} {g : aux_sym_6503} {aux_sym_5427 : ℝ} {σ : L ≃ₐ[ℚ] L} {p : aux_sym_360 L} {κ : Type}
  [Fintype κ] [DecidableEq κ] {K : AuxNs3404 w c cF sc g aux_sym_5427 σ p κ} {ν : Type} [Fintype ν] [DecidableEq ν]
  {aux_sym_4014 : ν → ℕ} [∀ γ, NeZero (aux_sym_4014 γ)] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {aux_sym_3172 : ℝ} {Λ : w.AuxStruct302 sc ν aux_sym_4014 a aux_sym_3172}
  {X : ∀ γ, aux_sym_1797 → aux_sym_8728 w.D (aux_sym_4014 γ)} {x y : ν} {lo hi : ℝ} {pos : κ → ν} {α₀ : κ} {lo' hi' : ℝ}
  {I : AlgHomNnrealCardStruct K aux_sym_4014 a aux_sym_3172 Λ X x y lo hi pos α₀ lo' hi'} {h_step_44466 : L ≃ₐ[ℚ] L} in
theorem AuxNs634.aux_eq_lem_7557 (aux_sym_5701 : AuxNs634 I h_step_44466)
    (aux_sym_667 : ∀ q, 2 * auxDef_5197 sc g ≤ q →
      (w.res p).aux_sym_83 aux_sym_5701.E.cur.D.aux_sym_228 OnePoint.infty q ≤ aux_sym_5701.E.aux_sym_7097 (6 * aux_sym_5701.E.aux_sym_2174 * √sc.T)) :
    ∃ S : AuxNs3891 w sc g c (aux_sym_1782 x y) (auxDef_5664 w aux_sym_4014 x y) (aux_sym_8728 w.D (aux_sym_4014 y)) (aux_sym_4014 x) (auxDef_7490 aux_sym_4014 x y) aux_sym_5701.C p,
      S.D = aux_sym_5701.D ∧ S.E = aux_sym_5701.E ∧ S.aux_sym_5427 = aux_sym_5427 ∧ S.xs = aux_sym_5701.aux_decl_342 ∧ S.us = aux_sym_5701.aux_decl_79 ∧ S.u' = aux_sym_5701.u' := by
  obtain ⟨B, aux_sym_6369, aux_sym_2822, hB, hBX, aux_sym_2192, aux_sym_938, negY, aux_sym_1129, aux_sym_7448, aux_sym_7652, aux_sym_8226, aux_sym_4535⟩ := aux_sym_5701.aux_sym_10701
  obtain ⟨-, h_step_44209, hXD, h_step_545, -, h_step_12743, -, -⟩ := aux_sym_5701.hD
  obtain ⟨-, -, hXE, h_step_48041, -, hYE, -, -⟩ := aux_sym_5701.hE
  have hT : (0 : ℝ) < aux_sym_5427 := lt_of_lt_of_le (by norm_num) K.fld_1559
  refine ⟨{
      D := aux_sym_5701.D
      E := aux_sym_5701.E
      X_eq := hXE.trans hXD.symm
      aux_sym_8968 := hYE.trans h_step_12743.symm
      fld_2483 := h_step_48041.trans h_step_545.symm
      aux_sym_7830 := aux_sym_5701.aux_sym_7830
      fld_2551 := aux_sym_5701.fld_2551
      fld_974 := h_step_44209
      aux_sym_5427 := aux_sym_5427
      fld_1559 := K.fld_1559
      T_eq := K.T_eq
      B := B
      hB := hB
      aux_sym_6369 := aux_sym_6369
      hBX := hBX
      aux_sym_2822 := aux_sym_2822
      aux_sym_2192 := aux_sym_2192
      xs := aux_sym_5701.aux_decl_342
      fld_833 := aux_sym_5701.aux_lem_27571
      us := aux_sym_5701.aux_decl_79
      fld_2148 := aux_sym_5701.aux_lem_15606
      u' := aux_sym_5701.u'
      fld_2762 := aux_sym_5701.aux_lem_23297
      aux_sym_7192 := aux_sym_5701.aux_sym_7192
      aux_sym_10794 := aux_sym_5701.aux_sym_10794
      aux_sym_4277 := aux_sym_5701.aux_sym_4277
      aux_sym_663 := aux_sym_5701.aux_sym_663
      aux_sym_6410 := aux_sym_5701.aux_sym_6410
      aux_sym_7832 := aux_sym_5701.aux_sym_7832
      aux_sym_3172 := aux_sym_5427 ^ (-145 : ℤ)
      fld_2038 := by positivity
      fld_2660 := le_rfl
      aux_sym_10773 := aux_sym_5701.aux_sym_10773
      aux_sym_1658 := aux_sym_5701.aux_sym_1658
      aux_sym_4994 := aux_sym_5701.aux_sym_4994
      aux_sym_10747 := aux_sym_5701.aux_sym_10747
      aux_sym_10615 := aux_sym_5701.aux_sym_10615
      aux_sym_938 := aux_sym_938
      negY := negY
      aux_sym_1129 := aux_sym_1129
      aux_sym_7448 := aux_sym_7448
      aux_sym_7652 := aux_sym_7652
      aux_sym_8226 := aux_sym_8226
      aux_sym_4535 := aux_sym_4535
      aux_sym_7323 := aux_sym_5701.aux_sym_7323
      aux_sym_2004 := aux_sym_5701.aux_sym_2004
      aux_sym_7424 := aux_sym_5701.aux_sym_7424
      aux_sym_667 := aux_sym_667 }, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem alg_hom_exp_ne_zero_lem_5 (hH : expNnrealDef_4 L) :
    ∃ c₀ : ℕ, 1000 ≤ c₀ ∧ ∀ c : ℕ, c₀ ≤ c → ∀ cF : ℕ, c ≤ cF →
    ∀ (w : AuxNs1686 L) (sc : AuxStruct286) (g : aux_sym_6503) (aux_sym_5427 : ℝ) (σ : L ≃ₐ[ℚ] L) (p : aux_sym_360 L) (κ : Type) [Fintype κ]
      [DecidableEq κ] (K : AuxNs3404 w c cF sc g aux_sym_5427 σ p κ),
    ∀ (ν : Type) [Fintype ν] [DecidableEq ν] (aux_sym_4014 : ν → ℕ) [∀ γ, NeZero (aux_sym_4014 γ)]
      (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (aux_sym_3172 : ℝ) (Λ : w.AuxStruct302 sc ν aux_sym_4014 a aux_sym_3172), aux_sym_3172 ≤ (sc.T ^ 5)⁻¹ →
      ∀ h_step_22432 : K.algHomNnrealDef_10 aux_sym_4014 a, (Fintype.card ν : ℝ) ≤ aux_sym_5427 ^ 4 →
    ∀ X : ∀ γ, aux_sym_1797 → aux_sym_8728 w.D (aux_sym_4014 γ), AuxNs2909 (fun o γ => X γ o) → aux_sym_2804 (Λ.aux_sym_283 X) ^ 2 ≤ aux_sym_5427 ^ 6 →
    ∀ (x y : ν) (lo hi : ℝ), x ≠ y → σ ≠ 1 → g.β ≤ lo → lo ≤ hi → hi ≤ g.β * aux_sym_5427 ^ 2 →
      K.AuxNs421 (aux_sym_4014 x) → K.AuxNs421 (aux_sym_4014 y) → (aux_sym_4014 y : ℝ) * K.Γ ≤ aux_sym_4014 x →
    ∀ (pos : κ → ν), Function.Injective pos → (∀ α, K.AuxNs421 (aux_sym_4014 (pos α))) → ∀ α₀ : κ, pos α₀ = x →
      y ∉ Set.range pos →
    ∀ (lo' hi' : ℝ), (∀ m μ, (nnrealDef_131 g (K.iA α₀) (aux_sym_11017 p) m μ : ℝ) ≠ 0 → lo' ≤ μ ∧ μ ≤ hi') →
      auxDef_6478 (g := g) a x y σ lo hi → hi ≤ Real.exp (-g.η) * lo' → hi' ≤ hi * aux_sym_11017 p →
      hi * aux_sym_11017 p ≤ (aux_sym_1974 p : ℝ) ^ ringHomDef_152 p * lo / 2 →
    ∃ (σ₀ : Type) (_ : Fintype σ₀) (_ : DecidableEq σ₀) (h_step_41925 : Type) (_ : Fintype h_step_41925) (_ : DecidableEq h_step_41925)
      (h_step_39495 : Type) (_ : Fintype h_step_39495) (_ : DecidableEq h_step_39495) (N : ℕ) (_ : NeZero N) (h_step_41724 : σ₀ ⊕ Unit → ℕ)
      (_ : ∀ γ, NeZero (h_step_41724 γ)) (C : Type) (_ : Fintype C) (_ : DecidableEq C)
      (S : AuxNs3891 w sc g c σ₀ h_step_41925 h_step_39495 N h_step_41724 C p),
      S.aux_sym_5427 = aux_sym_5427 ∧ Fintype.card C = (aux_sym_1974 p) ^ ringHomDef_152 p ∧
      S.Φ S.D.c₀ = w.auxDef_6224 p (Λ.aux_sym_283 X) ∧
      S.u S.D.c₀ = w.auxDef_6224 p (K.U.aux_sym_10815 (fun α => aux_sym_4014 (pos α)) (K.aux_lem_28808 fun α => h_step_22432.2 (pos α))
        fun α => X (pos α)) ∧
      w.auxDef_6224 p S.u' = w.auxDef_6224 p (K.U.aux_sym_10815 (fun α => aux_sym_4014 (Function.update pos α₀ y α))
        (K.aux_lem_28808 fun α => h_step_22432.2 _) fun α => X (Function.update pos α₀ y α)) ∧
      S.D.aux_sym_7877.τ = σ ∧ S.E.aux_sym_7877.τ = σ ∧ S.D.lo = lo ∧ S.D.hi = hi ∧ S.E.aux_sym_7877.aux_sym_998 = lo ∧
      S.E.lo = Real.exp g.η * hi ∧ S.E.hi = hi' := by
  obtain ⟨c₁, hc₁, hC⟩ := alg_hom_exp_le_lem hH
  obtain ⟨c₂, -, hO⟩ := AuxNs634.aux_sym_667 hH
  refine ⟨max c₁ c₂, le_max_of_le_left hc₁, ?_⟩
  intro c hc cF hcF w sc g aux_sym_5427 σ p κ _ _ K ν _ _ aux_sym_4014 _ a aux_sym_3172 Λ h_step_33009 h_step_22432 hcard X hX aux_sym_2202 x y lo hi hxy hσ hlo h_step_26770 hhi
    h_step_15048 h_step_2653 hQ pos hpos h_step_51285 α₀ hα₀ hy lo' hi' h_step_3053 h_step_17529 h1 h2 h3
  have I : AlgHomNnrealCardStruct K aux_sym_4014 a aux_sym_3172 Λ X x y lo hi pos α₀ lo' hi' :=
    ⟨h_step_33009, h_step_22432, hcard, hX, aux_sym_2202, hxy, hσ, hlo, h_step_26770, hhi, h_step_15048, h_step_2653, hQ, hpos, h_step_51285, hα₀, hy, h_step_3053⟩
  obtain ⟨aux_sym_5701, h_step_44928, h_step_5325, h_step_47149, h_step_40074⟩ :=
    hC c (le_of_max_le_left hc) cF hcF w sc g aux_sym_5427 σ p κ K ν aux_sym_4014 a aux_sym_3172 Λ X x y lo hi pos α₀ lo' hi' I h_step_17529 h1 h2 h3
  obtain ⟨S, h_step_49945, hSE, hST, h_step_404, h_step_37752, h_step_25593⟩ := aux_sym_5701.aux_eq_lem_7557
    (hO c (le_of_max_le_right hc) cF hcF w sc g aux_sym_5427 σ p κ K ν aux_sym_4014 a aux_sym_3172 Λ X x y lo hi pos α₀ lo' hi' I _ aux_sym_5701)
  refine ⟨_, inferInstance, inferInstance, _, inferInstance, inferInstance, _, inferInstance, inferInstance, _,
    inferInstance, _, inferInstance, aux_sym_5701.C, inferInstance, inferInstance, S, hST, aux_sym_5701.card_fld_11, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ⟩
  · simp only [AuxNs3891.Φ, h_step_404, h_step_49945, aux_sym_5701.aux_eq_lem_455]
  · simp only [AuxNs3891.u, h_step_37752, h_step_49945, aux_sym_5701.aux_lem_30210]
  · rw [h_step_25593, aux_sym_5701.aux_eq_lem_9423]
  · rw [h_step_49945]; exact aux_sym_5701.hD.1
  · rw [hSE]; exact aux_sym_5701.hE.1
  · rw [h_step_49945]; exact h_step_44928
  · rw [h_step_49945]; exact h_step_5325
  · rw [hSE]; exact aux_sym_5701.hE.2.1
  · rw [hSE]; exact h_step_47149
  · rw [hSE]; exact h_step_40074

theorem alg_hom_exp_ne_zero_lem_3 (hH : expNnrealDef_4 L) :
    ∃ c₀ : ℕ, 1000 ≤ c₀ ∧ ∀ c : ℕ, c₀ ≤ c → ∀ cF : ℕ, c ≤ cF →
    ∀ (w : AuxNs1686 L) (sc : AuxStruct286) (g : aux_sym_6503) (aux_sym_5427 : ℝ) (σ : L ≃ₐ[ℚ] L) (p : aux_sym_360 L) (κ : Type) [Fintype κ]
      [DecidableEq κ] (K : AuxNs3404 w c cF sc g aux_sym_5427 σ p κ),
    ∀ (ν : Type) [Fintype ν] [DecidableEq ν] (aux_sym_4014 : ν → ℕ) [∀ γ, NeZero (aux_sym_4014 γ)]
      (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (aux_sym_3172 : ℝ) (Λ : w.AuxStruct302 sc ν aux_sym_4014 a aux_sym_3172), aux_sym_3172 ≤ (sc.T ^ 5)⁻¹ →
      ∀ h_step_22432 : K.algHomNnrealDef_10 aux_sym_4014 a, (Fintype.card ν : ℝ) ≤ aux_sym_5427 ^ 4 →
    ∀ X : ∀ γ, aux_sym_1797 → aux_sym_8728 w.D (aux_sym_4014 γ), AuxNs2909 (fun o γ => X γ o) → aux_sym_2804 (Λ.aux_sym_283 X) ^ 2 ≤ aux_sym_5427 ^ 6 →
    ∀ (x y : ν) (lo hi : ℝ), x ≠ y → σ ≠ 1 → g.β ≤ lo → lo ≤ hi → hi ≤ g.β * aux_sym_5427 ^ 2 →
      K.AuxNs421 (aux_sym_4014 x) → K.AuxNs421 (aux_sym_4014 y) → (aux_sym_4014 y : ℝ) * K.Γ ≤ aux_sym_4014 x →
    ∀ (pos : κ → ν), Function.Injective pos → (∀ α, K.AuxNs421 (aux_sym_4014 (pos α))) → ∀ α₀ : κ, pos α₀ = x →
      y ∉ Set.range pos →
    ∀ (lo' hi' : ℝ), (∀ m μ, (nnrealDef_131 g (K.iA α₀) (aux_sym_11017 p) m μ : ℝ) ≠ 0 → lo' ≤ μ ∧ μ ≤ hi') →
      auxDef_6478 (g := g) a x y 1 lo hi → lo ≤ lo' → aux_sym_11017 p * hi ≤ (aux_sym_1974 p : ℝ) ^ ringHomDef_152 p * lo / 2 →
      hi' ≤ Real.exp (-g.η) * lo * aux_sym_11017 p →
    ∃ (σ₀ : Type) (_ : Fintype σ₀) (_ : DecidableEq σ₀) (h_step_41925 : Type) (_ : Fintype h_step_41925) (_ : DecidableEq h_step_41925)
      (h_step_39495 : Type) (_ : Fintype h_step_39495) (_ : DecidableEq h_step_39495) (N : ℕ) (_ : NeZero N) (h_step_41724 : σ₀ ⊕ Unit → ℕ)
      (_ : ∀ γ, NeZero (h_step_41724 γ)) (C : Type) (_ : Fintype C) (_ : DecidableEq C)
      (S : AuxNs3891 w sc g c σ₀ h_step_41925 h_step_39495 N h_step_41724 C p),
      S.aux_sym_5427 = aux_sym_5427 ∧ Fintype.card C = (aux_sym_1974 p) ^ ringHomDef_152 p ∧
      S.Φ S.D.c₀ = w.auxDef_6224 p (Λ.aux_sym_283 X) ∧
      S.u S.D.c₀ = w.auxDef_6224 p (K.U.aux_sym_10815 (fun α => aux_sym_4014 (pos α)) (K.aux_lem_28808 fun α => h_step_22432.2 (pos α))
        fun α => X (pos α)) ∧
      w.auxDef_6224 p S.u' = w.auxDef_6224 p (K.U.aux_sym_10815 (fun α => aux_sym_4014 (Function.update pos α₀ y α))
        (K.aux_lem_28808 fun α => h_step_22432.2 _) fun α => X (Function.update pos α₀ y α)) ∧
      S.D.aux_sym_7877.τ = 1 ∧ S.E.aux_sym_7877.τ = σ ∧ S.D.lo = lo ∧ S.D.hi = hi ∧ S.E.aux_sym_7877.aux_sym_998 = lo ∧ S.E.lo = lo' ∧
      S.E.hi = hi' ∧ ∀ a : 𝓞 L, p.1.ι (S.E.aux_sym_7877.τ • a) ^ ((p.1.P : ℕ) ^ (ringHomDef_152 p - 1)) = p.1.ι a := by
  obtain ⟨c₁, hc₁, hC⟩ := alg_hom_exp_le_lem_4 hH
  obtain ⟨c₂, -, hO⟩ := AuxNs634.aux_sym_667 hH
  refine ⟨max c₁ c₂, le_max_of_le_left hc₁, ?_⟩
  intro c hc cF hcF w sc g aux_sym_5427 σ p κ _ _ K ν _ _ aux_sym_4014 _ a aux_sym_3172 Λ h_step_33009 h_step_22432 hcard X hX aux_sym_2202 x y lo hi hxy hσ hlo h_step_26770 hhi
    h_step_15048 h_step_2653 hQ pos hpos h_step_51285 α₀ hα₀ hy lo' hi' h_step_3053 h_step_17529 h1 h2 h3
  have I : AlgHomNnrealCardStruct K aux_sym_4014 a aux_sym_3172 Λ X x y lo hi pos α₀ lo' hi' :=
    ⟨h_step_33009, h_step_22432, hcard, hX, aux_sym_2202, hxy, hσ, hlo, h_step_26770, hhi, h_step_15048, h_step_2653, hQ, hpos, h_step_51285, hα₀, hy, h_step_3053⟩
  obtain ⟨aux_sym_5701, h_step_44928, h_step_5325, h_step_47149, h_step_40074⟩ :=
    hC c (le_of_max_le_left hc) cF hcF w sc g aux_sym_5427 σ p κ K ν aux_sym_4014 a aux_sym_3172 Λ X x y lo hi pos α₀ lo' hi' I h_step_17529 h1 h2 h3
  obtain ⟨S, h_step_49945, hSE, hST, h_step_404, h_step_37752, h_step_25593⟩ := aux_sym_5701.aux_eq_lem_7557
    (hO c (le_of_max_le_right hc) cF hcF w sc g aux_sym_5427 σ p κ K ν aux_sym_4014 a aux_sym_3172 Λ X x y lo hi pos α₀ lo' hi' I _ aux_sym_5701)
  refine ⟨_, inferInstance, inferInstance, _, inferInstance, inferInstance, _, inferInstance, inferInstance, _,
    inferInstance, _, inferInstance, aux_sym_5701.C, inferInstance, inferInstance, S, hST, aux_sym_5701.card_fld_11, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_⟩
  · simp only [AuxNs3891.Φ, h_step_404, h_step_49945, aux_sym_5701.aux_eq_lem_455]
  · simp only [AuxNs3891.u, h_step_37752, h_step_49945, aux_sym_5701.aux_lem_30210]
  · rw [h_step_25593, aux_sym_5701.aux_eq_lem_9423]
  · rw [h_step_49945]; exact aux_sym_5701.hD.1
  · rw [hSE]; exact aux_sym_5701.hE.1
  · rw [h_step_49945]; exact h_step_44928
  · rw [h_step_49945]; exact h_step_5325
  · rw [hSE]; exact aux_sym_5701.hE.2.1
  · rw [hSE]; exact h_step_47149
  · rw [hSE]; exact h_step_40074
  · intro b
    rw [hSE, aux_sym_5701.hE.1]
    exact (eq_of_alg_hom_lem_30 p K.frob b).symm

end aux_sym_9833.Field.AuxNs305.AuxNs6869
