module
public import Proofs.Measure.MeasureGaloisNumberFieldDefs16
public import Proofs.Measure.MeasureGaloisNumberField367
public import Proofs.Measure.MeasureGaloisNumberFieldLe412
public import Proofs.Galois.GaloisNumberFieldPolyLe4
public import Proofs.Measure.MeasureGaloisNumberFieldEqZero48
public import Proofs.Measure.MeasureGaloisNumberFieldLe403
public import Proofs.Measure.MeasureGaloisNumberField341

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

namespace AuxNs6536

theorem alg_hom_nnreal_le_lem (hH : expNnrealDef_4 L) :
    ∃ c₀ : ℕ, 1000 ≤ c₀ ∧ ∀ c : ℕ, c₀ ≤ c → ∀ cF : ℕ, c ≤ cF →
    ∀ (w : AuxNs1686 L) (sc : AuxStruct286) (g : aux_sym_6503) (aux_sym_5427 : ℝ) (σ : L ≃ₐ[ℚ] L) (p : aux_sym_360 L) (κ : Type) [Fintype κ]
      [DecidableEq κ] (K : AuxNs3404 w c cF sc g aux_sym_5427 σ p κ),
    ∀ (ν : Type) [Fintype ν] [DecidableEq ν] (aux_sym_4014 : ν → ℕ) [∀ γ, NeZero (aux_sym_4014 γ)]
      (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (aux_sym_3172 : ℝ) (Λ : w.AuxStruct302 sc ν aux_sym_4014 a aux_sym_3172) (X : ∀ γ, aux_sym_1797 → aux_sym_8728 w.D (aux_sym_4014 γ))
      (x y : ν) (lo hi : ℝ) (pos : κ → ν) (α₀ : κ) (lo' hi' : ℝ) (I : AlgHomNnrealCardStruct K aux_sym_4014 a aux_sym_3172 Λ X x y lo hi pos α₀ lo' hi')
      (h_step_44466 : L ≃ₐ[ℚ] L), (h_step_44466 = σ ∨ h_step_44466 = 1) → auxDef_6478 (g := g) a x y h_step_44466 lo hi →
      hi ≤ (aux_sym_1974 p : ℝ) ^ ringHomDef_152 p * lo / 2 → ∀ h_step_36293 : ℝ, g.β ≤ h_step_36293 → h_step_36293 ≤ lo' → lo ≤ lo' →
      hi' ≤ h_step_36293 * aux_sym_11017 p → hi' ≤ hi * aux_sym_11017 p →
    ∃ aux_sym_5701 : AuxNs634 I h_step_44466, aux_sym_5701.D.lo = lo ∧ aux_sym_5701.D.hi = hi ∧ aux_sym_5701.E.lo = h_step_36293 ∧ aux_sym_5701.E.hi = hi' := by
  obtain ⟨c₂, hc₂, hR⟩ := number_field_ring_hom_eq_zero_lem_7 hH
  refine ⟨c₂, hc₂, ?_⟩
  intro c hc cF hcF w sc g aux_sym_5427 σ p κ _ _ K ν _ _ aux_sym_4014 _ a aux_sym_3172 Λ X x y lo hi pos α₀ lo' hi' I h_step_44466 h_step_51854 h_step_17529 hD h_step_36293
    h_step_54159 h_step_37762 hlo aux_sym_4735 aux_sym_2947
  have aux_sym_514 : 2 ≤ c := by omega
  obtain ⟨hΓ, h_step_8187, h_step_49029, h_step_15018⟩ := aux_le_lem_2327 K
  have h_step_30095 : (100 : ℝ) ≤ aux_sym_5427 := K.fld_1559
  have h_step_2439 : (1 : ℝ) ≤ aux_sym_5427 := by linarith
  have h_step_23329 : aux_sym_5427 ≤ sc.T := by rw [K.T_eq]; exact le_self_pow₀ h_step_2439 (by norm_num)
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := by linarith
  have aux_sym_10464 : (2 : ℝ) ≤ sc.T := by linarith
  have hβ : 0 < g.β := g.fld_2271
  have h_step_54627 : 0 < lo := lt_of_lt_of_le hβ I.aux_sym_4805
  have h_step_2002 : 0 < h_step_36293 := lt_of_lt_of_le hβ h_step_54159
  have h_step_54726 : sc.T ^ 2 = aux_sym_5427 ^ 60 := by rw [K.T_eq, ← pow_mul]
  have h_step_44299 : hi ≤ g.β * sc.T ^ 2 := by
    calc hi ≤ g.β * aux_sym_5427 ^ 2 := I.aux_sym_6003
      _ ≤ g.β * aux_sym_5427 ^ 60 := by gcongr <;> first | exact h_step_2439 | norm_num
      _ = g.β * sc.T ^ 2 := by rw [h_step_54726]
  have h_step_33240 : hi' ≤ g.β * sc.T ^ 2 := by
    calc hi' ≤ hi * aux_sym_11017 p := aux_sym_2947
      _ ≤ (g.β * aux_sym_5427 ^ 2) * aux_sym_5427 := by
          gcongr <;> first | exact I.aux_sym_6003 | exact h_step_49029 | linarith [I.lo_le] | linarith
      _ = g.β * aux_sym_5427 ^ 3 := by ring
      _ ≤ g.β * aux_sym_5427 ^ 60 := by gcongr <;> first | exact h_step_2439 | norm_num
      _ = g.β * sc.T ^ 2 := by rw [h_step_54726]
  have h12 : (1 : ℝ) / 2 ≤ 1 - 1 / sc.T := by
    have : 1 / sc.T ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) aux_sym_10464
    linarith
  have h_step_25466 : (0 : ℝ) ≤ (aux_sym_1974 p : ℝ) ^ ringHomDef_152 p := by positivity
  obtain ⟨C, aux_sym_5426, aux_sym_9486, c₀, ul, aux_sym_4223, hcard, h_step_32987, h_step_55692, hτ, h_step_6378⟩ := number_field_ring_hom_eq_zero_lem_2 K
  have h_step_31557 : (Fintype.card C : ℝ) = (aux_sym_1974 p : ℝ) ^ ringHomDef_152 p := by rw [h_step_32987]; push_cast; rfl
  have h_step_45974 : (aux_sym_4014 y : ℝ) * sc.T ^ c ≤ aux_sym_4014 x :=
    le_trans (mul_le_mul_of_nonneg_left hΓ (Nat.cast_nonneg _)) I.ratio
  have h_step_45884 : g.β ≤ g.β * sc.T ^ 2 := le_mul_of_one_le_right hβ.le (one_le_pow₀ aux_sym_9572)
  obtain ⟨aux_sym_7877, h_step_49945⟩ := AuxNs2624.exists_of_alg_hom_nnreal_lem K (c := c) hcF aux_sym_514 I.ok (by linarith [I.card]) I.aux_sym_4795 I.hxy h_step_45974 h_step_44466
    le_rfl h_step_45884 (aux_le_lem_308 h_step_17529) (aux_ne_zero_lem_215 h_step_17529 aux_sym_9572 I.aux_sym_4805 le_rfl (Or.inr rfl)) (aux_ne_lem_172 h_step_17529)
  have h_step_15716 : aux_sym_7877.AuxNs6111 lo hi := aux_lem_14274 h_step_49945 h_step_17529
  have h_step_15915 : hi / lo ≤ Fintype.card C * (1 - 1 / sc.T) := by
    rw [div_le_iff₀ h_step_54627, h_step_31557]
    calc hi ≤ (aux_sym_1974 p : ℝ) ^ ringHomDef_152 p * lo / 2 := hD
      _ = (aux_sym_1974 p : ℝ) ^ ringHomDef_152 p * (1 / 2) * lo := by ring
      _ ≤ (aux_sym_1974 p : ℝ) ^ ringHomDef_152 p * (1 - 1 / sc.T) * lo := by gcongr
  have h_step_2862 : aux_sym_7877.τ = σ ∨ aux_sym_7877.τ = 1 := by rw [h_step_49945.1]; exact h_step_51854
  obtain ⟨D, h_step_12970, -, h_step_44928, h_step_5325, h_step_22218, h_step_18569⟩ := hR c hc w sc g K.aux_sym_7415 (aux_sym_1782 x y) (auxDef_5664 w aux_sym_4014 x y)
    (aux_sym_8728 w.D (aux_sym_4014 y)) (aux_sym_4014 x) (auxDef_7490 aux_sym_4014 x y) aux_sym_7877 ∅ (by simp) p lo hi I.aux_sym_4805 I.lo_le h_step_44299 h_step_15716 C h_step_15915 c₀ ul aux_sym_4223
    hcard h_step_55692 (hτ _ h_step_2862).1 (hτ _ h_step_2862).2 h_step_6378
  obtain ⟨aux_sym_999, hSE, h_step_23818⟩ := aux_exists_lem_273 K hcF aux_sym_514 I hlo
  have h_step_31088 : aux_sym_999.AuxNs6111 h_step_36293 hi' := fun m μ hm => ⟨le_trans h_step_37762 (h_step_23818 m μ hm).1, (h_step_23818 m μ hm).2⟩
  have h_step_23239 : lo' ≤ hi' := aux_le_lem_5777 K I
  have h_step_36695 : hi' / h_step_36293 ≤ Fintype.card C * (1 - 1 / sc.T) := by
    rw [div_le_iff₀ h_step_2002, h_step_31557]
    calc hi' ≤ h_step_36293 * aux_sym_11017 p := aux_sym_4735
      _ ≤ h_step_36293 * ((aux_sym_1974 p : ℝ) ^ ringHomDef_152 p / 2) := by gcongr; linarith
      _ = (aux_sym_1974 p : ℝ) ^ ringHomDef_152 p * (1 / 2) * h_step_36293 := by ring
      _ ≤ (aux_sym_1974 p : ℝ) ^ ringHomDef_152 p * (1 - 1 / sc.T) * h_step_36293 := by gcongr
  have h_step_20004 : aux_sym_999.τ = σ ∨ aux_sym_999.τ = 1 := by rw [hSE.1]; exact Or.inl rfl
  obtain ⟨E, h_step_30087, -, h_step_47149, h_step_40074, h_step_40837, h_step_26054⟩ := hR c hc w sc g K.aux_sym_7415 (aux_sym_1782 x y) (auxDef_5664 w aux_sym_4014 x y)
    (aux_sym_8728 w.D (aux_sym_4014 y)) (aux_sym_4014 x) (auxDef_7490 aux_sym_4014 x y) aux_sym_999 ∅ (by simp) p h_step_36293 hi' h_step_54159 (le_trans h_step_37762 h_step_23239) h_step_33240 h_step_31088 C
    h_step_36695 c₀ ul aux_sym_4223 hcard h_step_55692 (hτ _ h_step_20004).1 (hτ _ h_step_20004).2 h_step_6378
  obtain ⟨aux_sym_10096, aux_sym_2202, hz⟩ := K.good ν aux_sym_4014 pos I.aux_sym_6711 (K.aux_lem_28808 fun α => I.ok.2 (pos α))
  have h_step_21209 : Function.Injective (Function.update pos α₀ y) := by
    intro u v huv
    by_cases hu : u = α₀ <;> by_cases aux_sym_6589 : v = α₀
    · rw [hu, aux_sym_6589]
    · subst hu
      rw [Function.update_self, Function.update_of_ne aux_sym_6589] at huv
      exact absurd ⟨v, huv.symm⟩ I.fld_915
    · subst aux_sym_6589
      rw [Function.update_self, Function.update_of_ne hu] at huv
      exact absurd ⟨u, huv⟩ I.fld_915
    · rw [Function.update_of_ne hu, Function.update_of_ne aux_sym_6589] at huv
      exact I.aux_sym_6711 huv
  obtain ⟨aux_sym_5352, h_step_32494, hz'⟩ := K.good ν aux_sym_4014 (Function.update pos α₀ y) h_step_21209 (K.aux_lem_28808 fun α => I.ok.2 _)
  let aux_sym_5701 : AuxNs634 I h_step_44466 :=
    { C := C
      card_fld_11 := h_step_32987
      D := D
      hD := by rw [h_step_12970]; exact h_step_49945
      E := E
      hE := by rw [h_step_30087]; exact hSE
      fld_2551 := by rw [h_step_40837, h_step_22218]
      aux_sym_7830 := by rw [h_step_26054, h_step_18569]
      aux_sym_10096 := aux_sym_10096
      fld_109 := aux_sym_2202
      fld_1660 := hz
      aux_sym_5352 := aux_sym_5352
      fld_778 := h_step_32494
      fld_1730 := hz' }
  exact ⟨aux_sym_5701, h_step_44928, h_step_5325, h_step_47149, h_step_40074⟩

end AuxNs6536

theorem alg_hom_exp_le_lem (hH : expNnrealDef_4 L) :
    ∃ c₀ : ℕ, 1000 ≤ c₀ ∧ ∀ c : ℕ, c₀ ≤ c → ∀ cF : ℕ, c ≤ cF →
    ∀ (w : AuxNs1686 L) (sc : AuxStruct286) (g : aux_sym_6503) (aux_sym_5427 : ℝ) (σ : L ≃ₐ[ℚ] L) (p : aux_sym_360 L) (κ : Type) [Fintype κ]
      [DecidableEq κ] (K : AuxNs3404 w c cF sc g aux_sym_5427 σ p κ),
    ∀ (ν : Type) [Fintype ν] [DecidableEq ν] (aux_sym_4014 : ν → ℕ) [∀ γ, NeZero (aux_sym_4014 γ)]
      (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (aux_sym_3172 : ℝ) (Λ : w.AuxStruct302 sc ν aux_sym_4014 a aux_sym_3172) (X : ∀ γ, aux_sym_1797 → aux_sym_8728 w.D (aux_sym_4014 γ))
      (x y : ν) (lo hi : ℝ) (pos : κ → ν) (α₀ : κ) (lo' hi' : ℝ) (I : AlgHomNnrealCardStruct K aux_sym_4014 a aux_sym_3172 Λ X x y lo hi pos α₀ lo' hi'),
      auxDef_6478 (g := g) a x y σ lo hi → hi ≤ Real.exp (-g.η) * lo' → hi' ≤ hi * aux_sym_11017 p →
      hi * aux_sym_11017 p ≤ (aux_sym_1974 p : ℝ) ^ ringHomDef_152 p * lo / 2 →
    ∃ aux_sym_5701 : AuxNs634 I σ, aux_sym_5701.D.lo = lo ∧ aux_sym_5701.D.hi = hi ∧ aux_sym_5701.E.lo = Real.exp g.η * hi ∧ aux_sym_5701.E.hi = hi' := by
  obtain ⟨c₀, hc₀, H⟩ := AuxNs6536.alg_hom_nnreal_le_lem hH
  refine ⟨c₀, hc₀, ?_⟩
  intro c hc cF hcF w sc g aux_sym_5427 σ p κ _ _ K ν _ _ aux_sym_4014 _ a aux_sym_3172 Λ X x y lo hi pos α₀ lo' hi' I h_step_17529 h1 h2 h3
  obtain ⟨-, h_step_8187, -, -⟩ := AuxNs6536.aux_le_lem_2327 K
  have hβ : 0 < g.β := g.fld_2271
  have h_step_54627 : 0 < lo := lt_of_lt_of_le hβ I.aux_sym_4805
  have h_step_5248 : 0 < hi := lt_of_lt_of_le h_step_54627 I.lo_le
  have hη : 0 < g.η := g.fld_2681
  have he1 : 1 ≤ Real.exp g.η := Real.one_le_exp hη.le
  have h_step_38886 : Real.exp (-g.η) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hee : Real.exp g.η * Real.exp (-g.η) = 1 := by rw [← Real.exp_add]; simp
  have h_step_49871 : 0 < lo' := by
    by_contra hn
    push_neg at hn
    have : Real.exp (-g.η) * lo' ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hn
    linarith
  have h_step_26238 : hi ≤ hi * aux_sym_11017 p := le_mul_of_one_le_right h_step_5248.le h_step_8187
  have h_step_16731 : Real.exp g.η * hi ≤ lo' := by
    calc Real.exp g.η * hi ≤ Real.exp g.η * (Real.exp (-g.η) * lo') := by gcongr
      _ = lo' := by rw [← mul_assoc, hee, one_mul]
  refine H c hc cF hcF w sc g aux_sym_5427 σ p κ K ν aux_sym_4014 a aux_sym_3172 Λ X x y lo hi pos α₀ lo' hi' I σ (Or.inl rfl) h_step_17529
    (le_trans h_step_26238 h3) (Real.exp g.η * hi) ?_ h_step_16731 ?_ ?_ h2
  · calc g.β ≤ hi := le_trans I.aux_sym_4805 I.lo_le
      _ ≤ Real.exp g.η * hi := le_mul_of_one_le_left h_step_5248.le he1
  · calc lo ≤ hi := I.lo_le
      _ ≤ Real.exp (-g.η) * lo' := h1
      _ ≤ lo' := mul_le_of_le_one_left h_step_49871.le h_step_38886
  · calc hi' ≤ hi * aux_sym_11017 p := h2
      _ ≤ Real.exp g.η * hi * aux_sym_11017 p := by gcongr; exact le_mul_of_one_le_left h_step_5248.le he1

theorem alg_hom_exp_le_lem_4 (hH : expNnrealDef_4 L) :
    ∃ c₀ : ℕ, 1000 ≤ c₀ ∧ ∀ c : ℕ, c₀ ≤ c → ∀ cF : ℕ, c ≤ cF →
    ∀ (w : AuxNs1686 L) (sc : AuxStruct286) (g : aux_sym_6503) (aux_sym_5427 : ℝ) (σ : L ≃ₐ[ℚ] L) (p : aux_sym_360 L) (κ : Type) [Fintype κ]
      [DecidableEq κ] (K : AuxNs3404 w c cF sc g aux_sym_5427 σ p κ),
    ∀ (ν : Type) [Fintype ν] [DecidableEq ν] (aux_sym_4014 : ν → ℕ) [∀ γ, NeZero (aux_sym_4014 γ)]
      (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (aux_sym_3172 : ℝ) (Λ : w.AuxStruct302 sc ν aux_sym_4014 a aux_sym_3172) (X : ∀ γ, aux_sym_1797 → aux_sym_8728 w.D (aux_sym_4014 γ))
      (x y : ν) (lo hi : ℝ) (pos : κ → ν) (α₀ : κ) (lo' hi' : ℝ) (I : AlgHomNnrealCardStruct K aux_sym_4014 a aux_sym_3172 Λ X x y lo hi pos α₀ lo' hi'),
      auxDef_6478 (g := g) a x y 1 lo hi → lo ≤ lo' → aux_sym_11017 p * hi ≤ (aux_sym_1974 p : ℝ) ^ ringHomDef_152 p * lo / 2 →
      hi' ≤ Real.exp (-g.η) * lo * aux_sym_11017 p →
    ∃ aux_sym_5701 : AuxNs634 I 1, aux_sym_5701.D.lo = lo ∧ aux_sym_5701.D.hi = hi ∧ aux_sym_5701.E.lo = lo' ∧ aux_sym_5701.E.hi = hi' := by
  obtain ⟨c₀, hc₀, H⟩ := AuxNs6536.alg_hom_nnreal_le_lem hH
  refine ⟨c₀, hc₀, ?_⟩
  intro c hc cF hcF w sc g aux_sym_5427 σ p κ _ _ K ν _ _ aux_sym_4014 _ a aux_sym_3172 Λ X x y lo hi pos α₀ lo' hi' I h_step_17529 h1 h2 h3
  obtain ⟨-, h_step_8187, -, -⟩ := AuxNs6536.aux_le_lem_2327 K
  have hβ : 0 < g.β := g.fld_2271
  have h_step_54627 : 0 < lo := lt_of_lt_of_le hβ I.aux_sym_4805
  have h_step_5248 : 0 < hi := lt_of_lt_of_le h_step_54627 I.lo_le
  have h_step_17208 : 0 ≤ aux_sym_11017 p := by linarith
  have h_step_38886 : Real.exp (-g.η) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [g.fld_2681])
  have h_step_46474 : hi' ≤ lo * aux_sym_11017 p := by
    calc hi' ≤ Real.exp (-g.η) * lo * aux_sym_11017 p := h3
      _ ≤ 1 * lo * aux_sym_11017 p := by gcongr
      _ = lo * aux_sym_11017 p := by ring
  refine H c hc cF hcF w sc g aux_sym_5427 σ p κ K ν aux_sym_4014 a aux_sym_3172 Λ X x y lo hi pos α₀ lo' hi' I 1 (Or.inr rfl) h_step_17529
    (le_trans (le_mul_of_one_le_left h_step_5248.le h_step_8187) h2) lo' (le_trans I.aux_sym_4805 h1) le_rfl h1 ?_ ?_
  · exact le_trans h_step_46474 (by gcongr)
  · exact le_trans h_step_46474 (by gcongr; exact I.lo_le)

end aux_sym_9833.Field.AuxNs305.AuxNs6869
