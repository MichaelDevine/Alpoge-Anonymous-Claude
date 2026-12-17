module
public import Proofs.Weierstrass.WeierstrassNumberFieldAlgHom2

@[expose] public section

namespace aux_sym_5167.AuxNs105.aux_sym_66

open AuxNs3019 IsDedekindDomain NumberField WeierstrassCurve
open scoped Classical

namespace AuxNs6110

section AuxNs6470

variable {L : Type} [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L))

theorem aux_eq_zero_lem_684 : aux_sym_7900 w (1 : L) = 0 := by
  simp [aux_sym_7900]

theorem aux_eq_lem_4329 {x y : L} (hx : x ≠ 0) (hy : y ≠ 0) :
    aux_sym_7900 w (x * y) = aux_sym_7900 w x + aux_sym_7900 w y := by
  unfold aux_sym_7900
  rw [map_mul, WithZero.log_mul ((Valuation.ne_zero_iff _).2 hx) ((Valuation.ne_zero_iff _).2 hy)]
  ring

theorem aux_eq_lem_16337 {x : L} (hx : x ≠ 0) (n : ℕ) : aux_sym_7900 w (x ^ n) = n * aux_sym_7900 w x := by
  induction n with
  | zero => simp [aux_eq_zero_lem_684]
  | succ n ih =>
    rw [pow_succ, aux_eq_lem_4329 w (pow_ne_zero _ hx) hx, ih]
    push_cast
    ring

theorem aux_eq_lem_12585 {x : L} (hx : x ≠ 0) : aux_sym_7900 w x⁻¹ = -aux_sym_7900 w x := by
  have h := aux_eq_lem_4329 w hx (inv_ne_zero hx)
  rw [mul_inv_cancel₀ hx, aux_eq_zero_lem_684] at h
  omega

theorem aux_eq_lem_7037 (x : L) : aux_sym_7900 w (-x) = aux_sym_7900 w x := by
  unfold aux_sym_7900
  rw [Valuation.map_neg]

theorem sum_prod_eq_of_finset_lem_10 {ι : Type} (s : Finset ι) (f : ι → L) (hf : ∀ i ∈ s, f i ≠ 0) :
    aux_sym_7900 w (∏ i ∈ s, f i) = ∑ i ∈ s, aux_sym_7900 w (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [aux_eq_zero_lem_684]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha,
      aux_eq_lem_4329 w (hf a (Finset.mem_insert_self a s))
        (Finset.prod_ne_zero_iff.mpr fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

theorem aux_le_lem_1106 (n : ℕ) : 0 ≤ aux_sym_7900 w (n : L) := by
  have h := w.valuation_le_one (K := L) (n : 𝓞 L)
  push_cast at h
  unfold aux_sym_7900
  by_cases hn : (n : L) = 0
  · simp [hn]
  · have := (WithZero.log_le_log ((Valuation.ne_zero_iff _).2 hn) one_ne_zero).2 h
    rw [WithZero.log_one] at this
    omega

theorem aux_le_lem_3366 {x y : L} (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x + y ≠ 0) :
    min (aux_sym_7900 w x) (aux_sym_7900 w y) ≤ aux_sym_7900 w (x + y) := by
  have aux_sym_6589 := Valuation.map_add (w.valuation L) x y
  have h0 : ∀ z : L, z ≠ 0 → w.valuation L z ≠ 0 := fun z hz => (Valuation.ne_zero_iff _).2 hz
  unfold aux_sym_7900
  rcases le_total (w.valuation L x) (w.valuation L y) with h | h
  · rw [max_eq_right h] at aux_sym_6589
    have := (WithZero.log_le_log (h0 _ hxy) (h0 _ hy)).2 aux_sym_6589
    exact le_trans (min_le_right _ _) (by omega)
  · rw [max_eq_left h] at aux_sym_6589
    have := (WithZero.log_le_log (h0 _ hxy) (h0 _ hx)).2 aux_sym_6589
    exact le_trans (min_le_left _ _) (by omega)

theorem aux_ne_zero_lem_370 {x y : L} (hx : x ≠ 0) (hy : y = 0 ∨ aux_sym_7900 w x < aux_sym_7900 w y) :
    x + y ≠ 0 ∧ aux_sym_7900 w (x + y) = aux_sym_7900 w x := by
  by_cases hy0 : y = 0
  · subst hy0
    simpa using hx
  have hlt := hy.resolve_left hy0
  have h0 : ∀ z : L, z ≠ 0 → w.valuation L z ≠ 0 := fun z hz => (Valuation.ne_zero_iff _).2 hz
  unfold aux_sym_7900 at hlt
  have aux_sym_6589 : w.valuation L y < w.valuation L x :=
    (WithZero.log_lt_log (h0 _ hy0) (h0 _ hx)).1 (by omega)
  have heq := Valuation.map_add_eq_of_lt_left (w.valuation L) aux_sym_6589
  refine ⟨fun h => h0 _ hx ?_, ?_⟩
  · rw [← heq, h, map_zero]
  · unfold aux_sym_7900
    rw [heq]

def AuxNs992 (m : ℤ) (x : L) : Prop := x = 0 ∨ m < 3 * aux_sym_7900 w x

variable {w}

theorem AuxNs992.mono {m n : ℤ} {x : L} (h : AuxNs992 w m x) (hnm : n ≤ m) : AuxNs992 w n x :=
  h.imp_right fun h => by omega

theorem AuxNs992.add {m : ℤ} {x y : L} (hx : AuxNs992 w m x) (hy : AuxNs992 w m y) :
    AuxNs992 w m (x + y) := by
  by_cases hxy : x + y = 0
  · exact Or.inl hxy
  by_cases hx0 : x = 0
  · subst hx0
    simpa using hy
  by_cases hy0 : y = 0
  · subst hy0
    simpa using hx
  have h1 := hx.resolve_left hx0
  have h2 := hy.resolve_left hy0
  have h := aux_le_lem_3366 w hx0 hy0 hxy
  right
  rcases min_choice (aux_sym_7900 w x) (aux_sym_7900 w y) with hm | hm <;> rw [hm] at h <;> omega

theorem AuxNs992.aux_sym_191 {m : ℤ} {x : L} (hx : AuxNs992 w m x) : AuxNs992 w m (-x) := by
  unfold AuxNs992 at hx ⊢
  rwa [neg_eq_zero, aux_eq_lem_7037]

theorem AuxNs992.aux_sym_60 {m : ℤ} {x y : L} (hx : AuxNs992 w m x) (hy : AuxNs992 w m y) :
    AuxNs992 w m (x - y) := by
  rw [sub_eq_add_neg]
  exact hx.add hy.aux_sym_191

theorem AuxNs992.mul {m n : ℤ} {x y : L} (hx : AuxNs992 w m x) (hy : AuxNs992 w n y) :
    AuxNs992 w (m + n) (x * y) := by
  by_cases hx0 : x = 0
  · simp [AuxNs992, hx0]
  by_cases hy0 : y = 0
  · simp [AuxNs992, hy0]
  have h1 := hx.resolve_left hx0
  have h2 := hy.resolve_left hy0
  right
  rw [aux_eq_lem_4329 w hx0 hy0]
  omega

theorem AuxNs992.aux_lem_133 {m : ℤ} {c x : L} (hc : c ≠ 0 ∧ aux_sym_7900 w c = 0)
    (hx : AuxNs992 w m x) : AuxNs992 w m (c * x) := by
  by_cases hx0 : x = 0
  · simp [AuxNs992, hx0]
  right
  rw [aux_eq_lem_4329 w hc.1 hx0, hc.2]
  have := hx.resolve_left hx0
  omega

theorem aux_ne_zero_lem_45 (h2 : aux_sym_7900 w (2 : L) = 0) (h3 : aux_sym_7900 w (3 : L) = 0) {c : L} (i j : ℕ)
    (hc : c = 2 ^ i * 3 ^ j) : c ≠ 0 ∧ aux_sym_7900 w c = 0 := by
  subst hc
  refine ⟨mul_ne_zero (pow_ne_zero _ two_ne_zero) (pow_ne_zero _ three_ne_zero), ?_⟩
  rw [aux_eq_lem_4329 w (pow_ne_zero _ two_ne_zero) (pow_ne_zero _ three_ne_zero),
    aux_eq_lem_16337 w two_ne_zero, aux_eq_lem_16337 w three_ne_zero, h2, h3]
  simp

theorem aux_lem_15727 {c : L} (hc : c ≠ 0 ∧ aux_sym_7900 w c = 0) : c⁻¹ ≠ 0 ∧ aux_sym_7900 w c⁻¹ = 0 :=
  ⟨inv_ne_zero hc.1, by rw [aux_eq_lem_12585 w hc.1, hc.2, neg_zero]⟩

end AuxNs6470

section AuxNs6255

theorem aux_eq_lem_4627 {K : Type} [Field K] [CharZero K] (W : WeierstrassCurve K) (x : K) :
    aux_sym_6085 W x = 4 * (x + W.b₂ / 12) ^ 3 - W.c₄ / 12 * (x + W.b₂ / 12) - W.c₆ / 216 := by
  rw [aux_sym_6085, WeierstrassCurve.c₄, WeierstrassCurve.c₆]
  ring

theorem aux_sym_4820 {K : Type} [Field K] {W : WeierstrassCurve K} {P Q : W.toAffine.Point}
    (hP : P ≠ 0) (hQ : Q ≠ 0) (h : P.xRep 0 = Q.xRep 0) : P = Q ∨ P = -Q := by
  rcases P with _ | ⟨x₁, y₁, h₁⟩
  · exact absurd rfl hP
  rcases Q with _ | ⟨x₂, y₂, h₂⟩
  · exact absurd rfl hQ
  apply Affine.Point.eq_or_eq_neg_of_xRep_eq_xRep
  simp only [Affine.Point.xRep_some, Matrix.cons_val_zero] at h ⊢
  rw [h]

theorem of_weierstrass_lem_6 {K : Type} [Field K] [CharZero K] (W : WeierstrassCurve K)
    {P Q : W.toAffine.Point}
    (hP : P ≠ 0) (hQ : Q ≠ 0) (hx : P.xRep 0 ≠ Q.xRep 0) :
    2 * (P.xRep 0 - Q.xRep 0) ^ 2 *
        ((P + Q).xRep 0 + (P - Q).xRep 0 + 2 * P.xRep 0 + 2 * Q.xRep 0 + W.b₂ / 2) =
      aux_sym_6085 W (P.xRep 0) + aux_sym_6085 W (Q.xRep 0) := by
  rcases P with _ | ⟨x₁, y₁, h₁⟩
  · exact absurd rfl hP
  rcases Q with _ | ⟨x₂, y₂, h₂⟩
  · exact absurd rfl hQ
  simp only [Affine.Point.xRep_some, Matrix.cons_val_zero] at hx ⊢
  rw [sub_eq_add_neg (Affine.Point.some x₁ y₁ h₁), Affine.Point.neg_some,
    Affine.Point.add_of_X_ne hx, Affine.Point.add_of_X_ne hx]
  simp only [Affine.Point.xRep_some, Matrix.cons_val_zero, Affine.addX, Affine.slope_of_X_ne hx,
    Affine.negY, aux_sym_6085, b₂, b₄, b₆]
  have e₁ := (Affine.equation_iff _ _).1 h₁.1
  have e₂ := (Affine.equation_iff _ _).1 h₂.1
  have hD : x₁ - x₂ ≠ 0 := sub_ne_zero.2 hx
  have hl : (y₁ - y₂) / (x₁ - x₂) * (x₁ - x₂) = y₁ - y₂ := div_mul_cancel₀ _ hD
  have hl' : (y₁ - (-y₂ - W.a₁ * x₂ - W.a₃)) / (x₁ - x₂) * (x₁ - x₂) =
      y₁ - (-y₂ - W.a₁ * x₂ - W.a₃) := div_mul_cancel₀ _ hD
  linear_combination 4 * e₁ + 4 * e₂ +
    (2 * ((y₁ - y₂) / (x₁ - x₂) * (x₁ - x₂) + (y₁ - y₂)) + 2 * W.a₁ * (x₁ - x₂)) * hl +
    (2 * ((y₁ - (-y₂ - W.a₁ * x₂ - W.a₃)) / (x₁ - x₂) * (x₁ - x₂) +
      (y₁ - (-y₂ - W.a₁ * x₂ - W.a₃))) + 2 * W.a₁ * (x₁ - x₂)) * hl'

variable {L : Type} [Field L] [NumberField L]

theorem alg_hom_eq_of_weierstrass_lem_6 {W : WeierstrassCurve L} {T : auxDef_4766 W}
    (hT : ∀ σ : AlgebraicClosure L ≃ₐ[L] AlgebraicClosure L, aux_sym_5431 W σ T = T) :
    ∃ x : L, T.xRep 0 = algebraMap L (AlgebraicClosure L) x := by
  rcases T with _ | ⟨X, Y, h⟩
  · exact ⟨1, by rw [map_one]; rfl⟩
  have hfix : ∀ σ : AlgebraicClosure L ≃ₐ[L] AlgebraicClosure L, σ X = X := by
    intro σ
    have h' := hT σ
    simp only [aux_sym_5431, Affine.Point.map_some, Affine.Point.some.injEq,
      AlgEquiv.coe_toAlgHom] at h'
    exact h'.1
  obtain ⟨x, hx⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed X).2 hfix
  exact ⟨x, by simp [hx]⟩

theorem alg_hom_of_weierstrass_lem_2 (W : WeierstrassCurve L) (x : L) :
    aux_sym_6085 (W.baseChange (AlgebraicClosure L)) (algebraMap L _ x) =
      algebraMap L _ (aux_sym_6085 W x) := by
  simp [aux_sym_6085, WeierstrassCurve.baseChange, WeierstrassCurve.map_b₂, WeierstrassCurve.map_b₄,
    WeierstrassCurve.map_b₆, map_ofNat]

end AuxNs6255

section Cubic

variable {L : Type} [Field L] [NumberField L] {w : HeightOneSpectrum (𝓞 L)}

theorem aux_eq_zero_lem_1033 {p : ℕ} (hp0 : (p : L) ≠ 0) (hw : w.valuation L (6 * p : L) = 1) :
    aux_sym_7900 w (2 : L) = 0 ∧ aux_sym_7900 w (3 : L) = 0 ∧ aux_sym_7900 w (p : L) = 0 := by
  have h_step_14477 : aux_sym_7900 w (6 * p : L) = 0 := by
    unfold aux_sym_7900
    rw [hw]
    simp
  have aux_sym_6544 := aux_le_lem_1106 (L := L) w 2
  have aux_sym_1186 := aux_le_lem_1106 (L := L) w 3
  have aux_sym_10535 := aux_le_lem_1106 (L := L) w p
  simp only [Nat.cast_ofNat] at aux_sym_6544 aux_sym_1186
  rw [show (6 * p : L) = 2 * 3 * p by ring,
    aux_eq_lem_4329 w (mul_ne_zero two_ne_zero three_ne_zero) hp0, aux_eq_lem_4329 w two_ne_zero three_ne_zero]
    at h_step_14477
  omega

theorem aux_lem_9975 (h2 : aux_sym_7900 w (2 : L) = 0) (h3 : aux_sym_7900 w (3 : L) = 0) {c₄ ξ : L} {b : ℤ}
    (h4 : AuxNs992 w (2 * b) c₄) (hξ : AuxNs992 w b ξ) :
    AuxNs992 w (3 * b) (4 * ξ ^ 3 - c₄ / 12 * ξ) := by
  have u4 := aux_ne_zero_lem_45 h2 h3 (c := 4) 2 0 (by norm_num)
  have h_step_46914 := aux_lem_15727 (aux_ne_zero_lem_45 h2 h3 (c := 12) 2 1 (by norm_num))
  rw [show 4 * ξ ^ 3 - c₄ / 12 * ξ = 4 * (ξ * ξ * ξ) - 12⁻¹ * (c₄ * ξ) by ring]
  exact (AuxNs992.aux_lem_133 u4 (((hξ.mul hξ).mul hξ).mono (by omega))).aux_sym_60
    (AuxNs992.aux_lem_133 h_step_46914 ((h4.mul hξ).mono (by omega)))

theorem aux_ne_zero_lem_426 (h2 : aux_sym_7900 w (2 : L) = 0) (h3 : aux_sym_7900 w (3 : L) = 0) {c₄ c₆ ξ : L} {b : ℤ}
    (hb : ¬ (3 : ℤ) ∣ b) (aux_sym_10106 : c₆ ≠ 0) (h_step_30172 : aux_sym_7900 w c₆ = b) (h4 : AuxNs992 w (2 * b) c₄) :
    4 * ξ ^ 3 - c₄ / 12 * ξ - c₆ / 216 ≠ 0 ∧ aux_sym_7900 w (4 * ξ ^ 3 - c₄ / 12 * ξ - c₆ / 216) ≤ b ∧
      (aux_sym_7900 w (4 * ξ ^ 3 - c₄ / 12 * ξ - c₆ / 216) = b → AuxNs992 w b ξ) := by
  have h_step_13122 := aux_lem_15727 (aux_ne_zero_lem_45 h2 h3 (c := 216) 3 3 (by norm_num))
  have hc : -216⁻¹ * c₆ ≠ 0 ∧ aux_sym_7900 w (-216⁻¹ * c₆) = b :=
    ⟨mul_ne_zero (neg_ne_zero.2 h_step_13122.1) aux_sym_10106, by
      rw [aux_eq_lem_4329 w (neg_ne_zero.2 h_step_13122.1) aux_sym_10106, aux_eq_lem_7037, h_step_13122.2, h_step_30172, zero_add]⟩
  by_cases hξ : AuxNs992 w b ξ
  · have ht := aux_lem_9975 h2 h3 h4 hξ
    rw [show 4 * ξ ^ 3 - c₄ / 12 * ξ - c₆ / 216 = -216⁻¹ * c₆ + (4 * ξ ^ 3 - c₄ / 12 * ξ) by ring]
    obtain ⟨aux_sym_8036, heq⟩ := aux_ne_zero_lem_370 w hc.1 (ht.imp_right fun h => by rw [hc.2]; omega)
    exact ⟨aux_sym_8036, by rw [heq, hc.2], fun _ => hξ⟩
  · have h_step_12211 : ξ ≠ 0 := fun h => hξ (Or.inl h)
    have ht : ¬ b < 3 * aux_sym_7900 w ξ := fun h => hξ (Or.inr h)
    have ht' : 3 * aux_sym_7900 w ξ < b := by
      rcases lt_or_eq_of_le (not_lt.1 ht) with h | h
      · exact h
      · exact absurd ⟨aux_sym_7900 w ξ, h.symm⟩ hb
    have h_step_26704 : AuxNs992 w (3 * aux_sym_7900 w ξ - 1) ξ := Or.inr (by omega)
    have u4 := aux_ne_zero_lem_45 h2 h3 (c := 4) 2 0 (by norm_num)
    have h_step_46914 := aux_lem_15727 (aux_ne_zero_lem_45 h2 h3 (c := 12) 2 1 (by norm_num))
    have hx : 4 * ξ ^ 3 ≠ 0 ∧ aux_sym_7900 w (4 * ξ ^ 3) = 3 * aux_sym_7900 w ξ :=
      ⟨mul_ne_zero u4.1 (pow_ne_zero _ h_step_12211), by
        rw [aux_eq_lem_4329 w u4.1 (pow_ne_zero _ h_step_12211), u4.2, aux_eq_lem_16337 w h_step_12211]
        push_cast
        ring⟩
    have hc' : AuxNs992 w (9 * aux_sym_7900 w ξ) (-216⁻¹ * c₆) := Or.inr (by rw [hc.2]; omega)
    have hr : AuxNs992 w (9 * aux_sym_7900 w ξ) (12⁻¹ * -(c₄ * ξ) + -216⁻¹ * c₆) :=
      ((AuxNs992.aux_lem_133 h_step_46914 (h4.mul h_step_26704).aux_sym_191).mono (by omega)).add hc'
    rw [show 4 * ξ ^ 3 - c₄ / 12 * ξ - c₆ / 216 = 4 * ξ ^ 3 + (12⁻¹ * -(c₄ * ξ) + -216⁻¹ * c₆) by
      ring]
    obtain ⟨aux_sym_8036, heq⟩ := aux_ne_zero_lem_370 w hx.1 (hr.imp_right fun h => by rw [hx.2]; omega)
    exact ⟨aux_sym_8036, by rw [heq, hx.2]; omega, fun h => by rw [heq, hx.2] at h; omega⟩

theorem ne_zero_of_weierstrass_lem_19 (h2 : aux_sym_7900 w (2 : L) = 0) (h3 : aux_sym_7900 w (3 : L) = 0) {W : WeierstrassCurve L}
    (hΔ : W.Δ ≠ 0) (hj : 0 ≤ aux_sym_7900 w (aux_sym_4971 W)) (h_step_37123 : ¬ (3 : ℤ) ∣ aux_sym_7900 w W.Δ) :
    W.c₆ ≠ 0 ∧ aux_sym_7900 w W.Δ = 2 * aux_sym_7900 w W.c₆ ∧ AuxNs992 w (2 * aux_sym_7900 w W.c₆) W.c₄ := by
  have h_step_8279 : W.c₄ = 0 ∨ (W.c₄ ≠ 0 ∧ aux_sym_7900 w W.Δ < 3 * aux_sym_7900 w W.c₄) := by
    by_cases h : W.c₄ = 0
    · exact Or.inl h
    right
    refine ⟨h, ?_⟩
    have hj' := hj
    unfold aux_sym_4971 at hj'
    rw [div_eq_mul_inv, aux_eq_lem_4329 w (pow_ne_zero _ h) (inv_ne_zero hΔ), aux_eq_lem_16337 w h,
      aux_eq_lem_12585 w hΔ] at hj'
    push_cast at hj'
    rcases lt_or_eq_of_le (show aux_sym_7900 w W.Δ ≤ 3 * aux_sym_7900 w W.c₄ by omega) with h' | h'
    · exact h'
    · exact absurd ⟨_, h'⟩ h_step_37123
  have h_step_19940 := aux_ne_zero_lem_45 h2 h3 (c := 1728) 6 3 (by norm_num)
  have hx : -1728 * W.Δ ≠ 0 ∧ aux_sym_7900 w (-1728 * W.Δ) = aux_sym_7900 w W.Δ :=
    ⟨mul_ne_zero (neg_ne_zero.2 h_step_19940.1) hΔ, by
      rw [aux_eq_lem_4329 w (neg_ne_zero.2 h_step_19940.1) hΔ, aux_eq_lem_7037, h_step_19940.2, zero_add]⟩
  have hrel : W.c₆ ^ 2 = -1728 * W.Δ + W.c₄ ^ 3 := by linear_combination W.c_relation
  have hy : W.c₄ ^ 3 = 0 ∨ aux_sym_7900 w (-1728 * W.Δ) < aux_sym_7900 w (W.c₄ ^ 3) := by
    rcases h_step_8279 with h | ⟨h0, h⟩
    · left
      rw [h]
      ring
    · right
      rw [hx.2, aux_eq_lem_16337 w h0]
      push_cast
      exact h
  obtain ⟨aux_sym_8036, heq⟩ := aux_ne_zero_lem_370 w hx.1 hy
  rw [← hrel] at aux_sym_8036 heq
  have aux_sym_10106 : W.c₆ ≠ 0 := fun h => aux_sym_8036 (by rw [h]; ring)
  rw [aux_eq_lem_16337 w aux_sym_10106, hx.2] at heq
  push_cast at heq
  refine ⟨aux_sym_10106, by omega, ?_⟩
  rcases h_step_8279 with h | ⟨_, h⟩
  · exact Or.inl h
  · exact Or.inr (by omega)

theorem card_sum_ne_zero_of_finset_lem_2 {s : Finset ℕ} (f : ℕ → L) (hf : ∀ k ∈ s, f k ≠ 0) {Δ : L} (hΔ : Δ ≠ 0) {b : ℤ}
    (hd : aux_sym_7900 w Δ = 2 * b) :
    (∏ k ∈ s, f k) ^ 2 / Δ ^ s.card ≠ 0 ∧
      aux_sym_7900 w ((∏ k ∈ s, f k) ^ 2 / Δ ^ s.card) = ∑ k ∈ s, 2 * (aux_sym_7900 w (f k) - b) := by
  have hP : ∏ k ∈ s, f k ≠ 0 := Finset.prod_ne_zero_iff.2 hf
  refine ⟨div_ne_zero (pow_ne_zero _ hP) (pow_ne_zero _ hΔ), ?_⟩
  rw [div_eq_mul_inv, aux_eq_lem_4329 w (pow_ne_zero _ hP) (inv_ne_zero (pow_ne_zero _ hΔ)),
    aux_eq_lem_12585 w (pow_ne_zero _ hΔ), aux_eq_lem_16337 w hP, aux_eq_lem_16337 w hΔ, sum_prod_eq_of_finset_lem_10 w s f hf, hd]
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
  push_cast
  ring

end Cubic

end AuxNs6110

open AuxNs6110 in
theorem aux_lem_30026 : AuxNs6110 := by
  intro hT _ L _ _ W p hΔ hp aux_sym_8215 hfix w hw hj
  by_contra h_step_37123
  have : Fact p.Prime := ⟨hp⟩
  have hp0 : (p : L) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
  obtain ⟨h2, h3, h_step_38512⟩ := aux_eq_zero_lem_1033 hp0 hw
  obtain ⟨aux_sym_10106, hd, h4⟩ := ne_zero_of_weierstrass_lem_19 h2 h3 hΔ hj h_step_37123
  set b := aux_sym_7900 w W.c₆ with h_step_30172
  have hb : ¬ (3 : ℤ) ∣ b := by omega
  have h_step_6521 : ∀ x : L, aux_sym_6085 W x ≠ 0 ∧ aux_sym_7900 w (aux_sym_6085 W x) ≤ b ∧
      (aux_sym_7900 w (aux_sym_6085 W x) = b → AuxNs992 w b (x + W.b₂ / 12)) := fun x => by
    rw [aux_eq_lem_4627]
    exact aux_ne_zero_lem_426 h2 h3 hb aux_sym_10106 h_step_30172.symm h4
  obtain ⟨e, he, aux_sym_8200⟩ := hT L W p hΔ (by omega)
  have hte : ∀ v, p • e v = 0 := fun v => by
    rw [← map_nsmul]
    convert e.map_zero
    ext i
    simp
  have h_step_44887 : ∀ {T : auxDef_4766 W}, p • T = 0 → ∀ k : ℕ, p • (k • T) = 0 := fun hT k => by
    rw [smul_comm, hT, smul_zero]
  have hdesc : ∀ T : auxDef_4766 W, p • T = 0 →
      ∃ x : L, T.xRep 0 = algebraMap L (AlgebraicClosure L) x :=
    fun T hT => alg_hom_eq_of_weierstrass_lem_6 fun σ => hfix T σ hT
  choose! aux_sym_2846 hxL using hdesc
  obtain ⟨r, hr⟩ : ∃ r : auxDef_4766 W → L, ∀ T, r T =
      (∏ k ∈ Finset.Ico 1 p, aux_sym_6085 W (aux_sym_2846 (k • T))) ^ 2 / W.Δ ^ (Finset.Ico 1 p).card :=
    ⟨_, fun _ => rfl⟩
  have h_step_28292 : ∀ T : auxDef_4766 W, p • T = 0 →
      weierstrassFinsetProdDef (W.baseChange (AlgebraicClosure L)) p T = algebraMap L _ (r T) := by
    intro T hT
    have h_step_49070 : (W.baseChange (AlgebraicClosure L)).Δ = algebraMap L _ W.Δ := by
      rw [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ]
    have h_step_40764 :
        ∏ k ∈ Finset.Ico 1 p, aux_sym_6085 (W.baseChange (AlgebraicClosure L)) ((k • T).xRep 0) =
        algebraMap L _ (∏ k ∈ Finset.Ico 1 p, aux_sym_6085 W (aux_sym_2846 (k • T))) := by
      rw [map_prod]
      exact Finset.prod_congr rfl fun k _ => by rw [hxL _ (h_step_44887 hT k), alg_hom_of_weierstrass_lem_2]
    rw [weierstrassFinsetProdDef, h_step_40764, h_step_49070, hr, Nat.card_Ico, map_div₀, map_pow, map_pow]
  have aux_sym_8683 : ∀ T : auxDef_4766 W, r T ≠ 0 ∧
      aux_sym_7900 w (r T) = ∑ k ∈ Finset.Ico 1 p, 2 * (aux_sym_7900 w (aux_sym_6085 W (aux_sym_2846 (k • T))) - b) := by
    intro T
    rw [hr]
    exact card_sum_ne_zero_of_finset_lem_2 (fun k => aux_sym_6085 W (aux_sym_2846 (k • T))) (fun k _ => (h_step_6521 _).1) hΔ hd
  have hL :
      (p : L) ^ (12 * (p - 1)) * ∏ v ∈ Finset.univ.erase (0 : Fin 2 → ZMod p), r (e v) = 1 := by
    apply (algebraMap L (AlgebraicClosure L)).injective
    rw [map_one, ← aux_sym_8200, map_mul, map_pow, map_natCast, map_prod]
    congr 1
    exact Finset.prod_congr rfl fun v _ => (h_step_28292 _ (hte v)).symm
  have hsum := congrArg (aux_sym_7900 w) hL
  rw [aux_eq_lem_4329 w (pow_ne_zero _ hp0) (Finset.prod_ne_zero_iff.2 fun v _ => (aux_sym_8683 _).1),
    aux_eq_lem_16337 w hp0, h_step_38512, sum_prod_eq_of_finset_lem_10 w _ _ (fun v _ => (aux_sym_8683 _).1), aux_eq_zero_lem_684,
    Finset.sum_congr rfl fun v _ => (aux_sym_8683 (e v)).2] at hsum
  simp only [mul_zero, zero_add] at hsum
  have hnp : ∀ T : auxDef_4766 W, ∀ k ∈ Finset.Ico 1 p,
      2 * (aux_sym_7900 w (aux_sym_6085 W (aux_sym_2846 (k • T))) - b) ≤ 0 := fun T k _ => by
    have := (h_step_6521 (aux_sym_2846 (k • T))).2.1
    omega
  have aux_sym_6647 := (Finset.sum_eq_zero_iff_of_nonpos fun v _ => Finset.sum_nonpos (hnp (e v))).1 hsum
  have h_step_34892 : ∀ T : auxDef_4766 W, p • T = 0 → T ≠ 0 → AuxNs992 w b (aux_sym_2846 T + W.b₂ / 12) := by
    intro T hT aux_sym_4786
    obtain ⟨v, rfl⟩ := he.2 T hT
    have aux_sym_6589 : v ∈ Finset.univ.erase 0 :=
      Finset.mem_erase.2 ⟨fun h => aux_sym_4786 (by rw [h, map_zero]), Finset.mem_univ _⟩
    have h1 := (Finset.sum_eq_zero_iff_of_nonpos (hnp (e v))).1 (aux_sym_6647 v aux_sym_6589) 1
      (Finset.mem_Ico.2 ⟨le_rfl, by omega⟩)
    rw [one_smul] at h1
    exact (h_step_6521 _).2.2 (by omega)
  have hv₀ : (fun _ => 1 : Fin 2 → ZMod p) ≠ 0 := fun h => one_ne_zero (congrFun h 0)
  obtain ⟨P, hPe⟩ : ∃ P, P = e (fun _ => 1) := ⟨_, rfl⟩
  have hP0 : P ≠ 0 := fun h => hv₀ (he.1 (hPe ▸ h.trans e.map_zero.symm))
  have h_step_26073 : p • P = 0 := hPe ▸ hte _
  have h_step_26621 : addOrderOf P = p := addOrderOf_eq_prime h_step_26073 hP0
  have hk : ∀ k : ℕ, k • P = 0 → p ∣ k := fun k hk => h_step_26621 ▸ addOrderOf_dvd_of_nsmul_eq_zero hk
  have h_step_18055 : 2 • P ≠ 0 := fun h => by
    have := Nat.le_of_dvd (by norm_num) (hk 2 h)
    omega
  have h_step_25751 : 3 • P ≠ 0 := fun h => by
    have := Nat.le_of_dvd (by norm_num) (hk 3 h)
    omega
  have hX : P.xRep 0 ≠ (2 • P).xRep 0 := by
    intro h
    rcases aux_sym_4820 hP0 h_step_18055 h with h' | h'
    · exact hP0 (left_eq_add.1 (h'.trans (two_nsmul P)))
    · apply h_step_25751
      rw [show 3 • P = P + 2 • P by abel]
      nth_rewrite 1 [h']
      exact neg_add_cancel _
  have aux_sym_8526 := of_weierstrass_lem_6 (W.baseChange (AlgebraicClosure L)) hP0 h_step_18055 hX
  have hb₂ : (W.baseChange (AlgebraicClosure L)).b₂ = algebraMap L _ W.b₂ := by
    rw [WeierstrassCurve.baseChange, WeierstrassCurve.map_b₂]
  rw [show P + 2 • P = 3 • P by abel, show P - 2 • P = -P by abel, Affine.Point.xRep_neg,
    hxL P h_step_26073, hxL _ (h_step_44887 h_step_26073 2), hxL _ (h_step_44887 h_step_26073 3), alg_hom_of_weierstrass_lem_2, alg_hom_of_weierstrass_lem_2,
    hb₂] at aux_sym_8526
  have h_step_51694 : 2 * (aux_sym_2846 P - aux_sym_2846 (2 • P)) ^ 2 *
      (aux_sym_2846 (3 • P) + aux_sym_2846 P + 2 * aux_sym_2846 P + 2 * aux_sym_2846 (2 • P) + W.b₂ / 2) =
        aux_sym_6085 W (aux_sym_2846 P) + aux_sym_6085 W (aux_sym_2846 (2 • P)) := by
    apply (algebraMap L (AlgebraicClosure L)).injective
    simpa [map_ofNat] using aux_sym_8526
  have aux_sym_8407 := h_step_34892 P h_step_26073 hP0
  have aux_sym_6691 := h_step_34892 _ (h_step_44887 h_step_26073 2) h_step_18055
  have aux_sym_5404 := h_step_34892 _ (h_step_44887 h_step_26073 3) h_step_25751
  have aux_sym_8753 := aux_ne_zero_lem_45 h2 h3 (c := 2) 1 0 (by norm_num)
  have aux_sym_10939 := aux_ne_zero_lem_45 h2 h3 (c := 3) 0 1 (by norm_num)
  have h_step_34932 := aux_lem_15727 (aux_ne_zero_lem_45 h2 h3 (c := 108) 2 3 (by norm_num))
  have hleft := AuxNs992.aux_lem_133 aux_sym_8753 ((((aux_sym_8407.aux_sym_60 aux_sym_6691).mul (aux_sym_8407.aux_sym_60 aux_sym_6691)).mul
    ((aux_sym_5404.add (AuxNs992.aux_lem_133 aux_sym_10939 aux_sym_8407)).add (AuxNs992.aux_lem_133 aux_sym_8753 aux_sym_6691))).mono
      (show 3 * b ≤ b + b + b by omega))
  have hc : -108⁻¹ * W.c₆ ≠ 0 ∧ aux_sym_7900 w (-108⁻¹ * W.c₆) = b :=
    ⟨mul_ne_zero (neg_ne_zero.2 h_step_34932.1) aux_sym_10106, by
      rw [aux_eq_lem_4329 w (neg_ne_zero.2 h_step_34932.1) aux_sym_10106, aux_eq_lem_7037, h_step_34932.2, zero_add]⟩
  have h_step_13273 := (aux_lem_9975 h2 h3 h4 aux_sym_8407).add (aux_lem_9975 h2 h3 h4 aux_sym_6691)
  obtain ⟨aux_sym_8036, heq⟩ := aux_ne_zero_lem_370 w hc.1 (h_step_13273.imp_right fun h => by rw [hc.2]; omega)
  rw [show 2 * ((aux_sym_2846 P + W.b₂ / 12 - (aux_sym_2846 (2 • P) + W.b₂ / 12)) *
      (aux_sym_2846 P + W.b₂ / 12 - (aux_sym_2846 (2 • P) + W.b₂ / 12)) *
      (aux_sym_2846 (3 • P) + W.b₂ / 12 + 3 * (aux_sym_2846 P + W.b₂ / 12) + 2 * (aux_sym_2846 (2 • P) + W.b₂ / 12))) =
      -108⁻¹ * W.c₆ + ((4 * (aux_sym_2846 P + W.b₂ / 12) ^ 3 - W.c₄ / 12 * (aux_sym_2846 P + W.b₂ / 12)) +
        (4 * (aux_sym_2846 (2 • P) + W.b₂ / 12) ^ 3 - W.c₄ / 12 * (aux_sym_2846 (2 • P) + W.b₂ / 12))) by
    rw [aux_eq_lem_4627, aux_eq_lem_4627] at h_step_51694
    linear_combination h_step_51694] at hleft
  rcases hleft with h | h
  · exact aux_sym_8036 h
  · rw [heq, hc.2] at h
    omega

end aux_sym_5167.AuxNs105.aux_sym_66
