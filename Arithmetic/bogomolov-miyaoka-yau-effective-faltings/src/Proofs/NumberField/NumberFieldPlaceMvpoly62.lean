module
public import Proofs.NumberField.NumberFieldPlaceMvpoly55
public import Proofs.NumberField.NumberFieldPlaceMvpoly80

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_3096.aux_sym_7037
open aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial NumberField Module aux_sym_4157 aux_sym_5167.V.aux_sym_7037
open aux_sym_5167.aux_sym_349 (aux_sym_7133)

def AuxNs1817 (G : ℕ → ℕ) : Prop :=
  aux_sym_8606 G ∧ ∀ (ι ζ φ : Type) [Fintype ι] [Fintype ζ] [Fintype φ] (S : Set (MvPolynomial ι ℤ)) (z : φ → ζ → ι)
    (β : φ → ι) (s : ℕ), 0 < s → Fintype.card ι ≤ s → Fintype.card ζ ≤ s → Fintype.card φ ≤ s →
    (∀ q ∈ S, aux_sym_388 s q) → mvpolyIdealPrimeDef_2 (Ideal.span S) z β s →
    ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ s →
      ∀ (J : ℝ) (t : ι → F) (a : InfinitePlace F → φ) (b : FinitePlace F → φ), aux_sym_7133 F ≤ J / G s →
        mvpolyIdealAevalDef_10 (Ideal.span S) t → (∀ f i, ht (t (z f i)) ≤ s * J) → (∀ f, ht (t (β f)) ≤ s * J) →
        (∀ f, t (β f) ≠ 0) → (∀ (w : FinitePlace F) i, w (t (z (b w) i)) ≤ 1) →
        (∀ (v : InfinitePlace F) i, v (t (z (a v) i)) ≤ Real.exp (J / G s)) →
        numberFieldPlaceLogDef_2 (fun f => t (β f)) a b < J / s

theorem of_mvpoly_ideal_lem_21 {ι ζ φ : Type} {I : Ideal (MvPolynomial ι ℤ)} {z : φ → ζ → ι} {β : φ → ι} {k k' : ℕ}
    (hk : k ≤ k') (h : mvpolyIdealPrimeDef_2 I z β k) : mvpolyIdealPrimeDef_2 I z β k' := by
  intro p _ hp x₀ h₀ h₁
  obtain ⟨R, hR, h₂⟩ := h p (hk.trans_lt hp) x₀ h₀ h₁
  exact ⟨R, fun f => aux_sym_6919.2 fun a ha => (aux_sym_6919.1 (hR f) a ha).trans (Nat.cast_le.2 hk), h₂⟩

theorem aux_lem_13278 (aux_sym_8186 : auxDef_9374) {G G' : ℕ → ℕ} (hG : Lift G G') (hG' : aux_sym_8606 G')
    (h : numberFieldPlaceMvpolyDef_21 G) : AuxNs1817 G' := by
  refine ⟨hG', ?_⟩
  intro ι ζ φ _ _ _ S z β s hs h1 h2 h3 hS hf F _ _ hd J t a b hD aux_sym_9449 hz hβ h_step_45916 hfin hinf
  have aux_sym_5406 : 3 * s ≤ G s := by
    have h4 : (s + 2) ^ 2 ≤ (s + 2) ^ (s + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have := hG.1.2 s
    nlinarith
  have hle : G (3 * s) ≤ G' s :=
    (hG.1.1 aux_sym_5406).trans (((aux_sym_8186 G hG.1).2.2.2.1 2 99 s s (by norm_num) le_rfl).trans (hG.2 s))
  have h_step_117 : (G (3 * s) : ℝ) ≤ G' s := Nat.cast_le.2 hle
  have hpos : (0 : ℝ) < G' s := Nat.cast_pos.2 ((Nat.zero_le s).trans_lt ((aux_sym_8186 G' hG').1 s))
  have h_step_54600 : 1 ≤ aux_sym_7133 F := by
    have h5 : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
    have := Real.log_nonneg h5
    unfold aux_sym_7133
    linarith
  have hq : 0 < J / G' s := by linarith
  have aux_sym_5952 : 0 < J := (div_pos_iff_of_pos_right hpos).1 hq
  have h_step_2664 : (0 : ℝ) < s := Nat.cast_pos.2 hs
  have scale : ∀ x : ℝ, x ≤ J / G' s → (G (3 * s) : ℝ) * x ≤ J := fun x hx =>
    calc (G (3 * s) : ℝ) * x ≤ G (3 * s) * (J / G' s) := mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg _)
      _ ≤ G' s * (J / G' s) := mul_le_mul_of_nonneg_right h_step_117 hq.le
      _ = J := mul_div_cancel₀ J hpos.ne'
  have up : ∀ x : ℝ, x ≤ s * J → x ≤ ((3 * s : ℕ) : ℝ) * J := fun x hx => by
    push_cast
    nlinarith [mul_pos h_step_2664 aux_sym_5952]
  have key := h ι ζ φ S z β (3 * s) (by omega)
    (fun q hq => ⟨(hS q hq).1.trans (by omega), (hS q hq).2.trans (Nat.pow_le_pow_right two_pos (by omega))⟩)
    (of_mvpoly_ideal_lem_21 (by omega) hf) F (by omega) J t a b (scale _ hD) (fun q hq => aux_sym_9449 q (Ideal.subset_span hq))
    (fun f i => up _ (hz f i)) (fun f => ⟨h_step_45916 f, up _ (hβ f)⟩) hfin fun v i => scale _ (by
      rcases (apply_nonneg v (t (z (a v) i))).eq_or_lt with h0 | h0
      · rw [← h0, Real.log_zero]
        exact hq.le
      · exact (Real.log_le_iff_le_exp h0).2 (hinf v i))
  rw [lt_div_iff₀ h_step_2664]
  push_cast at key
  nlinarith

theorem AuxNs1817.aux_lem_13644 {G : ℕ → ℕ} (h : AuxNs1817 G) : aux_sym_5167.aux_sym_3096.numberFieldPlaceMvpolyDef_21 G := h

theorem aux_lem_9156 (s : AuxNs5867) {G : ℕ → ℕ} (hG : aux_sym_8606 G) (aux_sym_2185 : cardDef_54 G) :
    AuxNs1817 (aux_sym_1727^[8] G) :=
  aux_lem_13278 s.aux_sym_8186 (aux_lem_8996 s.aux_sym_8186 hG 7 0).2 (aux_lem_8996 s.aux_sym_8186 hG 8 0).2.1
    (aux_lem_26953 s hG aux_sym_2185)

end aux_sym_5167.aux_sym_3096.aux_sym_7037
