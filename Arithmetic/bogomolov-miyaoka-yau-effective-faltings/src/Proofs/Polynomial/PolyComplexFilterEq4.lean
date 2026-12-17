import Proofs.General.AuxLemmas957
import Proofs.Polynomial.PolyComplexFilterEq2
import Proofs.Polynomial.PolyComplexFilter4
import Proofs.Polynomial.PolyComplexAnalyticNeZero2

noncomputable section

open Set Filter Topology Metric Polynomial Equiv

namespace aux_sym_5167.aux_sym_7962.AuxNs5779
open Order AuxNs102 Complex

private theorem eq_of_continuous_lem_14 (hH : continuousDef_24) {d : ℕ} (R : AuxNs141 d) (x : ℝ × ℝ → AuxNs46 d) (hx : Continuous x)
    (h₁ : Function.Periodic x (2 * Real.pi, 0)) (h₂ : Function.Periodic x (0, 2 * Real.pi))
    (g : MulAut (Order.aux_sym_348 d)) (hg : aux_sym_8435 R.K (fun θ => x (θ, θ)) g) :
    ∃ g₁ g₂, aux_sym_8435 R.K (fun θ => x (θ, 0)) g₁ ∧ aux_sym_8435 R.K (fun θ => x (0, θ)) g₂ ∧ g = g₂ * g₁ := by
  have H := hH (AuxNs46 d) (MulAut (Order.aux_sym_348 d)) R.K R.cocycle
  obtain ⟨g₁, hg₁⟩ := (H.1 (fun θ => x (θ, 0)) (hx.comp (by fun_prop))).1.exists
  obtain ⟨g₂, hg₂⟩ := (H.1 (fun θ => x (0, θ)) (hx.comp (by fun_prop))).1.exists
  refine ⟨g₁, g₂, hg₁, hg₂, ?_⟩
  have hd := (H.2 x g₁ g₂ hx h₁ h₂ hg₁ hg₂).2
  exact (H.1 (fun θ => x (θ, θ)) (hx.comp (by fun_prop))).1.unique hg hd

private theorem continuous_prod_eq_of_complex_lem (hN : polyComplexEventuallyDef_2) {E : Type} [TopologicalSpace E] {d : ℕ}
    (Z : E → Fin d → ℂ) (aux_sym_5944 : Continuous Z) (hinj : ∀ t, Function.Injective (Z t)) :
    ∃ x : E → AuxNs46 d, Continuous x ∧ ∀ t, aux_decl_332 (x t).1 = ∏ i, (X - C (Z t i)) := by
  obtain ⟨-, -, ⟨v, aux_sym_6589, h_step_16576⟩, -, -⟩ := hN d 0
  refine ⟨fun t => ⟨v (Z t), ?_⟩, ?_, fun t => h_step_16576 (Z t)⟩
  · show (aux_decl_332 (v (Z t))).Separable
    rw [h_step_16576]
    exact separable_prod_X_sub_C_iff.mpr (hinj t)
  · exact ((continuousOn_univ.mp aux_sym_6589.continuousOn).comp aux_sym_5944).subtype_mk _

private theorem complex_exp_eq_lem (m : ℕ) (a : ℝ) :
    exp (m * ((a + 2 * Real.pi : ℝ) : ℂ) * I) = exp (m * (a : ℂ) * I) := by
  have : (m : ℂ) * ((a + 2 * Real.pi : ℝ) : ℂ) * I = m * (a : ℂ) * I + (m : ℂ) * (2 * Real.pi * I) := by
    push_cast; ring
  rw [this, exp_add, exp_nat_mul_two_pi_mul_I, mul_one]

theorem aux_lem_8986 : auxDef_7815 := by
  intro hH hN hC hB d R y hy hinj aux_sym_8919
  obtain ⟨ω, hω⟩ := PolyComplexNs16.aux_lem_16527 y hy hinj aux_sym_8919
  refine ⟨ω, hω.mono fun r hr => ?_⟩
  obtain ⟨L, H, ρ, hL, h_step_6656, hHL, hY⟩ := hr
  intro m x g h_step_16576 h_step_52819
  obtain ⟨Y, h_step_33655, h_step_28320, h_step_43800, aux_sym_5173, h_step_5914⟩ := hY m
  have hmi : ∀ a b : AuxNs46 d, aux_decl_332 a.1 = aux_decl_332 b.1 → a = b :=
    fun a b h => Subtype.ext ((hN d b.1).2.2.2.1 a.1 h)
  have h_step_1816 : ∀ l < L, ∀ x' : ℝ → AuxNs46 d, (∀ θ, aux_decl_332 (x' θ).1 = ∏ i, (X - C (Y l θ i))) →
      ∀ g', aux_sym_8435 R.K x' g' → ∃ (g₁ g₂ : MulAut (Order.aux_sym_348 d)) (x₂ : ℝ → AuxNs46 d), Continuous x₂ ∧
        (∀ θ, aux_decl_332 (x₂ θ).1 = ∏ i, (X - C (Y (l + 1) θ i))) ∧ aux_sym_8435 R.K x₂ g₂ ∧ g' = g₂ * g₁ ∧
        ∃ col : Fin d → ℕ, Monotone col ∧ auxDef_9720 col m g₁ ∧ ∀ p q i j, R.y (x' 0) p = Y l 0 i →
          R.y (x' 0) q = Y l 0 j → (col p = col q ↔ H (l + 1) i = H (l + 1) j) := by
    intro l hl x' hr' g' hg'
    have h_step_40477 : l ≤ L := hl.le
    set T : ℝ × ℝ → Fin d → ℂ := fun θ =>
      H (l + 1) + exp (m * ((θ.1 - θ.2 : ℝ) : ℂ) * I) • (Y l θ.2 - H (l + 1)) with hT
    have h_step_13241 : Continuous T := by
      have := h_step_43800 l
      fun_prop
    have h_step_30236 : ∀ θ i, ‖T θ i - H (l + 1) i‖ ≤ ρ l i := by
      intro θ i
      have h1 := ((h_step_5914 l h_step_40477 θ.2).2 i).1
      simp only [hT, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, add_sub_cancel_left, norm_mul]
      rw [show (m : ℂ) * ((θ.1 - θ.2 : ℝ) : ℂ) * I = ((m * (θ.1 - θ.2) : ℝ) : ℂ) * I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, one_mul]
      exact h1
    have hTi : ∀ θ, Function.Injective (T θ) := by
      intro θ i j hij
      by_contra aux_sym_8036
      by_cases hh : H (l + 1) i = H (l + 1) j
      · apply aux_sym_8036
        apply (h_step_5914 l h_step_40477 θ.2).1
        have := hij
        simp only [hT, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, hh, add_right_inj] at this
        have he := Complex.exp_ne_zero (m * ((θ.1 - θ.2 : ℝ) : ℂ) * I)
        have := mul_left_cancel₀ he this
        linear_combination this
      · have hs := ((h_step_5914 l h_step_40477 θ.2).2 i).2 j hh
        have hi := h_step_30236 θ i
        have hj := h_step_30236 θ j
        have aux_sym_4077 := (Complex.abs_re_le_norm (T θ i - H (l + 1) i))
        have rj := (Complex.abs_re_le_norm (T θ j - H (l + 1) j))
        rw [Complex.sub_re] at aux_sym_4077 rj
        rw [hij] at aux_sym_4077 hi
        rcases hs with hs | hs <;> · rw [abs_le] at aux_sym_4077 rj; linarith
    obtain ⟨aux_sym_1703, h_step_14262, h_step_16153⟩ := continuous_prod_eq_of_complex_lem hN T h_step_13241 hTi
    have hdiag : x' = fun θ => aux_sym_1703 (θ, θ) := by
      funext θ
      apply hmi
      rw [hr', h_step_16153]
      simp [hT]
    have hper : ∀ a b : ℝ, aux_sym_1703 (a + 2 * Real.pi, b) = aux_sym_1703 (a, b) ∧ aux_sym_1703 (a, b + 2 * Real.pi) = aux_sym_1703 (a, b) := by
      intro a b
      constructor <;> apply hmi <;> rw [h_step_16153, h_step_16153]
      · have : T (a + 2 * Real.pi, b) = T (a, b) := by
          simp only [hT]
          rw [show a + 2 * Real.pi - b = (a - b) + 2 * Real.pi by ring, complex_exp_eq_lem]
        rw [this]
      · have : T (a, b + 2 * Real.pi) = T (a, b) := by
          simp only [hT]
          rw [aux_sym_5173 l b, ← complex_exp_eq_lem m (a - (b + 2 * Real.pi)),
            show a - (b + 2 * Real.pi) + 2 * Real.pi = a - b by ring]
        rw [this]
    obtain ⟨g₁, g₂, hg₁, hg₂, rfl⟩ := eq_of_continuous_lem_14 hH R aux_sym_1703 h_step_14262
      (fun ⟨a, b⟩ => by simpa [Prod.mk_add_mk] using (hper a b).1)
      (fun ⟨a, b⟩ => by simpa [Prod.mk_add_mk] using (hper a b).2) g' (hdiag ▸ hg')
    refine ⟨g₁, g₂, fun θ => aux_sym_1703 (0, θ), h_step_14262.comp (by fun_prop), fun θ => ?_, hg₂, rfl, ?_⟩
    · rw [h_step_16153, h_step_28320]
      congr 1; funext i; congr 2
      simp only [hT]
      congr 3
      push_cast; ring
    · have hsep : ∀ i j, H (l + 1) i ≠ H (l + 1) j →
          (H (l + 1) i).re + ‖Y l 0 i - H (l + 1) i‖ < (H (l + 1) j).re - ‖Y l 0 j - H (l + 1) j‖ ∨
          (H (l + 1) j).re + ‖Y l 0 j - H (l + 1) j‖ < (H (l + 1) i).re - ‖Y l 0 i - H (l + 1) i‖ := by
        intro i j hij
        have hs := ((h_step_5914 l h_step_40477 0).2 i).2 j hij
        have hi := ((h_step_5914 l h_step_40477 0).2 i).1
        have hj := ((h_step_5914 l h_step_40477 0).2 j).1
        rcases hs with hs | hs
        · left; linarith
        · right; linarith
      have h_step_47203 : ∀ θ : ℝ, aux_decl_332 (aux_sym_1703 (θ, 0)).1 =
          ∏ i, (X - C (H (l + 1) i + exp (m * θ * I) * (Y l 0 i - H (l + 1) i))) := by
        intro θ
        rw [h_step_16153]
        congr 1; funext i; congr 2
        simp [hT]
      obtain ⟨col, hcol, h_step_50472, hrel⟩ := PolyComplexNs17.iff_of_complex_continuous_lem hB R (fun θ => aux_sym_1703 (θ, 0)) (Y l 0) (H (l + 1)) m g₁
        (h_step_14262.comp (by fun_prop)) (h_step_5914 l h_step_40477 0).1 hsep h_step_47203 hg₁
      refine ⟨col, hcol, h_step_50472, fun p q i j hp hq => ?_⟩
      have h_step_44196 : x' 0 = aux_sym_1703 (0, 0) := by rw [hdiag]
      rw [h_step_44196] at hp hq
      exact hrel p q i j hp hq
  have h_step_30159 : ∀ k, k ≤ L → ∀ x' : ℝ → AuxNs46 d, Continuous x' →
      (∀ θ, aux_decl_332 (x' θ).1 = ∏ i, (X - C (Y (L - k) θ i))) → ∀ g', aux_sym_8435 R.K x' g' →
      ∃ aux_sym_6499 : List (MulAut (Order.aux_sym_348 d)), (∀ ψ ∈ aux_sym_6499, ∃ col', Monotone col' ∧ auxDef_9720 col' m ψ) ∧
        g' = aux_sym_6499.prod := by
    intro k
    induction k with
    | zero =>
      intro _ x' hx' hr' g' hg'
      refine ⟨[], by simp, ?_⟩
      simp only [List.prod_nil]
      exact PolyComplexNs3.eq_of_complex_continuous_lem_14 hC R x' (Y L) (H (L + 1)) (ρ L) g' hx' (by simpa using hr')
        (fun θ i => ((h_step_5914 L le_rfl θ).2 i).1)
        (fun i j hij => ((h_step_5914 L le_rfl 0).2 i).2 j (hHL.ne hij)) hg'
    | succ k ih =>
      intro hk x' _ hr' g' hg'
      obtain ⟨g₁, g₂, x₂, hx₂, hr₂, hg₂, rfl, col, hcol, h_step_50472, -⟩ := h_step_1816 (L - (k + 1)) (by omega) x' hr' g' hg'
      obtain ⟨aux_sym_6499, h_step_37895, rfl⟩ := ih (by omega) x₂ hx₂
        (by rw [show L - k = L - (k + 1) + 1 by omega]; exact hr₂) g₂ hg₂
      refine ⟨aux_sym_6499 ++ [g₁], fun ψ hψ => ?_, by simp [List.prod_append]⟩
      rcases List.mem_append.1 hψ with h | h
      · exact h_step_37895 ψ h
      · rw [List.mem_singleton.1 h]; exact ⟨col, hcol, h_step_50472⟩
  have hr0 : ∀ θ, aux_decl_332 (x θ).1 = ∏ i, (X - C (Y 0 θ i)) := fun θ => by rw [h_step_33655]; exact h_step_16576 θ
  obtain ⟨g₁, g₂, x₂, hx₂, hr₂, hg₂, rfl, col, hcol, h_step_50472, hrel⟩ := h_step_1816 0 hL x hr0 g h_step_52819
  obtain ⟨aux_sym_6499, h_step_37895, rfl⟩ := h_step_30159 (L - 1) (by omega) x₂ hx₂
    (by rw [show L - (L - 1) = 0 + 1 by omega]; exact hr₂) g₂ hg₂
  refine ⟨col, g₁, aux_sym_6499, rfl, hcol, h_step_50472, h_step_37895, fun p q i j hp hq => ?_⟩
  have hz : Y 0 0 = y (circleMap 0 r ω) := by rw [h_step_33655]; simp
  rw [← hz] at hp hq
  rw [hrel p q i j hp hq, h_step_6656]

end aux_sym_5167.aux_sym_7962.AuxNs5779
