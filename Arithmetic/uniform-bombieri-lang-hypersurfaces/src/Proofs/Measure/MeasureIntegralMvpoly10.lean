import Proofs.General.AuxDefs27

noncomputable section

namespace aux_sym_5167.aux_sym_7962.AuxNs289

open AuxNs5459 (matrixComplexAnalyticDef_2 AuxNs2591 integralComplexNormDef measureIntegralComplexDef_2)

namespace AuxNs3446

open MeasureTheory Set
open scoped ENNReal NNReal
open AuxNs5459 (AuxStruct22 aux_sym_1914)

def AuxNs203 (n : ℕ) : Prop := ∃ C : ℝ≥0, ∀ (X : Type) [TopologicalSpace X] (U : aux_sym_2191 X n)
  (ι : Type) [Fintype ι] (g : ι → X → ℂ) (c : ℝ), U.mvpolyEvalDef_9 → (∀ i, U.aux_sym_8435 (g i)) → 0 ≤ c →
    ∀ x₀ ∈ U.Ω, 0 < aux_sym_273 g x₀ →
    ∃ F ∈ U.aux_decl_58 (U.aux_decl_192 g c (n + 1)), F x₀ = 1 ∧ (∀ x ∈ U.aux_sym_124 (U.p x₀), x ≠ x₀ → F x = 0) ∧
      U.aux_sym_127 (fun x => ‖F x‖ₑ ^ 2 * U.aux_decl_192 g c (n + 1) x) ≤
        ENNReal.ofReal ((C : ℝ) * (1 + aux_sym_1914 (U.p x₀)) ^ n * aux_sym_273 g x₀ ^ (-c))

theorem aux_sym_6697 {m : ℕ} (v : AuxStruct22 m) : 0 ≤ aux_sym_1914 v :=
  Finset.sum_nonneg fun _ _ => by positivity

theorem norm_eq_lem_124 {m : ℕ} (v : AuxStruct22 (m + 1)) : aux_sym_1914 v = ‖v 0‖ ^ 2 + aux_sym_1914 (Fin.tail v : AuxStruct22 m) := by
  unfold aux_sym_1914
  rw [Fin.sum_univ_succ]
  rfl

theorem integral_eq_of_ennreal_nnreal_lem (G : AuxStruct22 0 → ℝ≥0∞) : ∫⁻ ξ, G ξ = G 0 := by
  have h : G = fun _ => G 0 := funext fun ξ => congrArg G (Subsingleton.elim ξ 0)
  rw [h, lintegral_const, volume_pi, Measure.pi_univ]
  simp

theorem aux_sym_256 : AuxNs203 0 := by
  classical
  refine ⟨1, ?_⟩
  intro X _ U ι _ g c _ _ _ x₀ hx₀ hs
  let F : X → ℂ := fun x => if x = x₀ then 1 else 0
  have hsum : U.aux_sym_127 (fun x => ‖F x‖ₑ ^ 2 * U.aux_decl_192 g c (0 + 1) x) =
      ENNReal.ofReal (aux_sym_273 g x₀ ^ (-c)) := by
    unfold aux_sym_2191.aux_sym_127
    rw [integral_eq_of_ennreal_nnreal_lem]
    have hmem : x₀ ∈ U.aux_sym_124 0 := ⟨hx₀, Subsingleton.elim _ _⟩
    rw [tsum_eq_single (⟨x₀, hmem⟩ : U.aux_sym_124 0)]
    · simp only [F, aux_sym_2191.aux_decl_192, ite_true]
      have h0 : aux_sym_1914 (U.p x₀) = 0 := by simp [aux_sym_1914]
      rw [h0, ENNReal.ofReal_rpow_of_pos hs]
      simp
    · intro y hy
      have : (y : X) ≠ x₀ := fun h => hy (Subtype.ext h)
      simp [F, this]
  refine ⟨F, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro O σ _
    have h : F ∘ σ = fun _ => (F ∘ σ) 0 := funext fun ξ => congrArg (F ∘ σ) (Subsingleton.elim ξ 0)
    rw [h]
    exact differentiableOn_const _
  · intro x hx
    have : x ≠ x₀ := fun h => hx (h ▸ hx₀)
    simp [F, this]
  · rw [hsum]; exact ENNReal.ofReal_lt_top
  · simp [F]
  · intro x _ aux_sym_8036
    simp [F, aux_sym_8036]
  · rw [hsum]
    simp

theorem aux_ne_zero_lem_1010 {X : Type} {n : ℕ} (U : aux_sym_2191 X (n + 1)) (x₀ : X)
    (h : MvPolynomial.eval (U.p x₀) U.Δ ≠ 0) :
    (U.slice (Fin.cons (U.p x₀ 0) 0)).Δ ≠ 0 := by
  intro h0
  apply h
  have h1 := congrArg (MvPolynomial.eval (Fin.tail (U.p x₀))) h0
  simp only [aux_sym_2191.slice, map_zero] at h1
  rw [MvPolynomial.aeval_eq_bind₁, MvPolynomial.eval, MvPolynomial.eval₂Hom_bind₁] at h1
  rw [MvPolynomial.eval]
  convert h1 using 2
  congr 1
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp
  · simp [Fin.tail]

theorem aux_decl_289 (h_step_5480 : auxDef_13762) (aux_sym_9549 : AuxNs447) (n : ℕ) (ih : AuxNs203 n) : AuxNs203 (n + 1) := by
  obtain ⟨C₁, hC₁⟩ := ih
  obtain ⟨C₂, hC₂⟩ := aux_sym_9549 n
  refine ⟨C₂ * C₁, ?_⟩
  intro X _ U ι _ g c hU hg hc x₀ hx₀ hs
  set a : AuxStruct22 (n + 1) := Fin.cons (U.p x₀ 0) 0 with ha
  have hΔ : (U.slice a).Δ ≠ 0 := aux_ne_zero_lem_1010 U x₀ (hU.2.1 x₀ hx₀)
  obtain ⟨hS, -, h_step_50921, -⟩ := (h_step_5480 n X U hU).2 a hΔ
  have h_step_50922 : ∀ x ∈ U.Ω, U.p x 0 = U.p x₀ 0 → x ∈ (U.slice a).Ω := by
    intro x hx hx0
    refine ⟨hx, ?_⟩
    simp [a, hx0]
  have h_step_35795 : x₀ ∈ (U.slice a).Ω := h_step_50922 x₀ hx₀ rfl
  obtain ⟨f, hf, hf1, aux_sym_706, hfm⟩ :=
    hC₁ X (U.slice a) ι g c hS (fun i => h_step_50921 _ (hg i)) hc x₀ h_step_35795 hs
  obtain ⟨F, hF, hFf, h_step_6425⟩ := hC₂ X U a ι g c (n + 1) hU hΔ hg hc (by omega) f hf
  refine ⟨F, hF, ?_, ?_, ?_⟩
  · rw [hFf h_step_35795]; exact hf1
  · intro x hx aux_sym_8036
    have hxp : U.p x = U.p x₀ := hx.2
    have hxS : x ∈ (U.slice a).Ω := h_step_50922 x hx.1 (by rw [hxp])
    rw [hFf hxS]
    refine aux_sym_706 x ⟨hxS, ?_⟩ aux_sym_8036
    show Fin.tail (U.p x) = Fin.tail (U.p x₀)
    rw [hxp]
  · have hna : aux_sym_1914 a = ‖U.p x₀ 0‖ ^ 2 := by
      rw [norm_eq_lem_124]
      have : aux_sym_1914 (Fin.tail a : AuxStruct22 n) = 0 := by simp [aux_sym_1914, a, Fin.tail]
      rw [this]; simp [a]
    have hnp := norm_eq_lem_124 (U.p x₀)
    have hT := aux_sym_6697 (Fin.tail (U.p x₀) : AuxStruct22 n)
    have hA : 0 ≤ ‖U.p x₀ 0‖ ^ 2 := by positivity
    have aux_sym_9897 : 0 ≤ aux_sym_273 g x₀ ^ (-c) := Real.rpow_nonneg hs.le _
    have key : (1 + aux_sym_1914 a) * (1 + aux_sym_1914 (Fin.tail (U.p x₀) : AuxStruct22 n)) ^ n ≤
        (1 + aux_sym_1914 (U.p x₀)) ^ (n + 1) := by
      rw [pow_succ', hna, hnp]
      exact mul_le_mul (by linarith) (pow_le_pow_left₀ (by linarith) (by linarith) n)
        (pow_nonneg (by linarith) n) (by linarith)
    calc _ ≤ _ := h_step_6425
      _ ≤ (C₂ : ℝ≥0∞) * ENNReal.ofReal (1 + aux_sym_1914 a) * ENNReal.ofReal
            ((C₁ : ℝ) * (1 + aux_sym_1914 ((U.slice a).p x₀)) ^ n * aux_sym_273 g x₀ ^ (-c)) := by gcongr
      _ = ENNReal.ofReal ((C₂ : ℝ) * (1 + aux_sym_1914 a) *
            ((C₁ : ℝ) * (1 + aux_sym_1914 (Fin.tail (U.p x₀) : AuxStruct22 n)) ^ n * aux_sym_273 g x₀ ^ (-c))) := by
          rw [← ENNReal.ofReal_coe_nnreal (p := C₂), ← ENNReal.ofReal_mul C₂.coe_nonneg,
            ← ENNReal.ofReal_mul (p := (C₂ : ℝ) * (1 + aux_sym_1914 a))
              (mul_nonneg C₂.coe_nonneg (by linarith [aux_sym_6697 a]))]
          rfl
      _ ≤ _ := by
          apply ENNReal.ofReal_le_ofReal
          push_cast
          have e1 : (C₂ : ℝ) * (1 + aux_sym_1914 a) *
              ((C₁ : ℝ) * (1 + aux_sym_1914 (Fin.tail (U.p x₀) : AuxStruct22 n)) ^ n * aux_sym_273 g x₀ ^ (-c)) =
              ((C₂ : ℝ) * C₁ * aux_sym_273 g x₀ ^ (-c)) *
                ((1 + aux_sym_1914 a) * (1 + aux_sym_1914 (Fin.tail (U.p x₀) : AuxStruct22 n)) ^ n) := by ring
          have e2 : (C₂ : ℝ) * C₁ * (1 + aux_sym_1914 (U.p x₀)) ^ (n + 1) * aux_sym_273 g x₀ ^ (-c) =
              ((C₂ : ℝ) * C₁ * aux_sym_273 g x₀ ^ (-c)) * (1 + aux_sym_1914 (U.p x₀)) ^ (n + 1) := by ring
          rw [e1, e2]
          exact mul_le_mul_of_nonneg_left key
            (mul_nonneg (mul_nonneg C₂.coe_nonneg C₁.coe_nonneg) aux_sym_9897)

theorem all (h_step_5480 : auxDef_13762) (aux_sym_9549 : AuxNs447) : ∀ n, AuxNs203 n
  | 0 => aux_sym_256
  | n + 1 => aux_decl_289 h_step_5480 aux_sym_9549 n (all h_step_5480 aux_sym_9549 n)

end AuxNs3446

theorem AuxNs3446 : auxDef_1090 := by
  intro _ h_step_5480 aux_sym_9549 n
  obtain ⟨C, hC⟩ := AuxNs3446.all h_step_5480 aux_sym_9549 n
  exact ⟨C, hC⟩

end aux_sym_5167.aux_sym_7962.AuxNs289
