module
public import Proofs.WittSubspace.DivisorialModelsExistsPred56
public import Proofs.MatrixLinear.AbelianHeightsNs390HelpersArtinGalois1890
public import Proofs.WittSubspace.WittSubspaceNs1084PrimeSpectrumFin
public import Proofs.CoreArithmetic.EffectiveFormWittSubspaceLe

@[expose] public section

noncomputable section
namespace Arithmetic2.DivisorialModels
open AbcStatement NumberField Height MvPolynomial Module Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.V.SchemeSetting Arithmetic2.CompleteVarieties Arithmetic2.PolynomialRingsNs264
open Arithmetic2.PolynomialRingsNs264.AbelianHeightsNs390 (matrixLinearDef_160 matrix_linear_eq_lem_13742 matrix_linear_eq_lem_6762 abelian_heights_prop_lem_178 artin_galois_prop_lem_3028
  abelian_heights_prop_lem_648 polynomial_rings_eq_lem_4206 artin_galois_mem_lem_24 polynomial_rings_mem_of_mvpoly_poly_lem_264 log_height_le_lem_92 discr_abs_le_lem_22)

private theorem polynomial_rings_prop_lem_606 {m k : ℕ} {P : Pair} {b : Basis (Fin P.n) P.K (Derivation ℚ P.K P.K)}
    {δ f : P.K} (h_step_hyp_5298 : ∀ u : Fin P.n → P.K, P.matrixDetDef_90 u = (matrixLinearDef_160 P b).matrixDetDef_90 u * δ)
    (h : IsValExistsPred36 P m k f) : IsValExistsPred36 (matrixLinearDef_160 P b) m k (f / δ ^ m) := by
  intro O c hO hc
  obtain ⟨u, hu, hmem, hunit⟩ := h O c hO hc
  have matrix_eq_zero_lem_168 := h_step_hyp_5298 u
  refine ⟨u, fun h0 => hu (by rw [matrix_eq_zero_lem_168]; exact mul_eq_zero_of_left h0 δ), ?_, hunit⟩
  change f / δ ^ m / (P.x c ^ k * (matrixLinearDef_160 P b).matrixDetDef_90 u ^ m) ∈ O
  have e : f / δ ^ m / (P.x c ^ k * (matrixLinearDef_160 P b).matrixDetDef_90 u ^ m) = f / (P.x c ^ k * P.matrixDetDef_90 u ^ m) := by
    rw [matrix_eq_zero_lem_168]
    ring
  rw [e]
  exact hmem

private theorem polynomial_rings_le_lem {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (h_eq_hyp_746 : PolynomialRingsNs10.CoreArithmeticNs134 G) (h_step_hyp_36616 : IsWittSubspaceEqPred362 G)
    (hGE : IsWittSubspaceExistsPred72 G) (hHG : IsLogHeightFinrankNeZeroPred G) (e : ℕ → ℕ → ℕ) (err : ℕ → ℕ → ℝ → ℝ)
    (h_mem_hyp_3848 : IsFinrankLogSuppExistsPred e err) (he : ∀ g d, G g ≤ e g d) (h_sum_hyp_8 : ∀ g d L, 0 ≤ L → 0 ≤ err g d L)
    (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (m k N : ℕ) (f : Fin N → P.K)
    (p : Fin N → MvPolynomial (Fin (P.M + 1)) ℤ) (q : P.K) (hB : IsWittSubspaceLePred192 g P T m k f)
    (hF : ∀ i, IsValExistsPred36 P m k (f i)) (hq : ∀ i, q * f i = aeval P.x (p i))
    (F : Type) [Field F] [NumberField F] (y : Fin (P.M + 1) → F) (hy : Specialises P.x y) :
    Exceptional (G (e (G g) (finrank ℚ F) + G g)) (y ∘ T) ∨ Exceptional (e (G g) (finrank ℚ F)) (y ∘ T) ∨
      logHeight (fun i => aeval y (p i)) / finrank ℚ F ≤ m * P.IsPrimeSpectrumIdealNormIdealLtPred4 y +
        (k + 1 / (g + 1) : ℝ) * (logHeight y / finrank ℚ F) +
          (m * err (G g) (finrank ℚ F) (Real.log |(discr F : ℝ)|) / finrank ℚ F + G g) := by
  classical
  have h_le_hyp_15198 := hB.1
  have hg : g ≤ G g := (hG.core_arithmetic_le_lem_36 g).le
  by_cases hf : f = 0
  · right; right
    have witt_subspace_eq_zero_lem_174 : (fun i => aeval y (p i)) = 0 := funext fun i =>
      hy _ (by rw [← hq i, hf, Pi.zero_apply, mul_zero])
    rw [witt_subspace_eq_zero_lem_174, logHeight_zero, zero_div]
    have h1 := (WittSubspaceNs1084.log_eq_lem_46 P F y).2.1
    have h2 := logHeight_nonneg y
    have h3 := h_sum_hyp_8 (G g) (finrank ℚ F) _ (discr_abs_le_lem_22 F)
    have h4 : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
    have h5 : (0 : ℝ) ≤ 1 / (g + 1) := by positivity
    have core_arithmetic_eq_lem_23628 : (0 : ℝ) ≤ k + 1 / (g + 1) := by positivity
    have h7 : (0 : ℝ) ≤ m * err (G g) (finrank ℚ F) (Real.log |(discr F : ℝ)|) / finrank ℚ F :=
      div_nonneg (mul_nonneg (Nat.cast_nonneg _) h3) h4
    have h_dvd_hyp_98 : (0 : ℝ) ≤ m * P.IsPrimeSpectrumIdealNormIdealLtPred4 y := mul_nonneg (Nat.cast_nonneg _) h1
    have h_eq_hyp_32 : (0 : ℝ) ≤ (k + 1 / (g + 1) : ℝ) * (logHeight y / finrank ℚ F) := mul_nonneg core_arithmetic_eq_lem_23628 (div_nonneg h2 h4)
    have h_step_hyp_48100 : (0 : ℝ) ≤ G g := Nat.cast_nonneg _
    linarith
  obtain ⟨b, δ, hδ, hD, h_step_hyp_5298⟩ := matrix_linear_eq_lem_13742 P T h_le_hyp_15198
  have hB' : IsWittSubspaceLePred192 g (matrixLinearDef_160 P b) T m k fun i => f i / δ ^ m := matrix_linear_eq_lem_6762 h_step_hyp_5298 hB
  have hF' : ∀ i, IsValExistsPred36 (matrixLinearDef_160 P b) m k (f i / δ ^ m) := fun i => polynomial_rings_prop_lem_606 h_step_hyp_5298 (hF i)
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hf
  have hf₀ : f i₀ / δ ^ m ≠ 0 := div_ne_zero hi₀ (pow_ne_zero _ hδ)
  have hf' : (fun i => f i / δ ^ m) ≠ 0 := fun h => hf₀ (congrFun h i₀)
  set d := finrank ℚ F
  have hle : G g ≤ e (G g) d + G g := Nat.le_add_left _ _
  rcases hGE (e (G g) d + G g) P T (abelian_heights_prop_lem_648 (hg.trans hle) h_le_hyp_15198) F y hy with hE | ⟨z, hz, hzy⟩
  · exact Or.inl hE
  rcases hHG e err h_mem_hyp_3848 g (matrixLinearDef_160 P b) T m k N _ hB' hD hF' hf' F z hz with hE | hH
  · refine Or.inr (Or.inl ?_)
    have hc : z.val ∘ P.x ∘ T = y ∘ T := by rw [← hzy]; rfl
    exact hc ▸ hE
  right; right
  change logHeight (z.val ∘ fun i => f i / δ ^ m) / d ≤ m * P.IsPrimeSpectrumIdealNormIdealLtPred4 (z.val ∘ P.x) +
    (k + 1 / (g + 1) : ℝ) * (logHeight (z.val ∘ P.x) / d) + _ at hH
  rw [hzy] at hH
  refine le_trans ?_ hH
  have hA := (h_step_hyp_36616 g (matrixLinearDef_160 P b) T m k N _ hB' hD).1
  have hmem : ∀ i, f i / δ ^ m ∈ z.A := fun i => hz _ (artin_galois_prop_lem_3028 hle (hA i))
  let E : ArtinGaloisNs758 := { K := P.K, τ := Fin P.n, y := P.x ∘ T, indep := h_le_hyp_15198.2.1 }
  have hinv : (f i₀ / δ ^ m)⁻¹ ∈ z.A :=
    hz _ (artin_galois_prop_lem_3028 ((he (G g) d).trans (Nat.le_add_right _ _)) ((h_eq_hyp_746.1 E (G g) _ _ (hA i₀) (hA i₀)).2.2.2.1))
  have h_eq_hyp_5626 : z.val 1 = 1 := by rw [polynomial_rings_eq_lem_4206 z z.A.one_mem]; exact map_one z.φ
  have hw : (z.val ∘ fun i => f i / δ ^ m) ≠ 0 := by
    intro h0
    have h1 := artin_galois_mem_lem_24 z (hmem i₀) hinv
    rw [mul_inv_cancel₀ hf₀, h_eq_hyp_5626] at h1
    have h2 : z.val (f i₀ / δ ^ m) = 0 := congrFun h0 i₀
    rw [h2, zero_mul] at h1
    exact one_ne_zero h1
  have hxA : ∀ c, P.x c ∈ z.A := fun c => hz _ (artin_galois_prop_lem_3028 (hg.trans hle) (h_le_hyp_15198.2.2.1 c))
  have zmodDef_48 : (fun c => z.val (P.x c)) = y := hzy
  have hp : logHeight (fun i => aeval y (p i)) ≤ logHeight (z.val ∘ fun i => f i / δ ^ m) := by
    refine log_height_le_lem_92 hw fun i j => ?_
    have hK : aeval P.x (p i) * (f j / δ ^ m) = aeval P.x (p j) * (f i / δ ^ m) := by
      rw [← hq i, ← hq j]
      ring
    have hi := polynomial_rings_mem_of_mvpoly_poly_lem_264 z P.x hxA (p i)
    have hj := polynomial_rings_mem_of_mvpoly_poly_lem_264 z P.x hxA (p j)
    rw [zmodDef_48] at hi hj
    simp only [Function.comp_apply]
    rw [← hi.2, ← hj.2, ← artin_galois_mem_lem_24 z hi.1 (hmem j), ← artin_galois_mem_lem_24 z hj.1 (hmem i), hK]
  exact div_le_div_of_nonneg_right hp (Nat.cast_nonneg _)

private theorem polynomial_rings_le_lem_1022 {G G' : ℕ → ℕ} (hL : Lift G G') (g d : ℕ) :
    g * G (G g + d) + G g ≤ G' (g + d) ∧ G (G (G g + d) + G g) ≤ G' (g + d) ∧ G (G g + d) ≤ G' (g + d) ∧
      G (G (G g) + G g) ≤ G' g ∧ G (G g) ≤ G' g := by
  have hG := hL.1
  have h0 : g ≤ G^[0] (g + d) := Nat.le_add_right g d
  have hd : d ≤ G^[0] (g + d) := Nat.le_add_left d g
  have h1 : G g ≤ G^[0 + 1] (g + d) := hG.abelian_heights_le_lem_2 h0
  have h2 : G g + d ≤ G^[0 + 1 + 1] (g + d) := hG.log_le_lem_14 h1 (hG.up hd (by norm_num))
  have h3 : G (G g + d) ≤ G^[0 + 1 + 1 + 1] (g + d) := hG.abelian_heights_le_lem_2 h2
  have h4 : g * G (G g + d) ≤ G^[0 + 1 + 1 + 1 + 1] (g + d) := hG.tensor_liouville_le_lem_8 (hG.up h0 (by norm_num)) h3
  have h5 : G (G g + d) + G g ≤ G^[0 + 1 + 1 + 1 + 1] (g + d) := hG.log_le_lem_14 h3 (hG.up h1 (by norm_num))
  have linear_recurrence_eq_lem_476 : g ≤ G^[0] g := le_rfl
  have linear_recurrence_eq_lem_486 : G g ≤ G^[0 + 1] g := hG.abelian_heights_le_lem_2 linear_recurrence_eq_lem_476
  have linear_recurrence_eq_lem_500 : G (G g) ≤ G^[0 + 1 + 1] g := hG.abelian_heights_le_lem_2 linear_recurrence_eq_lem_486
  have linear_recurrence_eq_lem_320 : G (G g) + G g ≤ G^[0 + 1 + 1 + 1] g := hG.log_le_lem_14 linear_recurrence_eq_lem_500 (hG.up linear_recurrence_eq_lem_486 (by norm_num))
  exact ⟨hL.le (hG.log_le_lem_14 h4 (hG.up h1 (by norm_num))) (by norm_num), hL.le (hG.abelian_heights_le_lem_2 h5) (by norm_num),
    hL.le h3 (by norm_num), hL.le (hG.abelian_heights_le_lem_2 linear_recurrence_eq_lem_320) (by norm_num), hL.le linear_recurrence_eq_lem_500 (by norm_num)⟩

theorem abelian_heights_eq_lem_1670 : Arithmetic2.DivisorialModels.AbelianHeightsNs390 := by
  intro G G' hL h_eq_hyp_746 h_step_hyp_36616 hGE hHG
  have hG := hL.1
  refine ⟨fun h_mem_hyp_3848 => ?_, fun h_mem_hyp_3848 => ?_⟩
  · intro g P T m k N f p q hB hF _ hq F _ _ y hy
    have ideal_iff_lem_88 : m ≤ g := by have := hB.2.1; omega
    have h_eq_hyp_322 := polynomial_rings_le_lem_1022 hL g (finrank ℚ F)
    rcases polynomial_rings_le_lem hG h_eq_hyp_746 h_step_hyp_36616 hGE hHG _ _ h_mem_hyp_3848 (fun _ _ => le_rfl)
        (fun _ _ _ h => mul_nonneg (Nat.cast_nonneg _) (by linarith)) g P T m k N f p q hB hF hq F y hy
      with hE | hE | hH
    · exact Or.inl (abelian_heights_prop_lem_178 h_eq_hyp_322.2.2.2.1 hE)
    · exact Or.inl (abelian_heights_prop_lem_178 h_eq_hyp_322.2.2.2.2 hE)
    · refine Or.inr (le_trans hH ?_)
      beta_reduce
      have h_le_hyp_4022 := discr_abs_le_lem_22 F
      have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
      have hm : (m : ℝ) ≤ g := by exact_mod_cast ideal_iff_lem_88
      have hk : (g : ℝ) * G (G g + finrank ℚ F) + G g ≤ G' (g + finrank ℚ F) := by exact_mod_cast h_eq_hyp_322.1
      set X : ℝ := ((G (G g + finrank ℚ F) : ℕ) : ℝ)
      set A : ℝ := 1 + Real.log |(discr F : ℝ)|
      have hA : 1 ≤ A := by simp only [A]; linarith
      have hX : 0 ≤ X := Nat.cast_nonneg _
      have s1 : m * (X * A) / finrank ℚ F ≤ m * (X * A) := div_le_self (by positivity) hd
      have s2 : m * (X * A) ≤ g * (X * A) := mul_le_mul_of_nonneg_right hm (by positivity)
      have witt_subspace_eq_lem_2272 : (G g : ℝ) ≤ G g * A := le_mul_of_one_le_right (Nat.cast_nonneg _) hA
      have witt_subspace_eq_lem_3180 : ((g : ℝ) * X + G g) * A ≤ G' (g + finrank ℚ F) * A := mul_le_mul_of_nonneg_right hk (by linarith)
      nlinarith
  · intro g P T m k N f p q hB hF _ hq F _ _ y hy
    have ideal_iff_lem_88 : m ≤ g := by have := hB.2.1; omega
    have h_eq_hyp_322 := polynomial_rings_le_lem_1022 hL g (finrank ℚ F)
    rcases polynomial_rings_le_lem hG h_eq_hyp_746 h_step_hyp_36616 hGE hHG _ _ h_mem_hyp_3848 (fun g' d => hG.1 (Nat.le_add_right g' d))
        (fun _ _ _ h => add_nonneg h (Nat.cast_nonneg _)) g P T m k N f p q hB hF hq F y hy
      with hE | hE | hH
    · exact Or.inl (abelian_heights_prop_lem_178 h_eq_hyp_322.2.1 hE)
    · exact Or.inl (abelian_heights_prop_lem_178 h_eq_hyp_322.2.2.1 hE)
    · refine Or.inr (le_trans hH ?_)
      beta_reduce
      have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
      have hm : (m : ℝ) ≤ g := by exact_mod_cast ideal_iff_lem_88
      have hk : (g : ℝ) * G (G g + finrank ℚ F) + G g ≤ G' (g + finrank ℚ F) := by exact_mod_cast h_eq_hyp_322.1
      set X : ℝ := ((G (G g + finrank ℚ F) : ℕ) : ℝ)
      set L : ℝ := Real.log |(discr F : ℝ)|
      have hX : 0 ≤ X := Nat.cast_nonneg _
      have e1 : m * (L + X) / finrank ℚ F = m * (L / finrank ℚ F) + m * X / finrank ℚ F := by ring
      have s1 : m * X / finrank ℚ F ≤ m * X := div_le_self (by positivity) hd
      have s2 : m * X ≤ g * X := mul_le_mul_of_nonneg_right hm hX
      linarith

end Arithmetic2.DivisorialModels
