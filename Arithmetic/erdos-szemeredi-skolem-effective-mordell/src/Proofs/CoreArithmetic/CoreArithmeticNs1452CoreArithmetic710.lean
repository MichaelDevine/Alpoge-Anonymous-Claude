import Proofs.CoreArithmetic.CoreArithmeticNs2256CoreArithmetic1314
import Proofs.CoreArithmetic.MatrixLinearNs2836WittSubspaceNs958

namespace Arithmetic2.CoreArithmeticNs1306.CoreArithmeticNs1452
open Arithmetic2.AbelianHeights Arithmetic2.AbelianHeights.MatrixLinearNs2836 Arithmetic2.AbelianHeights.PolynomialRingsNs1904 Arithmetic2.V.EffectiveForm Arithmetic2.V.MatrixLinearNs768 CoreArithmeticNs2522 Finset NumberField Height Module

def coreArithmeticDef_710 : ℕ → ℕ → ℕ → ℕ :=
  coreArithmeticDef_1974 E.constantZero ArtinGaloisNs1256.matrixLinearDef_1368 (jump (jump ArtinGaloisNs1256.matrixLinearDef_1368)) ArtinGaloisNs1256.matrixLinearDef_1368

structure WittSubspaceWeightNs2 (B : ℕ → ℕ) : Prop where
  good : CoreArithmeticNs3170 B
  matrix_linear_dvd_of_ideal_prime_lem : CoreArithmeticNs3494 B IsCoreArithmeticEqPred366
  prop_fld_1884 : ∀ b, ArtinGaloisNs1256.matrixLinearDef_1368 b ≤ B b
  sections : ∀ i j k, coreArithmeticDef_710 i j k ≤ B (i + j + k)
  frames : ∀ g n M, coreArithmeticDef_2536 g M (n + 1) ≤ B (g + n + M)
  relations : ∀ i j k, CoreArithmeticNs58.sumDef_392 IsLogAbsLePred i ≤ B (i + j + k)

theorem core_arithmetic_eq_lem_8410 {G : ℕ → ℕ} (h : CoreArithmeticNs3170 G) : Lift G (jump G) :=
  ⟨h, fun b => by simpa using h.core_arithmetic_le_lem_926 (i := 1) (by norm_num) b⟩

theorem core_arithmetic_eq_lem_13418 {B : ℕ → ℕ} (hB : WittSubspaceWeightNs2 B) {M₃ : ℕ → ℕ → ℕ} (hA : IsWittSubspaceEqPred2 M₃) : CoreArithmeticNs3494 (jump^[3] B)
    (WittSubspaceNs958 coreArithmeticDef_2010 (fun g n => 4 * coreArithmeticDef_270 g (n + 1)) M₃) := by
  intro G hG
  have h₀ := hB.good
  have up : ∀ i ≤ 3, ∀ b, jump^[i] B b ≤ G b := fun i hi b => by
    obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hi
    exact (h₀.core_arithmetic_le_lem_2706 i j b).trans (hj ▸ hG b)
  have IsMatrixLinearExistsPred212 : CoreArithmeticNs3494 B IsWittSubspaceEqPred448 := fun G' h =>
    CoreArithmeticNs3284.core_arithmetic_eq_lem_14920.2.2.2.2 G' fun b => (hB.prop_fld_1884 b).trans (h b)
  have J : CoreArithmeticNs78 1 B G := ⟨h₀, up 1 (by norm_num)⟩
  have L : Lift B G := ((core_arithmetic_eq_lem_4820 _ h₀).2.2.2.2.2.2.2.2.2.2 0 _ J).1
  have t₀ := IsMatrixLinearExistsPred212 _ fun _ => le_rfl
  have tendstoDef_4 := IsMatrixLinearExistsPred212 G (up 0 (by norm_num))
  have l := (CoreArithmeticNs3284.core_arithmetic_eq_lem_14920.2.2.2.2 _ fun _ => le_rfl).2.1
  refine ⟨⟨tendstoDef_4.1, tendstoDef_4.2.1, tendstoDef_4.2.2, ArtinGaloisNs1256.artin_galois_eq_lem_3874 _ _ J t₀.1.1.1 t₀.1.1.2.2.2.1,
    ArtinGaloisNs1256.combinatorics_graph_eq_lem_3594 _ _ L t₀.1.1.2.1 t₀.1.1.2.2.2.1, ArtinGaloisNs1256.polynomial_rings_eq_lem_5526 _ _ L⟩, core_arithmetic_eq_lem_18524 _ _ J t₀, ?_,
    hB.matrix_linear_dvd_of_ideal_prime_lem G (up 0 (by norm_num)), ?_, ?_, hA.1, (hA.2 _ _ J).1, (hA.2 _ _ J).2⟩
  · intro 𝒞 g e b N p₀ hs hg h_le_hyp_7400 he hb h_step_hyp_7254 d n hp K K' _ _ _ _ _ hd t y hI hΔ ht
    refine (core_arithmetic_prop_lem_1784 core_arithmetic_eq_lem_1372 l.2.2.2.2.1 l.2.2.1
      (CoreArithmeticNs3284.core_arithmetic_eq_lem_4258 CoreArithmeticNs3284.core_arithmetic_eq_lem_14920.2.1 _ fun _ => le_rfl)
        𝒞 g e b N p₀ hs hg h_le_hyp_7400 he hb h_step_hyp_7254 d n hp K K' hd t y hI hΔ ht).trans ?_
    beta_reduce
    gcongr
    exact (hB.sections N d n).trans (up 0 (by norm_num) _)
  · intro g hg
    have hL := core_arithmetic_le_lem_2592 g hg
    have hR := CoreArithmeticNs58.core_arithmetic_prop_lem_438 core_arithmetic_lt_lem_672 g
    refine ⟨Nat.mul_pos hL.1 hR.1, fun M hM hd => ?_⟩
    have h_step_hyp_24042 := hL.2 M hM ((Dvd.intro _ rfl).trans hd)
    refine ⟨h_step_hyp_24042, fun s₀ => ?_⟩
    have h₁ := h₀.jump
    have h₂ := h₁.jump
    have L₀ := core_arithmetic_eq_lem_8410 h₀
    have L₁ := core_arithmetic_eq_lem_8410 h₁
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply] at hG
    have t₁ := IsMatrixLinearExistsPred212 _ h₀.core_arithmetic_le_lem_3312
    have le : ∀ b, B b ≤ jump (jump B) b := fun b => (h₀.core_arithmetic_le_lem_3312 b).trans (h₁.core_arithmetic_le_lem_3312 b)
    generalize jump (jump B) = H at h₂ L₁ le hG
    have lt := h₂.core_arithmetic_le_lem_36 (g + M + s₀)
    have hrel : IsIdealMatrixNormExistsPred g M (H (g + M + s₀)) := core_arithmetic_eq_lem_13874 ((hB.relations (g + M) s₀ 0).trans (le _))
      (hR.2 M hM ((Dvd.intro_left _ rfl).trans hd))
    have lt₁ := h₂.core_arithmetic_le_lem_36 (H (g + M + s₀))
    have lt₂ := h₂.core_arithmetic_le_lem_36 (H (H (g + M + s₀)))
    have h_eq_hyp_4416 := h₂.core_arithmetic_le_lem_36 (H (H (H (g + M + s₀))))
    obtain ⟨P, hP⟩ := polynomial_rings_eq_lem_3988 matrix_linear_le_lem_2168 _ _ L₁ t₁ g M _ h_step_hyp_24042 (by omega)
      (polynomial_rings_eq_lem_3082 _ _ L₁ g M _ h_step_hyp_24042 (by omega) hrel)
    refine ⟨_, by omega, ?_, witt_subspace_eq_lem_3186 _ _ L₁ t₁ (polynomial_rings_eq_lem_1972 _ _ L₀ t₀) g M _ P h_step_hyp_24042 hP⟩
    refine le_trans (h₂.core_arithmetic_le_lem_2330 (i := 4) (j := 99 ^ 1) (by norm_num) le_rfl)
      ((h₂.core_arithmetic_le_lem_926 (by norm_num) _).trans (hG _))
  · intro g hg n
    refine ⟨(core_arithmetic_eq_lem_14594 g hg n).1, fun M hM hd τ hτ K K' _ _ _ _ _ i y w hy hw => ?_⟩
    refine ((core_arithmetic_eq_lem_14594 g hg n).2 M hM hd τ hτ K K' i y w hy hw).trans ?_
    beta_reduce
    gcongr
    exact (hB.frames g n M).trans (up 0 (by norm_num) _)

def coreArithmeticDef_806 (M₃ : ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ := coreArithmeticDef_2498 coreArithmeticDef_2010 (fun g n => 4 * coreArithmeticDef_270 g (n + 1)) M₃

theorem core_arithmetic_eq_lem_1610 {B : ℕ → ℕ} (hB : WittSubspaceWeightNs2 B) (S : WittSubspaceNs1034) {M₃ : ℕ → ℕ → ℕ} (hA : IsWittSubspaceEqPred2 M₃) :
    IsLogHeightDiscrFinrankLePred (coreArithmeticDef_806 M₃) fun g n M d => jump^[6] (jump^[3] B) (g + n + M + d) :=
  core_arithmetic_eq_lem_2374 S (hB.good.abs_le_lem_2052 3) (core_arithmetic_eq_lem_13418 hB hA)

end Arithmetic2.CoreArithmeticNs1306.CoreArithmeticNs1452
