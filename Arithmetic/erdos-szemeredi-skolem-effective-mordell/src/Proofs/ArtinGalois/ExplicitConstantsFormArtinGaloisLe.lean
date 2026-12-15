module
public import Proofs.CoreArithmetic.ExplicitConstantsFormSumProductWith
public import Proofs.AbelianHeights.SumProductLogEqZero

@[expose] public section

noncomputable section
namespace Corollaries.SumProduct.ExplicitConstantsForm
open Finset Real NumberField IsDedekindDomain Module Arithmetic2.V.EffectiveForm Height AbcStatement
open scoped Pointwise Classical

def IsArtinGaloisLePred140 : Prop := ∀ (s : ℕ) (ε : ℝ), ε ≤ 1 → 1 ≤ ε * s → IsAbelianHeightsNePred8 ε (1 / 2 ^ (50 * s))

def CoreArithmeticNs3818 (ε κ₁ K₁ : ℝ) : Prop := ∀ {Ω₁ Ω₂ α β γ : Type}
  (μ₁ : CoreArithmeticNs1810 Ω₁) (μ₂ : CoreArithmeticNs1810 Ω₂) (X : Ω₁ → ℤ) (lam : Ω₁ → α) (Y : Ω₂ → ℤ) (mu : Ω₂ → β) (W : Ω₁ × Ω₂ → γ),
  μ₁.IsSumLePred20 → μ₂.IsSumLePred20 →
  (∀ (l : α) (s : ℤ), s = 1 ∨ s = -1 → 2 * μ₁.normDef_24 (fun ω => lam ω = l ∧ 0 < s * X ω) ≤ μ₁.normDef_24 fun ω => lam ω = l) →
  (∀ (l : β) (s : ℤ), s = 1 ∨ s = -1 → 2 * μ₂.normDef_24 (fun ω => mu ω = l ∧ 0 < s * Y ω) ≤ μ₂.normDef_24 fun ω => mu ω = l) →
  (μ₁.sum_prod_mem_of_mvpoly_poly_lem μ₂).IsPrimeSpectrumMemPred2 W (fun ω => (lam ω.1, mu ω.2, X ω.1 + Y ω.2)) →
  (∀ (s : ℤ) (ρ : ℝ), s = 1 ∨ s = -1 → 0 < ρ →
    μ₁.abelianHeightsDef_846 (fun ω => ρ < ((s * X ω : ℤ) : ℝ)) lam = 0 ∨
    ε * μ₁.abelianHeightsDef_846 (fun ω => ρ < ((s * X ω : ℤ) : ℝ)) lam <
      (μ₁.sum_prod_mem_of_mvpoly_poly_lem μ₂).abelianHeightsDef_846 (fun ω => ρ < ((s * X ω.1 : ℤ) : ℝ)) W) →
  (∀ (s : ℤ) (ρ : ℝ), s = 1 ∨ s = -1 → 0 < ρ →
    μ₂.abelianHeightsDef_846 (fun ω => ρ < ((s * Y ω : ℤ) : ℝ)) mu = 0 ∨
    ε * μ₂.abelianHeightsDef_846 (fun ω => ρ < ((s * Y ω : ℤ) : ℝ)) mu <
      (μ₁.sum_prod_mem_of_mvpoly_poly_lem μ₂).abelianHeightsDef_846 (fun ω => ρ < ((s * Y ω.2 : ℤ) : ℝ)) W) →
  (μ₁.sum_prod_mem_of_mvpoly_poly_lem μ₂).normDef_24 (fun ω => X ω.1 = 0 ∧ Y ω.2 = 0) = 1 ∨ ∃ Δ : ℕ, 1 ≤ Δ ∧
    κ₁ ≤ ((μ₁.sum_prod_mem_of_mvpoly_poly_lem μ₂).IsSumEqPred W).normDef_24 (fun p => (Δ : ℤ) ≤ |Y p.1.2 - Y p.2.2|) ∧
    μ₁.sumDef_6 (fun ω => |(X ω : ℝ)|) + μ₂.sumDef_6 (fun ω => |(Y ω : ℝ)|) ≤ K₁ * Δ

def CoreArithmeticNs48 : Prop := ∀ (s : ℕ) (ε : ℝ), ε ≤ 1 → 1 ≤ ε * s →
  CoreArithmeticNs3818 ε (1 / 2 ^ (16000 * s ^ 2)) (2 ^ (16000 * s ^ 2))

def CoreArithmeticNs2712 : Prop := ∀ (s : ℕ) (η : ℝ), η ≤ 1 → 1 ≤ η * s → ∀ (K : Type) [Field K] [NumberField K] (A B C : Finset K)
  (N : ℕ), A.Nonempty → B.Nonempty → C.Nonempty → (0 : K) ∉ A → (0 : K) ∉ C → #A ≤ N → #B ≤ N → #C ≤ N →
  10 ^ 8 * (s : ℝ) ^ 2 * (finrank ℚ K + 1) * Real.log (2 * finrank ℚ K + 2) ≤ Real.log N →
  (#(A + B) : ℝ) ≤ #A * #B * (N : ℝ) ^ (-η) →
  (CoreArithmeticNs1810.ncard_eq_lem (A ×ˢ B ×ˢ C)).abelianHeightsDef_846 (fun ω => Quotient.mk (artin_galois_le_lem_16 K) ω.2.2) (fun ω => ω.1 * ω.2.2) ≤
    η / 70 * Real.log N

def IsPrimeSpectrumExistsPred4 : Prop := ∀ ε κ κ₁ K₁ : ℝ, 0 < ε → ε ≤ 1 → 0 < κ₁ → 0 < K₁ → CoreArithmeticNs3818 ε κ₁ K₁ →
  ∀ (R₀ : ℕ) (K : Type) [Field K] [NumberField K]
    (P : Finset (HeightOneSpectrum (𝓞 K))) (A B C : Finset K) (σ : MatrixLinearStateNs K), B.Nonempty → C.Nonempty →
    (0 : K) ∉ A → (0 : K) ∉ C → σ.IsAbelianHeightsExistsPred174 P A B C ε κ R₀ →
    ∀ q ∈ σ.IsPrimeSpectrumMemPred P C, ∃ (Δ : ℕ) (m : K → ℤ), σ.IsPrimeSpectrumAbsPrimeSpectrumLePred B C q Δ m K₁ κ₁

def IsPrimeSpectrumLePred6 : Prop := ∀ (t : ℕ) (ε κ : ℝ), 1 ≤ ε * t → 1 ≤ κ * t → IsAbelianHeightsNePred8 ε κ →
  ∀ (R₀ : ℕ) (K : Type) [Field K] [NumberField K]
    (P : Finset (HeightOneSpectrum (𝓞 K))) (A B C : Finset K) (σ : MatrixLinearStateNs K), B.Nonempty → C.Nonempty →
    (0 : K) ∉ C → σ.IsAbelianHeightsExistsPred174 P A B C ε κ R₀ → ∀ q ∈ σ.IsPrimeSpectrumMemPred P C, ∀ (Δ : ℕ) (m : K → ℤ),
      σ.IsPrimeSpectrumAbsPrimeSpectrumLePred B C q Δ m t (1 / t) → 1 / 2 ^ 2 ^ (200 * t ^ 3) ≤ σ.IsPrimeSpectrumLePred B C q Δ R₀

def IsInfPlaceFinPlaceMatrixExistsPred : Prop := ∀ n u R₀ : ℕ, tower 3 (3 * 10 ^ 8 * (n + 1) ^ 2) ≤ u → 1 ≤ R₀ →
  ∀ (K : Type) [Field K] [NumberField K], finrank ℚ K ≤ u → ∀ (A B C : Finset K) (N : ℕ), A.Nonempty → B.Nonempty →
    C.Nonempty → (0 : K) ∉ A → (0 : K) ∉ C → #A ≤ N → #B ≤ N → #C ≤ N →
    2 ^ (u + 2) ^ 3 * (10 * R₀) ^ (10 * (n + 1)) ≤ N →
    (#(A + B) : ℝ) ≤ #A * #B * (N : ℝ) ^ (-(1 / (n + 1) : ℝ)) →
    (#(A * C) : ℝ) ≤ #A * #C * (N : ℝ) ^ (-(1 / (n + 1) : ℝ)) → MatrixLinearNs86 K (1 / u) u R₀

def IsWittSubspaceEqPred1020 : Prop := IsArtinGaloisLePred140 → CoreArithmeticNs48 → CoreArithmeticNs2712 → IsPrimeSpectrumExistsPred4 → IsPrimeSpectrumLePred6 → IsInfPlaceFinPlaceMatrixExistsPred

def IsFinrankLePred4 : Prop := ∀ (r H : ℕ) (K : Type) [Field K] [NumberField K] (U : Finset K),
  finrank ℚ K ≤ r → (∀ x ∈ U, affineHeight x ≤ H) → #U ≤ 2 ^ (10 * (r + 1) ^ 3 * (H + 1))

def IsArtinGaloisLePred152 : Prop := ∀ (e m : ℕ) (K : Type) [Field K] [CharZero K] (U : Fin m → Finset K) (R : ℕ),
  1 ≤ R → (∀ j, R ≤ #(U j)) → (#((Fintype.piFinset U).filter fun u => Exceptional e u) : ℝ) * R ≤
    (2 ^ (e + 2) ^ (m + 2) : ℕ) * #(Fintype.piFinset U)

def IsDiscrFinrankLogLePred6 : Prop := ∀ (r : ℕ) (K : Type) [Field K] [NumberField K] (k : ℕ) (u : Fin k → K) (T : ℝ),
  finrank ℚ K ≤ r → 0 ≤ T → IntermediateField.adjoin ℚ (Set.range u) = ⊤ → (∀ j, affineHeight (u j) ≤ T) →
    Real.log |(discr K : ℝ)| ≤ finrank ℚ K * (4 * r ^ 2 * T + 2 * r ^ 2)

def WittSubspaceNs36 (G : ℕ → ℕ) : Prop := ∀ (r k g : ℕ) (ε : ℝ), 3 * k + 2 ≤ g → r ≤ g → 3 ≤ ε * g →
  ∀ (K : Type) [Field K] [NumberField K], finrank ℚ K ≤ r → ∀ (S : Finset (HeightOneSpectrum (𝓞 K)))
    (s : K) (u : Fin k → K) (T : ℝ), 0 ≤ T → s ≠ 0 → (∀ j, u j ≠ 0 ∧ u j ≠ 1) →
    (∀ q ∉ S, nat_deg_exists_lem q s = 0 ∧ ∀ j, nat_deg_exists_lem q (u j) = 0) → affineHeight s ≤ T → (∀ j, affineHeight (u j) ≤ T) →
    ¬ Exceptional (G g) (fun o : Option (Fin k) => o.elim s u) →
      (∑ q ∈ S, ∑ j, (max 0 (nat_deg_exists_lem q (u j - 1)) : ℝ) * logNorm q) / finrank ℚ K ≤
        ∑ q ∈ S, logNorm q + (4 * r ^ 2 + 1) * T + ε * ∑ j, affineHeight (u j) + (2 * r ^ 2 + 2 * k + G g)

def IsArtinGaloisEqPred1790 : Prop := IsDiscrFinrankLogLePred6 → ∀ G : ℕ → ℕ, IsPrimeSpectrumLogHeightFinrankNeZeroPred G → WittSubspaceNs36 G

def IsFinrankLePred90 (G : ℕ → ℕ) : Prop := ∀ u g : ℕ, 1 ≤ u → g = 2000 * u ^ 5 → g ≤ G g →
  ∀ (K : Type) [Field K] [NumberField K], finrank ℚ K ≤ u → ¬ MatrixLinearNs86 K (1 / u) u (2 ^ (G g + 2) ^ g)

def IsArtinGaloisEqPred1608 : Prop := IsFinrankLePred4 → IsArtinGaloisLePred152 → ∀ G, WittSubspaceNs36 G → IsFinrankLePred90 G

def MatrixLinearStruct2 : Prop := ∀ N₀ : ℕ → ℕ → ℕ, (∀ d n, 1 ≤ N₀ d n) → SumProductWith N₀ →
  ManyFoldWith fun h d n => (2 * N₀ d (h ^ 2 * (n + 1) - 1)) ^ h

def PolynomialRingsNs2322 : Prop := (∀ j x y, x ≤ y → tower j x ≤ tower j y) ∧ (∀ j x, x ≤ tower j x) ∧
  (∀ d n u g : ℕ, u = tower 3 (3 * 10 ^ 8 * (n + 1) ^ 2 + d) → g = 2000 * u ^ 5 →
    2 ^ (u + 2) ^ 3 * (10 * 2 ^ (tower 5 (10 ^ 8 * (g + 1) ^ 3) + 2) ^ g) ^ (10 * (n + 1)) ≤
      tower 9 (10 ^ 9 * (n + 1) ^ 2 + d)) ∧
  ∀ h d n : ℕ, 2 ≤ h → (2 * tower 9 (10 ^ 9 * (h ^ 2 * (n + 1) - 1 + 1) ^ 2 + d)) ^ h ≤
    tower 9 (10 ^ 9 * h ^ 4 * (n + 1) ^ 2 + d + 1)

theorem matrix_linear_prop_lem_2180 (left : IsInfPlaceFinPlaceMatrixExistsPred) (convex_measure_prop_of_prime_lem : PolynomialRingsNs2322) (telescope : MatrixLinearStruct2)
    (none : IsFinrankLePred90 fun g => tower 5 (10 ^ 8 * (g + 1) ^ 3)) : ThreeSets ∧ ManyTerms := by
  obtain ⟨mono, self, three, many⟩ := convex_measure_prop_of_prime_lem
  have sp : ThreeSets := by
    intro d n F _ _ hF A B C N hA hB hC h_step_hyp_23740 h_log_eq_hyp_24 hAN hBN h_det_le_hyp hN
    by_contra h
    push Not at h
    obtain ⟨u, hu⟩ : ∃ u, u = tower 3 (3 * 10 ^ 8 * (n + 1) ^ 2 + d) := ⟨_, rfl⟩
    obtain ⟨g, hg⟩ : ∃ g, g = 2000 * u ^ 5 := ⟨_, rfl⟩
    have hd : 3 * 10 ^ 8 * (n + 1) ^ 2 + d ≤ u := hu ▸ self _ _
    have hn : 0 < (n + 1) ^ 2 := by positivity
    have hG : g ≤ tower 5 (10 ^ 8 * (g + 1) ^ 3) :=
      le_trans (by have := Nat.le_self_pow (n := 3) (by norm_num) (g + 1); omega) (self _ _)
    have hu' : tower 3 (3 * 10 ^ 8 * (n + 1) ^ 2) ≤ u := (mono 3 _ _ (Nat.le_add_right _ d)).trans hu.ge
    exact none u g (by omega) hg hG F (by omega)
      (left n u _ hu' Nat.one_le_two_pow F (by omega) A B C N hA hB hC h_step_hyp_23740 h_log_eq_hyp_24
        hAN hBN h_det_le_hyp ((three d n u g hu hg).trans hN) h.1 h.2)
  refine ⟨sp, fun h d n hh F _ _ hF A hA => (telescope _ (fun d n => ?_) sp h d n hh F hF A hA).trans ?_⟩
  · have hn : 0 < (n + 1) ^ 2 := by positivity
    exact le_trans (by omega) (self 9 (10 ^ 9 * (n + 1) ^ 2 + d))
  · exact mul_le_mul_of_nonneg_right (by exact_mod_cast many h d n hh) (le_max_of_le_left (Nat.cast_nonneg _))

end Corollaries.SumProduct.ExplicitConstantsForm
