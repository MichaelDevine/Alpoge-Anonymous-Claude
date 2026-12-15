import Proofs.AbelianHeights.PolynomialRingsNs264AbelianHeights636
import Proofs.AbelianHeights.WittSubspaceNs436FinrankEqMvpoly
import Proofs.WittSubspace.WittSubspaceNs436WeightedHomogEq

noncomputable section
namespace Arithmetic2.PolynomialRingsNs264.WittSubspaceNs436
open NumberField Height MvPolynomial Module AmpleCotangent

private lemma abelian_heights_le_lem_100 {m n : ℕ} {h R : ℝ} (hm : 0 < m) (hmn : 2 * m ≤ n) (h0 : 0 ≤ h)
    (hb : ((1 : ℕ) / m - 1 / (n + 1) : ℝ) * h ≤ R) : h ≤ n * R := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hn' : (2 * m : ℝ) ≤ n := by exact_mod_cast hmn
  have hn : (0 : ℝ) < n := by linarith
  have hs : 1 / (n : ℝ) ≤ 1 / m - 1 / (n + 1) := by
    rw [div_sub_div _ _ hm'.ne' (by positivity), div_le_div_iff₀ hn (by positivity)]
    nlinarith
  have hR : h / n ≤ R := by
    refine le_trans ?_ hb
    rw [Nat.cast_one, div_eq_mul_one_div h, mul_comm h]
    exact mul_le_mul_of_nonneg_right hs h0
  rw [div_le_iff₀ hn] at hR
  linarith

private lemma core_arithmetic_le_lem_1876 {k F : Type} [Field k] [NumberField k] [Field F] [NumberField F]
    [Algebra k F] {ι σ : Type} [Finite ι] (ρ : ι → MvPolynomial σ k) {ι' σ' : Type} [Finite ι']
    (τ : ι' → MvPolynomial σ' k)
    (c a b e : ℕ) :
    0 ≤ (a : ℝ) * (finrank k F * (AbelianHeightsStateNs.coeffHeight ρ + c * AbelianHeightsStateNs.coeffHeight τ) + finrank ℚ F) +
      b * Real.log |(discr F : ℝ)| + e := by
  have h1 : 0 ≤ AbelianHeightsStateNs.coeffHeight ρ := logHeight_nonneg _
  have h2 : 0 ≤ AbelianHeightsStateNs.coeffHeight τ := logHeight_nonneg _
  have hd : 0 ≤ Real.log |(discr F : ℝ)| :=
    Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F))
  have h3 : 0 ≤ AbelianHeightsStateNs.coeffHeight ρ + c * AbelianHeightsStateNs.coeffHeight τ := by positivity
  positivity

theorem abelian_heights_eq_lem_2816 {combinatoricsGraphDef_72 : Prop} {𝒟 : Set ℕ} {A : ℕ → ℕ} {B C : ℕ → ℕ → ℕ}
    (h : AbelianHeightsStateNs.IsMvpolyPolyLogHeightExistsPred44 combinatoricsGraphDef_72 𝒟 A B C) :
    IsMvpolyPolyFinrankExistsPred98 1 (fun n => n * A n) (fun n d => n * B n d) (fun n d => n * C n d) 𝒟 := by
  intro n r k ι _ _ _ ρ g s hs hι hr hρ hmn F _ _ _ z hD hz hg
  rcases eq_or_ne z 0 with rfl | z0
  · rw [logHeight_zero]
    exact core_arithmetic_le_lem_1876 ρ (fun p : Fin s.N × Fin (r + 1) => s.σ p.1 p.2) 1 _ _ _
  have hb := h n ι (Fin (r + 1)) F ∅ (fun i => map (algebraMap k F) (ρ i)) (wittSubspaceDef_1012 s F) z hD
    (Or.inr rfl) hι (by simpa using hr)
    (fun i => (hρ i).imp fun δ hδ => ⟨hδ.1, hδ.2.map _⟩) (show s.m ≤ n by omega)
    (show s.M + s.m ≤ n by omega) (show 1 ≤ n by omega) (by simp)
    (fun i => by rw [eval_map, ← aeval_def]; exact hz i) (witt_subspace_eq_of_mvpoly_poly_lem_336 s hs z z0 hz hg)
  have hσ : AbelianHeightsStateNs.coeffHeight (wittSubspaceDef_1012 s F).σ =
      finrank k F * AbelianHeightsStateNs.coeffHeight (fun p : Fin s.N × Fin (r + 1) => s.σ p.1 p.2) :=
    finrank_eq_of_mvpoly_poly_lem_4 (fun p : Fin s.N × Fin (r + 1) => s.σ p.1 p.2)
  have hp : AbelianHeightsStateNs.IsMvpolyPolyFinPlaceExistsPred2 (fun _ => ()) (∅ : Set (Fin (r + 1))) z = 0 := by
    simp [AbelianHeightsStateNs.IsMvpolyPolyFinPlaceExistsPred2]
  rw [hp, hσ, finrank_eq_of_mvpoly_poly_lem_4] at hb
  have := abelian_heights_le_lem_100 s.pos (by omega) (logHeight_nonneg z) hb
  convert this using 1
  push_cast
  ring

theorem abelian_heights_eq_lem_662 {combinatoricsGraphDef_72 : Prop} {𝒟 : Set ℕ} {A : ℕ → ℕ} {B C : ℕ → ℕ → ℕ}
    (h : ArtinGaloisNs2842.ConvexMeasureNs48 combinatoricsGraphDef_72 𝒟 A B C) :
    IsMvpolyPolyFinrankExistsPred98 0 (fun n => n * A n) (fun n d => n * B n d) (fun n d => n * C n d) 𝒟 := by
  intro n r k ι _ _ _ ρ g s hs hι hr hρ hmn F _ _ _ z hD hz hg
  rcases eq_or_ne z 0 with rfl | z0
  · rw [logHeight_zero]
    exact core_arithmetic_le_lem_1876 ρ (fun p : Fin s.N × Fin (r + 1) => s.σ p.1 p.2) 0 _ _ _
  have hb := h n ι (Fin (r + 1)) F ∅ (fun i => map (algebraMap k F) (ρ i)) (wittSubspaceDef_1012 s F) z hD
    (Or.inr rfl) hι (by simpa using hr)
    (fun i => (hρ i).imp fun δ hδ => ⟨hδ.1, hδ.2.map _⟩) (show s.m ≤ n by omega)
    (show s.M + s.m ≤ n by omega) (show 1 ≤ n by omega) (witt_subspace_eq_lem_2476 s F) (by simp)
    (fun i => by rw [eval_map, ← aeval_def]; exact hz i) (witt_subspace_eq_of_mvpoly_poly_lem_336 s hs z z0 hz hg)
  have hp : AbelianHeightsStateNs.IsMvpolyPolyFinPlaceExistsPred2 (fun _ => ()) (∅ : Set (Fin (r + 1))) z = 0 := by
    simp [AbelianHeightsStateNs.IsMvpolyPolyFinPlaceExistsPred2]
  rw [hp, finrank_eq_of_mvpoly_poly_lem_4] at hb
  have := abelian_heights_le_lem_100 s.pos (by omega) (logHeight_nonneg z) hb
  convert this using 1
  push_cast
  ring

end Arithmetic2.PolynomialRingsNs264.WittSubspaceNs436
