module
public import Proofs.SchemesCurves.PolynomialRingsNs1904MvpolyPolyIdeal

@[expose] public section

noncomputable section
namespace Arithmetic2.AbelianHeights.PolynomialRingsNs1904
open MvPolynomial Arithmetic2.V.EffectiveForm Arithmetic2.ArtinGaloisNs1256 Fintype
open scoped Nat

variable {g M : ℕ}

private theorem witt_subspace_eq_lem_3556 {d e : ℕ} {x : WittSubspaceStruct322 g} (hd : WittSubspaceNs854 d x)
    (he : WittSubspaceNs854 e x) (hx : x ≠ 0) : d = e := by
  by_contra hde
  have hs : ∀ k ∈ ({d, e} : Finset ℕ), WittSubspaceNs854 k (if k = d then x else -x) := by
    intro k hk
    rcases Finset.mem_insert.1 hk with rfl | hk
    · simpa using hd
    · rw [Finset.mem_singleton.1 hk]
      have h := he.witt_subspace_prop_lem (-1)
      simpa [Ne.symm hde] using h
  have hsum : ∑ k ∈ ({d, e} : Finset ℕ), (if k = d then x else -x) = 0 := by
    simp [Finset.sum_pair hde, Ne.symm hde]
  have h := WittSubspaceNs854.witt_subspace_eq_zero_of_sum_lem hs hsum d (Finset.mem_insert_self _ _)
  simp only [↓reduceIte] at h
  exact hx h

private theorem witt_subspace_le_lem_470 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (s : ℕ) : 1 ≤ G^[2] s ∧ s ≤ G^[2] s := by
  have hle : ∀ b, b + 2 ≤ G b := fun b => (Nat.le_self_pow (by omega) (b + 2)).trans (hG.2 b)
  simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, Function.id_def]
  constructor <;> linarith [hle s, hle (G s)]

private theorem mvpoly_poly_inj_le_lem_8 {σ : Type} {b : ℕ} (hb : 1 ≤ b) (i : σ) : Bounded2 b (X i : MvPolynomial σ ℤ) := by
  classical
  refine ⟨by rw [totalDegree_X]; exact hb, ?_⟩
  rw [support_X, Finset.sum_singleton, coeff_X]
  simpa using Nat.one_le_two_pow

private theorem mvpoly_poly_le_lem_90 {σ : Type} (b : ℕ) : Bounded2 b (0 : MvPolynomial σ ℤ) :=
  ⟨by rw [totalDegree_zero]; exact Nat.zero_le _, by simp⟩

private theorem mvpoly_poly_weighted_homog_eq_zero_lem_4 {P : PolynomialRingsNs1208 g M} {d n : ℕ} (hn : 0 < n) {F : combinatoricsGraphDef_64 g}
    (hF : WittSubspaceNs1122 d F) {y : P.η} (hy : P.gen y = n * algebraMap (combinatoricsGraphDef_64 g) (WittSubspaceStruct322 g) F) :
    ∃ W : MvPolynomial P.WittSubspaceNs16 ℤ, W.IsWeightedHomogeneous P.mvpolyPolyIdealDef d ∧ (W = 0 ∨ W = X (Sum.inr y)) ∧
      aeval P.wittSubspaceDef_824 W = n * algebraMap (combinatoricsGraphDef_64 g) (WittSubspaceStruct322 g) F := by
  by_cases h0 : algebraMap (combinatoricsGraphDef_64 g) (WittSubspaceStruct322 g) F = 0
  · exact ⟨0, isWeightedHomogeneous_zero _ _ _, Or.inl rfl, by rw [map_zero, h0, mul_zero]⟩
  · have hn' : (n : WittSubspaceStruct322 g) ≠ 0 := by
      rw [← map_natCast (algebraMap ℚ (WittSubspaceStruct322 g))]
      exact (map_ne_zero _).2 (Nat.cast_ne_zero.2 hn.ne')
    have coeff_ne_zero_of_val_lem : P.gen y ≠ 0 := by
      rw [hy]
      exact mul_ne_zero hn' h0
    have hfr : WittSubspaceNs854 d (P.gen y) := by
      rw [hy]
      exact_mod_cast (witt_subspace_prop_lem_36 hF).witt_subspace_prop_lem n
    have hwt : P.wt y = d := witt_subspace_eq_lem_3556 (P.prop_fld_2058 y) hfr coeff_ne_zero_of_val_lem
    refine ⟨X (Sum.inr y), ?_, Or.inr rfl, by rw [aeval_X]; exact hy⟩
    have h := isWeightedHomogeneous_X ℤ P.mvpolyPolyIdealDef (Sum.inr y : P.WittSubspaceNs16)
    rwa [show P.mvpolyPolyIdealDef (Sum.inr y) = d from hwt] at h

theorem mvpoly_poly_weighted_homog_prop_lem_12 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (hT : IsWittSubspaceEqPred448 G) {P : PolynomialRingsNs1208 g M} {s : ℕ}
    (hP : PolynomialRingsNs894 P s) (h_step_hyp_58940 : IsWittSubspaceExistsPred62 g M) :
    ∃ c : ℕ, 0 < c ∧ c ≤ G^[2] s ∧ ∃ W : Frame g M → MvPolynomial P.WittSubspaceNs16 ℤ,
      (∀ f, (W f).IsWeightedHomogeneous P.mvpolyPolyIdealDef (abelianHeightsDef_282 g) ∧ Bounded2 (G^[2] s) (W f)) ∧
      (∀ f, aeval P.wittSubspaceDef_824 (W f) = c * algebraMap (combinatoricsGraphDef_64 g) (WittSubspaceStruct322 g) (combinatoricsGraphDef_520 M f)) ∧
      ∃ D : (Fin g → CoreArithmeticNs3768 g M) → MvPolynomial P.WittSubspaceNs16 ℤ,
        (∀ E, (D E).IsWeightedHomogeneous P.mvpolyPolyIdealDef (g + 2) ∧ Bounded2 (G^[2] s) (D E)) ∧
        ∀ E, aeval P.wittSubspaceDef_824 (D E) = c * algebraMap (combinatoricsGraphDef_64 g) (WittSubspaceStruct322 g) (matrixDetDef_70 M E) := by
  obtain ⟨n, hn, hns, hf, hE⟩ := hP.forms
  choose core_arithmetic_prop_lem_288 hyf using hf
  choose norm_le_lem_508 h_submodule_mem_hyp_62 using hE
  choose W hW using fun f => mvpoly_poly_weighted_homog_eq_zero_lem_4 hn (witt_subspace_eq_lem_2404 M f) (hyf f)
  choose D hD using fun E => mvpoly_poly_weighted_homog_eq_zero_lem_4 hn (matrix_linear_prop_lem_2076 M E) (h_submodule_mem_hyp_62 E)
  obtain ⟨h1, hs⟩ := witt_subspace_le_lem_470 hG s
  have hb : ∀ (V : MvPolynomial P.WittSubspaceNs16 ℤ) (y : P.η), (V = 0 ∨ V = X (Sum.inr y)) → Bounded2 (G^[2] s) V := by
    rintro V y (rfl | rfl)
    · exact mvpoly_poly_le_lem_90 _
    · exact mvpoly_poly_inj_le_lem_8 h1 _
  exact ⟨n, hn, hns.trans hs, W, fun f => ⟨(hW f).1, hb _ _ (hW f).2.1⟩, fun f => (hW f).2.2,
    D, fun E => ⟨(hD E).1, hb _ _ (hD E).2.1⟩, fun E => (hD E).2.2⟩

end Arithmetic2.AbelianHeights.PolynomialRingsNs1904
