module
public import Proofs.AbelianHeights.CompleteVarietiesWittSubspaceNs188

@[expose] public section

noncomputable section
namespace Arithmetic2.CompleteVarieties.CoreArithmeticNs3132
open AbcStatement NumberField Height Module Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.V.MatrixLinearNs768 Arithmetic2.V.MatrixLinearNs768.HeightTransfer Arithmetic2.V.SchemeSetting SchemesCurvesPointsNs
open MvPolynomial

variable {k : Type} [Field k] [NumberField k] {V : SchemesCurvesPointsNs k} {q s : ℕ}

private theorem mvpoly_poly_le_lem_296 {σ : Type} {g g' : ℕ} {Q : MvPolynomial σ ℤ} (h : g ≤ g')
    (hQ : Bounded2 g Q) : Bounded2 g' Q :=
  ⟨hQ.1.trans h, hQ.2.trans (Nat.pow_le_pow_right two_pos h)⟩

private theorem artin_galois_prop_lem_278 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ}
    (h : g ≤ g') (hx : AlgOfSize g y x) : AlgOfSize g' y x := by
  obtain ⟨H, hH, hb, hz⟩ := hx
  exact ⟨H, hH, mvpoly_poly_le_lem_296 h hb, hz⟩

private theorem polynomial_rings_prop_lem_778 {τ K : Type} [CommRing K] (y : τ → K) {g : ℕ} (hg : 1 ≤ g) :
    AlgOfSize g y (1 : K) := by
  classical
  have coeff_ne_zero_of_val_lem : (Finsupp.single none 1 : Option τ →₀ ℕ) ≠ 0 :=
    Finsupp.single_ne_zero.mpr one_ne_zero
  have hs : (X none - 1 : MvPolynomial (Option τ) ℤ).support ⊆ {Finsupp.single none 1, 0} := by
    refine (support_sub _ _ _).trans ?_
    rw [support_X, support_one]
    intro a ha
    simp only [Finset.mem_union, Finset.mem_singleton] at ha
    simp only [Finset.mem_insert, Finset.mem_singleton]
    exact ha
  have hc1 : (X none - 1 : MvPolynomial (Option τ) ℤ).coeff (Finsupp.single none 1) = 1 := by
    rw [coeff_sub, coeff_X_same, coeff_one, ite_eq_right coeff_ne_zero_of_val_lem.symm, sub_zero]
  have hc0 : (X none - 1 : MvPolynomial (Option τ) ℤ).coeff 0 = -1 := by
    rw [coeff_sub, coeff_zero_X, coeff_one, ite_eq_left rfl, zero_sub]
  refine ⟨X none - 1, fun h => by simp [h] at hc1, ⟨?_, ?_⟩, by simp⟩
  · refine (totalDegree_sub _ _).trans ?_
    rw [totalDegree_X, totalDegree_one]
    omega
  · rw [Finset.sum_subset hs fun a _ ha => by rw [notMem_support_iff.mp ha]; rfl,
      Finset.sum_pair coeff_ne_zero_of_val_lem, hc1, hc0]
    calc (1 : ℤ).natAbs + (-1 : ℤ).natAbs = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ g := Nat.pow_le_pow_right two_pos hg

private theorem mvpoly_poly_eq_lem_34 {σ : Type} (g : ℕ) : Bounded2 g (1 : MvPolynomial σ ℤ) := by
  refine ⟨by simp, ?_⟩
  rw [support_one]
  simpa using Nat.one_le_two_pow

def artinGaloisDef_544 (𝒜 : V.MatrixLinearNs52 q s) (deriv_sum_eq_of_coeff_lem : Basis (Fin V.dim) V.K (Derivation ℚ V.K V.K)) : Pair where
  K := V.K
  M := s
  x := Fin.cons 1 (𝒜.t 0)
  x_zero := rfl
  x_ne := Fin.cases one_ne_zero (𝒜.ne_zero 0)
  adjoin_x := by
    refine eq_top_iff.2 (le_trans (le_of_eq 𝒜.schemes_curves_ne_zero_lem_170.symm) (IntermediateField.adjoin.mono _ _ _ ?_))
    rintro _ ⟨j, rfl⟩
    exact ⟨j.succ, rfl⟩
  n := V.dim
  deriv_sum_eq_of_coeff_lem := deriv_sum_eq_of_coeff_lem
  r := 1
  g := fun _ => 1
  deg := fun _ => 0
  homogeneous := fun _ => MvPolynomial.isHomogeneous_one _ _
  proper := ⟨0, by simp⟩

def artinGaloisDef_470 (𝒜 : V.MatrixLinearNs52 q s) : Fin V.dim → Fin (s + 1) := fun i => (𝒜.base i).succ

theorem artin_galois_eq_lem_2252 (𝒜 : V.MatrixLinearNs52 q s) (deriv_sum_eq_of_coeff_lem : Basis (Fin V.dim) V.K (Derivation ℚ V.K V.K)) :
    (artinGaloisDef_544 𝒜 deriv_sum_eq_of_coeff_lem).x ∘ artinGaloisDef_470 𝒜 = 𝒜.τ := by
  funext i
  rfl

theorem artin_galois_prop_lem_1386 {𝒜 : V.MatrixLinearNs52 q s} {g g' : ℕ} (h : 𝒜.PolynomialRingsNs10 g) (hg : g + 1 ≤ g')
    (deriv_sum_eq_of_coeff_lem : Basis (Fin V.dim) V.K (Derivation ℚ V.K V.K)) : IsWittSubspaceLePred70 g' (artinGaloisDef_544 𝒜 deriv_sum_eq_of_coeff_lem) (artinGaloisDef_470 𝒜) := by
  obtain ⟨hqs, ht⟩ := h
  refine ⟨?_, 𝒜.independent, fun b => ?_, fun _ => mvpoly_poly_eq_lem_34 g'⟩
  · change s + 1 ≤ g'
    omega
  · change AlgOfSize g' 𝒜.τ ((Fin.cons 1 (𝒜.t 0) : Fin (s + 1) → V.K) b)
    refine Fin.cases ?_ (fun j => ?_) b
    · exact polynomial_rings_prop_lem_778 _ (by omega)
    · exact artin_galois_prop_lem_278 (by omega) (ht 0 j)

theorem artin_galois_prop_lem_1360 (𝒜 : V.MatrixLinearNs52 q s) (deriv_sum_eq_of_coeff_lem : Basis (Fin V.dim) V.K (Derivation ℚ V.K V.K))
    (diff_deriv_eq_lem_12 : ∀ a b, deriv_sum_eq_of_coeff_lem b (𝒜.τ a) = if a = b then 1 else 0) : CoreArithmeticNs3310.IsWittSubspaceEqPred632 (artinGaloisDef_544 𝒜 deriv_sum_eq_of_coeff_lem) (artinGaloisDef_470 𝒜) := by
  intro i j
  exact diff_deriv_eq_lem_12 i j

end Arithmetic2.CompleteVarieties.CoreArithmeticNs3132
