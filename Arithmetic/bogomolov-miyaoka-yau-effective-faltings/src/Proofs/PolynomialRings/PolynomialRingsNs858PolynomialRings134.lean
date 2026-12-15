module
public import Proofs.PolynomialRings.PolynomialRingsNs858PolynomialRings126

@[expose] public section

noncomputable section
namespace Arithmetic2.PolynomialRingsNs858
open AbcStatement NumberField Height MvPolynomial Module Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.V.MatrixLinearNs768 Arithmetic2.V.MatrixLinearNs768.HeightTransfer
open Arithmetic2.PolynomialRingsNs264

theorem polynomial_rings_prop_lem_134 {K : Type} [Field K] [CharZero K] {R R' : Subalgebra ℚ K} (hle : R ≤ R') {x : K}
    (hx : IsIntegral R x) : IsIntegral R' x := by
  let : Algebra R R' := (Subalgebra.inclusion hle : R →+* R').toAlgebra
  have : IsScalarTower R R' K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact hx.tower_top

theorem polynomial_rings_mem_lem_240 {K : Type} [Field K] [CharZero K] (R : Subalgebra ℚ K)
    (D : Derivation ℚ K K) (S : Set K) (hS : ∀ s ∈ S, IsIntegral R s ∧ IsIntegral R (D s)) :
    ∀ r ∈ Algebra.adjoin ℚ S, IsIntegral R r ∧ IsIntegral R (D r) := by
  intro r hr
  induction hr using Algebra.adjoin_induction with
  | mem x hx => exact hS x hx
  | algebraMap q =>
    refine ⟨?_, by rw [D.map_algebraMap]; exact isIntegral_zero⟩
    rw [IsScalarTower.algebraMap_apply ℚ R K]
    exact isIntegral_algebraMap
  | add x y _ _ hx hy => exact ⟨hx.1.add hy.1, by rw [map_add]; exact hx.2.add hy.2⟩
  | mul x y _ _ hx hy =>
    refine ⟨hx.1.mul hy.1, ?_⟩
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact (hx.1.mul hy.2).add (hy.1.mul hx.2)

theorem PolynomialRingsNs2212.polynomial_rings_prop_lem_1198 {E : ArtinGaloisNs758} {O : ValuationSubring E.K} {L : Set E.K} {g : ℕ} {ι : Type} {ξ : ι → E.K}
    {R : Subalgebra ℚ E.K} (h : PolynomialRingsNs2212 E O L g ξ R) (S : Set E.K) (hS : S.Finite) (hO : ∀ s ∈ S, s ∈ O)
    (hD : ∀ D : Derivation ℚ E.K E.K, (∀ j, ∃ c : ℚ, D (ξ j) = c • ξ j) → ∀ s ∈ S,
      IsIntegral (R ⊔ Algebra.adjoin ℚ S : Subalgebra ℚ E.K) (D s)) :
    PolynomialRingsNs2212 E O L g ξ (R ⊔ Algebra.adjoin ℚ S) := by
  obtain ⟨hfg, h_step_hyp_18912, hL, diff_deriv_eq_lem_12⟩ := h
  set R' : Subalgebra ℚ E.K := R ⊔ Algebra.adjoin ℚ S
  have hle : R ≤ R' := le_sup_left
  let A : Subalgebra ℚ E.K :=
    { O.toSubring with algebraMap_mem' := fun q => h_step_hyp_18912 _ (R.algebraMap_mem q) }
  have hRA : R' ≤ A := sup_le (fun r hr => h_step_hyp_18912 r hr) (Algebra.adjoin_le fun s hs => hO s hs)
  refine ⟨hfg.sup ?_, fun r hr => hRA hr, fun s hs hg h_eq_hyp_2826 => hle (hL s hs hg h_eq_hyp_2826), fun D h_ne_zero_hyp_490 => ⟨?_, ?_⟩⟩
  · simpa using Subalgebra.fg_adjoin_finset (R := ℚ) hS.toFinset
  · have hadj : R' = Algebra.adjoin ℚ ((R : Set E.K) ∪ S) := by
      rw [Algebra.adjoin_union, Algebra.adjoin_eq]
    intro r hr
    rw [hadj] at hr
    refine (polynomial_rings_mem_lem_240 R' D _ ?_ r hr).2
    rintro s (hs | hs)
    · exact ⟨isIntegral_algebraMap (x := (⟨s, hle hs⟩ : R')),
        polynomial_rings_prop_lem_134 hle ((diff_deriv_eq_lem_12 D h_ne_zero_hyp_490).1 s hs)⟩
    · exact ⟨isIntegral_algebraMap (x := (⟨s, le_sup_right (a := R) (Algebra.subset_adjoin hs)⟩ : R')),
        hD D h_ne_zero_hyp_490 s hs⟩
  · exact fun s hs hg => polynomial_rings_prop_lem_134 (K := E.K) hle ((diff_deriv_eq_lem_12 D h_ne_zero_hyp_490).2 s hs hg)

end Arithmetic2.PolynomialRingsNs858
