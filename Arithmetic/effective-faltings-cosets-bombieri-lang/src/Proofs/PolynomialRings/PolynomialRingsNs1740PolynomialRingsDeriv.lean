module
public import Proofs.PolynomialRings.PolynomialRingsNs1740Deriv54
public import Proofs.PolynomialRings.GeneratedCotangentSeriesArtinGaloisEq
public import Proofs.PolynomialRings.GeneratedCotangentPolynomialRingsEqPart5
import Proofs.ArtinGalois.GeneratedCotangentArtinGaloisEq

@[expose] public section

noncomputable section
namespace Corollaries.GeneratedCotangent.PolynomialRingsNs1740
open NumberField MvPolynomial Arithmetic2.V.EffectiveForm

variable {g : ℕ} {k : Type} [Field k] [NumberField k] {θ : k} {r : ℕ} {h_step_hyp_20042 : Type} [Fintype h_step_hyp_20042]
  {ρ : h_step_hyp_20042 → MvPolynomial (Fin (r + 1)) k} {ω : ArtinGaloisHelpersNs4 ρ} {F : Type} [Field F] [Algebra k F]
  {ι T : Type} {x : ι → F} {w : ι → MvPowerSeries T F} {J : MvPolynomial ι ℤ}
  {PolynomialRingsNs1498 : T → ι → MvPolynomial ι ℤ} {m derivDef_20 : ℕ}

theorem polynomial_rings_prop_of_deriv_lem_6 (hD : PolynomialRingsNs1504 g θ ρ ω) (hgm : g ≤ m) (o : Fin (r + 1))
    (wittSubspaceDef_1026 : Fin (r + 1) → ι) (h_step_hyp_11416 : ι) (h_step_hyp_17298 : x h_step_hyp_11416 = algebraMap k F θ)
    (h_step_hyp_10294 : w h_step_hyp_11416 = algebraMap F (MvPowerSeries T F) (x h_step_hyp_11416)) (h_step_hyp_52604 : ∀ t l, Bounded2 derivDef_20 (PolynomialRingsNs1498 t l))
    (h_le_hyp_2874 : ∀ t l, aeval w J * MvPowerSeries.pderiv t (w l) = aeval w (PolynomialRingsNs1498 t l)) (a : Fin ω.g)
    (t : T) : Sized2 w J 1 (2 * m + derivDef_20) (derivSumDef_6 ω o w wittSubspaceDef_1026 a t) := by
  have hr := hD.artin_galois_le_lem_3206
  have hc := hD.artin_galois_exists_lem_762
  have h_step_hyp_40776 : ∀ l, Sized2 w J 0 g (aeval (fun l ↦ w (wittSubspaceDef_1026 l)) (ω.c a o l)) := by
    intro l
    obtain ⟨q, hq, hs⟩ := hc a o l
    set y : Option (Fin (r + 1)) → MvPowerSeries T F := fun o' ↦ o'.elim (w h_step_hyp_11416) (w ∘ wittSubspaceDef_1026)
    have hy : y none = algebraMap k (MvPowerSeries T F) θ := by
      simp only [y, Option.elim_none, h_step_hyp_10294, h_step_hyp_17298, ← IsScalarTower.algebraMap_apply]
    have hspec := polynomial_rings_eq_of_mvpoly_poly_lem_426 (L := MvPowerSeries T F) θ q y hy
    rw [hs] at hspec
    have h_step_hyp_22220 : aeval y q = aeval w (rename (fun o' ↦ o'.elim h_step_hyp_11416 wittSubspaceDef_1026) q) := by
      rw [aeval_rename]
      exact congrArg (fun z ↦ aeval z q) (funext fun o' ↦ by cases o' <;> rfl)
    have h_step_hyp_43344 : aeval (fun l ↦ w (wittSubspaceDef_1026 l)) (ω.c a o l) =
        aeval w (rename (fun o' ↦ o'.elim h_step_hyp_11416 wittSubspaceDef_1026) q) := by
      rw [← h_step_hyp_22220]
      simp only [MvPolynomial.aeval_def, algebraMap_int_eq] at hspec ⊢
      rw [RingHom.ext_int (algebraMap ℤ (MvPowerSeries T F)) (Int.castRingHom _)]
      exact hspec.symm
    rw [h_step_hyp_43344]
    exact polynomial_rings_prop_of_mvpoly_poly_lem_706 (Bounded2.rename _ hq)
  have h_abs_hyp_36 : ∀ l ∈ (Finset.univ : Finset (Fin (r + 1))), Sized2 w J 1 (g + derivDef_20)
      (aeval (fun l ↦ w (wittSubspaceDef_1026 l)) (ω.c a o l) * MvPowerSeries.pderiv t (w (wittSubspaceDef_1026 l))) := by
    intro l _
    simpa using (h_step_hyp_40776 l).mul (deriv_prop_lem_54 h_step_hyp_52604 h_le_hyp_2874 t (wittSubspaceDef_1026 l))
  have hsum := Sized2.core_arithmetic_prop_lem_8 Finset.univ h_abs_hyp_36
  rw [Finset.card_univ, Fintype.card_fin] at hsum
  exact hsum.mono (by omega)

theorem polynomial_rings_prop_of_deriv_lem_12 (hD : PolynomialRingsNs1504 g θ ρ ω) (hgm : g ≤ m) (o : Fin (r + 1))
    (wittSubspaceDef_1026 : Fin (r + 1) → ι) (h_step_hyp_11416 : ι) (h_step_hyp_17298 : x h_step_hyp_11416 = algebraMap k F θ)
    (h_step_hyp_10294 : w h_step_hyp_11416 = algebraMap F (MvPowerSeries T F) (x h_step_hyp_11416)) (h_step_hyp_52604 : ∀ t l, Bounded2 derivDef_20 (PolynomialRingsNs1498 t l))
    (h_le_hyp_2874 : ∀ t l, aeval w J * MvPowerSeries.pderiv t (w l) = aeval w (PolynomialRingsNs1498 t l)) {n : ℕ}
    (ν : Fin n ≃ T) (I : Fin n → Fin ω.g) :
    Sized2 w J n (n * (2 * m + derivDef_20 + n)) (matrixDetDef_6 ω o w wittSubspaceDef_1026 ν I) := by
  have h := Sized2.det (M := Matrix.of fun i j ↦ derivSumDef_6 ω o w wittSubspaceDef_1026 (I i) (ν j))
    (fun i j ↦ polynomial_rings_prop_of_deriv_lem_6 hD hgm o wittSubspaceDef_1026 h_step_hyp_11416 h_step_hyp_17298 h_step_hyp_10294 h_step_hyp_52604 h_le_hyp_2874 (I i) (ν j))
  simpa [matrixDetDef_6, Fintype.card_fin] using h

end Corollaries.GeneratedCotangent.PolynomialRingsNs1740
