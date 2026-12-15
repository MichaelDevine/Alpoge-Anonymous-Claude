module
public import Proofs.SchemesCurves.CompleteVarietiesSchemesCurves680
public import Proofs.ArtinGalois.EffectiveFormArtinGaloisNs758

@[expose] public section

noncomputable section
namespace Arithmetic2.CompleteVarieties.SchemesCurvesNs950
open Arithmetic2.CompleteVarieties Arithmetic2.V.EffectiveForm

private lemma mvpoly_poly_le_lem_296 {σ : Type} {P : MvPolynomial σ ℤ} {g g' : ℕ} (h : g ≤ g')
    (hP : Bounded2 g P) :
    Bounded2 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

private lemma artin_galois_prop_lem_278 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : AlgOfSize g y x) : AlgOfSize g' y x := by
  obtain ⟨H, hH, hb, hz⟩ := hx
  exact ⟨H, hH, mvpoly_poly_le_lem_296 h hb, hz⟩

private lemma abs_le_lem_1902 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (b r : ℕ) : b ≤ G^[r] b := by
  induction r with
  | zero => exact le_rfl
  | succ r ih =>
    rw [Function.iterate_succ_apply']
    have h1 : G^[r] b + 2 ≤ (G^[r] b + 2) ^ (G^[r] b + 2) := Nat.le_self_pow (by omega) _
    have h2 := hG.2 (G^[r] b)
    omega

theorem polynomial_rings_prop_lem_934 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (hL : PolynomialRingsNs10.CoreArithmeticNs134 G) {K : Type} [Field K]
    [CharZero K] {n b : ℕ} {τ : Fin n → K} (hτ : AlgebraicIndependent ℚ τ) (hn : n ≤ b)
    (d : Fin n → Derivation ℚ K K)
    (hd : ∀ l j, AlgOfSize b τ (d l (τ j))) {h : K} (hh : AlgOfSize b τ h) (L : List (Fin n)) :
    AlgOfSize (G^[L.length] b) τ (schemesCurvesDef_680 d L h) := by
  induction L with
  | nil => exact hh
  | cons l L ih =>
    rw [List.length_cons, Function.iterate_succ_apply']
    have hb : b ≤ G^[L.length] b := abs_le_lem_1902 hG b L.length
    let E : ArtinGaloisNs758 := { K := K, τ := Fin n, y := τ, indep := hτ }
    have sumDef_588 : E.ConvexMeasureNs1988 (G^[L.length] b) (fun j => d l (E.y j)) :=
      ⟨by simpa [E] using hn.trans hb, by simpa [E] using hn.trans hb,
        fun j => artin_galois_prop_lem_278 hb (hd l j)⟩
    exact hL.2.2.2.2.2.2.2.1 E (G^[L.length] b) (d l) (schemesCurvesDef_680 d L h) sumDef_588 ih

end Arithmetic2.CompleteVarieties.SchemesCurvesNs950
