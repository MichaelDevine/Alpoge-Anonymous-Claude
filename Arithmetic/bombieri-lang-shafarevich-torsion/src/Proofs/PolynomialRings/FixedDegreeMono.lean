import Proofs.PolynomialRings.FixedDegreePolynomialRingsPred28

noncomputable section
namespace Arithmetic2.FixedDegree
open MvPolynomial Arithmetic2.V Arithmetic2.V.WittSubspaceNs66 Arithmetic2.V.EffectiveForm PolynomialRingsValuesNs4

namespace PolynomialRingsNs1042

variable {σ : Type}

private lemma mono (hL : CombinatoricsGraphNs518) {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g')
    (hP : Bounded2 g P) : Bounded2 g' P :=
  (hL σ σ g g' P P).1 h hP

private lemma mvpoly_poly_eq_lem_636 (hL : CombinatoricsGraphNs518) (i : σ) : Bounded2 1 (X i : MvPolynomial σ ℤ) :=
  (hL σ σ 0 0 0 0).2.2.1 i

private lemma mvpoly_poly_eq_lem_1932 (hL : CombinatoricsGraphNs518) (g : ℕ) : Bounded2 g (0 : MvPolynomial σ ℤ) :=
  (hL σ σ g 0 0 0).2.1

private lemma mvpoly_poly_eq_lem_2136 (hL : CombinatoricsGraphNs518) (g : ℕ) : Bounded2 g (1 : MvPolynomial σ ℤ) := by
  have h := (hL σ σ g 0 0 0).2.2.2.1 1 (by simpa using Nat.one_le_two_pow)
  simpa using h

private lemma mvpoly_poly_prop_lem_150 (hL : CombinatoricsGraphNs518) (i : σ) (k : ℕ) :
    Bounded2 k ((X i : MvPolynomial σ ℤ) ^ k) := by
  simpa using (hL σ σ 1 0 (X i) 0).2.2.2.2.2.2.2.1 (mvpoly_poly_eq_lem_636 hL i) k

private lemma mvpoly_poly_prop_lem_224 (hL : CombinatoricsGraphNs518) (i i' : σ) (k : ℕ) :
    Bounded2 (1 + k) ((X i : MvPolynomial σ ℤ) * X i' ^ k) :=
  (hL σ σ 1 k (X i) (X i' ^ k)).2.2.2.2.2.2.1 (mvpoly_poly_eq_lem_636 hL i) (mvpoly_poly_prop_lem_150 hL i' k)

end PolynomialRingsNs1042

open PolynomialRingsNs1042 in
theorem polynomial_rings_eq_lem_4006 : PolynomialRingsNs1042 := by
  intro hL s r D W T θ e t g φ _ _ P 𝓛 h
  obtain ⟨hN, -, hg⟩ := h
  have hW : ∀ f l, ((P.shape f).e l).natAbs ≤ g := fun f l =>
    ((hN.2.2.2.1 f).1 l).trans (by omega)
  have h4 : g + 2 ≤ (g + 2) ^ 4 := Nat.le_self_pow (by norm_num) _
  have hX : ∀ i, Bounded2 ((g + 2) ^ 4) (X i : Poly 𝓛.γ s r φ) := fun i =>
    mono hL (by omega) (mvpoly_poly_eq_lem_636 hL i)
  have h0 : Bounded2 ((g + 2) ^ 4) (0 : Poly 𝓛.γ s r φ) := mvpoly_poly_eq_lem_1932 hL _
  refine ⟨fun l => hX _, fun l k => hX _, fun a => hX _, fun a => ?_, fun j f q => ?_,
    fun j f i => ?_, fun f l => ?_, fun f l => ?_, fun f => ?_⟩
  · unfold size
    split_ifs
    · exact hX _
    · exact mvpoly_poly_eq_lem_2136 hL _
  · unfold IsPolynomialRingsLePred192
    split_ifs
    · exact hX _
    · exact h0
  · unfold polynomialRingsDef_106
    split_ifs
    · exact hX _
    · exact h0
  · unfold polynomialRingsDef_626 artinGaloisDef_50 deriv_norm_eventually_lem
    have := hW f l
    exact mono hL (by omega) (mvpoly_poly_prop_lem_224 hL _ _ _)
  · unfold matrixDef_754 deriv_norm_eventually_lem
    have := hW f l
    exact mono hL (by split_ifs <;> omega) (mvpoly_poly_prop_lem_150 hL _ _)
  · unfold IsPolynomialRingsLePred48 artinGaloisDef_50
    exact mono hL (by split_ifs <;> omega) (mvpoly_poly_prop_lem_150 hL _ _)

end Arithmetic2.FixedDegree
