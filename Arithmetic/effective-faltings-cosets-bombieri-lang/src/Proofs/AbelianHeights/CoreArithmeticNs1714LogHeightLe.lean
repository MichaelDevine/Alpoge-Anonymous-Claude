module
public import Proofs.MatrixLinear.CoreArithmeticNs1714ValPolynomialRingsEq
public import Proofs.CoreArithmetic.EffectiveFormWittSubspaceLe

@[expose] public section

noncomputable section
namespace Arithmetic2.Variants.PolynomialRingsNs966.CoreArithmeticNs1714
open AbcStatement NumberField MvPolynomial Module Matrix Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.V.EffectiveForm.Field Arithmetic2.V.MatrixLinearNs768

theorem log_height_le_lem_88 {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

theorem witt_subspace_prop_of_mvpoly_poly_lem_190 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : Bounded2 g P) (hg : g ≤ g') :
    Bounded2 g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩

theorem abelian_heights_prop_lem_178 {σ F : Type} [CommRing F] {e e' : ℕ} {t : σ → F} (h : Exceptional e t) (he : e ≤ e') :
    Exceptional e' t := by
  obtain ⟨H, h0, hb, hz⟩ := h
  exact ⟨H, h0, witt_subspace_prop_of_mvpoly_poly_lem_190 hb he, hz⟩

theorem artin_galois_prop_lem_3028 {τ K : Type} [CommRing K] {g g' : ℕ} {y : τ → K} {x : K} (h : AlgOfSize g y x)
    (hg : g ≤ g') : AlgOfSize g' y x :=
  abelian_heights_prop_lem_178 h hg

theorem abelian_heights_prop_lem_492 {σ F : Type} [Field F] [NumberField F] {e e' : ℕ} {r r' : ℝ} {t : σ → F}
    (h : IsMvpolyPolyExistsPred246 e r t) (he : e ≤ e') (hr : r ≤ r') : IsMvpolyPolyExistsPred246 e' r' t := by
  obtain ⟨H, h0, hd, hc, hz⟩ := h
  exact ⟨H, h0, hd.trans he, fun α => (hc α).trans hr, hz⟩

theorem artin_galois_prop_of_mvpoly_poly_lem_104 {τ K : Type} [Field K] {g g' : ℕ} {y : τ → K} {S : Finset K} (h : FewOptimal g y S) (hg : g ≤ g') :
    FewOptimal g' y S :=
  ⟨h.1.trans hg, fun x hx => artin_galois_prop_lem_3028 (h.2 x hx) hg⟩

theorem polynomial_rings_prop_lem_1960 {τ K F : Type} [Field K] [Field F] {e e' : ℕ} {y : τ → K} {z : CoreArithmeticNs62 K F}
    (h : IsWittSubspaceMemPred14 e y z) (he : e' ≤ e) : IsWittSubspaceMemPred14 e' y z :=
  fun f hf => h f (artin_galois_prop_lem_3028 hf he)

namespace ComplexAnalyticNs64
variable (X : ComplexAnalyticNs64)

theorem polynomial_rings_le_lem_1326 {g g' : ℕ} (h : X.PolynomialRingsNs10 g) (hg : g ≤ g') : X.PolynomialRingsNs10 g' :=
  ⟨h.indep, h.base, h.top, h.card_le.trans hg,
    ⟨fun j => artin_galois_prop_lem_3028 (h.size.1 j) hg, fun l => artin_galois_prop_lem_3028 (h.size.2.1 l) hg,
      fun i => artin_galois_prop_lem_3028 (h.size.2.2 i) hg⟩⟩

theorem abelian_heights_le_lem_174 {N : ℕ} {J : ℝ} (h : X.ArtinGaloisNs60 N J) : 0 ≤ J :=
  (Nat.cast_nonneg N).trans h.1

theorem abelian_heights_prop_lem_436 {g g' : ℕ} {J : ℝ} (h : X.IsWittSubspaceLePred144 g J) (hg : g ≤ g') (matrix_eq_zero_lem_168 : 0 ≤ J) : X.IsWittSubspaceLePred144 g' J := by
  have hm : (g : ℝ) * J ≤ g' * J := mul_le_mul_of_nonneg_right (by exact_mod_cast hg) matrix_eq_zero_lem_168
  exact ⟨fun l => (h.1 l).trans hm, fun i => (h.2 i).trans hm⟩

theorem polynomial_rings_prop_of_mvpoly_poly_lem_168 {N N' : ℕ} {J : ℝ} (h : X.ArtinGaloisNs60 N J) (hN : N' ≤ N) : X.ArtinGaloisNs60 N' J := by
  refine ⟨(Nat.cast_le.mpr hN).trans h.1, fun k => le_trans ?_ (h.2 k)⟩
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hN) (log_height_le_lem_88 _)

theorem matrix_linear_prop_lem_1478 {g g' e e' : ℕ} {J : ℝ} (h : X.SchemesCurvesNs180 g e J) (hg : g ≤ g') (he : e' ≤ e) :
    X.SchemesCurvesNs180 g' e' J :=
  ⟨polynomial_rings_le_lem_1326 X h.1 hg, abelian_heights_prop_lem_436 X h.2.1 hg (abelian_heights_le_lem_174 X h.2.2.1), polynomial_rings_prop_of_mvpoly_poly_lem_168 X h.2.2.1 he,
    polynomial_rings_prop_lem_1960 h.2.2.2 he⟩

theorem abelian_heights_le_lem_194 {g g' : ℕ} {Φ : Finset X.K} (h : X.CombinatoricsGraphNs372 g Φ) (hg : g ≤ g') : X.CombinatoricsGraphNs372 g' Φ :=
  ⟨artin_galois_prop_of_mvpoly_poly_lem_104 h.1 hg, h.2⟩

theorem combinatorics_graph_prop_lem_842 {g g' : ℕ} {κ : Type} {v : κ → Derivation ℚ X.K X.K} (h : X.MatrixLinearNs220 g v) (hg : g ≤ g') :
    X.MatrixLinearNs220 g' v :=
  ⟨h.1, h.2.1, fun a i => artin_galois_prop_lem_3028 (h.2.2 a i) hg⟩

theorem abelian_heights_prop_lem_456 {g g' r : ℕ} {v : Fin r → Derivation ℚ X.K X.K} (h : X.IsSubmoduleMemPred18 g v)
    (hg : g ≤ g') : X.IsSubmoduleMemPred18 g' v :=
  ⟨combinatorics_graph_prop_lem_842 X h.1 hg, h.2⟩

theorem abelian_heights_prop_lem_332 {e e' : ℕ} {r r' : ℝ} (h : X.ArtinGaloisNs346 e r) (he : e ≤ e') (hr : r ≤ r') : X.ArtinGaloisNs346 e' r' :=
  h.imp (fun h => abelian_heights_prop_lem_178 h he) fun h => abelian_heights_prop_lem_492 h he hr

theorem core_arithmetic_le_lem_1612 {Λ Λ' : ℝ} (h : Λ ≤ Λ') (w : Option Nat.Primes) : bound Λ w ≤ bound Λ' w := by
  cases w with
  | none => exact Real.exp_le_exp.mpr h
  | some q => exact le_rfl

theorem abelian_heights_prop_of_prime_lem_32 {E : Finset Nat.Primes} {Φ : Finset X.K} {r : ℕ} {v : Fin r → Derivation ℚ X.K X.K}
    {Λ Λ' : ℝ} (h : X.IsMatrixDetExistsPred60 E Φ v Λ) (hΛ : Λ ≤ Λ') : X.IsMatrixDetExistsPred60 E Φ v Λ' := by
  obtain ⟨e, he, hb⟩ := h
  exact ⟨e, he, fun w f hf ha a => (hb w f hf ha a).trans (core_arithmetic_le_lem_1612 hΛ w)⟩

theorem abelian_heights_prop_lem_410 (mono : IsWittSubspaceLePred140) {G G' : ℕ → ℕ} (values : SchemesCurvesNs258 G) (hG : CoreArithmeticNs3170 G) {g g₁ k : ℕ}
    {J : ℝ} (hg₁ : g ≤ g₁) (hk : g₁ ≤ G^[k] g) (hG' : ∀ b ≥ g, G^[k + 1 + 3] b ≤ G' b) (h : X.IsMatrixLinearPropPred40 G' g J) :
    X.SchemesCurvesNs180 g₁ (G g₁) J := by
  have hle : g₁ ≤ G g₁ := (CoreArithmeticNs3170.core_arithmetic_le_lem_36 hG g₁).le
  have hk' : G g₁ ≤ G^[k + 1] g := by
    rw [Function.iterate_succ_apply']; exact hG.1 hk
  have hd := mono G G' X g (G g₁) (k + 1) J hG (hg₁.trans hle) hk' hG' h
  have hr := (values X (G g₁) J).1 hd
  exact ⟨polynomial_rings_le_lem_1326 X h.1 hg₁, abelian_heights_prop_lem_436 X h.2.1 hg₁ (abelian_heights_le_lem_174 X hr.2.2.1), hr.2.2.1, hr.2.2.2⟩

def artinGaloisDef_576 (hy : AlgebraicIndependent ℚ X.y) : ArtinGaloisNs758 := ⟨X.K, Fin X.m ⊕ Fin X.s, X.y, hy⟩

def abelianHeightsDef_126 {g : ℕ} (h : X.PolynomialRingsNs10 g) : ArtinGaloisNs758 := artinGaloisDef_576 X h.indep

end ComplexAnalyticNs64
end Arithmetic2.Variants.PolynomialRingsNs966.CoreArithmeticNs1714
