module
public import Proofs.WittSubspace.PolynomialRingsNs264CoreArithmetic2072

@[expose] public section

noncomputable section
namespace Arithmetic2.PolynomialRingsNs264.PolynomialRingsNs1596

open AbcStatement MvPolynomial Arithmetic2.V Arithmetic2.V.EffectiveForm

theorem witt_subspace_prop_of_mvpoly_poly_lem_190 {σ : Type} {g g' : ℕ} (h : g ≤ g') {p : MvPolynomial σ ℤ} (hp : Bounded2 g p) :
    Bounded2 g' p := by
  exact ⟨hp.1.trans h, hp.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

theorem artin_galois_prop_lem_1126 {τ K : Type} [CommRing K] {g g' : ℕ} (h : g ≤ g') {w : τ → K} {x : K}
    (hx : QuotOfSize g w x) : QuotOfSize g' w x := by
  obtain ⟨a, b, ha, hb, coeff_ne_zero_of_val_lem, heq⟩ := hx
  exact ⟨a, b, witt_subspace_prop_of_mvpoly_poly_lem_190 h ha, witt_subspace_prop_of_mvpoly_poly_lem_190 h hb, coeff_ne_zero_of_val_lem, heq⟩

private theorem abelian_heights_prop_lem_178 {σ F : Type} [CommRing F] {e e' : ℕ} (h : e ≤ e') {t : σ → F}
    (ht : Exceptional e t) : Exceptional e' t := by
  obtain ⟨H, hH, hb, hz⟩ := ht
  exact ⟨H, hH, witt_subspace_prop_of_mvpoly_poly_lem_190 h hb, hz⟩

theorem polynomial_rings_prop_lem_1628 {g g' : ℕ} (h : g ≤ g') {P : Pair} {T : Fin P.n → Fin (P.M + 1)}
    {m k N : ℕ} {f : Fin N → P.K} (hf : IsWittSubspaceLePred192 g P T m k f) : IsWittSubspaceLePred192 g' P T m k f := by
  obtain ⟨⟨hM, hind, halg, hg⟩, hsize, hq⟩ := hf
  exact ⟨⟨hM.trans h, hind, fun b => abelian_heights_prop_lem_178 h (halg b), fun j => witt_subspace_prop_of_mvpoly_poly_lem_190 h (hg j)⟩,
    hsize.trans h, fun i => artin_galois_prop_lem_1126 h (hq i)⟩

theorem polynomial_rings_prop_lem_1060 {g g' : ℕ} (h : g ≤ g') {P : Pair} {m k N : ℕ} {f : Fin N → P.K}
    (hf : CoreArithmeticNs2054 g P m k f) : CoreArithmeticNs2054 g' P m k f := by
  obtain ⟨t, ht, u, hu, hframe⟩ := hf
  exact ⟨t, ht.trans h, u, fun l => artin_galois_prop_lem_1126 h (hu l), hframe⟩

end Arithmetic2.PolynomialRingsNs264.PolynomialRingsNs1596
