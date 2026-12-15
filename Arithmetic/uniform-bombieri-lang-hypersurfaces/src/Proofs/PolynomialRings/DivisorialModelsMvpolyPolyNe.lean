module
public import Proofs.PolynomialRings.DivisorialModelsRing
import Proofs.CoreArithmetic.EffectiveFormWittSubspaceLe
import Proofs.AbelianHeights.AbelianHeightsNs390BoundsWittSubspaceMvpoly

@[expose] public section

noncomputable section
namespace Arithmetic2.DivisorialModels
open MvPolynomial Arithmetic2.V Arithmetic2.V.EffectiveForm

namespace PolynomialRingsNs720

theorem mvpoly_poly_ne_lem_8 {τ K : Type} [CommRing K] (y : τ → K) (i : τ) :
    AlgOfSize 1 y (y i) := by
  classical
  refine ⟨X (some i) - X none, sub_ne_zero.mpr fun h => Option.some_ne_none i (X_injective h),
    ⟨?_, ?_⟩, ?_⟩
  · exact (totalDegree_sub _ _).trans (max_le (totalDegree_X _).le (totalDegree_X _).le)
  · have hsub : (X (some i) - X none : MvPolynomial (Option τ) ℤ).support ⊆
        {Finsupp.single (some i) 1, Finsupp.single none 1} := by
      refine (support_sub _ _ _).trans ?_
      rw [support_X, support_X]
      intro m hm
      simp only [Finset.mem_union, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl <;> simp
    have hcoeff : ∀ m, ((X (some i) - X none : MvPolynomial (Option τ) ℤ).coeff m).natAbs ≤ 1 := by
      intro m
      rw [coeff_sub, coeff_X, coeff_X]
      split_ifs <;> simp
    calc ∑ m ∈ (X (some i) - X none : MvPolynomial (Option τ) ℤ).support, _
        ≤ ∑ _m ∈ (X (some i) - X none : MvPolynomial (Option τ) ℤ).support, 1 :=
          Finset.sum_le_sum fun m _ => hcoeff m
      _ ≤ 2 ^ 1 := by
          rw [Finset.sum_const, smul_eq_mul, mul_one]
          exact (Finset.card_le_card hsub).trans (Finset.card_le_two)
  · simp

theorem matrix_linear_not_of_finrank_lem {K : Type} [Field K] [CharZero K] {n : ℕ} {t : Fin n → K}
    (ht : IsTranscendenceBasis ℚ t) (x : K) (y : Fin n → K) :
    ¬ AlgebraicIndependent ℚ fun o : Option (Fin n) => o.elim x y := by
  intro h
  have h1 := h.cardinalMk_le_trdeg
  rw [← ht.cardinalMk_eq_trdeg] at h1
  simp only [Cardinal.mk_fintype, Fintype.card_option, Fintype.card_fin] at h1
  have h2 : n + 1 ≤ n := by exact_mod_cast h1
  omega

theorem polynomial_rings_prop_lem_1408 {G : ℕ → ℕ} (hD : PolynomialRingsNs10.WittSubspaceStruct6 G) {K : Type} [Field K] [CharZero K] {n m : ℕ}
    {t b y : Fin n → K} (ht : IsTranscendenceBasis ℚ t) (hb : AlgebraicIndependent ℚ b) (hm : n + 1 ≤ m)
    (hy : ∀ l, AlgOfSize m b (y l)) {x : K} (hx : AlgOfSize m b x) : AlgOfSize (G m) y x := by
  let E : ArtinGaloisNs758 := ⟨K, Fin n, b, hb⟩
  refine hD E m (Option (Fin n)) (fun o => o.elim x y) ⟨?_, ?_, ?_⟩ (matrix_linear_not_of_finrank_lem ht x y)
  · change Fintype.card (Fin n) ≤ m
    rw [Fintype.card_fin]
    omega
  · rw [Fintype.card_option, Fintype.card_fin]
    exact hm
  · rintro (_ | l)
    exacts [hx, hy l]

end PolynomialRingsNs720

theorem polynomial_rings_eq_lem_4464 : PolynomialRingsNs720 := by
  intro hS G G' hL h_eq_hyp_746 g K _ _ n z z' h_mem_hyp_2074 hz' h_step_hyp_37254
  have hD : PolynomialRingsNs10.WittSubspaceStruct6 G := h_eq_hyp_746.2.2.1
  have hG := hL.1
  obtain ⟨hz, hn, s, hs, w, hw, hgen⟩ := h_mem_hyp_2074
  have hb : IsTranscendenceBasis ℚ z := (hS K n z).1 g ⟨hz, hn, s, hs, w, hw, hgen⟩
  have fwd : ∀ m, g ≤ m → n + 1 ≤ m → ∀ x, AlgOfSize m z x → AlgOfSize (G m) z' x := fun m hgm hnm x hx =>
    PolynomialRingsNs720.polynomial_rings_prop_lem_1408 hD hb hz hnm (fun l => PolynomialRingsNs264.AbelianHeightsNs390.artin_galois_prop_lem_3028 hgm (h_step_hyp_37254 l)) hx
  have h_eq_hyp_7932 : ∀ l, AlgOfSize (G (g + 1)) z' (z l) := fun l =>
    fwd (g + 1) (by omega) (by omega) (z l)
      (PolynomialRingsNs264.AbelianHeightsNs390.artin_galois_prop_lem_3028 (by omega) (PolynomialRingsNs720.mvpoly_poly_ne_lem_8 z l))
  have h_le_hyp_13138 : ∀ b, b + 2 ≤ G b := hG.witt_subspace_le_lem_236
  have val_fld_2938 : ∀ h, G (h + 1) ≤ G' h := fun h =>
    hL.le (i := 2) (show G (h + 1) ≤ G (G h) from hG.1 (by have := h_le_hyp_13138 h; omega)) (by norm_num)
  refine ⟨⟨hz', hn.trans (hL.le (i := 0) le_rfl (by norm_num)), s, hs.trans (hL.le (i := 0) le_rfl (by norm_num)),
    w, fun l => PolynomialRingsNs264.AbelianHeightsNs390.artin_galois_prop_lem_3028 (val_fld_2938 g) (fwd (g + 1) (by omega) (by omega) (w l)
      (PolynomialRingsNs264.AbelianHeightsNs390.artin_galois_prop_lem_3028 (by omega) (hw l))), hgen⟩, fun h hh x => ⟨fun hx => ?_, fun hx => ?_⟩⟩
  · exact PolynomialRingsNs264.AbelianHeightsNs390.artin_galois_prop_lem_3028 (val_fld_2938 h)
      (fwd (h + 1) (by omega) (by omega) x (PolynomialRingsNs264.AbelianHeightsNs390.artin_galois_prop_lem_3028 (by omega) hx))
  · have h_step_hyp_26740 : h + 1 ≤ G (h + 1) := by have := h_le_hyp_13138 (h + 1); omega
    have h_step_hyp_16948 := PolynomialRingsNs720.polynomial_rings_prop_lem_1408         hD hb hz' (m := G (h + 1)) (by omega)
      (fun l => PolynomialRingsNs264.AbelianHeightsNs390.artin_galois_prop_lem_3028     (hG.1 (by omega)) (h_eq_hyp_7932 l))
      (PolynomialRingsNs264.AbelianHeightsNs390.artin_galois_prop_lem_3028              (by omega) hx)
    refine PolynomialRingsNs264.AbelianHeightsNs390.artin_galois_prop_lem_3028          ?_ h_step_hyp_16948
    exact hL.le (i := 3) (show G (G (h +    1)) ≤ G (G (G h)) from hG.1 (hG.1 (by have := h_le_hyp_13138 h; omega)))
      (by norm_num)

end Arithmetic2.DivisorialModels
