module
public import Proofs.Derivation.DerivationMvpolyPoly35
import Proofs.General.AuxLeLemmas21
import Proofs.NumberField.NumberFieldMvpolyLog6

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_6159
open MvPolynomial aux_sym_5167.V aux_sym_5167.V.aux_sym_7037

namespace AuxNs2262

theorem aux_lem_13324 {τ K : Type} [CommRing K] (y : τ → K) (i : τ) :
    aux_sym_9536 1 y (y i) := by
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

theorem aux_lem_19490 {K : Type} [Field K] [CharZero K] {n : ℕ} {t : Fin n → K}
    (ht : IsTranscendenceBasis ℚ t) (x : K) (y : Fin n → K) :
    ¬ AlgebraicIndependent ℚ fun o : Option (Fin n) => o.elim x y := by
  intro h
  have h1 := h.cardinalMk_le_trdeg
  rw [← ht.cardinalMk_eq_trdeg] at h1
  simp only [Cardinal.mk_fintype, Fintype.card_option, Fintype.card_fin] at h1
  have h2 : n + 1 ≤ n := by exact_mod_cast h1
  omega

theorem aux_lem_22956 {G : ℕ → ℕ} (hD : AuxNs32.auxDef_230 G) {K : Type} [Field K] [CharZero K] {n m : ℕ}
    {t b y : Fin n → K} (ht : IsTranscendenceBasis ℚ t) (hb : AlgebraicIndependent ℚ b) (hm : n + 1 ≤ m)
    (hy : ∀ l, aux_sym_9536 m b (y l)) {x : K} (hx : aux_sym_9536 m b x) : aux_sym_9536 (G m) y x := by
  let E : AuxNs1828 := ⟨K, Fin n, b, hb⟩
  refine hD E m (Option (Fin n)) (fun o => o.elim x y) ⟨?_, ?_, ?_⟩ (aux_lem_19490 ht x y)
  · change Fintype.card (Fin n) ≤ m
    rw [Fintype.card_fin]
    omega
  · rw [Fintype.card_option, Fintype.card_fin]
    exact hm
  · rintro (_ | l)
    exacts [hx, hy l]

end AuxNs2262

theorem aux_lem_20137 : AuxNs2262 := by
  intro hS G G' hL h_step_4500 g K _ _ n z z' h_step_26873 hz' h_step_32892
  have hD : AuxNs32.auxDef_230 G := h_step_4500.2.2.1
  have hG := hL.1
  obtain ⟨hz, hn, s, hs, w, hw, hgen⟩ := h_step_26873
  have hb : IsTranscendenceBasis ℚ z := (hS K n z).1 g ⟨hz, hn, s, hs, w, hw, hgen⟩
  have fwd : ∀ m, g ≤ m → n + 1 ≤ m → ∀ x, aux_sym_9536 m z x → aux_sym_9536 (G m) z' x := fun m hgm hnm x hx =>
    AuxNs2262.aux_lem_22956 hD hb hz hnm (fun l => AuxNs890.aux_sym_7242.aux_sym_10705 hgm (h_step_32892 l)) hx
  have h_step_45611 : ∀ l, aux_sym_9536 (G (g + 1)) z' (z l) := fun l =>
    fwd (g + 1) (by omega) (by omega) (z l)
      (AuxNs890.aux_sym_7242.aux_sym_10705 (by omega) (AuxNs2262.aux_lem_13324 z l))
  have h_step_47354 : ∀ b, b + 2 ≤ G b := hG.aux_le_lem_2123
  have aux_sym_4939 : ∀ h, G (h + 1) ≤ G' h := fun h =>
    hL.le (i := 2) (show G (h + 1) ≤ G (G h) from hG.1 (by have := h_step_47354 h; omega)) (by norm_num)
  refine ⟨⟨hz', hn.trans (hL.le (i := 0) le_rfl (by norm_num)), s, hs.trans (hL.le (i := 0) le_rfl (by norm_num)),
    w, fun l => AuxNs890.aux_sym_7242.aux_sym_10705 (aux_sym_4939 g) (fwd (g + 1) (by omega) (by omega) (w l)
      (AuxNs890.aux_sym_7242.aux_sym_10705 (by omega) (hw l))), hgen⟩, fun h hh x => ⟨fun hx => ?_, fun hx => ?_⟩⟩
  · exact AuxNs890.aux_sym_7242.aux_sym_10705 (aux_sym_4939 h)
      (fwd (h + 1) (by omega) (by omega) x (AuxNs890.aux_sym_7242.aux_sym_10705 (by omega) hx))
  · have h_step_23650 : h + 1 ≤ G (h + 1) := by have := h_step_47354 (h + 1); omega
    have h_step_14939 := AuxNs2262.aux_lem_22956         hD hb hz' (m := G (h + 1)) (by omega)
      (fun l => AuxNs890.aux_sym_7242.aux_sym_10705     (hG.1 (by omega)) (h_step_45611 l))
      (AuxNs890.aux_sym_7242.aux_sym_10705              (by omega) hx)
    refine AuxNs890.aux_sym_7242.aux_sym_10705          ?_ h_step_14939
    exact hL.le (i := 3) (show G (G (h +    1)) ≤ G (G (G h)) from hG.1 (hG.1 (by have := h_step_47354 h; omega)))
      (by norm_num)

end aux_sym_5167.aux_sym_6159
