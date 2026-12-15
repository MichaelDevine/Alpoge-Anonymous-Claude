module
public import Proofs.PolynomialRings.ArtinGaloisNs1256WittSubspaceMvpolyPart2
public import Proofs.CoreArithmetic.EffectiveFormWittSubspaceLe

@[expose] public section

noncomputable section
namespace Arithmetic2.ArtinGaloisNs1256
open MvPolynomial Arithmetic2.V.EffectiveForm Fintype
open scoped Nat Matrix

private theorem polynomial_rings_prop_of_mvpoly_poly_lem_220 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : Bounded2 g P) :
    Bounded2 g' P :=
  (combinatorics_graph_eq_lem_6106 σ σ g g' P P).1 h hP

private theorem mvpoly_poly_eq_lem_798 {σ : Type} {g : ℕ} : Bounded2 g (0 : MvPolynomial σ ℤ) := by
  obtain ⟨-, h, -⟩ := combinatorics_graph_eq_lem_6106 σ σ g g 0 0
  exact h

private theorem polynomial_rings_eq_lem_1668 {q : ℚ} {n : ℕ} (h : q.den ∣ n) : ∃ k : ℤ, (n : ℚ) * q = k := by
  obtain ⟨t, rfl⟩ := h
  refine ⟨t * q.num, ?_⟩
  push_cast
  rw [← Rat.mul_den_eq_num]
  ring

private theorem polynomial_rings_mem_of_mvpoly_poly_lem_260 {σ : Type} (p : MvPolynomial σ ℚ) {n : ℕ} (h : ∀ c ∈ p.coeffs, c.den ∣ n) :
    n • p ∈ Set.range (map (Int.castRingHom ℚ)) := by
  rw [mem_range_map_iff_coeffs_subset]
  intro c hc
  obtain ⟨m, -, rfl⟩ := mem_coeffs_iff.mp hc
  rw [coeff_smul, nsmul_eq_mul]
  by_cases hm : p.coeff m = 0
  · exact ⟨0, by simp [hm]⟩
  · obtain ⟨k, hk⟩ := polynomial_rings_eq_lem_1668 (h _ (coeff_mem_coeffs m hm))
    exact ⟨k, by simp [hk]⟩

private theorem mvpoly_poly_eq_lem_2492 {σ κ : Type} [Finite κ] (z : κ → MvPolynomial σ ℚ) :
    ∃ n : ℕ, n ≠ 0 ∧ ∃ z' : κ → MvPolynomial σ ℤ, ∀ j, mvpolyPolyIdealDef_42 ℚ (z' j) = n • z j := by
  classical
  have := Fintype.ofFinite κ
  set n := ∏ j, ∏ c ∈ (z j).coeffs, c.den
  refine ⟨n, ?_, ?_⟩
  · exact Finset.prod_ne_zero_iff.mpr fun j _ => Finset.prod_ne_zero_iff.mpr fun c _ => c.den_ne_zero
  · have h : ∀ j, n • z j ∈ Set.range (map (Int.castRingHom ℚ)) := fun j =>
      polynomial_rings_mem_of_mvpoly_poly_lem_260 _ fun c hc =>
        (Finset.dvd_prod_of_mem _ hc).trans (Finset.dvd_prod_of_mem (fun j => ∏ c ∈ (z j).coeffs, c.den)
          (Finset.mem_univ j))
    exact ⟨fun j => (h j).choose, fun j => (h j).choose_spec⟩

theorem mvpoly_poly_exists_lem_124 {σ μ κ : Type} [Fintype κ] {m : ℕ} (A : Matrix μ κ (MvPolynomial σ ℤ))
    (B : Matrix κ (Fin m) (MvPolynomial σ ℤ)) (N : ℕ)
    (hB : ∀ x, A.map (mvpolyPolyIdealDef_42 ℚ) *ᵥ x = 0 → ∃ z, B.map (mvpolyPolyIdealDef_42 ℚ) *ᵥ z = x)
    (hT : ∀ (n : ℕ) (b : κ → MvPolynomial σ ℤ), n ≠ 0 → (∃ x, B *ᵥ x = n • b) →
      ∃ (a : ℕ) (x : Fin m → MvPolynomial σ ℤ), B *ᵥ x = N ^ a • b)
    (x : κ → MvPolynomial σ ℤ) (hx : A *ᵥ x = 0) :
    ∃ (a : ℕ) (z : Fin m → MvPolynomial σ ℤ), B *ᵥ z = N ^ a • x := by
  have h1 : A.map (mvpolyPolyIdealDef_42 ℚ) *ᵥ (mvpolyPolyIdealDef_42 ℚ ∘ x) = 0 := funext fun i => by
    rw [← RingHom.map_mulVec, hx, Pi.zero_apply, map_zero, Pi.zero_apply]
  obtain ⟨z, hz⟩ := hB _ h1
  obtain ⟨n, hn, z', hz'⟩ := mvpoly_poly_eq_lem_2492 z
  refine hT n x hn ⟨z', funext fun i => MvPolynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective ?_⟩
  have h2 : mvpolyPolyIdealDef_42 ℚ ∘ z' = n • z := funext hz'
  change mvpolyPolyIdealDef_42 ℚ ((B *ᵥ z') i) = mvpolyPolyIdealDef_42 ℚ ((n • x) i)
  rw [RingHom.map_mulVec, h2, Matrix.mulVec_smul, hz, Pi.smul_apply, Pi.smul_apply, map_nsmul]
  rfl

namespace ArtinGaloisNs80
variable {K ι : Type} [Field K] [CharZero K] {g : ℕ} {w : ι → K} (M : ArtinGaloisNs80 g w) [Fintype ι] [DecidableEq ι]

theorem polynomial_rings_eq_of_mvpoly_poly_lem_282 (n : ℕ) (a : (ι → Fin (g + 1)) → MvPolynomial (Fin M.dim) ℤ) :
    M.sum_exists_lem_8 (fun β => n • a β) = n • M.sum_exists_lem_8 a := by
  simp only [sum_exists_lem_8, map_nsmul, smul_mul_assoc, Finset.smul_sum]

end ArtinGaloisNs80

private theorem polynomial_rings_exists_lem_100 {R α : Type} [Zero R] [Fintype α] (h : α → R) {n : ℕ} (hn : card α ≤ n) :
    ∃ f : Fin n → R, (∀ k, f k = 0 ∨ ∃ a, f k = h a) ∧ ∀ a, ∃ k, f k = h a := by
  classical
  refine ⟨fun k => if hk : (k : ℕ) < card α then h ((equivFin α).symm ⟨k, hk⟩) else 0, fun k => ?_, fun a => ?_⟩
  · dsimp only
    split_ifs with hk
    exacts [Or.inr ⟨_, rfl⟩, Or.inl rfl]
  · refine ⟨⟨equivFin α a, (equivFin α a).2.trans_le hn⟩, ?_⟩
    simp

section WittSubspaceNs138
variable {G : ℕ → ℕ} (h : CoreArithmeticNs3170 G) {i j b x y : ℕ}
include h

private theorem polynomial_rings_le_lem_634 (hx : x ≤ G^[i] b) (hy : y ≤ G^[j] b) : x + y ≤ G^[max i j + 1] b :=
  h.log_le_lem_14 (h.up hx (le_max_left _ _)) (h.up hy (le_max_right _ _))

private theorem polynomial_rings_le_lem_982 (hx : x ≤ G^[i] b) (hy : y ≤ G^[j] b) : x * y ≤ G^[max i j + 1] b :=
  h.tensor_liouville_le_lem_8 (h.up hx (le_max_left _ _)) (h.up hy (le_max_right _ _))

private theorem polynomial_rings_le_lem_314 (hx : x ≤ G^[i] b) (hy : y ≤ G^[j] b) : x ^ y ≤ G^[max i j + 1] b :=
  h.artin_galois_le_of_nat_deg_lem (h.up hx (le_max_left _ _)) (h.up hy (le_max_right _ _))

end WittSubspaceNs138

theorem polynomial_rings_eq_lem_3884 : IsMatrixLinearEqPred670 := by
  intro G G' hL h_step_hyp_9506 h_le_hyp_9524 E g ι _ w hw
  classical
  obtain ⟨h_step_hyp_11500, h_step_hyp_61142, -⟩ := h_step_hyp_9506
  have hG := hL.1
  obtain ⟨M⟩ := h_le_hyp_9524 E g ι w hw
  have ArtinGaloisNs1958 : G g ≤ G^[1] g := le_rfl
  have MatrixLinearNs2194 : card ι ≤ G^[1] g := hw.2.1.trans (hG.core_arithmetic_le_lem_36 g).le
  have A1 : 1 ≤ G^[1] g := by have := hG.witt_subspace_le_lem_236 g; simp only [Function.iterate_one]; omega
  have A2 : 2 ≤ G^[1] g := by have := hG.witt_subspace_le_lem_236 g; simp only [Function.iterate_one]; omega
  have mvpoly_poly_ideal_exists_lem_42 : ∀ {x : ℕ}, x ≤ G^[99] g → x ≤ G' g := fun hx => hx.trans (hL.2 g)
  have hS : coreArithmeticDef_714 (G g) (card ι) ≤ G^[30] g := by
    have tt := polynomial_rings_le_lem_634 hG (polynomial_rings_le_lem_982 hG A2 ArtinGaloisNs1958) A1
    exact hG.up (polynomial_rings_le_lem_634 hG (polynomial_rings_le_lem_634 hG (polynomial_rings_le_lem_634 hG ArtinGaloisNs1958 (polynomial_rings_le_lem_634 hG (polynomial_rings_le_lem_634 hG (polynomial_rings_le_lem_982 hG
      (polynomial_rings_le_lem_982 hG MatrixLinearNs2194 ArtinGaloisNs1958) ArtinGaloisNs1958) ArtinGaloisNs1958) A1)) (polynomial_rings_le_lem_634 hG (polynomial_rings_le_lem_314 hG (polynomial_rings_le_lem_634 hG ArtinGaloisNs1958 A1) MatrixLinearNs2194)
      (polynomial_rings_le_lem_634 hG (polynomial_rings_le_lem_982 hG (polynomial_rings_le_lem_982 hG MatrixLinearNs2194 ArtinGaloisNs1958) ArtinGaloisNs1958) A1))) (polynomial_rings_le_lem_634 hG ArtinGaloisNs1958 (polynomial_rings_le_lem_634 hG
      (polynomial_rings_le_lem_982 hG (polynomial_rings_le_lem_982 hG MatrixLinearNs2194 ArtinGaloisNs1958) tt) (polynomial_rings_le_lem_982 hG MatrixLinearNs2194 (polynomial_rings_le_lem_982 hG ArtinGaloisNs1958 (polynomial_rings_le_lem_634 hG tt tt))))))
      (by norm_num)
  set g1 := coreArithmeticDef_714 (G g) (card ι)
  have hB1 : G g1 ≤ G^[31] g := hG.abelian_heights_le_lem_2 hS
  have val_fld_2436 : G (G g1) ≤ G^[32] g := hG.abelian_heights_le_lem_2 hB1
  obtain ⟨m, B, hBs, hAB, h_step_hyp_22824⟩ := h_step_hyp_11500 g1 (Fin M.dim) _ _ M.mvpolyPolyDef_368 M.polynomial_rings_prop_of_mvpoly_poly_lem_262
  have hT := h_step_hyp_61142 (G g1) _ _ _ B hBs
  have det_exists_lem_30 := mvpoly_poly_exists_lem_124 M.mvpolyPolyDef_368 B (G (G g1))! (fun x hx => h_step_hyp_22824 ℚ trivial
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)).isUnit x hx) hT
  have hcol : ∀ j, M.mvpolyPolyDef_368 *ᵥ (fun r => B r j) = 0 := fun j => funext fun i => by
    have := congrFun (congrFun hAB i) j
    rw [Matrix.mul_apply] at this
    exact this
  let complex_analytic_eq_lem_98 : ι ⊕ Fin m → MvPolynomial ι ℤ := Sum.elim M.mvpolyPolyDef_762 fun j => M.sum_exists_lem_8 fun β => B (.inl β) j
  have hm : m ≤ G g1 := by have := hBs.1; simp only [Fintype.card_fin] at this; omega
  have h_card_hyp_132 : card (ι ⊕ Fin m) ≤ G' g := by
    rw [Fintype.card_sum, Fintype.card_fin]
    exact mvpoly_poly_ideal_exists_lem_42 (hG.up (polynomial_rings_le_lem_634 hG MatrixLinearNs2194 (hB1.trans' hm)) (by norm_num))
  obtain ⟨f, core_arithmetic_eq_zero_lem_46, hf1⟩ := polynomial_rings_exists_lem_100 complex_analytic_eq_lem_98 h_card_hyp_132
  have h_ideal_mem_hyp_38 : ∀ a, complex_analytic_eq_lem_98 a ∈ Ideal.span (Set.range f) := fun a => by
    obtain ⟨k, hk⟩ := hf1 a
    exact Ideal.subset_span ⟨k, hk⟩
  refine ⟨f, fun k => ?_, fun F hF => ?_⟩
  · rcases core_arithmetic_eq_zero_lem_46 k with h | ⟨a, h⟩
    · rw [h]
      exact ⟨zero_mem _, mvpoly_poly_eq_lem_798⟩
    · rw [h]
      rcases a with l | j
      · refine ⟨M.mvpoly_poly_nat_deg_lt_lem_4 l, polynomial_rings_prop_of_mvpoly_poly_lem_220 (mvpoly_poly_ideal_exists_lem_42 ?_) (M.polynomial_rings_eq_lem_1160 l)⟩
        exact hG.up (polynomial_rings_le_lem_634 hG (polynomial_rings_le_lem_634 hG (polynomial_rings_le_lem_634 hG ArtinGaloisNs1958 (polynomial_rings_le_lem_982 hG ArtinGaloisNs1958 ArtinGaloisNs1958))
          (polynomial_rings_le_lem_982 hG ArtinGaloisNs1958 (polynomial_rings_le_lem_634 hG ArtinGaloisNs1958 A1))) (polynomial_rings_le_lem_634 hG ArtinGaloisNs1958 A1)) (by norm_num)
      · change M.sum_exists_lem_8 (fun β => B (.inl β) j) ∈ primePrimeDef w ∧
          Bounded2 (G' g) (M.sum_exists_lem_8 fun β => B (.inl β) j)
        refine ⟨M.polynomial_rings_mem_of_mvpoly_poly_lem_150 (fun r => B r j) (hcol j), polynomial_rings_prop_of_mvpoly_poly_lem_220 (mvpoly_poly_ideal_exists_lem_42 ?_)
          (M.polynomial_rings_prop_of_mvpoly_poly_lem_266 (b := G g1) _ fun β => hBs.2 _ _)⟩
        exact hG.up (polynomial_rings_le_lem_634 hG (polynomial_rings_le_lem_634 hG (polynomial_rings_le_lem_634 hG hB1 (polynomial_rings_le_lem_982 hG hB1 ArtinGaloisNs1958))
          (polynomial_rings_le_lem_982 hG MatrixLinearNs2194 (polynomial_rings_le_lem_982 hG ArtinGaloisNs1958 (polynomial_rings_le_lem_634 hG ArtinGaloisNs1958 A1)))) (polynomial_rings_le_lem_314 hG (polynomial_rings_le_lem_634 hG ArtinGaloisNs1958 A1) MatrixLinearNs2194))
          (by norm_num)
  ·
    obtain ⟨k, a, hk⟩ := M.mvpoly_poly_ideal_exists_lem_4 F
    have matrix_eq_zero_lem_168 : Ideal.span (Set.range M.mvpolyPolyDef_762) ≤ Ideal.span (Set.range f) :=
      Ideal.span_le.mpr (by rintro _ ⟨l, rfl⟩; exact h_ideal_mem_hyp_38 (.inl l))
    have hJ' : Ideal.span (Set.range M.mvpolyPolyDef_762) ≤ primePrimeDef w :=
      Ideal.span_le.mpr (by rintro _ ⟨l, rfl⟩; exact M.mvpoly_poly_nat_deg_lt_lem_4 l)
    have ha : M.sum_exists_lem_8 a ∈ primePrimeDef w := by
      have := Ideal.sub_mem _ (Ideal.mul_mem_left _ ((M.lead : MvPolynomial ι ℤ) ^ k) hF) (hJ' hk)
      rwa [sub_sub_cancel] at this
    obtain ⟨s, hs⟩ := M.mvpoly_poly_eq_zero_lem_262 a ha
    obtain ⟨e, z, hz⟩ := det_exists_lem_30 _ hs
    set N := (G (G g1))!
    have matrix_linear_eq_lem_5150 : (N ^ e) • M.sum_exists_lem_8 a ∈ Ideal.span (Set.range f) := by
      have h1 : M.sum_exists_lem_8 (fun β => ∑ j, B (.inl β) j * z j) = (N ^ e) • M.sum_exists_lem_8 a := by
        rw [← M.polynomial_rings_eq_of_mvpoly_poly_lem_282]
        congr 1
        funext β
        have := congrFun hz (.inl β)
        simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, Sum.elim_inl] at this
        exact this
      rw [← h1, M.sum_eq_of_mvpoly_poly_lem_110]
      exact Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (h_ideal_mem_hyp_38 (.inr j))
    have hF' : (N ^ e) • ((M.lead : MvPolynomial ι ℤ) ^ k * F) ∈ Ideal.span (Set.range f) := by
      have : (N ^ e) • ((M.lead : MvPolynomial ι ℤ) ^ k * F) =
          (N ^ e) • M.sum_exists_lem_8 a + (N ^ e) • ((M.lead : MvPolynomial ι ℤ) ^ k * F - M.sum_exists_lem_8 a) := by
        rw [← smul_add, add_sub_cancel]
      rw [this]
      refine add_mem matrix_linear_eq_lem_5150 ?_
      rw [nsmul_eq_mul]
      exact Ideal.mul_mem_left _ _ (matrix_eq_zero_lem_168 hk)
    obtain ⟨r1, hr1⟩ := Nat.factorial_dvd_factorial (mvpoly_poly_ideal_exists_lem_42 (hG.up val_fld_2436 (by norm_num)))
    have hlead : M.lead ≤ G' g := mvpoly_poly_ideal_exists_lem_42 (hG.up (M.size.2.1.trans ArtinGaloisNs1958) (by norm_num))
    obtain ⟨r2, norm_le_lem_480⟩ := Nat.dvd_factorial M.val_fld_2552 hlead
    refine ⟨e + k, ?_⟩
    have key : (G' g)! ^ (e + k) • F =
        ((r1 ^ e * r2 ^ k : ℕ) : MvPolynomial ι ℤ) * ((N ^ e) • ((M.lead : MvPolynomial ι ℤ) ^ k * F)) := by
      have CoreArithmeticNs3744 : (G' g)! ^ e = (N * r1) ^ e := by rw [← hr1]
      have E2 : (G' g)! ^ k = (M.lead * r2) ^ k := by rw [← norm_le_lem_480]
      rw [pow_add, CoreArithmeticNs3744, E2, nsmul_eq_mul, nsmul_eq_mul]
      push_cast
      ring
    rw [key]
    exact Ideal.mul_mem_left _ _ hF'

end Arithmetic2.ArtinGaloisNs1256
