module
public import Proofs.PolynomialRings.PolynomialRingsNs246PolynomialRingsIff
public import Proofs.PolynomialRings.WittSubspaceNs908MvpolyPolySupp
public import Proofs.PolynomialRings.PolynomialRingsLinearNsLinearMvpolyPolyDeriv
public import Proofs.CombinatoricsGraph.EffectiveFormMvpolyPolySupp

@[expose] public section

noncomputable section
namespace Arithmetic2.Variants.PolynomialRingsNs2322.PolynomialRingsNs74.PolynomialRingsNs246
open MvPolynomial Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.V.WittSubspaceNs66 Arithmetic2.Variants.PolynomialRingsNs2322.PolynomialRingsNs74.PolynomialRingsNs1806 Arithmetic2.Variants.PolynomialRingsNs2322.PolynomialRingsNs74.WittSubspaceNs908
  Arithmetic2.Variants.PolynomialRingsNs2322.PolynomialRingsNs74.PolynomialRingsLinearNs
open Fintype (card)

namespace PolynomialRingsEvalNs

section Eval
variable {κ K : Type} {s : ℕ} [CommRing K] (c : κ → K) (t : Fin s → K) (ϑ : K)

theorem polynomial_rings_eq_of_mvpoly_poly_lem_388 (p q : Polynomial (MvPolynomial (κ ⊕ Fin s) ℤ)) :
    mvpolyPolyDef_1352 c t ϑ (p * q) = mvpolyPolyDef_1352 c t ϑ p * mvpolyPolyDef_1352 c t ϑ q := Polynomial.eval₂_mul _ _

theorem sum_mem_of_mvpoly_poly_lem_18 {ι : Type} (u : Finset ι) (p : ι → Polynomial (MvPolynomial (κ ⊕ Fin s) ℤ)) :
    mvpolyPolyDef_1352 c t ϑ (∑ j ∈ u, p j) = ∑ j ∈ u, mvpolyPolyDef_1352 c t ϑ (p j) := Polynomial.eval₂_finsetSum _ _ _ _

theorem prod_mem_of_mvpoly_poly_lem_32 {ι : Type} (u : Finset ι) (p : ι → Polynomial (MvPolynomial (κ ⊕ Fin s) ℤ)) :
    mvpolyPolyDef_1352 c t ϑ (∏ j ∈ u, p j) = ∏ j ∈ u, mvpolyPolyDef_1352 c t ϑ (p j) := Polynomial.eval₂_finsetProd _ _ _ _

end Eval

variable {γ σ π : Type} [Fintype γ] [Fintype σ] {s r : ℕ} (𝒮 : MatrixLinearNs598 γ s (σ ⊕ Fin r)) (emb : γ → π)

def mvpolyPolyDerivDef_4 : Polynomial (MvPolynomial (π ⊕ Fin s) ℤ) :=
  PolynomialRingsLinearNs.lift emb (Polynomial.derivative 𝒮.W * 𝒮.B * ∏ l, 𝒮.A l)

def mvpolyPolyMvpolyDef_170 (ρ : MvPolynomial (σ ⊕ Fin r) ℤ) (D : ℕ) (Z : γ ⊕ Fin s → MvPolynomial (π ⊕ Fin s) ℤ) :
    Polynomial (MvPolynomial (π ⊕ Fin s) ℤ) :=
  ∑ l, PolynomialRingsLinearNs.lift emb (IsMvpolyPolySuppLePred16 (pderiv l ρ) 𝒮.A 𝒮.B D) * mvpolyPolyMvpolyDef_30 𝒮 emb Z l

variable {K : Type} [Field K] (p : π → K) (t : Fin s → K) (ϑ : K)

omit [Fintype γ] in
theorem poly_deriv_prod_eq_lem_2 : mvpolyPolyDef_1352 p t ϑ (mvpolyPolyDerivDef_4 𝒮 emb) = mvpolyPolyDef_1352 (p ∘ emb) t ϑ (Polynomial.derivative 𝒮.W) *
    mvpolyPolyDef_1352 (p ∘ emb) t ϑ 𝒮.B * ∏ l, mvpolyPolyDef_1352 (p ∘ emb) t ϑ (𝒮.A l) := by
  rw [mvpolyPolyDerivDef_4, PolynomialRingsLinearNs.polynomial_rings_eq_of_mvpoly_poly_lem_1118, polynomial_rings_eq_of_mvpoly_poly_lem_388, polynomial_rings_eq_of_mvpoly_poly_lem_388, prod_mem_of_mvpoly_poly_lem_32]

theorem poly_deriv_eq_of_mvpoly_lem_4 (ρ : MvPolynomial (σ ⊕ Fin r) ℤ) {D : ℕ} (hD : ∀ l, (pderiv l ρ).totalDegree ≤ D)
    (Z : γ ⊕ Fin s → MvPolynomial (π ⊕ Fin s) ℤ) (hB : mvpolyPolyDef_1352 (p ∘ emb) t ϑ 𝒮.B ≠ 0)
    (hW : mvpolyPolyDef_1352 (p ∘ emb) t ϑ (Polynomial.derivative 𝒮.W) ≠ 0) (hA : ∀ l, mvpolyPolyDef_1352 (p ∘ emb) t ϑ (𝒮.A l) ≠ 0) :
    mvpolyPolyDef_1352 p t ϑ (mvpolyPolyMvpolyDef_170 𝒮 emb ρ D Z) = mvpolyPolyDef_1352 (p ∘ emb) t ϑ 𝒮.B ^ (D + 2) *
      mvpolyPolyDef_1352 (p ∘ emb) t ϑ (Polynomial.derivative 𝒮.W) * ∑ l, aeval (𝒮.artinGaloisDef_50 (p ∘ emb) t ϑ) (pderiv l ρ) *
        (𝒮.artinGaloisDef_50 (p ∘ emb) t ϑ l * 𝒮.polynomialRingsDef_630 (p ∘ emb) t ϑ (fun k => abelianHeightsDef_36 p t (Z k)) l) := by
  rw [mvpolyPolyMvpolyDef_170, sum_mem_of_mvpoly_poly_lem_18, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  have hH : mvpolyPolyDef_1352 (p ∘ emb) t ϑ (IsMvpolyPolySuppLePred16 (pderiv l ρ) 𝒮.A 𝒮.B D) =
      mvpolyPolyDef_1352 (p ∘ emb) t ϑ 𝒮.B ^ D * aeval (𝒮.artinGaloisDef_50 (p ∘ emb) t ϑ) (pderiv l ρ) :=
    mvpoly_poly_eq_lem_2108 (abelianHeightsDef_36 (p ∘ emb) t) ϑ _ _ _ (hD l) hB
  rw [polynomial_rings_eq_of_mvpoly_poly_lem_388, PolynomialRingsLinearNs.polynomial_rings_eq_of_mvpoly_poly_lem_1118, hH, deriv_eq_of_mvpoly_poly_lem_224 𝒮 emb p t ϑ Z l hW (hA l) hB, MatrixLinearNs598.artinGaloisDef_50]
  field_simp
  ring


theorem deriv_sum_iff_of_mvpoly_poly_lem_4 (ρ : MvPolynomial (σ ⊕ Fin r) ℤ) {D : ℕ} (hD : ∀ l, (pderiv l ρ).totalDegree ≤ D)
    (Z : γ ⊕ Fin s → MvPolynomial (π ⊕ Fin s) ℤ) :
    (𝒮.Regular2 (p ∘ emb) t ϑ → ∑ l, aeval (𝒮.artinGaloisDef_50 (p ∘ emb) t ϑ) (pderiv l ρ) *
      (𝒮.artinGaloisDef_50 (p ∘ emb) t ϑ l * 𝒮.polynomialRingsDef_630 (p ∘ emb) t ϑ (fun k => abelianHeightsDef_36 p t (Z k)) l) = 0) ↔
    (mvpolyPolyDef_1352 (p ∘ emb) t ϑ 𝒮.W = 0 → mvpolyPolyDef_1352 p t ϑ (mvpolyPolyDerivDef_4 𝒮 emb) ≠ 0 →
      mvpolyPolyDef_1352 p t ϑ (mvpolyPolyMvpolyDef_170 𝒮 emb ρ D Z) = 0) := by
  constructor
  · intro h h_prod_ne_zero_hyp_6 hden
    rw [poly_deriv_prod_eq_lem_2] at hden
    obtain ⟨h_step_hyp_11080, hA⟩ := mul_ne_zero_iff.mp hden
    obtain ⟨hW, hB⟩ := mul_ne_zero_iff.mp h_step_hyp_11080
    rw [Finset.prod_ne_zero_iff] at hA
    rw [poly_deriv_eq_of_mvpoly_lem_4 𝒮 emb p t ϑ ρ hD Z hB hW fun l => hA l (Finset.mem_univ l),
      h ⟨h_prod_ne_zero_hyp_6, hW, fun l => div_ne_zero (hA l (Finset.mem_univ l)) hB⟩, mul_zero]
  · rintro h ⟨h_prod_ne_zero_hyp_6, hW, hc⟩
    by_cases hB : mvpolyPolyDef_1352 (p ∘ emb) t ϑ 𝒮.B = 0
    · exact Finset.sum_eq_zero fun l _ => absurd (by rw [MatrixLinearNs598.artinGaloisDef_50, hB, div_zero]) (hc l)
    have hA : ∀ l, mvpolyPolyDef_1352 (p ∘ emb) t ϑ (𝒮.A l) ≠ 0 := fun l => (div_ne_zero_iff.mp (hc l)).1
    have hnum := h h_prod_ne_zero_hyp_6 (by
      rw [poly_deriv_prod_eq_lem_2]
      exact mul_ne_zero (mul_ne_zero hW hB) (Finset.prod_ne_zero_iff.mpr fun l _ => hA l))
    rw [poly_deriv_eq_of_mvpoly_lem_4 𝒮 emb p t ϑ ρ hD Z hB hW hA] at hnum
    exact (mul_eq_zero.mp hnum).resolve_left (mul_ne_zero (pow_ne_zero _ hB) hW)

theorem polynomial_rings_le_lem_270 {x k : ℕ} (hx : 1 ≤ x) (hk : k ≤ x) :
    1 ≤ x ^ 3 ∧ x ≤ x ^ 3 ∧ x * x ≤ x ^ 3 ∧ k * x ≤ x ^ 3 ∧ k * (k * x) ≤ x ^ 3 ∧ x * (x * x) = x ^ 3 := by
  have h2 : x * x ≤ x ^ 3 :=
    calc x * x = x * x * 1 := by ring
      _ ≤ x * x * x := Nat.mul_le_mul_left _ hx
      _ = x ^ 3 := by ring
  have h1 : x ≤ x * x := Nat.le_mul_of_pos_right _ hx
  have hkx : k * x ≤ x * x := Nat.mul_le_mul_right _ hk
  refine ⟨hx.trans (h1.trans h2), h1.trans h2, h2, hkx.trans h2, ?_, by ring⟩
  calc k * (k * x) ≤ x * (x * x) := Nat.mul_le_mul hk hkx
    _ = x ^ 3 := by ring

omit [Fintype γ] in
theorem polynomial_rings_prop_of_inj_lem_50 (h_eq_hyp_2418 : Function.Injective emb) {x : ℕ} (hx : 2 ≤ x)
    (hl : card (σ ⊕ Fin r) ≤ x) (hW : Sized2 x x 𝒮.W) (hB : Sized2 x x 𝒮.B) (hA : ∀ l, Sized2 x x (𝒮.A l)) :
    Sized2 (128 * x ^ 3) (128 * x ^ 3) (mvpolyPolyDerivDef_4 𝒮 emb) := by
  have mvpoly_poly_tot_deg_le_lem_206 : Sized2 (card (σ ⊕ Fin r) * x) (card (σ ⊕ Fin r) * (x + card (σ ⊕ Fin r) * x + 1))
      (∏ l, 𝒮.A l) := by
    have h := sum_prod_mem_of_mvpoly_poly_lem_28 𝒮.A hA (fun _ => 1) Finset.univ
    simp only [pow_one, Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ] at h
    exact h
  have h := PolynomialRingsLinearNs.polynomial_rings_prop_of_mvpoly_poly_lem_876 h_eq_hyp_2418 (polynomial_rings_prop_of_mvpoly_poly_lem_874 (polynomial_rings_prop_of_mvpoly_poly_lem_874 (deriv_prop_of_mvpoly_poly_lem_20 hW) hB) mvpoly_poly_tot_deg_le_lem_206)
  obtain ⟨h1, h2, h3, h4, h5, -⟩ := polynomial_rings_le_lem_270 (by omega) hl
  refine polynomial_rings_prop_lem_1226 h ?_ ?_
  · linarith
  · nlinarith

theorem polynomial_rings_prop_of_mvpoly_poly_lem_1102 (h_eq_hyp_2418 : Function.Injective emb) {x : ℕ} (hx : 2 ≤ x) (hγ : card γ ≤ x) (hs : s ≤ x)
    (hl : card (σ ⊕ Fin r) ≤ x) (ρ : MvPolynomial (σ ⊕ Fin r) ℤ) (hρ : Bounded2 x ρ)
    (Z : γ ⊕ Fin s → MvPolynomial (π ⊕ Fin s) ℤ) (IsConvexMeasureExistsPred82 : ∀ k, Bounded2 x (Z k)) (hW : Sized2 x x 𝒮.W)
    (hB : Sized2 x x 𝒮.B) (hA : ∀ l, Sized2 x x (𝒮.A l)) :
    Sized2 (128 * x ^ 3) (128 * x ^ 3) (mvpolyPolyMvpolyDef_170 𝒮 emb ρ (2 * x) Z) := by
  have h_abs_hyp_36 : ∀ l ∈ (Finset.univ : Finset (σ ⊕ Fin r)), Sized2 (2 * x * x + 3 * x)
      (2 * x * (x + 2 * x * x + 1) + 2 * x + (9 * x + 5 + (card γ + s)) + (2 * x * x + 1))
      (PolynomialRingsLinearNs.lift emb (IsMvpolyPolySuppLePred16 (pderiv l ρ) 𝒮.A 𝒮.B (2 * x)) * mvpolyPolyMvpolyDef_30 𝒮 emb Z l) := fun l _ =>
    polynomial_rings_prop_of_mvpoly_poly_lem_874 (PolynomialRingsLinearNs.polynomial_rings_prop_of_mvpoly_poly_lem_876 h_eq_hyp_2418 (polynomial_rings_prop_of_mvpoly_poly_lem_854 (pderiv l ρ) (CombinatoricsGraphNs518.deriv_prop_of_mvpoly_poly_lem_30 hρ l) 𝒮.A 𝒮.B hA hB))
      (card_prop_of_mvpoly_poly_lem_4 𝒮 h_eq_hyp_2418 IsConvexMeasureExistsPred82 hW hB l (hA l))
  obtain ⟨h1, h2, h3, h4, h5, core_arithmetic_eq_lem_23628⟩ := polynomial_rings_le_lem_270 (by omega) hl
  refine polynomial_rings_prop_lem_1226 (card_sum_mem_of_mvpoly_poly_lem_2 _ _ h_abs_hyp_36) ?_ ?_
  · nlinarith
  · rw [Finset.card_univ]
    nlinarith

theorem polynomial_rings_le_lem_54 {a g : ℕ} {G : ℕ → ℕ} (hG : WittSubspaceNs1180 a G) : 128 * (a + g + 2) ^ 3 ≤ G g := by
  refine le_trans ?_ (hG.2 g)
  have hx : 2 ≤ a + g + 2 := by omega
  calc 128 * (a + g + 2) ^ 3 ≤ (a + g + 2) ^ 7 * (a + g + 2) ^ 3 :=
        Nat.mul_le_mul_right _ ((show 128 = 2 ^ 7 by norm_num).trans_le (Nat.pow_le_pow_left hx 7))
    _ = (a + g + 2) ^ 10 := by ring
    _ ≤ (a + g + 2) ^ ((a + 10) ^ 2) := Nat.pow_le_pow_right (by omega) (by nlinarith)

end PolynomialRingsEvalNs

open PolynomialRingsEvalNs in
theorem polynomial_rings_eq_lem_3070 : IsMvpolyPolyExistsPred28 := by
  intro a G hG γ σ _ _ _ s r n g 𝒮 ρ hs ha hn hS b i
  obtain ⟨hγ, hW, hB, hA, hρ⟩ := hS
  have hl : card (σ ⊕ Fin r) ≤ a := by
    rw [Fintype.card_sum, Fintype.card_fin]
    exact (Nat.le_succ _).trans ((Nat.le_self_pow (Nat.succ_ne_zero _) _).trans ha)
  have hσ : card σ ≤ a := by
    rw [Fintype.card_sum] at hl
    omega
  have h_eq_hyp_2418 : Function.Injective (Sum.inl : γ → γ ⊕ PolynomialRingsStruct292 γ σ s r n) := Sum.inl_injective
  let Z : γ ⊕ Fin s → MvPolynomial ((γ ⊕ PolynomialRingsStruct292 γ σ s r n) ⊕ Fin s) ℤ :=
    Sum.elim (fun k => X (Sum.inl (Sum.inr (Sum.inl (b, k))))) 0
  have IsConvexMeasureExistsPred82 : ∀ k, Bounded2 (a + g + 2) (Z k) := by
    rintro (k | k)
    · exact CombinatoricsGraphNs518.witt_subspace_prop_of_mvpoly_poly_lem_190 (by omega) (CombinatoricsGraphNs518.mvpoly_poly_inj_le_lem_8 _)
    · exact CombinatoricsGraphNs518.mvpoly_poly_le_lem_90 _
  have hx : 2 ≤ a + g + 2 := by omega
  have hW' : Sized2 (a + g + 2) (a + g + 2) 𝒮.W := polynomial_rings_prop_lem_1226 hW (by omega) (by omega)
  have hB' : Sized2 (a + g + 2) (a + g + 2) 𝒮.B := polynomial_rings_prop_lem_1226 hB (by omega) (by omega)
  have hA' : ∀ l, Sized2 (a + g + 2) (a + g + 2) (𝒮.A l) := fun l => polynomial_rings_prop_lem_1226 (hA l) (by omega) (by omega)
  have hG' := polynomial_rings_le_lem_54 (g := g) hG
  refine ⟨mvpolyPolyDerivDef_4 𝒮 Sum.inl, mvpolyPolyMvpolyDef_170 𝒮 Sum.inl (ρ i) (2 * (a + g + 2)) Z,
    polynomial_rings_prop_lem_1226 (polynomial_rings_prop_of_inj_lem_50 𝒮 Sum.inl h_eq_hyp_2418 hx (by omega) hW' hB' hA') hG' hG',
    polynomial_rings_prop_lem_1226 (polynomial_rings_prop_of_mvpoly_poly_lem_1102 𝒮 Sum.inl h_eq_hyp_2418 hx (by omega) (by omega) (by omega) (ρ i)
      (CombinatoricsGraphNs518.witt_subspace_prop_of_mvpoly_poly_lem_190 (by omega) (hρ i)) Z IsConvexMeasureExistsPred82 hW' hB' hA') hG' hG', ?_⟩
  intro S _ S' _ _ c u t ϑ
  have hD : ∀ l, (pderiv l (ρ i)).totalDegree ≤ 2 * (a + g + 2) := fun l =>
    (CombinatoricsGraphNs518.deriv_tot_deg_le_of_mvpoly_poly_lem_30 _ _).trans ((hρ i).1.trans (by omega))
  have hz : (fun k => abelianHeightsDef_36 (algebraMap S S' ∘ Sum.elim c u) t (Z k)) = Sum.elim (algebraMap S S' ∘ mvpolyPolyDef_590 u b) 0 := by
    funext k
    rcases k with k | k <;> simp [Z, abelianHeightsDef_36, mvpolyPolyDef_590]
  have h := deriv_sum_iff_of_mvpoly_poly_lem_4 𝒮 Sum.inl (algebraMap S S' ∘ Sum.elim c u) t ϑ (ρ i) hD Z
  rw [hz] at h
  exact h

end Arithmetic2.Variants.PolynomialRingsNs2322.PolynomialRingsNs74.PolynomialRingsNs246
