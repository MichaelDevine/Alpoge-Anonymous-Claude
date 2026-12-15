module
public import Proofs.PolynomialRings.LogCotangentMvpolyPoly402
public import Proofs.CombinatoricsGraph.EffectiveFormMvpolyPolySuppPart2

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.PolynomialRingsNs796
open MvPolynomial Arithmetic2.V.EffectiveForm

theorem artin_galois_prop_lem_3028 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : AlgOfSize g y x) : AlgOfSize g' y x := by
  obtain ⟨H, hH, hb, hz⟩ := hx
  exact ⟨H, hH, (combinatorics_graph_eq_lem_6106 (Option τ) Unit g g' H H).1 h hb, hz⟩

theorem witt_subspace_eq_of_mvpoly_poly_lem_132 {σ K L : Type} [CommRing K] [CommRing L] (f : K →+* L) (y : σ → K)
    (H : MvPolynomial σ ℤ) : aeval (f ∘ y) H = f (aeval y H) := by
  induction H using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

theorem combinatorics_graph_prop_lem_1130 {τ K L : Type} [CommRing K] [CommRing L] (f : K →+* L) (hf : Function.Injective f)
    {y : τ → K} {x : K} {g : ℕ} (h : AlgOfSize g (f ∘ y) (f x)) : AlgOfSize g y x := by
  obtain ⟨H, hH, hb, hz⟩ := h
  refine ⟨H, hH, hb, hf ?_⟩
  have e : (fun o : Option τ => o.elim (f x) (f ∘ y)) = f ∘ fun o : Option τ => o.elim x y := by
    funext o; cases o <;> rfl
  rw [map_zero, ← witt_subspace_eq_of_mvpoly_poly_lem_132, ← e]
  exact hz

namespace PolynomialRingsNs664

variable {K : Type} [Field K] [CharZero K] {J ι : Type}

def polynomialRingsDef_196 (A : Finset J) (T' : Finset ι) : Set (J ⊕ ι) :=
  Sum.inl '' (A : Set J) ∪ Sum.inr '' (T' : Set ι)

theorem polynomial_rings_eq_lem_5016 (Y : J → K) (ξ : ι → K) (A : Finset J) (T' : Finset ι) :
    Sum.elim Y ξ '' polynomialRingsDef_196 A T' = Set.range (Sum.elim (fun j : A => Y j) fun t : T' => ξ t) := by
  ext z
  simp only [polynomialRingsDef_196, Set.image_union, Set.image_image, Sum.elim_inl, Sum.elim_inr, Set.Sum.elim_range,
    Set.mem_union, Set.mem_image, Set.mem_range, Finset.mem_coe, Subtype.exists, exists_prop]

theorem polynomial_rings_eq_lem_6418 (Y : J → K) (ξ : ι → K) (A : Finset J) (T' : Finset ι)
    (h : AlgebraicIndepOn ℚ (Sum.elim Y ξ) (polynomialRingsDef_196 A T')) :
    AlgebraicIndependent ℚ (Sum.elim (fun j : A => Y j) fun t : T' => ξ t) := by
  let g : A ⊕ T' → polynomialRingsDef_196 A T' := Sum.elim (fun j => ⟨Sum.inl j, Or.inl ⟨j, j.2, rfl⟩⟩)
    (fun t => ⟨Sum.inr t, Or.inr ⟨t, t.2, rfl⟩⟩)
  have hg : Function.Injective g := by
    rintro (a | a) (b | b) hab <;> have h := congrArg Subtype.val hab <;>
      simp only [g, Sum.elim_inl, Sum.elim_inr] at h
    · exact congrArg Sum.inl (Subtype.ext (Sum.inl.inj h))
    · exact (Sum.inl_ne_inr h).elim
    · exact (Sum.inr_ne_inl h).elim
    · exact congrArg Sum.inr (Subtype.ext (Sum.inr.inj h))
  convert h.comp g hg using 1
  funext z
  rcases z with z | z <;> rfl

end PolynomialRingsNs664

open PolynomialRingsNs664 in
theorem sum_exists_lem {K : Type} [Field K] [CharZero K] {γ ι : Type} [Fintype γ] [Fintype ι] (Y : γ → K)
    (ξ : ι → K) :
    ∃ (U : Finset γ) (T : Finset ι), AlgebraicIndependent ℚ (Sum.elim (fun u : U => Y u) fun t : T => ξ t) ∧
      (∀ j, IsAlgebraic (Algebra.adjoin ℚ (Set.range fun u : U => Y u)) (Y j)) ∧
      ∀ i, IsAlgebraic (Algebra.adjoin ℚ (Set.range (Sum.elim (fun u : U => Y u) fun t : T => ξ t))) (ξ i) := by
  classical
  obtain ⟨A, hA, h_step_hyp_4738⟩ := Finset.exists_max_image
    (Finset.univ.filter fun A : Finset γ => AlgebraicIndepOn ℚ (Sum.elim Y ξ) (polynomialRingsDef_196 A ∅)) Finset.card
    ⟨∅, Finset.mem_filter.2 ⟨Finset.mem_univ _, by
      simp only [polynomialRingsDef_196, Finset.coe_empty, Set.image_empty, Set.union_empty]
      exact algebraicIndependent_empty_type⟩⟩
  have h_submodule_hyp_62 : AlgebraicIndepOn ℚ (Sum.elim Y ξ) (polynomialRingsDef_196 A ∅) := (Finset.mem_filter.1 hA).2
  have h_step_hyp_19808 : ∀ j, IsAlgebraic (Algebra.adjoin ℚ (Set.range fun u : A => Y u)) (Y j) := by
    intro j
    have hr : Set.range (fun j : A => Y j) = Sum.elim Y ξ '' polynomialRingsDef_196 A ∅ := by
      rw [polynomial_rings_eq_lem_5016]; ext z; simp
    by_cases hj : j ∈ A
    · exact isAlgebraic_algebraMap (⟨Y j, Algebra.subset_adjoin ⟨⟨j, hj⟩, rfl⟩⟩ :
        Algebra.adjoin ℚ (Set.range fun j : A => Y j))
    · by_contra matrix_linear_mem_lem_1702
      have h_mem_hyp_2722 : AlgebraicIndepOn ℚ (Sum.elim Y ξ) (polynomialRingsDef_196 (insert j A) ∅) := by
        have : polynomialRingsDef_196 (insert j A) (∅ : Finset ι) = insert (Sum.inl j) (polynomialRingsDef_196 A ∅) := by
          simp [polynomialRingsDef_196, Set.image_insert_eq]
        rw [this]
        exact h_submodule_hyp_62.insert (by rw [← hr]; exact matrix_linear_mem_lem_1702)
      have := h_step_hyp_4738 (insert j A) (Finset.mem_filter.2 ⟨Finset.mem_univ _, h_mem_hyp_2722⟩)
      rw [Finset.card_insert_of_notMem hj] at this
      omega
  obtain ⟨B, h_mem_hyp_1060, hBmax⟩ := Finset.exists_max_image
    (Finset.univ.filter fun B : Finset ι => AlgebraicIndepOn ℚ (Sum.elim Y ξ) (polynomialRingsDef_196 A B)) Finset.card
    ⟨∅, Finset.mem_filter.2 ⟨Finset.mem_univ _, h_submodule_hyp_62⟩⟩
  have hBi : AlgebraicIndepOn ℚ (Sum.elim Y ξ) (polynomialRingsDef_196 A B) := (Finset.mem_filter.1 h_mem_hyp_1060).2
  refine ⟨A, B, polynomial_rings_eq_lem_6418 Y ξ A B hBi, h_step_hyp_19808, fun i => ?_⟩
  by_cases hi : i ∈ B
  · exact isAlgebraic_algebraMap (⟨ξ i, Algebra.subset_adjoin ⟨Sum.inr ⟨i, hi⟩, rfl⟩⟩ :
      Algebra.adjoin ℚ (Set.range (Sum.elim (fun u : A => Y u) fun t : B => ξ t)))
  · by_contra matrix_linear_mem_lem_1702
    have h_mem_hyp_2722 : AlgebraicIndepOn ℚ (Sum.elim Y ξ) (polynomialRingsDef_196 A (insert i B)) := by
      have : polynomialRingsDef_196 A (insert i B) = insert (Sum.inr i) (polynomialRingsDef_196 A B) := by
        simp [polynomialRingsDef_196, Set.image_insert_eq, Set.union_insert]
      rw [this]
      exact hBi.insert (by rw [polynomial_rings_eq_lem_5016]; exact matrix_linear_mem_lem_1702)
    have := hBmax (insert i B) (Finset.mem_filter.2 ⟨Finset.mem_univ _, h_mem_hyp_2722⟩)
    rw [Finset.card_insert_of_notMem hi] at this
    omega

theorem polynomial_rings_eq_of_mvpoly_poly_lem_666 {β Ω E : Type} [CommRing Ω] [CommRing E] [Algebra E Ω]
    (H : MvPolynomial (Option β) ℤ) (a : Ω) (v : β → Ω) :
    ((optionEquivLeft ℤ β H).map (MvPolynomial.map (Int.castRingHom E))).eval₂ (aeval v).toRingHom a =
      aeval (fun o : Option β => o.elim a v) H := by
  induction H using MvPolynomial.induction_on with
  | C n =>
    rw [optionEquivLeft_C, Polynomial.map_C, Polynomial.eval₂_C]
    simp
  | add p q hp hq => simp only [map_add, Polynomial.map_add, Polynomial.eval₂_add, hp, hq]
  | mul_X p o hp =>
    cases o <;> simp_all [Polynomial.map_mul, Polynomial.eval₂_mul, optionEquivLeft_X_none, optionEquivLeft_X_some]

theorem mvpoly_poly_eq_lem_1934 {E L γ ι : Type} [Field E] [Field L] [Algebra E L] (c : γ → E) (y : ι → L)
    (f : MvPolynomial (γ ⊕ ι) ℤ) :
    aeval y (aeval (Sum.elim (fun j => C (c j)) X) f : MvPolynomial ι E) =
      aeval (Sum.elim (fun j => algebraMap E L (c j)) y) f := by
  induction f using MvPolynomial.induction_on with
  | C n => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => cases i <;> simp [hp]

theorem polynomial_rings_eq_zero_of_mvpoly_poly_lem_262 {E K₀ γ ι : Type} [Field E] [Field K₀] [Algebra E K₀] (c : γ → E) (h_poly_hyp_58 : ι → K₀)
    (x : ι → E) (h : PolynomialRingsNs808 E h_poly_hyp_58 x) (f : MvPolynomial (γ ⊕ ι) ℤ)
    (hf : aeval (Sum.elim (fun j => algebraMap E K₀ (c j)) h_poly_hyp_58) f = 0) : aeval (Sum.elim c x) f = 0 := by
  have h1 := h _ ((mvpoly_poly_eq_lem_1934 c h_poly_hyp_58 f).trans hf)
  rw [mvpoly_poly_eq_lem_1934 c x f] at h1
  simpa using h1

end Corollaries.LogCotangent.PolynomialRingsNs796
