module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace46
public import Proofs.MvPolynomial.MvpolyPolyMatrix83

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294.AuxNs2500
open MvPolynomial aux_sym_5167.V.aux_sym_7037

theorem aux_sym_10705 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : aux_sym_9536 g y x) : aux_sym_9536 g' y x := by
  obtain ⟨H, hH, hb, hz⟩ := hx
  exact ⟨H, hH, (aux_lem_31905 (Option τ) Unit g g' H H).1 h hb, hz⟩

theorem aeval_eq_of_mvpoly_ring_hom_lem_9 {σ K L : Type} [CommRing K] [CommRing L] (f : K →+* L) (y : σ → K)
    (H : MvPolynomial σ ℤ) : aeval (f ∘ y) H = f (aeval y H) := by
  induction H using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

theorem of_ring_hom_lem_156 {τ K L : Type} [CommRing K] [CommRing L] (f : K →+* L) (hf : Function.Injective f)
    {y : τ → K} {x : K} {g : ℕ} (h : aux_sym_9536 g (f ∘ y) (f x)) : aux_sym_9536 g y x := by
  obtain ⟨H, hH, hb, hz⟩ := h
  refine ⟨H, hH, hb, hf ?_⟩
  have e : (fun o : Option τ => o.elim (f x) (f ∘ y)) = f ∘ fun o : Option τ => o.elim x y := by
    funext o; cases o <;> rfl
  rw [map_zero, ← aeval_eq_of_mvpoly_ring_hom_lem_9, ← e]
  exact hz

namespace MvpolyPolyNs26

variable {K : Type} [Field K] [CharZero K] {J ι : Type}

def finsetDef_66 (A : Finset J) (T' : Finset ι) : Set (J ⊕ ι) :=
  Sum.inl '' (A : Set J) ∪ Sum.inr '' (T' : Set ι)

theorem eq_of_finset_lem_286 (Y : J → K) (ξ : ι → K) (A : Finset J) (T' : Finset ι) :
    Sum.elim Y ξ '' finsetDef_66 A T' = Set.range (Sum.elim (fun j : A => Y j) fun t : T' => ξ t) := by
  ext z
  simp only [finsetDef_66, Set.image_union, Set.image_image, Sum.elim_inl, Sum.elim_inr, Set.Sum.elim_range,
    Set.mem_union, Set.mem_image, Set.mem_range, Finset.mem_coe, Subtype.exists, exists_prop]

theorem of_finset_lem_349 (Y : J → K) (ξ : ι → K) (A : Finset J) (T' : Finset ι)
    (h : AlgebraicIndepOn ℚ (Sum.elim Y ξ) (finsetDef_66 A T')) :
    AlgebraicIndependent ℚ (Sum.elim (fun j : A => Y j) fun t : T' => ξ t) := by
  let g : A ⊕ T' → finsetDef_66 A T' := Sum.elim (fun j => ⟨Sum.inl j, Or.inl ⟨j, j.2, rfl⟩⟩)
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

end MvpolyPolyNs26

open MvpolyPolyNs26 in
theorem aux_lem_44 {K : Type} [Field K] [CharZero K] {γ ι : Type} [Fintype γ] [Fintype ι] (Y : γ → K)
    (ξ : ι → K) :
    ∃ (U : Finset γ) (T : Finset ι), AlgebraicIndependent ℚ (Sum.elim (fun u : U => Y u) fun t : T => ξ t) ∧
      (∀ j, IsAlgebraic (Algebra.adjoin ℚ (Set.range fun u : U => Y u)) (Y j)) ∧
      ∀ i, IsAlgebraic (Algebra.adjoin ℚ (Set.range (Sum.elim (fun u : U => Y u) fun t : T => ξ t))) (ξ i) := by
  classical
  obtain ⟨A, hA, h_step_4156⟩ := Finset.exists_max_image
    (Finset.univ.filter fun A : Finset γ => AlgebraicIndepOn ℚ (Sum.elim Y ξ) (finsetDef_66 A ∅)) Finset.card
    ⟨∅, Finset.mem_filter.2 ⟨Finset.mem_univ _, by
      simp only [finsetDef_66, Finset.coe_empty, Set.image_empty, Set.union_empty]
      exact algebraicIndependent_empty_type⟩⟩
  have h_step_51209 : AlgebraicIndepOn ℚ (Sum.elim Y ξ) (finsetDef_66 A ∅) := (Finset.mem_filter.1 hA).2
  have h_step_17531 : ∀ j, IsAlgebraic (Algebra.adjoin ℚ (Set.range fun u : A => Y u)) (Y j) := by
    intro j
    have hr : Set.range (fun j : A => Y j) = Sum.elim Y ξ '' finsetDef_66 A ∅ := by
      rw [eq_of_finset_lem_286]; ext z; simp
    by_cases hj : j ∈ A
    · exact isAlgebraic_algebraMap (⟨Y j, Algebra.subset_adjoin ⟨⟨j, hj⟩, rfl⟩⟩ :
        Algebra.adjoin ℚ (Set.range fun j : A => Y j))
    · by_contra aux_sym_6778
      have h_step_35346 : AlgebraicIndepOn ℚ (Sum.elim Y ξ) (finsetDef_66 (insert j A) ∅) := by
        have : finsetDef_66 (insert j A) (∅ : Finset ι) = insert (Sum.inl j) (finsetDef_66 A ∅) := by
          simp [finsetDef_66, Set.image_insert_eq]
        rw [this]
        exact h_step_51209.insert (by rw [← hr]; exact aux_sym_6778)
      have := h_step_4156 (insert j A) (Finset.mem_filter.2 ⟨Finset.mem_univ _, h_step_35346⟩)
      rw [Finset.card_insert_of_notMem hj] at this
      omega
  obtain ⟨B, h_step_13224, hBmax⟩ := Finset.exists_max_image
    (Finset.univ.filter fun B : Finset ι => AlgebraicIndepOn ℚ (Sum.elim Y ξ) (finsetDef_66 A B)) Finset.card
    ⟨∅, Finset.mem_filter.2 ⟨Finset.mem_univ _, h_step_51209⟩⟩
  have hBi : AlgebraicIndepOn ℚ (Sum.elim Y ξ) (finsetDef_66 A B) := (Finset.mem_filter.1 h_step_13224).2
  refine ⟨A, B, of_finset_lem_349 Y ξ A B hBi, h_step_17531, fun i => ?_⟩
  by_cases hi : i ∈ B
  · exact isAlgebraic_algebraMap (⟨ξ i, Algebra.subset_adjoin ⟨Sum.inr ⟨i, hi⟩, rfl⟩⟩ :
      Algebra.adjoin ℚ (Set.range (Sum.elim (fun u : A => Y u) fun t : B => ξ t)))
  · by_contra aux_sym_6778
    have h_step_35346 : AlgebraicIndepOn ℚ (Sum.elim Y ξ) (finsetDef_66 A (insert i B)) := by
      have : finsetDef_66 A (insert i B) = insert (Sum.inr i) (finsetDef_66 A B) := by
        simp [finsetDef_66, Set.image_insert_eq, Set.union_insert]
      rw [this]
      exact hBi.insert (by rw [eq_of_finset_lem_286]; exact aux_sym_6778)
    have := hBmax (insert i B) (Finset.mem_filter.2 ⟨Finset.mem_univ _, h_step_35346⟩)
    rw [Finset.card_insert_of_notMem hi] at this
    omega

theorem aeval_eval_of_mvpoly_lem_8 {β Ω E : Type} [CommRing Ω] [CommRing E] [Algebra E Ω]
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

theorem aeval_of_mvpoly_lem_78 {E L γ ι : Type} [Field E] [Field L] [Algebra E L] (c : γ → E) (y : ι → L)
    (f : MvPolynomial (γ ⊕ ι) ℤ) :
    aeval y (aeval (Sum.elim (fun j => C (c j)) X) f : MvPolynomial ι E) =
      aeval (Sum.elim (fun j => algebraMap E L (c j)) y) f := by
  induction f using MvPolynomial.induction_on with
  | C n => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => cases i <;> simp [hp]

theorem aeval_eq_zero_of_mvpoly_alg_hom_lem_7 {E K₀ γ ι : Type} [Field E] [Field K₀] [Algebra E K₀] (c : γ → E) (h_step_30717 : ι → K₀)
    (x : ι → E) (h : AuxNs2546 E h_step_30717 x) (f : MvPolynomial (γ ⊕ ι) ℤ)
    (hf : aeval (Sum.elim (fun j => algebraMap E K₀ (c j)) h_step_30717) f = 0) : aeval (Sum.elim c x) f = 0 := by
  have h1 := h _ ((aeval_of_mvpoly_lem_78 c h_step_30717 f).trans hf)
  rw [aeval_of_mvpoly_lem_78 c x f] at h1
  simpa using h1

end AuxNs3019.AuxNs3294.AuxNs2500
