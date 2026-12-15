module

public import Proofs.PolynomialRings.PolynomialRingsNs1946PolynomialRingsNe
public import Proofs.ArtinGalois.ArtinGaloisNs1256ArtinGaloisMem
public import Proofs.ArtinGalois.ArtinGaloisNs1152WittSubspaceLe

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights.MatrixLinearNs2836.PolynomialRingsNs1946

open MvPolynomial Arithmetic2.V.EffectiveForm
open scoped IntermediateField.algebraAdjoinAdjoin

private theorem artin_galois_eq_lem_5918 (E : ArtinGaloisNs758) (L : Type) [Field L] [CharZero L] [Algebra E.K L] (X : L)
    (hX : Transcendental E.K X) :
    AlgebraicIndependent ℚ (fun o : Option E.τ => o.elim X fun i => algebraMap E.K L (E.y i)) := by
  have hy : AlgebraicIndependent ℚ (fun i => algebraMap E.K L (E.y i)) :=
    E.indep.map' (f := IsScalarTower.toAlgHom ℚ E.K L) (algebraMap E.K L).injective
  refine AlgebraicIndependent.option_iff.mpr ⟨hy, fun halg => hX ?_⟩
  obtain ⟨p, hp0, hpX⟩ := halg
  have hle : Algebra.adjoin ℚ (Set.range fun i => algebraMap E.K L (E.y i)) ≤
      (IsScalarTower.toAlgHom ℚ E.K L).range :=
    Algebra.adjoin_le (by rintro _ ⟨i, rfl⟩; exact ⟨E.y i, rfl⟩)
  have hlift : p.map (algebraMap _ L) ∈ Polynomial.lifts (algebraMap E.K L) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro n
    rw [Polynomial.coeff_map]
    obtain ⟨k, hk⟩ := hle (p.coeff n).2
    exact ⟨k, hk⟩
  obtain ⟨q, hq⟩ := (Polynomial.mem_lifts _).mp hlift
  refine ⟨q, fun h0 => hp0 ?_, ?_⟩
  · rw [h0, Polynomial.map_zero] at hq
    exact Polynomial.map_injective (algebraMap _ L) (fun a b h => Subtype.ext h)
      (by rw [← hq, Polynomial.map_zero])
  · rw [Polynomial.aeval_def, ← Polynomial.eval_map, hq, Polynomial.eval_map, ← Polynomial.aeval_def]
    exact hpX

private theorem artin_galois_eq_lem_8608 {τ K L : Type} [CommRing K] [CommRing L] (φ : K →+* L) {g : ℕ} {y : τ → K}
    {x : K} (h : AlgOfSize g y x) : AlgOfSize g (fun i => φ (y i)) (φ x) := by
  obtain ⟨H, h0, hb, he⟩ := h
  refine ⟨H, h0, hb, ?_⟩
  have hf : (fun o : Option τ => o.elim (φ x) fun i => φ (y i)) = fun o => φ.toIntAlgHom (o.elim x y) := by
    funext o; cases o <;> rfl
  rw [hf, ← MvPolynomial.comp_aeval_apply, he, map_zero]

private theorem artin_galois_iff_lem_24 {L : Type} [Field L] [CharZero L] {r : ℕ} (t : Fin r → L) (x : L) :
    x ∈ (AlgebraicIndependent.matroid ℚ L).closure (Set.range t) ↔ x ∈ algebraicClosure (gen t) L := by
  rw [AlgebraicIndependent.matroid_closure_eq, SetLike.mem_coe, Subalgebra.mem_algebraicClosure,
    mem_algebraicClosure_iff, ← IntermediateField.isAlgebraic_adjoin_iff]

private theorem artin_galois_mem_lem_510 {L τ : Type} [Field L] [CharZero L] {r g : ℕ} (t : Fin r → L) (y : τ → L)
    (hyi : AlgebraicIndependent ℚ y) (hy : ∀ i, y i ∈ algebraicClosure (gen t) L) {x : L}
    (hx : AlgOfSize g y x) : x ∈ algebraicClosure (gen t) L := by
  have h1 : x ∈ (AlgebraicIndependent.matroid ℚ L).closure (Set.range y) := by
    rw [AlgebraicIndependent.matroid_closure_eq, SetLike.mem_coe, Subalgebra.mem_algebraicClosure]
    exact PolynomialRingsNs10.ArtinGaloisNs1152.artin_galois_prop_lem_1890 hyi hx
  have hsub : Set.range y ⊆ (AlgebraicIndependent.matroid ℚ L).closure (Set.range t) := by
    rintro _ ⟨i, rfl⟩; exact (artin_galois_iff_lem_24 t _).mpr (hy i)
  have h2 := ((AlgebraicIndependent.matroid ℚ L).closure_subset_closure hsub).trans
    ((AlgebraicIndependent.matroid ℚ L).closure_closure (Set.range t)).subset h1
  exact (artin_galois_iff_lem_24 t x).mp h2

private theorem artin_galois_le_lem_2728 {L : Type} [Field L] [CharZero L] {r : ℕ} (t : Fin r → L) (f : Option Unit → L)
    (hf : AlgebraicIndependent ℚ f) (hs : ∀ o, f o ∈ algebraicClosure (gen t) L) : 2 ≤ r := by
  classical
  have coeff_ne_zero_of_val_lem : f none ≠ f (some ()) := fun h => by simpa using hf.injective h
  have hI : (AlgebraicIndependent.matroid ℚ L).Indep (Set.range f) := by
    rw [AlgebraicIndependent.matroid_indep_iff]
    exact hf.to_subtype_range
  have hsub : Set.range f ⊆ (AlgebraicIndependent.matroid ℚ L).closure (Set.range t) := by
    rintro _ ⟨o, rfl⟩; exact (artin_galois_iff_lem_24 t _).mpr (hs o)
  have h_step_hyp_18170 : ({f none, f (some ())} : Set L) ⊆ Set.range f := by
    intro z hz
    rcases hz with rfl | rfl
    · exact ⟨none, rfl⟩
    · exact ⟨some (), rfl⟩
  have h_step_hyp_39036 : (Set.range t).encard ≤ r := by
    rw [← Set.image_univ, ← Finset.coe_univ, ← Finset.coe_image, Set.encard_coe_eq_coe_finsetCard]
    exact_mod_cast Finset.card_image_le.trans (by simp)
  have h2 : ((2 : ℕ) : ℕ∞) ≤ r := by
    calc ((2 : ℕ) : ℕ∞) = ({f none, f (some ())} : Set L).encard := (Set.encard_pair coeff_ne_zero_of_val_lem).symm
      _ ≤ (Set.range f).encard := Set.encard_le_encard h_step_hyp_18170
      _ ≤ (AlgebraicIndependent.matroid ℚ L).eRk ((AlgebraicIndependent.matroid ℚ L).closure (Set.range t)) :=
        hI.encard_le_eRk_of_subset hsub
      _ = (AlgebraicIndependent.matroid ℚ L).eRk (Set.range t) := Matroid.eRk_closure_eq _ _
      _ ≤ (Set.range t).encard := Matroid.eRk_le_encard _ _
      _ ≤ r := h_step_hyp_39036
  exact_mod_cast h2

public theorem artin_galois_mem_lem_946 : IsPolynomialRingsNeZeroPred38 := by
  intro E L _ _ _ X hX
  refine ⟨artin_galois_eq_lem_5918 E L X hX, ?_⟩
  intro _ g ι w i₀ r t hw hc ht h_card_eq_hyp_30 h_step_hyp_20642
  have hint : ∀ x, IsIntegral (Algebra.adjoin (gen (Empty.elim : Empty → L)) (Set.range t)) x →
      x ∈ algebraicClosure (gen t) L := fun x h => by
    rw [mem_algebraicClosure_iff]; exact ArtinGaloisNs1256.artin_galois_prop_lem_730 h
  have hc' : algebraMap E.K L (w i₀) ≠ 0 := (map_ne_zero _).mpr hc
  have h_step_hyp_61424 : X ≠ 0 := fun h => hX (by rw [h]; exact isAlgebraic_zero)
  have ha := hint _ h_card_eq_hyp_30
  have hy : ∀ i, algebraMap E.K L (E.y i) ∈ algebraicClosure (gen t) L := fun i => by
    have hb := hint _ (h_step_hyp_20642 i)
    have he : algebraMap E.K L (E.y i) =
        X * algebraMap E.K L (w i₀) * algebraMap E.K L (E.y i) * (X * algebraMap E.K L (w i₀))⁻¹ := by
      rw [mul_comm (X * algebraMap E.K L (w i₀)) (algebraMap E.K L (E.y i)),
        mul_inv_cancel_right₀ (mul_ne_zero h_step_hyp_61424 hc')]
    rw [he]; exact mul_mem hb (inv_mem ha)
  have hind := artin_galois_eq_lem_5918 E L X hX
  have hyi : AlgebraicIndependent ℚ (fun i => algebraMap E.K L (E.y i)) :=
    (AlgebraicIndependent.option_iff.mp hind).1
  have hw' : ∀ l, algebraMap E.K L (w l) ∈ algebraicClosure (gen t) L := fun l =>
    artin_galois_mem_lem_510 t _ hyi hy (artin_galois_eq_lem_8608 (algebraMap E.K L) (hw l))
  have hXm : X ∈ algebraicClosure (gen t) L := by
    have he : X = X * algebraMap E.K L (w i₀) * (algebraMap E.K L (w i₀))⁻¹ := by
      rw [mul_inv_cancel_right₀ hc']
    rw [he]; exact mul_mem ha (inv_mem (hw' i₀))
  have halg : ∀ x, x ∈ algebraicClosure (gen t) L → IsAlgebraic (gen t) x := fun x h =>
    (mem_algebraicClosure_iff).mp h
  refine ⟨?_, halg _ hXm, fun l => halg _ (mul_mem hXm (hw' l))⟩
  obtain ⟨i⟩ := ‹Nonempty E.τ›
  have hinj : Function.Injective (fun o : Option Unit => o.map fun _ => i) := by
    intro a b h
    rcases a with _ | ⟨⟨⟩⟩ <;> rcases b with _ | ⟨⟨⟩⟩
    · rfl
    · exact absurd h (by simp)
    · exact absurd h (by simp)
    · rfl
  have hcomp := hind.comp _ hinj
  refine artin_galois_le_lem_2728 t _ hcomp fun o => ?_
  rcases o with _ | ⟨⟨⟩⟩
  · show X ∈ algebraicClosure (gen t) L
    exact hXm
  · show algebraMap E.K L (E.y i) ∈ algebraicClosure (gen t) L
    exact hy i

end Arithmetic2.AbelianHeights.MatrixLinearNs2836.PolynomialRingsNs1946
