module
public import Proofs.ArtinGalois.AbelianHeightsMvpolyPoly572

@[expose] public section

namespace Arithmetic2.AbelianHeights

open MvPolynomial

private noncomputable def suppCoeffMvpolyDef_2 {n : ℕ} (f : MvPolynomial (Fin n) ℤ) : PolynomialRingsNs810 :=
  f.support.toList.map fun m => (List.ofFn fun i : Fin n => m i, f.coeff m)

private theorem polynomial_rings_eq_lem_6106 {n : ℕ} (m : Fin n →₀ ℕ) (i : Fin n) :
    (List.ofFn fun j : Fin n => m j).getD i 0 = m i := by
  simp

private theorem polynomial_rings_eq_of_mvpoly_poly_lem_766 {n : ℕ} (f : MvPolynomial (Fin n) ℤ) :
    (suppCoeffMvpolyDef_2 f).mvpolyPolyProdDef n = f := by
  unfold suppCoeffMvpolyDef_2 PolynomialRingsNs810.mvpolyPolyProdDef
  rw [List.map_map, Finset.sum_map_toList]
  conv_rhs => rw [f.as_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [Function.comp_apply, polynomial_rings_eq_lem_6106, monomial_eq]
  rw [Finsupp.prod_fintype _ _ (fun i => pow_zero (X i : MvPolynomial (Fin n) ℤ))]

private theorem polynomial_rings_eq_of_mvpoly_poly_lem_1206 {n : ℕ} (f : MvPolynomial (Fin n) ℤ) :
    ∀ t ∈ suppCoeffMvpolyDef_2 f, ∃ m ∈ f.support, ∀ i : Fin n, t.1.getD i 0 = m i := by
  intro t ht
  obtain ⟨m, hm, rfl⟩ := List.mem_map.1 ht
  exact ⟨m, Finset.mem_toList.1 hm, polynomial_rings_eq_lem_6106 m⟩

private theorem polynomial_rings_eq_zero_of_mvpoly_poly_lem_120 (h_step_hyp_37732 : MatrixLinearNs2574) {n : ℕ} :
    ∀ (l : List PolynomialRingsNs810) (f : MvPolynomial (Fin n) ℤ),
      f ∈ Ideal.ofList (l.map (PolynomialRingsNs810.mvpolyPolyProdDef n)) →
      ∃ cs : List PolynomialRingsNs810, cs.length = l.length ∧ (PolynomialRingsNs810.polynomialRingsDef_58 (cs.zip l)).mvpolyPolyProdDef n = f
  | [], f, hf => by
    have core_arithmetic_eq_zero_lem_46 : f = 0 := by simpa [Ideal.ofList] using hf
    exact ⟨[], rfl, by simp [core_arithmetic_eq_zero_lem_46, PolynomialRingsNs810.polynomialRingsDef_58, PolynomialRingsNs810.mvpolyPolyProdDef]⟩
  | a :: l, f, hf => by
    have h_closed_hyp_32 : {x | x ∈ (a :: l).map (PolynomialRingsNs810.mvpolyPolyProdDef n)} =
        insert (a.mvpolyPolyProdDef n) {x | x ∈ l.map (PolynomialRingsNs810.mvpolyPolyProdDef n)} := by
      ext x
      simp
    rw [Ideal.ofList, h_closed_hyp_32, Ideal.mem_span_insert] at hf
    obtain ⟨b, z, hz, rfl⟩ := hf
    obtain ⟨cs, hlen, hcs⟩ := polynomial_rings_eq_zero_of_mvpoly_poly_lem_120 h_step_hyp_37732 l z hz
    refine ⟨suppCoeffMvpolyDef_2 b :: cs, by simp [hlen], ?_⟩
    have hsum := h_step_hyp_37732.2.2.2.2.2.2.2.2.2.1 n
    rw [hsum, List.zip_cons_cons, List.map_cons, List.sum_cons, ← hsum, hcs,
      polynomial_rings_eq_of_mvpoly_poly_lem_766]

theorem polynomial_rings_eq_lem_1232 : IsMvpolyPolyIdealExistsPred96 := fun h_step_hyp_37732 =>
  ⟨fun _ f => ⟨suppCoeffMvpolyDef_2 f, polynomial_rings_eq_of_mvpoly_poly_lem_766 f, polynomial_rings_eq_of_mvpoly_poly_lem_1206 f⟩,
    fun _ l f hf => polynomial_rings_eq_zero_of_mvpoly_poly_lem_120 h_step_hyp_37732 l f hf⟩

end Arithmetic2.AbelianHeights
