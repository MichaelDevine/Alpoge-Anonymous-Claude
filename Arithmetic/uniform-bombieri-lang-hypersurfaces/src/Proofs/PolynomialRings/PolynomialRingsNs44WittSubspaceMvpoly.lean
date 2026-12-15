module
public import Proofs.PolynomialRings.PolynomialRingsNs44MvpolyPoly944

@[expose] public section

namespace Arithmetic2.Variants.PolynomialRingsNs966.Field.PolynomialRingsNs44
open MvPolynomial Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.V.EffectiveForm.Field
open Fintype (card)

namespace PolynomialRingsNs956

theorem witt_subspace_prop_of_mvpoly_poly_lem_190 {g g' : ℕ} {α : Type} {P : MvPolynomial α ℤ} (h : g ≤ g') (hP : Bounded2 g P) :
    Bounded2 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

theorem polynomial_rings_prop_of_mvpoly_poly_lem_1020 {g : ℕ} {α β : Type} {f : α → β} (hf : Function.Injective f) {P : MvPolynomial α ℤ}
    (hP : Bounded2 g P) : Bounded2 g (rename f P) := by
  classical
  refine ⟨(totalDegree_rename_le f P).trans hP.1, ?_⟩
  rw [support_rename_of_injective hf,
    Finset.sum_image fun a _ b _ hab => Finsupp.mapDomain_injective hf hab]
  simpa only [coeff_rename_mapDomain f hf] using hP.2

theorem polynomial_rings_prop_lem_50 {g : ℕ} {τ τ' K : Type} [CommRing K] {y : τ → K} {y' : τ' → K} {x : K}
    (e : τ' ≃ τ) (hy : ∀ p, y' p = y (e p)) (hx : AlgOfSize g y x) : AlgOfSize g y' x := by
  obtain ⟨H, hH, hb, hz⟩ := hx
  have hinj : Function.Injective (Option.map e.symm) := Option.map_injective e.symm.injective
  refine ⟨rename (Option.map e.symm) H, ?_, polynomial_rings_prop_of_mvpoly_poly_lem_1020 hinj hb, ?_⟩
  · exact fun h => hH (rename_injective _ hinj (by rw [h, map_zero]))
  · rw [aeval_rename]
    convert hz using 3
    funext o
    cases o with
    | none => rfl
    | some t => simp [hy]

def bijDef_10 {σ : Type} (ν : Type) (S : MatrixLinearStateNs σ) : S.U ⊕ S.T → mvpolyPolyDef_944 ν S :=
  Sum.elim (fun u => ⟨.inl u, Finset.inl_mem_disjSum.2 u.2⟩)
    fun t => ⟨.inr (.inl t), Finset.inr_mem_disjSum.2 (Finset.mem_map_of_mem _ t.2)⟩

theorem inj_bij_eq_lem {σ : Type} (ν : Type) (S : MatrixLinearStateNs σ) : Function.Bijective (bijDef_10 ν S) := by
  constructor
  · refine Function.Injective.of_comp (f := Subtype.val) ?_
    have zmodDef_48 : Subtype.val ∘ bijDef_10 ν S = Sum.map Subtype.val (Sum.inl ∘ Subtype.val) := by
      funext p
      rcases p with p | p <;> rfl
    rw [zmodDef_48]
    exact Sum.map_injective.2 ⟨Subtype.val_injective, Sum.inl_injective.comp Subtype.val_injective⟩
  · rintro ⟨x, hx⟩
    rcases Finset.mem_disjSum.1 hx with ⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩
    · exact ⟨.inl ⟨a, ha⟩, rfl⟩
    · obtain ⟨t, ht, rfl⟩ := Finset.mem_map.1 hb
      exact ⟨.inr ⟨t, ht⟩, rfl⟩

theorem polynomial_rings_prop_of_mvpoly_poly_lem_1036 {g : ℕ} {σ ν : Type} {ρ : ν → MvPolynomial (σ ⊕ ν) ℤ} {S : MatrixLinearStateNs σ}
    (hρ : ∀ i, Bounded2 g (ρ i)) (hS : S.PolynomialRingsNs10 g) (i : S.γ ⊕ (σ ⊕ ν)) : Bounded2 g (mvpolyPolyMvpolyDef_418 ρ S i) := by
  rcases i with j | i | k
  · exact polynomial_rings_prop_of_mvpoly_poly_lem_1020 Sum.inl_injective (hS.2.1 j)
  · refine polynomial_rings_prop_of_mvpoly_poly_lem_1020 ?_ (hS.2.2 i)
    rintro (a | a) (b | b) h <;> simp_all
  · exact polynomial_rings_prop_of_mvpoly_poly_lem_1020 Sum.inr_injective (hρ k)

end PolynomialRingsNs956

open PolynomialRingsNs956 in
theorem polynomial_rings_eq_lem_5574 : IsMvpolyPolyLePred70 := by
  intro G hG g σ ν K _ _ _ _ _ _ ρ S w hcard hρ hS h_step_hyp_60436 h_step_hyp_10776
  refine ⟨fun j => ?_, fun l => ?_⟩
  · exact hG (2 * g) S.γ K S.U S.H (w ∘ .inl) (by have := hS.1; omega)
      (fun j _ => witt_subspace_prop_of_mvpoly_poly_lem_190 (by omega) (hS.2.1 j)) h_step_hyp_10776 j
  · have hsize := hG (2 * g) (S.γ ⊕ (σ ⊕ ν)) K (mvpolyPolyDef_944 ν S) (mvpolyPolyMvpolyDef_418 ρ S) w
      (by rw [Fintype.card_sum]; have := hS.1; omega)
      (fun i _ => witt_subspace_prop_of_mvpoly_poly_lem_190 (by omega) (polynomial_rings_prop_of_mvpoly_poly_lem_1036 hρ hS i)) h_step_hyp_60436 l
    refine polynomial_rings_prop_lem_50 (Equiv.ofBijective _ (inj_bij_eq_lem ν S)) ?_ hsize
    rintro (p | p) <;> rfl

end Arithmetic2.Variants.PolynomialRingsNs966.Field.PolynomialRingsNs44
