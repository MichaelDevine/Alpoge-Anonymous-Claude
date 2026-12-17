import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyDefs14

section

noncomputable section
namespace aux_sym_5167.V.aux_sym_7037.AuxNs32
open MvPolynomial

namespace AuxNs1834

theorem submodule_lin_indep_eq_lem_6 {K V α : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (u : α → V) :
    ∃ (r : ℕ) (f : Fin r → α), LinearIndependent K (u ∘ f) ∧
      Submodule.span K (Set.range (u ∘ f)) = Submodule.span K (Set.range u) := by
  obtain ⟨s, hs, h_step_26873, hli⟩ := exists_linearIndependent K (Set.range u)
  have hfin : s.Finite := hli.setFinite
  have := hfin.fintype
  let eqv := (Fintype.equivFin s).symm
  have hpre : ∀ k : Fin (Fintype.card s), ∃ a, u a = (eqv k : V) := fun k => hs (eqv k).2
  choose f hf using hpre
  have hcomp : u ∘ f = Subtype.val ∘ eqv := funext hf
  refine ⟨Fintype.card s, f, ?_, ?_⟩
  · rw [hcomp]
    exact hli.comp eqv eqv.injective
  · have hrange : Set.range (u ∘ f) = s := by
      rw [hcomp, Set.range_comp, eqv.range_eq_univ, Set.image_univ, Subtype.range_coe]
    rw [hrange, h_step_26873]

theorem det_ne_zero_lem_26 {K μ ι : Type*} [Field K] [Fintype ι] (A : μ → ι → K) :
    ∃ (r : ℕ) (f : Fin r → μ) (e : Fin r → ι), (Matrix.of fun k k' => A (f k) (e k')).det ≠ 0 ∧
      ∀ m, A m ∈ Submodule.span K (Set.range (A ∘ f)) := by
  obtain ⟨r, f, hli, h_step_26873⟩ := submodule_lin_indep_eq_lem_6 (K := K) A
  let B : Matrix (Fin r) ι K := Matrix.of (A ∘ f)
  obtain ⟨r', e, h_step_21558, h_step_27437⟩ := submodule_lin_indep_eq_lem_6 (K := K) B.col
  have hr : r' = r := by
    have h1 := finrank_span_eq_card h_step_21558
    rw [h_step_27437, ← Matrix.rank_eq_finrank_span_cols, Matrix.rank_eq_finrank_span_row] at h1
    have h2 := finrank_span_eq_card hli
    simp only [Fintype.card_fin] at h1 h2
    rw [← h1]
    exact h2
  subst hr
  refine ⟨r', f, e, ?_, fun m => ?_⟩
  · have hcols : LinearIndependent K (Matrix.of fun k k' => A (f k) (e k')).col := h_step_21558
    exact ((Matrix.isUnit_iff_isUnit_det _).mp
        (Matrix.linearIndependent_cols_iff_isUnit.mp hcols)).ne_zero
  · rw [h_step_26873]
    exact Submodule.subset_span ⟨m, rfl⟩

end AuxNs1834

end aux_sym_5167.V.aux_sym_7037.AuxNs32

end

end

section

noncomputable section
namespace aux_sym_5167.AuxNs105.AuxNs2938.AuxNs32
open MvPolynomial aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.aux_sym_7037.AuxNs32

variable {ι : Type} [DecidableEq ι]

end aux_sym_5167.AuxNs105.AuxNs2938.AuxNs32

namespace aux_sym_5167.AuxNs105.AuxNs2938.AuxNs32
open MvPolynomial aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.aux_sym_7037.AuxNs32

def AuxNs905 : Prop := ∀ (S F N : Type) [CommRing S] [Field F] [CharZero F] [Fintype N]
    [DecidableEq N]
  (φ : S →+* F) (z : N → S) (d : S) (D : N → Derivation ℤ S S) (P : MvPolynomial N S) (β : N →₀ ℕ),
  (∀ j, φ (z j) = 0) → φ d ≠ 0 → (∀ k j, D k (z j) = if k = j then d else 0) → eval z P = 0 →
    (∀ β' ∈ P.support, β.degree ≤ β'.degree) → φ (P.coeff β) = 0

end aux_sym_5167.AuxNs105.AuxNs2938.AuxNs32

end

end
