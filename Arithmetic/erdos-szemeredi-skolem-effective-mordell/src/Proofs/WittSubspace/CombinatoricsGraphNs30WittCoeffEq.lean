module
public import Proofs.WittSubspace.CombinatoricsGraphNs30WittSubmoduleWitt
public import Proofs.WittSubspace.Arithmetic2WittWittCoeffEq

@[expose] public section

noncomputable section
namespace Arithmetic2.V.CombinatoricsGraphNs30
open Polynomial

namespace WittSubspaceNs230

variable {p : ℕ} [Fact p.Prime] {Ω : Type} [Field Ω]

theorem witt_coeff_eq_of_poly_lem (g : (WittVector p Ω)[X]) (x : WittVector p Ω) :
    (g.eval x).coeff 0 = (g.map WittVector.constantCoeff).eval (x.coeff 0) := by
  rw [Polynomial.eval_map]
  exact (Polynomial.eval₂_hom WittVector.constantCoeff x).symm

theorem witt_coeff_eq_zero_of_deriv_lem [CharP Ω p] [PerfectRing Ω p] (g : (WittVector p Ω)[X]) (hg : g.Monic) (a : Ω)
    (ha : (g.map WittVector.constantCoeff).eval a = 0)
    (hd : (derivative (g.map WittVector.constantCoeff)).eval a ≠ 0) :
    ∃ θ : WittVector p Ω, g.eval θ = 0 ∧ θ.coeff 0 = a := by
  have := Arithmetic2.WittSubspaceWittNs6.matrix_exists_of_lin_indep_lem p (k := Ω)
  have := IsAdicComplete.henselianRing (WittVector p Ω) (Ideal.span {(p : WittVector p Ω)})
  have h1 : ∀ z : WittVector p Ω, z ∈ Ideal.span {(p : WittVector p Ω)} ↔ z.coeff 0 = 0 := by
    intro z
    rw [Ideal.mem_span_singleton, ← pow_one (p : WittVector p Ω), Arithmetic2.WittSubspaceWittNs6.witt_coeff_iff_lem_2]
    exact ⟨fun h => h 0 Nat.one_pos, fun h i hi => by rw [Nat.lt_one_iff.mp hi]; exact h⟩
  obtain ⟨θ, hθ, h_step_hyp_3008⟩ := HenselianRing.is_henselian g hg (WittVector.teichmuller p a) (by
      rw [h1, witt_coeff_eq_of_poly_lem, WittVector.teichmuller_coeff_zero]; exact ha) (by
      refine IsUnit.map _ (WittVector.isUnit_of_coeff_zero_ne_zero (p := p) (k := Ω) _ ?_)
      rw [witt_coeff_eq_of_poly_lem, WittVector.teichmuller_coeff_zero, ← Polynomial.derivative_map]; exact hd)
  refine ⟨θ, hθ, ?_⟩
  have e : WittVector.constantCoeff (θ - WittVector.teichmuller p a) = 0 := (h1 _).1 h_step_hyp_3008
  rw [map_sub, sub_eq_zero] at e
  exact e.trans (WittVector.teichmuller_coeff_zero p a)

end WittSubspaceNs230

theorem witt_subspace_eq_lem_2738 : WittSubspaceNs230 := by
  classical
  intro p _ Ω _ _ _ W hW hsep
  set w := W.map WittVector.constantCoeff
  have h_nat_deg_hyp_52 : w.natDegree = W.natDegree := hW.natDegree_map _
  have hcard : w.roots.toFinset.card = W.natDegree := by
    rw [Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hsep), IsAlgClosed.card_roots_eq_natDegree,
      h_nat_deg_hyp_52]
  let e : Fin W.natDegree ≃ w.roots.toFinset := (Finset.equivFinOfCardEq hcard).symm
  have witt_subspace_prop_of_mvpoly_poly_lem_138 : ∀ i, ∃ θ : WittVector p Ω, W.eval θ = 0 ∧ θ.coeff 0 = (e i : Ω) := by
    intro i
    have hm : (e i : Ω) ∈ w.roots := Multiset.mem_toFinset.1 (e i).2
    have ha : w.eval (e i : Ω) = 0 := (Polynomial.mem_roots (hW.map _).ne_zero).1 hm
    refine WittSubspaceNs230.witt_coeff_eq_zero_of_deriv_lem W hW _ ha ?_
    have h2 := hsep.aeval_derivative_ne_zero (x := (e i : Ω)) (by rwa [Polynomial.coe_aeval_eq_eval])
    rwa [Polynomial.coe_aeval_eq_eval] at h2
  choose Θ hΘ h_le_hyp_6660 using witt_subspace_prop_of_mvpoly_poly_lem_138
  have hinj : Function.Injective fun i => (Θ i).coeff 0 := by
    intro i j hij
    simp only [h_le_hyp_6660] at hij
    exact e.injective (Subtype.ext hij)
  refine ⟨Θ, ?_, hinj⟩
  have h_inj_hyp_118 : Function.Injective Θ := fun i j h => hinj (congrArg (fun t => t.coeff 0) h)
  have hle : Finset.univ.val.map Θ ≤ W.roots :=
    (Multiset.le_iff_subset (Multiset.Nodup.map h_inj_hyp_118 Finset.univ.nodup)).2 fun t ht => by
      obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 ht
      exact (Polynomial.mem_roots hW.ne_zero).2 (hΘ i)
  have heq : Finset.univ.val.map Θ = W.roots :=
    Multiset.eq_of_le_of_card_le hle (by simpa using Polynomial.card_roots' W)
  have h_card_hyp_8 : Multiset.card W.roots = W.natDegree := by rw [← heq]; simp
  conv_lhs => rw [← Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hW h_card_hyp_8]
  rw [← heq, Multiset.map_map]
  rfl

end Arithmetic2.V.CombinatoricsGraphNs30
