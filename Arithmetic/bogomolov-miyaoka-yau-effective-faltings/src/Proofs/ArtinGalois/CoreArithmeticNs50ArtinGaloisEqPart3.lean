import Proofs.ArtinGalois.ArtinGaloisNs2942CoeffMem92
import Proofs.ArtinGalois.ArtinGaloisNs2942NatDegEq
import Proofs.ArtinGalois.ArtinGaloisNs2942ArtinGaloisEqPart2

noncomputable section
namespace Arithmetic2.CoreArithmeticNs50
open ArtinGaloisNs1868.V Polynomial Module IntermediateField IsLocalRing
open scoped Polynomial.Bivariate

namespace ArtinGaloisNs2942
variable {K L : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field L] [Algebra K L] [CoreArithmeticNs2252 K L]

theorem artin_galois_eq_lem_8976 (h : CoreArithmeticStruct40) (W : ValuationSubring K) (hW : ∀ q : ℚ, (q : K) ∈ W) {f : L}
    (hf : Transcendental K f) {z : L} (hz : z ∈ tendsto_eq_lem_112 W.toSubring f) :
    ∃ G : W[X][Y], G.Monic ∧ G.map (wittWittMvpolyDef W f) = (minpoly K⟮f⟯ z).map (algebraMap K⟮f⟯ L) := by
  obtain ⟨G, hm, h_eq_hyp_3202, mvpoly_poly_coeff_eq_lem_106⟩ := coeff_mem_lem_232 h W hW hf hz
  obtain ⟨G₀, h1, h2⟩ := convex_measure_prop_lem_20 W f hm h_eq_hyp_3202
  exact ⟨G₀, h1, h2.trans mvpoly_poly_coeff_eq_lem_106⟩

theorem polynomial_rings_prop_of_mvpoly_poly_lem_470 (h : CoreArithmeticStruct40) (W : ValuationSubring K) (hW : ∀ q : ℚ, (q : K) ∈ W) {g : L} {m : ℕ}
    {Q : Fin m → CoreArithmeticNs226 K L} (ν : ArtinGaloisNs3152 W g Q) (hν : ν.ConvexMeasureAlgebraNs) (F : IntermediateField K L) (hF : K⟮g⟯ = F) :
    ∃ (B : PowerBasis F L) (D : K[X]), B.gen ∈ tendsto_eq_lem_112 W.toSubring g ∧ W.valuation (D.coeff 0) = 1 ∧
      aeval g D = ((Algebra.discr F B.basis : F) : L) := by
  subst hF
  have := separable_exists_lem_6 ν.tr
  obtain ⟨z, hz, S, hS, hSU⟩ := finrank_card_val_exists_lem h W hW ν hν
  obtain ⟨G, hm, mvpoly_poly_coeff_eq_lem_106⟩ := artin_galois_eq_lem_8976 h W hW ν.tr hz
  have hd : G.natDegree = (minpoly K⟮g⟯ z).natDegree := by
    rw [← hm.natDegree_map (wittWittMvpolyDef W g), mvpoly_poly_coeff_eq_lem_106, natDegree_map]
  have witt_subspace_prop_of_mvpoly_poly_lem_138 : (G.map (wittWittMvpolyDef W g)).eval z = 0 := by rw [mvpoly_poly_coeff_eq_lem_106, eval_map_algebraMap, minpoly.aeval]
  obtain ⟨ρ, hρ⟩ : ∃ ρ : W[X] →+* ResidueField W, ρ = (residue W).comp (evalRingHom 0) := ⟨_, rfl⟩
  obtain ⟨h1, h2⟩ := deriv_card_nat_deg_ne_zero_lem_2 (hm.map ρ) S (fun s hs => by
    obtain ⟨U, a, hU, hg, hza, rfl⟩ := hSU s hs
    exact hρ ▸ artin_galois_eq_zero_of_val_lem_4 W hU a hg hza witt_subspace_prop_of_mvpoly_poly_lem_138) (by rw [hm.natDegree_map, hd, hS]; exact minpoly.natDegree_le z)
  rw [hm.natDegree_map] at h1 h2
  rw [Polynomial.derivative_map, resultant_map_map] at h2
  have htop : K⟮g⟯⟮z⟯ = ⊤ := (Field.primitive_element_iff_minpoly_natDegree_eq _ z).2 (by rw [← hd, h1, hS])
  obtain ⟨B, hB⟩ : ∃ B : PowerBasis K⟮g⟯ L, B.gen = z :=
    ⟨(adjoin.powerBasis (IsIntegral.of_finite K⟮g⟯ z)).map ((equivOfEq htop).trans topEquiv), rfl⟩
  subst hB
  obtain ⟨e, he⟩ := mvpoly_poly_discr_eq_lem W g B hm mvpoly_poly_coeff_eq_lem_106
  refine ⟨B, _, hz, ?_, (artin_galois_eq_lem_4312 W g _).symm.trans he⟩
  generalize resultant G (derivative G) G.natDegree G.natDegree = r at h2
  have h3 : ρ ((-1) ^ e * r) ≠ 0 := by
    rw [map_mul, map_pow, map_neg, map_one]
    exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)) h2
  generalize (-1) ^ e * r = s at h3
  rw [hρ, RingHom.comp_apply, coe_evalRingHom, ← coeff_zero_eq_eval_zero, Ne, residue_eq_zero_iff,
    W.valuation_lt_one_iff, not_lt] at h3
  rw [coeff_map]
  exact le_antisymm (W.valuation_le_one _) h3

theorem discr_coeff_val_exists_lem (h : CoreArithmeticStruct40) (W : ValuationSubring K) (hW : ∀ q : ℚ, (q : K) ∈ W) {f : L}
    (hf : Transcendental K f) {m : ℕ} {Q : Fin m → CoreArithmeticNs226 K L} (ν : ArtinGaloisNs3152 W f⁻¹ Q) (hν : ν.ConvexMeasureAlgebraNs) :
    ∃ (B : PowerBasis K⟮f⟯ L) (D : K[X]), B.gen ∈ tendsto_eq_lem_112 W.toSubring f ∧ (∀ n, D.coeff n ∈ W) ∧
      W.valuation D.leadingCoeff = 1 ∧ aeval f D = ((Algebra.discr K⟮f⟯ B.basis : K⟮f⟯) : L) := by
  have := separable_exists_lem_6 hf
  have linear_recurrence_eq_lem_96 : f ≠ 0 := fun e => hf (e ▸ isAlgebraic_zero)
  have hF : K⟮f⁻¹⟯ = K⟮f⟯ := le_antisymm
    (adjoin_simple_le_iff.2 (inv_mem (mem_adjoin_simple_self K f)))
    (adjoin_simple_le_iff.2 (by simpa using inv_mem (mem_adjoin_simple_self K f⁻¹)))
  obtain ⟨B', D', hz', hD', matrix_linear_eq_zero_lem_1192⟩ := polynomial_rings_prop_of_mvpoly_poly_lem_470 h W hW ν hν _ hF
  obtain ⟨n, hn⟩ := schemes_curves_exists_of_mvpoly_poly_lem_16 h W hW hf ν.tr hz'
  obtain ⟨c, hc⟩ : ∃ c : K⟮f⟯, algebraMap K⟮f⟯ L c = f ^ n := ⟨⟨_, pow_mem (mem_adjoin_simple_self K f) n⟩, rfl⟩
  have c0 : c ≠ 0 := fun e => pow_ne_zero n linear_recurrence_eq_lem_96 (by rw [← hc, e, map_zero])
  obtain ⟨B, M, hB, hM⟩ := core_arithmetic_lt_of_matrix_lem B' c0
  have hz : B.gen ∈ tendsto_eq_lem_112 W.toSubring f := by rwa [hB, hc]
  obtain ⟨G, hm, mvpoly_poly_coeff_eq_lem_106⟩ := artin_galois_eq_lem_8976 h W hW hf hz
  obtain ⟨e, he⟩ := mvpoly_poly_discr_eq_lem W f B hm mvpoly_poly_coeff_eq_lem_106
  rw [artin_galois_eq_lem_4312] at he
  refine ⟨B, _, hz, fun i => by rw [coeff_map]; exact Subtype.prop _, ?_, he⟩
  rw [polynomial_rings_prop_of_matrix_det_lem_8 hf (D' := D') (M := n * M) (fun e => by simp [e] at hD') ?_, hD']
  rw [he, matrix_linear_eq_zero_lem_1192, hM, ← IntermediateField.algebraMap_apply, map_mul, map_pow, hc, pow_mul,
    IntermediateField.algebraMap_apply]

end ArtinGaloisNs2942

theorem artin_galois_eq_lem_5108 (h : CoreArithmeticStruct40) : CoreArithmeticNs2236 := by
  intro K L _ _ _ _ _ _ W hW f m Q ν hν d C hd hC k η hη
  obtain ⟨ν', -, -, hν'⟩ := (h.artin_galois_iff_of_mvpoly_poly_lem_72 K L W hW f m Q ν hν d C hd hC).1
  obtain ⟨B, D, hz, h_step_hyp_6494, h_step_hyp_36800, hD⟩ := ArtinGaloisNs2942.discr_coeff_val_exists_lem h W hW ν.tr ν' hν'
  exact ArtinGaloisNs2942.artin_galois_prop_of_discr_coeff_lem h W hW ν hν d C hd hC k η hη B D hz h_step_hyp_6494 h_step_hyp_36800 hD

end Arithmetic2.CoreArithmeticNs50
