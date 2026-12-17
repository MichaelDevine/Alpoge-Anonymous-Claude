import Proofs.IntermediateField.IntermediateFieldDerivationPolyMem3
import Proofs.IntermediateField.IntermediateFieldValuationPolyEq5
import Proofs.IntermediateField.IntermediateFieldValuationPolyEq17

noncomputable section
namespace aux_sym_5167.AuxNs99
open aux_sym_6463.V Polynomial Module IntermediateField IsLocalRing
open scoped Polynomial.Bivariate

namespace AuxNs6452
variable {K L : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field L] [Algebra K L] [aux_sym_6047 K L]

theorem poly_alg_hom_eq_lem_57 (h : AuxStruct49) (W : ValuationSubring K) (hW : ∀ q : ℚ, (q : K) ∈ W) {f : L}
    (hf : Transcendental K f) {z : L} (hz : z ∈ aux_sym_2147 W.toSubring f) :
    ∃ G : W[X][Y], G.Monic ∧ G.map (aux_sym_1036 W f) = (minpoly K⟮f⟯ z).map (algebraMap K⟮f⟯ L) := by
  obtain ⟨G, hm, h_step_18235, aux_sym_5060⟩ := poly_alg_hom_eq_lem_62 h W hW hf hz
  obtain ⟨G₀, h1, h2⟩ := aux_lem_477 W f hm h_step_18235
  exact ⟨G₀, h1, h2.trans aux_sym_5060⟩

theorem aux_lem_14106 (h : AuxStruct49) (W : ValuationSubring K) (hW : ∀ q : ℚ, (q : K) ∈ W) {g : L} {m : ℕ}
    {Q : Fin m → aux_sym_360 K L} (ν : AuxNs6813 W g Q) (hν : ν.AuxNs627) (F : IntermediateField K L) (hF : K⟮g⟯ = F) :
    ∃ (B : PowerBasis F L) (D : K[X]), B.gen ∈ aux_sym_2147 W.toSubring g ∧ W.valuation (D.coeff 0) = 1 ∧
      aeval g D = ((Algebra.discr F B.basis : F) : L) := by
  subst hF
  have := aux_lem_9664 ν.tr
  obtain ⟨z, hz, S, hS, hSU⟩ := finrank_alg_hom_lt_lem h W hW ν hν
  obtain ⟨G, hm, aux_sym_5060⟩ := poly_alg_hom_eq_lem_57 h W hW ν.tr hz
  have hd : G.natDegree = (minpoly K⟮g⟯ z).natDegree := by
    rw [← hm.natDegree_map (aux_sym_1036 W g), aux_sym_5060, natDegree_map]
  have aux_sym_5102 : (G.map (aux_sym_1036 W g)).eval z = 0 := by rw [aux_sym_5060, eval_map_algebraMap, minpoly.aeval]
  obtain ⟨ρ, hρ⟩ : ∃ ρ : W[X] →+* ResidueField W, ρ = (residue W).comp (evalRingHom 0) := ⟨_, rfl⟩
  obtain ⟨h1, h2⟩ := poly_card_ne_zero_of_finset_lem_2 (hm.map ρ) S (fun s hs => by
    obtain ⟨U, a, hU, hg, hza, rfl⟩ := hSU s hs
    exact hρ ▸ eval_eq_zero_of_poly_alg_hom_lem_2 W hU a hg hza aux_sym_5102) (by rw [hm.natDegree_map, hd, hS]; exact minpoly.natDegree_le z)
  rw [hm.natDegree_map] at h1 h2
  rw [Polynomial.derivative_map, resultant_map_map] at h2
  have htop : K⟮g⟯⟮z⟯ = ⊤ := (Field.primitive_element_iff_minpoly_natDegree_eq _ z).2 (by rw [← hd, h1, hS])
  obtain ⟨B, hB⟩ : ∃ B : PowerBasis K⟮g⟯ L, B.gen = z :=
    ⟨(adjoin.powerBasis (IsIntegral.of_finite K⟮g⟯ z)).map ((equivOfEq htop).trans topEquiv), rfl⟩
  subst hB
  obtain ⟨e, he⟩ := aux_sym_9128 W g B hm aux_sym_5060
  refine ⟨B, _, hz, ?_, (aeval_eq_of_poly_lem_20 W g _).symm.trans he⟩
  generalize resultant G (derivative G) G.natDegree G.natDegree = r at h2
  have h3 : ρ ((-1) ^ e * r) ≠ 0 := by
    rw [map_mul, map_pow, map_neg, map_one]
    exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)) h2
  generalize (-1) ^ e * r = s at h3
  rw [hρ, RingHom.comp_apply, coe_evalRingHom, ← coeff_zero_eq_eval_zero, Ne, residue_eq_zero_iff,
    W.valuation_lt_one_iff, not_lt] at h3
  rw [coeff_map]
  exact le_antisymm (W.valuation_le_one _) h3

theorem poly_coeff_eq_lem_3 (h : AuxStruct49) (W : ValuationSubring K) (hW : ∀ q : ℚ, (q : K) ∈ W) {f : L}
    (hf : Transcendental K f) {m : ℕ} {Q : Fin m → aux_sym_360 K L} (ν : AuxNs6813 W f⁻¹ Q) (hν : ν.AuxNs627) :
    ∃ (B : PowerBasis K⟮f⟯ L) (D : K[X]), B.gen ∈ aux_sym_2147 W.toSubring f ∧ (∀ n, D.coeff n ∈ W) ∧
      W.valuation D.leadingCoeff = 1 ∧ aeval f D = ((Algebra.discr K⟮f⟯ B.basis : K⟮f⟯) : L) := by
  have := aux_lem_9664 hf
  have aux_sym_1305 : f ≠ 0 := fun e => hf (e ▸ isAlgebraic_zero)
  have hF : K⟮f⁻¹⟯ = K⟮f⟯ := le_antisymm
    (adjoin_simple_le_iff.2 (inv_mem (mem_adjoin_simple_self K f)))
    (adjoin_simple_le_iff.2 (by simpa using inv_mem (mem_adjoin_simple_self K f⁻¹)))
  obtain ⟨B', D', hz', hD', aux_sym_7719⟩ := aux_lem_14106 h W hW ν hν _ hF
  obtain ⟨n, hn⟩ := aux_lem_32280 h W hW hf ν.tr hz'
  obtain ⟨c, hc⟩ : ∃ c : K⟮f⟯, algebraMap K⟮f⟯ L c = f ^ n := ⟨⟨_, pow_mem (mem_adjoin_simple_self K f) n⟩, rfl⟩
  have c0 : c ≠ 0 := fun e => pow_ne_zero n aux_sym_1305 (by rw [← hc, e, map_zero])
  obtain ⟨B, M, hB, hM⟩ := aux_lem_4866 B' c0
  have hz : B.gen ∈ aux_sym_2147 W.toSubring f := by rwa [hB, hc]
  obtain ⟨G, hm, aux_sym_5060⟩ := poly_alg_hom_eq_lem_57 h W hW hf hz
  obtain ⟨e, he⟩ := aux_sym_9128 W f B hm aux_sym_5060
  rw [aeval_eq_of_poly_lem_20] at he
  refine ⟨B, _, hz, fun i => by rw [coeff_map]; exact Subtype.prop _, ?_, he⟩
  rw [aux_sym_9662 hf (D' := D') (M := n * M) (fun e => by simp [e] at hD') ?_, hD']
  rw [he, aux_sym_7719, hM, ← IntermediateField.algebraMap_apply, map_mul, map_pow, hc, pow_mul,
    IntermediateField.algebraMap_apply]

end AuxNs6452

theorem aux_lem_16475 (h : AuxStruct49) : AuxNs3832 := by
  intro K L _ _ _ _ _ _ W hW f m Q ν hν d C hd hC k η hη
  obtain ⟨ν', -, -, hν'⟩ := (h.aux_sym_10633 K L W hW f m Q ν hν d C hd hC).1
  obtain ⟨B, D, hz, h_step_5674, h_step_32482, hD⟩ := AuxNs6452.poly_coeff_eq_lem_3 h W hW ν.tr ν' hν'
  exact AuxNs6452.poly_eq_of_derivation_coeff_lem h W hW ν hν d C hd hC k η hη B D hz h_step_5674 h_step_32482 hD

end aux_sym_5167.AuxNs99
