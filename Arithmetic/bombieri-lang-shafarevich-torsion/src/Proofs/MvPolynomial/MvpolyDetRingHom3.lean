import Proofs.General.AuxDefs6
import Proofs.Derivation.DerivationLocalizationSubalgebra
import Proofs.Derivation.DerivationMvpolyRingHomEq

set_option autoImplicit false
namespace aux_sym_7646
open aux_sym_4033.aux_sym_5162 MvPolynomial

theorem aux_lem_28352 : AuxStruct206 → aux_sym_4033.matrixDetLinIndepDef_8 → auxDef_5298 → AuxNs1271 := by
  intro aux_sym_6199 gb lb s N n d a b p c θ k E _ _ _ _ F₀ hθ hF
  obtain ⟨T, fin, hT⟩ := aux_sym_6199.fld_2355 N n d a b E _ _ hF
  obtain ⟨ε, -, aux_sym_6077⟩ := (aux_sym_6199.aux_sym_6351 s N d).1
  have aux_sym_7769 := fun (A : Type) [CommRing A] [Algebra k A] (F : aux_sym_6570 s N A) D => ((aux_sym_6199.aux_sym_6299 s N A F).2.2.2.2.2.2.2.2.2 k D).1
  refine ⟨(Set.range fun α => F₀.coeff α) ∪ T, (coeff_lem_7 _).union fin, ?_⟩
  rintro A' A e D δ M F ⟨fg, eA, e0, hA, hD⟩ le hi h_step_36822 hM
  have mem : ∀ t, e * t ∈ A' → t ∈ AuxNs1054.aux_decl_45 A' eA := fun t h => ⟨1, by rwa [pow_one]⟩
  obtain ⟨G, hG⟩ := aux_decl_44 (AuxNs1054.aux_decl_45 A' eA) F₀ fun α => mem _ (hA _ (Or.inl ⟨α, rfl⟩))
  have cG : ∀ α, F₀.coeff α = ((G.coeff α : AuxNs1054.aux_decl_45 A' eA) : E) := fun α => by rw [← hG, coeff_map]; rfl
  have cF : ∀ α, F₀.coeff α = ((F.coeff α : A) : E) := fun α => by rw [← h_step_36822, coeff_map]; rfl
  have aux_sym_425 := hT _ (AuxNs1054.aux_decl_45 A' eA).val.toRingHom (aux_sym_6351 d G) Subtype.val_injective (fun t ht => ⟨⟨t, mem _ (hA _ (Or.inr ht))⟩, rfl⟩)
    (_root_.funext fun β => MvPolynomial.ext _ _ fun α => by rw [aux_sym_10091, coeff_map, aux_sym_6077, aux_sym_6077, cG]; rfl)
  obtain ⟨q, y, aux_sym_3129, hy⟩ := aux_sym_1281 A' fg
  let _ := (Subalgebra.inclusion (AuxNs1054.le A' eA)).toRingHom.toAlgebra
  have : IsScalarTower k A' (AuxNs1054.aux_decl_45 A' eA) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have := AuxNs1054.aux_decl_367 A' eA e0
  choose m B hB using fun j => lb s N n d a b c θ k A' (AuxNs1054.aux_decl_45 A' eA) _ y ⟨e, eA⟩ ⟨_, (hD j).2⟩ (aux_sym_81 A' (D j) (hD j).1)
    (aux_sym_81 _ (D j) (AuxNs1054.aux_sym_940 A' eA e0 _ (hD j).1 (hD j).2)) G hθ hy (Subtype.ext (mul_div_cancel₀ (D j e) e0).symm) (fun _ => rfl) aux_sym_425
  refine ⟨q + 1, fun i => Subalgebra.inclusion le (y i ^ ((∑ j, m j) * p)), p.factorial * (∑ j, |B j|) ^ (2 * p),
    fun i => (y i ^ ((∑ j, m j) * p)).2, fun φ => ?_⟩
  have le' := AuxNs1054.aux_decl_218 A' eA le e0 hi
  have h1 : aux_sym_10091 (φ.comp (Subalgebra.inclusion le') : AuxNs1054.aux_decl_45 A' eA →+* ℂ) (aux_sym_6351 d G) = aux_sym_10091 (φ : A →+* ℂ) (aux_sym_6351 d F) :=
    _root_.funext fun β => MvPolynomial.ext _ _ fun α => by
      rw [aux_sym_10091, aux_sym_10091, coeff_map, coeff_map, aux_sym_6077, aux_sym_6077]
      exact congrArg φ (Subtype.ext ((cG _).symm.trans (cF _)))
  have h2 : ∀ j, aux_sym_10091 (φ.comp (Subalgebra.inclusion le') : AuxNs1054.aux_decl_45 A' eA →+* ℂ) (aux_sym_6351 d (derivationCoeffSumDef (aux_sym_81 _ (D j) (AuxNs1054.aux_sym_940 A' eA e0 _ (hD j).1 (hD j).2)) G)) =
      ∑ i, φ (M j i) • aux_sym_10091 (φ : A →+* ℂ) (aux_sym_6351 d (derivationCoeffSumDef (δ i) F)) := fun j => _root_.funext fun β => MvPolynomial.ext _ _ fun α => by
    have h3 : ((∑ i, φ (M j i) • aux_sym_10091 (φ : A →+* ℂ) (aux_sym_6351 d (derivationCoeffSumDef (δ i) F))) β).coeff α = φ (∑ i, M j i * δ i (F.coeff (ε β α))) := by
      rw [Finset.sum_apply, coeff_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Pi.smul_apply, coeff_smul, aux_sym_10091, coeff_map, aux_sym_6077, aux_sym_7769, map_mul, smul_eq_mul]
      rfl
    have h4 : ((∑ i, M j i * δ i (F.coeff (ε β α)) : A) : E) = D j (F.coeff (ε β α) : A) := by
      rw [hM j]; push_cast; rfl
    rw [h3, aux_sym_10091, coeff_map, aux_sym_6077, aux_sym_7769]
    exact congrArg φ (Subtype.ext ((congrArg (D j) ((cG _).symm.trans (cF _))).trans h4.symm))
  have h5 := (gb p _ fun i => derivationRingHomAlgHomDef_9 d θ F φ (δ i)).2.2.1 (M.map φ)
  have aux_sym_10106 : φ M.det = (M.map φ).det := φ.map_det M
  rw [aux_sym_18, mul_comm, aux_sym_10106, ← h5]
  have h7 := bound m B (fun i => φ.comp (Subalgebra.inclusion le) (y i)) (by rw [aux_sym_3129, map_one]) _ _
    (fun R hR hy j => hB j (φ.comp (Subalgebra.inclusion le')) R hR hy) (gb p _ _).2.2.2
  simp only [← map_pow] at h7
  refine le_trans (le_of_eq (congrArg aux_sym_4033.matrixDetComplexDef_69 (_root_.funext fun j => ?_))) h7
  simp only [derivationRingHomAlgHomDef_9]
  rw [h1, h2, map_sum]
  exact Finset.sum_congr rfl fun i _ => (map_smul _ _ _).symm

end aux_sym_7646
