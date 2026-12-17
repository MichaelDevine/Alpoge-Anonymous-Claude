import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivationMem4
import Proofs.IntermediateField.IntermediateFieldValuationMvpolyLt4
import Proofs.IntermediateField.IntermediateFieldDerivationKaehler18
import Proofs.IntermediateField.IntermediateFieldValuationPolyEqZero2
import Proofs.IntermediateField.IntermediateFieldDerivationKaehler19
import Proofs.IntermediateField.IntermediateFieldDerivationKaehler20
import Proofs.IntermediateField.IntermediateFieldDerivationKaehlerMem6
import Proofs.General.AuxLemmas986
import Proofs.IntermediateField.IntermediateFieldDerivationKaehler22
import Proofs.IntermediateField.IntermediateFieldNumberFieldPlaceEq35
import Proofs.General.AuxLemmas966
import Proofs.General.AuxLemmas976
import Proofs.General.AuxLemmas978

noncomputable section

namespace aux_sym_5167.AuxNs3108

open Polynomial IntermediateField Module V V.aux_sym_7037 AuxNs3019.AuxNs6255

theorem aux_lem_7587 : AuxNs899.auxDef_860 :=
  have h := aux_lem_19241 aux_lem_5960 aux_decl_175 (aux_lem_28119 aux_decl_175)
  AuxNs899.AuxNs6483 h.2 fun k K _ _ _ _ f t y hf hd ⟨h1, h2, h3, h4⟩ => by
    have hn : (X ^ 2 - C f : k[X][X]).natDegree = 2 := natDegree_X_pow_sub_C
    exact (h.1 k K f t y hf hd ⟨h1, h2, by simp [h3], by omega, by rw [hn, h4]⟩).2

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem aux_sym_5899 [CharZero k] (L : Type) [Field L] [CharZero L] [IsAlgClosed L] [Algebra.IsAlgebraic ℚ L]
    [Algebra k L] (h : AuxNs699 k K) {ι : Type} [Fintype ι] (x : ι → K) (i₀ : ι) (hx : Transcendental k (x i₀))
    (ρ : MvPolynomial ι ℤ) (hρ : MvPolynomial.aeval x ρ ≠ 0) (fin : ∀ (F : Type) [Field F] [NumberField F],
      {z : ι → F | AuxNs3351 x z ∧ MvPolynomial.aeval z ρ ≠ 0}.Finite) : 2 ≤ aux_sym_2928 k K := by
  by_contra! lt
  obtain ⟨𝓑, hB, -⟩ := aux_lem_5960 k K h _ hx
  have := AuxNs899.AuxNs6483.aux_lem_25101 h _ hx
  have : CharZero k⟮x i₀⟯ := charZero_of_injective_algebraMap (algebraMap k _).injective
  obtain ⟨u, hu⟩ := Field.exists_primitive_element k⟮x i₀⟯ K
  have int : IsIntegral k⟮x i₀⟯ u := Algebra.IsIntegral.isIntegral u
  obtain ⟨G, -, deg, root⟩ := aux_lem_28684 hx int
  have hG : AuxNs6188 G (x i₀) u := ⟨hx, by rw [← adjoin_simple_adjoin_simple, hu, restrictScalars_top], root,
    deg ▸ minpoly.natDegree_pos int, by rw [deg, ← adjoin.finrank int, hu, finrank_top']⟩
  obtain ⟨E, _, _, _, _, emb, hE, adj, lin, aux_sym_1508⟩ := aux_lem_3852 k K L h
  obtain ⟨D, D₁, D₂⟩ := aux_sym_1508 0 𝓑.D
  have hGE := IntermediateFieldDerivationNs48.alg_hom_of_derivation_poly_lem emb lin hE adj D (fun c => by rw [D₁]; simp) 𝓑.D D₂ (hB ▸ 𝓑.fld_969) hG
  obtain ⟨Γ, hΓ⟩ := aux_sym_9420.aux_lem_13275 (aux_lem_27956 aux_lem_5960 aux_decl_175) (aux_lem_28119 aux_decl_175) AuxNs334
    aux_sym_9420.aux_sym_302 k K G _ u h hG
  let z : AuxStruct13 k L := ⟨⊤, (algebraMap k L).comp (⊤ : Subring k).subtype⟩
  have eq : aux_sym_2928 L E = aux_sym_2928 k K := hΓ L z ⟨fun _ _ => Subring.mem_top _, fun _ => Subring.mem_top _⟩ E _ _
    (by rw [IntermediateFieldDerivationNs48.alg_hom_eq_of_poly_lem_11 z fun c => by simp [AuxStruct13.val, z]]; exact hGE)
  have val : ∀ H : MvPolynomial ι ℤ, MvPolynomial.aeval (fun i => emb (x i)) H = emb (MvPolynomial.aeval x H) :=
    fun H => (MvPolynomial.comp_aeval_apply x emb.toRingHom.toIntAlgHom H).symm
  obtain ⟨F, hF, inf⟩ := aux_decl_413 (aux_lem_7587 L E hE (show aux_sym_2928 L E ≤ 1 by omega) (aux_nonempty_lem_113 hE))
    (fun i => emb (x i)) i₀ hGE.transcendental ρ (by rw [val]; simpa using hρ)
  have : NumberField F := @NumberField.mk F _ _ hF
  exact inf ((fin F).subset fun z hz => ⟨fun H hH => hz.1 H (by rw [val, hH, map_zero]), hz.2⟩)

theorem aux_lem_21626 : AuxNs2243 := by
  intro k K _ _ _ _ _ ι _ x i ρ hC ht hρ fin
  have : Algebra.IsAlgebraic ℚ (AlgebraicClosure k) := Algebra.IsAlgebraic.trans ℚ k _
  obtain ⟨𝓑, hB, -⟩ := aux_lem_5960 k K hC _ ht
  obtain ⟨s₁, s₂, h⟩ := AuxNs3336.alg_hom_ne_zero_lem_31 (aux_lem_28119 aux_decl_175) 𝓑
    (aux_sym_5899 (AlgebraicClosure k) hC x i ht ρ hρ fin)
  rw [← hB]
  exact ⟨𝓑.D, s₁, s₂, 𝓑.fld_969, h⟩

end aux_sym_5167.AuxNs3108
