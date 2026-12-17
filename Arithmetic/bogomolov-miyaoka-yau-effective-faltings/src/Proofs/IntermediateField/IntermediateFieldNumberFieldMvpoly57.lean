import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpolyLe14
import Proofs.Scheme.SchemeIntermediateFieldNumberField33

namespace AuxNs4536

open CategoryTheory AlgebraicGeometry MonObj NumberField Height Module MvPolynomial AuxNs3019.AuxNs3294
  aux_sym_5167.V.aux_sym_7037

open AuxNs5806 AuxNs5287 AuxNs3691 AuxNs3804 NumberFieldMvpolyNs36 in
theorem aux_lem_30313 : auxDef_7174 := by
  intro aux_sym_3527 cut presentation aux_sym_7210 aux_sym_6606 aux_sym_7223 G G' aux_sym_5952 resize aux_sym_8652 g K _ θ A r c hc n' σ e hn' hσ h_step_23319
    W hW h_step_25684 h_step_16388
  obtain ⟨n, ρ, ω, G₁, f, _, _, _, _, _, hρ, span, closed, hΛ, h_step_15124, _, _, hf⟩ :=
    aux_lem_27 aux_sym_3527 presentation aux_sym_7210 resize hc
  have hirr := aux_lem_18445 aux_sym_7210 hρ hΛ hf
  obtain ⟨aux_sym_9700, _, _, o, ξ, h_step_52872, h_step_6532, hadj, hξ⟩ := aux_lem_9777 (E := aux_sym_335) hρ hirr
  have h_step_12266 : ∀ (q : MvPolynomial (Fin (r + 1)) K) (m : ℕ), q.IsHomogeneous m →
      (aeval ξ q = 0 ↔ ∀ y : Fin (r + 1) → aux_sym_335, AuxNs434 ρ y → aeval y q = 0) :=
    fun q m hq => aeval_iff_of_mvpoly_lem_18 hρ hirr h_step_52872 hξ hq
  have hgen := aux_lem_33333 (ω := ω) hρ hΛ h_step_52872 h_step_6532 hadj h_step_12266
  have aux_sym_8282 := aux_iff_lem_682 hρ hΛ hf
  have h_step_47735 : AuxNs70 σ := fun i => ⟨e, hσ i⟩
  have h_step_44372 : ∃ i, aeval ξ (σ i) ≠ 0 := by
    by_contra hno
    push_neg at hno
    have h_step_29740 : Set.univ ⊆ W := (aux_sym_7210 K A r c).2 _ W isClosed_univ hW fun P _ => by
      obtain ⟨y, hy⟩ := aux_lem_29750 hf P
      exact h_step_25684 P y hy fun i => (h_step_12266 (σ i) e (hσ i)).1 (hno i) y ((aux_sym_8282 y).1 ⟨P, hy⟩)
    obtain ⟨Y', -, -, hY', -⟩ := h_step_16388 Set.univ h_step_29740 isClosed_univ (aux_lem_540 A)
    exact hY'.2 (Set.subset_univ _)
  have h_step_7133 := aux_sym_6606 K r (Fin n) ρ hρ ω G₁ span closed aux_sym_9700 o ξ hgen hΛ (Fin n') σ h_step_47735 h_step_44372
  have h_step_43952 : ω.intermediateFieldMvpolyAevalDef_6 aux_sym_9700 σ := fun L _ _ b x hx h_step_38859 =>
    intermediate_field_le_of_mvpoly_aeval_lem (E := aux_sym_335) hρ hirr h_step_6532 hξ h_step_12266 σ h_step_47735
      (fun S hS h_step_38964 h_step_39072 => aux_lem_25103 cut aux_sym_7210 hρ hΛ hf σ hW h_step_25684 h_step_16388 S hS h_step_38964 h_step_39072) L b x hx.2.1 hx.2.2 h_step_38859
  have h_step_28978 := aux_sym_7223 K r (Fin n) ρ hρ ω G₁ span closed aux_sym_9700 o ξ hgen hΛ
  have hcard : Fintype.card (Fin n') ≤ G g := by
    rw [Fintype.card_fin]
    exact hn'.trans (aux_sym_5952.1.aux_sym_117 g).le
  obtain ⟨q, m, h_step_32101, hq, h_step_22643, h⟩ := aux_sym_8652 (G g) K θ r (Fin n) ρ hρ ω G₁ span closed h_step_15124 aux_sym_9700 o ξ hgen h_step_28978 (Fin n')
    σ e hσ hcard (fun i => aux_lem_20031 (aux_sym_5952.1.aux_sym_117 g).le (h_step_23319 i)) h_step_43952 h_step_7133
  refine ⟨q, m, aux_lem_20031 (aux_lem_23 aux_sym_5952 g) h_step_32101, hq, ?_, fun F _ h_step_19436 P z hz => ?_⟩
  · by_contra hno
    push_neg at hno
    exact h_step_22643 ((h_step_12266 q m hq).2 fun y hy => by obtain ⟨P, hP⟩ := (aux_sym_8282 y).2 hy; exact hno P y hP)
  letI : Algebra K F := (IntermediateField.inclusion h_step_19436).toRingHom.toAlgebra
  haveI : IsScalarTower K F aux_sym_335 := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsAlgClosure F aux_sym_335 := ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := ℚ) F⟩
  rcases h F aux_sym_335 z (f (.ofMul P)) ((hf P _).2 hz) with ⟨H, hH, hb⟩ | hz'
  · refine .inl ⟨aux_decl_258 f H, ?_, fun b hb' y hy => ?_⟩
    · exact Infinite.of_injective (β := H) (fun h => ⟨(f.symm h.1).toMul, by simp [aux_iff_lem_1904, h.2]⟩)
        fun h h' e => Subtype.ext (f.symm.injective (by simpa using congrArg (fun x => Additive.ofMul x.1) e))
    · have hPb := hb _ ((aux_iff_lem_1904 f H b).1 hb')
      rw [← map_add, ← ofMul_mul] at hPb
      exact (aeval_iff_of_mvpoly_lem_12 ((hf _ _).2 hy) hq).1 (hPb ())
  · rw [eq_zero_of_number_field_lem_15 hΛ, mul_zero, add_zero] at hz'
    exact .inr (aux_lem_1077 aux_sym_5952 (logHeight_nonneg z) (log_le_of_number_field_lem_21 F) hz')

end AuxNs4536
