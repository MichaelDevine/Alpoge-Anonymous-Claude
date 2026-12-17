import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation23
import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpolyNeZero3

open MvPolynomial aux_sym_5167 aux_sym_5167.V.aux_sym_956 aux_sym_5167.AuxNs5459

namespace aux_sym_4033

theorem aux_sym_5185.aux_sym_347 (aux_sym_5923 : aux_sym_8954) {K : Type} [Field K] [CharZero K] {p m : ℕ} {τ : Fin p → K} {f : K} {Y : AuxNs400 ℚ K} {Δ : AuxNs5216.AuxNs4000 Y} {j : Fin Δ.count}
    {U : ValuationSubring K → Prop} (aux_sym_6643 : Δ.weight j = 0) (alt : ∀ O, Over ℚ O → U O ∨ ∃ w, Δ.aux_decl_540 O j w ∧ O.valuation w < 1) (p0 : 0 < p)
    (ind : AlgebraicIndependent ℚ τ) (aux_sym_1305 : f ≠ 0) (fr : ∀ O, Over ℚ O → ∃ ρ, Frame ℚ O {z | U O → O.valuation z = 1} τ ρ ∧ ∀ i, f * aux_sym_62 τ i * ρ ^ m ∈ O) :
    Δ.algHomDef_213 m τ fun i => f * aux_sym_62 τ i := by
  refine ⟨p0, (aux_sym_5923 ℚ K p m τ f).1 ind aux_sym_1305, fun i O o => ?_⟩
  obtain ⟨ρ, a, b⟩ := fr O o
  obtain ⟨t, c, z, c1, aux_sym_7014, e⟩ := (aux_sym_5923 ℚ K p m τ (f * aux_sym_62 τ i)).2 O _ ρ o a (b i)
  have l : ∀ a, O.valuation (c a) ^ Δ.level ≤ 1 := fun a => pow_le_one' ((O.valuation_le_one_iff _).2 (c1 a)) _
  rcases alt O o with g | g
  · exact ⟨t, c, z, fun _ _ _ => none, fun a e i => (aux_sym_7014 a e i).2 g, fun a => (l a).trans_eq (by simp), e⟩
  · exact ⟨t, c, z, fun _ _ _ => some j, fun _ _ _ => Or.inr ⟨aux_sym_6643, g⟩, fun a => (l a).trans_eq (by simp [aux_sym_6643]), e⟩

theorem aux_lem_19030 : AuxNs5216.numberFieldMvpolyFinrankDef_21 → aux_sym_8954 → intermediateFieldNumberFieldMvpolyDef → intermediateFieldNumberFieldFinrankDef_38 := by
  intro aux_sym_10434 aux_sym_5923 aux_sym_6407 K ι _ _ _ s p m x ψ τ f aux_sym_10007 aux_sym_2052 ind aux_sym_1305 fr
  rcases p.eq_zero_or_pos with rfl | p0
  · exact ⟨1, fun a => a.elim0, by simp, fun a => a.elim0, fun _ => ⟨0, fun _ _ _ _ _ _ _ _ _ _ a => a.elim0⟩⟩
  obtain ⟨Y, Δ, j, π, h_step_47251, hπ, aux_sym_6643, alt, -, aux_sym_8494⟩ := aux_sym_6407 K ι s x ψ aux_sym_10007 aux_sym_2052
  obtain ⟨e, q, c, c0, hq⟩ := aux_sym_5185.aux_sym_4531 Y.x_zero Y.intermediate_field_fld_3 fun i => f * aux_sym_62 τ i
  obtain ⟨G, g, -, aux_sym_6713, h⟩ := aux_sym_10434 ℚ K Y Δ p m e τ _ q c (aux_sym_5185.aux_sym_347 aux_sym_5923 aux_sym_6643 alt p0 ind aux_sym_1305 fr) hq 1 one_pos
  obtain ⟨u, w, u0, hw, t⟩ := aux_sym_5185.pull h_step_47251 hπ c0 aux_sym_1305 (fun i => (hq i).2) aux_sym_6713
  refine ⟨u, w, u0, hw, fun r => ?_⟩
  obtain ⟨C, h⟩ := h r
  refine ⟨2 * m * r + |C|, fun F _ _ y N hr aux_sym_3759 on n good a => ?_⟩
  obtain ⟨t1, t2, aux_sym_9222, -, aux_sym_9739⟩ := t F y _ rfl on n
  have b := aux_sym_8494 F y N aux_sym_3759 on good
  rw [hr] at b
  rw [aux_sym_9739]
  exact aux_sym_5185.bound (h F hr _ ⟨t1, fun P _ _ => t2 P⟩ aux_sym_9222) b a

end aux_sym_4033
