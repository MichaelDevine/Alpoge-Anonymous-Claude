import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivationDefs5
import Proofs.MvPolynomial.MvpolyMatrixFinrankEq

set_option autoImplicit false
noncomputable section
open MvPolynomial Module
namespace aux_sym_7646
theorem aux_sym_11004.eq_of_ring_hom_lem_44 {s n d : ℕ} {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (x : finsetSumDef_19 s n d → A) : map f (sumDef_192 x) = sumDef_192 fun α => f (x α) := by
  simp only [sumDef_192, map_sum, map_monomial]
theorem aux_sym_11004.aux_sym_105 (aux_sym_6682 : derivationMvpolyMatrixDef_5) {s n d : ℕ} {K Ω F L : Type} [Field K] [Field Ω] [Field F] [Field L] (j : K →+* Ω) (f : F →+* L) (x : finsetSumDef_19 s n d → K) (y : finsetSumDef_19 s n d → F) (g : GL (Fin n) Ω)
    (A : Subring Ω) (ψ : A →+* L) (m1 : ∀ a b, g.val a b ∈ A) (aux_sym_1112 : ∀ a b, (g⁻¹).val a b ∈ A) (h : ∀ α, ∃ m : j (x α) ∈ A, ψ ⟨_, m⟩ = f (y α)) :
    ∃ (G : GL (Fin n) L) (z : (aux_sym_384 s n →₀ ℕ) → A), ∀ α, (z α : Ω) = (aux_sym_6299 g.val (map j (sumDef_192 x))).coeff α ∧ (aux_sym_6299 G.val (map f (sumDef_192 y))).coeff α = ψ (z α) ∧ (α ∉ finsetSumDef_19 s n d → z α = 0) := by
  obtain ⟨G, hG⟩ := aux_sym_4033.AuxNs5525.aux_sym_6360 A g m1 aux_sym_1112
  choose m hm using h
  obtain ⟨v, aux_sym_6589⟩ : ∃ v : finsetSumDef_19 s n d → A, ∀ α, v α = ⟨_, m α⟩ := ⟨_, fun _ => rfl⟩
  have a1 : map A.subtype (sumDef_192 v) = map j (sumDef_192 x) := by
    rw [aux_sym_11004.eq_of_ring_hom_lem_44 A.subtype v, aux_sym_11004.eq_of_ring_hom_lem_44 j x]
    exact congrArg sumDef_192 (funext fun α => congrArg Subtype.val (aux_sym_6589 α))
  have a2 : map ψ (sumDef_192 v) = map f (sumDef_192 y) := by
    rw [aux_sym_11004.eq_of_ring_hom_lem_44 ψ v, aux_sym_11004.eq_of_ring_hom_lem_44 f y]
    exact congrArg sumDef_192 (funext fun α => (congrArg ψ (aux_sym_6589 α)).trans (hm α))
  have e1 := ((aux_sym_6682 s n A (sumDef_192 v)).2.2.2.2.2.1 _ A.subtype).1 G.val
  have e2 := ((aux_sym_6682 s n A (sumDef_192 v)).2.2.2.2.2.1 _ ψ).1 G.val
  have aux_sym_755 : (aux_sym_6299 G.val (sumDef_192 v)).support ⊆ finsetSumDef_19 s n d := ((aux_sym_6682 s n A (sumDef_192 v)).2.2.2.1 d ((aux_sym_6682 s n A 0).2.2.2.2.1 d v).1).1 G.val
  obtain ⟨G', aux_sym_7858⟩ : ∃ G' : GL (Fin n) L, G.val.map ψ = G'.val := ⟨Matrix.GeneralLinearGroup.map ψ G, rfl⟩
  rw [hG, a1] at e1
  rw [aux_sym_7858, a2] at e2
  generalize aux_sym_6299 G.val (sumDef_192 v) = P at e1 e2 aux_sym_755
  refine ⟨G', fun α => P.coeff α, fun α => ?_⟩
  rw [← e1, ← e2]
  exact ⟨(coeff_map A.subtype P α).symm, coeff_map ψ P α, fun a => notMem_support_iff.1 fun q => a (aux_sym_755 q)⟩
attribute [local irreducible] finsetSumDef_19 aux_sym_6299 sumDef_192 in
theorem AuxNs3434 : derivationMvpolyMatrixDef_5 → aux_sym_4033.AuxNs96 → aux_sym_4033.numberFieldFinrankAlgHomDef_4 → aux_sym_4033.numberFieldMvpolyPolyDef_7 → AuxNs3918 := by
  intro aux_sym_6682 sp sh sr s n d p K _ _ x τ g Q u₀ w gen hw hQ
  obtain ⟨u, r₀, u0, h⟩ := sp K (AlgebraicClosure K) (finsetSumDef_19 s n d) (Fin p ⊕ (Fin n × Fin n) ⊕ (Fin n × Fin n) ⊕ finsetSumDef_19 s n d) x
    (Sum.elim (fun a => algebraMap K _ (τ a)) (Sum.elim (fun q => g.val q.1 q.2) (Sum.elim (fun q => (g⁻¹).val q.1 q.2) fun α => algebraMap K _ (aeval τ (Q α).leadingCoeff)⁻¹))) gen
  refine ⟨u, u0, fun r => ?_⟩
  choose c hc using fun α => sr p (r * r₀) (Q α)
  refine ⟨r * r₀ + 1 + ∑ α ∈ finsetSumDef_19 s n d, c α, fun F _ _ y H hr H1 hy n0 sz => ?_⟩
  rw [map_mul] at n0
  obtain ⟨L, _, _, _, A, ψ, fr, aux_sym_4469, hP⟩ := h F y hy (left_ne_zero_of_mul n0)
  have fL : finrank ℚ L ≤ r * r₀ := by
    rw [← finrank_mul_finrank ℚ F L, hr]
    exact Nat.mul_le_mul_left _ fr
  simp only [Sum.forall, Sum.elim_inl, Sum.elim_inr, Prod.forall, Subtype.forall] at aux_sym_4469
  obtain ⟨G, z, hz⟩ := aux_sym_11004.aux_sym_105 aux_sym_6682 (algebraMap K (AlgebraicClosure K)) (algebraMap F L) x y g A ψ aux_sym_4469.2.1 aux_sym_4469.2.2.1 fun α => by
    have := hP (X α)
    rwa [aeval_X, aeval_X] at this
  refine ⟨L, inferInstance, inferInstance, inferInstance, G, fL.trans ((Nat.le_succ _).trans (Nat.le_add_right _ _)), fun α => ?_⟩
  rw [(hz α).2.1]
  by_cases a : α ∈ finsetSumDef_19 s n d
  · have k := aux_sym_4033.AuxNs5525.aux_sym_216 (algebraMap K (AlgebraicClosure K)) (algebraMap F L) ψ hw (right_ne_zero_of_mul n0) aux_sym_4469.1 hP (z α) (hQ α).1 (aux_sym_4469.2.2.2 α a) (by
      rw [(hz α).1]
      exact (hQ α).2)
    exact aux_sym_4033.AuxNs5525.up (hc α L (fun i => algebraMap F L (aeval y (w i) / aeval y u₀)) (ψ (z α)) H fL H1 (fun i => ((sh F _).2.2 L H).1.2 (sz i)) k.1 k.2)
      (aux_sym_4033.AuxNs5525.mono H1 ((Finset.single_le_sum (f := c) (fun _ _ => Nat.zero_le _) a).trans (Nat.le_add_left _ (r * r₀ + 1))))
  · rw [(hz α).2.2 a, map_zero]
    exact aux_sym_4033.AuxNs5525.up aux_sym_4033.AuxNs5525.aux_sym_256 (aux_sym_4033.AuxNs5525.aux_sym_62 H1 ((Nat.le_add_left 1 (r * r₀)).trans (Nat.le_add_right _ (∑ α ∈ finsetSumDef_19 s n d, c α))))
end aux_sym_7646
