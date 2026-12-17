import Proofs.Galois.GaloisIntermediateFieldNumberField14
import Proofs.MvPolynomial.MvpolyPolyMatrixEq38

set_option autoImplicit false
noncomputable section
open MvPolynomial Module
namespace aux_sym_4033
theorem AuxNs5525.eq_of_ring_hom_lem_44 {n d : ℕ} {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (x : finsetDef_141 n d → A) : map f (aux_decl_791 x) = aux_decl_791 fun α => f (x α) := by
  simp only [aux_decl_791, map_sum, map_monomial]
theorem AuxNs5525.hom {n d : ℕ} {A : Type} [CommRing A] (x : finsetDef_141 n d → A) : (aux_decl_791 x).IsHomogeneous d :=
  IsHomogeneous.sum _ _ _ fun α _ => isHomogeneous_monomial _ (AuxNs5525.aux_sym_377.1 α.2)
theorem AuxNs5525.aux_sym_105 (aux_sym_6682 : derivationMvpolyMatrixDef_4) {n d : ℕ} {K Ω F L : Type} [Field K] [Field Ω] [Field F] [Field L] (j : K →+* Ω) (f : F →+* L) (x : finsetDef_141 n d → K) (y : finsetDef_141 n d → F) (g : GL (Fin n) Ω)
    (A : Subring Ω) (ψ : A →+* L) (m1 : ∀ a b, g.val a b ∈ A) (aux_sym_1112 : ∀ a b, (g⁻¹).val a b ∈ A) (h : ∀ α, ∃ m : j (x α) ∈ A, ψ ⟨_, m⟩ = f (y α)) :
    ∃ (G : GL (Fin n) L) (z : AuxNs408 n → A), ∀ α, (z α : Ω) = (subst g.val (map j (aux_decl_791 x))).coeff α ∧ (subst G.val (map f (aux_decl_791 y))).coeff α = ψ (z α) ∧ (α ∉ finsetDef_141 n d → z α = 0) := by
  obtain ⟨G, hG⟩ := AuxNs5525.aux_sym_6360 A g m1 aux_sym_1112
  choose m hm using h
  have e1 := ((aux_sym_6682 n A (aux_decl_791 fun α => ⟨_, m α⟩)).2.2.2.2.2.1 _ A.subtype).1 G.val
  have e2 := ((aux_sym_6682 n A (aux_decl_791 fun α => ⟨_, m α⟩)).2.2.2.2.2.1 _ ψ).1 G.val
  rw [hG, AuxNs5525.eq_of_ring_hom_lem_44] at e1
  rw [AuxNs5525.eq_of_ring_hom_lem_44, funext hm] at e2
  have aux_sym_7858 : (Matrix.GeneralLinearGroup.map ψ G).val = G.val.map ψ := rfl
  refine ⟨Matrix.GeneralLinearGroup.map ψ G, fun α => (subst G.val (aux_decl_791 fun α => (⟨_, m α⟩ : A))).coeff α, fun α => ⟨?_, ?_, fun a => ?_⟩⟩
  · rw [AuxNs5525.eq_of_ring_hom_lem_44]
    exact (coeff_map A.subtype _ α).symm.trans (congrArg (·.coeff α) e1)
  · rw [aux_sym_7858, AuxNs5525.eq_of_ring_hom_lem_44, ← e2, coeff_map]
  · exact ((aux_sym_6682 n A _).2.2.1 G.val d (AuxNs5525.hom _)).coeff_eq_zero (mt AuxNs5525.aux_sym_377.2 a)
theorem AuxNs5525.up {L : Type} [Field L] {H H' : ℝ} {x : L} (h : AuxNs32 H x) (l : H ≤ H') : AuxNs32 H' x :=
  ⟨h.1.imp fun _ b => ⟨b.1, b.2.1.trans l, b.2.2⟩, fun ι => (h.2 ι).trans l⟩
theorem AuxNs5525.aux_sym_256 {L : Type} [Field L] : AuxNs32 (1 : ℕ) (0 : L) :=
  ⟨⟨1, one_pos, le_rfl, by rw [mul_zero]; exact isIntegral_zero⟩, fun ι => by rw [map_zero, norm_zero]; exact Nat.cast_nonneg _⟩
theorem AuxNs3434 : derivationMvpolyMatrixDef_4 → AuxNs96 → numberFieldFinrankAlgHomDef_4 → numberFieldMvpolyPolyDef_7 → AuxNs3918 := by
  intro aux_sym_6682 sp sh sr n d p K _ _ x τ g Q u₀ w gen hw hQ
  obtain ⟨u, r₀, u0, h⟩ := sp K (AlgebraicClosure K) (finsetDef_141 n d) (Fin p ⊕ (Fin n × Fin n) ⊕ (Fin n × Fin n) ⊕ finsetDef_141 n d) x
    (Sum.elim (fun a => algebraMap K _ (τ a)) (Sum.elim (fun q => g.val q.1 q.2) (Sum.elim (fun q => (g⁻¹).val q.1 q.2) fun α => algebraMap K _ (aeval τ (Q α).leadingCoeff)⁻¹))) gen
  generalize algebraMap K (AlgebraicClosure K) = j at hQ h
  refine ⟨u, u0, fun r => ?_⟩
  choose c hc using fun α => sr p (r * r₀) (Q α)
  refine ⟨r * r₀ + 1 + ∑ α ∈ finsetDef_141 n d, c α, fun F _ _ y H hr H1 hy n0 sz => ?_⟩
  rw [map_mul] at n0
  obtain ⟨L, _, _, _, A, ψ, fr, aux_sym_4469, hP⟩ := h F y hy (left_ne_zero_of_mul n0)
  have fL : finrank ℚ L ≤ r * r₀ := by
    rw [← finrank_mul_finrank ℚ F L, hr]
    exact Nat.mul_le_mul_left _ fr
  simp only [Sum.forall, Sum.elim_inl, Sum.elim_inr, Prod.forall, Subtype.forall] at aux_sym_4469
  obtain ⟨G, z, hz⟩ := AuxNs5525.aux_sym_105 aux_sym_6682 j (algebraMap F L) x y g A ψ aux_sym_4469.2.1 aux_sym_4469.2.2.1 fun α => by
    have := hP (X α)
    rwa [aeval_X, aeval_X] at this
  refine ⟨L, inferInstance, inferInstance, inferInstance, G, fL.trans ((Nat.le_succ _).trans (Nat.le_add_right _ _)), fun α => ?_⟩
  rw [(hz α).2.1]
  by_cases a : α ∈ finsetDef_141 n d
  · have k := AuxNs5525.aux_sym_216 j (algebraMap F L) ψ hw (right_ne_zero_of_mul n0) aux_sym_4469.1 hP (z α) (hQ α).1 (aux_sym_4469.2.2.2 α a) (by
      rw [(hz α).1]
      exact (hQ α).2)
    exact AuxNs5525.up (hc α L (fun i => algebraMap F L (aeval y (w i) / aeval y u₀)) (ψ (z α)) H fL H1 (fun i => ((sh F _).2.2 L H).1.2 (sz i)) k.1 k.2)
      (AuxNs5525.mono H1 ((Finset.single_le_sum (f := c) (fun _ _ => Nat.zero_le _) a).trans (Nat.le_add_left _ (r * r₀ + 1))))
  · rw [(hz α).2.2 a, map_zero]
    exact AuxNs5525.up AuxNs5525.aux_sym_256 (AuxNs5525.aux_sym_62 H1 ((Nat.le_add_left 1 (r * r₀)).trans (Nat.le_add_right _ (∑ α ∈ finsetDef_141 n d, c α))))
end aux_sym_4033
