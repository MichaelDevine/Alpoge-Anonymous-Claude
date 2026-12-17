import Proofs.MvPolynomial.MvpolyMatrixDetLe46

set_option autoImplicit false
noncomputable section
namespace AuxNs5875.AuxNs399
open Matrix Complex aux_sym_6671 aux_sym_6671.L AuxNs1671.S MvPolynomial
open AuxNs1671 hiding aux_sym_6119
open aux_sym_9078 (aux_sym_3628 aux_sym_6119 aux_sym_6975 aux_sym_5808 aux_sym_9136 AuxNs5727 aux_sym_1465)
open aux_sym_2832 (co aux_sym_10858 aux_sym_9323 aux_sym_358 aux_sym_3063 aux_sym_6554)
open aux_sym_3620 (E Le aux_sym_6058 aux_sym_302 aux_sym_10407 aux_sym_8093)
open aux_sym_4729.B
variable {g M R : ℕ} {𝒯 : Finset (Finset (aux_sym_6119 g M))}

theorem aux_sym_10103 {q : ℚ} (h : aux_sym_4729.aux_sym_1701 R q) : aux_sym_4729.aux_sym_4554 R q := by
  obtain ⟨P, p0, d, c, e⟩ := h
  refine ⟨?_, aux_sym_4729.K.AuxNs6209.den p0 c e⟩
  obtain ⟨P', p1, -, c', e'⟩ := aux_sym_4729.K.AuxNs6209.aux_decl_130 p0 c d e
  obtain rfl | z := eq_or_ne q 0
  exacts [Nat.zero_le _, Rat.den_inv_of_ne_zero z ▸ aux_sym_4729.K.AuxNs6209.den p1 c' e']
theorem aux_decl_139 (li : aux_sym_556) : aux_sym_1409 := fun n D μ₀ h₀ g r B 𝔲 e R ⟨aux_sym_10448, aux_sym_8744, aux_sym_6198, sα, h_step_24769, _⟩ => by
  obtain ⟨h_step_33566, sd, -⟩ : aux_sym_4729.aux_sym_2788 B.D R := aux_sym_6198.1
  replace h_step_33566 : aux_sym_6058 R := h_step_33566
  refine ⟨aux_sym_8093 3 aux_sym_10448.1, aux_sym_8093 3 (le_add_self.trans aux_sym_8744), fun i p p' => aux_lem_31587 (aux_sym_10103 (h_step_24769 i p p')) (aux_sym_3620.aux_le_lem_6896 3 R), fun t h A aux_sym_2105 b i => ?_⟩
  have cd : Fintype.card ((aux_sym_6975 (g + r) × aux_sym_6975 (g + r)) ⊕ Fin B.D.n) ≤ E 1 R := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    exact aux_sym_10407 h_step_33566 (.add (.mul (.add (.aux_decl_256 aux_sym_8744) (.aux_decl_256 aux_sym_8744)) (.add (.aux_decl_256 aux_sym_8744) (.aux_decl_256 aux_sym_8744))) (.aux_decl_256 sd.1))
  obtain ⟨Q, hQ, ht⟩ := li _ _ _ (fromRows (of fun p i => e.ρ (Pi.single i 1) p.1 p.2) e.α) (h_step_33566.E 1) cd
    ((Fintype.card_fin n).trans_le (aux_sym_8093 1 aux_sym_10448.1)) (by
      rintro (p | p) j
      exacts [aux_lem_31587 (aux_sym_10103 (h_step_24769 j p.1 p.2)) (aux_sym_3620.aux_le_lem_6896 1 R), aux_lem_31587 (aux_sym_10103 (sα p j)) (aux_sym_3620.aux_le_lem_6896 1 R)])
  generalize hP : fromRows (of fun (p : aux_sym_6975 (g + r) × aux_sym_6975 (g + r)) i => e.ρ (Pi.single i 1) p.1 p.2) e.α = P at hQ
  have inj : ∀ x, P *ᵥ x = 0 → x = 0 := fun x z => by
    subst hP
    refine e.inj.2.1 x (Matrix.ext fun p p' => Eq.trans ?_ (congrFun z (.inl (p, p')))) (funext fun j => congrFun z (.inr j))
    conv_lhs => rw [pi_eq_sum_univ' x, map_sum]
    simp [Matrix.sum_apply, mulVec, dotProduct, mul_comm]
  have aux_sym_10925 : Q * P = 1 := aux_eq_lem_4159 fun v => sub_eq_zero.1 (inj _ (by
    rw [mulVec_sub, mulVec_mulVec, ← Matrix.mul_assoc, hQ, one_mulVec, sub_self]))
  have aux_sym_2926 : ∀ p, |(aux_sym_3042 ℝ P *ᵥ t) p| ≤ A := by
    subst hP
    rintro (p | p)
    · simpa [aux_sym_3042, mulVec, dotProduct, mul_comm] using b p.1 p.2
    · have := congrFun (AuxNs5249.complex_eq_zero_lem_31 e (k := 1) (aux_sym_5801 ofRealHom h)) p
      refine (abs_eq_zero.2 (ofReal_eq_zero.1 ?_)).trans_le aux_sym_2105
      simpa [aux_sym_3042, mulVec, dotProduct] using this
  rw [← one_mulVec t, ← show aux_sym_3042 ℝ (1 : aux_sym_5046 n ℚ) = 1 from Matrix.map_one _ Rat.cast_zero Rat.cast_one, ← aux_sym_10925, eq_of_matrix_lem_643, ← mulVec_mulVec]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ ((E 2 R : ℝ) * A) fun p _ => ?_).trans ?_)
  · rw [abs_mul]
    refine mul_le_mul ?_ (aux_sym_2926 p) (abs_nonneg _) (Nat.cast_nonneg _)
    have := aux_le_lem_797 (ht i p)
    rw [aux_sym_3620.aux_eq_lem_9873] at this
    exact show |((Q i p : ℚ) : ℝ)| ≤ E 2 R by exact_mod_cast this
  · rw [nsmul_eq_mul, ← mul_assoc, ← Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (aux_sym_302 h_step_33566 (.mul (.aux_decl_256 (aux_sym_3620.up cd)) (.aux_decl_256 le_rfl)))) aux_sym_2105
end AuxNs5875.AuxNs399
