module
public import Proofs.NumberField.NumberFieldPlaceMvpoly6
public import Proofs.Derivation.DerivationMvpolyLinearMapEq

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.AuxNs417.AuxNs4726.AuxNs386
open MvPolynomial aux_sym_5167.V.AuxNs417.AuxNs4726.Derivation

theorem sum_eq_of_derivation_lem_10 {ι A : Type} [CommRing A] [Algebra ℚ A] (s : Finset ι) (g : ι → A)
    (D : ι → Derivation ℚ A A) (y : A) : (∑ j ∈ s, g j • D j) y = ∑ j ∈ s, g j * D j y := by
  rw [← Derivation.coeFnAddMonoidHom_apply, map_sum, Finset.sum_apply]
  simp [Derivation.coeFnAddMonoidHom_apply, Derivation.smul_apply]

variable (S : System) (lead : S.B → S.σ)

def mvpolyAlgHomDef_24 (i : S.ν) : MvPolynomial (S.σ ⊕ S.ν) ℚ := map (algebraMap ℤ ℚ) (S.ρ i)

def mvpolyIdealDef_34 : Ideal (MvPolynomial (S.σ ⊕ S.ν) ℚ) :=
  Ideal.span (Set.range (mvpolyAlgHomDef_24 S) ∪ Set.range fun s : S.σ => X (.inl (lead (S.β (.inl s)))) - 1)

def mvpolyMatrixDef_19 : Matrix S.ν S.ν (MvPolynomial (S.σ ⊕ S.ν) ℚ) :=
  Matrix.of fun i j => pderiv (.inr j) ((mvpolyAlgHomDef_24 S) i)

def mvpolyMatrixDetDef_22 (t : S.σ) : S.σ ⊕ S.ν → MvPolynomial (S.σ ⊕ S.ν) ℚ :=
  Sum.elim (fun s => if s = t then (mvpolyMatrixDef_19 S).det else 0)
    (-(Matrix.mulVec (mvpolyMatrixDef_19 S).adjugate fun i => pderiv (.inl t) ((mvpolyAlgHomDef_24 S) i)))

def derivationMvpolySumDef (t : S.σ) : Derivation ℚ (MvPolynomial (S.σ ⊕ S.ν) ℚ) (MvPolynomial (S.σ ⊕ S.ν) ℚ) :=
  ∑ l, (mvpolyMatrixDetDef_22 S) t l • pderiv l

theorem mvpoly_sum_eq_lem_3 (t : S.σ) (q : MvPolynomial (S.σ ⊕ S.ν) ℚ) :
    (derivationMvpolySumDef S) t q = ∑ l, (mvpolyMatrixDetDef_22 S) t l * pderiv l q :=
  sum_eq_of_derivation_lem_10 _ _ _ _

theorem aux_eq_lem_13646 (t : S.σ) (l : S.σ ⊕ S.ν) : (derivationMvpolySumDef S) t (X l) = (mvpolyMatrixDetDef_22 S) t l := by
  rw [mvpoly_sum_eq_lem_3]
  simp [pderiv_X, Pi.single_apply]

theorem aux_eq_zero_lem_1739 (t : S.σ) (i : S.ν) : (derivationMvpolySumDef S) t ((mvpolyAlgHomDef_24 S) i) = 0 := by
  have h : Matrix.mulVec (mvpolyMatrixDef_19 S) (Matrix.mulVec (mvpolyMatrixDef_19 S).adjugate fun i => pderiv (.inl t) ((mvpolyAlgHomDef_24 S) i)) =
      (mvpolyMatrixDef_19 S).det • fun i => pderiv (.inl t) ((mvpolyAlgHomDef_24 S) i) := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec]
  have key : ∀ w : S.ν → MvPolynomial (S.σ ⊕ S.ν) ℚ,
      Matrix.mulVec (mvpolyMatrixDef_19 S) w = (mvpolyMatrixDef_19 S).det • (fun i => pderiv (.inl t) ((mvpolyAlgHomDef_24 S) i)) →
      ∑ x, w x * pderiv (.inr x) ((mvpolyAlgHomDef_24 S) i) = (mvpolyMatrixDef_19 S).det * pderiv (.inl t) ((mvpolyAlgHomDef_24 S) i) := by
    intro w hw
    have := congrFun hw i
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at this
    rw [← this]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [mvpoly_sum_eq_lem_3, Fintype.sum_sum_type]
  simp only [mvpolyMatrixDetDef_22, Sum.elim_inl, Sum.elim_inr, Pi.neg_apply, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, neg_mul, Finset.sum_neg_distrib]
  rw [key _ h]
  ring

theorem aux_ne_lem_122 (hl : S.auxDef_12805 lead) (t : S.aux_sym_311 lead) (s : S.σ) : lead (S.β (.inl s)) ≠ t.1 := by
  intro h
  apply t.2
  have := hl s
  rw [h] at this
  rw [this, h]

theorem aux_mem_lem_1611 (hl : S.auxDef_12805 lead) (t : S.aux_sym_311 lead) :
    ∀ a ∈ (mvpolyIdealDef_34 S) lead, (derivationMvpolySumDef S) t.1 a ∈ (mvpolyIdealDef_34 S) lead := by
  intro a ha
  induction ha using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨i, rfl⟩ | ⟨s, rfl⟩
    · rw [aux_eq_zero_lem_1739]; exact zero_mem _
    · rw [map_sub, Derivation.map_one_eq_zero, sub_zero, aux_eq_lem_13646]
      simp only [mvpolyMatrixDetDef_22, Sum.elim_inl, if_neg ((aux_ne_lem_122 S) lead hl t s)]
      exact zero_mem _
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul r x hx' hx =>
    rw [smul_eq_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (Ideal.mul_mem_left _ _ hx) (Ideal.mul_mem_right _ _ hx')

theorem det_aeval_eq_lem_2 {L : Type} [CommRing L] [Algebra ℚ L] (x : S.σ ⊕ S.ν → L) :
    aeval x (mvpolyMatrixDef_19 S).det = (Matrix.of fun i j => aeval x (pderiv (.inr j) (S.ρ i))).det := by
  rw [AlgHom.map_det]
  congr 1
  ext i j
  simp only [mvpolyMatrixDef_19, mvpolyAlgHomDef_24, pderiv_map, AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply]
  rw [aeval_map_algebraMap]

theorem aeval_eq_lem_19 {L : Type} [CommRing L] [Algebra ℚ L] (x : S.σ ⊕ S.ν → L) (i : S.ν) :
    aeval x ((mvpolyAlgHomDef_24 S) i) = aeval x (S.ρ i) := by
  rw [mvpolyAlgHomDef_24, aeval_map_algebraMap]

end aux_sym_5167.V.AuxNs417.AuxNs4726.AuxNs386
