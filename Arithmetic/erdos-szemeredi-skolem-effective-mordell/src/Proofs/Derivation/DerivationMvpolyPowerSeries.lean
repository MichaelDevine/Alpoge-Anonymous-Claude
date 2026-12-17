module
public import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly112

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs6255
open Finset

namespace AuxNs1482

def derivationDef_47 {A : Type} [CommRing A] [Algebra ℚ A] (f : A → A) (aux_sym_1264 : ∀ a b, f (a + b) = f a + f b)
    (hmul : ∀ a b, f (a * b) = a * f b + b * f a) : Derivation ℚ A A where
  toFun := f
  map_add' := aux_sym_1264
  map_smul' q a := by simpa using map_rat_smul (AddMonoidHom.mk' f aux_sym_1264) q a
  map_one_eq_zero' := by
    have h := hmul 1 1
    simp only [mul_one] at h
    linear_combination -h
  leibniz' a b := by simp [hmul, smul_eq_mul]

def aux_decl_902 {M E E' : Type} [CommRing E] [CommRing E'] (f : E → E') (q : MvPolynomial M E) : MvPolynomial M E' :=
  ∑ β ∈ q.support, MvPolynomial.monomial β (f (q.coeff β))

lemma coeff_eq_of_mvpoly_lem_67 {M E E' : Type} [CommRing E] [CommRing E'] (f : E → E') (h : f 0 = 0) (q : MvPolynomial M E)
    (β : M →₀ ℕ) : (aux_decl_902 f q).coeff β = f (q.coeff β) := by
  classical
  rw [aux_decl_902, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial, Finset.sum_ite_eq', MvPolynomial.mem_support_iff]
  split_ifs with hβ
  · rfl
  · rw [not_not.mp hβ, h]

lemma mvpoly_eq_lem_191 {M E E' : Type} [CommRing E] [CommRing E'] (f : E → E') (h : f 0 = 0) (β : M →₀ ℕ) (c : E) :
    aux_decl_902 f (MvPolynomial.monomial β c) = MvPolynomial.monomial β (f c) := by
  classical
  ext β'
  rw [coeff_eq_of_mvpoly_lem_67 f h, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
  split_ifs
  · rfl
  · exact h

lemma eq_of_mvpoly_lem_121 {M E E' E'' : Type} [CommRing E] [CommRing E'] [CommRing E''] (f : E → E') (h : f 0 = 0)
    (g : E' → E'') (h' : g 0 = 0) (q : MvPolynomial M E) : aux_decl_902 g (aux_decl_902 f q) = aux_decl_902 (g ∘ f) q := by
  ext β
  rw [coeff_eq_of_mvpoly_lem_67 g h', coeff_eq_of_mvpoly_lem_67 f h, coeff_eq_of_mvpoly_lem_67 (g ∘ f) (by simp [h, h'])]
  rfl

lemma mvpoly_sum_eq_lem_17 {E M : Type} [CommRing E] [Fintype M] (D : M → E → E) (q : MvPolynomial M E) :
    mvpolyCoeffSumDef_23 D q = ∑ i, MvPolynomial.X i * aux_decl_902 (D i) q :=
  rfl

section Step
variable {E M : Type} [CommRing E] [Algebra ℚ E] [Fintype M] (D : M → Derivation ℚ E E)
  (δ : Derivation ℚ (MvPolynomial M E) (MvPolynomial M E)) (hδ : ∀ q, δ q = mvpolyCoeffSumDef_23 (fun i => D i) q)
include hδ

lemma mvpoly_sum_eq_lem_13 (c : E) : δ (MvPolynomial.C c) = ∑ i, MvPolynomial.X i * MvPolynomial.C (D i c) := by
  rw [hδ, mvpoly_sum_eq_lem_17]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← MvPolynomial.monomial_zero', mvpoly_eq_lem_191 _ (map_zero (D i)), MvPolynomial.monomial_zero']

lemma mvpoly_eq_zero_lem_4 (j : M) : δ (MvPolynomial.X j) = 0 := by
  rw [hδ, mvpoly_sum_eq_lem_17]
  refine Finset.sum_eq_zero fun i _ => ?_
  have h0 : aux_decl_902 (D i) (MvPolynomial.X j : MvPolynomial M E) = 0 := by
    rw [show (MvPolynomial.X j : MvPolynomial M E) = MvPolynomial.monomial (Finsupp.single j 1) 1 from rfl,
      mvpoly_eq_lem_191 _ (map_zero (D i)), Derivation.map_one_eq_zero, MvPolynomial.monomial_zero]
  rw [h0, mul_zero]

end Step

section Mat
variable {O R₀ ι M : Type} [CommRing O] [CommRing R₀] [Fintype ι] [DecidableEq ι]

def mvpolyMatrixRingHomDef_23 (φ : O →+* Matrix ι ι R₀) : MvPolynomial M O →+* Matrix ι ι (MvPolynomial M R₀) :=
  AddMonoidAlgebra.liftNCRingHom ((MvPolynomial.C : R₀ →+* MvPolynomial M R₀).mapMatrix.comp φ)
    ((Matrix.scalar ι : MvPolynomial M R₀ →+* _).toMonoidHom.comp (MvPolynomial.monomialOneHom R₀ M))
    (fun _ _ => (Matrix.scalar_commute _ (fun r => Commute.all _ r) _).symm)

lemma eq_of_mvpoly_matrix_lem_23 (φ : O →+* Matrix ι ι R₀) (q : MvPolynomial M O) (a b : ι) :
    mvpolyMatrixRingHomDef_23 φ q a b = aux_decl_902 (fun o => φ o a b) q := by
  induction q using MvPolynomial.induction_on' with
  | monomial u o =>
    rw [mvpoly_eq_lem_191 _ (by simp), ← MvPolynomial.single_eq_monomial]
    simp [mvpolyMatrixRingHomDef_23, Matrix.mul_apply, Matrix.scalar_apply, Matrix.diagonal_apply]
    rw [show MvPolynomial.monomialOneHom R₀ M (Multiplicative.ofAdd u) = MvPolynomial.monomial u 1 from rfl,
      MvPolynomial.C_mul_monomial, mul_one]
  | add p q hp hq =>
    rw [map_add, Matrix.add_apply, hp, hq]
    have hz : (fun o : O => φ o a b) 0 = 0 := by simp
    ext β
    simp [coeff_eq_of_mvpoly_lem_67 (fun o : O => φ o a b) hz]

lemma mvpoly_eq_of_matrix_ring_hom_lem_3 (φ : O →+* Matrix ι ι R₀) (i : M) (q : MvPolynomial M O) (a b : ι) :
    mvpolyMatrixRingHomDef_23 φ (MvPolynomial.X i * q) a b = MvPolynomial.X i * mvpolyMatrixRingHomDef_23 φ q a b := by
  have hX : mvpolyMatrixRingHomDef_23 φ (MvPolynomial.X i) = Matrix.scalar ι (MvPolynomial.X i) := by
    rw [show (MvPolynomial.X i : MvPolynomial M O) = MvPolynomial.monomial (Finsupp.single i 1) 1 from rfl,
      ← MvPolynomial.single_eq_monomial]
    simp only [mvpolyMatrixRingHomDef_23, AddMonoidAlgebra.liftNCRingHom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
    simp
    rw [Matrix.map_one _ (map_zero _) (map_one _), one_mul]
    rfl
  rw [map_mul, hX, Matrix.scalar_apply, Matrix.diagonal_mul]

lemma mvpoly_eq_of_matrix_ring_hom_lem (φ : O →+* Matrix ι ι R₀) (o : O) (a b : ι) :
    mvpolyMatrixRingHomDef_23 (M := M) φ (MvPolynomial.C o) a b = MvPolynomial.C (φ o a b) := by
  rw [eq_of_mvpoly_matrix_lem_23, ← MvPolynomial.monomial_zero', mvpoly_eq_lem_191 _ (by simp), MvPolynomial.monomial_zero']

lemma det_mem_of_matrix_ideal_lem {R n : Type} [CommRing R] [Fintype n] [DecidableEq n] (I : Ideal R) (A B : Matrix n n R)
    (h : ∀ a b, A a b - B a b ∈ I) : A.det - B.det ∈ I := by
  rw [← Ideal.Quotient.eq, RingHom.map_det, RingHom.map_det]
  congr 1
  ext a b
  exact Ideal.Quotient.eq.mpr (h a b)

end Mat

section AuxNs1802
variable {k K : Type} [Field k] [Field K] [Algebra k K] {𝓑 : AuxNs143 k K} {ι M : Type} [DecidableEq ι]
  {P : AuxNs216 𝓑.D (𝓑.AuxNs73 ⊕ ι)} (Y : AuxNs447 P) {e : ℕ} (Φ : aux_sym_2892 Y e) (p : M → ι)

def derivationFinsetSumDef_3 (i : M) : Derivation ℚ P.L P.L :=
  derivationDef_47 (fun c => ∑ j, auxDef_189 P (p i) j • P.pd (.inl j) c)
    (fun a b => by simp [Finset.sum_add_distrib, mul_add])
    (fun a b => by
      simp only [Derivation.leibniz, smul_eq_mul, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1 <;> exact Finset.sum_congr rfl fun j _ => by ring)

lemma sum_eq_lem_604 (i : M) (c : P.L) : derivationFinsetSumDef_3 p i c = ∑ j, auxDef_189 P (p i) j • P.pd (.inl j) c := rfl

def derivationFinsetSumDef (i : M) : Derivation ℚ Y.E Y.E :=
  derivationDef_47 (fun g => ∑ j, auxDef_189 P (p i) j • Y.pd (.inl j) g)
    (fun a b => by simp [Finset.sum_add_distrib, smul_add])
    (fun a b => by
      simp only [Derivation.leibniz, smul_eq_mul, smul_add, mul_smul_comm, Finset.sum_add_distrib,
        Finset.mul_sum])

lemma sum_eq_lem_323 (i : M) (g : Y.E) : derivationFinsetSumDef Y p i g = ∑ j, auxDef_189 P (p i) j • Y.pd (.inl j) g := rfl

lemma aux_mem_lem_756 (i : M) (g : Y.E) (hg : g ∈ Φ.O) : derivationFinsetSumDef Y p i g ∈ Φ.O :=
  Φ.O.sum_mem fun _ _ => Φ.O.smul_mem (Φ.aux_sym_940 _ g hg) _

def derivationDef_107 (i : M) : Derivation ℚ Φ.O Φ.O :=
  derivationDef_47 (fun g => ⟨derivationFinsetSumDef Y p i g, aux_mem_lem_756 Y Φ p i g g.2⟩)
    (fun a b => Subtype.ext (map_add (derivationFinsetSumDef Y p i) (a : Y.E) b))
    (fun a b => Subtype.ext (by simp))

lemma aux_eq_lem_14585 (i : M) (g : Φ.O) : (derivationDef_107 Y Φ p i g : Y.E) = derivationFinsetSumDef Y p i g := rfl

def derivationDef_105 (a : 𝓑.AuxNs73) : Derivation ℚ P.L P.L :=
  derivationDef_47 (aux_decl_104 P a) (map_add _) (fun a b => by simp [Derivation.leibniz, smul_eq_mul])

lemma aux_eq_lem_15920 (i : M) (g : Φ.O) (a b : Fin (𝓑.m + 1)) : Φ.mat (derivationDef_107 Y Φ p i g) a b = derivationFinsetSumDef_3 p i (Φ.mat g a b) := by
  have h : derivationDef_107 Y Φ p i g = ∑ j, auxDef_189 P (p i) j • (⟨_, Φ.aux_sym_940 (.inl j) g g.2⟩ : Φ.O) := by
    apply Subtype.ext
    simp [aux_eq_lem_14585, sum_eq_lem_323]
  rw [h, map_sum, sum_eq_lem_604, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, Matrix.smul_apply, Φ.fld_2041, Matrix.map_apply, smul_eq_mul]

end AuxNs1802

section Points
variable {k K : Type} [Field k] [Field K] [Algebra k K] {𝓑 : AuxNs143 k K} {ι : Type} [DecidableEq ι]
  {P : AuxNs216 𝓑.D (𝓑.AuxNs73 ⊕ ι)} (Y : AuxNs447 P) {e : ℕ} (Φ : aux_sym_2892 Y e)

lemma aux_lem_14735 (q : 𝓑.AuxNs73 ⊕ ι) : ((e : P.L) - P.x q 𝓑.t) ≠ 0 := by
  intro h
  have h1 : P.x q 𝓑.t = P.x q (e : K) := by
    rw [map_natCast]
    linear_combination -h
  have h2 : 𝓑.t = (e : K) := (P.x q).toRingHom.injective h1
  apply 𝓑.transcendental
  rw [h2, ← map_natCast (algebraMap k K) e]
  exact isAlgebraic_algebraMap _

lemma aux_eq_zero_lem_1631 (j : 𝓑.AuxNs73) (q : ι) (f : K) : P.pd (.inl j) (P.x (.inr q) f) = 0 := by
  rw [P.fld_2950]
  simp

lemma aux_eq_lem_3128 (j : 𝓑.AuxNs73) :
    P.pd (.inl j) (aux_decl_270 P e) = -(((e : P.L) - P.x (.inl j) 𝓑.t)⁻¹ * aux_decl_270 P e) := by
  have hN : aux_decl_270 P e = ((e : P.L) - P.x (.inl j) 𝓑.t) * ∏ l ∈ univ.erase j, ((e : P.L) - P.x (.inl l) 𝓑.t) :=
    (Finset.mul_prod_erase _ _ (mem_univ j)).symm
  have h_step_12352 : P.pd (.inl j) (∏ l ∈ univ.erase j, ((e : P.L) - P.x (.inl l) 𝓑.t)) = 0 := by
    apply Finset.prod_induction _ (fun x => P.pd (.inl j) x = 0)
    · intro a b ha hb
      rw [Derivation.leibniz, ha, hb, smul_zero, smul_zero, add_zero]
    · exact Derivation.map_one_eq_zero _
    · intro l hl
      rw [map_sub, Derivation.map_natCast, P.fld_2950]
      simp [Ne.symm (Finset.ne_of_mem_erase hl)]
  have hj : P.pd (.inl j) ((e : P.L) - P.x (.inl j) 𝓑.t) = -1 := by
    rw [map_sub, Derivation.map_natCast, P.fld_2950]
    simp [𝓑.fld_969]
  rw [hN, Derivation.leibniz, h_step_12352, hj, smul_zero, zero_add, smul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ (aux_lem_14735 (e := e) (.inl j)), one_mul, mul_neg_one]

lemma matrix_sum_eq_lem_18 (a : 𝓑.AuxNs73) (c : P.L) :
    aux_decl_104 P a c = ∑ j, (Matrix.of fun j b => aux_sym_317 P (.inl j) b)⁻¹ a j * P.pd (.inl j) c := by
  simp [aux_decl_104]

lemma matrix_eq_lem_92 (a : 𝓑.AuxNs73) (j : 𝓑.AuxNs73) :
    aux_decl_104 P a (P.x (.inl j) 𝓑.t) = (Matrix.of fun j b => aux_sym_317 P (.inl j) b)⁻¹ a j := by
  rw [matrix_sum_eq_lem_18]
  simp [P.fld_2950, 𝓑.fld_969]

lemma aux_sym_622 (q : ι) (n : ℕ) : Y.aux_sym_308 q n ∈ Φ.O := by
  have h0 : Y.kernel (.inr q) - ∑ j, auxDef_189 P q j • Y.kernel (.inl j) ∈ Φ.O :=
    Φ.O.sub_mem (Φ.fld_1873 _) (Φ.O.sum_mem fun _ _ => Φ.O.smul_mem (Φ.fld_1873 _) _)
  have aux_sym_6565 : ∀ m, (Y.pd (.inr q))^[m] (Y.kernel (.inr q) - ∑ j, auxDef_189 P q j • Y.kernel (.inl j)) ∈ Φ.O := by
    intro m
    induction m with
    | zero => exact h0
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      exact Φ.aux_sym_940 _ _ ih
  rw [AuxNs447.aux_sym_308, Rat.smul_def, ← map_ratCast (algebraMap P.L Y.E)]
  exact Φ.O.mul_mem (Φ.O.algebraMap_mem _) (aux_sym_6565 n)

lemma trace_sum_lem_3 (q : ι) : (Φ.mat ⟨Y.aux_sym_308 q 0, aux_sym_622 Y Φ q 0⟩).trace =
    ((e : P.L) - P.x (.inr q) 𝓑.t)⁻¹ - ∑ j, auxDef_189 P q j * ((e : P.L) - P.x (.inl j) 𝓑.t)⁻¹ := by
  have h : (⟨Y.aux_sym_308 q 0, aux_sym_622 Y Φ q 0⟩ : Φ.O) =
      ⟨_, Φ.fld_1873 (.inr q)⟩ - ∑ j, auxDef_189 P q j • (⟨_, Φ.fld_1873 (.inl j)⟩ : Φ.O) := by
    apply Subtype.ext
    simp [AuxNs447.aux_sym_308]
  rw [h, map_sub, map_sum, Matrix.trace_sub, Matrix.trace_sum, Φ.trace_fld]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, Matrix.trace_smul, Φ.trace_fld, smul_eq_mul]

end Points

section AuxNs4657
variable {k K : Type} [Field k] [Field K] [Algebra k K] {𝓑 : AuxNs143 k K} {ι M : Type} [DecidableEq ι]
  {P : AuxNs216 𝓑.D (𝓑.AuxNs73 ⊕ ι)} (p : M → ι)

lemma aux_eq_zero_lem_128 (i : M) (q : ι) (f : K) : derivationFinsetSumDef_3 p i (P.x (.inr q) f) = 0 := by
  simp [sum_eq_lem_604, aux_eq_zero_lem_1631]

lemma aux_eq_zero_lem_1642 (i : M) (e : ℕ) (q : ι) : derivationFinsetSumDef_3 p i ((e : P.L) - P.x (.inr q) 𝓑.t)⁻¹ = 0 := by
  rw [sum_eq_lem_604]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [Derivation.leibniz_inv, map_sub, Derivation.map_natCast, aux_eq_zero_lem_1631]
  simp

lemma sum_eq_lem_438 (i : M) (c : P.L) : derivationFinsetSumDef_3 p i c = ∑ a, aux_sym_317 P (.inr (p i)) a * aux_decl_104 P a c := by
  simp only [sum_eq_lem_604, auxDef_189, matrix_eq_lem_92]
  simp only [matrix_sum_eq_lem_18, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

end AuxNs4657

section Main
variable {k K : Type} [Field k] [Field K] [Algebra k K] {𝓑 : AuxNs143 k K} {ι M : Type} [DecidableEq ι] [Fintype M]
  {P : AuxNs216 𝓑.D (𝓑.AuxNs73 ⊕ ι)} (Y : AuxNs447 P) {e : ℕ} (Φ : aux_sym_2892 Y e) (p : M → ι)

lemma eq_of_derivation_mvpoly_lem_10 (h_step_45728 : Derivation ℚ (MvPolynomial M P.L) (MvPolynomial M P.L))
    (h_step_10737 : ∀ q, h_step_45728 q = mvpolyCoeffSumDef_23 (fun i => ⇑(derivationFinsetSumDef_3 p i)) q)
    (h_step_22018 : Derivation ℚ (MvPolynomial 𝓑.AuxNs73 P.L) (MvPolynomial 𝓑.AuxNs73 P.L))
    (h_step_44505 : ∀ q, h_step_22018 q = mvpolyCoeffSumDef_23 (fun a => ⇑(derivationDef_105 (P := P) a)) q) (q : MvPolynomial 𝓑.AuxNs73 P.L) :
    aux_sym_6637 (fun i => aux_sym_317 P (.inr (p i))) (mvpolyCoeffSumDef_7 P q) = h_step_45728 (aux_sym_6637 (fun i => aux_sym_317 P (.inr (p i))) q) := by
  have hF : ∀ q, mvpolyCoeffSumDef_7 P q = h_step_22018 q := fun q => (h_step_44505 q).symm
  have h_step_49382 : ∀ a, h_step_45728 (aux_sym_6637 (fun i => aux_sym_317 P (.inr (p i))) (MvPolynomial.X a)) = 0 := by
    intro a
    rw [aux_sym_6637, MvPolynomial.aeval_X, map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [Derivation.leibniz, mvpoly_eq_zero_lem_4 _ h_step_45728 h_step_10737, mvpoly_sum_eq_lem_13 _ h_step_45728 h_step_10737]
    simp [aux_sym_317, aux_eq_zero_lem_128]
  induction q using MvPolynomial.induction_on
  next c =>
    rw [hF, mvpoly_sum_eq_lem_13 _ h_step_22018 h_step_44505, aux_sym_6637, aux_sym_6637, map_sum, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq,
      mvpoly_sum_eq_lem_13 _ h_step_45728 h_step_10737]
    simp only [map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, sum_eq_lem_438,
      Finset.sum_mul, map_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by
      rw [show ∀ b c, derivationDef_105 (P := P) b c = aux_decl_104 P b c from fun _ _ => rfl]
      ring
  next f g hf hg =>
    rw [hF, map_add, ← hF, ← hF]
    simp only [aux_sym_6637, map_add] at hf hg ⊢
    rw [hf, hg]
  next f a hf =>
    rw [hF, Derivation.leibniz, mvpoly_eq_zero_lem_4 _ h_step_22018 h_step_44505, smul_zero, zero_add, smul_eq_mul, ← hF]
    have h := h_step_49382 a
    simp only [aux_sym_6637, map_mul] at hf h ⊢
    rw [hf, Derivation.leibniz, h, smul_zero, zero_add, smul_eq_mul]

lemma eq_of_derivation_mvpoly_lem (h_step_23417 : Derivation ℚ (MvPolynomial M Φ.O) (MvPolynomial M Φ.O))
    (h_step_31048 : ∀ q, h_step_23417 q = mvpolyCoeffSumDef_23 (fun i => ⇑(derivationDef_107 Y Φ p i)) q)
    (h_step_45728 : Derivation ℚ (MvPolynomial M P.L) (MvPolynomial M P.L))
    (h_step_10737 : ∀ q, h_step_45728 q = mvpolyCoeffSumDef_23 (fun i => ⇑(derivationFinsetSumDef_3 p i)) q) (g : MvPolynomial M Φ.O) :
    mvpolyMatrixRingHomDef_23 Φ.mat.toRingHom (h_step_23417 g) = (mvpolyMatrixRingHomDef_23 Φ.mat.toRingHom g).map h_step_45728 := by
  refine Matrix.ext fun a b => ?_
  rw [Matrix.map_apply, h_step_31048, h_step_10737, mvpoly_sum_eq_lem_17, mvpoly_sum_eq_lem_17, map_sum, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mvpoly_eq_of_matrix_ring_hom_lem_3, eq_of_mvpoly_matrix_lem_23, eq_of_mvpoly_matrix_lem_23, eq_of_mvpoly_lem_121 (⇑(derivationDef_107 Y Φ p i)) (map_zero _) _ (by simp),
    eq_of_mvpoly_lem_121 _ (by simp) (⇑(derivationFinsetSumDef_3 p i)) (map_zero _)]
  congr 2
  funext o
  exact aux_eq_lem_15920 Y Φ p i o a b

lemma mvpoly_trace_lem :
    (mvpolyMatrixRingHomDef_23 Φ.mat.toRingHom (∑ i, MvPolynomial.X i * MvPolynomial.C
      (⟨Y.aux_sym_308 (p i) 0, aux_sym_622 Y Φ (p i) 0⟩ : Φ.O))).trace =
    (∑ i, MvPolynomial.C ((e : P.L) - P.x (.inr (p i)) 𝓑.t)⁻¹ * MvPolynomial.X i) +
      ∑ i, MvPolynomial.X i * MvPolynomial.C (-∑ j, auxDef_189 P (p i) j * ((e : P.L) - P.x (.inl j) 𝓑.t)⁻¹) := by
  rw [map_sum, Matrix.trace_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : (mvpolyMatrixRingHomDef_23 Φ.mat.toRingHom (MvPolynomial.X i * MvPolynomial.C
      (⟨Y.aux_sym_308 (p i) 0, aux_sym_622 Y Φ (p i) 0⟩ : Φ.O))).trace =
      MvPolynomial.X i * MvPolynomial.C (Φ.mat ⟨Y.aux_sym_308 (p i) 0, aux_sym_622 Y Φ (p i) 0⟩).trace := by
    simp only [Matrix.trace, Matrix.diag, mvpoly_eq_of_matrix_ring_hom_lem_3, mvpoly_eq_of_matrix_ring_hom_lem, ← Finset.mul_sum, map_sum]
    rfl
  rw [h, trace_sum_lem_3, sub_eq_add_neg, map_add]
  ring

end Main

section Trunc
variable {k K : Type} [Field k] [Field K] [Algebra k K] {𝓑 : AuxNs143 k K} {ι M : Type} [DecidableEq ι] [Fintype M]
  {P : AuxNs216 𝓑.D (𝓑.AuxNs73 ⊕ ι)} (Y : AuxNs447 P) {e : ℕ} (Φ : aux_sym_2892 Y e) (p : M → ι)

lemma mvpoly_power_series_mem_lem (κ : PowerSeries (MvPolynomial M P.L)) (γ : M → ℕ → PowerSeries (MvPolynomial M P.L))
    (aux_sym_4200 : Y.AuxNs562 p κ γ) (T : PowerSeries (MvPolynomial M Φ.O))
    (hB : ∀ m β, ((PowerSeries.coeff m T).coeff β : Y.E) = (PowerSeries.coeff m (Y.mvpolyPowerSeriesSumDef p)).coeff β)
    (n : ℕ) (a b : Fin (𝓑.m + 1)) :
    PowerSeries.X ^ n ∣ (κ • (1 : Matrix _ _ _) + ∑ l, ∑ j ∈ range n, γ l j •
      (Φ.aux_decl_420 (Y.aux_sym_308 (p l) j)).map fun a => PowerSeries.C (MvPolynomial.C a) :
        Matrix (Fin (𝓑.m + 1)) (Fin (𝓑.m + 1)) (PowerSeries (MvPolynomial M P.L))) a b -
      PowerSeries.mk (fun m => mvpolyMatrixRingHomDef_23 Φ.mat.toRingHom (PowerSeries.coeff m T) a b) := by
  rw [PowerSeries.X_pow_dvd_iff]
  intro m hm
  rw [map_sub, PowerSeries.coeff_mk, sub_eq_zero]
  ext β
  rw [eq_of_mvpoly_matrix_lem_23, coeff_eq_of_mvpoly_lem_67 _ (by simp)]
  have hu : (PowerSeries.coeff m T).coeff β = algebraMap P.L Φ.O ((PowerSeries.coeff m κ).coeff β) +
      ∑ l, ∑ j ∈ range m, (PowerSeries.coeff m (γ l j)).coeff β •
        (⟨Y.aux_sym_308 (p l) j, aux_sym_622 Y Φ (p l) j⟩ : Φ.O) := by
    apply Subtype.ext
    rw [hB, aux_sym_4200.2]
    simp
  have h_step_47478 : ∀ l j, Φ.aux_decl_420 (Y.aux_sym_308 (p l) j) = Φ.mat ⟨_, aux_sym_622 Y Φ (p l) j⟩ := fun l j => by
    unfold aux_sym_2892.aux_decl_420
    simp [aux_sym_622 Y Φ (p l) j]
  have h_step_43568 : ∀ (q : MvPolynomial M P.L) (x : P.L) β, (q * MvPolynomial.C x).coeff β = q.coeff β * x :=
    fun q x β => by rw [mul_comm, MvPolynomial.coeff_C_mul, mul_comm]
  have hsum : ∀ F : M → ℕ → P.L, ∑ l, ∑ j ∈ range n, (PowerSeries.coeff m (γ l j)).coeff β * F l j =
      ∑ l, ∑ j ∈ range m, (PowerSeries.coeff m (γ l j)).coeff β * F l j := by
    intro F
    refine Finset.sum_congr rfl fun l _ => (Finset.sum_subset (Finset.range_mono hm.le) fun j _ hj => ?_).symm
    have hz := PowerSeries.X_pow_dvd_iff.mp (aux_sym_4200.1 l j) m (by simp at hj; omega)
    simp [hz]
  rw [hu]
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply, Matrix.map_apply, h_step_47478, smul_eq_mul,
    map_add, map_sum, PowerSeries.coeff_mul_C,
    AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes, Matrix.algebraMap_matrix_apply, map_smul]
  by_cases hab : a = b
  · subst hab
    simp [hsum, h_step_43568]
  · simp [hab, hsum, h_step_43568]

end Trunc

end AuxNs1482

open AuxNs1482 in
theorem aux_lem_24439 : AuxNs1482 := by
  intro h_step_50472 hps k K _ _ _ _ 𝓑 ι M _ _ P Y e Φ p κ γ aux_sym_4200 n
  obtain ⟨h_step_23417, h_step_31048⟩ := (hps Φ.O M (derivationDef_107 Y Φ p)).1
  obtain ⟨h_step_45728, h_step_10737⟩ := (hps P.L M (derivationFinsetSumDef_3 p)).1
  obtain ⟨h_step_22018, h_step_44505⟩ := (hps P.L 𝓑.AuxNs73 (derivationDef_105 (P := P))).1
  set aux_sym_2492 : MvPolynomial M Φ.O :=
    ∑ i, MvPolynomial.X i * MvPolynomial.C (⟨Y.aux_sym_308 (p i) 0, aux_sym_622 Y Φ (p i) 0⟩ : Φ.O) with h_step_24803
  have hB : ∀ m β, ((PowerSeries.coeff m (aux_decl_96 h_step_23417 aux_sym_2492)).coeff β : Y.E) =
      (PowerSeries.coeff m (Y.mvpolyPowerSeriesSumDef p)).coeff β := by
    intro m β
    have h1 : aux_decl_96 (⇑h_step_23417) aux_sym_2492 = aux_decl_96 (mvpolyCoeffSumDef_23 fun i => ⇑(derivationDef_107 Y Φ p i)) aux_sym_2492 := by
      congr 1
      funext q
      exact h_step_31048 q
    have h2 : MvPolynomial.map Φ.O.val.toRingHom aux_sym_2492 =
        ∑ i, MvPolynomial.X i * MvPolynomial.C (Y.aux_sym_308 (p i) 0) := by
      simp [h_step_24803]
    have h3 := (hps Φ.O M (derivationDef_107 Y Φ p)).2 Y.E (derivationFinsetSumDef Y p) Φ.O.val.toRingHom (fun _ _ => rfl) aux_sym_2492 m
    rw [h2] at h3
    have h4 := congrArg (fun q => q.coeff β) h3
    rw [MvPolynomial.coeff_map] at h4
    rw [h1]
    exact h4.symm
  obtain ⟨-, -, -, aux_sym_6395⟩ := h_step_50472 (MvPolynomial M Φ.O) h_step_23417
  have hA := aux_sym_6395 (MvPolynomial M P.L) (Fin (𝓑.m + 1)) h_step_45728 (mvpolyMatrixRingHomDef_23 Φ.mat.toRingHom)
    (eq_of_derivation_mvpoly_lem Y Φ p h_step_23417 h_step_31048 h_step_45728 h_step_10737) aux_sym_2492
  obtain ⟨h_step_9408, h_step_13604, h_step_22694, -⟩ := h_step_50472 (MvPolynomial M P.L) h_step_45728
  rw [mvpoly_trace_lem, h_step_9408, h_step_13604] at hA
  · have aux_sym_6589 : h_step_45728 (MvPolynomial.C (aux_decl_270 P e)) = (∑ i, MvPolynomial.X i *
        MvPolynomial.C (-∑ j, auxDef_189 P (p i) j * ((e : P.L) - P.x (.inl j) 𝓑.t)⁻¹)) * MvPolynomial.C (aux_decl_270 P e) := by
      rw [mvpoly_sum_eq_lem_13 _ h_step_45728 h_step_10737, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [sum_eq_lem_604, mul_assoc, ← map_mul]
      congr 2
      simp only [aux_eq_lem_3128, smul_eq_mul, neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    have aux_sym_4595 : ∀ (c : P.L) (q : MvPolynomial 𝓑.AuxNs73 P.L),
        aux_sym_6637 (fun i => aux_sym_317 P (.inr (p i))) (c • q) = c • aux_sym_6637 (fun i => aux_sym_317 P (.inr (p i))) q :=
      fun c q => map_smul (MvPolynomial.aeval _) c q
    have hC : aux_sym_6637 (fun i => aux_sym_317 P (.inr (p i))) (MvPolynomial.C (aux_decl_270 P e)) = MvPolynomial.C (aux_decl_270 P e) :=
      MvPolynomial.aeval_C _ _
    have aux_sym_6565 : ∀ r q, aux_sym_6637 (fun i => aux_sym_317 P (.inr (p i))) ((mvpolyCoeffSumDef_7 P)^[r] q) =
        (⇑h_step_45728)^[r] (aux_sym_6637 (fun i => aux_sym_317 P (.inr (p i))) q) := by
      intro r
      induction r with
      | zero => exact fun q => rfl
      | succ r ih =>
        intro q
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', eq_of_derivation_mvpoly_lem_10 p h_step_45728 h_step_10737 h_step_22018 h_step_44505, ih]
    have hT : PowerSeries.C (MvPolynomial.C (aux_decl_270 P e)) * aux_decl_96 h_step_45728 (∑ i, MvPolynomial.X i *
        MvPolynomial.C (-∑ j, auxDef_189 P (p i) j * ((e : P.L) - P.x (.inl j) 𝓑.t)⁻¹)) =
        mvpolyPowerSeriesDef P p (aux_decl_270 P e) := by
      ext m
      rw [PowerSeries.coeff_C_mul, h_step_22694 _ _ m aux_sym_6589, mvpolyPowerSeriesDef, PowerSeries.coeff_mk, auxDef_8631, aux_sym_4595, aux_sym_6565, hC,
        ← algebraMap_smul P.L ((m.factorial : ℚ)⁻¹)]
      congr 1
      simp
    have key : ∀ c D₁ D₂ E t : PowerSeries (MvPolynomial M P.L), PowerSeries.X ^ n ∣ D₁ - D₂ → D₂ = E * t →
        PowerSeries.X ^ n ∣ c * D₁ - E * (c * t) := by
      intro c D₁ D₂ E t h h2
      rw [show c * D₁ - E * (c * t) = c * (D₁ - D₂) by rw [h2]; ring]
      exact dvd_mul_of_dvd_right h _
    rw [← hT]
    refine key _ _ _ _ _ ?_ hA
    rw [← Ideal.mem_span_singleton]
    refine det_mem_of_matrix_ideal_lem _ _ _ fun a b => Ideal.mem_span_singleton.mpr ?_
    rw [Matrix.of_apply]
    exact mvpoly_power_series_mem_lem Y Φ p κ γ aux_sym_4200 _ hB n a b
  · rw [map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [Derivation.leibniz, mvpoly_eq_zero_lem_4 _ h_step_45728 h_step_10737, mvpoly_sum_eq_lem_13 _ h_step_45728 h_step_10737]
    simp [aux_eq_zero_lem_1642]

end AuxNs3019.AuxNs6255
