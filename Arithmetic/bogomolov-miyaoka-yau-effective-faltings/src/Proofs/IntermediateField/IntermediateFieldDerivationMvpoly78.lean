module
public import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyEq32

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294.AuxNs5171
open MvPolynomial TrivSqZeroExt

variable {k : Type} [Field k] {r : ℕ}

abbrev AuxNs2370 (J : Ideal (MvPolynomial (Fin (r + 1)) k)) : Type :=
  FractionRing (MvPolynomial (Fin (r + 1)) k ⧸ J)

def aux_sym_174 (J : Ideal (MvPolynomial (Fin (r + 1)) k)) [J.IsPrime] : Fin (r + 1) → AuxNs2370 J :=
  fun l => algebraMap _ _ (Ideal.Quotient.mk J (X l))

variable (J : Ideal (MvPolynomial (Fin (r + 1)) k)) [J.IsPrime]

theorem aeval_eq_of_mvpoly_lem_198 (p : MvPolynomial (Fin (r + 1)) k) :
    aeval (aux_sym_174 J) p = algebraMap _ (AuxNs2370 J) (Ideal.Quotient.mk J p) := by
  have h : aeval (aux_sym_174 J) =
      (IsScalarTower.toAlgHom k (MvPolynomial (Fin (r + 1)) k ⧸ J) (AuxNs2370 J)).comp
        (Ideal.Quotient.mkₐ k J) :=
    algHom_ext fun l => by simp [aux_sym_174]
  exact DFunLike.congr_fun h p

theorem aeval_iff_of_mvpoly_lem_13 (p : MvPolynomial (Fin (r + 1)) k) :
    aeval (aux_sym_174 J) p = 0 ↔ p ∈ J := by
  rw [aeval_eq_of_mvpoly_lem_198, map_eq_zero_iff _ (IsFractionRing.injective _ _), Ideal.Quotient.eq_zero_iff_mem]

theorem intermediate_field_eq_lem_16 : IntermediateField.adjoin k (Set.range (aux_sym_174 J)) = ⊤ := by
  refine eq_top_iff.mpr fun z _ => ?_
  have hmem : ∀ a : MvPolynomial (Fin (r + 1)) k ⧸ J,
      algebraMap _ (AuxNs2370 J) a ∈ IntermediateField.adjoin k (Set.range (aux_sym_174 J)) := by
    intro a
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
    rw [← aeval_eq_of_mvpoly_lem_198]
    refine IntermediateField.algebra_adjoin_le_adjoin k _ ?_
    rw [Algebra.adjoin_range_eq_range_aeval]
    exact ⟨p, rfl⟩
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial (Fin (r + 1)) k ⧸ J) z
  exact div_mem (hmem a) (hmem b)

private theorem derivation_eq_of_mvpoly_ideal_lem [CharZero k] {L : Type} [Field L] [Algebra k L]
    [Algebra (MvPolynomial (Fin (r + 1)) k ⧸ J) L] [IsScalarTower k (MvPolynomial (Fin (r + 1)) k ⧸ J) L] [IsFractionRing (MvPolynomial (Fin (r + 1)) k ⧸ J) L]
    (x : Fin (r + 1) → L) (hxl : ∀ l, x l = algebraMap _ L (Ideal.Quotient.mk J (X l))) (φ : Fin (r + 1) → L)
    (h : ∀ s ∈ J, ∑ l, aeval x (pderiv l s) * φ l = 0) :
    ∃ D : Derivation k L L, ∀ l, D (x l) = φ l := by
  classical
  have hx : ∀ p, aeval x p = algebraMap _ L (Ideal.Quotient.mk J p) := by
    have h' : aeval x = (IsScalarTower.toAlgHom k (MvPolynomial (Fin (r + 1)) k ⧸ J) L).comp (Ideal.Quotient.mkₐ k J) :=
      algHom_ext fun l => by simp [hxl]
    exact fun p => DFunLike.congr_fun h' p
  let σ₀ : MvPolynomial (Fin (r + 1)) k →ₐ[k] TrivSqZeroExt L L := aeval fun l => inl (x l) + inr (φ l)
  have h_step_7992 : ∀ p, (σ₀ p).fst = algebraMap _ L (Ideal.Quotient.mk J p) := by
    have hcomp : (fstHom k L L).comp σ₀ = aeval x := algHom_ext fun l => by simp [σ₀]
    exact fun p => (DFunLike.congr_fun hcomp p).trans (hx p)
  have h_step_25926 : ∀ p, (σ₀ p).snd = ∑ l, aeval x (pderiv l p) * φ l := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C a => simp [σ₀, algebraMap_eq_inl']
    | add p q hp hq => simp only [map_add, snd_add, hp, hq, add_mul, Finset.sum_add_distrib]
    | mul_X p i hp =>
      have hX : (σ₀ (X i)).snd = φ i := by simp [σ₀]
      have hd : ∀ l, aeval x (pderiv l (p * X i)) =
          (if i = l then aeval x p else 0) + x i * aeval x (pderiv l p) := by
        intro l
        rw [Derivation.leibniz, pderiv_X, Pi.single_apply, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul,
          aeval_X]
        split_ifs <;> simp [mul_comm]
      rw [map_mul, snd_mul, hp, h_step_7992, h_step_7992, hX, ← hx, ← hxl, op_smul_eq_mul, smul_eq_mul, Finset.sum_mul]
      simp only [hd, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
        if_true]
      exact congrArg _ (Finset.sum_congr rfl fun l _ => by ring)
  have aux_sym_5181 : ∀ s ∈ J, σ₀ s = 0 := fun s hs => by
    ext
    · rw [h_step_7992, fst_zero, Ideal.Quotient.eq_zero_iff_mem.mpr hs, map_zero]
    · rw [h_step_25926, snd_zero]
      exact h s hs
  let σA : (MvPolynomial (Fin (r + 1)) k ⧸ J) →ₐ[k] TrivSqZeroExt L L := Ideal.Quotient.liftₐ J σ₀ aux_sym_5181
  have h_step_27709 : ∀ p, σA (Ideal.Quotient.mk J p) = σ₀ p := fun p => rfl
  have hunit : ∀ y : nonZeroDivisors (MvPolynomial (Fin (r + 1)) k ⧸ J), IsUnit (σA y) := by
    intro y
    obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (y : MvPolynomial (Fin (r + 1)) k ⧸ J)
    rw [isUnit_iff_isUnit_fst, ← hp, h_step_27709, h_step_7992, isUnit_iff_ne_zero, hp]
    exact (map_ne_zero_iff _ (IsFractionRing.injective _ L)).mpr (nonZeroDivisors.coe_ne_zero y)
  let h_step_36836 : L →+* TrivSqZeroExt L L :=
    IsLocalization.lift (M := nonZeroDivisors (MvPolynomial (Fin (r + 1)) k ⧸ J)) (g := σA.toRingHom) hunit
  have h_step_29290 : ∀ a, h_step_36836 (algebraMap _ L a) = σA a := fun a => IsLocalization.lift_eq _ _
  have hfst : ∀ z, (h_step_36836 z).fst = z := by
    have key : (fstHom k L L).toRingHom.comp h_step_36836 = RingHom.id _ := by
      refine IsLocalization.ringHom_ext (nonZeroDivisors (MvPolynomial (Fin (r + 1)) k ⧸ J)) (RingHom.ext fun a => ?_)
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
      change (h_step_36836 (algebraMap _ L _)).fst = algebraMap _ L _
      rw [h_step_29290, h_step_27709, h_step_7992]
    exact fun z => RingHom.congr_fun key z
  have hk : ∀ c : k, h_step_36836 (algebraMap k L c) = inl (algebraMap k L c) := by
    intro c
    rw [IsScalarTower.algebraMap_apply k (MvPolynomial (Fin (r + 1)) k ⧸ J) L, h_step_29290, σA.commutes, algebraMap_eq_inl']
    exact congrArg inl (IsScalarTower.algebraMap_apply k _ L c)
  let f : L →ₗ[k] L :=
    { toFun := fun z => (h_step_36836 z).snd
      map_add' := fun a b => by simp
      map_smul' := fun c z => by
        change (h_step_36836 (c • z)).snd = c • (h_step_36836 z).snd
        rw [Algebra.smul_def, map_mul, hk, snd_mul, fst_inl, snd_inl, smul_zero, add_zero, smul_eq_mul,
          Algebra.smul_def] }
  refine ⟨Derivation.mk' f fun a b => ?_, fun l => ?_⟩
  · simp [f, snd_mul, hfst, smul_eq_mul]
    ring
  · change (h_step_36836 (x l)).snd = φ l
    rw [hxl, h_step_29290, h_step_27709]
    simp [σ₀]

theorem aux_lem_21649 [CharZero k] (φ : Fin (r + 1) → AuxNs2370 J)
    (h : ∀ s ∈ J, ∑ l, aeval (aux_sym_174 J) (pderiv l s) * φ l = 0) :
    ∃ D : Derivation k (AuxNs2370 J) (AuxNs2370 J), ∀ l, D (aux_sym_174 J l) = φ l :=
  derivation_eq_of_mvpoly_ideal_lem J (aux_sym_174 J) (fun _ => rfl) φ h

theorem intermediate_field_card_le_of_mvpoly_lem [CharZero k] {ι₀ : Type} [Fintype ι₀] (v : ι₀ → Fin (r + 1) → AuxNs2370 J)
    (aux_sym_6589 : LinearIndependent (AuxNs2370 J) v)
    (h : ∀ j, ∀ s ∈ J, ∑ l, aeval (aux_sym_174 J) (pderiv l s) * v j l = 0) :
    (Fintype.card ι₀ : Cardinal) ≤
      Algebra.trdeg k (IntermediateField.adjoin k (Set.range (aux_sym_174 J))) := by
  classical
  choose D hD using fun j => aux_lem_21649 J (v j) (h j)
  have hli : LinearIndependent (AuxNs2370 J) D := by
    rw [Fintype.linearIndependent_iff] at aux_sym_6589 ⊢
    intro g hg
    refine aux_sym_6589 g (funext fun l => ?_)
    have hl := congrArg (fun d : Derivation k (AuxNs2370 J) (AuxNs2370 J) => d (aux_sym_174 J l)) hg
    simpa [hD, Finset.sum_apply] using hl
  obtain ⟨n, y, hy⟩ := IntermediateFieldDerivationNs38.exists_of_intermediate_field_lem_6 (C := AuxNs2370 J)
    (K := AuxNs2370 J) (intermediate_field_eq_lem_16 J)
  obtain ⟨b, -⟩ := IntermediateFieldDerivationNs38.aux_lem_33423 (K := AuxNs2370 J) hy
  have : Module.Finite (AuxNs2370 J) (Derivation k (AuxNs2370 J) (AuxNs2370 J)) :=
    Module.Finite.of_basis b
  have hcard := hli.fintype_card_le_finrank
  rw [Module.finrank_eq_card_basis b, Fintype.card_fin] at hcard
  rw [intermediate_field_eq_lem_16, IntermediateField.topEquiv.trdeg_eq, ← hy.cardinalMk_eq_trdeg, Cardinal.mk_fin]
  exact_mod_cast hcard

end AuxNs3019.AuxNs3294.AuxNs5171
