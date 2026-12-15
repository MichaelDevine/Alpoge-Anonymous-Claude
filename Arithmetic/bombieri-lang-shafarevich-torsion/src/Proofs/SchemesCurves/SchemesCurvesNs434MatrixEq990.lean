import Proofs.SchemesCurves.TorsionPointsDiffDerivNorm

set_option autoImplicit false
noncomputable section
namespace TorsionPoints.P.SchemesCurvesNs434
open AbelianSetting CategoryTheory AlgebraicGeometry MonObj Matrix Multiplicative
open MatrixLinearNs2372 (artinGaloisDef_1040)
open MatrixLinearNs2372.MatrixLinearNs1854 (AlgClosureLoc10)

theorem matrix_eq_lem_990 {I : Type} [Fintype I] [DecidableEq I] (n : ℕ+) (a b : Matrix I I CoreArithmeticNs2548) :
    matrix_linear_exists_lem_470 n (a * b) = matrix_linear_exists_lem_470 n a * matrix_linear_exists_lem_470 n b :=
  Matrix.map_mul (f := (Pi.evalRingHom (fun N : ℕ+ => ZMod N) n).comp CoreArithmeticNs2548.subtype)

variable {K : Ground}

theorem sum_iff_lem (e : Algebraic2 →+* ℂ) {k : AlgClosureLoc10} (r : SchemesCurvesNs450 k →* CoreArithmeticNs92 K) (c : SchemesCurvesNs450 k →* SchemesCurvesNs450 k) (hr : TensorRestricts e r)
    (hc : IsCoreArithmeticEqPred1126 c) (s : SchemesCurvesNs450 k) (x : Algebraic2) (hx : IsCM x) : r (c s) x = r s x := by
  obtain ⟨y, hy⟩ := hx
  have h : e (r s y) = starRingEnd ℂ (e (r s x)) := hy (e.comp (r s : Algebraic2 →+* Algebraic2))
  apply e.injective
  calc e (r (c s) x) = (c s).1 (e x) := hr _ _
    _ = starRingEnd ℂ (s.1 (starRingEnd ℂ (e x))) := hc _ _
    _ = starRingEnd ℂ (e (r s y)) := by rw [← hy e, hr]
    _ = e (r s x) := by rw [h, Complex.conj_conj]

theorem suppCoeffDef {A : AbelianVariety K} {g : ℕ} (Φ : MatrixLinearNs718 A g) (e : Algebraic2 →+* ℂ) {k : AlgClosureLoc10} (r : SchemesCurvesNs450 k →* CoreArithmeticNs92 K)
    (c : SchemesCurvesNs450 k →* SchemesCurvesNs450 k) (hr : TensorRestricts e r) (hc : IsCoreArithmeticEqPred1126 c) (n : ℕ+) (p : artinGaloisDef_1040 g → ZMod n)
    (hP : ∀ s : CoreArithmeticNs92 K, (∀ x, IsCM x → s x = x) → arithmeticAction s (Φ.t n (ofAdd p)) = Φ.t n (ofAdd p)) (s : SchemesCurvesNs450 k) :
    matrix_linear_exists_lem_470 n ((Φ.L.tensorLiouvilleDef_10 r).ρ (c s)) *ᵥ p = matrix_linear_exists_lem_470 n ((Φ.L.tensorLiouvilleDef_10 r).ρ s) *ᵥ p := by
  have hu : ∀ x, IsCM x → ((r s)⁻¹ * r (c s)) x = x := fun x hx => by
    rw [AlgEquiv.mul_apply, sum_iff_lem e r c hr hc s x hx, AlgEquiv.aut_inv, AlgEquiv.symm_apply_apply]
  have h1 : matrix_linear_exists_lem_470 n (Φ.L.ρ ((r s)⁻¹ * r (c s))) *ᵥ p = p := by
    have h := hP _ hu
    rw [Φ.law] at h
    exact ofAdd.injective ((Φ.IsMatrixMatrixExistsPred12 n).1 h)
  show matrix_linear_exists_lem_470 n (Φ.L.ρ (r (c s))) *ᵥ p = matrix_linear_exists_lem_470 n (Φ.L.ρ (r s)) *ᵥ p
  conv_lhs => rw [← mul_inv_cancel_left (r s) (r (c s))]
  rw [map_mul, matrix_eq_lem_990, ← Matrix.mulVec_mulVec, h1]

def card_abs_prod_le_lem (K : Ground) : Over.mk (specMap (algebraMap K Algebraic2)) ⟶ Over.mk (specMap (RingHom.id K)) :=
  Over.homMk (specMap (algebraMap K Algebraic2)) (by simp [specMap])

theorem schemes_curves_eq_of_inj_lem_14 {A : AbelianVariety K} : Function.Injective fun P : A.CoreArithmeticNs62 (RingHom.id K) => card_abs_prod_le_lem K ≫ P := by
  intro P Q h
  haveI : Epi (specMap (algebraMap K Algebraic2)) := Flat.epi_of_flat_of_surjective _
  have h' : specMap (algebraMap K Algebraic2) ≫ P.left = specMap (algebraMap K Algebraic2) ≫ Q.left :=
    congrArg CommaMorphism.left h
  exact Over.OverMorphism.ext ((cancel_epi _).1 h')

theorem schemes_curves_eq_lem_672 {A : AbelianVariety K} (s : CoreArithmeticNs92 K) (P : A.CoreArithmeticNs62 (RingHom.id K)) : arithmeticAction s (card_abs_prod_le_lem K ≫ P) = card_abs_prod_le_lem K ≫ P := by
  unfold arithmeticAction
  rw [← Category.assoc]
  congr 1
  ext
  simp only [Over.comp_left, Over.homMk_left, card_abs_prod_le_lem, specMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  exact congrArg (fun f => Spec.map (CommRingCat.ofHom f)) (RingHom.ext s.commutes)

theorem schemes_curves_prop_lem_1142 {A : AbelianVariety K} (P : A.CoreArithmeticNs62 (RingHom.id K)) (h : IsOfFinOrder P) :
    IsOfFinOrder (card_abs_prod_le_lem K ≫ P) := by
  obtain ⟨n, hn, h_mem_hyp_3346⟩ := isOfFinOrder_iff_pow_eq_one.1 h
  exact isOfFinOrder_iff_pow_eq_one.2 ⟨n, hn, by rw [← MonObj.comp_pow, h_mem_hyp_3346, MonObj.comp_one]⟩

end TorsionPoints.P.SchemesCurvesNs434

open AbelianSetting CategoryTheory AlgebraicGeometry MonObj Matrix Multiplicative in
theorem TorsionPoints.P.schemes_curves_exists_lem_294 : TorsionPoints.IsSchemesCurvesLePred22 := by
  unfold TorsionPoints.IsSchemesCurvesLePred22 TorsionPoints.ConvexMeasureNs106
  intro K _ A _ e g Φ k r c X Y hr hc hXY ht
  obtain ⟨m, hm⟩ : ∃ m : ℕ+, (m : ℕ) = X.factorial := ⟨⟨X.factorial, Nat.factorial_pos X⟩, rfl⟩
  obtain ⟨N, val_fld_4070, hNX, hN⟩ := ht m
  have key : ∀ P : TorsionPoints.CoreArithmeticNs1034 A, (∀ s : TorsionPoints.CoreArithmeticNs92 K, (∀ x, TorsionPoints.IsCM x → s x = x) → TorsionPoints.arithmeticAction s P = P) → ∀ n : ℕ+,
      P ^ (n : ℕ) = 1 → ∃ p, Φ.t n (ofAdd p) = P ∧
        ∀ s, TorsionPoints.matrix_linear_exists_lem_470 n ((Φ.L.tensorLiouvilleDef_10 r).ρ (c s)) *ᵥ p = TorsionPoints.matrix_linear_exists_lem_470 n ((Φ.L.tensorLiouvilleDef_10 r).ρ s) *ᵥ p := by
    intro P hfix n hn
    obtain ⟨p, hp⟩ := MonoidHom.mem_range.1 (((Φ.IsMatrixMatrixExistsPred12 n).2 P).2 hn)
    have hp' : Φ.t n (ofAdd (toAdd p)) = P := by simpa using hp
    exact ⟨toAdd p, hp', TorsionPoints.P.SchemesCurvesNs434.suppCoeffDef Φ e r c hr hc n _ (fun s hs => by rw [hp']; exact hfix s hs)⟩
  have hS : {P : TorsionPoints.CoreArithmeticNs1034 A | IsOfFinOrder P ∧ ∀ s : TorsionPoints.CoreArithmeticNs92 K, (∀ x, TorsionPoints.IsCM x → s x = x) → TorsionPoints.arithmeticAction s P = P} ⊆
      (fun p => Φ.t m (ofAdd p)) ''
        ↑(Fintype.piFinset fun _ : MatrixLinearNs2372.artinGaloisDef_1040 g => Finset.univ.filter fun x : ZMod m => N • x = 0) := by
    rintro P ⟨hf, hfix⟩
    obtain ⟨n0, core_arithmetic_le_lem_1142⟩ : ∃ n0 : ℕ+, (n0 : ℕ) = orderOf P := ⟨⟨orderOf P, hf.orderOf_pos⟩, rfl⟩
    obtain ⟨p0, hp0, abs_sum_le_lem_246⟩ := key P hfix n0 (by rw [core_arithmetic_le_lem_1142]; exact pow_orderOf_eq_one P)
    obtain ⟨MatrixLinearNs996, h_step_hyp_49946, h_step_hyp_6626, h0⟩ := ht n0
    have hP0 : P ^ MatrixLinearNs996 = 1 := by rw [← hp0, ← map_pow, ← ofAdd_nsmul, h0 p0 abs_sum_le_lem_246, ofAdd_zero, map_one]
    obtain ⟨j, hj⟩ := Nat.dvd_factorial h_step_hyp_49946 h_step_hyp_6626
    obtain ⟨p, hp, core_arithmetic_eq_lem_15176⟩ := key P hfix m (by rw [hm, hj, pow_mul, hP0, one_pow])
    refine ⟨p, Finset.mem_coe.2 (Fintype.mem_piFinset.2 fun i => Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩), hp⟩
    have := congrFun (hN p core_arithmetic_eq_lem_15176) i
    simpa using this
  have norm_le_lem_26 : ((Fintype.piFinset fun _ : MatrixLinearNs2372.artinGaloisDef_1040 g => Finset.univ.filter fun x : ZMod m => N • x = 0).card : ℕ∞) ≤ Y := by
    have : (Fintype.piFinset fun _ : MatrixLinearNs2372.artinGaloisDef_1040 g => Finset.univ.filter fun x : ZMod m => N • x = 0).card ≤
        N ^ Fintype.card (MatrixLinearNs2372.artinGaloisDef_1040 g) := by
      rw [Fintype.card_piFinset, ← Finset.card_univ]
      refine Finset.prod_le_pow_card _ _ _ fun _ _ => ?_
      convert IsAddCyclic.card_nsmul_eq_zero_le (α := ZMod m) val_fld_4070 using 2
    exact_mod_cast this.trans ((Nat.pow_le_pow_left hNX _).trans hXY)
  have h1 : {P : TorsionPoints.CoreArithmeticNs1034 A | IsOfFinOrder P ∧ ∀ s : TorsionPoints.CoreArithmeticNs92 K, (∀ x, TorsionPoints.IsCM x → s x = x) → TorsionPoints.arithmeticAction s P = P}.encard
      ≤ Y :=
    (Set.encard_le_encard hS).trans ((Set.encard_image_le _ _).trans (by rw [Set.encard_coe_eq_coe_finsetCard]; exact norm_le_lem_26))
  refine ⟨h1, le_trans ?_ h1⟩
  have hinj : Set.InjOn (fun P : A.CoreArithmeticNs62 (RingHom.id K) => TorsionPoints.P.SchemesCurvesNs434.card_abs_prod_le_lem K ≫ P) {P | IsOfFinOrder P} :=
    fun _ _ _ _ h => TorsionPoints.P.SchemesCurvesNs434.schemes_curves_eq_of_inj_lem_14 h
  rw [← hinj.encard_image]
  refine Set.encard_le_encard ?_
  rintro _ ⟨P, hP, rfl⟩
  exact ⟨TorsionPoints.P.SchemesCurvesNs434.schemes_curves_prop_lem_1142 P hP, fun s _ => TorsionPoints.P.SchemesCurvesNs434.schemes_curves_eq_lem_672 s P⟩
