import Proofs.CoreArithmetic.WittSubspaceNs702WittSubspaceWittPart2

open Filter
noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs702
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650 PlacedTensorLiouville.MatrixLinearNs370 Arithmetic2.AllDegreesForm

namespace WittSubspaceWittNs

section Witt
variable {A : Type} [CommRing A]

private def wittSubspaceDef_318 (A : Type) [CommRing A] : wittSubspaceDef_422 A →ₐ[ℤ] A :=
  MonoidAlgebra.lift ℤ A A (MonoidHom.id A)

private theorem witt_subspace_eq_lem_1256 (t : A) : wittSubspaceDef_318 A (matrix_linear_le_of_matrix_lem_2 t) = t := by simp [wittSubspaceDef_318, matrix_linear_le_of_matrix_lem_2]

private theorem witt_subspace_eq_lem_332 {B : Type} [AddCommGroup B] (f g : wittSubspaceDef_422 A →+ B)
    (h : ∀ t, f (matrix_linear_le_of_matrix_lem_2 t) = g (matrix_linear_le_of_matrix_lem_2 t))
    (χ : wittSubspaceDef_422 A) : f χ = g χ := by
  induction χ using MonoidAlgebra.induction_on with
  | of t => exact h t
  | add _ _ hx hy => rw [map_add, map_add, hx, hy]
  | smul z _ hx => rw [map_zsmul, map_zsmul, hx]

private def idealDef_90 (A : Type) [CommRing A] : A →+ wittSubspaceDef_422 A ⧸ polyIdealPrimeDef A :=
  AddMonoidHom.mk' (fun t => Ideal.Quotient.mk _ (matrix_linear_le_of_matrix_lem_2 t)) fun s t => by
    rw [← map_add, eq_comm, Ideal.Quotient.eq]
    exact witt_teichmuller_ideal_mem_lem s t

private theorem ideal_mem_lem_88 {χ : wittSubspaceDef_422 A} (h : wittSubspaceDef_318 A χ = 0) : χ ∈ polyIdealPrimeDef A := by
  have key : Ideal.Quotient.mk (polyIdealPrimeDef A) χ = idealDef_90 A (wittSubspaceDef_318 A χ) :=
    witt_subspace_eq_lem_332 (Ideal.Quotient.mk (polyIdealPrimeDef A) : wittSubspaceDef_422 A →+ wittSubspaceDef_422 A ⧸ polyIdealPrimeDef A)
      ((idealDef_90 A).comp (wittSubspaceDef_318 A : wittSubspaceDef_422 A →+ A)) (fun t => by
        change Ideal.Quotient.mk (polyIdealPrimeDef A) (matrix_linear_le_of_matrix_lem_2 t) = idealDef_90 A (wittSubspaceDef_318 A (matrix_linear_le_of_matrix_lem_2 t))
        rw [witt_subspace_eq_lem_1256]
        rfl) χ
  rw [← Ideal.Quotient.eq_zero_iff_mem, key, h, map_zero]

variable (p : ℕ) [Fact p.Prime] [CharP A p] [PerfectRing A p]

omit [Fact p.Prime] [PerfectRing A p] in
private theorem ideal_le_lem_126 : (p : wittSubspaceDef_422 A) ∈ polyIdealPrimeDef A :=
  ideal_mem_lem_88 (by rw [map_natCast, CharP.cast_eq_zero])

private theorem ideal_prime_le_lem_22 : polyIdealPrimeDef A ≤ polyIdealPrimeDef A * polyIdealPrimeDef A ⊔ Ideal.span {(p : wittSubspaceDef_422 A)} := by
  have hp : p.Prime := Fact.out
  refine Ideal.span_le.2 ?_
  rintro _ ⟨s, t, rfl⟩
  obtain ⟨a, rfl⟩ := surjective_frobenius A p s
  obtain ⟨b, rfl⟩ := surjective_frobenius A p t
  obtain ⟨u, hu⟩ := exists_add_pow_prime_eq hp (matrix_linear_le_of_matrix_lem_2 a) (matrix_linear_le_of_matrix_lem_2 b)
  obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := exists_add_pow_prime_eq hp (matrixLinearDef_28 a b) (matrix_linear_le_of_matrix_lem_2 (a + b))
  have hsum : matrixLinearDef_28 a b + matrix_linear_le_of_matrix_lem_2 (a + b) = matrix_linear_le_of_matrix_lem_2 a + matrix_linear_le_of_matrix_lem_2 b := by rw [matrixLinearDef_28, sub_add_cancel]
  have key : matrixLinearDef_28 (frobenius A p a) (frobenius A p b) =
      matrixLinearDef_28 a b ^ p + p * (matrixLinearDef_28 a b * matrix_linear_le_of_matrix_lem_2 (a + b) * v - matrix_linear_le_of_matrix_lem_2 a * matrix_linear_le_of_matrix_lem_2 b * u) := by
    rw [matrixLinearDef_28, ← map_add]
    simp only [frobenius_def, witt_subspace_eq_lem_1402]
    rw [hsum] at core_arithmetic_eq_lem_15176
    linear_combination core_arithmetic_eq_lem_15176 - hu
  rw [key]
  refine Submodule.add_mem_sup ?_ (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _))
  rw [← sq]
  exact Ideal.pow_le_pow_right hp.two_le (Ideal.pow_mem_pow (witt_teichmuller_ideal_mem_lem a b) p)

private theorem ideal_coeff_abs_le_lem (n : ℕ) : polyIdealPrimeDef A ≤ polyIdealPrimeDef A ^ n ⊔ Ideal.span {(p : wittSubspaceDef_422 A)} := by
  induction n with
  | zero => simp
  | succ n ih =>
    refine (ideal_prime_le_lem_22 p).trans (sup_le ((Ideal.mul_mono_left ih).trans ?_) le_sup_right)
    rw [Ideal.sup_mul, pow_succ]
    exact sup_le_sup_left Ideal.mul_le_left _

omit [CharP A p] [PerfectRing A p] in
private theorem witt_teichmuller_coeff_mem_lem (χ : wittSubspaceDef_422 A) : (matrixLinearDef_20 p A χ).coeff 0 = wittSubspaceDef_318 A χ :=
  witt_subspace_eq_lem_332 ((WittVector.constantCoeff : WittVector p A →+* A).toAddMonoidHom.comp
    (matrixLinearDef_20 p A : wittSubspaceDef_422 A →+ WittVector p A)) (wittSubspaceDef_318 A : wittSubspaceDef_422 A →+ A) (fun t => by
      change (matrixLinearDef_20 p A (matrix_linear_le_of_matrix_lem_2 t)).coeff 0 = wittSubspaceDef_318 A (matrix_linear_le_of_matrix_lem_2 t)
      rw [witt_teichmuller_mem_of_prime_lem, witt_subspace_eq_lem_1256, WittVector.teichmuller_coeff_zero]) χ

private theorem witt_dvd_lem_2 {n : ℕ} {χ : wittSubspaceDef_422 A} (h : χ ∈ polyIdealPrimeDef A ^ n) :
    (p : WittVector p A) ^ n ∣ matrixLinearDef_20 p A χ := by
  have h₁ : (polyIdealPrimeDef A).map (matrixLinearDef_20 p A) ≤ Ideal.span {(p : WittVector p A)} := by
    rw [Ideal.map_le_iff_le_comap]
    refine Ideal.span_le.2 ?_
    rintro _ ⟨s, t, rfl⟩
    rw [SetLike.mem_coe, Ideal.mem_comap, WittVector.mem_span_p_iff_coeff_zero_eq_zero,
        witt_teichmuller_coeff_mem_lem]
    simp [matrixLinearDef_28, witt_subspace_eq_lem_1256]
  rw [← Ideal.mem_span_singleton, ← Ideal.span_singleton_pow]
  refine Ideal.pow_right_mono h₁ n ?_
  rw [← Ideal.map_pow]
  exact Ideal.mem_map_of_mem _ h

theorem witt_subspace_mem_of_witt_lem_34 {n : ℕ} {χ : wittSubspaceDef_422 A} (h : (p : WittVector p A) ^ n ∣ matrixLinearDef_20 p A χ) :
    χ ∈ polyIdealPrimeDef A ^ n := by
  induction n generalizing χ with
  | zero => simp
  | succ n ih =>
    have hχ : χ ∈ polyIdealPrimeDef A := by
      refine ideal_mem_lem_88 ?_
      rw [← witt_teichmuller_coeff_mem_lem p, ← WittVector.mem_span_p_iff_coeff_zero_eq_zero,
          Ideal.mem_span_singleton]
      exact (dvd_pow_self _ n.succ_ne_zero).trans h
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 (ideal_coeff_abs_le_lem p (n + 1) hχ)
    obtain ⟨ψ, rfl⟩ := Ideal.mem_span_singleton'.1 hb
    rw [map_add, dvd_add_right (witt_dvd_lem_2 p ha), map_mul, map_natCast] at h
    obtain ⟨w, hw⟩ := h
    have hψ : matrixLinearDef_20 p A ψ = (p : WittVector p A) ^ n * w := by
      refine sub_eq_zero.1 (WittVector.eq_zero_of_p_mul_eq_zero _ ?_)
      linear_combination hw
    refine add_mem ha ?_
    rw [pow_succ]
    exact Ideal.mul_mem_mul (ih ⟨w, hψ⟩) (ideal_le_lem_126 p)

end Witt

section Swap
variable {p m : ℕ}

def wittSubspaceDef_1050 (a b : ℕ) : MatrixLinearNs806 p m :=
  ⟨Finsupp.domLCongr (Equiv.swap a b), (eventually_gt_atTop (max a b)).mono fun l hl => by
    rw [Finsupp.domLCongr_apply, Finsupp.domCongr_apply, Finsupp.equivMapDomain_single,
      Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]⟩

theorem witt_subspace_eq_lem_1306 (a b : ℕ) (v : IsSubmoduleIffPred42 p m) (l : ℕ) : (wittSubspaceDef_1050 a b : MatrixLinearNs806 p m).1 v l =
    v (Equiv.swap a b l) := by
  change Finsupp.equivMapDomain _ v l = _
  rw [Finsupp.equivMapDomain_apply, Equiv.symm_swap]

theorem witt_subspace_iff_lem_8 (a b l : ℕ) : (wittSubspaceDef_1050 a b : MatrixLinearNs806 p m).1 (convexMeasureDef_40 l) = convexMeasureDef_40 (Equiv.swap a b l) := by
  change Finsupp.equivMapDomain _ _ = _
  rw [Finsupp.equivMapDomain_single]

variable {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
include ha hb

theorem abs_iff_lem_114 (l : ℕ) : Equiv.swap a b l = 0 ↔ l = 0 := by
  constructor
  · intro h
    by_contra hl
    rcases eq_or_ne l a with rfl | h₁
    · rw [Equiv.swap_apply_left] at h; exact hb h
    rcases eq_or_ne l b with rfl | h₂
    · rw [Equiv.swap_apply_right] at h; exact ha h
    rw [Equiv.swap_apply_of_ne_of_ne h₁ h₂] at h; exact hl h
  · rintro rfl
    exact Equiv.swap_apply_of_ne_of_ne ha.symm hb.symm

theorem witt_subspace_eq_lem_1912 (v : IsSubmoduleIffPred42 p m) : (wittSubspaceDef_1050 a b : MatrixLinearNs806 p m).1 v 0 = v 0 := by
  rw [witt_subspace_eq_lem_1306, Equiv.swap_apply_of_ne_of_ne ha.symm hb.symm]

theorem witt_subspace_eq_lem_1706 : (wittSubspaceDef_1050 a b : MatrixLinearNs806 p m).1 (convexMeasureDef_40 0) = convexMeasureDef_40 0 := by
  rw [witt_subspace_iff_lem_8, Equiv.swap_apply_of_ne_of_ne ha.symm hb.symm]

theorem witt_subspace_eq_lem_1278 (u : IsSubmoduleIffPred42 p m) :
    wittSubspaceDef_1050 a b * convexMeasureDef_476 0 u = convexMeasureDef_476 0 ((wittSubspaceDef_1050 a b : MatrixLinearNs806 p m).1 u) * wittSubspaceDef_1050 a b := by
  refine Subtype.ext (LinearEquiv.ext fun v => ?_)
  rw [Subgroup.coe_mul, Subgroup.coe_mul, LinearEquiv.mul_apply, LinearEquiv.mul_apply]
  have e : (wittSubspaceDef_1050 a b : MatrixLinearNs806 p m).1 (u.erase 0) = ((wittSubspaceDef_1050 a b : MatrixLinearNs806 p m).1 u).erase 0 := by
    ext l
    rw [witt_subspace_eq_lem_1306, Finsupp.erase_apply, Finsupp.erase_apply, witt_subspace_eq_lem_1306]
    by_cases hl : l = 0
    · rw [ite_eq_left hl, ite_eq_left ((abs_iff_lem_114 ha hb l).2 hl)]
    · rw [ite_eq_right hl, ite_eq_right (mt (abs_iff_lem_114 ha hb l).1 hl)]
  rw [matrix_linear_eq_lem_12624, matrix_linear_eq_lem_12624, map_add, map_smul, e, witt_subspace_eq_lem_1912 ha hb]

theorem zmod_eq_lem_118 : MatrixLinearNs614 (wittSubspaceDef_1050 a b : MatrixLinearNs806 p m) (Finsupp.single 0 1)
    (Finsupp.single 0 1) := fun c => by
  have e : (wittSubspaceDef_1050 a b : MatrixLinearNs806 p m).1.toLinearMap =
      Finsupp.lmapDomain (ZMod (p ^ (m + 1))) (ZMod (p ^ (m + 1))) (Equiv.swap a b) := by
    refine Finsupp.lhom_ext fun l r => ?_
    change Finsupp.equivMapDomain _ _ = _
    rw [Finsupp.equivMapDomain_single, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
  rw [matrix_linear_eq_lem_120, suppAbsDef, e, Finsupp.lmapDomain_supported]
  congr 1
  ext l
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨k, hk, rfl⟩
    rw [← hk]
    by_cases h : k = 0
    · rw [h, Equiv.swap_apply_of_ne_of_ne ha.symm hb.symm]
    · rw [Finsupp.single_eq_of_ne h, Finsupp.single_eq_of_ne (mt (abs_iff_lem_114 ha hb k).1 h)]
  · intro hl
    refine ⟨Equiv.swap a b l, ?_, Equiv.swap_apply_self _ _ _⟩
    rw [← hl]
    by_cases h : l = 0
    · rw [h, Equiv.swap_apply_of_ne_of_ne ha.symm hb.symm]
    · rw [Finsupp.single_eq_of_ne (mt (abs_iff_lem_114 ha hb l).1 h), Finsupp.single_eq_of_ne h]
end Swap

section CombinatoricsGraphNs704
variable {p m : ℕ} [Fact p.Prime] {Ω : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)} {κ : ℝ} (X : MatrixLinearNs850 m Ω κ) {ι : Type}
  {a b : ℕ}
  (ha : a ≠ 0) (hb : b ≠ 0)
include ha hb

theorem witt_subspace_eq_lem_678 (u : IsSubmoduleIffPred42 p m) (D : ℕ) (t : AlgClosureLoc6 p) :
    X.a (wittSubspaceDef_1050 a b) * X.artinGaloisDef_1432 0 u D t =
        X.artinGaloisDef_1432 0 ((wittSubspaceDef_1050 a b : MatrixLinearNs806 p m).1 u) D t * X.a (wittSubspaceDef_1050 a b) := by
  rcases GroupWithZero.eq_zero_or_unit t with rfl | ⟨t, rfl⟩
  · rw [MatrixLinearNs850.convex_measure_eq_lem_7370, MatrixLinearNs850.convex_measure_eq_lem_7370, mul_one, one_mul]
  · have c := MatrixLinearRightNs.matrix_linear_prop_lem_386 X (zmod_eq_lem_118 (p := p) (m := m) ha hb) D t
    have hS : X.a (wittSubspaceDef_1050 a b) * X.a (convexMeasureDef_476 0 u) =
        X.a (convexMeasureDef_476 0 ((wittSubspaceDef_1050 a b : MatrixLinearNs806 p m).1 u)) * X.a (wittSubspaceDef_1050 a b) := by
      rw [← map_mul, ← map_mul, witt_subspace_eq_lem_1278 ha hb]
    rw [MatrixLinearNs850.artinGaloisDef_1432, MatrixLinearNs850.artinGaloisDef_1432, dite_eq_right t.ne_zero, dite_eq_right t.ne_zero, Units.mk0_val,
        map_inv]
    set A := X.a (wittSubspaceDef_1050 a b)
    set T := convexMeasureDef_274 ((X.matrixLinearDef_216 0).tor p D t)
    have convexMeasureDef_830 : A * T = T * A := c.eq
    have h_step_hyp_23828 : A * T⁻¹ = T⁻¹ * A := c.inv_right.eq
    calc A * (T⁻¹ * X.a (convexMeasureDef_476 0 u) * T) = (A * T⁻¹) * X.a (convexMeasureDef_476 0 u) * T := by simp only [mul_assoc]
      _ = T⁻¹ * (A * X.a (convexMeasureDef_476 0 u)) * T := by rw [h_step_hyp_23828]; simp only [mul_assoc]
      _ = T⁻¹ * X.a (convexMeasureDef_476 0 ((wittSubspaceDef_1050 a b : MatrixLinearNs806 p m).1 u)) * (A * T) := by
        rw [hS]; simp only [mul_assoc]
      _ = T⁻¹ * X.a (convexMeasureDef_476 0 ((wittSubspaceDef_1050 a b : MatrixLinearNs806 p m).1 u)) * T * A := by
        rw [convexMeasureDef_830]; simp only [mul_assoc]

theorem witt_subspace_eq_lem_3012 (D : ℕ) (w : List (IsSubmoduleIffPred42 p m × AlgClosureLoc6 p)) :
    X.a (wittSubspaceDef_1050 a b) * X.convexMeasureDef_860 D w =
      X.convexMeasureDef_860 D (w.map fun l => ((wittSubspaceDef_1050 a b : MatrixLinearNs806 p m).1 l.1, l.2)) * X.a (wittSubspaceDef_1050 a b) := by
  induction w with
  | nil => simp [MatrixLinearNs850.convexMeasureDef_860]
  | cons l w ih =>
    simp only [MatrixLinearNs850.convexMeasureDef_860, List.map_cons, List.prod_cons] at ih ⊢
    rw [← mul_assoc, witt_subspace_eq_lem_678 X ha hb, mul_assoc, ih, mul_assoc]

theorem witt_subspace_eq_lem_2574 : X.a (wittSubspaceDef_1050 a b) • X.ζ (coreArithmeticDef_62 (convexMeasureDef_40 0)) = X.ζ (coreArithmeticDef_62 (convexMeasureDef_40 0)) := by
  rw [X.matrix_linear_eq_lem_3236 _ (submodule_eq_zero_lem_52 _), submodule_eq_lem_302, witt_subspace_eq_lem_1706 ha hb]

theorem witt_subspace_eq_lem_2770 (w : ConvexMeasureNs874 p m ι) (D : ℕ) (i : ι) :
    X.a (wittSubspaceDef_1050 a b) • X.IsPolynomialRingsExistsPred10 w D i = X.IsPolynomialRingsExistsPred10
        (w.map fun l => ((wittSubspaceDef_1050 a b : MatrixLinearNs806 p m).1 l.1, l.2)) D i := by
  rw [MatrixLinearNs850.IsPolynomialRingsExistsPred10, MatrixLinearNs850.IsPolynomialRingsExistsPred10, MatrixLinearNs850.tensorPower, MatrixLinearNs850.tensorPower, ← mul_smul, witt_subspace_eq_lem_3012 X ha hb, mul_smul,
      witt_subspace_eq_lem_2574 X ha hb]
  simp [ConvexMeasureNs874.at, List.map_map, Function.comp_def]

omit ha hb in
theorem witt_subspace_eq_lem_2182 (w : ConvexMeasureNs874 p m ι) :
    norm_ne_zero_of_deriv_inj_lem (w.map fun l => ((wittSubspaceDef_1050 a b : MatrixLinearNs806 p m).1 l.1, l.2)) =
      Finsupp.mapRange.addMonoidHom (wittSubspaceDef_1050 a b : MatrixLinearNs806 p m).1.toLinearMap.toAddMonoidHom
          (norm_ne_zero_of_deriv_inj_lem w) := by
  induction w with
  | nil => simp [norm_ne_zero_of_deriv_inj_lem]
  | cons l w ih =>
    rw [List.map_cons, coeff_eq_lem_554, coeff_eq_lem_554, ih, map_add, Finsupp.mapRange.addMonoidHom_apply,
      Finsupp.mapRange.addMonoidHom_apply, Finsupp.mapRange_single]
    rfl

theorem witt_subspace_eq_lem_1568 (x : MatrixLinearNs20 p m ι) :
    CoreArithmeticNs1194 p (fun D i => X.a (wittSubspaceDef_1050 a b) • X.polynomialRingsDef_452 x D i)
      (X.polynomialRingsDef_452 (Finsupp.mapRange.addMonoidHom
          (wittSubspaceDef_1050 a b : MatrixLinearNs806 p m).1.toLinearMap.toAddMonoidHom x)) :=
  (CoreArithmeticNs1194.core_arithmetic_eq_lem_216 fun D i => by rw [MatrixLinearNs850.polynomialRingsDef_452, witt_subspace_eq_lem_2770 X ha hb]).trans
    ((X.convex_measure_eq_lem_3110 _).trans (CoreArithmeticNs1194.core_arithmetic_eq_lem_216 fun D i => by rw [witt_subspace_eq_lem_2182, convex_measure_eq_lem_4766]))
end CombinatoricsGraphNs704

theorem witt_subspace_prop_of_prime_lem_62 {p m : ℕ} [Fact p.Prime] {Ω : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)} {κ : ℝ} (X : MatrixLinearNs850 m Ω κ)
    {ι : Type} {a : ℕ}
    (ha : a ≠ 0) {δ : wittSubspaceDef_422 (ι → AlgClosureLoc6 p)} (hδ : δ ∈ polyIdealPrimeDef (ι → AlgClosureLoc6 p) ^ (m + 1)) :
    CoreArithmeticNs1194 p (X.polynomialRingsDef_452 (matrix_linear_le_lem_2338 δ (convexMeasureDef_40 a))) (X.polynomialRingsDef_452 (0 : MatrixLinearNs20 p m ι)) := by
  have hm : Finsupp.mapRange.addMonoidHom (wittSubspaceDef_1050 1 a : MatrixLinearNs806 p m).1.toLinearMap.toAddMonoidHom
      (matrix_linear_le_lem_2338 δ (convexMeasureDef_40 1)) =
      matrix_linear_le_lem_2338 δ (convexMeasureDef_40 a) := by
    ext1 t
    rw [Finsupp.mapRange.addMonoidHom_apply, Finsupp.mapRange_apply, prime_coeff_eq_lem, prime_coeff_eq_lem]
    change (wittSubspaceDef_1050 1 a : MatrixLinearNs806 p m).1 (δ.coeff t • convexMeasureDef_40 1) = _
    rw [map_zsmul, witt_subspace_iff_lem_8, Equiv.swap_apply_left]
  have h₁ := (X.matrix_linear_prop_lem_920 (χ := δ) (χ' := 0) (by rwa [sub_zero])).smul fun _ _ =>
      X.a (wittSubspaceDef_1050 1 a)
  rw [convex_measure_eq_zero_lem_678] at h₁
  have h₂ := witt_subspace_eq_lem_1568 X one_ne_zero ha (matrix_linear_le_lem_2338 δ (convexMeasureDef_40 1))
  rw [hm] at h₂
  refine h₂.symm.trans (h₁.trans (CoreArithmeticNs1194.core_arithmetic_eq_lem_216 fun D i => ?_))
  rw [MatrixLinearNs850.convex_measure_eq_lem_2916, witt_subspace_eq_lem_2574 X one_ne_zero ha]

section CMFieldProperties
variable {p m : ℕ} [Fact p.Prime]

def primeDef_60 (p : ℕ) [Fact p.Prime] : AlgClosureLoc6 p →+* (ℕ → AlgClosureLoc6 p) :=
  RingHom.pi fun i => ((iterateFrobeniusEquiv (AlgClosureLoc6 p) p i).symm : AlgClosureLoc6 p ≃+* AlgClosureLoc6 p).toRingHom

def wittSubspaceDef_636 (u : List (IsSubmoduleIffPred42 p m × AlgClosureLoc6 p)) : ConvexMeasureNs874 p m ℕ := u.map fun l => (l.1, primeDef_60 p l.2)

theorem witt_subspace_eq_lem_1824 {Ω : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)} {κ : ℝ} (X : MatrixLinearNs850 m Ω κ) (D : ℕ)
    (u : List (IsSubmoduleIffPred42 p m × AlgClosureLoc6 p)) :
    X.tensorPower D (wittSubspaceDef_346 D u) = X.IsPolynomialRingsExistsPred10 (wittSubspaceDef_636 u) D D := by
  simp only [MatrixLinearNs850.IsPolynomialRingsExistsPred10, ConvexMeasureNs874.at, wittSubspaceDef_636, wittSubspaceDef_346, List.map_map, Function.comp_def]
  rfl

def IsSumNeZeroPred10 (a : ℕ) (u : List (IsSubmoduleIffPred42 p m × AlgClosureLoc6 p)) : wittSubspaceDef_422 (ℕ → AlgClosureLoc6 p) :=
  (u.map fun l => (((l.1 a).val : ℕ) : ℤ) • matrix_linear_le_of_matrix_lem_2 (primeDef_60 p l.2)).sum

theorem sum_mem_lem_1942 (S : Finset ℕ) (w : IsSubmoduleIffPred42 p m) (hS : ∀ a, w a ≠ 0 → a ∈ S) :
    ∑ a ∈ S, (((w a).val : ℕ) : ℤ) • (convexMeasureDef_40 a : IsSubmoduleIffPred42 p m) = w := by
  ext k
  rw [Finsupp.finsetSum_apply]
  by_cases hk : k ∈ S
  · rw [Finset.sum_eq_single k (fun a _ hak => by
        rw [Finsupp.smul_apply, Finsupp.single_eq_of_ne (Ne.symm hak),
      smul_zero]) (fun h => absurd hk h), Finsupp.smul_apply, Finsupp.single_eq_same]
    simp
  · rw [Finset.sum_eq_zero fun a ha => by
      rw [Finsupp.smul_apply, Finsupp.single_eq_of_ne (fun e => hk (by rw [e]; exact ha)),
          smul_zero]]
    by_contra h
    exact hk (hS k (Ne.symm h))

theorem sum_mem_lem_908 (S : Finset ℕ) (u : List (IsSubmoduleIffPred42 p m × AlgClosureLoc6 p))
    (hS : ∀ l ∈ u, ∀ a, l.1 a ≠ 0 → a ∈ S) :
    norm_ne_zero_of_deriv_inj_lem (wittSubspaceDef_636 u) = ∑ a ∈ S, matrix_linear_le_lem_2338 (IsSumNeZeroPred10 a u) (convexMeasureDef_40 a) := by
  induction u with
  | nil => simp [wittSubspaceDef_636, norm_ne_zero_of_deriv_inj_lem, IsSumNeZeroPred10, convex_measure_eq_zero_lem_678]
  | cons l u ih =>
    have e : wittSubspaceDef_636 (l :: u) = (l.1, primeDef_60 p l.2) :: wittSubspaceDef_636 u := rfl
    rw [e, coeff_eq_lem_554, ih fun l' hl' => hS l' (List.mem_cons_of_mem _ hl')]
    simp only [IsSumNeZeroPred10, List.map_cons, List.sum_cons, convex_measure_eq_lem_1662, Finset.sum_add_distrib, convex_measure_eq_lem_4696]
    rw [← Finsupp.single_finsetSum, sum_mem_lem_1942 S l.1 (hS l List.mem_cons_self)]

theorem witt_eq_lem_20 (a : ℕ) (u : List (IsSubmoduleIffPred42 p m × AlgClosureLoc6 p)) :
    matrixLinearDef_20 p (ℕ → AlgClosureLoc6 p) (IsSumNeZeroPred10 a u) = WittVector.map (primeDef_60 p) (wittTeichmullerDef_2 u a) := by
  induction u with
  | nil => simp [IsSumNeZeroPred10, wittTeichmullerDef_2]
  | cons l u ih =>
    have e : wittTeichmullerDef_2 (l :: u) = WittVector.teichmuller p l.2 • mvpolyPolyMvpolyDef_18 l.1 + wittTeichmullerDef_2 u := by
      simp [wittTeichmullerDef_2]
    simp only [IsSumNeZeroPred10, List.map_cons, List.sum_cons, map_add] at ih ⊢
    rw [ih, e, Finsupp.add_apply, map_add, map_zsmul, witt_teichmuller_mem_of_prime_lem, Finsupp.smul_apply, mvpolyPolyMvpolyDef_18,
        Finsupp.mapRange_apply,
      smul_eq_mul, map_mul, WittVector.map_teichmuller, map_natCast, zsmul_eq_mul, Int.cast_natCast,
          mul_comm]
end CMFieldProperties

private theorem witt_subspace_eq_of_prime_lem_104 (p : ℕ) [Fact p.Prime] : PerfectRing (ℕ → AlgClosureLoc6 p) p :=
  ⟨(PerfectRing.bijective_frobenius (R := AlgClosureLoc6 p) (p := p)).comp_left⟩

theorem witt_subspace_mem_of_prime_lem_30 {p m : ℕ} [Fact p.Prime] {u u' : List (IsSubmoduleIffPred42 p m × AlgClosureLoc6 p)}
    (h : (wittTeichmullerDef_2 u).IsAbsEqPred2 (m + 1) (wittTeichmullerDef_2 u')) (a : ℕ) :
    IsSumNeZeroPred10 a u - IsSumNeZeroPred10 a u' ∈ polyIdealPrimeDef (ℕ → AlgClosureLoc6 p) ^ (m + 1) := by
  have := witt_subspace_eq_of_prime_lem_104 p
  refine witt_subspace_mem_of_witt_lem_34 p ?_
  obtain ⟨c, hc⟩ := h a
  refine ⟨WittVector.map (primeDef_60 p) c, ?_⟩
  rw [map_sub, witt_eq_lem_20, witt_eq_lem_20, ← map_sub, hc, map_mul, map_pow, map_natCast]

section IsMatrixLinearExistsPred442
variable {p m : ℕ} [Fact p.Prime] {Ω : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)} {κ : ℝ} (X : MatrixLinearNs850 m Ω κ) {ι : Type}

theorem witt_subspace_prop_lem_1008 (z : MatrixLinearNs20 p m ι) {a : ℕ} (ha : a ≠ 0) {δ : wittSubspaceDef_422 (ι → AlgClosureLoc6 p)}
    (hδ : δ ∈ polyIdealPrimeDef (ι → AlgClosureLoc6 p) ^ (m + 1)) : CoreArithmeticNs1194 p (X.polynomialRingsDef_452 (z + matrix_linear_le_lem_2338 δ (convexMeasureDef_40 a))) (X.polynomialRingsDef_452 z) :=
  (X.convex_measure_le_lem_1366 z _).symm.trans (((witt_subspace_prop_of_prime_lem_62 X ha hδ).smul fun D i => X.convexMeasureDef_464 z D i).trans
    ((X.convex_measure_le_lem_1366 z 0).trans (CoreArithmeticNs1194.core_arithmetic_eq_lem_216 fun D i => by rw [add_zero])))

theorem sum_mem_lem_1130 (z : MatrixLinearNs20 p m ι) (S : Finset ℕ) (δ : ℕ → wittSubspaceDef_422 (ι → AlgClosureLoc6 p))
    (h : ∀ a ∈ S, a ≠ 0 ∧ δ a ∈ polyIdealPrimeDef (ι → AlgClosureLoc6 p) ^ (m + 1)) :
    CoreArithmeticNs1194 p (X.polynomialRingsDef_452 (z + ∑ a ∈ S, matrix_linear_le_lem_2338 (δ a) (convexMeasureDef_40 a))) (X.polynomialRingsDef_452 z) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using CoreArithmeticNs1194.core_arithmetic_eq_lem_114 _
  | insert b S hb ih =>
    rw [Finset.sum_insert hb, add_comm (matrix_linear_le_lem_2338 _ _), ← add_assoc]
    obtain ⟨h₀, h₁⟩ := h b (Finset.mem_insert_self _ _)
    exact (witt_subspace_prop_lem_1008 X _ h₀ h₁).trans (ih fun a ha => h a (Finset.mem_insert_of_mem ha))
end IsMatrixLinearExistsPred442

end WittSubspaceWittNs

open WittSubspaceWittNs in
theorem witt_subspace_eq_lem_1500 : WittSubspaceWittNs := by
  classical
  intro p _ m Ω κ X _ u u' hu hu' hc
  set S := ((u ++ u').toFinset.biUnion fun l => l.1.support).erase 0
  have hS : ∀ v : List (IsSubmoduleIffPred42 p m × AlgClosureLoc6 p), (∀ l ∈ v, l.1 0 = 0) → (∀ l ∈ v, l ∈ u ++ u') →
      ∀ l ∈ v, ∀ a, l.1 a ≠ 0 → a ∈ S := fun v h0 core_arithmetic_eq_lem_15176 l hl a ha =>
    Finset.mem_erase.2 ⟨fun e => ha (e ▸ h0 l hl),
      Finset.mem_biUnion.2 ⟨l, List.mem_toFinset.2 (core_arithmetic_eq_lem_15176 l hl), Finsupp.mem_support_iff.2 ha⟩⟩
  have e : norm_ne_zero_of_deriv_inj_lem (wittSubspaceDef_636 u) = norm_ne_zero_of_deriv_inj_lem (wittSubspaceDef_636 u') + ∑ a ∈ S,
      matrix_linear_le_lem_2338 (IsSumNeZeroPred10 a u - IsSumNeZeroPred10 a u') (convexMeasureDef_40 a) := by
    rw [sum_mem_lem_908 S u (hS u hu fun l hl => List.mem_append_left _ hl),
      sum_mem_lem_908 S u' (hS u' hu' fun l hl => List.mem_append_right _ hl),
          ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [sub_eq_add_neg, convex_measure_eq_lem_1662, convex_measure_eq_zero_lem_688]
    abel
  have sum_ne_zero_of_abs_lem := sum_mem_lem_1130 X (norm_ne_zero_of_deriv_inj_lem (wittSubspaceDef_636 u')) S _ fun a ha =>
    ⟨Finset.ne_of_mem_erase ha, witt_subspace_mem_of_prime_lem_30 hc a⟩
  rw [← e] at sum_ne_zero_of_abs_lem
  obtain ⟨c, hc⟩ := ((X.convex_measure_eq_lem_3110 _).trans sum_ne_zero_of_abs_lem).trans (X.convex_measure_eq_lem_3110 _).symm
  exact ⟨c, hc.mono fun D hD => by rw [witt_subspace_eq_lem_1824, witt_subspace_eq_lem_1824]; exact hD D⟩

end Arithmetic2.AllDegreesForm.WittSubspaceNs702
