import Proofs.MatrixLinear.EffectiveFormMatrixLinearLe
noncomputable section
namespace Arithmetic2.EffectiveForm
namespace ArtinGaloisNs1412
open MvPolynomial V.SchemeSetting SearchHeights

theorem artin_galois_eq_lem_8234 (E : List SearchProcedure) (x x' : ℕ → ℂ) (h : CombinatoricsGraphNs772 x x') (hs : IsLinearRecurrenceExistsPred2 E x) : IsLinearRecurrenceExistsPred2 E x' := by
  obtain ⟨y, hy⟩ := hs
  let f : MvPolynomial ℕ ℤ →+* ℂ := (aeval (R := ℤ) x).toRingHom
  let f' : MvPolynomial ℕ ℤ →+* ℂ := (aeval (R := ℤ) x').toRingHom
  have : (RingHom.ker f).IsPrime := RingHom.ker_isPrime f
  let φ₁ : MvPolynomial ℕ ℤ ⧸ RingHom.ker f →+* ℂ := RingHom.kerLift f
  have hφ₁ : Function.Injective φ₁ := RingHom.kerLift_injective f
  let φ₂ : MvPolynomial ℕ ℤ ⧸ RingHom.ker f →+* ℂ :=
    Ideal.Quotient.lift (RingHom.ker f) f' fun a ha => (h a).mp ha
  have hφ₂ : Function.Injective φ₂ := by
    rw [injective_iff_map_eq_zero]
    intro d hd
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective d
    rw [Ideal.Quotient.lift_mk] at hd
    exact Ideal.Quotient.eq_zero_iff_mem.mpr ((h a).mpr hd)
  let ι₁ : FractionRing (MvPolynomial ℕ ℤ ⧸ RingHom.ker f) →+* ℂ := IsFractionRing.lift hφ₁
  let ι₂ : FractionRing (MvPolynomial ℕ ℤ ⧸ RingHom.ker f) →+* ℂ := IsFractionRing.lift hφ₂
  let a : ℕ → FractionRing (MvPolynomial ℕ ℤ ⧸ RingHom.ker f) := fun j =>
    algebraMap _ _ (Ideal.Quotient.mk (RingHom.ker f) (X j))
  have e₁ : ∀ j, ι₁ (a j) = x j := fun j => by
    simp only [ι₁, a, IsFractionRing.lift_algebraMap, φ₁, RingHom.kerLift_mk, f]; simp
  have e₂ : ∀ j, ι₂ (a j) = x' j := fun j => by
    simp only [ι₂, a, IsFractionRing.lift_algebraMap, φ₂, Ideal.Quotient.lift_mk, f']; simp
  obtain ⟨y', hy', -⟩ := transfer ι₁ ι₂ a E y (by simpa only [e₁, artin_galois_eq_lem_7180] using hy)
  exact ⟨y', by simpa only [e₂, artin_galois_eq_lem_7180] using hy'⟩

theorem artin_galois_exists_lem_482 (E : List SearchProcedure) (x : ℕ → ℂ) (hs : IsLinearRecurrenceExistsPred2 E x) : ∃ y, (∀ c ∈ E, c.val (coreArithmeticDef_1216 x y) = 0) ∧
    ∀ i, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range x)) (y i) := by
  obtain ⟨y, hy⟩ := hs
  let a : ℕ → IntermediateField.adjoin ℚ (Set.range x) := fun j =>
    ⟨x j, IntermediateField.subset_adjoin ℚ _ ⟨j, rfl⟩⟩
  have e : ∀ j, algebraMap (IntermediateField.adjoin ℚ (Set.range x)) ℂ (a j) = x j := fun _ => rfl
  obtain ⟨y', hy', halg⟩ := transfer (algebraMap _ ℂ) (algebraMap _ ℂ) a E y
    (by simpa only [e, artin_galois_eq_lem_7180] using hy)
  refine ⟨y', by simpa only [e, artin_galois_eq_lem_7180] using hy', fun i => ?_⟩
  obtain ⟨p, hp, hp0⟩ := halg i
  exact ⟨p, hp, by rwa [Polynomial.aeval_def]⟩

def mvpolyPolyDef_12 : ℕ → Option ℕ
  | 0 => none
  | n + 1 => some n

def mvpolyPolyProdDef (p : MvPolynomial ℕ ℤ) : Polynomial (MvPolynomial ℕ ℤ) := optionEquivLeft ℤ ℕ (rename mvpolyPolyDef_12 p)

theorem polynomial_rings_eq_of_mvpoly_poly_lem_446 {S : Type} [CommRing S] (t : S) (x : ℕ → S) (p : MvPolynomial ℕ ℤ) :
    (mvpolyPolyProdDef p).eval₂ (aeval (R := ℤ) x).toRingHom t = aeval (computable_eq_lem_6 t x) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp only [mvpolyPolyProdDef, rename_C, optionEquivLeft_C, Polynomial.eval₂_C]; simp
  | add p q hp hq => simp only [mvpolyPolyProdDef] at *; rw [map_add, map_add, Polynomial.eval₂_add, hp, hq, map_add]
  | mul_X p n hp =>
    simp only [mvpolyPolyProdDef] at *
    rw [map_mul, map_mul, Polynomial.eval₂_mul, hp, map_mul, rename_X]
    cases n with
    | zero => simp [mvpolyPolyDef_12, optionEquivLeft_X_none, computable_eq_lem_6]
    | succ n => simp [mvpolyPolyDef_12, optionEquivLeft_X_some, computable_eq_lem_6]

def matrix_linear_nonempty_lem_12 (x : ℕ → ℂ) (j : ℕ) : IntermediateField.adjoin ℚ (Set.range x) :=
  ⟨x j, IntermediateField.subset_adjoin ℚ _ ⟨j, rfl⟩⟩

theorem mvpoly_poly_abs_eq_lem_72 (x : ℕ → ℂ) (r : MvPolynomial ℕ ℤ) : ((aeval (matrix_linear_nonempty_lem_12 x) r : IntermediateField.adjoin ℚ (Set.range x)) : ℂ) = aeval x r := by
  induction r using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, IntermediateField.coe_add, hp, hq]
  | mul_X p n hp => simp only [map_mul, IntermediateField.coe_mul, hp, aeval_X, matrix_linear_nonempty_lem_12]

theorem poly_prop_of_mvpoly_lem_22 (x : ℕ → ℂ) (t : ℂ) (p : MvPolynomial ℕ ℤ) :
    Polynomial.aeval t ((mvpolyPolyProdDef p).map (aeval (R := ℤ) (matrix_linear_nonempty_lem_12 x)).toRingHom) = aeval (computable_eq_lem_6 t x) p := by
  rw [Polynomial.aeval_def, Polynomial.eval₂_map, ← polynomial_rings_eq_of_mvpoly_poly_lem_446]
  congr 1
  ext r <;> simp [matrix_linear_nonempty_lem_12]

theorem tot_deg_iff_lem_4 (x : ℕ → ℂ) (t : ℂ) (ht : Transcendental (IntermediateField.adjoin ℚ (Set.range x)) t)
    (p : MvPolynomial ℕ ℤ) : aeval (computable_eq_lem_6 t x) p = 0 ↔ ∀ k, aeval x ((mvpolyPolyProdDef p).coeff k) = 0 := by
  rw [← poly_prop_of_mvpoly_lem_22]
  constructor
  · intro h k
    have h0 := transcendental_iff.mp ht _ h
    have h1 := congrArg (fun q => ((q.coeff k : IntermediateField.adjoin ℚ (Set.range x)) : ℂ)) h0
    simp only [Polynomial.coeff_map, Polynomial.coeff_zero, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, mvpoly_poly_abs_eq_lem_72,
      ZeroMemClass.coe_zero] at h1
    exact h1
  · intro h
    have h0 : (mvpolyPolyProdDef p).map (aeval (R := ℤ) (matrix_linear_nonempty_lem_12 x)).toRingHom = 0 := by
      refine Polynomial.ext fun k => ?_
      rw [Polynomial.coeff_map, Polynomial.coeff_zero]
      apply Subtype.ext
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, mvpoly_poly_abs_eq_lem_72, ZeroMemClass.coe_zero]
      exact h k
    rw [h0, map_zero]

theorem artin_galois_prop_lem_2778 (x x' : ℕ → ℂ) (t t' : ℂ) (h : CombinatoricsGraphNs772 x x')
    (ht : Transcendental (IntermediateField.adjoin ℚ (Set.range x)) t)
    (ht' : Transcendental (IntermediateField.adjoin ℚ (Set.range x')) t') : CombinatoricsGraphNs772 (computable_eq_lem_6 t x) (computable_eq_lem_6 t' x') := by
  intro p
  rw [tot_deg_iff_lem_4 x t ht, tot_deg_iff_lem_4 x' t' ht']
  exact forall_congr' fun k => h _

end ArtinGaloisNs1412
end Arithmetic2.EffectiveForm
