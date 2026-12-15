import Proofs.CoreArithmetic.DCoreArithmeticStruct316
import Proofs.ArtinGalois.MatrixLinearNs2380Ext
import Proofs.ArtinGalois.TensorLiouvilleNs172PrimeSpectrumIdeal
import Proofs.ArtinGalois.ProjectiveVarietiesArtinGaloisEqPart3
import Proofs.PolynomialRings.ProjectiveVarietiesPolynomialRingsEqPart16
set_option autoImplicit false
noncomputable section
namespace ProjectiveVarieties.D
open MvPolynomial IntermediateField Set Matrix SmoothHypersurfaces ProjectiveVarieties.B ProjectiveVarieties.B.MatrixLinearNs2380 BirationalCase
namespace PolynomialRingsNs16
variable {K Ω R : Type} [Field K] [Field Ω] [Field R] [Algebra K Ω] [Algebra Ω R] {N n d : ℕ}
theorem ArtinGaloisStruct2 (h : Algebra.trdeg Ω R = n) : ∃ w : Fin n → R, IsTranscendenceBasis Ω w := by
  obtain ⟨s, b⟩ := exists_isTranscendenceBasis Ω R
  obtain ⟨e⟩ : Nonempty (Fin n ≃ s) := Cardinal.eq.1 ((Cardinal.mk_fin n).trans (b.cardinalMk_eq_trdeg.trans h).symm)
  exact ⟨_, (isTranscendenceBasis_equiv e).2 b⟩
theorem matrix_linear_prop_lem_1924 (coreArithmeticDef_2492 : IsIdealMatrixIffPred) (polynomial_rings_eq_of_matrix_lem_166 : IsIdealExistsPred30) (lw : W.CoreArithmeticNs134) {T : Finset K} {I : Ideal (CombinatoricsGraphNs8 N K)} (tac_step_4 : CoreArithmeticNs3902.ArtinGaloisNs20 n d T I) {O : ValuationSubring K} (hT : ∀ t ∈ T, t ∈ O)
    {x : Fin N → R} (f : IsFunctionField (I.map (MvPolynomial.map (algebraMap K Ω))) x)
    {α : R ≃+* R} (h : ∀ c, α (algebraMap Ω R (algebraMap K Ω c)) = algebraMap Ω R (algebraMap K Ω c)) (k : ∀ i j, α (x i / x j) = x i / x j) :
    ∃ (J : Ideal (CombinatoricsGraphNs8 N K)) (z : Fin N → R) (l : Fin N), IsModel n d 0 0 J ∧ SmoothCase.IsSmooth n (J.comap (MvPolynomial.map O.subtype)) ∧
      (∀ (R : Type) [Field R] [Algebra K R] (x : Fin N → R), IsFunctionField J x → GT.GeneralType K R) ∧ z l = 1 ∧ (∀ i, α (z i) = z i) ∧ adjoin Ω (range z) = ⊤ ∧
        ∀ f m, f.IsHomogeneous m → (f ∈ J.map (MvPolynomial.map (algebraMap K Ω)) ↔ aeval z f = 0) := by
  obtain ⟨g, matrix_linear_le_lem_2338⟩ := tac_step_4.2.2.2 O hT
  have m := (polynomial_rings_eq_of_matrix_lem_166 N n 0 0 K I g).2 d ⟨tac_step_4.2.1, tac_step_4.1.integral, 0, fun _ _ => 1, fun _ _ => by simpa using isHomogeneous_one _ _, fun k _ φ x a b =>
    (tac_step_4.1.smooth k φ x a b).imp fun w c => ⟨1, c.1, c.2, one_ne_zero, by simp⟩⟩
  rw [← (coreArithmeticDef_2492 N K I g).1, ← mul_inv_cancel g, ← (coreArithmeticDef_2492 N K I g).2.2.1, (coreArithmeticDef_2492 N K _ g⁻¹).2.2.2.2.2.1] at f
  replace f := matrix_linear_eq_lem_120 coreArithmeticDef_2492 f
  replace k := linear_recurrence_le_lem (RingHom.eqLocusField (α : R →+* R) (RingHom.id R)) (M := (GeneralLinearGroup.map (algebraMap K Ω) g⁻¹).val.map (algebraMap Ω R)) (fun i j => h _) k
  generalize _ *ᵥ x = y at f k
  have l : Fin N := ⟨0, (Nat.succ_pos n).trans_le (((lw N n K I).2 tac_step_4.1).2.2 inferInstance)⟩
  have sumDef_200 : y l ≠ 0 := fun z => by
    obtain ⟨P, -, a, b⟩ := m.integral Ω (algebraMap K Ω)
    exact X_ne_zero l (b _ ((a _).2 fun _ => ⟨0, Ideal.mul_mem_left _ _ ((f.1 _ 1 (isHomogeneous_X _ l)).2 ((aeval_X _ _).trans z))⟩) (isHomogeneous_X _ l))
  have e : ∀ i, ((y l)⁻¹ • y) i = y i / y l := fun i => (div_eq_inv_mul _ _).symm
  refine ⟨_, (y l)⁻¹ • y, l, m, matrix_linear_le_lem_2338, fun R _ _ x f => tac_step_4.2.2.1 R _ (matrix_linear_eq_lem_120 coreArithmeticDef_2492 f), inv_mul_cancel₀ sumDef_200, fun i => e i ▸ k i l, top_unique (f.2.ge.trans (adjoin_le_iff.2 ?_)),
    fun p r hp => (f.1 p r hp).trans (by rw [TensorLiouvilleNs172.matrix_eq_lem_1402 hp, mul_eq_zero, or_iff_right (pow_ne_zero _ (inv_ne_zero sumDef_200))])⟩
  rintro _ ⟨i, j, rfl⟩
  rw [← div_div_div_cancel_right₀ sumDef_200]
  exact div_mem (subset_adjoin Ω _ ⟨i, e i⟩) (subset_adjoin Ω _ ⟨j, e j⟩)
theorem matrix_linear_dvd_of_ideal_prime_lem {O : ValuationSubring Ω} {J : Ideal (CombinatoricsGraphNs8 N O)} {y : Fin N → R} {V : ValuationSubring R} (g : IsIdealPropPred16 J y V) {l : Fin N} (one : y l = 1)
    {σ : Ω → Ω} (i : IsCoreArithmeticLePred428 O σ) {α : R ≃+* R} (hy : ∀ i, α (y i) = y i) (h : ∀ c, α (algebraMap Ω R c) = algebraMap Ω R (σ c)) :
    (∀ w, ∃ c, V.valuation w = V.valuation (algebraMap Ω R c)) ∧ ∀ w ∈ V, V.valuation (α w - w) < 1 := by
  obtain ⟨e, a, b⟩ := g
  have m : ∀ c, algebraMap Ω R c ∈ V ↔ c ∈ O := fun c => by rw [← e]; rfl
  replace a := fun f r hf => a f r l hf
  simp only [one, one_pow, div_one] at a
  have u : ∀ (f : CombinatoricsGraphNs8 N O) r, f.IsHomogeneous r → f ∉ mvpolyPolyDef_276 J → V.valuation (aeval y (MvPolynomial.map O.subtype f)) = 1 := fun f r p q =>
    ((V.valuation_le_one_iff _).2 (a f r p).1).eq_of_not_lt fun s => q ((a f r p).2.1 s)
  refine ⟨fun w => ?_, val_lt_lem_298 hy (fun c hc => ?_) a fun w hw => ?_⟩
  · obtain ⟨c, f, g, r, p, q, p', q', rfl⟩ := b w
    exact ⟨c, by rw [map_mul, map_div₀, u f r p p', u g r q q', div_one, mul_one]⟩
  · have s := i c hc
    rw [h, ← map_sub]
    refine ((V.valuation_le_one_iff _).2 ((m _).2 ((O.valuation_le_one_iff _).1 s.le))).lt_of_ne fun z => s.ne ?_
    obtain ⟨z0, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38⟩ := (tensor_liouville_prop_lem_2 V).1 z
    rw [← map_inv₀] at matrix_linear_ne_zero_lem_38
    exact (tensor_liouville_prop_lem_2 O).2 ⟨fun t => z0 (by rw [t, map_zero]), (m _).1 matrix_linear_mem_lem_1776, (m _).1 matrix_linear_ne_zero_lem_38⟩
  obtain ⟨c, f, g, r, p, q, p', q', rfl⟩ := b w
  rw [← V.valuation_le_one_iff, map_mul, map_div₀, u f r p p', u g r q q', div_one, mul_one, V.valuation_le_one_iff, m] at hw
  refine ⟨C ⟨c, hw⟩ * f, g, r, p.C_mul _, q, q', ?_⟩
  rw [map_mul, map_mul, map_C, aeval_C, mul_div_assoc]
  rfl
end PolynomialRingsNs16
open PolynomialRingsNs16 in
theorem polynomial_rings_eq_lem_3072 : CoreArithmeticStruct100 → IsArtinGaloisExistsPred188 → IsArtinGaloisEqPred1808 → IsValExistsPred74 → ValStruct26 → IsIdealCardValMemPred := by
  intro o ga matrix_deriv_coeff_eq_lem matrixLinearDef_96 tt N n d K Ω R _ _ _ _ _ _ _ _ T I I' x x' O σ α β tac_step_4 matrix_linear_prop_of_submodule_val_lem f f' hT u i h k
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  obtain ⟨J, z, l, m, matrix_linear_le_lem_2338, h_step_hyp_4318, one, fx, t, hz⟩ := matrix_linear_prop_lem_1924 o.move o.val_fld_2112 o.witt_subspace_eq_of_mvpoly_poly_lem_350 tac_step_4 (O := O.comap (algebraMap K Ω)) hT f (α := α)
    (fun c => (h _).1.trans (congrArg _ (σ.commutes c))) fun a b => (k a b).1
  obtain ⟨J', z', l', m', matrix_linear_exists_lem_1100, -, one', fx', t', hz'⟩ := matrix_linear_prop_lem_1924 o.move o.val_fld_2112 o.witt_subspace_eq_of_mvpoly_poly_lem_350 matrix_linear_prop_of_submodule_val_lem (O := O.comap (algebraMap K Ω)) hT f' (α := β)
    (fun c => (h _).2.trans (congrArg _ (σ.commutes c))) fun a b => (k a b).2
  obtain ⟨a1, a2, a3⟩ := ideal_prime_eq_zero_lem (L := Ω) (Ω := Ω) (j := RingHom.id R) o.sat o.field o.closure o.witt_subspace_eq_of_mvpoly_poly_lem_350 (fun _ => rfl) O m matrix_linear_le_lem_2338 one t hz
  obtain ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516⟩ := ideal_prime_eq_zero_lem (L := Ω) (Ω := Ω) (j := RingHom.id R) o.sat o.field o.closure o.witt_subspace_eq_of_mvpoly_poly_lem_350 (fun _ => rfl) O m' matrix_linear_exists_lem_1100 one' t' hz'
  rw [show O.comap (algebraMap Ω Ω) = O from ValuationSubring.ext _ _ fun _ => Iff.rfl] at a2 polynomial_rings_eq_lem_4406
  obtain ⟨mvpolyPolyIdealDef_142, h_step_hyp_23094⟩ := MatrixLinearNs2380.artin_galois_prop_lem_36 o.gen o.field (artin_galois_eq_lem_3726 o.toCoreArithmeticNs14 o.toCoreArithmeticStruct16 o.val_fld_5140) (polynomial_rings_eq_lem_3762 o.toCoreArithmeticNs14 o.toCoreArithmeticStruct16) o.val_fld_4734 m h_step_hyp_4318
    (Function.ne_iff.2 ⟨l, one.trans_ne one_ne_zero⟩) a3
  obtain ⟨w, hw⟩ := ArtinGaloisStruct2 mvpolyPolyIdealDef_142
  obtain ⟨D, hD⟩ := (o.matrixLinearDef_1116 Ω R (TensorLiouvilleNs172.artin_galois_prop_of_abs_lem a3.2) (Fin n) w hw).1.exists
  obtain ⟨V, g⟩ := ga N n d 0 0 Ω O _ a1 a2 R z a3
  obtain ⟨V', g'⟩ := ga N n d 0 0 Ω O _ mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406 R z' polynomial_rings_eq_lem_3516
  obtain ⟨v, iA⟩ := matrix_linear_dvd_of_ideal_prime_lem g one i fx fun c => (h c).1
  obtain ⟨v', abs_mem_lem_250⟩ := matrix_linear_dvd_of_ideal_prime_lem g' one' i fx' fun c => (h c).2
  obtain rfl : V = V' := matrixLinearDef_96 n Ω R O (fun b => cond b V V') w D hD h_step_hyp_23094 fun b => by
    cases b
    exacts [⟨g'.1, matrix_deriv_coeff_eq_lem N n d 0 0 Ω O _ mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406 R z' V' w D polynomial_rings_eq_lem_3516 g' hD, v'⟩, ⟨g.1, matrix_deriv_coeff_eq_lem N n d 0 0 Ω O _ a1 a2 R z V w D a3 g hD, v⟩]
  obtain ⟨u0, -, core_arithmetic_eq_lem_20322⟩ := (tensor_liouville_prop_lem_2 O).1 u
  have e := tt Ω R V (AlgEquiv.ofRingEquiv (f := β.trans α.symm) fun c => α.symm_apply_eq.2 ((h c).2.trans (h c).1.symm)) _ v (mvpoly_poly_ne_zero_lem_320 iA abs_mem_lem_250) pow_card_eq_one' (by
    rw [← map_natCast (algebraMap Ω R)]
    refine (tensor_liouville_prop_lem_2 V).2 ⟨(map_ne_zero _).2 u0, by rw [map_natCast]; exact natCast_mem _ _, ?_⟩
    rw [← map_inv₀]
    exact g.1.ge core_arithmetic_eq_lem_20322)
  exact RingEquiv.ext fun a => (α.symm_apply_eq.1 (AlgEquiv.congr_fun e a)).symm
end ProjectiveVarieties.D
