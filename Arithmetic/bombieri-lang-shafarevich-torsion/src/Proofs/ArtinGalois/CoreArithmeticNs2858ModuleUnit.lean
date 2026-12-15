import Proofs.CoreArithmetic.ProjectiveVarietiesCoreArithmeticStruct194
import Proofs.MatrixLinear.CoreArithmeticNs2858NormIff
set_option autoImplicit false

noncomputable section
open MvPolynomial IsLocalRing Matrix

namespace ProjectiveVarieties.CoreArithmeticNs2858
variable {N n d a b e : ℕ} {A k E : Type} [CommRing A] [Field k] [Field E] {I I' : Ideal (CombinatoricsGraphNs8 N A)} {γ : polynomialRingsDef_1168 N n a A} {g : Matrix (Fin N) (Fin N) A}

theorem val {B C : Type} [CommRing B] [CommRing C] {f : A →+* B} (j : B →+* C) {x : Fin N → B} {w : Fin (n + 1) → Fin N → B} {c : B}
    (h : Val e γ f x w c) : Val e γ (j.comp f) (fun i => j (x i)) (fun i l => j (w i l)) (j c) := fun l S => by
  rw [← hom_eval₂, h l S, map_mul, map_mul, map_pow, map_prod]
  exact congrArg _ (Finset.prod_congr rfl fun t _ => j.map_det _)

theorem on {ψ : A →+* k} (j : k →+* E) {z : Fin N → k} (h : ArtinGaloisNs2186 I (j.comp ψ) fun i => j (z i)) : ArtinGaloisNs2186 I ψ z :=
  ⟨fun u => h.1 (funext fun i => by rw [u]; exact map_zero j), fun f m => (map_eq_zero j).1 ((hom_eval₂ _ _ _ _).trans (h.2 f m))⟩

theorem submoduleMvpolyPolyDef {ψ : A →+* k} (j : k →+* E) {z t : Fin N → k} (h : t ∈ tangent_2 I ψ z) : (fun i => j (t i)) ∈ tangent_2 I (j.comp ψ) fun i => j (z i) := fun f m => by
  have := congrArg j (h f m)
  rw [map_sum, map_zero] at this
  exact (Finset.sum_congr rfl fun i _ => by rw [map_mul, hom_eval₂]).trans this

section
variable [Algebra k E] [PerfectField k] (artin_galois_le_lem_2234 : IsIdealIffPred12) (deriv_sum_eq_of_coeff_lem : IsDerivSumExistsPred4) (dom : IsIdealLinIndepPrimeExistsPred) {ρ : A →+* k} (hρ : Function.Surjective ρ)
  (can : WittSubspaceNs614 n a b e I γ) (mod : IsModel n d a b I') {ψ : A →+* E} (hψ : (algebraMap k E).comp ρ = ψ) {x : Fin N → E}
  (o : ArtinGaloisNs2186 I ψ x) (o' : ArtinGaloisNs2186 I' ψ (g.map ψ *ᵥ x)) (mvpolyPolyAbsDef_78 : ∀ t ∈ tangent_2 I ψ x, g.map ψ *ᵥ t = 0 → t = 0)
  (hP : ∀ f, eval₂ ψ x f = 0 → ∃ h, eval₂ ψ x h ≠ 0 ∧ h * f ∈ I ⊔ (RingHom.ker ρ).map C)
include artin_galois_le_lem_2234 deriv_sum_eq_of_coeff_lem dom hρ can mod hψ o o' mvpolyPolyAbsDef_78 hP

theorem mvpolyPolySuppDef_90 (submoduleDef_184 : IntermediateField.adjoin k (Set.range x) = ⊤) : ρ g.det ≠ 0 := by
  obtain ⟨u, c, li, sp, -⟩ := can.2 E ψ x o.1 o.2
  have ev : ∀ (z : Fin N → E) q, aeval z (MvPolynomial.map ρ q) = eval₂ ψ z q := fun z q => by rw [aeval_def, eval₂_map, hψ]
  have ex : ∀ i, ∃ D : Derivation k E E, ∀ l, D (x l) = u i l := fun i => deriv_sum_eq_of_coeff_lem N k E x (u i) submoduleDef_184 fun f hf => by
    obtain ⟨f, rfl⟩ := map_surjective ρ hρ f
    rw [ev] at hf
    obtain ⟨h, h0, m⟩ := hP f hf
    obtain ⟨p, polynomial_rings_eq_lem_4420, q, injDef_100, s⟩ := Submodule.mem_sup.1 m
    have q0 : MvPolynomial.map ρ q = 0 := (MvPolynomial.ker_map ρ).ge injDef_100
    have s' : MvPolynomial.map ρ p = MvPolynomial.map ρ h * MvPolynomial.map ρ f := by rw [← map_mul, ← s, map_add, q0, add_zero]
    have t : ∀ j, eval₂ ψ x (pderiv j p) = eval₂ ψ x h * aeval x (pderiv j (MvPolynomial.map ρ f)) := fun j => by
      rw [← ev, ← pderiv_map, s', pderiv_mul, map_add, map_mul, map_mul, ev x f, hf, mul_zero, zero_add, ev]
    have z : ∑ j, eval₂ ψ x (pderiv j p) * u i j = 0 := sp.subset (Submodule.subset_span ⟨i, rfl⟩) p polynomial_rings_eq_lem_4420
    simp only [t, mul_assoc, ← Finset.mul_sum] at z
    exact (mul_eq_zero.1 z).resolve_left h0
  choose D hD using ex
  obtain ⟨P, pp, hP', lin⟩ := mod.integral k ρ
  obtain rfl : P = IsAbsExistsPred10 (I'.map (MvPolynomial.map ρ)) := Ideal.ext hP'
  obtain ⟨e', γ', matrix_linear_eq_of_inj_lem_58⟩ := mod.canonical
  have S := artin_galois_le_lem_2234 N k (I'.map (MvPolynomial.map ρ))
  have S' := (artin_galois_le_lem_2234 N A I').2.2.2.2.2.2 k ρ
  have c2 := (S.2.2.2.2.2.1 n a b e' _).2 (S'.2.2.1 n a b e' γ' matrix_linear_eq_of_inj_lem_58)
  have polynomial_rings_le_lem_1078 := (S.2.2.2.1 E (algebraMap k E) _).1.2 ((S'.2.1 E (algebraMap k E) (g.map ψ *ᵥ x)).1.2 (by rw [hψ]; exact o'))
  have hψ' : ∀ r, ψ r = algebraMap k E (ρ r) := fun r => by rw [← hψ]; rfl
  have CoreArithmeticNs834 : (fun i j => D i ((g.map ψ *ᵥ x) j)) = (g.map ψ).mulVecLin ∘ u := funext fun i => funext fun j => by
    show D i (∑ l, ψ (g j l) * x l) = ∑ l, ψ (g j l) * u i l
    rw [map_sum]
    exact Finset.sum_congr rfl fun l _ => by rw [hψ', ← Algebra.smul_def, ← Algebra.smul_def, Derivation.map_smul, hD]
  intro z
  rw [RingHom.map_det] at z
  obtain ⟨v, v0, core_arithmetic_eq_lem_15176⟩ := exists_vecMul_eq_zero_iff.2 z
  have m := dom N n k E _ (g.map ψ *ᵥ x) D pp (fun K _ φ y h => (c2.2 K φ y h.1 h.2).imp fun w ⟨_, h⟩ => ⟨h.1, h.2.1⟩) polynomial_rings_le_lem_1078.2
    (CoreArithmeticNs834 ▸ li.map (Submodule.disjoint_def.2 fun t m z => mvpolyPolyAbsDef_78 t (sp.subset m) z)) (∑ i, C (v i) * X i) (by
      have : (algebraMap k E ∘ v) ᵥ* g.map ψ = 0 := funext fun j => by
        have := (algebraMap k E).map_vecMul (ρ.mapMatrix g) v j
        rw [core_arithmetic_eq_lem_15176, Pi.zero_apply, map_zero] at this
        rw [← hψ]
        exact this.symm
      simp only [map_sum, map_mul, aeval_C, aeval_X]
      exact (dotProduct_mulVec (algebraMap k E ∘ v) _ x).trans (by rw [this, zero_dotProduct]))
  have convexMeasureDef_642 := lin _ m (IsHomogeneous.sum _ _ _ fun i _ => isHomogeneous_C_mul_X _ _)
  exact v0 (funext fun i => by simpa [Pi.single_apply] using congrArg (MvPolynomial.eval (Pi.single i 1)) convexMeasureDef_642)

theorem coreArithmeticDef_62 : ρ g.det ≠ 0 := by
  obtain ⟨F, _, _, j, z, hj, rfl, submoduleDef_184⟩ := top (k := k) x
  obtain rfl : j.comp ((algebraMap k F).comp ρ) = ψ := by rw [← hψ, ← hj, RingHom.comp_assoc]
  refine mvpolyPolySuppDef_90 artin_galois_le_lem_2234 deriv_sum_eq_of_coeff_lem dom hρ can mod rfl (on j o) (on j (by rw [matrix_linear_eq_lem_120]; exact o')) (fun t m u => ?_) (fun f u => ?_) submoduleDef_184
  · have := mvpolyPolyAbsDef_78 _ (submoduleMvpolyPolyDef j m) (by
      rw [← matrix_linear_eq_lem_120, u]
      exact funext fun _ => map_zero _)
    exact funext fun i => (map_eq_zero j).1 (congrFun this i)
  · obtain ⟨h, h0, m⟩ := hP f (by rw [← hom_eval₂, u, map_zero])
    exact ⟨h, fun w => h0 (by rw [← hom_eval₂, w, map_zero]), m⟩

end

theorem ideal_exists_of_prime_lem (artin_galois_le_lem_2234 : IsIdealIffPred12) (vb : IsLinIndepMatrixDetIffPred) (deriv_sum_eq_of_coeff_lem : IsDerivSumExistsPred4) (dom : IsIdealLinIndepPrimeExistsPred) (IsMatrixLinearExistsPred212 : IsIdealExistsPred18) {e' : ℕ} {L F : Type} [Field L] [Field F]
    {O : ValuationSubring L} [PerfectField (ResidueField O)] {V : ValuationSubring F} {I I' P : Ideal (CombinatoricsGraphNs8 N O)} {γ γ' : polynomialRingsDef_1168 N n a O}
    {g : Matrix (Fin N) (Fin N) O} {c₀ : O} (can : WittSubspaceNs614 n a b e I γ) (matrix_linear_eq_of_inj_lem_58 : WittSubspaceNs614 n a b e' I' γ')
    (rel : PolynomialRingsNs958 e e' I I' γ γ' O.subtype (g.map O.subtype) c₀) (π : CombinatoricsGraphNs8 N O →+* V) (h_eq_hyp_8246 : ∀ q ∈ I, π q = 0) (fl : ∀ u, π (C u) = 0 → u = 0)
    (h_step_hyp_35446 : ∀ q, IsUnit (π q) ↔ q ∉ P) (matrix_linear_mem_lem_2048 : (maximalIdeal O).map C ≤ P) {i₀ : Fin N} (artinGaloisDef_1300 : ∑ i, C (g i₀ i) * X i ∉ P)
    (red : ∀ f ∈ P, ∃ h ∉ P, h * f ∈ I ⊔ (maximalIdeal O).map C) : IsUnit c₀ ∧ (0 < a → IsModel n d a b I' → IsUnit g.det) := by
  obtain ⟨f, hf⟩ : ∃ f : O →+* V, f = π.comp C := ⟨_, rfl⟩
  obtain ⟨x, hx⟩ : ∃ x : Fin N → V, x = fun i => π (X i) := ⟨_, rfl⟩
  have ev : ∀ q, eval₂ f x q = π q := fun q => by rw [hf, hx]; exact (map_mvPolynomial_eq_eval₂ π q).symm
  have polynomial_rings_eq_lem_3538 : ∀ u, f u = π (C u) := fun u => by rw [hf]; rfl
  have loc : IsLocalHom f := ⟨fun r u => by_contra fun w => (h_step_hyp_35446 _).1 (polynomial_rings_eq_lem_3538 r ▸ u) (matrix_linear_mem_lem_2048 (Ideal.mem_map_of_mem _ w))⟩
  have artin_galois_mem_lem_526 : Function.Injective (V.subtype.comp f) :=
    V.subtype_injective.comp ((injective_iff_map_eq_zero f).2 fun u z => fl u (polynomial_rings_eq_lem_3538 u ▸ z))
  obtain ⟨φ, hφ⟩ : ∃ φ : L →+* F, φ.comp O.subtype = V.subtype.comp f :=
    ⟨IsFractionRing.lift artin_galois_mem_lem_526, RingHom.ext fun r => IsFractionRing.lift_algebraMap artin_galois_mem_lem_526 r⟩
  have uy : IsUnit ((g.map f *ᵥ x) i₀) := by
    have := (h_step_hyp_35446 _).2 artinGaloisDef_1300
    rw [← ev, eval₂_sum] at this
    simp only [eval₂_mul, eval₂_C, eval₂_X] at this
    exact this
  have artin_galois_eq_lem_1126 : ∃ i, IsUnit (x i) := (exists_of_isUnit_sum (s := Finset.univ) (f := fun i => f (g i₀ i) * x i) uy).imp fun i h => isUnit_of_mul_isUnit_right h.2
  have valDef_38 : ∀ q ∈ I, eval₂ f x q = 0 := fun q m => (ev q).trans (h_eq_hyp_8246 q m)
  have h_step_hyp_31078 : ∀ {K : Type} [Field K] (j : V →+* K) {J : Ideal (CombinatoricsGraphNs8 N O)} {z : Fin N → V}, (∃ i, IsUnit (z i)) → (∀ q ∈ J, eval₂ f z q = 0) →
      ArtinGaloisNs2186 J (j.comp f) fun i => j (z i) := fun j J z ⟨i, u⟩ h =>
    ⟨fun w => (u.map j).ne_zero (congrFun w i), fun q m => by rw [← hom_eval₂, h q m, map_zero]⟩
  obtain ⟨w, c, v1, f1, f2, -⟩ := IsMatrixLinearExistsPred212 N n a b e O F V f I γ x can artin_galois_eq_lem_1126 valDef_38
  have R := rel F φ (fun i => V.subtype (x i)) fun i j => V.subtype (w i j)
  have artinGaloisDef_1108 : (g.map O.subtype).map φ = g.map (V.subtype.comp f) := by
    rw [← hφ]
    rfl
  rw [hφ, artinGaloisDef_1108] at R
  simp only [← matrix_linear_eq_lem_120 f V.subtype g] at R
  obtain ⟨r1, r2, matrix_linear_le_lem_238⟩ := R (h_step_hyp_31078 V.subtype artin_galois_eq_lem_1126 valDef_38) f1
  have polynomial_rings_eq_of_mvpoly_poly_lem_408 : ∀ q ∈ I', eval₂ f (g.map f *ᵥ x) q = 0 := fun q m =>
    V.subtype_injective ((hom_eval₂ q f V.subtype _).trans ((r1.2 q m).trans (map_zero V.subtype).symm))
  obtain ⟨w', c', v2, linear_recurrence_eq_lem_228, linear_recurrence_eq_lem_836, la⟩ := IsMatrixLinearExistsPred212 N n a b e' O F V f I' γ' _ matrix_linear_eq_of_inj_lem_58 ⟨i₀, uy⟩ polynomial_rings_eq_of_mvpoly_poly_lem_408
  choose M hM using fun i => la (g.map f *ᵥ w i) (r2.2.subset (Submodule.subset_span ⟨i, rfl⟩))
  have hj : ∀ {K : Type} [Field K] (j : V →+* K) i, (fun l => j ((g.map f *ᵥ w i) l)) = ∑ s, (j.mapMatrix (Matrix.of M)) i s • fun l => j (w' s l) :=
    fun j i => funext fun l => by
      rw [hM, Finset.sum_apply, Finset.sum_apply, map_sum]
      exact Finset.sum_congr rfl fun s _ => map_mul j _ _
  have B := vb N n a e' O F γ' (V.subtype.comp f) (fun i => V.subtype ((g.map f *ᵥ x) i)) fun i l => V.subtype (w' i l)
  have v3 := matrix_linear_le_lem_238 _ (val V.subtype v1)
  rw [(funext (hj V.subtype) : (fun i l => V.subtype ((g.map f *ᵥ w i) l)) = _)] at v3
  have q := B.2.1 r1.1 linear_recurrence_eq_lem_228.1 _ _ ((B.1 _ _).1 v3) (val V.subtype v2)
  rw [show φ c₀ = V.subtype (f c₀) from RingHom.congr_fun hφ c₀, ← RingHom.map_det, ← map_pow, ← map_mul, ← map_mul] at q
  have un : IsUnit (f c₀ * c * (Matrix.of M).det ^ a) := V.subtype_injective q ▸ c'.isUnit
  refine ⟨(isUnit_map_iff f _).1 (isUnit_of_mul_isUnit_left (isUnit_of_mul_isUnit_left un)), fun a0 mod => ?_⟩
  have convexMeasureDef_96 := ((isUnit_pow_iff a0.ne').1 (isUnit_of_mul_isUnit_right un)).map (residue V)
  rw [RingHom.map_det] at convexMeasureDef_96
  letI := (ResidueField.map f).toAlgebra
  have IsMatrixDetNeZeroPred8 : ∀ q, eval₂ ((residue V).comp f) (fun i => residue V (x i)) q ≠ 0 ↔ q ∉ P := fun q => by
    rw [← hom_eval₂, ev, residue_ne_zero_iff_isUnit, h_step_hyp_35446]
  refine (residue_ne_zero_iff_isUnit _).1 (coreArithmeticDef_62 artin_galois_le_lem_2234 deriv_sum_eq_of_coeff_lem dom residue_surjective can mod (ResidueField.map_comp_residue f) (h_step_hyp_31078 (residue V) artin_galois_eq_lem_1126 valDef_38)
    (by rw [← matrix_linear_eq_lem_120 f (residue V) g x]; exact h_step_hyp_31078 (residue V) ⟨i₀, uy⟩ polynomial_rings_eq_of_mvpoly_poly_lem_408) (fun t m => inj linear_recurrence_eq_lem_836.1 convexMeasureDef_96.ne_zero (fun i => ?_) t (f2.2.superset m)) fun p z => ?_)
  · exact (matrix_linear_eq_lem_120 f (residue V) g (w i)).symm.trans (hj (residue V) i)
  · obtain ⟨h, h0, m⟩ := red p (by_contra fun w => (IsMatrixDetNeZeroPred8 p).2 w z)
    exact ⟨h, (IsMatrixDetNeZeroPred8 h).2 h0, by rw [ker_residue]; exact m⟩

end ProjectiveVarieties.CoreArithmeticNs2858

namespace ProjectiveVarieties

theorem artin_galois_eq_lem_2910 : CoreArithmeticStruct364 → IsLinIndepMatrixDetIffPred → IsDerivSumExistsPred4 → IsIdealLinIndepPrimeExistsPred → IsIdealExistsPred18 → IsIdealMatrixDetExistsPred := by
  intro K vb deriv_sum_eq_of_coeff_lem dom IsMatrixLinearExistsPred212 N n d a b e e' L _ O _ I I' γ γ' g c₀ can matrix_linear_eq_of_inj_lem_58 artin_galois_eq_zero_of_mvpoly_poly_lem_20 ⟨i₀, j₀, un⟩ rel
  obtain ⟨Q, P, h_step_hyp_8410, polynomial_rings_eq_lem_3520, h_step_hyp_39590, IsSumExistsPred156, fl, matrix_linear_mem_lem_2048, artinGaloisDef_1300, red⟩ := artin_galois_eq_zero_of_mvpoly_poly_lem_20 (g i₀) ⟨j₀, un⟩
  obtain ⟨V, π, h_eq_hyp_8246, h_step_hyp_35446⟩ := CoreArithmeticNs2858.norm_iff_lem IsSumExistsPred156
  have h := fun m : O.valuation c₀ ≤ 1 => CoreArithmeticNs2858.ideal_exists_of_prime_lem (d := d) (c₀ := ⟨c₀, (O.valuation_le_one_iff _).1 m⟩) K.sat vb deriv_sum_eq_of_coeff_lem dom IsMatrixLinearExistsPred212 can matrix_linear_eq_of_inj_lem_58 rel π
    (fun q u => (h_eq_hyp_8246 q).2 (h_step_hyp_39590 u)) (fun u z => fl u ((h_eq_hyp_8246 _).1 z)) h_step_hyp_35446 matrix_linear_mem_lem_2048 artinGaloisDef_1300 red
  exact ⟨le_of_not_gt fun l => l.ne ((O.valuation_eq_one_iff _).1 (h l.le).1), fun a0 v => (h v.le).2 a0⟩

end ProjectiveVarieties
