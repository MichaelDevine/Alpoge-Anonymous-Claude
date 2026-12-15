import Proofs.MatrixLinear.MCardStruct150
import Proofs.SchemesCurves.PolynomialRingsNs842NormIntegralEq
import Proofs.PolynomialRings.KCoreArithmeticExists
import Proofs.ArtinGalois.ConstantZeroCoreArithmeticNs2670

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.M.PolynomialRingsNs842
open PureShimura PureShimura.ArtinGaloisNs1350 PureShimura.ArtinGaloisNs1350.CombinatoricsGraphNs618 PureShimura.ArtinGaloisNs1350.constantZero PureShimura.PolynomialRingsNs2190 MvPolynomial Set Function PureShimuraBounds.K PolynomialRingsNs274
open Algebra (adjoin subset_adjoin)
open Fintype (card)
open scoped Classical
section
variable {k E κ : Type} [Field k] [CommRing E] [Algebra k E] [Fintype κ] {O : Subring k} {b : ℕ} {z : κ → E}
omit [Fintype κ] in
theorem artin_galois_eq_lem_6632 {P : MvPolynomial κ k} (h : ∀ a, P.coeff a ∈ O) : ∃ Q, map O.subtype Q = P :=
  mem_range_map_iff_coeffs_subset.2 fun _ u => let ⟨a, _, e⟩ := mem_coeffs_iff.1 u; ⟨⟨_, h a⟩, e.symm⟩
theorem complex_analytic_eq_lem_98 (p : MvPolynomial κ k → Prop) : ∃ (ν : Type) (_ : Fintype ν) (g : ν → MvPolynomial κ k), card ν ≤ (b + 1) ^ card κ ∧
    (∀ l, PolynomialRingsNs8 b (g l) ∧ p (g l)) ∧ Ideal.span {P | PolynomialRingsNs8 b P ∧ p P} = Ideal.span (range g) := by
  obtain ⟨t, a, e, i⟩ := exists_linearIndependent k {P | PolynomialRingsNs8 b P ∧ p P}
  have s : range (Subtype.val : t → _) ≤ Submodule.span k (range fun m : CoreArithmeticNs2062 κ b => monomial (mvpolyPolyDef_182 m) (1 : k)) := by
    rintro _ ⟨P, rfl⟩
    rw [← mvpoly_poly_coeff_mem_lem_2 (a P.2).1.1]
    exact Submodule.sum_mem _ fun m _ => by
      simpa [smul_monomial] using Submodule.smul_mem _ (P.1.coeff (mvpolyPolyDef_182 m)) (Submodule.subset_span (R := k) (mem_range_self
        (f := fun m : CoreArithmeticNs2062 κ b => monomial (mvpolyPolyDef_182 m) (1 : k)) m))
  have := i.finite_of_le_span_finite _ _ s
  have := Fintype.ofFinite t
  refine ⟨t, this, _, ((linearIndependent_le_span_aux' _ i _ s).trans (Fintype.card_range_le _)).trans_eq (by simp), fun l => a l.2, ?_⟩
  rw [Subtype.range_coe]
  exact le_antisymm (Ideal.span_le.2 fun P u => Submodule.span_subset_span k _ t (e.ge (Submodule.subset_span u))) (Ideal.span_mono a)
variable (b O) in
structure ConvexMeasureSitesNs2 : Prop where
  al : ∀ c, PolynomialRingsNs410 b c → c ∈ O
  flt : ∀ (σ μ ν : Type) [Fintype σ] [Fintype ν] (M : μ → ν → MvPolynomial σ O), card σ ≤ b → card ν ≤ b →
    (∀ i l, PolynomialRingsNs8 b (map O.subtype (M i l))) → ∀ (x : ν → MvPolynomial σ k) (c : μ → MvPolynomial σ O),
      (∀ i, ∑ l, map O.subtype (M i l) * x l = map O.subtype (c i)) → ∃ y : ν → _, ∀ i, ∑ l, M i l * y l = c i
variable {ν : Type} [Fintype ν] {g : ν → MvPolynomial κ O} (o : ConvexMeasureSitesNs2 O b) (n : card κ ≤ b) (p : ∀ l, PolynomialRingsNs8 b (map O.subtype (g l)))
  (e : RingHom.ker (aeval z : _ →ₐ[k] E) = Ideal.span (range fun l => map O.subtype (g l)))
include e
omit [Fintype κ] [Fintype ν] in
theorem matrixLinearDef_936 (l : ν) : aeval z (g l) = 0 := (abelian_heights_eq_of_mvpoly_poly_lem_10 O z _).symm.trans (e.ge (Ideal.subset_span ⟨l, rfl⟩))
include o n p
theorem ConvexMeasureSitesNs2.card_eq_lem_12 (c : card ν ≤ b) {q : MvPolynomial κ O} (h : aeval z q = 0) : q ∈ Ideal.span (range g) := by
  obtain ⟨x, u⟩ := Ideal.mem_span_range_iff_exists_fun.1 (e.le ((abelian_heights_eq_of_mvpoly_poly_lem_10 O z q).trans h))
  obtain ⟨y, v⟩ := o.flt κ Unit ν (fun _ => g) n c (fun _ => p) x (fun _ => q) fun _ => by simpa only [mul_comm] using u
  exact Ideal.mem_span_range_iff_exists_fun.2 ⟨y, by simpa only [mul_comm] using v ()⟩
theorem ConvexMeasureSitesNs2.matrix_linear_prop_of_mvpoly_poly_lem_16 {μ ρ : Type} [Fintype μ] [Fintype ρ] (M : μ → ρ → MvPolynomial κ O) (c : card ρ + card μ * card ν ≤ b) (matrix_linear_eq_lem_4104 : 1 ≤ b)
    (q : ∀ i l, PolynomialRingsNs8 b (map O.subtype (M i l))) {x : ρ → E} (hx : ∀ l, x l ∈ adjoin k (range z))
    (h : ∀ i, ∑ l, aeval z (M i l) * x l ∈ adjoin O (range z)) :
    ∃ y : ρ → E, (∀ l, y l ∈ adjoin O (range z)) ∧ ∀ i, ∑ l, aeval z (M i l) * y l = ∑ l, aeval z (M i l) * x l := by
  choose x' u using fun l => artin_galois_le_lem_1782.1 (hx l)
  choose c' v using fun i => artin_galois_le_lem_1782.1 (h i)
  choose w t using fun i => Ideal.mem_span_range_iff_exists_fun.1 (e.le (show map O.subtype (c' i) - ∑ l, map O.subtype (M i l) * x' l ∈ _ by
    simp only [RingHom.mem_ker, map_sub, map_sum, map_mul, abelian_heights_eq_of_mvpoly_poly_lem_10, u, v, sub_self]))
  obtain ⟨y, s⟩ := o.flt κ μ (ρ ⊕ μ × ν) (fun i => Sum.elim (M i) fun j => if i = j.1 then g j.2 else 0) n (by simpa using c)
    (fun i => Sum.rec (q i) fun j => by
      rw [Sum.elim_inr]
      split_ifs
      exacts [p _, by rw [map_zero, ← C_0]; exact mvpoly_poly_le_lem_318 (polynomial_rings_le_lem_102 matrix_linear_eq_lem_4104)]) (Sum.elim x' fun j => w j.1 j.2) c' fun i => by
      rw [sub_eq_iff_eq_add'.1 (t i).symm, Fintype.sum_sum_type, Fintype.sum_prod_type, Finset.sum_eq_single i
        (fun j _ d => by simp [d.symm]) (by simp)]
      simp [mul_comm]
  refine ⟨fun l => aeval z (y (.inl l)), fun l => artin_galois_le_lem_1782.2 ⟨_, rfl⟩, fun i => ?_⟩
  rw [← v, ← s, Fintype.sum_sum_type, map_add, map_sum, map_sum, Finset.sum_eq_zero (s := Finset.univ (α := μ × ν)) fun j _ => by
    rw [Sum.elim_inr, map_mul]
    split_ifs <;> simp only [matrixLinearDef_936 e, map_zero, zero_mul], add_zero]
  simp only [map_mul, Sum.elim_inl]
end
section
variable {C E κ : Type} [CommRing C] [CommRing E] [Algebra C E] {z : κ → E} {A : Subring E} (h : ∀ f, f ∈ A ↔ f ∈ adjoin C (range z))
def matrixLinearDef_28 : C →+* A := (algebraMap C E).codRestrict A fun c => (h _).2 (Subalgebra.algebraMap_mem _ c)
def submoduleDef_176 (i : κ) : A := ⟨z i, (h _).2 (subset_adjoin ⟨i, rfl⟩)⟩
theorem polynomial_rings_eq_lem_2052 {σ : Type} (y : σ → A) (q : MvPolynomial σ C) : (eval₂Hom (matrixLinearDef_28 h) y q).1 = aeval (fun i => (y i).1) q :=
  map_eval₂Hom (matrixLinearDef_28 h) y A.subtype q
theorem wittWittMvpolyDef_10 (q : MvPolynomial κ C) : (eval₂Hom (matrixLinearDef_28 h) (submoduleDef_176 h) q).1 = aeval z q := polynomial_rings_eq_lem_2052 h _ q
theorem tensorKronecker {q : MvPolynomial κ C} : eval₂Hom (matrixLinearDef_28 h) (submoduleDef_176 h) q = 0 ↔ aeval z q = 0 := Subtype.ext_iff.trans (wittWittMvpolyDef_10 h q ▸ Iff.rfl)
theorem surj_prop_lem_76 : Surjective (eval₂Hom (matrixLinearDef_28 h) (submoduleDef_176 h)) := fun f => (artin_galois_le_lem_1782.1 ((h _).1 f.2)).imp fun q u => Subtype.ext ((wittWittMvpolyDef_10 h q).trans u)
theorem core_arithmetic_mem_lem_1114 {σ : Type} {S : Subring E} (l : S ≤ A) (α : S →+* C) (u : ∀ c, algebraMap C E (α c) = c) (y : σ → A) :
    eval₂Hom (Subring.inclusion l) y = (eval₂Hom (matrixLinearDef_28 h) y).comp (map α) :=
  ringHom_ext (fun c => by simpa using Subtype.ext (u c).symm) fun i => by simp
end
theorem IsConvexMeasureLePred {k E κ ν P : Type} [Field k] [CommRing E] [IsDomain E] [Algebra k E] [Fintype κ] [Fintype ν] [CommRing P] {O : Subring k}
    [ValuationRing O] {b R d : ℕ} {z : κ → E} {g : ν → MvPolynomial κ O} (o : ConvexMeasureSitesNs2 O b) (n : card κ ≤ b) (r2 : 2 ≤ R) (IsCoreArithmeticEqPred2272 : tensorPower^[4] R ≤ b)
    (rb' : R ≤ b) (p : ∀ l, PolynomialRingsNs8 R (map O.subtype (g l)))
    (e : RingHom.ker (aeval z : _ →ₐ[k] E) = Ideal.span (range fun l => map O.subtype (g l))) (c : card ν + d + card κ * card ν ≤ b)
    {A A₀ : Subring E} (cl : ∀ f, f ∈ A ↔ f ∈ adjoin O (range z)) (top : ∀ f, f ∈ A₀ ↔ f ∈ adjoin k (range z)) {I : Fin d → κ}
    (i : AlgebraicIndependent k fun b => z (I b)) {a : A} (h : a ≠ 0) {a₀ : A₀} (matrix_linear_eq_lem_13958 : a₀.1 = a.1) {f : P →+* A₀}
    (u₀ : ((algebraMap A₀ (Localization.Away a₀)).comp f).Etale) (coreArithmeticDef_570 : ∀ p, ∃ q, f p = eval₂Hom (matrixLinearDef_28 top) (submoduleDef_176 top ∘ I) q) (L : Type)
    [CommRing L] [Algebra A L] [IsLocalization.Away a L] : ((algebraMap A L).comp (eval₂Hom (matrixLinearDef_28 cl) (submoduleDef_176 cl ∘ I))).Etale := by
  have p' := fun l => polynomial_rings_eq_lem_1320 (p l) rb'
  let r : ν ⊕ Fin d → _ := Sum.elim g fun b => X (I b)
  have pr : ∀ l, PolynomialRingsNs8 R (map O.subtype (r l)) := Sum.rec p fun b => (map_X O.subtype (I b)).symm ▸ mvpoly_poly_eq_lem_2430 (by omega) _
  have j₀ : CoreArithmeticNs684 (matrixLinearDef_28 top) (submoduleDef_176 top) (fun l => map O.subtype (r l)) a₀ := schemes_curves_prop_of_ideal_inj_lem (I := I) (surj_prop_lem_76 top)
    ((RingHom.etale_iff_formallyUnramified_and_smooth _).1 u₀).1 (IsLocalization.injective _
      (powers_le_nonZeroDivisors_of_noZeroDivisors fun u => h (Subtype.ext (matrix_linear_eq_lem_13958.symm.trans (congrArg Subtype.val u))))) coreArithmeticDef_570
    (fun q u => Ideal.span_mono (range_subset_iff.2 fun l => by
      exact ⟨⟨.inl l, rfl⟩, (tensorKronecker top).2 (e.ge (Ideal.subset_span ⟨l, rfl⟩))⟩) (e.le ((tensorKronecker top).1 u))) fun b => ⟨.inr b, map_X _ _⟩
  have j₁ : CoreArithmeticNs684 (matrixLinearDef_28 cl) (submoduleDef_176 cl) r a := fun j => by
    obtain ⟨N, x, u⟩ := j₀ j
    have v : ∀ i, ∑ l, aeval z (pderiv i (r l)) * (x l).1 = (a ^ N * (Pi.single j 1 : κ → A) i).1 := fun i => by
      have := congrArg Subtype.val (u i)
      simp only [AddSubmonoidClass.coe_finset_sum, MulMemClass.coe_mul, wittWittMvpolyDef_10, pderiv_map, abelian_heights_eq_of_mvpoly_poly_lem_10] at this
      refine this.trans ?_
      by_cases t : i = j <;> simp [t, matrix_linear_eq_lem_13958]
    obtain ⟨w, abelianHeightsDef_260, complexAnalyticDef_38⟩ := o.matrix_linear_prop_of_mvpoly_poly_lem_16 n p' e (fun i l => pderiv i (r l)) (by simpa using c) (by omega) (fun i l => by
      rw [← pderiv_map]
      exact polynomial_rings_eq_lem_1320 (PolynomialRingsNs1080.deriv_supp_mem_of_mvpoly_poly_lem_2 (pr l) r2 i) IsCoreArithmeticEqPred2272) (fun l => (top _).1 (x l).2) fun i => (v i).symm ▸ (cl _).1 (Subtype.prop _)
    refine ⟨N, fun l => ⟨w l, (cl _).2 (abelianHeightsDef_260 l)⟩, fun i => Subtype.ext (.trans ?_ ((complexAnalyticDef_38 i).trans (v i)))⟩
    simp only [AddSubmonoidClass.coe_finset_sum, MulMemClass.coe_mul, wittWittMvpolyDef_10]
  have nz := powers_le_nonZeroDivisors_of_noZeroDivisors h
  have := IsLocalization.isDomain_of_le_nonZeroDivisors L nz
  have := norm_integral_eq_of_measurable_lem O d
  have u := j₁.polynomial_rings_eq_zero_of_inj_lem_4 (B := L) (I := I) (surj_prop_lem_76 cl) (Sum.rec (fun l => .inl ((tensorKronecker cl).2 (matrixLinearDef_936 e l))) fun b => .inr ⟨b, rfl⟩)
  have u' := schemes_curves_finite_lem_4 (B := L) (I := I) (surj_prop_lem_76 cl) a ⟨Finset.univ.image g, by
    rw [Finset.coe_image, Finset.coe_univ, image_univ]
    exact le_antisymm (Ideal.span_le.2 (range_subset_iff.2 fun l => (tensorKronecker cl).2 (matrixLinearDef_936 e l))) fun q t => o.card_eq_lem_12 n p' e (by omega) ((tensorKronecker cl).1 t)⟩
  let := ((algebraMap A L).comp (eval₂Hom (matrixLinearDef_28 cl) (submoduleDef_176 cl ∘ I))).toAlgebra
  have : FaithfulSMul (MvPolynomial (Fin d) O) L := (faithfulSMul_iff_algebraMap_injective _ _).2
    ((IsLocalization.injective L nz).comp fun q q' t => map_injective _ O.subtype_injective (i (((abelian_heights_eq_of_mvpoly_poly_lem_10 _ _ q).trans
      ((polynomial_rings_eq_lem_2052 cl _ q).symm.trans ((congrArg Subtype.val t).trans (polynomial_rings_eq_lem_2052 cl _ q')))).trans (abelian_heights_eq_of_mvpoly_poly_lem_10 _ _ q').symm)))
  exact @polynomial_rings_prop_lem_1710 _ _ _ _ _ _ _ _ _ u' u
variable {F : ℕ → ℕ} {b R : ℕ} {T : CombinatoricsGraphNs618} {m : T.MatrixLinearNs1644} {V : ValuationSubring ℂ} {K : IntermediateField ℚ ℂ}
theorem IsAnalyticLtPred (flt : IsPolynomialRingsExistsPred F) (o : ContainsSpecialLinear b) (l : b ≤ F b) : Ab (F b) fun _ V => ∀ L, CardStruct150 b ≤ L → ConvexMeasureSitesNs2 (CoreArithmeticNs2670 V L) b := fun p hp t V v L u =>
  ⟨fun c h => have := P.coeff_ne_zero_lem_18 (algebraMap AlgebraicNumbers ℂ) h
    ⟨(CoreArithmeticNs186.norm_le_lem_130 b _ this).2.2.2.2.2.1 p hp (l.trans_lt t) V v, u (IntermediateField.subset_adjoin _ _ this)⟩,
  fun σ μ ν _ _ M n n' q x c e => by
    have d : ∀ y i, (Matrix.of fun i l => map (CoreArithmeticNs2670 V L).subtype (M i l)).mulVec y i = ∑ l, map (CoreArithmeticNs2670 V L).subtype (M i l) * y l :=
      fun _ _ => rfl
    obtain ⟨y, s, w⟩ := flt σ μ ν b (Matrix.of fun i l => map (CoreArithmeticNs2670 V L).subtype (M i l)) o n n' q p hp t V v L u x fun i a => by
      rw [d, e, coeff_map]
      exact ⟨((c i).coeff a).2.1, ((c i).coeff a).2.2⟩
    choose y' s' using fun j => artin_galois_eq_lem_6632 (O := CoreArithmeticNs2670 V L) (P := y j) fun a => ⟨(w j a).1, (w j a).2⟩
    exact ⟨y', fun i => map_injective _ (CoreArithmeticNs2670 V L).subtype_injective (by
      simp only [map_sum, map_mul, s']
      rw [← d, s, d, e])⟩⟩
theorem val : ValuationRing (CoreArithmeticNs2670 V K) where
  cond' a c := by
    by_cases u : a.1 = 0
    · exact ⟨0, .inr (Subtype.ext (by simp [u]))⟩
    by_cases v : c.1 = 0
    · exact ⟨0, .inl (Subtype.ext (by simp [v]))⟩
    rcases V.mem_or_inv_mem (c.1 / a.1 : AlgebraicNumbers) with h | h
    · exact ⟨⟨_, h, K.div_mem c.2.2 a.2.2⟩, .inl (Subtype.ext (mul_div_cancel₀ _ u))⟩
    · exact ⟨⟨(c.1 / a.1)⁻¹, h, K.inv_mem (K.div_mem c.2.2 a.2.2)⟩, .inr (Subtype.ext ((congrArg (c.1 * ·) (inv_div _ _)).trans
        (mul_div_cancel₀ _ v)))⟩
theorem top (f : T.R) : f ∈ m.A ⊤ ⊤ ↔ f ∈ adjoin AlgebraicNumbers (range m.z) := (tac_step_34 _ f).trans ⟨val_le_lem_234, fun u => (artin_galois_le_lem_1782.1 u).elim fun P e =>
  (artin_galois_eq_lem_6632 (O := CoreArithmeticNs2670 ⊤ ⊤) (P := P) fun _ => ⟨trivial, trivial⟩).elim fun Q t => artin_galois_le_lem_1782.2 ⟨Q, by rw [← abelian_heights_eq_of_mvpoly_poly_lem_10, t, e]⟩⟩
def polynomial_rings_exists_lem_10 (T : CombinatoricsGraphNs618) (V : ValuationSubring ℂ) (K : IntermediateField ℚ ℂ) : T.IsAbelianHeightsLePred24 V K ≃+* CoreArithmeticNs2670 V K :=
  ((CoreArithmeticNs2670 V K).equivMapOfInjective _ (algebraMap AlgebraicNumbers T.R).injective).symm
theorem mvpoly_poly_iff_lem_172 (c : T.IsAbelianHeightsLePred24 V K) : algebraMap AlgebraicNumbers T.R (polynomial_rings_exists_lem_10 T V K c) = c := congrArg Subtype.val ((polynomial_rings_exists_lem_10 T V K).symm_apply_apply c)
theorem measurableDef_2 {ν : Type} [Fintype ν] {g : ν → MvPolynomial m.κ (CoreArithmeticNs2670 V K)} (o : ConvexMeasureSitesNs2 (CoreArithmeticNs2670 V K) b) (n : card m.κ ≤ b) (r2 : 2 ≤ R)
    (IsCoreArithmeticEqPred2272 : tensorPower^[4] R ≤ b) (rb' : R ≤ b) (p : ∀ l, PolynomialRingsNs8 R (map (CoreArithmeticNs2670 V K).subtype (g l)))
    (e : RingHom.ker (aeval m.z : _ →ₐ[AlgebraicNumbers] T.R) = Ideal.span (range fun l => map (CoreArithmeticNs2670 V K).subtype (g l)))
    (c : card ν + (T.n + 1) + card m.κ * card ν ≤ b) {f : T.R} (hf : f ∈ adjoin AlgebraicNumbers (range m.z)) (I) (a : m.A V K) (l : T.IsAbelianHeightsLePred24 V K ≤ m.A V K)
    (y : Fin (T.n + 1) → m.A V K) (matrix_linear_eq_lem_13958 : a.1 = f * (m.z (I 0) * m.J I)) (mvpolyPolyMvpolyDef_202 : ∀ b, (y b).1 = m.z (I b)) (L : Type) [CommRing L]
    [Algebra (m.A V K) L] [IsLocalization.Away a L] : ((algebraMap (m.A V K) L).comp (eval₂Hom (Subring.inclusion l) y)).Etale := by
  by_cases h : a = 0
  · have := IsLocalization.subsingleton (M := .powers a) (S := L) ⟨1, (pow_one a).trans h⟩
    exact triv _
  have cl : ∀ f, f ∈ m.A V K ↔ f ∈ adjoin (CoreArithmeticNs2670 V K) (range m.z) := tac_step_34 _
  obtain rfl : y = submoduleDef_176 cl ∘ I := funext fun b => Subtype.ext (mvpolyPolyMvpolyDef_202 b)
  have l₀ : T.IsAbelianHeightsLePred24 ⊤ ⊤ ≤ m.A ⊤ ⊤ := fun _ u => Subring.subset_closure (.inl u)
  obtain ⟨K₀, -, k, -⟩ := artin_galois_le_lem_2912 (artin_galois_eventually_lem_46 m I hf)
  obtain ⟨D, d1, d2, -⟩ := artin_galois_eq_lem_7100 m I (right_ne_zero_of_mul fun u => h (Subtype.ext (matrix_linear_eq_lem_13958.trans u)))
  have i : AlgebraicIndependent AlgebraicNumbers fun b => m.z (I b) := .of_comp (IsScalarTower.toAlgHom AlgebraicNumbers T.R T.Ω)
    (polynomial_rings_eq_of_mvpoly_poly_lem_692 D (fun b => (d1 b).mvpoly_poly_eq_lem_20) fun b => (d1 b).matrix_linear_eq_lem_120 (core_arithmetic_eq_zero_lem_764 (d1 b)) _ fun j => (d2 b j).trans (by
      simp only [pderiv_X, Pi.single_apply]
      split_ifs <;> simp))
  have := val (V := V) (K := K)
  have u := k ⊤ le_top ⊤ ⊤ rfl ⟨a.1, (top _).2 (val_le_lem_234 ((cl _).1 a.2))⟩ l₀ (submoduleDef_176 top ∘ I) matrix_linear_eq_lem_13958 (fun _ => rfl) 
    (Localization.Away (⟨a.1, (top _).2 (val_le_lem_234 ((cl _).1 a.2))⟩ : m.A ⊤ ⊤))
  rw [core_arithmetic_mem_lem_1114 cl l (polynomial_rings_exists_lem_10 T V K).toRingHom mvpoly_poly_iff_lem_172, ← RingHom.comp_assoc]
  exact RingHom.Etale.stableUnderComposition _ _ (.of_bijective (mapEquiv _ (polynomial_rings_exists_lem_10 T V K)).bijective) (IsConvexMeasureLePred o n r2 IsCoreArithmeticEqPred2272 rb' p e c cl top i h rfl u
    (fun q => ⟨_, DFunLike.congr_fun (core_arithmetic_mem_lem_1114 top l₀ ((CoreArithmeticNs2670 ⊤ ⊤).subtype.comp (polynomial_rings_exists_lem_10 T ⊤ ⊤).toRingHom) mvpoly_poly_iff_lem_172 _) q⟩) L)
theorem IsMatrixLinearPropPred (G : PolynomialRingsNs712 F) (core_arithmetic_eq_lem_22208 : IsPolynomialRingsExistsPred142 F) (flt : IsPolynomialRingsExistsPred F) (h : ArtinGaloisNs2070 m R) : Ab (F^[3] R) fun _ V => ∀ K, CardStruct150 (F^[2] R) ≤ K →
    (∀ K', K ≤ K' → ∀ c ∈ m.χ, ∀ (a : m.A V K') (l : T.IsAbelianHeightsLePred24 V K' ≤ m.A V K'), a.1 = m.prod_eq_lem_2 c →
      ((algebraMap (m.A V K') (Localization.Away a)).comp (Subring.inclusion l)).Smooth) ∧
    ((∀ I, m.J I ∈ m.A V K) ∧ ∀ c ∈ m.χ, ∃ (N : ℕ) (a : (Fin (T.n + 1) → m.κ) → m.A V K),
      m.prod_eq_lem_2 c ^ N = ∑ I, (a I).1 * (m.z (I 0) * m.J I)) ∧
    ∀ K', K ≤ K' → ∀ c ∈ m.χ, ∀ I (a : m.A V K') (l : T.IsAbelianHeightsLePred24 V K' ≤ m.A V K') (y : Fin (T.n + 1) → m.A V K'),
      a.1 = m.prod_eq_lem_2 c * (m.z (I 0) * m.J I) → (∀ b, (y b).1 = m.z (I b)) →
      ((algebraMap (m.A V K') (Localization.Away a)).comp (eval₂Hom (Subring.inclusion l) y)).Etale := fun p hp t V v => by
  have l1 : ∀ x, A 1 x ≤ F x := fun x => (Function.id_le_iterate_of_id_le (fun n => (lt_ack_right 6 n).le) 8 _).trans (G.le x)
  have convexMeasureDef_642 : ∀ x, x ≤ F x := fun x => (lt_ack_right 6 x).le.trans (l1 x)
  obtain ⟨⟨o, n, -, n', -⟩, matrix_eq_zero_lem_168⟩ := id h
  have o₁ : ContainsSpecialLinear (F R) := o.trans (convexMeasureDef_642 R)
  have r2 : 2 ≤ F R := le_trans (by norm_num) o₁
  replace n := n.trans (convexMeasureDef_642 R)
  obtain ⟨ν, _, g, c, q, e⟩ := complex_analytic_eq_lem_98 (b := F R) fun P : MvPolynomial m.κ AlgebraicNumbers => aeval m.z P = 0
  rw [← (core_arithmetic_eq_lem_22208 T m R h.1).1] at e
  have : CoreArithmeticNs1070 (witt_subspace_le_lem_560 o₁) (card m.κ) 0 := ⟨n⟩
  have : CoreArithmeticNs1070 (witt_subspace_le_lem_560 o₁) T.n 0 := ⟨n'.trans (convexMeasureDef_642 R)⟩
  have : CoreArithmeticNs1070 (witt_subspace_le_lem_560 o₁) (card ν) 2 := ⟨c.trans (absDef (witt_subspace_le_lem_560 o₁) _ _)⟩
  have c1 := (polynomial_rings_le_of_abs_lem_2 o₁ (card ν + (T.n + 1) + card m.κ * card ν)).trans (l1 _)
  have c2 := (polynomial_rings_le_of_abs_lem_2 o₁ (card (Fin (T.n + 1) → m.κ) + card Unit * card ν)).trans (l1 _)
  choose J mvpolyPolyDef_950 core_arithmetic_eq_lem_9840 using matrix_eq_zero_lem_168
  have H := fun K (u : CardStruct150 (F (F R)) ≤ K) => IsAnalyticLtPred flt (o₁.trans (convexMeasureDef_642 _)) (convexMeasureDef_642 _) p hp t V v K u
  choose g' e' using fun K u l => artin_galois_eq_lem_6632 fun a => (H K u).al _ (polynomial_rings_le_lem_1476 ((q l).1.2 a) (convexMeasureDef_642 _))
  choose J' e'' using fun K u I => artin_galois_eq_lem_6632 fun a => (H K u).al _ (polynomial_rings_le_lem_1476 ((mvpolyPolyDef_950 I).2 a) ((convexMeasureDef_642 _).trans (convexMeasureDef_642 _)))
  have E := fun K u c => measurableDef_2 (H K u) (n.trans (convexMeasureDef_642 _)) r2 ((mvpoly_poly_le_lem_174 o₁).trans (l1 _)) (convexMeasureDef_642 _) (fun l => (e' K u l).symm ▸ (q l).1)
    ((funext (e' K u)).symm ▸ e) c1 (artin_galois_le_lem_1782.2 ⟨_, mvpoly_poly_eq_lem_74 m c⟩)
  have prop_fld_68 : ∀ K u I, aeval m.z (J' K u I) = m.J I := fun K u I => by rw [← abelian_heights_eq_of_mvpoly_poly_lem_10, e'', core_arithmetic_eq_lem_9840]
  have g1 : ∀ K, CardStruct150 (F (F R)) ≤ K → ∀ I, m.J I ∈ m.A V K := fun K u I => (tac_step_34 _ _).2 (artin_galois_le_lem_1782.2 ⟨_, prop_fld_68 K u I⟩)
  have g2 : ∀ K, CardStruct150 (F (F R)) ≤ K → ∀ c ∈ m.χ, ∃ (N : ℕ) (a : (Fin (T.n + 1) → m.κ) → m.A V K),
      m.prod_eq_lem_2 c ^ N = ∑ I, (a I).1 * (m.z (I 0) * m.J I) := fun K u c w => by
    obtain ⟨N, a, a1, a2⟩ := ideal_exists_of_mvpoly_poly_lem_12 m (mvpoly_poly_mem_lem_158 m) (one_mem _) (fun x z => (m.core_arithmetic_eq_lem_19028 x).elim fun I v => (v.1 (z I)).elim) w
    have s : ∑ I : Fin (T.n + 1) → m.κ, aeval m.z (X (I 0) * J' K u I) * a I = m.prod_eq_lem_2 c ^ N := by simp only [map_mul, aeval_X, prop_fld_68, mul_comm _ (a _), ← a2, mul_one]
    obtain ⟨y, core_arithmetic_le_lem_1694, y2⟩ := (H K u).matrix_linear_prop_of_mvpoly_poly_lem_16 (n.trans (convexMeasureDef_642 _)) (fun l => (e' K u l).symm ▸ polynomial_rings_eq_lem_1320 (q l).1 (convexMeasureDef_642 _)) ((funext (e' K u)).symm ▸ e)
      (fun (_ : Unit) (I : Fin (T.n + 1) → m.κ) => X (I 0) * J' K u I) c2 (one_le_two.trans (r2.trans (convexMeasureDef_642 _))) (fun _ I => by
        rw [map_mul, map_X, e'']
        exact polynomial_rings_eq_lem_1320 (polynomial_rings_eq_lem_1784 n (mvpoly_poly_eq_lem_2430 (by omega) _) (polynomial_rings_eq_lem_1320 (mvpolyPolyDef_950 I) (convexMeasureDef_642 R)) r2) ((mvpoly_poly_le_lem_174 o₁).trans (l1 _))) a1 fun _ => by
      rw [s]
      exact pow_mem (artin_galois_le_lem_1782.2 ⟨monomial c 1, by simp [aeval_monomial, MatrixLinearNs1644.prod_eq_lem_2]⟩) N
    exact ⟨N, fun I => ⟨_, (tac_step_34 _ _).2 (core_arithmetic_le_lem_1694 I)⟩, by simpa only [map_mul, aeval_X, prop_fld_68, mul_comm _ (y _)] using ((y2 ()).trans s).symm⟩
  exact fun K u => ⟨fun K' l c w => matrix_linear_prop_lem_10 m (fun I => mul_mem (Subring.subset_closure (.inr ⟨_, rfl⟩)) (g1 K' (u.trans l) I))
    (g2 K' (u.trans l) c w) (E K' (u.trans l) c), ⟨g1 K u, g2 K u⟩, fun K' l c _ I a l' y s s' => E K' (u.trans l) c I a l' y s s' _⟩

end PureShimuraBounds.M.PolynomialRingsNs842
