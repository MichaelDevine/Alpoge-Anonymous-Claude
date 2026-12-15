import Proofs.PolynomialRings.ArtinGaloisNs1838ConvexMeasure56
import Proofs.SchemesCurves.SchemesCurvesNs744SurjSurjStruct

set_option autoImplicit false
noncomputable section
namespace PureShimura.ArtinGaloisNs1838
open Matrix CoreArithmeticNs1734 CoreArithmeticNs1734.K CoreArithmeticNs1734.A CoreArithmeticNs1734.CoreArithmeticNs2402
open Lie (MatrixLinearNs34)
open PolynomialRingsNs1684 (ArtinGaloisNs1828)
open Ideal (mem_span_singleton)
open Ideal.Quotient (mk mk_surjective)
open PowerSeries (C X constantCoeff)
variable {p n l N : ℕ} {R S A B O T k : Type} [CommRing R] [CommRing S] [CommRing A] [CommRing B] [CommRing O] [CommRing T] [Field k]
  {H : ArtinGaloisNs1828 n l} {μ : Fin l → ℤ} {φ : A →+* A} {G G' Γ g : CoreArithmeticNs1920 n A}

theorem schemes_curves_eq_of_inj_lem_10 {i : A →+* B} (h : Function.Injective i) (x : R →+* B) (u : ∀ r, x r ∈ i.range) : ∃ x' : R →+* A, i.comp x' = x :=
  let ε := RingEquiv.ofBijective i.rangeRestrict ⟨fun _ _ q => h (congrArg Subtype.val q), i.rangeRestrict_surjective⟩
  ⟨ε.symm.toRingHom.comp (x.codRestrict _ u), RingHom.ext fun r => congrArg Subtype.val (ε.apply_symm_apply ⟨x r, u r⟩)⟩
theorem abs_eq_lem_2 {ψ} {z : A →+* B} (e : z.comp φ = ψ.comp z) (N : ℕ) : z.comp (φ ^ N) = (ψ ^ N : B →+* B).comp z := by
  induction N with
  | zero => rfl
  | succ N ih => rw [pow_succ, pow_succ, RingHom.mul_def, RingHom.mul_def, ← RingHom.comp_assoc, ih, RingHom.comp_assoc, e]; rfl
theorem core_arithmetic_eq_lem_22916 {ψ} {z : A →+* B} (e : z.comp φ = ψ.comp z) : (abelianHeightsDef_598 φ G Γ N).map z = abelianHeightsDef_598 ψ (G.map z) (Γ.map z) N := by
  rw [abelianHeightsDef_598, Matrix.map_mul]
  refine congrArg₂ _ (congrArg (fun f : A →+* B => Γ.map f) (abs_eq_lem_2 e N)) (N.rec (Matrix.map_one _ (map_zero z) (map_one z)) fun N ih => ?_)
  rw [IsAbsPropPred12, IsAbsPropPred12, Matrix.map_mul, ← ih]
  exact congrArg (fun f : A →+* B => (IsAbsPropPred12 φ G N).map f * G.map z) e
theorem matrix_inj_eq_lem_24 (h : ConvexMeasureCellNs6 φ G G' g) : abelianHeightsDef_598 φ G (Γ * g) N = abelianHeightsDef_598 φ G' Γ N * g := by
  rw [abelianHeightsDef_598, abelianHeightsDef_598, Matrix.map_mul, mul_assoc, mul_assoc]
  refine congrArg _ (N.rec ((mul_one _).trans (one_mul g).symm) fun N ih => ?_)
  rw [IsAbsPropPred12, IsAbsPropPred12, mul_assoc, h, ← mul_assoc _ (g.map φ), ← Matrix.map_mul, ← ih, Matrix.map_mul, mul_assoc,
    show φ ^ N.succ = φ.comp (φ ^ N) from pow_succ' φ N]
  rfl
theorem witt_subspace_prop_lem_944 (d : CoreArithmeticNs2402.ArtinGaloisNs636 H μ A) {f : A →+* B} (i : Function.Injective f) {g : CoreArithmeticNs1920 n B} (a : MatrixLinearNs34 H.L g) (e : Γ.map f = (p : B) ^ N • g) :
    CoreArithmeticNs3786 p H ⊤ N Γ := by
  refine ⟨fun x => Matrix.map_injective i ?_, ⟨(matrix_linear_mem_lem_2370 H.L A)⁻¹ * (Γᵀ * matrix_linear_mem_lem_2370 H.L A), Matrix.map_injective i ?_⟩, fun _ _ _ => trivial⟩
  · simp only [Matrix.map_smul' _ _ _ (map_mul f), Matrix.map_mul, ← matrix_sum_eq_lem_132, ← linear_recurrence_eq_lem_50, e, smul_mulVec, L.matrix_linear_eq_zero_lem_1314, smul_mul_assoc,
      mul_smul_comm, a.2, map_pow, map_natCast]
  · simp only [Matrix.map_smul' _ _ _ (map_mul f), Matrix.map_mul, sum_iff_lem_76 d.k, transpose_map, e, ideal_matrix_prime_exists_lem, transpose_smul, smul_mul_assoc,
      mul_smul_comm, matrix_linear_eq_lem_11010 (polynomial_rings_exists_lem_10 a), nonsing_inv_mul_cancel_left _ _ (d.map f).k, mul_nonsing_inv _ (core_arithmetic_le_lem_1128 a.1), smul_smul,
      Matrix.map_one _ (map_zero f) (map_one f), map_pow, map_natCast, two_mul, pow_add, map_mul f]
theorem schemes_curves_eq_lem_3692 (h : coreArithmeticDef_382 p H μ ⊤ G) (f : A →+* B) : coreArithmeticDef_382 p H μ ⊤ (G.map f) :=
  let ⟨g, a, e⟩ := h
  ⟨g.map f, polynomial_rings_prop_lem_392 a f, by rw [e, Matrix.map_mul, linear_recurrence_eq_lem_474]⟩
theorem inj_eq_lem_122 : Function.Injective (mvpolyPolyIdealDef_138 k) := IsFractionRing.injective _ _
theorem abs_lt_of_mvpoly_poly_lem {f : R →+* LaurentSeries k} (h : ∀ r, f r ∈ (mvpolyPolyIdealDef_138 k).range) {v} (u : f.IsIntegralElem v) : v ∈ (mvpolyPolyIdealDef_138 k).range := by
  obtain ⟨g, rfl⟩ := schemes_curves_eq_of_inj_lem_10 inj_eq_lem_122 f h
  exact IsIntegrallyClosed.isIntegral_iff.1 u.of_comp
theorem cen {f : PowerSeries k →+* PowerSeries k} (h : ∀ c, f (C c) = C c) (s) : constantCoeff (f s) = constantCoeff s := by
  have : constantCoeff (f X) = 0 := by_contra fun u => ((PowerSeries.isUnit_iff_constantCoeff.2
    (show IsUnit (constantCoeff (X - C (constantCoeff (f X)))) by simpa using u)).map (constantCoeff.comp f)).ne_zero (by simp [h])
  rw [s.eq_X_mul_shift_add_const]
  simp [h, this]
theorem polynomial_rings_exists_of_coeff_lem_2 (la : SeparableStruct) [IsAlgClosed k] {φ ψ} {i : O →+* S} (u : SchemesCurvesNs752 p φ ψ i) {ρ : O →+* LaurentSeries k} (s : Function.Surjective ρ)
    (z : RingHom.ker ρ = polynomial_rings_eq_lem_4420 p O) : ∃ (ρ' : S →+* LaurentSeries k) (f : LaurentSeries k →+* LaurentSeries k), Function.Surjective ρ' ∧
      RingHom.ker ρ' = polynomial_rings_eq_lem_4420 p S ∧ ρ'.comp i = f.comp ρ ∧ (∀ c, f (mvpolyPolyIdealDef_138 k (C c)) = mvpolyPolyIdealDef_138 k (C c)) ∧
        ∀ v, v ∈ (mvpolyPolyIdealDef_138 k).range ↔ (f.comp (mvpolyPolyIdealDef_138 k)).IsIntegralElem v := by
  obtain ⟨-, m, -, -, f, f1, f2⟩ := u
  let ε := (Ideal.quotEquivOfEq z.symm).trans (ρ.quotientKerEquivOfSurjective s)
  let := Ideal.Quotient.field (polynomial_rings_eq_lem_4420 p S)
  let := (f.comp ε.symm.toRingHom).toAlgebra
  have : Algebra.Etale (LaurentSeries k) (S ⧸ polynomial_rings_eq_lem_4420 p S) := RingHom.Etale.stableUnderComposition _ f (.of_bijective ε.symm.bijective) f1
  have := Algebra.FormallyUnramified.finite_of_free (LaurentSeries k) (S ⧸ polynomial_rings_eq_lem_4420 p S)
  have := Algebra.FormallyUnramified.isSeparable (LaurentSeries k) (S ⧸ polynomial_rings_eq_lem_4420 p S)
  obtain ⟨r, r1, r2⟩ := la k (S ⧸ polynomial_rings_eq_lem_4420 p S)
  refine ⟨r.toRingHom.comp (mk _), r.toRingHom.comp (algebraMap _ _), r.surjective.comp mk_surjective,
    (RingHom.ker_comp_of_injective _ r.injective).trans Ideal.mk_ker, RingHom.ext fun a => congrArg r
      ((DFunLike.congr_fun f2 a).symm.trans (congrArg f (ε.symm_apply_apply (mk _ a)).symm)), r1, fun v => ?_⟩
  obtain ⟨v, rfl⟩ := r.surjective v
  exact (r2 v).trans (RingHom.IsIntegralElem.map_iff (g := r.toRingHom) r.injective).symm
theorem matrix_linear_eq_lem_3254 (la : SeparableStruct) [IsAlgClosed k] {ψ χ} {i : O →+* S} {γ γ' : S →+* T} (u : SchemesCurvesNs752 p ψ χ γ) (e : γ.comp i = γ'.comp i)
    {ρ : O →+* LaurentSeries k} {ρ' : S →+* LaurentSeries k} {f : LaurentSeries k →+* LaurentSeries k} (s : Function.Surjective ρ)
    (s' : Function.Surjective ρ') (z : RingHom.ker ρ' = polynomial_rings_eq_lem_4420 p S) (c : ρ'.comp i = f.comp ρ) (c1 : ∀ c, f (mvpolyPolyIdealDef_138 k (C c)) = mvpolyPolyIdealDef_138 k (C c))
    (c2 : ∀ v, v ∈ (mvpolyPolyIdealDef_138 k).range ↔ (f.comp (mvpolyPolyIdealDef_138 k)).IsIntegralElem v) {x : R →+* S} (h : MatrixLinearNs1276 ρ' x) {a b : Fin n → R}
    (q : (p : R) ∣ ∑ l, a l * b l - 1) : IsUnit (∑ l, γ (x (a l)) * γ' (x (b l))) := by
  obtain ⟨τ, g, -, t2, matrix_linear_le_lem_2088, matrix_linear_lt_lem_352, matrix_linear_eq_lem_12402⟩ := polynomial_rings_exists_of_coeff_lem_2 la u s' z
  obtain ⟨g', matrix_linear_prop_lem_1706⟩ := PureShimura.CoreArithmeticNs1734.SchemesCurvesNs744.computable_abs_exists_lem ρ' s' (τ.comp γ') fun r v => t2.ge (PureShimura.SchemesCurvesNs588.matrix_linear_le_lem γ' (z.le v))
  have matrix_linear_eq_lem_1684 : g'.comp f = g.comp f := (RingHom.cancel_right s).1 (by
    rw [RingHom.comp_assoc, RingHom.comp_assoc, ← c, ← RingHom.comp_assoc _ _ g, ← matrix_linear_le_lem_2088, RingHom.comp_assoc, e]
    exact RingHom.ext fun r => matrix_linear_prop_lem_1706 _)
  obtain ⟨y, hy⟩ := schemes_curves_eq_of_inj_lem_10 inj_eq_lem_122 (ρ'.comp x) h
  obtain ⟨m, hm⟩ := schemes_curves_eq_of_inj_lem_10 inj_eq_lem_122 (g.comp (mvpolyPolyIdealDef_138 k)) fun r => (matrix_linear_eq_lem_12402 _).2 (RingHom.isIntegralElem_map _)
  obtain ⟨m', hm'⟩ := schemes_curves_eq_of_inj_lem_10 inj_eq_lem_122 (g'.comp (mvpolyPolyIdealDef_138 k)) fun r => abs_lt_of_mvpoly_poly_lem (f := g'.comp (f.comp (mvpolyPolyIdealDef_138 k))) (fun r => by
    obtain ⟨v, w⟩ := (c2 _).2 (RingHom.isIntegralElem_map (x := r) _)
    exact ⟨m v, (DFunLike.congr_fun hm v).trans ((congrArg g w).trans (DFunLike.congr_fun matrix_linear_eq_lem_1684 _).symm)⟩) (((c2 _).1 ⟨r, rfl⟩).map g')
  have a1 := cen fun c => inj_eq_lem_122 ((DFunLike.congr_fun hm (C c)).trans (matrix_linear_lt_lem_352 c))
  have a2 := cen fun c => inj_eq_lem_122 ((DFunLike.congr_fun hm' (C c)).trans ((congrArg g' (c1 c).symm).trans
    ((DFunLike.congr_fun matrix_linear_eq_lem_1684 _).trans ((congrArg g (c1 c)).trans (matrix_linear_lt_lem_352 c)))))
  have mvpoly_poly_eq_lem_1986 : ∀ r, τ (γ (x r)) = mvpolyPolyIdealDef_138 k (m (y r)) := fun r => (DFunLike.congr_fun matrix_linear_le_lem_2088 _).trans
    ((congrArg g (DFunLike.congr_fun hy r).symm).trans (DFunLike.congr_fun hm _).symm)
  have polynomial_rings_eq_lem_4406 : ∀ r, τ (γ' (x r)) = mvpolyPolyIdealDef_138 k (m' (y r)) := fun r => (matrix_linear_prop_lem_1706 _).symm.trans
    ((congrArg g' (DFunLike.congr_fun hy r).symm).trans (DFunLike.congr_fun hm' _).symm)
  have polynomial_rings_eq_lem_3516 := congrArg constantCoeff (inj_eq_lem_122 ((DFunLike.congr_fun hy _).trans ((z.ge (mem_span_singleton.2 (schemes_curves_dvd_lem_12 x q))).trans (map_zero _).symm)))
  refine schemes_curves_eq_lem_502 u.1 u.2.1 fun d => ?_
  have := RingHom.mem_ker.1 (t2.ge (mem_span_singleton.2 d))
  simp only [map_sum τ, map_mul τ, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, ← map_mul, ← map_sum, map_eq_zero_iff _ inj_eq_lem_122] at this
  replace this := congrArg constantCoeff this
  simp only [map_sum, map_mul, map_sub, map_one, map_zero, a1, a2] at this polynomial_rings_eq_lem_3516
  rw [this, zero_sub, neg_eq_zero] at polynomial_rings_eq_lem_3516
  exact one_ne_zero polynomial_rings_eq_lem_3516

variable {D : PolynomialRingsNs280} {𝒞 : D.LinearRecurrenceNs6} [Fact p.Prime] {e : ConvexMeasureNs1330 D 𝒞 p}
theorem core_arithmetic_eq_lem_19280 (w : IsNcardAbsExistsPred22) (h : MatrixLinearNs1720 p O) (m : (polynomial_rings_eq_lem_4420 p O).IsMaximal) (j : e.W →+* O) [IsDomain O] : CharZero (FractionRing O) :=
  charZero_of_injective_ringHom (f := (algebraMap O _).comp j) ((IsFractionRing.injective O _).comp
    (inj_ne_lem_6 (ideal_eq_lem_392 (core_arithmetic_eq_lem_20546 w e.toLoc).2.2.1 m.ne_top j) (core_arithmetic_eq_lem_20546 w e.toLoc).2.1 h.1))
def IsMatrixExistsPred212 : Prop := IsPrimePrimeExistsPred fun {D _ p _} e _ => IsWittSubspacePropPred38 e fun {M} a O _ j φ => ∀ (k : Type) [Field k] [IsAlgClosed k] (ρ : O →+* LaurentSeries k)
  N x G G' Γ₀, Function.Surjective ρ → ρ p = 0 → CoreArithmeticInjNs2 e a j x → MatrixLinearNs1276 ρ x → MatrixLinearNs1196 e a φ x G → IsUnit (artin_galois_exists_of_poly_lem e.H e.μ G) →
    coreArithmeticDef_382 p e.H e.μ ⊤ G' → IsUnit (artin_galois_exists_of_poly_lem e.H e.μ G') → MatrixLinearNs974 e N Γ₀ → ConvexMeasureCellNs6 φ G G' Γ₀ → ∃ a' ∈ e.𝒜 M, ∃ κ ∈ matrix_linear_exists_lem_1216 D p 3, ∃ x' g G₂, MatrixLinearNs1276 ρ x' ∧
      MatrixLinearNs34 e.H.L g ∧ ArtinGaloisNs2456 e N a a' κ j x x' (g * abelianHeightsDef_598 φ G Γ₀ N) ∧ MatrixLinearNs1196 e a' φ x' G₂ ∧ ConvexMeasureCellNs6 φ (G'.map (φ ^ N : O →+* O)) G₂ g
theorem PolynomialRingsStruct354 (w : IsNcardAbsExistsPred22) (sum_eq_lem_1098 : IsMvpolyPolyDetExistsPred6) (un : IsPolyValExistsPred2) (la : SeparableStruct) (fb : IsFinrankExistsPred178) (cm : IsSchemesCurvesEqPred224) (lw : IsSchemesCurvesExistsPred76) (lt : IsArtinGaloisExistsPred476) (core_arithmetic_ne_zero_lem_632 : IsCoreArithmeticIffPred100) (coreArithmeticDef_926 : IsCoreArithmeticExistsPred112) (complexAnalyticDef_140 : convexMeasureDef_56) (mvpolyPolyIdealDef_138 : IsInjMemPred2)
    (norm_abs_exists_lem_4 : IsSchemesCurvesExistsPred58) (polynomial_rings_eq_lem_3886 : LinIndepAbsStruct) (ch : IsDetExistsPred26) (polynomial_rings_iff_lem_218 : IsMatrixLinearExistsPred380) (tensor_liouville_eq_lem_620 : MatrixStruct62) (sp : IsPolyCoeffNatDegNeZeroPred8) : IsMatrixExistsPred212 :=
  schemes_curves_eq_lem_2998 (toE (toP fb)) <| schemes_curves_eq_lem_2998 (toE (toP cm)) <| schemes_curves_eq_lem_2998 (toE (toP lw)) <| schemes_curves_eq_lem_2998 (toE lt) <| schemes_curves_eq_lem_2998 (toE (toP core_arithmetic_ne_zero_lem_632)) <| schemes_curves_eq_lem_2998 ideal_prime_mem_lem_4 <| schemes_curves_eq_lem_2998 coreArithmeticDef_926 <| schemes_curves_eq_lem_2998 complexAnalyticDef_140 <|
    schemes_curves_eq_lem_2998 mvpolyPolyIdealDef_138 <| schemes_curves_eq_lem_2998 norm_abs_exists_lem_4 <| schemes_curves_eq_lem_2998 polynomial_rings_eq_lem_3886 <| schemes_curves_eq_lem_2998 ch <| schemes_curves_eq_lem_2998 polynomial_rings_iff_lem_218 <| schemes_curves_eq_lem_2998 tensor_liouville_eq_lem_620 <| schemes_curves_eq_lem_2998 sp <| abelianHeightsDef_230 fun D 𝒞 p _ e _ h3 _ sp _ tensor_liouville_eq_lem_620 _ polynomial_rings_iff_lem_218 _ ch _ polynomial_rings_eq_lem_3886 _ norm_abs_exists_lem_4 _ mvpolyPolyIdealDef_138 _ complexAnalyticDef_140 _ coreArithmeticDef_926
      _ tac_step_4 _ core_arithmetic_ne_zero_lem_632 _ lt _ lw _ cm _ fb M matrixDef_390 a m O _ j φ o k _ _ ρ N x G G' Γ s z P tensorLiouvilleDef_126 ⟨h_step_hyp_34280, la', F⟩ h wn h' sum_eq_lem_2258 c => by
  have o' := polynomial_rings_eq_lem_5796 o
  have up : ∀ (T : Type) [CommRing T] ψ (i : O →+* T) (g : CoreArithmeticNs1920 _ T), SchemesCurvesNs752 p φ ψ i → MatrixLinearNs34 e.H.L g → CoreArithmeticNs3786 p e.H ⊤ N (Γ.map i * g) := fun T _ ψ i g u q => by
    have := matrix_linear_prop_of_mvpoly_poly_lem_2 u.1 u.2.1
    have := core_arithmetic_eq_lem_19280 w u.1 u.2.1 (i.comp j)
    obtain ⟨r, r1, r2⟩ := sum_eq_lem_2258 (FractionRing T) ((algebraMap T _).comp i)
    exact witt_subspace_prop_lem_944 (tac_step_4 T u.1) (IsFractionRing.injective T _) (linear_recurrence_eq_lem_954 (polynomial_rings_exists_lem_10 (complexAnalyticDef_140 _ (fun n c => map_natCast (algebraMap T (FractionRing T)) n ▸
      (schemes_curves_eq_of_coprime_lem_2 u.1.2 c).map _) _ r r1)) (polynomial_rings_prop_lem_392 (polynomial_rings_exists_lem_10 q) _)).1 (by rw [Matrix.map_mul, ← smul_mul_assoc, ← r2]; rfl)
  obtain ⟨J, φ₀, I, T₀, _, h_eq_hyp_6376, i₀, z₀, l₀, nb, u₀, e1, e2⟩ := norm_abs_exists_lem_4 M matrixDef_390 a m O j φ x G (4 * N + 1) o' P ⟨h_step_hyp_34280, la', F⟩ h
  replace F := ((coreArithmeticDef_926 _ a m).2 _ la').2 _ l₀ O φ x G o.1 o.2.1 F
  have ok := ((coreArithmeticDef_926 _ a m).2 _ l₀).1
  obtain ⟨⟨val_exists_lem_42, -⟩, -, core_arithmetic_le_lem_3670, G₀, g1, g2⟩ := I.fr
  obtain ⟨⟨G₁, coreArithmeticDef_2204, -⟩, artin_galois_eq_lem_10278⟩ := fb _ _ _ I.ok.1 T₀ h_eq_hyp_6376 z₀ u₀.1 u₀.2.2.1
  have c1 := cm _ _ _ I.ok.1 T₀ _ _ _ _ _ _ _ ok (fun i => schemes_curves_eq_lem_1126 val_exists_lem_42.1 (core_arithmetic_le_lem_3670 _)) g1 (matrix_eq_lem_2564 val_exists_lem_42.1 g2) h_eq_hyp_6376 z₀ _ _ u₀.1 u₀.2.2.1 coreArithmeticDef_2204
    (e1 ▸ matrix_linear_eq_lem_7702 F u₀.2.2.2.1.symm)
  obtain ⟨⟨Z, u, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, matrix_linear_ne_zero_lem_334, rfl⟩, -⟩ := lw _ _ _ ok e.W rfl e.artinGaloisDef_1360 J (core_arithmetic_eq_lem_20546 w _) (w.2 p e.toLoc).2.2.2.1 _ I T₀ h_eq_hyp_6376 z₀ G₁ u₀.1 u₀.2.2.1 coreArithmeticDef_2204
  obtain ⟨n, ln, g₀, a₀, q⟩ := lt T₀ (z₀.comp J.j) h_eq_hyp_6376 N Z u _ _ u₀.self witt_subspace_eq_lem_336 core_arithmetic_exists_lem_182 matrix_linear_ne_zero_lem_334 ((det_abs_le_lem_6 i₀).symm ▸ h'.map i₀)
    ⟨⟨(artin_galois_eq_lem_10278 _ coreArithmeticDef_2204).1, schemes_curves_eq_lem_3692 wn i₀⟩, up T₀ h_eq_hyp_6376 i₀ _ u₀ (polynomial_rings_prop_lem_392 (linear_recurrence_eq_lem_872 (polynomial_rings_exists_lem_10 val_exists_lem_42)) z₀).1, matrix_eq_lem_252 c1 (matrix_eq_lem_2914 c u₀.2.2.2.1.symm)⟩
  rw [matrix_inj_eq_lem_24 c1, ← core_arithmetic_eq_lem_22916 u₀.2.2.2.1.symm, sum_iff_lem_76 (core_arithmetic_le_lem_1128 val_exists_lem_42.1)] at q
  have := u₀.2.1.isPrime
  obtain ⟨a₁, κ, V₁, π₁, y₁, g₁, S₁, Q, r1, r2⟩ := polynomial_rings_eq_lem_3886 N M matrixDef_390 a m J φ₀ I l₀ nb n ln ((polynomial_rings_eq_lem_4420 p T₀).comap z₀) inferInstance
    (PureShimura.SchemesCurvesNs588.matrix_linear_le_lem z₀ (Ideal.mem_span_singleton_self _))
  obtain ⟨T, _, ψ, i, z₁, u₁, matrix_linear_le_lem_238, -⟩ := un.1 p _ _ T₀ π₁ combinatorics_graph_prop_lem_2 V₁.pad ((sum_eq_lem_1098 p _ _ J (core_arithmetic_eq_lem_20546 w _)).1 _ _ S₁.2.2.1) h_eq_hyp_6376 z₀ Q u₀.self r1 r2
  have u' := u₀.comp u₁
  obtain ⟨ρ', f, t1, t2, matrix_linear_le_lem_2088, matrix_linear_lt_lem_352, matrix_linear_eq_lem_12402⟩ := polynomial_rings_exists_of_coeff_lem_2 la u' s (o.2.2.2.eq_of_le (RingHom.ker_ne_top ρ) ((Ideal.span_singleton_le_iff_mem _).2 z)).symm
  have matrix_linear_eq_lem_9940 : z₁.comp (π₁.comp I.x) = (i.comp i₀).comp x := by rw [← RingHom.comp_assoc, matrix_linear_le_lem_238, RingHom.comp_assoc, ← e1]; rfl
  obtain ⟨V, v, b, π, y, g, -, ⟨coreArithmeticDef_2492, h_mem_hyp_2852, hm, complex_analytic_eq_lem_432, S⟩, rfl, h_step_hyp_48574⟩ := ch N _ M matrixDef_390 a m J φ₀ I l₀ nb n a₁ κ V₁ π₁ y₁ g₁ S₁ T k ρ' z₁ u₁.1 t1 t2 fun r => by
    obtain ⟨d, hd⟩ := tensorLiouvilleDef_126 r
    rw [matrix_linear_eq_lem_9940, show ρ' ((i.comp i₀).comp x r) = f _ from (DFunLike.congr_fun matrix_linear_le_lem_2088 (x r)).trans (congrArg f hd.symm)]
    exact (matrix_linear_eq_lem_12402 _).2 (RingHom.isIntegralElem_map (f.comp (ArtinGaloisNs1838.mvpolyPolyIdealDef_138 k)))
  obtain ⟨f1, -, linear_recurrence_eq_lem_228, -⟩ := polynomial_rings_iff_lem_218 M matrixDef_390 a m b coreArithmeticDef_2492 N κ V _ _ _ S
  have matrix_linear_eq_lem_662 : v.comp V.j = (i.comp i₀).comp j := by rw [← hm.combinatoricsGraphDef_306, ← RingHom.comp_assoc π₁, matrix_linear_le_lem_238, RingHom.comp_assoc, ← e2]; rfl
  have a2 := linear_recurrence_eq_lem_954 (polynomial_rings_prop_lem_392 (polynomial_rings_exists_lem_10 complex_analytic_eq_lem_432) v) (linear_recurrence_eq_lem_872 (polynomial_rings_prop_lem_392 (polynomial_rings_exists_lem_10 a₀) i))
  have matrix_linear_eq_lem_8308 : (g * n.map V.j * I.e.map (π.comp π₁)).map v = g.map v * (g₀.map i)⁻¹ * (abelianHeightsDef_598 φ G Γ N).map (i.comp i₀) := by
    rw [polynomial_rings_eq_lem_3088, ← hm.combinatoricsGraphDef_306, ← RingHom.comp_assoc π₁, matrix_linear_le_lem_238, show Matrix.map _ (i.comp i₀) = ((abelianHeightsDef_598 φ G Γ N).map i₀).map i from rfl,
      ← nonsing_inv_mul_cancel_right _ (Matrix.map _ i₀) (det_eq_of_matrix_lem_126 (polynomial_rings_prop_lem_392 (polynomial_rings_exists_lem_10 val_exists_lem_42) z₀)), q, Matrix.map_mul, Matrix.map_mul, ← mul_assoc, ← mul_assoc,
      nonsing_inv_mul_cancel_right _ _ (det_eq_of_matrix_lem_126 (polynomial_rings_prop_lem_392 (polynomial_rings_exists_lem_10 a₀) i))]
    rfl
  have P₁ := ((mvpolyPolyIdealDef_138 _ N a m b coreArithmeticDef_2492 κ _ _ _ _ _).2 f1).1 T v
  replace linear_recurrence_eq_lem_228 := linear_recurrence_eq_lem_228 T ψ v
  rw [matrix_linear_eq_lem_8308, show v.comp ((π.comp π₁).comp I.x) = _ from matrix_linear_eq_lem_9940] at P₁ linear_recurrence_eq_lem_228
  rw [matrix_linear_eq_lem_662] at P₁
  generalize g.map v * (g₀.map i)⁻¹ = g' at a2 P₁ linear_recurrence_eq_lem_228
  generalize v.comp y = y' at P₁ linear_recurrence_eq_lem_228 h_step_hyp_48574
  generalize i.comp i₀ = ι at u' matrix_linear_le_lem_2088 P₁ linear_recurrence_eq_lem_228
  have mvpolyPolyAbsDef_78 := inj_ne_lem_6 (o'.IsAbsExistsPred10 u') o.1 u'.1.1
  have key : ∀ (T' : Type) [CommRing T'] χ (γ γ' : T →+* T'), SchemesCurvesNs752 p ψ χ γ → γ.comp ι = γ'.comp ι →
      γ.comp y' = γ'.comp y' ∧ g'.map γ = g'.map γ' := fun T' _ χ γ γ' d d' => by
    have d₁ := u'.comp d
    have A := ((mvpolyPolyIdealDef_138 _ N a m b coreArithmeticDef_2492 κ _ _ _ _ _).2 P₁).1 T' γ'
    have A₀ := ((mvpolyPolyIdealDef_138 _ N a m b coreArithmeticDef_2492 κ _ _ _ _ _).2 P₁).1 T' γ
    rw [Matrix.map_mul] at A₀
    have complexAnalyticDef_138 := det_eq_of_matrix_lem_126 (polynomial_rings_prop_lem_392 a2 γ)
    rw [← RingHom.comp_assoc j, ← RingHom.comp_assoc x, Matrix.map_mul, show (Matrix.map _ ι).map γ' = (abelianHeightsDef_598 φ G Γ N).map (γ'.comp ι) from rfl,
      ← d', ← nonsing_inv_mul_cancel_right _ (g'.map γ') complexAnalyticDef_138, mul_assoc] at A
    obtain ⟨_, r, r', d2, d3⟩ := (sp M matrixDef_390 b coreArithmeticDef_2492 T' ((γ.comp ι).comp j) d.1 _ (matrix_mem_lem_130 h_mem_hyp_2852 (coprime_exists_lem_14 h3 h_mem_hyp_2852))).2
    obtain ⟨core_arithmetic_le_lem_3474, combinatorics_graph_eq_lem_3330, -⟩ := d3 _ _ _ (tensor_liouville_eq_lem_620 M matrixDef_390 a m T' _ χ ⟨d.1, d.2.2.1, by
      rw [← RingHom.comp_assoc, d₁.2.2.2.1, RingHom.comp_assoc, o.2.2.1]; rfl, d.2.1⟩ N _ _ b coreArithmeticDef_2492 b coreArithmeticDef_2492 κ h_mem_hyp_2852 κ h_mem_hyp_2852 _ _ _ _
      ⟨_, l₀, matrix_linear_eq_lem_7702 F d₁.2.2.2.1.symm⟩ ((h.map (γ.comp ι)).imp fun _ u => u.trans (det_abs_le_lem_6 _).symm) (linear_recurrence_eq_lem_954 (polynomial_rings_prop_lem_392 a2 γ') (linear_recurrence_eq_lem_872 (polynomial_rings_prop_lem_392 a2 γ))).1.1
      A₀ A) (matrix_linear_eq_lem_3254 la d d' s t1 t2 matrix_linear_le_lem_2088 matrix_linear_lt_lem_352 matrix_linear_eq_lem_12402 h_step_hyp_48574 d2) (matrix_linear_prop_of_mvpoly_poly_lem_2 d.1 d.2.1).toNontrivial
    exact ⟨core_arithmetic_le_lem_3474, by rw [← nonsing_inv_mul_cancel_right _ (g'.map γ') complexAnalyticDef_138, combinatorics_graph_eq_lem_3330, one_mul]⟩
  obtain ⟨x', rfl⟩ := schemes_curves_eq_of_inj_lem_10 mvpolyPolyAbsDef_78 y' fun r => un.2 p O T φ ψ ι _ combinatorics_graph_prop_lem_2 o' u' fun T' _ χ γ γ' d _ d' => DFunLike.congr_fun (key T' χ γ γ' d d').1 r
  choose g₂ hg using fun r t => un.2 p O T φ ψ ι (g' r t) combinatorics_graph_prop_lem_2 o' u' fun T' _ χ γ γ' d _ d' => congrFun₂ (key T' χ γ γ' d d').2 r t
  obtain rfl : (of g₂).map ι = g' := Matrix.ext hg
  rw [← Matrix.map_mul] at P₁ linear_recurrence_eq_lem_228
  obtain ⟨⟨h_step_hyp_58242, lb⟩, coreArithmeticDef_352⟩ := coreArithmeticDef_926 _ b coreArithmeticDef_2492
  obtain ⟨⟨G₂, artin_galois_eq_lem_1364, -⟩, -⟩ := fb _ _ _ (coreArithmeticDef_352 _ lb).1 O φ x' o.1 o.2.1
  refine ⟨b, coreArithmeticDef_2492, κ, h_mem_hyp_2852, x', of g₂, G₂, fun r => abs_lt_of_mvpoly_poly_lem (fun r => ⟨r, rfl⟩) (RingHom.IsIntegralElem.of_map f.injective
    ((matrix_linear_eq_lem_12402 _).1 ((DFunLike.congr_fun matrix_linear_le_lem_2088 (x' r)) ▸ h_step_hyp_48574 r))), ⟨ideal_det_ne_lem o.1 o.2.2.2 u'.2.1.ne_top ι a2.1.1, fun r => Matrix.map_injective mvpolyPolyAbsDef_78 (by
      simp only [Matrix.map_mul, ← matrix_sum_eq_lem_132, ← linear_recurrence_eq_lem_50, a2.1.2])⟩, ((mvpolyPolyIdealDef_138 _ N a m b coreArithmeticDef_2492 κ O j x x' _).1 T ι).2.2 (o'.IsAbsExistsPred10 u') u'.1.1 P₁, ⟨_, lb, artin_galois_eq_lem_1364⟩, ?_⟩
  obtain ⟨-, ⟨-, ⟨Γ', d1⟩, -⟩, d2⟩ := (core_arithmetic_ne_zero_lem_632 O φ N G G' Γ o.1 ⟨⟨((fb _ _ _ ok O φ x o.1 o.2.1).2 G F).1, wn⟩,
    mul_one Γ ▸ up O φ (.id O) 1 o' (linear_recurrence_eq_lem_854 (Λ := ⊤)).1, c⟩).1
  have d3 : ConvexMeasureCellNs6 φ G G₂ (of g₂ * abelianHeightsDef_598 φ G Γ N) := Matrix.map_injective mvpolyPolyAbsDef_78 (Matrix.map_mul.trans ((linear_recurrence_eq_lem_228 _ _ u'.1 u'.2.2.1
    ⟨_, l₀, matrix_linear_eq_lem_7702 F u'.2.2.2.1.symm⟩ ⟨_, lb, matrix_linear_eq_lem_7702 artin_galois_eq_lem_1364 u'.2.2.2.1.symm⟩).trans ((congrArg (fun f : O →+* T => Matrix.map _ f * G.map ι)
      u'.2.2.2.1).trans (Matrix.map_mul (f := ι) (L := (of g₂ * abelianHeightsDef_598 φ G Γ N).map φ)).symm)))
  refine matrix_eq_lem_2352 (o.1.1.pow (2 * (2 * N))) ?_
  rw [← mul_one (G₂ * _), ← mul_one (Matrix.map _ φ * _), ← mul_smul_comm, ← mul_smul_comm, ← d1, ← mul_assoc, mul_assoc G₂, d3,
    Matrix.map_mul, mul_assoc _ _ G, ← d2]
  simp only [mul_assoc]

theorem schemes_curves_eq_lem_3268 : IsMatrixLinearEqPred1518 := abelianHeightsDef_230 fun _ _ _ _ e _ _ => e.val_fld_2590.val_fld_3854
theorem polynomial_rings_eq_lem_6198 : IsMatrixLinearEqPred2020 := abelianHeightsDef_230 fun _ _ _ _ e _ _ => e.val_fld_2590.val_fld_712
theorem IsSuppAbsLePred (w : IsNcardAbsExistsPred22) (mvpolyPolyIdealDef_138 : IsInjMemPred2) (hc : IsMatrixLinearExistsPred500) (ex : IsMatrixExistsPred212) (tensor_liouville_eq_lem_620 : MatrixStruct62) (polynomial_rings_eq_lem_4466 : IsPolynomialRingsMemPred26) : IsSubmoduleAbsExistsPred60 :=
  schemes_curves_eq_lem_2998 mvpolyPolyIdealDef_138 <| schemes_curves_eq_lem_2998 hc <| schemes_curves_eq_lem_2998 ex <| schemes_curves_eq_lem_2998 tensor_liouville_eq_lem_620 <| schemes_curves_eq_lem_2998 polynomial_rings_eq_lem_4466 <| abelianHeightsDef_230 fun D 𝒞 p _ e _ _ _ polynomial_rings_eq_lem_4466 _ tensor_liouville_eq_lem_620 _ ex _ hc _ mvpolyPolyIdealDef_138 => ⟨ex, tensor_liouville_eq_lem_620, polynomial_rings_eq_lem_4466,
    fun M matrixDef_390 a m O _ j φ o N a' m' κ x x' Γ h => by
      have := matrix_linear_prop_of_mvpoly_poly_lem_2 o.1 o.2.2.2
      have := core_arithmetic_eq_lem_19280 w o.1 o.2.2.2 j
      obtain ⟨h1, h2, -⟩ := (hc M matrixDef_390 a m a' m' N κ).2 (FractionRing O) _ _ _ _ (((mvpolyPolyIdealDef_138 _ N a m a' m' κ O j x x' Γ).1 _ (algebraMap O _)).1 h)
      have k : ∀ u, IsAlgebraic ((algebraMap O (FractionRing O)).comp x).range (algebraMap O (FractionRing O) u) →
          IsAlgebraic ↥(x.range ⊔ j.range) u := fun u q =>
        (q.of_ringHom_of_comp_eq ((algebraMap O _).restrict x.range _ (by rintro _ ⟨r, rfl⟩; exact ⟨r, rfl⟩)) (algebraMap O _)
          (by rintro ⟨_, r, rfl⟩; exact ⟨⟨_, r, rfl⟩, rfl⟩) (IsFractionRing.injective O _) rfl).ringHom_of_comp_eq
          (Subring.inclusion le_sup_left) (RingHom.id O) (Subring.inclusion_injective _) rfl
      exact ⟨fun i => k _ (h1 i), fun i i' => k _ (h2 i i')⟩,
    fun M matrixDef_390 a m a' m' N κ ξ val_fld_48 Γ => ((hc M matrixDef_390 a m a' m' N κ).1 ξ val_fld_48 Γ).1⟩

end PureShimura.ArtinGaloisNs1838
