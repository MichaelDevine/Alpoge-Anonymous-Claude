import Proofs.SchemesCurves.CoreArithmeticNs100ConvexMeasureMem

set_option autoImplicit false
noncomputable section
namespace PureShimura.PolynomialRingsNs526.CoreArithmeticNs100
open Matrix MvPolynomial NumberField PureShimura.CoreArithmeticNs3762 ArtinGaloisNs530 IsLocalRing
open Subring (inclusion)
open MatrixLinearNs2048 (MatrixLinearNs62 ArtinGaloisNs2926)
variable {D : PolynomialRingsNs280} {C : D.LinearRecurrenceNs6} {s : WittSubspaceNs8} {K : CoreArithmeticNs2402} {W : ArtinGaloisNs530 D C s K} {l N : ℕ} {H : PolynomialRingsNs1684.ArtinGaloisNs1828 s.N l} {p : ℕ} [hp : Fact p.Prime] {v : CoreArithmeticNs226 p}
  {M M' d : ℕ} {R R' : Type} [CommRing R] [CommRing R'] {δ : W.ArtinGaloisNs2300 v M R} {δ' : W.ArtinGaloisNs2300 v M' R'} {a : ComplexAnalyticNs64 v C s M} {b : ComplexAnalyticNs64 v C s M'}
  {ι : R →+* a.R} {ι' : R' →+* b.R} {y : IsPolynomialRingsEqPred490 D.n ℝ} {α : CoreArithmeticNs1920 D.n ℚ} {j : Fin W.n} {i : Fin (C.r 3)} {E : Matrix (Fin s.N) (Fin D.n) ℂ}

theorem polynomial_rings_eq_lem_3212 (tendsto_eq_lem_400 : IsMatrixLinearEqPred1916) (P : W.PolynomialRingsNs172 N v) (h : ConvexMeasureNs74 a δ ι) : ∃ x y E, a.ArtinGaloisNs2186 x y E :=
  let ⟨_, y, t⟩ := δ.pt; let ⟨x, _, E, u⟩ := on tendsto_eq_lem_400 P h t; ⟨x, y, E, u⟩
theorem finrank_submodule_le_lem_2 (A : W.SchemesCurvesNs726 H N) (h : ConvexMeasureNs74 a δ ι) {x} (t : a.ArtinGaloisNs2186 x y E) : ∃ k ∈ MatrixLinearNs1452.G H ⊤ (⊤ : Subring ℂ), E = k * W.E₀ := by
  obtain ⟨u, rfl⟩ := (h.on _ _ _).1 t
  exact ((A.fr δ.j y _ (ArtinGaloisNs1088.tensor_liouville_le_lem_2 u δ.primeDef_224.le)).2.1 _ (MatrixLinearNs2048.artin_galois_prop_of_mvpoly_poly_lem_202 δ.iso (polynomialRingsDef_562 v (x.comp ι)))).2
theorem ideal_prime_eq_zero_lem (A : W.SchemesCurvesNs726 H N) (P : W.PolynomialRingsNs172 N v) (polynomial_rings_eq_lem_4160 : IsMatrixLinearIffPred150) (core_arithmetic_eq_lem_1822 : IsPrimeExistsPred118) (matrix_linear_mem_lem_1994 : IsSchemesCurvesExistsPred64) (h : ConvexMeasureNs74 a δ ι) : ∃ c ∈ W.IsAbsExistsPred2 v 3, ∃ j : c.R ≃+* a.R,
    ∀ M' (δ' : W.ArtinGaloisNs2300 v M' R) b ι' (e : a.R →+* ComplexAnalyticNs64.R b), ConvexMeasureNs74 b δ' ι' → δ'.CoreArithmeticNs3798 δ (.id R) → e.comp ι = ι' → CombinatoricsGraphNs772 b c (e.comp j.toRingHom) := by
  obtain ⟨δ₃, ⟨e, g, u⟩, -, k⟩ := (polynomial_rings_eq_lem_4160 _ _ _ _ W _ H _ A p v P M R δ).1
  obtain ⟨c, j, h₃⟩ := core_arithmetic_eq_lem_1822 _ _ _ _ W _ H _ A p v P 3 R δ₃ _ ι h.cp
  refine ⟨c, convex_measure_mem_lem_12 h₃, j.symm, ?_⟩
  rintro M' δ' b _ η h' ⟨e', g', u'⟩ rfl
  refine statement_type_bridge A P matrix_linear_mem_lem_1994 h' h₃ (h_eq_hyp_66 := .id R) ⟨e.trans e', g.trans g', fun r => (u r).trans (u' _)⟩ (fun x y t => (k _ y).2 fun r => ?_)
    (RingHom.ext fun r => congrArg η (j.symm_apply_apply _))
  exact (congrArg (fun z => W.PolynomialRingsNs1928 y r (x z : ℂ)) (u' r)).mpr (t ⟨r.1, _⟩)

theorem coreArithmeticDef_42 (tendsto_eq_lem_400 : IsMatrixLinearEqPred1916) (polynomial_rings_eq_lem_6840 : IsPolynomialRingsEqPred212) (pt : ArtinGaloisNs26) (schemes_curves_eq_lem_220 : IsSchemesCurvesLePred34) (polynomial_rings_eq_lem_4160 : IsMatrixLinearIffPred150) (core_arithmetic_eq_lem_1822 : IsPrimeExistsPred118) (matrix_linear_mem_lem_1994 : IsSchemesCurvesExistsPred64) : SchemesCurvesNs34 := by
  intro D C s K W l H N A p hp v P 𝒢 _
  have T := polynomial_rings_eq_lem_4160 _ _ _ _ W _ H _ A p v P
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro a ⟨R, _, δ, ι, h⟩ x
    exact (((T 3 R δ).2.1 (x.comp ι)).1 rfl).imp fun _ => schemes_curves_exists_lem_282 h
  · rintro M a ⟨R, _, δ, ι, h⟩
    haveI := δ.matrixLinearDef_1292.2.2
    exact ⟨(RingEquiv.ofBijective _ ((tendsto_eq_lem_400 p _ R _ hp.out δ.matrixLinearDef_1292).2 _ ι h.cp).2.2.1).symm.toMulEquiv.isDomain _, polynomial_rings_eq_lem_3212 tendsto_eq_lem_400 P h⟩
  · rintro M a ⟨R, _, δ, ι, h⟩
    obtain ⟨c, m, j, k⟩ := ideal_prime_eq_zero_lem A P polynomial_rings_eq_lem_4160 core_arithmetic_eq_lem_1822 matrix_linear_mem_lem_1994 h
    exact ⟨δ.primeDef_224.val_lt_lem_294.1.2.imp fun M' e => ⟨e, δ.core_arithmetic_eq_of_prime_lem_4.coprime_dvd_left ⟨3, e.trans (mul_comm _ _)⟩⟩, c, m, j,
      k M δ a ι (.id _) h ⟨rfl, rfl, fun _ => rfl⟩ rfl⟩
  · rintro σ σ' M y₀ h_step_hyp_62838 u₀ f e m₀ a ⟨R, _, δ, ι, h⟩
    obtain ⟨δ', matrix_linear_le_lem_2338, k'⟩ := (T M R δ).2.2.1 σ _ _ _ (supp_coeff_eq_lem_16 f e) m₀
    obtain ⟨b, j', h'⟩ := core_arithmetic_eq_lem_1822 _ _ _ _ W _ H _ A p v P M R δ' _ ι h.cp
    obtain ⟨c, m, j, k⟩ := ideal_prime_eq_zero_lem A P polynomial_rings_eq_lem_4160 core_arithmetic_eq_lem_1822 matrix_linear_mem_lem_1994 h'
    exact ⟨b, convex_measure_mem_lem_12 h', j'.symm, ⟨c, m, j, k M δ' b _ (.id _) h' ⟨rfl, rfl, fun _ => rfl⟩ rfl,
      k M δ a ι j'.symm.toRingHom h matrix_linear_le_lem_2338 (RingHom.ext fun r => j'.symm_apply_apply _)⟩, fun x y E y' u t m c => schemes_curves_exists_lem_282 h'
        (k' _ _ y y' u (matrix_linear_exists_lem_586 h t) (fun r => (e _).trans (congrArg (fun z => σ (x z)) (j'.symm_apply_apply _))) m c)⟩
  · rintro M M' a ⟨R, _, δ, ι, h⟩ b ⟨R', _, δ', ι', h'⟩ x y E x' y' E' t t'
    obtain ⟨k, m, rfl⟩ := finrank_submodule_le_lem_2 A h t
    obtain ⟨k', m', rfl⟩ := finrank_submodule_le_lem_2 A h' t'
    obtain ⟨g, u, e⟩ := polynomial_rings_mem_lem_516 m
    exact ⟨_, mul_mem m' u, by rw [← Matrix.mul_assoc, mul_assoc, mul_eq_one_comm.1 e, mul_one]⟩
  · rintro σ σ' f e a ⟨R, _, δ, ι, h⟩ b ⟨R', _, δ', ι', h'⟩ d α β x x₁ y y' u u₁ E E₁ E' E₁' k hk t t₁ m m₁ abs_exists_lem_148 r r₁ w
    have c : ∀ {T : Type} [CommRing T] (g : CoreArithmeticNs1920 s.N T) (z : T →+* v.V), g.map (polynomialRingsDef_562 v (σ'.comp z)) = (g.map (polynomialRingsDef_562 v z)).map σ :=
      fun g z => Matrix.ext fun _ _ => e _
    rw [((h.on _ _ _).1 t).2, ((h'.on _ _ _).1 t₁).2] at w
    rw [((h.on _ _ _).1 r).2, ((h'.on _ _ _).1 r₁).2, RingHom.comp_assoc ι, RingHom.comp_assoc ι', c, c]
    exact (schemes_curves_eq_lem_220 _ _ _ _ W _ H _ A δ.j δ'.j σ d α β y y' u u₁ (polynomial_rings_exists_lem A.fin.1 hp.out.ne_zero P.pr.2.2.1 P.pr.2.2.2 (supp_coeff_eq_lem_16 f e)) hk m m₁ abs_exists_lem_148).2.2.2 _ _ k
      (δ.primeDef_224.le.trans (matrix_linear_exists_lem_586 h t).le) (δ'.primeDef_224.le.trans (matrix_linear_exists_lem_586 h' t₁).le) w
  · rintro M a ⟨R, _, δ, ι, h⟩ c ⟨R', _, δ', ι', h'⟩ η g x y E o t
    have matrix_linear_eventually_lem_124 : ∀ x y, (∃ E, c.ArtinGaloisNs2186 x y E) → δ.ArtinGaloisNs1958 ((x.comp η).comp ι) y := fun x y ⟨E, u⟩ => by
      obtain ⟨_, _, -, w, -⟩ := o.2.2.2 x y E u
      exact matrix_linear_exists_lem_586 h (matrix_linear_ne_zero_lem_240 y ▸ w)
    obtain ⟨x₀, y₀, E₀, t₀⟩ := polynomial_rings_eq_lem_3212 tendsto_eq_lem_400 P h'
    obtain ⟨σ, supp_coeff_eq_lem_16, e⟩ := (polynomial_rings_eq_lem_6840 p v.V _ R' _ hp.out v.lt P.pr.2.2.1 δ'.matrixLinearDef_1292 (x.comp ι')).2 _ ι' x₀ x h'.cp
    have k : ∀ (S : Subring W.F) (μ : S →+* c.R) (b : S) (q : AlgebraicNumbers), b.1 = algebraMap _ _ q → W.ArtinGaloisNs1088 y₀ ((polynomialRingsDef_562 v x₀).comp μ) →
        (x (μ b) : ℂ) = σ q := fun S μ b q hb u => (e _ (schemes_curves_eq_lem_1408 hb μ)).trans (congrArg σ ((u b).matrix_linear_eq_of_mvpoly_poly_lem_8 (hb ▸ A.polynomial_rings_iff_lem_382 u.convex_measure_mem_lem_12 q)))
    have t := matrix_linear_exists_lem_586 h t
    obtain ⟨y₁, h_step_hyp_13088, u, mk, cg⟩ := (δ.primeDef_224.convex_measure_eq_lem_4656 σ).1 fun q m => (k _ ((η.comp ι).comp δ.lam) ⟨_, m⟩ q rfl (matrix_linear_eventually_lem_124 _ _ ⟨_, t₀⟩)).symm.trans
      ((t ⟨_, m⟩).matrix_linear_eq_of_mvpoly_poly_lem_8 (A.polynomial_rings_iff_lem_382 t.convex_measure_mem_lem_12 q))
    have pt := fun j => (pt _ _ _ _ W _ H _ A j).2.2 v.V M
    obtain ⟨y', t'⟩ := (pt _ _ ((polynomialRingsDef_562 v (x.comp ι')).comp δ'.lam) δ'.primeDef_224).1 fun b q hb =>
      have := (δ'.primeDef_224.convex_measure_eq_lem_4656 σ).2 (.inr supp_coeff_eq_lem_16) _ b.2 _ _ _ q mk cg (hb ▸ A.polynomial_rings_iff_lem_382 (C.wf _ _ _ _ mk).1 q)
      (k _ (ι'.comp δ'.lam) b q hb (matrix_linear_exists_lem_586 h' t₀)).trans (this.matrix_linear_eq_of_mvpoly_poly_lem_8 (hb ▸ A.polynomial_rings_iff_lem_382 this.1 q))
    exact schemes_curves_exists_lem_282 h' (((pt _ _ _ δ'.primeDef_224).2 _ _ t').2 (((pt _ _ _ δ.primeDef_224).2 _ _ (matrix_linear_eventually_lem_124 x y' (schemes_curves_exists_lem_282 h' t'))).1 t))

end PureShimura.PolynomialRingsNs526.CoreArithmeticNs100
