import Proofs.PolynomialRings.PolynomialRingsNs606NormNeZero
import Proofs.MatrixLinear.PolynomialRingsNs1828FinrankLe62
import Proofs.ArtinGalois.ConvexMeasureSitesNsMatrixLinearNs332
import Proofs.CombinatoricsGraph.PSumEq18
import Proofs.MatrixLinear.PureShimuraCoreArithmeticEq

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura.PolynomialRingsNs606.PolynomialRingsNs1828
open MvPolynomial hiding funext
open Matrix Complex PureShimura.Z.ConvexMeasureSitesNs PureShimura.MatrixLinearNs826.K
open PureShimura.L (artinGaloisDef_1108 matrix_eq_lem_940 matrix_linear_eq_lem_10916 submodule_eq_lem_448 card_abs_eq_lem_4 matrix_eq_lem_2850)
open PureShimura.MatrixLinearNs806 (core_arithmetic_le_lem_6248 matrix_linear_eq_lem_4446 matrix_dvd_lem_12 artin_galois_eq_lem_6518 matrix_norm_iff_of_prime_lem)
open PureShimura.CombinatoricsGraphNs1064 (IsDiffAbsExistsPred CoreArithmeticNs1730)
open PureShimura.CombinatoricsGraphNs1064.P (CoreArithmeticNs3660 core_arithmetic_eq_lem_24950 core_arithmetic_eq_lem_248)
open PureShimura.ComplexAnalyticNs6 (ComplexAnalyticNs30)
open PureShimura.MatrixLinearNs826 (idealIdealDef)
open MatrixLinearNs2372.F (polynomial_rings_iff_lem_218 linear_recurrence_le_lem)
variable {D : PolynomialRingsNs280} {Γ Γ' : Subgroup (matrixLinearDef_768 D.n)} {M N k j : ℕ} {f : IsPolynomialRingsEqPred490 D.n ℝ → ℂ} {g g' : CoreArithmeticNs1920 D.n ℝ} {β γ δ : matrixLinearDef_768 D.n}
  {x y : IsPolynomialRingsEqPred490 D.n ℝ} {U : MatrixLinearNs1520 D.n} {B : Set (IsPolynomialRingsEqPred490 D.n ℝ)}

theorem matrixLinearDef_1292 (D : PolynomialRingsNs280) (Γ : Subgroup (matrixLinearDef_768 D.n)) : PolynomialRingsNs712 (norm_ne_zero_of_deriv_inj_lem D Γ) :=
  ⟨fun c => ⟨(CoreArithmeticNs3660 D).algebraMap_mem c, fun _ _ _ _ => by rw [pow_zero, one_mul]⟩,
    fun k => ⟨(CoreArithmeticNs3660 D).zero_mem, fun _ _ _ _ => (mul_zero _).symm⟩,
    fun k f a g b => ⟨(CoreArithmeticNs3660 D).add_mem a.1 b.1, fun γ c y m => by rw [Pi.add_apply, Pi.add_apply, a.2 γ c y m, b.2 γ c y m, mul_add]⟩,
    fun j k f a g b => ⟨(CoreArithmeticNs3660 D).mul_mem a.1 b.1, fun γ c y m => by
      rw [Pi.mul_apply, Pi.mul_apply, a.2 γ c y m, b.2 γ c y m]; ring⟩⟩
theorem polynomial_rings_exists_lem_530 (h : Γ ≤ Γ') : norm_ne_zero_of_deriv_inj_lem D Γ' k ⊆ norm_ne_zero_of_deriv_inj_lem D Γ k := fun f a => ⟨a.1, fun γ c => a.2 γ (h c)⟩
theorem polynomial_rings_exists_lem_170 {κ : Type} [Fintype κ] {θ : IsPolynomialRingsEqPred490 D.n ℝ → κ → ℂ} {𝒯} (h : D.Base M θ 𝒯) : ∃ k₀, MvpolyPolyStruct204 D.X θ 𝒯 (norm_ne_zero_of_deriv_inj_lem D (D.core_arithmetic_eq_of_matrix_lem_476 M)) k₀ :=
  h.full.imp fun k a => ⟨matrixLinearDef_1292 _ _, ⟨h.model, a.1, fun i => by
    have := (a.2 1 fun y => θ y i).2 ⟨_, isHomogeneous_X ℂ i, fun y _ => (eval_X _).symm⟩
    rw [mul_one] at this
    exact this⟩, fun j f b => (a.2 j f).1 b⟩
theorem matrix_linear_exists_lem_1158 (h : D.IsMvpolyPolyEqZeroPred22 B) (n : B.Nonempty) : MatrixLinearNs1920 (norm_ne_zero_of_deriv_inj_lem D Γ) B := ⟨n, fun _ _ f a g b => h f g a.1.1 b.1.1⟩
theorem artin_galois_mem_lem_1248 (h : y ∈ B) : y ∈ abelian_heights_le_lem_94 Γ B := ⟨1, one_mem _, y, h, (core_arithmetic_eq_lem_248 y).symm⟩
theorem polynomial_rings_eq_zero_lem_156 (h : y ∈ D.X) : y ∈ D.submoduleAbsDef U y := ⟨h, by rw [sub_self]; exact zero_mem _⟩
theorem polynomial_rings_eq_zero_lem_46 (h : f ∈ norm_ne_zero_of_deriv_inj_lem D Γ k) (b : B ⊆ D.X) (z : ∀ y ∈ B, f y = 0) : ∀ y ∈ abelian_heights_le_lem_94 Γ B, f y = 0 := by
  rintro _ ⟨γ, a, y, m, rfl⟩
  rw [h.2 γ a y (b m), z y m, mul_zero]
theorem val_le_lem_266 (h : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M) : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 1 := core_arithmetic_le_lem_6248 (one_dvd M) h
theorem polynomial_rings_mem_lem_108 (b : β ∈ D.core_arithmetic_eq_of_matrix_lem_476 N) (h : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M) : β * γ * β⁻¹ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M :=
  (core_arithmetic_iff_lem_334 (mul_mem (val_le_lem_266 b) (val_le_lem_266 h)) (val_le_lem_266 b)).2 (by simpa only [mul_one, Units.val_mul] using matrix_dvd_lem_12 (artin_galois_eq_lem_6518 (A := β.1)) (core_arithmetic_mem_lem_1012 h))
theorem polynomial_rings_exists_lem_340 (h : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3) (h' : δ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3) (m : y ∈ D.X) (e : arithmeticAction γ y = arithmeticAction δ y) : γ = δ :=
  inv_mul_eq_one.1 (congrArg Subtype.val (CombinatoricsGraphNs1064.P.ncard_supp_eq_zero_of_lin_indep_lem card_abs_eq_lem_4 dvd_rfl m ⟨γ⁻¹ * δ, mul_mem (inv_mem h) h'⟩
    (by rw [core_arithmetic_eq_lem_24950, ← e, matrix_linear_eq_lem_4446])))
theorem artin_galois_prop_lem_1718 (M0 : 0 < M) (h : D.core_arithmetic_eq_of_matrix_lem_476 M ≤ Γ) (h' : Γ' ≤ D.core_arithmetic_eq_of_matrix_lem_476 N) : ∃ (Q : Type) (_ : Fintype Q) (r : Q → matrixLinearDef_768 D.n),
    (∀ q, r q ∈ Γ') ∧ (∀ γ ∈ Γ', ∃ q, γ * (r q)⁻¹ ∈ Γ) ∧ ∀ q q', r q * (r q')⁻¹ ∈ Γ → q = q' := by
  haveI : NeZero M := ⟨M0.ne'⟩
  have k : ∀ q q' : Γ' ⧸ Γ.subgroupOf Γ', q.out.1⁻¹ * q'.out.1⁻¹⁻¹ ∈ Γ → q = q' := fun q q' a => by
    rw [inv_inv] at a
    exact q.out_eq'.symm.trans ((QuotientGroup.eq.2 (Subgroup.mem_subgroupOf.2 a)).trans q'.out_eq')
  haveI := Finite.of_injective (fun q : Γ' ⧸ Γ.subgroupOf Γ' => (q.out.1⁻¹).1.map (Int.castRingHom (ZMod M))) fun q q' e =>
    k q q' (h ((core_arithmetic_iff_lem_334 (h' (inv_mem q.out.2)) (h' (inv_mem q'.out.2))).2 (matrix_norm_iff_of_prime_lem.2 e)))
  refine ⟨_, Fintype.ofFinite _, fun q => q.out.1⁻¹, fun q => inv_mem q.out.2, fun γ c =>
    ⟨QuotientGroup.mk (⟨γ, c⟩⁻¹ : Γ'), ?_⟩, k⟩
  have := Subgroup.mem_subgroupOf.1 (QuotientGroup.eq.1
    (QuotientGroup.out_eq' (QuotientGroup.mk (⟨γ, c⟩⁻¹ : Γ') : Γ' ⧸ Γ.subgroupOf Γ')).symm)
  rw [inv_inv] at this ⊢
  exact this
theorem polynomial_rings_exists_lem_822 (poly_prop_of_coeff_lem_4 : IsConvexMeasureEqPred2) (al : ArtinGaloisStruct436) (M0 : 0 < M) (LinearRecurrenceNs110 : 3 ∣ M) (h : D.ArtinGaloisNs1668 U x) (m : y ∈ D.X) (n : y ∉ abelian_heights_le_lem_94 (D.core_arithmetic_eq_of_matrix_lem_476 M) (D.submoduleAbsDef U x)) :
    ∃ j, ∃ f ∈ norm_ne_zero_of_deriv_inj_lem D (D.core_arithmetic_eq_of_matrix_lem_476 M) j, (∀ z ∈ abelian_heights_le_lem_94 (D.core_arithmetic_eq_of_matrix_lem_476 M) (D.submoduleAbsDef U x), f z = 0) ∧ f y ≠ 0 := by
  obtain ⟨r, θ, 𝒯, b⟩ := poly_prop_of_coeff_lem_4 D M M0 LinearRecurrenceNs110
  obtain ⟨K, G⟩ := polynomial_rings_exists_lem_170 b
  obtain ⟨_, ⟨d, P, p, -, rfl⟩, a⟩ := (closed_iff_lem.1 (al D M _ θ 𝒯 M0 LinearRecurrenceNs110 b U x h).1.1).2 y m n
  exact ⟨_, _, witt_subspace_eq_of_mvpoly_poly_lem G.matrixLinearDef_1292 G.finrankDef_12.2.2 p, a⟩
theorem absDef_436 (b : β ∈ D.core_arithmetic_eq_of_matrix_lem_476 N) (h : D.ArtinGaloisNs1668 U x) : ∃ U', D.ArtinGaloisNs1668 U' (arithmeticAction β x) ∧ arithmeticAction β '' D.submoduleAbsDef U x = D.submoduleAbsDef U' (arithmeticAction β x) := by
  have := L.matrix_linear_eq_lem_10740 D D _ U x (core_arithmetic_mem_lem_410 b) h
  rw [show submoduleMatrixMatrixDef_2 (submoduleDef_162 β) *ᵥ x = arithmeticAction β x from core_arithmetic_mem_lem_614 β x, WittSubspaceNs26.matrix_linear_eq_lem_8040] at this
  exact ⟨_, this.1, this.2.1⟩

theorem polynomial_rings_eq_of_mvpoly_poly_lem_692 (poly_prop_of_coeff_lem_4 : IsConvexMeasureEqPred2) (al : ArtinGaloisStruct436) (linear_recurrence_eq_lem_486 : MatrixLinearNs2372.F.CoreArithmeticNs124) (linear_recurrence_eq_lem_500 : MatrixLinearNs2372.F.CoreArithmeticNs234) (tensorKronecker : MatrixLinearNs2372.F.ArtinGaloisStruct496) (core_arithmetic_le_lem_6338 : F.MatrixLinearNs992) : ComplexAnalyticStruct := by
  intro D M w r z Δ U x E h
  obtain ⟨-, M0, LinearRecurrenceNs110, polynomial_rings_lt_lem_158, -⟩ := E.pos
  obtain ⟨_, θ, 𝒯, b⟩ := poly_prop_of_coeff_lem_4 D M M0 LinearRecurrenceNs110
  obtain ⟨K, G⟩ := polynomial_rings_exists_lem_170 b
  obtain ⟨s, d⟩ := al D M _ θ 𝒯 M0 LinearRecurrenceNs110 b U x h
  obtain ⟨c₀, n⟩ := Function.ne_iff.1 (b.model.ne x h.1)
  have h_mem_hyp_2718 : x ∈ D.submoduleAbsDef U x := polynomial_rings_eq_zero_lem_156 h.1
  obtain ⟨J, matrix_eq_zero_lem_168⟩ := ((linear_recurrence_eq_lem_486 _ _ (((linear_recurrence_eq_lem_500 _ _ _ θ 𝒯 b.model).2 c₀).1 _ s ⟨x, artin_galois_mem_lem_1248 h_mem_hyp_2718, n⟩).1).1 _).1
    (d.symm.trans ((tensorKronecker _ _ _ θ 𝒯 b.model).2 _ c₀ s ⟨x, artin_galois_mem_lem_1248 h_mem_hyp_2718, n⟩)).le
  have ir := (core_arithmetic_le_lem_6338 D U x h).2.2.2.2.2.2.2.1
  have mvpoly_poly_eq_lem_126 : D.submoduleAbsDef U x ⊆ D.X := fun _ a => a.1
  generalize D.submoduleAbsDef U x = B at *
  generalize D.finrankDef_12 U x = e at *
  obtain ⟨ε, hε⟩ : ∃ ε : IsPolynomialRingsEqPred490 D.n ℝ → CoreArithmeticNs3660 D →ₐ[ℂ] ℂ, ∀ y f, ε y f = f.1 y :=
    ⟨fun y => (Pi.evalAlgHom ℂ (fun _ => ℂ) y).comp (CoreArithmeticNs3660 D).val, fun _ _ => rfl⟩
  have pr : (⨅ y ∈ B, RingHom.ker (ε y)).IsPrime := ⟨(Ideal.ne_top_iff_one _).2 fun a => one_ne_zero
    ((map_one _).symm.trans (Ideal.mem_iInf.1 (Ideal.mem_iInf.1 a x) h_mem_hyp_2718)), fun {f g} a => by
      simp only [Ideal.mem_iInf, RingHom.mem_ker, hε] at a ⊢
      exact ir _ _ f.2.1 g.2.1 a⟩
  obtain ⟨R, _, _, _, π, hπ⟩ : ∃ (R : Type) (_ : CommRing R) (_ : IsDomain R) (_ : Algebra ℂ R) (π : CoreArithmeticNs3660 D →ₐ[ℂ] R),
      ∀ f, π f = 0 ↔ ∀ y ∈ B, ε y f = 0 := ⟨_, _, Ideal.Quotient.isDomain _, _, Ideal.Quotient.mkₐ ℂ (⨅ y ∈ B, RingHom.ker (ε y)),
        fun f => Ideal.Quotient.eq_zero_iff_mem.trans (by simp only [Ideal.mem_iInf, RingHom.mem_ker])⟩
  have e1 : ∀ {σ : Type} (u : σ → CoreArithmeticNs3660 D) y P, ε y (aeval u P) = eval (fun i => (u i).1 y) P := fun u y P =>
    (comp_aeval_apply u (ε y) P).trans (congrArg (aeval · P) (funext fun i => hε y _))
  have e2 : ∀ {σ : Type} (u : σ → CoreArithmeticNs3660 D) P, aeval (π ∘ u) P = π (aeval u P) := fun u P => (comp_aeval_apply u π P).symm
  obtain ⟨I, hI⟩ := mvpoly_poly_eq_zero_lem_90 (π ∘ fun i => ⟨_, (E.polynomial_rings_iff_lem_218 i).1⟩) (π ∘ fun i : Fin (e + 1) => ⟨_, b.artin_galois_prop_lem_1672 (Fin.cons (α := fun _ => _) c₀ J i)⟩)
    polynomial_rings_lt_lem_158 G.finrankDef_12.2.1 (fun m P p a => by
      simp only [e2, hπ, e1] at a
      have q : ∀ u : Fin (e + 1) → ℂ, u 0 ≠ 0 → eval (fun i => u (Fin.succ i) / u 0) (aeval (Fin.cons 1 MvPolynomial.X) P :
          MvPolynomial (Fin e) ℂ) = (u 0)⁻¹ ^ m * eval u P := fun u n =>
        (comp_aeval_apply _ (aeval _) P).trans ((congrArg (aeval · P) (funext (Fin.cases
          ((map_one _).trans (inv_mul_cancel₀ n).symm) fun i => (aeval_X _ i).trans (div_eq_inv_mul _ _)))).trans (matrix_linear_eq_of_mvpoly_poly_lem_4 p _ u))
      have z := matrix_eq_zero_lem_168 (aeval (Fin.cons 1 MvPolynomial.X) P) (by
        rintro _ ⟨y, ⟨m, n⟩, rfl⟩
        exact (eval_rename _ _ _).trans ((q (fun i => θ y (Fin.cons (α := fun _ => _) c₀ J i)) n).trans (mul_eq_zero_of_right _
          (polynomial_rings_eq_zero_lem_46 (witt_subspace_eq_of_mvpoly_poly_lem G.matrixLinearDef_1292 (fun i => G.finrankDef_12.2.2 (Fin.cons (α := fun _ => _) c₀ J i)) p) mvpoly_poly_eq_lem_126 a y m))))
      refine (mul_eq_zero.1 (MvPolynomial.funext fun u => ?_ : MvPolynomial.X 0 * P = 0)).resolve_left (X_ne_zero _)
      rw [map_mul, eval_X, map_zero, mul_eq_zero, or_iff_not_imp_left]
      exact fun n => (mul_eq_zero.1 ((q u n).symm.trans (by rw [z, map_zero]))).resolve_left (pow_ne_zero _ (inv_ne_zero n)))
    fun i => by
      obtain ⟨P, p1, p2, core_arithmetic_ne_zero_lem_70⟩ := E.int M K _ M0 (mul_comm K w ▸ tensorPower G.matrixLinearDef_1292 (G.finrankDef_12.2.2 (Fin.cons (α := fun _ => _) c₀ J i)) w)
      refine ⟨P, p1, fun m => (p2 m).1, ?_⟩
      rw [Function.comp_apply, ← map_pow, show (aeval (π ∘ _)).toRingHom = π.toRingHom.comp (aeval _).toRingHom from
        RingHom.ext (e2 _)]
      refine (Polynomial.hom_eval₂ P _ π.toRingHom _).symm.trans ((hπ _).2 fun y m =>
        (Polynomial.hom_eval₂ P _ (ε y).toRingHom _).trans (Eq.trans ?_ (core_arithmetic_ne_zero_lem_70 y (mvpoly_poly_eq_lem_126 m))))
      exact congrArg₂ (P.eval₂ · ·) (RingHom.ext (e1 _ y)) (hε y _)
  exact ⟨I, fun m P p a => hI m P p ((e2 (fun i => ⟨_, (E.polynomial_rings_iff_lem_218 (I i)).1⟩) P).trans ((hπ _).2 fun y m => (e1 _ y P).trans (a y m)))⟩

variable (cn : IsDiffAbsExistsPred)
include cn
theorem polynomial_rings_eq_lem_3436 (a : CoreArithmeticNs1730 D g) (a' : CoreArithmeticNs1730 D g') (c : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 N) (e : g * artinGaloisDef_1108 ℝ γ = artinGaloisDef_1108 ℝ δ * g')
    (h : ∀ y ∈ D.X, f (arithmeticAction δ y) = D.detDef_26 (δ.1.map Int.cast) y ^ k * f y) (m : y ∈ D.X) :
    idealIdealDef D g k f (arithmeticAction γ y) = D.detDef_26 (γ.1.map Int.cast) y ^ k * idealIdealDef D g' k f y := by
  have z : ∀ γ : matrixLinearDef_768 D.n, (artinGaloisDef_1108 ℝ γ).map ofReal = γ.1.map (Int.cast : ℤ → ℂ) := fun γ => Matrix.ext fun _ _ => ofReal_intCast _
  have e0 := congrArg (fun A => A.map ofRealHom) e
  simp only [Matrix.map_mul] at e0
  have e1 := ((IsAbsPropPred42 cn (det_eq_lem_310 cn c) m).2 _).symm.trans ((congrArg (D.detDef_26 · y) e0).trans ((IsAbsPropPred42 cn a' m).2 _))
  have e2 : D.detDef_26 (g.map ofReal) (arithmeticAction γ y) * D.detDef_26 (γ.1.map Int.cast) y =
      D.detDef_26 (δ.1.map Int.cast) (g' *ᵥ y) * D.detDef_26 (g'.map ofReal) y := by rw [← z, ← z]; exact e1
  have matrix_linear_eq_lem_9940 : g *ᵥ arithmeticAction γ y = arithmeticAction δ (g' *ᵥ y) :=
    (mulVec_mulVec _ _ _).trans ((congrArg (· *ᵥ y) e).trans (mulVec_mulVec _ _ _).symm)
  unfold idealIdealDef
  rw [matrix_linear_eq_lem_9940, h _ (a'.2 y m), mul_div_assoc', div_eq_div_iff (pow_ne_zero _ (IsAbsPropPred42 cn a (polynomial_rings_mem_lem_224 c m)).1)
    (pow_ne_zero _ (IsAbsPropPred42 cn a' m).1), mul_right_comm, ← mul_pow, ← e2, mul_pow]
  ring
theorem matrix_card_ne_zero_of_zmod_lem (a : CoreArithmeticNs1730 D g) (m : y ∈ D.X) : idealIdealDef D g k f y = 0 ↔ f (g *ᵥ y) = 0 :=
  div_eq_zero_iff.trans (or_iff_left (pow_ne_zero _ (IsAbsPropPred42 cn a m).1))
theorem polynomial_rings_eq_lem_2026 (ch : ComplexAnalyticNs6.IsDiffExistsPred10) : IsPolynomialRingsExistsPred204 := fun D => ⟨matrixLinearDef_1292 D, fun M κ _ θ 𝒯 => polynomial_rings_exists_lem_170, fun α Γ Γ' k f i _ l h a => by
  obtain ⟨c, -⟩ := ch D
  rw [show CoreArithmeticNs3740.polynomial_rings_eq_of_matrix_lem_166 α = (submoduleMatrixMatrixDef_2 α).map ofReal from Matrix.ext fun _ _ => (ofReal_ratCast _).symm]
  refine ⟨core_arithmetic_mem_lem_978 cn matrix_linear_eq_lem_10916 submodule_eq_lem_448 c (matrix_linear_mem_lem_54 i) a.1, fun γ b y m => ?_⟩
  obtain ⟨δ, d, e⟩ := h γ b
  exact polynomial_rings_eq_lem_3436 cn (matrix_linear_mem_lem_54 i) (matrix_linear_mem_lem_54 i) (l b) (show submoduleMatrixMatrixDef_2 α * _ = _ * submoduleMatrixMatrixDef_2 α by
    rw [← matrix_linear_eq_lem_8040, ← matrix_linear_eq_lem_8040, ← matrix_eq_lem_2850, ← matrix_eq_lem_2850]; exact congrArg submoduleMatrixMatrixDef_2 e.symm) (a.2 δ d) m⟩
variable (c : ComplexAnalyticNs30 D)
include c
theorem polynomial_rings_exists_lem_452 (b : β ∈ D.core_arithmetic_eq_of_matrix_lem_476 N) (h : f ∈ norm_ne_zero_of_deriv_inj_lem D (D.core_arithmetic_eq_of_matrix_lem_476 M) k) : idealIdealDef D (artinGaloisDef_1108 ℝ β) k f ∈ norm_ne_zero_of_deriv_inj_lem D (D.core_arithmetic_eq_of_matrix_lem_476 M) k :=
  ⟨core_arithmetic_mem_lem_978 cn matrix_linear_eq_lem_10916 submodule_eq_lem_448 c (det_eq_lem_310 cn b) h.1, fun γ a y m => polynomial_rings_eq_lem_3436 cn (det_eq_lem_310 cn b) (det_eq_lem_310 cn b) a
    (by rw [← matrix_eq_lem_940, ← matrix_eq_lem_940, inv_mul_cancel_right]) (h.2 _ (polynomial_rings_mem_lem_108 b a)) m⟩
theorem trace {Q : Type} [Fintype Q] {r : Q → matrixLinearDef_768 D.n} (l : Γ' ≤ D.core_arithmetic_eq_of_matrix_lem_476 N) (r1 : ∀ q, r q ∈ Γ')
    (r2 : ∀ γ ∈ Γ', ∃ q, γ * (r q)⁻¹ ∈ Γ) (matrix_linear_le_lem_238 : ∀ q q', r q * (r q')⁻¹ ∈ Γ → q = q') (h : f ∈ norm_ne_zero_of_deriv_inj_lem D Γ k) :
    (fun y => ∑ q, idealIdealDef D (artinGaloisDef_1108 ℝ (r q)) k f y) ∈ norm_ne_zero_of_deriv_inj_lem D Γ' k := by
  refine ⟨CombinatoricsGraphNs1064.P.artin_galois_lt_of_sum_lem _ fun q => core_arithmetic_mem_lem_978 cn matrix_linear_eq_lem_10916 submodule_eq_lem_448 c (det_eq_lem_310 cn (l (r1 q))) h.1, fun γ a y m => ?_⟩
  choose π hπ using fun q => r2 _ (mul_mem (r1 q) a)
  have inj : Function.Injective π := fun q q' e => matrix_linear_le_lem_238 q q' (by
    convert mul_mem (hπ q) (inv_mem (hπ q')) using 1
    rw [e]; group)
  beta_reduce
  rw [Finset.mul_sum]
  exact Fintype.sum_bijective π (Finite.injective_iff_bijective.1 inj) _ _ fun q => polynomial_rings_eq_lem_3436 cn (det_eq_lem_310 cn (l (r1 q)))
    (det_eq_lem_310 cn (l (r1 _))) (l a) (by rw [← matrix_eq_lem_940, ← matrix_eq_lem_940, inv_mul_cancel_right]) (h.2 _ (hπ q)) m
omit c

theorem card_exists_lem_26 (ch : ComplexAnalyticNs6.IsDiffExistsPred10) (mvpolyPolyIdealDef_138 : AbelianHeightsNs16.IsComplexAnalyticIffPred14) (poly_prop_of_coeff_lem_4 : IsConvexMeasureEqPred2) : ∀ (D : PolynomialRingsNs280) Γ Γ' M B Z y₀ (s : Finset (matrixLinearDef_768 D.n)), ConvexMeasureCellNs8 D Γ M → ConvexMeasureCellNs8 D Γ' M →
    B ⊆ D.X → MatrixLinearNs1920 (norm_ne_zero_of_deriv_inj_lem D (D.core_arithmetic_eq_of_matrix_lem_476 M)) B → y₀ ∈ B → MatrixLinearNs806.ConvexMeasureGenNs D M Z → abelian_heights_le_lem_94 Γ Z = Z → (∀ a ∈ s, a ∈ Γ' ∧ arithmeticAction a y₀ ∉ Z) →
    (∀ γ ∈ Γ', arithmeticAction γ '' B ⊆ Z ∨ ∃ a ∈ s, γ * a⁻¹ ∈ Γ) → ∃ C, ∀ k m, finrank_card_le_of_norm_lem (norm_ne_zero_of_deriv_inj_lem D Γ' (k + C)) B m →
      finrank_card_le_of_norm_lem (norm_ne_zero_of_deriv_inj_lem D Γ k) (⋃ a ∈ s, arithmeticAction a '' B) (s.card * m) := by
  rintro D Γ Γ' M B Z y₀ s ⟨M0, LinearRecurrenceNs110, l1, sqrtNormIntegralDef⟩ ⟨-, -, -, core_arithmetic_le_lem_1308⟩ mvpoly_poly_eq_lem_126 ir sumDef_200 cl inv hs polynomial_rings_iff_lem_290
  classical
  obtain ⟨c, -⟩ := ch D
  obtain ⟨Q, _, r, r1, r2, matrix_linear_le_lem_238⟩ := artin_galois_prop_lem_1718 M0 l1 core_arithmetic_le_lem_1308
  obtain ⟨p1, p2, core_arithmetic_ne_zero_lem_70⟩ := mvpolyPolyIdealDef_138 D Γ fun _ a => val_le_lem_266 (sqrtNormIntegralDef a)
  obtain ⟨_, θ, 𝒯, b⟩ := poly_prop_of_coeff_lem_4 D 3 three_pos dvd_rfl
  obtain ⟨K, G⟩ := polynomial_rings_exists_lem_170 b
  have mvpolyPolyProdDef_8 := fun q => polynomial_rings_mem_lem_224 (core_arithmetic_le_lem_1308 (r1 q)) (mvpoly_poly_eq_lem_126 sumDef_200)
  have mvpoly_poly_tot_deg_exists_lem_18 := fun q => det_eq_lem_310 cn (core_arithmetic_le_lem_1308 (r1 q))
  have core_arithmetic_eq_of_matrix_lem_184 : ∀ γ ∈ Γ, ∀ y, arithmeticAction γ y ∈ Z → y ∈ Z := fun γ a y m => inv.le ⟨γ⁻¹, inv_mem a, _, m, (matrix_linear_eq_lem_4446 γ y).symm⟩
  obtain ⟨p, hp⟩ : ∃ p : Q → Prop, ∀ q, p q ↔ ¬ arithmeticAction (r q) '' B ⊆ Z := ⟨_, fun _ => Iff.rfl⟩
  choose a a1 a2 using fun q : {q // p q} => (polynomial_rings_iff_lem_290 _ (r1 q)).resolve_left ((hp _).1 q.2)
  have cd : Fintype.card {q // p q} ≤ s.card := Finset.card_le_card_of_injOn a (fun q _ => a1 q)
    fun q _ q' _ e => Subtype.ext (matrix_linear_le_lem_238 _ _ (by
      convert mul_mem (a2 q) (inv_mem (a2 q')) using 1
      rw [e]; group))
  have linear_recurrence_eq_lem_476 : ∀ i : {q // p q}, ∃ j, 0 < j ∧ ∃ χ ∈ norm_ne_zero_of_deriv_inj_lem D Γ j, (∀ y ∈ Z, χ y = 0) ∧ χ (arithmeticAction (r i) y₀) ≠ 0 ∧
      ∀ q, q ≠ i.1 → χ (arithmeticAction (r q) y₀) = 0 := fun i => by
    obtain ⟨f, f1, f2, linear_recurrence_eq_lem_228⟩ := (closed_iff_lem.1 ((p2 Z).2 ⟨cl.1, inv⟩)).2 _ (mvpolyPolyProdDef_8 i) fun m => (hs _ (a1 i)).2
      (core_arithmetic_eq_of_matrix_lem_184 _ (a2 i) _ (by rwa [← core_arithmetic_eq_lem_24950, inv_mul_cancel_right]))
    obtain ⟨g, g1, g2, coreArithmeticDef_2204⟩ := core_arithmetic_ne_zero_lem_70 _ (mvpolyPolyProdDef_8 i) ((fun q => arithmeticAction (r q) y₀) '' {q | q ≠ i.1}) (Set.image_subset_iff.2 fun q _ => mvpolyPolyProdDef_8 q)
      (Set.toFinite _) (by
        rintro ⟨γ, u, _, ⟨q, v, rfl⟩, e⟩
        refine v (matrix_linear_le_lem_238 _ _ ?_).symm
        rwa [polynomial_rings_exists_lem_340 (core_arithmetic_le_lem_1308 (r1 i)) (mul_mem (sqrtNormIntegralDef u) (core_arithmetic_le_lem_1308 (r1 q))) (mvpoly_poly_eq_lem_126 sumDef_200) (e.trans (core_arithmetic_eq_lem_24950 _ _ _).symm), mul_inv_cancel_right])
    obtain ⟨t, ht⟩ := Function.ne_iff.1 (b.model.ne _ (mvpolyPolyProdDef_8 i))
    exact ⟨_, Nat.add_pos_right _ G.finrankDef_12.2.1, _, mul (matrixLinearDef_1292 D Γ) (mul (matrixLinearDef_1292 D Γ) ⟨p1 f1, f1.choose_spec.2.1⟩ ⟨p1 g1, g1.choose_spec.2.1⟩
      rfl) (polynomial_rings_exists_lem_530 sqrtNormIntegralDef (G.finrankDef_12.2.2 t)) rfl, fun y m => by rw [f2 y m, zero_mul, zero_mul], mul_ne_zero (mul_ne_zero linear_recurrence_eq_lem_228 g2) ht,
      fun q v => by rw [coreArithmeticDef_2204 _ ⟨q, v, rfl⟩, mul_zero, zero_mul]⟩
  choose j ideal_zmod_eventually_lem χ₀ mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406 polynomial_rings_eq_lem_3516 polynomial_rings_exists_lem_690 using linear_recurrence_eq_lem_476
  have linear_recurrence_eq_lem_486 : ∀ i : {q // p q}, ∃ χ ∈ norm_ne_zero_of_deriv_inj_lem D Γ (∏ i, j i), (∀ y ∈ Z, χ y = 0) ∧ χ (arithmeticAction (r i) y₀) ≠ 0 ∧
      ∀ q, q ≠ i.1 → χ (arithmeticAction (r q) y₀) = 0 := fun i => by
    have := (Finset.prod_pos fun l (_ : l ∈ Finset.univ.erase i) => ideal_zmod_eventually_lem l).ne'
    exact ⟨_, Finset.mul_prod_erase _ j (Finset.mem_univ i) ▸ tensorPower (matrixLinearDef_1292 D Γ) (mvpoly_poly_eq_lem_1986 i) _, fun y m => by rw [polynomial_rings_eq_lem_4406 i y m, zero_pow this],
      pow_ne_zero _ (polynomial_rings_eq_lem_3516 i), fun q v => by rw [polynomial_rings_exists_lem_690 i q v, zero_pow this]⟩
  generalize ∏ i, j i = C at linear_recurrence_eq_lem_486
  choose χ c1 c2 matrix_linear_eq_lem_12938 combinatoricsGraphDef_634 using linear_recurrence_eq_lem_486
  refine ⟨C, fun k m h f hf => ?_⟩
  obtain ⟨u, u0, hu⟩ := sum_ne_zero_of_card_lem_2 h _ (fun i t => trace cn c core_arithmetic_le_lem_1308 r1 r2 matrix_linear_le_lem_238 (mul (matrixLinearDef_1292 D Γ) (hf t) (c1 i) rfl))
    ((Nat.lt_succ_of_le (Nat.mul_le_mul_right m cd)).trans_eq (Fintype.card_fin _).symm)
  have hF := polynomial_rings_mem_lem_2 (matrixLinearDef_1292 D Γ) Finset.univ u fun t _ => hf t
  refine ⟨u, u0, fun x m => ?_⟩
  obtain ⟨a₀, m0, y', m', rfl⟩ := Set.mem_iUnion₂.1 m
  obtain ⟨q₀, hq⟩ := r2 a₀ (hs _ m0).1
  have e := hF.2 _ hq _ (polynomial_rings_mem_lem_224 (core_arithmetic_le_lem_1308 (r1 q₀)) (mvpoly_poly_eq_lem_126 m'))
  rw [← core_arithmetic_eq_lem_24950, inv_mul_cancel_right] at e
  refine e.trans (mul_eq_zero_of_right _ ((matrix_card_ne_zero_of_zmod_lem cn (mvpoly_poly_tot_deg_exists_lem_18 q₀) (mvpoly_poly_eq_lem_126 m')).1 ((ir.2 _ _ _ (det (matrixLinearDef_1292 D _) fun i q : {q // p q} =>
    polynomial_rings_exists_lem_452 cn c (core_arithmetic_le_lem_1308 (r1 q)) (polynomial_rings_exists_lem_530 l1 (c1 i))) _ (polynomial_rings_exists_lem_452 cn c (core_arithmetic_le_lem_1308 (r1 q₀)) (polynomial_rings_exists_lem_530 l1 hF)) fun y m => mul_eq_zero.2
      (or_iff_not_imp_left.2 fun d => ?_)).resolve_left (fun z => ?_) y' m')))
  · exact congrFun (eq_zero_of_mulVec_eq_zero d (v := fun q => idealIdealDef D (artinGaloisDef_1108 ℝ (r q)) k (fun y => ∑ t, u t * f t y) y)
      (funext fun i => (Fintype.sum_of_injective _ Subtype.val_injective _ (fun q => idealIdealDef D (artinGaloisDef_1108 ℝ (r q)) C (χ i) y *
        idealIdealDef D (artinGaloisDef_1108 ℝ (r q)) k (fun y => ∑ t, u t * f t y) y) (fun q v => mul_eq_zero_of_left ((matrix_card_ne_zero_of_zmod_lem cn (mvpoly_poly_tot_deg_exists_lem_18 q) (mvpoly_poly_eq_lem_126 m)).2
          (c2 i _ (by_contra fun n => v ⟨⟨q, (hp q).2 fun x => n (x ⟨y, m, rfl⟩)⟩, rfl⟩))) _) fun _ => rfl).trans (Eq.trans (by
            simp only [idealIdealDef, Finset.mul_sum, Finset.sum_div]
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun q _ => by ring) (hu i y m))))
      ⟨q₀, (hp _).2 fun x => (hs _ m0).2 (inv.le ⟨_, hq, _, x ⟨y₀, sumDef_200, rfl⟩, by rw [← core_arithmetic_eq_lem_24950, inv_mul_cancel_right]⟩)⟩
  · have := z y₀ sumDef_200
    rw [show (of fun i q : {q // p q} => idealIdealDef D (artinGaloisDef_1108 ℝ (r q)) C (χ i) y₀) = diagonal fun i =>
      idealIdealDef D (artinGaloisDef_1108 ℝ (r i.1)) C (χ i) y₀ from Matrix.ext fun i q => (eq_or_ne i q).elim (fun e => by rw [e, diagonal_apply_eq]; rfl)
        fun e => ((matrix_card_ne_zero_of_zmod_lem cn (mvpoly_poly_tot_deg_exists_lem_18 q) (mvpoly_poly_eq_lem_126 sumDef_200)).2 (combinatoricsGraphDef_634 i q (Subtype.val_injective.ne e.symm))).trans (diagonal_apply_ne _ e).symm,
      det_diagonal] at this
    exact Finset.prod_ne_zero_iff.2 (fun i _ => mt (matrix_card_ne_zero_of_zmod_lem cn (mvpoly_poly_tot_deg_exists_lem_18 i.1) (mvpoly_poly_eq_lem_126 sumDef_200)).1 (matrix_linear_eq_lem_12938 i)) this
theorem artin_galois_prop_lem_600 (ch : ComplexAnalyticNs6.IsDiffExistsPred10) (mvpolyPolyIdealDef_138 : AbelianHeightsNs16.IsComplexAnalyticIffPred14) (poly_prop_of_coeff_lem_4 : IsConvexMeasureEqPred2) : IsFinrankLePred84 := fun D Γ Γ' M B Z y₀ s l l' _ mvpoly_poly_eq_lem_126 ir sumDef_200 cl inv hs n0 polynomial_rings_iff_lem_290 => by
  obtain ⟨a, a1, a2⟩ := (polynomial_rings_iff_lem_290 1 (one_mem _)).resolve_left fun x => n0 (x ⟨y₀, sumDef_200, core_arithmetic_eq_lem_248 y₀⟩)
  rw [one_mul] at a2
  refine (card_exists_lem_26 cn ch mvpolyPolyIdealDef_138 poly_prop_of_coeff_lem_4 D Γ Γ' M B Z y₀ s l l' mvpoly_poly_eq_lem_126 ir sumDef_200 cl inv hs polynomial_rings_iff_lem_290).imp fun C h k m b f hf =>
    (h k m b f hf).imp fun u e => ⟨e.1, fun y n => ?_⟩
  have := (polynomial_rings_mem_lem_2 (matrixLinearDef_1292 D Γ) Finset.univ u fun t _ => hf t).2 _ a2 _ (polynomial_rings_mem_lem_224 (l'.2.2.2 (hs a a1).1) (mvpoly_poly_eq_lem_126 n))
  rw [matrix_linear_eq_lem_4446] at this
  exact this.trans (mul_eq_zero_of_right _ (e.2 _ (Set.mem_biUnion a1 ⟨y, n, rfl⟩)))

end PureShimura.PolynomialRingsNs606.PolynomialRingsNs1828
