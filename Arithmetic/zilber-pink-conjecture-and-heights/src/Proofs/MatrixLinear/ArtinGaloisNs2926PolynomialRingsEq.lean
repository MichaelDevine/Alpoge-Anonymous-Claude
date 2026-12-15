import Proofs.ComplexAnalytic.ArtinGaloisNs2926NormSumLe
import Proofs.ArtinGalois.FArtinGalois1410
import Proofs.MatrixLinear.ArtinGaloisNs2422Matrix478

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.F.ArtinGaloisNs2926
open Matrix Complex Filter Topology Metric MvPolynomial PureShimura PureShimura.N PureShimura.N.CoreArithmeticNs322
open MatrixLinearNs2372 (ConvexMeasureNs1122)
open MatrixLinearNs2372.Count2 (polynomial_rings_eq_lem_5644 IsMvpolyPolyAbsExistsPred20)
open PureShimura.N.PolynomialRingsNs328 (polynomialRingsDef_854 IsConvexMeasureExistsPred2 matrixDef PolynomialRingsNs2228 TensorRestricts)
open PureShimura.N.CoreArithmeticNs2508 (complexAnalyticDef_2 polynomial_rings_prop_lem_12)
variable {D : PolynomialRingsNs280} {α κ κ' : Type}

theorem polynomial_rings_eq_lem_4394 (α : Type) [Fintype α] (δ : ℕ) : ∃ m, ∀ 𝒢 : Set (MvPolynomial α ℂ), (∀ P ∈ 𝒢, P.totalDegree ≤ δ) →
    ∃ f : Fin m → MvPolynomial α ℂ, (∀ k, (f k).totalDegree ≤ δ) ∧ ∀ x, (∀ k, eval x (f k) = 0) ↔ ∀ P ∈ 𝒢, eval x P = 0 := by
  let W := restrictTotalDegree α ℂ δ
  refine ⟨Module.finrank ℂ W, fun 𝒢 h => ?_⟩
  let U := (Submodule.span ℂ 𝒢).comap W.subtype
  obtain ⟨π, e⟩ := U.subtype.exists_leftInverse_of_injective U.ker_subtype
  refine ⟨fun k => (π (Module.finBasis ℂ W k)).1.1, fun k => (mem_restrictTotalDegree _ _ _).1 (π _).1.2, fun x => ⟨fun u P m => ?_,
    fun u k => (Submodule.span_le (p := LinearMap.ker (aeval (R := ℂ) x).toLinearMap)).2 (fun P m => u P m) (π _).2⟩⟩
  have z : (aeval (R := ℂ) x).toLinearMap ∘ₗ W.subtype ∘ₗ U.subtype ∘ₗ π = 0 := (Module.finBasis ℂ W).ext u
  let p : U := ⟨⟨P, (mem_restrictTotalDegree _ _ _).2 (h P m)⟩, Submodule.subset_span m⟩
  have := LinearMap.congr_fun z p.1
  rwa [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, show π p.1 = p from LinearMap.congr_fun e p] at this
def IsSumLtPred24 {n : ℕ} : CoreArithmeticNs1920 n ℂ →ₗ[ℂ] Fin n × Fin n → ℂ := ⟨⟨fun T p => T p.1 p.2, fun _ _ => rfl⟩, fun _ _ => rfl⟩
def sum_mem_of_mvpoly_poly_lem_16 {V : Type} [AddCommGroup V] [Module ℂ V] (A : V →ₗ[ℂ] κ → ℂ) (A' : V →ₗ[ℂ] κ' → ℂ) : V →ₗ[ℂ] κ ⊕ κ' → ℂ :=
  ⟨⟨fun x => Sum.elim (A x) (A' x), fun x y => funext (Sum.rec (congrFun (A.map_add x y)) (congrFun (A'.map_add x y)))⟩,
    fun c x => funext (Sum.rec (congrFun (A.map_smul c x)) (congrFun (A'.map_smul c x)))⟩
theorem matrix_eq_lem_866 {u v G G' : CoreArithmeticNs1920 D.n ℂ} (a : MatrixLinearNs34 D G) (a' : MatrixLinearNs34 D G') (e : G' = u * G) (c : u * v = v * u) :
    complexAnalyticDef_2 G' * v * G' = complexAnalyticDef_2 G * v * G := by
  refine det_ne_zero_lem_136 a'.1.ne_zero ?_
  rw [← mul_assoc, ← mul_assoc, polynomial_rings_prop_lem_12 a', one_mul, e, mul_assoc u, ← mul_assoc G, ← mul_assoc G, polynomial_rings_prop_lem_12 a, one_mul, ← mul_assoc,
    ← mul_assoc, c]
theorem matrix_exists_lem_222 {x : IsPolynomialRingsEqPred490 D.n ℂ} (h : IsPolynomialRingsMemPred8 x) (i j : Fin D.n) : ad D.L ℂ x i j ∈ (⊥ : Subring ℂ) := by
  simp only [PureShimura.ad, Matrix.sum_apply, Matrix.smul_apply, map_apply, smul_eq_mul]
  exact sum_mem fun k _ => mul_mem (h k) (intCast_mem _ _)
theorem forms {K : ℕ} {Z : (Fin K → ℂ) →ₗ[ℂ] IsPolynomialRingsEqPred490 D.n ℂ} {A : (Fin K → ℂ) →ₗ[ℂ] κ → ℂ} (z : IsMvpolyPolyNeZeroPred28 Z ∧ IsMvpolyPolyNeZeroPred28 A) {c : ℝ} (hc : 0 ≤ c) :
    ∃ c' : ℝ, 1 ≤ c' ∧ ∀ (Y : ℝ) (v : CoreArithmeticNs1920 D.n ℤ), 1 ≤ Y → (∀ i j, |(v i j : ℝ)| ≤ Y) →
      ∃ A' : (Fin K → ℂ) →ₗ[ℂ] (Fin D.n × Fin D.n) ⊕ κ → ℂ, IsMvpolyPolyNeZeroPred28 A' ∧
        (∀ s, A' s = 0 → Commute (v.map Int.cast) (ad D.L ℂ (Z s)) ∧ A s = 0) ∧
        ∀ ζ w, Commute (v.map Int.cast) (ad D.L ℂ w) → ‖Z ζ + w‖ ≤ c → (∀ k, ‖A ζ k‖ ≤ c) → ∀ k, ‖A' ζ k‖ ≤ c' * Y := by
  obtain ⟨b, matrix_linear_eq_lem_4104, hb⟩ := PolynomialRingsNs328.IsCoreArithmeticLtPred24 (D := D)
  have p2 : 0 ≤ b * c := by positivity
  refine ⟨b * c + c + 1, by linarith, fun Y v y h => ?_⟩
  have PolynomialRingsNs1990 : ‖(fun i j => (v i j : ℂ) : CoreArithmeticNs2252 D.n)‖ ≤ Y := (pi_norm_le_iff_of_nonneg (by linarith)).2 fun i =>
    (pi_norm_le_iff_of_nonneg (by linarith)).2 fun j => (Complex.norm_intCast _).trans_le (h _ _)
  replace hb : ∀ w i j, ‖(ad D.L ℂ w * v.map (Int.cast : ℤ → ℂ) - v.map (Int.cast : ℤ → ℂ) * ad D.L ℂ w : CoreArithmeticNs1920 D.n ℂ) i j‖ ≤
    b * ‖w‖ * ‖(fun i j => (v i j : ℂ) : CoreArithmeticNs2252 D.n)‖ := fun w => hb w _
  have MatrixLinearNs1474 : ∀ i j, v.map (Int.cast : ℤ → ℂ) i j ∈ (⊥ : Subring ℂ) := fun _ _ => intCast_mem _ _
  generalize v.map (Int.cast : ℤ → ℂ) = V at *
  refine ⟨sum_mem_of_mvpoly_poly_lem_16 (IsSumLtPred24 ∘ₗ (LinearMap.mulRight ℂ V - LinearMap.mulLeft ℂ V) ∘ₗ ArtinGaloisNs2422.matrixDef_478 D.L ℂ ∘ₗ Z) A, fun ζ u => ?_, fun s u =>
      ⟨(sub_eq_zero.1 (Matrix.ext fun i j => congrFun u (.inl (i, j)))).symm, funext fun k => congrFun u (.inr k)⟩,
    fun ζ w complexAnalyticDef_128 complexAnalyticDef_66 h_le_hyp_11112 => ?_⟩
  · rintro (⟨i, j⟩ | k)
    · exact sub_mem (sum_mem (t := Finset.univ) fun e _ => mul_mem (matrix_exists_lem_222 (z.1 ζ u) i e) (MatrixLinearNs1474 e j))
        (sum_mem (t := Finset.univ) fun e _ => mul_mem (MatrixLinearNs1474 i e) (matrix_exists_lem_222 (z.1 ζ u) e j))
    · exact z.2 ζ u k
  · rintro (⟨i, j⟩ | k)
    · have := (hb (Z ζ + w) i j).trans (mul_le_mul (mul_le_mul_of_nonneg_left complexAnalyticDef_66 matrix_linear_eq_lem_4104) PolynomialRingsNs1990 (norm_nonneg _) p2)
      rw [ArtinGaloisNs2422.matrix_linear_eq_lem_7480, add_mul, mul_add, complexAnalyticDef_128.eq, add_sub_add_right_eq_sub] at this
      exact this.trans (by nlinarith)
    · exact (h_le_hyp_11112 k).trans (by nlinarith)
def MatrixLinearNs2538 (θ : IsPolynomialRingsEqPred490 D.n ℝ → α → ℂ) (m δ : ℕ) := {V : Set (IsPolynomialRingsEqPred490 D.n ℝ) // ∃ f : Fin m → MvPolynomial α ℂ, (∀ k, (f k).totalDegree ≤ δ) ∧
  ∀ y ∈ D.X, ∀ x, ConvexMeasureNs1122 x (θ y) → (y ∈ V ↔ ∀ k, eval x (f k) = 0)}
variable (h0 : IsMvpolyPolyAbsExistsPred20) (artinGaloisDef_260 : IsArtinGaloisExistsPred448) (abelian_heights_le_lem_94 : N.IsAbsExistsPred366)
include h0 artinGaloisDef_260 abelian_heights_le_lem_94
theorem card_le_of_mvpoly_poly_lem_20 [Fintype α] {θ : IsPolynomialRingsEqPred490 D.n ℝ → α → ℂ} {𝔊} (h : ArtinGaloisNs78 θ 𝔊) (m δ : ℕ) {ε : ℝ} (hε : 0 < ε) :
    MatrixLinearNs2450 ε (fun V : MatrixLinearNs2538 θ m δ => PolynomialRingsNs2228 V.1) (fun V => TensorRestricts V.1) {q | q.1 ∈ 𝔊} := by
  classical
  obtain ⟨K, κ, _, x₀, G, Z, A, 𝔉, c, F, h, s⟩ := h
  have abs_ne_zero_lem_140 : ∀ {ζ y} d, IsTensorLiouvilleMemPred2 D (G ζ) x₀ y → (D.WittSubspacePointsNs4 d y ↔ D.WittSubspacePointsNs4 (complexAnalyticDef_2 (G ζ) * d * G ζ) x₀) := fun {ζ _} d t => by
    rw [(((artinGaloisDef_260 _).2.2 _ h.mem).2.2.2 _ _ (h.aut ζ) t).2.2, inv_eq_right_inv (polynomial_rings_prop_lem_12 (h.aut ζ))]
  have p1 := h.pm _ (polynomialRingsDef_854 ((Fin D.n × Fin D.n) ⊕ Fin K)) (fun x j => x (.inr j)) fun j => mvpoly_poly_mem_lem_222 (Sum.inr j)
  have core_arithmetic_ne_zero_lem_70 : PolynomialRingsRingNs (polynomialRingsDef_854 ((Fin D.n × Fin D.n) ⊕ Fin K)) fun x => matrixDef fun e => x (.inl e) := fun i j => mvpoly_poly_mem_lem_222 (Sum.inl (i, j))
  obtain ⟨C, hC⟩ := mvpoly_poly_prop_lem_134 h0 δ ((Fin D.n × Fin D.n) ⊕ κ) (Fin m) (fun ζ m => (h.box ζ m).1) h.matrix_linear_eq_lem_6810
    (PolynomialRingsNs756 := fun d ζ => D.WittSubspacePointsNs4 (complexAnalyticDef_2 (G ζ) * matrixDef d * G ζ) x₀) (polynomial_rings_eq_lem_5408 (((polynomial_rings_eq_lem_342 p1).mul core_arithmetic_ne_zero_lem_70).mul p1) x₀) hε
  obtain ⟨x₂, core_arithmetic_le_lem_5742⟩ := Finite.exists_le fun j : Fin K => ‖Z (Pi.single j 1) + 0‖
  obtain ⟨x₃, core_arithmetic_le_lem_5916⟩ := Finite.exists_le fun e : Fin K × κ => ‖A (Pi.single e.1 1) e.2‖
  obtain ⟨c₂, c0⟩ := Finite.exists_le ![0, c, x₂, x₃]
  obtain ⟨c', combinatoricsGraphDef_634, polynomial_rings_eq_lem_4466⟩ := forms h.int (c0 0)
  refine ⟨C * c' ^ ε, fun ⟨V, f, f1, f2⟩ Y S v y hS hcard => ?_⟩
  obtain ⟨S', hS', rfl⟩ := (Finset.subset_set_image_iff (s := 𝔉) (f := fun ζ => IsConvexMeasureExistsPred2 (G ζ) x₀)).1 fun p hp => s (hS p hp).1
  replace hS : ∀ ζ ∈ S', PolynomialRingsNs2228 V Y (IsConvexMeasureExistsPred2 (G ζ) x₀) (v (IsConvexMeasureExistsPred2 (G ζ) x₀)) := fun ζ m => (hS _ (Finset.mem_image_of_mem _ m)).2
  have y' : Y ≤ c' * Y := le_mul_of_one_le_left (by linarith) combinatoricsGraphDef_634
  have t := fun ζ (m : ζ ∈ S') => (h.box ζ (hS' m)).2.2.2
  obtain ⟨_, hp, p', hp', d, ζ, h1, h2, rfl, h4, h5, core_arithmetic_eq_lem_23628, h7⟩ := hC (c' * Y) S' (fun ζ e => v (IsConvexMeasureExistsPred2 (G ζ) x₀) e.1 e.2) f (y.trans y') f1
    (fun p m => ⟨hS' m, (f2 _ (t p m).1 _ ((h.loc p (hS' m)).self_of_nhds.2 _ (t p m))).1 (hS p m).1, (abs_ne_zero_lem_140 _ (t p m)).1 (hS p m).2.1,
      fun e => ((hS p m).2.2 _ _).trans y'⟩)
    (fun p' m' => by
      obtain ⟨A', a1, a2, a3⟩ := polynomial_rings_eq_lem_4466 Y _ y (hS p' m').2.2
      refine ⟨A', a1, fun j => a3 _ 0 (by rw [ArtinGaloisNs2422.matrix_linear_eq_zero_lem_210]; exact Commute.zero_right _) ((core_arithmetic_le_lem_5742 j).trans (c0 2))
        fun k => (core_arithmetic_le_lem_5916 (j, k)).trans (c0 3), fun w ζ e u => ?_, fun p m u => ?_⟩
      · exact (congrArg (D.WittSubspacePointsNs4 · x₀) (matrix_eq_lem_866 (h.aut ζ) (h.aut _) (h.add ζ w (a2 w e).2) (((Commute.one_right _).add_right
          (a2 w e).1).add_right (((a2 w e).1.pow_right 2).smul_right _)).eq.symm)).mpr u
      obtain ⟨-, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, -⟩ := h.box p (hS' m)
      refine a3 p _ ?_ (polynomial_rings_eq_lem_4406.trans (c0 1)) fun k => (mvpoly_poly_eq_lem_1986 k).trans (c0 1)
      rw [ArtinGaloisNs2422.matrix_linear_eq_zero_lem_1314]
      exact Commute.smul_right (PolynomialRingsNs328.sum_iff_lem artinGaloisDef_260 (t p m).1 ((abs_ne_zero_lem_140 _ (t p m)).2 u)) _)
    (by
      rw [Real.mul_rpow (by linarith) (by linarith), ← mul_assoc]
      exact hcard.trans_le (Nat.cast_le.2 Finset.card_image_le))
  refine ⟨_, Finset.mem_image_of_mem _ hp, _, Finset.mem_image_of_mem _ hp', ?_⟩
  choose H H0 hH using h7
  obtain ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := PolynomialRingsNs328.abs_ne_zero_of_mvpoly_poly_lem_22 artinGaloisDef_260 h.mem abelian_heights_le_lem_94 (g := fun s => G (ζ s)) (h.pm _ _ _ (core_arithmetic_iff_lem_476.2 h2)) (fun _ => h.aut _) (t _ hp)
  obtain ⟨ρ, r1, r2⟩ := PolynomialRingsNs328.matrix_linear_prop_lem_2074 (mvpoly_poly_eq_lem_1986.eventually_analyticAt.and (h1.eventually_analyticAt.and (polynomial_rings_eq_lem_4406.and
    ((h2.continuousAt.eventually (h.loc _ (hS' hp))).and (core_arithmetic_eq_lem_23628.and (eventually_all.2 fun e => eventually_all.2 (hH e)))))))
  refine ⟨fun t => IsConvexMeasureExistsPred2 (G (ζ (ρ * t))) x₀, fun t => matrixDef (d (ρ * t)), ⟨PolynomialRingsNs328.artin_galois_prop_lem_1672 fun t ht => (r1 t ht).1,
    fun t ht => (r1 t ht).2.2.1.1, by_contra fun n => h5 (r2 (fun s => ζ s = ζ 0) fun t ht => (r1 t ht).2.2.2.1.1 ?_)⟩,
    PolynomialRingsNs328.artin_galois_prop_lem_1672 (f := d) fun t ht => (r1 t ht).2.1, by simp only [mul_zero], ?_, fun j => ⟨H (j 0) (j 1), H0 _ _, fun t ht => ?_⟩,
    fun t ht => ⟨(f2 _ (r1 t ht).2.2.1.1 _ ((r1 t ht).2.2.2.1.2 _ (r1 t ht).2.2.1)).2 (r1 t ht).2.2.2.2.1.1,
      (abs_ne_zero_lem_140 _ (r1 t ht).2.2.1).2 (r1 t ht).2.2.2.2.1.2⟩⟩
  · rw [← show IsConvexMeasureExistsPred2 (G (ζ (ρ * t))) x₀ = IsConvexMeasureExistsPred2 (G (ζ 0)) x₀ from by_contra fun m => n ⟨t, ht, by simpa only [mul_zero] using m⟩]
    exact (r1 t ht).2.2.1
  · change matrixDef (d (ρ * 0)) = _
    rw [mul_zero, h4]
    rfl
  · refine (congrArg (eval · _) (funext fun i => ?_)).trans ((r1 t ht).2.2.2.2.2 (j 0) (j 1))
    fin_cases i <;> rfl

theorem matrix_linear_eq_lem_4436 (sl : IsSumEventuallyPred8) (IsMvpolyPolyCardExistsPred10 : IsTensorLiouvilleExistsPred64) (coreArithmeticDef_2634 : IsAnalyticExpEventuallyPred) (sg : IsMvpolyPolyDerivExistsPred10) : IsArtinGaloisExistsPred144 := fun D M κ _ θ 𝒯 hM h3 b P c hc => by
  choose n i' 𝔊 coreArithmeticDef_2204 artin_galois_eq_lem_10278 using ComplexAnalyticStruct18 artinGaloisDef_260 abelian_heights_le_lem_94 hM sl IsMvpolyPolyCardExistsPred10 coreArithmeticDef_2634 h3 b
  obtain ⟨𝒞, s1, s2⟩ := sg D P c hc
  have := s1.fintype
  choose m hm using polynomial_rings_eq_lem_4394 κ
  choose! C hC using fun (δ e : ℕ) (he : 0 < e) => MatrixLinearNs2450.SchemesCurvesNs32 (fun i : Σ a : 𝒞, n a => card_le_of_mvpoly_poly_lem_20 h0 artinGaloisDef_260 abelian_heights_le_lem_94 (coreArithmeticDef_2204 _ i.2) (m δ) δ
    (show 0 < 1 / (e : ℝ) by positivity)) (h_step_hyp_57518 := {q | D.PolynomialRingsNs6 P c q.1}) fun q h =>
      let ⟨a, u, w⟩ := s2 _ h
      let ⟨i, z⟩ := artin_galois_eq_lem_10278 a _ w
      ⟨⟨⟨a, u⟩, i⟩, z⟩
  refine ⟨fun δ e => ⌈C δ e⌉₊, ?_⟩
  rintro δ e _ he ⟨𝒢, h1, rfl⟩ T S v hT hS hcard
  obtain ⟨f, f1, f2⟩ := hm δ 𝒢 fun P u => let ⟨⟨_, a, b⟩, _⟩ := h1 P u; b.totalDegree_le.trans a
  refine hC δ e he ⟨_, f, f1, fun y u x ⟨s, s0, w⟩ => (and_iff_right u).trans (.trans (forall₂_congr fun P u => ?_) (f2 x).symm)⟩ T S v hT
    (fun p u => ⟨(hS p u).2.1, (hS p u).1, (hS p u).2.2⟩)
    (lt_of_le_of_lt (mul_le_mul_of_nonneg_right (Nat.le_ceil _) (by positivity)) hcard)
  obtain ⟨⟨_, -, k⟩, -⟩ := h1 P u
  rw [w, PolynomialRingsNs328.hom k, mul_eq_zero, or_iff_right (pow_ne_zero _ s0)]

end PureShimuraBounds.F.ArtinGaloisNs2926
