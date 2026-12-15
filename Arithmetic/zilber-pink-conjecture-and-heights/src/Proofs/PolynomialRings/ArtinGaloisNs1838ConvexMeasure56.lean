import Proofs.SchemesCurves.ArtinGaloisNs1838MatrixLinearExists

set_option autoImplicit false
noncomputable section
namespace PureShimura.ArtinGaloisNs1838
open Matrix CoreArithmeticNs1734 CoreArithmeticNs1734.K CoreArithmeticNs1734.A CoreArithmeticNs1734.CoreArithmeticNs2402
open Lie (MatrixLinearNs34)
open PolynomialRingsNs1684 (ArtinGaloisNs1828)
open Ideal (mem_span_singleton)
open Ideal.Quotient (mk)
open MvPowerSeries (C X constantCoeff)
variable {p m n l N : ℕ} {R S A B W O T : Type} [CommRing R] [CommRing S] [CommRing A] [CommRing B] [CommRing W] [CommRing O] [CommRing T]
  {H : ArtinGaloisNs1828 n l} {μ : Fin l → ℤ}

def convexMeasureDef_56 : Prop := IsPrimePrimeExistsPred fun {_ _ p _} e _ => ∀ (A : Type) [CommRing A], (∀ n : ℕ, n.Coprime p → IsUnit (n : A)) →
  ∀ Λ, ∀ g ∈ MatrixLinearNs1452.G e.H Λ (⊤ : Subring A), MatrixLinearNs34 e.H.L g
theorem complexAnalyticDef_140 (rel : MatrixLinearNs1452.MvpolyPolyStruct108) : convexMeasureDef_56 := fun _ _ g _ => (rel _ _ g.H g.hH.1).imp fun c h => ⟨h.1, fun p _ e u l A _ k Λ s m => by
  subst u
  exact ((h.2 Λ A ⊤ ((k _ ((combinatorics_graph_prop_lem_2.coprime_iff_not_dvd.2 fun d => l.not_ge (combinatorics_graph_prop_lem_2.dvd_factorial.1 d)).symm)).exists_left_inv.imp
    fun _ b => ⟨trivial, b⟩)).2.1 s m).1⟩
theorem ideal_prime_mem_lem_4 : IsPrimePrimeExistsPred fun {_ _ p _} e _ => ∀ (A : Type) [CommRing A], MatrixLinearNs1720 p A → CoreArithmeticNs2402.ArtinGaloisNs636 e.H e.μ A := fun _ _ g _ =>
  (IsMatrixLinearPropPred g.hH.1).imp fun c h => ⟨h.1, fun p _ e u l A _ k => by
    subst u
    exact (h.2 p _ combinatorics_graph_prop_lem_2 l (core_arithmetic_le_lem_5074 e.toPolynomialRingsNs1658)).2 A _ k.2 (Ideal.mem_span_singleton_self _)⟩
theorem cont_eq_zero_lem (el : IsIdealExistsPred70) (q : p.Prime) (h : MatrixLinearNs1720 p S) {η : R →+* S} (measurableDef_2 : SchemesCurvesNs418 p η) {I : Ideal B} (c : IsAdicComplete I B) (k : (p : B) ∈ I)
    {y y' : S →+* B} (u : ∀ s, y s - y' s ∈ I) (v : y.comp η = y'.comp η) : y = y' :=
  (el p R S B η q h measurableDef_2 I c k _ ((mk I).comp y') rfl).unique ⟨RingHom.ext fun s => Ideal.Quotient.eq.2 (u s), v⟩ ⟨rfl, rfl⟩
theorem polynomial_rings_exists_of_abs_lem (w : ∀ i, |H.wt i ⬝ᵥ μ| ≤ 1) (u : ∀ Λ, ∀ g ∈ MatrixLinearNs1452.G H Λ (⊤ : Subring W), MatrixLinearNs34 H.L g) {σ : W →+* W} {x} (h : x ∈ AbelianHeightsNs22 p H μ σ N) :
    ∃ x', x * x' = (p : W) ^ (4 * N) • 1 := by
  obtain ⟨ν, g, a, b, rfl⟩ := h
  refine ⟨g⁻¹ * cont_eq_lem_108 p H (-μ) N (-ν) W, ?_⟩
  rw [mul_assoc, mul_nonsing_inv_cancel_left _ _ (core_arithmetic_le_lem_1128 (u _ _ a.1).1), cont_eq_lem_108, cont_eq_lem_108, diagonal_mul_diagonal, ← diagonal_one, ← diagonal_smul]
  refine congrArg _ (funext fun i => ?_)
  have a := abs_le.1 (w i)
  have b := abs_le.1 (b i)
  simp only [dotProduct_add, dotProduct_smul, dotProduct_neg, smul_eq_mul, Pi.smul_apply, mul_one, ← pow_add]
  obtain h | h | h : H.wt i ⬝ᵥ μ = -1 ∨ H.wt i ⬝ᵥ μ = 0 ∨ H.wt i ⬝ᵥ μ = 1 := by omega
  all_goals rw [h]; congr 1; omega
theorem ideal_det_ne_lem (h : MatrixLinearNs1720 p A) (k : (polynomial_rings_eq_lem_4420 p A).IsMaximal) (k' : polynomial_rings_eq_lem_4420 p B ≠ ⊤) (f : A →+* B) {g : CoreArithmeticNs1920 n A} (u : IsUnit (g.map f)) : IsUnit g :=
  (isUnit_iff_isUnit_det g).2 (schemes_curves_eq_lem_502 h k fun d => k' (Ideal.eq_top_of_isUnit_mem _ (mem_span_singleton.2 (f.map_det g ▸ schemes_curves_dvd_lem_12 f d)) (core_arithmetic_le_lem_1128 u)))
theorem polynomial_rings_exists_lem_614 (w : SchemesCurvesNs410 p W) (h : MatrixLinearNs1720 p T) (k : polynomial_rings_eq_lem_4420 p T ≠ ⊤) (j : W →+* A) (z : A →+* T) {x x' y : CoreArithmeticNs1920 n W} {a b ε : CoreArithmeticNs1920 n A} {g : CoreArithmeticNs1920 n T}
    (i : x * x' = (p : W) ^ N • 1) (matrixLinearDef_96 : IsUnit a) (ub : IsUnit b) (h_eq_hyp_318 : IsUnit ε) (complexAnalyticDef_138 : IsUnit g)
    (e : (b * y.map j * ε).map z = g * (a * x.map j * ε).map z) :
    ∃ c, IsUnit c ∧ b * y.map j * ε = c * (a * x.map j * ε) ∧ c.map z = g := by
  have s := ideal_eq_lem_392 w.2.2.1 k (z.comp j)
  have va : IsUnit (a.map z) := matrixLinearDef_96.map z.mapMatrix
  have vb : IsUnit (b.map z) := ub.map z.mapMatrix
  simp only [Matrix.map_mul, ← mul_assoc] at e
  replace e : y.map (z.comp j) = (b.map z)⁻¹ * g * a.map z * x.map (z.comp j) := vb.mul_left_cancel
    (((h_eq_hyp_318.map z.mapMatrix).mul_right_cancel e).trans (by
      simp only [mul_assoc]; exact (mul_nonsing_inv_cancel_left _ _ (core_arithmetic_le_lem_1128 vb)).symm))
  have e' : (y * x').map (z.comp j) = (p : T) ^ N • ((b.map z)⁻¹ * g * a.map z) := by
    rw [Matrix.map_mul, e, mul_assoc, ← Matrix.map_mul, i, Matrix.map_smul' _ _ _ (map_mul _), Matrix.map_one _ (map_zero _) (map_one _),
      mul_smul_comm, mul_one, map_pow, map_natCast]
  choose c hc using fun r t => abs_dvd_lem s h.1 N _ ⟨_, congrFun₂ e' r t⟩
  have q : (of c).map (z.comp j) = (b.map z)⁻¹ * g * a.map z := Matrix.ext fun r t => (h.1.pow N).1 (Eq.trans (by
    simp [hc]) (congrFun₂ e' r t))
  obtain rfl : y = of c * x := Matrix.map_injective (inj_ne_lem_6 s w.2.1 h.1) (e.trans (by rw [← q]; exact Matrix.map_mul.symm))
  refine ⟨b * (of c).map j * a⁻¹, (ub.mul ((ideal_det_ne_lem w.2.1 w.2.2.1 k _ (q ▸ ((isUnit_nonsing_inv_iff.2 vb).mul complexAnalyticDef_138).mul va)).map
    j.mapMatrix)).mul (isUnit_nonsing_inv_iff.2 matrixLinearDef_96), ?_, ?_⟩
  · simp only [Matrix.map_mul, mul_assoc, nonsing_inv_mul_cancel_left _ _ (core_arithmetic_le_lem_1128 matrixLinearDef_96)]
  · rw [Matrix.map_mul, Matrix.map_mul, sum_iff_lem_76 (core_arithmetic_le_lem_1128 matrixLinearDef_96), show ((of c).map j).map z = _ from q, mul_assoc _ g,
      mul_nonsing_inv_cancel_left _ _ (core_arithmetic_le_lem_1128 vb), mul_nonsing_inv_cancel_right _ _ (core_arithmetic_le_lem_1128 va)]
theorem polynomial_rings_eq_lem_3088 {V : SchemesCurvesNs794 p W m} (ρ : V.S →+* A) (π : R →+* V.S) (g : CoreArithmeticNs1920 n V.S) (x : CoreArithmeticNs1920 n W) (ε : CoreArithmeticNs1920 n R) :
    (g * x.map V.j * ε.map π).map ρ = g.map ρ * x.map (ρ.comp V.j) * ε.map (ρ.comp π) := by
  rw [Matrix.map_mul, Matrix.map_mul]; rfl
theorem coeff_eq_lem_240 {f : A →+* B} (s : IsSaturated p f) : IsSaturated p (MvPowerSeries.map (σ := Fin m) f) := fun a ⟨b, h⟩ => by
  have k : ∀ (A : Type) [CommRing A] (b : CoreArithmeticNs1734.MatrixLinearNs1250 m A) d, MvPowerSeries.coeff d ((p : CoreArithmeticNs1734.MatrixLinearNs1250 m A) * b) = (p : A) * MvPowerSeries.coeff d b :=
    fun A _ b d => by rw [← nsmul_eq_mul, map_nsmul, nsmul_eq_mul]
  choose c hc using fun d => s (MvPowerSeries.coeff d a) ⟨_, (congrArg (MvPowerSeries.coeff d) h).trans (k B b d)⟩
  exact ⟨c, MvPowerSeries.ext fun d => (hc d).trans (k A c d).symm⟩
theorem polynomial_rings_eq_zero_lem_260 (s : CoreArithmeticNs1734.MatrixLinearNs1250 1 A) : (X 0 : CoreArithmeticNs1734.MatrixLinearNs1250 1 A) ∣ s - C (constantCoeff s) := MvPowerSeries.X_dvd_iff.2 fun d h => by
  obtain rfl : d = 0 := Finsupp.ext fun i => Subsingleton.elim 0 i ▸ h
  simp

variable {D : PolynomialRingsNs280} {𝒞 : D.LinearRecurrenceNs6} [Fact p.Prime] {e : ConvexMeasureNs1330 D 𝒞 p}
theorem polynomial_rings_eq_lem_5796 {j : e.W →+* O} {φ} (h : ConvexMeasureDynNs e j φ) : SchemesCurvesNs752 p φ φ (RingHom.id O) := ⟨h.1, h.2.2.2, h.2.1, rfl, schemes_curves_eq_lem_3090⟩
def MatrixStruct62 : Prop := IsPrimePrimeExistsPred fun {D _ p _} e _ => IsWittSubspacePropPred38 e fun {M} a O _ j φ => ∀ N x G, ∀ a₁ ∈ e.𝒜 M, ∀ a₂ ∈ e.𝒜 M, ∀ κ₁ ∈ matrix_linear_exists_lem_1216 D p 3, ∀ κ₂ ∈ matrix_linear_exists_lem_1216 D p 3,
  ∀ x₁ x₂ Γ (g : CoreArithmeticNs1920 e.s.N O), MatrixLinearNs1196 e a φ x G → IsUnit (artin_galois_exists_of_poly_lem e.H e.μ G) → IsUnit g → ArtinGaloisNs2456 e N a a₁ κ₁ j x x₁ Γ →
    ArtinGaloisNs2456 e N a a₂ κ₂ j x x₂ (g * Γ) → ArtinGaloisNs2456 e 0 a₁ a₂ (κ₂ * κ₁⁻¹) j x₁ x₂ g
theorem threeSiteGhzOrWittVar (w : IsNcardAbsExistsPred22) (sumZmodDef_10 : IsIdealPrimeAbsExistsPred2) (sum_eq_lem_1098 : IsMvpolyPolyDetExistsPred6) (complexAnalyticDef_134 : IsMatrixPrimeNormExistsPred4) (complexAnalyticDef_140 : convexMeasureDef_56) (mvpolyPolyIdealDef_138 : IsInjMemPred2) (pr : IsSchemesCurvesMemPred) (norm_abs_exists_lem_4 : IsSchemesCurvesExistsPred58) (st : ClosedSubmoduleStruct) (absDef_436 : MatrixLinearNs310) : MatrixStruct62 :=
  schemes_curves_eq_lem_2998 complexAnalyticDef_140 <| schemes_curves_eq_lem_2998 mvpolyPolyIdealDef_138 <| schemes_curves_eq_lem_2998 pr <| schemes_curves_eq_lem_2998 norm_abs_exists_lem_4 <| schemes_curves_eq_lem_2998 st <| schemes_curves_eq_lem_2998 absDef_436 <| abelianHeightsDef_230 fun D 𝒞 p _ e _ h3 _ absDef_436 _ st _ norm_abs_exists_lem_4 _ pr _ mvpolyPolyIdealDef_138 _ complexAnalyticDef_140 M matrixDef_390 a m O _ j φ o N x G
    a₁ m₁ a₂ m₂ κ₁ k₁ κ₂ k₂ x₁ x₂ Γ g F h complexAnalyticDef_138 P₁ P₂ => by
  have k := core_arithmetic_eq_lem_20546 w e.toLoc
  obtain ⟨J, φ₀, I, T, _, ψ, i, z, l, nb, u, e1, e2⟩ := norm_abs_exists_lem_4 M matrixDef_390 a m O j φ x G (4 * N + 1) (polynomial_rings_eq_lem_5796 o)
    (pr M matrixDef_390 a m a₁ m₁ N κ₁ O j x x₁ Γ o.1 o.2.2.2 P₁) F h
  have Q₁ := ((mvpolyPolyIdealDef_138 _ N a m a₁ m₁ κ₁ O j x x₁ Γ).2 P₁).1 T i
  have Q₂ := ((mvpolyPolyIdealDef_138 _ N a m a₂ m₂ κ₂ O j x x₂ _).2 P₂).1 T i
  rw [e1, e2] at Q₁ Q₂
  obtain ⟨T₁, _, ψ₁, i₁, n₁, l₁, V₁, w₁, π₁, y₁, g₁, u₁, ⟨-, -, h₁, a1, F₁⟩, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516⟩ :=
    st N M matrixDef_390 a m J φ₀ I l nb a₁ m₁ κ₁ k₁ T ψ z _ _ u.self Q₁
  obtain ⟨T₂, _, ψ₂, i₂, n₂, -, V₂, w₂, π₂, y₂, g₂, tensorLiouvilleDef_56, ⟨-, -, h₂, a2, F₂⟩, c1, c2, matrix_linear_eq_lem_12938⟩ :=
    st N M matrixDef_390 a m J φ₀ I l nb a₂ m₂ κ₂ k₂ T₁ ψ₁ (i₁.comp z) _ _ u₁.self (((mvpolyPolyIdealDef_138 _ N a m a₂ m₂ κ₂ T _ _ _ _).2 Q₂).1 T₁ i₁)
  obtain ⟨Y, ρ₁, ρ₂, r1, r2, matrix_linear_le_lem_238, matrix_linear_le_lem_1950⟩ := card_prod_le_lem_40 k complexAnalyticDef_134 sum_eq_lem_1098 h₁ h₂
  obtain ⟨v, s1, rfl⟩ := matrix_linear_le_lem_1950 T₂ (i₂.comp w₁) w₂ tensorLiouvilleDef_56.1.2 (by rw [c1, ← mvpoly_poly_eq_lem_1986]; rfl)
  obtain ⟨n', q⟩ := polynomial_rings_exists_of_abs_lem (core_arithmetic_le_lem_5074 e.toPolynomialRingsNs1658) (complexAnalyticDef_140 _ fun _ => schemes_curves_eq_of_coprime_lem_2 k.2.1.2) l₁
  replace F₁ := F₁.pull w sumZmodDef_10 sum_eq_lem_1098 r1
  replace F₂ := F₂.pull w sumZmodDef_10 sum_eq_lem_1098 r2
  have d1 := polynomial_rings_eq_lem_3088 ρ₁ π₁ g₁ n₁ I.e
  have d2 := polynomial_rings_eq_lem_3088 ρ₂ π₂ g₂ n₂ I.e
  rw [r1.1] at d1
  rw [r2.1, matrix_linear_le_lem_238] at d2
  obtain ⟨c, combinatoricsGraphDef_634, combinatoricsGraphDef_290, polynomial_rings_prop_lem_1164⟩ := polynomial_rings_exists_lem_614 k tensorLiouvilleDef_56.1 tensorLiouvilleDef_56.2.1.ne_top Y.j v (y := n₂) q (a1.1.map ρ₁.mapMatrix) (a2.1.map ρ₂.mapMatrix)
    (I.fr.1.1.1.map (ρ₁.comp π₁).mapMatrix) (complexAnalyticDef_138.map (i₂.comp (i₁.comp i)).mapMatrix) ((congrArg (Matrix.map · v) d2).symm.trans
      (matrix_linear_eq_lem_12938.trans ((Matrix.map_mul (f := i₂.comp (i₁.comp i))).trans (congrArg _ ((congrArg (Matrix.map · i₂) polynomial_rings_eq_lem_3516).symm.trans
        ((congrArg (fun f : _ →+* T₂ => Matrix.map _ f) s1).symm.trans (congrArg (Matrix.map · v) d1)))))))
  rw [d2.trans (combinatoricsGraphDef_290.trans (congrArg _ d1.symm)), ← RingHom.comp_assoc, matrix_linear_le_lem_238] at F₂
  have := ((mvpolyPolyIdealDef_138 _ 0 a₁ m₁ a₂ m₂ _ _ _ _ _ _).2 (absDef_436 M matrixDef_390 a m a₁ m₁ a₂ m₂ N κ₁ k₁ κ₂ k₂ Y _ _ _ _ c combinatoricsGraphDef_634 F₁ F₂)).1 T₂ v
  rw [polynomial_rings_prop_lem_1164, ← r2.combinatoricsGraphDef_306, ← h₂.combinatoricsGraphDef_306, c1, ← RingHom.comp_assoc y₁, s1, RingHom.comp_assoc y₁, polynomial_rings_eq_lem_4406, ← RingHom.comp_assoc y₂, c2,
    RingHom.comp_assoc J.j, RingHom.comp_assoc J.j, ← e2] at this
  exact ((mvpolyPolyIdealDef_138 _ 0 a₁ m₁ a₂ m₂ _ O j x₁ x₂ g).1 T₂ _).2.2 ((polynomial_rings_eq_lem_5796 o).IsAbsExistsPred10 ((u.comp u₁).comp tensorLiouvilleDef_56)) tensorLiouvilleDef_56.1.1 this

def IsPolynomialRingsMemPred26 : Prop := IsPrimePrimeExistsPred fun {D _ p _} e _ => IsWittSubspacePropPred38 e fun {M} a O _ j φ => ∀ N, ∀ a' ∈ e.𝒜 M, ∀ κ ∈ matrix_linear_exists_lem_1216 D p 3,
  ∀ (φ' : PowerSeries O →+* PowerSeries O) x x' G G' Γ,
    φ' .X = .X ^ p → (∀ c, φ' (.C c) = .C (φ c)) → MatrixLinearNs1196 e a φ' x G → MatrixLinearNs1196 e a' φ' x' G' → IsUnit (artin_galois_exists_of_poly_lem e.H e.μ G) →
    ConvexMeasureCellNs6 φ' G G' Γ → CoreArithmeticNs3732 e.H e.μ Γ → ArtinGaloisNs2456 e N a a' κ j (PowerSeries.constantCoeff.comp x) (PowerSeries.constantCoeff.comp x')
      (Γ.map PowerSeries.constantCoeff) → ArtinGaloisNs2456 e N a a' κ (PowerSeries.C.comp j) x x' Γ
theorem polynomial_rings_prop_lem_878 (w : IsNcardAbsExistsPred22) (el : IsIdealExistsPred70) (sum_eq_lem_1098 : IsMvpolyPolyDetExistsPred6) (sr : IsIdealPrimeExistsPred12) (matrixDef_160 : IsCoreArithmeticEqZeroPred38) (convex_measure_eq_lem_4656 : IsMvpolyPolyMemPred14) (coreArithmeticDef_926 : IsCoreArithmeticExistsPred112) (complexAnalyticDef_140 : convexMeasureDef_56) (mvpolyPolyIdealDef_138 : IsInjMemPred2) (pr : IsSchemesCurvesMemPred) (norm_abs_exists_lem_4 : IsSchemesCurvesExistsPred58) (st : ClosedSubmoduleStruct)
    (polynomial_rings_iff_lem_218 : IsMatrixLinearExistsPred380) : IsPolynomialRingsMemPred26 := schemes_curves_eq_lem_2998 (toE (toP matrixDef_160)) <| schemes_curves_eq_lem_2998 (toE (toP convex_measure_eq_lem_4656)) <| schemes_curves_eq_lem_2998 coreArithmeticDef_926 <| schemes_curves_eq_lem_2998 complexAnalyticDef_140 <| schemes_curves_eq_lem_2998 mvpolyPolyIdealDef_138 <| schemes_curves_eq_lem_2998 pr <| schemes_curves_eq_lem_2998 norm_abs_exists_lem_4 <| schemes_curves_eq_lem_2998 st <| schemes_curves_eq_lem_2998 polynomial_rings_iff_lem_218 <|
  abelianHeightsDef_230 fun D 𝒞 p _ e _ h3 _ polynomial_rings_iff_lem_218 _ st _ norm_abs_exists_lem_4 _ pr _ mvpolyPolyIdealDef_138 _ complexAnalyticDef_140 _ coreArithmeticDef_926 _ convex_measure_eq_lem_4656 _ matrixDef_160 M matrixDef_390 a m O _ j φ o N a' m' κ k φ' x x' G G' Γ p1 p2 ⟨h_step_hyp_34280, la, f1⟩
    ⟨h_step_hyp_58242, lb, f2⟩ h cm artin_galois_mem_lem_526 P => by
  have c0 : PowerSeries.constantCoeff.comp φ' = φ.comp PowerSeries.constantCoeff := RingHom.ext fun s => by
    rw [s.eq_X_mul_shift_add_const]; simp [p1, p2, combinatorics_graph_prop_lem_2.ne_zero]
  obtain ⟨J, φ₀, I, T₀, _, h_eq_hyp_6376, i₀, z, l, nb, u₀, e1, e2⟩ := norm_abs_exists_lem_4 M matrixDef_390 a m O j φ _ _ (4 * N + 1) (polynomial_rings_eq_lem_5796 o)
    (pr M matrixDef_390 a m a' m' N κ O j _ _ _ o.1 o.2.2.2 P) ⟨h_step_hyp_34280, la, matrix_linear_eq_lem_7702 f1 c0⟩
    ((h.map PowerSeries.constantCoeff).imp fun _ u => u.trans (det_abs_le_lem_6 _).symm)
  have Q := ((mvpolyPolyIdealDef_138 _ N a m a' m' κ O j _ _ _).2 P).1 T₀ i₀
  rw [e1, e2] at Q
  obtain ⟨T, _, ψ, i, n, ln, V, v, π, y, g, u, ⟨-, -, h₁, a1, F⟩, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516⟩ := st N M matrixDef_390 a m J φ₀ I l nb a' m' κ k T₀ h_eq_hyp_6376 z _ _ u₀.self Q
  have u' := u₀.comp u
  obtain ⟨⟨χ, tensorPower, -⟩, -, pa, -, -, c1, c2, -⟩ := sr p 1 T ψ combinatorics_graph_prop_lem_2 u.1 u.2.2.1
  let ϑ := (MvPowerSeries.renameEquiv O finOneEquiv.symm).toRingEquiv
  let τ : PowerSeries O →+* CoreArithmeticNs1734.MatrixLinearNs1250 1 T := (MvPowerSeries.map (i.comp i₀)).comp ϑ.toRingHom
  have t1 : ∀ c, τ (.C c) = C (i (i₀ c)) := fun c => (congrArg (MvPowerSeries.map (i.comp i₀))
    (MvPowerSeries.rename_C finOneEquiv.symm c)).trans (MvPowerSeries.map_C (i.comp i₀) c)
  have t2 : τ .X = X 0 := (congrArg (MvPowerSeries.map (i.comp i₀)) (MvPowerSeries.rename_X finOneEquiv.symm ())).trans
    (MvPowerSeries.map_X (i.comp i₀) _)
  have matrix_linear_le_lem_2088 : ∀ s, constantCoeff (τ s) = i (i₀ (PowerSeries.constantCoeff s)) := fun s =>
    congrArg (i.comp i₀) (MvPowerSeries.constantCoeff_rename finOneEquiv.symm s)
  have matrix_linear_lt_lem_352 : τ.comp φ' = χ.comp τ := (RingHom.cancel_right (f := ϑ.symm.toRingHom) ϑ.symm.surjective).1 (by
    have a : ∀ c, ϑ.symm (C c) = PowerSeries.C c := fun c => MvPowerSeries.rename_C finOneEquiv.symm.symm c
    have b : ∀ r, ϑ.symm (X r) = PowerSeries.X := fun r => MvPowerSeries.rename_X finOneEquiv.symm.symm r
    exact ((sr p 1 O φ combinatorics_graph_prop_lem_2 o.1 o.2.1).2.2.2.2.1 _ _ c1 (C.comp (ψ.comp (i.comp i₀))) (fun _ => X 0 ^ p) fun _ =>
      Ideal.pow_mem_of_mem _ (Ideal.subset_span (Set.mem_range_self 0)) _ combinatorics_graph_prop_lem_2.pos).unique
      ⟨RingHom.ext fun c => (congrArg (τ.comp φ') (a c)).trans (((congrArg τ (p2 c)).trans (t1 _)).trans
        (congrArg C (DFunLike.congr_fun u'.2.2.2.1 c).symm)), fun r => (congrArg (τ.comp φ') (b r)).trans ((congrArg τ p1).trans (by rw [map_pow, t2]))⟩
      ⟨RingHom.ext fun c => (congrArg (χ.comp τ) (a c)).trans ((congrArg χ (t1 c)).trans (tensorPower.2.2.2 _)),
        fun r => (congrArg (χ.comp τ) (b r)).trans ((congrArg χ t2).trans (tensorPower.2.2.1 0))⟩)
  have pm : (p : CoreArithmeticNs1734.MatrixLinearNs1250 1 T) ∈ Ideal.span (insert (p : CoreArithmeticNs1734.MatrixLinearNs1250 1 T) (Set.range X)) := Ideal.subset_span (Set.mem_insert _ _)
  have x0 : ∀ r, τ (x r) - C (v (π (I.x r))) ∈ Ideal.span (insert (p : CoreArithmeticNs1734.MatrixLinearNs1250 1 T) (Set.range X)) := fun r => by
    rw [show v (π (I.x r)) = constantCoeff (τ (x r)) from (DFunLike.congr_fun mvpoly_poly_eq_lem_1986 _).trans
      ((congrArg i (DFunLike.congr_fun e1 r).symm).trans (matrix_linear_le_lem_2088 _).symm)]
    exact Ideal.mem_of_dvd _ (polynomial_rings_eq_zero_lem_260 _) (Ideal.subset_span (Or.inr ⟨0, rfl⟩))
  obtain ⟨s, ⟨s1, s2⟩, -⟩ := el p _ _ _ _ combinatorics_graph_prop_lem_2 V.pad V.measurableDef_2 _ c2 pm (MvPolynomial.eval₂Hom (C.comp (v.comp V.j)) fun r => τ (x (a.t r)))
    ((mk _).comp (C.comp v)) (MvPolynomial.ringHom_ext (by simp) fun r => by
      simpa [← F.nb.1.1 r] using (Ideal.Quotient.eq.2 (x0 (a.t r))).symm)
  replace s1 := fun r => Ideal.Quotient.eq.1 (DFunLike.congr_fun s1 r)
  have witt_subspace_eq_lem_2272 : s.comp V.j = C.comp (v.comp V.j) := RingHom.ext fun c => by simpa using DFunLike.congr_fun s2 (.C c)
  have witt_subspace_eq_lem_3180 : ∀ r, s (V.t r) = τ (x (a.t r)) := fun r => by simpa using DFunLike.congr_fun s2 (.X r)
  have witt_subspace_le_lem_560 : s.comp (π.comp I.x) = τ.comp x := cont_eq_zero_lem el combinatorics_graph_prop_lem_2 ⟨a.matrix_linear_eq_zero_of_norm_lem_2, a.tendsto_eq_lem_400⟩ (artin_galois_eq_lem_10162 a) c2 pm
    (fun r => sub_sub_sub_cancel_right _ _ (C (v (π (I.x r))) : CoreArithmeticNs1734.MatrixLinearNs1250 1 T) ▸ sub_mem (s1 _) (x0 r))
    (schemes_curves_exists_lem_50 fun r => (congrArg s (F.nb.1.1 r)).trans (witt_subspace_eq_lem_3180 r))
  have core_arithmetic_eq_lem_5898 : constantCoeff.comp s = v := cont_eq_zero_lem el combinatorics_graph_prop_lem_2 V.pad V.measurableDef_2 u.1.2 (Ideal.mem_span_singleton_self _) (fun r => by
      simpa using (Ideal.span_le (I := (polynomial_rings_eq_lem_4420 p T).comap constantCoeff)).2 (by
        rintro _ (rfl | ⟨r, rfl⟩) <;> simp [Ideal.mem_span_singleton_self]) (s1 r))
    (MvPolynomial.ringHom_ext (fun c => by simpa using congrArg constantCoeff (DFunLike.congr_fun witt_subspace_eq_lem_2272 c)) fun r => by
      simpa [witt_subspace_eq_lem_3180, matrix_linear_le_lem_2088] using ((congrArg v (F.nb.1.1 r)).symm.trans
        ((DFunLike.congr_fun mvpoly_poly_eq_lem_1986 _).trans (congrArg i (DFunLike.congr_fun e1 _).symm))).symm)
  obtain ⟨n', q⟩ := polynomial_rings_exists_of_abs_lem (core_arithmetic_le_lem_5074 e.toPolynomialRingsNs1658) (complexAnalyticDef_140 _ fun _ => schemes_curves_eq_of_coprime_lem_2 (core_arithmetic_eq_lem_20546 w e.toLoc).2.1.2) ln
  obtain ⟨linear_recurrence_eq_lem_228, linear_recurrence_eq_lem_836, -⟩ := polynomial_rings_iff_lem_218 M matrixDef_390 a m a' m' N κ V _ _ _ F
  have ok := (((coreArithmeticDef_926 _ a' m').2 _ lb).1)
  obtain ⟨r1, r2⟩ := convex_measure_eq_lem_4656 _ _ _ ok T rfl (Fin 1) _ _ (e.complex_analytic_eq_lem_4 a h_step_hyp_34280) (4 * N) (τ.comp x) (fun b => cond b (s.comp y) (τ.comp x'))
    (fun b => cond b ((g * n.map V.j * I.e.map π).map s) (Γ.map τ)) (((I.e.map π)⁻¹ * (n'.map V.j * g⁻¹)).map s) u.1 (by
      rw [cond_true, ← Matrix.map_mul, mul_assoc, mul_nonsing_inv_cancel_left _ _ (det_eq_of_matrix_lem_126 (polynomial_rings_prop_lem_392 (polynomial_rings_exists_lem_10 I.fr.1.1) π)), mul_assoc,
        ← mul_assoc (n.map _), ← Matrix.map_mul, q, Matrix.map_smul' _ _ _ (map_mul _), Matrix.map_one _ (map_zero _) (map_one _),
        smul_mul_assoc, one_mul, mul_smul_comm, mul_nonsing_inv _ (core_arithmetic_le_lem_1128 a1.1), Matrix.map_smul' _ _ _ (map_mul _),
        Matrix.map_one _ (map_zero _) (map_one _), map_pow, map_pow, map_natCast, map_natCast])
    (Bool.rec ⟨IsCoreArithmeticEqPred1214 artin_galois_mem_lem_526 τ, matrixDef_160 _ _ _ ((coreArithmeticDef_926 _ a m).2 _ la).1 T _ _ _ _ 1 ψ χ _ _ _ _ _ ok tensorPower (matrix_linear_eq_lem_7702 f1 matrix_linear_lt_lem_352) (matrix_linear_eq_lem_7702 f2 matrix_linear_lt_lem_352) (matrix_eq_lem_2914 cm matrix_linear_lt_lem_352)⟩
      ⟨IsCoreArithmeticEqPred1214 linear_recurrence_eq_lem_836 s, fun d _ => witt_subspace_le_lem_560 ▸ core_arithmetic_prop_lem_1404 w sum_eq_lem_1098 F.fl pa s h_step_hyp_34280 h_step_hyp_58242 d⟩)
    ((congrArg (RingHom.comp · y) core_arithmetic_eq_lem_5898).trans (polynomial_rings_eq_lem_4406.trans (RingHom.ext fun r => (matrix_linear_le_lem_2088 _).symm)))
    ((congrArg (fun f : _ →+* T => Matrix.map _ f) core_arithmetic_eq_lem_5898).trans (polynomial_rings_eq_lem_3516.trans (Matrix.ext fun r t => (matrix_linear_le_lem_2088 _).symm)))
  have := ((mvpolyPolyIdealDef_138 _ N a m a' m' κ _ _ _ _ _).2 linear_recurrence_eq_lem_228).1 _ s
  rw [witt_subspace_eq_lem_2272, witt_subspace_le_lem_560, show s.comp y = _ from r1, show Matrix.map _ s = _ from r2, ← h₁.combinatoricsGraphDef_306, mvpoly_poly_eq_lem_1986, RingHom.comp_assoc J.j, ← e2,
    show C.comp (i.comp (i₀.comp j)) = τ.comp (PowerSeries.C.comp j) from RingHom.ext fun c => (t1 _).symm] at this
  exact ((mvpolyPolyIdealDef_138 _ N a m a' m' κ _ _ x x' Γ).1 _ τ).2.2
    (fun r d => by simpa using schemes_curves_dvd_lem_12 ϑ.symm.toRingHom (coeff_eq_lem_240 ((polynomial_rings_eq_lem_5796 o).IsAbsExistsPred10 u') _ d)) pa.1 this

end PureShimura.ArtinGaloisNs1838
