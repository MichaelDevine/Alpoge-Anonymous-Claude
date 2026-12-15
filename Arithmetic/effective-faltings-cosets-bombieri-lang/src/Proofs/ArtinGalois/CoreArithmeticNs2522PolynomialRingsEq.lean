import Proofs.ArtinGalois.CoreArithmeticNs2522ArtinGaloisStruct642Part2
import Proofs.SchemesCurves.CoreArithmeticNs2522ArtinGaloisNs2078
import Proofs.CoreArithmetic.CoreArithmeticNs2522ArtinGalois112
import Proofs.ComplexAnalytic.CoreArithmeticNs2522PolynomialRingsEventually
import Proofs.MatrixLinear.CoreArithmeticNs2522MatrixLinearEqPart17

section

open ExplicitBounds.PolynomialRingsNs24 ExplicitBounds.ConvexMeasureNs1662 ExplicitBounds.ArtinGaloisNs2366
namespace CoreArithmeticNs2522

open Filter Topology MvPolynomial

theorem polynomial_rings_eq_of_discr_compact_lem {D E : Type} [NormedAddCommGroup D] [NormedSpace ℂ D]
    [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] {Δ : AddSubgroup D} {Λ : AddSubgroup E}
    (discrete : ∀ᶠ v in 𝓝 0, v ∈ Λ → v = 0) {K : Set D} (hK : IsCompact K) (cover : ∀ z, ∃ w ∈ K,
      z - w ∈ Δ)
    {G : D → E ⧸ Λ} (periodic : ∀ z, ∀ v ∈ Δ, G (z + v) = G z)
    (lift : ∀ w, ∃ P : D → E, AnalyticAt ℂ P w ∧ ∀ᶠ z in 𝓝 w, G z = P z) :
    ∃ T : D →L[ℂ] E, ∀ z, G z = G 0 + T z := by
  have statement_type_bridge {P Q : D → E} {w} (mvpoly_poly_eq_lem_1628 : ContinuousAt P w) (IsZmodLePred10 : ContinuousAt Q w) (hP : ∀ᶠ z in 𝓝 w,
    G z = P z)
      (hQ : ∀ᶠ z in 𝓝 w, G z = Q z) : fderiv ℂ P w = fderiv ℂ Q w := by
    have m : ∀ᶠ z in 𝓝 w, P z - Q z ∈ Λ :=
      (hP.and hQ).mono fun z hz => QuotientAddGroup.eq_iff_sub_mem.1 (hz.1.symm.trans hz.2)
    rw [← fderiv_add_const (f := Q) (P w - Q w)]
    refine Filter.EventuallyEq.fderiv_eq ?_
    filter_upwards [m, (tendsto_sub_nhds_zero_iff.2 (mvpoly_poly_eq_lem_1628.sub IsZmodLePred10).tendsto).eventually discrete] with z
      z₁ z₂
    exact eq_add_of_sub_eq' (sub_eq_zero.1 (z₂ (Λ.sub_mem z₁ m.self_of_nhds)))
  choose P absAbsDef_14 hP using lift
  have sum_ne_zero_of_abs_lem (w) : (fun z => fderiv ℂ (P z) z) =ᶠ[𝓝 w] fderiv ℂ (P w) := by
    filter_upwards [(absAbsDef_14 w).eventually_analyticAt, (hP w).eventually_nhds] with z z₁ z₂
    exact statement_type_bridge (absAbsDef_14 z).continuousAt z₁.continuousAt (hP z) z₂
  have d : Differentiable ℂ fun z => fderiv ℂ (P z) z := fun w =>
    (absAbsDef_14 w).fderiv.differentiableAt.congr_of_eventuallyEq (sum_ne_zero_of_abs_lem w)
  obtain ⟨T, hT⟩ :=
    d.exists_const_forall_eq_of_bounded ((hK.image d.continuous).isBounded.subset (by
    rintro _ ⟨z, rfl⟩
    obtain ⟨w, hw, m⟩ := cover z
    obtain ⟨v, rfl⟩ : ∃ v, z = w + v := ⟨z - w, by abel⟩
    have c : ContinuousAt (fun x => x + v) w := by fun_prop
    refine ⟨w, hw, (statement_type_bridge (absAbsDef_14 w).continuousAt ((absAbsDef_14 _).continuousAt.comp c) (hP w) ?_).trans
      (fderiv_comp_add_right v)⟩
    exact (c.eventually (hP (w + v))).mono fun x e => (periodic x v (by
      simpa using m)).symm.trans e))
  have lc : IsLocallyConstant fun z => G z - (T z : E ⧸ Λ) := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun w => ?_
    obtain ⟨r, r₀, hr⟩ :=
      Metric.eventually_nhds_iff_ball.1 ((absAbsDef_14 w).eventually_analyticAt.and (sum_ne_zero_of_abs_lem w))
    filter_upwards [hP w, Metric.ball_mem_nhds w r₀] with z z₁ z₂
    rw [z₁, (hP w).self_of_nhds, ← QuotientAddGroup.mk_sub, ← QuotientAddGroup.mk_sub]
    exact congrArg _ (Metric.isOpen_ball.is_const_of_fderiv_eq_zero (𝕜 := ℂ) (f := fun x =>
      P w x - T x)
      (convex_ball w r).isPreconnected
      (fun x hx => ((hr x hx).1.differentiableAt.sub T.differentiableAt).differentiableWithinAt)
      (fun x hx => by
        rw [fderiv_fun_sub (hr x hx).1.differentiableAt T.differentiableAt,
          (hr x hx).2.symm.trans (hT x),
          T.fderiv, sub_self, Pi.zero_apply]) z₂ (Metric.mem_ball_self r₀))
  exact ⟨T, fun z => eq_add_of_sub_eq (by simpa using lc.apply_eq_of_preconnectedSpace z 0)⟩

variable {g : ℕ} {ι : Type} [Fintype ι] {e : artinGaloisDef_782 →+* ℂ} {Λ : AddSubgroup (Fin g → ℂ)}
  {f : (Fin g → ℂ) → ι → ℂ} {σ : RingAut ℂ}

private theorem artin_galois_iff_lem_168 (h : SchemesCurvesNs270 e Λ f) {z z' w : Fin g →
    ℂ} (a : IsSchemesCurvesExistsPred74 f σ z w) : IsSchemesCurvesExistsPred74 f σ z' w ↔ z' - z ∈ Λ := by
  obtain ⟨c, a⟩ := a
  have c₀ := schemes_curves_ne_zero_lem_148 h a
  have a' (i) : σ (f z i) = c * f w i := congrFun a i
  rw [← h.inj]
  refine ⟨fun ⟨b, k⟩ => ⟨σ.symm (b / c), funext fun i => σ.injective ((congrFun k i).trans ?_)⟩,
    fun ⟨b, k⟩ => ⟨σ b * c, funext fun i => by simp [k, a', mul_assoc]⟩⟩
  simp [a', ← mul_assoc, c₀]

theorem artin_galois_eventually_lem_96 (h : SchemesCurvesNs270 e Λ f) {Z W : (Fin g → ℂ) → Fin g →
    ℂ} (IsConvexMeasureExistsPred82 : ∀ w, IsSchemesCurvesExistsPred74 f σ (Z w) w)
    (hW : ∀ z, IsSchemesCurvesExistsPred74 f σ z (W z)) (y : Fin 2 → Fin g → ℂ) :
      ∃ P : _ → Fin g → ℂ, AnalyticAt ℂ P y ∧
      ∀ᶠ x in 𝓝 y, (W (Z (x 0) + Z (x 1)) : _ ⧸ Λ) = P x := by
  obtain ⟨p, d, hom, ne, law⟩ :=
    h.schemes_curves_eq_lem_3394 h (.proj 0 + .proj 1 : (Fin 2 → Fin g → ℂ) →L[ℂ] Fin g → ℂ)
    (fun z hz => add_mem (hz 0) (hz 1)) (Z ∘ y)
  let F (x : Fin 2 → Fin g → ℂ) (i) :=
    eval₂ (σ.toRingHom.comp e) (fun s : Σ _ : Fin 2, ι => f (x s.1) s.2) (p i)
  have polynomial_rings_eq_lem_3844 : Differentiable ℂ F := differentiable_pi.2 fun i => diff_eq_of_mvpoly_poly_lem_24 _
    (v := fun (x : Fin 2 → Fin g → ℂ) (s : Σ _ : Fin 2, ι) => f (x s.1) s.2)
    (fun s => (differentiable_pi.1 h.diff s.2).comp (differentiable_apply s.1)) (p i)
  have polynomial_rings_le_lem_80 : AnalyticAt ℂ F y :=
    analytic_prop_of_diff_on_diff_lem isOpen_univ polynomial_rings_eq_lem_3844.differentiableOn y trivial
  choose c hc using IsConvexMeasureExistsPred82
  have conj (x : Fin 2 → Fin g → ℂ) (i) :
    σ (eval₂ e (fun s : Σ _ : Fin 2, ι => f (Z (x s.1)) s.2) (p i)) =
      (d.prod fun j n => c (x j) ^ n) * F x i := (eval₂_comp_left σ.toRingHom e _ (p i)).trans
    (schemes_curves_eq_of_mvpoly_poly_lem_28 _ (hom i) (x := fun j => f (x j)) (x' :=
      fun j i => σ (f (Z (x j)) i)) fun j => hc (x j))
  clear_value F
  have value (x : Fin 2 → Fin g → ℂ) : ∃ a : ℂ, F x = a • f (W (Z (x 0) + Z (x 1))) := by
    obtain ⟨a, ha⟩ := law (Z ∘ x)
    obtain ⟨b, hb⟩ := hW (Z (x 0) + Z (x 1))
    refine ⟨(d.prod fun j n => c (x j) ^ n)⁻¹ * (σ a * b), funext fun i => ?_⟩
    rw [Pi.smul_apply, smul_eq_mul, mul_assoc,
      eq_inv_mul_iff_mul_eq₀ (schemes_curves_ne_zero_lem_4 d fun j =>
      schemes_curves_ne_zero_lem_148 h (hc _)),
      ← conj, mul_assoc]
    exact (congrArg σ (congrFun ha i)).trans ((map_mul σ _ _).trans (congrArg _ (congrFun hb i)))
  have F₀ : F y ≠ 0 := fun z => ne (funext fun i => σ.injective ((conj y i).trans (by simp [z])))
  obtain ⟨a, ha⟩ := value y
  obtain ⟨P, q, absAbsDef_14, -, -, artin_galois_eq_lem_7100⟩ :=
    ComplexAnalyticNs28.convex_measure_exists_lem_112 ⟨h.diff, h.ne, h.core_arithmetic_eq_lem_19028, h.inj, h.matrix_linear_exists_lem_198⟩ (W (Z (y 0) + Z (y 1)))
    (left_ne_zero_of_smul (ha.symm.trans_ne F₀))
  rw [← ha] at absAbsDef_14 artin_galois_eq_lem_7100
  refine ⟨P ∘ F, absAbsDef_14.comp polynomial_rings_le_lem_80, ?_⟩
  filter_upwards [polynomial_rings_le_lem_80.continuousAt.eventually artin_galois_eq_lem_7100, polynomial_rings_le_lem_80.continuousAt.eventually_ne F₀] with x k x₀
  obtain ⟨b, hb⟩ := value x
  refine QuotientAddGroup.eq_iff_sub_mem.2 ((h.inj _ _).1 ⟨b⁻¹ * q (F x), ?_⟩)
  rw [mul_smul, Function.comp_apply, ← k ⟨_, b, hb⟩, hb,
    inv_smul_smul₀ (left_ne_zero_of_smul (hb.symm.trans_ne x₀))]

theorem polynomial_rings_prop_lem_1640 (h : SchemesCurvesNs270 e Λ f) (matrix_linear_mem_lem_2820 : ∀ z, ∃ w,
    IsSchemesCurvesExistsPred74 f σ z w) (combinatorics_graph_eq_lem_462 : ∀ w, ∃ z, IsSchemesCurvesExistsPred74 f σ z w)
    (origin : IsSchemesCurvesExistsPred74 f σ 0 0) : ∃ φ : _ ⧸ Λ →+ _ ⧸ Λ, IsSchemesCurvesPropPred30 f σ φ := by
  refine schemes_curves_prop_lem_876 h matrix_linear_mem_lem_2820 (fun z w z' w' a a' => ?_) fun _ _ => id
  choose W hW using matrix_linear_mem_lem_2820
  choose Z IsConvexMeasureExistsPred82 using combinatorics_graph_eq_lem_462
  have law {z z' u} (x : Fin 2 → Fin g → ℂ) (a : IsSchemesCurvesExistsPred74 f σ z (x 0))
    (a' : IsSchemesCurvesExistsPred74 f σ z' (x 1)) :
      IsSchemesCurvesExistsPred74 f σ (z + z') u ↔ (W (Z (x 0) + Z (x 1)) : _ ⧸ Λ) = u := by
    rw [QuotientAddGroup.eq_iff_sub_mem]
    refine schemes_curves_iff_lem_186 h ((artin_galois_iff_lem_168 h (hW _)).2 ?_)
    rw [add_sub_add_comm]
    exact add_mem ((artin_galois_iff_lem_168 h (IsConvexMeasureExistsPred82 _)).1 a) ((artin_galois_iff_lem_168 h (IsConvexMeasureExistsPred82 _)).1 a')
  obtain ⟨C, hC, cover⟩ := h.matrix_linear_exists_lem_198
  choose r hr cover using cover
  obtain ⟨T, hT⟩ := polynomial_rings_eq_of_discr_compact_lem (Δ := .pi Set.univ fun _ : Fin 2 => Λ)
    (ComplexAnalyticNs28.complex_analytic_eventually_lem ⟨h.diff, h.ne, h.core_arithmetic_eq_lem_19028, h.inj, h.matrix_linear_exists_lem_198⟩) (isCompact_univ_pi fun _ => hC)
    (fun x => ⟨r ∘ x, fun j _ => hr _, fun j _ => cover _⟩)
    (fun x v core_arithmetic_eq_lem_15176 => (law (x + v) ((schemes_curves_iff_lem_186 h (IsConvexMeasureExistsPred82 _)).2 (by
      simpa using core_arithmetic_eq_lem_15176 0 trivial))
      ((schemes_curves_iff_lem_186 h (IsConvexMeasureExistsPred82 _)).2 (by
        simpa using core_arithmetic_eq_lem_15176 1 trivial))).1 (hW _)) (artin_galois_eventually_lem_96 h IsConvexMeasureExistsPred82 hW)
  have zero := (law (u := 0) 0 origin origin).1 (by rwa [add_zero])
  have left := (law (u := w) ![w, 0] a origin).1 (by rwa [add_zero])
  have right := (law (u := w') ![0, w'] origin a').1 (by rwa [zero_add])
  rw [hT, zero, QuotientAddGroup.mk_zero, zero_add] at left right
  rw [law ![w, w'] a a', hT, zero, QuotientAddGroup.mk_zero, zero_add, QuotientAddGroup.mk_add,
    ← left, ← right,
    ← QuotientAddGroup.mk_add, ← map_add]
  simp

end CoreArithmeticNs2522

end

section

open ExplicitBounds.AbelianVariety ExplicitBounds.SchemesCurvesGaloisNs ExplicitBounds.ArtinGaloisNs2366
namespace CoreArithmeticNs2522

theorem core_arithmetic_iff_lem_906 (K : schemesCurvesDef_174) [NumberField K] {e : ArtinGaloisStruct462 →+* ℂ} {g m : ℕ}
    {f : (Fin g → ℂ) → Fin m → ℂ} {Λ}
    (h : ComplexAnalyticNs28 f Λ) (alg : ∀ (n : ℕ) z, n ≠ 0 → n • z ∈ Λ → ∃ y, PolynomialRingsRepresentsNs e y (f z))
    (schemes_curves_eq_lem_248 : ∀ σ : schemesCurvesDef_498 (e '' K),
      (∃ a : ℂ, σ.1 ∘ f 0 = a • f 0) ∧ ∀ z, ∃ z', ∃ a : ℂ, σ.1 ∘ f z = a • f z') :
    ∃ (A : SchemesCurvesStruct128 K) (F : SchemesCurvesNs684 A e g) (c : WittSubspaceNs1084 A.X (Fin m)) (T : (Fin g →
      ℂ) ≃ₗ[ℂ] (Fin g → ℂ)),
      (∀ z, F.exp (T z) = 0 ↔ z ∈ Λ) ∧ (∀ y z, PolynomialRingsRepresentsNs e y (f z) → ∃ P,
        SchemesCurvesGaloisNs2.schemesCurvesDef_528 A e rfl P = F.exp (T z)) ∧
        (∀ (P : SchemesCurvesStruct194 A) y z, SchemesCurvesGaloisNs2.schemesCurvesDef_528 A e rfl P = F.exp (T z) →
          (c.SchemesCurvesNs414 P.schemesCurvesDef y ↔ PolynomialRingsRepresentsNs e y (f z))) ∧
        ∀ (P : SchemesCurvesStruct194 A) (y : Fin m → ArtinGaloisStruct462) (s : primeDef_36 K),
          c.SchemesCurvesNs414 P.schemesCurvesDef y →
          (s • P = P ↔ ∀ i j, s.1 (y i / y j) = y i / y j) := by
  have tor : SchemesCurvesNs270 e Λ f := ⟨h.1, h.2, h.4, h.3, h.5, fun z n n₀ k =>
    (alg n z n₀ k).elim fun y ⟨c, _, q⟩ => ⟨c, y, q⟩⟩
  obtain ⟨B, c, u, hu⟩ := tor.surj_exists_lem_12 K fun σ hσ => by
    let τ : schemesCurvesDef_498 (e '' K) := ⟨σ, by rintro _ ⟨x, hx, rfl⟩; exact hσ x hx⟩
    refine polynomial_rings_prop_lem_1640 tor (schemes_curves_eq_lem_248 τ).2 (fun w => ?_) (schemes_curves_eq_lem_248 τ).1
    obtain ⟨z, a, q⟩ := (schemes_curves_eq_lem_248 τ⁻¹).2 w
    refine ⟨z, (σ a)⁻¹, funext fun i => ?_⟩
    rw [Pi.smul_apply, smul_eq_mul,
      eq_inv_mul_iff_mul_eq₀ ((map_ne_zero σ).2 (schemes_curves_ne_zero_lem_148 tor q)), ← map_mul]
    exact (congrArg σ (congrFun q i)).symm.trans (σ.apply_symm_apply _)
  obtain rfl : schemesCurvesDef_674 ⟨B.X, B.grp, B.proper, B.integral⟩ = g :=
    (hu.finrank_eq_lem_102 tor).trans (by simp)
  obtain ⟨F⟩ := ((matrix_linear_eq_lem_10028 K).2 ⟨B.X, B.grp, B.proper, B.integral⟩ e).1
  obtain ⟨T, hT⟩ :=
    hu.schemes_curves_eq_lem_3046 tor (w := F.exp) ⟨F.val_fld_6328.1, F.val_fld_6328.2, F.val_fld_6328.3, F.val_fld_6328.4⟩
  have rep (z) : F.exp (T.symm.toLinearEquiv z) = u z := (hT _).trans (congrArg u (by simp))
  refine ⟨⟨B.X, B.grp, B.proper, B.integral⟩, F, ⟨c.U, c.t, c.mvpolyPolyIdealDef_66, c.cover, c.one, c.inf, c.mul,
    c.gen⟩,
    T.symm.toLinearEquiv, fun z => ?_, fun y z ⟨a, _, q⟩ => ?_, fun P y z hP =>
      ⟨fun k => ?_, fun ⟨a, a₀, q⟩ => ?_⟩,
    fun P y s (k : c.SchemesCurvesNs540 P.schemesCurvesDef y) => ?_⟩
  · rw [rep]
    exact SetLike.ext_iff.1 hu.ker _
  · rw [rep]
    exact (hu.schemes_curves_iff_lem_224 z).2 ⟨a, y, q⟩
  · obtain ⟨a, q⟩ :=
      ((hP.trans (rep z)).symm ▸ hu.co z).schemes_curves_eq_lem_2854.1 (SchemesCurvesNs208.SchemesCurvesNs540.map c e k)
    exact ⟨(a : ℂ)⁻¹, inv_ne_zero a.ne_zero, (eq_inv_smul_iff₀ a.ne_zero).2 q.symm⟩
  · obtain ⟨Q, hQ, hQ'⟩ :=
      SchemesCurvesNs208.SchemesCurvesNs540.core_arithmetic_prop_lem_28 c (algebraMap K ArtinGaloisStruct462) e (P := (u z).schemesCurvesDef_356)
      ((hu.co z).schemes_curves_eq_lem_2854.2 ⟨Units.mk0 a⁻¹ (inv_ne_zero a₀), (eq_inv_smul_iff₀ a₀).2 q.symm⟩)
    obtain rfl : Q = P :=
      schemes_curves_eq_of_inj_lem_12 B e ((SchemesCurvesPointsNs2.ext hQ').trans (hP.trans (rep z)).symm)
    exact hQ
  · have k' : c.SchemesCurvesNs540 (s • P).schemesCurvesDef fun i => s.1 (y i) :=
      SchemesCurvesNs208.SchemesCurvesNs540.map c (s.1 : ArtinGaloisStruct462 →+* ArtinGaloisStruct462) k
    refine ⟨fun q i j => ?_, fun q => SchemesCurvesNs208.SchemesCurvesNs540.ext c (P := (s • P).schemesCurvesDef_356)
      (Q := P.schemesCurvesDef_356) k' ?_⟩
    · obtain ⟨a, ha⟩ := k.schemes_curves_eq_lem_2854.1 (q ▸ k')
      rw [map_div₀, congrFun ha i, congrFun ha j]
      exact mul_div_mul_left _ _ a.ne_zero
    · obtain ⟨j, -, u, -⟩ := id k
      refine k.schemes_curves_eq_lem_2854.2 ⟨Units.mk0 _ (div_ne_zero ((map_ne_zero s.1).2 u.ne_zero) u.ne_zero),
        funext fun i => ?_⟩
      have := q i j
      rw [map_div₀, div_eq_iff ((map_ne_zero s.1).2 u.ne_zero)] at this
      exact this.trans (div_mul_comm ..)

end CoreArithmeticNs2522

end

section

open ExplicitBounds.SchemesCurvesGaloisNs ExplicitBounds.TorusFourierNs22
namespace CoreArithmeticNs2522

open Matrix NumberField IntermediateField

def CoreArithmeticNs2390 (n : ℕ) (u : ArtinGaloisStruct462) (v : Set ArtinGaloisStruct462) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (ι : ArtinGaloisStruct462 →+* PadicAlgCl p),
  n < p → ∃ z ∈ v, z ≠ 0 ∧ ‖ι u‖ ≤ ‖ι z‖

def IsAbsExistsPred264 (n : ℕ) {g : ℕ} (y : CoreArithmeticStruct10 (Fin g) 8 → ArtinGaloisStruct462) : Prop :=
  ∀ a b : CoreArithmeticStruct10 (Fin g) 8,
    CoreArithmeticNs2390 n (y a) (y '' {b' | ∃ t, coreArithmeticDef_2590 b' = coreArithmeticDef_2590 b + 2 • t})

def IsPrimeLtPred12 (n : ℕ) (z : ArtinGaloisStruct462) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (ι : ArtinGaloisStruct462 →+* PadicAlgCl p) (γ : RingAut ArtinGaloisStruct462),
  n < p → IsPrimePropPred28 ι 1 γ → γ z = z

def IsArtinGaloisExistsPred12 {g N M s : ℕ} (w : CoreArithmeticStruct10 (Fin g) s → CoreArithmeticStruct10 (Fin g) N → ArtinGaloisStruct462) : Prop :=
  ∃ (e : ArtinGaloisStruct462 →+* ℂ) (Ω : _) (κ : ℂ),
  ComplexAnalyticNs12 Ω ∧ κ ≠ 0 ∧ ∀ l b, core_arithmetic_nonempty_lem N Ω (core_arithmetic_eq_lem_118 M (coreArithmeticDef_2590 l)) b = κ * e (w l b)

structure ArtinGaloisNs2698 (g k m : ℕ) where
  classes : Set (CoreArithmeticStruct10 (Fin g) k)
  table : CoreArithmeticStruct10 (Fin g) (16 * k * artinGaloisDef_112 g k) → CoreArithmeticStruct10 (Fin g) (16 * k) → ArtinGaloisStruct462
  matrixMatrixDef_44 : CoreArithmeticStruct10 (Fin g) 8 → ArtinGaloisStruct462
  value : Fin m → CoreArithmeticStruct10 (Fin g) (16 * k * artinGaloisDef_112 g k) → ArtinGaloisStruct462
  origin : Fin m → ArtinGaloisStruct462
  forms : List ((Fin (wittSubspaceDef_174 g (16 * k)) → Fin m) → ArtinGaloisStruct462)

namespace ArtinGaloisNs2698

variable {g k m : ℕ} (c : ArtinGaloisNs2698 g k m)

def IsArtinGaloisMemPred54 (b : CoreArithmeticStruct10 (Fin g) (16 * k)) : Prop :=
  ∀ a ∈ c.classes, (k : ℤ) ∣ (coreArithmeticDef_2590 b).1 ⬝ᵥ (coreArithmeticDef_2590 a).2 - (coreArithmeticDef_2590 b).2 ⬝ᵥ
    (coreArithmeticDef_2590 a).1

structure CoreArithmeticModelNs (K : schemesCurvesDef_174) (n : ℕ) : Prop where
  ne_zero : k ≠ 0
  zero_mem : ∃ a ∈ c.classes, coreArithmeticDef_2590 a = 0
  core_arithmetic_prop_of_inj_lem_36 : IsArtinGaloisExistsPred12 (M := artinGaloisDef_112 g k) c.table
  matrix_linear_eq_zero_of_matrix_sum_lem : Submodule.span ArtinGaloisStruct462 (Set.range c.value) = Submodule.span ArtinGaloisStruct462 ((fun b l =>
    c.table l b) '' {b | c.IsArtinGaloisMemPred54 b})
  kernel : ∀ v, (∀ l, ∑ μ, v μ * ∏ j, c.value (μ j) l = 0) ↔
    v ∈ Submodule.span ArtinGaloisStruct462 {Q | Q ∈ c.forms}
  nat_deg_ne_zero_of_coeff_lem : (∀ i, c.origin i ∈ K) ∧ ∀ Q ∈ c.forms, ∀ μ, Q μ ∈ K
  zero : ∀ l, coreArithmeticDef_2590 l = 0 → (∀ i, c.value i l = c.origin i) ∧
    ∀ b b', coreArithmeticDef_2590 b' = (2 * k) • coreArithmeticDef_2590 b → c.table l b' = c.matrixMatrixDef_44 b
  core_arithmetic_eq_of_log_prime_lem : IsAbsExistsPred264 n c.matrixMatrixDef_44
  discr_log_prime_le_lem : ∀ l, ∀ a ∈ c.classes, ∀ t,
    coreArithmeticDef_2590 l = (4 * artinGaloisDef_112 g k) • (coreArithmeticDef_2590 a + k • t) →
    ∀ i j, IsPrimeLtPred12 n (c.value i l / c.value j l)

def ConvexMeasurePermNs (H : ℕ) : Prop :=
  k + m + c.forms.length ≤ H ∧ ∀ z, (∃ l b, c.table l b = z) ∨ (∃ i l, c.value i l = z) ∨
  (∃ Q ∈ c.forms, ∃ μ, Q μ = z) → ∃ P : Polynomial ℤ, P ≠ 0 ∧ P.natDegree ≤ H ∧
    (∀ i, (P.coeff i).natAbs ≤ H) ∧
    Polynomial.aeval z P = 0

def ArtinGaloisNs138 {K : schemesCurvesDef_174} (A : SchemesCurvesStruct128 K) : Prop :=
  ∃ ch : WittSubspaceNs1084 A.X (Fin m), ch.SchemesCurvesNs414 (0 : SchemesCurvesStruct194 A).schemesCurvesDef c.origin ∧
  ∀ y : Fin m → ArtinGaloisStruct462, (∃ P : SchemesCurvesStruct194 A, ch.SchemesCurvesNs414 P.schemesCurvesDef y) ↔ y ≠ 0 ∧
    ∀ Q ∈ c.forms, ∑ μ, Q μ * ∏ j, y (μ j) = 0

end ArtinGaloisNs2698

def IsArtinGaloisIffPred42 : Prop :=
  ∀ (K : schemesCurvesDef_174) [NumberField K] (A : SchemesCurvesStruct128 K) (e : ArtinGaloisStruct462 →+* ℂ) g
  (F : SchemesCurvesNs684 A e g) Ω k n
  (y : CoreArithmeticStruct10 (Fin g) 8 → ArtinGaloisStruct462), 2 ≤ n → k ≠ 0 → CombinatoricsGraphNs90 F.exp.ker Ω k →
    PolynomialRingsRepresentsNs e y (matrixMatrixDef_44 8 Ω) →
  (IsArtinGaloisLePred30 g n A ↔ IsAbsExistsPred264 n y ∧
    ∀ (w : primeSpectrumDef_50 K) (E : IsWittSubspaceExistsPred246 w) (s : primeDef_36 K) (P : SchemesCurvesStruct194 A), n < E.p →
    IsPrimePropPred28 E.e 1 s.1 → 4 • P = 0 → s • P = P)

def IsSubmoduleMemPred6 : Prop :=
  ∀ (g k : ℕ) (C : Type) [AddCommGroup C] Γ (X : CombinatoricsGraphNs30 g k C Γ) F, X.CoreArithmeticNs218 F →
  F ∈ Submodule.span ℂ (Set.range X.matrix_linear_prop_lem_16)

def IsDiscrPrimeIffPred : Prop := ∀ (L : schemesCurvesDef_174) [NumberField L] (n : ℕ),
  (∀ z ∈ L, IsPrimeLtPred12 n z) ↔ ∀ p : ℕ, p.Prime → n < p → ¬ (p : ℤ) ∣ discr L

end CoreArithmeticNs2522

end
