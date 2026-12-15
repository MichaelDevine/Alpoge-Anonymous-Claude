import Proofs.MatrixLinear.XMatrixLinearExistsPart2

set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs1734.X
open Matrix PolynomialRingsNs280 K CoreArithmeticNs2402 IsLocalRing
open CoreArithmeticNs3762 (ArtinGaloisNs3002 mvpoly_poly_eq_lem_4 coeff_deg_sum_mem_lem ComplexAnalyticNs64 Over)
open MatrixLinearNs1452.CoreArithmeticNs1874 (combinatorics_graph_mem_lem_60)
variable {D : PolynomialRingsNs280} {𝒞 : D.LinearRecurrenceNs6} {p : ℕ} [Fact p.Prime] {e : ConvexMeasureNs1330 D 𝒞 p} {L L' M d : ℕ} {a : ComplexAnalyticNs64 e.w 𝒞 e.s L}
  {a' : ComplexAnalyticNs64 e.w 𝒞 e.s L'} {η : a'.R →+* a.R} {g : GL (Fin e.s.N) a.R} {α : CoreArithmeticNs1920 D.n ℚ} {P P' Q : ArtinGaloisNs1088 e} {b h h' : CoreArithmeticNs1920 e.s.N e.K}
  {G G₀ k : CoreArithmeticNs1920 e.s.N e.W} {x : a.R →+* e.W}
theorem core_arithmetic_prop_lem_792 (h3 : 3 < p) (l : 3 ∣ L) (u : ArtinGaloisNs3002 D D d α) (o : Over a a' η g α) (w : IsSubmoduleLtPred2 a P x h k) (y : P'.y = mvpoly_poly_eq_lem_4 α P.y)
    (z : P'.E * coeff_deg_sum_mem_lem α = P.E) : IsSubmoduleLtPred2 a' P' (x.comp η) h (k * g⁻¹.1.map x) := by
  obtain ⟨E, w, t⟩ := w
  obtain ⟨E', w', s⟩ := matrix_linear_exists_lem_206 h3 l o w
  refine ⟨E', y ▸ w', matrix_eq_lem_1650 u ?_⟩
  rw [z, t, Matrix.mul_assoc _ E', s, ← Matrix.mul_assoc]
  exact congrArg (· * E) ((congrArg e.C (by rw [mul_assoc, ← Matrix.map_mul, mul_assoc, matrix_linear_eq_lem_2140, mul_one])).trans
    (nat_deg_eq_lem e.toLoc _ ((g.1.map x).map e.W.subtype)))
theorem core_arithmetic_prop_lem_556 (h3 : 3 < p) (l : 3 ∣ L) (l' : 3 ∣ L') (o : Over a a' η g 1) {E} (v : a.ArtinGaloisNs2186 (e.ι.comp x) P.y E)
    (w : IsSubmoduleLtPred2 a' P (x.comp η) h k) : IsSubmoduleLtPred2 a P x h (k * g.1.map x) := by
  obtain ⟨E', w, t⟩ := w
  exact ⟨E, v, by rw [t, matrix_linear_eq_lem_12972 h3 l' (matrix_linear_eq_lem_6796 h3 l o v) w, Matrix.map_mul, ← mul_assoc, nat_deg_eq_lem _ (_ * _), Matrix.mul_assoc]; rfl⟩
theorem core_arithmetic_eq_lem_10190 (z : b * h.map e.σ * G₀.map e.W.subtype = (p : e.K) • h) (c : ConvexMeasureCellNs6 e.artinGaloisDef_1360 G G₀ k) :
    b * (h * k.map e.W.subtype).map e.σ * G.map e.W.subtype = (p : e.K) • (h * k.map e.W.subtype) := by
  rw [← smul_mul_assoc, ← z, mul_assoc _ _ (k.map _), ← Matrix.map_mul, c, Matrix.map_mul, Matrix.map_mul, matrix_linear_eq_lem_250]
  simp only [mul_assoc]
theorem IsCoreArithmeticEqPred2 {F : Type} [Field F] [CharZero F] : IsUnit (2 : F) := two_ne_zero.isUnit
theorem abs_mem_lem_262 (u : h ∈ MatrixLinearNs1452.G e.H ⊤ ⊤) : h.map e.σ ∈ MatrixLinearNs1452.G e.H ⊤ ⊤ := combinatorics_graph_mem_lem_60 e.σ.toRingHom IsCoreArithmeticEqPred2 (fun _ _ => trivial) u
theorem artinGaloisDef_1138 (u : h ∈ MatrixLinearNs1452.G e.H ⊤ e.W.toSubring) : h ∈ MatrixLinearNs1452.G e.H ⊤ ⊤ := combinatorics_graph_mem_lem_60 (.id _) IsCoreArithmeticEqPred2 (fun _ _ => trivial) u
theorem matrix_abs_eq_lem_44 (u : b ∈ MatrixLinearNs1452.G e.H ⊤ ⊤) (w : e.CoreArithmeticNs2910 ⊤ b h G) (N : ℕ) : e.CoreArithmeticNs2910 ⊤ b (e.mvpolyPolyMvpolyDef_246 b N h) (G.map (e.artinGaloisDef_1360 ^ N : _ →+* _)) := by
  induction N with
  | zero => exact w
  | succ N i =>
    refine ⟨mul_mem u (abs_mem_lem_262 i.1), prime_eventually_lem_4 w.2.1 _, ?_⟩
    rw [← artin_galois_eq_lem_4024, matrix_linear_eq_lem_250, mul_assoc, ← Matrix.map_mul, Loc.mvpolyPolyMvpolyDef_246, i.2.2, ← mul_smul_comm]
    congr 1; ext; simp
theorem convex_measure_eq_of_zmod_lem_38 (t : Eq P Q) (f : MatrixLinearNs718 P h b) : MatrixLinearNs718 Q h b := let ⟨k, u, v, w⟩ := f; ⟨k, u, v, tensor_liouville_iff_lem_72 t w⟩
theorem core_arithmetic_exists_lem_1330 (f : MatrixLinearNs718 P h b) : ∃ Q, Eq P Q ∧ Q.a ∈ matrix_linear_exists_lem_1216 D p 3 := let ⟨_, _, _, _, _, _, ⟨_, _, Q, u, v, _⟩, _⟩ := f; ⟨Q, u, v⟩
theorem core_arithmetic_eq_lem_22374 (f : MatrixLinearNs718 P h b) : P.ConvexMeasureSitesNs2 := let ⟨_, _, _, _, _, _, t, _⟩ := f; t.2.1
def IdealStruct8 (e : ConvexMeasureNs1330 D 𝒞 p) : Prop := ∀ (A : Type) [CommRing A] [IsLocalRing A] (_ : e.W →+* A) (g : CoreArithmeticNs1920 e.s.N A),
  IsArtinGaloisNeZeroPred6 e.H ⊤ g → MatrixLinearNs1452.IsIdealMemPred4 (maximalIdeal A) g 1 → g ∈ MatrixLinearNs1452.G e.H ⊤ ⊤
theorem core_arithmetic_eq_lem_10180 (w : IsNcardAbsExistsPred22) (n : IsIdealMemPred14) : PolynomialRingsNs1928 IdealStruct8 := (matrix_linear_exists_lem_1078 n).mono fun _ ⟨_, l, u⟩ A _ _ j => u A (linear_recurrence_exists_lem_90 w l j fun _ => trivial)
def IsCoreArithmeticMemPred60 {X : Prop} {S : MatrixLinearNs776} (_ : X = PolynomialRingsNs1928 S) (e : ConvexMeasureNs1330 D 𝒞 p) : Prop := S e
namespace WittSubspaceNs754
variable (κ : WittSubspaceNs754 e)
include κ
theorem core_arithmetic_prop_lem_1208 (u : h ∈ MatrixLinearNs1452.G e.H ⊤ ⊤) (z : b * h.map e.σ * G₀.map e.W.subtype = (p : e.K) • h)
    (z' : b * (h * k.map e.W.subtype).map e.σ * G.map e.W.subtype = (p : e.K) • (h * k.map e.W.subtype)) : ConvexMeasureCellNs6 e.artinGaloisDef_1360 G G₀ k := by
  have i : IsUnit (b * h.map e.σ) := .of_mul_eq_one (G₀.map e.W.subtype * ((p : e.K)⁻¹ • h⁻¹)) (by
    rw [← mul_assoc, z, smul_mul_smul_comm, mul_inv_cancel₀ (Nat.cast_ne_zero.2 combinatorics_graph_prop_lem_2.ne_zero), (κ.convexMeasureDef_680 u).1, one_smul])
  refine Matrix.map_injective (f := e.W.subtype) Subtype.val_injective (i.mul_left_cancel ?_)
  simp only [Matrix.map_mul, ← mul_assoc, matrix_linear_eq_lem_250] at z' ⊢
  rw [z, z', smul_mul_assoc]
theorem core_arithmetic_exists_of_coprime_lem_6 (f : MatrixLinearNs718 P h b) (w : e.CoreArithmeticNs2910 ⊤ b h G₀) (u : P.a ∈ matrix_linear_exists_lem_1216 D p 3) (c : M.Coprime p) {a : ComplexAnalyticNs64 e.w 𝒞 e.s (3 * M ^ 2)}
    (ha : a ∈ e.𝒜 _) {x E} (o : a.ArtinGaloisNs2186 x P.y E) : ∃ x₀ k, x = e.ι.comp x₀ ∧ IsSubmoduleLtPred2 a P x₀ h k ∧ IsIdealExistsPred74 a e.artinGaloisDef_1360 G₀ x₀ k := by
  obtain ⟨k, mk, matrix_linear_le_lem_842, -, c₃, x₃, t, φ, G, l, fb, z⟩ := f
  obtain ⟨-, k, rfl, abelian_heights_le_lem_112⟩ := κ.IsConvexMeasureExistsPred54 mk
  have W₀ : IsSubmoduleLtPred2 c₃ P x₃ h k := matrix_linear_exists_lem_968 κ.core_arithmetic_eq_lem_106 t u
  have F₀ : IsIdealExistsPred74 c₃ e.artinGaloisDef_1360 G₀ x₃ k := ⟨φ, l, abelian_heights_le_lem_112, fun i j s => Subtype.ext (matrix_linear_le_lem_842 i j s), G, fb, κ.core_arithmetic_prop_lem_1208 w.1 w.2.2 z⟩
  have c1 := Nat.coprime_one_left p
  have core_arithmetic_le_lem_1308 := dvd_mul_right 3 (M ^ 2)
  obtain ⟨E₀, h_eq_hyp_7248, -⟩ := id W₀
  obtain ⟨a₁, h₁, x₁, η₁, g₁, E₁, o₁, s₁, v₁⟩ := matrix_linear_exists_of_coprime_lem_4 (M := 1) (L := 3 * M ^ 2) (b := c₃) t.1 rfl c1 c (matrix_iff_lem_14 (artin_galois_eq_lem_4242 c)) (matrix_linear_mem_lem_128 o)
    ((matrix_linear_ne_zero_lem_240 P.y).symm ▸ h_eq_hyp_7248)
  obtain ⟨a₂, h₂, η, η₂, g, g₂, x₂, v, v₂, rfl, rfl, E₂, o₂⟩ := e.val_fld_2590.meet _ a ha a₁ h₁ _ _ _ _ _ o o₁
  obtain ⟨x₁, s⟩ := κ.matrix_linear_exists_lem_774 h₁ t.1 v₁ s₁
  obtain ⟨x₂, rfl⟩ := κ.matrix_linear_exists_lem_774 h₂ h₁ v₂ s
  obtain rfl : (x₂.comp η₂).comp η₁ = x₃ := RingHom.ext fun r => inj_eq_lem_352 _ (DFunLike.congr_fun s₁ r)
  exact ⟨x₂.comp η, _, rfl, core_arithmetic_prop_lem_792 κ.core_arithmetic_eq_lem_106 core_arithmetic_le_lem_1308 complex_analytic_ne_zero_lem_18 v (core_arithmetic_prop_lem_556 κ.core_arithmetic_eq_lem_106 core_arithmetic_le_lem_1308 core_arithmetic_le_lem_1308 v₂ o₂ (core_arithmetic_prop_lem_556 κ.core_arithmetic_eq_lem_106 core_arithmetic_le_lem_1308 dvd_rfl v₁ o₁ W₀)) (matrix_linear_ne_zero_lem_240 _).symm
    (by rw [matrix_mem_lem_142, Matrix.mul_one]), κ.matrix_det_mem_lem_8 h₂ κ.matrix_linear_eq_lem_7568 κ.ideal_mem_lem_64 ha c1 complex_analytic_ne_zero_lem_18 v ((κ.matrix_linear_iff_lem_94 h₂ κ.matrix_linear_eq_lem_7568 κ.ideal_mem_lem_64 h₁ c1 complex_analytic_ne_zero_lem_18 v₂).2
      ((κ.matrix_linear_iff_lem_94 h₁ κ.matrix_linear_eq_lem_7568 κ.ideal_mem_lem_64 t.1 c1 complex_analytic_ne_zero_lem_18 v₁).2 F₀))⟩
theorem core_arithmetic_exists_lem_270 (f : MatrixLinearNs718 P h b) : ∃ G, e.CoreArithmeticNs2910 ⊤ b h G := by
  obtain ⟨k, mk, matrix_linear_le_lem_842, log_height_discr_finrank_exists_lem, c, x, t, φ, G, l, fb, z⟩ := f
  obtain ⟨mk', k, rfl, abelian_heights_le_lem_112⟩ := κ.IsConvexMeasureExistsPred54 mk
  obtain ⟨g, complex_analytic_eq_lem_432, s⟩ := κ.ideal_eq_lem_368 t.1 κ.matrix_linear_eq_lem_7568 κ.ideal_mem_lem_64 ⟨φ, l, fb⟩
  have i : h * k.map e.W.subtype * k⁻¹.map e.W.subtype = h := by rw [sum_iff_lem_76 (det_eq_of_matrix_lem_126 abelian_heights_le_lem_112), mul_assoc, (κ.convexMeasureDef_680 (artinGaloisDef_1138 mk)).1, mul_one]
  have q := (κ.tac_step_4 κ.matrix_linear_eq_lem_7568).witt_subspace_eq_lem_622 (p := p) (IsCoreArithmeticEqPred1214 (g := k) (fun i j s => Subtype.ext (matrix_linear_le_lem_842 i j s)) e.artinGaloisDef_1360)
  refine ⟨k.map e.artinGaloisDef_1360 * G * k⁻¹, i ▸ mul_mem log_height_discr_finrank_exists_lem (sum_iff_lem_76 (det_eq_of_matrix_lem_126 abelian_heights_le_lem_112) e.W.subtype ▸ artinGaloisDef_1138 mk'),
    ⟨_, linear_recurrence_eq_lem_954 (linear_recurrence_eq_lem_954 ((κ.tac_step_4 κ.matrix_linear_eq_lem_7568).matrix_linear_eq_lem_12074 κ.matrix_linear_eq_lem_7568.1 (polynomial_rings_prop_lem_392 abelian_heights_le_lem_112 _) q) complex_analytic_eq_lem_432) (linear_recurrence_eq_lem_872 abelian_heights_le_lem_112), by rw [s, ← mul_assoc, q]; simp only [mul_assoc]⟩,
    i ▸ core_arithmetic_eq_lem_10190 z (matrix_eq_lem_2070 (nonsing_inv_mul_cancel_right _ _ (det_eq_of_matrix_lem_126 abelian_heights_le_lem_112)) (det_eq_of_matrix_lem_126 abelian_heights_le_lem_112))⟩
variable (red : IsCoreArithmeticMemPred60 (rfl : IsArtinGaloisExistsPred504 = PolynomialRingsNs1928 _) e) (core_arithmetic_eq_lem_1400 : IsCoreArithmeticMemPred60 (rfl : IsCoreArithmeticExistsPred52 = PolynomialRingsNs1928 _) e)
include core_arithmetic_eq_lem_1400
theorem core_arithmetic_mem_lem_870 (f : MatrixLinearNs718 P h b) : b ∈ MatrixLinearNs1452.G e.H ⊤ ⊤ := by
  obtain ⟨k, -, -, m⟩ := f
  obtain ⟨k', u, t⟩ := (core_arithmetic_eq_lem_1400.2 P _ b m).2.1
  have := mul_mem (mul_mem m.1 (t ▸ mul_mem (artinGaloisDef_1138 u) (MatrixLinearNs1452.matrix_linear_ne_zero_lem_222 (MatrixLinearNs1452.matrix_linear_ne_zero_lem_494 _ trivial trivial)))) (κ.convexMeasureDef_680 (abs_mem_lem_262 m.1)).2.2
  rwa [mul_assoc, mul_assoc _ _ _⁻¹, (κ.convexMeasureDef_680 (abs_mem_lem_262 m.1)).1, mul_one, ← mul_assoc, (κ.convexMeasureDef_680 m.1).1, one_mul] at this
include red
theorem core_arithmetic_eq_lem_786 (f : MatrixLinearNs718 P h b) {θ} (m : θ ∈ e.IsAbsExistsPred234) : MatrixLinearNs718 (P.core_arithmetic_eq_lem_134 θ) h b := by
  obtain ⟨k, mk, matrix_linear_le_lem_842, w⟩ := f
  obtain ⟨_, w', k', mk', rfl⟩ := (core_arithmetic_eq_lem_1400.2 P _ b w).2.2.1 θ m
  obtain ⟨log_height_discr_finrank_exists_lem, c, x, t, -⟩ := w
  obtain ⟨-, c', x', t', -⟩ := id w'
  obtain ⟨k₁, -, f₁, s⟩ := (red.2.2 P c _ _ t).2.2.2.2 θ m c' _ _ t'
  have s : e.C k' * k₁ = 1 := ((IsUnit.of_mul_eq_one _ (κ.convexMeasureDef_680 log_height_discr_finrank_exists_lem).1).map e.K.subtype.mapMatrix).mul_left_cancel
    (((mul_assoc _ _ _).symm.trans (congrArg (· * k₁) (nat_deg_eq_lem _ _ _).symm)).trans (s.symm.trans (mul_one _).symm))
  exact ⟨k * k', mul_mem mk mk', matrix_linear_le_lem_816 matrix_linear_le_lem_842 fun i j l => Subtype.ext
    (linear_recurrence_eq_of_det_lem_2 f₁ (isUnit_det_of_left_inverse s).isRegular (s ▸ CoreArithmeticNs3984.witt_subspace_eq_lem_3268) i j l), mul_assoc h k k' ▸ w'⟩
omit core_arithmetic_eq_lem_1400
theorem matrix_exists_lem_78 (core_arithmetic_eq_lem_15832 : IdealStruct8 e) (m : MatrixLinearNs2044 P h b) (s : e.CoreArithmeticNs2776 h h') (w : e.CoreArithmeticNs2910 ⊤ b h' G) : ∃ Q, ArtinGaloisNs2082 P Q ∧ MatrixLinearNs718 Q h' b := by
  obtain ⟨log_height_discr_finrank_exists_lem, c, x, t, φ, G₁, l, fb, z⟩ := m
  obtain ⟨k, mk, rfl⟩ := s
  obtain ⟨mk', k, rfl, abelian_heights_le_lem_112⟩ := κ.IsConvexMeasureExistsPred54 mk
  have cm := matrix_eq_lem_2070 (κ.core_arithmetic_prop_lem_1208 log_height_discr_finrank_exists_lem z w.2.2) (det_eq_of_matrix_lem_126 abelian_heights_le_lem_112)
  obtain ⟨g, complex_analytic_eq_lem_432, rfl⟩ := w.2.1
  obtain ⟨g₁, h_step_hyp_60820, s⟩ := κ.ideal_eq_lem_368 t.1 κ.matrix_linear_eq_lem_7568 κ.ideal_mem_lem_64 ⟨φ, l, fb⟩
  have artinGaloisDef_1108 := κ.k.artinGaloisDef_1108 _ _ _ (CoreArithmeticNs3984.witt_subspace_eq_lem_834 e t.1 l) _ _ _ x (κ.matrix_eq_lem_36 κ.matrix_linear_eq_lem_7568)
  obtain ⟨Z, ⟨lo, f⟩, -⟩ := artinGaloisDef_1108.2 _ (linear_recurrence_eq_lem_872 abelian_heights_le_lem_112) fun i j q => CoreArithmeticNs2402.zmodZmodDef κ.ideal_mem_lem_64 (fun a h => Ideal.mem_span_singleton.1
    ((κ.ideal_eq_lem_440 ▸ maximalIdeal.isMaximal e.W).isPrime.mem_of_pow_mem p (Ideal.mem_span_singleton.2 h))) (by
      have : k⁻¹.map e.artinGaloisDef_1360 * coeffDef_30 p e.H e.μ e.W = coeffDef_30 p e.H e.μ e.W * (g * k⁻¹ * g₁⁻¹) := by
        rw [← mul_assoc, ← mul_assoc, cm, s, ← mul_assoc, mul_nonsing_inv_cancel_right _ _ (det_eq_of_matrix_lem_126 h_step_hyp_60820)]
      have := congrFun₂ this i j
      obtain ⟨n, hn⟩ : ∃ n, (1 - e.H.wt i ⬝ᵥ e.μ).toNat = (1 - e.H.wt j ⬝ᵥ e.μ).toNat + (1 + n) :=
        ⟨(e.H.wt j ⬝ᵥ e.μ - e.H.wt i ⬝ᵥ e.μ - 1).toNat, by have := abs_le.1 (polynomial_rings_le_lem_1686 e.toPolynomialRingsNs1658 j); omega⟩
      rw [coeffDef_30, mul_diagonal, diagonal_mul, hn, mul_comm, pow_add, mul_assoc, pow_add, pow_one, mul_assoc] at this
      exact ⟨_, (κ.matrix_linear_eq_lem_7568.1.pow _).left this⟩)
  obtain ⟨x', ⟨m, Y, ty, f'⟩, -⟩ := artinGaloisDef_1108.1 Z lo
  obtain ⟨IsAbsLePred194, abelianHeightsDef_244⟩ := κ.core_arithmetic_dvd_lem_104 t.1 (κ.matrix_eq_lem_36 κ.matrix_linear_eq_lem_7568) m (ideal_le_lem_14 ty)
  have ae := (κ.tac_step_4 κ.matrix_linear_eq_lem_7568).linear_recurrence_eq_lem_116 (Z := (p : e.W) • Z) fun i q => lo i (right_ne_zero_of_mul q)
  have f := matrix_linear_le_lem_816 f (det_eq_lem f' (det_eq_of_matrix_lem_126 (linear_recurrence_eq_lem_954 IsAbsLePred194 ae)))
  rw [Matrix.mul_inv_rev, mul_assoc, mul_nonsing_inv_cancel_left _ _ (det_eq_of_matrix_lem_126 ae)] at f
  have sumDef_106 : Y⁻¹.map e.W.subtype ∈ _ := sum_iff_lem_76 (det_eq_of_matrix_lem_126 IsAbsLePred194) e.W.subtype ▸ (κ.IsConvexMeasureExistsPred54 (combinatorics_graph_mem_lem_60 e.W.subtype (isUnit_of_mul_isUnit_left (y := 3)
    (by norm_num; exact (κ.tac_step_4 κ.matrix_linear_eq_lem_7568).complex_analytic_ne_zero_lem_6)) (fun w _ => w.2) (core_arithmetic_eq_lem_15832 _ (.id _) Y IsAbsLePred194 (κ.ideal_eq_lem_440 ▸ abelianHeightsDef_244)))).1
  obtain ⟨Q, matrix_linear_exists_lem_470, t'⟩ := (red.2.2 P c _ _ t).2.2.1 (e.ι.comp x') (fun r => (IsMatrixLinearLePred76 _ _).1 (matrix_det_deriv_eq_lem_10 m _ κ.val_mem_lem.ge r))
    (e.C (h * Y⁻¹.map e.W.subtype))
  obtain ⟨G', φ', l', h_step_hyp_35278⟩ := κ.matrix_linear_exists_lem_1400 t.1 κ.matrix_linear_eq_lem_7568 κ.ideal_mem_lem_64 x'
  refine ⟨Q, ⟨matrix_linear_exists_lem_470, c, _, _, _, φ, p, _, ?_, t', ?_, witt_subspace_eq_of_ideal_lem_12 ty e.ι (ideal_iff_lem_100 _)⟩, _, mul_mem mk' sumDef_106, ?_, ?_⟩
  · rwa [← mvpoly_poly_coeff_le_lem_92, ← nat_deg_eq_lem, mul_assoc, ← Matrix.map_mul, nonsing_inv_mul _ (det_eq_of_matrix_lem_126 IsAbsLePred194), Matrix.map_one _ (map_zero _) (map_one _), mul_one]
  · have := κ.core_arithmetic_eq_lem_106
    rw [show e.v.ν (p : e.w.V).1 = _ from e.v.hp.2]
    exact pow_lt_self_of_lt_one₀ (by positivity) (inv_lt_one_of_one_lt₀ (by exact_mod_cast combinatorics_graph_prop_lem_2.one_lt)) (by omega)
  · rw [← sum_iff_lem_76 (det_eq_of_matrix_lem_126 abelian_heights_le_lem_112), ← Matrix.map_mul]; exact IsCoreArithmeticEqPred1214 f _
  · rw [mul_assoc, ← mul_assoc (k.map _), (κ.convexMeasureDef_680 (artinGaloisDef_1138 mk)).1, one_mul]
    exact ⟨mul_mem log_height_discr_finrank_exists_lem (artinGaloisDef_1138 sumDef_106), c, x', t', φ', G', l', h_step_hyp_35278, core_arithmetic_eq_lem_10190 z
      (matrix_eq_lem_2070 (κ.matrix_linear_eq_of_ideal_lem_60 t.1 κ.matrix_linear_eq_lem_7568 κ.ideal_mem_lem_64 ⟨φ, l, fb⟩ ⟨φ', l', h_step_hyp_35278⟩ (ideal_le_lem_14 ty)) (det_eq_of_matrix_lem_126 IsAbsLePred194))⟩
end WittSubspaceNs754
theorem matrix_linear_eq_of_mvpoly_poly_lem (k : PolynomialRingsNs1928 WittSubspaceNs754) : IsMvpolyPolySumExistsPred10 := k.mono fun _ κ => ⟨fun _ _ _ ha _ hb _ _ _ _ _ o => κ.matrix_linear_exists_lem_774 ha hb o,
  fun _ _ _ _ f w u _ c _ ha _ _ => κ.core_arithmetic_exists_of_coprime_lem_6 f w u c ha⟩
theorem finrank_submodule_le_lem_2 (k : PolynomialRingsNs1928 WittSubspaceNs754) (core_arithmetic_eq_lem_15832 : PolynomialRingsNs1928 IdealStruct8) (red : IsArtinGaloisExistsPred504) (core_arithmetic_eq_lem_1400 : IsCoreArithmeticExistsPred52) : IsMatrixLinearEqPred1208 := (k.core_arithmetic_eq_lem_264 (core_arithmetic_eq_lem_15832.core_arithmetic_eq_lem_264 (PolynomialRingsNs1928.core_arithmetic_eq_lem_264 red core_arithmetic_eq_lem_1400))).mono
  fun _ ⟨κ, n, r, s⟩ _ _ _ => ⟨fun f => ⟨κ.core_arithmetic_exists_lem_270 f, fun _ t => convex_measure_eq_of_zmod_lem_38 t f, fun _ => κ.core_arithmetic_eq_lem_786 r s f,
    fun N _ _ w => matrix_abs_eq_lem_44 (κ.core_arithmetic_mem_lem_870 s f) w N⟩, fun _ _ => κ.matrix_exists_lem_78 r n⟩

end PureShimura.CoreArithmeticNs1734.X
