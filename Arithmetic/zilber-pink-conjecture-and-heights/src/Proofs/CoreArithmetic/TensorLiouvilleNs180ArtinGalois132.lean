import Proofs.MatrixLinear.TensorLiouvilleNs180ComplexAnalytic2

set_option autoImplicit false
noncomputable section
namespace PureShimura.TensorLiouvilleNs180
open Matrix Finset PolynomialRingsNs280 PureShimura.L Complex
open CoreArithmeticNs3762 (Frame ComplexAnalyticNs64 Over ArtinGaloisNs3002 mvpoly_poly_eq_lem_4 coeff_deg_sum_mem_lem)
open CoreArithmeticNs1734 (ConvexMeasureNs1330 MatrixLinearNs1196 ArtinGaloisNs1316)

variable {D : PolynomialRingsNs280} {C : D.LinearRecurrenceNs6} {p : ℕ} [Fact p.Prime] (e : ConvexMeasureNs1330 D C p) {R : Type} [CommRing R] {M M' M'' d : ℕ} {y : IsPolynomialRingsEqPred490 D.n ℝ}
abbrev artinGaloisDef_132 (x : R →+* e.w.V) : R →+* ℂ := e.w.V.subtype.comp x
abbrev sumDef_8 : ℂ →+* ℂ := e.v.σ.toRingHom
def ArtinGaloisNs636 (k : CoreArithmeticNs1920 e.s.N ℂ) : Prop := FilteredRingGrading e.s.w k ∧ MatrixLinearNs2282 e.v k ∧ ∃ k', MatrixLinearNs2282 e.v k' ∧ k' * k = 1
def CoreArithmeticNs1442 (a : ComplexAnalyticNs64 e.w C e.s M) (x : a.R →+* e.w.V) : CoreArithmeticNs1920 e.s.m ℂ := (of fun i j => a.A i (e.s.low j).1).map (artinGaloisDef_132 e x)
def CoreArithmeticNs684 (a : ComplexAnalyticNs64 e.w C e.s M) (x : a.R →+* e.w.V) (f : Fin e.s.m → a.R) : CoreArithmeticNs1920 e.s.m ℂ := (of fun i j => a.d i (f j)).map (artinGaloisDef_132 e x)
structure ArtinGaloisNs1916 (a : ComplexAnalyticNs64 e.w C e.s M) (b : ComplexAnalyticNs64 e.w C e.s M') (x : a.R →+* e.w.V) (η : b.R →+* a.R) (k : CoreArithmeticNs1920 e.s.N ℂ) : Prop where
  tac_step_4 : ArtinGaloisNs636 e k
  IsDerivExistsPred14 : CoreArithmeticNs684 e a x (fun j => η (b.t j)) * CoreArithmeticNs1442 e b (x.comp η) = CoreArithmeticNs1442 e a x * (core_arithmetic_eq_lem_17920 e.s.low k)ᵀ
  fr : ∀ ξ G G', e.ι.comp ξ = x → MatrixLinearNs1196 e a e.artinGaloisDef_1360 ξ G → MatrixLinearNs1196 e b e.artinGaloisDef_1360 (ξ.comp η) G' →
    G'.map (artinGaloisDef_132 e e.ι) * k = k.map (sumDef_8 e) * G.map (artinGaloisDef_132 e e.ι)
variable {e} {a : ComplexAnalyticNs64 e.w C e.s M} {b : ComplexAnalyticNs64 e.w C e.s M'} {c : ComplexAnalyticNs64 e.w C e.s M''} {x : a.R →+* e.w.V} {η : b.R →+* a.R}
  {k k' : CoreArithmeticNs1920 e.s.N ℂ} {E E' : ArtinGaloisNs1316 e} {α : CoreArithmeticNs1920 D.n ℚ}
theorem ArtinGaloisNs636.mul (h : ArtinGaloisNs636 e k) (h' : ArtinGaloisNs636 e k') : ArtinGaloisNs636 e (k * k') :=
  let ⟨u, i, l⟩ := h.2.2; let ⟨u', i', l'⟩ := h'.2.2
  ⟨h.1.mul h'.1, h.2.1.mul h'.2.1, u' * u, i'.mul i, by rw [mul_assoc, ← mul_assoc u, l, one_mul, l']⟩
theorem ArtinGaloisNs636.core_arithmetic_eq_lem_90 (h : ArtinGaloisNs636 e k) : ∃ u, ArtinGaloisNs636 e u ∧ u * k = 1 :=
  let ⟨u, i, l⟩ := h.2.2; ⟨u, ⟨h.1.core_arithmetic_eq_lem_90 l, i, k, h.2.1, mul_eq_one_comm.1 l⟩, l⟩
theorem ArtinGaloisNs636.norm_le_of_matrix_abs_lem_2 (h : ArtinGaloisNs636 e k) {j : Fin 3} {κ : Type} [Fintype κ] [DecidableEq κ] (q : κ ≃ {a // e.s.w a = j}) (l : ℂ) (z : κ → ℂ)
    (z0 : z ≠ 0) (s : core_arithmetic_eq_lem_17920 q k *ᵥ z = l • z) : e.v.ν l = 1 :=
  let ⟨u, g, i⟩ := h.core_arithmetic_eq_lem_90
  MatrixLinearNs2282.tensor_liouville_prop_lem_2 (U := core_arithmetic_eq_lem_17920 q k) (U' := core_arithmetic_eq_lem_17920 q u) (fun _ _ => h.2.1 _ _) (fun _ _ => g.2.1 _ _)
    (by rw [← sum_mem_lem_1478 q g.1 h.1, i, matrix_eq_lem_250]) z0 s
theorem abs_eq_lem_1508 (x : R →+* e.w.V) {g : CoreArithmeticNs1920 e.s.N R} (u : IsUnit g) (f : FilteredRingGrading e.s.w (g.map (artinGaloisDef_132 e x))) : ArtinGaloisNs636 e (g.map (artinGaloisDef_132 e x)) :=
  let ⟨g', i⟩ := u.exists_left_inv
  ⟨f, fun _ _ => (e.matrixDetDef_36 _).1 (x _).2, g'.map (artinGaloisDef_132 e x), fun _ _ => (e.matrixDetDef_36 _).1 (x _).2,
    Matrix.map_mul.symm.trans (i ▸ Matrix.map_one _ (map_zero _) (map_one _))⟩
theorem core_arithmetic_mem_lem_150 (o : a.ArtinGaloisNs2186 x y E) : y ∈ D.X := (a.fr x y E o).1.choose_spec.1
theorem matrix_linear_ne_zero_lem_240 : mvpoly_poly_eq_lem_4 (D' := D) 1 y = y := (congrArg (· *ᵥ y) matrix_eq_lem_870).trans (one_mulVec y)
theorem matrix_linear_eq_zero_lem_806 (o : a.ArtinGaloisNs2186 x y E) : a.ArtinGaloisNs2186 x (mvpoly_poly_eq_lem_4 (D' := D) 1 y) E := (congrArg (a.ArtinGaloisNs2186 x · E) matrix_linear_ne_zero_lem_240).mpr o
theorem complex_analytic_ne_zero_lem_18 (h : 0 < d) : ArtinGaloisNs3002 D D d 1 :=
  have o : D.Hom D 1 := ⟨fun x => by rw [one_mul, one_mulVec, mul_one], fun y h => (congrArg (· ∈ D.X) matrix_linear_ne_zero_lem_240).mpr h⟩
  ⟨h, o, 1, o, mul_one _, mul_one _, fun i j => by constructor <;> simp only [one_apply] <;> split_ifs <;> simp⟩
theorem matrix_mem_lem_142 : coeff_deg_sum_mem_lem (1 : CoreArithmeticNs1920 D.n ℚ) = 1 := Matrix.map_one _ Rat.cast_zero Rat.cast_one
theorem det_eq_lem_70 {f : Fin e.s.m → a.R} {z : b.R →+* e.w.V} {B : CoreArithmeticNs1920 e.s.m ℂ} (h : CoreArithmeticNs684 e a x f * CoreArithmeticNs1442 e b z = CoreArithmeticNs1442 e a x * Bᵀ)
    (l : 1 ≤ e.v.ν B.det) : IsUnit (x (of fun i j => a.d i (f j)).det) := by
  have := congrArg (fun A => e.v.ν A.det) h
  simp only [det_mul, map_mul, det_transpose, CoreArithmeticNs684, CoreArithmeticNs1442, ← RingHom.mapMatrix_apply, ← RingHom.map_det] at this
  exact (matrix_linear_iff_lem_1198 e).2 ((one_le_mul_of_one_le_of_one_le ((matrix_linear_iff_lem_1198 e).1 (a.sumDef_80.map x)) l).trans (this.ge.trans
    (mul_le_of_le_one_right (e.v.ν.nonneg _) ((e.matrixDetDef_36 _).1 (z _).2))))
variable (H : PolynomialRingsNs2228 e)
include H
theorem core_arithmetic_eq_lem_3584 (m : a ∈ e.𝒜 M) (ξ : a.R →+* e.W) : ∃ G, MatrixLinearNs1196 e a e.artinGaloisDef_1360 ξ G :=
  let ⟨φ, f⟩ := (H.ok M a m).1; let ⟨G, u⟩ := H.fb M a m φ f ξ; ⟨G, φ, f, u⟩
theorem cont_eq_zero_lem (m : 3 ∣ M) (o : a.ArtinGaloisNs2186 x y E) (o' : a.ArtinGaloisNs2186 x y E') : E' = E := by
  obtain ⟨γ, g, s, t⟩ := ((a.fr x y E o).2.2 y E').1 o'
  have w : D.submoduleAbsDef ⊥ y = {y} := Set.ext fun z => ⟨fun h => sub_eq_zero.1 ((submodule_iff_lem_198 (W := ⊥)).2 (fun _ h =>
    (congrArg matrix_linear_prop_of_prime_lem_26 h).trans (funext fun _ => Rat.cast_zero)) h.2), fun h => (congrArg (· ∈ D.submoduleAbsDef ⊥ y) h).mpr (WittSubspaceNs26.matrix_linear_mem_lem_1500 (core_arithmetic_mem_lem_150 o))⟩
  have := (H.c2 D ⊥ y γ ((Subgroup.closure_mono fun _ h => And.intro h.1 fun i j =>
    (Int.natCast_dvd_natCast.2 m).trans (h.2 i j) : D.core_arithmetic_eq_of_matrix_lem_476 M ≤ D.core_arithmetic_eq_of_matrix_lem_476 3) g)
    ⟨WittSubspaceNs26.submodule_eq_zero_lem_40 (core_arithmetic_mem_lem_150 o), fun _ _ _ => bot_le⟩ (by rw [w, Set.image_singleton, ← s])).2
  have k : submoduleDef_162 γ = 1 := ext_of_mulVec_single fun i => (this _ (matrix_linear_iff_lem_1120.2 fun x h => by
    rw [show x = 0 from h, sum_eq_zero_lem_176, zero_mulVec])).trans (one_mulVec _).symm
  rw [← t, show γ.1.map (Int.cast : ℤ → ℂ) = coeff_deg_sum_mem_lem (submoduleDef_162 γ) from Matrix.ext fun _ _ => (Rat.cast_intCast _).symm, k, matrix_mem_lem_142,
    Matrix.mul_one]
theorem coreArithmeticDef_72 (matrix_eq_lem_2602 : a ∈ e.𝒜 M) (coreArithmeticDef_2492 : b ∈ e.𝒜 M') (m : 3 ∣ M) (m' : 3 ∣ M') (cd : d.Coprime p) (hk : ArtinGaloisNs3002 D D d α)
    {g : GL (Fin e.s.N) a.R} (h : Over a b η g α) (o : a.ArtinGaloisNs2186 x y E) (o' : b.ArtinGaloisNs2186 (x.comp η) (mvpoly_poly_eq_lem_4 α y) E') :
    ∃ k, ArtinGaloisNs1916 e a b x η k ∧ E' * coeff_deg_sum_mem_lem α = k * E := by
  have fl : FilteredRingGrading e.s.w g.1 := h.2.1
  refine ⟨g.1.map (artinGaloisDef_132 e x), ⟨abs_eq_lem_1508 x g.isUnit (fl.map (map_zero _)), Matrix.ext fun i j => ?_, ?_⟩, ?_⟩
  · have u : ad e.s.L a.R (g.1 *ᵥ a.A i - ∑ j, a.d i (η (b.t j)) • fun c => η (b.A j c)) = g.1.map (-a.d i) * g⁻¹.1 := by
      rw [Units.eq_mul_inv_iff_mul_eq, matrix_linear_eq_lem_7996, sub_mul, ← h.1 i, ← h.2.2.1, one_smul, sub_add_cancel_right]; rfl
    have v : ∀ z, ad e.s.L ℂ (artinGaloisDef_132 e x ∘ z) = (ad e.s.L a.R z).map (artinGaloisDef_132 e x) := fun z => Matrix.ext fun i j => by
      simp only [ad, Matrix.sum_apply, Matrix.smul_apply, map_apply, smul_eq_mul, map_sum, map_mul, map_intCast, Function.comp_apply]
    have := matrix_linear_eq_zero_lem_766 (a.fr x y E o).2.1 (core_arithmetic_mem_lem_150 o) ((congrArg (FilteredRingGrading e.s.w) ((v _).trans (congrArg (Matrix.map · (artinGaloisDef_132 e x)) u))).mpr
      (((fl.map (map_zero _)).mul (fl.core_arithmetic_eq_lem_90 g.inv_mul)).map (map_zero _))) (e.s.low j).2
    rw [Function.comp_apply, Pi.sub_apply, ← congrFun (det_exists_lem_56 e.s.low fl fun c l => absurd l (Fin.not_lt_zero _)) j, map_sub,
      sub_eq_zero] at this
    simp only [mulVec, dotProduct, map_sum, map_mul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
    exact this.symm.trans (sum_congr rfl fun _ _ => mul_comm _ _)
  · rintro ξ G _ rfl u ⟨φ, f, Y', t', rfl⟩
    obtain ⟨φ', f', s, w⟩ := e.val_fld_2590.nat M M' a matrix_eq_lem_2602 b coreArithmeticDef_2492 η g α d cd hk h φ f
    obtain ⟨Y, t, rfl⟩ := (H.ok M a matrix_eq_lem_2602).2 φ' f' ξ G u
    have z := H.nat M M' a matrix_eq_lem_2602 b coreArithmeticDef_2492 φ' φ η g.1 f' f h.1 _ _ Y Y' t
      ((congrArg (fun q => CoreArithmeticNs1734.SchemesCurvesNs588 e.H (e.complex_analytic_eq_lem_4 b φ) (matrix_linear_eq_lem_7568 e) (ξ.comp q) (e.artinGaloisDef_1360.comp (ξ.comp η)) Y') s).mpr t')
    have w' : (e.Φ b φ).map (ξ.comp η) * g.1.map ξ = g.1.map (ξ.comp φ') * (e.Φ a φ').map ξ :=
      (Matrix.map_mul (L := (e.Φ b φ).map η) (M := g.1) (f := ξ)).symm.trans ((congrArg (Matrix.map · ξ) w).trans
        (Matrix.map_mul (L := g.1.map φ') (M := e.Φ a φ') (f := ξ)))
    have r : Y' * (e.Φ b φ).map (ξ.comp η) * g.1.map ξ = g.1.map (e.artinGaloisDef_1360.comp ξ) * (Y * (e.Φ a φ').map ξ) := by
      rw [mul_assoc, w', ← mul_assoc, ← mul_assoc]; exact congrArg (· * _) z
    replace r := congrArg (artinGaloisDef_132 e e.ι).mapMatrix r
    rw [map_mul, map_mul _ (g.1.map _)] at r
    exact r.trans (congrArg (· * _) (Matrix.ext fun i j => e.hK.1 (ξ (g.1 i j))))
  · obtain ⟨E₁, E₂, u, u', w⟩ := h.2.2.2 x y E o
    rw [cont_eq_zero_lem H m o u, cont_eq_zero_lem H m' o' u', Nat.cast_one, one_smul] at w
    exact w
theorem ArtinGaloisNs1916.comp (coreArithmeticDef_2492 : b ∈ e.𝒜 M') {θ : c.R →+* b.R} (h : ArtinGaloisNs1916 e a b x η k) (h' : ArtinGaloisNs1916 e b c (x.comp η) θ k') :
    ArtinGaloisNs1916 e a c x (η.comp θ) (k' * k) := by
  refine ⟨h'.tac_step_4.mul h.tac_step_4, ?_, fun ξ G G' s u u' => ?_⟩
  · rw [sum_mem_lem_1478 _ h'.tac_step_4.1 h.tac_step_4.1, transpose_mul, ← mul_assoc, ← h.IsDerivExistsPred14, mul_assoc, ← h'.IsDerivExistsPred14, ← mul_assoc]
    refine congrArg (· * _) (Matrix.ext fun i j => (congrArg (artinGaloisDef_132 e x) (log_card_sum_le_lem (H.mvpoly_poly_tot_deg_exists_lem_44 p _ _ b.t ⟨b.matrix_linear_eq_zero_of_norm_lem_2, b.tendsto_eq_lem_400⟩ b.measurableDef_2) b.dt a.matrix_linear_eq_zero_of_norm_lem_2
      a.tendsto_eq_lem_400.toIsHausdorff η (a.d i) (θ (c.t j)))).trans ?_)
    simp only [map_sum, map_mul]
    rfl
  · obtain ⟨G₁, u₁⟩ := core_arithmetic_eq_lem_3584 H coreArithmeticDef_2492 (ξ.comp η)
    rw [← mul_assoc, h'.fr _ G₁ G' (s ▸ rfl) u₁ u', mul_assoc, h.fr ξ G G₁ s u u₁, Matrix.map_mul, mul_assoc]
theorem IsCoreArithmeticEqPred2 {b b' : ComplexAnalyticNs64 e.w C e.s 3} (coreArithmeticDef_2492 : b ∈ e.𝒜 3) (mb' : b' ∈ e.𝒜 3) (cd : d.Coprime p) (hk : ArtinGaloisNs3002 D D d α)
    {x : b.R →+* e.w.V} {x' : b'.R →+* e.w.V} (o : b.ArtinGaloisNs2186 x y E) (o' : b'.ArtinGaloisNs2186 x' (mvpoly_poly_eq_lem_4 α y) E') : ∃ M, ∃ a ∈ e.𝒜 M, ∃ z η η' k k',
      RingHom.comp z η = x ∧ RingHom.comp z η' = x' ∧ ArtinGaloisNs1916 e a b z η k ∧ ArtinGaloisNs1916 e a b' z η' (k' * k) ∧ ArtinGaloisNs636 e k' ∧ E' * coeff_deg_sum_mem_lem α = k' * E := by
  have h1 : ArtinGaloisNs3002 D D d 1 := complex_analytic_ne_zero_lem_18 hk.1
  have m : 3 ∣ 3 * 1 * d ^ 2 := dvd_mul_right 3 _
  obtain ⟨a₀, m₀, x₀, h_eq_hyp_66, g₀, ⟨E₀, h_eq_hyp_7248⟩, rfl, v₀⟩ := e.val_fld_2590.matrix_linear_exists_of_coprime_lem_4 1 d 1 y b coreArithmeticDef_2492 x E p.coprime_one_left cd h1 (core_arithmetic_mem_lem_150 o) (matrix_linear_eq_zero_lem_806 o)
  obtain ⟨a₁, m₁, x₁, η₁, g₁, ⟨E₁, o₁⟩, rfl, v₁⟩ := e.val_fld_2590.matrix_linear_exists_of_coprime_lem_4 1 d α y b' mb' x' E' p.coprime_one_left cd hk (core_arithmetic_mem_lem_150 o) o'
  obtain ⟨a, matrix_eq_lem_2602, val_fld_6330, θ₁, f₀, f₁, z, w₀, w₁, rfl, rfl, F, q⟩ := e.val_fld_2590.meet _ a₀ m₀ a₁ m₁ _ _ y _ _ h_eq_hyp_7248 o₁
  obtain ⟨k₀, r₀, s₀⟩ := coreArithmeticDef_72 H m₀ coreArithmeticDef_2492 m dvd_rfl cd h1 v₀ h_eq_hyp_7248 (matrix_linear_eq_zero_lem_806 o)
  obtain ⟨k₁, r₁, s₁⟩ := coreArithmeticDef_72 H m₁ mb' m dvd_rfl cd hk v₁ o₁ o'
  obtain ⟨l₀, t₀, u₀⟩ := coreArithmeticDef_72 H matrix_eq_lem_2602 m₀ m m cd h1 w₀ q (matrix_linear_eq_zero_lem_806 h_eq_hyp_7248)
  obtain ⟨l₁, t₁, u₁⟩ := coreArithmeticDef_72 H matrix_eq_lem_2602 m₁ m m cd h1 w₁ q (matrix_linear_eq_zero_lem_806 o₁)
  rw [matrix_mem_lem_142, Matrix.mul_one] at s₀ u₀ u₁
  obtain ⟨u, g, i⟩ := (r₀.tac_step_4.mul t₀.tac_step_4).core_arithmetic_eq_lem_90
  refine ⟨_, a, matrix_eq_lem_2602, z, val_fld_6330.comp h_eq_hyp_66, θ₁.comp η₁, _, k₁ * l₁ * u, rfl, rfl, t₀.comp H m₀ r₀, ?_, (r₁.tac_step_4.mul t₁.tac_step_4).mul g, ?_⟩
  · rw [mul_assoc (k₁ * l₁), i, mul_one (k₁ * l₁)]; exact t₁.comp H m₁ r₁
  · rw [s₁, s₀, u₀, u₁, ← Matrix.mul_assoc k₀, ← Matrix.mul_assoc _ (k₀ * l₀), mul_assoc (k₁ * l₁), i, mul_one (k₁ * l₁),
      Matrix.mul_assoc]

end PureShimura.TensorLiouvilleNs180
