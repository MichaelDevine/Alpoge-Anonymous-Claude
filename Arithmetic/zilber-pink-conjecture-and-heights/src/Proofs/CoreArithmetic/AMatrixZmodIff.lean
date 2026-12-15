import Proofs.SchemesCurves.ACoprimeEq38

set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs1734.A
open Matrix PolynomialRingsNs280 K
open PolynomialRingsNs1684 (matrixMatrixDef_106)
open CoreArithmeticNs3762 (ArtinGaloisNs3002 mvpoly_poly_eq_lem_4 coeff_deg_sum_mem_lem IsMultiplicativeSpectrumPoint IsArtinGaloisExistsPred334 ComplexAnalyticNs64)
variable {D : PolynomialRingsNs280} {C : D.LinearRecurrenceNs6} {p d n M : ℕ} {y y' y'' z z' : IsPolynomialRingsEqPred490 D.n ℝ} {α β : CoreArithmeticNs1920 D.n ℚ} {a b u v : CoreArithmeticNs1920 D.n (PolynomialRingsNs402 p)}
  {τ τ₂ : ℂ ≃+* ℂ} {w w' : ℕ → CoreArithmeticNs1920 D.n ℤ}
theorem matrix_zmod_iff_lem_12 {A B : CoreArithmeticNs1920 n ℤ} : MatrixLinearNs774 M A B ↔ (Int.castRingHom (ZMod M)).mapMatrix A = (Int.castRingHom (ZMod M)).mapMatrix B :=
  ⟨fun h => Matrix.ext fun i j => ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ M).2 (h i j)).symm,
    fun h i j => (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ M).1 (congrFun₂ h i j).symm⟩
theorem core_arithmetic_eq_lem_21358 {A B : CoreArithmeticNs1920 n ℤ} (h : MatrixLinearNs774 M A B) : IsNormLePred52 M (matrix_linear_prop_lem_860 p (matrixMatrixDef_106 A)) (matrix_linear_prop_lem_860 p (matrixMatrixDef_106 B)) := fun i j q => by
  obtain ⟨z, e⟩ := h i j
  rw [show (matrix_linear_prop_lem_860 p (matrixMatrixDef_106 A) - matrix_linear_prop_lem_860 p (matrixMatrixDef_106 B)) i j q = (((A - B) i j : ℤ) : ℚ_[q.1.1]) by simp [matrix_linear_prop_lem_860, matrixMatrixDef_106], e, Int.cast_mul, norm_mul,
    Int.cast_natCast]
  exact mul_le_of_le_one_right (norm_nonneg _) (IsUltrametricDist.norm_intCast_le_one _ _)
theorem core_arithmetic_eq_lem_13356 (h : MatrixLinearNs2860 w a) (h' : MatrixLinearNs2860 w' b) : MatrixLinearNs2860 (fun N => w N * w' N) (a * b) := fun M m c => by
  have := core_arithmetic_dvd_lem_168 (matrix_linear_eq_lem_10978 (fun _ => core_arithmetic_eq_lem_18032 (w M)) (h' M m c)) (matrix_linear_eq_lem_278 (fun _ => h'.int) (h M m c))
  rwa [← matrix_eq_lem_1392, ← show matrixMatrixDef_106 _ = _ * CoreArithmeticNs3762.matrixMatrixDef_106 _ from matrix_eq_lem_1324 _ _] at this
theorem core_arithmetic_eq_lem_5414 (h : MatrixLinearNs2860 w a) (k : ∀ N, 0 < N → MatrixLinearNs774 N (w' N) (w N)) : MatrixLinearNs2860 w' a := fun M m c => core_arithmetic_dvd_lem_168 (core_arithmetic_eq_lem_21358 (k M m)) (h M m c)
theorem matrix_exists_lem_176 (c : ℚ) (α : CoreArithmeticNs1920 n ℚ) : matrix_linear_prop_lem_860 p (c • α) = coeff_sum_mem_lem_80 p c • matrix_linear_prop_lem_860 p α := Matrix.ext fun i j => map_mul (coeff_sum_mem_lem_80 p) c (α i j)
theorem matrix_linear_exists_lem_1246 (l : CoreArithmeticNs2200 w w' α β) (m : C.SchemesCurvesNs244 τ y y' w) (h : ∃ A, matrixMatrixDef_106 A = (d : ℚ) • α) : ∃ B, matrixMatrixDef_106 B = (d : ℚ) • β := by
  obtain ⟨d₀, A, B, d0, e, e', l⟩ := l
  obtain ⟨A', h⟩ := h
  obtain ⟨i, -, hi⟩ := C.inv _ _ _ _ m
  have z : ∀ (k : ℕ) (A : CoreArithmeticNs1920 D.n ℤ), matrixMatrixDef_106 (k • A) = (k : ℚ) • matrixMatrixDef_106 A := fun k A =>
    (map_nsmul (Int.castRingHom ℚ).mapMatrix k A).trans (Nat.cast_smul_eq_nsmul ℚ k _).symm
  have s : d • A = d₀ • A' := matrix_eq_lem_362 (by rw [z, z, h, show matrixMatrixDef_106 A = _ from e, smul_comm])
  have t := matrix_zmod_iff_lem_12.1 (hi d₀ d0)
  have t' := matrix_zmod_iff_lem_12.1 (l d₀ d0)
  rw [map_mul, map_one, mul_eq_one_comm] at t
  rw [map_mul, map_mul] at t'
  have : MatrixLinearNs774 d₀ (d • B) 0 := matrix_zmod_iff_lem_12.2 (by
    rw [map_zero, map_nsmul, ← mul_one (RingHom.mapMatrix _ B), ← t, ← mul_assoc, ← t', ← smul_mul_assoc, ← mul_smul_comm, ← map_nsmul, s,
      map_nsmul, ← Nat.cast_smul_eq_nsmul (ZMod d₀), ZMod.natCast_self, zero_smul, mul_zero, zero_mul])
  choose Z IsConvexMeasureExistsPred82 using this
  refine ⟨of Z, smul_right_injective _ (Nat.cast_ne_zero.2 d0.ne' : (d₀ : ℚ) ≠ 0) ?_⟩
  change (d₀ : ℚ) • _ = (d₀ : ℚ) • _
  rw [smul_comm, ← e', ← z]
  exact (congrArg matrixMatrixDef_106 (Matrix.ext fun i j => (nsmul_eq_mul _ _).trans ((IsConvexMeasureExistsPred82 i j).symm.trans (sub_zero _)))).trans (z d B)
variable (C τ y y' u) in
def CoreArithmeticNs740 : Prop := u ∈ matrix_linear_exists_lem_1216 D p 3 ∧ ∃ w, C.SchemesCurvesNs244 τ y y' w ∧ MatrixLinearNs2860 w u
theorem CoreArithmeticNs740.X (h : CoreArithmeticNs740 C y y' u τ) : y ∈ D.X ∧ y' ∈ D.X := let ⟨_, _, m, _⟩ := h; ⟨(C.wf _ _ _ _ m).1, (C.wf _ _ _ _ m).2.1⟩
variable [Fact p.Prime]
theorem CoreArithmeticNs740.mul (h : CoreArithmeticNs740 C y y' u τ) (h' : CoreArithmeticNs740 C y' y'' v τ₂) : CoreArithmeticNs740 C y y'' (v * u) (τ.trans τ₂) :=
  let ⟨k, _, m, l⟩ := h; let ⟨k', _, m', l'⟩ := h'; ⟨matrix_mem_lem_130 k' k, _, C.mul _ _ _ _ _ _ _ m m', core_arithmetic_eq_lem_13356 l' l⟩
theorem CoreArithmeticNs740.split (matrixLinearDef_800 : ∀ y y' w, C.SchemesCurvesNs244 τ₂ y y' w → ∃ u ∈ matrix_linear_exists_lem_1216 D p 3, MatrixLinearNs2860 w u) (h : CoreArithmeticNs740 C y y' u τ) (m : C.SchemesCurvesNs244 (τ.trans τ₂) y y'' w) :
    ∃ v, CoreArithmeticNs740 C y' y'' v τ₂ ∧ MatrixLinearNs2860 w (v * u) := by
  obtain ⟨-, w₁, m₁, l⟩ := h
  obtain ⟨i, polynomial_rings_eq_lem, hi⟩ := C.inv _ _ _ _ m₁
  have := C.mul _ _ _ _ _ _ _ polynomial_rings_eq_lem m
  rw [show τ.symm.trans (τ.trans τ₂) = τ₂ from RingEquiv.ext fun x => by simp] at this
  obtain ⟨v, k, l'⟩ := matrixLinearDef_800 _ _ _ this
  exact ⟨v, ⟨k, _, this, l'⟩, core_arithmetic_eq_lem_5414 (core_arithmetic_eq_lem_13356 l' l) fun N h => matrix_zmod_iff_lem_12.2 (by
    rw [mul_assoc, map_mul, matrix_zmod_iff_lem_12.1 (hi N h), map_one, mul_one])⟩
variable (e : ConvexMeasureNs1330 D C p)
structure ArtinGaloisNs636 (τ : ℂ ≃+* ℂ) (τ' : e.w.V →+* e.w.V) : Prop where
  co : ∀ x, (τ' x : ℂ) = τ x
  nu : ∀ a, e.v.ν (τ a) = e.v.ν a
  matrixDef_896 : τ (C.ζ 3) = C.ζ 3
  matrixLinearDef_800 : ∀ y y' w, C.SchemesCurvesNs244 τ y y' w → ∃ u ∈ matrix_linear_exists_lem_1216 D p 3, MatrixLinearNs2860 w u
  sg : ∀ c ∈ e.𝒜 3, ∀ c' ∈ e.𝒜 3, ∀ d α β x x₁ y y' u u₁ E E₁ E' E₁' (k : CoreArithmeticNs1920 e.s.N ℂ), ArtinGaloisNs3002 D D d α → c.ArtinGaloisNs2186 x y E →
    c'.ArtinGaloisNs2186 x₁ (mvpoly_poly_eq_lem_4 α y) E₁ → CoreArithmeticNs740 C y y' u τ → CoreArithmeticNs740 C (mvpoly_poly_eq_lem_4 α y) (mvpoly_poly_eq_lem_4 β y') u₁ τ → matrix_linear_prop_lem_860 p β * u = u₁ * matrix_linear_prop_lem_860 p α → c.ArtinGaloisNs2186 (τ'.comp x) y' E' →
    c'.ArtinGaloisNs2186 (τ'.comp x₁) (mvpoly_poly_eq_lem_4 β y') E₁' → E₁ * coeff_deg_sum_mem_lem α = k * E → E₁' * coeff_deg_sum_mem_lem β = k.map τ * E'
  sp : ∀ M, 0 < M → M.Coprime p → ∀ y y' z z' (u v : CoreArithmeticNs1920 D.n (PolynomialRingsNs402 p)), CoreArithmeticNs740 C y y' u τ → CoreArithmeticNs740 C z z' v τ → IsNormLePred52 (3 * M) u v →
    IsMultiplicativeSpectrumPoint e.w C (3 * M) 0 y z → IsMultiplicativeSpectrumPoint e.w C (3 * M) 0 y' z'
variable {e} {τ' τ₂' : e.w.V →+* e.w.V}
theorem ArtinGaloisNs636.ex (G : ArtinGaloisNs636 e τ τ') (h : y ∈ D.X) : ∃ y', ∃ u : CoreArithmeticNs1920 D.n (PolynomialRingsNs402 p), CoreArithmeticNs740 C y y' u τ :=
  let ⟨y', w, m, _⟩ := (C.ex 3 τ three_pos dvd_rfl G.matrixDef_896).1 y h; let ⟨u, k, l⟩ := G.matrixLinearDef_800 _ _ _ m; ⟨y', u, k, w, m, l⟩
theorem ArtinGaloisNs636.on (G : ArtinGaloisNs636 e τ τ') {c : ComplexAnalyticNs64 e.w C e.s 3} (m : c ∈ e.𝒜 3) {x E} (o : c.ArtinGaloisNs2186 x y E) (h : CoreArithmeticNs740 C y y' u τ) :
    ∃ E', c.ArtinGaloisNs2186 (τ'.comp x) y' E' := by
  obtain ⟨-, w, h, -⟩ := h
  obtain ⟨-, X', s, s0, hs⟩ := (C.ex 3 τ three_pos dvd_rfl G.matrixDef_896).2 _ _ _ h (C.wf _ _ _ _ h).2.2.1
  obtain ⟨z, F, o'⟩ := e.val_fld_2590.all c m (τ'.comp x)
  obtain ⟨i, f, co, -⟩ := e.val_fld_2590.fn 3 c m
  obtain ⟨⟨-, n, -⟩, t⟩ := co _ _ _ o
  obtain ⟨⟨X, n', -⟩, t'⟩ := co _ _ _ o'
  have n1 := τ.map_ne_zero_iff.2 n
  obtain ⟨γ, g, rfl⟩ := ((C.base 3 three_pos dvd_rfl).1.sep y' X' z X).1 ⟨C.θ 3 z i / (τ (C.θ 3 y i) * s),
    div_ne_zero n' (mul_ne_zero n1 s0), funext fun j => by
      have := (t' j).symm.trans ((G.co _).trans (congrArg τ (t j)))
      rw [map_div₀, div_eq_iff n'] at this
      rw [hs, this, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
      field_simp⟩
  exact ⟨_, matrix_mem_lem_166 g o'⟩
theorem core_arithmetic_prop_lem_2992 (co : ∀ x, (τ' x : ℂ) = τ x) (nu : ∀ a, e.v.ν (τ a) = e.v.ν a) {R : Type} [CommRing R] {x x' : R →+* e.w.V}
    (h : MatrixLinearNs814 x x') : MatrixLinearNs814 (τ'.comp x) (τ'.comp x') := fun f => e.toLoc.core_arithmetic_le_lem_36.2 (by
  rw [RingHom.comp_apply, RingHom.comp_apply, co, co, ← map_sub, nu]; exact e.toLoc.core_arithmetic_le_lem_36.1 (h f))
variable (h3 : 3 < p)
include h3
theorem core_arithmetic_eq_lem_17914 (h : MatrixLinearNs2860 w a) (h' : MatrixLinearNs2860 w b) : a = b := matrix_eq_of_prime_lem_26 combinatorics_graph_prop_lem_2 h3 fun M l => core_arithmetic_dvd_lem_168 (matrix_eq_lem_450 (h M l.1 l.2.2)) (h' M l.1 l.2.2)
theorem ArtinGaloisNs636.matrix_eq_lem_2602 (G : ArtinGaloisNs636 e τ τ') (m : C.SchemesCurvesNs244 τ y y' w) (l : MatrixLinearNs2860 w u) : CoreArithmeticNs740 C y y' u τ :=
  let ⟨_, k, l'⟩ := G.matrixLinearDef_800 _ _ _ m; ⟨core_arithmetic_eq_lem_17914 h3 l' l ▸ k, w, m, l⟩
theorem ArtinGaloisNs636.matrix_linear_prop_of_mvpoly_poly_lem_16 (G : ArtinGaloisNs636 e τ τ') (m : 0 < M) (c : M.Coprime p) (h : CoreArithmeticNs740 C y y' u τ) (X : z ∈ D.X) :
    ∃ z' v, CoreArithmeticNs740 C z z' v τ ∧ IsNormLePred52 (3 * M) v u := by
  obtain ⟨-, w, h, l⟩ := h
  have m' : 0 < 3 * M := by omega
  obtain ⟨_, -, t⟩ := C.lin _ _ _ _ _ m' (Dvd.intro M rfl) h
  obtain ⟨z', w', h', s⟩ := (t z X).1
  obtain ⟨v, k, l'⟩ := G.matrixLinearDef_800 _ _ _ h'
  have c' := (matrix_linear_eq_lem_12938 h3).mul_left c
  exact ⟨z', v, ⟨k, _, h', l'⟩, core_arithmetic_dvd_lem_168 (matrix_eq_lem_450 (l' _ m' c')) (core_arithmetic_dvd_lem_168 (core_arithmetic_eq_lem_21358 s) (l _ m' c'))⟩
theorem core_arithmetic_eq_lem_12478 (l : CoreArithmeticNs2200 w w' α β) (h : MatrixLinearNs2860 w u) (h' : MatrixLinearNs2860 w' v) : matrix_linear_prop_lem_860 p β * u = v * matrix_linear_prop_lem_860 p α := by
  obtain ⟨d, A, B, d0, e, e', l⟩ := l
  have k : ∀ A : CoreArithmeticNs1920 D.n ℤ, MatrixLinearNs2860 (fun _ => A) (matrix_linear_prop_lem_860 p (matrixMatrixDef_106 A)) := fun _ _ _ _ => artin_galois_eq_lem_6518
  have := core_arithmetic_eq_lem_17914 h3 (core_arithmetic_eq_lem_13356 h' (k A)) (core_arithmetic_eq_lem_5414 (core_arithmetic_eq_lem_13356 (k B) h) l)
  have n : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.2 d0.ne'
  rw [← inv_smul_smul₀ n α, ← inv_smul_smul₀ n β, ← e, ← e', matrix_exists_lem_176, matrix_exists_lem_176, smul_mul_assoc, mul_smul_comm]
  exact congrArg (_ • ·) this.symm
variable (fn : IsZetaLseriesExistsPred2)
include fn
theorem core_arithmetic_exists_lem_1144 (hk : ArtinGaloisNs3002 D D d α) (h : CoreArithmeticNs740 C y y' u τ) (h' : CoreArithmeticNs740 C (mvpoly_poly_eq_lem_4 α y) z' v τ) :
    ∃ β, ArtinGaloisNs3002 D D d β ∧ z' = mvpoly_poly_eq_lem_4 β y' ∧ matrix_linear_prop_lem_860 p β * u = v * matrix_linear_prop_lem_860 p α := by
  obtain ⟨k, w, m, l⟩ := h
  obtain ⟨-, w', m', l'⟩ := h'
  obtain ⟨d0, -, h1, h2, h4, h5⟩ := complex_analytic_iff_lem_66.1 hk
  obtain ⟨β, g, s, t⟩ := fn D D C C τ α y y' z' w w' h1 m m'
  obtain ⟨β', g', s', -⟩ := fn D D C C τ α⁻¹ _ z' y' w' w h2 m' (by
    rwa [show _ *ᵥ _ = y from (core_arithmetic_eq_lem_9512 α⁻¹ α y).symm.trans (by rw [core_arithmetic_eq_lem_21856 hk, matrix_linear_ne_zero_lem_240])])
  have q := core_arithmetic_eq_lem_12478 h3 s l l'
  have i : β' * β = 1 := core_arithmetic_eq_lem_23236 (matrix_linear_exists_lem_978 h3 k.1 (by
    rw [matrix_eq_lem_1392, mul_assoc, q, ← mul_assoc, core_arithmetic_eq_lem_12478 h3 s' l' l, mul_assoc, core_arithmetic_eq_lem_19636 hk, convex_measure_eq_lem_3208, mul_one, one_mul]))
  obtain rfl := inv_eq_left_inv i
  exact ⟨β, complex_analytic_iff_lem_66.2 ⟨d0, mul_eq_one_comm.1 i, g, g', matrix_linear_exists_lem_1246 s m h4, matrix_linear_exists_lem_1246 s' m' h5⟩, t, q⟩
theorem core_arithmetic_eq_lem_8916 (t : MatrixLinearNs2828 y a z b) (h : CoreArithmeticNs740 C y y' u τ) (h' : CoreArithmeticNs740 C z z' v τ) : MatrixLinearNs2828 y' (u * a) z' (v * b) := by
  obtain ⟨d, α, c, hk, rfl, rfl⟩ := t
  obtain ⟨β, g, s, q⟩ := core_arithmetic_exists_lem_1144 h3 fn hk h h'
  exact ⟨d, β, c, g, s, by rw [← mul_assoc, ← q, mul_assoc]⟩
theorem core_arithmetic_prop_lem_2154 (f : e.w.IsValLtPred4 τ ∨ e.w.ArtinGaloisNs1728 τ) (co : ∀ x, (τ' x : ℂ) = τ x) (nu : ∀ a, e.v.ν (τ a) = e.v.ν a)
    (matrixLinearDef_800 : ∀ y y' w, C.SchemesCurvesNs244 τ y y' w → ∃ u ∈ matrix_linear_exists_lem_1216 D p 3, MatrixLinearNs2860 w u) : ArtinGaloisNs636 e τ τ' := by
  refine ⟨co, nu, (e.prod_mem_of_submodule_lem_12.fix τ f).1, matrixLinearDef_800, ?_, ?_⟩
  · rintro c m c' m' d α β x x₁ y y' u u₁ E E₁ E' E₁' k hk o o₁ ⟨j, w, h, l⟩ ⟨-, w₁, h₁, l₁⟩ q
    obtain ⟨β', -, s, -⟩ := fn D D C C τ α y y' _ w w₁ hk.2.1 h h₁
    obtain rfl := core_arithmetic_eq_lem_23236 (matrix_linear_exists_lem_978 h3 j.1 ((core_arithmetic_eq_lem_12478 h3 s l l₁).trans q.symm))
    exact e.val_fld_2590.sg τ τ' f co c m c' m' d α _ x x₁ y y' w w₁ E E₁ E' E₁' k hk o o₁ h h₁ s
  rintro M m c y y' z z' u v ⟨-, w, h, l⟩ ⟨-, w', h', l'⟩ q s
  obtain ⟨a, matrix_eq_lem_2602, x, E, o⟩ := e.val_fld_2590.cover M y c (matrix_linear_mem_lem_586 s)
  obtain ⟨x', E', o', n⟩ := matrix_linear_exists_lem_104 o s
  obtain ⟨b, -, ι, -, -, t⟩ := e.val_fld_2590.sig τ τ' _ y y' w f co h a matrix_eq_lem_2602
  have m' : 0 < 3 * M := by omega
  have c' := (matrix_linear_eq_lem_12938 h3).mul_left c
  obtain ⟨_, r⟩ := t x y E y' w o h (matrix_zmod_iff_lem_12.2 rfl)
  obtain ⟨_, r'⟩ := t x' z E' z' w' o' h' (combinatorics_graph_eq_of_coprime_lem_2 m' c' (core_arithmetic_dvd_lem_168 (l' _ m' c') (matrix_eq_lem_450 (core_arithmetic_dvd_lem_168 (l _ m' c') q))))
  exact coprime_exists_of_ideal_lem r r' fun f => core_arithmetic_prop_lem_2992 co nu n _
theorem ArtinGaloisNs636.comp (G : ArtinGaloisNs636 e τ τ') (G' : ArtinGaloisNs636 e τ₂ τ₂') : ArtinGaloisNs636 e (τ.trans τ₂) (τ₂'.comp τ') := by
  have sp : ∀ {y y' y'' : IsPolynomialRingsEqPred490 D.n ℝ} {u v : CoreArithmeticNs1920 D.n (PolynomialRingsNs402 p)}, CoreArithmeticNs740 C y y' u τ → CoreArithmeticNs740 C y y'' v (τ.trans τ₂) →
      ∃ v', CoreArithmeticNs740 C y' y'' v' τ₂ ∧ v = v' * u := fun h ⟨_, _, m, l⟩ =>
    let ⟨v', s, t⟩ := h.split G'.matrixLinearDef_800 m; ⟨v', s, core_arithmetic_eq_lem_17914 h3 l t⟩
  refine ⟨fun x => (G'.co _).trans (congrArg τ₂ (G.co x)), fun a => (G'.nu _).trans (G.nu a), (congrArg τ₂ G.matrixDef_896).trans G'.matrixDef_896,
    fun y y' w m => ?_, fun c m c' m' d α β x x₁ y y' u u₁ E E₁ E' E₁' k hk o o₁ h h₁ q o' h_step_hyp_28310 f => ?_,
    fun M m c y y' z z' u v h h' q s => ?_⟩
  · obtain ⟨_, u, h⟩ := G.ex (C.wf _ _ _ _ m).1
    obtain ⟨v, s, t⟩ := h.split G'.matrixLinearDef_800 m
    exact ⟨_, matrix_mem_lem_130 s.1 h.1, t⟩
  · obtain ⟨z, a, r⟩ := G.ex h.X.1
    obtain ⟨z₁, a₁, r₁⟩ := G.ex h₁.X.1
    obtain ⟨δ, hk', rfl, q'⟩ := core_arithmetic_exists_lem_1144 h3 fn hk r r₁
    obtain ⟨F, s⟩ := G.on m o r
    obtain ⟨F₁, s₁⟩ := G.on m' o₁ r₁
    obtain ⟨b, t, rfl⟩ := sp r h
    obtain ⟨b₁, t₁, rfl⟩ := sp r₁ h₁
    exact G'.sg c m c' m' d δ β _ _ z y' b b₁ F F₁ E' E₁' _ hk' s s₁ t t₁ (matrix_linear_exists_lem_978 h3 r.1.1 (by
      rw [mul_assoc, q, mul_assoc, mul_assoc, q'])) o' h_step_hyp_28310 (G.sg c m c' m' d α δ x x₁ y z a a₁ E E₁ F F₁ k hk o o₁ r r₁ q' s s₁ f)
  obtain ⟨z₁, b, r'⟩ := G.ex h'.X.1
  obtain ⟨y₁, a, r, j⟩ := G.matrix_linear_prop_of_mvpoly_poly_lem_16 h3 m c r' h.X.1
  obtain ⟨u, t, rfl⟩ := sp r h
  obtain ⟨v, t', rfl⟩ := sp r' h'
  refine G'.sp M m c _ _ _ _ u v t t' ?_ (G.sp M m c _ _ _ _ a b r r' j s)
  simpa only [mul_assoc, core_arithmetic_mem_lem_406 h3 r'.1.1, mul_one] using
    matrix_linear_eq_lem_278 (core_arithmetic_iff_lem_468.1 r'.1.2.2) (core_arithmetic_dvd_lem_168 (matrix_eq_lem_450 (matrix_linear_eq_lem_10978 (fun _ => core_arithmetic_mem_lem_518 t.1) j)) q)
theorem deriv_zmod_eq_of_mvpoly_poly_lem_2 (matrixLinearDef_800 : ∀ y y' w, C.SchemesCurvesNs244 e.v.σ y y' w → ∃ u ∈ matrix_linear_exists_lem_1216 D p 3, MatrixLinearNs2860 w u) :
    (∃ τ', ArtinGaloisNs636 e e.v.σ τ') ∧ ∀ f : ℕ, ∃ τ', ArtinGaloisNs636 e (e.v.σ ^ f) τ' := by
  have nu := fun a => (e.v.fr a).1
  have G : ArtinGaloisNs636 e e.v.σ ((e.v.σ.toRingHom.comp e.w.V.subtype).codRestrict e.w.V fun a =>
      (e.matrixDetDef_36 _).2 ((nu _).trans_le ((e.matrixDetDef_36 _).1 a.2))) :=
    core_arithmetic_prop_lem_2154 h3 fn (.inl fun x m => e.toLoc.core_arithmetic_le_lem_36.2 ((e.v.fr x).2 ((e.matrixDetDef_36 x).1 m))) (fun _ => rfl) nu matrixLinearDef_800
  refine ⟨⟨_, G⟩, fun f => ?_⟩
  induction f with
  | zero =>
    rw [pow_zero]
    refine ⟨.id _, core_arithmetic_prop_lem_2154 (τ := .refl ℂ) h3 fn (.inr fun x _ => by simp) (fun _ => rfl) (fun _ => rfl) fun y y' w m => ?_⟩
    obtain ⟨γ, g, -, t⟩ := (C.one y (C.wf _ _ _ _ m).1 y' w).1 m
    exact ⟨_, core_arithmetic_mem_lem_744 h3 (core_arithmetic_mem_lem_1154 g), fun M m _ => core_arithmetic_eq_lem_21358 (t M m)⟩
  | succ f ih =>
    rw [pow_succ']
    exact ih.elim fun _ G' => ⟨_, G'.comp h3 fn G⟩

end PureShimura.CoreArithmeticNs1734.A
