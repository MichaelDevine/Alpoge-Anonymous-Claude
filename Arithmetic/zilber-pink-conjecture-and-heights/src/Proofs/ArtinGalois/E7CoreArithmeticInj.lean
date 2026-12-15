import Proofs.MatrixLinear.E7MvpolyPoly42

set_option autoImplicit false
noncomputable section
namespace PureShimura.E7
open Matrix PureShimura.L PureShimura.PolynomialRingsNs606 PureShimura.E PureShimura.E.MatrixLinearNs1048 PureShimura.Top.U Module NumberField
open PureShimura.MatrixLinearNs806 (CombinatoricsGraphNs978 matrix_inj_eq_lem_4 matrix_linear_eq_of_matrix_lem_974)
open W (IsMatrixPrimeNormExistsPred4 coreArithmeticDef_224 IsPolynomialRingsNeZeroPred)
variable {F : Type} [Field F] [NumberField F] {D₀ D : PolynomialRingsNs280}
structure CoreArithmeticInjNs2 (ι : MatrixLinearNs898 D₀ D) (ω : F →+* CoreArithmeticNs1920 D.n ℚ) (e : CoreArithmeticNs1920 D₀.n F) (P : CombinatoricsGraphNs978 D₀.n D.n F) : Prop where
  matrix_linear_le_lem_2338 : IsPolynomialRingsNeZeroPred D
  complexAnalyticDef_134 : ∃ X, IsMatrixPrimeNormExistsPred4 D₀ D ι 1 X
  cen : Set.range ω = W.IsMvpolyPolyExistsPred54 D
  polynomial_rings_ne_zero_of_matrix_abs_lem : ∀ a, submoduleDef_248 a ∈ Submodule.span ℤ {v | ∃ (b : 𝓞 F) (x : IsPolynomialRingsEqPred490 D₀.n ℤ), v = ω b *ᵥ ι *ᵥ submoduleDef_248 x}
  lt : ArtinGaloisFramesNs D₀.L e P
  logHeightFinrankDef_2 : MatrixLinearNs2806 D.L D₀.L P
  om : ∀ f, P * mvpolyPolyMvpolyDef_106 F (ω f) = f • P
  io : P * mvpolyPolyMvpolyDef_106 F ι = e
theorem val_exists_of_deriv_coeff_lem [IsTotallyReal F] (s : IsPolynomialRingsNeZeroPred D₀) {ε : CoreArithmeticNs1920 D₀.n F} (c : ε ∈ coeff_eq_lem_6 D₀.L F) (id : ε * ε = ε) (ε0 : ε ≠ 0)
    (e2 : ∀ X ∈ coeff_eq_lem_6 D₀.L F, ∃ t : F, X * ε = t • ε) : ∃ D ι ω P, CoreArithmeticInjNs2 (D := D) ι ω ε P := by
  obtain ⟨m, P, hm, h⟩ := polynomial_rings_ne_zero_of_matrix_abs_lem c id
  obtain ⟨L', l⟩ := h.sum_eq_lem_6
  obtain ⟨ω, hω⟩ := h.artinGaloisDef_26
  obtain ⟨ι, hι⟩ := h.matrix_eq_lem_218 (k := D₀.n) 1
  rw [Matrix.map_one _ (map_zero _) (map_one _), mul_one] at hι
  have pt := fun y (p : y ∈ matrix_linear_nonempty_lem_12 D₀.L) => h.IsConvexMeasureExistsPred2 l hι p
  have gen : ∀ f x, P *ᵥ polynomialRingsDef_1212 F (ω f *ᵥ MatrixLinearNs1048.matrixMatrixDef_106 ι *ᵥ x) = ε *ᵥ (f • polynomialRingsDef_1212 F x) := fun f x => by
    rw [← matrix_linear_eq_of_matrix_lem_294, ← matrix_linear_eq_of_matrix_lem_294, mulVec_mulVec, hω, mulVec_mulVec, Matrix.smul_mul, hι, smul_mulVec, mulVec_smul]
  have supp_coeff_eq_lem_16 : ∀ x w, P *ᵥ polynomialRingsDef_1212 F x = ε *ᵥ w → x = ∑ i, ω (w i) *ᵥ MatrixLinearNs1048.matrixMatrixDef_106 ι *ᵥ Pi.single i 1 := fun x w q => h.matrix_eq_lem_410 (by
    rw [show polynomialRingsDef_1212 F (∑ i, ω (w i) *ᵥ MatrixLinearNs1048.matrixMatrixDef_106 ι *ᵥ Pi.single i 1) = ∑ i, polynomialRingsDef_1212 F (ω (w i) *ᵥ MatrixLinearNs1048.matrixMatrixDef_106 ι *ᵥ Pi.single i 1) from
      funext fun a => by simp only [polynomialRingsDef_1212, Finset.sum_apply, Rat.cast_sum], mulVec_sum, q, congrArg ε.mulVec (pi_eq_sum_univ' w),
      mulVec_sum]
    simp only [gen, matrix_linear_lt_lem_236])
  have dq := fun x => supp_coeff_eq_lem_16 x (P *ᵥ polynomialRingsDef_1212 F x) (by rw [mulVec_mulVec, h.polynomial_rings_exists_lem])
  have core_arithmetic_le_lem_4580 : ∀ x, P * mvpolyPolyMvpolyDef_106 F (ad L' ℚ (MatrixLinearNs1048.matrixMatrixDef_106 ι *ᵥ x)) = mvpolyPolyMvpolyDef_106 F (ad D₀.L ℚ x) * P := fun x => by
    rw [← matrix_eq_lem_2538, l, ← matrix_linear_eq_of_matrix_lem_294, mulVec_mulVec, hι, h.matrix_exists_lem_132, matrix_eq_lem_2538]
  have logHeightFinrankDef_2 : ∀ x, MatrixLinearNs1048.matrixMatrixDef_106 ι * ad D₀.L ℚ x = ad L' ℚ (MatrixLinearNs1048.matrixMatrixDef_106 ι *ᵥ x) * MatrixLinearNs1048.matrixMatrixDef_106 ι := fun x => h.matrix_exists_lem_128 (by
    rw [matrix_eq_lem_2100, matrix_eq_lem_2100, ← Matrix.mul_assoc, ← Matrix.mul_assoc, core_arithmetic_le_lem_4580, Matrix.mul_assoc _ P, hι, ← matrix_eq_lem_2538, mvpoly_poly_eq_lem_914.1 c])
  have ker := (s.2 (LinearMap.ker (MatrixLinearNs1048.matrixMatrixDef_106 ι).mulVecLin) fun x y (e : MatrixLinearNs1048.matrixMatrixDef_106 ι *ᵥ y = 0) => show MatrixLinearNs1048.matrixMatrixDef_106 ι *ᵥ _ = 0 by
    rw [mulVec_mulVec, logHeightFinrankDef_2, ← mulVec_mulVec, e, mulVec_zero]).resolve_right fun t => ε0 (by
      rw [← hι, ext_iff_mulVec.2 fun v => (show MatrixLinearNs1048.matrixMatrixDef_106 ι *ᵥ v = 0 from t.ge (Submodule.mem_top (x := v))).trans (zero_mulVec v).symm,
        matrix_sum_eq_zero_lem_10, Matrix.mul_zero])
  have core_arithmetic_eq_lem_3926 : ∀ f, ω f ∈ coeff_eq_lem_6 L' ℚ := fun f => mvpoly_poly_eq_lem_914.2 fun z => h.matrix_exists_lem_128 (by
    rw [matrix_eq_lem_2100, matrix_eq_lem_2100, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hω, ← matrix_eq_lem_2538, Matrix.smul_mul, l, Matrix.mul_assoc, hω, Matrix.mul_smul])
  have cen : ∀ ψ ∈ coeff_eq_lem_6 L' ℚ, ∃ f, ω f = ψ := fun ψ a => by
    have b : P * mvpolyPolyMvpolyDef_106 F (ψ * MatrixLinearNs1048.matrixMatrixDef_106 ι) ∈ coeff_eq_lem_6 D₀.L F := matrix_linear_mem_lem_206 fun x => by
      rw [Matrix.mul_assoc, ← matrix_eq_lem_2100, Matrix.mul_assoc, logHeightFinrankDef_2, ← Matrix.mul_assoc ψ, mvpoly_poly_eq_lem_914.1 a, Matrix.mul_assoc, matrix_eq_lem_2100,
        ← Matrix.mul_assoc, core_arithmetic_le_lem_4580, Matrix.mul_assoc]
    obtain ⟨t, q⟩ := e2 _ b
    rw [matrix_linear_eq_lem_2360 D₀.mem b c, ← Matrix.mul_assoc, h.polynomial_rings_exists_lem, ← hι, ← Matrix.smul_mul, ← hω, Matrix.mul_assoc, ← matrix_eq_lem_2100] at q
    refine ⟨t, ext_iff_mulVec.2 fun x => ?_⟩
    rw [dq x, mulVec_sum, mulVec_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mulVec_mulVec, mulVec_mulVec _ ψ, matrix_linear_eq_lem_2360 (pt _ D₀.mem) (core_arithmetic_eq_lem_3926 t) (core_arithmetic_eq_lem_3926 _), matrix_linear_eq_lem_2360 (pt _ D₀.mem) a (core_arithmetic_eq_lem_3926 _), ← mulVec_mulVec,
      ← mulVec_mulVec, mulVec_mulVec _ ψ, h.matrix_exists_lem_128 q, ← mulVec_mulVec]
  refine ⟨⟨m, L', _, pt _ D₀.mem⟩, MatrixLinearNs1048.matrixMatrixDef_106 ι, ω, P, matrix_linear_eq_lem_11428 (fun z => s.1 ?_) fun a u z => ?_, ⟨(matrix_linear_mem_lem_2370 L' ℤ).det.natAbs,
    ⟨1, one_pos, le_rfl, fun i k => (Rat.den_intCast _).dvd⟩, ?_, logHeightFinrankDef_2, fun y a => artin_galois_mem_of_cont_lem pt a, (Int.abs_eq_natAbs _).le,
      fun x _ => ?_⟩, Set.ext fun ψ => ⟨?_, fun a => cen ψ (mvpoly_poly_eq_lem_914.2 a)⟩, fun x => ?_, h, l, hω, hι⟩
  · have : D₀.y₀ ∈ matrixLinearDef_666 ((⊥ : MatrixLinearNs1520 m).comap (MatrixLinearNs1048.matrixMatrixDef_106 ι).mulVecLin) := submodule_matrix_iff_lem_6.2 ((show submoduleMatrixMatrixDef_2 (MatrixLinearNs1048.matrixMatrixDef_106 ι) *ᵥ D₀.y₀ = 0 from z) ▸ zero_mem _)
    rw [Submodule.comap_bot, ker] at this
    exact (submodule_iff_lem_198 (W := ⊥)).2 (fun x a => by rw [(Submodule.mem_bot ℚ).1 a]; exact funext fun _ => Rat.cast_zero) this
  · obtain ⟨f, rfl⟩ := cen a u
    exact ⟨ω f⁻¹, by rw [← map_mul, mul_inv_cancel₀ fun q => z (by rw [q, map_zero]), map_one]⟩
  · exact (LinearMap.finrank_range_of_inj (LinearMap.ker_eq_bot.1 ker)).trans (finrank_fin_fun ℚ)
  · rw [dq x]
    exact sum_mem fun i _ => Submodule.subset_span ⟨_, _, mvpoly_poly_eq_lem_914.1 (core_arithmetic_eq_lem_3926 _), rfl⟩
  · rintro ⟨f, rfl⟩
    exact mvpoly_poly_eq_lem_914.1 (core_arithmetic_eq_lem_3926 f)
  · obtain ⟨P₀, q⟩ := h.int
    rw [supp_coeff_eq_lem_16 (submoduleDef_248 x) (matrixLinearDef_1582 F ∘ (P₀ *ᵥ fun i => x i)) (by
      rw [sum_eq_lem_322, mulVec_mulVec, ← q]
      exact congrArg _ (funext fun i => (Rat.cast_intCast _).trans (map_intCast (matrixLinearDef_1582 F) _).symm))]
    exact sum_mem fun i _ => Submodule.subset_span ⟨_, Pi.single i 1, by rw [complex_analytic_eq_zero_lem_32]; rfl⟩
variable {l : ℕ} [Fact l.Prime] {ι : MatrixLinearNs898 D₀ D} {ω : F →+* CoreArithmeticNs1920 D.n ℚ} {e : CoreArithmeticNs1920 D₀.n F} {P : CombinatoricsGraphNs978 D₀.n D.n F} (i : F →+* IsAbsIffPred30 l)
variable (P) in
def core_arithmetic_ne_zero_lem_632 : IsPolynomialRingsEqPred490 D.n ℚ_[l] →ₗ[ℚ_[l]] IsPolynomialRingsEqPred490 D₀.n (IsAbsIffPred30 l) :=
  (P.map i).mulVecLin.restrictScalars ℚ_[l] ∘ₗ (Algebra.linearMap ℚ_[l] (IsAbsIffPred30 l)).compLeft _
omit [NumberField F] in
theorem artin_galois_eq_lem_2536 (b : IsPolynomialRingsEqPred490 D.n ℚ_[l]) : core_arithmetic_ne_zero_lem_632 P i b = P.map i *ᵥ (abelian_heights_le_lem_112 l ∘ b) := rfl
variable (P) in
structure ArtinGaloisNs1958 (ε : CoreArithmeticNs1920 D.n ℚ_[l]) : Prop where
  c : ε ∈ coeff_eq_lem_6 D.L ℚ_[l]
  id : ε * ε = ε
  ker : ∀ b, core_arithmetic_ne_zero_lem_632 P i b = 0 ↔ ε *ᵥ b = 0
variable {i} {ε : CoreArithmeticNs1920 D.n ℚ_[l]} {a b : IsPolynomialRingsEqPred490 D.n ℚ_[l]} {V : CoreArithmeticNs2466 D.n ℚ_[l]}
omit [NumberField F] in
theorem ArtinGaloisNs1958.polynomial_rings_exists_lem (t : ArtinGaloisNs1958 P i ε) (b : IsPolynomialRingsEqPred490 D.n ℚ_[l]) : core_arithmetic_ne_zero_lem_632 P i (ε *ᵥ b) = core_arithmetic_ne_zero_lem_632 P i b :=
  sub_eq_zero.1 ((map_sub _ _ _).symm.trans ((t.ker _).2 (by rw [mulVec_sub, mulVec_mulVec, t.id, sub_self])))
omit [NumberField F] in
theorem ArtinGaloisNs1958.inj (t : ArtinGaloisNs1958 P i ε) (u : ε *ᵥ a = a) (v : ε *ᵥ b = b) (h : core_arithmetic_ne_zero_lem_632 P i a = core_arithmetic_ne_zero_lem_632 P i b) : a = b := by
  have := (t.ker (a - b)).1 (by rw [map_sub, h, sub_self])
  rwa [mulVec_sub, u, v, sub_eq_zero] at this
namespace CoreArithmeticInjNs2
variable (h : CoreArithmeticInjNs2 ι ω e P)
include h
omit [Fact l.Prime] in
theorem core_arithmetic_eq_lem_3926 (f : F) : ω f ∈ coeff_eq_lem_6 D.L ℚ := mvpoly_poly_eq_lem_914.2 (h.cen.le ⟨f, rfl⟩)
omit [Fact l.Prime] in
theorem int (b : 𝓞 F) : ∃ A, ω b = PolynomialRingsNs1684.matrixMatrixDef_106 A := by
  obtain ⟨P₀, q⟩ := h.lt.int
  obtain ⟨B, r⟩ := h.lt.matrix_eq_lem_218 (b • P₀)
  refine ⟨B, h.lt.matrix_exists_lem_128 ((h.om b).trans (Eq.trans ?_ r.symm))⟩
  rw [q, ← Matrix.mul_smul]
  exact congrArg _ (Matrix.ext fun _ _ => (map_mul (matrixLinearDef_1582 F) _ _).symm)
omit [Fact l.Prime] in
theorem artin_galois_le_of_submodule_sum_lem (a : IsPolynomialRingsEqPred490 D.n ℤ) : submoduleDef_248 a ∈ Submodule.span ℤ {v | ∃ z x, E.IsMvpolyPolyExistsPred54 D ⊤ z ∧ v = PolynomialRingsNs1684.matrixMatrixDef_106 z *ᵥ ι *ᵥ submoduleDef_248 x} := by
  refine Submodule.span_mono ?_ (h.polynomial_rings_ne_zero_of_matrix_abs_lem a)
  rintro _ ⟨b, x, rfl⟩
  obtain ⟨A, r⟩ := h.int b
  refine ⟨A, x, fun a _ => ⟨trivial, fun b' _ => matrix_inj_eq_lem_4 ?_⟩, by rw [r]⟩
  simp only [matrix_linear_eq_of_matrix_lem_974]
  rw [show MatrixLinearNs806.matrixMatrixDef_106 (ad D.L ℤ a) = _ from matrix_sum_eq_lem_132 (Int.castRingHom ℚ) a]
  exact matrix_eq_lem_2606 (r ▸ h.core_arithmetic_eq_lem_3926 b : PolynomialRingsNs1684.matrixMatrixDef_106 A ∈ _) _ _
theorem matrix_linear_le_of_matrix_lem_2 (a b) : core_arithmetic_ne_zero_lem_632 P i (ad D.L ℚ_[l] a *ᵥ b) = ad D₀.L _ (core_arithmetic_ne_zero_lem_632 P i a) *ᵥ core_arithmetic_ne_zero_lem_632 P i b := by
  rw [artin_galois_eq_lem_2536, sum_eq_lem_322, matrix_sum_eq_lem_132, (linear_recurrence_prop_of_matrix_lem i h.logHeightFinrankDef_2).matrix_linear_le_of_matrix_lem_2, artin_galois_eq_lem_2536, artin_galois_eq_lem_2536]
theorem pm {r : ℕ} (A : CombinatoricsGraphNs978 D.n r ℚ) (b) : core_arithmetic_ne_zero_lem_632 P i (mvpolyPolyMvpolyDef_106 ℚ_[l] A *ᵥ b) = (P * mvpolyPolyMvpolyDef_106 F A).map i *ᵥ (abelian_heights_le_lem_112 l ∘ b) := by
  rw [artin_galois_eq_lem_2536, sum_eq_lem_322, matrix_eq_lem_874, mulVec_mulVec, Matrix.map_mul, matrix_eq_lem_874]
theorem core_arithmetic_eq_lem_16174 (f : F) (b) : core_arithmetic_ne_zero_lem_632 P i (mvpolyPolyMvpolyDef_106 ℚ_[l] (ω f) *ᵥ b) = i f • core_arithmetic_ne_zero_lem_632 P i b := by
  rw [h.pm, h.om, artin_galois_eq_lem_2536, ← smul_mulVec]
  exact congrArg (· *ᵥ _) (Matrix.ext fun _ _ => map_mul i _ _)
theorem coreArithmeticDef_34 (b) : core_arithmetic_ne_zero_lem_632 P i (mvpolyPolyMvpolyDef_106 ℚ_[l] ι *ᵥ b) = e.map i *ᵥ (abelian_heights_le_lem_112 l ∘ b) := by rw [h.pm, h.io]
theorem combinatorics_graph_eq_lem_5482 (b) : e.map i *ᵥ core_arithmetic_ne_zero_lem_632 P i b = core_arithmetic_ne_zero_lem_632 P i b := by rw [artin_galois_eq_lem_2536, mulVec_mulVec, ← Matrix.map_mul, h.lt.polynomial_rings_exists_lem]
theorem mvpoly_poly_eq_lem_1066 : e.map i ∈ coeff_eq_lem_6 D₀.L (IsAbsIffPred30 l) ∧ e.map i * e.map i = e.map i := ⟨coeff_mem_lem_224 i h.lt.cf, by rw [← Matrix.map_mul, h.lt.id]⟩
theorem top {N : CoreArithmeticNs2466 D₀.n (IsAbsIffPred30 l)} (u : ∀ b, core_arithmetic_ne_zero_lem_632 P i b ∈ N) (x) : e.map i *ᵥ x ∈ N :=
  linear_recurrence_mem_lem_136 (V := N.comap (e.map i).mulVecLin) (fun v => by
    rw [Submodule.mem_comap, mulVecLin_apply, ← linear_recurrence_mem_lem_10 (abelian_heights_le_lem_112 l), ← h.coreArithmeticDef_34]; exact u _) x
variable (i) in
theorem artin_galois_exists_lem_962 : ∃ ε, ArtinGaloisNs1958 P i ε := by
  obtain ⟨ε, c, d, r⟩ := matrix_linear_iff_of_submodule_lem_24 D.mem (N := LinearMap.ker (core_arithmetic_ne_zero_lem_632 P i)) (matrix_linear_eq_lem_426.2 fun x b u => by
    rw [LinearMap.mem_ker, h.matrix_linear_le_of_matrix_lem_2, LinearMap.mem_ker.1 u, mulVec_zero])
  refine ⟨1 - ε, sub_mem (one_mem _) c, IsIdempotentElem.one_sub d, fun b => ?_⟩
  rw [← LinearMap.mem_ker, ← r, linear_recurrence_iff_lem_22 d, sub_mulVec, one_mulVec, sub_eq_zero, eq_comm]
theorem artin_galois_exists_of_submodule_lem (s : ∀ f, ∀ v ∈ V, mvpolyPolyMvpolyDef_106 ℚ_[l] (ω f) *ᵥ v ∈ V) {c} (m : c ∈ Algebra.adjoin ℚ_[l] (Set.range i)) :
    ∀ w ∈ V.map (core_arithmetic_ne_zero_lem_632 P i), c • w ∈ V.map (core_arithmetic_ne_zero_lem_632 P i) := by
  induction m using Algebra.adjoin_induction with
  | mem c m => exact fun _ ⟨v, u, q⟩ => m.elim fun f r => ⟨_, s f v u, by rw [h.core_arithmetic_eq_lem_16174, r, q]⟩
  | algebraMap c => exact fun w u => by rw [algebraMap_smul]; exact Submodule.smul_mem _ c u
  | add a b _ _ p q => exact fun w u => by rw [add_smul]; exact add_mem (p w u) (q w u)
  | mul a b _ _ p q => exact fun w u => by rw [mul_smul]; exact p _ (q w u)
theorem sum_eq_lem_20 (t : ArtinGaloisNs1958 P i ε) (s : ∀ f, ∀ v ∈ V, mvpolyPolyMvpolyDef_106 ℚ_[l] (ω f) *ᵥ v ∈ V) (m : core_arithmetic_ne_zero_lem_632 P i b ∈ Submodule.span (IsAbsIffPred30 l) (core_arithmetic_ne_zero_lem_632 P i '' (V : Set _))) :
    ε *ᵥ b ∈ V := by
  let A := Algebra.adjoin ℚ_[l] (Set.range i)
  let E := A.toIntermediateField fun x u => A.inv_mem_of_algebraic (x := ⟨x, u⟩) (Algebra.IsAlgebraic.isAlgebraic x)
  obtain ⟨φ, q⟩ := (Algebra.linearMap E (IsAbsIffPred30 l)).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 (algebraMap E (IsAbsIffPred30 l)).injective)
  have en : ∀ b (t : IsAbsIffPred30 l), (fun k => (φ ((t • core_arithmetic_ne_zero_lem_632 P i b) k)).1) = (φ t).1 • core_arithmetic_ne_zero_lem_632 P i b := fun b t => funext fun k => by
    have : core_arithmetic_ne_zero_lem_632 P i b k ∈ A := show ∑ j, i (P k j) * abelian_heights_le_lem_112 l (b j) ∈ A from sum_mem fun j _ =>
      A.mul_mem (Algebra.subset_adjoin (Set.mem_range_self _)) (A.algebraMap_mem _)
    rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_comm, mul_comm (φ t).1]
    exact congrArg Subtype.val (submodule_iff_lem_172 φ ⟨_, this⟩ t)
  have k : ∀ w ∈ Submodule.span (IsAbsIffPred30 l) (core_arithmetic_ne_zero_lem_632 P i '' (V : Set _)), ∀ t : IsAbsIffPred30 l, (fun k => (φ ((t • w) k)).1) ∈ V.map (core_arithmetic_ne_zero_lem_632 P i) := fun w u => by
    induction u using Submodule.span_induction with
    | mem w u => exact fun t => by obtain ⟨v, u, rfl⟩ := u; rw [en]; exact h.artin_galois_exists_of_submodule_lem s (φ t).2 _ ⟨v, u, rfl⟩
    | zero => exact fun t => by simp only [smul_zero, Pi.zero_apply, map_zero]; exact zero_mem _
    | add x y _ _ p q => exact fun t => by simp only [smul_add, Pi.add_apply, map_add]; exact add_mem (p t) (q t)
    | smul c x _ p => exact fun t => by rw [smul_smul]; exact p _
  obtain ⟨v, u, r⟩ := k _ m 1
  rw [en, show φ 1 = 1 from LinearMap.congr_fun q 1, OneMemClass.coe_one, one_smul, ← sub_eq_zero, ← map_sub, t.ker, mulVec_sub,
    sub_eq_zero] at r
  exact r ▸ submodule_eq_zero_lem_16 (fun X c => (h.cen.ge (mvpoly_poly_eq_lem_914.1 c)).elim fun f q => q ▸ s f) t.c v u
theorem lift (t : ArtinGaloisNs1958 P i ε) {w} (u : ∀ k, w k ∈ Submodule.span ℚ_[l] (Set.range i)) (v : e.map i *ᵥ w = w) :
    ∃ b, ε *ᵥ b = b ∧ core_arithmetic_ne_zero_lem_632 P i b = w := by
  obtain ⟨b, -, q⟩ : w ∈ (⊤ : CoreArithmeticNs2466 D.n ℚ_[l]).map (core_arithmetic_ne_zero_lem_632 P i) := by
    rw [← v, pi_eq_sum_univ' w, mulVec_sum]
    refine sum_mem fun k _ => ?_
    rw [mulVec_smul, ← matrix_linear_lt_lem_236, ← linear_recurrence_mem_lem_10 (abelian_heights_le_lem_112 l), ← h.coreArithmeticDef_34]
    exact h.artin_galois_exists_of_submodule_lem (V := ⊤) (fun _ _ _ => trivial) (Algebra.span_le_adjoin _ _ (u k)) _ ⟨_, trivial, rfl⟩
  exact ⟨ε *ᵥ b, by rw [mulVec_mulVec, t.id], (t.polynomial_rings_exists_lem b).trans q⟩
theorem norm_sum_eq_lem_28 (u : a ∈ matrix_linear_prop_lem_2132 D.L V) : core_arithmetic_ne_zero_lem_632 P i a ∈ matrix_linear_prop_lem_2132 D₀.L (Submodule.span (IsAbsIffPred30 l) (core_arithmetic_ne_zero_lem_632 P i '' (V : Set _))) :=
  matrix_linear_iff_lem_1104.2 ((Submodule.span_le (p := (Submodule.span (IsAbsIffPred30 l) (core_arithmetic_ne_zero_lem_632 P i '' (V : Set _))).comap (ad D₀.L _ (core_arithmetic_ne_zero_lem_632 P i a)).mulVecLin)).2
    fun _ ⟨v, w, q⟩ => Submodule.subset_span ⟨_, matrix_linear_iff_lem_1104.1 u v w, q ▸ h.matrix_linear_le_of_matrix_lem_2 a v⟩)
theorem mvpoly_poly_coeff_ne_zero_lem (computable_le_lem_16 : SubmodulePrimeStruct2) (t : ArtinGaloisNs1958 P i ε) (d : PolynomialRingsNs1070 D₀.L (LinearMap.range (e.map i).mulVecLin)) : CoreArithmeticNs226 D ε := by
  refine ⟨⟨t.id, mvpoly_poly_eq_lem_914.1 t.c, ⟨fun z => d.1.1 (eq_bot_iff.2 fun _ ⟨x, q⟩ => q ▸ h.top (N := ⊥) (fun b => (t.ker b).2 (z.le ⟨b, rfl⟩)) x),
    matrix_linear_eq_lem_426.2 fun x _ ⟨b, q⟩ => ⟨_, (matrix_eq_lem_2606 t.c x b).trans (congrArg _ q)⟩⟩, fun V ⟨z, n⟩ le _ ⟨b, q⟩ => ?_⟩,
    computable_le_lem_16 F _ ω l ε h.int (submodule_mem_lem_202 (fun X c => Submodule.subset_span ⟨X, h.cen.ge (mvpoly_poly_eq_lem_914.1 c), rfl⟩) t.c) t.id⟩
  obtain ⟨η, c, -, r⟩ := matrix_linear_iff_of_submodule_lem_24 D.mem n
  obtain ⟨v, u, v0⟩ := (Submodule.ne_bot_iff V).1 z
  refine q ▸ h.sum_eq_lem_20 t (fun f w m => ?_) ((artin_galois_eq_of_mvpoly_poly_lem_322 (V := Submodule.span (IsAbsIffPred30 l) (core_arithmetic_ne_zero_lem_632 P i '' (V : Set _))) h.mvpoly_poly_eq_lem_1066.1 h.mvpoly_poly_eq_lem_1066.2 d
    ((Submodule.ne_bot_iff _).2 ⟨_, Submodule.subset_span ⟨v, u, rfl⟩,
    fun z => v0 (((linear_recurrence_iff_lem_22 t.id).1 (le u)).symm.trans ((t.ker v).1 z))⟩) (Submodule.span_le.2 fun _ ⟨x, _, q⟩ => ⟨_, q ▸ h.combinatorics_graph_eq_lem_5482 x⟩)
    (h.top fun b => h.norm_sum_eq_lem_28 (n.ge trivial))).ge ⟨_, h.combinatorics_graph_eq_lem_5482 b⟩)
  obtain ⟨x, rfl⟩ := r.ge m
  exact r.le ⟨mvpolyPolyMvpolyDef_106 _ (ω f) *ᵥ x, by simp only [mulVecLin_apply, mulVec_mulVec, matrix_linear_eq_lem_2360 D.mem c (matrix_linear_mem_lem_1180 (h.core_arithmetic_eq_lem_3926 f))]⟩
open Polynomial in
theorem matrix_linear_eq_zero_lem_1342 (t : ArtinGaloisNs1958 P i ε) {i' : F →+* IsAbsIffPred30 l} (d : ∃ a, ‖i a‖ ≠ ‖i' a‖) (b) : core_arithmetic_ne_zero_lem_632 P i' (ε *ᵥ b) = 0 := by
  obtain ⟨a, d⟩ := d
  have q : ∀ (j : F →+* IsAbsIffPred30 l) (Q : ℚ_[l][X]) b, core_arithmetic_ne_zero_lem_632 P j (aeval (mvpolyPolyMvpolyDef_106 ℚ_[l] (ω a)) Q *ᵥ b) = aeval (j a) Q • core_arithmetic_ne_zero_lem_632 P j b := fun j Q => by
    induction Q using Polynomial.induction_on with
    | C c =>
      exact fun b => by
        rw [aeval_C, aeval_C, Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec, map_smul, algebraMap_smul]
    | add p q u v => exact fun b => by rw [map_add, map_add, add_mulVec, map_add, u, v, add_smul]
    | monomial k c u =>
      exact fun b => by
        rw [pow_succ, ← mul_assoc, map_mul, map_mul _ _ X, aeval_X, aeval_X, ← mulVec_mulVec, u, h.core_arithmetic_eq_lem_16174, mul_smul]
  have z := (t.ker _).1 ((q i (minpoly _ (i a)) b).trans (by rw [minpoly.aeval, zero_smul]))
  rw [mulVec_mulVec, matrix_linear_eq_lem_2360 D.mem t.c (Algebra.adjoin_le (Set.singleton_subset_iff.2 (matrix_linear_mem_lem_1180 (h.core_arithmetic_eq_lem_3926 a)))
    (aeval_mem_adjoin_singleton _ _)), ← mulVec_mulVec] at z
  refine (smul_eq_zero.1 ((q i' _ _).symm.trans ((congrArg _ z).trans (map_zero _)))).resolve_left fun r => d ?_
  obtain ⟨σ, s⟩ := minpoly.exists_algEquiv_of_root' (Algebra.IsAlgebraic.isAlgebraic _) r
  rw [← s, ArtinGaloisNs2094.norm_exists_lem_102]
end CoreArithmeticInjNs2
end PureShimura.E7
