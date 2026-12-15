import Proofs.PolynomialRings.CoreArithmeticNs3436PolynomialRingsNs2228
import Proofs.CombinatoricsGraph.PSumEq18

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs826.CoreArithmeticNs3436
open Matrix Complex Filter Topology PureShimura.MatrixLinearNs826.Ab
open CombinatoricsGraphNs1064 (IsAbsPropPred2)
open CombinatoricsGraphNs1064.P (polynomial_rings_mem_lem_578 core_arithmetic_eq_lem_24950)
open ComplexAnalyticNs6.WittSubspaceNs1056 (combinatorics_graph_le_lem_676)
variable {D : PolynomialRingsNs280} {K : CoreArithmeticNs812 D} (H : PolynomialRingsNs2228) (lv : F.CanonicalHeights) (primeDef_258 : AbelianHeightsNs16.IsMatrixLinearLtPred70) (bs : IsAbsExistsPred92) {k w r N M : ℕ} {x y : IsPolynomialRingsEqPred490 D.n ℝ} {c d : CoreArithmeticNs3204 D}
  {β γ : matrixLinearDef_768 D.n} {e : CoreArithmeticNs1920 D.n ℝ} {θ : IsPolynomialRingsEqPred490 D.n ℝ → Fin r → ℂ} {a a' g : CoreArithmeticNs1920 D.n ℚ} {f f' : IsMatrixDetPrimeExistsPred2 D}

theorem core_arithmetic_le_lem_6248 (v : M ∣ N) : D.core_arithmetic_eq_of_matrix_lem_476 N ≤ D.core_arithmetic_eq_of_matrix_lem_476 M :=
  Subgroup.closure_mono fun _ h => ⟨h.1, fun i j => (Int.natCast_dvd_natCast.2 v).trans (h.2 i j)⟩
theorem core_arithmetic_eq_lem_3866 (v : M ∣ N) (m : D.ArtinGaloisNs1316 M w f) : D.ArtinGaloisNs1316 N w f := ⟨m.1, fun γ h => m.2 γ (core_arithmetic_le_lem_6248 v h)⟩
theorem core_arithmetic_eq_lem_18252 (β γ : matrixLinearDef_768 D.n) : submoduleDef_162 (β * γ) = submoduleDef_162 β * submoduleDef_162 γ := L.matrix_eq_lem_940 β γ
def CombinatoricsGraphAlgNs (K : CoreArithmeticNs812 D) (k : ℕ) (θ : IsPolynomialRingsEqPred490 D.n ℝ → Fin r → ℂ) (c : CoreArithmeticNs3204 D) (N : ℕ) (d : CoreArithmeticNs3204 D) : Prop := d.σ = c.σ ∧ K.CombinatoricsGraphNs80 d k θ θ ∧
  ∀ w f f', k ∣ w → PolynomialRingsNs2058 D w f → D.ArtinGaloisNs1316 N w f' → K.J c w f f' → K.J d w f f'
def CoreArithmeticNs42 (K : CoreArithmeticNs812 D) (k : ℕ) (c : CoreArithmeticNs3204 D) (N : ℕ) (g a : CoreArithmeticNs1920 D.n ℚ) : Prop := PolynomialRingsNs2040 D a ∧
  ∀ w f f', k ∣ w → PolynomialRingsNs2058 D w f → D.ArtinGaloisNs1316 N w f' → K.J c w f f' → K.J c w (idealIdealDef D (submoduleMatrixMatrixDef_2 g) w f) (idealIdealDef D (submoduleMatrixMatrixDef_2 a) w f')
theorem CoreArithmeticNs42.le (v : M ∣ N) (h : CoreArithmeticNs42 K k c N g a) : CoreArithmeticNs42 K k c M g a := ⟨h.1, fun w f f' p q m => h.2 w f f' p q (core_arithmetic_eq_lem_3866 v m)⟩

theorem inj (matrix_linear_eq_lem_2184 : IsSubmoduleEqZeroPred6 D e) (q : PolynomialRingsNs2040 D a) (q' : PolynomialRingsNs2040 D a') (h : e.map ofReal * coeff_deg_sum_mem_lem D a = e.map ofReal * coeff_deg_sum_mem_lem D a') : a = a' := by
  replace h : e * submoduleMatrixMatrixDef_2 a = e * submoduleMatrixMatrixDef_2 a' := Matrix.map_injective ofReal_injective
    ((Matrix.map_mul (f := ofRealHom)).trans (h.trans (Matrix.map_mul (f := ofRealHom)).symm))
  refine Matrix.map_injective (Rat.cast_injective (α := ℝ)) (Matrix.ext fun i j => ?_)
  obtain ⟨u, hu⟩ : ∃ u, u = submoduleMatrixMatrixDef_2 a *ᵥ matrix_linear_prop_of_prime_lem_26 (Pi.single j 1) - submoduleMatrixMatrixDef_2 a' *ᵥ matrix_linear_prop_of_prime_lem_26 (Pi.single j 1) := ⟨_, rfl⟩
  have z : ∀ y ∈ D.X, ad D.L ℝ y *ᵥ u = 0 := fun y hy => by
    have := (matrix_linear_eq_lem_2184.2 u).2 y hy
    rwa [show e *ᵥ u = 0 by rw [hu, mulVec_sub, mulVec_mulVec, mulVec_mulVec, h, sub_self], sub_zero] at this
  have cont_eq_zero_lem : u = matrix_linear_prop_of_prime_lem_26 (a *ᵥ Pi.single j 1 - a' *ᵥ Pi.single j 1) := by
    rw [hu, L.matrix_eq_lem_1592, L.matrix_eq_lem_1592]
    exact funext fun _ => (Rat.cast_sub _ _).symm
  have key : ∀ b, PolynomialRingsNs2040 D b → ∀ v, (submoduleMatrixMatrixDef_2 b *ᵥ v) ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℝ *ᵥ u = v ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℝ *ᵥ u := fun b p v => by
    have : submoduleMatrixMatrixDef_2 b *ᵥ u = u := by rw [cont_eq_zero_lem, L.matrix_eq_lem_1592, p.2 _ (cont_eq_zero_lem ▸ z)]
    conv_rhs => rw [← L.MatrixLinearNs2814.matrix_linear_mem_lem_2370 (MatrixLinearNs826.K.matrix_linear_mem_lem_54 p.1).1.2 (MatrixLinearNs826.K.matrix_det_eq_lem_346 p.1), ← mulVec_mulVec, this, ← mulVec_mulVec,
      dotProduct_mulVec, vecMul_transpose]
  have u0 : u = 0 := by_contra fun n => (D.mem.2.dotProduct_mulVec_pos n).ne' (by
    rw [star_trivial, neg_mulVec, ← mulVec_mulVec, add_mulVec, one_mulVec, smul_mulVec, sq, ← mulVec_mulVec, z _ CombinatoricsGraphNs1064.P.mvpoly_poly_coeff_le_lem_62,
      mulVec_zero, smul_zero, add_zero, dotProduct_neg, neg_eq_zero]
    nth_rw 1 [hu]
    rw [sub_dotProduct, key a q, key a' q', sub_self])
  have := congrFun (cont_eq_zero_lem.symm.trans u0) i
  simpa [matrix_linear_prop_of_prime_lem_26, sub_eq_zero] using this

include H
theorem core_arithmetic_iff_lem_916 (m : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 N) (hy : y ∈ D.X) :
    f (arithmeticAction γ y) = D.detDef_26 (IsAbsPropPred2 D γ) y ^ w * f y ↔ CombinatoricsGraphNs1064.idealIdealDef D γ w f y = f y :=
  (mul_comm (f y) _ ▸ div_eq_iff (pow_ne_zero w (CombinatoricsGraphNs1064.P.schemesCurvesDef_654 H.cn (combinatorics_graph_le_lem_676 m) hy).1)).symm
theorem core_arithmetic_eq_lem_24004 (q : PolynomialRingsNs2040 D a') (hx : x ∈ D.X) : idealIdealDef D (submoduleMatrixMatrixDef_2 a') w (idealIdealDef D (submoduleMatrixMatrixDef_2 a) w f) x = idealIdealDef D (submoduleMatrixMatrixDef_2 (a * a')) w f x := by
  rw [MatrixLinearNs826.K.matrix_eq_lem_2272 H.cn _ (mvpoly_poly_tot_deg_exists_lem_18 H q) hx, L.matrix_eq_lem_2850]
theorem artin_galois_eq_lem_6384 (q : PolynomialRingsNs2040 D a) (q' : PolynomialRingsNs2040 D a') : PolynomialRingsNs2040 D (a * a') := ((H.el D).2.1 a q).2.2.1 a' q'
include primeDef_258 in
theorem core_arithmetic_eq_lem_14354 (MatrixLinearNs996 : 0 < N) (m : D.ArtinGaloisNs1316 N w f) : PolynomialRingsNs2058 D w f := by
  obtain ⟨Δ, a1, a2, a3⟩ := MatrixLinearNs826.K.abelian_heights_eq_lem_8 (Γ := D.core_arithmetic_eq_of_matrix_lem_476 N) (Λ := D.core_arithmetic_eq_of_matrix_lem_476 3) fun z => ((primeDef_258 D).1 _ MatrixLinearNs996).2.index_ne_zero
    (Subgroup.relIndex_eq_zero_of_le_right ((primeDef_258 D).1 3 three_pos).1 z)
  refine ⟨m.1, (a1.image fun γ (y : D.X) => CombinatoricsGraphNs1064.idealIdealDef D γ w f y).subset ?_⟩
  rintro _ ⟨γ, b, rfl⟩
  obtain ⟨δ, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := a3 γ b
  refine ⟨δ, mvpoly_poly_eq_lem_1986, funext fun y => (det_eq_lem_158 (fun x hx => (core_arithmetic_iff_lem_916 H polynomial_rings_eq_lem_4406 hx).1 (m.2 _ polynomial_rings_eq_lem_4406 x hx)) (a2 mvpoly_poly_eq_lem_1986) y.2).symm.trans ?_⟩
  rw [matrix_eq_lem_2122 H.cn (a2 mvpoly_poly_eq_lem_1986) y.2, inv_mul_cancel_right]
include lv
theorem core_arithmetic_mem_lem_1266 {r : ℕ} {ξ η : IsPolynomialRingsEqPred490 D.n ℝ → Fin r → ℂ} (B : ComplexAnalyticNs18 N w η) (v : 3 ∣ N) (s : d.σ = c.σ) (p : d.y = c.y) (IsDerivExistsPred14 : K.CombinatoricsGraphNs80 c w ξ η)
    (diff_matrix_det_eq_lem : K.CombinatoricsGraphNs80 d w ξ η) (m : β ∈ D.core_arithmetic_eq_of_matrix_lem_476 3) (z : d.y' = arithmeticAction β c.y') : β ∈ D.core_arithmetic_eq_of_matrix_lem_476 N := by
  obtain ⟨⟨_, b, -⟩, -⟩ := B
  have s0 := pow_ne_zero w d.ok.2.2.2.1
  obtain ⟨γ, n, t⟩ := (b.sep _ c.ok.2.1 _ d.ok.2.1).1 ⟨c.s ^ w / d.s ^ w, div_ne_zero (pow_ne_zero w c.ok.2.2.2.1) s0,
    funext fun i => mul_left_cancel₀ s0 (by
      rw [← (artinGaloisDef_1574 H (diff_matrix_det_eq_lem i)).2.2.1, s, p, (artinGaloisDef_1574 H (IsDerivExistsPred14 i)).2.2.1, Pi.smul_apply, smul_eq_mul, ← mul_assoc, mul_div_cancel₀ _ s0])⟩
  have := CombinatoricsGraphNs1064.P.ncard_supp_eq_zero_of_lin_indep_lem lv dvd_rfl c.ok.2.1 ⟨β⁻¹ * γ, mul_mem (inv_mem m) (core_arithmetic_le_lem_6248 v n)⟩ (by rw [core_arithmetic_eq_lem_24950, ← t, z, matrix_linear_eq_lem_4446])
  rwa [inv_mul_eq_one.1 (congrArg Subtype.val this)]

variable (B : ComplexAnalyticNs18 3 k θ) (matrix_linear_eq_lem_2184 : IsSubmoduleEqZeroPred6 D e)
include B
include primeDef_258 K in
theorem core_arithmetic_exists_lem_526 (q : PolynomialRingsNs2040 D a) (MatrixLinearNs996 : 0 < N) : ∃ d, 0 < d ∧ ∀ w f, k ∣ w → D.ArtinGaloisNs1316 N w f → D.ArtinGaloisNs1316 (N * d) w (idealIdealDef D (submoduleMatrixMatrixDef_2 a) w f) := by
  obtain ⟨d, d0, h⟩ := MatrixLinearNs826.K.conj H.cn lv q.1
  refine ⟨d, d0, fun w f v m => ⟨(combinatorics_graph_eq_lem_1170 (K := K) H B v (core_arithmetic_eq_lem_14354 H primeDef_258 MatrixLinearNs996 m) q).1, fun γ n y hy => (core_arithmetic_iff_lem_916 H n hy).2 ?_⟩⟩
  obtain ⟨β, b, z⟩ := h N γ n
  rw [MatrixLinearNs826.K.matrix_eq_lem_332, MatrixLinearNs826.K.matrix_eq_lem_2272 H.cn _ (MatrixLinearNs826.K.det_eq_lem_310 H.cn n) hy, ← z, ← MatrixLinearNs826.K.matrix_eq_lem_2272 H.cn _ (mvpoly_poly_tot_deg_exists_lem_18 H q) hy, ← MatrixLinearNs826.K.matrix_eq_lem_332]
  exact congrArg (· / _) ((core_arithmetic_iff_lem_916 H b ((mvpoly_poly_tot_deg_exists_lem_18 H q).2 y hy)).1 (m.2 β b _ ((mvpoly_poly_tot_deg_exists_lem_18 H q).2 y hy)))
include matrix_linear_eq_lem_2184
include K in
theorem core_arithmetic_exists_lem_1248 (c : CoreArithmeticNs3204 D) (q : PolynomialRingsNs2040 D a) (q' : PolynomialRingsNs2040 D a') (hx : x ∈ D.X)
    (h : ∀ i, idealIdealDef D (submoduleMatrixMatrixDef_2 a) k (θ · i) =ᶠ[𝓝[D.X] x] idealIdealDef D (submoduleMatrixMatrixDef_2 a') k (θ · i)) : ∃ β ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, a = submoduleDef_162 β * a' ∧
      ∀ N w r (η : IsPolynomialRingsEqPred490 D.n ℝ → Fin r → ℂ), ComplexAnalyticNs18 N w η → 3 ∣ N →
        (∀ i, idealIdealDef D (submoduleMatrixMatrixDef_2 a) w (η · i) =ᶠ[𝓝[D.X] x] idealIdealDef D (submoduleMatrixMatrixDef_2 a') w (η · i)) → β ∈ D.core_arithmetic_eq_of_matrix_lem_476 N := by
  obtain ⟨m, m1, log_sum_prod_exists_lem, -, val_fld_1812, -, val_fld_2816⟩ := polynomial_rings_eq_lem_5700 K H c q hx
  obtain ⟨n, n1, polynomial_rings_not_lem_24, -, polynomial_rings_le_lem_1608, -, polynomial_rings_le_lem_1080⟩ := polynomial_rings_eq_lem_5700 K H c q' hx
  have p : ∀ w f, f ∈ D.IsNormAbsExistsPred8 → idealIdealDef D (submoduleMatrixMatrixDef_2 a) w f =ᶠ[𝓝[D.X] x] idealIdealDef D (submoduleMatrixMatrixDef_2 a') w f →
      K.J n w (idealIdealDef D (submoduleMatrixMatrixDef_2 a') w f) f ∧ K.J m w (idealIdealDef D (submoduleMatrixMatrixDef_2 a') w f) f := fun w f z y => ⟨polynomial_rings_le_lem_1080 w f (artin_galois_prop_lem_1672 H z ((mvpoly_poly_tot_deg_exists_lem_18 H q').2 x hx)),
    (core_arithmetic_iff_lem_472 K H.det_deriv_eq_lem_6 (val_fld_2816 w f (artin_galois_prop_lem_1672 H z ((mvpoly_poly_tot_deg_exists_lem_18 H q).2 x hx)))).2 (log_sum_prod_exists_lem ▸ y)⟩
  obtain ⟨β, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516, -⟩ := polynomial_rings_iff_lem_176 H B matrix_linear_eq_lem_2184 (η := polynomialRingsDef_184 D a' k θ) (fun i => (p _ _ (B.2.2.1 i).1 (h i)).1) (m1.trans n1.symm)
    (log_sum_prod_exists_lem.trans polynomial_rings_not_lem_24.symm) fun i => (p _ _ (B.2.2.1 i).1 (h i)).2
  have core_arithmetic_exists_lem_182 := artin_galois_eq_lem_6384 H (polynomial_rings_eq_lem_7220 H mvpoly_poly_eq_lem_1986) q'
  exact ⟨β, mvpoly_poly_eq_lem_1986, inj matrix_linear_eq_lem_2184 q core_arithmetic_exists_lem_182 (by rw [← polynomial_rings_eq_lem_5644 K H c matrix_linear_eq_lem_2184 q, ← polynomial_rings_eq_lem_5644 K H c matrix_linear_eq_lem_2184 core_arithmetic_exists_lem_182, matrix_eq_lem_2252, matrix_eq_lem_1614, ← val_fld_1812, ← polynomial_rings_le_lem_1608, polynomial_rings_eq_lem_3516 n1]),
    fun N w r η C v h => core_arithmetic_mem_lem_1266 H lv (ξ := polynomialRingsDef_184 D a' w η) C v (m1.trans n1.symm) (log_sum_prod_exists_lem.trans polynomial_rings_not_lem_24.symm)
      (fun i => (p _ _ (C.2.2.1 i).1 (h i)).1) (fun i => (p _ _ (C.2.2.1 i).1 (h i)).2) mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406⟩
include bs primeDef_258
variable (IsDerivExistsPred14 : K.CombinatoricsGraphNs80 c k θ θ) (t : WittSubspaceNs134 c.σ (K.CombinatoricsGraphNs80 · k θ θ)) (MatrixLinearNs996 : 0 < N) (v : 3 ∣ N)
include IsDerivExistsPred14 t MatrixLinearNs996 v
theorem sum_exists_lem_6 (q : PolynomialRingsNs2040 D a) (q' : PolynomialRingsNs2040 D a') (h : ∀ w f f', k ∣ w → PolynomialRingsNs2058 D w f → D.ArtinGaloisNs1316 N w f' → K.J c w f f' →
    ∃ F, K.J d w F (idealIdealDef D (submoduleMatrixMatrixDef_2 a) w f') ∧ K.J d w F (idealIdealDef D (submoduleMatrixMatrixDef_2 a') w f')) : ∃ β ∈ D.core_arithmetic_eq_of_matrix_lem_476 N, a = submoduleDef_162 β * a' := by
  have p : ∀ w f', k ∣ w → D.ArtinGaloisNs1316 N w f' → idealIdealDef D (submoduleMatrixMatrixDef_2 a) w f' =ᶠ[𝓝[D.X] d.y'] idealIdealDef D (submoduleMatrixMatrixDef_2 a') w f' := fun w f' u m => by
    obtain ⟨f, z, -⟩ := ideal_prime_eq_zero_lem H B IsDerivExistsPred14 t (ι := Unit) (fun _ => u) fun _ => core_arithmetic_eq_lem_14354 H primeDef_258 MatrixLinearNs996 m
    obtain ⟨F, j, j'⟩ := h w _ f' u (z ()).1 m (z ()).2
    exact ((artinGaloisDef_1574 H j).2.2.2 _).1 j'
  obtain ⟨β, -, b, z⟩ := core_arithmetic_exists_lem_1248 (K := K) H lv B matrix_linear_eq_lem_2184 c q q' d.ok.2.1 fun i => p _ _ dvd_rfl (core_arithmetic_eq_lem_3866 v (B.2.2.1 i))
  obtain ⟨j, r, η, C⟩ := bs D N k MatrixLinearNs996 v B.2.1
  exact ⟨β, z _ _ _ η C v fun i => p _ _ (dvd_mul_right k j) (C.2.2.1 i), b⟩
theorem core_arithmetic_exists_lem_1264 (h : CoreArithmeticNs42 K k c N g a) (h' : CoreArithmeticNs42 K k c N g a') : ∃ β ∈ D.core_arithmetic_eq_of_matrix_lem_476 N, a = submoduleDef_162 β * a' :=
  sum_exists_lem_6 H lv primeDef_258 bs B matrix_linear_eq_lem_2184 IsDerivExistsPred14 t MatrixLinearNs996 v h.1 h'.1 fun w f f' p q m j => ⟨_, h.2 w f f' p q m j, h'.2 w f f' p q m j⟩
theorem matrix_linear_le_lem_378 (hx : x ∈ D.X) : (∃ d, CombinatoricsGraphAlgNs K k θ c N d ∧ d.y = x) ∧ ∃ d, CombinatoricsGraphAlgNs K k θ c N d ∧ d.y' = x := by
  obtain ⟨j, r, η, C⟩ := bs D N k MatrixLinearNs996 v B.2.1
  have R := fun i => core_arithmetic_eq_lem_14354 H primeDef_258 MatrixLinearNs996 (C.2.2.1 i)
  obtain ⟨ξ, x1, core_arithmetic_le_lem_5742⟩ := ideal_prime_eq_zero_lem H B IsDerivExistsPred14 t (fun _ => dvd_mul_right k j) R
  have key : ∀ d : CoreArithmeticNs3204 D, d.σ = c.σ → K.CombinatoricsGraphNs80 d k θ θ → (∀ i, K.J d (k * j) (ξ i) (η · i)) → CombinatoricsGraphAlgNs K k θ c N d :=
    fun d s diff_matrix_det_eq_lem p => ⟨s, diff_matrix_det_eq_lem, fun w f f' u m m' J => by
      obtain ⟨F, f1, f2⟩ := ideal_prime_eq_zero_lem H B IsDerivExistsPred14 t (w := fun o : Option (Fin r) => o.elim w fun _ => k * j)
        (f' := fun o => o.elim f' fun i => (η · i)) (Option.forall.2 ⟨u, fun _ => dvd_mul_right k j⟩)
        (Option.forall.2 ⟨core_arithmetic_eq_lem_14354 H primeDef_258 MatrixLinearNs996 m', R⟩)
      obtain ⟨d', d1, d2, d3, core_arithmetic_le_lem_3474⟩ := f2 _ d.ok.1
      obtain ⟨β, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, -, polynomial_rings_exists_lem_690⟩ := polynomial_rings_iff_lem_176 H B matrix_linear_eq_lem_2184 d3 (s.trans d1.symm) d2.symm diff_matrix_det_eq_lem
      have b := core_arithmetic_mem_lem_1266 H lv (ξ := fun y i => ξ i y) C v (s.trans d1.symm) d2.symm (fun i => matrix_linear_eq_lem_4650 H (core_arithmetic_le_lem_3474 (some i)) (polynomial_rings_exists_lem_332 H
        (f1 _).1.1 (x1 i).1.1 c.ok.1 ((core_arithmetic_iff_lem_472 K H.det_deriv_eq_lem_6 (f1 (some i)).2).1 (x1 i).2)) fun _ _ => rfl) p mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406
      exact (polynomial_rings_exists_lem_690 w f f' u).2 (matrix_linear_eq_lem_4650 H (core_arithmetic_le_lem_3474 none) (polynomial_rings_exists_lem_332 H (f1 _).1.1 m.1 c.ok.1 ((core_arithmetic_iff_lem_472 K H.det_deriv_eq_lem_6 (f1 none).2).1 J))
        fun y hy => ((core_arithmetic_iff_lem_916 H b hy).1 (m'.2 β b y hy)).symm)⟩
  obtain ⟨η', core_arithmetic_le_lem_1694, y2⟩ := up H B IsDerivExistsPred14 (fun x hx => (t x hx).2) (fun _ => dvd_mul_right k j) fun i => (x1 i).1
  exact ⟨(core_arithmetic_le_lem_5742 x hx).imp fun d h => ⟨key d h.1 h.2.2.1 h.2.2.2, h.2.1⟩, (y2 x hx).imp fun d h => ⟨key d h.1.1 h.1.2.2 fun i =>
    matrix_linear_eq_lem_4650 H (h.2 i) (fun _ _ => rfl) (polynomial_rings_exists_lem_332 H (core_arithmetic_le_lem_1694 i).1.1 (R i).1 c.ok.2.1 (((artinGaloisDef_1574 H (core_arithmetic_le_lem_1694 i).2).2.2.2 _).1 (x1 i).2)), h.1.2.1⟩⟩

omit B matrix_linear_eq_lem_2184 IsDerivExistsPred14 t MatrixLinearNs996 v in
theorem core_arithmetic_exists_lem_758 (convexMeasureDef_662 : IsSchemesCurvesExistsPred116) : IsPolynomialRingsIffPred40 := by
  intro D K k r θ B e c matrix_linear_eq_lem_2184 he IsDerivExistsPred14 t
  classical
  have ex : ∀ N g, ∃ a, PolynomialRingsNs2040 D g → PolynomialRingsNs2040 D a ∧ (0 < N → 3 ∣ N → CoreArithmeticNs42 K k c N g a) := fun N g => by
    by_cases h : PolynomialRingsNs2040 D g ∧ 0 < N ∧ 3 ∣ N
    · obtain ⟨d, ⟨d1, d2, d3⟩, core_arithmetic_le_lem_3474⟩ := (matrix_linear_le_lem_378 H lv primeDef_258 bs B matrix_linear_eq_lem_2184 IsDerivExistsPred14 t h.2.1 h.2.2 ((mvpoly_poly_tot_deg_exists_lem_18 H h.1).2 _ c.ok.1)).1
      obtain ⟨a, q, -, -, p⟩ := (convexMeasureDef_662 D K k r θ B e c matrix_linear_eq_lem_2184 he IsDerivExistsPred14 t).2 g d h.1 d1 core_arithmetic_le_lem_3474 d2
      exact ⟨a, fun _ => ⟨q, fun _ _ => ⟨q, by
        rintro _ f f' ⟨j, rfl⟩ m m' J
        exact p j f f' (d3 _ f f' (dvd_mul_right k j) m m' J)⟩⟩⟩
    · exact ⟨g, fun q => ⟨q, fun a b => (h ⟨q, a, b⟩).elim⟩⟩
  choose ν hν using ex
  have U := fun N g a a' (MatrixLinearNs996 : 0 < N) (v : 3 ∣ N) => core_arithmetic_exists_lem_1264 (g := g) (a := a) (a' := a') H lv primeDef_258 bs B matrix_linear_eq_lem_2184 IsDerivExistsPred14 t MatrixLinearNs996 v
  refine ⟨ν, ⟨fun N g q => ⟨(hν N g q).1, fun N' MatrixLinearNs996 v u => U N g _ _ (Nat.pos_of_dvd_of_pos u MatrixLinearNs996) v
      (((hν N' g q).2 MatrixLinearNs996 (v.trans u)).le u) ((hν N g q).2 (Nat.pos_of_dvd_of_pos u MatrixLinearNs996) v)⟩, fun N g g' MatrixLinearNs996 v q q' => ?_,
    fun N MatrixLinearNs996 v γ m => ⟨?_, ?_⟩, fun δ p hp q z => ?_⟩,
    fun N j f f' g MatrixLinearNs996 v q => ((hν N g q).2 MatrixLinearNs996 v).2 _ f f' (dvd_mul_right k j)⟩
  · obtain ⟨d, d0, h⟩ := core_arithmetic_exists_lem_526 (K := K) H lv primeDef_258 B (hν N g q).1 MatrixLinearNs996
    refine ⟨_, mul_pos MatrixLinearNs996 d0, dvd_mul_right N d, fun M M0 u => ?_⟩
    have p := (hν M g' q').2 M0 ((v.mul_right d).trans u)
    simp only [mul_assoc]
    exact U N _ _ _ MatrixLinearNs996 v ((hν N _ (artin_galois_eq_lem_6384 H q q')).2 MatrixLinearNs996 v) ⟨artin_galois_eq_lem_6384 H (hν N g q).1 p.1, fun w f f' s m m' J =>
      matrix_linear_eq_lem_4650 H (p.2 w _ _ s (combinatorics_graph_eq_lem_1170 (K := K) H B s m q) (core_arithmetic_eq_lem_3866 u (h w f' s m')) (((hν N g q).2 MatrixLinearNs996 v).2 w f f' s m m' J))
        (fun _ => core_arithmetic_eq_lem_24004 H q') fun _ => core_arithmetic_eq_lem_24004 H p.1⟩
  · have p := (hν N _ (polynomial_rings_eq_lem_7220 H m)).2 MatrixLinearNs996 v
    have s : ∀ i, ∀ x ∈ D.X, idealIdealDef D (submoduleMatrixMatrixDef_2 (submoduleDef_162 γ)) k (θ · i) x = θ x i := fun i x hx => by rw [matrix_exists_lem_174, core_arithmetic_mem_lem_912 H.cn (B.2.2.1 i) m hx]
    obtain ⟨β, b, z, -⟩ := core_arithmetic_exists_lem_1248 (K := K) H lv B matrix_linear_eq_lem_2184 c p.1 (polynomial_rings_eq_lem_7220 H m) c.ok.2.1 fun i => ((artinGaloisDef_1574 H (p.2 _ _ _ dvd_rfl (polynomial_rings_exists_lem_108 H B i)
      (core_arithmetic_eq_lem_3866 v (B.2.2.1 i)) (IsDerivExistsPred14 i))).2.2.2 _).1 (matrix_linear_eq_lem_4650 H (IsDerivExistsPred14 i) (fun x hx => (s i x hx).symm) fun x hx => (s i x hx).symm)
    exact ⟨_, mul_mem b m, z.trans (core_arithmetic_eq_lem_18252 β γ).symm⟩
  · obtain ⟨u, u1, -, wittMvpolyPolyDef_84, -, h_lt_hyp_1872⟩ := post K H c (polynomial_rings_eq_lem_7220 H m)
    obtain ⟨d, ⟨d1, d2, d3⟩, core_arithmetic_le_lem_3474⟩ := (matrix_linear_le_lem_378 H lv primeDef_258 bs B matrix_linear_eq_lem_2184 IsDerivExistsPred14 t MatrixLinearNs996 v u.ok.2.1).2
    obtain ⟨-, β, b, -, -, p⟩ := H.un D K k r θ B e u d θ matrix_linear_eq_lem_2184 (fun i => (h_lt_hyp_1872 _ _ _ (B.2.2.1 i).1).2 (matrix_linear_eq_lem_4650 H (IsDerivExistsPred14 i)
      (fun _ _ => rfl) fun x hx => by rw [matrix_exists_lem_174, core_arithmetic_mem_lem_912 H.cn (B.2.2.1 i) m hx])) (d1.trans u1.symm) core_arithmetic_le_lem_3474 d2
    simp only [core_arithmetic_eq_lem_18252]
    refine ⟨β, b, U N _ _ _ MatrixLinearNs996 v ((hν N _ (polynomial_rings_eq_lem_7220 H b)).2 MatrixLinearNs996 v) ⟨polynomial_rings_eq_lem_7220 H m, ?_⟩⟩
    rintro _ f f' ⟨j, rfl⟩ n n' J
    exact (h_lt_hyp_1872 _ _ _ n'.1).1 (matrix_exists_lem_174 (γ := β) ▸ (p j f f').1 (d3 _ f f' (dvd_mul_right k j) n n' J))
  obtain ⟨d, d1, rfl, d3⟩ := (t p hp).1
  have matrix_linear_eq_zero_lem_1192 : ∀ i j, d.σ (e i j) = e i j := d1 ▸ he
  obtain ⟨δ', q', -, p1, p2⟩ := (convexMeasureDef_662 D K k r θ B e d matrix_linear_eq_lem_2184 matrix_linear_eq_zero_lem_1192 d3 (d1 ▸ t)).2 δ d q rfl z.symm d3
  have ch := (H.tensor_liouville_eq_lem D e matrix_linear_eq_lem_2184).2.2.1 d matrix_linear_eq_zero_lem_1192
  refine ⟨δ', d.h, q', d.ok.2.2.1, ch, ?_, fun N MatrixLinearNs996 v => ?_⟩
  · rw [show (e * submoduleMatrixMatrixDef_2 δ').map ofReal = e.map ofReal * coeff_deg_sum_mem_lem D δ' from Matrix.map_mul (f := ofRealHom),
      show (e * submoduleMatrixMatrixDef_2 δ).map ofReal = e.map ofReal * coeff_deg_sum_mem_lem D δ from Matrix.map_mul (f := ofRealHom), ← polynomial_rings_eq_lem_5644 K H c matrix_linear_eq_lem_2184 q, ← polynomial_rings_eq_lem_5644 K H c matrix_linear_eq_lem_2184 q',
      mul_assoc, ← ch, ← mul_assoc, p1, mul_assoc]
  have p := (hν N δ q).2 MatrixLinearNs996 v
  obtain ⟨n, n0, h⟩ := core_arithmetic_exists_lem_526 (K := K) H lv primeDef_258 B p.1 MatrixLinearNs996
  obtain ⟨d', ⟨e1, e2, matrix_linear_eq_lem_9940⟩, matrix_linear_eq_lem_662⟩ := (matrix_linear_le_lem_378 H lv primeDef_258 bs B matrix_linear_eq_lem_2184 IsDerivExistsPred14 t (mul_pos MatrixLinearNs996 n0) (v.mul_right n) hp).1
  obtain ⟨κ, linear_recurrence_eq_lem_486, -, -, linear_recurrence_eq_lem_500⟩ := polynomial_rings_iff_lem_176 H B matrix_linear_eq_lem_2184 d3 (e1.trans d1.symm) matrix_linear_eq_lem_662 e2
  have linear_recurrence_eq_lem_320 := polynomial_rings_eq_lem_7220 H linear_recurrence_eq_lem_486
  obtain ⟨β, b, y⟩ := sum_exists_lem_6 (d := d) H lv primeDef_258 bs B matrix_linear_eq_lem_2184 IsDerivExistsPred14 t MatrixLinearNs996 v (artin_galois_eq_lem_6384 H p.1 linear_recurrence_eq_lem_320) (artin_galois_eq_lem_6384 H linear_recurrence_eq_lem_320 q') fun w f f' s m m' J =>
    ⟨idealIdealDef D (submoduleMatrixMatrixDef_2 δ) w f, matrix_linear_eq_lem_4650 H ((linear_recurrence_eq_lem_500 _ _ _ s).1 (matrix_linear_eq_lem_9940 _ _ _ s (combinatorics_graph_eq_lem_1170 (K := K) H B s m q) (h w f' s m') (p.2 w f f' s m m' J)))
      (fun _ _ => rfl) fun x hx => by rw [← matrix_exists_lem_174, core_arithmetic_eq_lem_24004 H linear_recurrence_eq_lem_320 hx], by
      obtain ⟨j, rfl⟩ := id s
      exact matrix_linear_eq_lem_4650 H (p2 j _ _ ((linear_recurrence_eq_lem_500 _ _ _ s).1 (matrix_linear_eq_lem_9940 _ _ _ s m (core_arithmetic_eq_lem_3866 (dvd_mul_right N n) m') J))) (fun _ _ => rfl)
        fun x hx => by rw [← matrix_exists_lem_174, core_arithmetic_eq_lem_24004 H q' hx]⟩
  exact ⟨κ, linear_recurrence_eq_lem_486, β, b, by rw [core_arithmetic_eq_lem_18252, mul_assoc (submoduleDef_162 β), ← y, mul_assoc, show submoduleDef_162 κ * submoduleDef_162 κ⁻¹ = 1 from (L.matrix_linear_eq_lem_8980 κ).1, mul_one]⟩

omit H B matrix_linear_eq_lem_2184 IsDerivExistsPred14 t MatrixLinearNs996 v in
theorem core_arithmetic_eq_lem_1694 (cn : CombinatoricsGraphNs1064.IsDiffAbsExistsPred) (artinGaloisDef_132 : IsArtinGaloisEqPred1432) (det_deriv_eq_lem_6 : IsBijIffPred) (tensor_liouville_eq_lem : IsPolynomialRingsEventuallyPred8) (it : IsDiffAnalyticSubmoduleNeZeroPred) (rk : IsMvpolyPolyExistsPred36) (un : MatrixStruct100) (mvpoly_poly_le_of_submodule_lem : IsPolynomialRingsExistsPred372) (matrixLinearDef_486 : IsMatrixLinearExistsPred546) (el : IsAbsExistsPred82)
    (convexMeasureDef_662 : IsSchemesCurvesExistsPred116) : IsPolynomialRingsIffPred40 := core_arithmetic_exists_lem_758 ⟨cn, artinGaloisDef_132, det_deriv_eq_lem_6, tensor_liouville_eq_lem, it, rk, un, mvpoly_poly_le_of_submodule_lem, matrixLinearDef_486, el⟩ lv primeDef_258 bs convexMeasureDef_662

end PureShimura.MatrixLinearNs826.CoreArithmeticNs3436
