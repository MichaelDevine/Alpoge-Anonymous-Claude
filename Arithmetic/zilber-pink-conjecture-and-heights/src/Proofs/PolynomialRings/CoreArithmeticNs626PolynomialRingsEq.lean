import Proofs.CoreArithmetic.CoreArithmeticNs626SumEq20
import Proofs.SchemesCurves.ArtinGaloisNs1838AbelianHeights230

set_option autoImplicit false
noncomputable section
namespace PureShimura.ArtinGaloisNs1838.CoreArithmeticNs626
open Matrix CoreArithmeticNs1734 CoreArithmeticNs1734.K CoreArithmeticNs1734.A CoreArithmeticNs1734.CoreArithmeticNs2402 PolynomialRingsNs280
open CoreArithmeticNs3762 (ArtinGaloisNs3002 mvpoly_poly_eq_lem_4 coeff_deg_sum_mem_lem IsDisjointExistsPred12 coreArithmeticDef_830 ArtinGaloisNs950)

theorem polynomial_rings_eq_lem_448 {n : ℕ} {R R' A : Type} [CommRing R] [CommRing R'] [CommRing A] {x : R →+* A} {x' : R' →+* A} {φ φ' σ} {G G'} {Γ : CoreArithmeticNs1920 n A}
    (h : x.comp φ = RingHom.comp σ x) (h' : x'.comp φ' = σ.comp x') (c : ConvexMeasureCellNs6 σ (G.map x) (G'.map x') Γ) (j : ℕ) :
    (IsAbsPropPred12 φ' G' j).map x' * Γ = Γ.map (σ ^ j : A →+* A) * (IsAbsPropPred12 φ G j).map x := by
  induction j with
  | zero => simp [IsAbsPropPred12, prod_eq_lem_6]
  | succ j ih =>
    have u : ∀ g : CoreArithmeticNs1920 n R, (g.map φ).map x = (g.map x).map σ := fun g => Matrix.ext fun i j => RingHom.congr_fun h _
    have u' : ∀ g : CoreArithmeticNs1920 n R', (g.map φ').map x' = (g.map x').map σ := fun g => Matrix.ext fun i j => RingHom.congr_fun h' _
    rw [IsAbsPropPred12, IsAbsPropPred12, Matrix.map_mul, Matrix.map_mul, u, u', mul_assoc, c, ← mul_assoc, ← Matrix.map_mul, ih, Matrix.map_mul, mul_assoc, pow_succ']
    rfl
variable {D : PolynomialRingsNs280} {𝒞 : D.LinearRecurrenceNs6} {p : ℕ} [Fact p.Prime] {e : ConvexMeasureNs1330 D 𝒞 p} {L N d k : ℕ} {α β : CoreArithmeticNs1920 D.n ℚ} {y y' : IsPolynomialRingsEqPred490 D.n ℝ} {E E' : ArtinGaloisNs1316 e}
  {κ κ' : CoreArithmeticNs1920 D.n (PolynomialRingsNs402 p)}
theorem polynomial_rings_exists_of_coprime_lem (h : ArtinGaloisNs3002 D D (d * p ^ k) α) (c : d.Coprime p) (u : ∀ q, CoreArithmeticNs816 q 1 (matrix_linear_prop_lem_860 p α)) (u' : ∀ q, CoreArithmeticNs816 q 1 (matrix_linear_prop_lem_860 p α⁻¹)) : ArtinGaloisNs3002 D D (p ^ k) α := by
  have t : ∀ α : CoreArithmeticNs1920 D.n ℚ, (∃ A, PolynomialRingsNs1684.matrixMatrixDef_106 A = ((d * p ^ k : ℕ) : ℚ) • α) → (∀ q, CoreArithmeticNs816 q 1 (matrix_linear_prop_lem_860 p α)) → ∃ A, PolynomialRingsNs1684.matrixMatrixDef_106 A = ((p ^ k : ℕ) : ℚ) • α :=
    fun α ⟨A, e⟩ i => artin_galois_iff_lem_806.1 fun a b => Nat.eq_one_iff_not_exists_prime_dvd.2 fun l pl ld => by
    by_cases z : l = p
    · have e' : (p ^ k : ℕ) * α a b = Rat.divInt (A a b) d := by
        rw [Rat.divInt_eq_div, eq_div_iff (by exact_mod_cast (Nat.pos_of_mul_pos_left (det_lt_of_coprime_lem c)).ne'), mul_comm, ← mul_assoc]
        exact_mod_cast (congrFun₂ e a b).symm
      exact pl.ne_one (Nat.eq_one_of_dvd_coprimes c (ld.trans (Int.natCast_dvd_natCast.1 (e' ▸ Rat.den_dvd _ _))) (z ▸ dvd_rfl))
    · refine norm_lt_lem_68 (q := ⟨⟨l, pl⟩, z⟩) ?_ ld
      rw [Rat.cast_mul, norm_mul, Rat.cast_natCast]
      exact mul_le_one₀ (norm_le_lem_1184 _ _) (norm_nonneg _) (i _ a b)
  obtain ⟨-, h1, h2, h3, h4, h5⟩ := complex_analytic_iff_lem_66.1 h
  exact complex_analytic_iff_lem_66.2 ⟨pow_pos combinatorics_graph_prop_lem_2.pos k, h1, h2, h3, t _ h4 u, t _ h5 u'⟩
theorem IsMatrixLinearLePred76 {a : e.w.V} (h : IsUnit a) : 1 ≤ e.v.ν a.1 := by
  obtain ⟨u, h⟩ := h.exists_right_inv
  have := congrArg (fun z : e.w.V => e.v.ν z.1) h
  simp only [MulMemClass.coe_mul, map_mul, OneMemClass.coe_one, map_one] at this
  exact this ▸ mul_le_of_le_one_right (e.v.ν.nonneg _) ((e.matrixDetDef_36 _).1 u.2)
theorem polynomial_rings_exists_lem_626 {a : CoreArithmeticNs3552 e L} {ξ} (h : a.ArtinGaloisNs2186 ξ y E) (h' : a.ArtinGaloisNs2186 ξ y' E') : ∃ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 L, E' * coeff_deg_sum_mem_lem (submoduleDef_162 γ) = E :=
  let ⟨γ, g, _, u⟩ := ((a.fr _ _ _ h).2.2 _ _).1 h'; ⟨γ, g, matrix_eq_lem_2290 γ ▸ u⟩
theorem det_eq_lem_132 {A : Type} [CommRing A] (G : CoreArithmeticNs1920 e.s.N A) : artin_galois_exists_of_poly_lem e.H e.μ G = (of fun i j : {c // e.s.w c = 2} => G i.1 j.1).det :=
  det_submatrix_equiv_self (Equiv.subtypeEquivRight fun i => by
    have := e.hH.2.2 i
    rw [Fin.ext_iff]
    show _ ↔ _ = 2
    omega) (of fun i j : {c // e.s.w c = 2} => G i.1 j.1)
theorem abs_mem_lem_220 (N : ℕ) : matrix_linear_prop_lem_860 p (e.δ ^ N) ∈ matrix_linear_exists_lem_1216 D p 3 := by
  induction N with
  | zero => rw [pow_zero, convex_measure_eq_lem_3208]; exact core_arithmetic_mem_lem_1244
  | succ N u => rw [pow_succ, matrix_eq_lem_1392]; exact matrix_mem_lem_130 u (e.prod_mem_of_submodule_lem_12.core_arithmetic_eq_lem_18274.1.elim fun _ h => coprime_lt_lem_4 h e.prod_mem_of_submodule_lem_12.core_arithmetic_eq_lem_18274.2.2.1)
theorem abs_eq_lem_610 (N : ℕ) : mvpoly_poly_eq_lem_4 (e.δ ^ N) D.y₀ = D.y₀ := by
  induction N with
  | zero => exact matrix_linear_ne_zero_lem_240 _
  | succ N u => rw [pow_succ, core_arithmetic_eq_lem_9512, submodule_eq_zero_lem_42 e.prod_mem_of_submodule_lem_12.core_arithmetic_eq_lem_18274.2.1, u]
variable (e) in
abbrev torusFourierDef : e.W →+* ℂ := e.w.V.subtype.comp e.ι
theorem polynomial_rings_eq_lem_6950 (n : ℕ) (w) : torusFourierDef e ((e.artinGaloisDef_1360 ^ n) w) = (e.v.σ.toRingHom ^ n) (torusFourierDef e w) :=
  RingHom.congr_fun (computable_eq_lem_722 (x := torusFourierDef e) (φ := e.artinGaloisDef_1360) (σ := e.v.σ.toRingHom) (RingHom.ext fun w => e.hK.1 w.1) n) w
section
variable {a a' : CoreArithmeticNs3552 e L} {ξ val_fld_48 Γ}
theorem matrix_eq_lem_1470 (core_arithmetic_le_lem_4224 : PureShimura.E.ArtinGaloisNs452 D) (o : a.ArtinGaloisNs2186 ξ y E) (h : (p : ℂ) ^ k • (E * coeff_deg_sum_mem_lem α) = (p : ℂ) ^ k • (E * coeff_deg_sum_mem_lem β)) : α = β := by
  refine sub_eq_zero.1 (Matrix.ext fun i j => congrFun (core_arithmetic_le_lem_4224 (fun i => (α - β) i j) fun y' m => funext fun r => ?_) i)
  have := ((a.fr _ _ _ o).2.1.2.2.1 (mvpoly_poly_eq_lem_10 (matrix_linear_prop_of_prime_lem_26 fun i => (α - β) i j))).1 (funext fun r => by
    simpa [mulVec, dotProduct, mul_apply, mvpoly_poly_eq_lem_10, matrix_linear_prop_of_prime_lem_26, mul_sub, sub_eq_zero] using congrFun₂ (smul_right_injective _ (tensorLiouvilleDef_20 (K := ℂ) (p := p) k) h) r j) y' m
  rw [artinGaloisDef_152, PureShimura.L.matrix_eq_lem_400] at this
  exact Complex.ofReal_eq_zero.1 ((Complex.ofRealHom.map_mulVec _ _ r).trans (congrFun this r))
theorem sum_eq_lem_26 (core_arithmetic_le_lem_4224 : PureShimura.E.ArtinGaloisNs452 D) (t : CoreArithmeticNs1322 e N a a' κ α y ξ val_fld_48 Γ) (t' : CoreArithmeticNs1322 e N a a' κ' β y' ξ val_fld_48 Γ) (o : IsDisjointExistsPred12 e.w D β) : IsDisjointExistsPred12 e.w D α := by
  obtain ⟨-, -, E, E', u, u', t⟩ := t
  obtain ⟨h, -, F, F', v, v', t'⟩ := t'
  obtain ⟨γ, g, rfl⟩ := polynomial_rings_exists_lem_626 u v
  obtain ⟨γ', g', rfl⟩ := polynomial_rings_exists_lem_626 v' u'
  rw [matrix_eq_lem_1470 (α := α) (β := submoduleDef_162 γ' * β * submoduleDef_162 γ) (k := 2 * N) core_arithmetic_le_lem_4224 u' (by
    rw [t, ← Matrix.mul_assoc, ← t', matrix_eq_lem_2252, matrix_eq_lem_2252, Matrix.smul_mul, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc])]
  exact schemes_curves_eq_lem_2610 (matrix_linear_mem_lem_924 g) (schemes_curves_eq_lem_2610 h (schemes_curves_eq_lem_2820 ⟨1, Nat.coprime_one_left p, matrix_linear_mem_lem_924 g'⟩) o) (schemes_curves_eq_lem_2820 ⟨1, Nat.coprime_one_left p, matrix_linear_mem_lem_924 g⟩)
variable (coeff_nat_deg_sum_iff_lem : IsNcardAbsExistsPred22) {φ : a.R →+* a.R} (l : CoreArithmeticNs3762.Lift a φ) {x : a.R →+* e.W}
include coeff_nat_deg_sum_iff_lem l
theorem combinatorics_graph_eq_of_matrix_sum_lem (K : CoreArithmeticNs3984.WittSubspaceNs754 p e.H e.μ ⊤) (m : a ∈ e.𝒜 L) (f : CoreArithmeticNs3762.CoreArithmeticNs3732 (e.Φ a φ)) (h : ∀ G, MatrixLinearNs1196 e a e.artinGaloisDef_1360 x G → CoreArithmeticNs3732 e.H e.μ G) :
    x.comp φ = e.artinGaloisDef_1360.comp x ∧ MatrixLinearNs1196 e a e.artinGaloisDef_1360 x ((e.Φ a φ).map x) := by
  obtain ⟨-, P, -, h_step_hyp_31444, -⟩ := coeff_nat_deg_sum_iff_lem.2 p e.toLoc
  have o := CoreArithmeticNs3984.witt_subspace_eq_lem_834 e m l
  have d := CoreArithmeticNs3984.ideal_eq_of_prime_lem_26 K.hp.1 K.hp.2 P
  have q := CoreArithmeticNs3984.ideal_eq_lem_466 (x := x) l h_step_hyp_31444
  obtain ⟨⟨Y, t, -⟩, -⟩ := K.ty _ _ _ o _ _ _ _ _ d q
  obtain ⟨g, complex_analytic_eq_lem_432, eg⟩ := o.wn
  have r := K.core_arithmetic_eq_lem_5498 o d q t (linear_recurrence_eq_of_det_lem_2 (IsCoreArithmeticEqPred1214 (IsMatrixLinearLePred.1 f) x) (by
    rw [show e.Φ a φ = _ from eg, Matrix.map_mul, linear_recurrence_eq_lem_474, det_mul, coeffDef_30, det_diagonal]
    exact (IsRegular.prod fun _ _ => P.1.pow _).mul (det_eq_of_matrix_lem_126 (polynomial_rings_prop_lem_392 complex_analytic_eq_lem_432 x)).isRegular) (h _ ⟨φ, l, Y, t, rfl⟩))
  exact ⟨r, φ, l, 1, r ▸ K.mvpoly_poly_eq_lem o d _, (one_mul _).symm⟩
theorem polynomial_rings_exists_lem_834 (h : x.comp φ = e.artinGaloisDef_1360.comp x) : ∃ n, 0 < n ∧ ∀ r, (e.artinGaloisDef_1360 ^ n) (x r) = x r := by
  obtain ⟨-, P, -, -, norm_exists_lem_166, -⟩ := coeff_nat_deg_sum_iff_lem.2 p e.toLoc
  obtain ⟨f, measurableDef_2, -⟩ := a.measurableDef_2
  obtain ⟨n, n0, u⟩ := scheme_eq_lem_284 _ (polynomial_rings_eq_lem_4420 p e.W) f measurableDef_2 x (SchemesCurvesNs588.matrix_linear_le_lem x) e.artinGaloisDef_1360 (SchemesCurvesNs588.matrix_linear_le_lem _) fun w => by
    obtain ⟨b, hb, l⟩ := (e.hK.2 w.1.1).1 w.1.2 1 one_pos
    obtain ⟨n, n0, hn⟩ := schemes_curves_exists_of_prime_coprime_lem_2 e.v.σ.toRingHom combinatorics_graph_prop_lem_2 hb
    have ν : ∀ n c, e.v.ν ((e.v.σ.toRingHom ^ n) c) = e.v.ν c := fun n => by
      induction n with
      | zero => exact fun _ => rfl
      | succ n u => exact fun c => pow_succ e.v.σ.toRingHom n ▸ (u _).trans (e.v.fr c).1
    refine ⟨n, n0, by_contra fun k => (IsMatrixLinearLePred76 ((schemes_curves_eq_lem_502 P (core_arithmetic_eq_lem_20546 coeff_nat_deg_sum_iff_lem _).2.2.1 (mt Ideal.mem_span_singleton.2 k)).map e.ι)).not_gt ?_⟩
    show e.v.ν (torusFourierDef e _) < 1
    rw [map_sub, polynomial_rings_eq_lem_6950, ← sub_add_sub_cancel _ b]
    nth_rw 1 [← hn]
    exact (e.v.sum_le_lem_288 _ _).trans_lt (max_lt (by rwa [← map_sub, ν]) (by rwa [e.v.ν.map_sub]))
  have := P.2
  exact ⟨n, n0, RingHom.congr_fun (core_arithmetic_eq_lem_5498 combinatorics_graph_prop_lem_2 norm_exists_lem_166 l (x := (e.artinGaloisDef_1360 ^ n).comp x) (by
    rw [RingHom.comp_assoc, h, ← RingHom.comp_assoc, ← RingHom.comp_assoc, ← RingHom.mul_def, ← RingHom.mul_def, pow_mul_comm']) h
    fun r => Ideal.mem_span_singleton.1 (u r))⟩
end
variable {a a' : CoreArithmeticNs3552 e 3} {φ : a.R →+* a.R} (h3 : 3 < p) (hδ : ArtinGaloisNs3002 D D p e.δ ∧ IsDisjointExistsPred12 e.w D e.δ) (m : a ∈ e.𝒜 3) (l : CoreArithmeticNs3762.Lift a φ)
  (f : CoreArithmeticNs3762.CoreArithmeticNs3732 (e.Φ a φ))
include h3 hδ m l f
theorem abs_le_lem_10 (o : Prop) (c : d.Coprime p) (N : ℕ) : ∀ x β E, (o → ArtinGaloisNs3002 D D d β) → a.ArtinGaloisNs2186 x (mvpoly_poly_eq_lem_4 β D.y₀) E → ∃ α β' E', ArtinGaloisNs3002 D D (p ^ N) α ∧
    matrix_linear_prop_lem_860 p α ∈ matrix_linear_exists_lem_1216 D p 3 ∧ (o → ArtinGaloisNs3002 D D d β') ∧ α * β = β' * e.δ ^ N ∧ a.ArtinGaloisNs2186 (x.comp (φ ^ N)) (mvpoly_poly_eq_lem_4 α (mvpoly_poly_eq_lem_4 β D.y₀)) E' ∧
    (p : ℂ) ^ N • (E' * coeff_deg_sum_mem_lem α) = ((IsAbsPropPred12 φ (e.Φ a φ) N).map x).map e.w.V.subtype * E := by
  induction N with
  | zero => exact fun x β E h u => ⟨1, β, E, complex_analytic_ne_zero_lem_18, pow_zero e.δ ▸ abs_mem_lem_220 0, h, by simp, by rwa [matrix_linear_ne_zero_lem_240], by
      rw [IsAbsPropPred12, prod_eq_lem_6, prod_eq_lem_6, matrix_mem_lem_142, pow_zero, one_smul, Matrix.mul_one, Matrix.one_mul]⟩
  | succ N ih =>
    intro x β E h u
    obtain ⟨γ, g, β₁, h₁, r, F, F', v, v', w⟩ : ∃ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, ∃ β', (o → ArtinGaloisNs3002 D D d β') ∧ e.δ * submoduleDef_162 γ * β = β' * e.δ ∧
        CoreArithmeticNs3762.ArtinGaloisNs1958 a a p φ (e.Φ a φ) (e.δ * submoduleDef_162 γ) x (mvpoly_poly_eq_lem_4 β D.y₀) := by
      by_cases n : o
      · obtain ⟨γ, g, β', k⟩ := e.val_fld_2590.MatrixLinearStruct286 a m φ d β x E l f c (h n) u
        exact ⟨γ, g, β', fun _ => k.1, k.2⟩
      · obtain ⟨γ, g, -, k⟩ := e.val_fld_2590.ord a m φ l f x _ E u
        exact ⟨γ, g, e.δ * submoduleDef_162 γ * β * e.δ⁻¹, fun z => (n z).elim, by rw [mul_assoc _ _ e.δ, core_arithmetic_eq_lem_21856 hδ.1, mul_one], k⟩
    obtain rfl := matrix_linear_eq_lem_11686 h3 dvd_rfl v u
    have t : mvpoly_poly_eq_lem_4 (e.δ * submoduleDef_162 γ) (mvpoly_poly_eq_lem_4 β D.y₀) = mvpoly_poly_eq_lem_4 β₁ D.y₀ := by rw [← core_arithmetic_eq_lem_9512, r, core_arithmetic_eq_lem_9512, submodule_eq_zero_lem_42 e.prod_mem_of_submodule_lem_12.core_arithmetic_eq_lem_18274.2.1]
    obtain ⟨α, β', E', a1, a2, a3, polynomial_rings_le_lem_1128, polynomial_rings_le_lem_1056, polynomial_rings_exists_lem_148⟩ := ih _ β₁ F' h₁ (t ▸ v')
    refine ⟨α * (e.δ * submoduleDef_162 γ), β', E', by simpa only [pow_succ, mul_one] using complex_analytic_prop_lem_10 a1 (complex_analytic_prop_lem_10 hδ.1 (matrix_linear_mem_lem_924 g)), by
      rw [matrix_eq_lem_1392, matrix_eq_lem_1392]; exact matrix_mem_lem_130 a2 (matrix_mem_lem_130 (pow_one e.δ ▸ abs_mem_lem_220 1) (core_arithmetic_mem_lem_744 h3 (core_arithmetic_mem_lem_1154 g))), a3,
      by rw [mul_assoc, r, ← mul_assoc, polynomial_rings_le_lem_1128, mul_assoc, pow_succ], by rwa [core_arithmetic_eq_lem_9512, t, pow_succ'], ?_⟩
    rw [matrix_eq_lem_2252, pow_succ', mul_smul, ← Matrix.mul_assoc, ← Matrix.smul_mul, polynomial_rings_exists_lem_148, Matrix.mul_assoc, ← Matrix.mul_smul, w, IsAbsPropPred12,
      Matrix.map_mul, Matrix.map_mul, Matrix.mul_assoc]
    rfl
omit h3 hδ m l f in
theorem mvpoly_poly_matrix_eq_lem_26 (G : CoreArithmeticNs1920 e.s.N a.R) {ξ} {val_fld_48 : a'.R →+* e.w.V} {Γ} : (G.map fun r => .X (.inl r)).map (polynomialRingsDef_930 e.ι ξ val_fld_48 Γ) = G.map ξ :=
  Matrix.ext fun _ _ => polynomial_rings_eq_lem_1006 ..
theorem mvpoly_poly_eq_lem_932 {ξ val_fld_48 Γ} (g : IsNormLePred52 3 κ (matrix_linear_prop_lem_860 p 1)) (o : AbsVariant e N α y) (t : CoreArithmeticNs1322 e N a a' κ α y ξ val_fld_48 Γ) : SchemesCurvesNs922 k (ArtinGaloisNs950 e.w D 3 N False 1) MvPolynomial.C
    (fun r => .X (.inl ((φ ^ N) r))) (fun r => .X (.inr (.inl r))) ((p : CoreArithmeticNs1734.MatrixLinearNs100 e a a') ^ N • (IsAbsPropPred12 φ (e.Φ a φ) N).map fun r => .X (.inl r))
    ((p : CoreArithmeticNs1734.MatrixLinearNs100 e a a') ^ k • polynomialRingsDef_1016 a a') (polynomialRingsDef_930 e.ι ξ val_fld_48 Γ) := by
  obtain ⟨d, β, β', τ, -, cd, b, b', rfl, -, hτ, -, -, r⟩ := o
  obtain ⟨t1, t2, E, E', o, o', t⟩ := t
  obtain ⟨α₁, β₁, F, a1, a2, a3, polynomial_rings_le_lem_1128, polynomial_rings_le_lem_1056, polynomial_rings_exists_lem_148⟩ := abs_le_lem_10 h3 hδ m l f True cd N ξ β E (fun _ => b) o
  have hk := complex_analytic_prop_lem_10 (complex_analytic_prop_lem_10 b' hτ) (core_arithmetic_eq_lem_25606 (a3 trivial))
  have q : β' * τ * β₁⁻¹ * α₁ = α := by
    rw [← mul_one α, ← mul_one α₁, ← core_arithmetic_eq_lem_13728 b, ← mul_assoc α, ← mul_assoc α₁, r, polynomial_rings_le_lem_1128, mul_assoc β₁, mul_assoc _ β₁⁻¹, ← mul_assoc β₁⁻¹,
      core_arithmetic_eq_lem_21856 (a3 trivial), one_mul, ← mul_assoc, ← mul_assoc]
  generalize β' * τ * β₁⁻¹ = θ at q hk
  subst q
  have matrixLinearDef_800 := coprime_lt_lem_4 t1 (polynomial_rings_prop_of_abs_lem_30 three_pos (core_arithmetic_dvd_lem_168 t2 g))
  rw [matrix_eq_lem_1392] at matrixLinearDef_800
  replace matrixLinearDef_800 := matrix_linear_mem_lem_1602 h3 a2 matrixLinearDef_800
  have matrix_linear_eq_lem_7212 := coprime_exists_lem_14 h3 matrixLinearDef_800
  rw [norm_lt_lem_98 hk] at matrix_linear_eq_lem_7212
  rw [mul_right_comm] at hk
  have u := val_mem_lem_76 polynomial_rings_le_lem_1056 a1 polynomial_rings_exists_lem_148
  rw [core_arithmetic_eq_lem_9512] at o'
  rw [two_mul, pow_add, matrix_eq_lem_2252, ← Matrix.mul_assoc] at t
  have w := (smul_mul_smul_comm ((p : ℂ) ^ k / p ^ N) _ ((p : ℂ) ^ N) _).trans
    (congrArg₂ (· • ·) (div_mul_cancel₀ _ (tensorLiouvilleDef_20 N)) (nonsing_inv_mul_cancel_right _ (Γ.map e.w.V.subtype) u))
  refine ⟨polynomial_rings_eq_lem_6506 .., θ, ⟨polynomial_rings_exists_of_coprime_lem hk (cd.mul_left cd) (fun _ => core_arithmetic_mem_lem_518 matrixLinearDef_800) fun _ => core_arithmetic_mem_lem_518 matrix_linear_eq_lem_7212, polynomial_rings_prop_of_abs_lem_30 three_pos ?_, False.elim⟩,
    ξ.comp (φ ^ N), val_fld_48, _, F, E', _, funext fun r => (polynomial_rings_eq_lem_1006 e.ι ξ val_fld_48 Γ _).symm, funext fun r => (polynomial_rings_eq_lem_384 e.ι ξ val_fld_48 Γ r).symm, polynomial_rings_le_lem_1056, o',
    (matrixLinearDef_1088 (tensorLiouvilleDef_20 N) (tensorLiouvilleDef_20 k) (matrix_linear_eq_lem_3484 a1) polynomial_rings_exists_lem_148 w).2 t, ?_⟩
  · rw [convex_measure_eq_lem_3208]; exact matrixLinearDef_800.2.1
  · rw [witt_subspace_eq_lem_6, witt_subspace_eq_lem_6, witt_subspace_eq_lem_6, witt_subspace_eq_lem_6, matrix_eq_lem_2190, mvpoly_poly_matrix_eq_lem_26, w]
variable (core_arithmetic_le_lem_4224 : PureShimura.E.ArtinGaloisNs452 D) (m' : a' ∈ e.𝒜 3)
include core_arithmetic_le_lem_4224 m'
theorem coreArithmeticDef_14 {ξ val_fld_48 Γ} (g : IsNormLePred52 3 κ (matrix_linear_prop_lem_860 p 1)) (t : CoreArithmeticNs1322 e N a a' κ α (mvpoly_poly_eq_lem_4 1 D.y₀) ξ val_fld_48 Γ) (h : ∀ f, (∀ α y ζ ζ' Γ', AbsVariant e N α y →
    CoreArithmeticNs1322 e N a a' κ α y ζ ζ' Γ' → val e a a' e.ι ζ ζ' Γ' f = 0) → val e a a' e.ι ξ val_fld_48 Γ f = 0) : ArtinGaloisNs3002 D D (p ^ N) (α * (e.δ ^ N)⁻¹) := by
  have c1 := Nat.coprime_one_left p
  obtain ⟨B, _, ι, ι', ω, ζ, k, c, T⟩ : ∃ (B : Type) (_ : CommRing B), ∃ ι ι' ω ζ k c, coreArithmeticDef_830 a a' (ArtinGaloisNs950 e.w D 3 N False 1) B ι ι' ω ζ k c :=
    e.val_fld_2590.tg 1 c1 a m a' m' N False 1
  obtain ⟨-, β, u, x, x', y, F, F', c', h1, h2, o, o', linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩ := polynomial_rings_prop_lem_800 T (polynomialRingsDef_930 e.ι ξ val_fld_48 Γ) (polynomial_rings_eq_lem_6506 e.ι ξ val_fld_48 Γ) fun f' u =>
    h f' fun α y ξ val_fld_48 Γ o t => u _ (mvpoly_poly_eq_lem_932 h3 hδ m l f g o t)
  obtain rfl : x = ξ.comp (φ ^ N) := RingHom.ext fun r => (congrFun h1 r).trans (polynomial_rings_eq_lem_1006 ..)
  obtain rfl : x' = val_fld_48 := RingHom.ext fun r => (congrFun h2 r).trans (polynomial_rings_eq_lem_384 ..)
  obtain ⟨-, -, E, E', v, v', t⟩ := t
  obtain ⟨α₁, β₁, F₁, a1, -, a3, polynomial_rings_le_lem_1128, polynomial_rings_le_lem_1056, polynomial_rings_exists_lem_148⟩ := abs_le_lem_10 h3 hδ m l f True c1 N ξ 1 E (fun _ => complex_analytic_ne_zero_lem_18) v
  obtain ⟨γ, g, rfl⟩ := polynomial_rings_exists_lem_626 polynomial_rings_le_lem_1056 o
  obtain ⟨γ', g', rfl⟩ := polynomial_rings_exists_lem_626 o' v'
  rw [witt_subspace_eq_lem_6, witt_subspace_eq_lem_6, witt_subspace_eq_lem_6, witt_subspace_eq_lem_6, matrix_eq_lem_2190, mvpoly_poly_matrix_eq_lem_26] at linear_recurrence_eq_lem_500
  have := (matrixLinearDef_1088 (F := E' * coeff_deg_sum_mem_lem (submoduleDef_162 γ' * β * submoduleDef_162 γ)) (tensorLiouvilleDef_20 N) (tensorLiouvilleDef_20 k) (matrix_linear_eq_lem_3484 a1) polynomial_rings_exists_lem_148 linear_recurrence_eq_lem_500).1 (by
    rw [← Matrix.mul_assoc c', ← linear_recurrence_eq_lem_486, matrix_eq_lem_2252, matrix_eq_lem_2252, Matrix.smul_mul, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc])
  rw [← pow_add, ← two_mul, ← t, Matrix.mul_assoc, ← matrix_eq_lem_2252] at this
  rw [← matrix_eq_lem_1470 core_arithmetic_le_lem_4224 v' this, ← mul_one α₁, polynomial_rings_le_lem_1128, ← mul_assoc, mul_assoc _ (e.δ ^ N), core_arithmetic_eq_lem_13728 (abs_eq_lem_482 hδ.1 hδ.2 N).1, mul_one]
  simpa only [one_mul, mul_one] using complex_analytic_prop_lem_10 (complex_analytic_prop_lem_10 (complex_analytic_prop_lem_10 (matrix_linear_mem_lem_924 g') u.1) (matrix_linear_mem_lem_924 g)) (a3 trivial)
theorem coreArithmeticDef_2204 (coeff_nat_deg_sum_iff_lem : IsNcardAbsExistsPred22) {φ'} (l' : CoreArithmeticNs3762.Lift a' φ') (f' : CoreArithmeticNs3762.CoreArithmeticNs3732 (e.Φ a' φ')) {x : a.R →+* e.W} {x' : a'.R →+* e.W} {Γ : ArtinGaloisNs1350 e}
    (t : CoreArithmeticNs1322 e N a a' κ α (mvpoly_poly_eq_lem_4 1 D.y₀) (e.ι.comp x) (e.ι.comp x') (Γ.map e.ι)) (h : x.comp φ = e.artinGaloisDef_1360.comp x) (h' : x'.comp φ' = e.artinGaloisDef_1360.comp x')
    (c : ConvexMeasureCellNs6 e.artinGaloisDef_1360 ((e.Φ a φ).map x) ((e.Φ a' φ').map x') Γ) : ∃ j, 0 < j ∧ ArtinGaloisNs3002 D D (p ^ j) (α * e.δ ^ j * α⁻¹) := by
  have c1 := Nat.coprime_one_left p
  obtain ⟨n, n0, hn⟩ := polynomial_rings_exists_lem_834 coeff_nat_deg_sum_iff_lem l h
  have hc : MatrixLinearNs4 e N a a' κ (torusFourierDef e) ((torusFourierDef e).comp x) ((torusFourierDef e).comp x') (Γ.map (torusFourierDef e)) := fun f u =>
    (artin_galois_eq_lem_8756 e.w.V.subtype e.ι (e.ι.comp x) (e.ι.comp x') (Γ.map e.ι) f).symm.trans (congrArg Subtype.val (u _ _ _ _ _ t))
  have al : ∀ i j, IsAlgebraic ((torusFourierDef e).comp x).range (torusFourierDef e (Γ i j)) := (mvpoly_poly_exists_of_ideal_prime_lem (M := 1) c1 m m' ℂ _ _ _ _ hc).2.1
  obtain ⟨j, ideal_zmod_eventually_lem, hj⟩ := schemes_curves_exists_lem_248 (fun (s : Bool ⊕ _ × _) j => ∀ w ∈ s.elim (cond · (Set.range x) (Set.range x')) fun i => {Γ i.1 i.2},
      (e.artinGaloisDef_1360 ^ j) w = w) (Sum.rec (Bool.rec ((polynomial_rings_exists_lem_834 coeff_nat_deg_sum_iff_lem l' h').imp fun _ u => ⟨u.1, Set.forall_mem_range.2 u.2⟩)
      ⟨n, n0, Set.forall_mem_range.2 hn⟩) fun i => by
    obtain ⟨s, s0, u⟩ := schemes_curves_exists_of_inj_lem (e.v.σ.toRingHom ^ n) (RingHom.injective _) Subtype.val_injective (RingHom.ext fun ⟨_, r, z⟩ => by
      subst z
      exact (polynomial_rings_eq_lem_6950 n (x r)).symm.trans (congrArg (torusFourierDef e) (hn r))) (al i.1 i.2)
    exact ⟨n * s, Nat.mul_pos n0 s0, fun _ z => z ▸ inj_eq_lem_368 e.toLoc (Subtype.ext ((polynomial_rings_eq_lem_6950 _ _).trans (pow_mul e.v.σ.toRingHom n s ▸ u)))⟩)
    fun _ b c u v w z => by rw [pow_add, RingHom.mul_def, RingHom.comp_apply, v w z, u w z]
  have i := congrArg (torusFourierDef e).mapMatrix (polynomial_rings_eq_lem_448 h h' c j)
  rw [show Γ.map (e.artinGaloisDef_1360 ^ j : _ →+* _) = Γ from Matrix.ext fun r s => hj (.inr (r, s)) _ rfl, map_mul, map_mul] at i
  obtain ⟨hα, -, E, E', v, v', t⟩ := t
  obtain ⟨α₁, β₁, F, -, a2, a3, polynomial_rings_le_lem_1128, polynomial_rings_le_lem_1056, polynomial_rings_exists_lem_148⟩ := abs_le_lem_10 h3 hδ m l f True c1 j _ 1 E (fun _ => complex_analytic_ne_zero_lem_18) v
  obtain ⟨α₂, -, F', mvpoly_poly_eq_lem_1986, -, -, -, core_arithmetic_le_lem_4402, val_fld_2500⟩ := abs_le_lem_10 h3 hδ m' l' f' False c1 j _ α E' False.elim (matrix_linear_ne_zero_lem_240 D.y₀ ▸ v')
  rw [RingHom.comp_assoc, computable_eq_lem_722 h, show RingHom.comp _ x = x from RingHom.ext fun r => hj (.inl true) _ ⟨r, rfl⟩] at polynomial_rings_le_lem_1056
  rw [RingHom.comp_assoc, computable_eq_lem_722 h', show RingHom.comp _ x' = x' from RingHom.ext fun r => hj (.inl false) _ ⟨r, rfl⟩] at core_arithmetic_le_lem_4402
  rw [mul_one] at polynomial_rings_le_lem_1128
  subst polynomial_rings_le_lem_1128
  obtain ⟨γ, g, rfl⟩ := artin_galois_le_lem_2804 (a3 trivial) c1 three_pos (matrix_linear_eq_lem_12938 h3) (matrix_linear_mem_lem_1602 h3 (abs_mem_lem_220 j) (matrix_eq_lem_1392 (p := p) β₁ _ ▸ a2))
  rw [matrix_linear_ne_zero_lem_240, core_arithmetic_eq_lem_9512, abs_eq_lem_610, core_arithmetic_eq_lem_4192] at polynomial_rings_le_lem_1056
  rw [matrix_eq_lem_2252, ← Matrix.mul_assoc, matrix_linear_eq_lem_11686 h3 dvd_rfl (matrix_mem_lem_166 g polynomial_rings_le_lem_1056) (matrix_linear_ne_zero_lem_240 D.y₀ ▸ v)] at polynomial_rings_exists_lem_148
  obtain ⟨γ', g', rfl⟩ := polynomial_rings_exists_lem_626 core_arithmetic_le_lem_4402 v'
  refine ⟨j, ideal_zmod_eventually_lem, ?_⟩
  rw [matrix_eq_lem_1470 (α := α * e.δ ^ j) (β := submoduleDef_162 γ' * α₂ * α) (k := j + 2 * N) core_arithmetic_le_lem_4224 v' ?_, mul_assoc, core_arithmetic_eq_lem_13728 hα, mul_one]
  · simpa only [one_mul] using complex_analytic_prop_lem_10 (matrix_linear_mem_lem_924 g') mvpoly_poly_eq_lem_1986
  rw [pow_add, mul_smul, mul_smul, matrix_eq_lem_2252, matrix_eq_lem_2252, matrix_eq_lem_2252, ← Matrix.mul_assoc, ← Matrix.smul_mul, t, Matrix.mul_assoc, ← Matrix.mul_smul, polynomial_rings_exists_lem_148,
    smul_comm, ← Matrix.mul_assoc E', ← Matrix.mul_assoc E', ← Matrix.smul_mul, val_fld_2500, Matrix.mul_assoc, ← Matrix.mul_smul, t,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc]
  exact congrArg (· * E) i.symm
omit h3 hδ m l f core_arithmetic_le_lem_4224 m' in
theorem convexMeasureDef_422 (coeff_nat_deg_sum_iff_lem : IsNcardAbsExistsPred22) (ty : IsPolynomialRingsEqPred130) (nat : IsMatrixExistsPred180) (artinGaloisDef_1108 : CoreArithmeticNs1694) (artin_galois_exists_lem_806 : IsArtinGaloisExistsPred554) (IsMvpolyPolyCoeffNeZeroPred : IsLogSumNeZeroPred6) (abs_lt_lem_142 : IsMatrixLinearExistsPred380) (polynomial_rings_le_lem_176 : IsSumLtPred2) : IsFinrankEqPred26 := fun D 𝒞 g s => by
  obtain ⟨c1, _, IsMvpolyPolyCoeffNeZeroPred⟩ := IsMvpolyPolyCoeffNeZeroPred D 𝒞 g s
  obtain ⟨c2, -, abs_lt_lem_142⟩ := abs_lt_lem_142 D 𝒞 g s
  obtain ⟨matrix_linear_eq_lem_12938, -, polynomial_rings_le_lem_176⟩ := polynomial_rings_le_lem_176 D 𝒞 g s
  obtain ⟨combinatoricsGraphDef_634, -, K⟩ := toE (toP (CoreArithmeticNs3984.mvpolyPolyDef_32 ty nat artinGaloisDef_1108)) D 𝒞 g s
  refine ⟨c1 + c2 + matrix_linear_eq_lem_12938 + combinatoricsGraphDef_634, by omega, fun p _ e u l N α tac_step_4 => ?_⟩
  have c := Nat.coprime_one_left p
  have one : CoreArithmeticNs170 D p 1 := ⟨1, c, complex_analytic_ne_zero_lem_18⟩
  replace K : CoreArithmeticNs3984.WittSubspaceNs754 p e.H e.μ ⊤ := K p e u (by omega)
  obtain ⟨E₀, ⟨F, -, -, measurableDef_2, -⟩, IsMvpolyPolyCoeffNeZeroPred⟩ := IsMvpolyPolyCoeffNeZeroPred p e u (by omega)
  replace abs_lt_lem_142 := abs_lt_lem_142 p e u (by omega) 1 c
  obtain ⟨ev, _, -, _, -, _, -, _, _, _, _, -, _, -, hα, -, _, _, o₁, h_step_hyp_28310, -⟩ := id tac_step_4
  replace polynomial_rings_le_lem_176 := polynomial_rings_le_lem_176 p e u (by omega) N α D.y₀ 1 1 α tac_step_4 one one (by simp) hα 1 c
  have core_arithmetic_le_lem_4224 := (artin_galois_exists_lem_806 D _ s e.matrix_linear_mem_of_mvpoly_poly_lem_134).1
  obtain ⟨-, P, -, h_step_hyp_31444, -⟩ := coeff_nat_deg_sum_iff_lem.2 p e.toLoc
  obtain ⟨a₀, m₀, x₀, F₀, u₀⟩ := e.val_fld_2590.cover 1 (mvpoly_poly_eq_lem_4 1 D.y₀) c (by rw [matrix_linear_ne_zero_lem_240]; exact matrix_linear_eq_lem_3546 o₁)
  obtain ⟨φ₀, l₀⟩ := CoreArithmeticNs3984.witt_subspace_exists_lem_64 e m₀
  obtain ⟨a, m, -, -, ξ, φ, -, ⟨E, o⟩, -, l, f⟩ := e.val_fld_2590.can _ a₀ m₀ φ₀ x₀ _ F₀ l₀ u₀ (e.val_fld_2590.hs _ a₀ m₀ φ₀ 1 1 x₀ F₀ l₀ c complex_analytic_ne_zero_lem_18 u₀)
  obtain ⟨a₁, m₁, x₁, F₁, u₁⟩ := e.val_fld_2590.cover 1 (mvpoly_poly_eq_lem_4 α (mvpoly_poly_eq_lem_4 1 D.y₀)) c (by rw [matrix_linear_ne_zero_lem_240]; exact matrix_linear_eq_lem_3546 h_step_hyp_28310)
  obtain ⟨φ₁, l₁⟩ := CoreArithmeticNs3984.witt_subspace_exists_lem_64 e m₁
  obtain ⟨U, x, x', Γ, fa, z, -, -, rfl, -⟩ := polynomial_rings_le_lem_176 a m a₁ m₁ ξ x₁ E F₁ o u₁
  obtain ⟨a', m', -, -, val_fld_48, φ', -, ⟨E', o'⟩, -, l', f'⟩ := e.val_fld_2590.can _ a₁ m₁ φ₁ _ _ F₁ l₁ u₁ (by
    rw [← det_eq_lem_132, RingHom.comp_apply, ← det_abs_le_lem_6]
    exact ((abs_lt_lem_142 a m a₁ m₁ N _ U x x' Γ fa).2.2.2.1 φ₁ l₁).map _)
  obtain ⟨U, x, x', Γ, fa, z, IsSchemesCurvesNeZeroPred10, rfl, rfl, t⟩ := polynomial_rings_le_lem_176 a m a' m' ξ val_fld_48 E E' o o'
  obtain ⟨mvpolyPolyIdealDef_138, h_eq_hyp_7650, cm, -, off, -⟩ := abs_lt_lem_142 a m a' m' N _ U x x' Γ fa
  have mvpoly_poly_mem_lem_158 : (e.ι.comp z).comp U.j = e.ι := congrArg e.ι.comp IsSchemesCurvesNeZeroPred10
  obtain ⟨_, _, v, t'⟩ := off _ mvpoly_poly_mem_lem_158
  obtain ⟨w, ε, k, h_eq_hyp_8616, h_eq_hyp_6226, -, h_step_hyp_36126⟩ := IsMvpolyPolyCoeffNeZeroPred 1 c a m 1 _ E one o
  obtain rfl : z.comp x = w := RingHom.ext fun r => inj_eq_lem_368 e.toLoc (RingHom.congr_fun k r)
  obtain ⟨h, b⟩ := combinatorics_graph_eq_of_matrix_sum_lem coeff_nat_deg_sum_iff_lem l K m f fun G b => schemes_curves_exists_lem_158 h_eq_hyp_8616.1 h_eq_hyp_6226 (schemes_curves_eq_lem_3642 _) (h_step_hyp_36126 G b)
  obtain ⟨h', b'⟩ := combinatorics_graph_eq_of_matrix_sum_lem coeff_nat_deg_sum_iff_lem l' K m' f' (x := z.comp x') fun G b' => linear_recurrence_eq_of_det_lem_2 (IsCoreArithmeticEqPred1214 h_eq_hyp_7650 z) (IsRegular.of_ne_zero fun n => by
    obtain ⟨t1, -, _, _, -, q, t⟩ := t
    exact (val_mem_lem_76 q t1 t).ne_zero (((torusFourierDef e).map_det (Γ.map z)).symm.trans (by rw [n, map_zero])))
    ((show G * _ = _ from cm _ _ z _ G P h_step_hyp_31444 b b') ▸ matrix_linear_le_lem_816 (IsCoreArithmeticEqPred1214 (IsCoreArithmeticEqPred1214 h_eq_hyp_7650 z) _) (IsCoreArithmeticEqPred1214 (IsMatrixLinearLePred.1 f) _))
  exact ⟨sum_eq_lem_26 core_arithmetic_le_lem_4224 t t' v, coreArithmeticDef_14 K.hp.2 measurableDef_2.del m l f core_arithmetic_le_lem_4224 m' (core_arithmetic_eq_of_prime_lem_62 combinatorics_graph_prop_lem_2 ev) t fun r k => by
    have := artin_galois_eq_lem_8756 (e.ι.comp z) U.j x x' Γ r
    rw [mvpoly_poly_mem_lem_158] at this
    rw [← this, witt_subspace_eq_zero_lem_8 U.pad fun i => mvpolyPolyIdealDef_138 i r fun α y _ _ _ o t => k α y _ _ _ o t ▸ dvd_zero _, map_zero],
    coreArithmeticDef_2204 K.hp.2 measurableDef_2.del m l f core_arithmetic_le_lem_4224 m' coeff_nat_deg_sum_iff_lem l' f' t h h' (cm _ _ z _ _ P h_step_hyp_31444 b b')⟩

end PureShimura.ArtinGaloisNs1838.CoreArithmeticNs626
