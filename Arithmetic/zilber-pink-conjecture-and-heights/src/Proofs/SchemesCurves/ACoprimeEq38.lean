import Proofs.MatrixLinear.AMatrixLinearExists

set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs1734.A
open Matrix PolynomialRingsNs280 K
open CoreArithmeticNs3762 (ArtinGaloisNs3002 mvpoly_poly_eq_lem_4 coeff_deg_sum_mem_lem IsMultiplicativeSpectrumPoint IsArtinGaloisExistsPred334 ComplexAnalyticNs64)
variable {D : PolynomialRingsNs280} {C : D.LinearRecurrenceNs6} {p d : ℕ} [Fact p.Prime] {e : ConvexMeasureNs1330 D C p} {P Q T : ArtinGaloisNs1088 e} {y y' : IsPolynomialRingsEqPred490 D.n ℝ} {α : CoreArithmeticNs1920 D.n ℚ}
  {a a' η : CoreArithmeticNs1920 D.n (PolynomialRingsNs402 p)} {c c' : ComplexAnalyticNs64 e.w C e.s 3} {h h' : CoreArithmeticNs1920 e.s.N ℂ}
theorem coprime_eq_lem_38 (u : Eq P Q) : MatrixLinearNs2828 P.y P.a Q.y Q.a := let ⟨d, c, α, a, b, b', _⟩ := u; ⟨d, α, c, a, b, b'⟩
theorem prime_spectrum_fin_place_log_height_ne_zero_lem (P : ArtinGaloisNs1088 e) (c : d.Coprime p) (u : ArtinGaloisNs3002 D D d α) : Eq P ⟨mvpoly_poly_eq_lem_4 α P.y, matrix_linear_prop_lem_860 p α * P.a, P.E * coeff_deg_sum_mem_lem α⁻¹⟩ :=
  ⟨d, c, α, u, rfl, rfl, by rw [Matrix.mul_assoc, matrix_eq_lem_1966 u, Matrix.mul_one]⟩
theorem schemes_curves_exists_lem_76 (u : MatrixLinearNs2828 P.y P.a y a) : ∃ E, Eq P ⟨y, a, E⟩ := by
  obtain ⟨d, α, c, u, rfl, rfl⟩ := u
  exact ⟨_, prime_spectrum_fin_place_log_height_ne_zero_lem P c u⟩
theorem schemes_curves_exists_lem_152 (u : MatrixLinearNs2828 y a P.y P.a) : ∃ E, Eq ⟨y, a, E⟩ P := let ⟨d, α, c, u, a, b⟩ := u; ⟨_, d, c, α, u, a, b, rfl⟩
theorem matrix_eq_lem_1000 : Eq P P := ⟨1, Nat.coprime_one_left p, 1, complex_analytic_ne_zero_lem_18, (matrix_linear_ne_zero_lem_240 _).symm, by rw [convex_measure_eq_lem_3208, one_mul],
  by rw [matrix_mem_lem_142, Matrix.mul_one]⟩
theorem schemes_curves_eq_lem_1018 (u : Eq P Q) : Eq Q P := by
  obtain ⟨d, c, α, u, a, b, b'⟩ := u
  exact ⟨d, c, α⁻¹, core_arithmetic_eq_lem_25606 u, by rw [a, ← core_arithmetic_eq_lem_9512, core_arithmetic_eq_lem_21856 u, matrix_linear_ne_zero_lem_240], by rw [b, ← mul_assoc, core_arithmetic_eq_lem_19636 u, one_mul],
    by rw [← b', Matrix.mul_assoc, matrix_linear_eq_lem_3484 u, Matrix.mul_one]⟩
theorem schemes_curves_eq_lem_24 (u : Eq P Q) (u' : Eq Q T) : Eq P T := by
  obtain ⟨d, c, α, u, a, b, f⟩ := u
  obtain ⟨d', c', β, u', a', b', f'⟩ := u'
  exact ⟨_, c'.mul_left c, _, complex_analytic_prop_lem_10 u' u, by rw [a', a, core_arithmetic_eq_lem_9512], by rw [b', b, matrix_eq_lem_1392, mul_assoc],
    by rw [matrix_eq_lem_2252, ← Matrix.mul_assoc, f', f]⟩
theorem schemes_curves_eq_lem_1472 (u : Eq P Q) (η) : Eq (P.core_arithmetic_eq_lem_134 η) (Q.core_arithmetic_eq_lem_134 η) :=
  let ⟨d, c, α, u, a, b, f⟩ := u; ⟨d, c, α, u, a, (congrArg (· * η) b).trans (mul_assoc _ _ _), f⟩
theorem schemes_curves_eq_lem_3746 (u : Eq P Q) (g) : Eq (P.matrix_linear_exists_lem g) (Q.matrix_linear_exists_lem g) :=
  let ⟨d, c, α, u, a, b, f⟩ := u; ⟨d, c, α, u, a, b, (Matrix.mul_assoc _ _ _).trans (congrArg (_ * ·) f)⟩
theorem schemes_curves_prop_lem_1308 {γ : matrixLinearDef_768 D.n} (g : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3) (u : Q.y = arithmeticAction γ P.y) (v : Q.a = matrix_linear_prop_lem_860 p (submoduleDef_162 γ) * P.a) (w : Q.E * coeff_deg_sum_mem_lem (submoduleDef_162 γ) = P.E) :
    Eq P Q := ⟨1, Nat.coprime_one_left p, _, matrix_linear_mem_lem_924 g, u.trans (core_arithmetic_eq_lem_4192 _ _).symm, v, w⟩
theorem schemes_curves_mem_lem_226 (u : Eq P Q) (o : P.ConvexMeasureSitesNs2) : Q.ConvexMeasureSitesNs2 := ⟨(coprime_eq_lem_38 u).polynomial_rings_eq_lem_4404 o.1, (coprime_eq_lem_38 u).absDef_14 o.2⟩
theorem matrix_linear_exists_lem_586 {x E} (m : c ∈ e.𝒜 3) (u : Eq P ⟨y, a, h * E⟩) (k : a ∈ matrix_linear_exists_lem_1216 D p 3) (o : c.ArtinGaloisNs2186 x y E) : ArtinGaloisNs1958 P c x h :=
  ⟨m, schemes_curves_mem_lem_226 (schemes_curves_eq_lem_1018 u) ⟨matrix_linear_eq_lem_3546 o, k.1⟩, _, u, k, E, o, rfl⟩
theorem schemes_curves_exists_lem_172 {x} (u : ArtinGaloisNs1958 P c x h) : ∃ y a E, Eq P ⟨y, a, h * E⟩ ∧ a ∈ matrix_linear_exists_lem_1216 D p 3 ∧ c.ArtinGaloisNs2186 x y E := by
  obtain ⟨-, -, ⟨y, a, F⟩, u, k, E, o, rfl⟩ := u
  exact ⟨y, a, E, u, k, o⟩
theorem matrix_linear_iff_lem_538 {x} (u : ArtinGaloisNs1958 P c x h) (v : Eq P Q) : ArtinGaloisNs1958 Q c x h :=
  let ⟨_, _, _, w, k, o⟩ := schemes_curves_exists_lem_172 u; matrix_linear_exists_lem_586 u.1 (schemes_curves_eq_lem_24 (schemes_curves_eq_lem_1018 v) w) k o
theorem ideal_le_lem_80 (u : MatrixLinearNs2828 P.y P.a y a) (v : MatrixLinearNs2828 Q.y Q.a y' a') (k : a ∈ matrix_linear_exists_lem_1216 D p 3) (r : MatrixLinearNs1918 e y a y' a') : PolynomialRingsNs6 P Q :=
  let ⟨_, u⟩ := schemes_curves_exists_lem_76 u; let ⟨_, v⟩ := schemes_curves_exists_lem_76 v; ⟨_, _, u, v, k, r⟩
theorem schemes_curves_iff_lem_26 {R : Type} [CommRing R] {x x' : R →+* e.w.V} : (∀ f, e.v.ν (x' f - x f).1 < 1) ↔ MatrixLinearNs814 x x' :=
  forall_congr' fun f => e.toLoc.core_arithmetic_le_lem_36.symm.trans (by rw [Valuation.map_sub_swap]; rfl)
variable (D p) in
def WittSubspaceNs70 : Prop := ∀ a ∈ MatrixLinearNs806 D p, ∀ y, ∃ y' a', MatrixLinearNs2828 y a y' a' ∧ a' ∈ matrix_linear_exists_lem_1216 D p 3
theorem schemes_curves_eq_of_coprime_lem (g : ∀ a ∈ MatrixLinearNs806 D p, (∃ N, CoreArithmeticNs2324 N a) ∧ ∃ d α, Nat.Coprime d p ∧ ArtinGaloisNs3002 D D d α ∧ (matrix_linear_prop_lem_860 p α)⁻¹ * a ∈ matrix_linear_exists_lem_1216 D p 3) : WittSubspaceNs70 D p :=
  fun a u _ => let ⟨d, _, c, v, w⟩ := (g a u).2; ⟨_, _, ⟨d, _, c, core_arithmetic_eq_lem_25606 v, rfl, rfl⟩, norm_lt_lem_98 (p := p) v ▸ w⟩
theorem polynomial_rings_iff_lem_290 (i : IsArtinGaloisExistsPred334 e.w C y) : ∃ c ∈ e.𝒜 3, ∃ x E, c.ArtinGaloisNs2186 x y E := e.val_fld_2590.cover 1 y (Nat.coprime_one_left p) i
variable (h3 : 3 < p)
include h3
theorem schemes_curves_prop_lem_1164 (r : PolynomialRingsNs6 P Q) (u : MatrixLinearNs2828 P.y P.a y a) (v : MatrixLinearNs2828 Q.y Q.a y' a') (k : a ∈ matrix_linear_exists_lem_1216 D p 3) (k' : a' ∈ matrix_linear_exists_lem_1216 D p 3) :
    MatrixLinearNs1918 e y a y' a' := by
  obtain ⟨P', Q', s, t, j, r⟩ := r
  exact MatrixLinearNs1918.core_arithmetic_eq_lem_134 h3 (η := 1) r j (by rw [mul_one]; exact (coprime_eq_lem_38 s).symm.trans u) (by rw [mul_one]; exact (coprime_eq_lem_38 t).symm.trans v) k k'
theorem schemes_curves_eq_lem_772 (r : PolynomialRingsNs6 P Q) : PolynomialRingsNs6 Q P := let ⟨_, _, s, t, j, r⟩ := r; ⟨_, _, t, s, MatrixLinearNs1918.matrixLinearDef_800 h3 r j, MatrixLinearNs1918.symm r⟩
theorem matrix_linear_le_lem_1102 (r : PolynomialRingsNs6 P Q) (r' : PolynomialRingsNs6 Q T) : PolynomialRingsNs6 P T := by
  obtain ⟨_, _, s, t, j, w⟩ := r'
  obtain ⟨_, _, s', -, j', -⟩ := id r
  exact ⟨_, _, s', t, j', (schemes_curves_prop_lem_1164 h3 r (coprime_eq_lem_38 s') (coprime_eq_lem_38 s) j' j).trans w⟩
theorem schemes_curves_eq_lem_894 (n : WittSubspaceNs70 D p) (r : PolynomialRingsNs6 P Q) (g : η ∈ MatrixLinearNs806 D p) : PolynomialRingsNs6 (P.core_arithmetic_eq_lem_134 η) (Q.core_arithmetic_eq_lem_134 η) := by
  obtain ⟨P', Q', s, t, j, r⟩ := r
  obtain ⟨_, _, u, k⟩ := n _ (core_arithmetic_mem_lem_1212 j.1 g) P'.y
  obtain ⟨_, _, v, k'⟩ := n _ (core_arithmetic_mem_lem_1212 (MatrixLinearNs1918.matrixLinearDef_800 h3 r j).1 g) Q'.y
  exact ideal_le_lem_80 (((coprime_eq_lem_38 s).core_arithmetic_eq_lem_134 η).trans u) (((coprime_eq_lem_38 t).core_arithmetic_eq_lem_134 η).trans v) k (MatrixLinearNs1918.core_arithmetic_eq_lem_134 h3 r j u v k k')
theorem artin_galois_exists_lem_962 (n : WittSubspaceNs70 D p) {x E} (m : c ∈ e.𝒜 3) (u : Eq P ⟨y, a, h * E⟩) (g : a ∈ MatrixLinearNs806 D p) (o : c.ArtinGaloisNs2186 x y E) :
    ∃ c' x' h', ArtinGaloisNs1958 P c' x' h' := by
  obtain ⟨_, _, ⟨d, α, cd, v, rfl, rfl⟩, k⟩ := n a g y
  obtain ⟨c', m', x', E', o'⟩ := polynomial_rings_iff_lem_290 (e.IsMvpolyPolyCardExistsPred10 d α y v (matrix_linear_eq_lem_3546 o))
  obtain ⟨j, -, -, w⟩ := (matrix_linear_prop_of_coprime_lem_6 h3 m m' cd v o o').symm
  exact ⟨c', x', h * j.map _, matrix_linear_exists_lem_586 m' (schemes_curves_eq_lem_24 u ⟨d, cd, α, v, rfl, rfl, by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, ← w]⟩) k o'⟩
theorem schemes_curves_exists_lem_166 {x x'} (u : ArtinGaloisNs1958 P c x h) (n : MatrixLinearNs814 x x') (h') : ∃ Q, PolynomialRingsNs6 P Q ∧ ArtinGaloisNs1958 Q c x' h' := by
  obtain ⟨y, a, E, w, k, o⟩ := schemes_curves_exists_lem_172 u
  obtain ⟨y', E', o'⟩ := e.val_fld_2590.all c u.1 x'
  obtain ⟨a', r⟩ := coprime_exists_lem_18 h3 (coprime_exists_of_ideal_lem o o' n) k
  exact ⟨⟨y', a', h' * E'⟩, ideal_le_lem_80 (coprime_eq_lem_38 w) MatrixLinearNs2828.core_arithmetic_eq_lem_114 k r, matrix_linear_exists_lem_586 u.1 matrix_eq_lem_1000 (r.matrixLinearDef_800 h3 k) o'⟩
theorem schemes_curves_exists_lem_206 {x x'} (u : ArtinGaloisNs1958 P c x h) (r : PolynomialRingsNs6 P Q) (v : ArtinGaloisNs1958 Q c' x' h') : ∃ x'' h'', ArtinGaloisNs1958 Q c x'' h'' ∧ MatrixLinearNs814 x x'' := by
  obtain ⟨y, a, E, w, k, o⟩ := schemes_curves_exists_lem_172 u
  obtain ⟨y', a', E', w', k', o'⟩ := schemes_curves_exists_lem_172 v
  obtain ⟨γ, g, s, -⟩ := schemes_curves_prop_lem_1164 h3 r (coprime_eq_lem_38 w) (coprime_eq_lem_38 w') k k' 1 one_pos (Nat.coprime_one_left p)
  obtain ⟨x'', E'', h_step_hyp_44458, n⟩ := matrix_linear_exists_lem_104 (matrix_linear_eq_lem_11594 g o) s
  obtain ⟨j, -, rfl⟩ := e.val_fld_2590.sum_eq_lem_2258 3 3 c u.1 c' v.1 _ _ _ _ _ _ h_step_hyp_44458 o'
  exact ⟨x'', h' * j, matrix_linear_exists_lem_586 u.1 (by rwa [Matrix.mul_assoc]) k' h_step_hyp_44458, n⟩
theorem schemes_curves_eq_lem_718 {x} (u : ArtinGaloisNs1958 P c x h) (r : PolynomialRingsNs6 P Q) (v : ArtinGaloisNs1958 Q c x h) : Eq P Q := by
  obtain ⟨y, a, E, w, k, o⟩ := schemes_curves_exists_lem_172 u
  obtain ⟨y', a', E', w', k', o'⟩ := schemes_curves_exists_lem_172 v
  obtain ⟨γ, g, rfl, rfl⟩ := ((c.fr _ _ _ o).2.2 _ _).1 o'
  refine schemes_curves_eq_lem_24 w (schemes_curves_eq_lem_24 (schemes_curves_prop_lem_1308 g rfl (matrix_linear_mem_of_coprime_lem h3 fun M m c => ?_) ?_) (schemes_curves_eq_lem_1018 w'))
  · obtain ⟨γ', g', s, t⟩ := schemes_curves_prop_lem_1164 h3 r (coprime_eq_lem_38 w) (coprime_eq_lem_38 w') k k' M m c
    exact core_arithmetic_dvd_lem_168 (matrix_eq_lem_450 t) (matrix_linear_eq_lem_278 (fun _ => core_arithmetic_mem_lem_518 k) (core_arithmetic_prop_of_prime_lem_8 e c g' g s))
  · rw [matrix_eq_lem_2290]; exact Matrix.mul_assoc _ _ _
theorem schemes_curves_eq_lem_1984 (n : WittSubspaceNs70 D p) (o : P.ConvexMeasureSitesNs2) (g : η ∈ matrix_linear_exists_lem_1216 D p 3) (r : PolynomialRingsNs6 P (P.core_arithmetic_eq_lem_134 η)) : η = 1 := by
  obtain ⟨y, a, u, k⟩ := n _ o.2 P.y
  refine matrix_linear_mem_of_coprime_lem h3 fun M m c => ?_
  obtain ⟨γ, g', s, t⟩ := schemes_curves_prop_lem_1164 h3 r u (u.core_arithmetic_eq_lem_134 η) k (matrix_mem_lem_130 k g) M m c
  have := matrix_linear_eq_lem_10978 (core_arithmetic_iff_lem_468.1 k.2.2) (core_arithmetic_dvd_lem_168 (matrix_eq_lem_450 t) (matrix_linear_eq_lem_278 (fun _ => core_arithmetic_mem_lem_518 k)
    (core_arithmetic_prop_of_prime_lem_8 e c g' (one_mem _) (by rw [core_arithmetic_eq_lem_248]; exact s))))
  rwa [coprime_exists_lem_22, convex_measure_eq_lem_3208, one_mul, ← mul_assoc, core_arithmetic_mem_lem_1310 h3 k.1, one_mul] at this
omit h3
theorem schemes_curves_prop_of_mvpoly_poly_lem_52 (coeff_nat_deg_sum_iff_lem : IsNcardAbsExistsPred22) (mvpoly_poly_tot_deg_exists_lem_44 : IsCoprimeEqPred) (e : Loc p) {m : ℕ} {R : Type} [CommRing R] (t : Fin m → R) (pad : MatrixLinearNs1720 p R)
    (measurableDef_2 : ∃ f : MvPolynomial (Fin m) (ZMod p) →+* R ⧸ Ideal.span {(p : R)}, f.Etale ∧
      ∀ i, f (MvPolynomial.X i) = Ideal.Quotient.mk _ (t i)) (x : R →+* e.w.V) : ∃ x' : R →+* e.W, MatrixLinearNs814 x (e.ι.comp x') := by
  obtain ⟨⟨-, hϖ, IsMatrixLinearLePred76⟩, tensorPower, -, -, -, -, artin_galois_eq_of_matrix_lem, -⟩ := coeff_nat_deg_sum_iff_lem.2 p e
  let ρ := (IsLocalRing.residue e.w.V).comp e.ι
  have z : ∀ a b : e.w.V, IsLocalRing.residue _ a = IsLocalRing.residue _ b ↔ e.w.V.valuation (a - b : ℂ) < 1 := fun a b => by
    rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff]; rfl
  have s : Function.Surjective ρ := fun r => by
    obtain ⟨r, rfl⟩ := IsLocalRing.residue_surjective r
    obtain ⟨a, u⟩ := artin_galois_eq_of_matrix_lem r
    exact ⟨a, ((z _ _).2 (e.core_arithmetic_le_lem_36.2 u)).symm⟩
  have k : RingHom.ker ρ = Ideal.span {(p : e.W)} := by
    rw [IsLocalRing.eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective ρ s), IsMatrixLinearLePred76]
    exact congrArg (Ideal.span {·}) (Subtype.ext (e.hϖ.trans (map_natCast e.W.subtype p).symm))
  let ι := RingHom.quotientKerEquivOfSurjective s
  let ξ := ι.symm.toRingHom.comp ((IsLocalRing.residue _).comp x)
  choose τ hτ using fun i => Ideal.Quotient.mk_surjective (ξ (t i))
  obtain ⟨x', ⟨u, -⟩, -⟩ := mvpoly_poly_tot_deg_exists_lem_44 p m R t pad measurableDef_2 e.W _ (k ▸ tensorPower.2) (k ▸ Ideal.mem_span_singleton_self _) ξ τ hτ
  exact ⟨x', fun f => (z _ _).1 (ι.symm_apply_eq.1 (RingHom.congr_fun u f).symm)⟩
omit [Fact p.Prime] in
theorem core_arithmetic_le_lem_4040 (s : PolynomialRingsNs1658) (i) : |s.H.wt i ⬝ᵥ s.μ| ≤ 1 := by
  have := s.hH.2.2 i
  have := (s.s.w i).2
  rw [abs_le]; omega
omit [Fact p.Prime] in
theorem schemes_curves_ne_zero_lem_136 (e : Loc p) {c : ℕ} (l : c < p) : MatrixLinearNs1452.ConvexMeasureSitesNs2 c e.w.V.toSubring := by
  have n : (c.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 c.factorial_ne_zero
  obtain ⟨a, b, u⟩ := Nat.isCoprime_iff_coprime.2 (e.v.hp.1.coprime_iff_not_dvd.2 fun t => l.not_ge (e.v.hp.1.dvd_factorial.1 t))
  refine ⟨_, (e.w.V.valuation_le_one_iff _).1 ?_, inv_mul_cancel₀ n⟩
  rw [map_inv₀, inv_le_one₀ ((Valuation.pos_iff _).2 n), ← not_lt]
  intro t
  have i : ∀ (a : ℤ) (z : ℂ), e.w.V.valuation z < 1 → e.w.V.valuation (a * z) < 1 := fun a z w => by
    rw [map_mul]; exact mul_lt_one_of_nonneg_of_lt_one_right ((e.w.V.valuation_le_one_iff _).2 (intCast_mem _ a)) zero_le' w
  have := Valuation.map_add_lt _ (i a _ e.w.lt) (i b _ t)
  rw [show (a * p + b * c.factorial : ℂ) = 1 by exact_mod_cast u, map_one] at this
  exact lt_irrefl _ this
theorem zmodZmodDef (grp : IsMatrixLinearExistsPred648) (core_arithmetic_exists_lem_446 : IsMatrixLinearExistsPred154) (coeff_nat_deg_sum_iff_lem : IsNcardAbsExistsPred22) (mvpoly_poly_tot_deg_exists_lem_44 : IsCoprimeEqPred) (witt_subspace_eq_lem_800 : IsCoreArithmeticExistsPred112) (fb : IsFinrankExistsPred178) (matrix_exists_lem_156 : MatrixLinearNs1452.IsMatrixLinearExistsPred484) : IsArtinGaloisExistsPred504 := fun D C g IsCoreArithmeticExistsPred526 => by
  obtain ⟨c1, -, grp⟩ := grp D C g IsCoreArithmeticExistsPred526
  obtain ⟨c2, -, core_arithmetic_exists_lem_446⟩ := core_arithmetic_exists_lem_446 D C g IsCoreArithmeticExistsPred526
  obtain ⟨matrix_linear_eq_lem_12938, -, witt_subspace_eq_lem_800⟩ := witt_subspace_eq_lem_800 D C g IsCoreArithmeticExistsPred526
  obtain ⟨combinatoricsGraphDef_634, -, fb⟩ := fb _ _ g.H g.hH.1
  obtain ⟨combinatoricsGraphDef_290, -, matrix_exists_lem_156⟩ := matrix_exists_lem_156 _ _ g.H g.hH.1
  refine ⟨c1 + c2 + matrix_linear_eq_lem_12938 + combinatoricsGraphDef_634 + combinatoricsGraphDef_290 + 3, by omega, fun p _ e he hc => ?_⟩
  obtain ⟨CoreArithmeticNs3954, G2, ArtinGaloisNs2546, -⟩ := grp p e he (by omega)
  replace core_arithmetic_exists_lem_446 := core_arithmetic_exists_lem_446 p e he (by omega)
  replace witt_subspace_eq_lem_800 := witt_subspace_eq_lem_800 p e he (by omega)
  subst he
  have h3 : 3 < p := by omega
  have n := schemes_curves_eq_of_coprime_lem ArtinGaloisNs2546
  refine ⟨fun P o => ?_, fun P Q => ⟨schemes_curves_eq_lem_1018, fun r => ⟨schemes_curves_eq_lem_772 h3 r, fun T t => t.elim (matrix_linear_le_lem_1102 h3 r) fun t => ?_,
    fun η => schemes_curves_eq_lem_894 h3 n r⟩⟩, fun P c x h u => ⟨fun η g => ?_, fun Q c' x' h' r v => ?_, fun x' t => schemes_curves_exists_lem_166 h3 u (schemes_curves_iff_lem_26.1 t),
      fun Q => schemes_curves_eq_lem_718 h3 u, fun η g c' x' h' v => ?_⟩⟩
  · obtain ⟨y, a, u, k⟩ := n _ o.2 P.y
    obtain ⟨c, m, x, E, w⟩ := polynomial_rings_iff_lem_290 (u.polynomial_rings_eq_lem_4404 o.1)
    obtain ⟨F, v⟩ := schemes_curves_exists_lem_152 (P := (⟨y, a, (1 : CoreArithmeticNs1920 e.s.N ℂ) * E⟩ : ArtinGaloisNs1088 e)) u
    have t := matrix_linear_exists_lem_586 m v k w
    refine ⟨ideal_le_lem_80 u u k (MatrixLinearNs1918.core_arithmetic_eq_lem_114 (u.polynomial_rings_eq_lem_4404 o.1)), ⟨F, c, x, t⟩, ?_, fun η => schemes_curves_eq_lem_1984 h3 n o⟩
    obtain ⟨x', IsCombinatoricsGraphLePred60⟩ := schemes_curves_prop_of_mvpoly_poly_lem_52 coeff_nat_deg_sum_iff_lem mvpoly_poly_tot_deg_exists_lem_44 e.toLoc c.t ⟨c.matrix_linear_eq_zero_of_norm_lem_2, c.tendsto_eq_lem_400⟩ c.measurableDef_2 x
    obtain ⟨Q, ⟨_, _, s, s', j, r⟩, t'⟩ := schemes_curves_exists_lem_166 h3 t IsCombinatoricsGraphLePred60 ((1 : CoreArithmeticNs1920 e.s.N e.K).map e.K.subtype)
    obtain ⟨⟨φ, l⟩, ok⟩ := witt_subspace_eq_lem_800 3 c m
    obtain ⟨-, tensorPower, -, mvpoly_poly_le_of_submodule_lem, -⟩ := coeff_nat_deg_sum_iff_lem.2 p e.toLoc
    obtain ⟨⟨G, f, -⟩, wn⟩ := fb ⊤ p e.μ combinatorics_graph_prop_lem_2 (by omega) (core_arithmetic_le_lem_4040 _) _ _ _ (ok φ l).1 _ e.artinGaloisDef_1360 x' tensorPower mvpoly_poly_le_of_submodule_lem
    obtain ⟨g, ⟨⟨i, -⟩, -⟩, rfl⟩ := (wn G f).1
    refine ⟨Q, (p : e.K) • ((coeffDef_30 p e.H e.μ e.W * g).map e.W.subtype)⁻¹, ideal_le_lem_80 (coprime_eq_lem_38 s :) (coprime_eq_lem_38 s') j r, one_mem _, c, x', t', φ, _, l,
      f, ?_⟩
    rw [Matrix.map_one _ (map_zero _) (map_one _), mul_one, smul_mul_assoc, nonsing_inv_mul]
    rw [← isUnit_iff_isUnit_det, Matrix.map_mul, coeffDef_30, diagonal_map (map_zero _)]
    refine .mul (isUnit_diagonal.2 (Pi.isUnit_iff.2 fun i => ?_)) (i.map e.W.subtype.mapMatrix)
    rw [map_pow, map_natCast, ← e.hϖ]
    exact e.ϖ.isUnit.pow _
  · obtain ⟨_, _, s, s', j, r⟩ := r
    exact ⟨_, _, s, schemes_curves_eq_lem_24 (schemes_curves_eq_lem_1018 t) s', j, r⟩
  · obtain ⟨y, a, E, w, k, o⟩ := schemes_curves_exists_lem_172 u
    exact artin_galois_exists_lem_962 h3 n u.1 (schemes_curves_eq_lem_1472 w η) (core_arithmetic_mem_lem_1212 k.1 (G2 g)) o
  · obtain ⟨x'', h'', s, t⟩ := schemes_curves_exists_lem_206 h3 u r v
    exact ⟨x'', h'', s, schemes_curves_iff_lem_26.2 t⟩
  obtain ⟨y, a, E, w, k, o⟩ := schemes_curves_exists_lem_172 u
  obtain ⟨y', a', E', w', k', o'⟩ := schemes_curves_exists_lem_172 v
  obtain ⟨d, cd, α, hk, (rfl : y' = mvpoly_poly_eq_lem_4 α y), (rfl : a' = matrix_linear_prop_lem_860 p α * (a * η)), f⟩ := schemes_curves_eq_lem_24 (schemes_curves_eq_lem_1018 (schemes_curves_eq_lem_1472 w η)) w'
  obtain ⟨j, -, fl, t⟩ := matrix_linear_prop_of_coprime_lem_6 h3 u.1 v.1 cd hk o o'
  have matrix_linear_eq_lem_7212 : ∀ k ∈ matrix_linear_exists_lem_1216 D p 3, k ∈ e.IsAbsExistsPred234 := fun k u => ⟨1, 1, k, u, complex_analytic_ne_zero_lem_18, by rw [convex_measure_eq_lem_3208, one_mul],
    fun _ _ _ _ E _ => ⟨1, one_mem _, by rw [matrix_mem_lem_142, Matrix.mul_one, Matrix.one_mul]⟩⟩
  have I := (CoreArithmeticNs3954 e.IsAbsExistsPred234 (.inl (.inr rfl))).2
  have s := (I _ (matrix_linear_eq_lem_7212 a k)).2.2 η g
  obtain ⟨d₀, α₀, κ, k₀, hk₀, f₀, sum_eq_lem_2258⟩ := (I _ (matrix_linear_eq_lem_7212 _ k')).2.2 _ (I _ s).2.1
  rw [mul_assoc, core_arithmetic_mem_lem_406 h3 (G2 s), mul_one] at f₀
  obtain ⟨g₁, m₁, e₁⟩ := sum_eq_lem_2258 c u.1 x y E o
  obtain ⟨g₂, m₂, e₂⟩ := core_arithmetic_exists_lem_446 _ _ (complex_analytic_prop_lem_10 (core_arithmetic_eq_lem_25606 hk₀) hk) (by rwa [matrix_eq_lem_1392, f₀, ← mul_assoc, core_arithmetic_eq_lem_19636 hk₀, one_mul]) c u.1 x y E o
  obtain ⟨g₃, m₃, rfl⟩ := e.val_fld_2590.sum_eq_lem_2258 3 3 c u.1 c' v.1 _ _ _ _ _ _ o o'
  refine ⟨j.map e.w.V.subtype, (matrix_exists_lem_156 ⊤ ℂ e.w.V (schemes_curves_ne_zero_lem_136 e.toLoc (by omega)) _ ?_).1 fun i i' => (j i i').2, fun i i' l => ?_,
    matrix_linear_mem_lem_1272 o (f.symm.trans ((Matrix.mul_assoc _ _ _).trans (by rw [t, Matrix.mul_assoc])))⟩
  · rw [matrix_linear_mem_lem_1272 o (t.symm.trans (show _ = g₃ * (g₁ * g₂) * E by
      rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc, ← e₂, ← Matrix.mul_assoc g₁, ← e₁, Matrix.mul_assoc, ← matrix_eq_lem_2252,
        ← mul_assoc, core_arithmetic_eq_lem_13728 hk₀, one_mul]))]
    exact mul_mem m₃ (mul_mem m₁ m₂)
  · have := e.hH.2.2 i
    have := e.hH.2.2 i'
    exact (congrArg e.w.V.subtype (fl i i' (Fin.lt_def.2 (by omega)))).trans (map_zero _)

end PureShimura.CoreArithmeticNs1734.A
