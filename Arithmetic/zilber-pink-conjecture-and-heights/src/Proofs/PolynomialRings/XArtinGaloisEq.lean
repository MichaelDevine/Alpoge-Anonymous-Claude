import Proofs.MatrixLinear.XMatrixLinearNs776
import Proofs.CoreArithmetic.CoreArithmeticNs1734IdealExistsPred74

set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs1734.X
open Matrix PolynomialRingsNs280 K CoreArithmeticNs2402 MvPolynomial
open CoreArithmeticNs3762 (ArtinGaloisNs3002 mvpoly_poly_eq_lem_4 coeff_deg_sum_mem_lem ComplexAnalyticNs64 Over)
variable {D : PolynomialRingsNs280} {𝒞 : D.LinearRecurrenceNs6} {p : ℕ} [Fact p.Prime] {e : ConvexMeasureNs1330 D 𝒞 p} {L L' N d : ℕ} {a a' : ComplexAnalyticNs64 e.w 𝒞 e.s L}
  {b b' : ComplexAnalyticNs64 e.w 𝒞 e.s L'} {κ κ' : CoreArithmeticNs1920 D.n (PolynomialRingsNs402 p)} {A B : Type} [CommRing A] [CommRing B] {j : e.W →+* A} {x : a.R →+* A}
  {x' : a'.R →+* A} {Γ : CoreArithmeticNs1920 e.s.N A} {η : b.R →+* a.R} {η' : b'.R →+* a'.R} {g : GL (Fin e.s.N) a.R} {g' : GL (Fin e.s.N) a'.R}
  {α α' : CoreArithmeticNs1920 D.n ℚ}
theorem artin_galois_eq_lem_8756 (β : A →+* B) (f) : val e a a' (β.comp j) (β.comp x) (β.comp x') (Γ.map β) f = β (val e a a' j x x' Γ f) := by
  rw [val, val, eval₂_comp_left]
  congr 1; ext i; rcases i with i | i | i <;> rfl
theorem mvpoly_poly_eq_lem_1232 (β : A →+* B) (h : MatrixLinearNs4 e N a a' κ j x x' Γ) : MatrixLinearNs4 e N a a' κ (β.comp j) (β.comp x) (β.comp x') (Γ.map β) :=
  fun f t => by rw [artin_galois_eq_lem_8756, h f t, map_zero]
theorem polynomial_rings_prop_of_inj_lem_6 (β : A →+* B) (i : Function.Injective β) (h : MatrixLinearNs4 e N a a' κ (β.comp j) (β.comp x) (β.comp x') (Γ.map β)) :
    MatrixLinearNs4 e N a a' κ j x x' Γ := fun f t => i (by rw [← artin_galois_eq_lem_8756, h f t, map_zero])
theorem mvpoly_poly_eq_lem_1984 (β : A →+* B) (h : ArtinGaloisNs2456 e N a a' κ j x x' Γ) : ArtinGaloisNs2456 e N a a' κ (β.comp j) (β.comp x) (β.comp x') (Γ.map β) :=
  fun i f t => by simpa only [artin_galois_eq_lem_8756, map_pow, map_natCast] using map_dvd β (h i f t)
omit [Fact p.Prime] in
theorem abs_dvd_lem {β : A →+* B} (s : IsSaturated p β) (r : IsRegular (p : B)) (i : ℕ) : ∀ v, (p : B) ^ i ∣ β v → (p : A) ^ i ∣ v := by
  induction i with
  | zero => simp
  | succ i h =>
    rintro v ⟨w, t⟩
    obtain ⟨u, rfl⟩ := s v ⟨_, by rw [t, pow_succ', mul_assoc]⟩
    rw [map_mul, map_natCast, pow_succ', mul_assoc] at t
    exact pow_succ' (p : A) i ▸ mul_dvd_mul_left _ (h u ⟨w, r.left t⟩)
omit [Fact p.Prime] in
theorem ideal_eq_zero_lem_28 (P : MatrixLinearNs1720 p A) {v : A} (h : ∀ i, (p : A) ^ i ∣ v) : v = 0 := P.2.toIsHausdorff.haus v fun i => by
  rw [SModEq.zero, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, Ideal.mem_span_singleton]; exact h i
theorem polynomial_rings_eq_lem_5472 (P : MatrixLinearNs1720 p A) (h : ArtinGaloisNs2456 e N a a' κ j x x' Γ) : MatrixLinearNs4 e N a a' κ j x x' Γ := fun f t =>
  ideal_eq_zero_lem_28 P fun i => h i f fun _ _ _ _ _ _ u => t _ _ _ _ _ u ▸ dvd_zero _
theorem polynomial_rings_eq_lem_2758 (h : MatrixLinearNs4 e N a a' κ j x x' Γ) : CoreArithmeticNs3732 e.H e.μ Γ := (matrix_linear_iff_lem_1058 e.toPolynomialRingsNs1658).1 fun i i' l =>
  (eval₂_X _ _ (Sum.inr (Sum.inr (i, i')))).symm.trans (h _ fun _ _ _ _ _ ⟨k, _, _, _, o, o', t⟩ => (eval₂_X _ _ _).trans
    (Subtype.ext (matrix_linear_prop_lem_2470 e.toPolynomialRingsNs1658 (a.fr _ _ _ o).2.1 (a'.fr _ _ _ o').2.1 k.2.1 t i i' l)))
theorem polynomial_rings_exists_lem_506 (c : IsNormLePred52 L κ κ') (h : ArtinGaloisNs2456 e N a a' κ j x x' Γ) : ArtinGaloisNs2456 e N a a' κ' j x x' Γ := fun i f t =>
  h i f fun _ _ _ _ _ o u => t _ _ _ _ _ o ⟨u.1, norm_le_lem_270.2 fun q => (norm_le_lem_270.1 u.2.1 q).trans (norm_le_lem_270.1 c q), u.2.2⟩
theorem core_arithmetic_ne_zero_lem_418 (n : ¬ (p : A) ∣ 1) (h : ArtinGaloisNs2456 e N a a' κ j x x' Γ) : ∃ α, ArtinGaloisNs3002 D D (p ^ (2 * N)) α ∧ IsNormLePred52 L (matrix_linear_prop_lem_860 p α) κ :=
  by_contra fun z => n (by simpa [val] using h 1 1 fun α _ _ _ _ _ u => (z ⟨α, u.1, u.2.1⟩).elim)
theorem core_arithmetic_iff_lem_420 (l : L' * d ^ 2 ∣ L) (h : ArtinGaloisNs3002 D D d α) (h' : ArtinGaloisNs3002 D D d α') {u v : CoreArithmeticNs1920 D.n (PolynomialRingsNs402 p)} (c : IsNormLePred52 L u v) :
    IsNormLePred52 L' (matrix_linear_prop_lem_860 p α' * u * matrix_linear_prop_lem_860 p α⁻¹) (matrix_linear_prop_lem_860 p α' * v * matrix_linear_prop_lem_860 p α⁻¹) := norm_le_lem_270.2 fun q => by
  have := core_arithmetic_lt_lem_222 q h.1
  rw [← sub_mul, ← mul_sub]
  refine (((norm_eq_lem_102 h').mul ((norm_le_lem_270.1 c q).mono (ideal_dvd_lem_2 q l)) (by positivity) (by positivity)).mul (norm_eq_lem_102 (core_arithmetic_eq_lem_25606 h))
    (by positivity) (by positivity)).mono (le_of_eq ?_)
  rw [Nat.cast_mul, Nat.cast_pow, norm_mul, norm_pow]; field_simp
variable (h3 : 3 < p) (m : κ ∈ matrix_linear_exists_lem_1216 D p 3) (m' : κ' ∈ matrix_linear_exists_lem_1216 D p 3) (c : d.Coprime p) (l : L' * d ^ 2 ∣ L) (core_arithmetic_le_lem_1308 : 3 ∣ L') (h : ArtinGaloisNs3002 D D d α)
  (h' : ArtinGaloisNs3002 D D d α') (o : Over a b η g α) (o' : Over a' b' η' g' α') (t : κ' * matrix_linear_prop_lem_860 p α = matrix_linear_prop_lem_860 p α' * κ)
include h3 m m' c l core_arithmetic_le_lem_1308 h h' o o' t
theorem core_arithmetic_prop_lem_3276 {β y ξ val_fld_48 Γ} (u : CoreArithmeticNs1322 e N a a' κ β y ξ val_fld_48 Γ) :
    CoreArithmeticNs1322 e N b b' κ' (α' * β * α⁻¹) (mvpoly_poly_eq_lem_4 α y) (ξ.comp η) (val_fld_48.comp η') (g'.1.map val_fld_48 * Γ * g⁻¹.1.map ξ) := by
  obtain ⟨k, cg, E, E', w, w', u⟩ := u
  have core_arithmetic_le_lem_1308 := core_arithmetic_le_lem_1308.trans ((dvd_mul_right _ _).trans l)
  obtain ⟨F, z, s⟩ := matrix_linear_exists_lem_206 h3 core_arithmetic_le_lem_1308 o w
  obtain ⟨F', z', s'⟩ := matrix_linear_exists_lem_206 h3 core_arithmetic_le_lem_1308 o' w'
  have t1 : matrix_linear_prop_lem_860 p α' * κ * matrix_linear_prop_lem_860 p α⁻¹ = κ' := by rw [← t, mul_assoc, core_arithmetic_eq_lem_19198 h, mul_one]
  have c1 := core_arithmetic_iff_lem_420 l h h' cg
  have c2 := core_arithmetic_iff_lem_420 l h' h (norm_le_lem_270.2 fun q => core_arithmetic_prop_lem_1190 (norm_le_lem_270.1 cg q) (norm_nonneg _) (core_arithmetic_eq_lem_19636 k) (core_arithmetic_mem_lem_406 h3 m.1)
    ((norm_eq_lem_102 (core_arithmetic_eq_lem_25606 k)).mono (by rw [Nat.cast_pow, norm_pow, polynomial_rings_exists_of_coeff_lem_6 combinatorics_graph_prop_lem_2, one_pow, inv_one])) (core_arithmetic_iff_lem_468.1 m.2.2 q))
  have t2 : matrix_linear_prop_lem_860 p α * κ⁻¹ * matrix_linear_prop_lem_860 p α'⁻¹ = κ'⁻¹ := by
    rw [← t1, Matrix.mul_inv_rev, Matrix.mul_inv_rev, norm_lt_lem_98 h', inv_eq_left_inv (core_arithmetic_eq_lem_19198 h), mul_assoc]
  rw [t1, ← matrix_eq_lem_1392, ← matrix_eq_lem_1392] at c1
  rw [t2, ← matrix_eq_lem_1392, ← matrix_eq_lem_1392] at c2
  refine ⟨polynomial_rings_exists_of_coprime_lem (mul_right_comm d _ d ▸ complex_analytic_prop_lem_10 (complex_analytic_prop_lem_10 h' k) (core_arithmetic_eq_lem_25606 h)) (c.mul_left c)
    (fun q => (norm_le_lem_270.1 c1 q).core_arithmetic_eq_lem_12460 (norm_le_lem_1184 q _) (core_arithmetic_mem_lem_518 m')) fun q => ?_, c1, F, F', z, ?_, ?_⟩
  · rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, inv_eq_left_inv (core_arithmetic_eq_lem_13728 h), ← mul_assoc]
    exact (norm_le_lem_270.1 c2 q).core_arithmetic_eq_lem_12460 (norm_le_lem_1184 q _) (core_arithmetic_iff_lem_468.1 m'.2.2 q)
  · rwa [core_arithmetic_eq_lem_9512, matrix_linear_lt_lem_48 h, core_arithmetic_eq_lem_9512]
  · refine matrix_eq_lem_1650 h ?_
    rw [Matrix.mul_assoc _ F, s, ← Matrix.mul_assoc _ _ E, ← Matrix.map_mul, mul_assoc (_ * Γ), matrix_linear_eq_lem_2140, mul_one, Matrix.map_mul,
      Matrix.mul_assoc _ _ E, ← u, Matrix.mul_smul, ← Matrix.mul_assoc _ E', ← s', Matrix.smul_mul, Matrix.mul_assoc F',
      Matrix.mul_assoc F', ← matrix_eq_lem_2252, ← matrix_eq_lem_2252, mul_assoc _ α⁻¹, core_arithmetic_eq_lem_21856 h, mul_one]
theorem core_arithmetic_prop_of_abs_lem_38 (u : ArtinGaloisNs2456 e N a a' κ j x x' Γ) : ArtinGaloisNs2456 e N b b' κ' j (x.comp η) (x'.comp η') (g'.1.map x' * Γ * g⁻¹.1.map x) := by
  intro i f z
  let G : b.R ⊕ b'.R ⊕ Fin e.s.N × Fin e.s.N → MatrixLinearNs100 e a a' := Sum.elim (fun r => X (.inl (η r))) (Sum.elim
    (fun r => X (.inr (.inl (η' r)))) fun i => (g'.1.map (fun r => X (.inr (.inl r))) * (of fun i i' => X (.inr (.inr (i, i')))) *
      g⁻¹.1.map (fun r => X (.inl r)) : CoreArithmeticNs1920 e.s.N (MatrixLinearNs100 e a a')) i.1 i.2)
  have k : ∀ (A : Type) [CommRing A] (j : e.W →+* A) x x' Γ, val e a a' j x x' Γ (bind₁ G f) =
      val e b b' j (x.comp η) (x'.comp η') (g'.1.map x' * Γ * g⁻¹.1.map x) f := fun A _ j x x' Γ => by
    refine (eval₂Hom_bind₁ j _ G f).trans (congrArg (eval₂ j · f) (funext fun i => ?_))
    rcases i with i | i | i <;> simp [G, mul_apply, -coe_units_inv]
  rw [← k]
  refine u i _ fun β y ξ val_fld_48 Γ' ⟨d', γ, γ', τ, w, r1, r2, matrix_linear_le_lem_238, matrix_linear_le_lem_1950, val_fld_864, prop_fld_2136, prop_fld_1418, prop_fld_2338, h_step_hyp_53632⟩ v => (z _ _ _ _ _
    ⟨_, _, _, τ, w, c.mul_left r1, complex_analytic_prop_lem_10 h r2, complex_analytic_prop_lem_10 h' matrix_linear_le_lem_238, by rw [matrix_linear_le_lem_1950, core_arithmetic_eq_lem_9512], val_fld_864, prop_fld_2136, prop_fld_1418, prop_fld_2338, ?_⟩
    (core_arithmetic_prop_lem_3276 h3 m m' c l core_arithmetic_le_lem_1308 h h' o o' t v)).trans (k _ e.ι ξ val_fld_48 Γ').symm.dvd
  rw [mul_assoc, ← mul_assoc α⁻¹, core_arithmetic_eq_lem_21856 h, one_mul, mul_assoc, h_step_hyp_53632, mul_assoc]
omit h3 m m' c l core_arithmetic_le_lem_1308 h h' o o' t
theorem matrix_linear_eq_lem_6374 : IsInjMemPred2 := ideal_lt_lem_4.mono fun _ h3 _ _ _ _ _ _ _ _ _ _ _ _ _ => ⟨fun _ _ β => ⟨mvpoly_poly_eq_lem_1232 β, polynomial_rings_prop_of_inj_lem_6 β, fun s r h i f t =>
  abs_dvd_lem s r i _ (artin_galois_eq_lem_8756 β f ▸ h i f t)⟩, fun h => ⟨fun _ _ β => mvpoly_poly_eq_lem_1984 β h, fun P => ⟨polynomial_rings_eq_lem_5472 P h, polynomial_rings_eq_lem_2758 (polynomial_rings_eq_lem_5472 P h)⟩,
    fun _ c => polynomial_rings_exists_lem_506 c h, fun _ _ _ _ _ _ _ _ _ _ _ _ _ m' c l core_arithmetic_le_lem_1308 m k k' o o' t => core_arithmetic_prop_of_abs_lem_38 h3 m m' c l core_arithmetic_le_lem_1308 k k' o o' t h⟩⟩

end PureShimura.CoreArithmeticNs1734.X
