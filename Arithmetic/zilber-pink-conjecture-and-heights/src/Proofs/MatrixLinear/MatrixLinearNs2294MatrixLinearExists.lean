import Proofs.MatrixLinear.MatrixLinearNs2294MatrixLinearNs1644
import Proofs.MatrixLinear.ArtinGaloisNs3056Sum

set_option autoImplicit false
noncomputable section
namespace PureShimura.ArtinGaloisNs1838.MatrixLinearNs2294
open Matrix PureShimura.L PureShimura.LT.A CoreArithmeticNs3762.ArtinGaloisNs3056 Complex Submodule
open Top (CoreArithmeticNs228)
variable {D : PolynomialRingsNs280} {E : Top.CoreArithmeticNs2402} {p : CoreArithmeticNs228 D E} (a : p.CoreArithmeticNs186) (j : Fin p.m)
include a

theorem matrix_linear_exists_lem_110 (σ l) : ∃ ρ, (p.P j).μ ρ = (p.P j).μ σ - p.A j *ᵥ Pi.single l ((p.P j).μ σ l) :=
  a j σ _ ⟨_, .s 0 l .z, by simp⟩
theorem matrix_linear_exists_lem_1004 (l) : ∃ σ, (p.P j).μ σ l ≠ 0 := by
  obtain ⟨-, IsMatrixSumEqPred2, -, σ, h⟩ := p.core_arithmetic_eq_lem_18274 j
  refine Set.eq_univ_iff_forall.1 ((p.P j).matrix_linear_le_lem_378.1.con {l | ∃ σ, (p.P j).μ σ l ≠ 0} ((Function.ne_iff.1 h).imp fun _ u => ⟨σ, u⟩) ?_) l
  rintro i ⟨σ, u⟩ k d
  obtain ⟨ρ, e⟩ := matrix_linear_exists_lem_110 a j σ i
  by_contra! z
  simp only [Set.mem_setOf_eq, not_exists, not_not] at z
  simpa [z, u, d, show p.A j k i = p.A j i k from congrFun₂ IsMatrixSumEqPred2 i k] using congrFun e k
theorem matrix_linear_exists_lem_894 {v} (h : v ≠ 0) : ∃ σ, v ⬝ᵥ (p.P j).μ σ ≠ 0 := by
  by_contra! z
  obtain ⟨l, u⟩ := matrix_linear_exists_lem_1254 (p.P j) h
  obtain ⟨σ, w⟩ := matrix_linear_exists_lem_1004 a j l
  obtain ⟨ρ, e⟩ := matrix_linear_exists_lem_110 a j σ l
  have := z ρ
  rw [e, dotProduct_sub, z, dotProduct_mulVec, dotProduct_single, zero_sub, neg_eq_zero, mul_eq_zero] at this
  exact this.elim (Int.cast_ne_zero.1 u) w
theorem matrix_linear_mem_lem_1748 {x} (h : ∀ σ, B D.L (S σ (mvpoly_poly_eq_lem_10 D.y₀)) x = 0) : x ∈ T p := (coeff_iff_lem_50 p).2 fun j τ i => by
  obtain ⟨q, R⟩ := combinatorics_graph_eq_zero_of_mvpoly_poly_lem D.mem (abs_mem_lem_150 p j)
  have t := det_eq_lem_342 (p.P j)
  obtain ⟨c, e⟩ := R.line _ _ (B D.L (S τ.symm x) ((p.P j).e i)) (by simp) (matrix_linear_exists_lem_1226 _ i) (t.e0 i) ⟨abs_mem_lem_150 p j _ _ (submodule_mem_lem_332 i), fun l => by
    obtain ⟨σ, w⟩ := matrix_linear_exists_lem_1004 a j l
    obtain ⟨ρ, e⟩ := matrix_linear_exists_lem_110 a j σ l
    replace e : ∀ i, ((p.P j).μ ρ i : ℂ) = (p.P j).μ σ i - p.A j i l * (p.P j).μ σ l := fun i => by
      rw [e, Pi.sub_apply, mulVec, dotProduct_single, Int.cast_sub, Int.cast_mul]
    have y : ∀ (σ : LinearRecurrenceNs94) v (m : ℤ), B D.L (mvpoly_poly_eq_lem_10 D.y₀) (S σ v) = (I * m) • S σ v → B D.L (S σ.symm (-I • mvpoly_poly_eq_lem_10 D.y₀)) v = (m : ℂ) • v :=
      fun σ v m u => by
        rw [← artin_galois_eq_lem_2466 σ v, ← matrix_eq_lem_1498, map_smul, LinearMap.smul_apply, u, smul_smul, artin_galois_eq_lem_8172, neg_mul, ← mul_assoc, I_mul_I]; simp
    have ye := fun σ i => y σ _ _ (matrix_linear_eq_lem_5466 (p.P j) σ i)
    have core_arithmetic_prop_lem_288 := fun σ i => y σ _ (-(p.P j).μ σ i) ((artin_galois_eq_lem_6832 (p.P j) p.cm σ i).trans (by simp))
    have k : ∀ v ∈ W (p.P j), B D.L (S σ.symm (-I • mvpoly_poly_eq_lem_10 D.y₀) - S ρ.symm (-I • mvpoly_poly_eq_lem_10 D.y₀) - ((p.P j).μ σ l : ℂ) • polynomial_rings_prop_lem_12 (p.P j) l) v = 0 :=
      submodule_iff_lem_90.1 (matrix_linear_exists_lem_546 matrix_linear_iff_lem_1272 fun i => by
        simp only [mem_bot, map_sub, map_smul (B D.L), LinearMap.sub_apply, LinearMap.smul_apply, ye, core_arithmetic_prop_lem_288, t.he, t.coreArithmeticDef_20, smul_smul, ← sub_smul,
          Int.cast_neg, e]
        exact ⟨smul_eq_zero_of_left (by ring) _, smul_eq_zero_of_left (by ring) _⟩)
    have z : ∀ σ : LinearRecurrenceNs94, B D.L (S σ (-I • mvpoly_poly_eq_lem_10 D.y₀)) (S τ.symm x) = 0 := fun σ => by
      rw [matrix_linear_exists_lem_1152, artin_galois_eq_lem_6302, artin_galois_eq_lem_8172, map_smul, LinearMap.smul_apply, h, smul_zero, map_zero]
    have linear_recurrence_eq_lem_486 := k _ (abs_mem_lem_150 p j (S τ.symm x) _ (submodule_mem_lem_332 i))
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, IsDerivExistsPred14 (S _ (-I • mvpoly_poly_eq_lem_10 D.y₀)), z, ye, map_zero, LinearMap.zero_apply,
      zero_add, ← sub_smul, sub_eq_zero, e] at linear_recurrence_eq_lem_486
    rw [sub_sub_cancel, mul_comm, mul_smul] at linear_recurrence_eq_lem_486
    rw [single_one_vecMul]
    exact smul_right_injective _ (Int.cast_ne_zero.2 w : ((p.P j).μ σ l : ℂ) ≠ 0) linear_recurrence_eq_lem_486.symm⟩
  exact ⟨τ c, by rw [← artin_galois_eq_lem_8172, e, matrix_eq_lem_1498, artin_galois_eq_lem_2548]⟩
omit a
variable {𝔱 : MatrixLinearNs1520 D.n} {l : ℕ} {H : PolynomialRingsNs1684.ArtinGaloisNs1828 D.n l} {P : CoreArithmeticNs1920 D.n ℂ} (m : MatrixLinearNs1644 D 𝔱 H P) {o : Fin D.n}
include m
theorem MatrixLinearNs1644.core_arithmetic_le_lem_4728 (z) : P *ᵥ P⁻¹ *ᵥ z = z := by rw [mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det P).1 m.un), one_mulVec]
theorem MatrixLinearNs1644.mvpolyPolyAbsDef_78 {x y} (h : P *ᵥ x = P *ᵥ y) : x = y := mulVec_injective_iff_isUnit.2 m.un h
theorem MatrixLinearNs1644.polynomialRingsDef_2 (x y) : P *ᵥ B H.L x y = B D.L (P *ᵥ x) (P *ᵥ y) := by rw [artin_galois_eq_lem_5694, artin_galois_eq_lem_5694, mulVec_mulVec, m.hm, ← mulVec_mulVec]
theorem MatrixLinearNs1644.polynomial_rings_ne_zero_lem_12 (i) : P *ᵥ artin_galois_le_lem_2990 i ≠ 0 := fun u => matrix_linear_ne_zero_lem_258 (m.mvpolyPolyAbsDef_78 (u.trans (mulVec_zero P).symm))
theorem MatrixLinearNs1644.matrix_linear_ne_zero_lem_582 (artin_galois_eq_lem_252 : H.wt o ≠ 0) (σ) : ∃ i, ∃ c : ℂ, c ≠ 0 ∧ S σ (P *ᵥ artin_galois_le_lem_2990 o) = c • P *ᵥ artin_galois_le_lem_2990 i := by
  have u : P *ᵥ (P⁻¹ * P.map σ) *ᵥ artin_galois_le_lem_2990 o = S σ (P *ᵥ artin_galois_le_lem_2990 o) := by
    rw [← mulVec_mulVec, m.core_arithmetic_le_lem_4728, artin_galois_eq_of_matrix_lem_80, show S σ (artin_galois_le_lem_2990 o) = artin_galois_le_lem_2990 o from funext fun i => show σ (artin_galois_le_lem_2990 o i) = _ by simp [Pi.single_apply, apply_ite σ]]
  obtain ⟨i, v⟩ : ∃ i, (P⁻¹ * P.map σ) i o ≠ 0 := by
    by_contra! z
    rw [mulVec_single_one, show col _ o = 0 from funext z, mulVec_zero] at u
    exact artin_galois_exists_lem_728 (m.polynomial_rings_ne_zero_lem_12 o) u.symm
  exact ⟨i, _, v, by rw [← u, (m.sj σ).suppSumDef v ((m.sj σ).matrix_linear_ne_zero_lem_306 v artin_galois_eq_lem_252), mulVec_smul]⟩
include a
theorem matrix_linear_mem_lem_1670 {h} (u : h ∈ IsMatrixLinearExistsPred476 H) : P *ᵥ h ∈ T p := matrix_linear_mem_lem_1748 a fun σ => by
  have : S σ (mvpoly_poly_eq_lem_10 D.y₀) ∈ core_arithmetic_le_lem 𝔱 := submodule_le_lem_38 (V := (core_arithmetic_le_lem 𝔱).comap (S σ)).2 (fun v w => show S σ (LT.A.coeff_deg_sum_mem_lem v) ∈ core_arithmetic_le_lem 𝔱 by
    rw [show S σ (LT.A.coeff_deg_sum_mem_lem v) = LT.A.coeff_deg_sum_mem_lem v from funext fun i => map_ratCast σ _]; exact matrix_linear_iff_lem_1016.2 w) (artin_galois_iff_lem_40.2 m.matrix_linear_mem_of_mvpoly_poly_lem_134.1.2.2)
  rw [← m.core_arithmetic_le_lem_4728 (S σ _)] at this ⊢
  rw [← m.polynomialRingsDef_2, matrix_linear_eq_zero_lem_94 m.σ ((m.matrix_linear_le_lem_378 _).1 this) u, mulVec_zero]
theorem sum_exists_lem_222 {t} (u : t ∈ T p) : P⁻¹ *ᵥ t ∈ IsMatrixLinearExistsPred476 H :=
  matrix_linear_mem_lem_1746 m.σ fun h v => m.mvpolyPolyAbsDef_78 (by rw [m.polynomialRingsDef_2, m.core_arithmetic_le_lem_4728, matrix_linear_eq_zero_lem_168 (matrix_linear_mem_lem_1670 a m v) u, mulVec_zero])
theorem sum_eq_lem_1928 (τ : LinearRecurrenceNs94) {h} (u : h ∈ IsMatrixLinearExistsPred476 H) : ∃ c : _ → ℂ, ∀ w x, CoreArithmeticNs3762.ArtinGaloisNs3056.MatrixLinearNs2518 (p.P j) w x →
    B D.L (P *ᵥ h) (S τ x) = τ (∑ k, w k * c k) • S τ x :=
  (sum_ne_zero_lem_52 (matrix_linear_eq_lem_7200 p τ.symm _ (matrix_linear_mem_lem_1670 a m u)) j).imp fun c e w x v => by rw [matrix_linear_exists_lem_1152, e w x v, artin_galois_eq_lem_8172]
theorem complex_analytic_eq_of_exp_lem (artin_galois_eq_lem_252 : H.wt o ≠ 0) : ∃ j τ w x, w ≠ 0 ∧ CoreArithmeticNs3762.ArtinGaloisNs3056.MatrixLinearNs2518 (p.P j) w x ∧ P *ᵥ artin_galois_le_lem_2990 o = S τ x := by
  by_contra! z
  obtain ⟨V, hV⟩ : ∃ V : Submodule ℂ (IsPolynomialRingsEqPred490 D.n ℂ), ∀ y, y ∈ V ↔ (P⁻¹ *ᵥ y) o = 0 :=
    ⟨LinearMap.ker ((LinearMap.proj o).comp P⁻¹.mulVecLin), fun _ => Iff.rfl⟩
  have := (hV _).1 (all p (fun j τ y u => span_le (p := comap (S τ) V).2 (by
    rintro y (⟨i, rfl⟩ | ⟨-, w, polynomial_rings_lt_lem_158, -, v⟩)
    · exact (hV _).2 (sum_exists_lem_222 a m (matrix_linear_eq_lem_7200 p τ _ (matrix_linear_mem_lem_1788 p j i)) o artin_galois_eq_lem_252)
    refine (hV (S τ y)).2 (by_contra fun d => ?_)
    obtain ⟨c, e⟩ := mem_span_singleton.1 (matrix_linear_mem_of_submodule_lem_70 m.σ (W := ℂ ∙ P⁻¹ *ᵥ S τ y) (fun h u _ s => by
      obtain ⟨c, rfl⟩ := mem_span_singleton.1 s
      obtain ⟨b, e⟩ := sum_eq_lem_1928 a j m τ u
      exact mem_span_singleton.2 ⟨c * τ (∑ k, w k * b k), m.mvpolyPolyAbsDef_78 (by
        rw [m.polynomialRingsDef_2, mulVec_smul, mulVec_smul, m.core_arithmetic_le_lem_4728, map_smul, e w _ v, smul_smul])⟩) (mem_span_singleton_self _) d artin_galois_eq_lem_252)
    exact z j τ w (τ.symm c • y) polynomial_rings_lt_lem_158 ⟨smul_mem _ _ v.1, fun i => by rw [map_smul, v.2, smul_comm]⟩ (by
      rw [← e, mulVec_smul, m.core_arithmetic_le_lem_4728, artin_galois_eq_lem_8172, τ.apply_symm_apply])) ((combinatorics_graph_eq_zero_of_mvpoly_poly_lem D.mem (abs_mem_lem_150 p j)).choose_spec.span u)) (P *ᵥ artin_galois_le_lem_2990 o))
  rw [m.mvpolyPolyAbsDef_78 (m.core_arithmetic_le_lem_4728 _)] at this
  simp at this
theorem convex_measure_ne_lem_58 {τ w x y i} {c : ℂ} (core_arithmetic_eq_lem_9530 : CoreArithmeticNs3762.ArtinGaloisNs3056.MatrixLinearNs2518 (p.P j) w x) (wittSubspaceDef_1018 : CoreArithmeticNs3762.ArtinGaloisNs3056.MatrixLinearNs2518 (p.P j) (-w) y) (e : P *ᵥ artin_galois_le_lem_2990 o = S τ x) (v : c ≠ 0)
    (u : S τ y = c • P *ᵥ artin_galois_le_lem_2990 i) : H.wt o + H.wt i = 0 := funext fun r => Int.cast_injective (α := ℂ) (by
  obtain ⟨h, h1, h2⟩ := matrix_linear_exists_lem_16 m.σ (Pi.single r 1)
  obtain ⟨c, b⟩ := sum_eq_lem_1928 a j m τ h1
  have mvpoly_poly_eq_lem_1986 := b _ _ core_arithmetic_eq_lem_9530
  have polynomial_rings_eq_lem_4406 := b _ _ wittSubspaceDef_1018
  rw [← e, ← m.polynomialRingsDef_2, matrix_eq_lem_1394 h1, mulVec_smul, h2] at mvpoly_poly_eq_lem_1986
  rw [u, map_smul, ← m.polynomialRingsDef_2, matrix_eq_lem_1394 h1, mulVec_smul, h2, smul_comm] at polynomial_rings_eq_lem_4406
  replace mvpoly_poly_eq_lem_1986 := smul_left_injective ℂ (m.polynomial_rings_ne_zero_lem_12 o) mvpoly_poly_eq_lem_1986
  replace polynomial_rings_eq_lem_4406 := smul_left_injective ℂ (smul_ne_zero v (m.polynomial_rings_ne_zero_lem_12 i)) polynomial_rings_eq_lem_4406
  simp only [dotProduct_single, mul_one, Pi.neg_apply, Int.cast_neg, neg_mul, Finset.sum_neg_distrib, map_neg] at mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406
  rw [Pi.add_apply, Int.cast_add, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, add_neg_cancel, Pi.zero_apply, Int.cast_zero])
omit a m

theorem IsCoreArithmeticExistsPred526 : IsValExistsPred30 := fun D 𝔱 l H P ⟨E, p, a⟩ m o artin_galois_eq_lem_252 => by
  obtain ⟨j, τ, w, x, polynomial_rings_lt_lem_158, core_arithmetic_eq_lem_9530, e⟩ := complex_analytic_eq_of_exp_lem a m artin_galois_eq_lem_252
  have x0 : x ≠ 0 := fun u => m.polynomial_rings_ne_zero_lem_12 o (by rw [e, u, map_zero])
  obtain ⟨ρ, d⟩ := matrix_linear_exists_lem_894 a j polynomial_rings_lt_lem_158
  refine ⟨⟨τ.symm.trans ρ, ?_⟩, (W (p.P j)).comap (S τ.symm), fun y z u => ?_, ?_, fun σ => ?_⟩
  · rw [e, ← artin_galois_eq_lem_6302, artin_galois_eq_lem_2466, core_arithmetic_eq_lem_9530.matrix_linear_eq_lem_5466 p.cm]
    exact smul_ne_zero (mul_ne_zero I_ne_zero (Int.cast_ne_zero.2 d)) (artin_galois_exists_lem_728 x0)
  · rw [mem_comap, matrix_eq_lem_1498]
    exact abs_mem_lem_150 p j _ _ u
  · rw [mem_comap, e, artin_galois_eq_lem_2466]
    exact core_arithmetic_eq_lem_9530.1
  obtain ⟨χ, s⟩ : ∃ χ, S σ (P *ᵥ artin_galois_le_lem_2990 o) = S τ (S χ x) := ⟨(τ.trans σ).trans τ.symm, by rw [e, ← artin_galois_eq_lem_6302 τ.symm, artin_galois_eq_lem_2548, artin_galois_eq_lem_6302]⟩
  by_cases q : CoreArithmeticNs226 E χ (.refl ℂ)
  swap
  · refine .inr fun z u => ?_
    have := (det_eq_lem_342 (p.P j)).polynomialRingsDef_124 (p.core_arithmetic_eq_lem_18274 j).1 q core_arithmetic_eq_lem_9530.1 (mem_comap.1 u)
    rw [s, ← artin_galois_eq_lem_2548 τ z, ← matrix_eq_lem_1498]
    exact (congrArg (S τ) this).trans (map_zero _)
  refine .inl ((matrix_linear_eq_lem_6740 (P := p.P j) p.cm q).elim (fun k => ?_) fun k => ?_)
  · obtain ⟨c, u⟩ := (combinatorics_graph_eq_zero_of_mvpoly_poly_lem D.mem (abs_mem_lem_150 p j)).choose_spec.line w x _ polynomial_rings_lt_lem_158 core_arithmetic_eq_lem_9530 x0 (k w x core_arithmetic_eq_lem_9530)
    exact ⟨o, τ c, .inl rfl, by rw [s, ← u, artin_galois_eq_lem_8172, e]⟩
  obtain ⟨i, c, v, u⟩ := m.matrix_linear_ne_zero_lem_582 artin_galois_eq_lem_252 σ
  exact ⟨i, c, .inr (convex_measure_ne_lem_58 a j m core_arithmetic_eq_lem_9530 (k w x core_arithmetic_eq_lem_9530) e v (s.symm.trans u)), u⟩

end PureShimura.ArtinGaloisNs1838.MatrixLinearNs2294
