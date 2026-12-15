import Proofs.CoreArithmetic.TensorLiouvilleNs180ArtinGalois132
import Proofs.ArtinGalois.TensorLiouvilleNs180ArtinGaloisNe

set_option autoImplicit false
noncomputable section
namespace PureShimura.TensorLiouvilleNs180
open Matrix Finset PolynomialRingsNs280 PureShimura.L Complex Polynomial
open CoreArithmeticNs3762 (Frame ComplexAnalyticNs64 Over ArtinGaloisNs3002 mvpoly_poly_eq_lem_4 coeff_deg_sum_mem_lem)
open CoreArithmeticNs1734 (ConvexMeasureNs1330 MatrixLinearNs1196 ArtinGaloisNs1316)

variable {D : PolynomialRingsNs280} {C : D.LinearRecurrenceNs6} {p : ℕ} [Fact p.Prime] {e : ConvexMeasureNs1330 D C p} {d d' : ℕ} {x : IsPolynomialRingsEqPred490 D.n ℝ} {δ α β : CoreArithmeticNs1920 D.n ℚ} {γ : matrixLinearDef_768 D.n}
theorem matrix_eq_lem_2252 (α β : CoreArithmeticNs1920 D.n ℚ) : coeff_deg_sum_mem_lem (α * β) = coeff_deg_sum_mem_lem α * coeff_deg_sum_mem_lem β := Matrix.map_mul (f := Rat.castHom ℂ)
theorem core_arithmetic_eq_lem_9512 (α β : CoreArithmeticNs1920 D.n ℚ) : mvpoly_poly_eq_lem_4 (D' := D) (α * β) x = mvpoly_poly_eq_lem_4 (D' := D) α (mvpoly_poly_eq_lem_4 (D' := D) β x) :=
  (congrArg (· *ᵥ x) (matrix_eq_lem_2850 α β)).trans (mulVec_mulVec x _ _).symm
theorem core_arithmetic_eq_lem_4192 : mvpoly_poly_eq_lem_4 (D' := D) (submoduleDef_162 γ) x = arithmeticAction γ x := congrFun (WittSubspaceNs26.matrix_linear_eq_lem_8040 γ) x
theorem complex_analytic_prop_lem_10 (h : ArtinGaloisNs3002 D D d α) (h' : ArtinGaloisNs3002 D D d' β) : ArtinGaloisNs3002 D D (d * d') (α * β) := by
  obtain ⟨a, b, α', c, l, r, i⟩ := h
  obtain ⟨a', b', β', c', l', r', i'⟩ := h'
  have m : ∀ {α β}, D.Hom D α → D.Hom D β → D.Hom D (α * β) := fun {α β} h h' =>
    ⟨MatrixLinearNs2814.mul h.1 h'.1, fun y k => (congrArg (· ∈ D.X) (core_arithmetic_eq_lem_9512 α β)).mpr (h.2 _ (h'.2 y k))⟩
  have n : ∀ {d d' : ℕ} {α β : CoreArithmeticNs1920 D.n ℚ}, (∀ i j, (d * α i j).den = 1) → (∀ i j, (d' * β i j).den = 1) → ∀ i j,
      ((d * d' : ℕ) * (α * β) i j).den = 1 := fun {d d' α β} h h' i j => by
    rw [show (d * d' : ℕ) * (α * β) i j = (∑ k, (d * α i k).num * (d' * β k j).num : ℤ) by
      simp only [Int.cast_sum, Int.cast_mul, Rat.coe_int_num_of_den_eq_one (h _ _), Rat.coe_int_num_of_den_eq_one (h' _ _),
        mul_apply, mul_sum, Nat.cast_mul, mul_mul_mul_comm (d : ℚ) d'], Rat.den_intCast]
  exact ⟨mul_pos a a', m b b', β' * α', m c' c, by rw [mul_assoc, ← mul_assoc α', l, one_mul, l'],
    by rw [mul_assoc, ← mul_assoc β, r', one_mul, r], fun j k => ⟨n (fun j k => (i j k).1) (fun j k => (i' j k).1) j k,
      mul_comm d' d ▸ n (fun j k => (i' k j).2) (fun j k => (i k j).2) k j⟩⟩
theorem matrix_linear_mem_lem_924 (lv : F.CanonicalHeights) (h : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3) : ArtinGaloisNs3002 D D 1 (submoduleDef_162 γ) :=
  have k : ∀ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, D.Hom D (submoduleDef_162 γ) := fun γ h => ((lv D 3).2 γ (((lv D 3).1 γ).1 h).1).2.2
  ⟨one_pos, k γ h, submoduleDef_162 γ⁻¹, k _ (inv_mem h), (matrix_linear_eq_lem_8980 γ).2, (matrix_linear_eq_lem_8980 γ).1, fun i j => by simp [submoduleDef_162]⟩
theorem core_arithmetic_eq_of_coprime_lem_6 (c : d.Coprime p) (h : ∀ i j, (d * α i j).den = 1) : MatrixLinearNs2282 e.v (coeff_deg_sum_mem_lem α) := fun i j => by
  have := Top.ArtinGaloisNs3056.abelian_heights_eq_zero_lem_6 e.v.sum_le_lem_288 (d * α i j).num
  rwa [← Rat.cast_intCast, Rat.coe_int_num_of_den_eq_one (h i j), Rat.cast_mul, Rat.cast_natCast, map_mul, ← Int.cast_natCast,
    Top.ArtinGaloisNs3056.tensor_liouville_prop_lem_2 e.v.sum_le_lem_288 e.v.hp.1 (val_le_of_mvpoly_poly_lem _) (Int.natCast_dvd_natCast.not.2 (e.v.hp.1.coprime_iff_not_dvd.1 c.symm)), one_mul] at this
theorem mvpoly_poly_exists_lem_210 (A : CoreArithmeticNs1920 D.n ℤ) : MatrixLinearNs2282 e.v (coeff_deg_sum_mem_lem (CoreArithmeticNs3762.matrixMatrixDef_106 A)) := core_arithmetic_eq_of_coprime_lem_6 p.coprime_one_left fun i j => by simp
theorem core_arithmetic_eq_lem_15204 {N : ℕ} {w : Fin N → Fin 3} {j : Fin 3} {κ : Type} [Fintype κ] [DecidableEq κ] (q : κ ≃ {a // w a = j})
    {k : CoreArithmeticNs1920 N ℂ} (h : FilteredRingGrading w k) (f : ℂ[X]) : FilteredRingGrading w (aeval k f) ∧ core_arithmetic_eq_lem_17920 q (aeval k f) = aeval (core_arithmetic_eq_lem_17920 q k) f := by
  induction f using Polynomial.induction_on with
  | C a =>
    simp only [aeval_C, Algebra.algebraMap_eq_smul_one]
    exact ⟨fun i j l => smul_eq_zero_of_right a (one_apply_ne fun z => l.ne (by rw [z])), matrix_eq_lem_250 (R := ℂ) q ▸ rfl⟩
  | add f g a b =>
    rw [map_add, map_add, ← a.2, ← b.2]
    exact ⟨fun i j l => (congrArg₂ (· + ·) (a.1 i j l) (b.1 i j l)).trans (add_zero _), rfl⟩
  | monomial n a ih =>
    rw [pow_succ, ← mul_assoc, map_mul _ _ Polynomial.X, map_mul _ _ Polynomial.X, aeval_X, aeval_X, ← ih.2]
    exact ⟨ih.1.mul h, sum_mem_lem_1478 q ih.1 h⟩

variable (H : PolynomialRingsNs2228 e) {c : ComplexAnalyticNs64 e.w C e.s 3} (polynomial_rings_eq_of_matrix_lem_166 : c ∈ e.𝒜 3) {E : ArtinGaloisNs1316 e}
include H polynomial_rings_eq_of_matrix_lem_166
theorem polynomial_rings_exists_of_ideal_lem_2 (artinGaloisDef_260 : IsDetSeparableNormNeZeroPred2) (R : MatrixLinearNs2330 e x δ) {ξ : c.R →+* e.w.V} (o : c.ArtinGaloisNs2186 ξ x E) :
    ∃ val_fld_48 G, e.ι.comp val_fld_48 = ξ ∧ MatrixLinearNs1196 e c e.artinGaloisDef_1360 val_fld_48 G ∧ FilteredRingGrading e.s.w (G.map (artinGaloisDef_132 e e.ι)) := by
  classical
  obtain ⟨-, ⟨d, cd, hk⟩, fx, wt, hw, hr⟩ := R
  obtain ⟨M, a, matrix_eq_lem_2602, z, η, η', K, k, s, s', r, r', g, eq⟩ := IsCoreArithmeticEqPred2 H polynomial_rings_eq_of_matrix_lem_166 polynomial_rings_eq_of_matrix_lem_166 cd hk o ((congrArg (c.ArtinGaloisNs2186 ξ · E) fx).mpr o)
  have F := (c.fr _ _ _ o).2.1
  have matrixLinearDef_1292 := convexMeasureDef_422 F (core_arithmetic_mem_lem_150 o) (e.hH.2.1 ▸ e.hH.1.matrix_linear_mem_lem_2370)
  have sp := (artinGaloisDef_260 D x (core_arithmetic_mem_lem_150 o) δ hk.2.1.1 (det_ne_zero_of_left_inverse hk.2.2.choose_spec.2.1) fx).2.1
  have linear_recurrence_eq_lem_96 : aeval (coeff_deg_sum_mem_lem δ) ((minpoly ℚ δ).map (algebraMap ℚ ℂ)) = 0 := (aeval_map_algebraMap ℂ _ _).trans
    ((aeval_algHom_apply (Algebra.ofId ℚ ℂ).mapMatrix δ _).trans (by rw [minpoly.aeval, map_zero]))
  have artin_galois_iff_lem_86 : ∀ b, ((minpoly ℚ δ).map (algebraMap ℚ ℂ)).eval b = 0 → b ∈ IsMvpolyPolyCoeffNeZeroPred δ := fun b h =>
    mem_rootSet.2 ⟨sp.ne_zero, (eval_map_algebraMap _ b).symm.trans h⟩
  obtain ⟨P, ev, h_step_hyp_10978⟩ : ∃ P : ℂ[X], (∀ b ∈ IsMvpolyPolyCoeffNeZeroPred δ, P.eval b = wt b) ∧ P.map (sumDef_8 e) = P := by
    let S := (rootSet_finite (minpoly ℚ δ) ℂ).toFinset
    have ev : ∀ b ∈ S, (Lagrange.interpolate S id fun b => (wt b : ℂ)).eval b = wt b := fun b m =>
      Lagrange.eval_interpolate_at_node (fun b => (wt b : ℂ)) (Set.injOn_id _) m
    have dg := Lagrange.degree_interpolate_lt (s := S) (fun b => (wt b : ℂ)) (Set.injOn_id _)
    refine ⟨_, fun b m => ev b ((Set.Finite.mem_toFinset _).2 m),
      eq_of_degrees_lt_of_eval_finset_eq S (degree_map_le.trans_lt dg) dg fun b m => ?_⟩
    have : sumDef_8 e b = b := sub_eq_zero.1 (e.v.ν.eq_zero.1 ((e.v.ν.nonneg _).eq_of_not_lt' fun l => by
      obtain ⟨q, t⟩ := (hr b ((Set.Finite.mem_toFinset _).1 m)).1 _ l
      have := Top.ArtinGaloisNs3056.artin_galois_le_lem_652 e.v.sum_le_lem_288 ((e.v.fr _).1.trans_lt t) t
      rw [map_sub e.v.σ, map_ratCast, sub_sub_sub_cancel_right] at this
      exact this.false))
    exact (congrArg (Polynomial.eval · _) this.symm).trans ((eval_map_apply _ b).trans (by rw [ev b m, map_intCast]))
  have a0 : ad D.L ℂ (I • mvpoly_poly_eq_lem_10 x) = aeval (coeff_deg_sum_mem_lem δ) P := linear_recurrence_eq_of_separable_lem sp.map linear_recurrence_eq_lem_96 fun b z h t => by rw [hw z b h, poly_matrix_abs_eq_lem h, ev b (artin_galois_iff_lem_86 b t)]
  have hP : complexAnalyticDef_2 e.s E x = aeval k P := matrix_linear_eq_of_ideal_lem F ((F.2.1 _).symm.trans (a0 ▸ linear_recurrence_eq_of_matrix_lem_42 eq P))
  have linear_recurrence_eq_lem_476 : aeval k ((minpoly ℚ δ).map (algebraMap ℚ ℂ)) = 0 :=
    matrix_linear_eq_of_ideal_lem F ((linear_recurrence_eq_of_matrix_lem_42 eq _).symm.trans (by rw [linear_recurrence_eq_lem_96, Matrix.mul_zero, Matrix.zero_mul]))
  obtain ⟨ζ, rfl⟩ := matrix_linear_eq_of_det_lem_16 e H.mvpoly_poly_tot_deg_exists_lem_44 H.coeff_nat_deg_sum_iff_lem a z (fun j => η' (c.t j) - η (c.t j)) (det_eq_lem_70 (z := ξ)
    (B := (core_arithmetic_eq_lem_17920 e.s.low k - 1) * core_arithmetic_eq_lem_17920 e.s.low K) (by
      rw [sub_mul, one_mul, ← sum_mem_lem_1478 _ g.1 r.tac_step_4.1, transpose_sub, mul_sub, ← r.IsDerivExistsPred14, ← r'.IsDerivExistsPred14, s, s', ← sub_mul]
      exact congrArg (· * _) (Matrix.ext fun i j => (congrArg (artinGaloisDef_132 e z) (map_sub (a.d i) _ _)).trans (map_sub _ _ _))) (by
      rw [det_mul, map_mul]
      refine one_le_mul_of_one_le_of_one_le (det_le_lem_20 fun b y sumDef_200 h => not_lt.1 fun l => ?_)
        (det_le_lem_20 fun b y sumDef_200 h => (r.tac_step_4.norm_le_of_matrix_abs_lem_2 _ b y sumDef_200 h).ge)
      replace h : core_arithmetic_eq_lem_17920 e.s.low k *ᵥ y = (b + 1) • y := by rw [add_smul, one_smul, ← h, sub_mulVec, one_mulVec, sub_add_cancel]
      have m := artin_galois_iff_lem_86 _ ((smul_eq_zero.1 ((poly_matrix_abs_eq_lem h _).symm.trans (by
        rw [← (core_arithmetic_eq_lem_15204 _ g.1 _).2, linear_recurrence_eq_lem_476]; exact zero_mulVec y))).resolve_right sumDef_200)
      have u : core_arithmetic_eq_lem_17920 e.s.low (complexAnalyticDef_2 e.s E x) *ᵥ y = (1 : ℂ) • y := by rw [matrixLinearDef_1292.core_arithmetic_eq_lem_17920]; simp
      have x0 : mvpoly_poly_eq_lem_10 x ≠ 0 := fun t => sumDef_200 (by
        rw [complexAnalyticDef_2, t, smul_zero, mulVec_zero, sum_eq_zero_lem_176, one_smul] at u; exact u.symm.trans (zero_mulVec y))
      have linear_recurrence_eq_zero_of_submodule_matrix_lem_4 : coeff_deg_sum_mem_lem δ *ᵥ mvpoly_poly_eq_lem_10 x = (1 : ℂ) • mvpoly_poly_eq_lem_10 x := by
        rw [one_smul]; exact (matrix_linear_eq_of_matrix_lem_1158 (submoduleMatrixMatrixDef_2 δ) x).symm.trans (congrArg mvpoly_poly_eq_lem_10 fx)
      rw [hP, (core_arithmetic_eq_lem_15204 _ g.1 _).2, poly_matrix_abs_eq_lem h, ev _ m, (hr _ m).2 1 (artin_galois_iff_lem_86 _ ((smul_eq_zero.1 ((poly_matrix_abs_eq_lem linear_recurrence_eq_zero_of_submodule_matrix_lem_4 _).symm.trans (by
        rw [linear_recurrence_eq_lem_96, zero_mulVec]))).resolve_right x0)) (by rwa [add_sub_cancel_right]), (smul_eq_zero.1 ((hw _ 1 linear_recurrence_eq_zero_of_submodule_matrix_lem_4).symm.trans (by
          rw [matrix_linear_eq_zero_lem_1314, smul_mulVec, matrix_linear_eq_zero_lem_986, smul_zero]))).resolve_right x0, zero_smul, one_smul] at u
      exact sumDef_200 u.symm)) fun j => ⟨0, (map_zero _).trans ((map_sub z _ _).trans (sub_eq_zero.2
        (DFunLike.congr_fun (s'.trans s.symm) (c.t j)))).symm⟩
  obtain ⟨G₀, u₀⟩ := core_arithmetic_eq_lem_3584 H matrix_eq_lem_2602 ζ
  obtain ⟨G, u⟩ := core_arithmetic_eq_lem_3584 H polynomial_rings_eq_of_matrix_lem_166 (ζ.comp η)
  have t : ζ.comp η = ζ.comp η' := RingHom.ext fun y => Subtype.ext (Subtype.ext (congrArg (fun t : e.w.V => t.1)
    (DFunLike.congr_fun (s.trans s'.symm) y)))
  have v := r'.fr ζ G₀ G rfl u₀ (t ▸ u)
  obtain ⟨K', -, i⟩ := r.tac_step_4.core_arithmetic_eq_lem_90
  rw [Matrix.map_mul, mul_assoc, ← r.fr ζ G₀ G rfl u₀ u, ← mul_assoc, ← mul_assoc,
    (IsUnit.of_mul_eq_one_right K' i).mul_left_inj] at v
  refine ⟨_, G, s, u, matrix_linear_eventually_of_ideal_prime_lem matrixLinearDef_1292 (h' := (complexAnalyticDef_2 e.s E x).map (sumDef_8 e)) (fun i j l => (congrArg (sumDef_8 e) (matrixLinearDef_1292 i j l)).trans (by
    split_ifs <;> simp)) ?_⟩
  rw [hP, linear_recurrence_eq_of_matrix_lem_42 v, ← congrArg (aeval (k.map (sumDef_8 e))) h_step_hyp_10978]
  exact congrArg (· * _) (map_aeval_eq_aeval_map (ψ := (sumDef_8 e).mapMatrix) (RingHom.ext fun a => Matrix.ext fun i j => by
    simp [algebraMap_matrix_apply, apply_ite e.v.σ]) P k).symm

theorem polynomial_rings_eq_lem_3320 {ξ : c.R →+* e.W} {G : CoreArithmeticNs1920 e.s.N e.W} (o : c.ArtinGaloisNs2186 (e.ι.comp ξ) x E) (u : MatrixLinearNs1196 e c e.artinGaloisDef_1360 ξ G)
    (fl : FilteredRingGrading e.s.w (G.map (artinGaloisDef_132 e e.ι))) : ∃ b ∈ e.𝒜 3, ∃ val_fld_48 φ E', b.ArtinGaloisNs2186 (e.ι.comp val_fld_48) x E' ∧ CoreArithmeticNs3762.Lift b φ ∧ CoreArithmeticNs3762.CoreArithmeticNs3732 (e.Φ b φ) ∧
      e.artinGaloisDef_1360.comp val_fld_48 = RingHom.comp val_fld_48 φ := by
  have p0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 e.v.hp.1.ne_zero
  have inj : ∀ y, artinGaloisDef_132 e e.ι y = 0 → y = 0 := fun y h => Subtype.ext (Subtype.ext h)
  obtain ⟨φ, f, t⟩ := id u
  obtain ⟨g, ⟨⟨det_eq_lem_344, -⟩, -⟩, rfl⟩ := H.wn 3 c polynomial_rings_eq_of_matrix_lem_166 φ f ξ G t
  obtain ⟨Y, t, eq⟩ := t
  have fg : FilteredRingGrading e.s.w g := fun i j l => inj _ ((mul_eq_zero.1 (((map_mul _ _ _).symm.trans (congrArg _
    (diagonal_mul _ g i j).symm)).trans (fl i j l))).resolve_left (by rw [map_pow, map_natCast]; exact pow_ne_zero _ p0))
  obtain ⟨g', i⟩ := det_eq_lem_344.exists_left_inv
  let q := Equiv.refl {a // e.s.w a = 2}
  let ρ := (IsLocalRing.residue e.w.V).comp e.ι
  have MatrixLinearNs1718 : Y.map ρ = 1 := (Matrix.ext fun i j => sub_eq_zero.1 ((map_sub ρ _ _).symm.trans (by
    obtain ⟨y, h⟩ := Ideal.mem_span_singleton'.1 ((H.ty 3 c polynomial_rings_eq_of_matrix_lem_166 φ f _ _ Y t).1 i j)
    exact (congrArg ρ h.symm).trans (by
      rw [map_mul, show ρ p = 0 from (IsLocalRing.residue_eq_zero_iff _).2 ((matrix_linear_iff_lem_1198 e).not.2 (not_le.2
        ((congrArg e.v.ν (map_natCast (artinGaloisDef_132 e e.ι) p)).trans_lt (val_le_of_mvpoly_poly_lem _)))), mul_zero])))).trans (Matrix.map_one ρ ρ.map_zero ρ.map_one)
  obtain ⟨b, coreArithmeticDef_2492, η, k, y, φ', matrix_linear_eventually_lem_124, ⟨E', o'⟩, s, f', val_fld_4082⟩ := e.val_fld_2590.can 3 c polynomial_rings_eq_of_matrix_lem_166 φ _ x E f o
    ((IsLocalRing.residue_ne_zero_iff_isUnit _).1 (by
      have := (isUnit_det_of_left_inverse ((sum_mem_lem_1478 q (fg.core_arithmetic_eq_lem_90 i) fg).symm.trans ((congrArg (core_arithmetic_eq_lem_17920 q) i).trans (matrix_eq_lem_250 q)))).map ρ
      refine fun z => this.ne_zero (Eq.trans ?_ z)
      refine (ρ.map_det _).trans ((congrArg det (Matrix.ext fun i j => ?_)).trans ((ρ.comp ξ).map_det _).symm)
      have := congrFun (congrFun ((congrArg (Matrix.map · ρ) eq).trans (Matrix.map_mul.trans (by rw [MatrixLinearNs1718, one_mul]))) i) j
      have w := e.hH.2.2 i
      rw [map_apply, CoreArithmeticNs1734.coeffDef_30, diagonal_mul, show (1 - e.H.wt i ⬝ᵥ e.μ).toNat = 0 by have := i.2; omega, pow_zero, one_mul] at this
      exact this))
  obtain ⟨K, r, -⟩ := coreArithmeticDef_72 H coreArithmeticDef_2492 polynomial_rings_eq_of_matrix_lem_166 dvd_rfl dvd_rfl p.coprime_one_left (complex_analytic_ne_zero_lem_18 one_pos) matrix_linear_eventually_lem_124 o' (by rw [s, matrix_linear_ne_zero_lem_240]; exact o)
  obtain ⟨ζ, rfl⟩ := matrix_linear_eq_of_det_lem_16 e H.mvpoly_poly_tot_deg_exists_lem_44 H.coeff_nat_deg_sum_iff_lem b y _ (det_eq_lem_70 r.IsDerivExistsPred14 (det_le_lem_20 fun b y sumDef_200 h => (r.tac_step_4.norm_le_of_matrix_abs_lem_2 _ b y sumDef_200 h).ge))
    fun j => ⟨_, (DFunLike.congr_fun s (c.t j)).symm⟩
  obtain rfl : ζ.comp η = ξ := RingHom.ext fun y => Subtype.ext (Subtype.ext (congrArg (fun t : e.w.V => t.1) (DFunLike.congr_fun s y)))
  obtain ⟨_, Y', t', rfl⟩ := H.fb 3 b coreArithmeticDef_2492 φ' f' ζ
  have v := r.fr ζ _ _ rfl ⟨φ', f', Y', t', rfl⟩ u
  obtain ⟨K', g', i'⟩ := r.tac_step_4.core_arithmetic_eq_lem_90
  obtain ⟨-, -, h, hΦ⟩ := (e.val_fld_2590.phi 3 b coreArithmeticDef_2492).2.2 φ' f'
  obtain ⟨Ψ, j⟩ : ∃ Ψ, Ψ * (e.Φ b φ').map (artinGaloisDef_132 e (e.ι.comp ζ)) = 1 := IsUnit.exists_left_inv (by
    rw [hΦ, Matrix.map_mul, diagonal_map (map_zero _)]
    exact (isUnit_diagonal.2 (Pi.isUnit_iff.2 fun a => by rw [map_pow, map_natCast]; exact (pow_ne_zero _ p0).isUnit)).mul
      (h.isUnit.map (artinGaloisDef_132 e (e.ι.comp ζ)).mapMatrix))
  have := ((g'.1.map (map_zero (sumDef_8 e))).mul (fl.mul r.tac_step_4.1)).mul ((FilteredRingGrading.map val_fld_4082 (map_zero _)).core_arithmetic_eq_lem_90 j)
  rw [v, ← mul_assoc, ← Matrix.map_mul, i', Matrix.map_one _ (map_zero _) (map_one _), one_mul, Matrix.map_mul, mul_assoc] at this
  change FilteredRingGrading e.s.w (Y'.map (artinGaloisDef_132 e e.ι) * ((e.Φ b φ').map (artinGaloisDef_132 e (e.ι.comp ζ)) * Ψ)) at this
  rw [mul_eq_one_comm.1 j, mul_one] at this
  exact ⟨b, coreArithmeticDef_2492, ζ, φ', E', o', f', val_fld_4082, (H.ty 3 b coreArithmeticDef_2492 φ' f' _ _ Y' t').2 ((matrix_linear_iff_of_submodule_lem_6 e).2 fun i k l => inj _ (this i k l))⟩

omit H polynomial_rings_eq_of_matrix_lem_166
theorem core_arithmetic_eq_lem_482 (mvpoly_poly_tot_deg_exists_lem_44 : CoreArithmeticNs1734.IsCoprimeEqPred) (coeff_nat_deg_sum_iff_lem : CoreArithmeticNs1734.IsNcardAbsExistsPred22) (lv : F.CanonicalHeights) (c2 : F.ArtinGaloisNs674) (m0 : MatrixLinearNs806.MatrixLinearNs14) (artinGaloisDef_260 : IsDetSeparableNormNeZeroPred2) (ok : CoreArithmeticNs1734.IsCoreArithmeticExistsPred112) (ty : CoreArithmeticNs1734.IsPolynomialRingsEqPred130)
    (nat : CoreArithmeticNs1734.IsMatrixExistsPred180) (fb : CoreArithmeticNs1734.IsFinrankExistsPred178) (artinGaloisDef_1108 : CoreArithmeticNs1734.CoreArithmeticNs1694) : IsArtinGaloisEqPred1782 := fun D C g S => (polynomial_rings_prop_lem_16 mvpoly_poly_tot_deg_exists_lem_44 coeff_nat_deg_sum_iff_lem c2 ok ty nat fb artinGaloisDef_1108 D C g S).imp
  fun _ h => ⟨h.1, fun p _ e s l x δ R x' u mk => by
  have H := h.2 p e s l
  have p0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 e.v.hp.1.ne_zero
  obtain ⟨c, polynomial_rings_eq_of_matrix_lem_166, ξ, E, o⟩ := e.val_fld_2590.cover 1 x p.coprime_one_left R.1
  obtain ⟨ξ, G, rfl, t, fl⟩ := polynomial_rings_exists_of_ideal_lem_2 H polynomial_rings_eq_of_matrix_lem_166 artinGaloisDef_260 R o
  obtain ⟨b, coreArithmeticDef_2492, ζ, φ, E', o', f, val_fld_4082, cm⟩ := polynomial_rings_eq_lem_3320 H polynomial_rings_eq_of_matrix_lem_166 o t fl
  obtain ⟨γ, hγ, fr, E₁, E₂, o₁, o₂, eq⟩ := e.val_fld_2590.ord b coreArithmeticDef_2492 φ f val_fld_4082 _ x E' o'
  obtain ⟨i, θ, co, -⟩ := e.val_fld_2590.fn 3 b coreArithmeticDef_2492
  obtain ⟨j, hδ⟩ := e.prod_mem_of_submodule_lem_12.core_arithmetic_eq_lem_18274.1
  replace hδ := complex_analytic_prop_lem_10 hδ (matrix_linear_mem_lem_924 lv hγ)
  change ArtinGaloisNs3002 D D _ (e.δ * CoreArithmeticNs3762.matrixMatrixDef_106 γ.1) at hδ
  generalize e.δ * CoreArithmeticNs3762.matrixMatrixDef_106 γ.1 = α at fr o₂ eq hδ
  have PolynomialRingsNs1076 : e.w.IsValLtPred4 e.v.σ := fun y h => (prime_spectrum_ideal_val_iff_lem e).2 ((e.v.fr y).2 ((e.matrixDetDef_36 y).1 h))
  obtain ⟨r, abelianHeightsDef_526, hr⟩ := ((C.ex 3 _ three_pos dvd_rfl (e.prod_mem_of_submodule_lem_12.fix _ (.inl PolynomialRingsNs1076)).1).2 _ _ _ mk (C.wf _ _ _ _ mk).2.2.1).2.2
  obtain ⟨c1, witt_subspace_eq_lem_336⟩ := co _ _ _ o₁
  obtain ⟨c2, core_arithmetic_exists_lem_182⟩ := co _ _ _ o₂
  obtain ⟨γ', hγ', rfl⟩ := ((C.base 3 three_pos dvd_rfl).1.sep _ c2.1 _ (C.wf _ _ _ _ mk).2.1).1
    ⟨r * e.v.σ (C.θ 3 x i) / C.θ 3 (mvpoly_poly_eq_lem_4 α x) i, div_ne_zero (mul_ne_zero abelianHeightsDef_526 ((_root_.map_ne_zero _).2 c1.2.1)) c2.2.1, hr.trans (_root_.funext fun k => by
      have := (core_arithmetic_exists_lem_182 k).symm.trans (((congrArg (artinGaloisDef_132 e e.ι) (DFunLike.congr_fun cm (θ k))).symm.trans (e.hK.1 _)).trans (congrArg e.v.σ (witt_subspace_eq_lem_336 k)))
      rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, div_mul_eq_mul_div, mul_div_assoc, this, map_div₀, mul_assoc,
        mul_div_cancel₀ _ ((_root_.map_ne_zero _).2 c1.2.1)])⟩
  refine ⟨submoduleDef_162 γ' * α, ⟨j, by simpa only [one_mul, mul_one] using complex_analytic_prop_lem_10 (matrix_linear_mem_lem_924 lv hγ') hδ⟩, (core_arithmetic_eq_lem_9512 _ _).trans core_arithmetic_eq_lem_4192,
    fun M _ matrixDef_390 => ?_, fun d β cd hβ hx z k a z0 hz ha => ?_⟩
  · obtain ⟨γ₁, h₁, sp, ⟨n, A, ev⟩, -⟩ := fr _ _ u PolynomialRingsNs1076 mk M 0 matrixDef_390
    have lc := (((e.prod_mem_of_submodule_lem_12.tower M 0 matrixDef_390).1 _ _ ⟨_, sp.choose_spec.2.1, sp.choose_spec.2.1, fun _ _ _ => by
      rw [sub_self, map_zero]; exact zero_lt_one⟩).2 (γ₁ * γ'⁻¹) (mul_mem h₁ (inv_mem hγ')) (by
        rwa [← WittSubspaceNs26.core_arithmetic_eq_lem_24950, inv_mul_cancel_right])).1
    choose B hB using (((lv D _).1 _).1 (inv_mem lc)).2
    refine abs_le_lem_1372 (dvd_mul_left M 3) ((C.wf _ _ _ _ mk).2.2.2.1 M _ (by omega) (dvd_mul_left M 3))
      ⟨n, (γ₁ * γ'⁻¹)⁻¹.1 * A + p ^ n • (of B * u (3 * M)), ?_⟩
    have w : submoduleDef_162 (γ₁ * γ'⁻¹)⁻¹ - 1 = ((3 * M : ℕ) : ℚ) • PolynomialRingsNs1684.matrixMatrixDef_106 (of B) := Matrix.ext fun i k => by
      simpa [submoduleDef_162, PolynomialRingsNs1684.matrixMatrixDef_106, one_apply] using congrArg (Int.cast : ℤ → ℚ) (hB i k)
    have w' : submoduleDef_162 γ' = submoduleDef_162 (γ₁ * γ'⁻¹)⁻¹ * submoduleDef_162 γ₁ := (congrArg submoduleDef_162 (by group)).trans (matrix_eq_lem_940 _ _)
    change (p : ℚ) ^ n • (submoduleDef_162 γ₁ * α - PolynomialRingsNs1684.matrixMatrixDef_106 (u (3 * M))) = _ • PolynomialRingsNs1684.matrixMatrixDef_106 A at ev
    rw [matrix_eq_lem_2022 (_ + _), map_add, map_nsmul, map_mul, map_mul, ← matrix_eq_lem_2022 A, ← matrix_eq_lem_2022 (of B), ← matrix_eq_lem_2022 (u _), smul_add, ← mul_smul_comm,
      ← ev, smul_comm, ← smul_mul_assoc, ← w, w', ← Nat.cast_smul_eq_nsmul ℚ, Nat.cast_pow, mul_smul_comm, ← smul_add]
    exact congrArg _ (by change _ = submoduleDef_162 _ * _ + _; noncomm_ring)
  have F := (b.fr _ _ _ o₁).2.1
  by_cases matrix_linear_mem_lem_1776 : E₁ *ᵥ z = 0
  · have cp := (F.2.2.1 z).1 matrix_linear_mem_lem_1776
    obtain rfl : k = 0 := Int.cast_eq_zero.1 ((smul_eq_zero.1 (hz.symm.trans (by
      rw [matrix_linear_eq_zero_lem_1314, smul_mulVec]; exact smul_eq_zero_of_right _ (cp x c1.1)))).resolve_right z0)
    obtain ⟨γ₁, h₁, -, -, off⟩ := fr _ _ u PolynomialRingsNs1076 mk 1 1 p.coprime_one_left
    obtain ⟨-, -, B', -, abs_mem_lem_250, -, deriv_norm_integral_le_lem_2⟩ := complex_analytic_prop_lem_10 hβ (matrix_linear_mem_lem_924 lv (mul_mem hγ' (inv_mem h₁)))
    rw [mul_one] at deriv_norm_integral_le_lem_2
    obtain ⟨u', wf, -⟩ := (m0 D (MatrixLinearNs806.matrixLinearDef_1564 C) _ _ _ u mk).1
    choose Z IsConvexMeasureExistsPred82 using (wf.inv p e.v.hp.1.pos).1
    obtain ⟨s, i, s1, s2⟩ := deriv_val_exists_of_mvpoly_poly_lem e.v z0
    choose y hy mvpolyPolyMvpolyDef_202 using off (s • z) (fun i => (e.matrixDetDef_36 _).2 (s2 i)) fun y h => by rw [mulVec_smul, cp y h, smul_zero]
    replace ha : coeff_deg_sum_mem_lem (β * submoduleDef_162 (γ' * γ₁⁻¹)) *ᵥ coeff_deg_sum_mem_lem (submoduleDef_162 γ₁ * α) *ᵥ (s • z) = a • s • z := by
      rw [mulVec_mulVec, ← matrix_eq_lem_2252, mul_assoc, ← mul_assoc _ (submoduleDef_162 γ₁), show submoduleDef_162 (γ' * γ₁⁻¹) * submoduleDef_162 γ₁ = submoduleDef_162 γ' from
        (matrix_eq_lem_940 _ _).symm.trans (congrArg submoduleDef_162 (inv_mul_cancel_right γ' γ₁)), mulVec_smul, ha, smul_comm]
    generalize s • z = z at s1 s2 mvpolyPolyMvpolyDef_202 ha
    have matrix_linear_le_lem_2338 : ∀ {y : ℂ}, e.v.ν y ≤ 1 → e.v.ν (p * y) < 1 := fun h =>
      (map_mul _ _ _).trans_lt (mul_lt_one_of_nonneg_of_lt_one_left (e.v.ν.nonneg _) (val_le_of_mvpoly_poly_lem _) h)
    have polynomial_rings_prop_lem_664 : ∀ i, e.v.ν ((coeff_deg_sum_mem_lem (submoduleDef_162 γ₁ * α) *ᵥ z) i - (coeff_deg_sum_mem_lem (CoreArithmeticNs3762.matrixMatrixDef_106 (u p)) *ᵥ z) i) < 1 := fun i => by
      have := mvpolyPolyMvpolyDef_202 i
      simp only [pow_one] at this
      rw [← Pi.sub_apply, ← sub_mulVec, ← Matrix.map_sub _ Rat.cast_sub]
      exact (congrArg e.v.ν this).trans_lt (matrix_linear_le_lem_2338 ((e.matrixDetDef_36 _).1 (hy i)))
    have le : ∀ {U}, MatrixLinearNs2282 e.v U → ∀ {z : IsPolynomialRingsEqPred490 D.n ℂ}, (∀ i, e.v.ν (z i) ≤ 1) → ∀ i, e.v.ν ((U *ᵥ z) i) ≤ 1 := fun h _ k i =>
      le_of_forall_gt fun r l => h.matrix_linear_eq_lem_120 (one_pos.trans l) (fun j => (k j).trans_lt l) i
    have a1 := le (core_arithmetic_eq_of_coprime_lem_6 cd fun i j => (deriv_norm_integral_le_lem_2 i j).1) (fun i => sub_add_cancel _ ((coeff_deg_sum_mem_lem (CoreArithmeticNs3762.matrixMatrixDef_106 (u p)) *ᵥ z) i) ▸
      (e.v.sum_le_lem_288 _ _).trans (max_le (polynomial_rings_prop_lem_664 i).le (le (mvpoly_poly_exists_lem_210 _) s2 i))) i
    rw [ha, Pi.smul_apply, s1, smul_eq_mul, mul_one] at a1
    refine a1.eq_of_not_lt fun l => ?_
    have a2 := (core_arithmetic_eq_of_coprime_lem_6 cd fun i j => (deriv_norm_integral_le_lem_2 j i).2).matrix_linear_eq_lem_120 one_pos (z := a • z) fun i =>
      (map_mul _ _ _).trans_lt (mul_lt_one_of_nonneg_of_lt_one_left (e.v.ν.nonneg _) l (s2 i))
    rw [← ha, mulVec_mulVec, ← matrix_eq_lem_2252, abs_mem_lem_250, matrix_mem_lem_142, one_mulVec] at a2
    have a3 := Top.ArtinGaloisNs3056.artin_galois_le_lem_652 e.v.sum_le_lem_288 ((mvpoly_poly_exists_lem_210 (u' p)).matrix_linear_eq_lem_120 one_pos (fun i => sub_sub_cancel _ ((coeff_deg_sum_mem_lem (CoreArithmeticNs3762.matrixMatrixDef_106 (u p)) *ᵥ z) i) ▸
      Top.ArtinGaloisNs3056.artin_galois_le_lem_652 e.v.sum_le_lem_288 (a2 i) (polynomial_rings_prop_lem_664 i)) i) (matrix_linear_le_lem_2338 (le (mvpoly_poly_exists_lem_210 (of Z)) s2 i))
    rw [mulVec_mulVec, show coeff_deg_sum_mem_lem (CoreArithmeticNs3762.matrixMatrixDef_106 (u' p)) * coeff_deg_sum_mem_lem (CoreArithmeticNs3762.matrixMatrixDef_106 (u p)) = (p : ℂ) • coeff_deg_sum_mem_lem (CoreArithmeticNs3762.matrixMatrixDef_106 (of Z)) + 1 from
      eq_add_of_sub_eq (Matrix.ext fun i k => by simpa [mul_apply, one_apply] using congrArg (Int.cast : ℤ → ℂ) (IsConvexMeasureExistsPred82 i k)),
      add_mulVec, one_mulVec, smul_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_sub_cancel_left, s1, map_one] at a3
    exact a3.false
  obtain ⟨-, -, -, -, -, -, -, K, -, -, -, -, convexMeasureDef_680, eK⟩ := IsCoreArithmeticEqPred2 H coreArithmeticDef_2492 coreArithmeticDef_2492 ((mul_one d).symm ▸ cd) (complex_analytic_prop_lem_10 hβ (matrix_linear_mem_lem_924 lv hγ')) o₂
    (by rw [core_arithmetic_eq_lem_9512, core_arithmetic_eq_lem_4192, hx]; exact o₁)
  obtain ⟨-, -, h, hΦ⟩ := (e.val_fld_2590.phi 3 b coreArithmeticDef_2492).2.2 φ f
  have val_fld_2292 : (e.Φ b φ).map (artinGaloisDef_132 e (e.ι.comp ζ)) = diagonal (fun c => (p : ℂ) ^ (2 - e.s.w c : ℕ)) * h.1.map (artinGaloisDef_132 e (e.ι.comp ζ)) := by
    rw [hΦ, Matrix.map_mul, diagonal_map (map_zero _)]; simp only [map_pow, map_natCast]
  have IsCombinatoricsGraphLePred42 := FilteredRingGrading.map (f := artinGaloisDef_132 e (e.ι.comp ζ)) val_fld_4082 (map_zero _)
  have polyDef_88 := abs_eq_lem_1508 (e.ι.comp ζ) h.isUnit fun i j l => (mul_eq_zero.1 ((diagonal_mul _ _ i j).symm.trans
    ((congrFun (congrFun val_fld_2292 i) j).symm.trans (IsCombinatoricsGraphLePred42 i j l)))).resolve_left (pow_ne_zero _ p0)
  have ev : (K * (e.Φ b φ).map (artinGaloisDef_132 e (e.ι.comp ζ))) *ᵥ E₁ *ᵥ z = (p * a) • E₁ *ᵥ z := by
    rw [mulVec_mulVec, Matrix.mul_assoc, ← show _ = (e.Φ b φ).map (artinGaloisDef_132 e (e.ι.comp ζ)) * E₁ from eq, Matrix.mul_smul,
      ← Matrix.mul_assoc, ← eK, Matrix.mul_assoc, ← matrix_eq_lem_2252, mul_assoc, smul_mulVec, ← mulVec_mulVec, ha, mulVec_smul, smul_smul]
  have artin_galois_eq_lem_8148 := tensor_liouville_eq_lem_22 F z
  rw [hz, mulVec_smul] at artin_galois_eq_lem_8148
  have matrixLinearDef_1292 := convexMeasureDef_422 F c1.1 (e.hH.2.1 ▸ e.hH.1.matrix_linear_mem_lem_2370)
  generalize E₁ *ᵥ z = y at matrix_linear_mem_lem_1776 ev artin_galois_eq_lem_8148
  obtain ⟨i, hi, mvpolyPolySumDef_62⟩ := exists_min_image (univ.filter fun i => y i ≠ 0) e.s.w ((Function.ne_iff.1 matrix_linear_mem_lem_1776).imp fun i h =>
    mem_filter.2 ⟨mem_univ _, h⟩)
  replace hi := (mem_filter.1 hi).2
  let q := Equiv.refl {a // e.s.w a = e.s.w i}
  have sumDef_200 : ∀ c, e.s.w c < e.s.w i → y c = 0 := fun c l => by_contra fun z => (mvpolyPolySumDef_62 c (mem_filter.2 ⟨mem_univ _, z⟩)).not_gt l
  have linear_recurrence_eq_lem_486 := congrFun (det_exists_lem_56 q matrixLinearDef_1292.convexMeasureDef_370 sumDef_200) ⟨i, rfl⟩
  rw [matrixLinearDef_1292.core_arithmetic_eq_lem_17920, artin_galois_eq_lem_8148, smul_mulVec, one_mulVec] at linear_recurrence_eq_lem_486
  obtain rfl : 1 - ((e.s.w i : ℕ) : ℤ) = k := by exact_mod_cast mul_right_cancel₀ hi linear_recurrence_eq_lem_486
  have linear_recurrence_eq_lem_500 := det_exists_lem_56 q (convexMeasureDef_680.1.mul IsCombinatoricsGraphLePred42) sumDef_200
  rw [ev, sum_mem_lem_1478 q convexMeasureDef_680.1 IsCombinatoricsGraphLePred42, show core_arithmetic_eq_lem_17920 q ((e.Φ b φ).map (artinGaloisDef_132 e (e.ι.comp ζ))) = (p : ℂ) ^ (2 - e.s.w i : ℕ) •
    core_arithmetic_eq_lem_17920 q (h.1.map (artinGaloisDef_132 e (e.ι.comp ζ))) from Matrix.ext fun a c => (congrFun (congrFun val_fld_2292 a) c).trans
      ((diagonal_mul _ _ _ _).trans (by rw [a.2]; rfl)), mul_smul_comm, ← sum_mem_lem_1478 q convexMeasureDef_680.1 polyDef_88.1, smul_mulVec,
    ← eq_inv_smul_iff₀ (pow_ne_zero _ p0)] at linear_recurrence_eq_lem_500
  have linear_recurrence_eq_lem_320 := (convexMeasureDef_680.mul polyDef_88).norm_le_of_matrix_abs_lem_2 q _ _ (fun z => hi (congrFun z ⟨i, rfl⟩)) (linear_recurrence_eq_lem_500.trans (smul_smul _ (p * a) _))
  have ρ := (e.v.ν.pos p0).ne'
  rw [map_mul, map_inv₀, map_pow, map_mul, inv_mul_eq_one₀ (pow_ne_zero _ ρ)] at linear_recurrence_eq_lem_320
  refine mul_left_cancel₀ ρ (linear_recurrence_eq_lem_320.symm.trans ?_)
  rw [← zpow_one_add₀ ρ, ← zpow_natCast]
  exact congrArg _ (by omega)⟩

end PureShimura.TensorLiouvilleNs180
