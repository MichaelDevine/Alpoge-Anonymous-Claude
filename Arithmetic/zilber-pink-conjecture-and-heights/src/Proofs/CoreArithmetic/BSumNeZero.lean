import Proofs.MatrixLinear.BMatrixSumEq
import Proofs.ArtinGalois.ArtinGaloisNs2478ArtinGaloisEq
import Proofs.PolynomialRings.PolynomialRingsEqPart7
import Proofs.ArtinGalois.FArtinGalois2266

set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs1734.B
open Matrix
open IsNilpotent (exp exp_eq_sum exp_add_of_commute exp_zero)
open L (MatrixLinearNs2814)
open Lie (MatrixLinearNs34)
open E.MatrixLinearNs1048 (coeff_eq_lem_6 mvpoly_poly_eq_lem_914 submodule_matrix_mem_lem_6 matrix_linear_eq_lem_2360)
open IsUltrametricDist
variable {n : ℕ} {L : MatrixMatrixSumStruct n}

theorem sum_ne_zero_of_abs_lem (matrix_linear_ne_zero_lem_760 : MatrixLinearNs1452.IsAbsLePred72) (artin_galois_exists_lem_268 : AbelianHeightsStruct196) (hk : (matrix_linear_mem_lem_2370 L ℚ).det ≠ 0) {F : Type} [NormedField F] [IsUltrametricDist F] [IsAlgClosed F]
    [CharZero F] {g : CoreArithmeticNs1920 n F} (a : MatrixLinearNs34 L g) {r : ℝ} (abelianHeightsDef_526 : 0 ≤ r) (hr : ∀ l : ℕ, (l + 1).Prime → r ^ l < ‖(l + 1 : F)‖)
    (h : ∀ i j, ‖(g - 1) i j‖ ≤ r) : g ∈ U L F := by
  have r1 : r < 1 := ((pow_one r).symm.trans_lt (hr 1 Nat.prime_two)).trans_le (by
    rw [← Nat.cast_succ]; exact norm_natCast_le_one F _)
  have n1 : ∀ u : F, ‖u - 1‖ ≤ r → ‖u‖ = 1 := fun u e => by
    have := norm_add_eq_max_of_norm_ne_norm (x := u - 1) (y := 1) (by rw [norm_one]; exact (e.trans_lt r1).ne)
    rwa [sub_add_cancel, norm_one, max_eq_right (e.trans r1.le)] at this
  let Γ : Subgroup Fˣ :=
    { carrier := {u | ‖u.1 - 1‖ ≤ r}
      one_mem' := by simpa using abelianHeightsDef_526
      mul_mem' := fun {u v} a b => by
        rw [Set.mem_setOf_eq, Units.val_mul, show u.1 * v.1 - 1 = u.1 * (v.1 - 1) + (u.1 - 1) by ring]
        exact (norm_add_le_max _ _).trans (max_le (by rw [norm_mul, n1 _ a, one_mul]; exact b) a)
      inv_mem' := fun {u} a => by
        rw [Set.mem_setOf_eq, ← one_mul ‖_‖, ← n1 _ a, ← norm_mul, mul_sub, Units.mul_inv, mul_one, norm_sub_rev]
        exact a }
  haveI : IsMulTorsionFree Γ := .of_not_isOfFinOrder fun b mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406 => by
    obtain ⟨l, l1, sqrtNormIntegralDef⟩ := Nat.exists_prime_and_dvd (mt orderOf_eq_one_iff.1 mvpoly_poly_eq_lem_1986)
    have o := IsPrimitiveRoot.orderOf (b ^ (orderOf b / l))
    rw [orderOf_pow_orderOf_div polynomial_rings_eq_lem_4406.orderOf_pos.ne' sqrtNormIntegralDef] at o
    generalize b ^ (orderOf b / l) = c at o
    obtain ⟨l, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero l1.ne_zero
    refine (hr l l1).not_ge ?_
    rw [← (o.map_of_injective (f := (Units.coeHom F).comp Γ.subtype)
      (Units.val_injective.comp Subtype.val_injective)).prod_one_sub_pow_eq_order, norm_prod]
    refine (Finset.prod_le_prod₀ (g := fun _ => r) (fun _ _ => norm_nonneg _) fun i _ => ?_).trans_eq (by simp)
    rw [← map_pow, norm_sub_rev]
    exact (c ^ (i + 1)).2
  obtain ⟨s, e, -, -, s1, s2, -, e1, rfl, e2, -⟩ := matrix_linear_ne_zero_lem_760 n L F hk g a
  refine mul_mem (ncard_supp_eq_zero_of_lin_indep_lem artin_galois_exists_lem_268 hk s1.2 s2.iSup_eigenspace_eq_top Γ fun μ ⟨v, o, c⟩ => ?_) (matrix_linear_mem_lem_2812 e1)
  obtain ⟨k, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩ := Nat.exists_not_and_succ_of_not_zero_of_exists (p := fun k => ad L F e ^ k *ᵥ v = 0)
    (by rwa [pow_zero, one_mulVec]) (e1.imp fun k z => by rw [z, zero_mulVec])
  have c' : s *ᵥ ad L F e ^ k *ᵥ v = μ • ad L F e ^ k *ᵥ v := by
    rw [mulVec_mulVec, matrix_abs_eq_lem_58 ((s1.2 e).trans (by rw [e2])), ← mulVec_mulVec, c, mulVec_smul]
  rw [pow_succ', ← mulVec_mulVec] at linear_recurrence_eq_lem_500
  generalize ad L F e ^ k *ᵥ v = w at linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500 c'
  have t := artin_galois_eq_of_matrix_lem_90 (A := (0 : CoreArithmeticNs1920 1 F)) (W := replicateCol (Fin 1) w) .zero e1 (by
    rw [Matrix.mul_zero, ← replicateCol_mulVec, linear_recurrence_eq_lem_500, replicateCol_zero])
  rw [exp_zero, Matrix.mul_one, ← replicateCol_mulVec, replicateCol_inj] at t
  obtain ⟨j, hj⟩ := Function.ne_iff.1 linear_recurrence_eq_lem_486
  haveI : Nonempty (Fin n) := ⟨j⟩
  obtain ⟨i, hi⟩ := Finite.exists_max fun i => ‖w i‖
  have b : ‖∑ j, (s * exp (ad L F e) - 1) i j * w j‖ ≤ r * ‖w i‖ := norm_sum_le_of_forall_le_of_nonneg (by positivity) fun j _ =>
    (norm_mul _ _).trans_le (mul_le_mul (h i j) (hi j) (norm_nonneg _) abelianHeightsDef_526)
  replace b : ‖((s * exp (ad L F e) - 1) *ᵥ w) i‖ ≤ r * ‖w i‖ := b
  rw [sub_mulVec, ← mulVec_mulVec, ← t, c', one_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, ← sub_one_mul, norm_mul] at b
  have b' := le_of_mul_le_mul_right b ((norm_pos_iff.2 hj).trans_le (hi j))
  exact ⟨⟨.mk0 μ (norm_ne_zero_iff.1 ((n1 _ b').trans_ne one_ne_zero)), b'⟩, rfl⟩

theorem core_arithmetic_mem_lem_360 {D : PolynomialRingsNs280} (core_arithmetic_le_lem_4224 : E.ArtinGaloisNs452 D) {α : CoreArithmeticNs1920 D.n ℚ} {h_eq_hyp_66 : CoreArithmeticNs1920 D.n ℂ} (k : ∀ x, ∀ y ∈ D.X, D.artinGaloisDef_152 y *ᵥ h_eq_hyp_66 *ᵥ x = 0)
    (h : h_eq_hyp_66 ∈ coeff_eq_lem_6 D.L ℂ ∧ h_eq_hyp_66 * h_eq_hyp_66 = h_eq_hyp_66 ∧ ∃ u ∈ U D.L ℂ, (1 - h_eq_hyp_66) * CoreArithmeticNs3762.coeff_deg_sum_mem_lem α = (1 - h_eq_hyp_66) * u) : CoreArithmeticNs3762.coeff_deg_sum_mem_lem α ∈ U D.L ℂ := by
  obtain ⟨η, m, mvpolyPolySumDef_62⟩ := (InvImage.wf (fun η : CoreArithmeticNs1920 D.n ℂ => LinearMap.range η.mulVecLin) wellFounded_lt).has_min
    {η | η ∈ coeff_eq_lem_6 D.L ℂ ∧ η * η = η ∧ ∃ u ∈ U D.L ℂ, (1 - η) * CoreArithmeticNs3762.coeff_deg_sum_mem_lem α = (1 - η) * u} ⟨h_eq_hyp_66, h⟩
  obtain ⟨c, i, u, u1, core_arithmetic_eq_lem_20322⟩ := m
  have le : ∀ η', (η' ∈ coeff_eq_lem_6 D.L ℂ ∧ η' * η' = η' ∧ ∃ u ∈ U D.L ℂ, (1 - η') * CoreArithmeticNs3762.coeff_deg_sum_mem_lem α = (1 - η') * u) → η' * η = η := by
    rintro η' ⟨c', i', v, v1, v2⟩
    have cm := matrix_linear_eq_lem_2360 D.mem c c'
    obtain ⟨u', a1, a2, a3⟩ := matrix_linear_exists_lem_902 (sub_mem (one_mem _) c) (by rw [sub_mul, one_mul, mul_sub, mul_one, i, sub_self, sub_zero]) u1
    obtain ⟨v', mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516⟩ := matrix_linear_exists_lem_902 c i v1
    rw [sub_sub_cancel] at a3
    have e := (LinearMap.range_comp_le_range η'.mulVecLin η.mulVecLin).eq_of_not_lt (mulVecLin_mul η η' ▸ mvpolyPolySumDef_62 (η * η')
      ⟨mul_mem c c', by rw [mul_assoc, ← mul_assoc η', ← cm, mul_assoc, i', ← mul_assoc, i], _, mul_mem a1 mvpoly_poly_eq_lem_1986, by
        have t := matrix_linear_eq_lem_2502 (sub_mem (one_mem _) c) u1
        linear_combination (norm := noncomm_ring) core_arithmetic_eq_lem_20322 - a2 * v' - t * v' - u * polynomial_rings_eq_lem_3516 + t + η * v2 - (1 - η') * a3 * v' - (1 - η') * polynomial_rings_eq_lem_4406
          + cm * (u' * v' - v)⟩)
    refine ext_iff_mulVec.2 fun x => ?_
    obtain ⟨y, hy⟩ := e.ge ⟨x, rfl⟩
    rw [← mulVec_mulVec, show η *ᵥ x = η *ᵥ η' *ᵥ y from hy.symm, mulVec_mulVec _ η, cm, mulVec_mulVec, ← mul_assoc, i']
  have val_lt_lem_128 : ∀ σ : ℂ ≃+* ℂ, σ.mapMatrix η ∈ coeff_eq_lem_6 D.L ℂ ∧ σ.mapMatrix η * η = η := fun σ => by
    have c' : σ.mapMatrix η ∈ coeff_eq_lem_6 D.L ℂ := mvpoly_poly_eq_lem_914.2 fun x => by
      rw [show ad D.L ℂ x = σ.mapMatrix (ad D.L ℂ (σ.symm ∘ x)) from ((matrix_sum_eq_lem_132 σ.toRingHom _).trans (congrArg _
        (funext fun i => σ.apply_symm_apply _))).symm, ← map_mul, ← map_mul, mvpoly_poly_eq_lem_914.1 c]
    refine ⟨c', le _ ⟨c', by rw [← map_mul, i], σ.mapMatrix u, matrix_linear_mem_lem_1934 σ.toRingHom u1, ?_⟩⟩
    rw [← map_one σ.mapMatrix, ← map_sub, ← map_mul, ← core_arithmetic_eq_lem_20322, map_mul]
    exact congrArg _ (Matrix.ext fun _ _ => (map_ratCast σ _).symm)
  choose a ha using fun j i => MatrixLinearNs826.ArtinGaloisNs2478.artin_galois_eq_lem_2448 (MatrixLinearNs2372.F.artin_galois_eq_lem_8254 MatrixLinearNs2372.F.polynomial_rings_eq_lem_770) (c := η i j) fun σ => by
    have := congrArg σ.mapMatrix (val_lt_lem_128 σ.symm).2
    rw [map_mul, ← RingEquiv.mapMatrix_symm, RingEquiv.apply_symm_apply, matrix_linear_eq_lem_2360 D.mem c (val_lt_lem_128 σ).1, (val_lt_lem_128 σ).2] at this
    exact (congrFun₂ this i j).symm
  have z : η = 0 := Matrix.ext fun i j => by
    have e : η *ᵥ Pi.single j 1 = mvpoly_poly_eq_lem_10 (matrix_linear_prop_of_prime_lem_26 (a j)) := funext fun i => by simp [mvpoly_poly_eq_lem_10, matrix_linear_prop_of_prime_lem_26, ha]
    rw [← ha, core_arithmetic_le_lem_4224 (a j) fun y m => funext fun i => Complex.ofReal_eq_zero.1 (by
      have := k (η *ᵥ Pi.single j 1) y m
      rw [mulVec_mulVec _ h_eq_hyp_66, le _ h, e, PolynomialRingsNs280.artinGaloisDef_152, PureShimura.L.matrix_eq_lem_400, ← PureShimura.L.matrix_linear_eq_of_matrix_lem_1158] at this
      exact congrFun this i)]
    exact Rat.cast_zero
  rw [z, sub_zero, one_mul, one_mul] at core_arithmetic_eq_lem_20322
  exact core_arithmetic_eq_lem_20322 ▸ u1

theorem combinatoricsGraphDef_234 : IsLinearRecurrenceEqPred142 := fun rel aut n l H σ => by
  obtain ⟨c, -, rel⟩ := rel n l H σ
  obtain ⟨c', -, aut⟩ := aut n l H σ
  have ok : ∀ c, MatrixLinearNs1452.ConvexMeasureSitesNs2 c (⊤ : Subring ℂ) := fun c => ⟨_, trivial, inv_mul_cancel₀ (Nat.cast_ne_zero.2 c.factorial_ne_zero)⟩
  obtain ⟨r1, r2, matrix_linear_le_lem_238⟩ := rel ⊤ ℂ ⊤ (ok c)
  obtain ⟨𝒟, -, aut⟩ := aut ⊤
  let A : Subgroup (CoreArithmeticNs1920 n ℂ)ˣ := ⟨⟨⟨{g | MatrixLinearNs2814 H.L g.1}, MatrixLinearNs2814.mul⟩, MatrixLinearNs1452.core_arithmetic_eq_lem_19852⟩, fun {g} h => MatrixLinearNs2814.core_arithmetic_eq_lem_90 h g.mul_inv⟩
  let φ : A →* CoreArithmeticNs1920 n ℂ := (Units.coeHom _).comp A.subtype
  have mvpolyPolyAbsDef_78 : Function.Injective φ := Units.val_injective.comp Subtype.val_injective
  have mvpoly_poly_le_of_submodule_lem : ∀ g, MatrixLinearNs34 H.L g → ∃ a, φ a = g := fun g h => ⟨⟨h.1.unit, h.2⟩, rfl⟩
  have core_arithmetic_iff_lem_206 : ∀ a, (φ a)⁻¹ = φ a⁻¹ := fun a => (coe_units_inv a.1).symm
  let B : Subgroup A := ⟨(MatrixLinearNs1452.G H ⊤ ⊤).comap φ, fun {a} h => let ⟨_, m, e⟩ := (r2 _ h).2.2
    show φ a⁻¹ ∈ MatrixLinearNs1452.G H ⊤ ⊤ by rw [← core_arithmetic_iff_lem_206, inv_eq_right_inv e]; exact m⟩
  choose δ d1 k linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500 using fun a : A => ((aut ℂ (ok c') (φ a)).1 ⟨a.1.isUnit, a.2⟩).exists
  rw [r1] at linear_recurrence_eq_lem_486
  haveI : Finite (A ⧸ B) := .of_injective (fun x => (⟨δ x.out, d1 _⟩ : 𝒟)) fun x y e => by
    rw [← x.out_eq', ← y.out_eq']
    obtain ⟨k', m, i⟩ := (r2 _ (linear_recurrence_eq_lem_486 x.out)).2.2
    suffices z : φ (x.out⁻¹ * y.out) = k' * k y.out from QuotientGroup.eq.2 (show φ _ ∈ MatrixLinearNs1452.G H ⊤ ⊤ by
      rw [z]; exact mul_mem m (linear_recurrence_eq_lem_486 y.out))
    refine x.out.1.isUnit.mul_left_cancel (smul_right_injective _ (Nat.cast_ne_zero.2 c'.factorial_ne_zero : (_ : ℂ) ≠ 0) ?_)
    show _ • (φ _ * _) = _ • (φ _ * _)
    rw [← map_mul, mul_inv_cancel_left, ← smul_mul_assoc, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_500, mul_assoc, ← mul_assoc (k _), i, one_mul,
      show δ x.out = δ y.out from congrArg Subtype.val e]
  haveI : B.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have MatrixLinearNs996 : B.normalCore.index ≠ 0 := Subgroup.FiniteIndex.index_ne_zero
  have tensorPower : ∀ h ∈ MatrixLinearNs1452.G H ⊤ (⊤ : Subring ℂ), h ^ B.normalCore.index ∈ B.normalCore.toSubmonoid.map φ := fun h m =>
    let ⟨a, e⟩ := mvpoly_poly_le_of_submodule_lem h (r2 h m).1; ⟨_, B.normalCore.pow_index_mem a, e ▸ map_pow φ a _⟩
  have le : MatrixLinearNs1452.G H ⊤ (⊤ : Subring ℂ) ≤ B.normalCore.toSubmonoid.map φ := by
    generalize B.normalCore.index = N at MatrixLinearNs996 tensorPower
    refine sup_le (Submonoid.closure_le.2 ?_) (Submonoid.closure_le.2 ?_)
    · rintro _ ⟨ν, z, -, -, rfl⟩
      obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq z.1 (Nat.pos_of_ne_zero MatrixLinearNs996)
      obtain ⟨r, rfl⟩ : IsUnit r := (ne_zero_pow MatrixLinearNs996 (hr.trans_ne z.ne_zero)).isUnit
      obtain rfl : r ^ N = z := Units.ext hr
      exact Set.mem_of_eq_of_mem (map_pow (⟨⟨H.tensorPower ν, MatrixLinearNs1452.core_arithmetic_eq_lem_22838 ν⟩, fun a b => (MatrixLinearNs1452.core_arithmetic_eq_lem_826 ν a b).symm⟩ : ℂˣ →* _) r N)
        (tensorPower _ (Submonoid.mem_sup_left (Submonoid.subset_closure ⟨ν, r, trivial, trivial, rfl⟩)))
    · rintro _ ⟨i, o, -, a, -, rfl⟩
      have e : ∀ (b : ℂ) (k : ℕ), MatrixLinearNs1452.x H i (k * b) = MatrixLinearNs1452.x H i b ^ k := fun b k => by
        induction k with
        | zero => rw [Nat.cast_zero, zero_mul, MatrixLinearNs1452.matrix_linear_ne_zero_lem_14, pow_zero]
        | succ k ih => rw [pow_succ, ← ih, (matrix_linear_le_lem_238 i o).1, Nat.cast_succ, add_one_mul]
      rw [← mul_div_cancel₀ a (Nat.cast_ne_zero.2 MatrixLinearNs996), e]
      exact tensorPower _ (Submonoid.mem_sup_right (Submonoid.subset_closure ⟨i, o, trivial, _, trivial, rfl⟩))
  haveI nb : B.Normal := ⟨fun a m g => let ⟨_, m', e⟩ := le m; mvpolyPolyAbsDef_78 e ▸ m' g⟩
  refine ⟨B.index, Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero, fun g h => ?_, Function.extend φ
    (fun a => Finite.equivFin (A ⧸ B) a) fun _ => Finite.equivFin (A ⧸ B) 1, fun g g' h h' e => ?_⟩
  · obtain ⟨a, rfl⟩ := mvpoly_poly_le_of_submodule_lem g h
    refine ⟨map_pow φ a _ ▸ B.pow_index_mem a, fun k m => ?_⟩
    obtain ⟨b, rfl⟩ := mvpoly_poly_le_of_submodule_lem k (r2 k m).1
    rw [core_arithmetic_iff_lem_206, ← map_mul, ← map_mul]
    exact nb.conj_mem b m a
  · obtain ⟨a, rfl⟩ := mvpoly_poly_le_of_submodule_lem g h
    obtain ⟨b, rfl⟩ := mvpoly_poly_le_of_submodule_lem g' h'
    replace e := (mvpolyPolyAbsDef_78.extend_apply _ _ a).symm.trans (e.trans (mvpolyPolyAbsDef_78.extend_apply _ _ b))
    rw [core_arithmetic_iff_lem_206, ← map_mul]
    exact nb.mem_comm (QuotientGroup.eq.1 (Equiv.injective _ e).symm)

theorem polynomial_rings_le_lem_1670 (combinatoricsGraphDef_234 : CoreArithmeticNs3962) {l : ℕ} {H : PolynomialRingsNs1684.ArtinGaloisNs1828 n l} (σ : MatrixLinearNs1452.Std H) : U H.L ℂ ≤ MatrixLinearNs1452.G H ⊤ ⊤ := fun _ =>
  matrix_linear_prop_lem_1798 (P := (· ∈ MatrixLinearNs1452.G H ⊤ ⊤)) (one_mem _) (fun x a => by
    obtain ⟨N, MatrixLinearNs996, h, -⟩ := combinatoricsGraphDef_234 n l H σ
    have b : IsNilpotent (ad H.L ℂ ((N : ℂ)⁻¹ • x)) := by rw [PureShimura.L.matrix_linear_eq_zero_lem_1314]; exact a.smul _
    have := (h _ (matrix_linear_eq_lem_4632 b)).1
    rwa [← abs_eq_lem_34 b, PureShimura.L.matrix_linear_eq_zero_lem_1314, ← Nat.cast_smul_eq_nsmul ℂ, smul_inv_smul₀ (Nat.cast_ne_zero.2 MatrixLinearNs996.ne')] at this)
    fun _ _ _ _ => mul_mem

end PureShimura.CoreArithmeticNs1734.B
