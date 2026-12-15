import Proofs.ArtinGalois.ArtinGaloisNs1022CoreArithmeticLe
import Proofs.LinearRecurrence.MatrixLinearNs1342IntegralExists
import Proofs.LinearRecurrence.MatrixLinearNs1342SubmoduleProdExists

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.MatrixLinearNs1292.ArtinGaloisNs1022
open PureShimura Matrix Finset PolynomialRingsNs274 K K.P
open PureShimura.MatrixLinearNs1342 hiding CoreArithmeticNs3798 ArtinGaloisNs842 PolynomialRingsNs8 ArtinGaloisNs2632 ConvexMeasureSitesNs

section
variable {S : K.Sc} {j : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {M N : CombinatoricsGraphNs978 ι}
theorem matrix_linear_eq_lem_10834 {r : ℕ} {A : MatrixLinearNs942 r} {ϖ v : IsMvpolyPolyEqPred104 r} {s : Finset (IsMvpolyPolyEqPred104 r)} {col} : CoreArithmeticNs3798 (S.convex_measure_le_lem_54 j) (zmodDef_102 A ϖ s col v) := fun p q => by
  rw [zmodDef_102, of_apply]
  split_ifs
  exacts [poly_coeff_eq_zero_lem_24 (S.abs_lt_lem_418 j) 1 (by omega) (by rw [sumDef_8, show ∀ z : ℂ, z ^ 4 = z * z * (z * z) from fun z => by ring, polynomial_rings_not_lem_24]; simp), artin_galois_eq_lem_252]
omit [Fintype ι] in
theorem idealDef_4 : CoreArithmeticNs3798 (S.convex_measure_le_lem_54 j) (1 : CombinatoricsGraphNs978 ι) := fun p q => by rw [one_apply]; split_ifs; exacts [matrix_linear_le_lem_2040, artin_galois_eq_lem_252]
theorem polynomial_rings_eq_lem_6798 {σ : Type} [Fintype σ] (a : Fintype.card σ ≤ S.convex_measure_le_lem_54 1) (b : Fintype.card ι ≤ S.convex_measure_le_lem_54 1) (f : ι → ι → σ) {R : ℕ} (l : S.convex_measure_le_lem_54 4 ≤ R) :
    MatrixLinearNs466 R (of fun p q => MvPolynomial.X (f p q) : Matrix ι ι (MvPolynomial σ ℤ)).det := by
  have : PureShimuraBounds.PolynomialRingsNs8 R (of fun p q => MvPolynomial.X (f p q) : Matrix ι ι (MvPolynomial σ ℤ)).det := by
    rw [det_apply']
    refine polynomial_rings_eq_lem_1320 (mvpoly_poly_card_le_lem_42 (R := S.convex_measure_le_lem_54 3) ?_ fun e _ => polynomial_rings_eq_lem_1320 (polynomial_rings_eq_lem_1784 (R := S.convex_measure_le_lem_54 2) (a.trans S.up) ?_ (polynomial_rings_eq_lem_1320 (card_prod_mem_lem_46 a b
      fun i _ => mvpoly_poly_eq_lem_2430 (IsCoreArithmeticEqPred2 (S.abs_lt_lem_418 1)) _) (S.matrix_linear_le_lem_32 1 8)) (IsCoreArithmeticEqPred2 (S.abs_lt_lem_418 2))) (S.matrix_linear_le_lem_32 2 8)) ((S.matrix_linear_le_lem_32 3 4).trans l)
    · rw [card_univ, Fintype.card_perm]
      exact ((Nat.factorial_le b).trans (polynomial_rings_le_lem_838 _)).trans ((S.matrix_linear_le_lem_32 1 1).trans S.up)
    · rw [← map_intCast (MvPolynomial.C : ℤ →+* MvPolynomial σ ℤ)]
      exact mvpoly_poly_le_lem_318 (polynomial_rings_le_of_abs_lem_8 (by rw [Int.abs_eq_natAbs, Int.units_natAbs]; exact Int.ofNat_le.2 (IsCoreArithmeticEqPred2 (S.abs_lt_lem_418 2))) (IsCoreArithmeticEqPred2 (S.abs_lt_lem_418 2)))
  exact ⟨this.1, fun m => by simpa using ((MatrixLinearNs2644.norm_le_lem_130 R _ (coeff_ne_zero_lem_18 (Int.castRingHom ℂ) (this.2 m))).2.2.2.2.2.2 _ (Rat.cast_intCast _).symm).2⟩
variable (c : ∀ j, #(univ : Finset ι) ≤ S.convex_measure_le_lem_54 j)
include c
omit [DecidableEq ι] in
theorem matrix_linear_eq_lem_8150 (a : CoreArithmeticNs3798 (S.convex_measure_le_lem_54 j) M) (b : CoreArithmeticNs3798 (S.convex_measure_le_lem_54 j) N) : CoreArithmeticNs3798 (S.convex_measure_le_lem_54 (j + 2)) (M * N) := fun p q => matrix_linear_le_lem_2338 (c _) fun k _ => core_arithmetic_le_lem_90 (a p k) (b k q)
theorem matrix_linear_eq_lem_8658 {d : ℝ} {u : ℚ} (a : PolynomialRingsNs410 (S.convex_measure_le_lem_54 6) (d : ℂ)) (b : PolynomialRingsNs410 (S.convex_measure_le_lem_54 6) (u : ℂ)) (y : CoreArithmeticNs3798 (S.convex_measure_le_lem_54 6) M) : CoreArithmeticNs3798 (S.convex_measure_le_lem_54 12) (IsCoreArithmeticLePred110 d u M) := fun p q =>
  mvpoly_poly_coeff_ne_zero_lem (j := 11) (idealDef_4 p q) (core_arithmetic_le_lem_90 (j := 10) (core_arithmetic_le_lem_90 (j := 9) (up (core_arithmetic_le_lem_90 (polynomial_rings_eq_lem_2 (c := 2) (IsCoreArithmeticEqPred2 (S.abs_lt_lem_418 _))) b)) (poly_coeff_nat_deg_ne_zero_lem (mvpoly_poly_coeff_ne_zero_lem (j := 8) matrix_linear_le_lem_2040 (core_arithmetic_le_lem_90 (j := 7) (up a)
    (mvpoly_poly_submodule_iff_lem_2 b (IsCoreArithmeticEqPred2 (S.abs_lt_lem_418 _))))))) (mvpoly_poly_coeff_ne_zero_lem (j := 9) (up (y p q)) (core_arithmetic_le_lem_90 (j := 8) (up b) (matrix_linear_eq_lem_8150 c y y p q))))
end
variable {F G : Sc}
theorem matrix_linear_ne_zero_lem_198 (hG : ArtinGaloisNs3068 F G) : IsMvpolyPolyTotDegExistsPred44 G := by
  intro r A ϖ s col E η μ w hη _ R b l
  have val_fld_3528 : ∀ i, (η i : ℂ) ≠ 0 := fun i => Complex.ofReal_ne_zero.2 (left_ne_zero_of_mul (hη i).2.ne')
  have c : #s ≤ G R := (card_le_card_of_injOn (t := Fintype.piFinset fun _ => Icc (-1 : ℤ) 1) (wt A ϖ) (fun m a =>
    Fintype.mem_piFinset.2 fun i => mem_Icc.2 (abs_le.1 (w.IsMvpolyPolyCardExistsPred10 m a i))) fun m _ m' _ e => sub_eq_zero.1 (by_contra fun d => by
      have := w.pos _ d
      rw [mulVec_sub, ← w.polynomial_rings_eq_lem_7108, ← w.polynomial_rings_eq_lem_7108, sub_right_injective e, sub_self, dotProduct_zero] at this
      exact this.false)).trans (le_trans (by simp) ((artin_galois_le_of_nat_deg_lem (a := 3) ((IsCoreArithmeticEqPred2 b).trans (Nat.le_add_right _ _))
        (l.trans (Nat.le_add_right _ _))).trans (((coreArithmeticDef_1832 hG.1 b).matrix_linear_le_lem_32 0 1).trans (fin hG b 1))))
  refine ⟨c, fun p a i => ?_, fun I I' β t i => ?_⟩
  · obtain ⟨u, v⟩ := w.propIndicator (P := fun m => (∀ i, 0 ≤ m i) ∧ ∑ i, m i ≤ #{m' ∈ s | ∑ i, m' i < ∑ i, m i}) (by simp) (fun m a i _ k =>
      ⟨fun j => add_nonneg (k.1 j) (by rw [Pi.single_apply]; split_ifs <;> simp), by
        have e : ∑ j, (m + Pi.single i 1 : IsMvpolyPolyEqPred104 r) j = ∑ j, m j + 1 := by simp [sum_add_distrib]
        rw [e]
        exact k.2.trans_lt (Int.ofNat_lt.2 (card_lt_card ⟨monotone_filter_right _ fun _ _ h => by omega,
          fun h => (mem_filter.1 (h (mem_filter.2 ⟨a, by omega⟩))).2.false⟩))⟩) p a
    rw [abs_of_nonneg (u i)]
    exact (single_le_sum (fun j _ => u j) (mem_univ i)).trans (v.trans (Int.ofNat_le.2 ((card_filter_le _ _).trans c)))
  clear c
  obtain ⟨-, cn⟩ := t.sub i
  obtain ⟨_, ⟨σ, rfl⟩, m0, -⟩ := t.nd i
  let g := (I' i).orderEmbOfFin rfl
  have g1 : ∀ a, g a ∈ I' i := orderEmbOfFin_mem _ _
  have g2 : ∀ j ∈ I' i, ∃ a, g a = j := fun j a => (range_orderEmbOfFin _ rfl).ge a
  have re := fun a => w.matrix_linear_eq_zero_lem_142 (g1 a)
  refine ⟨_, A.submatrix g g, fun a => zmodDef_102 A ϖ s col (Pi.single (g a) 1), fun a => -(η (g a) : ℂ)⁻¹, fun τ a => μ τ (g a),
    fun a => matrix_linear_eq_lem_10834 (S := coreArithmeticDef_1832 hG.1 b) (j := 0), cn.1,
    by rw [transpose_submatrix, w.sym], (PosDef.of_dotProduct_mulVec_pos w.sym w.pos).submatrix g.injective, fun S ⟨a, b⟩ c => ?_,
    ⟨σ, fun z => ?_⟩, fun a => ⟨w.two _, w.matrix_linear_ne_zero_lem_226 _, matrix_linear_eq_lem_13346 E, ?_, fun τ => by rw [matrix_linear_eq_lem_9760, single_dotProduct, one_mul], fun b =>
      ⟨fun n => ⟨w.neg _ _ (g.injective.ne n), ?_⟩, ?_⟩⟩, ⟨w.sum_eq_lem_6, fun a => w.submodule_lt_lem.1.2 _ (g1 a)⟩,
    fun W h => w.submodule_lt_lem.2 ⟨h.1, fun j a => let ⟨b, e⟩ := g2 j a; e ▸ h.2 b⟩⟩
  · classical
    have := (cn.2 {j ∈ I' i | ∃ a ∈ S, g a = j} (filter_subset _ _) ⟨_, mem_filter.2 ⟨g1 a, a, b, rfl⟩⟩ fun j u k v z => by
      obtain ⟨-, a, b, rfl⟩ := mem_filter.1 u
      obtain ⟨d, rfl⟩ := g2 k v
      exact mem_filter.2 ⟨v, d, c a b d z, rfl⟩).ge
    exact Set.eq_univ_of_forall fun a => let ⟨_, _, u, e⟩ := mem_filter.1 (this (g1 a)); g.injective e ▸ u
  · obtain ⟨j, a, b⟩ := m0
    obtain ⟨d, rfl⟩ := g2 j a
    exact b (congrFun z d)
  · rw [matrix_prod_ne_zero_lem, prod_eq_lem_324 val_fld_3528, smul_smul, prod_eq_single (g a) (fun j _ n => by simp [n]) (by simp)]
    simp [val_fld_3528]
  · have := w.neg _ _ (g.injective.ne n)
    have e : Pi.single (g a) 1 ⬝ᵥ A *ᵥ -Pi.single (g b) 1 = -A (g a) (g b) := by simp [mulVec_neg]
    have k := w.matrix_linear_le_of_matrix_lem_2 (re a) (re b).mvpoly_poly_eq_lem_14 (by omega)
    rw [if_neg (by omega), zero_smul, sub_eq_zero] at k
    simp only [w.MatrixLinearNs312, Matrix.mul_smul, Matrix.smul_mul, k]
  · simp only [w.matrix_linear_eq_lem_8816 (re b), w.MatrixLinearNs1970, w.deriv_eq_zero_lem, Int.cast_smul_eq_zsmul]
    simp

theorem IsAbsExistsPred256 (hG : ArtinGaloisNs3068 F G) : IsMatrixLinearExistsPred360 G := by
  intro r A ϖ s col E η μ w hη IsMvpolyPolyCardExistsPred10 R I I' β π h_le_hyp_9428 _ zmodDef_400 hR t
  classical
  have val_fld_3528 : ∀ i, (η i : ℂ) ≠ 0 := fun i => Complex.ofReal_ne_zero.2 (left_ne_zero_of_mul (hη i).2.ne')
  let c : IsMvpolyPolyEqPred104 r → ℝ := fun b => (∏ i, η i ^ b i)⁻¹
  let Y := fun b => zmodDef_102 A ϖ s col b - (c b : ℂ) • (zmodDef_102 A ϖ s col b)ᵀ
  have c0 : ∀ b ∈ β, 0 < c b := fun b m => inv_pos.2 (by
    have := prod_pos (s := univ) fun i _ => zpow_pos (hη i).2 (b i)
    simp only [mul_zpow, prod_mul_distrib, ← _root_.zpow_mul] at this
    rwa [MatrixLinearNs1342.abs_sum_prod_mem_lem, show ∑ i, _ = _ from (dotProduct_comm _ _).trans
      ((t.IsAbsExistsPred256 b m).2.1 _ ⟨_, rfl⟩), zpow_zero, mul_one] at this)
  have x1 := fun b m => w.abs_eq_zero_lem_334 (t.IsAbsExistsPred256 b m).1
  have core_arithmetic_le_lem_5742 : ∀ b ∈ β, zmodDef_102 A ϖ s col b * ((zmodDef_102 A ϖ s col b)ᵀ * zmodDef_102 A ϖ s col b) = zmodDef_102 A ϖ s col b := fun b m => by
    rw [← mul_assoc, (x1 b m).1, idealSumDef, mvpoly_poly_tot_deg_le_lem (d' := fun _ => 1) fun p q e => if_pos (by
      simpa using (w.up (t.IsAbsExistsPred256 b m).1 p.2).1.1 (e ▸ q.2)), diagonal_one, mul_one]
  have core_arithmetic_le_lem_5916 : ∀ b ∈ β, (zmodDef_102 A ϖ s col b)ᵀ * (zmodDef_102 A ϖ s col b)ᵀ = 0 := fun b m => by rw [← transpose_mul, (x1 b m).2.2, transpose_zero]
  have y2 : ∀ b ∈ β, Y b * Y b = -(c b : ℂ) • matrix_linear_le_lem_12 fun p : s => (b ⬝ᵥ wt A ϖ p) ^ 2 := fun b m => by
    simp only [Y, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, x1 b m, core_arithmetic_le_lem_5916 b m, smul_zero, zero_sub, sub_zero, neg_smul]
    rw [← neg_add', ← smul_add, idealSumDef, idealSumDef, diagonal_add]
    refine congrArg (fun d => -((c b : ℂ) • diagonal d)) (funext fun p => ?_)
    obtain ⟨-, a, b⟩ := w.up (t.IsAbsExistsPred256 b m).1 p.2
    simp only [mem_filter, mem_univ, true_and]
    generalize _ ⬝ᵥ wt A ϖ p.1 = x at a b
    interval_cases x <;> simp
  have h_val_hyp_172 : ∀ b ∈ β, Y b * (Y b * Y b) = -(c b : ℂ) • Y b := fun b m => by
    have a := (x1 b m).2.2
    have d := congrArg transpose (core_arithmetic_le_lem_5742 b m)
    simp only [transpose_mul, transpose_transpose, mul_assoc] at d
    simp only [Y, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, a, core_arithmetic_le_lem_5742 b m, core_arithmetic_le_lem_5916 b m, d, ← mul_assoc (zmodDef_102 A ϖ s col b) (zmodDef_102 A ϖ s col b),
      ← mul_assoc (zmodDef_102 A ϖ s col b)ᵀ (zmodDef_102 A ϖ s col b)ᵀ, zero_mul, mul_zero]
    module
  have absDef_186 : ∀ b ∈ β, ∀ b' ∈ β, b ≠ b' → Y b * Y b' = Y b' * Y b := fun b m b' m' n => by
    have k : ∀ u v, MatrixLinearNs1342.ArtinGaloisNs2632 A I u → MatrixLinearNs1342.ArtinGaloisNs2632 A I v → u ⬝ᵥ A *ᵥ v = 0 → Commute (zmodDef_102 A ϖ s col u) (zmodDef_102 A ϖ s col v) := fun u v a a' e =>
      sub_eq_zero.1 ((w.matrix_linear_le_of_matrix_lem_2 a a' (by omega)).trans (by simp [e]))
    have e := (t.IsAbsExistsPred256 b m).2.2.2 b' m' n
    have a := (t.IsAbsExistsPred256 b m).1
    have a' := (t.IsAbsExistsPred256 b' m').1
    simp only [Y, w.MatrixLinearNs312]
    exact ((k _ _ a a' e).sub_right (((k _ _ a a'.mvpoly_poly_eq_lem_14 (by simp [mulVec_neg, e])).smul_right _).smul_right _)).sub_left
      ((((k _ _ a.mvpoly_poly_eq_lem_14 a' (by simp [e])).sub_right (((k _ _ a.mvpoly_poly_eq_lem_14 a'.mvpoly_poly_eq_lem_14 (by simp [mulVec_neg, e])).smul_right _).smul_right
        _)).smul_left _).smul_left _)
  have core_arithmetic_eq_lem_15772 : ∀ {M N : CombinatoricsGraphNs978 s}, IsMatrixMemPred10 E M → IsMatrixMemPred10 E N → IsMatrixMemPred10 E (M * N) := fun a b p q => sum_mem fun k _ => mul_mem (a p k) (b k q)
  have h_step_hyp_49314 : IsMatrixMemPred10 E (1 : CombinatoricsGraphNs978 s) := fun p q => by rw [one_apply]; split_ifs; exacts [one_mem _, zero_mem _]
  let S := sum_eq_lem_62 0 h_le_hyp_9428
  have cs : ∀ j, #(univ : Finset s) ≤ S.convex_measure_le_lem_54 j := fun j => (card_univ.trans (Fintype.card_coe s)).trans_le (zmodDef_400.trans (S.up j.zero_le))
  have : Nonempty s := ⟨⟨0, w.z.1⟩⟩
  choose! pp qq polynomialRingsDef_1072 using fun b (m : b ∈ β) => w.matrix_linear_eq_lem_120 (t.IsAbsExistsPred256 b m).1
  have prop_fld_1360 : S.convex_measure_le_lem_54 (12 + 2 * #β) ≤ G R := by
    have a : #β ≤ #((univ : Finset s) ×ˢ (univ : Finset s)) := card_le_card_of_injOn (fun b => (pp b, qq b)) (fun _ _ => by simp)
      fun b m b' m' e => by
        obtain ⟨e1, e2⟩ := Prod.mk.inj e
        exact add_left_cancel ((polynomialRingsDef_1072 b m).symm.trans (by rw [e1, e2, polynomialRingsDef_1072 b' m']))
    rw [card_product] at a
    have a' := a.trans (tensor_liouville_le_lem_8 (x := R) (cs 0) (cs 0))
    have mvpoly_poly_eq_lem_1986 : 65536 ≤ tensorPower R := h_le_hyp_9428.trans (matrix_linear_exists_lem_1464 R)
    have polynomial_rings_eq_lem_4406 := matrix_linear_exists_lem_1464 R
    exact (polynomial_rings_le_lem_586 4 _ _).trans ((ack_le_ack (by omega) (le_trans (by omega : R + (12 + 2 * #β) ≤ 4 * tensorPower R) ((tensor_liouville_le_lem_8 (a := 4) (by omega) le_rfl).trans
      ((coreArithmeticDef_1832 hG.1 h_le_hyp_9428).matrix_linear_le_lem_32 0 2)))).trans ((polynomial_rings_le_lem_12 hG.1 _).trans (((coreArithmeticDef_1832 hG.1 h_le_hyp_9428).computable_eq_lem_30 1).ge.trans (fin hG h_le_hyp_9428 2))))
  have sY : ∀ b ∈ β, ∀ u : ℚ, (∃ k ≤ 80 * (Fintype.card s * Fintype.card s), (u : ℂ) = k) →
      CoreArithmeticNs3798 (S.convex_measure_le_lem_54 12) (IsCoreArithmeticLePred110 (c b) u (Y b)) ∧ CoreArithmeticNs3798 (S.convex_measure_le_lem_54 12) (IsCoreArithmeticLePred110 (c b) u (-Y b)) := fun b m u ⟨k, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩ => by
    have e : (c b : ℂ) = (∏ i, (η i : ℂ) ^ (pp b).1 i) * (∏ i, (η i : ℂ) ^ (qq b).1 i)⁻¹ := by
      simp only [c, polynomialRingsDef_1072 b m, Pi.add_apply, zpow_add₀ (val_fld_3528 _), prod_mul_distrib, mul_inv,
        mul_inv_cancel_left₀ (prod_ne_zero_iff.2 fun i _ => zpow_ne_zero ((pp b).1 i) (val_fld_3528 i))]
      push_cast; rfl
    have c1 : PolynomialRingsNs410 (S.convex_measure_le_lem_54 1) (c b : ℂ) := by rw [e]; exact core_arithmetic_le_lem_90 (j := 0) (hR (pp b)) (poly_coeff_nat_deg_ne_zero_lem (hR (qq b)))
    have u1 : PolynomialRingsNs410 (S.convex_measure_le_lem_54 1) (u : ℂ) := linear_recurrence_eq_lem_500 ▸ polynomial_rings_eq_lem_2 (linear_recurrence_eq_lem_486.trans ((tensor_liouville_le_lem_8 ((IsCoreArithmeticEqPred2 h_le_hyp_9428).trans (matrix_linear_exists_lem_1464 R)) (tensor_liouville_le_lem_8 (cs 0) (cs 0))).trans (S.matrix_linear_le_lem_32 0 2)))
    have core_arithmetic_le_lem_1694 : CoreArithmeticNs3798 (S.convex_measure_le_lem_54 4) (Y b) := fun p q => artin_galois_le_lem_2234 (matrix_linear_eq_lem_10834 p q) (core_arithmetic_le_lem_90 c1 (matrix_linear_eq_lem_10834 q p))
    exact ⟨matrix_linear_eq_lem_8658 cs (up c1) (up u1) fun p q => up (core_arithmetic_le_lem_1694 p q), matrix_linear_eq_lem_8658 cs (up c1) (up u1) fun p q => (congrArg _ (zero_sub _)).mp (artin_galois_le_lem_2234 artin_galois_eq_lem_252 (core_arithmetic_le_lem_1694 p q))⟩
  clear polynomialRingsDef_1072
  obtain ⟨K, K', sumDef_80, ⟨linear_recurrence_eq_lem_476, linear_recurrence_eq_lem_486⟩, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320, linear_recurrence_eq_lem_844, linear_recurrence_eq_lem_372⟩ : ∃ K K' : CombinatoricsGraphNs978 s, (CoreArithmeticNs3798 (S.convex_measure_le_lem_54 (12 + 2 * #β)) K ∧ CoreArithmeticNs3798 (S.convex_measure_le_lem_54 (12 + 2 * #β)) K') ∧ (K * K' = 1 ∧ IsMatrixMemPred10 E K ∧ IsMatrixMemPred10 E K' ∧ Kᴴ * diagonal (fun p : s =>
      ∏ i, (η i : ℂ) ^ p.1 i) * K = diagonal fun p : s => ∏ i, (η i : ℂ) ^ p.1 i) ∧
      (∀ I₁, I ⊆ I₁ → MatrixLinearNs1342.MatrixLinearNs1586 (complexAnalyticDef_6 A ϖ s col I₁) K K' ∧ MatrixLinearNs1342.MatrixLinearNs1586 (complexAnalyticDef_6 A ϖ s col I₁) K' K) ∧
      (∀ T, ((∀ b ∈ β, T * Y b = Y b * T) → T * K = K * T) ∧ ((∀ b ∈ β, T * Y b = -Y b * T) → T * K = K' * T)) ∧
      (∀ Z, K ^ 4 * Z = Z * K ^ 4 → ∀ b ∈ β, Y b * Z = Z * Y b) ∧ ∀ Z : CombinatoricsGraphNs978 s, K ^ 4 * Z = Z → K * Z = Z ∧ ∀ b ∈ β, Y b * Z = 0 := by
    have IsMvpolyPolyCoeffNeZeroPred := fun b m => (t.IsAbsExistsPred256 b m).1
    clear y2 prop_fld_1360
    replace x1 := fun b m => (x1 b m).2.2
    clear t
    induction β using Finset.induction with
    | empty => exact ⟨1, 1, ⟨idealDef_4, idealDef_4⟩, ⟨by simp, h_step_hyp_49314, h_step_hyp_49314, by simp⟩, by simp [MatrixLinearNs1342.MatrixLinearNs1586], by simp⟩
    | insert b β n ih =>
      simp only [forall_mem_insert] at c0 x1 core_arithmetic_le_lem_5742 core_arithmetic_le_lem_5916 h_val_hyp_172 IsMvpolyPolyCoeffNeZeroPred sY ⊢
      obtain ⟨G, G', subsetLogPrice, ⟨matrixLinearDef_936, g1, g2, coreArithmeticDef_2204⟩, artin_galois_eq_lem_10278, artin_galois_eq_lem_1364, artin_galois_eq_lem_4184, matrix_linear_eq_lem_266⟩ := ih c0.2 core_arithmetic_le_lem_5742.2 core_arithmetic_le_lem_5916.2 h_val_hyp_172.2
        (fun a m a' m' => absDef_186 a (mem_insert_of_mem m) a' (mem_insert_of_mem m')) sY.2 IsMvpolyPolyCoeffNeZeroPred.2 x1.2
      have cg : Commute (Y b) G := (artin_galois_eq_lem_1364 _).1 fun a m => absDef_186 b (mem_insert_self _ _) a (mem_insert_of_mem m) fun e => n (e ▸ m)
      obtain ⟨u, u0, u1, core_arithmetic_eq_lem_20322⟩ := linear_recurrence_eq_zero_of_card_lem c0.1 h_val_hyp_172.1 matrixLinearDef_936 cg
      have i := matrix_linear_eq_lem_8090 c0.1 h_val_hyp_172.1 u
      have IsSumEqPred54 : (c b : ℂ) ∈ E := by simp only [c]; push_cast; exact inv_mem (prod_mem fun i _ => zpow_mem (hη i).1 _)
      have submoduleDef_44 : (u : ℂ) ∈ E := SubfieldClass.ratCast_mem E u
      have abs_exists_lem_12 : ∀ Y : CombinatoricsGraphNs978 s, IsMatrixMemPred10 E Y → IsMatrixMemPred10 E (IsCoreArithmeticLePred110 (c b) u Y) := fun Y a p q => add_mem (h_step_hyp_49314 p q) (mul_mem (div_mem
        (mul_mem (ofNat_mem E 2) submoduleDef_44) (add_mem (one_mem _) (mul_mem IsSumEqPred54 (pow_mem submoduleDef_44 2)))) (add_mem (a p q) (mul_mem submoduleDef_44 (core_arithmetic_eq_lem_15772 a a p q))))
      have norm_le_lem_508 : IsMatrixMemPred10 E (Y b) := fun p q => sub_mem (matrix_linear_eq_lem_13346 E p q) (mul_mem IsSumEqPred54 (matrix_linear_eq_lem_13346 E q p))
      have c1 : Commute G (IsCoreArithmeticLePred110 (c b) u (Y b)) := matrix_linear_ne_zero_lem_814 u cg.symm
      have c2 : G' * IsCoreArithmeticLePred110 (c b) u (-Y b) = IsCoreArithmeticLePred110 (c b) u (-Y b) * G' := matrix_linear_ne_zero_lem_814 u (by
        rw [← mul_one (G' * _), ← matrixLinearDef_936, ← mul_assoc, mul_assoc G', cg.neg_left.eq, ← mul_assoc, mul_eq_one_comm.1 matrixLinearDef_936, one_mul])
      refine ⟨G * IsCoreArithmeticLePred110 (c b) u (Y b), IsCoreArithmeticLePred110 (c b) u (-Y b) * G', by
        rw [card_insert_of_notMem n]
        exact ⟨matrix_linear_eq_lem_8150 cs subsetLogPrice.1 fun p q => up ((sY.1 u u0).1 p q) le_self_add, matrix_linear_eq_lem_8150 cs (fun p q => up ((sY.1 u u0).2 p q) le_self_add) subsetLogPrice.2⟩,
        ⟨by rw [mul_assoc, ← mul_assoc _ _ G', i, one_mul, matrixLinearDef_936], core_arithmetic_eq_lem_15772 g1 (abs_exists_lem_12 _ norm_le_lem_508),
        core_arithmetic_eq_lem_15772 (abs_exists_lem_12 _ fun p q => neg_mem (norm_le_lem_508 p q)) g2, ?_⟩, fun I₁ l => ?_, fun T => ⟨fun a => ?_, fun a => ?_⟩, fun Z e => ?_, fun Z e => ?_⟩
      · have a := prod_eq_lem_324 (A := A) (ϖ := ϖ) (s := s) (col := col) (v := b) val_fld_3528
        have a' := congrArg transpose a
        rw [transpose_smul, transpose_mul, transpose_mul, transpose_transpose, diagonal_transpose] at a'
        have z : ∏ i, (η i : ℂ) ^ b i ≠ 0 := prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (val_fld_3528 i)
        rw [conjTranspose_mul, mul_assoc _ Gᴴ, mul_assoc, ← mul_assoc _ G, coreArithmeticDef_2204, ← mul_assoc,
          show (IsCoreArithmeticLePred110 (c b) u (Y b))ᴴ = IsCoreArithmeticLePred110 (c b) u (Y b)ᴴ by simp [IsCoreArithmeticLePred110], ← matrix_linear_ne_zero_lem_814 (Y := -Y b) u (by
            simp [Y, c, mul_sub, sub_mul, a, a', smul_smul, z, matrix_prod_ne_zero_lem, show (zmodDef_102 A ϖ s col b)ᵀᴴ = zmodDef_102 A ϖ s col b by rw [← matrix_prod_ne_zero_lem, conjTranspose_conjTranspose]]), mul_assoc,
          mul_eq_one_comm.1 i, mul_one]
      · have a := matrix_linear_prop_lem_872 c0.1 (w.sum_eq_lem_6 _ (mvpoly_poly_mem_lem_184 (IsMvpolyPolyCoeffNeZeroPred.1.mono l))) (w.sum_eq_lem_6 _ (w.submodule_mem_lem_360 (IsMvpolyPolyCoeffNeZeroPred.1.mono l))) x1.1 core_arithmetic_le_lem_5916.1 core_arithmetic_le_lem_5742.1 u
        exact ⟨(artin_galois_eq_lem_10278 I₁ l).1.mul a.1, a.2.mul (artin_galois_eq_lem_10278 I₁ l).2⟩
      · rw [← mul_assoc, (artin_galois_eq_lem_1364 T).1 a.2, mul_assoc, matrix_linear_ne_zero_lem_814 u a.1, mul_assoc]
      · rw [← mul_assoc, (artin_galois_eq_lem_1364 T).2 a.2, mul_assoc, matrix_linear_ne_zero_lem_814 u a.1, ← mul_assoc, c2]
      · refine ⟨u1 Z e, artin_galois_eq_lem_4184 Z (((IsUnit.of_mul_eq_one _ i).pow 4).mul_right_cancel ?_)⟩
        rwa [mul_assoc, mul_assoc, (Commute.pow_right (matrix_linear_ne_zero_lem_814 u (u1 Z e).symm) 4).eq, ← mul_assoc, ← c1.mul_pow]
      · have a : IsCoreArithmeticLePred110 (c b) u (Y b) * Z = Z := by simp [IsCoreArithmeticLePred110, add_mul, mul_assoc, core_arithmetic_eq_lem_20322 Z e]
        have := matrix_linear_eq_lem_266 Z (by simpa only [c1.mul_pow, pow_succ (IsCoreArithmeticLePred110 (c b) u (Y b)), pow_zero, one_mul, mul_assoc, a] using e)
        exact ⟨by rw [mul_assoc, a, this.1], core_arithmetic_eq_lem_20322 Z e, this.2⟩
  have h_step_hyp_51258 := mul_eq_one_comm.1 linear_recurrence_eq_lem_476
  have idealDef_134 : ∀ i π, absMeasurableDef (CoreArithmeticNs3786 s (I' i) π) * K = K' * absMeasurableDef (CoreArithmeticNs3786 s (I' i) π) ∧ absMeasurableDef (CoreArithmeticNs3786 s (I' i) π) * K' = K * absMeasurableDef (CoreArithmeticNs3786 s (I' i) π) := fun i π => by
    refine (fun a => ⟨a, ?_⟩) ((linear_recurrence_eq_lem_320 _).2 fun b m => ?_)
    swap
    · rw [← one_mul (_ * K'), ← linear_recurrence_eq_lem_476, mul_assoc, ← mul_assoc K', ← a, mul_assoc _ K, linear_recurrence_eq_lem_476, mul_one]
    · have a := (t.IsAbsExistsPred256 b m).2.2.1 i
      have a' : Odd (IsPolynomialRingsIffPred48 (I' i) (-b)) := by simpa [IsPolynomialRingsIffPred48] using a
      simp only [Y, w.MatrixLinearNs312, mul_sub, mul_smul_comm, matrix_eq_lem_1894, a.neg_one_zpow, a'.neg_one_zpow, neg_mul, sub_mul, smul_mul_assoc]
      module
  have tt : ∀ U V : Finset s, absMeasurableDef U * absMeasurableDef V = absMeasurableDef V * absMeasurableDef U := fun _ _ => mvpoly_poly_det_exists_lem_2 _ _
  have sq : ∀ b ∈ β, (-c b : ℂ) ≠ 0 := fun b m => neg_ne_zero.2 (Complex.ofReal_ne_zero.2 (c0 b m).ne')
  refine ⟨K, K', fun p q => polynomial_rings_le_lem_1476 (sumDef_80.1 p q) prop_fld_1360, fun p q => polynomial_rings_le_lem_1476 (sumDef_80.2 p q) prop_fld_1360, fun I₁ l => ⟨⟨linear_recurrence_eq_lem_476, linear_recurrence_eq_lem_486⟩, fun σ => ((linear_recurrence_eq_lem_320 _).1 fun b m => ?_).symm, fun X m => ⟨(linear_recurrence_eq_lem_500 I₁ l).1 X m, (linear_recurrence_eq_lem_500 I₁ l).2 X m⟩⟩,
    fun C h => (linear_recurrence_eq_lem_320 C).1 fun b m => h _ (sub_mem (mvpoly_poly_mem_lem_184 (t.IsAbsExistsPred256 b m).1) (Submodule.smul_mem _ _ (w.submodule_mem_lem_360 (t.IsAbsExistsPred256 b m).1))),
    fun σ Z m pp a0 a1 => Matrix.ext fun p q => by_contra fun n => ?_, fun _ tb => ⟨?_, fun V hV => ?_⟩⟩
  · have k : ∀ b : IsMvpolyPolyEqPred104 r, b ⬝ᵥ μ σ = 0 → Commute (zmodDef_102 A ϖ s col b) (matrix_linear_le_lem_12 fun p : s => p.1 ⬝ᵥ μ σ) := fun b e =>
      sub_eq_zero.1 ((matrix_linear_eq_lem_9760 _).trans (by rw [e, zero_smul]))
    have e := (t.IsAbsExistsPred256 b m).2.1 _ ⟨σ, rfl⟩
    simp only [Y, w.MatrixLinearNs312]
    exact ((k b e).sub_left (((k _ (by simp [e])).smul_left _).smul_left _)).symm
  · have e := linear_recurrence_eq_lem_844 Z (card_prod_ne_zero_lem linear_recurrence_eq_lem_476 (idealDef_134 0 _) (idealDef_134 1 _) (tt _ _) (matrix_linear_lt_lem_176 _) (matrix_linear_lt_lem_176 _) a0 a1)
    rw [mul_assoc K', (linear_recurrence_eq_lem_320 Z).1 fun b m => (e b m).symm, ← mul_assoc K', h_step_hyp_51258, one_mul] at a1
    obtain ⟨r1, -, matrix_linear_le_lem_238⟩ := matrix_linear_ne_zero_lem_792 m pp n
    obtain ⟨i, v⟩ := t.tr _ _ ⟨σ, rfl⟩ matrix_linear_le_lem_238 r1 fun b k => by
      have c1 : Z * (Y b * Y b) = Y b * Y b * Z := (Commute.mul_left (e b k) (e b k)).symm
      rw [y2 b k, mul_smul_comm, smul_mul_assoc] at c1
      have c2 := sq_eq_sq_iff_eq_or_eq_neg.1 (matrix_linear_eq_lem_13908 (smul_right_injective _ (sq b k) c1) n)
      have z := (t.IsAbsExistsPred256 b k).2.1 _ ⟨σ, rfl⟩
      have matrix_linear_eq_lem_12938 := w.pos (q.1 - p.1 + b) fun e => r1 (by rw [eq_neg_of_add_eq_zero_left e, neg_dotProduct, z, neg_zero])
      have combinatoricsGraphDef_634 := w.pos (q.1 - p.1 + -b) fun e => r1 (by rw [add_neg_eq_zero.1 e, z])
      rw [w.cont_measurable_norm_eq_lem, matrix_linear_le_lem_238.1, (t.IsAbsExistsPred256 b k).1.1] at matrix_linear_eq_lem_12938
      rw [w.cont_measurable_norm_eq_lem, matrix_linear_le_lem_238.1, (t.IsAbsExistsPred256 b k).1.mvpoly_poly_eq_lem_14.1, mulVec_neg, dotProduct_neg] at combinatoricsGraphDef_634
      rw [w.supp_coeff_eq_lem_16, ← w.absDef_16] at matrix_linear_eq_lem_12938 combinatoricsGraphDef_634 ⊢
      omega
    have := congrFun₂ (Fin.forall_fin_two (p := fun i => absMeasurableDef (CoreArithmeticNs3786 s (I' i) (π i)) * Z = -(Z * absMeasurableDef (CoreArithmeticNs3786 s (I' i) (π i)))).2 ⟨a0, a1⟩ i) p q
    simp only [absMeasurableDef, diagonal_mul, Matrix.neg_apply, mul_diagonal, matrix_linear_iff_of_matrix_lem_58] at this
    rw [← sub_add_cancel q.1 p.1, matrix_linear_mem_lem_666] at this
    simp only [add_assoc, Int.even_add (m := IsPolynomialRingsIffPred48 (I' i) (q.1 - p.1)), v, true_iff] at this
    refine n (?_ : Z p q = 0)
    split_ifs at this
    exacts [by linear_combination -this / 2, by linear_combination this / 2]
  · simpa only [abs_mem_lem_166] using tb.cd
  obtain ⟨π', e⟩ : ∃ π' : Fin 2 → ℤ, ∀ i, V i = CoreArithmeticNs3786 s (I' i) (π' i) := (Classical.skolem (p := fun i t => V i = CoreArithmeticNs3786 s (I' i) t)).1
    fun i => (hV i).elim (⟨_, ·⟩) fun e =>
    ⟨π i + 1, e.1.trans (Finset.ext fun p => by simp only [mem_compl, matrix_linear_iff_of_matrix_lem_58]; grind)⟩
  obtain ⟨p₀, h₀⟩ : ∃ p₀ : s, ∀ p ∈ V 0, p ∉ V 1 → (∀ b ∈ β, b ⬝ᵥ wt A ϖ p = 0) → p = p₀ := by
    by_cases x : ∃ p ∈ V 0, p ∉ V 1 ∧ ∀ b ∈ β, b ⬝ᵥ wt A ϖ p = 0
    swap
    · exact ⟨⟨0, w.z.1⟩, fun p a b c => absurd ⟨p, a, b, c⟩ x⟩
    obtain ⟨q, a', b', c'⟩ := x
    refine ⟨q, fun p a b c => tb.cr.elim (fun ⟨linear_recurrence_eq_lem_96, f1, f2⟩ => absurd ?_ b) fun f => Subtype.ext (f _ p.2 _ q.2
      (fun b m => ⟨c b m, c' b m⟩) (Fin.forall_fin_two.2 (by simp only [e, matrix_linear_iff_of_matrix_lem_58] at a b a' b'; grind)))⟩
    have k : ∀ W : Finset s, ¬ (W = (CoreArithmeticNs3786 s (I' 0) (π 0))ᶜ ∧ #W = #(CoreArithmeticNs3786 s (I' 0) (π 0))) := fun W ⟨u, v⟩ => f2 (by
      rw [← abs_mem_lem_166, two_mul, ← Fintype.card_coe s, ← card_add_card_compl (CoreArithmeticNs3786 s (I' 0) (π 0)), ← u, v])
    have v1 := hV 1
    simp only [← linear_recurrence_eq_lem_96, ← f1] at v1
    exact (((hV 0).resolve_right (k _)).trans (v1.resolve_right (k _)).symm).le a
  refine le_of_eq_of_le ?_ (artinGaloisDef_56 _ _ (LinearMap.proj p₀) fun x a b => funext fun p => by_contra fun n => ?_)
  · rw [idealSumDef, rank_diagonal, Fintype.card_subtype]
    simpa [-univ_eq_attach] using ((hV 0).elim (congrArg card) And.right).symm
  have linear_recurrence_eq_lem_96 : ∀ p ∉ V 0, (idealSumDef (V 0) *ᵥ x) p = 0 := fun p h => by simp [idealSumDef, mulVec_diagonal, h]
  generalize idealSumDef (V 0) *ᵥ x = x at a b n linear_recurrence_eq_lem_96
  have f1 : ∀ p ∈ V 1, ∀ q, (K' * of fun p (_ : s) => x p) p q = 0 := fun p h q => show (K' *ᵥ x) p = 0 by
    simpa [← mulVec_mulVec, idealSumDef, mulVec_diagonal, h] using congrFun a p
  obtain ⟨matrixLinearDef_936, g1⟩ := linear_recurrence_eq_lem_372 (of fun p _ => x p) (matrix_linear_eq_lem_13988 linear_recurrence_eq_lem_476 (idealDef_134 0 (π' 0)) (idealDef_134 1 (π' 1)) (tt _ _) (Matrix.ext fun p q => by
    by_cases h : p ∈ V 0 <;> simp [← e, absMeasurableDef, h, linear_recurrence_eq_lem_96]) (Matrix.ext fun p q => by by_cases h : p ∈ V 1 <;> simp [← e, absMeasurableDef, h, f1]))
  rw [← matrixLinearDef_936, ← mul_assoc, h_step_hyp_51258, one_mul] at f1
  refine n (h₀ p (by_contra fun h => n (linear_recurrence_eq_lem_96 p h)) (fun h => n (f1 p h p)) (fun b m => ?_) ▸ b)
  have := congrFun₂ ((mul_assoc (Y b) _ _).trans ((congrArg _ (g1 b m)).trans (mul_zero _))) p p
  rw [y2 b m, smul_mul_assoc, matrix_linear_le_lem_12, Matrix.smul_apply, diagonal_mul] at this
  exact_mod_cast pow_eq_zero_iff two_ne_zero |>.1 (Int.cast_eq_zero.1 ((mul_eq_zero.1 ((mul_eq_zero.1 this).resolve_left
    (sq b m))).resolve_right n))

theorem IsSuppAbsLePred (hG : ArtinGaloisNs3068 F G) : IsSubmoduleAbsExistsPred60 G := by
  intro r A ϖ s col E η μ w hη _ R I' π n g h_le_hyp_9428 zmodDef_400 nR ⟨⟨c, _, h_step_hyp_1028⟩, ⟨m₀, h₀, e₀, s₀⟩, sep, iso⟩ cn
  have val_fld_3528 : ∀ i, (η i : ℂ) ≠ 0 := fun i => Complex.ofReal_ne_zero.2 (left_ne_zero_of_mul (hη i).2.ne')
  have c₀ : complex_analytic_eq_lem_4 A ϖ g m₀ = {0} := Finset.ext fun k => by
    have a := fun i => (s₀ i).symm.trans (core_arithmetic_mem_lem_354 w c h₀ i)
    have b := a ⟨0, by omega⟩
    induction k using Fin.induction with
    | zero => simp at b; grind
    | succ i ih => have := a i; simp at this ih ⊢; grind
  have o : ∀ m a b, IsPolynomialRingsIffPred48 I' (m + (IsHasSumEqPred g b - IsHasSumEqPred g a)) = IsPolynomialRingsIffPred48 I' m := fun m a b => matrix_linear_mem_lem_666.trans (add_eq_left.2 (sum_eq_zero
    fun j u => core_arithmetic_eq_zero_lem_844 j fun v => mem_compl.1 u (forall_mem_image (p := (· ∈ I')).2 (fun i _ => h_step_hyp_1028 i) j v)))
  have o' : ∀ m k, IsPolynomialRingsIffPred48 I' (m + IsHasSumEqPred g k) = IsPolynomialRingsIffPred48 I' m := fun m k => by simpa [core_arithmetic_eq_zero_lem_1022] using o m 0 k
  let U' : Finset s := {p | Even (IsPolynomialRingsIffPred48 I' p.1 + π) ∧ #(complex_analytic_eq_lem_4 A ϖ g p) = 1}
  have mU : ∀ p, p ∈ U' ↔ Even (IsPolynomialRingsIffPred48 I' p.1 + π) ∧ #(complex_analytic_eq_lem_4 A ϖ g p) = 1 := by simp [U']
  have supp_coeff_eq_lem_16 : ∀ p ∈ U', ∃ k, ∃ m ∈ s, (Even (IsPolynomialRingsIffPred48 I' m + π) ∧ complex_analytic_eq_lem_4 A ϖ g m = {0}) ∧ complex_analytic_eq_lem_4 A ϖ g p = {k} ∧ p.1 = m + IsHasSumEqPred g k := fun p u => by
    obtain ⟨k, e⟩ := card_eq_one.1 ((mU p).1 u).2
    exact ⟨k, _, (core_arithmetic_mem_lem_452 w c p.2 e 0).1, ⟨(o _ _ _).symm ▸ ((mU p).1 u).1, (core_arithmetic_mem_lem_452 w c p.2 e 0).2⟩, e, by simp [core_arithmetic_eq_zero_lem_1022]⟩
  have pB : ∀ m ∈ s, Even (IsPolynomialRingsIffPred48 I' m + π) → complex_analytic_eq_lem_4 A ϖ g m = {0} → idealSumDef U' * MatrixLinearNs540 s g m = MatrixLinearNs540 s g m := fun m a b e => Matrix.ext fun p k => by
    rw [idealSumDef, diagonal_mul, MatrixLinearNs540, of_apply]
    by_cases q : p.1 = m + IsHasSumEqPred g k
    · rw [if_pos ((mU p).2 (by rw [q, o', (IsIdealAbsExistsPred w c a e k).2]; exact ⟨b, rfl⟩)), one_mul]
    · rw [if_neg q, mul_zero]
  have mvpolyPolyDef_574 : ∀ C, CoreArithmeticNs782 (complexAnalyticDef_6 A ϖ s col (univ.image g)) C → ∀ p q, C p q ≠ 0 → complex_analytic_eq_lem_4 A ϖ g p = complex_analytic_eq_lem_4 A ϖ g q := fun C k p q z =>
    core_arithmetic_eq_lem_22074 fun i => (w.matrix_linear_eq_zero_lem_1278 (k _ (submodule_matrix_sum_lt_lem (w.matrix_linear_eq_zero_lem_142 (mem_image_of_mem g (mem_univ i))).2)) z).1
  have h_le_hyp_6934 : CoreArithmeticNs782 (complexAnalyticDef_6 A ϖ s col (univ.image g)) (idealSumDef U') := core_arithmetic_eq_lem_2160 w fun a b ne => (core_arithmetic_eq_lem_21766 fun p q e => by
    have := (core_arithmetic_iff_lem_942 w c p.2 ne).1 (e ▸ q.2)
    simp only [mU, e, o, core_arithmetic_eq_lem_14992 w c p.2 ne (e ▸ q.2), card_insert_of_notMem (mt mem_of_mem_erase this.2), card_erase_add_one this.1]).symm
  let u : Fin (n + 1) → s := fun k => ⟨_, (IsIdealAbsExistsPred w c h₀ c₀ k).1⟩
  have matrixLinearDef_486 : ∀ x : CombinatoricsGraphNs978 s, x.submatrix u u = (MatrixLinearNs540 s g m₀)ᵀ * x * MatrixLinearNs540 s g m₀ := fun x => Matrix.ext fun a b =>
    ((coreArithmeticDef_2210 w c h₀ c₀ _ a b).trans ((congrFun₂ (transpose_mul xᵀ _) a _).symm.trans (coreArithmeticDef_2210 w c h₀ c₀ _ _ a))).symm
  refine ⟨U', (and_iff_right_of_imp fun k₀ => ⟨⟨fun p a => matrix_linear_iff_of_matrix_lem_58.2 ((mU p).1 a).1, h_le_hyp_6934, fun C k => matrix_linear_iff_lem_452 fun p q z => ?_, fun X m z => ?_⟩, fun σ C k =>
    matrix_linear_iff_lem_452 fun p q z => ?_, k₀.imp fun _ => And.right⟩).2 ⟨MatrixLinearNs1342.PolynomialRingsNs8 A ϖ s g (of fun a b => .X (u a, u b)), fun p q => ?_, ?_⟩⟩
  · have a := fun j m => (w.matrix_linear_eq_zero_lem_1278 (k _ (submodule_matrix_sum_lt_lem (w.matrix_linear_eq_zero_lem_142 (i := j) m).2)) z).1
    have := sep _ p.2 _ q.2 a
    simp only [mU, core_arithmetic_eq_lem_22074 fun i => a _ (h_step_hyp_1028 i)]
    grind
  · refine (((w.matrix_linear_le_lem_2338 cn).min (_ ⊓ LinearMap.ker (LinearMap.mulRight ℂ (idealSumDef U'))) inf_le_left fun Y a Z b => ⟨w.sum_eq_lem_6 Y a Z b.1, ?_⟩).resolve_right
      fun e => ?_).le ⟨m, z⟩
    · show (Y * Z - Z * Y) * idealSumDef U' = 0
      rw [sub_mul, mul_assoc, mul_assoc, ← h_le_hyp_6934 Y a, ← mul_assoc Z, show Z * idealSumDef U' = 0 from b.2, mul_zero, zero_mul, sub_zero]
    · have := congrFun₂ (e.ge (submodule_matrix_sum_lt_lem (w.matrix_linear_eq_zero_lem_142 (mem_image_of_mem g (mem_univ ⟨0, by omega⟩))).2)).2 ⟨m₀, h₀⟩ ⟨m₀, h₀⟩
      simp [matrix_linear_eq_zero_lem_1400, idealSumDef, mU, e₀, c₀, s₀ _] at this
  · simp only [idealSumDef, mul_diagonal, diagonal_mul, mul_ne_zero_iff, ite_ne_right_iff] at z
    obtain ⟨⟨linear_recurrence_eq_lem_486, m, a1, a2, a3, polynomial_rings_le_lem_1128⟩, l, m', mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516, polynomial_rings_exists_lem_690⟩ := And.intro (supp_coeff_eq_lem_16 p z.1.1.1) (supp_coeff_eq_lem_16 q z.2.1)
    have st : ∀ m ∈ s, complex_analytic_eq_lem_4 A ϖ g m = {0} → Std A ϖ g 0 m := fun m a e i => by simp [core_arithmetic_mem_lem_354 w c a, e]
    simp only [polynomial_rings_le_lem_1128, polynomial_rings_exists_lem_690, add_dotProduct, singleton_injective (a3.symm.trans ((mvpolyPolyDef_574 C k p q z.1.2).trans polynomial_rings_eq_lem_3516)),
      iso _ ⟨σ, rfl⟩ m a1 m' mvpoly_poly_eq_lem_1986 a2.1 polynomial_rings_eq_lem_4406.1 (st m a1 a2.2) (st m' mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406.2)]
  · rw [MatrixLinearNs1342.PolynomialRingsNs8, of_apply, mvpolyPolySumDef_62]
    split_ifs
    · exact polynomial_rings_eq_lem_6798 (S := coreArithmeticDef_1832 hG.1 h_le_hyp_9428) (((Fintype.card_prod _ _).trans (by rw [Fintype.card_coe])).trans_le ((tensor_liouville_le_lem_8 zmodDef_400 zmodDef_400).trans
        ((coreArithmeticDef_1832 hG.1 h_le_hyp_9428).matrix_linear_le_lem_32 0 1))) (((Fintype.card_fin _).trans_le (card_le_univ _)).trans ((Fintype.card_fin _).trans_le
        (le_trans (show n + 1 ≤ tensorPower R by nlinarith [sqrt_norm_sum_le_lem R]) ((coreArithmeticDef_1832 hG.1 h_le_hyp_9428).matrix_linear_le_lem_32 0 1)))) (fun a b => (u (orderEmbOfFin _ rfl a), u (orderEmbOfFin _ ‹_› b)))
        (fin hG h_le_hyp_9428 4)
    all_goals exact ⟨by simp, by simp⟩
  intro G
  have h_le_hyp_10430 : ∀ x, G x = MatrixLinearNs1342.PolynomialRingsNs8 A ϖ s g (x.submatrix u u) := fun x => Matrix.ext fun p q => by
    simp only [G, MatrixLinearNs1342.PolynomialRingsNs8, map_apply, of_apply]
    split_ifs
    · refine (matrix_linear_eq_lem_9498 (MvPolynomial.aeval (R := ℤ) fun i : s × s => x i.1 i.2).toRingHom _ _ _).trans ?_
      congr 1
      ext a b
      simp
    · exact map_zero _
  simp only [h_le_hyp_10430]
  refine ⟨by rw [matrixLinearDef_486, Matrix.mul_one, complexAnalyticDef_78 w c h₀ c₀, matrix_eq_lem_3008 w c], fun x x1 core_arithmetic_le_lem_5742 core_arithmetic_le_lem_5916 core_arithmetic_le_lem_306 => ?_⟩
  have h_mem_hyp_2718 : ∀ m ∈ s, Even (IsPolynomialRingsIffPred48 I' m + π) → complex_analytic_eq_lem_4 A ϖ g m = {0} → x * MatrixLinearNs540 s g m = MatrixLinearNs540 s g m * x.submatrix u u := fun m a b e => by
    have t := congrArg transpose (pB _ h₀ e₀ c₀)
    rw [transpose_mul, idealSumDef, diagonal_transpose] at t
    have := congrArg (· * MatrixLinearNs540 s g m₀) (core_arithmetic_le_lem_5742 (MatrixLinearNs540 s g m * (MatrixLinearNs540 s g m₀)ᵀ) (core_arithmetic_eq_lem_2160 w fun a' b' ne => by
      rw [← Matrix.mul_assoc, ConvexMeasureNs918 w c a e ne, Matrix.mul_assoc, ← matrix_eq_lem_584, ← transpose_mul, ConvexMeasureNs918 w c h₀ c₀ ne.symm, transpose_mul,
        transpose_single, Matrix.mul_assoc]))
    rw [← Matrix.mul_assoc (idealSumDef U'), pB m a b e, Matrix.mul_assoc (MatrixLinearNs540 s g m), idealSumDef, t] at this
    simpa only [matrixLinearDef_486, Matrix.mul_assoc, complexAnalyticDef_78 w c h₀ c₀, Matrix.mul_one] using this.symm
  have d1 : (x.submatrix u u).det = 1 := by
    refine core_arithmetic_le_lem_306 _ (Set.mem_of_eq_of_mem (det_eq_prod_roots_charpoly _) (multiset_prod_mem (S := Submonoid.closure _) _
      fun t a => Submonoid.subset_closure ?_)) ?_
    · obtain ⟨v, v0, v1⟩ := exists_mulVec_eq_zero_iff.2 ((eval_charpoly _ t).symm.trans (Polynomial.isRoot_of_mem_roots a))
      refine fun k => v0 ?_
      rw [← one_mulVec v, ← complexAnalyticDef_78 w c h₀ c₀, ← mulVec_mulVec, mulVec_injective_iff_isUnit.2 k (a₁ := MatrixLinearNs540 s g m₀ *ᵥ v) (a₂ := 0) (by
        rw [mulVec_mulVec, Matrix.sub_mul, h_mem_hyp_2718 _ h₀ e₀ c₀, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.one_mul,
          smul_eq_mul_diagonal, ← Matrix.mul_sub, ← mulVec_mulVec, mulVec_zero]
        exact (congrArg _ v1).trans (mulVec_zero _)), mulVec_zero]
    let M := {p : s // Even (IsPolynomialRingsIffPred48 I' p.1 + π) ∧ complex_analytic_eq_lem_4 A ϖ g p = {0}}
    let e : Fin (n + 1) × M → {p : s // Even (IsPolynomialRingsIffPred48 I' p.1 + π) ∧ #(complex_analytic_eq_lem_4 A ϖ g p) = 1} := fun z => ⟨⟨_, (IsIdealAbsExistsPred w c z.2.1.2 z.2.2.2 z.1).1⟩,
      (o' _ _).symm ▸ z.2.2.1, congrArg card (IsIdealAbsExistsPred w c z.2.1.2 z.2.2.2 z.1).2⟩
    have matrixLinearDef_166 : ∀ (a b : M) k l, a.1.1 + IsHasSumEqPred g k = b.1.1 + IsHasSumEqPred g l ↔ l = k ∧ a = b := fun a b k l => ⟨fun z => by
      obtain rfl := singleton_injective ((IsIdealAbsExistsPred w c a.1.2 a.2.2 k).2.symm.trans ((congrArg _ z).trans (IsIdealAbsExistsPred w c b.1.2 b.2.2 l).2))
      exact ⟨rfl, Subtype.ext (Subtype.ext (add_right_cancel z))⟩, fun z => by rw [z.1, z.2]⟩
    have core_arithmetic_le_lem_2382 : ∀ p q : s, ¬ (Even (IsPolynomialRingsIffPred48 I' q.1 + π) ∧ #(complex_analytic_eq_lem_4 A ϖ g q) = 1) → x p q = (1 : CombinatoricsGraphNs978 s) p q := fun p q z => by
      have := congrFun₂ (x1.trans (one_mul _).symm) p q
      rwa [idealSumDef, ← diagonal_one, diagonal_sub, mul_diagonal, mul_diagonal, if_neg (mt (mU q).1 z), sub_zero, mul_one, mul_one] at this
    rw [twoBlockTriangular_det' x _ fun p a q b => (core_arithmetic_le_lem_2382 p q b).trans (one_apply_ne fun z => b (z ▸ a)),
      show x.toSquareBlockProp (fun p : s => ¬ (Even (IsPolynomialRingsIffPred48 I' p.1 + π) ∧ #(complex_analytic_eq_lem_4 A ϖ g p) = 1)) = 1 from Matrix.ext fun p q =>
        (core_arithmetic_le_lem_2382 _ _ q.2).trans (if_congr Subtype.ext_iff.symm rfl rfl), det_one,
      mul_one, ← det_submatrix_equiv_self (Equiv.ofBijective e ⟨fun a b z => have := (matrixLinearDef_166 _ _ _ _).1 (congrArg (·.1.1) z)
        Prod.ext this.1.symm this.2, fun p => let ⟨k, m, a1, a2, _, polynomial_rings_le_lem_1128⟩ := supp_coeff_eq_lem_16 _ ((mU _).2 p.2)
          ⟨(k, ⟨⟨m, a1⟩, a2⟩), Subtype.ext (Subtype.ext polynomial_rings_le_lem_1128.symm)⟩⟩)] at core_arithmetic_le_lem_5916
    refine isOfFinOrder_iff_pow_eq_one.2 ⟨#(univ : Finset M), card_pos.2 ⟨⟨⟨m₀, h₀⟩, e₀, c₀⟩, mem_univ _⟩, ?_⟩
    rw [← prod_const, ← det_blockDiagonal fun _ : M => x.submatrix u u]
    refine (congrArg det (Matrix.ext fun a b => Eq.trans ?_ ((congrFun₂ (h_mem_hyp_2718 _ b.2.1.2 b.2.2.1 b.2.2.2) (e a).1 b.1).symm.trans
      (coreArithmeticDef_2210 w c b.2.1.2 b.2.2.2 x _ b.1)))).trans core_arithmetic_le_lem_5916
    simp [mul_apply, MatrixLinearNs540, e, matrixLinearDef_166, ite_and, blockDiagonal_apply]
  obtain ⟨p1, p2, core_arithmetic_ne_zero_lem_70, matrix_linear_le_lem_512⟩ := submodule_prod_exists_of_matrix_det_lem w c val_fld_3528 m₀ _ d1
  refine ⟨Matrix.ext fun p q => ?_, p2, core_arithmetic_ne_zero_lem_70, fun y e => matrix_linear_le_lem_512 _ ?_⟩
  · rw [idealSumDef, mul_diagonal, mul_diagonal]
    split_ifs with a
    · obtain ⟨k, m, a1, a2, -, polynomial_rings_le_lem_1128⟩ := supp_coeff_eq_lem_16 q a
      rw [show q = ⟨_, (IsIdealAbsExistsPred w c a1 a2.2 k).1⟩ from Subtype.ext polynomial_rings_le_lem_1128, ← coreArithmeticDef_2210 w c a1 a2.2 x, ← coreArithmeticDef_2210 w c a1 a2.2 (MatrixLinearNs1342.PolynomialRingsNs8 A ϖ s g _),
        p1 m a1 a2.2, h_mem_hyp_2718 m a1 a2.1 a2.2]
    · simp
  have hB : (MatrixLinearNs540 s g m₀ * diagonal fun k => ∏ i, (η i : ℂ) ^ (m₀ + IsHasSumEqPred g k) i) = (diagonal fun p : s => ∏ i, (η i : ℂ) ^ p.1 i) *
      MatrixLinearNs540 s g m₀ := Matrix.ext fun p k => by
    simp only [mul_diagonal, diagonal_mul, MatrixLinearNs540, of_apply]
    split_ifs with a <;> simp [*]
  rw [transpose_submatrix, matrixLinearDef_486 yᵀ, Matrix.mul_assoc _ (MatrixLinearNs540 s g m₀), hB, Matrix.mul_assoc, Matrix.mul_assoc _ (MatrixLinearNs540 s g m₀),
    ← h_mem_hyp_2718 _ h₀ e₀ c₀, Matrix.mul_assoc, ← Matrix.mul_assoc yᵀ, ← Matrix.mul_assoc (yᵀ * _), e, ← hB, ← Matrix.mul_assoc,
    complexAnalyticDef_78 w c h₀ c₀, Matrix.one_mul]
end PureShimuraBounds.MatrixLinearNs1292.ArtinGaloisNs1022
