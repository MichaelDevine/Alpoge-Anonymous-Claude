import Proofs.MatrixLinear.AMatrixLinearEqPart8
import Proofs.PolynomialRings.PolynomialRingsNs1206ArtinGaloisEq
import Proofs.PolynomialRings.PolynomialRingsNs1828MatrixLinear1292
import Proofs.CoreArithmetic.ACoreArithmeticMemPart2

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura.CombinatoricsGraphNs948.CoreArithmeticNs3744
open Matrix PureShimura.Z.ConvexMeasureSitesNs PureShimura.MatrixLinearNs1772 PureShimura.MatrixLinearNs1772.Q PureShimura.PolynomialRingsNs606.PolynomialRingsNs1828 PureShimura.MatrixLinearNs826.K PolynomialRingsNs1206
open PolynomialRingsNs1684 (ConvexMeasureSitesNs CoreArithmeticNs28 matrixMatrixDef_106)
open W (coreArithmeticDef_224 CoreArithmeticNs86)
open PolynomialRingsNs606 (CoreArithmeticNs2236 IsSubmoduleLogCardExistsPred CoreArithmeticNs2664)
open CombinatoricsGraphNs1064 (IsDiffAbsExistsPred)
open CombinatoricsGraphNs1064.P (CoreArithmeticNs3660 core_arithmetic_eq_lem_24950 core_arithmetic_eq_lem_248)
open MatrixLinearNs826 (idealIdealDef)
variable {D : PolynomialRingsNs280}

theorem combinatorics_graph_lt_lem_24 (D : PolynomialRingsNs280) : ∃ Z : ℕ, ∀ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, Z * CoreArithmeticNs3740.euclid_norm_eq_lem_8 D D.y₀ (arithmeticAction γ D.y₀ - D.y₀) < 1 → γ = 1 := by
  have sumDef_200 : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  obtain ⟨C, C0, h⟩ := CombinatoricsGraphNs1064.P.norm_abs_exists_lem_24 (D := D) L.matrix_linear_eq_lem_10916
  obtain ⟨T, hT⟩ := exists_nat_ge (C * ((1 + ‖D.y₀‖) * (1 + (1 + ‖D.y₀‖))))
  have fin : {A : CoreArithmeticNs1920 D.n ℤ | ∀ i, A i ∈ {a : Fin D.n → ℤ | ∀ j, a j ∈ Set.Icc (-T : ℤ) T}}.Finite :=
    .pi' fun _ => .pi' fun _ => Set.finite_Icc _ _
  obtain ⟨c, c0, hc⟩ := ((isCompact_sphere 0 1).union ((fin.image fun A => A.map (Int.cast : ℤ → ℝ) *ᵥ D.y₀ - D.y₀).diff
    (t := {0})).isCompact).exists_forall_le' (f := CoreArithmeticNs3740.euclid_norm_eq_lem_8 D D.y₀) (a := 0)
    (continuous_id.dotProduct (continuous_const.matrix_mulVec continuous_id)).continuousOn fun v m =>
      (L.matrix_linear_eq_lem_5762 D.mem).dotProduct_mulVec_pos (m.elim (fun a z => by simp [z] at a) (·.2))
  obtain ⟨Z, IsConvexMeasureExistsPred82⟩ := exists_nat_ge c⁻¹
  refine ⟨Z, fun γ g l => by_contra fun n => l.not_ge (le_trans ?_ (mul_le_mul IsConvexMeasureExistsPred82 (?_ : c ≤ _) c0.le Z.cast_nonneg))⟩
  · exact (inv_mul_cancel₀ c0.ne').ge
  obtain l | l := le_total ‖arithmeticAction γ D.y₀ - D.y₀‖ 1
  · refine hc _ (.inr ⟨⟨γ.1, fun i j => abs_le.1 (Int.cast_le (R := ℝ).1 ?_), rfl⟩, fun z =>
      n (polynomial_rings_exists_lem_340 g (one_mem _) sumDef_200 ((sub_eq_zero.1 z).trans (core_arithmetic_eq_lem_248 _).symm))⟩)
    rw [Int.cast_abs, Int.cast_natCast]
    refine (h γ (ComplexAnalyticNs6.WittSubspaceNs1056.combinatorics_graph_le_lem_676 g) _ sumDef_200 i j).trans (le_trans ?_ hT)
    have := norm_le_norm_sub_add (arithmeticAction γ D.y₀) D.y₀
    gcongr; linarith
  generalize arithmeticAction γ D.y₀ - D.y₀ = v at l
  have v0 : ‖v‖ ≠ 0 := (one_pos.trans_le l).ne'
  have := hc (‖v‖⁻¹ • v) (.inl (by simp [norm_smul, v0]))
  rw [← smul_inv_smul₀ v0 v, CoreArithmeticNs3740.euclid_norm_eq_lem_8, mulVec_smul, smul_dotProduct, dotProduct_smul]
  exact this.trans (le_trans (le_mul_of_one_le_left (c0.le.trans this) l) (le_mul_of_one_le_left
    (mul_nonneg (norm_nonneg _) (c0.le.trans this)) l))
theorem convex_measure_eq_lem_120 (cn : IsDiffAbsExistsPred) (D : PolynomialRingsNs280) : ∃ Z : ℕ, ∀ Γ N, PolynomialRingsNs606.ConvexMeasureCellNs8 D Γ N → ∃ Ξ : Finset _, Γ.relIndex (D.core_arithmetic_eq_of_matrix_lem_476 3) ≤ Ξ.card ∧ CoreArithmeticNs2236 D Γ Z Ξ := by
  classical
  refine (combinatorics_graph_lt_lem_24 D).imp fun Z h Γ N l => ?_
  have sumDef_200 : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  obtain ⟨Q, _, r, r1, r2, matrix_linear_le_lem_238⟩ := artin_galois_prop_lem_1718 l.1 l.2.2.1 (le_refl (D.core_arithmetic_eq_of_matrix_lem_476 3))
  refine ⟨Finset.univ.image fun q => arithmeticAction (r q) D.y₀, ?_, fun y m => ?_⟩
  · rw [Finset.card_image_of_injective _ fun q q' e => matrix_linear_le_lem_238 q q' (by
      rw [polynomial_rings_exists_lem_340 (r1 q) (r1 q') sumDef_200 e, mul_inv_cancel]; exact one_mem _), Finset.card_univ, ← Nat.card_eq_fintype_card]
    exact Nat.card_le_card_of_surjective (fun q => QuotientGroup.mk ⟨_, inv_mem (r1 q)⟩) (QuotientGroup.forall_mk.2 fun γ =>
      (r2 _ (inv_mem γ.2)).imp fun q a => (QuotientGroup.eq.2 a).symm)
  obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 m
  refine ⟨polynomial_rings_mem_lem_224 (r1 q) sumDef_200, fun y' m' γ g o => ?_⟩
  obtain ⟨q', -, rfl⟩ := Finset.mem_image.1 m'
  have e := h _ (mul_mem (inv_mem (r1 q)) (mul_mem (l.2.2.2 g) (r1 q'))) (lt_of_eq_of_lt (congrArg _
    (((CoreArithmeticNs3740.A.core_arithmetic_eq_lem_15496 (det_eq_lem_310 cn (r1 q))).euclid_norm_eq_lem_8 (a' := D.y₀) (m' := D.mem) _ _).symm.trans (congrArg _ ((mulVec_sub _ _ _).trans
      (congrArg (· - _) ((core_arithmetic_eq_lem_24950 _ _ _).symm.trans (by rw [mul_inv_cancel_left, core_arithmetic_eq_lem_24950]))))))) o)
  rw [inv_mul_eq_one] at e
  obtain rfl := matrix_linear_le_lem_238 q q' (by rwa [e, mul_inv_cancel_right])
  exact ⟨right_eq_mul.1 e, rfl⟩
set_option maxHeartbeats 800000 in
theorem matrixLinearDef_38 (cn : IsDiffAbsExistsPred) (matrix_linear_le_lem_368 : ComplexAnalyticNs6.IsDiffExistsPred10) (core_arithmetic_le_lem_6338 : F.MatrixLinearNs992) (cls : IsFinrankPrimeValExistsPred) {p j : ℕ} (E : ℕ) (pp : p.Prime) (c : Nat.Coprime 3 p) {G}
    (g : D.ArtinGaloisNs1316 3 j G) (n : ∃ y ∈ D.X, G y ≠ 0) : ∃ m ≤ E ^ (2 * D.n ^ 2), ∃ f, D.ArtinGaloisNs1316 3 (j * m) f ∧ (∃ y ∈ D.X, f y ≠ 0) ∧
      ∀ a ∈ ConvexMeasureGenNs D p E 3, ∀ y ∈ D.X, G (coreArithmeticDef_224 a y) = 0 → f y = 0 := by
  classical
  obtain ⟨ch, -⟩ := matrix_linear_le_lem_368 D
  have sumDef_200 : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  obtain ⟨t, ⟨t1, t2, matrix_linear_le_lem_2088⟩, mvpolyPolySumDef_62⟩ := exists_minimalFor_of_wellFoundedLT _ Finset.card (cls D p E 3 pp c).2
  have un : ∀ a ∈ t, ∀ b ∈ t, ∀ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, a = matrixMatrixDef_106 γ.1 * b → a = b := fun a u b v γ w e => by_contra fun n =>
    (Finset.card_erase_lt_of_mem u).not_ge (mvpolyPolySumDef_62 ⟨Finset.card_erase_le.trans t1, fun _ m => t2 (Finset.mem_of_mem_erase m),
      fun g m => by
        obtain ⟨δ, d, g₀, m₀, rfl⟩ := matrix_linear_le_lem_2088 g m
        obtain rfl | o := eq_or_ne g₀ a
        · exact ⟨δ * γ, mul_mem d w, b, Finset.mem_erase.2 ⟨Ne.symm n, v⟩, by rw [matrix_eq_lem_1324, mul_assoc, ← e]⟩
        · exact ⟨δ, d, g₀, Finset.mem_erase.2 ⟨o, m₀⟩, rfl⟩⟩ Finset.card_erase_le)
  have mvpoly_poly_tot_deg_exists_lem_18 := fun a : t => matrix_linear_mem_lem_54 (combinatorics_graph_mem_lem_178 (t2 a.2))
  have finrankDef_12 : ∀ s : Finset t, ∏ a ∈ s, idealIdealDef D (submoduleMatrixMatrixDef_2 a.1) j G ∈ CoreArithmeticNs3660 D := fun s =>
    prod_mem fun a _ => core_arithmetic_mem_lem_978 cn L.matrix_linear_eq_lem_10916 L.submodule_eq_lem_448 ch (mvpoly_poly_tot_deg_exists_lem_18 a) g.1
  refine ⟨t.card, t1, ∏ a : t, idealIdealDef D (submoduleMatrixMatrixDef_2 a.1) j G, ⟨finrankDef_12 _, fun γ w y m => ?_⟩, ?_, fun a' u' y m z => ?_⟩
  · choose δ d π q e using fun a : t => matrix_linear_le_lem_2088 _ (matrix_eq_lem_864 (one_mem _) w ((one_mul γ).symm ▸ w) (t2 a.2))
    simp only [show submoduleDef_162 (1 : matrixLinearDef_768 D.n) = 1 from map_one (matrixMatrixDef_208 _), one_mul] at e
    rw [Finset.prod_apply, Finset.prod_apply, pow_mul, ← Fintype.card_coe, ← Finset.card_univ, ← Finset.prod_const,
      ← Finset.prod_mul_distrib]
    refine Fintype.prod_bijective (fun a : t => (⟨π a, q a⟩ : t)) (Finite.injective_iff_bijective.1 fun a b o => Subtype.ext
      (un _ a.2 _ b.2 _ (mul_mem (d a) (inv_mem (d b))) ?_)) _ _ fun a => polynomial_rings_eq_lem_3436 cn (mvpoly_poly_tot_deg_exists_lem_18 a) (mvpoly_poly_tot_deg_exists_lem_18 ⟨_, q a⟩) w (by
        rw [← matrix_linear_eq_lem_8040, ← matrix_linear_eq_lem_8040, ← L.matrix_eq_lem_2850, ← L.matrix_eq_lem_2850]; exact congrArg submoduleMatrixMatrixDef_2 (e a)) (g.2 _ (d a)) m
    rw [← mul_one a.1, ← mul_one b.1, ← coprime_exists_lem_22 γ, ← mul_assoc, ← mul_assoc b.1, e, e, show π a = π b from congrArg Subtype.val o,
      matrix_eq_lem_1324, mul_assoc, mul_assoc, mul_assoc, ← mul_assoc (matrixMatrixDef_106 (δ b)⁻¹.1), matrix_linear_mem_lem_2120, one_mul]
  · have ir := (core_arithmetic_le_lem_6338 D ⊤ D.y₀ ⟨sumDef_200, fun _ _ _ _ => trivial, fun _ _ => L.matrix_linear_mem_lem_2534⟩).2.2.2.2.2.2.2.1
    induction (Finset.univ : Finset t) using Finset.induction_on with
    | empty => exact ⟨_, sumDef_200, one_ne_zero⟩
    | insert a s o ih =>
      by_contra! z
      obtain ⟨b, m', n⟩ := n
      obtain ⟨y, m, rfl⟩ := (L.bij_subset_lem (combinatorics_graph_mem_lem_178 (t2 a.2))).2 m'
      exact (ir _ _ (core_arithmetic_mem_lem_978 cn L.matrix_linear_eq_lem_10916 L.submodule_eq_lem_448 ch (mvpoly_poly_tot_deg_exists_lem_18 a) g.1).1 (finrankDef_12 s).1 fun y m =>
        (congrFun (Finset.prod_insert o) y).symm.trans (z y m.1)).elim (fun u => n ((matrix_card_ne_zero_of_zmod_lem cn (mvpoly_poly_tot_deg_exists_lem_18 a) m).1 (u y ⟨m, L.matrix_linear_mem_lem_2534⟩)))
        fun u => ih.elim fun y v => v.2 (u y ⟨v.1, L.matrix_linear_mem_lem_2534⟩)
  obtain ⟨δ, d, a, u, rfl⟩ := matrix_linear_le_lem_2088 a' u'
  have := g.2 δ⁻¹ (inv_mem d) (arithmeticAction δ (coreArithmeticDef_224 a y)) (polynomial_rings_mem_lem_224 d ((t2 u).1.2 y m))
  rw [matrix_linear_eq_of_matrix_lem_776, matrix_linear_eq_lem_4966] at z
  rw [MatrixLinearNs806.matrix_linear_eq_lem_4446, z, mul_zero] at this
  rw [Finset.prod_apply]
  exact Finset.prod_eq_zero (Finset.mem_univ (⟨a, u⟩ : t)) ((matrix_card_ne_zero_of_zmod_lem (f := G) (k := j) cn (mvpoly_poly_tot_deg_exists_lem_18 ⟨a, u⟩) m).2 this)
theorem artin_galois_eq_lem_88 {X : ℝ} {A M E b n : ℕ} (h : 2 ≤ X) (hA : Real.log A ≤ X) (hM : Real.log M ≤ X) (hE : (E : ℝ) ≤ X)
    (l : n ≤ A * M ^ b + A * E ^ b) : Real.log (1 + n) ≤ (b + 2) * X := by
  have e := Real.add_one_le_exp X
  have a1 := Real.le_exp_of_log_le hA
  have a2 := Real.le_exp_of_log_le hM
  have a3 : (E : ℝ) ≤ Real.exp X := by linarith
  have polynomial_rings_le_lem_1128 : (n : ℝ) ≤ Real.exp X * Real.exp X ^ b + Real.exp X * Real.exp X ^ b := (Nat.cast_le.2 l).trans (by push_cast; gcongr)
  have polynomial_rings_le_lem_1056 := one_le_mul_of_one_le_of_one_le (show 1 ≤ Real.exp X by linarith) (one_le_pow₀ (show 1 ≤ Real.exp X by linarith) (n := b))
  rw [Real.log_le_iff_le_exp (by positivity), add_mul, Real.exp_add, Real.exp_nat_mul, two_mul, Real.exp_add]
  nlinarith
def IsCombinatoricsGraphLePred42 {R : Type} [CommSemiring R] (c : ℕ) (U : R) : R :=
  U * (4 * U ^ 2 * U + (U * ((4 * U ^ 2) ^ c + 4 * U ^ 2 * (3 * U)) + 4 * U ^ 2 * U)) * U
theorem polynomial_rings_le_lem_48 {U n k' w₁ w₂ J T r : ℝ} {c : ℕ} (PolynomialRingsNs2000 : 2 ≤ U) (ConvexMeasureNs1902 : 0 < J) (linear_recurrence_eq_lem_476 : 0 ≤ k') (a1 : 0 ≤ w₁) (a2 : 0 ≤ w₂) (MatrixLinearNs2180 : 0 ≤ T)
    (abelianHeightsDef_526 : 0 ≤ r) (hn : n ≤ U) (hk : k' ≤ J * (4 * U ^ 2)) (h1 : w₁ ≤ U) (h2 : w₂ ≤ U) (hT : T ≤ U) (hr : r ≤ U) :
    n * (k' * w₂ + (w₁ * (J * (4 * U ^ 2) ^ c + k' * (U + 2 * r)) + k' * U)) * T < J * (⌊IsCombinatoricsGraphLePred42 c U⌋₊ + 1) :=
  calc _ ≤ U * (J * (4 * U ^ 2) * U + (U * (J * (4 * U ^ 2) ^ c + J * (4 * U ^ 2) * (U + 2 * U)) + J * (4 * U ^ 2) * U)) * U := by
        gcongr
    _ = J * IsCombinatoricsGraphLePred42 c U := by rw [IsCombinatoricsGraphLePred42]; ring
    _ < _ := mul_lt_mul_of_pos_left (Nat.lt_floor_add_one _) ConvexMeasureNs1902

set_option maxHeartbeats 1000000 in
theorem combinatorics_graph_eq_lem_80 (cn : IsDiffAbsExistsPred) (matrix_linear_le_lem_368 : ComplexAnalyticNs6.IsDiffExistsPred10) (core_arithmetic_le_lem_6338 : F.MatrixLinearNs992) (S : WittSubspaceNs1120) : IsMatrixLinearEqPred1052 S := by
  intro core_arithmetic_eq_lem_15206 aux linear_recurrence_eq_lem_990 h_step_hyp_57446 pl lp cls IsHasSumEqPred _ D₀ D ι _ cr
  classical
  by_cases al : WittSubspaceNs1056 (S.C D₀)
  swap
  · exact ⟨0, fun X _ _ _ _ _ x _ _ _ _ _ _ _ _ polynomialRingsDef_452 => (al ⟨x, (polynomialRingsDef_452 x (.inl rfl)).1.1, X,
      mvpoly_poly_mem_lem_274 (polynomialRingsDef_452 x (.inl rfl)).1.1 (polynomialRingsDef_452 x (.inl rfl)).2⟩).elim⟩
  obtain ⟨⟨c₁, core_arithmetic_eq_lem_15206⟩, ⟨c₂, aux⟩, ⟨c₃, lp⟩, Z, fb⟩ := And.intro (core_arithmetic_eq_lem_15206 D₀ cr al D.n) (And.intro (aux D.n) (And.intro (lp D₀ cr) (convex_measure_eq_lem_120 cn D)))
  obtain ⟨_, _, _, _, _, _, _, _, ⟨⟨h_step_hyp_14816, -⟩, -⟩, -⟩ := cr
  obtain ⟨b, hb⟩ : ∃ b, b = 3 * D₀.n ^ 2 := ⟨_, rfl⟩
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = (b + 3 + 1) * (c₁ + c₃ + Z + 1) := ⟨_, rfl⟩
  obtain ⟨e, he⟩ := A.matrix_linear_eq_of_mvpoly_poly_lem_274 ((4 * .X ^ 2 + .X + (2 * (IsCombinatoricsGraphLePred42 c₂ .X + 1) + 1)) ^ c₂)
  obtain ⟨e', matrix_linear_eq_zero_lem_1192⟩ := A.matrix_linear_eq_of_mvpoly_poly_lem_274 ((4 * (.X ^ κ) ^ 2 * .X) ^ c₂ * .X ^ (2 * D.n ^ 2))
  simp only [IsCombinatoricsGraphLePred42, map_pow, map_add, map_mul, map_one, map_ofNat, Polynomial.aeval_X] at he matrix_linear_eq_zero_lem_1192
  refine ⟨κ * e + e', fun X Γ N M A k x y p v E d s0 idealNormIdealDiscrDef_2 _ pt _ hX cp st _ matrixLinearDef_184 matrix_linear_mem_of_mvpoly_poly_lem_134 => ?_⟩
  obtain ⟨A', s0, i0, sub⟩ : ∃ A', IsSubmoduleLogCardExistsPred Γ M A' D.n X ∧ ι ∈ A' ∧ A ⊆ A' := ⟨_, s0, Finset.mem_insert_self _ _, Finset.subset_insert _ _⟩
  obtain ⟨h_step_hyp_36044, deriv_norm_integral_le_lem_2, lv, PolynomialRingsNs1210, MvpolyPolyCardStruct14, abelianHeightsDef_64, ι', Y₀, h_step_hyp_17070, val_fld_2586, hA⟩ := id s0
  obtain ⟨⟨polynomialRingsDef_452, hx⟩, polynomial_rings_eq_of_mvpoly_poly_lem_1356, hy⟩ := And.intro (pt x (.inl rfl)) (pt y (.inr rfl))
  have matrix_linear_iff_lem_902 : ConvexMeasureSitesNs p (M ^ 3) := ⟨pow_pos lv.1 3, lv.2.1.trans (dvd_pow_self M three_ne_zero), cp.pow_left 3⟩
  have PolynomialRingsNs1206 := matrix_linear_lt_lem_456 st
  have abs_exists_lem_12 : (Module.finrank ℚ k + E : ℝ) ≤ X := (le_add_of_nonneg_right p.cast_nonneg).trans hX
  have IsArtinGaloisExistsPred496 : (E : ℝ) ≤ X := (le_add_of_nonneg_left (Nat.cast_nonneg _)).trans abs_exists_lem_12
  obtain ⟨-, s₁, n₁, m₁, e₁⟩ := cls D₀ p E _ v.hp.1 matrix_linear_iff_lem_902.2.2
  obtain ⟨Q, _, r, r1, r2, matrix_linear_le_lem_238⟩ := artin_galois_prop_lem_1718 matrix_linear_iff_lem_902.1 (le_refl (D₀.core_arithmetic_eq_of_matrix_lem_476 (M ^ 3))) (le_refl (D₀.core_arithmetic_eq_of_matrix_lem_476 3))
  have IsZmodLePred10 : Fintype.card Q ≤ M ^ b := by
    haveI : NeZero (M ^ 3) := ⟨matrix_linear_iff_lem_902.1.ne'⟩
    refine (Fintype.card_le_of_injective (fun q => (r q).1.map (Int.cast : ℤ → ZMod (M ^ 3))) fun q q' o => matrix_linear_le_lem_238 q q'
      ((core_arithmetic_iff_lem_334 (r1 q) (r1 q')).2 (MatrixLinearNs806.matrix_norm_iff_of_prime_lem.2 o))).trans_eq ?_
    exact (show _ = ((M ^ 3) ^ D₀.n) ^ D₀.n from Fintype.card_fun.trans (by simp)).trans (by rw [hb, ← pow_mul, ← pow_mul, sq])
  have PolynomialRingsNs1846 : 1 ≤ X := one_le_two.trans PolynomialRingsNs1210
  have sumDef_606 : ∀ (t : ℝ) (j : ℕ), 0 ≤ t → t ≤ (b + 3 : ℕ) * X + 2 → j ≤ c₁ + c₃ + Z + 1 → t ^ j ≤ X ^ κ := fun t j t0 l l' => by
    rw [hκ, pow_mul]
    exact (pow_le_pow_left₀ t0 (l.trans (by
      rw [pow_succ]
      linarith [mul_le_mul_of_nonneg_right (artin_galois_prop_lem_222 PolynomialRingsNs1210 (b + 3)) (zero_le_one.trans PolynomialRingsNs1846)])) j).trans
      (pow_le_pow_right₀ (one_le_pow₀ PolynomialRingsNs1846) l')
  replace matrix_linear_mem_of_mvpoly_poly_lem_134 := (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ PolynomialRingsNs1846 (Nat.le_add_right _ e')) d.cast_nonneg).trans_lt matrix_linear_mem_of_mvpoly_poly_lem_134
  have UW : X ^ κ ≤ (N + X) ^ κ := pow_le_pow_left₀ (by linarith) (le_add_of_nonneg_left N.cast_nonneg) κ
  rw [pow_mul] at matrix_linear_mem_of_mvpoly_poly_lem_134
  generalize X ^ κ = U at matrix_linear_mem_of_mvpoly_poly_lem_134 sumDef_606 UW
  push_cast at sumDef_606
  have mvpoly_poly_eq_lem_126 : 0 ≤ b * X := by positivity
  have matrixLinearDef_1072 : X ≤ U := (pow_one X).symm.trans_le (sumDef_606 X 1 (by linarith) (by linarith) (by omega))
  have mvpolyPolyDef_186 : (Z : ℝ) ≤ U := le_trans (by exact_mod_cast Z.lt_two_pow_self.le) (sumDef_606 2 Z zero_le_two (by linarith) (by omega))
  have PolynomialRingsNs2000 := PolynomialRingsNs1210.trans matrixLinearDef_1072
  have UY : U ≤ 4 * U ^ 2 := by nlinarith
  obtain ⟨ρ, w, z, em, IsSchemesCurvesNeZeroPred10, ch, w₁, w₂, lw, pb⟩ := core_arithmetic_eq_lem_15206 D ι' Y₀ h_step_hyp_36044 deriv_norm_integral_le_lem_2 h_step_hyp_17070
  have wittSubspaceDef_592 : ∀ m : ℕ, m ≤ (Y₀ + 2) ^ c₁ → (m : ℝ) ≤ U := fun m l => le_trans (by exact_mod_cast l)
    (sumDef_606 (Y₀ + 2) c₁ (by positivity) (by linarith) (by omega))
  have IsSubmoduleIffPred36 := wittSubspaceDef_592 ρ (le_add_self.trans em.pos.2.2.2.2)
  have h_eq_hyp_4218 := wittSubspaceDef_592 w₂ (le_add_self.trans lw)
  replace pb : ∀ α ∈ A', PolynomialRingsNs1260 ((S.C D₀).θ 3) z α w₁ w₂ U := fun α i => by
    obtain ⟨p1, p2, core_arithmetic_ne_zero_lem_70, -, f, matrix_linear_le_lem_512, core_arithmetic_iff_lem_736, matrix_linear_eq_lem_10522⟩ := pb _ _ (hA α i).1 (hA α i).2.1 lv.1
    have := Real.log_natCast_nonneg M
    exact ⟨p1, p2, core_arithmetic_ne_zero_lem_70, by linarith, f, matrix_linear_le_lem_512, core_arithmetic_iff_lem_736, fun i => artin_galois_eq_lem_3634 (matrix_linear_eq_lem_10522 i) (sumDef_606 _ _ (by positivity) (by linarith) (by omega))
      fun _ _ => rfl⟩
  obtain ⟨P₀, hP, mvpoly_poly_eq_lem_1628⟩ : ∃ P₀ : Finset _, (∀ b, b ∈ P₀ ↔ ∃ α ∈ A', ∃ q, coreArithmeticDef_224 α (arithmeticAction (r q) x) = b) ∧ P₀.card ≤ A'.card * M ^ b :=
    ⟨Finset.image₂ (fun α q => coreArithmeticDef_224 α (arithmeticAction (r q) x)) A' Finset.univ, fun b => by simp,
      (Finset.card_image₂_le _ _ _).trans (Nat.mul_le_mul_left _ IsZmodLePred10)⟩
  obtain ⟨P₁, hP', h_eq_hyp_2380⟩ : ∃ P₁ : Finset _, (∀ b, b ∈ P₁ ↔ ∃ α ∈ A', ∃ g ∈ s₁, coreArithmeticDef_224 α (coreArithmeticDef_224 g y) = b) ∧ P₁.card ≤ A'.card * E ^ b :=
    ⟨Finset.image₂ (fun α g => coreArithmeticDef_224 α (coreArithmeticDef_224 g y)) A' s₁, fun b => Finset.mem_image₂, (Finset.card_image₂_le _ _ _).trans
      (Nat.mul_le_mul_left _ (n₁.trans (Nat.pow_le_pow_right PolynomialRingsNs1206 (by omega))))⟩
  have h_step_hyp_53858 : ↑(P₀ ∪ P₁) ⊆ D.X := fun b m => (Finset.mem_union.1 m).elim
    (fun m => let ⟨α, i, q, e⟩ := (hP b).1 m; e ▸ (pb α i).1.2 _ (polynomial_rings_mem_lem_224 (r1 q) polynomialRingsDef_452.1))
    fun m => let ⟨α, i, _, q, e⟩ := (hP' b).1 m; e ▸ (pb α i).1.2 _ ((m₁ q).1.2 _ polynomial_rings_eq_of_mvpoly_poly_lem_1356.1)
  have h_card_eq_hyp_56 := artin_galois_eq_lem_88 PolynomialRingsNs1210 abelianHeightsDef_64 MvpolyPolyCardStruct14 IsArtinGaloisExistsPred496 ((Finset.card_union_le _ _).trans (add_le_add mvpoly_poly_eq_lem_1628 h_eq_hyp_2380))
  obtain ⟨s, 𝔇, β, h, cs, wr⟩ := ch _ h_step_hyp_53858
  have convexMeasureDef_642 : 0 ≤ Real.log (1 + (P₀ ∪ P₁).card) := Real.log_nonneg (le_add_of_nonneg_right (Nat.cast_nonneg _))
  replace cs := exp_le_lem_670 cs (sumDef_606 _ _ (by positivity) (by linarith) (by omega))
  obtain ⟨sz, hs⟩ := matrix_linear_mem_lem_2614 cs
  have hp : ∀ b ∈ P₀, CoreArithmeticNs86 (4 * U ^ 2) (s b) := fun b m => by
    have mvpolyPolyProdDef_8 := h_step_hyp_53858 (Finset.mem_union_left _ m)
    obtain ⟨α, i, q, rfl⟩ := (hP b).1 m
    obtain ⟨t, t0, o⟩ := core_arithmetic_prop_lem_226 (polynomial_rings_eq_lem_3516 (S.C D₀)) (r1 q) polynomialRingsDef_452.1
    obtain ⟨n0, u, u0, a⟩ := mvpoly_poly_mem_lem_274 polynomialRingsDef_452.1 hx
    exact polynomial_rings_ne_zero_lem_172 (hs _ mvpolyPolyProdDef_8 _ ((pl _ _ _ _ _ _ _ _ _ _ (pb α i)).1 _ (polynomial_rings_mem_lem_224 (r1 q) polynomialRingsDef_452.1) X (by linarith) (core_arithmetic_eq_lem_22044 em mvpolyPolyProdDef_8)
      ⟨o ▸ smul_ne_zero t0 n0, u / t, div_ne_zero u0 t0, fun i => by
        rw [o, Pi.smul_apply, smul_eq_mul, ← mul_assoc, div_mul_cancel₀ _ t0]; exact a i⟩))
      (by nlinarith [mul_le_mul h_eq_hyp_4218 matrixLinearDef_1072 (by linarith) (by linarith)])
  obtain ⟨h_step_hyp_16826, l', fr⟩ := fb Γ N idealNormIdealDiscrDef_2
  have matrix_linear_eq_lem_4104 := (hP _).2 ⟨ι, i0, (r2 1 (one_mem _)).choose, rfl⟩
  have h_log_le_hyp_716 : Real.log N ≤ X := (Real.log_le_log (Nat.cast_pos.2 idealNormIdealDiscrDef_2.1) (Nat.cast_le.2 (Nat.le_of_dvd lv.1 ‹_›))).trans MvpolyPolyCardStruct14
  obtain ⟨K, K0, F, IsArtinGaloisExistsPred252, artin_galois_eq_lem_252, log_eventually_lem_8, deriv_sum_eq_of_coeff_lem, core_arithmetic_eq_lem_13686⟩ := aux D Γ N w _ (4 * U ^ 2) s 𝔇 β h deriv_norm_integral_le_lem_2 ⟨⟨ρ, _, z, (wittSubspaceDef_592 _ le_rfl).trans UY, em, IsSchemesCurvesNeZeroPred10,
    exp_le_lem_670 cs UY⟩, wr, idealNormIdealDiscrDef_2, by linarith, by linarith, h_step_hyp_53858, _, Finset.mem_union_left _ matrix_linear_eq_lem_4104, hp _ matrix_linear_eq_lem_4104⟩
    (P₀.filter (· ∈ CoreArithmeticNs2664 S k y x M A)) ((Finset.filter_subset _ _).trans Finset.subset_union_left) h_step_hyp_16826 d Z _
    (2 * (⌊IsCombinatoricsGraphLePred42 c₂ U⌋₊ + 1) + 1) 0 (fun b m => hp b (Finset.mem_filter.1 m).1)
    (matrixLinearDef_184.imp fun _ => .imp fun _ => .imp fun _ => .imp fun _ o => ⟨o.1, o.2.1, fun b m => o.2.2 b (Finset.mem_filter.1 m).2⟩)
    (lt_of_le_of_lt (mul_le_mul_of_nonneg_left (le_trans (by
        have := Nat.floor_le (show 0 ≤ IsCombinatoricsGraphLePred42 c₂ U by rw [IsCombinatoricsGraphLePred42]; positivity)
        push_cast
        gcongr
        exact this) (he U PolynomialRingsNs2000)) d.cast_nonneg) matrix_linear_mem_of_mvpoly_poly_lem_134)
  have coreArithmeticDef_1672 : ∀ α ∈ A', ∀ δ ∈ D₀.core_arithmetic_eq_of_matrix_lem_476 (M ^ 3), ∃ γ ∈ Γ, ∀ u, coreArithmeticDef_224 α (arithmeticAction δ u) = arithmeticAction γ (coreArithmeticDef_224 α u) :=
    fun α i δ q => ((linear_recurrence_eq_lem_990 D₀ D _ X Γ M A' h_step_hyp_14816 s0 α i).1 δ q).imp fun γ o => ⟨lv.2.2.1 o.1, fun u => by
      rw [← matrix_linear_eq_lem_4966, ← matrix_linear_eq_of_matrix_lem_776, o.2, matrix_linear_eq_of_matrix_lem_776, matrix_linear_eq_lem_4966]⟩
  have abs_sum_eq_lem_10 : ∀ α ∈ A, ∃ g ∈ s₁, CoreArithmeticNs28 D F (coreArithmeticDef_224 α (coreArithmeticDef_224 g y)) K := fun α i => by
    by_contra! no
    obtain ⟨k', G, abs_exists_lem_148, mvpolyPolyAbsDef_50, derivSumDef_2, h_le_hyp_672, h_step_hyp_17594⟩ := deriv_sum_eq_of_coeff_lem K (s₁.image fun g => coreArithmeticDef_224 α (coreArithmeticDef_224 g y)) (fun b m => Finset.mem_union_right _
      ((hP' b).2 ⟨α, sub i, Finset.mem_image.1 m⟩)) fun b m => let ⟨g, a, e⟩ := Finset.mem_image.1 m; e ▸ no g a
    obtain ⟨ψ, h1, h2, h3⟩ := (pl _ _ _ _ _ _ _ _ _ _ (pb α (sub i))).2 _ _ G mvpolyPolyAbsDef_50.1.1 ((IsHasSumEqPred _ _ _ _ _ _ _ _ _ _ z one_pos derivSumDef_2).1 sz)
    obtain ⟨g, c, -, z0⟩ := lp X _ _ k x y p v E 1 _ ((K + K) * (⌊IsCombinatoricsGraphLePred42 c₂ U⌋₊ + 1)) (fun _ => ψ) matrix_linear_iff_lem_902 polynomialRingsDef_452 polynomial_rings_eq_of_mvpoly_poly_lem_1356 hy abs_exists_lem_12 (by positivity) st
      (fun _ => ⟨h1, h2⟩) (fun γ c t t' g1 g2 cg => by
        obtain ⟨q, a⟩ := r2 γ c
        obtain ⟨γ', c', e1⟩ := coreArithmeticDef_1672 α (sub i) _ a
        have mvpolyPolyProdDef_8 := polynomial_rings_mem_lem_224 c polynomialRingsDef_452.1
        refine ⟨0, (h3 _ mvpolyPolyProdDef_8).2 _ (h_step_hyp_17594 _ ((pb α (sub i)).1.2 _ mvpolyPolyProdDef_8) _ ?_)⟩
        change CoreArithmeticNs28 D F (coreArithmeticDef_224 α _) _
        rw [← inv_mul_cancel_right γ (r q), core_arithmetic_eq_lem_24950, e1]
        exact ((h_step_hyp_57446 D).2.2 Γ lv.2.2.2 _ F IsArtinGaloisExistsPred252 γ' c' _ ((pb α (sub i)).1.2 _ (polynomial_rings_mem_lem_224 (r1 q) polynomialRingsDef_452.1)) _).2 ((congrArg _ (by ring)).mp
          (artin_galois_eq_lem_252 _ (Finset.mem_filter.2 ⟨(hP _).2 ⟨α, sub i, q, rfl⟩, α, i, r q, r1 q, t, t', g1, g2,
            MatrixLinearNs806.core_arithmetic_dvd_lem_168 (MatrixLinearNs806.matrix_dvd_lem_12 MatrixLinearNs806.artin_galois_eq_lem_6518 (MatrixLinearNs806.matrix_eq_lem_450 ((core_arithmetic_iff_lem_334 c (r1 q)).1 a))) cg, rfl⟩)))) (by
        have := polynomial_rings_le_lem_48 (c := c₂) PolynomialRingsNs2000 (show (0 : ℝ) < K + K by positivity) k'.cast_nonneg w₁.cast_nonneg w₂.cast_nonneg
          (by positivity) ρ.cast_nonneg (PolynomialRingsNs1846.trans matrixLinearDef_1072) abs_exists_lem_148 (wittSubspaceDef_592 w₁ (le_self_add.trans lw)) h_eq_hyp_4218
          (sumDef_606 (X + 2) c₃ (by positivity) (by linarith) (by omega)) IsSubmoduleIffPred36
        push_cast
        simpa only [mul_one] using this)
    replace z0 := (h3 _ (c.1.2 _ polynomial_rings_eq_of_mvpoly_poly_lem_1356.1)).1 z0
    obtain ⟨δ, c1, g, m, rfl⟩ := e₁ g c
    obtain ⟨γ, c2, e1⟩ := coreArithmeticDef_1672 α (sub i) δ c1
    have := mvpolyPolyAbsDef_50.2 γ⁻¹ (inv_mem c2) _ (polynomial_rings_mem_lem_224 (lv.2.2.2 c2) (h_step_hyp_53858 (Finset.mem_union_right _ ((hP' _).2 ⟨α, sub i, g, m, rfl⟩))))
    rw [MatrixLinearNs806.matrix_linear_eq_lem_4446, ← e1, ← matrix_linear_eq_lem_4966 δ, ← matrix_linear_eq_of_matrix_lem_776 (matrixMatrixDef_106 δ.1), show G (coreArithmeticDef_224 α (coreArithmeticDef_224 (matrixMatrixDef_106 δ.1 * g) y)) = 0 from z0, mul_zero] at this
    exact h_le_hyp_672 _ (Finset.mem_image_of_mem _ m) this
  obtain ⟨j, G, mvpolyPolyDef_950, g1, g2, coreArithmeticDef_2204⟩ := core_arithmetic_eq_lem_13686 (by_contra fun o => (log_eventually_lem_8 h_step_hyp_16826 (fun b m => ⟨1, one_mem _, b, m, (core_arithmetic_eq_lem_248 b).symm⟩) l' fr).elim
    fun b a => a.2 (CombinatoricsGraphNs948.A.artin_galois_eq_lem_10138 (f := fun _ => 0) (fun y m => (not_not.1 fun u => o ⟨y, m, u⟩).symm) (Asymptotics.isBigO_zero _ _)))
  obtain ⟨m, m1, f, f1, f2, linear_recurrence_eq_lem_228⟩ := matrixLinearDef_38 cn matrix_linear_le_lem_368 core_arithmetic_le_lem_6338 cls E v.hp.1 (cp.coprime_dvd_left lv.2.1) g1 g2
  have MatrixLinearNs996 : (0 : ℝ) ≤ N := N.cast_nonneg
  refine ⟨_, f, le_trans ?_ ((matrix_linear_eq_zero_lem_1192 _ (by linarith)).trans (pow_le_pow_right₀ (by linarith) (Nat.le_add_left _ _))), f1, f2,
    fun α i => ?_⟩
  · rw [Nat.cast_mul]
    exact mul_le_mul (mvpolyPolyDef_950.trans (by gcongr; linarith)) ((Nat.cast_le.2 m1).trans (by rw [Nat.cast_pow]; gcongr; linarith))
      m.cast_nonneg (by positivity)
  obtain ⟨g, a, o⟩ := abs_sum_eq_lem_10 α i
  obtain ⟨g', a', e1⟩ := (linear_recurrence_eq_lem_990 D₀ D _ X Γ M A' h_step_hyp_14816 s0 α (sub i)).2 p E v.hp.1 cp g (m₁ a)
  obtain ⟨t, rfl⟩ := lv.2.1
  refine linear_recurrence_eq_lem_228 g' ⟨a'.1, a'.2.1, matrix_linear_iff_lem_632.2 ((matrix_linear_iff_lem_632.1 a'.2.2).imp fun _ ⟨T, u, u'⟩ => ⟨_, nsmul_mem u t, u'.trans (mul_smul _ _ _)⟩)⟩ _
    ((pb α (sub i)).1.2 _ polynomial_rings_eq_of_mvpoly_poly_lem_1356.1) ?_
  rw [← matrix_linear_eq_of_matrix_lem_776, ← e1, matrix_linear_eq_of_matrix_lem_776]
  exact coreArithmeticDef_2204 _ (Finset.mem_union_right _ ((hP' _).2 ⟨α, sub i, g, a, rfl⟩)) o

end PureShimura.CombinatoricsGraphNs948.CoreArithmeticNs3744
