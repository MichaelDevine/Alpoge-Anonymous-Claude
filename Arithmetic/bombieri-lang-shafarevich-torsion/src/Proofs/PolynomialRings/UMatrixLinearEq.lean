import Proofs.PolynomialRings.USplit
import Proofs.PolynomialRings.UAbelianHeightsEq
import Proofs.ArtinGalois.UCardNcardAbs
import Proofs.ArtinGalois.PolynomialRingsNs1370ComplexAnalyticNs108
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinGaloisNs2890.PolynomialRingsNs1370.U
open MvPolynomial Matrix
open Filter hiding map map_map map_id map_one map_mul map_add map_zero map_injective map_neg map_inv map_div map_smul
open PolynomialRingsNs (ArtinGaloisStruct462 MatrixLinearNs2040 PolynomialRingsNs232)
open ArtinGaloisNs2890.ArtinGaloisNs2840 (ArtinGaloisNs846 ArtinGaloisNs1262 PolynomialRingsNs1702)
open scoped Classical
variable {δ : ℕ} (S : ArtinGaloisNs56 δ) {f : PolynomialRingsNs.ArtinGaloisNs82 S.PolynomialRingsStruct14 2}
def matrix_linear_eq_lem_166 (n : ℕ) (j : ℤ) : ℕ := (S.d n).C.e (S.core_arithmetic_eq_of_matrix_lem_476 n j)
def coreArithmeticDef_44 (n : ℕ) (j : ℤ) : ArtinGaloisNs2890.ArtinGaloisNs82 ArtinGaloisStruct462 1 (matrix_linear_eq_lem_166 S n j) := ((S.d n).C.φ (S.core_arithmetic_eq_of_matrix_lem_476 n j)).map (S.d n).σ
theorem matrix_linear_eq_lem_192 (hf : S.PolynomialRingsNs202 f) (j : ℤ) : ∀ᶠ n in convexMeasureDef_686, 0 < matrix_linear_eq_lem_166 S n j ∧ matrix_linear_eq_lem_166 S n j ≤ δ ^ 2 ∧ matrix_linear_eq_lem_166 S n j * S.m n (j + 1) = δ * S.m n j ∧
    ∃ c : ArtinGaloisStruct462, c ≠ 0 ∧ ∀ i, bind₁ (coreArithmeticDef_44 S n j).F (S.ι n (j + 1) i) = C c * bind₁ (S.ι n j) (S.sum_iff_lem n (f.F i)) := by
  filter_upwards [S.artin_galois_eventually_lem_76 j 1, hf.2] with n ⟨_, l1, sqrtNormIntegralDef⟩ b
  rw [Nat.cast_one] at l1
  obtain ⟨s1, s2, -, c, witt_subspace_eq_lem_2272⟩ := (S.d n).C.step (S.core_arithmetic_eq_of_matrix_lem_476 n j) (by omega)
  rw [← l1] at s1 witt_subspace_eq_lem_2272
  have e0 : 0 < matrix_linear_eq_lem_166 S n j := Nat.pos_of_ne_zero fun z => (Nat.mul_pos (two_pos.trans_le S.two) (S.card_abs_prod_le_lem n j).nat_deg_exists_lem_2).ne'
    (s1.symm.trans (mul_eq_zero_of_left z _))
  have k : ∀ i, bind₁ (coreArithmeticDef_44 S n j).F (S.ι n (j + 1) i) = C ((S.d n).σ c) * bind₁ (S.ι n j) (S.sum_iff_lem n (f.F i)) := fun i => by
    have := congrArg (map (S.d n).σ) (witt_subspace_eq_lem_2272 i)
    rw [map_mul, map_bind₁, map_bind₁, map_C, ← b] at this
    exact this
  refine ⟨e0, s2, s1, _, fun z => one_ne_zero ((S.card_abs_prod_le_lem n (j + 1)).nz 1 fun i => ?_), k⟩
  rw [not_not.1 (mt ((coreArithmeticDef_44 S n j).matrix_linear_ne_zero_lem_328 e0) (not_not.2 ((k i).trans (by rw [z, map_zero, zero_mul])))), map_zero]
theorem polynomial_rings_ne_zero_lem_512 (hf : S.PolynomialRingsNs202 f) (j : ℤ) {A : MatrixLinearNs2040 S.PolynomialRingsStruct14 2} {d : ℕ} (h : A.IsHomogeneous d) : ∀ᶠ n in convexMeasureDef_686, ∃ c : ArtinGaloisStruct462, c ≠ 0 ∧
    bind₁ (coreArithmeticDef_44 S n j).F (bind₁ (S.ι n (j + 1)) (S.sum_iff_lem n A)) = C c * bind₁ (S.ι n j) (S.sum_iff_lem n (f.pull A)) := by
  filter_upwards [matrix_linear_eq_lem_192 S hf j, S.artin_galois_eventually_of_mvpoly_poly_lem_14 f.F A] with n ⟨_, _, _, c, c0, e⟩ b
  refine ⟨c ^ d, pow_ne_zero _ c0, ?_⟩
  rw [show S.sum_iff_lem n (f.pull A) = _ from b, bind₁_bind₁, bind₁_bind₁, funext e, map_pow]
  exact PolynomialRingsNs.matrix_linear_eq_lem_5798 (S.artin_galois_iff_lem_698 h n) (C c) _
theorem matrix_linear_mem_of_mvpoly_poly_lem_134 (hf : S.PolynomialRingsNs202 f) (u : S.ArtinGaloisNs1860) (j : ℤ) : ∀ K, ∀ᶠ n in convexMeasureDef_686, K ≤ S.m n j := by
  have := S.two
  induction j using Int.induction_on with
  | zero => exact u.eventually_ge_atTop
  | succ i ih => exact fun K => ((ih (δ * K)).and (matrix_linear_eq_lem_192 S hf i)).mono fun n ⟨a, _, b, c, _⟩ =>
      Nat.le_of_mul_le_mul_left (c := δ ^ 2) (by nlinarith [Nat.mul_le_mul_right (S.m n (i + 1)) b]) (by positivity)
  | pred i ih =>
    intro K
    filter_upwards [ih (δ * K), matrix_linear_eq_lem_192 S hf (-i - 1)] with n a ⟨b, _, c, _⟩
    rw [sub_add_cancel] at c
    exact Nat.le_of_mul_le_mul_left (c := δ) (a.trans ((Nat.le_mul_of_pos_left _ b).trans_eq c)) (by omega)
theorem val_le_of_mvpoly_poly_lem (j : ℤ) (a : CoreArithmeticNs226) : ∀ᶠ n in convexMeasureDef_686, suppCoeffDef n (S.p j a) = IsConvexMeasureExistsPred2 (S.ι n j) (a.at n).rep :=
  (eventually_all.2 fun i => polynomial_rings_iff_lem_82 fun n => IsConvexMeasureExistsPred2 (S.ι n j) (a.at n).rep i).mono fun _ => funext
theorem core_arithmetic_eq_zero_lem_70 {j : ℤ} {a : CoreArithmeticNs226} {A : MatrixLinearNs2040 S.PolynomialRingsStruct14 2} :
    aeval (S.p j a) A = 0 ↔ ∀ᶠ n in convexMeasureDef_686, eval (a.at n).rep (bind₁ (S.ι n j) (S.sum_iff_lem n A)) = 0 :=
  S.mvpoly_poly_iff_lem_6.trans (eventually_congr ((val_le_of_mvpoly_poly_lem S j a).mono fun n h => by rw [h, matrix_linear_eq_lem_13820]; rfl))
theorem polynomial_rings_iff_lem_50 (j : ℤ) (a : CoreArithmeticNs226) : ∀ᶠ n in convexMeasureDef_686, (S.φ j a).at n = witt_subspace_eq_lem_6 (coreArithmeticDef_44 S n j) (a.at n) := polynomial_rings_iff_lem_82 _
theorem det_deriv_iff_lem {j : ℤ} {a b : CoreArithmeticNs226} : S.φ j a = b ↔ ∀ᶠ n in convexMeasureDef_686, witt_subspace_eq_lem_6 (coreArithmeticDef_44 S n j) (a.at n) = b.at n :=
  polynomial_rings_iff_lem_360.trans (eventually_congr ((polynomial_rings_iff_lem_50 S j a).mono fun _ h => Eq.congr_left h))
theorem det_deriv_eventually_lem (f : PolynomialRingsNs.ArtinGaloisNs82 S.PolynomialRingsStruct14 2) : ∀ᶠ n in convexMeasureDef_686, S.sum_iff_lem n f.matrix_linear_eq_lem_128 = (of fun i j => pderiv j (S.sum_iff_lem n (f.F i))).det := by
  choose P hP using fun i => mvpoly_poly_eventually_lem_34 (map (algebraMap S.PolynomialRingsStruct14 Q) (f.F i))
  filter_upwards [polynomial_rings_eventually_of_mvpoly_poly_lem_28 (of fun i j => pderiv j (P i)).det, eventually_all.2 fun i => polynomial_rings_eventually_of_mvpoly_poly_lem_28 (P i)] with n a b
  rw [schemes_curves_eq_lem_202, schemes_curves_eq_lem_202] at a
  simp only [hP] at a b
  simp only [← b] at a
  exact (congrArg (val_mem_lem n) (schemes_curves_eq_lem_202 _ f.F)).trans a
theorem polynomial_rings_prop_lem_1902 (f : PolynomialRingsNs.ArtinGaloisNs82 S.PolynomialRingsStruct14 2) (A B : MatrixLinearNs2040 S.PolynomialRingsStruct14 2) : ∃ s : Finset Q, ∀ u,
    ArtinGaloisNs846 (Subfield.closure s) (map (algebraMap S.PolynomialRingsStruct14 Q) (f.pull^[u] A)) ∧
      ArtinGaloisNs846 (Subfield.closure s) (map (algebraMap S.PolynomialRingsStruct14 Q) (f.pull^[u] B)) := by
  have e : ∀ (s : Finset Q) (P : MatrixLinearNs2040 Q 2), P.coeffs ⊆ s → ArtinGaloisNs846 (Subfield.closure s) P := fun s P h α => by
    by_cases z : P.coeff α = 0
    exacts [z ▸ zero_mem _, Subfield.subset_closure (h (coeff_mem_coeffs α z))]
  refine ⟨(Finset.univ.biUnion fun i => (map (algebraMap S.PolynomialRingsStruct14 Q) (f.F i)).coeffs) ∪
    ((map (algebraMap S.PolynomialRingsStruct14 Q) A).coeffs ∪ (map (algebraMap S.PolynomialRingsStruct14 Q) B).coeffs), fun u => ?_⟩
  induction u with
  | zero => exact ⟨e _ _ (Finset.subset_union_left.trans Finset.subset_union_right),
      e _ _ (Finset.subset_union_right.trans Finset.subset_union_right)⟩
  | succ u ih =>
    simp only [Function.iterate_succ_apply', show ∀ P, f.pull P = bind₁ f.F P from fun _ => rfl, map_bind₁]
    refine ih.imp (polynomial_rings_prop_of_mvpoly_poly_lem_442 fun i => ?_) (polynomial_rings_prop_of_mvpoly_poly_lem_442 fun i => ?_) <;> exact e _ _ ((Finset.subset_biUnion_of_mem
      (fun i => (map (algebraMap S.PolynomialRingsStruct14 Q) (f.F i)).coeffs) (Finset.mem_univ i)).trans Finset.subset_union_left)
theorem card_le_lem_296 (hf : S.PolynomialRingsNs202 f) (u : S.ArtinGaloisNs1860) {ArtinGaloisNs842 : ℤ → ℕ → Finset PolynomialRingsNs244} {CoreArithmeticNs2796 : ℤ → ℕ → PolynomialRingsNs244 → Finset PolynomialRingsNs244}
    (ln : ∀ j, ∀ᶠ n in convexMeasureDef_686, CoreArithmeticNs1946 (witt_subspace_eq_lem_6 (coreArithmeticDef_44 S n j)) (matrix_linear_eq_lem_166 S n j) (ArtinGaloisNs842 j n) (CoreArithmeticNs2796 j n))
    (P : ℕ → ℤ → ℕ → PolynomialRingsNs244 → Prop) (c₀ : ℕ)
    (h0 : ∀ v j, ∀ᶠ n in convexMeasureDef_686, ∃ T : Finset PolynomialRingsNs244, T.card ≤ c₀ * S.m n j ∧ ∀ a, P v j n a → a ∈ T)
    (h1 : ∀ v j, ∀ᶠ n in convexMeasureDef_686, ∀ a, P v (j + 1) n (witt_subspace_eq_lem_6 (coreArithmeticDef_44 S n j) a) → P (v + 1) j n a) (j : ℤ) :
    S.N j {a | ∀ᶠ n in convexMeasureDef_686, P 0 j n (a.at n)} := by
  have key : ∀ w v j, ∃ K, ∀ᶠ n in convexMeasureDef_686, ∃ T : Finset PolynomialRingsNs244, T.card * δ ^ w ≤ c₀ * S.m n j + K ∧ ∀ a, P v j n a → a ∈ T := by
    intro w
    induction w with
    | zero => exact fun v j => ⟨0, by simpa using h0 v j⟩
    | succ w ih =>
      intro v j
      obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by ring⟩
      obtain ⟨K, h⟩ := ih (v + 1) i
      refine ⟨K * δ + 2 * δ ^ 2 * δ ^ (w + 1), ?_⟩
      filter_upwards [h, ln i, h1 v i, matrix_linear_eq_lem_192 S hf i] with n ⟨T, t1, t2⟩ l p ⟨e0, e1, e2, _⟩
      obtain ⟨T', s1, s2⟩ := l.card_le_lem_296 T
      refine ⟨T', Nat.le_of_mul_le_mul_left ?_ e0, fun b x => s2 b fun a y => t2 a (p a (y ▸ x))⟩
      generalize matrix_linear_eq_lem_166 S n i = e at e0 e1 e2 s1
      calc _ = e * T'.card * δ ^ (w + 1) := by ring
        _ ≤ (T.card + e * (2 * δ ^ 2)) * δ ^ (w + 1) := by gcongr; exact s1.trans (by gcongr)
        _ = T.card * δ ^ w * δ + e * (2 * δ ^ 2 * δ ^ (w + 1)) := by ring
        _ ≤ (c₀ * S.m n i + e * K) * δ + e * (2 * δ ^ 2 * δ ^ (w + 1)) := by
          gcongr; exact t1.trans (by gcongr; exact Nat.le_mul_of_pos_left _ e0)
        _ = c₀ * (δ * S.m n i) + e * (K * δ + 2 * δ ^ 2 * δ ^ (w + 1)) := by ring
        _ = _ := by rw [← e2]; ring
  intro c
  obtain ⟨K, h⟩ := key (c * (c₀ + 1)) 0 j
  obtain ⟨T, h⟩ := h.choice
  refine ⟨T, (h.and (matrix_linear_mem_of_mvpoly_poly_lem_134 S hf u j K)).mono fun n ⟨a, b⟩ => Nat.le_of_mul_le_mul_left (c := c₀ + 1) ?_ c₀.succ_pos,
    fun a x => (h.and x).mono fun n y => y.1.2 _ y.2⟩
  nlinarith [a.1, Nat.mul_le_mul_left (T n).card (Nat.lt_pow_self (n := c * (c₀ + 1)) S.two).le]

end ArtinGaloisNs2890.PolynomialRingsNs1370.U
