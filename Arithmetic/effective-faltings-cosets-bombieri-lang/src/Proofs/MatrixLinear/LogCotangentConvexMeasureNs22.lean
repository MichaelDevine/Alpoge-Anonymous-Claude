module
public import Proofs.ArtinGalois.LogCotangentMatrixLinearNs902
public import Proofs.MatrixLinear.MatrixLinearNs708ConvexMeasureEq

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open MvPolynomial PolynomialRingsNs1216

namespace MatrixLinearNs286
variable (S : MatrixLinearNs708) {K : Type} [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K]

abbrev ConvexMeasureNs22 (S : MatrixLinearNs708) : Type :=
  (Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) S.k) × MvPolynomial (Fin (S.r + 1)) S.k

def IsArtinGaloisPropPred152 (n : ℤ) (Φ : Set (ConvexMeasureNs22 S)) : Prop :=
  ∀ (M : Type) [Field M] [Algebra S.k M] (p : S.G.CoreArithmeticNs62 M) (x : Fin (S.r + 1) → M), p.ConvexMeasureNs74 x →
    (∃ φ ∈ Φ, aeval x φ.2 ≠ 0) ∧ ∀ φ ∈ Φ, aeval x φ.2 ≠ 0 → (n • p).ConvexMeasureNs74 fun l => aeval x (φ.1 l)

def IsMvpolyPolyAbsExistsPred (Φ Ψ : Set (ConvexMeasureNs22 S)) : Set (ConvexMeasureNs22 S) :=
  {χ | ∃ φ ∈ Φ, ∃ ψ ∈ Ψ, ∃ j l, χ = (fun l' => bind₁ (Sum.elim φ.1 ψ.1) (S.G.law j l'),
    φ.2 * ψ.2 * bind₁ (Sum.elim φ.1 ψ.1) (S.G.law j l))}

private theorem matrix_linear_eq_of_mvpoly_poly_lem_410 {M : Type} [Field M] [Algebra S.k M] (x : Fin (S.r + 1) → M)
    (f g : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) S.k) (q : MvPolynomial (Fin (S.r + 1) ⊕ Fin (S.r + 1)) S.k) :
    aeval x (bind₁ (Sum.elim f g) q) = aeval (Sum.elim (fun l => aeval x (f l)) fun l => aeval x (g l)) q := by
  have h : (fun i => aeval x (Sum.elim f g i)) = Sum.elim (fun l => aeval x (f l)) fun l => aeval x (g l) := by
    funext i
    cases i <;> rfl
  rw [aeval_bind₁, h]

theorem matrix_linear_prop_lem_2190 {n m : ℤ} {Φ Ψ : Set (ConvexMeasureNs22 S)} (hΦ : IsArtinGaloisPropPred152 S n Φ) (hΨ : IsArtinGaloisPropPred152 S m Ψ) :
    IsArtinGaloisPropPred152 S (n - m) (IsMvpolyPolyAbsExistsPred S Φ Ψ) := by
  intro M _ _ p x hx
  obtain ⟨⟨φ, hφ, h_ne_zero_hyp_34⟩, h_eq_hyp_5178⟩ := hΦ M p x hx
  obtain ⟨⟨ψ, hψ, h_ne_zero_hyp_1598⟩, h_mem_hyp_4094⟩ := hΨ M p x hx
  refine ⟨?_, ?_⟩
  · obtain ⟨j, l, hjl⟩ := S.G.complete M _ _ _ _ (h_eq_hyp_5178 φ hφ h_ne_zero_hyp_34) (h_mem_hyp_4094 ψ hψ h_ne_zero_hyp_1598)
    refine ⟨_, ⟨φ, hφ, ψ, hψ, j, l, rfl⟩, ?_⟩
    simp only [map_mul, matrix_linear_eq_of_mvpoly_poly_lem_410]
    exact mul_ne_zero (mul_ne_zero h_ne_zero_hyp_34 h_ne_zero_hyp_1598) hjl
  · rintro _ ⟨φ', hφ', ψ', hψ', j, l, rfl⟩ h0
    simp only [map_mul, matrix_linear_eq_of_mvpoly_poly_lem_410] at h0
    have h1 := S.G.sound M _ _ _ _ (h_eq_hyp_5178 φ' hφ' (left_ne_zero_of_mul (left_ne_zero_of_mul h0)))
      (h_mem_hyp_4094 ψ' hψ' (right_ne_zero_of_mul (left_ne_zero_of_mul h0))) j l (right_ne_zero_of_mul h0)
    simp only [sub_zsmul, ← sub_eq_add_neg, matrix_linear_eq_of_mvpoly_poly_lem_410]
    exact h1

theorem matrix_linear_exists_lem_1086 : IsArtinGaloisPropPred152 S 1 {((fun l => X l), 1)} := by
  intro M _ _ p x hx
  refine ⟨⟨_, rfl, by simp⟩, ?_⟩
  rintro _ rfl -
  simpa using hx

theorem matrix_linear_exists_lem_210 (n : ℤ) : ∃ Φ, IsArtinGaloisPropPred152 S n Φ := by
  have h1 := matrix_linear_exists_lem_1086 S
  have h0 := matrix_linear_prop_lem_2190 S h1 h1
  rw [sub_self] at h0
  have hm := matrix_linear_prop_lem_2190 S h0 h1
  rw [zero_sub] at hm
  induction n using Int.induction_on with
  | zero => exact ⟨_, h0⟩
  | succ i ih =>
    obtain ⟨Φ, hΦ⟩ := ih
    have h := matrix_linear_prop_lem_2190 S hΦ hm
    rw [sub_neg_eq_add] at h
    exact ⟨_, h⟩
  | pred i ih =>
    obtain ⟨Φ, hΦ⟩ := ih
    exact ⟨_, matrix_linear_prop_lem_2190 S hΦ h1⟩

private theorem artin_galois_iff_of_mvpoly_poly_lem_12 {M : Type} [Field M] [Algebra S.k M] [Algebra S.E M] {P : S.G.CoreArithmeticNs62 M}
    {x y : Fin (S.r + 1) → M} (hx : P.ConvexMeasureNs74 x) (hy : P.ConvexMeasureNs74 y) {q : MvPolynomial (Fin (S.r + 1)) S.E} {e : ℕ}
    (hq : q.IsHomogeneous e) : aeval x q = 0 ↔ aeval y q = 0 := by
  obtain ⟨u, hu, rfl⟩ := hx.artin_galois_ne_zero_lem_280 hy
  rw [MatrixLinearNs2620.polynomial_rings_eq_of_mvpoly_poly_lem_662 hq, mul_eq_zero, or_iff_right (pow_ne_zero _ hu)]

theorem matrix_linear_eq_zero_of_mvpoly_poly_lem_70 {A : Set (S.G.CoreArithmeticNs62 S.E)} {P : S.G.CoreArithmeticNs62 K} (hA : S.IsMvpolyPolyEqZeroPred46 A P)
    {ξ : Fin (S.r + 1) → K} {b : Fin (S.r + 1)} (hξ : P.ConvexMeasureNs74 ξ) (hb : ξ b = 1) (Q : MvPolynomial (Fin (S.r + 1)) S.E)
    (hQ : ∀ p ∈ A, ∀ x, p.ConvexMeasureNs74 x → x b = 1 → aeval x Q = 0) : aeval ξ Q = 0 := by
  obtain ⟨q, hq, matrix_linear_eq_of_mvpoly_poly_lem_12⟩ := mvpoly_poly_eq_lem_2184 Q b Q.totalDegree le_rfl
  have h_step_hyp_62548 := (isHomogeneous_X S.E b).mul hq
  have h := hA _ _ h_step_hyp_62548 fun p hp => by
    by_cases h0 : p.1.rep b = 0
    · simp [h0]
    · have hx := (CoreArithmeticNs62.polynomial_rings_ne_zero_lem_292 p).smul (inv_ne_zero h0)
      have hxb : ((p.1.rep b)⁻¹ • p.1.rep) b = 1 := by simp [h0]
      rw [artin_galois_iff_of_mvpoly_poly_lem_12 S (CoreArithmeticNs62.polynomial_rings_ne_zero_lem_292 p) hx h_step_hyp_62548, map_mul, matrix_linear_eq_of_mvpoly_poly_lem_12 S.E _ hxb, hQ p hp _ hx hxb, mul_zero]
  rw [artin_galois_iff_of_mvpoly_poly_lem_12 S (CoreArithmeticNs62.polynomial_rings_ne_zero_lem_292 P) hξ h_step_hyp_62548, map_mul, matrix_linear_eq_of_mvpoly_poly_lem_12 K ξ hb, aeval_X, hb, one_mul] at h
  exact h

theorem matrix_linear_prop_lem_2424 {A : Set (S.G.CoreArithmeticNs62 S.E)} {P : S.G.CoreArithmeticNs62 K} (hA : S.IsMvpolyPolyEqZeroPred46 A P) (n : ℤ) :
    S.IsMvpolyPolyEqZeroPred46 ((n • ·) '' A) (n • P) := by
  intro q e hq h_mem_hyp_1406
  obtain ⟨Φ, hΦ⟩ := matrix_linear_exists_lem_210 S n
  obtain ⟨o, ξ, ho, hξ⟩ := CoreArithmeticNs62.polynomial_rings_exists_lem_808 S.homogeneous P
  obtain ⟨⟨φ, hφ, h_ne_zero_hyp_34⟩, h_step_hyp_30678⟩ := hΦ K P ξ hξ
  set Q : MvPolynomial (Fin (S.r + 1)) S.E :=
    map (algebraMap S.k S.E) φ.2 * bind₁ (fun l => map (algebraMap S.k S.E) (φ.1 l)) q with hQ
  have h_step_hyp_20682 : ∀ {M : Type} [Field M] [Algebra S.k M] [Algebra S.E M] [IsScalarTower S.k S.E M]
      (x : Fin (S.r + 1) → M), aeval x Q = aeval x φ.2 * aeval (fun l => aeval x (φ.1 l)) q := by
    intro M _ _ _ _ x
    simp only [hQ, map_mul, aeval_map_algebraMap, aeval_bind₁]
  have h0 : aeval ξ Q = 0 := matrix_linear_eq_zero_of_mvpoly_poly_lem_70 S hA hξ ho.2.1 Q fun p hp x hx _ => by
    rw [h_step_hyp_20682]
    by_cases hg : aeval x φ.2 = 0
    · rw [hg, zero_mul]
    · have hnp := (hΦ S.E p x hx).2 φ hφ hg
      rw [(artin_galois_iff_of_mvpoly_poly_lem_12 S (CoreArithmeticNs62.polynomial_rings_ne_zero_lem_292 _) hnp hq).1 (h_mem_hyp_1406 _ ⟨p, hp, rfl⟩), mul_zero]
  rw [h_step_hyp_20682, mul_eq_zero, or_iff_right h_ne_zero_hyp_34] at h0
  exact (artin_galois_iff_of_mvpoly_poly_lem_12 S (CoreArithmeticNs62.polynomial_rings_ne_zero_lem_292 _) (h_step_hyp_30678 φ hφ h_ne_zero_hyp_34) hq).2 h0

private theorem matrix_linear_mem_lem_382 {L : Type} [Field L] [Algebra S.k L] [Algebra S.E L]
    [IsScalarTower S.k S.E L] {P : S.G.CoreArithmeticNs62 K} {p : S.G.CoreArithmeticNs62 L} (h : P.Specialises S.E p) :
    ∃ J : AddSubgroup (S.G.CoreArithmeticNs62 K × S.G.CoreArithmeticNs62 L), (P, p) ∈ J ∧ (∀ c, (S.const K c, S.const L c) ∈ J) ∧
      ∀ Q q, (Q, q) ∈ J → Q.Specialises S.E q := by
  obtain ⟨b, ξ, x, h_step_hyp_44974, hpx, -, -, hs⟩ := h.convex_measure_exists_lem_112 S.homogeneous
  obtain ⟨φ, hφ⟩ := MatrixLinearNs2620.mvpoly_poly_eq_lem_324 (E := S.E) ξ x hs
  let A := (aeval ξ : MvPolynomial (Fin (S.r + 1)) S.E →ₐ[S.E] K).range
  obtain ⟨J, matrix_eq_zero_lem_168, hc⟩ := S.convex_measure_eq_of_measurable_lem_46 A.val Subtype.val_injective φ
  refine ⟨J, (matrix_eq_zero_lem_168 P p).2 ⟨fun l => ⟨ξ l, X l, aeval_X ξ l⟩, h_step_hyp_44974, ?_⟩, hc, fun Q q hQ => ?_⟩
  · convert hpx using 1
    funext l
    exact hφ l
  · obtain ⟨z, h1, h2⟩ := (matrix_eq_zero_lem_168 Q q).1 hQ
    exact CoreArithmeticNs62.artin_galois_prop_of_inj_lem_4 A.val Subtype.val_injective φ z h1 h2

theorem matrix_linear_prop_lem_350 {L : Type} [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L]
    {P : S.G.CoreArithmeticNs62 K} {p : S.G.CoreArithmeticNs62 L} (h : P.Specialises S.E p) (c : S.G.CoreArithmeticNs62 S.E) :
    (P + S.const K c).Specialises S.E (p + S.const L c) := by
  obtain ⟨J, hP, hc, matrix_eq_zero_lem_168⟩ := matrix_linear_mem_lem_382 S h
  exact matrix_eq_zero_lem_168 _ _ (J.add_mem hP (hc c))

theorem mvpoly_poly_eq_lem_1484 (c : S.G.CoreArithmeticNs62 S.E) : S.const S.E c = c :=
  (S.G.polynomial_rings_eq_lem_3870 S.homogeneous _ (CoreArithmeticNs62.polynomial_rings_ne_zero_lem_292 c)).ext (by simpa using CoreArithmeticNs62.polynomial_rings_ne_zero_lem_292 c)

theorem matrix_linear_le_lem_2450 {P : S.G.CoreArithmeticNs62 K} (hP : S.CoreArithmeticNs18 P) {S₀ : AddSubgroup (S.G.CoreArithmeticNs62 S.E)}
    (h_eq_hyp_2056 : S₀ ≤ S.artinGaloisDef_1462 P) (log_height_le_lem_26 : MatrixLinearNs18 S₀) {R : ℕ} (hR : R ≠ 0) : S₀ ≤ S.artinGaloisDef_1462 (R • P) := by
  intro s hs
  obtain ⟨s', hs', rfl⟩ := log_height_le_lem_26 R hR s hs
  obtain ⟨τ, hτ⟩ := MatrixLinearNs708.CoreArithmeticNs18.core_arithmetic_prop_lem_1742 S hP
  rw [S.artin_galois_iff_lem_514]
  intro p hp
  set b : S.artinGaloisDef_1462 P := ⟨s', h_eq_hyp_2056 hs'⟩
  have hb : (b : S.G.CoreArithmeticNs62 S.E) = s' := rfl
  have mvpoly_poly_coeff_eq_lem_106 : S.G.map S.homogeneous ((τ (.ofAdd b) : K →ₐ[S.E] K).restrictScalars S.k) (R • P) =
      R • P + S.const K (R • s') := by
    rw [map_nsmul, hτ, hb, nsmul_add, ← map_nsmul]
  rw [← S.matrix_linear_eq_lem_944 (τ (.ofAdd b) : K →ₐ[S.E] K) (R • P), mvpoly_poly_coeff_eq_lem_106]
  have h := matrix_linear_prop_lem_350 S (P := R • P) (p := p) hp (R • s')
  rwa [mvpoly_poly_eq_lem_1484] at h

theorem matrix_linear_eq_lem_4690 (D : Derivation S.E K K) (P : S.G.CoreArithmeticNs62 K) (n : ℕ) :
    S.artinGaloisDef_1510 D (n • P) = n • S.artinGaloisDef_1510 D P := by
  funext a
  simp only [MatrixLinearNs708.artinGaloisDef_1510, map_nsmul, Pi.smul_apply]

end MatrixLinearNs286

open MatrixLinearNs286 in
theorem matrix_linear_eq_lem_8796 : MatrixLinearNs286 := by
  intro h1 R hR S K _ _ _ _ P hP S₀ h_eq_hyp_2056 log_height_le_lem_26 F hF T A hA hx
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap S.E K).injective
  obtain ⟨K₀, P₀, hP₀, mvpoly_poly_coeff_eq_lem_106⟩ := S.core_arithmetic_exists_lem_110 (R • P)
  have hloc : S.abelianHeightsDef_224 P₀ = S.abelianHeightsDef_224 (R • P) := by rw [← mvpoly_poly_coeff_eq_lem_106, S.matrix_linear_eq_lem_944]
  have hstab : S.artinGaloisDef_1462 P₀ = S.artinGaloisDef_1462 (R • P) := by
    unfold MatrixLinearNs708.artinGaloisDef_1462
    rw [hloc]
  have hspec : (R • P).Specialises S.E P₀ := by
    rw [← mvpoly_poly_coeff_eq_lem_106]
    exact CoreArithmeticNs62.artin_galois_prop_of_inj_lem_4 K₀.val K₀.val.toRingHom.injective (AlgHom.id S.E K₀) P₀.1.rep
      (S.G.polynomial_rings_eq_lem_3870 S.homogeneous _ (CoreArithmeticNs62.polynomial_rings_ne_zero_lem_292 P₀)) (CoreArithmeticNs62.polynomial_rings_ne_zero_lem_292 P₀)
  have h_cont_eq_hyp : S.IsMvpolyPolyEqZeroPred34 P₀ ((R • ·) '' A) := by
    refine ⟨?_, fun q e hq h_mem_hyp_1406 => hspec q e hq ?_⟩
    · rintro _ ⟨x, hxA, rfl⟩
      show R • x ∈ S.abelianHeightsDef_224 P₀
      rw [hloc]
      have h := S.matrix_linear_prop_lem_1904 (P := P) (p := x) (hA.1 hxA) R
      have h' : (R • P).Specialises S.E (R • x) := by simpa only [natCast_zsmul] using h
      exact h'
    · have h := matrix_linear_prop_lem_2424 S hA.2 R
      simp only [natCast_zsmul] at h
      exact h q e hq h_mem_hyp_1406
  have h_coeff_nat_deg_eq_hyp := h1 S K₀ P₀ hP₀ S₀ (by rw [hstab]; exact matrix_linear_le_lem_2450 S hP h_eq_hyp_2056 log_height_le_lem_26 hR) log_height_le_lem_26 F hF T _ h_cont_eq_hyp
    (by
      rintro _ ⟨x, hxA, rfl⟩
      refine ⟨fun τ hτ => ?_, fun O hO => ?_⟩
      · rw [one_smul]
        exact (hx x hxA).1 τ hτ
      · rw [one_smul]
        exact (hx x hxA).2 O hO)
  intro lam val_fld_4140 D
  have h_step_hyp_14068 : (R : K) ≠ 0 := Nat.cast_ne_zero.2 hR
  have h_step_hyp_41214 : ∀ v : Fin S.ω.g → S.E,
      (∃ D₀ : Derivation S.E K₀ K₀, S.artinGaloisDef_1510 D₀ P₀ = fun a => algebraMap S.E K₀ (v a)) → ∑ a, lam a * v a = 0 := by
    rintro v core_arithmetic_eq_lem_15176
    obtain ⟨D₁, h_le_hyp_11480⟩ := (S.matrix_linear_eq_lem_11296 K₀.val P₀ v).2 core_arithmetic_eq_lem_15176
    rw [mvpoly_poly_coeff_eq_lem_106, matrix_linear_eq_lem_4690] at h_le_hyp_11480
    have hv' := val_fld_4140 (fun a => v a / R) ⟨D₁, funext fun a => by
      have h := congrFun h_le_hyp_11480 a
      simp only [Pi.smul_apply, nsmul_eq_mul] at h
      show S.artinGaloisDef_1510 D₁ P a = algebraMap S.E K (v a / R)
      rw [map_div₀, map_natCast, eq_div_iff h_step_hyp_14068, ← h, mul_comm]⟩
    have h_step_hyp_56502 : (R : S.E) ≠ 0 := Nat.cast_ne_zero.2 hR
    simp only [mul_div_assoc', ← Finset.sum_div, div_eq_zero_iff, h_step_hyp_56502, or_false] at hv'
    exact hv'
  have hD := h_coeff_nat_deg_eq_hyp lam h_step_hyp_41214
  have key : ∀ v ∈ Submodule.span K
      (Set.range fun (D₀ : Derivation S.E K₀ K₀) (_ : Unit) a => K₀.val (S.artinGaloisDef_1510 D₀ P₀ a)),
      ∑ a, lam a • v () a = 0 := by
    intro v core_arithmetic_eq_lem_15176
    induction core_arithmetic_eq_lem_15176 using Submodule.span_induction with
    | mem v core_arithmetic_eq_lem_15176 =>
      obtain ⟨D₀, rfl⟩ := core_arithmetic_eq_lem_15176
      have h := congrArg K₀.val (hD D₀)
      simp only [Algebra.smul_def, map_sum, map_mul, AlgHom.commutes, map_zero] at h ⊢
      exact h
    | zero => simp
    | add v w _ _ core_arithmetic_eq_lem_15176 hw => simp only [Pi.add_apply, smul_add, Finset.sum_add_distrib, core_arithmetic_eq_lem_15176, hw, add_zero]
    | smul c v _ core_arithmetic_eq_lem_15176 =>
      have h : ∑ a, lam a • (c • v) () a = c * ∑ a, lam a • v () a := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        simp only [Pi.smul_apply, smul_eq_mul, Algebra.smul_def]
        ring
      rw [h, core_arithmetic_eq_lem_15176, mul_zero]
  have hmem := (S.submodule_iff_lem_58 K₀.val (fun _ : Unit => P₀) fun _ => S.artinGaloisDef_1510 D (R • P)).1
    ⟨D, fun _ => by rw [mvpoly_poly_coeff_eq_lem_106]⟩
  have h : ∑ a, lam a • S.artinGaloisDef_1510 D (R • P) a = 0 := key _ hmem
  have hsplit : ∑ a, lam a • S.artinGaloisDef_1510 D (R • P) a = (R : K) * ∑ a, lam a • S.artinGaloisDef_1510 D P a := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    have h2 : S.artinGaloisDef_1510 D (R • P) a = (R : K) * S.artinGaloisDef_1510 D P a := by
      rw [matrix_linear_eq_lem_4690, Pi.smul_apply, nsmul_eq_mul]
    rw [h2, Algebra.smul_def, Algebra.smul_def]
    ring
  rw [hsplit] at h
  exact (mul_eq_zero.1 h).resolve_left h_step_hyp_14068

end Corollaries.LogCotangent
