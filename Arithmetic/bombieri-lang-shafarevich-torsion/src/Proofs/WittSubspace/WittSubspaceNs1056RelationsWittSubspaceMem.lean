import Proofs.WittSubspace.WittSubspaceNs1056MvpolyPolyProd
import Proofs.WittSubspace.WittSubspaceNs1056CoeffMemWitt
import Proofs.WittSubspace.WittSubspaceNs1056WittProdEqPart2
import Proofs.WittSubspace.WittSubspaceNs1056MvpolyPoly276
import Proofs.WittSubspace.WittSubspaceNs1056WittSuppExists
import Proofs.WittSubspace.WittSubspaceNs1056WittEq100
import Proofs.PolynomialRings.WittSubspaceNs1056PrimeCoeffLt
import Proofs.WittSubspace.WittSubspaceNs1056SuppIffMvpoly
import Proofs.PolynomialRings.WittSubspaceNs1056PolynomialRings540
import Proofs.WittSubspace.WittSubspaceNs1056WittSubspaceMemPart2
import Proofs.MatrixLinear.WittSubspaceNs1056MatrixLinearMem
import Proofs.PolynomialRings.WittSubspaceNs82OneVariableNatDegSum
import Proofs.MatrixLinear.WittSubspaceNs1056WittSubspaceMem
import Proofs.MatrixLinear.WittSubspaceNs1056MvpolyPoly6
import Proofs.WittSubspace.WittSubspaceNs1056RelationsMatrixLinearMem

noncomputable section
namespace Arithmetic2.AllDegreesForm.PolynomialRingsNs232.WittSubspaceNs1056
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial Arithmetic2.WittSubspaceNs70 Arithmetic2.AllDegreesForm
open Arithmetic2.WittSubspaceNs82 (IsWittSubmoduleWittLePred2 IsSubmoduleAbsWittExistsPred wittSubspaceDef_772 wittSubspaceDef_568 wittSubspaceDef_852 wittSubspaceDef_242 IsCoeffNatDegTotDegLePred IsCardLePred44)
open Arithmetic2.WittSubspaceNs82.WittSubspaceNs1056 (primeDef_202 wittMvpolyPolyDef_10 mvpolyPolyDef_18)
open Arithmetic2.WittSubspaceNs82.WittSubspaceNs1056.WittSubspaceRelationsNs4 (matrix_linear_mem_lem_974 witt_subspace_mem_lem_418 witt_subspace_mem_of_submodule_lem_2 witt_subspace_mem_of_submodule_lem_26 matrix_linear_mem_of_submodule_lem_122
  sum_mem_lem_860 witt_subspace_le_lem_838)

namespace WittSubspaceRelationsNs

section WittSubspaceNs896
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}

theorem witt_subspace_mem_lem_610 {u v : CoreArithmeticNs16 K dep} {c : ℝ} (hu : u ∈ IsSubmoduleAbsLePred p dep K 1 c) (core_arithmetic_eq_lem_15176 : v ∈ IsSubmoduleAbsLePred p dep K 1 c) (g G : ℕ) :
    ∃ A B : CoreArithmeticNs16 K dep, (u + v) ^ (g + G) = u ^ g * A + v ^ G * B ∧ A ∈ IsSubmoduleAbsLePred p dep K 1 (G * c) ∧
      B ∈ IsSubmoduleAbsLePred p dep K 1 (g * c) := by
  set n := g + G with hn
  refine ⟨∑ i ∈ (Finset.range (n + 1)).filter (fun i => g ≤ i), (n.choose i) • (u ^ (i - g) * v ^ (n - i)),
    ∑ i ∈ (Finset.range (n + 1)).filter (fun i => ¬g ≤ i), (n.choose i) • (u ^ i * v ^ (n - i - G)), ?_, ?_, ?_⟩
  · rw [add_pow, ← Finset.sum_filter_add_sum_filter_not (Finset.range (n + 1)) (fun i => g ≤ i)]
    simp only [Finset.mul_sum]
    refine congrArg₂ (· + ·) ?_ ?_
    · refine Finset.sum_congr rfl fun i hi => ?_
      have hi' := (Finset.mem_filter.1 hi).2
      have e : u ^ i = u ^ g * u ^ (i - g) := by rw [← pow_add, Nat.add_sub_cancel' hi']
      rw [mul_smul_comm, nsmul_eq_mul, e]
      ring
    · refine Finset.sum_congr rfl fun i hi => ?_
      obtain ⟨hi1, norm_le_lem_352⟩ := Finset.mem_filter.1 hi
      have h_le_hyp_11778 := Finset.mem_range.1 hi1
      have e : v ^ (n - i) = v ^ G * v ^ (n - i - G) := by rw [← pow_add]; congr 1; omega
      rw [mul_smul_comm, nsmul_eq_mul, e]
      ring
  · refine Submodule.sum_mem _ fun i hi => Submodule.smul_of_tower_mem _ _ (matrix_linear_mem_lem_974 (le_of_eq ?_)
      (witt_subspace_mem_lem_190 (abs_mem_lem_232 hu (i - g)) (abs_mem_lem_232 core_arithmetic_eq_lem_15176 (n - i))))
    have hi' := (Finset.mem_filter.1 hi).2
    have hi1 := Finset.mem_range.1 (Finset.mem_filter.1 hi).1
    rw [← add_mul, ← Nat.cast_add, show i - g + (n - i) = G by omega]
  · refine Submodule.sum_mem _ fun i hi => Submodule.smul_of_tower_mem _ _ (matrix_linear_mem_lem_974 (le_of_eq ?_)
      (witt_subspace_mem_lem_190 (abs_mem_lem_232 hu i) (abs_mem_lem_232 core_arithmetic_eq_lem_15176 (n - i - G))))
    have hi' := (Finset.mem_filter.1 hi).2
    rw [← add_mul, ← Nat.cast_add, show i + (n - i - G) = g by omega]

theorem witt_subspace_prop_of_submodule_lem_2 {N : Submodule K (CoreArithmeticNs16 K dep)} {a z b ρ φ ψ ArtinGaloisNs1088 E : CoreArithmeticNs16 K dep} {s : K} (hs : s ≠ 0)
    {K' G g : ℕ} {c Ψ : ℝ} (hΨ : 0 ≤ Ψ)
    (ha : a ∈ IsSubmoduleAbsLePred p dep K 1 1) (hz : z ∈ IsSubmoduleAbsLePred p dep K 1 1) (hb : b ∈ IsSubmoduleAbsLePred p dep K 1 1)
    (hρ : ρ ∈ IsSubmoduleAbsLePred p dep K 1 1) (hφ : φ ∈ IsSubmoduleAbsLePred p dep K 1 1) (hψ : ψ ∈ IsSubmoduleAbsLePred p dep K 1 Ψ) (h_step_hyp_29500 : ArtinGaloisNs1088 ∈ IsSubmoduleAbsLePred p dep K 1 c)
    (hzb : z * b + ρ * φ - algebraMap K (CoreArithmeticNs16 K dep) s ∈ N) (hφψ : φ - a ^ K' * ψ ∈ N)
    (hx : a ^ (K' * G) * E - b ^ g * ArtinGaloisNs1088 ∈ N * IsSubmoduleAbsLePred p dep K 1 c)
    (hE : E ∈ (Submodule.span K {ψ ^ G} ⊔ N) * IsSubmoduleAbsLePred p dep K 1 c) :
    ArtinGaloisNs1088 ∈ (Submodule.span K {φ ^ G} ⊔ N) *
      IsSubmoduleAbsLePred p dep K 1 (c + 2 * g + 2 * G + K' * G + G * (K' + Ψ + 1)) := by
  rw [Submodule.sup_mul] at hE
  obtain ⟨y, hy, e, he, rfl⟩ := Submodule.mem_sup.1 hE
  obtain ⟨d, hd, rfl⟩ := Submodule.mem_span_singleton_mul.1 hy
  set x := algebraMap K (CoreArithmeticNs16 K dep) s with hxs
  have h_le_hyp_1222 : (0 : ℝ) ≤ K' * G := by positivity
  have h_le_hyp_6284 : (0 : ℝ) ≤ G * (K' + Ψ + 1) := by positivity
  have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have h_ne_zero_hyp_1506 : (0 : ℝ) ≤ G := Nat.cast_nonneg G
  have hu : z * b ∈ IsSubmoduleAbsLePred p dep K 1 2 := by
    have := witt_subspace_mem_lem_190 hz hb
    norm_num at this
    exact this
  have core_arithmetic_eq_lem_15176 : ρ * φ ∈ IsSubmoduleAbsLePred p dep K 1 2 := by
    have := witt_subspace_mem_lem_190 hρ hφ
    norm_num at this
    exact this
  obtain ⟨A, B, hAB, hA, hB⟩ := witt_subspace_mem_lem_610 hu core_arithmetic_eq_lem_15176 g G
  have val_fld_2938 := geom_sum₂_mul x (z * b + ρ * φ) (g + G)
  have val_fld_4718 := geom_sum₂_mul (a ^ K' * ψ) φ G
  set S₁ := ∑ i ∈ Finset.range (g + G), x ^ i * (z * b + ρ * φ) ^ (g + G - 1 - i)
  set S₂ := ∑ i ∈ Finset.range G, (a ^ K' * ψ) ^ i * φ ^ (G - 1 - i)
  have hsplit : x ^ (g + G) * ArtinGaloisNs1088 = (z * b + ρ * φ - x) * -(S₁ * ArtinGaloisNs1088) +
      -((a ^ (K' * G) * (ψ ^ G * d + e) - b ^ g * ArtinGaloisNs1088) * (z ^ g * A)) + e * (a ^ (K' * G) * (z ^ g * A)) +
      (φ - a ^ K' * ψ) * -(S₂ * (d * (z ^ g * A))) + φ ^ G * (d * (z ^ g * A) + ρ ^ G * (B * ArtinGaloisNs1088)) := by
    rw [pow_mul]
    linear_combination (-ArtinGaloisNs1088) * val_fld_2938 - (d * (z ^ g * A)) * val_fld_4718 + ArtinGaloisNs1088 * hAB
  have h_step_hyp_17622 : ArtinGaloisNs1088 = (s ^ (g + G))⁻¹ • (x ^ (g + G) * ArtinGaloisNs1088) := by
    rw [Algebra.smul_def, ← mul_assoc, hxs, ← map_pow, ← map_mul, inv_mul_cancel₀ (pow_ne_zero _ hs), map_one,
      one_mul]
  have hx0 : x ∈ IsSubmoduleAbsLePred p dep K 1 2 := matrix_linear_mem_lem_974 (by norm_num) (witt_subspace_mem_lem_418 1 s)
  have hw : z * b + ρ * φ ∈ IsSubmoduleAbsLePred p dep K 1 2 := add_mem hu core_arithmetic_eq_lem_15176
  have h_mem_hyp_1534 : z ^ g * A ∈ IsSubmoduleAbsLePred p dep K 1 (g + G * 2) := by simpa using witt_subspace_mem_lem_190 (abs_mem_lem_232 hz g) hA
  have haK : a ^ (K' * G) ∈ IsSubmoduleAbsLePred p dep K 1 (K' * G) := by simpa using abs_mem_lem_232 ha (K' * G)
  have hC : (0 : ℝ) ≤ K' + Ψ + 1 := by positivity
  have h_mem_hyp_4276 : a ^ K' * ψ ∈ IsSubmoduleAbsLePred p dep K 1 (K' + Ψ + 1) := by
    have h1 : a ^ K' ∈ IsSubmoduleAbsLePred p dep K 1 K' := by simpa using abs_mem_lem_232 ha K'
    exact matrix_linear_mem_lem_974 (by linarith) (witt_subspace_mem_lem_190 h1 hψ)
  have hφ' : φ ∈ IsSubmoduleAbsLePred p dep K 1 (K' + Ψ + 1) := matrix_linear_mem_lem_974 (by linarith [Nat.cast_nonneg (α := ℝ) K']) hφ
  have h_eq_hyp_7468 : ρ ^ G * (B * ArtinGaloisNs1088) ∈ IsSubmoduleAbsLePred p dep K 1 (G * 1 + (g * 2 + c)) := witt_subspace_mem_lem_190 (abs_mem_lem_232 hρ G) (witt_subspace_mem_lem_190 hB h_step_hyp_29500)
  rw [h_step_hyp_17622, hsplit]
  refine Submodule.smul_mem _ _ (add_mem (add_mem (add_mem (add_mem ?_ ?_) ?_) ?_) ?_)
  · refine witt_subspace_mem_of_submodule_lem_26 _ _ (Submodule.mul_mem_mul hzb (matrix_linear_mem_lem_974 ?_ (neg_mem (witt_subspace_mem_lem_190
      (sum_mem_lem_860 (by norm_num) hx0 hw (g + G)) h_step_hyp_29500))))
    push_cast
    linarith
  · exact witt_subspace_mem_of_submodule_lem_26 _ _ (neg_mem (witt_subspace_mem_of_submodule_lem_2 _ (by linarith) (matrix_linear_mem_of_submodule_lem_122 _ hx h_mem_hyp_1534)))
  · exact witt_subspace_mem_of_submodule_lem_26 _ _ (witt_subspace_mem_of_submodule_lem_2 _ (by linarith) (matrix_linear_mem_of_submodule_lem_122 _ he (witt_subspace_mem_lem_190 haK h_mem_hyp_1534)))
  · refine witt_subspace_mem_of_submodule_lem_26 _ _ (Submodule.mul_mem_mul hφψ (matrix_linear_mem_lem_974 ?_ (neg_mem (witt_subspace_mem_lem_190
      (sum_mem_lem_860 hC h_mem_hyp_4276 hφ' G) (witt_subspace_mem_lem_190 hd h_mem_hyp_1534)))))
    linarith
  · exact Submodule.mul_mem_mul (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _))
      (add_mem (matrix_linear_mem_lem_974 (by linarith) (witt_subspace_mem_lem_190 hd h_mem_hyp_1534)) (matrix_linear_mem_lem_974 (by linarith) h_eq_hyp_7468))

end WittSubspaceNs896

section CoreArithmeticNs2822
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m : ℕ}

omit [Fact p.Prime] in
theorem witt_subspace_eq_of_mvpoly_poly_lem_146 (h : MvPolynomial (Fin 2) K) :
    ev K _ (wittMvpolyPolyDef_36 p K r m) (IsPolynomialRingsExistsPred102 p (primeDef_54 2 (m + 1)) K h) =
      IsPolynomialRingsExistsPred102 p (matrixLinearDef_134 r m) K (aeval ![X CoreArithmeticNs2806.coreArithmeticDef_472, X CoreArithmeticNs2806.mvpolyPolyDerivDef] h) := by
  have e : (ev K _ (wittMvpolyPolyDef_36 p K r m)).comp (IsPolynomialRingsExistsPred102 p (primeDef_54 2 (m + 1)) K) =
      (IsPolynomialRingsExistsPred102 p (matrixLinearDef_134 r m) K).comp (aeval ![(X CoreArithmeticNs2806.coreArithmeticDef_472 : MvPolynomial (CoreArithmeticNs2806 r) K), X CoreArithmeticNs2806.mvpolyPolyDerivDef]) := by
    have hu : ∀ l : Fin 2, (threeSiteGhzOrWittVar p (primeDef_54 2 (m + 1)) K l).coeff 0 = X ⟨(l, 0), Nat.succ_pos m⟩ := fun l => by
      simp only [threeSiteGhzOrWittVar, WittVector.coeff_mk, Nat.succ_pos, dite_true]
    refine algHom_ext fun i => ?_
    fin_cases i <;>
    · simp only [AlgHom.comp_apply, IsPolynomialRingsExistsPred102, aeval_X, map_pow, hu]
      rw [ev]
      erw [aeval_X, aeval_X]
      rfl
  exact DFunLike.congr_fun e h

theorem coeff_mem_lem_222 (i : Fin 2) {j : ℕ} (hj : j ≤ m) :
    (wittMvpolyPolyDef_36 p K r m i).coeff j ∈ IsSubmoduleAbsLePred p (matrixLinearDef_134 r m) K 1 (1 * (p : ℝ) ^ j / (p : ℝ) ^ m) := by
  have core_arithmetic_eq_lem_15176 : j < m + 1 := Nat.lt_succ_of_le hj
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have e : (wittMvpolyPolyDef_36 p K r m i).coeff j =
      X (⟨(![CoreArithmeticNs2806.coreArithmeticDef_472, CoreArithmeticNs2806.mvpolyPolyDerivDef] i, j), core_arithmetic_eq_lem_15176⟩ : ConvexMeasureNs106 (matrixLinearDef_134 r m)) := by
    fin_cases i <;> simp [wittMvpolyPolyDef_36, threeSiteGhzOrWittVar, hj] <;> rfl
  rw [e]
  refine supp_iff_lem_50.2 fun a ha => ?_
  obtain rfl := Finset.mem_singleton.1 (support_monomial_subset ha)
  show deg_ne_lem p 1 (Finsupp.single _ 1) ≤ _
  simp only [deg_ne_lem, Finsupp.weight_apply, Pi.one_apply, one_mul]
  erw [Finsupp.sum_single_index (by simp)]
  simp only [val_iff_lem_160, one_smul, matrixLinearDef_134, pow_succ]
  field_simp
  rfl

theorem witt_subspace_mem_lem_520 {γ : ℝ} {Q : CoreArithmeticNs16 K (primeDef_54 2 (m + 1))} (hQ : Q ∈ IsSubmoduleAbsLePred p _ K 1 γ) :
    ev K _ (wittMvpolyPolyDef_36 p K r m) Q ∈ IsSubmoduleAbsLePred p (matrixLinearDef_134 r m) K 1 γ := by
  simpa using Arithmetic2.WittSubspaceNs82.WittSubspaceNs1056.submodule_supp_coeff_mem_lem p K (matrixLinearDef_134 r m) m 1 2 (wittMvpolyPolyDef_36 p K r m) 1 γ Q zero_le_one
    (fun _ => zero_le_one) (fun i j hj => coeff_mem_lem_222 i hj) hQ

theorem witt_subspace_mem_lem_352 (y : CoreArithmeticNs2806 r) : mvpolyPolyDef_868 p K r m y ∈ IsSubmoduleAbsLePred p (matrixLinearDef_134 r m) K 1 1 := by
  have h := Arithmetic2.WittSubspaceNs82.WittSubspaceNs1056.MatrixLinearNs2316.matrix_linear_mem_of_mvpoly_poly_lem_12 (p := p) (dep := matrixLinearDef_134 r m)
    (fun _ => Nat.succ_pos m) (X y : MvPolynomial (CoreArithmeticNs2806 r) K) (n := 1) (totalDegree_X _).le
  rw [Nat.cast_one] at h
  exact h

theorem witt_subspace_mem_lem_546 :
    IsPolynomialRingsExistsPred102 p (matrixLinearDef_134 r m) K (mvpolyPolyProdDef_18 K r) ∈ IsSubmoduleAbsLePred p (matrixLinearDef_134 r m) K 1 (((r ^ 2 + 1) * r ^ 2 : ℕ) : ℝ) := by
  refine Arithmetic2.WittSubspaceNs82.WittSubspaceNs1056.MatrixLinearNs2316.matrix_linear_mem_of_mvpoly_poly_lem_12 (fun _ => Nat.succ_pos m) _ ?_
  refine (totalDegree_finsetProd _ _).trans ?_
  have h : ∀ j : Fin (r ^ 2 + 1), (X (CoreArithmeticNs2806.poly_tot_deg_mem_of_mvpoly_lem j) ^ (PlacedTensorLiouville.MatrixLinearNs1650.PolynomialRingsNs1436.ex r j - 1) :
      MvPolynomial (CoreArithmeticNs2806 r) K).totalDegree ≤ r ^ 2 := by
    intro j
    rw [totalDegree_X_pow]
    have hj := j.2
    have hr : r ≤ r ^ 2 := Nat.le_self_pow (by norm_num) r
    unfold PlacedTensorLiouville.MatrixLinearNs1650.PolynomialRingsNs1436.ex
    split_ifs <;> omega
  refine (Finset.sum_le_sum fun j _ => h j).trans ?_
  simp

end CoreArithmeticNs2822

section Relations
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {r m q : ℕ}

theorem witt_subspace_eq_of_witt_lem_24 (K' : ℕ) (g₀ : WittVector p K) (θ : Fin q → WittVector p K) (s₀ n₀ M : WittVector p K) :
    IsPolynomialRingsExistsPred102 p (matrixLinearDef_134 r m) K (map (mvpolyPolyDef_18 p K m) (wittMvpolyPolyDef_60 p K r K' g₀ θ s₀ n₀ M 2)) =
      mvpolyPolyDef_868 p K r m CoreArithmeticNs2806.zeta * mvpolyPolyDef_868 p K r m CoreArithmeticNs2806.beta +
          mvpolyPolyDef_868 p K r m CoreArithmeticNs2806.wittSubspaceDef_12 * mvpolyPolyDef_868 p K r m CoreArithmeticNs2806.lead -
        algebraMap K _ (mvpolyPolyDef_18 p K m s₀) := by
  simp [wittMvpolyPolyDef_60, mvpolyPolyMvpolyDef_270, mvpolyPolyDef_868]

theorem witt_subspace_eq_of_witt_lem_56 (K' : ℕ) (g₀ : WittVector p K) (θ : Fin q → WittVector p K) (s₀ n₀ M : WittVector p K) :
    IsPolynomialRingsExistsPred102 p (matrixLinearDef_134 r m) K (map (mvpolyPolyDef_18 p K m) (wittMvpolyPolyDef_60 p K r K' g₀ θ s₀ n₀ M 3)) =
      mvpolyPolyDef_868 p K r m CoreArithmeticNs2806.lead - mvpolyPolyDef_868 p K r m CoreArithmeticNs2806.coreArithmeticDef_472 ^ K' * IsPolynomialRingsExistsPred102 p (matrixLinearDef_134 r m) K (mvpolyPolyProdDef_18 K r) := by
  simp [wittMvpolyPolyDef_60, mvpolyPolyMvpolyDef_270, mvpolyPolyDef_868, mvpolyPolyProdDef_18]

end Relations

end WittSubspaceRelationsNs

open WittSubspaceRelationsNs in
theorem witt_subspace_eq_lem_2230 : WittSubspaceRelationsNs := by
  intro h_step_hyp_42678 h_step_hyp_45034 h_eq_hyp_5814 core_arithmetic_eq_lem_21646 q s l m κ r k hq hr hl hk p _ K _ _ g₀ θ s₀ n₀ M hg₀ hθ hs₀ hn₀ hM h δ _ hδ hO
  classical
  set I := submoduleDef_232 p K r m k (wittMvpolyPolyDef_60 p K r (wittSubspaceDef_242 q m) g₀ θ s₀ n₀ M)
  set convexMeasureDef_660 := wittMvpolyPolyDef_10 q r s l m κ
  set w := primeDef_202 p (primeDef_54 2 (m + 1))
  have hcap := witt_subspace_le_lem_838 (s := s) (l := l) (m := m) (κ := κ) hq hr
  have h_step_hyp_7998 : (convexMeasureDef_660 : ℝ) + 2 * (wittSubspaceDef_568 r s l m : ℕ) + 2 * (wittSubspaceDef_852 s l m : ℕ) +
      (wittSubspaceDef_242 q m : ℕ) * (wittSubspaceDef_852 s l m : ℕ) +
      (wittSubspaceDef_852 s l m : ℕ) * ((wittSubspaceDef_242 q m : ℕ) + (((r ^ 2 + 1) * r ^ 2 : ℕ) : ℝ) + 1) ≤ 4 * convexMeasureDef_660 := by
    have h1 := (Nat.cast_le (α := ℝ)).2 hcap
    have h2 : (wittSubspaceDef_852 s l m : ℝ) ≤ (wittSubspaceDef_852 s l m : ℕ) * ((wittSubspaceDef_242 q m : ℕ) + (((r ^ 2 + 1) * r ^ 2 : ℕ) : ℝ) + 1) :=
      le_mul_of_one_le_right (Nat.cast_nonneg _)
        (by linarith [Nat.cast_nonneg (α := ℝ) (wittSubspaceDef_242 q m), Nat.cast_nonneg (α := ℝ) ((r ^ 2 + 1) * r ^ 2)])
    push_cast at h1 h2 ⊢
    nlinarith [Nat.cast_nonneg (α := ℝ) κ, Nat.cast_nonneg (α := ℝ) (wittSubspaceDef_568 r s l m),
      Nat.cast_nonneg (α := ℝ) (wittSubspaceDef_242 q m * wittSubspaceDef_852 s l m)]
  have schemes_curves_mem_lem_272 : 1 ≤ k := by
    refine le_trans ?_ hk
    unfold IsCardLePred44 wittSubspaceDef_242
    exact Nat.one_le_iff_ne_zero.2 (by simp; omega)
  have hzb : mvpolyPolyDef_868 p K r m CoreArithmeticNs2806.zeta * mvpolyPolyDef_868 p K r m CoreArithmeticNs2806.beta +
      mvpolyPolyDef_868 p K r m CoreArithmeticNs2806.wittSubspaceDef_12 * mvpolyPolyDef_868 p K r m CoreArithmeticNs2806.lead - algebraMap K _ (mvpolyPolyDef_18 p K m s₀) ∈ I := by
    rw [← witt_subspace_eq_of_witt_lem_24 (wittSubspaceDef_242 q m) g₀ θ s₀ n₀ M]
    exact core_arithmetic_eq_lem_21646 p K r m k _ 2 schemes_curves_mem_lem_272
  have hφψ : mvpolyPolyDef_868 p K r m CoreArithmeticNs2806.lead -
      mvpolyPolyDef_868 p K r m CoreArithmeticNs2806.coreArithmeticDef_472 ^ wittSubspaceDef_242 q m * IsPolynomialRingsExistsPred102 p (matrixLinearDef_134 r m) K (mvpolyPolyProdDef_18 K r) ∈ I := by
    rw [← witt_subspace_eq_of_witt_lem_56 (wittSubspaceDef_242 q m) g₀ θ s₀ n₀ M]
    exact core_arithmetic_eq_lem_21646 p K r m k _ 3 schemes_curves_mem_lem_272
  have hs : mvpolyPolyDef_18 p K m s₀ ≠ 0 := (hs₀.map (mvpolyPolyDef_18 p K m)).ne_zero
  have hRoot := witt_subspace_eq_lem_2160 witt_subspace_eq_lem_484 submodule_le_lem_30
  have h_le_hyp_4390 := witt_supp_exists_lem witt_subspace_mem_lem_634
  have core_arithmetic_le_lem_6836 : ∀ P' : CoreArithmeticNs16 K (primeDef_54 2 (m + 1)), P' ∈ IsWittSubmoduleWittLePred2 p K m θ (r ^ 2) l (8 * (m + 1) ^ 2 : ℕ) s →
      ∀ N₀, P'.IsWeightedHomogeneous w N₀ → ∃ ArtinGaloisNs1088 : CoreArithmeticNs16 K (matrixLinearDef_134 r m),
        mvpolyPolyDef_868 p K r m CoreArithmeticNs2806.coreArithmeticDef_472 ^ wittSubspaceDef_772 q s l m * ev K _ (wittMvpolyPolyDef_36 p K r m) P' -
            mvpolyPolyDef_868 p K r m CoreArithmeticNs2806.beta ^ wittSubspaceDef_568 r s l m * ArtinGaloisNs1088 ∈ I * IsSubmoduleAbsLePred p (matrixLinearDef_134 r m) K 1 (convexMeasureDef_660 : ℝ) ∧
          ArtinGaloisNs1088 ∈ IsSubmoduleAbsLePred p (matrixLinearDef_134 r m) K 1 (2 * convexMeasureDef_660 : ℝ) ∧
          (∀ τ : CoreArithmeticNs2806 r → ℝ, (∀ x, 0 ≤ τ x) →
            ArtinGaloisNs1088 ∈ IsSubmoduleAbsLePred p (matrixLinearDef_134 r m) K τ
              ((wittSubspaceDef_772 q s l m + IsCoeffNatDegTotDegLePred s l m) * wittSubspaceDef_260 q r τ - wittSubspaceDef_568 r s l m * τ CoreArithmeticNs2806.beta)) ∧
          ArtinGaloisNs1088 ∈ (Submodule.span K {mvpolyPolyDef_868 p K r m CoreArithmeticNs2806.lead ^ wittSubspaceDef_852 s l m} ⊔ I) *
            IsSubmoduleAbsLePred p (matrixLinearDef_134 r m) K 1 (4 * convexMeasureDef_660 : ℝ) := by
    intro P' hP' N₀ hN₀
    obtain ⟨ArtinGaloisNs1088, hx, h_step_hyp_29500, hτ⟩ := h_step_hyp_45034 Arithmetic2.WittSubspaceNs82.WittSubspaceNs1056.polynomial_rings_eq_lem_120 Arithmetic2.WittSubspaceNs82.WittSubspaceNs1056.witt_subspace_eq_lem_1310 hRoot h_le_hyp_4390
      Arithmetic2.WittSubspaceNs82.WittSubspaceNs1056.submodule_eq_lem_300 supp_mem_lem_48 Arithmetic2.WittSubspaceNs82.polynomial_rings_eq_lem_4344 q s l m κ r k hq hr hl hk p K
      g₀ θ s₀ n₀ M hg₀ hθ hs₀ hn₀ hM P' N₀ hP' hN₀
    have hE := h_eq_hyp_5814 Arithmetic2.WittSubspaceNs82.WittSubspaceNs1056.polynomial_rings_eq_lem_120 Arithmetic2.WittSubspaceNs82.WittSubspaceNs1056.witt_subspace_eq_lem_1310 hRoot h_le_hyp_4390 inj_eq_lem_376
      Arithmetic2.WittSubspaceNs82.polynomial_rings_eq_lem_4344 q s l m κ r k hq hr hl hk p K g₀ θ s₀ n₀ M hg₀ hθ hs₀ hn₀ hM P' N₀ hP' hN₀
    have hc0 : (0 : ℝ) ≤ convexMeasureDef_660 := Nat.cast_nonneg _
    refine ⟨ArtinGaloisNs1088, hx, matrix_linear_mem_lem_974 (by linarith) h_step_hyp_29500, hτ, ?_⟩
    exact witt_subspace_mem_of_submodule_lem_2 _ (by linarith) (witt_subspace_prop_of_submodule_lem_2 (K' := wittSubspaceDef_242 q m) (G := wittSubspaceDef_852 s l m)
      (g := wittSubspaceDef_568 r s l m) hs (Nat.cast_nonneg _) (witt_subspace_mem_lem_352 _) (witt_subspace_mem_lem_352 _) (witt_subspace_mem_lem_352 _) (witt_subspace_mem_lem_352 _)
      (witt_subspace_mem_lem_352 _) witt_subspace_mem_lem_546 h_step_hyp_29500 hzb hφψ hx hE)
  obtain ⟨n, f, matrix_linear_mem_lem_962, hsum⟩ := Submodule.mem_span_set'.1 hO
  choose P hP A hA h_step_hyp_15192 using fun i => (matrix_linear_mem_lem_962 i).2
  set S : Finset ℕ := Finset.univ.biUnion fun i => (P i).support.image (Finsupp.weight w)
  have h_step_hyp_36616 : ∀ i, ∑ N ∈ S, weightedHomogeneousComponent w N (P i) = P i := by
    intro i
    conv_rhs => rw [← finsum_weightedHomogeneousComponent w (P i)]
    refine (finsum_eq_sum_of_support_subset _ fun N hN => ?_).symm
    by_contra h_le_hyp_12420
    refine hN (weightedHomogeneousComponent_eq_zero_of_notMem w (P i) N fun h' => h_le_hyp_12420 ?_)
    exact Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, h'⟩
  choose ArtinGaloisNs1088 h_step_hyp_29500 using fun x : Fin n × S => core_arithmetic_le_lem_6836 _ (h_step_hyp_42678 _ _ _ _ _ _ _ _ _ _ (x.2 : ℕ) (hP x.1)) _
    (weightedHomogeneousComponent_isWeightedHomogeneous (x.2 : ℕ) (P x.1))
  set A' : Fin n × S → CoreArithmeticNs16 K (matrixLinearDef_134 r m) := fun x => f x.1 • ev K _ (wittMvpolyPolyDef_36 p K r m) (A x.1) with h_step_hyp_33168
  have hA' : ∀ x, A' x ∈ IsSubmoduleAbsLePred p (matrixLinearDef_134 r m) K 1 κ := fun x =>
    Submodule.smul_mem _ _ (witt_subspace_mem_lem_520 (matrix_linear_mem_lem_974 (Nat.cast_le.2 hδ) (hA x.1)))
  have h_step_hyp_40868 : mvpolyPolyDef_868 p K r m CoreArithmeticNs2806.coreArithmeticDef_472 ^ wittSubspaceDef_772 q s l m *
      IsPolynomialRingsExistsPred102 p (matrixLinearDef_134 r m) K (aeval ![X CoreArithmeticNs2806.coreArithmeticDef_472, X CoreArithmeticNs2806.mvpolyPolyDerivDef] h) =
      ∑ x : Fin n × S, mvpolyPolyDef_868 p K r m CoreArithmeticNs2806.coreArithmeticDef_472 ^ wittSubspaceDef_772 q s l m *
        ev K _ (wittMvpolyPolyDef_36 p K r m) (weightedHomogeneousComponent w (x.2 : ℕ) (P x.1)) * A' x := by
    rw [← witt_subspace_eq_of_mvpoly_poly_lem_146, ← hsum, map_sum, Finset.mul_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, h_step_hyp_15192 i, map_mul]
    conv_lhs => rw [← h_step_hyp_36616 i]
    rw [map_sum, Finset.sum_mul, Finset.smul_sum, Finset.mul_sum, ← Finset.sum_coe_sort S]
    refine Finset.sum_congr rfl fun N _ => ?_
    simp only [h_step_hyp_33168, Algebra.smul_def]
    ring
  have hdiff : mvpolyPolyDef_868 p K r m CoreArithmeticNs2806.coreArithmeticDef_472 ^ wittSubspaceDef_772 q s l m *
      IsPolynomialRingsExistsPred102 p (matrixLinearDef_134 r m) K (aeval ![X CoreArithmeticNs2806.coreArithmeticDef_472, X CoreArithmeticNs2806.mvpolyPolyDerivDef] h) -
      ∑ x : Fin n × S, mvpolyPolyDef_868 p K r m CoreArithmeticNs2806.beta ^ wittSubspaceDef_568 r s l m * ArtinGaloisNs1088 x * A' x ∈
        I * IsSubmoduleAbsLePred p (matrixLinearDef_134 r m) K 1 (2 * convexMeasureDef_660 : ℝ) := by
    rw [h_step_hyp_40868, ← Finset.sum_sub_distrib]
    refine Submodule.sum_mem _ fun x _ => ?_
    rw [← sub_mul]
    have hκ := (Nat.cast_le (α := ℝ)).2 (le_trans (Nat.le_add_left κ _) hcap)
    exact witt_subspace_mem_of_submodule_lem_2 _ (by linarith) (matrix_linear_mem_of_submodule_lem_122 _ (h_step_hyp_29500 x).1 (hA' x))
  set e := (Fintype.equivFin (Fin n × S)).symm
  refine ⟨Fintype.card (Fin n × S), fun j => ArtinGaloisNs1088 (e j), fun j => A' (e j), ?_, fun j =>
    ⟨hA' (e j), (h_step_hyp_29500 (e j)).2.1, (h_step_hyp_29500 (e j)).2.2.1, (h_step_hyp_29500 (e j)).2.2.2⟩⟩
  convert hdiff using 2
  exact Equiv.sum_comp e (fun x => mvpolyPolyDef_868 p K r m CoreArithmeticNs2806.beta ^ wittSubspaceDef_568 r s l m * ArtinGaloisNs1088 x * A' x)

end Arithmetic2.AllDegreesForm.PolynomialRingsNs232.WittSubspaceNs1056
