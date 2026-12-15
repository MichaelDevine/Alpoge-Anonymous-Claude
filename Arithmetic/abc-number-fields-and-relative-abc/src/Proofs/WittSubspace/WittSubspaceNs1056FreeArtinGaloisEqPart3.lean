import Proofs.WittSubspace.WittSubspaceNs1056MiscPrimeCoeffLt
import Proofs.WittSubspace.WittSubspaceNs1056MatrixLinear134

noncomputable section
namespace Arithmetic2.AllDegreesForm.PolynomialRingsNs232.WittSubspaceNs1056
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial Arithmetic2.WittSubspaceNs70 Arithmetic2.AllDegreesForm
open Arithmetic2.WittSubspaceNs82 (IsWittSubmoduleWittLePred2 wittSubspaceDef_772 wittSubspaceDef_568 wittSubspaceDef_852 wittSubspaceDef_242 IsCoeffNatDegTotDegLePred IsCardLePred44 wittSubspaceDef_902 absDef_218
  wittSubmoduleWittDef MvpolyPolyInjStruct)
open Arithmetic2.WittSubspaceNs82.WittSubspaceNs1056 (PolynomialRingsNs1116 WittSubspaceNs864 MatrixLinearNs1148 MatrixLinearNs1596 primeDef_202 wittMvpolyPolyDef_10
  primeDef_86 mvpolyPolyDef_18
  submodule_eq_lem_300 submodule_supp_coeff_mem_lem)
open PlacedTensorLiouville.MatrixLinearNs1650.PolynomialRingsNs1436 (ex polynomial_rings_le_lem_380)

namespace WittSubspaceFreeNs
open WittSubspaceDegreesNs12 WittSubspaceMiscNs

section Free
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m : ℕ}

variable (p K r m) in
def IsArtinGaloisEqPred1308 (u : ConvexMeasureNs106 (matrixLinearDef_134 r m)) : Subring (WittVector p (CoreArithmeticNs16 K (matrixLinearDef_134 r m))) :=
  (WittVector.map (supported K {v : ConvexMeasureNs106 (matrixLinearDef_134 r m) | v ≠ u}).val.toRingHom).range

theorem supp_coeff_iff_of_witt_lem_2 {u : ConvexMeasureNs106 (matrixLinearDef_134 r m)} {x : WittVector p (CoreArithmeticNs16 K (matrixLinearDef_134 r m))} :
    x ∈ IsArtinGaloisEqPred1308 p K r m u ↔ ∀ j, x.coeff j ∈ supported K {v : ConvexMeasureNs106 (matrixLinearDef_134 r m) | v ≠ u} := by
  constructor
  · rintro ⟨x', rfl⟩ j
    rw [WittVector.map_coeff]
    exact (x'.coeff j).2
  · intro h
    refine ⟨WittVector.mk p fun j => ⟨x.coeff j, h j⟩, ?_⟩
    ext j
    simp [WittVector.map_coeff]

theorem coeff_prop_of_witt_lem_10 {u : ConvexMeasureNs106 (matrixLinearDef_134 r m)} {x : WittVector p (CoreArithmeticNs16 K (matrixLinearDef_134 r m))}
    (hx : x ∈ IsArtinGaloisEqPred1308 p K r m u) (j : ℕ) : u ∉ (x.coeff j).vars := fun h => by
  have := mem_supported.1 (supp_coeff_iff_of_witt_lem_2.1 hx j) (Finset.mem_coe.2 h)
  exact this rfl

theorem witt_mem_lem_4 (u : ConvexMeasureNs106 (matrixLinearDef_134 r m)) (c : WittVector p K) :
    WittVector.map (C : K →+* CoreArithmeticNs16 K (matrixLinearDef_134 r m)) c ∈ IsArtinGaloisEqPred1308 p K r m u :=
  supp_coeff_iff_of_witt_lem_2.2 fun j => by
    rw [WittVector.map_coeff]
    exact Subalgebra.algebraMap_mem _ _

theorem witt_subspace_mem_lem_390 {u : ConvexMeasureNs106 (matrixLinearDef_134 r m)} {l : CoreArithmeticNs2806 r} (hl : l ≠ u.1.1) :
    threeSiteGhzOrWittVar p (matrixLinearDef_134 r m) K l ∈ IsArtinGaloisEqPred1308 p K r m u :=
  supp_coeff_iff_of_witt_lem_2.2 fun j => by
    simp only [threeSiteGhzOrWittVar, WittVector.coeff_mk]
    split_ifs with h
    · exact (X_mem_supported (R := K)).2 fun he => hl (by rw [← he])
    · exact zero_mem _

theorem witt_teichmuller_mem_of_supp_abs_lem_2 {u : ConvexMeasureNs106 (matrixLinearDef_134 r m)} {c : CoreArithmeticNs16 K (matrixLinearDef_134 r m)}
    (hc : c ∈ supported K {v : ConvexMeasureNs106 (matrixLinearDef_134 r m) | v ≠ u}) :
        WittVector.teichmuller p c ∈ IsArtinGaloisEqPred1308 p K r m u :=
  ⟨WittVector.teichmuller p ⟨c, hc⟩, by rw [WittVector.map_teichmuller]; rfl⟩

theorem witt_teichmuller_coeff_le_lem [CharP K p] (hInv : PolynomialRingsNs1116) (y : WittVector p (CoreArithmeticNs16 K (matrixLinearDef_134 r m))) :
    ∃ w : WittVector p (CoreArithmeticNs16 K (matrixLinearDef_134 r m)),
      WittVector.truncate (m + 1) (y * w) =
        WittVector.truncate (m + 1) (WittVector.teichmuller p (y.coeff 0 ^ (m + 1))) ∧
      (∀ lam : ℝ, 0 ≤ lam → WittSubspaceDegreesNs4 p K r m 1 lam y → WittSubspaceDegreesNs4 p K r m 1 (m * lam) w) ∧
      ∀ u, y ∈ IsArtinGaloisEqPred1308 p K r m u → w ∈ IsArtinGaloisEqPred1308 p K r m u := by
  classical
  obtain ⟨w, h1, h2, h3⟩ := hInv p K (matrixLinearDef_134 r m) m y
  refine ⟨WittVector.mk p fun j => if j ≤ m then w.coeff j else 0, ?_, ?_, ?_⟩
  · have ht : WittVector.truncate (m + 1)
        (WittVector.mk p fun j => if j ≤ m then w.coeff j else 0) =
        WittVector.truncate (m + 1) w := by
      ext i
      simp [WittVector.coeff_truncate, Nat.lt_succ_iff.mp i.2]
    rw [map_mul, ht, ← map_mul, h1]
  · intro lam val_fld_4140 hy j hj
    simp only [WittVector.coeff_mk, hj, ↓reduceIte]
    exact h2 1 lam val_fld_4140 (fun _ => zero_le_one) hy j hj
  · intro u hy
    refine supp_coeff_iff_of_witt_lem_2.2 fun j => ?_
    simp only [WittVector.coeff_mk]
    split_ifs with hj
    · refine mem_supported.2 fun v core_arithmetic_eq_lem_15176 => ?_
      intro he
      exact h3 u (fun i _ => coeff_prop_of_witt_lem_10 hy i) j hj (he ▸ core_arithmetic_eq_lem_15176)
    · exact zero_mem _

end Free

section Algebra
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m : ℕ}

theorem prime_supp_coeff_mem_lem (c : K) : (C c : CoreArithmeticNs16 K (matrixLinearDef_134 r m)) ∈ IsSubmoduleAbsLePred p (matrixLinearDef_134 r m) K 1 0 := by
  classical
  refine supp_iff_lem_50.2 fun a ha => ?_
  rw [mem_support_iff, coeff_C] at ha
  split_ifs at ha with h
  · rw [← h]
    exact (map_zero (Finsupp.weight fun v : ConvexMeasureNs106 (matrixLinearDef_134 r m) =>
        (1 : CoreArithmeticNs2806 r → ℝ) v.1.1 * val_iff_lem_160 p v)).le
  · exact absurd rfl ha

theorem witt_prod_eq_lem {q : ℕ} (K' : ℕ) (g₀ : WittVector p K) (θ : Fin q → WittVector p K)
    (s₀ n₀ M : WittVector p K) :
    matrixLinearDef_780 p K r m (wittMvpolyPolyDef_60 p K r K' g₀ θ s₀ n₀ M) 1 =
      WittVector.map C n₀ * wittWittMvpolyDef_4 p K r m (C g₀ * ∏ u, (X 1 - C (θ u) * X 0)) -
        (∏ j, threeSiteGhzOrWittVar p (matrixLinearDef_134 r m) K (CoreArithmeticNs2806.poly_tot_deg_mem_of_mvpoly_lem j) ^ ex r j) * threeSiteGhzOrWittVar p
            (matrixLinearDef_134 r m) K CoreArithmeticNs2806.IsCombinatoricsGraphLtPred14 := by
  rw [witt_prod_eq_of_prime_lem]
  simp [matrixLinearDef_780, wittMvpolyPolyDef_60, mvpolyPolyMvpolyDef_270, eval₂_prod]

omit [Fact p.Prime] in
theorem prod_eq_lem_344 (G : ℕ) :
    IsPolynomialRingsExistsPred102 p (matrixLinearDef_134 r m) K (mvpolyPolyProdDef_18 K r) ^ G = ∏ j,
            mvpolyPolyDef_868 p K r m (CoreArithmeticNs2806.poly_tot_deg_mem_of_mvpoly_lem j) ^ ((ex r j - 1) * G) := by
  rw [mvpolyPolyProdDef_18, map_prod, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [map_pow, ← pow_mul]
  rfl

theorem witt_subspace_eq_of_witt_lem_22 [CharP K p] {q : ℕ} (K' : ℕ) (g₀ : WittVector p K) (θ : Fin q → WittVector p K)
    (s₀ n₀ M : WittVector p K) :
    IsPolynomialRingsExistsPred102 p (matrixLinearDef_134 r m) K (map (mvpolyPolyDef_18 p K m) (wittMvpolyPolyDef_60 p K r K' g₀ θ s₀ n₀ M 4)) =
      mvpolyPolyDef_868 p K r m CoreArithmeticNs2806.wittSubspaceDef_140 * mvpolyPolyDef_868 p K r m CoreArithmeticNs2806.coreArithmeticDef_472 +
        mvpolyPolyDef_868 p K r m CoreArithmeticNs2806.wittSubspaceDef_288 * mvpolyPolyDef_868 p K r m CoreArithmeticNs2806.mvpolyPolyDerivDef - C (mvpolyPolyDef_18 p K m M) := by
  simp [wittMvpolyPolyDef_60, mvpolyPolyMvpolyDef_270, mvpolyPolyDef_868, MvPolynomial.algebraMap_eq]

theorem witt_subspace_mem_of_mvpoly_poly_lem_126 {h : MvPolynomial (Fin 2) K} {n : ℕ} (hh : h.IsHomogeneous n) :
    IsPolynomialRingsExistsPred102 p (matrixLinearDef_134 r m) K (aeval ![X CoreArithmeticNs2806.coreArithmeticDef_472, X CoreArithmeticNs2806.mvpolyPolyDerivDef] h) ∈ IsSubmoduleAbsLePred p
            (matrixLinearDef_134 r m) K 1 n := by
  rw [h.as_sum, map_sum, map_sum]
  refine Submodule.sum_mem _ fun d hd => ?_
  have hw : d 0 + d 1 = n := by
    have := hh (mem_support_iff.1 hd)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] using this
  rw [aeval_monomial, map_mul, Finsupp.prod_fintype _ _ (fun i => pow_zero _), Fin.prod_univ_two,
    AlgHom.commutes, ← Algebra.smul_def]
  refine Submodule.smul_mem _ _ ?_
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, map_mul, map_pow]
  refine witt_subspace_mem_lem_394 (witt_subspace_mem_lem_190 (abs_mem_lem_232 (witt_subspace_mem_lem_238 1 CoreArithmeticNs2806.coreArithmeticDef_472) (d 0))
    (abs_mem_lem_232 (witt_subspace_mem_lem_238 1 CoreArithmeticNs2806.mvpolyPolyDerivDef) (d 1))) ?_
  rw [← hw]
  simp

theorem prod_mem_lem_292 {n : ℕ} (y : Fin n → CoreArithmeticNs2806 r) (N : Fin n → ℕ) (S : Finset (Fin n))
    {γ : ℝ} :
    ∀ {Q R : CoreArithmeticNs16 K (matrixLinearDef_134 r m)}, Q ∈ IsSubmoduleAbsLePred p (matrixLinearDef_134 r m) K 1 γ →
      Q = (∏ j ∈ S, mvpolyPolyDef_868 p K r m (y j) ^ N j) * R → R ∈ IsSubmoduleAbsLePred p (matrixLinearDef_134 r m) K 1 γ := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro Q R hQ h
    rw [Finset.prod_empty, one_mul] at h
    rwa [← h]
  | insert a S ha ih =>
    intro Q R hQ h
    rw [Finset.prod_insert ha, mul_assoc] at h
    have h' := supp_mem_lem_48 p K r m (y a) (N a) Q _ 1 γ h hQ
    refine ih (witt_subspace_mem_lem_394 h' ?_) rfl
    simp only [Pi.one_apply, mul_one]
    linarith [(Nat.cast_nonneg (N a) : (0 : ℝ) ≤ N a)]

end Algebra

theorem witt_subspace_le_lem_1126 {s l m e : ℕ} (he : 2 ≤ e) (hl : 5 * s + 2 ≤ l) :
    (((e - 1) * wittSubspaceDef_852 s l m : ℕ) : ℝ) ≤
      ((8 * (m + 1) ^ 2 : ℕ) : ℝ) * (((e : ℝ) - 1) * l - s * e) - (e + m + 1) := by
  obtain ⟨e, rfl⟩ : ∃ e', e = e' + 2 := ⟨e - 2, by omega⟩
  unfold wittSubspaceDef_852 MatrixLinearNs1090
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 2 * s + 1 ≤ l), show e + 2 - 1 =
      e + 1 by omega]
  push_cast
  have hs : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have he0 : (0 : ℝ) ≤ e := Nat.cast_nonneg e
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  nlinarith [mul_nonneg (mul_nonneg hs he0) (sq_nonneg ((m : ℝ) + 1)),
      mul_nonneg he0 (sq_nonneg (m : ℝ)),
    mul_nonneg he0 hm, sq_nonneg (m : ℝ)]

theorem matrix_linear_le_lem_1300 {q r s l m κ : ℕ} (hq : 1 ≤ q) (hr : 2 ≤ r) :
    2 * wittSubspaceDef_772 q s l m + (8 * q + 2 * r ^ 4 + 2 * r ^ 2 + 2) * wittSubspaceDef_902 s l m ≤
        wittMvpolyPolyDef_10 q r s l m κ := by
  unfold wittMvpolyPolyDef_10
  rw [Nat.le_div_iff_mul_le (by norm_num)]
  unfold IsCardLePred44
  have h_norm_lt_hyp_22 : 16 ≤ r ^ 4 := by
    have := Nat.pow_le_pow_left hr 4
    simpa using this
  have norm_le_lem_480 : r ^ 2 ≤ r ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hq4 : q * 16 ≤ q * r ^ 4 := Nat.mul_le_mul_left q h_norm_lt_hyp_22
  have h_step_hyp_51420 : r ^ 4 ≤ q * r ^ 4 := Nat.le_mul_of_pos_left _ hq
  have hA : 32 ≤ 100 * q * r ^ 4 := by nlinarith
  have hB : 16 * (8 * q + 2 * r ^ 4 + 2 * r ^ 2 + 2) ≤ 100 * q * r ^ 4 := by nlinarith
  have hle : wittSubspaceDef_902 s l m + wittSubspaceDef_772 q s l m ≤
      wittSubspaceDef_242 q m + wittSubspaceDef_902 s l m + wittSubspaceDef_772 q s l m + absDef_218 1 q s l m κ (1 + 1) := by omega
  calc (2 * wittSubspaceDef_772 q s l m + (8 * q + 2 * r ^ 4 + 2 * r ^ 2 + 2) * wittSubspaceDef_902 s l m) * 16
      = 32 * wittSubspaceDef_772 q s l m + 16 * (8 * q + 2 * r ^ 4 + 2 * r ^ 2 + 2) * wittSubspaceDef_902 s l m := by ring
    _ ≤ 100 * q * r ^ 4 * wittSubspaceDef_772 q s l m + 100 * q * r ^ 4 * wittSubspaceDef_902 s l m :=
        Nat.add_le_add (Nat.mul_le_mul_right _ hA) (Nat.mul_le_mul_right _ hB)
    _ = 100 * q * r ^ 4 * (wittSubspaceDef_902 s l m + wittSubspaceDef_772 q s l m) := by ring
    _ ≤ 100 * q * r ^ 4 * (wittSubspaceDef_242 q m + wittSubspaceDef_902 s l m + wittSubspaceDef_772 q s l m + absDef_218 1 q s l m κ
        (1 + 1)) :=
        Nat.mul_le_mul_left _ hle
    _ = 100 * 1 * q * r ^ 4 * (wittSubspaceDef_242 q m + wittSubspaceDef_902 s l m + wittSubspaceDef_772 q s l m + absDef_218 1 q s l m κ
        (1 + 1)) := by
        ring

def abelianHeightsDef_484 (q r m : ℕ) : ℝ := (m + 1) * q + q + ((r : ℝ) ^ 2 + 1) * r ^ 2 + 1 + m * q

end WittSubspaceFreeNs

open WittSubspaceFreeNs WittSubspaceMiscNs WittSubspaceDegreesNs12 in
theorem witt_subspace_eq_zero_lem_62 : WittSubspaceFreeNs := by
  intro hInv hW hRoot h_le_hyp_4390 h_step_hyp_38192 h_step_hyp_56518 q s l m κ r k hq hr hl hk p _ K _ _ g₀ θ s₀ n₀ M hg₀ hθ hs₀
      hn₀ hM P N₀
    hP hhom
  classical
  by_cases hP0 : P = 0
  · simp [hP0]
  have hω : ∀ l : CoreArithmeticNs2806 r, (0 : ℝ) ≤ (1 : CoreArithmeticNs2806 r → ℝ) l := fun _ => zero_le_one
  have hU : ∀ l : CoreArithmeticNs2806 r, WittSubspaceDegreesNs4 p K r m 1 1 (threeSiteGhzOrWittVar p (matrixLinearDef_134 r m) K l) :=
      fun l => WittSubspaceDegreesNs4.threeSiteGhzOrWittVar hW hω l
  have hPdeg : P ∈ IsSubmoduleAbsLePred p _ K 1 ((IsCoeffNatDegTotDegLePred s l m : ℕ) : ℝ) := by
    have h := (Submodule.mem_inf.1 hP).1
    have he : (2 * (((8 * (m + 1) ^ 2 : ℕ) : ℝ) * ((l : ℝ) + s))) = ((IsCoeffNatDegTotDegLePred s l m : ℕ) : ℝ) := by
      unfold IsCoeffNatDegTotDegLePred MatrixLinearNs1090
      push_cast
      ring
    rwa [he] at h
  have hframe : ∀ v (e : ℕ), 1 ≤ e → e ≤ r ^ 2 →
      P ∈ wittSubmoduleWittDef p K m (θ v) e (((8 * (m + 1) ^ 2 : ℕ) : ℝ) * (((e : ℝ) - 1) * l - s * e)) := by
    intro v e h1 h2
    have h := (Submodule.mem_inf.1 hP).2
    simp only [Submodule.mem_iInf] at h
    exact h v e h1 h2
  have hN : N₀ ≤ p ^ m * IsCoeffNatDegTotDegLePred s l m := (witt_subspace_ne_zero_of_weighted_homog_lem hhom).2 _ hP0 hPdeg
  have h_eq_hyp_7832 := witt_subspace_le_lem_664 hq hr hk
  have h_eq_hyp_7178 : (IsCoeffNatDegTotDegLePred s l m : ℝ) ≤ k := by exact_mod_cast h_eq_hyp_7832
  have hD1 : 1 ≤ IsCoeffNatDegTotDegLePred s l m := by
    unfold IsCoeffNatDegTotDegLePred MatrixLinearNs1090
    exact Nat.mul_pos (Nat.mul_pos (by norm_num) (by positivity)) (by omega)
  have schemes_curves_mem_lem_272 : 1 ≤ k := hD1.trans h_eq_hyp_7832
  have polynomial_rings_eq_lem_1442 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hD0 : (0 : ℝ) ≤ IsCoeffNatDegTotDegLePred s l m := Nat.cast_nonneg _
  have hS0 : (0 : ℝ) ≤ ((r : ℝ) ^ 2 + 1) * r ^ 2 := by positivity
  have h_le_hyp_6862 : 0 ≤ abelianHeightsDef_484 q r m := by unfold abelianHeightsDef_484; positivity
  obtain ⟨c', hc'⟩ : ∃ c' : WittVector p K, c' * n₀ = 1 := ⟨↑hn₀.unit⁻¹, IsUnit.val_inv_mul hn₀⟩
  obtain ⟨MatrixLinearNs2128, hPp⟩ : ∃ MatrixLinearNs2128 : WittVector p (CoreArithmeticNs16 K (matrixLinearDef_134 r m)),
      MatrixLinearNs2128 = ∏ j, threeSiteGhzOrWittVar p (matrixLinearDef_134 r m) K (CoreArithmeticNs2806.poly_tot_deg_mem_of_mvpoly_lem j) ^ ex r j := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y : WittVector p (CoreArithmeticNs16 K (matrixLinearDef_134 r m)),
      Y = WittVector.map C c' * MatrixLinearNs2128 * threeSiteGhzOrWittVar p (matrixLinearDef_134 r m) K CoreArithmeticNs2806.IsCombinatoricsGraphLtPred14 := ⟨_, rfl⟩
  have hsplit : wittWittMvpolyDef_4 p K r m (C g₀ * ∏ u, (X 1 - C (θ u) * X 0)) =
      WittVector.map C c' * matrixLinearDef_780 p K r m
          (wittMvpolyPolyDef_60 p K r (wittSubspaceDef_242 q m) g₀ θ s₀ n₀ M) 1 + Y := by
    have h1 : WittVector.map (C : K →+* CoreArithmeticNs16 K (matrixLinearDef_134 r m)) c' * WittVector.map C n₀ = 1 := by
      rw [← map_mul, hc', map_one]
    rw [witt_prod_eq_lem, hY, hPp]
    linear_combination (-wittWittMvpolyDef_4 p K r m (C g₀ * ∏ u, (X 1 - C (θ u) * X 0))) * h1
  have matrixLinearDef_1242 : ∀ t : WittVector p K, WittSubspaceDegreesNs4 p K r m 1 1
      (threeSiteGhzOrWittVar p (matrixLinearDef_134 r m) K CoreArithmeticNs2806.mvpolyPolyDerivDef - WittVector.map C t * threeSiteGhzOrWittVar p
          (matrixLinearDef_134 r m) K CoreArithmeticNs2806.coreArithmeticDef_472) := fun t => by
    have h := (hU CoreArithmeticNs2806.mvpolyPolyDerivDef).core_arithmetic_prop_lem_12 hW hω zero_le_one (by norm_num)
      ((WittSubspaceDegreesNs4.const hW hω t).mul hW hω le_rfl zero_le_one (hU CoreArithmeticNs2806.coreArithmeticDef_472))
    exact h.mono (by norm_num)
  have hy : ∀ v, WittSubspaceDegreesNs4 p K r m 1 q (wittWittDef p K r m g₀ θ v) := fun v => by
    have h := (WittSubspaceDegreesNs4.const (r := r) (m := m) hW hω g₀).mul hW hω le_rfl
      (mul_nonneg (Nat.cast_nonneg _) zero_le_one)
      (WittSubspaceDegreesNs4.sum_prod_mem_of_mvpoly_poly_lem hW hω zero_le_one (Finset.univ.erase v)
          (fun w => threeSiteGhzOrWittVar p (matrixLinearDef_134 r m) K CoreArithmeticNs2806.mvpolyPolyDerivDef -
        WittVector.map C (θ w) * threeSiteGhzOrWittVar p (matrixLinearDef_134 r m) K CoreArithmeticNs2806.coreArithmeticDef_472) fun w _ => matrixLinearDef_1242 (θ w))
    unfold wittWittDef
    refine h.mono ?_
    rw [zero_add, mul_one, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ,
        Fintype.card_fin]
    exact_mod_cast Nat.sub_le q 1
  have h_mem_hyp_3396 : WittSubspaceDegreesNs4 p K r m 1 q (wittWittMvpolyDef_4 p K r m (C g₀ * ∏ u, (X 1 - C (θ u) * X 0))) := by
    rw [witt_prod_eq_of_prime_lem]
    refine ((WittSubspaceDegreesNs4.const hW hω g₀).mul hW hω le_rfl (mul_nonneg (Nat.cast_nonneg _) zero_le_one)
      (WittSubspaceDegreesNs4.sum_prod_mem_of_mvpoly_poly_lem hW hω zero_le_one Finset.univ (fun u => threeSiteGhzOrWittVar p (matrixLinearDef_134 r m) K CoreArithmeticNs2806.mvpolyPolyDerivDef -
        WittVector.map C (θ u) * threeSiteGhzOrWittVar p (matrixLinearDef_134 r m) K CoreArithmeticNs2806.coreArithmeticDef_472) fun u _ =>
            matrixLinearDef_1242 (θ u))).mono (le_of_eq ?_)
    simp
  have h_step_hyp_17434 : WittSubspaceDegreesNs4 p K r m 1 (((r : ℝ) ^ 2 + 1) * r ^ 2) MatrixLinearNs2128 := by
    rw [hPp]
    have h := WittSubspaceDegreesNs4.sum_prod_mem_of_mvpoly_poly_lem (p := p) (K := K) (r := r) (m := m) hW hω
        (by positivity : (0 : ℝ) ≤ (r : ℝ) ^ 2)
      Finset.univ (fun j => threeSiteGhzOrWittVar p (matrixLinearDef_134 r m) K (CoreArithmeticNs2806.poly_tot_deg_mem_of_mvpoly_lem j) ^ ex r j) fun j _ =>
        ((hU _).pow hW hω zero_le_one (ex r j)).mono (by
          rw [mul_one]
          exact_mod_cast (polynomial_rings_le_lem_380 (by omega) j).2)
    refine h.mono (le_of_eq ?_)
    simp
  have h_exists_hyp_348 : WittSubspaceDegreesNs4 p K r m 1 (((r : ℝ) ^ 2 + 1) * r ^ 2 + 1) Y := by
    rw [hY]
    refine (((WittSubspaceDegreesNs4.const hW hω c').mul hW hω le_rfl hS0 h_step_hyp_17434).mul hW hω
        (by positivity) zero_le_one
      (hU CoreArithmeticNs2806.IsCombinatoricsGraphLtPred14)).mono (le_of_eq ?_)
    ring
  have hrel : WittSubspaceDegreesNs4 p K r m 1 (q + ((r : ℝ) ^ 2 + 1) * r ^ 2 + 1)
      (matrixLinearDef_780 p K r m (wittMvpolyPolyDef_60 p K r (wittSubspaceDef_242 q m) g₀ θ s₀ n₀ M) 1) := by
    rw [witt_prod_eq_lem, ← hPp]
    refine (((WittSubspaceDegreesNs4.const hW hω n₀).mul hW hω le_rfl polynomial_rings_eq_lem_1442 h_mem_hyp_3396).core_arithmetic_prop_lem_12 hW hω (by positivity)
        (by positivity)
      (h_step_hyp_17434.mul hW hω hS0 zero_le_one (hU CoreArithmeticNs2806.IsCombinatoricsGraphLtPred14))).mono ?_
    exact max_le (by linarith) (by linarith)
  choose w hw1 core_arithmetic_exists_lem_718 h_le_hyp_7358 using fun v => witt_teichmuller_coeff_le_lem (r := r) (m := m) hInv
      (wittWittDef p K r m g₀ θ v)
  have h_mem_hyp_1684 : ∀ v j, wittWittDef p K r m g₀ θ v ∈ IsArtinGaloisEqPred1308 p K r m
      (PolynomialRingsNs1606.IsPrimeCoeffLtPred r m (CoreArithmeticNs2806.poly_tot_deg_mem_of_mvpoly_lem j)) :=
    fun v j => Subring.mul_mem _ (witt_mem_lem_4 _ g₀)
        (Subring.prod_mem _ fun u _ => Subring.sub_mem _
      (witt_subspace_mem_lem_390 (by intro h; cases h))
          (Subring.mul_mem _ (witt_mem_lem_4 _ _) (witt_subspace_mem_lem_390 (by intro h; cases h))))
  have witt_subspace_prop_of_mvpoly_poly_lem_138 : ∀ v, ∃ R, R ∈ IsSubmoduleAbsLePred p (matrixLinearDef_134 r m) K 1
      ((((m : ℝ) + 1) * q + abelianHeightsDef_484 q r m) * IsCoeffNatDegTotDegLePred s l m) ∧
      (wittWittDef p K r m g₀ θ v).coeff 0 ^ (p ^ m * ((m + 1) * IsCoeffNatDegTotDegLePred s l m)) * ev K _
          (wittMvpolyPolyDef_36 p K r m) P -
          IsPolynomialRingsExistsPred102 p (matrixLinearDef_134 r m) K (mvpolyPolyProdDef_18 K r) ^ wittSubspaceDef_852 s l m * R ∈
        submoduleDef_232 p K r m k (wittMvpolyPolyDef_60 p K r (wittSubspaceDef_242 q m) g₀ θ s₀ n₀ M) *
          IsSubmoduleAbsLePred p (matrixLinearDef_134 r m) K 1 ((abelianHeightsDef_484 q r m + m * q + (m + 1) * q) * IsCoeffNatDegTotDegLePred s l m) := by
    intro v
    have h_le_hyp_11608 : (0 : ℝ) ≤ ((m : ℝ) + 1) * q := by positivity
    have hc : (wittWittDef p K r m g₀ θ v).coeff 0 ^ (m + 1) ∈
        IsSubmoduleAbsLePred p (matrixLinearDef_134 r m) K 1 (((m : ℝ) + 1) * q / p ^ m) := by
      have := abs_mem_lem_232 (hy v).coeff_eq_of_mvpoly_poly_lem_16 (m + 1)
      rw [mul_div_assoc]
      push_cast at this
      exact this
    have hL := ((WittSubspaceDegreesNs4.witt_teichmuller_prop_lem_4 hW hω h_le_hyp_11608 hc).mul hW hω h_le_hyp_11608 zero_le_one (hU CoreArithmeticNs2806.coreArithmeticDef_472)).mono
      (show ((m : ℝ) + 1) * q + 1 ≤ abelianHeightsDef_484 q r m by unfold abelianHeightsDef_484; nlinarith)
    have hwc : WittSubspaceDegreesNs4 p K r m 1 (m * q) (w v) := core_arithmetic_exists_lem_718 v q polynomial_rings_eq_lem_1442 (hy v)
    have h_step_hyp_40744 := h_exists_hyp_348.mul hW hω (by positivity) (by positivity) hwc
    have hX2 := (((WittSubspaceDegreesNs4.const hW hω (θ v)).mul hW hω le_rfl h_le_hyp_6862 hL).add hW hω (by linarith)
        (by positivity)
      h_step_hyp_40744).mono (max_le (by linarith) (by unfold abelianHeightsDef_484; nlinarith))
    have val_fld_1674 := (((WittSubspaceDegreesNs4.const hW hω c').mul hW hω le_rfl (by positivity) hrel).mul hW hω
        (by positivity)
      (by positivity) hwc).mono (show 0 + (q + ((r : ℝ) ^ 2 + 1) * r ^ 2 + 1) + m * q ≤
          abelianHeightsDef_484 q r m by
        unfold abelianHeightsDef_484; nlinarith)
    have h1 := hRoot p K r m k q g₀ θ v (wittMvpolyPolyDef_60 p K r (wittSubspaceDef_242 q m) g₀ θ s₀ n₀ M) 1 c' Y
        (w v) P N₀
      (IsCoeffNatDegTotDegLePred s l m) (abelianHeightsDef_484 q r m) (m * q) (hw1 v) hsplit hhom hN h_eq_hyp_7178 h_le_hyp_6862
          (by positivity) hL hX2 hwc
    have hcF : ∀ j, (wittWittDef p K r m g₀ θ v).coeff 0 ^ (m + 1) ∈
        supported K {x : ConvexMeasureNs106 (matrixLinearDef_134 r m) | x ≠ PolynomialRingsNs1606.IsPrimeCoeffLtPred r m (CoreArithmeticNs2806.poly_tot_deg_mem_of_mvpoly_lem j)} := fun j =>
      Subalgebra.pow_mem _ (supp_coeff_iff_of_witt_lem_2.1 (h_mem_hyp_1684 v j) 0) _
    have h_step_hyp_57816 : ∀ j, WittVector.teichmuller p ((wittWittDef p K r m g₀ θ v).coeff 0 ^ (m + 1)) *
        threeSiteGhzOrWittVar p (matrixLinearDef_134 r m) K CoreArithmeticNs2806.coreArithmeticDef_472 ∈ IsArtinGaloisEqPred1308 p K r m
                (PolynomialRingsNs1606.IsPrimeCoeffLtPred r m (CoreArithmeticNs2806.poly_tot_deg_mem_of_mvpoly_lem j)) := fun j =>
      Subring.mul_mem _ (witt_teichmuller_mem_of_supp_abs_lem_2 (hcF j)) (witt_subspace_mem_lem_390 (by intro h; cases h))
    generalize WittVector.teichmuller p ((wittWittDef p K r m g₀ θ v).coeff 0 ^ (m + 1)) *
      threeSiteGhzOrWittVar p (matrixLinearDef_134 r m) K CoreArithmeticNs2806.coreArithmeticDef_472 = L at h1 hL hX2 h_step_hyp_57816
    generalize WittVector.map C c' * matrixLinearDef_780 p K r m
        (wittMvpolyPolyDef_60 p K r (wittSubspaceDef_242 q m) g₀ θ s₀ n₀ M) 1 *
      w v = E at h1 val_fld_1674
    have polynomial_rings_le_of_mvpoly_poly_lem_152 := submodule_eq_lem_300 p K (matrixLinearDef_134 r m) m 1 P
        ![L, WittVector.map C (θ v) * L + Y * w v] ![0, E]
      (abelianHeightsDef_484 q r m) (IsCoeffNatDegTotDegLePred s l m) h_le_hyp_6862 hω (fun i j hj => by
        fin_cases i
        · exact ⟨hL j hj, by simp⟩
        · exact ⟨hX2 j hj, val_fld_1674 j hj⟩) hPdeg
    have log_height_le_lem_26 : ∀ j, ∃ R, primeDef_86 p K m P ![L, WittVector.map C (θ v) * L + Y * w v] ![0, E] =
        mvpolyPolyDef_868 p K r m (CoreArithmeticNs2806.poly_tot_deg_mem_of_mvpoly_lem j) ^ ((ex r j - 1) * wittSubspaceDef_852 s l m) * R := by
      intro j
      by_cases he : ex r j ≤ 1
      · exact ⟨_, by rw [Nat.sub_eq_zero_of_le he, zero_mul, pow_zero, one_mul]⟩
      replace he : 2 ≤ ex r j := by omega
      have h_step_hyp_48458 : Y * w v = threeSiteGhzOrWittVar p (matrixLinearDef_134 r m) K (CoreArithmeticNs2806.poly_tot_deg_mem_of_mvpoly_lem j) ^ ex r j *
          (WittVector.map C c' * (∏ j' ∈ Finset.univ.erase j,
              threeSiteGhzOrWittVar p (matrixLinearDef_134 r m) K (CoreArithmeticNs2806.poly_tot_deg_mem_of_mvpoly_lem j') ^ ex r j') *
            threeSiteGhzOrWittVar p (matrixLinearDef_134 r m) K CoreArithmeticNs2806.IsCombinatoricsGraphLtPred14 * w v) := by
        rw [hY, hPp, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
        ring
      rw [h_step_hyp_48458]
      have h_ne_zero_hyp_1504 : WittVector.map C c' * (∏ j' ∈ Finset.univ.erase j,
          threeSiteGhzOrWittVar p (matrixLinearDef_134 r m) K (CoreArithmeticNs2806.poly_tot_deg_mem_of_mvpoly_lem j') ^ ex r j') *
          threeSiteGhzOrWittVar p (matrixLinearDef_134 r m) K CoreArithmeticNs2806.IsCombinatoricsGraphLtPred14 * w v ∈ IsArtinGaloisEqPred1308 p K r m
                  (PolynomialRingsNs1606.IsPrimeCoeffLtPred r m (CoreArithmeticNs2806.poly_tot_deg_mem_of_mvpoly_lem j)) :=
        Subring.mul_mem _ (Subring.mul_mem _ (Subring.mul_mem _ (witt_mem_lem_4 _ c')
        (Subring.prod_mem _ fun j' hj' => Subring.pow_mem _ (witt_subspace_mem_lem_390 (by
          intro h
          exact Finset.ne_of_mem_erase hj' (Sum.inr_injective h))) _))
        (witt_subspace_mem_lem_390 (by intro h; cases h))) (h_le_hyp_7358 v _ (h_mem_hyp_1684 v j))
      exact h_le_hyp_4390 p K r m (θ v) (ex r j) _ P (CoreArithmeticNs2806.poly_tot_deg_mem_of_mvpoly_lem j) _ _ _ _
        (hframe v (ex r j) (polynomial_rings_le_lem_380 (by omega) j).1 (polynomial_rings_le_lem_380 (by omega) j).2) (witt_subspace_le_lem_1126 he hl)
        fun i _ => ⟨coeff_prop_of_witt_lem_10 (h_step_hyp_57816 j) i, coeff_prop_of_witt_lem_10 h_ne_zero_hyp_1504 i⟩
    generalize primeDef_86 p K m P ![L, WittVector.map C (θ v) * L + Y * w v] ![0, E] = Q at h1 polynomial_rings_le_of_mvpoly_poly_lem_152 log_height_le_lem_26
    obtain ⟨R', hR'⟩ := h_step_hyp_38192 p K r m (r ^ 2 + 1) (fun j => CoreArithmeticNs2806.poly_tot_deg_mem_of_mvpoly_lem j)
        (fun j => (ex r j - 1) * wittSubspaceDef_852 s l m)
      Q (fun a b h => Sum.inr_injective h) log_height_le_lem_26
    have h_eq_hyp_4678 := prod_mem_lem_292 _ _ Finset.univ polynomial_rings_le_of_mvpoly_poly_lem_152 hR'
    refine ⟨((wittWittDef p K r m g₀ θ v).coeff 0 ^ (m + 1)) ^ (p ^ m * IsCoeffNatDegTotDegLePred s l m - N₀) * R',
      witt_subspace_mem_lem_394 (witt_subspace_mem_lem_190 (abs_mem_lem_232 hc _) h_eq_hyp_4678) ?_, ?_⟩
    · have hp0 : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
      have hE : ((p ^ m * IsCoeffNatDegTotDegLePred s l m - N₀ : ℕ) : ℝ) ≤ (p : ℝ) ^ m * IsCoeffNatDegTotDegLePred s l m := by
        exact_mod_cast Nat.sub_le _ _
      have h2 : ((p ^ m * IsCoeffNatDegTotDegLePred s l m - N₀ : ℕ) : ℝ) * (((m : ℝ) + 1) * q / p ^ m) ≤
          ((m : ℝ) + 1) * q * IsCoeffNatDegTotDegLePred s l m :=
        calc _ ≤ ((p : ℝ) ^ m * IsCoeffNatDegTotDegLePred s l m) * (((m : ℝ) + 1) * q / p ^ m) :=
              mul_le_mul_of_nonneg_right hE (by positivity)
          _ = ((m : ℝ) + 1) * q * IsCoeffNatDegTotDegLePred s l m := by field_simp
      nlinarith
    · rw [show IsPolynomialRingsExistsPred102 p (matrixLinearDef_134 r m) K (mvpolyPolyProdDef_18 K r) ^ wittSubspaceDef_852 s l m *
          (((wittWittDef p K r m g₀ θ v).coeff 0 ^ (m + 1)) ^ (p ^ m * IsCoeffNatDegTotDegLePred s l m - N₀) * R') =
          ((wittWittDef p K r m g₀ θ v).coeff 0 ^ (m + 1)) ^ (p ^ m * IsCoeffNatDegTotDegLePred s l m - N₀) * Q by
        rw [hR', prod_eq_lem_344]
        ring]
      exact h1
  choose R h_deg_hyp_20 h_mem_hyp_2030 using witt_subspace_prop_of_mvpoly_poly_lem_138
  have hg' : mvpolyPolyDef_18 p K m g₀ ≠ 0 := (hg₀.map (mvpolyPolyDef_18 p K m)).ne_zero
  have h_step_hyp_27092 : Function.Injective fun v => mvpolyPolyDef_18 p K m (θ v) :=
      fun a b h => hθ (iterateFrobenius_inj K p m h)
  have h_step_hyp_7998 : 2 * (wittSubspaceDef_772 q s l m : ℝ) + 2 * (abelianHeightsDef_484 q r m + (m + 1) * q) * IsCoeffNatDegTotDegLePred s l m ≤
      wittMvpolyPolyDef_10 q r s l m κ := by
    have h : ((2 * wittSubspaceDef_772 q s l m + (8 * q + 2 * r ^ 4 + 2 * r ^ 2 + 2) * wittSubspaceDef_902 s l m : ℕ) : ℝ) ≤
        wittMvpolyPolyDef_10 q r s l m κ := by exact_mod_cast matrix_linear_le_lem_1300 (s := s) (l := l) (m := m) (κ := κ) hq hr
    have hC : (wittSubspaceDef_902 s l m : ℝ) = (m + 1) * IsCoeffNatDegTotDegLePred s l m := by
      unfold wittSubspaceDef_902
      push_cast
      ring
    push_cast at h
    rw [hC] at h
    unfold abelianHeightsDef_484
    have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    nlinarith [mul_nonneg (mul_nonneg polynomial_rings_eq_lem_1442 (by positivity : (0 : ℝ) ≤ (m : ℝ) + 1)) hD0,
      mul_nonneg (mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * (r : ℝ) ^ 4 + 2 * r ^ 2 + 2) hm0) hD0]
  have h_le_hyp_7142 : 1 ≤ abelianHeightsDef_484 q r m := by
    unfold abelianHeightsDef_484
    nlinarith [mul_nonneg hm0 polynomial_rings_eq_lem_1442]
  have hK0 : (0 : ℝ) ≤ wittSubspaceDef_772 q s l m := Nat.cast_nonneg _
  set Z := (Submodule.span K {IsPolynomialRingsExistsPred102 p (matrixLinearDef_134 r m) K (mvpolyPolyProdDef_18 K r) ^ wittSubspaceDef_852 s l m} ⊔
    submoduleDef_232 p K r m k (wittMvpolyPolyDef_60 p K r (wittSubspaceDef_242 q m) g₀ θ s₀ n₀ M)) *
      IsSubmoduleAbsLePred p (matrixLinearDef_134 r m) K 1 (wittMvpolyPolyDef_10 q r s l m κ : ℝ) with IsConvexMeasureExistsPred82
  have h_step_hyp_5958 : ∀ {x : CoreArithmeticNs16 K (matrixLinearDef_134 r m)} {γ : ℝ}, γ ≤ wittMvpolyPolyDef_10 q r s l m κ →
      x ∈ submoduleDef_232 p K r m k (wittMvpolyPolyDef_60 p K r (wittSubspaceDef_242 q m) g₀ θ s₀ n₀ M) * IsSubmoduleAbsLePred p
          (matrixLinearDef_134 r m) K 1 γ →
        x ∈ Z := fun hγ hx =>
    SetLike.le_def.1 (mul_le_mul' le_sup_right fun y hy => witt_subspace_mem_lem_394 hy hγ) hx
  have h_step_hyp_35810 : ∀ {x : CoreArithmeticNs16 K (matrixLinearDef_134 r m)} {γ : ℝ}, γ ≤ wittMvpolyPolyDef_10 q r s l m κ →
      x ∈ IsSubmoduleAbsLePred p (matrixLinearDef_134 r m) K 1 γ →
      IsPolynomialRingsExistsPred102 p (matrixLinearDef_134 r m) K (mvpolyPolyProdDef_18 K r) ^ wittSubspaceDef_852 s l m * x ∈ Z := fun hγ hx =>
    Submodule.mul_mem_mul (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _))
        (witt_subspace_mem_lem_394 hx hγ)
  have h_eq_hyp_8766 : ev K _ (wittMvpolyPolyDef_36 p K r m) P ∈ IsSubmoduleAbsLePred p (matrixLinearDef_134 r m) K 1 (IsCoeffNatDegTotDegLePred s l m) := by
    have h := submodule_supp_coeff_mem_lem p K (matrixLinearDef_134 r m) m 1 2 (wittMvpolyPolyDef_36 p K r m) 1
        (IsCoeffNatDegTotDegLePred s l m) P zero_le_one hω
      (fun i j hj => by
        fin_cases i
        · simpa [wittMvpolyPolyDef_36] using hU CoreArithmeticNs2806.coreArithmeticDef_472 j hj
        · simpa [wittMvpolyPolyDef_36] using hU CoreArithmeticNs2806.mvpolyPolyDerivDef j hj) hPdeg
    rwa [one_mul] at h
  have hmono : ∀ i ≤ wittSubspaceDef_772 q s l m, (mvpolyPolyDef_868 p K r m CoreArithmeticNs2806.wittSubspaceDef_140 ^ i *
      mvpolyPolyDef_868 p K r m CoreArithmeticNs2806.wittSubspaceDef_288 ^ (wittSubspaceDef_772 q s l m - i)) *
        (mvpolyPolyDef_868 p K r m CoreArithmeticNs2806.coreArithmeticDef_472 ^ i * mvpolyPolyDef_868 p K r m CoreArithmeticNs2806.mvpolyPolyDerivDef ^ (wittSubspaceDef_772 q s l m - i)) *
          ev K _ (wittMvpolyPolyDef_36 p K r m) P ∈ Z := by
    intro i hi
    obtain ⟨hh, h_step_hyp_32114, hsum⟩ := h_step_hyp_56518 K q (wittSubspaceDef_902 s l m) (wittSubspaceDef_772 q s l m) (mvpolyPolyDef_18 p K m g₀)
      (fun v => mvpolyPolyDef_18 p K m (θ v)) hq hg' h_step_hyp_27092 (witt_subspace_le_lem_1130 hl)
          (X 0 ^ i * X 1 ^ (wittSubspaceDef_772 q s l m - i)) (by
        have := (isHomogeneous_X_pow (R := K) (0 : Fin 2) i).mul
            (isHomogeneous_X_pow (1 : Fin 2) (wittSubspaceDef_772 q s l m - i))
        rwa [Nat.add_sub_cancel' hi] at this)
    have h_step_hyp_40868 : mvpolyPolyDef_868 p K r m CoreArithmeticNs2806.coreArithmeticDef_472 ^ i * mvpolyPolyDef_868 p K r m CoreArithmeticNs2806.mvpolyPolyDerivDef ^ (wittSubspaceDef_772 q s l m - i) =
        ∑ v, IsPolynomialRingsExistsPred102 p (matrixLinearDef_134 r m) K (aeval ![X CoreArithmeticNs2806.coreArithmeticDef_472, X CoreArithmeticNs2806.mvpolyPolyDerivDef] (hh v)) *
          (wittWittDef p K r m g₀ θ v).coeff 0 ^ (p ^ m * ((m + 1) * IsCoeffNatDegTotDegLePred s l m)) := by
      have h := congrArg (fun f => IsPolynomialRingsExistsPred102 p (matrixLinearDef_134 r m) K
          (aeval ![X CoreArithmeticNs2806.coreArithmeticDef_472, X CoreArithmeticNs2806.mvpolyPolyDerivDef] f)) hsum
      simp only [map_pow, map_sum, map_mul, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
          coeff_eq_of_witt_lem_38] at h
      rw [mvpolyPolyDef_868, mvpolyPolyDef_868, h]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [← pow_mul, wittSubspaceDef_902]
    have hμ : mvpolyPolyDef_868 p K r m CoreArithmeticNs2806.wittSubspaceDef_140 ^ i * mvpolyPolyDef_868 p K r m
        CoreArithmeticNs2806.wittSubspaceDef_288 ^ (wittSubspaceDef_772 q s l m - i) ∈
        IsSubmoduleAbsLePred p (matrixLinearDef_134 r m) K 1 (wittSubspaceDef_772 q s l m) := by
      refine witt_subspace_mem_lem_394 (witt_subspace_mem_lem_190 (abs_mem_lem_232 (witt_subspace_mem_lem_238 1 CoreArithmeticNs2806.wittSubspaceDef_140) i)
        (abs_mem_lem_232 (witt_subspace_mem_lem_238 1 CoreArithmeticNs2806.wittSubspaceDef_288) _)) (le_of_eq ?_)
      simp [Nat.cast_sub hi]
    rw [h_step_hyp_40868, Finset.mul_sum, Finset.sum_mul]
    refine Z.sum_mem fun v _ => ?_
    have h_step_hyp_33808 := witt_subspace_mem_of_mvpoly_poly_lem_126 (p := p) (r := r) (m := m) (h_step_hyp_32114 v)
    have h_step_hyp_54356 : IsPolynomialRingsExistsPred102 p (matrixLinearDef_134 r m) K (aeval ![X CoreArithmeticNs2806.coreArithmeticDef_472, X CoreArithmeticNs2806.mvpolyPolyDerivDef] (hh v)) ∈
        IsSubmoduleAbsLePred p (matrixLinearDef_134 r m) K 1 (wittSubspaceDef_772 q s l m) :=
      witt_subspace_mem_lem_394 h_step_hyp_33808 (by exact_mod_cast Nat.sub_le _ _)
    rw [show (mvpolyPolyDef_868 p K r m CoreArithmeticNs2806.wittSubspaceDef_140 ^ i * mvpolyPolyDef_868 p K r m
        CoreArithmeticNs2806.wittSubspaceDef_288 ^ (wittSubspaceDef_772 q s l m - i)) *
        (IsPolynomialRingsExistsPred102 p (matrixLinearDef_134 r m) K (aeval ![X CoreArithmeticNs2806.coreArithmeticDef_472, X CoreArithmeticNs2806.mvpolyPolyDerivDef] (hh v)) *
          (wittWittDef p K r m g₀ θ v).coeff 0 ^ (p ^ m * ((m + 1) * IsCoeffNatDegTotDegLePred s l m))) *
            ev K _ (wittMvpolyPolyDef_36 p K r m) P =
        IsPolynomialRingsExistsPred102 p (matrixLinearDef_134 r m) K (mvpolyPolyProdDef_18 K r) ^ wittSubspaceDef_852 s l m *
          ((mvpolyPolyDef_868 p K r m CoreArithmeticNs2806.wittSubspaceDef_140 ^ i * mvpolyPolyDef_868 p K r m
              CoreArithmeticNs2806.wittSubspaceDef_288 ^ (wittSubspaceDef_772 q s l m - i)) *
            IsPolynomialRingsExistsPred102 p (matrixLinearDef_134 r m) K (aeval ![X CoreArithmeticNs2806.coreArithmeticDef_472, X CoreArithmeticNs2806.mvpolyPolyDerivDef] (hh v)) * R v) +
        (IsPolynomialRingsExistsPred102 p (matrixLinearDef_134 r m) K (aeval ![X CoreArithmeticNs2806.coreArithmeticDef_472, X CoreArithmeticNs2806.mvpolyPolyDerivDef] (hh v)) *
          (mvpolyPolyDef_868 p K r m CoreArithmeticNs2806.wittSubspaceDef_140 ^ i * mvpolyPolyDef_868 p K r m
              CoreArithmeticNs2806.wittSubspaceDef_288 ^ (wittSubspaceDef_772 q s l m - i))) *
          ((wittWittDef p K r m g₀ θ v).coeff 0 ^ (p ^ m * ((m + 1) * IsCoeffNatDegTotDegLePred s l m)) *
              ev K _ (wittMvpolyPolyDef_36 p K r m) P -
            IsPolynomialRingsExistsPred102 p (matrixLinearDef_134 r m) K (mvpolyPolyProdDef_18 K r) ^ wittSubspaceDef_852 s l m * R v) by ring]
    refine Z.add_mem (h_step_hyp_35810 ?_ (witt_subspace_mem_lem_190 (witt_subspace_mem_lem_190 hμ h_step_hyp_54356) (h_deg_hyp_20 v)))
        (h_step_hyp_5958 ?_ (witt_subspace_mem_of_submodule_lem_40 (h_mem_hyp_2030 v) (witt_subspace_mem_lem_190 h_step_hyp_54356 hμ)))
    · nlinarith [mul_nonneg (add_nonneg h_le_hyp_6862 (by positivity : (0 : ℝ) ≤ ((m : ℝ) + 1) * q)) hD0]
    · nlinarith [mul_nonneg (add_nonneg h_le_hyp_6862 (by positivity : (0 : ℝ) ≤ ((m : ℝ) + 1) * q)) hD0,
        mul_nonneg (by unfold abelianHeightsDef_484; nlinarith : (0 : ℝ) ≤
                         abelianHeightsDef_484 q r m + q - m * q + (m + 1) * q) hD0]
  obtain ⟨MatrixLinearNs380, h_ne_zero_hyp_1758⟩ : ∃ MatrixLinearNs380 : CoreArithmeticNs16 K (matrixLinearDef_134 r m), MatrixLinearNs380 =
      mvpolyPolyDef_868 p K r m CoreArithmeticNs2806.wittSubspaceDef_140 * mvpolyPolyDef_868 p K r m CoreArithmeticNs2806.coreArithmeticDef_472 +
      mvpolyPolyDef_868 p K r m CoreArithmeticNs2806.wittSubspaceDef_288 * mvpolyPolyDef_868 p K r m CoreArithmeticNs2806.mvpolyPolyDerivDef := ⟨_, rfl⟩
  have hLK : MatrixLinearNs380 ^ wittSubspaceDef_772 q s l m * ev K _ (wittMvpolyPolyDef_36 p K r m) P ∈ Z := by
    rw [h_ne_zero_hyp_1758, add_pow, Finset.sum_mul]
    refine Z.sum_mem fun i hi => ?_
    have hi' : i ≤ wittSubspaceDef_772 q s l m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    rw [show (mvpolyPolyDef_868 p K r m CoreArithmeticNs2806.wittSubspaceDef_140 * mvpolyPolyDef_868 p K r m CoreArithmeticNs2806.coreArithmeticDef_472) ^ i *
        (mvpolyPolyDef_868 p K r m CoreArithmeticNs2806.wittSubspaceDef_288 * mvpolyPolyDef_868 p K r m CoreArithmeticNs2806.mvpolyPolyDerivDef) ^ (wittSubspaceDef_772 q s l m - i) *
          ((wittSubspaceDef_772 q s l m).choose i : CoreArithmeticNs16 K (matrixLinearDef_134 r m)) * ev K _ (wittMvpolyPolyDef_36 p K r m) P =
        (wittSubspaceDef_772 q s l m).choose i • ((mvpolyPolyDef_868 p K r m CoreArithmeticNs2806.wittSubspaceDef_140 ^ i *
          mvpolyPolyDef_868 p K r m CoreArithmeticNs2806.wittSubspaceDef_288 ^ (wittSubspaceDef_772 q s l m - i)) *
            (mvpolyPolyDef_868 p K r m CoreArithmeticNs2806.coreArithmeticDef_472 ^ i * mvpolyPolyDef_868 p K r m CoreArithmeticNs2806.mvpolyPolyDerivDef ^ (wittSubspaceDef_772 q s l m - i)) *
              ev K _ (wittMvpolyPolyDef_36 p K r m) P) by rw [nsmul_eq_mul]; ring]
    exact nsmul_mem (hmono i hi') _
  have h4 : MatrixLinearNs380 - C (mvpolyPolyDef_18 p K m M) ∈ submoduleDef_232 p K r m k
      (wittMvpolyPolyDef_60 p K r (wittSubspaceDef_242 q m) g₀ θ s₀ n₀ M) := by
    rw [h_ne_zero_hyp_1758, ← witt_subspace_eq_of_witt_lem_22]
    exact artin_galois_eq_lem_1132 p K r m k _ 4 schemes_curves_mem_lem_272
  have h_mem_hyp_2094 : MatrixLinearNs380 ∈ IsSubmoduleAbsLePred p (matrixLinearDef_134 r m) K 1 2 := by
    rw [h_ne_zero_hyp_1758]
    refine add_mem (witt_subspace_mem_lem_394 (witt_subspace_mem_lem_190 (witt_subspace_mem_lem_238 1 _) (witt_subspace_mem_lem_238 1 _)) ?_)
      (witt_subspace_mem_lem_394 (witt_subspace_mem_lem_190 (witt_subspace_mem_lem_238 1 _) (witt_subspace_mem_lem_238 1 _)) ?_) <;> norm_num
  have h_eq_hyp_9550 : (∑ i ∈ Finset.range (wittSubspaceDef_772 q s l m),
      MatrixLinearNs380 ^ i * C (mvpolyPolyDef_18 p K m M) ^ (wittSubspaceDef_772 q s l m - 1 - i)) ∈
      IsSubmoduleAbsLePred p (matrixLinearDef_134 r m) K 1 (2 * wittSubspaceDef_772 q s l m) := by
    refine Submodule.sum_mem _ fun i hi =>
        witt_subspace_mem_lem_394 (witt_subspace_mem_lem_190 (abs_mem_lem_232 h_mem_hyp_2094 i) (abs_mem_lem_232 (prime_supp_coeff_mem_lem _) _)) ?_
    have : (i : ℝ) ≤ wittSubspaceDef_772 q s l m := by exact_mod_cast (Finset.mem_range.1 hi).le
    rw [mul_zero, add_zero]
    linarith
  have h_le_hyp_604 : C (mvpolyPolyDef_18 p K m M) ^ wittSubspaceDef_772 q s l m * ev K _ (wittMvpolyPolyDef_36 p K r m) P ∈ Z := by
    rw [show C (mvpolyPolyDef_18 p K m M) ^ wittSubspaceDef_772 q s l m * ev K _ (wittMvpolyPolyDef_36 p K r m) P =
        MatrixLinearNs380 ^ wittSubspaceDef_772 q s l m * ev K _ (wittMvpolyPolyDef_36 p K r m) P - (MatrixLinearNs380 - C (mvpolyPolyDef_18 p K m M)) *
          ((∑ i ∈ Finset.range (wittSubspaceDef_772 q s l m),
              MatrixLinearNs380 ^ i * C (mvpolyPolyDef_18 p K m M) ^ (wittSubspaceDef_772 q s l m - 1 - i)) *
            ev K _ (wittMvpolyPolyDef_36 p K r m) P) by
      linear_combination (ev K _ (wittMvpolyPolyDef_36 p K r m) P) *
          (geom_sum₂_mul MatrixLinearNs380 (C (mvpolyPolyDef_18 p K m M)) (wittSubspaceDef_772 q s l m))]
    refine Z.sub_mem hLK (h_step_hyp_5958 ?_ (Submodule.mul_mem_mul h4 (witt_subspace_mem_lem_190 h_eq_hyp_9550 h_eq_hyp_8766)))
    nlinarith [mul_le_mul_of_nonneg_right
        (show (1 : ℝ) ≤ 2 * (abelianHeightsDef_484 q r m + (m + 1) * q) by nlinarith) hD0]
  have h_le_hyp_4090 : mvpolyPolyDef_18 p K m M ^ wittSubspaceDef_772 q s l m ≠ 0 := pow_ne_zero _ (hM.map (mvpolyPolyDef_18 p K m)).ne_zero
  rw [show ev K _ (wittMvpolyPolyDef_36 p K r m) P = (mvpolyPolyDef_18 p K m M ^ wittSubspaceDef_772 q s l m)⁻¹ •
      (C (mvpolyPolyDef_18 p K m M) ^ wittSubspaceDef_772 q s l m * ev K _ (wittMvpolyPolyDef_36 p K r m) P) by
    rw [← C_pow, C_mul', inv_smul_smul₀ h_le_hyp_4090]]
  exact Z.smul_mem _ h_le_hyp_604

end Arithmetic2.AllDegreesForm.PolynomialRingsNs232.WittSubspaceNs1056
