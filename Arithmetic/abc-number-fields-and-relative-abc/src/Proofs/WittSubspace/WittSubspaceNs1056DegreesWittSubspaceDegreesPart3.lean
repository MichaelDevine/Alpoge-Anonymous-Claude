import Proofs.WittSubspace.WittSubspaceNs1056CoreArithmeticNs2806Part2

noncomputable section
namespace Arithmetic2.AllDegreesForm.PolynomialRingsNs232.WittSubspaceNs1056
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial Arithmetic2.WittSubspaceNs70 Arithmetic2.AllDegreesForm
open Arithmetic2.WittSubspaceNs82 (mvpolyPolyProdDef_36)
open Arithmetic2.WittSubspaceNs82.WittSubspaceNs1056 (PolynomialRingsNs1116 WittSubspaceNs864 MatrixLinearNs1148 primeDef_86 mvpolyPolyDef_18)

namespace WittSubspaceDegreesNs12

section Degrees
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m : ℕ}

variable (p K r m) in
def WittSubspaceDegreesNs4 (ω : CoreArithmeticNs2806 r → ℝ) (lam : ℝ) (x : WittVector p (CoreArithmeticNs16 K (matrixLinearDef_134 r m))) : Prop :=
  ∀ j ≤ m, x.coeff j ∈ IsSubmoduleAbsLePred p (matrixLinearDef_134 r m) K ω (lam * p ^ j / p ^ m)

theorem witt_subspace_mem_lem_394 {ω : CoreArithmeticNs2806 r → ℝ} {γ γ' : ℝ} {Q : CoreArithmeticNs16 K (matrixLinearDef_134 r m)}
    (h : Q ∈ IsSubmoduleAbsLePred p (matrixLinearDef_134 r m) K ω γ)
    (hγ : γ ≤ γ') : Q ∈ IsSubmoduleAbsLePred p (matrixLinearDef_134 r m) K ω γ' :=
  supp_iff_lem_50.2 fun a ha => (supp_iff_lem_50.1 h a ha).trans hγ

theorem WittSubspaceDegreesNs4.mono {ω : CoreArithmeticNs2806 r → ℝ} {lam h_step_hyp_60558 : ℝ} {x : WittVector p (CoreArithmeticNs16 K (matrixLinearDef_134 r m))}
    (h : WittSubspaceDegreesNs4 p K r m ω lam x) (hle : lam ≤ h_step_hyp_60558) : WittSubspaceDegreesNs4 p K r m ω h_step_hyp_60558 x := fun j hj =>
  witt_subspace_mem_lem_394 (h j hj) (by gcongr)

variable {ω : CoreArithmeticNs2806 r → ℝ}

theorem WittSubspaceDegreesNs4.mul (hW : WittSubspaceNs864) (hω : ∀ l, 0 ≤ ω l) {lam mu : ℝ}
    {x y : WittVector p (CoreArithmeticNs16 K (matrixLinearDef_134 r m))}
    (val_fld_4140 : 0 ≤ lam) (h_eq_hyp_9392 : 0 ≤ mu) (hx : WittSubspaceDegreesNs4 p K r m ω lam x) (hy : WittSubspaceDegreesNs4 p K r m ω mu y) :
    WittSubspaceDegreesNs4 p K r m ω (lam + mu) (x * y) := fun j hj =>
  ((hW p K (matrixLinearDef_134 r m) m ω hω).1 x y lam mu val_fld_4140 h_eq_hyp_9392 hx hy j hj).1

theorem WittSubspaceDegreesNs4.add (hW : WittSubspaceNs864) (hω : ∀ l, 0 ≤ ω l) {lam mu : ℝ}
    {x y : WittVector p (CoreArithmeticNs16 K (matrixLinearDef_134 r m))}
    (val_fld_4140 : 0 ≤ lam) (h_eq_hyp_9392 : 0 ≤ mu) (hx : WittSubspaceDegreesNs4 p K r m ω lam x) (hy : WittSubspaceDegreesNs4 p K r m ω mu y) :
    WittSubspaceDegreesNs4 p K r m ω (max lam mu) (x + y) := fun j hj =>
  ((hW p K (matrixLinearDef_134 r m) m ω hω).1 x y lam mu val_fld_4140 h_eq_hyp_9392 hx hy j hj).2.1

theorem WittSubspaceDegreesNs4.core_arithmetic_prop_lem_12 (hW : WittSubspaceNs864) (hω : ∀ l, 0 ≤ ω l) {lam mu : ℝ}
    {x y : WittVector p (CoreArithmeticNs16 K (matrixLinearDef_134 r m))}
    (val_fld_4140 : 0 ≤ lam) (h_eq_hyp_9392 : 0 ≤ mu) (hx : WittSubspaceDegreesNs4 p K r m ω lam x) (hy : WittSubspaceDegreesNs4 p K r m ω mu y) :
    WittSubspaceDegreesNs4 p K r m ω (max lam mu) (x - y) := fun j hj =>
  ((hW p K (matrixLinearDef_134 r m) m ω hω).1 x y lam mu val_fld_4140 h_eq_hyp_9392 hx hy j hj).2.2

theorem WittSubspaceDegreesNs4.const (hW : WittSubspaceNs864) (hω : ∀ l, 0 ≤ ω l) (c : WittVector p K) :
    WittSubspaceDegreesNs4 p K r m ω 0 (WittVector.map C c) := fun j _ => by
  simpa using (hW p K (matrixLinearDef_134 r m) m ω hω).2.2.1 c j

theorem WittSubspaceDegreesNs4.threeSiteGhzOrWittVar (hW : WittSubspaceNs864) (hω : ∀ l, 0 ≤ ω l) (l : CoreArithmeticNs2806 r) :
    WittSubspaceDegreesNs4 p K r m ω (ω l) (threeSiteGhzOrWittVar p (matrixLinearDef_134 r m) K l) :=
  (hW p K (matrixLinearDef_134 r m) m ω hω).2.2.2 l rfl

theorem WittSubspaceDegreesNs4.witt_teichmuller_prop_lem_4 (hW : WittSubspaceNs864) (hω : ∀ l, 0 ≤ ω l) {lam : ℝ} (val_fld_4140 : 0 ≤ lam)
    {c : CoreArithmeticNs16 K (matrixLinearDef_134 r m)}
    (hc : c ∈ IsSubmoduleAbsLePred p (matrixLinearDef_134 r m) K ω (lam / p ^ m)) :
        WittSubspaceDegreesNs4 p K r m ω lam (WittVector.teichmuller p c) :=
  (hW p K (matrixLinearDef_134 r m) m ω hω).2.1 c lam val_fld_4140 hc

omit [Fact p.Prime] in
theorem WittSubspaceDegreesNs4.coeff_eq_of_mvpoly_poly_lem_16 {lam : ℝ} {x : WittVector p (CoreArithmeticNs16 K (matrixLinearDef_134 r m))}
    (h : WittSubspaceDegreesNs4 p K r m ω lam x) :
    x.coeff 0 ∈ IsSubmoduleAbsLePred p (matrixLinearDef_134 r m) K ω (lam / p ^ m) := by
  simpa using h 0 (Nat.zero_le m)

theorem WittSubspaceDegreesNs4.pow (hW : WittSubspaceNs864) (hω : ∀ l, 0 ≤ ω l) {lam : ℝ} (val_fld_4140 : 0 ≤ lam)
    {x : WittVector p (CoreArithmeticNs16 K (matrixLinearDef_134 r m))} (hx : WittSubspaceDegreesNs4 p K r m ω lam x) (n : ℕ) :
    WittSubspaceDegreesNs4 p K r m ω (n * lam) (x ^ n) := by
  induction n with
  | zero =>
    have h1 := WittSubspaceDegreesNs4.const (r := r) (m := m) hW hω (1 : WittVector p K)
    simpa using h1
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ, add_one_mul]
    exact ih.mul hW hω (by positivity) val_fld_4140 hx

theorem WittSubspaceDegreesNs4.sum_prod_mem_of_mvpoly_poly_lem (hW : WittSubspaceNs864) (hω : ∀ l, 0 ≤ ω l) {lam : ℝ} (val_fld_4140 : 0 ≤ lam) {ι : Type}
    (s : Finset ι) (f : ι → WittVector p (CoreArithmeticNs16 K (matrixLinearDef_134 r m)))
    (hf : ∀ i ∈ s, WittSubspaceDegreesNs4 p K r m ω lam (f i)) :
    WittSubspaceDegreesNs4 p K r m ω (s.card * lam) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h1 := WittSubspaceDegreesNs4.const (r := r) (m := m) hW hω (1 : WittVector p K)
    simpa using h1
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, Nat.cast_succ, add_one_mul,
        add_comm]
    exact (hf a (Finset.mem_insert_self a s)).mul hW hω val_fld_4140 (by positivity)
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

end Degrees

section Free
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m : ℕ}

variable (r m) in
abbrev wittDef_114 : ConvexMeasureNs106 (matrixLinearDef_134 r m) := ⟨(CoreArithmeticNs2806.beta, 0), Nat.succ_pos m⟩

variable (p K r m) in
def IsWittSuppCoeffIffPred : Subring (WittVector p (CoreArithmeticNs16 K (matrixLinearDef_134 r m))) :=
  (WittVector.map (supported K {v : ConvexMeasureNs106 (matrixLinearDef_134 r m) | v ≠ wittDef_114 r m}).val.toRingHom).range

theorem supp_coeff_iff_of_witt_lem {x : WittVector p (CoreArithmeticNs16 K (matrixLinearDef_134 r m))} :
    x ∈ IsWittSuppCoeffIffPred p K r m ↔ ∀ j, x.coeff j ∈ supported K
        {v : ConvexMeasureNs106 (matrixLinearDef_134 r m) | v ≠ wittDef_114 r m} := by
  constructor
  · rintro ⟨x', rfl⟩ j
    rw [WittVector.map_coeff]
    exact (x'.coeff j).2
  · intro h
    refine ⟨WittVector.mk p fun j => ⟨x.coeff j, h j⟩, ?_⟩
    ext j
    simp [WittVector.map_coeff]

theorem coeff_prop_of_witt_lem_6 {x : WittVector p (CoreArithmeticNs16 K (matrixLinearDef_134 r m))} (hx : x ∈ IsWittSuppCoeffIffPred p K r m)
    (j : ℕ) :
    wittDef_114 r m ∉ (x.coeff j).vars := fun h => by
  have := mem_supported.1 (supp_coeff_iff_of_witt_lem.1 hx j) (Finset.mem_coe.2 h)
  exact this rfl

theorem witt_coeff_ne_lem (c : WittVector p K) :
    WittVector.map (C : K →+* CoreArithmeticNs16 K (matrixLinearDef_134 r m)) c ∈ IsWittSuppCoeffIffPred p K r m :=
  supp_coeff_iff_of_witt_lem.2 fun j => by
    rw [WittVector.map_coeff]
    exact Subalgebra.algebraMap_mem _ _

theorem witt_supp_coeff_mem_lem_2 {l : CoreArithmeticNs2806 r} (hl : l ≠ CoreArithmeticNs2806.beta) :
    threeSiteGhzOrWittVar p (matrixLinearDef_134 r m) K l ∈ IsWittSuppCoeffIffPred p K r m :=
  supp_coeff_iff_of_witt_lem.2 fun j => by
    simp only [threeSiteGhzOrWittVar, WittVector.coeff_mk]
    split_ifs with h
    · exact (X_mem_supported (R := K)).2 fun he =>
          hl (congrArg (fun v : ConvexMeasureNs106 (matrixLinearDef_134 r m) => v.1.1) he)
    · exact zero_mem _

theorem witt_teichmuller_mem_of_supp_abs_lem {c : CoreArithmeticNs16 K (matrixLinearDef_134 r m)}
    (hc : c ∈ supported K {v : ConvexMeasureNs106 (matrixLinearDef_134 r m) | v ≠ wittDef_114 r m}) :
    WittVector.teichmuller p c ∈ IsWittSuppCoeffIffPred p K r m :=
  ⟨WittVector.teichmuller p ⟨c, hc⟩, by rw [WittVector.map_teichmuller]; rfl⟩

end Free

section Algebra
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m : ℕ}

theorem convex_measure_eq_of_tendsto_log_lem [CharP K p] (hInv : PolynomialRingsNs1116) (y : WittVector p (CoreArithmeticNs16 K (matrixLinearDef_134 r m))) :
    ∃ w : WittVector p (CoreArithmeticNs16 K (matrixLinearDef_134 r m)),
      WittVector.truncate (m + 1) (y * w) =
        WittVector.truncate (m + 1) (WittVector.teichmuller p (y.coeff 0 ^ (m + 1))) ∧
      (∀ (ω : CoreArithmeticNs2806 r → ℝ) (lam : ℝ), 0 ≤ lam → (∀ l, 0 ≤ ω l) → WittSubspaceDegreesNs4 p K r m ω lam y →
        WittSubspaceDegreesNs4 p K r m ω (m * lam) w) ∧
      (y ∈ IsWittSuppCoeffIffPred p K r m → w ∈ IsWittSuppCoeffIffPred p K r m) := by
  classical
  obtain ⟨w, h1, h2, h3⟩ := hInv p K (matrixLinearDef_134 r m) m y
  refine ⟨WittVector.mk p fun j => if j ≤ m then w.coeff j else 0, ?_, ?_, ?_⟩
  · have ht : WittVector.truncate (m + 1)
        (WittVector.mk p fun j => if j ≤ m then w.coeff j else 0) =
        WittVector.truncate (m + 1) w := by
      ext i
      simp [WittVector.coeff_truncate, Nat.lt_succ_iff.mp i.2]
    rw [map_mul, ht, ← map_mul, h1]
  · intro ω lam val_fld_4140 hω hy j hj
    simp only [WittVector.coeff_mk, hj, ↓reduceIte]
    exact h2 ω lam val_fld_4140 hω hy j hj
  · intro hy
    refine supp_coeff_iff_of_witt_lem.2 fun j => ?_
    simp only [WittVector.coeff_mk]
    split_ifs with hj
    · refine mem_supported.2 fun v core_arithmetic_eq_lem_15176 => ?_
      rintro rfl
      exact h3 (wittDef_114 r m) (fun i _ => coeff_prop_of_witt_lem_6 hy i) j hj core_arithmetic_eq_lem_15176
    · exact zero_mem _

theorem witt_prod_eq_of_prime_lem {q : ℕ} (g₀ : WittVector p K) (θ : Fin q → WittVector p K) :
    wittWittMvpolyDef_4 p K r m (C g₀ * ∏ u, (X 1 - C (θ u) * X 0)) =
      WittVector.map C g₀ * ∏ u, (threeSiteGhzOrWittVar p (matrixLinearDef_134 r m) K CoreArithmeticNs2806.mvpolyPolyDerivDef -
        WittVector.map C (θ u) * threeSiteGhzOrWittVar p (matrixLinearDef_134 r m) K CoreArithmeticNs2806.coreArithmeticDef_472) := by
  simp [wittWittMvpolyDef_4, wittMvpolyPolyDef_36, eval₂_prod]

theorem witt_prod_eq_lem_2 {q : ℕ} (K' : ℕ) (g₀ : WittVector p K) (θ : Fin q → WittVector p K)
    (s₀ n₀ M : WittVector p K) :
    matrixLinearDef_780 p K r m (wittMvpolyPolyDef_60 p K r K' g₀ θ s₀ n₀ M) 0 =
      WittVector.map C s₀ ^ r * wittWittMvpolyDef_4 p K r m (C g₀ * ∏ u, (X 1 - C (θ u) * X 0)) -
        threeSiteGhzOrWittVar p (matrixLinearDef_134 r m) K CoreArithmeticNs2806.beta ^ r * threeSiteGhzOrWittVar p (matrixLinearDef_134 r m) K CoreArithmeticNs2806.matrix_linear_prop_of_matrix_lem := by
  rw [witt_prod_eq_of_prime_lem]
  simp [matrixLinearDef_780, wittMvpolyPolyDef_60, mvpolyPolyMvpolyDef_270, eval₂_prod]

theorem coeff_eq_of_witt_lem_38 [CharP K p] {q : ℕ} (g₀ : WittVector p K) (θ : Fin q → WittVector p K)
    (v : Fin q) :
    IsPolynomialRingsExistsPred102 p (matrixLinearDef_134 r m) K (aeval ![X CoreArithmeticNs2806.coreArithmeticDef_472, X CoreArithmeticNs2806.mvpolyPolyDerivDef]
            (mvpolyPolyProdDef_36 (mvpolyPolyDef_18 p K m g₀) (fun w => mvpolyPolyDef_18 p K m (θ w)) v)) =
      (wittWittDef p K r m g₀ θ v).coeff 0 ^ p ^ m := by
  have key : ∀ x : WittVector p (CoreArithmeticNs16 K (matrixLinearDef_134 r m)), x.coeff 0 ^ p ^ m =
      ((iterateFrobenius (CoreArithmeticNs16 K (matrixLinearDef_134 r m)) p m).comp WittVector.constantCoeff) x := fun x => by
    simp [iterateFrobenius_def]
  rw [key, wittWittDef, map_mul, map_prod]
  simp [mvpolyPolyProdDef_36, mvpolyPolyDef_18, iterateFrobenius_def, IsPolynomialRingsExistsPred102, map_prod]
  left
  refine Finset.prod_congr rfl fun x _ => ?_
  have hsub : ∀ a b : WittVector p (CoreArithmeticNs16 K (matrixLinearDef_134 r m)), (a - b).coeff 0 = a.coeff 0 - b.coeff 0 :=
    fun a b => map_sub WittVector.constantCoeff a b
  rw [hsub, WittVector.mul_coeff_zero, sub_pow_char_pow, mul_pow]
  simp [WittVector.map_coeff]

end Algebra

section Bounds
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m q : ℕ} {τ : CoreArithmeticNs2806 r → ℝ}

theorem witt_subspace_le_lem_1144 (hτ : ∀ l, 0 ≤ τ l) : 0 ≤ wittSubspaceDef_260 q r τ :=
  (hτ _).trans (le_max_left _ _)

theorem witt_subspace_le_lem_804 : τ CoreArithmeticNs2806.coreArithmeticDef_472 ≤ wittSubspaceDef_260 q r τ := le_max_left _ _

theorem witt_subspace_le_lem_994 : τ CoreArithmeticNs2806.mvpolyPolyDerivDef ≤ wittSubspaceDef_260 q r τ :=
  (le_max_left _ _).trans (le_max_right _ _)

theorem witt_subspace_le_lem_12 (hq : 1 ≤ q) :
    r * τ CoreArithmeticNs2806.beta + τ CoreArithmeticNs2806.matrix_linear_prop_of_matrix_lem ≤ q * wittSubspaceDef_260 q r τ := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have h : (r * τ CoreArithmeticNs2806.beta + τ CoreArithmeticNs2806.matrix_linear_prop_of_matrix_lem) / q ≤ wittSubspaceDef_260 q r τ :=
    (le_max_right _ _).trans (le_max_right _ _)
  rw [div_le_iff₀ hq'] at h
  linarith

theorem witt_prop_lem_54 (hW : WittSubspaceNs864) (hτ : ∀ l, 0 ≤ τ l) (θ : WittVector p K) :
    WittSubspaceDegreesNs4 p K r m τ (wittSubspaceDef_260 q r τ) (threeSiteGhzOrWittVar p (matrixLinearDef_134 r m) K CoreArithmeticNs2806.mvpolyPolyDerivDef -
      WittVector.map C θ * threeSiteGhzOrWittVar p (matrixLinearDef_134 r m) K CoreArithmeticNs2806.coreArithmeticDef_472) := by
  have h := (WittSubspaceDegreesNs4.threeSiteGhzOrWittVar (p := p) (K := K) (m := m) hW hτ CoreArithmeticNs2806.mvpolyPolyDerivDef).core_arithmetic_prop_lem_12 hW hτ (hτ _)
    (by simpa using hτ CoreArithmeticNs2806.coreArithmeticDef_472) ((WittSubspaceDegreesNs4.const hW hτ θ).mul hW hτ le_rfl (hτ _)
        (WittSubspaceDegreesNs4.threeSiteGhzOrWittVar hW hτ CoreArithmeticNs2806.coreArithmeticDef_472))
  refine h.mono (max_le witt_subspace_le_lem_994 ?_)
  simpa using witt_subspace_le_lem_804

theorem witt_subspace_prop_of_witt_lem_22 (hW : WittSubspaceNs864) (hτ : ∀ l, 0 ≤ τ l) (hq : 1 ≤ q)
    (g₀ : WittVector p K)
    (θ : Fin q → WittVector p K) (v : Fin q) :
    WittSubspaceDegreesNs4 p K r m τ (((q : ℝ) - 1) * wittSubspaceDef_260 q r τ) (wittWittDef p K r m g₀ θ v) := by
  have hχ := witt_subspace_le_lem_1144 (q := q) hτ
  have h := (WittSubspaceDegreesNs4.const (r := r) (m := m) hW hτ g₀).mul hW hτ le_rfl (by positivity)
    (WittSubspaceDegreesNs4.sum_prod_mem_of_mvpoly_poly_lem hW hτ hχ (Finset.univ.erase v) _ fun u _ => witt_prop_lem_54 hW hτ (θ u))
  rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin,
    Nat.cast_sub hq, Nat.cast_one, zero_add] at h
  exact h

theorem prod_prop_of_witt_lem (hW : WittSubspaceNs864) (hτ : ∀ l, 0 ≤ τ l) (g₀ : WittVector p K)
    (θ : Fin q → WittVector p K) :
    WittSubspaceDegreesNs4 p K r m τ (q * wittSubspaceDef_260 q r τ)
        (wittWittMvpolyDef_4 p K r m (C g₀ * ∏ u, (X 1 - C (θ u) * X 0))) := by
  have hχ := witt_subspace_le_lem_1144 (q := q) hτ
  have h := (WittSubspaceDegreesNs4.const (r := r) (m := m) hW hτ g₀).mul hW hτ le_rfl (by positivity)
    (WittSubspaceDegreesNs4.sum_prod_mem_of_mvpoly_poly_lem hW hτ hχ Finset.univ _ fun u _ => witt_prop_lem_54 hW hτ (θ u))
  rw [Finset.card_univ, Fintype.card_fin, zero_add] at h
  rw [witt_prod_eq_of_prime_lem]
  exact h

theorem witt_prop_lem_50 (hW : WittSubspaceNs864) (hτ : ∀ l, 0 ≤ τ l) (hq : 1 ≤ q) (c : WittVector p K) :
    WittSubspaceDegreesNs4 p K r m τ (q * wittSubspaceDef_260 q r τ)
      (WittVector.map C c * threeSiteGhzOrWittVar p (matrixLinearDef_134 r m) K CoreArithmeticNs2806.beta ^ r * threeSiteGhzOrWittVar p
          (matrixLinearDef_134 r m) K CoreArithmeticNs2806.matrix_linear_prop_of_matrix_lem) := by
  have hb : 0 ≤ (r : ℝ) * τ CoreArithmeticNs2806.beta := mul_nonneg (Nat.cast_nonneg _) (hτ _)
  have h := ((WittSubspaceDegreesNs4.const (r := r) (m := m) hW hτ c).mul hW hτ le_rfl hb
    ((WittSubspaceDegreesNs4.threeSiteGhzOrWittVar hW hτ CoreArithmeticNs2806.beta).pow hW hτ (hτ _) r)).mul hW hτ (by linarith) (hτ _)
      (WittSubspaceDegreesNs4.threeSiteGhzOrWittVar hW hτ CoreArithmeticNs2806.matrix_linear_prop_of_matrix_lem)
  exact h.mono (by linarith [witt_subspace_le_lem_12 (τ := τ) hq])

theorem witt_prop_lem_38 (hW : WittSubspaceNs864) (hτ : ∀ l, 0 ≤ τ l) (hq : 1 ≤ q) (K' : ℕ)
    (c : WittVector p K)
    (g₀ : WittVector p K) (θ : Fin q → WittVector p K) (s₀ n₀ M : WittVector p K) :
    WittSubspaceDegreesNs4 p K r m τ (q * wittSubspaceDef_260 q r τ)
      (WittVector.map C c * matrixLinearDef_780 p K r m (wittMvpolyPolyDef_60 p K r K' g₀ θ s₀ n₀ M) 0) := by
  have hχ : 0 ≤ (q : ℝ) * wittSubspaceDef_260 q r τ :=
      mul_nonneg (Nat.cast_nonneg _) (witt_subspace_le_lem_1144 hτ)
  have hb : 0 ≤ (r : ℝ) * τ CoreArithmeticNs2806.beta := mul_nonneg (Nat.cast_nonneg _) (hτ _)
  rw [witt_prod_eq_lem_2, ← map_pow]
  have h1 := (WittSubspaceDegreesNs4.const (r := r) (m := m) hW hτ (s₀ ^ r)).mul hW hτ le_rfl hχ
    (prod_prop_of_witt_lem hW hτ g₀ θ)
  have h2 := ((WittSubspaceDegreesNs4.threeSiteGhzOrWittVar (p := p) (K := K) (m := m) hW hτ CoreArithmeticNs2806.beta).pow hW hτ
      (hτ _) r).mul hW hτ
    hb (hτ _) (WittSubspaceDegreesNs4.threeSiteGhzOrWittVar hW hτ CoreArithmeticNs2806.matrix_linear_prop_of_matrix_lem)
  have h3 := h1.core_arithmetic_prop_lem_12 hW hτ (by linarith) (by linarith [hτ CoreArithmeticNs2806.matrix_linear_prop_of_matrix_lem]) h2
  have h4 := (WittSubspaceDegreesNs4.const (r := r) (m := m) hW hτ c).mul hW hτ le_rfl
      (le_max_of_le_left (by linarith)) h3
  refine h4.mono ?_
  rw [zero_add, zero_add]
  exact max_le le_rfl (witt_subspace_le_lem_12 hq)

end Bounds

section Root
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m q : ℕ} {τ : CoreArithmeticNs2806 r → ℝ}

theorem coeff_mem_of_witt_lem_30 (hW : WittSubspaceNs864) (hτ : ∀ l, 0 ≤ τ l) (hq : 1 ≤ q)
    {y w Y Z : WittVector p (CoreArithmeticNs16 K (matrixLinearDef_134 r m))} (θ : WittVector p K)
    (hy : WittSubspaceDegreesNs4 p K r m τ (((q : ℝ) - 1) * wittSubspaceDef_260 q r τ) y)
    (hw : WittSubspaceDegreesNs4 p K r m τ (m * (((q : ℝ) - 1) * wittSubspaceDef_260 q r τ)) w)
    (hY : WittSubspaceDegreesNs4 p K r m τ (q * wittSubspaceDef_260 q r τ) Y)
    (IsConvexMeasureExistsPred82 : WittSubspaceDegreesNs4 p K r m τ (q * wittSubspaceDef_260 q r τ) Z) :
    y.coeff 0 ^ (m + 1) ∈ IsSubmoduleAbsLePred p (matrixLinearDef_134 r m) K τ
        ((m + 1) * (((q : ℝ) - 1) * wittSubspaceDef_260 q r τ) / p ^ m) ∧
    WittSubspaceDegreesNs4 p K r m τ (((m + 1) * ((q : ℝ) - 1) + 1) * wittSubspaceDef_260 q r τ)
      (WittVector.teichmuller p (y.coeff 0 ^ (m + 1)) * threeSiteGhzOrWittVar p (matrixLinearDef_134 r m) K CoreArithmeticNs2806.coreArithmeticDef_472) ∧
    WittSubspaceDegreesNs4 p K r m τ (((m + 1) * ((q : ℝ) - 1) + 1) * wittSubspaceDef_260 q r τ)
      (WittVector.map C θ * (WittVector.teichmuller p (y.coeff 0 ^ (m + 1)) * threeSiteGhzOrWittVar p
          (matrixLinearDef_134 r m) K CoreArithmeticNs2806.coreArithmeticDef_472) +
        Y * w) ∧
    WittSubspaceDegreesNs4 p K r m τ (((m + 1) * ((q : ℝ) - 1) + 1) * wittSubspaceDef_260 q r τ) (Z * w) := by
  have hχ : 0 ≤ wittSubspaceDef_260 q r τ := witt_subspace_le_lem_1144 hτ
  have polynomial_rings_eq_lem_774 : (0 : ℝ) ≤ (q : ℝ) - 1 := by
    have : (1 : ℝ) ≤ q := by exact_mod_cast hq
    linarith
  have h0 : 0 ≤ ((q : ℝ) - 1) * wittSubspaceDef_260 q r τ := mul_nonneg polynomial_rings_eq_lem_774 hχ
  have h1 : 0 ≤ (m + 1 : ℝ) * (((q : ℝ) - 1) * wittSubspaceDef_260 q r τ) := mul_nonneg (by positivity) h0
  have h2 : 0 ≤ (m : ℝ) * (((q : ℝ) - 1) * wittSubspaceDef_260 q r τ) := mul_nonneg (by positivity) h0
  have h3 : 0 ≤ (q : ℝ) * wittSubspaceDef_260 q r τ := mul_nonneg (Nat.cast_nonneg _) hχ
  have hΛ : 0 ≤ ((m + 1) * ((q : ℝ) - 1) + 1) * wittSubspaceDef_260 q r τ :=
    mul_nonneg (by nlinarith) hχ
  have hc : y.coeff 0 ^ (m + 1) ∈ IsSubmoduleAbsLePred p (matrixLinearDef_134 r m) K τ
      ((m + 1) * (((q : ℝ) - 1) * wittSubspaceDef_260 q r τ) / p ^ m) := by
    have := abs_mem_lem_232 hy.coeff_eq_of_mvpoly_poly_lem_16 (m + 1)
    rw [mul_div_assoc]
    push_cast at this
    exact this
  have hL := (WittSubspaceDegreesNs4.witt_teichmuller_prop_lem_4 hW hτ h1 hc).mul hW hτ h1 (hτ _) (WittSubspaceDegreesNs4.threeSiteGhzOrWittVar hW hτ CoreArithmeticNs2806.coreArithmeticDef_472)
  have hL' : WittSubspaceDegreesNs4 p K r m τ (((m + 1) * ((q : ℝ) - 1) + 1) * wittSubspaceDef_260 q r τ)
      (WittVector.teichmuller p (y.coeff 0 ^ (m + 1)) * threeSiteGhzOrWittVar p (matrixLinearDef_134 r m) K CoreArithmeticNs2806.coreArithmeticDef_472) :=
    hL.mono (by nlinarith [witt_subspace_le_lem_804 (q := q) (τ := τ)])
  have h_step_hyp_40744 := hY.mul hW hτ h3 h2 hw
  have h_eq_hyp_1896 := IsConvexMeasureExistsPred82.mul hW hτ h3 h2 hw
  have h_mem_hyp_1158 := (WittSubspaceDegreesNs4.const (r := r) (m := m) hW hτ θ).mul hW hτ le_rfl hΛ hL'
  refine ⟨hc, hL', ?_, h_eq_hyp_1896.mono (le_of_eq (by ring))⟩
  refine (h_mem_hyp_1158.add hW hτ (by linarith) (by linarith) h_step_hyp_40744).mono ?_
  rw [zero_add]
  exact max_le le_rfl (le_of_eq (by ring))

theorem witt_subspace_prop_of_witt_lem_2 (hW : WittSubspaceNs864) (h_step_hyp_12208 : MatrixLinearNs1148) (hτ : ∀ l, 0 ≤ τ l) (hq : 1 ≤ q)
    {y w Y Z : WittVector p (CoreArithmeticNs16 K (matrixLinearDef_134 r m))} (θ : WittVector p K)
    (hy : WittSubspaceDegreesNs4 p K r m τ (((q : ℝ) - 1) * wittSubspaceDef_260 q r τ) y)
    (hw : WittSubspaceDegreesNs4 p K r m τ (m * (((q : ℝ) - 1) * wittSubspaceDef_260 q r τ)) w)
    (hY : WittSubspaceDegreesNs4 p K r m τ (q * wittSubspaceDef_260 q r τ) Y)
    (IsConvexMeasureExistsPred82 : WittSubspaceDegreesNs4 p K r m τ (q * wittSubspaceDef_260 q r τ) Z)
    (P : CoreArithmeticNs16 K (primeDef_54 2 (m + 1))) (N₀ D : ℕ) (hP : P ∈ IsSubmoduleAbsLePred p _ K 1 ((N₀ : ℝ) / p ^ m))
    (hN : N₀ ≤ p ^ m * D) :
    (y.coeff 0 ^ (m + 1)) ^ (p ^ m * D - N₀) *
        primeDef_86 p K m P
          ![WittVector.teichmuller p (y.coeff 0 ^ (m + 1)) * threeSiteGhzOrWittVar p (matrixLinearDef_134 r m) K CoreArithmeticNs2806.coreArithmeticDef_472,
            WittVector.map C θ * (WittVector.teichmuller p (y.coeff 0 ^ (m + 1)) * threeSiteGhzOrWittVar p
                (matrixLinearDef_134 r m) K CoreArithmeticNs2806.coreArithmeticDef_472) +
              Y * w]
          ![0, Z * w] ∈
      IsSubmoduleAbsLePred p (matrixLinearDef_134 r m) K τ ((((q : ℝ) - 1) * ((m + 1) * D) + D) * wittSubspaceDef_260 q r τ) := by
  obtain ⟨hc, hL, hx1, h_eq_hyp_1896⟩ := coeff_mem_of_witt_lem_30 hW hτ hq θ hy hw hY IsConvexMeasureExistsPred82
  have hχ : 0 ≤ wittSubspaceDef_260 q r τ := witt_subspace_le_lem_1144 hτ
  have polynomial_rings_eq_lem_774 : (0 : ℝ) ≤ (q : ℝ) - 1 := by
    have : (1 : ℝ) ≤ q := by exact_mod_cast hq
    linarith
  have hΛ : 0 ≤ ((m + 1) * ((q : ℝ) - 1) + 1) * wittSubspaceDef_260 q r τ := mul_nonneg (by nlinarith) hχ
  have polynomial_rings_le_of_mvpoly_poly_lem_152 := h_step_hyp_12208 p K (matrixLinearDef_134 r m) m τ P
    ![WittVector.teichmuller p (y.coeff 0 ^ (m + 1)) * threeSiteGhzOrWittVar p (matrixLinearDef_134 r m) K CoreArithmeticNs2806.coreArithmeticDef_472,
      WittVector.map C θ * (WittVector.teichmuller p (y.coeff 0 ^ (m + 1)) * threeSiteGhzOrWittVar p
          (matrixLinearDef_134 r m) K CoreArithmeticNs2806.coreArithmeticDef_472) +
        Y * w] ![0, Z * w] _ _ hΛ hτ ?_ hP
  · refine witt_subspace_mem_lem_394 (witt_subspace_mem_lem_190 (abs_mem_lem_232 hc (p ^ m * D - N₀)) polynomial_rings_le_of_mvpoly_poly_lem_152) ?_
    have hp0 : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
    have key : (N₀ : ℝ) ≤ (p : ℝ) ^ m * D := by exact_mod_cast hN
    rw [Nat.cast_sub hN, ← sub_nonneg]
    push_cast
    have : (((q : ℝ) - 1) * ((m + 1) * D) + D) * wittSubspaceDef_260 q r τ -
        (((p : ℝ) ^ m * D - N₀) * ((m + 1) * (((q : ℝ) - 1) * wittSubspaceDef_260 q r τ) / p ^ m) +
          ((m + 1) * ((q : ℝ) - 1) + 1) * wittSubspaceDef_260 q r τ * (N₀ / p ^ m)) =
        wittSubspaceDef_260 q r τ * ((p : ℝ) ^ m * D - N₀) / p ^ m := by
      field_simp
      ring
    rw [this]
    exact div_nonneg (mul_nonneg hχ (sub_nonneg.2 key)) hp0.le
  · intro i j hj
    fin_cases i
    · refine ⟨hL j hj, ?_⟩
      simp
    · exact ⟨hx1 j hj, h_eq_hyp_1896 j hj⟩

end Root

end WittSubspaceDegreesNs12
end Arithmetic2.AllDegreesForm.PolynomialRingsNs232.WittSubspaceNs1056
