module

public import Proofs.CoreArithmetic.CoreArithmeticUnitPart34
import Proofs.MatrixLinear.CoreArithmeticNs1198ExtendMatrixLinear914
import Proofs.CoreArithmetic.CoreArithmeticNs1198Rep

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370
open CoreArithmeticNs3666 CoreArithmeticNs176

variable (p : ℕ) [Fact p.Prime]
abbrev ArtinGaloisStruct14 := ℕ →₀ ZMod p
abbrev PolynomialRingsNs232 := Module.Dual (ZMod p) (ArtinGaloisStruct14 p)
def e (n : ℕ) : ArtinGaloisStruct14 p := Finsupp.single n 1
def IsZmodEventuallyPred (n : ℕ) : PolynomialRingsNs232 p := Finsupp.lapply n
theorem matrix_linear_eventually_of_zmod_lem_2 {g h : ArtinGaloisStruct14 p ≃ₗ[ZMod p] ArtinGaloisStruct14 p} (hg : ∀ᶠ n in atTop, g (e p n) = e p n)
    (hh : ∀ᶠ n in atTop, h (e p n) = e p n) : ∀ᶠ n in atTop, (g * h) (e p n) = e p n := by
  filter_upwards [hg, hh] with n h₁ h₂
  simp [LinearEquiv.mul_apply, h₁, h₂]
theorem matrix_linear_eventually_of_zmod_lem_4 {g : ArtinGaloisStruct14 p ≃ₗ[ZMod p] ArtinGaloisStruct14 p} (hg : ∀ᶠ n in atTop, g (e p n) = e p n) :
    ∀ᶠ n in atTop, (g⁻¹) (e p n) = e p n := by
  filter_upwards [hg] with n h₁
  exact g.symm_apply_eq.2 h₁.symm
def MatrixLinearNs2728 : Subgroup (ArtinGaloisStruct14 p ≃ₗ[ZMod p] ArtinGaloisStruct14 p) where
  carrier := {g | ∀ᶠ n in atTop, g (e p n) = e p n}
  mul_mem' := matrix_linear_eventually_of_zmod_lem_2 p
  one_mem' := Eventually.of_forall fun _ => rfl
  inv_mem' := matrix_linear_eventually_of_zmod_lem_4 p
def MatrixLinearNs2146 (φ : PolynomialRingsNs232 p) : Prop := φ ≠ 0 ∧ ∀ᶠ n in atTop, φ (e p n) = 0
variable {p}
abbrev IsAbsZmodEqPred2 (g : MatrixLinearNs2728 p) (φ : PolynomialRingsNs232 p) : PolynomialRingsNs232 p := φ ∘ₗ g.1.symm.toLinearMap
def absZmodDef_34 : OnePoint (ZMod p) → ArtinGaloisStruct14 p
  | OnePoint.infty => e p 1
  | (s : ZMod p) => e p 0 + s • e p 1
def absZmodDef_42 : OnePoint (ZMod p) → PolynomialRingsNs232 p
  | OnePoint.infty => IsZmodEventuallyPred p 0
  | (s : ZMod p) => s • IsZmodEventuallyPred p 0 - IsZmodEventuallyPred p 1

private theorem matrix_linear_eq_of_zmod_lem_64 {M : Type*} [AddCommGroup M] [Module (ZMod p) M] {f g : ArtinGaloisStruct14 p →ₗ[ZMod p] M}
    (h : ∀ n, f (e p n) = g (e p n)) : f = g :=
  Finsupp.lhom_ext' fun n => LinearMap.ext_ring (h n)

private theorem MatrixLinearNs2728.matrix_linear_eq_of_zmod_lem_64 {g h : MatrixLinearNs2728 p} (H : ∀ n, g.1 (e p n) = h.1 (e p n)) : g = h :=
  Subtype.ext (LinearEquiv.toLinearMap_injective (PlacedTensorLiouville.MatrixLinearNs370.matrix_linear_eq_of_zmod_lem_64 H))

private theorem zmod_eq_lem_512 (n : ℕ) (v : ArtinGaloisStruct14 p) : IsZmodEventuallyPred p n v = v n := rfl

private theorem matrix_linear_iff_lem_628 (g : MatrixLinearNs2728 p) (φ : PolynomialRingsNs232 p) (v : ArtinGaloisStruct14 p) : IsAbsZmodEqPred2 g φ v = φ (g.1.symm v) := rfl

private theorem matrix_linear_iff_lem_446 {g : MatrixLinearNs2728 p} {φ ψ : PolynomialRingsNs232 p} : IsAbsZmodEqPred2 g φ = ψ ↔ ∀ v, ψ (g.1 v) = φ v := by
  constructor
  · rintro rfl v
    rw [matrix_linear_iff_lem_628, LinearEquiv.symm_apply_apply]
  · intro h
    refine LinearMap.ext fun v => ?_
    rw [matrix_linear_iff_lem_628, ← h, LinearEquiv.apply_symm_apply]

private theorem matrix_linear_eq_lem_13720 {g : MatrixLinearNs2728 p} {φ ψ : PolynomialRingsNs232 p} (h : ∀ n, ψ (g.1 (e p n)) = φ (e p n)) :
    IsAbsZmodEqPred2 g φ = ψ :=
  matrix_linear_iff_lem_446.2 (LinearMap.congr_fun (matrix_linear_eq_of_zmod_lem_64 (f := ψ ∘ₗ g.1.toLinearMap) (g := φ) h))

private theorem matrix_linear_eventually_lem_46 (g h : MatrixLinearNs2728 p) (φ : PolynomialRingsNs232 p) : IsAbsZmodEqPred2 (g * h) φ = IsAbsZmodEqPred2 g (IsAbsZmodEqPred2 h φ) := rfl

private theorem matrix_linear_eventually_lem_168 (v : ArtinGaloisStruct14 p) : ∀ᶠ n in atTop, v n = 0 := by
  obtain ⟨N, hN⟩ := v.support.bddAbove
  filter_upwards [eventually_gt_atTop N] with n hn
  exact Finsupp.notMem_support_iff.1 fun h => (hN h).not_gt hn

theorem matrix_linear_ne_zero_lem (n : ℕ) : e p n ≠ 0 := Finsupp.single_ne_zero.2 one_ne_zero
@[simp] theorem matrix_linear_eq_lem_896 (i j : ℕ) : IsZmodEventuallyPred p i (e p j) = if i = j then 1 else 0 := by
  simp [IsZmodEventuallyPred, e, Finsupp.single_apply, eq_comm]
theorem convex_measure_eq_lem_5268 (n : ℕ) : MatrixLinearNs2146 p (IsZmodEventuallyPred p n) := by
  refine ⟨fun h => by simpa using LinearMap.congr_fun h (e p n), ?_⟩
  filter_upwards [eventually_gt_atTop n] with m hm
  simp [hm.ne]
theorem MatrixLinearNs2146.IsAbsZmodEqPred2 {φ : PolynomialRingsNs232 p} (h : MatrixLinearNs2146 p φ) (g : MatrixLinearNs2728 p) : MatrixLinearNs2146 p (IsAbsZmodEqPred2 g φ) := by
  refine ⟨fun h₀ => h.1 (LinearMap.ext fun v => (matrix_linear_iff_lem_446.1 h₀ v).symm), ?_⟩
  filter_upwards [h.2, matrix_linear_eventually_of_zmod_lem_4 p g.2] with n h₁ h₂
  rw [matrix_linear_iff_lem_628, show g.1.symm (e p n) = e p n from h₂, h₁]
theorem MatrixLinearNs2146.smul {φ : PolynomialRingsNs232 p} (h : MatrixLinearNs2146 p φ) {c : ZMod p} (hc : c ≠ 0) : MatrixLinearNs2146 p (c • φ) := by
  refine ⟨smul_ne_zero hc h.1, ?_⟩
  filter_upwards [h.2] with n hn
  rw [LinearMap.smul_apply, hn, _root_.smul_zero]

private def zmodDef_130 : (Fin 2 → ZMod p) →ₗ[ZMod p] ArtinGaloisStruct14 p :=
  (LinearMap.proj 1).smulRight (e p 0) + (LinearMap.proj 0).smulRight (e p 1)
private def zmodDef_360 : ArtinGaloisStruct14 p →ₗ[ZMod p] (Fin 2 → ZMod p) := LinearMap.pi ![IsZmodEventuallyPred p 1, IsZmodEventuallyPred p 0]

private theorem zmod_eq_lem_948 (x : Fin 2 → ZMod p) : zmodDef_130 x = x 1 • e p 0 + x 0 • e p 1 := rfl

private theorem matrix_linear_eq_zero_of_zmod_lem_10 (x : Fin 2 → ZMod p) : zmodDef_360 (zmodDef_130 x) = x := by
  ext i
  fin_cases i <;> simp [zmodDef_360, zmod_eq_lem_948]

private theorem zmod_eq_zero_lem_10 {n : ℕ} (hn : 2 ≤ n) : zmodDef_360 (e p n) = 0 := by
  ext i
  fin_cases i <;> simp [zmodDef_360] <;> omega

private theorem matrix_linear_ne_zero_of_zmod_lem_12 {n : ℕ} (hn : 2 ≤ n) (x : Fin 2 → ZMod p) : IsZmodEventuallyPred p n (zmodDef_130 x) = 0 := by
  have h₀ : n ≠ 0 := by omega
  have h₁ : n ≠ 1 := by omega
  simp [zmod_eq_lem_948, h₀, h₁]

private theorem convex_measure_lt_lem_260 (s : OnePoint (ZMod p)) : absZmodDef_34 s = zmodDef_130 (CoreArithmeticNs1198.rep s) := by
  induction s using OnePoint.rec
  · change e p 1 = _
    simp [zmod_eq_lem_948]
  · rename_i s
    change e p 0 + s • e p 1 = _
    simp [zmod_eq_lem_948]

private theorem matrix_linear_eq_of_zmod_lem_166 (s : OnePoint (ZMod p)) (v : ArtinGaloisStruct14 p) :
    absZmodDef_42 s v = CoreArithmeticNs1198.finrankSubmoduleMatrixDef (CoreArithmeticNs1198.rep s) (zmodDef_360 v) := by
  induction s using OnePoint.rec
  · change IsZmodEventuallyPred p 0 v = _
    simp [zmodDef_360, CoreArithmeticNs1198.finrankSubmoduleMatrixDef]
  · rename_i s
    change (s • IsZmodEventuallyPred p 0 - IsZmodEventuallyPred p 1) v = _
    simp [zmodDef_360, CoreArithmeticNs1198.finrankSubmoduleMatrixDef]

private theorem zmod_iff_lem_42 {s t : OnePoint (ZMod p)} : absZmodDef_42 s (absZmodDef_34 t) = 0 ↔ s = t := by
  rw [matrix_linear_eq_of_zmod_lem_166, convex_measure_lt_lem_260, matrix_linear_eq_zero_of_zmod_lem_10, CoreArithmeticNs1198.core_arithmetic_iff_lem_318]

private theorem zmod_exists_lem_6 (s : OnePoint (ZMod p)) : ∃ t, t ≠ s := by
  induction s using OnePoint.rec
  · exact ⟨_, OnePoint.coe_ne_infty 0⟩
  · exact ⟨_, OnePoint.infty_ne_coe _⟩

theorem matrix_linear_ne_zero_of_zmod_lem_20 (s : OnePoint (ZMod p)) : absZmodDef_34 s ≠ 0 := by
  obtain ⟨t, ht⟩ := zmod_exists_lem_6 s
  exact fun h => ht (zmod_iff_lem_42.1 (by rw [h, map_zero]))
theorem matrix_linear_eq_of_zmod_lem_28 (s : OnePoint (ZMod p)) : MatrixLinearNs2146 p (absZmodDef_42 s) := by
  obtain ⟨t, ht⟩ := zmod_exists_lem_6 s
  refine ⟨fun h => ht (zmod_iff_lem_42.1 (by rw [h, LinearMap.zero_apply])).symm, ?_⟩
  filter_upwards [eventually_ge_atTop 2] with n hn
  simp [matrix_linear_eq_of_zmod_lem_166, zmod_eq_zero_lem_10 hn, CoreArithmeticNs1198.finrankSubmoduleMatrixDef]
theorem matrix_linear_iff_of_zmod_lem_2 {s t : OnePoint (ZMod p)} : absZmodDef_42 s (absZmodDef_34 t) = 0 ↔ s = t := zmod_iff_lem_42
theorem MatrixLinearNs2728.matrix_linear_eventually_lem_62 (g : MatrixLinearNs2728 p) : ∀ᶠ n in atTop, IsAbsZmodEqPred2 g (IsZmodEventuallyPred p n) = IsZmodEventuallyPred p n := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 g.2
  have hsupp : ∀ᶠ n in atTop, ∀ i ∈ Finset.range N, g.1 (e p i) n = 0 :=
    (Finset.eventually_all _).2 fun i _ => matrix_linear_eventually_lem_168 _
  filter_upwards [hsupp, eventually_ge_atTop N] with n hn h_le_hyp_12796
  refine matrix_linear_eq_lem_13720 fun i => ?_
  rcases lt_or_ge i N with hi | hi
  · rw [zmod_eq_lem_512, hn i (Finset.mem_range.2 hi), matrix_linear_eq_lem_896, ite_eq_right (by omega)]
  · rw [hN i hi]

private theorem MatrixLinearNs2728.matrix_linear_eq_zero_lem_532 {n : ℕ} (v w : Fin n → ArtinGaloisStruct14 p) (φ ψ : Fin n → PolynomialRingsNs232 p)
    (hφ : ∀ i, MatrixLinearNs2146 p (φ i)) (hψ : ∀ i, MatrixLinearNs2146 p (ψ i))
    (h_step_hyp_6570 : ∀ i j, φ i (v j) = if i = j then 1 else 0) (h_step_hyp_44190 : ∀ i j, ψ i (w j) = if i = j then 1 else 0)
    (hφw : ∀ i j, φ i (w j) = 0) (h_step_hyp_34334 : ∀ i j, ψ i (v j) = 0) :
    ∃ g : MatrixLinearNs2728 p, ∀ i, g.1 (v i) = w i ∧ PlacedTensorLiouville.MatrixLinearNs370.IsAbsZmodEqPred2 g (φ i) = ψ i := by
  obtain ⟨g, h₁, h₂, h₃⟩ := CoreArithmeticNs1198.matrix_linear_eq_zero_lem_532 v w φ ψ h_step_hyp_6570 h_step_hyp_44190 hφw h_step_hyp_34334
  refine ⟨⟨g, ?_⟩, fun i => ⟨h₁ i, LinearMap.ext (h₂ i)⟩⟩
  have := (eventually_all.2 fun i => (hφ i).2).and (eventually_all.2 fun i => (hψ i).2)
  exact this.mono fun m hm => h₃ _ hm.1 hm.2

theorem MatrixLinearNs2728.zmod_eq_of_lin_indep_lem_2 {n : ℕ} (v : Fin n → ArtinGaloisStruct14 p) (φ : Fin n → PolynomialRingsNs232 p) (hφ : ∀ i, MatrixLinearNs2146 p (φ i))
    (h : ∀ i j, φ i (v j) = if i = j then 1 else 0) :
    ∃ g : MatrixLinearNs2728 p, ∀ i : Fin n, g.1 (e p i) = v i ∧ IsAbsZmodEqPred2 g (IsZmodEventuallyPred p i) = φ i := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (((eventually_all.2 fun i => (hφ i).2).and
    (eventually_all.2 fun i => matrix_linear_eventually_lem_168 (v i))).and (eventually_ge_atTop n))
  have hnN : n ≤ N := (hN N le_rfl).2
  have h_norm_le_hyp_172 : ∀ i j : Fin n, IsZmodEventuallyPred p (N + i) (e p (N + j)) = if i = j then 1 else 0 := fun i j => by
    simp [Fin.ext_iff]
  obtain ⟨g₁, hg₁⟩ := MatrixLinearNs2728.matrix_linear_eq_zero_lem_532 (fun i : Fin n => e p i) (fun i => e p (N + i))
    (fun i => IsZmodEventuallyPred p i) (fun i => IsZmodEventuallyPred p (N + i)) (fun i => convex_measure_eq_lem_5268 _) (fun i => convex_measure_eq_lem_5268 _)
    (fun i j => by simp [Fin.ext_iff]) h_norm_le_hyp_172
    (fun i j => by rw [matrix_linear_eq_lem_896, ite_eq_right (by omega)]) (fun i j => by rw [matrix_linear_eq_lem_896, ite_eq_right (by omega)])
  obtain ⟨g₂, hg₂⟩ := MatrixLinearNs2728.matrix_linear_eq_zero_lem_532 (fun i : Fin n => e p (N + i)) v (fun i => IsZmodEventuallyPred p (N + i)) φ
    (fun i => convex_measure_eq_lem_5268 _) hφ h_norm_le_hyp_172 h (fun i j => (hN _ (Nat.le_add_right N i)).1.2 j)
    (fun i j => (hN _ (Nat.le_add_right N j)).1.1 i)
  refine ⟨g₂ * g₁, fun i => ⟨?_, ?_⟩⟩
  · exact (congrArg g₂.1 (hg₁ i).1).trans (hg₂ i).1
  · rw [matrix_linear_eventually_lem_46, (hg₁ i).2, (hg₂ i).2]

private theorem tendsto_eq_lem_608 (φ : PolynomialRingsNs232 p) (N : ℕ) : ∃ ψ : PolynomialRingsNs232 p, (∀ᶠ n in atTop, ψ (e p n) = 0) ∧
    ∀ v : ArtinGaloisStruct14 p, (∀ n ≥ N, v n = 0) → ψ v = φ v := by
  refine ⟨Finsupp.linearCombination (ZMod p) fun n => if n < N then φ (e p n) else 0, ?_, fun v core_arithmetic_eq_lem_15176 => ?_⟩
  · filter_upwards [eventually_ge_atTop N] with n hn
    simp [e, hn.not_gt]
  · have hφ : φ = Finsupp.linearCombination (ZMod p) fun n => φ (e p n) := matrix_linear_eq_of_zmod_lem_64 fun n => by simp [e]
    rw [hφ, Finsupp.linearCombination_apply, Finsupp.linearCombination_apply]
    refine Finsupp.sum_congr fun n hn => ?_
    rw [ite_eq_left (lt_of_not_ge fun h => Finsupp.mem_support_iff.1 hn (core_arithmetic_eq_lem_15176 n h)), ← hφ]

theorem matrix_linear_eq_of_lin_indep_zmod_lem_18 {n : ℕ} (v : Fin n → ArtinGaloisStruct14 p) (core_arithmetic_eq_lem_15176 : LinearIndependent (ZMod p) v) :
    ∃ φ : Fin n → PolynomialRingsNs232 p, (∀ i, MatrixLinearNs2146 p (φ i)) ∧ ∀ i j, φ i (v j) = if i = j then 1 else 0 := by
  obtain ⟨φ, hφ⟩ := CoreArithmeticNs1198.mvpoly_poly_exists_lem_122 v core_arithmetic_eq_lem_15176
  obtain ⟨N, hN⟩ := eventually_atTop.1 (eventually_all.2 fun i => matrix_linear_eventually_lem_168 (v i))
  choose ψ hfin hψ using fun i => tendsto_eq_lem_608 (φ i) N
  have h_sum_hyp_218 : ∀ i j, ψ i (v j) = if i = j then 1 else 0 := fun i j =>
    (hψ i (v j) fun m hm => hN m hm j).trans (hφ i j)
  exact ⟨ψ, fun i => ⟨fun h => by simpa [h] using h_sum_hyp_218 i i, hfin i⟩, h_sum_hyp_218⟩
theorem matrix_linear_eq_of_lin_indep_zmod_lem_10 {n : ℕ} (φ : Fin n → PolynomialRingsNs232 p) (hφ : LinearIndependent (ZMod p) φ) :
    ∃ v : Fin n → ArtinGaloisStruct14 p, ∀ i j, φ i (v j) = if i = j then 1 else 0 := CoreArithmeticNs1198.matrix_linear_eq_of_lin_indep_lem_22 φ hφ
theorem MatrixLinearNs2728.zmod_ne_zero_of_matrix_lem {s t u s' t' u' : OnePoint (ZMod p)} (h₁ : s ≠ t) (h₂ : s ≠ u) (h₃ : t ≠ u)
    (h₁' : s' ≠ t') (h₂' : s' ≠ u') (h₃' : t' ≠ u') :
    ∃ (g : MatrixLinearNs2728 p) (γ : Matrix.GeneralLinearGroup (Fin 2) (ZMod p)) (π : Equiv.Perm (OnePoint (ZMod p))),
      π s = s' ∧ π t = t' ∧ π u = u' ∧ (∀ c, π c = γ • c) ∧
      (∀ n ≥ 2, g.1 (e p n) = e p n ∧ IsAbsZmodEqPred2 g (IsZmodEventuallyPred p n) = IsZmodEventuallyPred p n) ∧
      ∀ c, (∃ r : ZMod p, r ≠ 0 ∧ g.1 (absZmodDef_34 c) = r • absZmodDef_34 (π c)) ∧
        ∃ r : ZMod p, r ≠ 0 ∧ IsAbsZmodEqPred2 g (absZmodDef_42 c) = r • absZmodDef_42 (π c) := by
  obtain ⟨γ, hs, ht, hu⟩ := CoreArithmeticNs1198.core_arithmetic_eq_lem_13988 h₁ h₂ h₃ h₁' h₂' h₃'
  obtain ⟨ρ, hρ⟩ := CoreArithmeticNs1198.matrix_linear_eq_lem_7872 (matrix_linear_eq_zero_of_zmod_lem_10 (p := p))
  let A := Matrix.GeneralLinearGroup.toLin γ |>.toLinearEquiv
  have hA : ∀ v, ρ A v = v + zmodDef_130 (γ.val.mulVec (zmodDef_360 v) - zmodDef_360 v) := hρ A
  have hfix : ∀ n ≥ 2, ρ A (e p n) = e p n := fun n hn => by simp [hA, zmod_eq_zero_lem_10 hn]
  have hpr : ∀ v, zmodDef_360 (ρ A v) = γ.val.mulVec (zmodDef_360 v) := fun v => by
    rw [hA, map_add, matrix_linear_eq_zero_of_zmod_lem_10, add_sub_cancel]
  refine ⟨⟨ρ A, (eventually_ge_atTop 2).mono hfix⟩, γ, MulAction.toPerm γ, hs, ht, hu, fun c => rfl,
    fun n hn => ⟨hfix n hn, matrix_linear_iff_lem_446.2 fun v => ?_⟩, fun c => ?_⟩
  · change IsZmodEventuallyPred p n (ρ A v) = _
    rw [hA, map_add, matrix_linear_ne_zero_of_zmod_lem_12 hn, add_zero]
  obtain ⟨r, hr, hγ⟩ := CoreArithmeticNs1198.core_arithmetic_ne_zero_lem_574 γ c
  have diff_det_eq_of_matrix_lem_6 : γ.val.det ≠ 0 := γ.det_ne_zero
  refine ⟨⟨r, hr, ?_⟩, r / γ.val.det, div_ne_zero hr diff_det_eq_of_matrix_lem_6, matrix_linear_iff_lem_446.2 fun v => ?_⟩
  · change ρ A (absZmodDef_34 c) = r • absZmodDef_34 (γ • c)
    rw [hA, convex_measure_lt_lem_260, convex_measure_lt_lem_260, matrix_linear_eq_zero_of_zmod_lem_10, map_sub, add_sub_cancel, hγ, _root_.map_smul]
  · change (r / γ.val.det) * absZmodDef_42 (γ • c) (ρ A v) = _
    have := CoreArithmeticNs1198.det_eq_of_matrix_lem_34 γ.val (CoreArithmeticNs1198.rep c) (zmodDef_360 v)
    rw [hγ, CoreArithmeticNs1198.matrix_det_eq_lem_24] at this
    rw [matrix_linear_eq_of_zmod_lem_166, matrix_linear_eq_of_zmod_lem_166, hpr, div_mul_eq_mul_div, this, mul_div_cancel_left₀ _ diff_det_eq_of_matrix_lem_6]

theorem matrix_linear_prop_lem_2192 (σ : Equiv.Perm ℕ) (h : ∀ᶠ n in atTop, σ n = n) :
    Finsupp.domLCongr (M := ZMod p) (R := ZMod p) σ ∈ MatrixLinearNs2728 p := by
  filter_upwards [h] with n hn
  simp [e, hn]
def IsMatrixLinearEventuallyPred18 (σ : Equiv.Perm ℕ) (h : ∀ᶠ n in atTop, σ n = n) : MatrixLinearNs2728 p := ⟨_, matrix_linear_prop_lem_2192 σ h⟩
theorem prime_eventually_lem_8 (i j : ℕ) : ∀ᶠ n in atTop, Equiv.swap i j n = n := by
  filter_upwards [eventually_gt_atTop i, eventually_gt_atTop j] with n hi hj
  exact Equiv.swap_apply_of_ne_of_ne hi.ne' hj.ne'
def primeDef_232 (p : ℕ) [Fact p.Prime] (i j : ℕ) : MatrixLinearNs2728 p := IsMatrixLinearEventuallyPred18 (Equiv.swap i j) (prime_eventually_lem_8 i j)
@[simp] theorem matrix_linear_eq_lem_7648 (σ h n) : (IsMatrixLinearEventuallyPred18 (p := p) σ h).1 (e p n) = e p (σ n) := by
  simp [IsMatrixLinearEventuallyPred18, e]
@[simp] theorem zmod_eq_lem_754 (σ h n) : IsAbsZmodEqPred2 (IsMatrixLinearEventuallyPred18 (p := p) σ h) (IsZmodEventuallyPred p n) = IsZmodEventuallyPred p (σ n) :=
  matrix_linear_eq_lem_13720 fun m => by simp

def zmodDef_72 (ι : ℕ ↪ ℕ) : ArtinGaloisStruct14 p →ₗ[ZMod p] ArtinGaloisStruct14 p := Finsupp.lmapDomain _ _ ι
def matrixLinearDef_1534 (ι : ℕ ↪ ℕ) (φ : PolynomialRingsNs232 p) : PolynomialRingsNs232 p := φ ∘ₗ Finsupp.lcomapDomain ι ι.injective
def matrixLinearDef_636 : ℕ ↪ ℕ := ⟨Nat.succ, Nat.succ_injective⟩
@[simp] theorem zmod_eq_lem_886 (n : ℕ) : matrixLinearDef_636 n = n + 1 := rfl
private def zmodDef_328 (ι : ℕ ↪ ℕ) : ArtinGaloisStruct14 p →ₗ[ZMod p] ArtinGaloisStruct14 p := Finsupp.lcomapDomain ι ι.injective

private theorem matrix_linear_eq_lem_3668 (ι : ℕ ↪ ℕ) (v : ArtinGaloisStruct14 p) (n : ℕ) : zmodDef_328 ι v n = v (ι n) := rfl

private theorem matrix_linear_eq_zero_lem_8 (ι : ℕ ↪ ℕ) (v : ArtinGaloisStruct14 p) : zmodDef_328 ι (zmodDef_72 ι v) = v :=
  Finsupp.ext fun n => Finsupp.mapDomain_apply_of_injective ι.injective v n

private theorem matrix_linear_eq_zero_lem_804 (ι : ℕ ↪ ℕ) {n : ℕ} (h : n ∉ Set.range ι) : zmodDef_328 ι (e p n) = 0 :=
  Finsupp.ext fun m => Finsupp.single_eq_of_ne fun hm => h ⟨m, hm⟩

private theorem matrix_linear_eq_zero_lem_826 (ι : ℕ ↪ ℕ) (φ : PolynomialRingsNs232 p) (v : ArtinGaloisStruct14 p) : matrixLinearDef_1534 ι φ v = φ (zmodDef_328 ι v) := rfl

private theorem matrix_linear_eq_zero_lem_56 (ι : ℕ ↪ ℕ) (φ : PolynomialRingsNs232 p) {n : ℕ} (h : n ∉ Set.range ι) : matrixLinearDef_1534 ι φ (e p n) = 0 := by
  rw [matrix_linear_eq_zero_lem_826, matrix_linear_eq_zero_lem_804 ι h, map_zero]

private theorem matrix_linear_eventually_lem_130 (ι : ℕ ↪ ℕ) {n : ℕ} (h : n ∉ Set.range ι) (v : ArtinGaloisStruct14 p) : IsZmodEventuallyPred p n (zmodDef_72 ι v) = 0 :=
  Finsupp.mapDomain_of_notMem_range v n h

private theorem matrix_linear_eventually_lem_158 (ι : ℕ ↪ ℕ) {P : ℕ → Prop} (h : ∀ᶠ n in atTop, P (ι n))
    (h' : ∀ n ∉ Set.range ι, P n) : ∀ᶠ n in atTop, P n := by
  rw [← Nat.cofinite_eq_atTop, eventually_cofinite] at h ⊢
  refine (h.image ι).subset fun n hn => ?_
  obtain ⟨m, rfl⟩ : n ∈ Set.range ι := by_contra fun hr => hn (h' n hr)
  exact ⟨m, hn, rfl⟩

@[simp] theorem matrix_linear_eq_lem_4856 (ι : ℕ ↪ ℕ) (n) : zmodDef_72 ι (e p n) = e p (ι n) := Finsupp.mapDomain_single
@[simp] theorem matrix_linear_eq_lem_5900 (ι : ℕ ↪ ℕ) (n) : matrixLinearDef_1534 ι (IsZmodEventuallyPred p n) = IsZmodEventuallyPred p (ι n) :=
  LinearMap.ext fun v => matrix_linear_eq_lem_3668 ι v n
@[simp] theorem inj_eq_lem_268 (ι : ℕ ↪ ℕ) (φ : PolynomialRingsNs232 p) (v) : matrixLinearDef_1534 ι φ (zmodDef_72 ι v) = φ v := by
  rw [matrix_linear_eq_zero_lem_826, matrix_linear_eq_zero_lem_8]
theorem inj_eq_lem_320 (ι : ℕ ↪ ℕ) : Function.Injective (zmodDef_72 (p := p) ι) :=
  Function.LeftInverse.injective (matrix_linear_eq_zero_lem_8 ι)
theorem MatrixLinearNs2146.matrixLinearDef_1534 {φ : PolynomialRingsNs232 p} (h : MatrixLinearNs2146 p φ) (ι : ℕ ↪ ℕ) : MatrixLinearNs2146 p (matrixLinearDef_1534 ι φ) := by
  refine ⟨fun h₀ => h.1 (LinearMap.ext fun v => ?_), matrix_linear_eventually_lem_158 ι ?_ fun n hn => matrix_linear_eq_zero_lem_56 ι φ hn⟩
  · rw [← inj_eq_lem_268 ι φ v, h₀, LinearMap.zero_apply, LinearMap.zero_apply]
  · filter_upwards [h.2] with n hn
    rw [← matrix_linear_eq_lem_4856, inj_eq_lem_268, hn]
theorem matrix_linear_eq_lem_2288 (ι : ℕ ↪ ℕ) : ∃ ρ : MatrixLinearNs2728 p →* MatrixLinearNs2728 p, ∀ g,
    (∀ v, (ρ g).1 (zmodDef_72 ι v) = zmodDef_72 ι (g.1 v)) ∧ ∀ n ∉ Set.range ι, (ρ g).1 (e p n) = e p n := by
  obtain ⟨ρ, hρ⟩ := CoreArithmeticNs1198.matrix_linear_eq_lem_7872 (matrix_linear_eq_zero_lem_8 (p := p) ι)
  have mvpoly_poly_ideal_exists_lem_42 : ∀ g v, ρ g (zmodDef_72 ι v) = zmodDef_72 ι (g v) := fun g v => by
    rw [hρ, matrix_linear_eq_zero_lem_8, map_sub, add_sub_cancel]
  have hout : ∀ g, ∀ n ∉ Set.range ι, ρ g (e p n) = e p n := fun g n hn => by
    simp [hρ, matrix_linear_eq_zero_lem_804 ι hn]
  have hmem : ∀ g : MatrixLinearNs2728 p, ρ g.1 ∈ MatrixLinearNs2728 p := fun g => by
    refine matrix_linear_eventually_lem_158 ι (P := fun n => ρ g.1 (e p n) = e p n) ?_ (hout g.1)
    filter_upwards [g.2] with n hn
    rw [← matrix_linear_eq_lem_4856, mvpoly_poly_ideal_exists_lem_42, hn]
  exact ⟨(ρ.comp (MatrixLinearNs2728 p).subtype).codRestrict _ hmem, fun g => ⟨mvpoly_poly_ideal_exists_lem_42 g.1, hout g.1⟩⟩
def polynomial_rings_eq_lem_944 (p : ℕ) [Fact p.Prime] (ι : ℕ ↪ ℕ) : MatrixLinearNs2728 p →* MatrixLinearNs2728 p := (matrix_linear_eq_lem_2288 ι).choose
theorem matrix_linear_eq_lem_5276 (ι : ℕ ↪ ℕ) (g : MatrixLinearNs2728 p) (v) : (polynomial_rings_eq_lem_944 p ι g).1 (zmodDef_72 ι v) = zmodDef_72 ι (g.1 v) :=
  ((matrix_linear_eq_lem_2288 ι).choose_spec g).1 v
theorem matrix_linear_eq_lem_11764 (ι : ℕ ↪ ℕ) (g : MatrixLinearNs2728 p) {n} (h : n ∉ Set.range ι) : (polynomial_rings_eq_lem_944 p ι g).1 (e p n) = e p n :=
  ((matrix_linear_eq_lem_2288 ι).choose_spec g).2 n h
theorem matrix_linear_mem_lem_342 (ι : ℕ ↪ ℕ) (g : MatrixLinearNs2728 p) (φ) : IsAbsZmodEqPred2 (polynomial_rings_eq_lem_944 p ι g) (matrixLinearDef_1534 ι φ) = matrixLinearDef_1534 ι (IsAbsZmodEqPred2 g φ) := by
  refine matrix_linear_eq_lem_13720 fun n => ?_
  by_cases h : n ∈ Set.range ι
  · obtain ⟨m, rfl⟩ := h
    rw [← matrix_linear_eq_lem_4856, matrix_linear_eq_lem_5276, inj_eq_lem_268, inj_eq_lem_268, matrix_linear_iff_lem_628, LinearEquiv.symm_apply_apply]
  · rw [matrix_linear_eq_lem_11764 ι g h, matrix_linear_eq_zero_lem_56 ι _ h, matrix_linear_eq_zero_lem_56 ι _ h]
theorem matrix_linear_eq_lem_11004 (ι : ℕ ↪ ℕ) (g : MatrixLinearNs2728 p) {n} (h : n ∉ Set.range ι) :
    IsAbsZmodEqPred2 (polynomial_rings_eq_lem_944 p ι g) (IsZmodEventuallyPred p n) = IsZmodEventuallyPred p n := by
  refine matrix_linear_eq_lem_13720 fun m => ?_
  by_cases hm : m ∈ Set.range ι
  · obtain ⟨m, rfl⟩ := hm
    rw [← matrix_linear_eq_lem_4856, matrix_linear_eq_lem_5276, matrix_linear_eventually_lem_130 ι h, matrix_linear_eventually_lem_130 ι h]
  · rw [matrix_linear_eq_lem_11764 ι g hm]
private theorem matrix_linear_eq_lem_3326 {ι : ℕ ↪ ℕ} {g h : MatrixLinearNs2728 p} (h₁ : ∀ n, h.1 (e p (ι n)) = zmodDef_72 ι (g.1 (e p n)))
    (h₂ : ∀ n ∉ Set.range ι, h.1 (e p n) = e p n) : polynomial_rings_eq_lem_944 p ι g = h := by
  refine MatrixLinearNs2728.matrix_linear_eq_of_zmod_lem_64 fun n => ?_
  by_cases hn : n ∈ Set.range ι
  · obtain ⟨m, rfl⟩ := hn
    rw [h₁, ← matrix_linear_eq_lem_4856, matrix_linear_eq_lem_5276]
  · rw [h₂ n hn, matrix_linear_eq_lem_11764 ι g hn]
theorem matrix_linear_iff_lem_708 (ι : ℕ ↪ ℕ) (i j) : polynomial_rings_eq_lem_944 p ι (primeDef_232 p i j) = primeDef_232 p (ι i) (ι j) := by
  refine matrix_linear_eq_lem_3326 (fun n => ?_) fun n hn => ?_
  · rw [primeDef_232, primeDef_232, matrix_linear_eq_lem_7648, matrix_linear_eq_lem_7648, matrix_linear_eq_lem_4856, ι.injective.swap_apply]
  · rw [primeDef_232, matrix_linear_eq_lem_7648, Equiv.swap_apply_of_ne_of_ne (fun h => hn ⟨i, h.symm⟩) fun h => hn ⟨j, h.symm⟩]

private theorem matrix_linear_iff_lem_724 {n : ℕ} : n ∉ Set.range matrixLinearDef_636 ↔ n = 0 := by
  cases n <;> simp

private theorem abs_exists_lem_280 {v : ArtinGaloisStruct14 p} (h : IsZmodEventuallyPred p 0 v = 0) : zmodDef_72 matrixLinearDef_636 (zmodDef_328 matrixLinearDef_636 v) = v := by
  ext n
  cases n with
  | zero => exact (matrix_linear_eventually_lem_130 matrixLinearDef_636 (matrix_linear_iff_lem_724.2 rfl) _).trans h.symm
  | succ n => exact DFunLike.congr_fun (matrix_linear_eq_zero_lem_8 matrixLinearDef_636 (zmodDef_328 matrixLinearDef_636 v)) n

theorem matrix_linear_exists_lem_1080 (g : MatrixLinearNs2728 p) (h : g.1 (e p 0) = e p 0) (h' : IsAbsZmodEqPred2 g (IsZmodEventuallyPred p 0) = IsZmodEventuallyPred p 0) :
    ∃ g', polynomial_rings_eq_lem_944 p matrixLinearDef_636 g' = g := by
  have h0 : ∀ v, IsZmodEventuallyPred p 0 (zmodDef_72 matrixLinearDef_636 v) = 0 := matrix_linear_eventually_lem_130 matrixLinearDef_636 (matrix_linear_iff_lem_724.2 rfl)
  have hg : ∀ v, zmodDef_72 matrixLinearDef_636 (zmodDef_328 matrixLinearDef_636 (g.1 (zmodDef_72 matrixLinearDef_636 v))) = g.1 (zmodDef_72 matrixLinearDef_636 v) := fun v =>
    abs_exists_lem_280 ((matrix_linear_iff_lem_446.1 h' _).trans (h0 v))
  have hg' : ∀ v, zmodDef_72 matrixLinearDef_636 (zmodDef_328 matrixLinearDef_636 (g.1.symm (zmodDef_72 matrixLinearDef_636 v))) = g.1.symm (zmodDef_72 matrixLinearDef_636 v) := fun v =>
    abs_exists_lem_280 ((LinearMap.congr_fun h' _).trans (h0 v))
  let A : ArtinGaloisStruct14 p ≃ₗ[ZMod p] ArtinGaloisStruct14 p := LinearEquiv.ofLinearMap (zmodDef_328 matrixLinearDef_636 ∘ₗ g.1.toLinearMap ∘ₗ zmodDef_72 matrixLinearDef_636)
    (zmodDef_328 matrixLinearDef_636 ∘ₗ g.1.symm.toLinearMap ∘ₗ zmodDef_72 matrixLinearDef_636)
    (LinearMap.ext fun v => by simp [hg', matrix_linear_eq_zero_lem_8]) (LinearMap.ext fun v => by simp [hg, matrix_linear_eq_zero_lem_8])
  have hA : ∀ v, zmodDef_72 matrixLinearDef_636 (A v) = g.1 (zmodDef_72 matrixLinearDef_636 v) := hg
  refine ⟨⟨A, ?_⟩, matrix_linear_eq_lem_3326 (fun n => ?_) fun n hn => ?_⟩
  · filter_upwards [(tendsto_add_atTop_nat 1).eventually g.2] with n hn
    exact inj_eq_lem_320 matrixLinearDef_636 (by rw [hA, matrix_linear_eq_lem_4856, zmod_eq_lem_886, hn])
  · rw [← matrix_linear_eq_lem_4856, ← hA]
  · rw [matrix_linear_iff_lem_724.1 hn, h]

private theorem matrix_linear_eventually_lem_138 (ι : ℕ ↪ ℕ) (n : ℕ) :
    ∃ σ : Equiv.Perm ℕ, (∀ᶠ m in atTop, σ m = m) ∧ ∀ i < n, σ i = ι i := by
  induction n with
  | zero => exact ⟨1, Eventually.of_forall fun _ => rfl, fun i hi => absurd hi i.not_lt_zero⟩
  | succ n ih =>
    obtain ⟨σ, hfin, hσ⟩ := ih
    refine ⟨Equiv.swap (σ n) (ι n) * σ, ?_, fun i hi => ?_⟩
    · filter_upwards [hfin, prime_eventually_lem_8 (σ n) (ι n)] with m h₁ h₂
      rw [Equiv.Perm.mul_apply, h₁, h₂]
    · rw [Equiv.Perm.mul_apply]
      rcases (Nat.lt_succ_iff.1 hi).eq_or_lt with rfl | hlt
      · exact Equiv.swap_apply_left _ _
      · rw [Equiv.swap_apply_of_ne_of_ne (σ.injective.ne hlt.ne) (hσ i hlt ▸ ι.injective.ne hlt.ne), hσ i hlt]

private theorem matrix_linear_exists_lem_34 {ι : ℕ ↪ ℕ} {n : ℕ} {σ : Equiv.Perm ℕ} (hσ : ∀ i < n, σ i = ι i) {k : ℕ} (hk : n ≤ k) :
    σ k ∉ Set.range ι ∨ ∃ j ≥ n, σ k = ι j := by
  by_cases h : σ k ∈ Set.range ι
  · obtain ⟨j, hj⟩ := h
    refine Or.inr ⟨j, le_of_not_gt fun hjn => ?_, hj.symm⟩
    have := σ.injective ((hσ j hjn).trans hj)
    omega
  · exact Or.inl h

private theorem matrix_linear_eq_lem_4034 {ι : ℕ ↪ ℕ} {n : ℕ} {σ : Equiv.Perm ℕ} (hfin) (hσ : ∀ i < n, σ i = ι i) {v : ArtinGaloisStruct14 p}
    (core_arithmetic_eq_lem_15176 : ∀ m ≥ n, v m = 0) : (IsMatrixLinearEventuallyPred18 σ hfin).1 v = zmodDef_72 ι v := by
  have h : (IsMatrixLinearEventuallyPred18 (p := p) σ hfin).1.toLinearMap = Finsupp.lmapDomain _ _ σ :=
    matrix_linear_eq_of_zmod_lem_64 fun m => (matrix_linear_eq_lem_7648 σ hfin m).trans Finsupp.mapDomain_single.symm
  refine (LinearMap.congr_fun h v).trans (Finsupp.mapDomain_congr fun m hm => hσ m ?_)
  exact lt_of_not_ge fun hnm => Finsupp.mem_support_iff.1 hm (core_arithmetic_eq_lem_15176 m hnm)

theorem witt_subspace_le_of_matrix_zmod_lem (ι : ℕ ↪ ℕ) : ∃ c : ℕ → MatrixLinearNs2728 p, (∀ v, ∀ᶠ n in atTop, (c n).1 v = zmodDef_72 ι v) ∧
    (∀ φ, MatrixLinearNs2146 p φ → ∀ᶠ n in atTop, IsAbsZmodEqPred2 (c n) φ = matrixLinearDef_1534 ι φ) ∧
    (∀ g, ∀ᶠ n in atTop, c n * g * (c n)⁻¹ = polynomial_rings_eq_lem_944 p ι g) ∧
    ∀ m ∉ Set.range ι, ∃ f : ℕ → ℕ, Tendsto f atTop atTop ∧
      ∀ n, (c n).1 (e p (f n)) = e p m ∧ IsAbsZmodEqPred2 (c n) (IsZmodEventuallyPred p (f n)) = IsZmodEventuallyPred p m := by
  choose σ hfin hσ using matrix_linear_eventually_lem_138 ι
  refine ⟨fun n => IsMatrixLinearEventuallyPred18 (σ n) (hfin n), fun v => ?_, fun φ hφ => ?_, fun g => ?_, fun m hm => ?_⟩
  · filter_upwards [eventually_forall_ge_atTop.2 (matrix_linear_eventually_lem_168 v)] with n hn
    exact matrix_linear_eq_lem_4034 (hfin n) (hσ n) hn
  · filter_upwards [eventually_forall_ge_atTop.2 hφ.2] with n hn
    refine matrix_linear_eq_lem_13720 fun k => ?_
    rw [matrix_linear_eq_lem_7648]
    rcases lt_or_ge k n with hk | hk
    · rw [hσ n k hk, ← matrix_linear_eq_lem_4856, inj_eq_lem_268]
    rcases matrix_linear_exists_lem_34 (hσ n) hk with h | ⟨j, hj, h⟩
    · rw [matrix_linear_eq_zero_lem_56 ι φ h, hn k hk]
    · rw [h, ← matrix_linear_eq_lem_4856, inj_eq_lem_268, hn k hk, hn j hj]
  · obtain ⟨N, hN⟩ := eventually_atTop.1 g.2
    have hsupp : ∀ᶠ n in atTop, ∀ i ∈ Finset.range N, ∀ m ≥ n, g.1 (e p i) m = 0 :=
      (Finset.eventually_all _).2 fun i _ => eventually_forall_ge_atTop.2 (matrix_linear_eventually_lem_168 _)
    filter_upwards [hsupp, eventually_ge_atTop N] with n hn h_le_hyp_12796
    rw [mul_inv_eq_iff_eq_mul]
    refine MatrixLinearNs2728.matrix_linear_eq_of_zmod_lem_64 fun k => ?_
    change (IsMatrixLinearEventuallyPred18 (σ n) (hfin n)).1 (g.1 (e p k)) = (polynomial_rings_eq_lem_944 p ι g).1 ((IsMatrixLinearEventuallyPred18 (σ n) (hfin n)).1 (e p k))
    rw [matrix_linear_eq_lem_7648]
    rcases lt_or_ge k n with hk | hk
    · rw [hσ n k hk, ← matrix_linear_eq_lem_4856, matrix_linear_eq_lem_5276]
      rcases lt_or_ge k N with h_le_hyp_13218 | h_le_hyp_13218
      · exact matrix_linear_eq_lem_4034 (hfin n) (hσ n) (hn k (Finset.mem_range.2 h_le_hyp_13218))
      · rw [hN k h_le_hyp_13218, matrix_linear_eq_lem_7648, matrix_linear_eq_lem_4856, hσ n k hk]
    rw [hN k (h_le_hyp_12796.trans hk), matrix_linear_eq_lem_7648]
    rcases matrix_linear_exists_lem_34 (hσ n) hk with h | ⟨j, hj, h⟩
    · rw [matrix_linear_eq_lem_11764 ι g h]
    · rw [h, ← matrix_linear_eq_lem_4856, matrix_linear_eq_lem_5276, hN j (h_le_hyp_12796.trans hj)]
  · refine ⟨fun n => (σ n).symm m, tendsto_atTop_mono (fun n => ?_) tendsto_id, fun n => by simp⟩
    exact le_of_not_gt fun h => hm ⟨_, (hσ n _ h).symm.trans ((σ n).apply_symm_apply m)⟩

def zmodDef_334 (u : ArtinGaloisStruct14 p) : PolynomialRingsNs232 p := Finsupp.linearCombination (ZMod p) u

private theorem inj_eq_lem_292 (u : ArtinGaloisStruct14 p) (n : ℕ) : zmodDef_334 u (e p n) = u n := by simp [zmodDef_334, e]

private theorem inj_eq_zero_lem_40 : Function.Injective (zmodDef_334 (p := p)) := fun u v h =>
  Finsupp.ext fun n => by rw [← inj_eq_lem_292, h, inj_eq_lem_292]

private theorem matrix_linear_eventually_lem_100 : zmodDef_334 (0 : ArtinGaloisStruct14 p) = 0 := matrix_linear_eq_of_zmod_lem_64 fun n => inj_eq_lem_292 0 n

private theorem matrix_linear_exists_lem_1526 {φ : PolynomialRingsNs232 p} (h : ∀ᶠ n in atTop, φ (e p n) = 0) : ∃ u, zmodDef_334 u = φ := by
  rw [← Nat.cofinite_eq_atTop, eventually_cofinite] at h
  exact ⟨Finsupp.ofSupportFinite (fun n => φ (e p n)) h, matrix_linear_eq_of_zmod_lem_64 fun n => inj_eq_lem_292 _ n⟩

theorem matrix_linear_eq_lem_12126 (φ : PolynomialRingsNs232 p) : ∃ u : ArtinGaloisStruct14 p, MatrixLinearNs2146 p φ → zmodDef_334 u = φ := by
  by_cases h : MatrixLinearNs2146 p φ
  · exact (matrix_linear_exists_lem_1526 h.2).imp fun u hu _ => hu
  · exact ⟨0, fun h' => absurd h' h⟩
def matrixLinearDef_976 (φ : PolynomialRingsNs232 p) : ArtinGaloisStruct14 p := (matrix_linear_eq_lem_12126 φ).choose
theorem matrix_linear_ne_zero_lem_460 {φ : PolynomialRingsNs232 p} (h : MatrixLinearNs2146 p φ) : zmodDef_334 (matrixLinearDef_976 φ) = φ := (matrix_linear_eq_lem_12126 φ).choose_spec h
theorem matrix_linear_ne_zero_lem_766 {u : ArtinGaloisStruct14 p} (h : u ≠ 0) : MatrixLinearNs2146 p (zmodDef_334 u) :=
  ⟨fun h₀ => h (inj_eq_zero_lem_40 (h₀.trans matrix_linear_eventually_lem_100.symm)),
    (matrix_linear_eventually_lem_168 u).mono fun n hn => (inj_eq_lem_292 u n).trans hn⟩
theorem matrix_linear_ne_zero_lem_380 {u : ArtinGaloisStruct14 p} (h : u ≠ 0) : matrixLinearDef_976 (zmodDef_334 u) = u :=
  inj_eq_zero_lem_40 (matrix_linear_ne_zero_lem_460 (matrix_linear_ne_zero_lem_766 h))
theorem matrix_linear_ne_zero_lem_390 {φ : PolynomialRingsNs232 p} (h : MatrixLinearNs2146 p φ) : matrixLinearDef_976 φ ≠ 0 := fun h₀ =>
  h.1 (by rw [← matrix_linear_ne_zero_lem_460 h, h₀, matrix_linear_eventually_lem_100])
theorem zmod_eq_lem_382 (u v : ArtinGaloisStruct14 p) : zmodDef_334 (u + v) = zmodDef_334 u + zmodDef_334 v :=
  matrix_linear_eq_of_zmod_lem_64 fun n => by simp [inj_eq_lem_292]
theorem matrix_linear_eq_of_zmod_lem_158 (c : ZMod p) (u : ArtinGaloisStruct14 p) : zmodDef_334 (c • u) = c • zmodDef_334 u :=
  matrix_linear_eq_of_zmod_lem_64 fun n => by simp [inj_eq_lem_292]
@[simp] theorem zmod_eq_lem_1004 (n) : zmodDef_334 (e p n) = IsZmodEventuallyPred p n :=
  matrix_linear_eq_of_zmod_lem_64 fun m => by rw [inj_eq_lem_292, ← zmod_eq_lem_512, matrix_linear_eq_lem_896, matrix_linear_eq_lem_896, if_congr eq_comm rfl rfl]

private def zmodDef_380 : ArtinGaloisStruct14 p →ₗ[ZMod p] PolynomialRingsNs232 p where
  toFun := zmodDef_334
  map_add' := zmod_eq_lem_382
  map_smul' := matrix_linear_eq_of_zmod_lem_158

theorem matrix_linear_eq_lem_3474 (u v : ArtinGaloisStruct14 p) : zmodDef_334 u v = zmodDef_334 v u := by
  have h : zmodDef_380.flip v = zmodDef_334 v := matrix_linear_eq_of_zmod_lem_64 fun n => by
    change zmodDef_334 (e p n) v = _
    rw [zmod_eq_lem_1004, inj_eq_lem_292, zmod_eq_lem_512]
  exact LinearMap.congr_fun h u
@[simp] theorem matrix_linear_eq_lem_8736 (n) : matrixLinearDef_976 (IsZmodEventuallyPred p n) = e p n := by
  rw [← zmod_eq_lem_1004, matrix_linear_ne_zero_lem_380 (matrix_linear_ne_zero_lem n)]
theorem matrix_linear_mem_lem_636 (ι : ℕ ↪ ℕ) (u : ArtinGaloisStruct14 p) : zmodDef_334 (zmodDef_72 ι u) = matrixLinearDef_1534 ι (zmodDef_334 u) := by
  refine matrix_linear_eq_of_zmod_lem_64 fun n => ?_
  by_cases h : n ∈ Set.range ι
  · obtain ⟨m, rfl⟩ := h
    rw [inj_eq_lem_292, ← matrix_linear_eq_lem_3668, matrix_linear_eq_zero_lem_8, ← matrix_linear_eq_lem_4856, inj_eq_lem_268, inj_eq_lem_292]
  · rw [inj_eq_lem_292, matrix_linear_eq_zero_lem_56 ι _ h, ← zmod_eq_lem_512, matrix_linear_eventually_lem_130 ι h]

private theorem zmod_eq_lem_442 (g : MatrixLinearNs2728 p) :
    ∃ T : ArtinGaloisStruct14 p →ₗ[ZMod p] ArtinGaloisStruct14 p, ∀ v, zmodDef_334 (T v) = IsAbsZmodEqPred2 g (zmodDef_334 v) := by
  choose t ht using fun n => matrix_linear_exists_lem_1526 ((convex_measure_eq_lem_5268 (p := p) n).IsAbsZmodEqPred2 g).2
  have h : zmodDef_380 ∘ₗ Finsupp.linearCombination (ZMod p) t = g.1.symm.dualMap.toLinearMap ∘ₗ zmodDef_380 :=
    matrix_linear_eq_of_zmod_lem_64 fun n => by
      change zmodDef_334 (Finsupp.linearCombination (ZMod p) t (e p n)) = IsAbsZmodEqPred2 g (zmodDef_334 (e p n))
      rw [zmod_eq_lem_1004, ← ht, e, Finsupp.linearCombination_single, _root_.one_smul]
  exact ⟨_, LinearMap.congr_fun h⟩

theorem matrix_linear_eq_lem_10528 : ∃ τ : MatrixLinearNs2728 p →* MatrixLinearNs2728 p, ∀ g u, IsAbsZmodEqPred2 (τ g) (zmodDef_334 u) = zmodDef_334 (g.1 u) := by
  choose T hT using zmod_eq_lem_442 (p := p)
  have hmul : ∀ g h v, T (g * h) v = T g (T h v) := fun g h v =>
    inj_eq_zero_lem_40 (by rw [hT, hT, hT, matrix_linear_eventually_lem_46])
  have matrix_linear_le_lem_796 : ∀ v, T 1 v = v := fun v => inj_eq_zero_lem_40 (hT 1 v)
  let E : MatrixLinearNs2728 p → (ArtinGaloisStruct14 p ≃ₗ[ZMod p] ArtinGaloisStruct14 p) := fun g => LinearEquiv.ofLinearMap (T g) (T g⁻¹)
    (LinearMap.ext fun v => (hmul _ _ v).symm.trans (by rw [mul_inv_cancel]; exact matrix_linear_le_lem_796 v))
    (LinearMap.ext fun v => (hmul _ _ v).symm.trans (by rw [inv_mul_cancel]; exact matrix_linear_le_lem_796 v))
  have hmem : ∀ g, E g ∈ MatrixLinearNs2728 p := fun g => by
    filter_upwards [MatrixLinearNs2728.matrix_linear_eventually_lem_62 g] with n hn
    exact inj_eq_zero_lem_40 ((hT g _).trans (by rw [zmod_eq_lem_1004, hn]))
  refine ⟨MonoidHom.mk' (fun g => ⟨E g, hmem g⟩) fun g h => Subtype.ext (LinearEquiv.ext (hmul g h)),
    fun g u => matrix_linear_iff_lem_446.2 fun v => ?_⟩
  change zmodDef_334 (g.1 u) (T g v) = zmodDef_334 u v
  rw [matrix_linear_eq_lem_3474, hT, matrix_linear_iff_lem_628, LinearEquiv.symm_apply_apply, matrix_linear_eq_lem_3474]
def tau_2 (p : ℕ) [Fact p.Prime] : MatrixLinearNs2728 p →* MatrixLinearNs2728 p := matrix_linear_eq_lem_10528.choose
theorem matrix_linear_eq_lem_4044 (g : MatrixLinearNs2728 p) (u) : IsAbsZmodEqPred2 (tau_2 p g) (zmodDef_334 u) = zmodDef_334 (g.1 u) := matrix_linear_eq_lem_10528.choose_spec g u

private theorem matrix_linear_eq_lem_12520 (g : MatrixLinearNs2728 p) (v : ArtinGaloisStruct14 p) : zmodDef_334 ((tau_2 p g).1 v) = IsAbsZmodEqPred2 g (zmodDef_334 v) := by
  refine (matrix_linear_iff_lem_446.2 fun u => ?_).symm
  rw [matrix_linear_eq_lem_3474, matrix_linear_iff_lem_446.1 (matrix_linear_eq_lem_4044 g u), matrix_linear_eq_lem_3474]

private theorem matrix_log_prime_ne_lem {g h : MatrixLinearNs2728 p} (H : ∀ n, IsAbsZmodEqPred2 g (IsZmodEventuallyPred p n) = zmodDef_334 (h.1 (e p n))) : tau_2 p g = h :=
  MatrixLinearNs2728.matrix_linear_eq_of_zmod_lem_64 fun n => inj_eq_zero_lem_40 (by rw [matrix_linear_eq_lem_12520, zmod_eq_lem_1004, H])

theorem matrix_linear_eq_lem_12294 (g : MatrixLinearNs2728 p) : tau_2 p (tau_2 p g) = g := matrix_log_prime_ne_lem fun n => by rw [← zmod_eq_lem_1004, matrix_linear_eq_lem_4044]
theorem matrix_linear_eq_lem_8864 (g : MatrixLinearNs2728 p) {φ} (h : MatrixLinearNs2146 p φ) : (tau_2 p g).1 (matrixLinearDef_976 φ) = matrixLinearDef_976 (IsAbsZmodEqPred2 g φ) :=
  inj_eq_zero_lem_40 (by rw [matrix_linear_eq_lem_12520, matrix_linear_ne_zero_lem_460 h, matrix_linear_ne_zero_lem_460 (h.IsAbsZmodEqPred2 g)])
theorem matrix_linear_mem_lem_2100 (ι : ℕ ↪ ℕ) (g : MatrixLinearNs2728 p) : tau_2 p (polynomial_rings_eq_lem_944 p ι g) = polynomial_rings_eq_lem_944 p ι (tau_2 p g) := by
  refine matrix_log_prime_ne_lem fun n => ?_
  by_cases h : n ∈ Set.range ι
  · obtain ⟨m, rfl⟩ := h
    rw [← matrix_linear_eq_lem_4856, matrix_linear_eq_lem_5276, matrix_linear_mem_lem_636, matrix_linear_eq_lem_12520, zmod_eq_lem_1004, ← matrix_linear_mem_lem_342, matrix_linear_eq_lem_5900]
  · rw [matrix_linear_eq_lem_11004 ι g h, matrix_linear_eq_lem_11764 ι _ h, zmod_eq_lem_1004]

end PlacedTensorLiouville.MatrixLinearNs370
