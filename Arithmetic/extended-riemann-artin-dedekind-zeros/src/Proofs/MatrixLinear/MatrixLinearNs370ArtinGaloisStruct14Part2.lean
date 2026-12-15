module
public import Proofs.CoreArithmetic.CoreArithmeticUnitPart34
import Proofs.MatrixLinear.CoreArithmeticNs1198ExtendMatrixLinear914Part2
import Proofs.CoreArithmetic.CoreArithmeticNs1198RepPart2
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
  filter_upwards [hg, hh] with n h1 h2; show g (h (e p n)) = e p n; rw [h2, h1]
theorem matrix_linear_eventually_of_zmod_lem_4 {g : ArtinGaloisStruct14 p ≃ₗ[ZMod p] ArtinGaloisStruct14 p} (hg : ∀ᶠ n in atTop, g (e p n) = e p n) :
    ∀ᶠ n in atTop, (g⁻¹) (e p n) = e p n := by
  filter_upwards [hg] with n h1; exact (LinearEquiv.symm_apply_eq g).2 h1.symm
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
    (h : ∀ n, f (e p n) = g (e p n)) : f = g := by
  refine Finsupp.lhom_ext fun n b => ?_; rw [← Finsupp.smul_single_one, map_smul, map_smul]
  exact congrArg (b • ·) (h n)
private theorem MatrixLinearNs2728.matrix_linear_eq_of_zmod_lem_64 {g h : MatrixLinearNs2728 p} (H : ∀ n, g.1 (e p n) = h.1 (e p n)) : g = h :=
  Subtype.ext (LinearEquiv.toLinearMap_injective
    (PlacedTensorLiouville.MatrixLinearNs370.matrix_linear_eq_of_zmod_lem_64 (f := g.1.toLinearMap) (g := h.1.toLinearMap) H))
private theorem zmod_eq_lem_512 (n : ℕ) (v : ArtinGaloisStruct14 p) : IsZmodEventuallyPred p n v = v n := rfl
private theorem matrix_linear_iff_lem_628 (g : MatrixLinearNs2728 p) (φ : PolynomialRingsNs232 p) (v) : IsAbsZmodEqPred2 g φ v = φ (g.1.symm v) := rfl
private theorem matrix_linear_iff_lem_446 {g : MatrixLinearNs2728 p} {φ ψ : PolynomialRingsNs232 p} : IsAbsZmodEqPred2 g φ = ψ ↔ ∀ v, ψ (g.1 v) = φ v := by
  constructor
  · rintro rfl v; rw [matrix_linear_iff_lem_628, LinearEquiv.symm_apply_apply]
  · intro h
    exact LinearMap.ext fun v => by rw [matrix_linear_iff_lem_628, ← h, LinearEquiv.apply_symm_apply]
private theorem matrix_linear_eq_lem_13720 {g : MatrixLinearNs2728 p} {φ ψ : PolynomialRingsNs232 p} (h : ∀ n, ψ (g.1 (e p n)) = φ (e p n)) :
    IsAbsZmodEqPred2 g φ = ψ :=
  matrix_linear_iff_lem_446.2 fun v => LinearMap.congr_fun (matrix_linear_eq_of_zmod_lem_64 (f := ψ ∘ₗ g.1.toLinearMap) (g := φ) h) v
private theorem matrix_linear_eventually_lem_46 (g h : MatrixLinearNs2728 p) (φ : PolynomialRingsNs232 p) : IsAbsZmodEqPred2 (g * h) φ = IsAbsZmodEqPred2 g (IsAbsZmodEqPred2 h φ) := rfl
private theorem matrix_linear_eventually_lem_168 (v : ArtinGaloisStruct14 p) : ∀ᶠ n in atTop, v n = 0 := by
  have h : ∀ᶠ n in Filter.cofinite, v n = 0 := Filter.eventually_cofinite.2
    (v.support.finite_toSet.subset fun n hn => Finsupp.mem_support_iff.2 hn)
  rwa [Nat.cofinite_eq_atTop] at h
theorem matrix_linear_ne_zero_lem (n : ℕ) : e p n ≠ 0 := Finsupp.single_ne_zero.2 one_ne_zero
@[simp] theorem matrix_linear_eq_lem_896 (i j : ℕ) : IsZmodEventuallyPred p i (e p j) = if i = j then 1 else 0 := by
  rw [zmod_eq_lem_512, e, Finsupp.single_apply]
  split_ifs <;> first | rfl | (exfalso; omega)
theorem convex_measure_eq_lem_5268 (n : ℕ) : MatrixLinearNs2146 p (IsZmodEventuallyPred p n) := by
  refine ⟨fun h => ?_, Filter.eventually_atTop.2 ⟨n + 1, fun m hm => ?_⟩⟩
  · have := LinearMap.congr_fun h (e p n)
    simp at this
  · rw [matrix_linear_eq_lem_896]
    split_ifs <;> first | rfl | (exfalso; omega)
theorem MatrixLinearNs2146.IsAbsZmodEqPred2 {φ : PolynomialRingsNs232 p} (h : MatrixLinearNs2146 p φ) (g : MatrixLinearNs2728 p) : MatrixLinearNs2146 p (IsAbsZmodEqPred2 g φ) := by
  have hg : ∀ᶠ n in atTop, g.1 (e p n) = e p n := g.2
  refine ⟨fun h0 => h.1 (LinearMap.ext fun v => ?_), ?_⟩
  · have := LinearMap.congr_fun h0 (g.1 v)
    rwa [matrix_linear_iff_lem_628, LinearEquiv.symm_apply_apply] at this
  · filter_upwards [h.2, hg] with n h1 h2
    rw [matrix_linear_iff_lem_628, (LinearEquiv.symm_apply_eq _).2 h2.symm, h1]
theorem MatrixLinearNs2146.smul {φ : PolynomialRingsNs232 p} (h : MatrixLinearNs2146 p φ) {c : ZMod p} (hc : c ≠ 0) : MatrixLinearNs2146 p (c • φ)
    := ⟨smul_ne_zero hc h.1, h.2.mono fun n hn => by rw [LinearMap.smul_apply, hn,
      _root_.smul_zero]⟩
private def zmodDef_130 : (Fin 2 → ZMod p) →ₗ[ZMod p] ArtinGaloisStruct14 p :=
  (LinearMap.proj 1).smulRight (e p 0) + (LinearMap.proj 0).smulRight (e p 1)
private def zmodDef_360 : ArtinGaloisStruct14 p →ₗ[ZMod p] (Fin 2 → ZMod p) := LinearMap.pi ![IsZmodEventuallyPred p 1, IsZmodEventuallyPred p 0]
private theorem zmod_eq_lem_948 (x : Fin 2 → ZMod p) : zmodDef_130 x = x 1 • e p 0 + x 0 • e p 1 := rfl
private theorem matrix_linear_eq_zero_of_zmod_lem_10 (x : Fin 2 → ZMod p) : zmodDef_360 (zmodDef_130 x) = x := by
  ext i; fin_cases i <;> simp [zmodDef_360, zmod_eq_lem_948]
private theorem zmod_eq_zero_lem_10 {n : ℕ} (hn : 2 ≤ n) : zmodDef_360 (e p n) = 0 := by
  have h0 : n ≠ 0 := by omega
  have h1 : n ≠ 1 := by omega
  ext i
  fin_cases i <;> simp [zmodDef_360, h0.symm, h1.symm]
private theorem matrix_linear_ne_zero_of_zmod_lem_12 {n : ℕ} (hn : 2 ≤ n) (x : Fin 2 → ZMod p) : IsZmodEventuallyPred p n (zmodDef_130 x) =
    0 := by
  have h0 : n ≠ 0 := by omega
  have h1 : n ≠ 1 := by omega
  simp [zmod_eq_lem_948, h0, h1]
private theorem convex_measure_lt_lem_260 (s : OnePoint (ZMod p)) : absZmodDef_34 s = zmodDef_130 (CoreArithmeticNs1198.rep s) := by
  induction s using OnePoint.rec <;> simp [absZmodDef_34, zmod_eq_lem_948]
private theorem matrix_linear_eq_of_zmod_lem_166 (s : OnePoint (ZMod p)) (v : ArtinGaloisStruct14 p) :
    absZmodDef_42 s v = CoreArithmeticNs1198.finrankSubmoduleMatrixDef (CoreArithmeticNs1198.rep s) (zmodDef_360 v) := by
  induction s using OnePoint.rec <;> simp [absZmodDef_42, CoreArithmeticNs1198.finrankSubmoduleMatrixDef, zmodDef_360, zmod_eq_lem_512]
private theorem zmod_iff_lem_42 {s t : OnePoint (ZMod p)} : absZmodDef_42 s (absZmodDef_34 t) = 0 ↔ s = t := by
  rw [matrix_linear_eq_of_zmod_lem_166, convex_measure_lt_lem_260, matrix_linear_eq_zero_of_zmod_lem_10, CoreArithmeticNs1198.core_arithmetic_iff_lem_318]
private theorem zmod_exists_lem_6 (s : OnePoint (ZMod p)) : ∃ t, t ≠ s := by
  induction s using OnePoint.rec
  · exact ⟨((0 : ZMod p) : OnePoint (ZMod p)), OnePoint.coe_ne_infty 0⟩
  · exact ⟨OnePoint.infty, OnePoint.infty_ne_coe _⟩
theorem matrix_linear_ne_zero_of_zmod_lem_20 (s : OnePoint (ZMod p)) : absZmodDef_34 s ≠ 0 := by
  intro h; obtain ⟨t, ht⟩ := zmod_exists_lem_6 s; exact ht (zmod_iff_lem_42.1 (by rw [h, map_zero]))
theorem matrix_linear_eq_of_zmod_lem_28 (s : OnePoint (ZMod p)) : MatrixLinearNs2146 p (absZmodDef_42 s) := by
  obtain ⟨t, ht⟩ := zmod_exists_lem_6 s
  refine ⟨fun h => ht.symm (zmod_iff_lem_42.1 (by rw [h, LinearMap.zero_apply])),
    Filter.eventually_atTop.2 ⟨2, fun n hn => ?_⟩⟩
  rw [matrix_linear_eq_of_zmod_lem_166, zmod_eq_zero_lem_10 hn]; simp [CoreArithmeticNs1198.finrankSubmoduleMatrixDef]
theorem matrix_linear_iff_of_zmod_lem_2 {s t : OnePoint (ZMod p)} : absZmodDef_42 s (absZmodDef_34 t) = 0 ↔ s = t := zmod_iff_lem_42
theorem MatrixLinearNs2728.matrix_linear_eventually_lem_62 (g : MatrixLinearNs2728 p) : ∀ᶠ n in atTop, IsAbsZmodEqPred2 g (IsZmodEventuallyPred p n) = IsZmodEventuallyPred p n := by
  have hg : ∀ᶠ n in atTop, g.1 (e p n) = e p n := g.2
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hg
  have hfin : ∀ᶠ n in atTop, ∀ m : Fin N, g.1 (e p m) n = 0 :=
    Filter.eventually_all.2 fun m => matrix_linear_eventually_lem_168 _
  filter_upwards [hfin, Filter.eventually_ge_atTop N] with n hn h_le_hyp_12796
  refine matrix_linear_eq_lem_13720 fun m => ?_; rcases lt_or_ge m N with hm | hm
  · rw [zmod_eq_lem_512, (hn ⟨m, hm⟩ : g.1 (e p m) n = 0), matrix_linear_eq_lem_896]
    split_ifs <;> first | rfl | (exfalso; omega)
  · rw [hN m hm]
private theorem MatrixLinearNs2728.matrix_linear_eq_zero_lem_532 {n : ℕ} (v w : Fin n → ArtinGaloisStruct14 p) (φ ψ : Fin n → PolynomialRingsNs232 p)
    (hφ : ∀ i, MatrixLinearNs2146 p (φ i)) (hψ : ∀ i, MatrixLinearNs2146 p (ψ i))
    (h_step_hyp_6570 : ∀ i j, φ i (v j) = if i = j then 1 else 0) (h_step_hyp_44190 : ∀ i j, ψ i (w j) = if i = j then 1
        else 0)
    (hφw : ∀ i j, φ i (w j) = 0) (h_step_hyp_34334 : ∀ i j, ψ i (v j) = 0) :
    ∃ g : MatrixLinearNs2728 p, ∀ i, g.1 (v i) = w i ∧ PlacedTensorLiouville.MatrixLinearNs370.IsAbsZmodEqPred2 g (φ i) = ψ i := by
  obtain ⟨g, h_step_hyp_15664, h_det_ne_zero_hyp_48, hfix⟩ := CoreArithmeticNs1198.matrix_linear_eq_zero_lem_532 v w φ ψ h_step_hyp_6570 h_step_hyp_44190 hφw h_step_hyp_34334
  have hmem : g ∈ MatrixLinearNs2728 p := by
    show ∀ᶠ m in atTop, g (e p m) = e p m
    filter_upwards [Filter.eventually_all.2 fun i => (hφ i).2,
      Filter.eventually_all.2 fun i => (hψ i).2] with m h1 h2
    exact hfix _ h1 h2
  exact ⟨⟨g, hmem⟩, fun i => ⟨h_step_hyp_15664 i, LinearMap.ext fun x => h_det_ne_zero_hyp_48 i x⟩⟩
theorem MatrixLinearNs2728.zmod_eq_of_lin_indep_lem_2 {n : ℕ} (v : Fin n → ArtinGaloisStruct14 p) (φ : Fin n → PolynomialRingsNs232 p)
    (hφ : ∀ i, MatrixLinearNs2146 p (φ i)) (h : ∀ i j, φ i (v j) = if i = j then 1 else 0) :
    ∃ g : MatrixLinearNs2728 p, ∀ i : Fin n, g.1 (e p i) = v i ∧ IsAbsZmodEqPred2 g (IsZmodEventuallyPred p i) = φ i := by
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ᶠ m in atTop, (∀ i, φ i (e p m) = 0) ∧ ∀ j, v j m = 0 :=
    (Filter.eventually_all.2 fun i => (hφ i).2).and
      (Filter.eventually_all.2 fun j => matrix_linear_eventually_lem_168 (v j))
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 matrix_linear_eq_of_mvpoly_poly_lem_12
  have hδ : ∀ (a : ℕ) (i j : Fin n), IsZmodEventuallyPred p (a + i) (e p (a + j)) = if i = j then 1 else 0 := by
    intro a i j; rw [matrix_linear_eq_lem_896]; by_cases hij : i = j <;> simp [hij, Fin.val_inj]
  have coeff_ne_zero_of_val_lem : ∀ a b, a ≠ b → IsZmodEventuallyPred p a (e p b) = 0 := fun a b h => by rw [matrix_linear_eq_lem_896, ite_eq_right h]
  obtain ⟨g₁, hg₁⟩ := MatrixLinearNs2728.matrix_linear_eq_zero_lem_532 (fun i : Fin n => e p i) (fun i => e p (N + n + i))
    (fun i => IsZmodEventuallyPred p i) (fun i => IsZmodEventuallyPred p (N + n + i)) (fun _ => convex_measure_eq_lem_5268 _)
    (fun _ => convex_measure_eq_lem_5268 _) (by simpa using hδ 0) (hδ _)
    (fun i j => coeff_ne_zero_of_val_lem _ _ (by have := i.isLt; omega))
    (fun i j => coeff_ne_zero_of_val_lem _ _ (by have := j.isLt; omega))
  obtain ⟨g₂, hg₂⟩ := MatrixLinearNs2728.matrix_linear_eq_zero_lem_532 (fun i : Fin n => e p (N + n + i)) v
    (fun i => IsZmodEventuallyPred p (N + n + i)) φ (fun _ => convex_measure_eq_lem_5268 _) hφ (hδ _) h
    (fun i j => by rw [zmod_eq_lem_512]; exact (hN _ (by omega)).2 j)
    (fun i j => (hN _ (by omega)).1 i)
  refine ⟨g₂ * g₁, fun i => ⟨?_, ?_⟩⟩
  · show g₂.1 (g₁.1 (e p i)) = v i; rw [(hg₁ i).1, (hg₂ i).1]
  · rw [matrix_linear_eventually_lem_46, (hg₁ i).2, (hg₂ i).2]
private theorem tendsto_eq_lem_608 (φ : PolynomialRingsNs232 p) (N : ℕ) : ∃ ψ : PolynomialRingsNs232 p, (∀ᶠ n in atTop, ψ (e p n) = 0) ∧
    ∀ v : ArtinGaloisStruct14 p, (∀ n ≥ N, v n = 0) → ψ v = φ v := by
  refine ⟨{ toFun := fun v => φ (v.filter (· < N))
            map_add' := fun v w => by rw [Finsupp.filter_add, map_add]
            map_smul' := fun c v => by rw [Finsupp.filter_smul, map_smul]; rfl },
    Filter.eventually_atTop.2 ⟨N, fun n hn => ?_⟩, fun v core_arithmetic_eq_lem_15176 => ?_⟩
  · show φ ((e p n).filter (· < N)) = 0
    rw [e, Finsupp.filter_single_of_neg (· < N) (show ¬ n < N by omega), map_zero]
  · show φ (v.filter (· < N)) = φ v
    rw [(Finsupp.filter_eq_self_iff _ _).2 fun x hx => ?_]; by_contra h; exact hx (core_arithmetic_eq_lem_15176 x (by omega))
theorem matrix_linear_eq_of_lin_indep_zmod_lem_18 {n : ℕ} (v : Fin n → ArtinGaloisStruct14 p) (core_arithmetic_eq_lem_15176 : LinearIndependent (ZMod p) v) :
    ∃ φ : Fin n → PolynomialRingsNs232 p, (∀ i, MatrixLinearNs2146 p (φ i)) ∧ ∀ i j, φ i (v j) = if i = j then 1 else 0 := by
  obtain ⟨φ, hφ⟩ := CoreArithmeticNs1198.mvpoly_poly_exists_lem_122 v core_arithmetic_eq_lem_15176
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1
    (Filter.eventually_all.2 fun j => matrix_linear_eventually_lem_168 (v j))
  choose ψ hψ using fun i => tendsto_eq_lem_608 (φ i) N
  have h_sum_hyp_218 : ∀ i j, ψ i (v j) = if i = j then 1 else 0 := fun i j => by
    rw [(hψ i).2 _ fun m hm => hN m hm j, hφ]
  exact ⟨ψ, fun i => ⟨fun h0 => by simpa [h0] using h_sum_hyp_218 i i, (hψ i).1⟩, h_sum_hyp_218⟩
theorem matrix_linear_eq_of_lin_indep_zmod_lem_10 {n : ℕ} (φ : Fin n → PolynomialRingsNs232 p) (hφ : LinearIndependent (ZMod p) φ) :
    ∃ v : Fin n → ArtinGaloisStruct14 p, ∀ i j, φ i (v j) = if i = j then 1 else 0 := CoreArithmeticNs1198.matrix_linear_eq_of_lin_indep_lem_22 φ hφ
theorem MatrixLinearNs2728.zmod_ne_zero_of_matrix_lem {s t u s' t' u' : OnePoint (ZMod p)} (h₁ : s ≠ t) (h₂ : s ≠ u) (h₃ : t ≠ u)
    (h₁' : s' ≠ t') (h₂' : s' ≠ u') (h₃' : t' ≠ u') :
    ∃ (g : MatrixLinearNs2728 p) (γ : Matrix.GeneralLinearGroup (Fin 2) (ZMod p)) (π : Equiv.Perm (OnePoint (ZMod
        p))),
      π s = s' ∧ π t = t' ∧ π u = u' ∧ (∀ c, π c = γ • c) ∧
      (∀ n ≥ 2, g.1 (e p n) = e p n ∧ IsAbsZmodEqPred2 g (IsZmodEventuallyPred p n) = IsZmodEventuallyPred p n) ∧
      ∀ c, (∃ r : ZMod p, r ≠ 0 ∧ g.1 (absZmodDef_34 c) = r • absZmodDef_34 (π c)) ∧
        ∃ r : ZMod p, r ≠ 0 ∧ IsAbsZmodEqPred2 g (absZmodDef_42 c) = r • absZmodDef_42 (π c) := by
  obtain ⟨γ, hs, ht, hu⟩ := CoreArithmeticNs1198.core_arithmetic_eq_lem_13988 h₁ h₂ h₃ h₁' h₂' h₃'
  let L := (Matrix.GeneralLinearGroup.toLin γ).toLinearEquiv
  obtain ⟨ρ, hρ⟩ := CoreArithmeticNs1198.matrix_linear_eq_lem_7872 (K := ZMod p) (inc := zmodDef_130) (pr := zmodDef_360)
    matrix_linear_eq_zero_of_zmod_lem_10
  have h_step_hyp_27854 : ∀ n ≥ 2, ρ L (e p n) = e p n := fun n hn => by rw [hρ, zmod_eq_zero_lem_10 hn]; simp
  have hmem : ρ L ∈ MatrixLinearNs2728 p := show ∀ᶠ n in atTop, ρ L (e p n) = e p n from
    Filter.eventually_atTop.2 ⟨2, h_step_hyp_27854⟩
  obtain ⟨g, hg⟩ : ∃ g : MatrixLinearNs2728 p, ∀ v, g.1 v = v + zmodDef_130 (Matrix.mulVec γ.val (zmodDef_360 v) -
      zmodDef_360 v) :=
    ⟨⟨ρ L, hmem⟩, fun v => hρ L v⟩
  have hpr : ∀ v, zmodDef_360 (g.1 v) = Matrix.mulVec γ.val (zmodDef_360 v) := fun v => by
    rw [hg, map_add, matrix_linear_eq_zero_of_zmod_lem_10]; abel
  have diff_det_eq_of_matrix_lem_6 : γ.val.det ≠ 0 := fun h0 => by
    have := congrArg Matrix.det (Units.mul_inv γ)
    rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at this; exact zero_ne_one this
  refine ⟨g, γ, MulAction.toPerm γ, hs, ht, hu, fun c => rfl, fun n hn => ⟨?_, ?_⟩, fun c => ?_⟩
  · rw [hg, zmod_eq_zero_lem_10 hn]; simp
  · exact matrix_linear_iff_lem_446.2 fun v => by rw [hg, map_add, matrix_linear_ne_zero_of_zmod_lem_12 hn, add_zero]
  · obtain ⟨r, hr0, hr⟩ := CoreArithmeticNs1198.core_arithmetic_ne_zero_lem_574 γ c
    refine ⟨⟨r, hr0, ?_⟩, γ.val.det⁻¹ * r, mul_ne_zero (inv_ne_zero diff_det_eq_of_matrix_lem_6) hr0,
      matrix_linear_iff_lem_446.2 fun v => ?_⟩
    · show g.1 (absZmodDef_34 c) = r • absZmodDef_34 (γ • c)
      rw [hg, convex_measure_lt_lem_260, matrix_linear_eq_zero_of_zmod_lem_10, hr, convex_measure_lt_lem_260, ← map_add, add_sub_cancel, map_smul]
    · have key : r * absZmodDef_42 (γ • c) (g.1 v) = γ.val.det * absZmodDef_42 c v := by
        rw [matrix_linear_eq_of_zmod_lem_166, matrix_linear_eq_of_zmod_lem_166, hpr, ← CoreArithmeticNs1198.det_eq_of_matrix_lem_34, hr,
          CoreArithmeticNs1198.matrix_det_eq_lem_24]
      show γ.val.det⁻¹ * r * absZmodDef_42 (γ • c) (g.1 v) = absZmodDef_42 c v
      rw [mul_assoc, key, inv_mul_cancel_left₀ diff_det_eq_of_matrix_lem_6]
theorem matrix_linear_prop_lem_2192 (σ : Equiv.Perm ℕ) (h : ∀ᶠ n in atTop, σ n = n) :
    Finsupp.domLCongr (M := ZMod p) (R := ZMod p) σ ∈ MatrixLinearNs2728 p := by
  show ∀ᶠ n in atTop, Finsupp.domLCongr (M := ZMod p) (R := ZMod p) σ (e p n) = e p n
  filter_upwards [h] with n hn; rw [e, Finsupp.domLCongr_single, hn]
def IsMatrixLinearEventuallyPred18 (σ : Equiv.Perm ℕ) (h : ∀ᶠ n in atTop, σ n = n) : MatrixLinearNs2728 p := ⟨_, matrix_linear_prop_lem_2192 σ h⟩
theorem prime_eventually_lem_8 (i j : ℕ) : ∀ᶠ n in atTop, Equiv.swap i j n = n := by
  filter_upwards [Filter.eventually_gt_atTop (i + j)] with n hn
  exact Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
def primeDef_232 (p : ℕ) [Fact p.Prime] (i j : ℕ) : MatrixLinearNs2728 p := IsMatrixLinearEventuallyPred18 (Equiv.swap i j) (prime_eventually_lem_8 i j)
@[simp] theorem matrix_linear_eq_lem_7648 (σ h n) : (IsMatrixLinearEventuallyPred18 (p := p) σ h).1 (e p n) = e p (σ n) :=
  Finsupp.domLCongr_single σ n (1 : ZMod p)
@[simp] theorem zmod_eq_lem_754 (σ h n) : IsAbsZmodEqPred2 (IsMatrixLinearEventuallyPred18 (p := p) σ h) (IsZmodEventuallyPred p n) = IsZmodEventuallyPred p (σ n) :=
  matrix_linear_eq_lem_13720 fun m => by simp only [matrix_linear_eq_lem_7648, matrix_linear_eq_lem_896, σ.injective.eq_iff]
def zmodDef_72 (ι : ℕ ↪ ℕ) : ArtinGaloisStruct14 p →ₗ[ZMod p] ArtinGaloisStruct14 p := Finsupp.lmapDomain _ _ ι
def matrixLinearDef_1534 (ι : ℕ ↪ ℕ) (φ : PolynomialRingsNs232 p) : PolynomialRingsNs232 p := φ ∘ₗ Finsupp.lcomapDomain ι ι.injective
def matrixLinearDef_636 : ℕ ↪ ℕ := ⟨Nat.succ, Nat.succ_injective⟩
@[simp] theorem zmod_eq_lem_886 (n : ℕ) : matrixLinearDef_636 n = n + 1 := rfl
private def zmodDef_328 (ι : ℕ ↪ ℕ) : ArtinGaloisStruct14 p →ₗ[ZMod p] ArtinGaloisStruct14 p := Finsupp.lcomapDomain ι ι.injective
private theorem matrix_linear_eq_lem_3668 (ι : ℕ ↪ ℕ) (v : ArtinGaloisStruct14 p) (n : ℕ) : zmodDef_328 ι v n = v (ι n) := rfl
private theorem matrix_linear_eq_zero_lem_8 (ι : ℕ ↪ ℕ) (v : ArtinGaloisStruct14 p) : zmodDef_328 ι (zmodDef_72 ι v) = v := by
  ext n; rw [matrix_linear_eq_lem_3668]; exact Finsupp.mapDomain_apply_of_injective ι.injective v n
private theorem matrix_linear_eq_zero_lem_804 (ι : ℕ ↪ ℕ) {n : ℕ} (h : n ∉ Set.range ι) : zmodDef_328 ι (e p n) = 0 := by
  ext m; rw [matrix_linear_eq_lem_3668, e, Finsupp.single_apply, ite_eq_right fun hm => h ⟨m, hm.symm⟩]; rfl
private theorem matrix_linear_eq_zero_lem_826 (ι : ℕ ↪ ℕ) (φ : PolynomialRingsNs232 p) (v : ArtinGaloisStruct14 p) : matrixLinearDef_1534 ι φ v = φ (zmodDef_328 ι v) := rfl
private theorem matrix_linear_eq_zero_lem_56 (ι : ℕ ↪ ℕ) (φ : PolynomialRingsNs232 p) {n : ℕ} (h : n ∉ Set.range ι) : matrixLinearDef_1534 ι φ (e p n) = 0
    := by rw [matrix_linear_eq_zero_lem_826, matrix_linear_eq_zero_lem_804 ι h, map_zero]
private theorem matrix_linear_eventually_lem_130 (ι : ℕ ↪ ℕ) {n : ℕ} (h : n ∉ Set.range ι) (v : ArtinGaloisStruct14 p) : IsZmodEventuallyPred p n (zmodDef_72 ι
    v) = 0 := Finsupp.mapDomain_of_notMem_range _ _ h
private theorem matrix_linear_eventually_lem_158 (ι : ℕ ↪ ℕ) {P : ℕ → Prop} (h : ∀ᶠ n in atTop, P (ι n))
    (h' : ∀ n ∉ Set.range ι, P n) : ∀ᶠ n in atTop, P n := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 h
  refine Filter.eventually_atTop.2 ⟨(Finset.range N).sup ι + 1, fun m hm => ?_⟩
  by_cases hr : m ∈ Set.range ι
  · obtain ⟨k, rfl⟩ := hr
    refine hN k (not_lt.1 fun hk => ?_)
    have := Finset.le_sup (f := (ι : ℕ → ℕ)) (Finset.mem_range.2 hk); omega
  · exact h' m hr
@[simp] theorem matrix_linear_eq_lem_4856 (ι : ℕ ↪ ℕ) (n) : zmodDef_72 ι (e p n) = e p (ι n) := Finsupp.mapDomain_single
@[simp] theorem matrix_linear_eq_lem_5900 (ι : ℕ ↪ ℕ) (n) : matrixLinearDef_1534 ι (IsZmodEventuallyPred p n) = IsZmodEventuallyPred p (ι n) :=
  LinearMap.ext fun v => by rw [matrix_linear_eq_zero_lem_826, zmod_eq_lem_512, zmod_eq_lem_512, matrix_linear_eq_lem_3668]
@[simp] theorem inj_eq_lem_268 (ι : ℕ ↪ ℕ) (φ : PolynomialRingsNs232 p) (v) : matrixLinearDef_1534 ι φ (zmodDef_72 ι v) = φ v := by
  rw [matrix_linear_eq_zero_lem_826, matrix_linear_eq_zero_lem_8]
theorem inj_eq_lem_320 (ι : ℕ ↪ ℕ) : Function.Injective (zmodDef_72 (p := p) ι) :=
  fun v w hvw => by rw [← matrix_linear_eq_zero_lem_8 ι v, hvw, matrix_linear_eq_zero_lem_8]
theorem MatrixLinearNs2146.matrixLinearDef_1534 {φ : PolynomialRingsNs232 p} (h : MatrixLinearNs2146 p φ) (ι : ℕ ↪ ℕ) : MatrixLinearNs2146 p (matrixLinearDef_1534 ι φ) := by
  refine ⟨fun h0 => h.1 (LinearMap.ext fun v => ?_),
    matrix_linear_eventually_lem_158 ι ?_ fun n hn => matrix_linear_eq_zero_lem_56 ι φ hn⟩
  · rw [← inj_eq_lem_268 ι φ v, h0]; rfl
  · filter_upwards [h.2] with n hn
    rw [← matrix_linear_eq_lem_4856, inj_eq_lem_268, hn]
theorem matrix_linear_eq_lem_2288 (ι : ℕ ↪ ℕ) : ∃ ρ : MatrixLinearNs2728 p →* MatrixLinearNs2728 p, ∀ g,
    (∀ v, (ρ g).1 (zmodDef_72 ι v) = zmodDef_72 ι (g.1 v)) ∧ ∀ n ∉ Set.range ι, (ρ g).1 (e p n) = e p n := by
  obtain ⟨ρ₀, h_le_hyp_2296⟩ := CoreArithmeticNs1198.matrix_linear_eq_lem_7872 (K := ZMod p) (inc := zmodDef_72 (p := p) ι)
    (pr := zmodDef_328 ι) (matrix_linear_eq_zero_lem_8 ι)
  have hfix : ∀ (g : ArtinGaloisStruct14 p ≃ₗ[ZMod p] ArtinGaloisStruct14 p) n, n ∉ Set.range ι → ρ₀ g (e p n) = e p n :=
    fun g n hn => by
      rw [h_le_hyp_2296, matrix_linear_eq_zero_lem_804 ι hn]; simp
  have mvpoly_poly_ideal_exists_lem_42 : ∀ (g : ArtinGaloisStruct14 p ≃ₗ[ZMod p] ArtinGaloisStruct14 p) v, ρ₀ g (zmodDef_72 ι v) = zmodDef_72 ι (g v) := fun g v => by
    rw [h_le_hyp_2296, matrix_linear_eq_zero_lem_8, ← map_add, add_sub_cancel]
  have hmem : ∀ g : MatrixLinearNs2728 p, ρ₀ g.1 ∈ MatrixLinearNs2728 p := fun g => by
    have hg : ∀ᶠ n in atTop, g.1 (e p n) = e p n := g.2; show ∀ᶠ n in atTop, ρ₀ g.1 (e p n) = e p n
    refine matrix_linear_eventually_lem_158 ι ?_ fun n hn => hfix _ n hn; filter_upwards [hg] with n hn
    rw [← matrix_linear_eq_lem_4856, mvpoly_poly_ideal_exists_lem_42, hn]
  exact ⟨(ρ₀.comp (MatrixLinearNs2728 p).subtype).codRestrict (MatrixLinearNs2728 p) hmem,
    fun g => ⟨fun v => mvpoly_poly_ideal_exists_lem_42 g.1 v, fun n hn => hfix g.1 n hn⟩⟩
def polynomial_rings_eq_lem_944 (p : ℕ) [Fact p.Prime] (ι : ℕ ↪ ℕ) : MatrixLinearNs2728 p →* MatrixLinearNs2728 p := (matrix_linear_eq_lem_2288 ι).choose
theorem matrix_linear_eq_lem_5276 (ι : ℕ ↪ ℕ) (g : MatrixLinearNs2728 p) (v) : (polynomial_rings_eq_lem_944 p ι g).1 (zmodDef_72 ι v) = zmodDef_72 ι (g.1 v) :=
  ((matrix_linear_eq_lem_2288 ι).choose_spec g).1 v
theorem matrix_linear_eq_lem_11764 (ι : ℕ ↪ ℕ) (g : MatrixLinearNs2728 p) {n} (h : n ∉ Set.range ι) : (polynomial_rings_eq_lem_944 p ι g).1 (e p n) = e p n
    := ((matrix_linear_eq_lem_2288 ι).choose_spec g).2 n h
theorem matrix_linear_mem_lem_342 (ι : ℕ ↪ ℕ) (g : MatrixLinearNs2728 p) (φ) : IsAbsZmodEqPred2 (polynomial_rings_eq_lem_944 p ι g) (matrixLinearDef_1534 ι φ) = matrixLinearDef_1534 ι (IsAbsZmodEqPred2 g φ)
    := by
  refine matrix_linear_eq_lem_13720 fun n => ?_; by_cases hn : n ∈ Set.range ι
  · obtain ⟨k, rfl⟩ := hn
    rw [← matrix_linear_eq_lem_4856, matrix_linear_eq_lem_5276, inj_eq_lem_268, inj_eq_lem_268, matrix_linear_iff_lem_628, LinearEquiv.symm_apply_apply]
  · rw [matrix_linear_eq_lem_11764 ι g hn, matrix_linear_eq_zero_lem_56 ι _ hn, matrix_linear_eq_zero_lem_56 ι _ hn]
theorem matrix_linear_eq_lem_11004 (ι : ℕ ↪ ℕ) (g : MatrixLinearNs2728 p) {n} (h : n ∉ Set.range ι) :
    IsAbsZmodEqPred2 (polynomial_rings_eq_lem_944 p ι g) (IsZmodEventuallyPred p n) = IsZmodEventuallyPred p n := by
  refine matrix_linear_eq_lem_13720 fun m => ?_; by_cases hm : m ∈ Set.range ι
  · obtain ⟨k, rfl⟩ := hm; rw [← matrix_linear_eq_lem_4856, matrix_linear_eq_lem_5276, matrix_linear_eventually_lem_130 ι h, matrix_linear_eventually_lem_130 ι h]
  · rw [matrix_linear_eq_lem_11764 ι g hm]
private theorem matrix_linear_eq_lem_3326 {ι : ℕ ↪ ℕ} {g h : MatrixLinearNs2728 p} (h₁ : ∀ n, h.1 (e p (ι n)) = zmodDef_72 ι (g.1 (e p n)))
    (h₂ : ∀ n ∉ Set.range ι, h.1 (e p n) = e p n) : polynomial_rings_eq_lem_944 p ι g = h := by
  refine MatrixLinearNs2728.matrix_linear_eq_of_zmod_lem_64 fun n => ?_; by_cases hn : n ∈ Set.range ι
  · obtain ⟨k, rfl⟩ := hn; rw [h₁, ← matrix_linear_eq_lem_4856, matrix_linear_eq_lem_5276]
  · rw [matrix_linear_eq_lem_11764 ι g hn, h₂ n hn]
theorem matrix_linear_iff_lem_708 (ι : ℕ ↪ ℕ) (i j) : polynomial_rings_eq_lem_944 p ι (primeDef_232 p i j) = primeDef_232 p (ι i) (ι j) := by
  refine matrix_linear_eq_lem_3326 (fun n => ?_) fun n hn => ?_
  · rw [primeDef_232, primeDef_232, matrix_linear_eq_lem_7648, matrix_linear_eq_lem_7648, matrix_linear_eq_lem_4856, ι.injective.swap_apply]
  · rw [primeDef_232, matrix_linear_eq_lem_7648, Equiv.swap_apply_of_ne_of_ne (fun h => hn ⟨i, h.symm⟩)
      (fun h => hn ⟨j, h.symm⟩)]
private theorem matrix_linear_iff_lem_724 {n : ℕ} : n ∉ Set.range matrixLinearDef_636 ↔ n = 0 := by
  constructor
  · intro h
    by_contra h0; exact h ⟨n - 1, by rw [zmod_eq_lem_886]; omega⟩
  · rintro rfl ⟨k, hk⟩; rw [zmod_eq_lem_886] at hk; omega
private theorem abs_exists_lem_280 {v : ArtinGaloisStruct14 p} (h : IsZmodEventuallyPred p 0 v = 0) : zmodDef_72 matrixLinearDef_636 (zmodDef_328 matrixLinearDef_636 v) = v := by
  ext n; rcases n with _ | k
  · show IsZmodEventuallyPred p 0 (zmodDef_72 matrixLinearDef_636 (zmodDef_328 matrixLinearDef_636 v)) = IsZmodEventuallyPred p 0 v
    rw [matrix_linear_eventually_lem_130 matrixLinearDef_636 (matrix_linear_iff_lem_724.2 rfl), h]
  · exact Finsupp.mapDomain_apply_of_injective matrixLinearDef_636.injective _ k
theorem matrix_linear_exists_lem_1080 (g : MatrixLinearNs2728 p) (h : g.1 (e p 0) = e p 0) (h' : IsAbsZmodEqPred2 g (IsZmodEventuallyPred p 0) = IsZmodEventuallyPred
    p 0) :
    ∃ g', polynomial_rings_eq_lem_944 p matrixLinearDef_636 g' = g := by
  have hk : ∀ v, IsZmodEventuallyPred p 0 (g.1 v) = IsZmodEventuallyPred p 0 v := matrix_linear_iff_lem_446.1 h'
  have hk' : ∀ v, IsZmodEventuallyPred p 0 (g.1.symm v) = IsZmodEventuallyPred p 0 v := fun v => by
    rw [← hk, LinearEquiv.apply_symm_apply]
  have h0 : (0 : ℕ) ∉ Set.range matrixLinearDef_636 := matrix_linear_iff_lem_724.2 rfl
  have mvpoly_poly_ideal_exists_lem_42 : ∀ v, zmodDef_72 matrixLinearDef_636 (zmodDef_328 matrixLinearDef_636 (g.1 (zmodDef_72 matrixLinearDef_636 v))) = g.1 (zmodDef_72 matrixLinearDef_636 v) := fun v =>
    abs_exists_lem_280 (by rw [hk, matrix_linear_eventually_lem_130 matrixLinearDef_636 h0])
  have h_eq_hyp_8056 : ∀ v, zmodDef_72 matrixLinearDef_636 (zmodDef_328 matrixLinearDef_636 (g.1.symm (zmodDef_72 matrixLinearDef_636 v))) = g.1.symm (zmodDef_72 matrixLinearDef_636 v) := fun v =>
    abs_exists_lem_280 (by rw [hk', matrix_linear_eventually_lem_130 matrixLinearDef_636 h0])
  let L : ArtinGaloisStruct14 p ≃ₗ[ZMod p] ArtinGaloisStruct14 p := LinearEquiv.ofLinearMap
    (zmodDef_328 matrixLinearDef_636 ∘ₗ g.1.toLinearMap ∘ₗ zmodDef_72 matrixLinearDef_636) (zmodDef_328 matrixLinearDef_636 ∘ₗ g.1.symm.toLinearMap ∘ₗ zmodDef_72 matrixLinearDef_636)
    (LinearMap.ext fun v => by
      simp [h_eq_hyp_8056, matrix_linear_eq_zero_lem_8])
    (LinearMap.ext fun v => by
      simp [mvpoly_poly_ideal_exists_lem_42, matrix_linear_eq_zero_lem_8])
  have hmem : L ∈ MatrixLinearNs2728 p := by
    have hg : ∀ᶠ n in atTop, g.1 (e p n) = e p n := g.2; show ∀ᶠ n in atTop, L (e p n) = e p n
    filter_upwards [(Filter.tendsto_add_atTop_nat 1).eventually hg] with n hn
    show zmodDef_328 matrixLinearDef_636 (g.1 (zmodDef_72 matrixLinearDef_636 (e p n))) = e p n
    rw [matrix_linear_eq_lem_4856, zmod_eq_lem_886, hn, ← zmod_eq_lem_886, ← matrix_linear_eq_lem_4856, matrix_linear_eq_zero_lem_8]
  refine ⟨⟨L, hmem⟩, matrix_linear_eq_lem_3326 (fun n => ?_) fun n hn => ?_⟩
  · show g.1 (e p (matrixLinearDef_636 n)) = zmodDef_72 matrixLinearDef_636 (zmodDef_328 matrixLinearDef_636 (g.1 (zmodDef_72 matrixLinearDef_636 (e p n)))); rw [mvpoly_poly_ideal_exists_lem_42, matrix_linear_eq_lem_4856]
  · rw [matrix_linear_iff_lem_724.1 hn]; exact h
private theorem matrix_linear_eventually_lem_138 (ι : ℕ ↪ ℕ) (n : ℕ) :
    ∃ σ : Equiv.Perm ℕ, (∀ᶠ m in atTop, σ m = m) ∧ ∀ i < n, σ i = ι i := by
  induction n with
  | zero => exact ⟨1, Filter.Eventually.of_forall fun _ => rfl, fun i hi => absurd hi
      (Nat.not_lt_zero _)⟩
  | succ n ih =>
    obtain ⟨σ, hσ, h_step_hyp_37268⟩ := ih; refine ⟨Equiv.swap (σ n) (ι n) * σ, ?_, fun i hi => ?_⟩
    · filter_upwards [hσ, prime_eventually_lem_8 (σ n) (ι n)] with x h1 h2
      rw [Equiv.Perm.mul_apply, h1, h2]
    · rw [Equiv.Perm.mul_apply]
      by_cases core_arithmetic_prop_lem_2620 : i < n
      · rw [h_step_hyp_37268 i core_arithmetic_prop_lem_2620]
        refine Equiv.swap_apply_of_ne_of_ne ?_ (ι.injective.ne (by omega)); rw [← h_step_hyp_37268 i core_arithmetic_prop_lem_2620]
        exact σ.injective.ne (by omega)
      · obtain rfl : i = n := by omega
        exact Equiv.swap_apply_left _ _
private theorem matrix_linear_exists_lem_34 {ι : ℕ ↪ ℕ} {n : ℕ} {σ : Equiv.Perm ℕ} (hσ : ∀ i < n, σ i = ι i) {k : ℕ}
    (hk : n ≤ k) :
    σ k ∉ Set.range ι ∨ ∃ j ≥ n, σ k = ι j := by
  by_cases h : σ k ∈ Set.range ι
  · obtain ⟨j, hj⟩ := h
    refine Or.inr ⟨j, not_lt.1 fun hjn => ?_, hj.symm⟩
    have := σ.injective (hj.symm.trans (hσ j hjn).symm); omega
  · exact Or.inl h
private theorem matrix_linear_eq_lem_4034 {ι : ℕ ↪ ℕ} {n : ℕ} {σ : Equiv.Perm ℕ} (hfin) (hσ : ∀ i < n, σ i = ι i)
    {v : ArtinGaloisStruct14 p}
    (core_arithmetic_eq_lem_15176 : ∀ m ≥ n, v m = 0) : (IsMatrixLinearEventuallyPred18 σ hfin).1 v = zmodDef_72 ι v := by
  have hsupp : ∀ m ∈ v.support, m < n := fun m hm => by
    by_contra h; exact (Finsupp.mem_support_iff.1 hm) (core_arithmetic_eq_lem_15176 m (by omega))
  have hv' : v = v.sum fun m c => c • e p m :=
    (Finsupp.sum_single v).symm.trans (by simp only [e, Finsupp.smul_single_one])
  rw [hv', Finsupp.sum, map_sum, map_sum]; refine Finset.sum_congr rfl fun m hm => ?_
  rw [map_smul, map_smul, matrix_linear_eq_lem_7648, matrix_linear_eq_lem_4856, hσ m (hsupp m hm)]
theorem witt_subspace_le_of_matrix_zmod_lem (ι : ℕ ↪ ℕ) : ∃ c : ℕ → MatrixLinearNs2728 p, (∀ v, ∀ᶠ n in atTop, (c n).1 v = zmodDef_72 ι v) ∧
    (∀ φ, MatrixLinearNs2146 p φ → ∀ᶠ n in atTop, IsAbsZmodEqPred2 (c n) φ = matrixLinearDef_1534 ι φ) ∧
    (∀ g, ∀ᶠ n in atTop, c n * g * (c n)⁻¹ = polynomial_rings_eq_lem_944 p ι g) ∧
    ∀ m ∉ Set.range ι, ∃ f : ℕ → ℕ, Tendsto f atTop atTop ∧
      ∀ n, (c n).1 (e p (f n)) = e p m ∧ IsAbsZmodEqPred2 (c n) (IsZmodEventuallyPred p (f n)) = IsZmodEventuallyPred p m := by
  choose σ h_step_hyp_56746 hσ using matrix_linear_eventually_lem_138 ι
  have hinv : ∀ n x, (IsMatrixLinearEventuallyPred18 (p := p) (σ n) (h_step_hyp_56746 n))⁻¹.1 (e p x) = e p ((σ n).symm x) := by
    intro n x; show (IsMatrixLinearEventuallyPred18 (σ n) (h_step_hyp_56746 n)).1.symm (e p x) = _
    rw [LinearEquiv.symm_apply_eq, matrix_linear_eq_lem_7648, Equiv.apply_symm_apply]
  have h_norm_le_hyp_172 : ∀ n x, x < n → (σ n).symm (ι x) = x := fun n x hx => by
    rw [← hσ n x hx, Equiv.symm_apply_apply]
  have hout : ∀ n m, m ∉ Set.range ι → n ≤ (σ n).symm m := fun n m hm => by
    by_contra hk; have := hσ n _ (not_le.1 hk)
    rw [Equiv.apply_symm_apply] at this; exact hm ⟨_, this.symm⟩
  refine ⟨fun n => IsMatrixLinearEventuallyPred18 (σ n) (h_step_hyp_56746 n), fun v => ?_, fun φ hφ => ?_, fun g => ?_, fun m hm => ?_⟩
  · obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (matrix_linear_eventually_lem_168 v)
    exact Filter.eventually_atTop.2
      ⟨N, fun n hn => matrix_linear_eq_lem_4034 (h_step_hyp_56746 n) (hσ n) fun m hm => hN m (by omega)⟩
  · obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hφ.2
    refine Filter.eventually_atTop.2 ⟨N, fun n hn => matrix_linear_eq_lem_13720 fun m => ?_⟩; rw [matrix_linear_eq_lem_7648]
    by_cases hm : m < n
    · rw [hσ n m hm, ← matrix_linear_eq_lem_4856, inj_eq_lem_268]
    · rcases matrix_linear_exists_lem_34 (hσ n) (not_lt.1 hm) with h | ⟨j, hj, h⟩
      · rw [matrix_linear_eq_zero_lem_56 ι φ h, hN m (by omega)]
      · rw [h, ← matrix_linear_eq_lem_4856, inj_eq_lem_268, hN m (by omega), hN j (by omega)]
  · have hg : ∀ᶠ n in atTop, g.1 (e p n) = e p n := g.2
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hg
    obtain ⟨M, hM⟩ := Filter.eventually_atTop.1
      (Filter.eventually_all.2 fun k : Fin N => matrix_linear_eventually_lem_168 (g.1 (e p k)))
    filter_upwards [Filter.eventually_ge_atTop (N + M)] with n hn
    have hsupp : ∀ m < n, ∀ x ≥ n, g.1 (e p m) x = 0 := fun m hm x hx => by
      rcases lt_or_ge m N with hmN | hmN
      · exact (hM x (by omega) ⟨m, hmN⟩ : g.1 (e p m) x = 0)
      · rw [hN m hmN, e, Finsupp.single_apply]
        split_ifs <;> first | rfl | (exfalso; omega)
    refine (matrix_linear_eq_lem_3326 (fun m => ?_) fun m hm => ?_).symm
    · show (IsMatrixLinearEventuallyPred18 (σ n) (h_step_hyp_56746 n)).1 (g.1 ((IsMatrixLinearEventuallyPred18 (σ n) (h_step_hyp_56746 n))⁻¹.1 (e p (ι m)))) =
        zmodDef_72 ι (g.1 (e p m))
      rw [hinv]; by_cases hm : m < n
      · rw [h_norm_le_hyp_172 n m hm]; exact matrix_linear_eq_lem_4034 (h_step_hyp_56746 n) (hσ n) (hsupp m hm)
      · have hk : n ≤ (σ n).symm (ι m) := by
          by_contra hk; have := hσ n _ (not_le.1 hk); rw [Equiv.apply_symm_apply] at this
          have := ι.injective this; omega
        rw [hN ((σ n).symm (ι m)) (by omega), matrix_linear_eq_lem_7648, Equiv.apply_symm_apply, hN m (by omega),
            matrix_linear_eq_lem_4856]
    · show (IsMatrixLinearEventuallyPred18 (σ n) (h_step_hyp_56746 n)).1 (g.1 ((IsMatrixLinearEventuallyPred18 (σ n) (h_step_hyp_56746 n))⁻¹.1 (e p m))) = e p m
      have := hout n m hm; rw [hinv, hN ((σ n).symm m) (by omega), matrix_linear_eq_lem_7648, Equiv.apply_symm_apply]
  · refine ⟨fun n => (σ n).symm m, Filter.tendsto_atTop_mono (fun n => hout n m hm)
      Filter.tendsto_id,
      fun n => ⟨?_, ?_⟩⟩
    · rw [matrix_linear_eq_lem_7648, Equiv.apply_symm_apply]
    · rw [zmod_eq_lem_754, Equiv.apply_symm_apply]
def zmodDef_334 (u : ArtinGaloisStruct14 p) : PolynomialRingsNs232 p := Finsupp.linearCombination (ZMod p) u
private theorem inj_eq_lem_292 (u : ArtinGaloisStruct14 p) (n : ℕ) : zmodDef_334 u (e p n) = u n := by
  show Finsupp.linearCombination (ZMod p) u (Finsupp.single n 1) = u n
  rw [Finsupp.linearCombination_single, one_smul]
private theorem inj_eq_zero_lem_40 : Function.Injective (zmodDef_334 (p := p)) := by
  intro u w h; refine Finsupp.ext fun n => ?_; have := LinearMap.congr_fun h (e p n)
  rwa [inj_eq_lem_292, inj_eq_lem_292] at this
private theorem matrix_linear_eventually_lem_100 : zmodDef_334 (0 : ArtinGaloisStruct14 p) = 0 := matrix_linear_eq_of_zmod_lem_64 fun n => by simp [inj_eq_lem_292]
private theorem matrix_linear_exists_lem_1526 {φ : PolynomialRingsNs232 p} (h : ∀ᶠ n in atTop, φ (e p n) = 0) : ∃ u, zmodDef_334 u =
    φ := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 h
  refine ⟨Finsupp.ofSupportFinite (fun n => φ (e p n))
    ((Set.finite_Iio N).subset fun n hn => ?_), matrix_linear_eq_of_zmod_lem_64 fun n => ?_⟩
  · by_contra h'
    exact hn (hN n (by simpa using h'))
  · rw [inj_eq_lem_292]; rfl
theorem matrix_linear_eq_lem_12126 (φ : PolynomialRingsNs232 p) : ∃ u : ArtinGaloisStruct14 p, MatrixLinearNs2146 p φ → zmodDef_334 u = φ := by
  by_cases h : MatrixLinearNs2146 p φ
  · obtain ⟨u, hu⟩ := matrix_linear_exists_lem_1526 h.2; exact ⟨u, fun _ => hu⟩
  · exact ⟨0, fun h' => absurd h' h⟩
def matrixLinearDef_976 (φ : PolynomialRingsNs232 p) : ArtinGaloisStruct14 p := (matrix_linear_eq_lem_12126 φ).choose
theorem matrix_linear_ne_zero_lem_460 {φ : PolynomialRingsNs232 p} (h : MatrixLinearNs2146 p φ) : zmodDef_334 (matrixLinearDef_976 φ) = φ :=
  (matrix_linear_eq_lem_12126 φ).choose_spec h
theorem matrix_linear_ne_zero_lem_766 {u : ArtinGaloisStruct14 p} (h : u ≠ 0) : MatrixLinearNs2146 p (zmodDef_334 u) := by
  refine ⟨fun h0 => h (inj_eq_zero_lem_40 (h0.trans matrix_linear_eventually_lem_100.symm)), ?_⟩
  exact (matrix_linear_eventually_lem_168 u).mono fun n hn => by rw [inj_eq_lem_292, hn]
theorem matrix_linear_ne_zero_lem_380 {u : ArtinGaloisStruct14 p} (h : u ≠ 0) : matrixLinearDef_976 (zmodDef_334 u) = u :=
  inj_eq_zero_lem_40 (matrix_linear_ne_zero_lem_460 (matrix_linear_ne_zero_lem_766 h))
theorem matrix_linear_ne_zero_lem_390 {φ : PolynomialRingsNs232 p} (h : MatrixLinearNs2146 p φ) : matrixLinearDef_976 φ ≠ 0 :=
  fun h0 => h.1 (by rw [← matrix_linear_ne_zero_lem_460 h, h0, matrix_linear_eventually_lem_100])
theorem zmod_eq_lem_382 (u v : ArtinGaloisStruct14 p) : zmodDef_334 (u + v) = zmodDef_334 u + zmodDef_334 v :=
  matrix_linear_eq_of_zmod_lem_64 fun n => by
    rw [LinearMap.add_apply, inj_eq_lem_292, inj_eq_lem_292, inj_eq_lem_292, Finsupp.add_apply]
theorem matrix_linear_eq_of_zmod_lem_158 (c : ZMod p) (u : ArtinGaloisStruct14 p) : zmodDef_334 (c • u) = c • zmodDef_334 u :=
  matrix_linear_eq_of_zmod_lem_64 fun n => by
    rw [LinearMap.smul_apply, inj_eq_lem_292, inj_eq_lem_292, Finsupp.smul_apply]
@[simp] theorem zmod_eq_lem_1004 (n) : zmodDef_334 (e p n) = IsZmodEventuallyPred p n :=
  matrix_linear_eq_of_zmod_lem_64 fun m => by rw [inj_eq_lem_292, matrix_linear_eq_lem_896, e, Finsupp.single_apply]
private def zmodDef_380 : ArtinGaloisStruct14 p →ₗ[ZMod p] PolynomialRingsNs232 p where
  toFun := zmodDef_334
  map_add' := zmod_eq_lem_382
  map_smul' := matrix_linear_eq_of_zmod_lem_158
theorem matrix_linear_eq_lem_3474 (u v : ArtinGaloisStruct14 p) : zmodDef_334 u v = zmodDef_334 v u := by
  refine LinearMap.congr_fun
    (matrix_linear_eq_of_zmod_lem_64 (f := zmodDef_334 u) (g := LinearMap.applyₗ u ∘ₗ zmodDef_380) fun n => ?_) v
  rw [inj_eq_lem_292]; show u n = zmodDef_334 (e p n) u; rw [zmod_eq_lem_1004, zmod_eq_lem_512]
@[simp] theorem matrix_linear_eq_lem_8736 (n) : matrixLinearDef_976 (IsZmodEventuallyPred p n) = e p n := by
  rw [← zmod_eq_lem_1004, matrix_linear_ne_zero_lem_380 (matrix_linear_ne_zero_lem n)]
theorem matrix_linear_mem_lem_636 (ι : ℕ ↪ ℕ) (u : ArtinGaloisStruct14 p) : zmodDef_334 (zmodDef_72 ι u) = matrixLinearDef_1534 ι (zmodDef_334 u) := by
  refine matrix_linear_eq_of_zmod_lem_64 fun m => ?_; rw [inj_eq_lem_292]; by_cases hm : m ∈ Set.range ι
  · obtain ⟨k, rfl⟩ := hm
    rw [← matrix_linear_eq_lem_4856, inj_eq_lem_268, inj_eq_lem_292]; exact Finsupp.mapDomain_apply_of_injective ι.injective u k
  · rw [matrix_linear_eq_zero_lem_56 ι _ hm]; exact matrix_linear_eventually_lem_130 ι hm u
private theorem zmod_eq_lem_442 (g : MatrixLinearNs2728 p) :
    ∃ T : ArtinGaloisStruct14 p →ₗ[ZMod p] ArtinGaloisStruct14 p, ∀ v, zmodDef_334 (T v) = IsAbsZmodEqPred2 g (zmodDef_334 v) := by
  let T : ArtinGaloisStruct14 p →ₗ[ZMod p] ArtinGaloisStruct14 p :=
    Finsupp.linearCombination (ZMod p) fun n => matrixLinearDef_976 (IsAbsZmodEqPred2 g (IsZmodEventuallyPred p n))
  have key : zmodDef_380 ∘ₗ T = g.1.symm.toLinearMap.dualMap ∘ₗ zmodDef_380 := matrix_linear_eq_of_zmod_lem_64 fun n => by
    show zmodDef_334 (T (e p n)) = IsAbsZmodEqPred2 g (zmodDef_334 (e p n))
    have hT : T (e p n) = matrixLinearDef_976 (IsAbsZmodEqPred2 g (IsZmodEventuallyPred p n)) := by
      simp only [T, e, Finsupp.linearCombination_single, one_smul]
    rw [hT, matrix_linear_ne_zero_lem_460 ((convex_measure_eq_lem_5268 n).IsAbsZmodEqPred2 g), zmod_eq_lem_1004]
  exact ⟨T, fun v => LinearMap.congr_fun key v⟩
theorem matrix_linear_eq_lem_10528 : ∃ τ : MatrixLinearNs2728 p →* MatrixLinearNs2728 p, ∀ g u, IsAbsZmodEqPred2 (τ g) (zmodDef_334 u) = zmodDef_334 (g.1 u) := by
  choose T hT using fun g : MatrixLinearNs2728 p => zmod_eq_lem_442 g
  have h_inj_hyp_76 : ∀ g v w, zmodDef_334 v = IsAbsZmodEqPred2 g (zmodDef_334 w) → T g w = v := fun g v w h =>
    inj_eq_zero_lem_40 ((hT g w).trans h.symm)
  have hmul : ∀ g h v, T (g * h) v = T g (T h v) := fun g h v =>
    h_inj_hyp_76 _ _ _ (by rw [hT, hT, matrix_linear_eventually_lem_46])
  have matrix_linear_le_lem_796 : ∀ v, T 1 v = v := fun v => h_inj_hyp_76 1 v v (LinearMap.ext fun _ => rfl)
  let E : MatrixLinearNs2728 p → (ArtinGaloisStruct14 p ≃ₗ[ZMod p] ArtinGaloisStruct14 p) := fun g => LinearEquiv.ofLinearMap (T g) (T g⁻¹)
    (LinearMap.ext fun v => by
      rw [LinearMap.comp_apply, ← hmul, mul_inv_cancel, matrix_linear_le_lem_796, LinearMap.id_apply])
    (LinearMap.ext fun v => by
      rw [LinearMap.comp_apply, ← hmul, inv_mul_cancel, matrix_linear_le_lem_796, LinearMap.id_apply])
  have hmem : ∀ g, E g ∈ MatrixLinearNs2728 p := fun g => by
    show ∀ᶠ n in atTop, T g (e p n) = e p n; filter_upwards [MatrixLinearNs2728.matrix_linear_eventually_lem_62 g] with n hn
    exact h_inj_hyp_76 _ _ _ (by rw [zmod_eq_lem_1004, hn])
  refine ⟨{ toFun := fun g => ⟨E g, hmem g⟩
            map_one' := Subtype.ext (LinearEquiv.ext fun v => matrix_linear_le_lem_796 v)
            map_mul' := fun g h => Subtype.ext (LinearEquiv.ext fun v => hmul g h v) },
    fun g u => matrix_linear_iff_lem_446.2 fun w => ?_⟩
  show zmodDef_334 (g.1 u) (T g w) = zmodDef_334 u w
  rw [matrix_linear_eq_lem_3474, hT, matrix_linear_iff_lem_628, LinearEquiv.symm_apply_apply, matrix_linear_eq_lem_3474]
def tau_2 (p : ℕ) [Fact p.Prime] : MatrixLinearNs2728 p →* MatrixLinearNs2728 p := matrix_linear_eq_lem_10528.choose
theorem matrix_linear_eq_lem_4044 (g : MatrixLinearNs2728 p) (u) : IsAbsZmodEqPred2 (tau_2 p g) (zmodDef_334 u) = zmodDef_334 (g.1 u) :=
  matrix_linear_eq_lem_10528.choose_spec g u
private theorem matrix_linear_eq_lem_12520 (g : MatrixLinearNs2728 p) (v) : zmodDef_334 ((tau_2 p g).1 v) = IsAbsZmodEqPred2 g (zmodDef_334 v) := by
  refine LinearMap.ext fun w => ?_; have := matrix_linear_iff_lem_446.1 (matrix_linear_eq_lem_4044 g (g.1.symm w)) v
  rw [LinearEquiv.apply_symm_apply] at this; rw [matrix_linear_eq_lem_3474, this, matrix_linear_eq_lem_3474, matrix_linear_iff_lem_628]
private theorem matrix_log_prime_ne_lem {g h : MatrixLinearNs2728 p} (H : ∀ n, IsAbsZmodEqPred2 g (IsZmodEventuallyPred p n) = zmodDef_334 (h.1 (e p n))) : tau_2 p
    g = h := by
  refine MatrixLinearNs2728.matrix_linear_eq_of_zmod_lem_64 fun n => inj_eq_zero_lem_40 ?_; rw [matrix_linear_eq_lem_12520, zmod_eq_lem_1004, H]
theorem matrix_linear_eq_lem_12294 (g : MatrixLinearNs2728 p) : tau_2 p (tau_2 p g) = g := matrix_log_prime_ne_lem fun n => by rw [← zmod_eq_lem_1004, matrix_linear_eq_lem_4044]
theorem matrix_linear_eq_lem_8864 (g : MatrixLinearNs2728 p) {φ} (h : MatrixLinearNs2146 p φ) : (tau_2 p g).1 (matrixLinearDef_976 φ) = matrixLinearDef_976 (IsAbsZmodEqPred2 g φ) :=
  inj_eq_zero_lem_40 (by rw [matrix_linear_eq_lem_12520, matrix_linear_ne_zero_lem_460 h, matrix_linear_ne_zero_lem_460 (h.IsAbsZmodEqPred2 g)])
theorem matrix_linear_mem_lem_2100 (ι : ℕ ↪ ℕ) (g : MatrixLinearNs2728 p) : tau_2 p (polynomial_rings_eq_lem_944 p ι g) = polynomial_rings_eq_lem_944 p ι (tau_2 p g) := by
  refine matrix_log_prime_ne_lem fun n => ?_; by_cases hn : n ∈ Set.range ι
  · obtain ⟨k, rfl⟩ := hn
    rw [← matrix_linear_eq_lem_5900, matrix_linear_mem_lem_342, ← matrix_linear_eq_lem_4856, matrix_linear_eq_lem_5276, matrix_linear_mem_lem_636, matrix_linear_eq_lem_12520, zmod_eq_lem_1004]
  · rw [matrix_linear_eq_lem_11004 ι g hn, matrix_linear_eq_lem_11764 ι _ hn, zmod_eq_lem_1004]
end PlacedTensorLiouville.MatrixLinearNs370
