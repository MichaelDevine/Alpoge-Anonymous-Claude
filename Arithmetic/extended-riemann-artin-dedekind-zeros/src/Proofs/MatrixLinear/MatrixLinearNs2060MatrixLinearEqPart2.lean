module

public import Proofs.MatrixLinear.MatrixLinearNs370ArtinGaloisStruct14Part2

@[expose] public section

open Filter
namespace PlacedTensorLiouville.MatrixLinearNs370.MatrixLinearNs2060
section Plane
variable {k V X : Type*} [Field k] [AddCommGroup V] [Module k V] {P : Submodule k V}
  {B : V → V → X} (symm : ∀ u v, B u v = B v u)
  (scale : ∀ (c : k) u v, c ≠ 0 → B (c • u) v = B u v)
  (wittSubspaceDef_454 : ∀ u ∈ P, ∀ v ∈ P, LinearIndependent k ![u, v] → B (u + v) v = B u v)
include symm scale wittSubspaceDef_454
theorem matrix_linear_eq_of_lin_indep_lem_18 {u v : V} (hu : u ∈ P) (core_arithmetic_eq_lem_15176 : v ∈ P) (h : LinearIndependent k ![u, v])
    {a : k} (ha : a ≠ 0) (b : k) : B (a • u + b • v) v = B u v := by
  by_cases hb : b = 0
  · rw [hb, zero_smul, add_zero, scale a u v ha]
  calc B (a • u + b • v) v = B (a • u + b • v) (b • v) := by
        rw [symm _ (b • v), scale b v _ hb, symm]
    _ = B (a • u) (b • v) := wittSubspaceDef_454 _ (P.smul_mem a hu) _ (P.smul_mem b core_arithmetic_eq_lem_15176)
        ((LinearIndependent.pair_smul_smul_iff ha.isUnit (Ne.isUnit hb)).2 h)
    _ = B u v := by rw [scale a u _ ha, symm u (b • v), scale b v u hb, symm]
theorem matrix_linear_eq_of_lin_indep_det_lem {u v : V} (hu : u ∈ P) (core_arithmetic_eq_lem_15176 : v ∈ P) (h : LinearIndependent k ![u, v])
    {a b c d : k} (ha : a ≠ 0) (det : a * d ≠ b * c) :
    B (a • u + b • v) (c • u + d • v) = B u v := by
  have hvx : LinearIndependent k ![v, a • u + b • v] := by
    simpa using (LinearIndependent.pair_add_smul_add_smul_iff (0 : k) 1 a b).2
      ⟨h, by simpa using ha.symm⟩
  have e : a • (c • u + d • v) = (a * d - b * c) • v + c • (a • u + b • v) := by module
  calc B (a • u + b • v) (c • u + d • v)
      = B ((a * d - b * c) • v + c • (a • u + b • v)) (a • u + b • v) := by
        rw [← e, scale a _ _ ha, symm]
    _ = B (a • u + b • v) v := by
        rw [matrix_linear_eq_of_lin_indep_lem_18 symm scale wittSubspaceDef_454 core_arithmetic_eq_lem_15176 (P.add_mem (P.smul_mem a hu) (P.smul_mem b core_arithmetic_eq_lem_15176)) hvx
          (sub_ne_zero.mpr det) c, symm]
    _ = B u v := matrix_linear_eq_of_lin_indep_lem_18 symm scale wittSubspaceDef_454 hu core_arithmetic_eq_lem_15176 h ha b
theorem matrix_linear_eq_of_lin_indep_submodule_lem_22 {u v u' v' : V} (hu : u ∈ P) (core_arithmetic_eq_lem_15176 : v ∈ P) (h : LinearIndependent k ![u, v])
    (hs : Submodule.span k {u, v} = Submodule.span k {u', v'}) : B u v = B u' v' := by
  have m : ∀ {x y z w : V}, Submodule.span k {x, y} = Submodule.span k {z, w} →
      ∃ a b c d : k, a • x + b • y = z ∧ c • x + d • y = w := fun {x y z w} hs => by
    have m := fun {q} (hq : q ∈ ({z, w} : Set V)) => Submodule.mem_span_pair.1
      (hs.ge (Submodule.subset_span hq) : q ∈ Submodule.span k {x, y})
    obtain ⟨⟨a, b, h₁⟩, c, d, h₂⟩ := And.intro (m (q := z) (by simp)) (m (q := w) (by simp))
    exact ⟨a, b, c, d, h₁, h₂⟩
  obtain ⟨a, b, c, d, rfl, rfl⟩ := m hs
  obtain ⟨α, β, γ, δ, hα, hγ⟩ := m hs.symm
  have det := ((LinearIndependent.pair_add_smul_add_smul_iff a b c d).1
    ((LinearIndependent.pair_add_smul_add_smul_iff α β γ δ).1 (by rwa [hα, hγ])).1).2
  by_cases ha : a = 0
  · have hbc : b * c ≠ 0 := by simpa [ha] using det.symm
    rw [ha, zero_smul, zero_add, scale b v _ (left_ne_zero_of_mul hbc), symm v,
      matrix_linear_eq_of_lin_indep_lem_18 symm scale wittSubspaceDef_454 hu core_arithmetic_eq_lem_15176 h (right_ne_zero_of_mul hbc) d]
  · exact (matrix_linear_eq_of_lin_indep_det_lem symm scale wittSubspaceDef_454 hu core_arithmetic_eq_lem_15176 h ha det).symm
end Plane
variable {p : ℕ} [Fact p.Prime] {u v : ArtinGaloisStruct14 p} {φ ψ : PolynomialRingsNs232 p}
structure MatrixLinearNs718 (u v : ArtinGaloisStruct14 p) (φ ψ : PolynomialRingsNs232 p) : Prop where
  integrable_eq_fld_4 : MatrixLinearNs2146 p φ
  integrable_eq_fld_2 : MatrixLinearNs2146 p ψ
  val_fld_1588 : φ u ≠ 0
  val_fld_186 : ψ v ≠ 0
  eq₁ : φ v = 0
  eq₂ : ψ u = 0
theorem MatrixLinearNs718.symm (h : MatrixLinearNs718 u v φ ψ) : MatrixLinearNs718 v u ψ φ :=
  ⟨h.integrable_eq_fld_2, h.integrable_eq_fld_4, h.val_fld_186, h.val_fld_1588, h.eq₂, h.eq₁⟩
theorem zmod_ne_lem_68 {i j : ℕ} (h : i ≠ j) : MatrixLinearNs718 (e p i) (e p j) (IsZmodEventuallyPred p i) (IsZmodEventuallyPred p j) :=
  ⟨convex_measure_eq_lem_5268 i, convex_measure_eq_lem_5268 j, by simp, by simp, by simp [h], by simp [Ne.symm h]⟩
theorem submodule_eq_of_zmod_lem {s t : OnePoint (ZMod p)} (h : s ≠ t) :
    MatrixLinearNs718 (absZmodDef_34 s) (absZmodDef_34 t) (absZmodDef_42 t) (absZmodDef_42 s) :=
  ⟨matrix_linear_eq_of_zmod_lem_28 t, matrix_linear_eq_of_zmod_lem_28 s, fun h' => h (matrix_linear_iff_of_zmod_lem_2.mp h').symm,
    fun h' => h (matrix_linear_iff_of_zmod_lem_2.mp h'), matrix_linear_iff_of_zmod_lem_2.mpr rfl, matrix_linear_iff_of_zmod_lem_2.mpr rfl⟩
theorem submodule_eq_lem_442 {k V : Type*} [Field k] [AddCommGroup V] [Module k V] (x y : V) (c : k) :
    Submodule.span k {x, y} = Submodule.span k {x + c • y, y} := by
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_) <;>
    rintro _ (rfl | rfl) <;> simp only [SetLike.mem_coe, Submodule.mem_span_pair]
  exacts [⟨1, -c, by module⟩, ⟨0, 1, by module⟩, ⟨1, c, by module⟩, ⟨0, 1, by module⟩]
theorem submodule_zmod_eq_lem_8 (c : ZMod p) : Submodule.span (ZMod p) {e p 0, e p 1} =
    Submodule.span (ZMod p) {absZmodDef_34 c, absZmodDef_34 OnePoint.infty} :=
  submodule_eq_lem_442 (e p 0) (e p 1) c
theorem submodule_zmod_eq_lem (c : ZMod p) : Submodule.span (ZMod p) {IsZmodEventuallyPred p 0, IsZmodEventuallyPred p 1} =
    Submodule.span (ZMod p) {absZmodDef_42 OnePoint.infty, absZmodDef_42 c} := by
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_) <;>
    rintro _ (rfl | rfl) <;> simp only [SetLike.mem_coe, Submodule.mem_span_pair]
  exacts [⟨1, 0, by simp [absZmodDef_42]⟩, ⟨c, -1, by simp [absZmodDef_42]⟩, ⟨1, 0, by simp [absZmodDef_42]⟩,
    ⟨c, -1, by simp [absZmodDef_42, sub_eq_add_neg]⟩]
theorem MatrixLinearNs718.matrix_linear_eq_lem_2362 (h : MatrixLinearNs718 u v φ ψ) (h₁ : φ u = 1) (h₂ : ψ v = 1) : ∃ g : MatrixLinearNs2728 p,
    g.1 (e p 0) = u ∧ g.1 (e p 1) = v ∧ IsAbsZmodEqPred2 g (IsZmodEventuallyPred p 0) = φ ∧ IsAbsZmodEqPred2 g (IsZmodEventuallyPred p 1) = ψ := by
  obtain ⟨g, hg⟩ := MatrixLinearNs2728.zmod_eq_of_lin_indep_lem_2 (n := 2) ![u, v] ![φ, ψ]
    (fun i => by fin_cases i; exacts [h.integrable_eq_fld_4, h.integrable_eq_fld_2])
    (fun i j => by fin_cases i <;> fin_cases j <;> simp [h₁, h₂, h.eq₁, h.eq₂])
  simp [Fin.forall_fin_two] at hg
  exact ⟨g, hg.1.1, hg.2.1, hg.1.2, hg.2.2⟩
theorem matrix_linear_exists_of_lin_indep_zmod_lem_2 (h : LinearIndependent (ZMod p) ![u, v]) :
    ∃ φ ψ, MatrixLinearNs718 u v φ ψ ∧ φ u = 1 ∧ ψ v = 1 := by
  obtain ⟨φ, hfin, hφ⟩ := matrix_linear_eq_of_lin_indep_zmod_lem_18 (n := 2) ![u, v] h
  simp [Fin.forall_fin_two] at hφ
  exact ⟨φ 0, φ 1, ⟨hfin 0, hfin 1, by simp [hφ], by simp [hφ], hφ.1.2, hφ.2.1⟩, hφ.1.1, hφ.2.2⟩
theorem matrix_linear_exists_of_lin_indep_zmod_lem (hφ : MatrixLinearNs2146 p φ) (hψ : MatrixLinearNs2146 p ψ)
    (h : LinearIndependent (ZMod p) ![φ, ψ]) : ∃ u v, MatrixLinearNs718 u v φ ψ ∧ φ u = 1 ∧ ψ v = 1 := by
  obtain ⟨w, hw⟩ := matrix_linear_eq_of_lin_indep_zmod_lem_10 (n := 2) ![φ, ψ] h
  simp [Fin.forall_fin_two] at hw
  exact ⟨w 0, w 1, ⟨hφ, hψ, by simp [hw], by simp [hw], hw.1.2, hw.2.1⟩, hw.1.1, hw.2.2⟩
theorem lin_indep_prop_lem_104 {k V : Type*} [Field k] [AddCommGroup V] [Module k V] (l : V →ₗ[k] k) {x y : V}
    (hx : l x ≠ 0) (hy : y ≠ 0) (h : l y = 0) : LinearIndependent k ![x, y] := by
  refine LinearIndependent.pair_iff.2 fun s t hst => ?_
  obtain rfl : s = 0 := by simpa [h, hx] using congrArg l hst
  simpa [hy] using hst
theorem MatrixLinearNs718.mvpoly_poly_val_le_lem (h : MatrixLinearNs718 u v φ ψ) : LinearIndependent (ZMod p) ![u, v] :=
  lin_indep_prop_lem_104 φ h.val_fld_1588 (fun core_arithmetic_eq_lem_15176 => h.val_fld_186 (by rw [core_arithmetic_eq_lem_15176, map_zero])) h.eq₁
theorem MatrixLinearNs718.indep' (h : MatrixLinearNs718 u v φ ψ) : LinearIndependent (ZMod p) ![φ, ψ] :=
  lin_indep_prop_lem_104 (Module.Dual.eval (ZMod p) (ArtinGaloisStruct14 p) u) h.val_fld_1588 h.integrable_eq_fld_2.1 h.eq₂
theorem matrix_linear_exists_lem_300 (hφ : MatrixLinearNs2146 p φ) (hu : φ u ≠ 0) (core_arithmetic_eq_lem_15176 : v ≠ 0) (h : φ v = 0) :
    ∃ ψ, MatrixLinearNs718 u v φ ψ := by
  obtain ⟨_, ψ, hfr, _, _⟩ := matrix_linear_exists_of_lin_indep_zmod_lem_2 (lin_indep_prop_lem_104 φ hu core_arithmetic_eq_lem_15176 h)
  exact ⟨ψ, hφ, hfr.integrable_eq_fld_2, hu, hfr.val_fld_186, h, hfr.eq₂⟩
theorem matrix_linear_exists_lem_848 (hφ : MatrixLinearNs2146 p φ) (hu : φ u ≠ 0) (hψ : MatrixLinearNs2146 p ψ) (h : ψ u = 0) :
    ∃ v, MatrixLinearNs718 u v φ ψ := by
  obtain ⟨_, v, hfr, _, _⟩ :=
    matrix_linear_exists_of_lin_indep_zmod_lem hφ hψ (lin_indep_prop_lem_104 (Module.Dual.eval (ZMod p) (ArtinGaloisStruct14 p) u) hu hψ.1 h)
  exact ⟨v, hφ, hψ, hu, hfr.val_fld_186, hfr.eq₁, h⟩
theorem matrix_linear_exists_lem_370 (hφ : MatrixLinearNs2146 p φ) (hu : φ u ≠ 0) : ∃ v ψ, MatrixLinearNs718 u v φ ψ := by
  obtain ⟨n, hn⟩ := hφ.2.exists
  exact ⟨e p n, matrix_linear_exists_lem_300 hφ hu (matrix_linear_ne_zero_lem n) hn⟩
theorem matrix_linear_exists_lem_324 (hφ : MatrixLinearNs2146 p φ) : ∃ u, φ u ≠ 0 := by
  by_contra! hc
  exact hφ.1 (LinearMap.ext hc)
theorem matrix_linear_exists_lem_878 (hu : u ≠ 0) : ∃ v φ ψ, MatrixLinearNs718 u v φ ψ := by
  obtain ⟨n, hn⟩ := Finsupp.ne_iff.1 hu
  obtain ⟨v, ψ, h⟩ := matrix_linear_exists_lem_370 (convex_measure_eq_lem_5268 n) (u := u) hn
  exact ⟨v, _, ψ, h⟩
theorem matrix_linear_exists_lem_1420 (hφ : MatrixLinearNs2146 p φ) : ∃ u v ψ, MatrixLinearNs718 u v φ ψ := by
  obtain ⟨u, hu⟩ := matrix_linear_exists_lem_324 hφ
  exact ⟨u, matrix_linear_exists_lem_370 hφ hu⟩
theorem submodule_prime_zmod_exists_lem (hφ : MatrixLinearNs2146 p φ) (core_arithmetic_eq_lem_15176 : v ≠ 0) (h : φ v = 0) : ∃ u ψ, MatrixLinearNs718 u v φ ψ := by
  obtain ⟨u, hu⟩ := matrix_linear_exists_lem_324 hφ
  exact ⟨u, matrix_linear_exists_lem_300 hφ hu core_arithmetic_eq_lem_15176 h⟩
def submoduleZmodPrimeDef (p : ℕ) [Fact p.Prime] : Submodule (ZMod p) (PolynomialRingsNs232 p) where
  carrier := {φ | ∀ᶠ n in atTop, φ (e p n) = 0}
  add_mem' hφ hψ := (hφ.and hψ).mono fun n h => by rw [LinearMap.add_apply, h.1, h.2, add_zero]
  zero_mem' := .of_forall fun _ => rfl
  smul_mem' c _ hφ := hφ.mono fun n h => by rw [LinearMap.smul_apply, h, smul_zero]
theorem matrix_linear_eventually_of_zmod_lem {χ : PolynomialRingsNs232 p} (hχ : χ = 0 ∨ MatrixLinearNs2146 p χ) (hψ : MatrixLinearNs2146 p ψ) (h : ψ v ≠ 0) :
    ∃ N, ∀ n ≥ N, χ (e p n) = 0 ∧ ∃ ψ', MatrixLinearNs2146 p ψ' ∧ ψ' v ≠ 0 ∧ ψ' (e p n) ≠ 0 := by
  obtain ⟨M, hM⟩ := v.support.bddAbove
  obtain ⟨N, hN⟩ := eventually_atTop.1
    ((hχ.elim (fun h => .of_forall fun n => by simp [h]) (·.2)).and (hψ.2.and
      ((eventually_gt_atTop M).mono fun n hn =>
      Finsupp.notMem_support_iff.1 fun h => (hM h).not_gt hn)))
  refine ⟨N, fun n hn => ⟨(hN n hn).1, ψ + IsZmodEventuallyPred p n, ?_⟩⟩
  have h₁ : (ψ + IsZmodEventuallyPred p n) v ≠ 0 := by simpa [IsZmodEventuallyPred, (hN n hn).2.2]
  refine ⟨⟨fun h₀ => h₁ (by rw [h₀, LinearMap.zero_apply]), ?_⟩, h₁, by simp [(hN n hn).2.1]⟩
  filter_upwards [hψ.2, eventually_gt_atTop n] with m hm hmn
  simp [hm, hmn.ne]
end PlacedTensorLiouville.MatrixLinearNs370.MatrixLinearNs2060
