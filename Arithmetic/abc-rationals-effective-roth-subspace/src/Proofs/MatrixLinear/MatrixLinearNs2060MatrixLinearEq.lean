module

public import Proofs.MatrixLinear.MatrixLinearNs370ArtinGaloisStruct14

@[expose] public section

open Filter
namespace PlacedTensorLiouville.MatrixLinearNs370.MatrixLinearNs2060

section Plane
variable {k V X : Type*} [Field k] [AddCommGroup V] [Module k V] {P : Submodule k V} {B : V → V → X}
  (symm : ∀ u v, B u v = B v u) (scale : ∀ (c : k) u v, c ≠ 0 → B (c • u) v = B u v)
  (wittSubspaceDef_454 : ∀ u ∈ P, ∀ v ∈ P, LinearIndependent k ![u, v] → B (u + v) v = B u v)
include symm scale wittSubspaceDef_454

theorem matrix_linear_eq_of_lin_indep_lem_18 {u v : V} (hu : u ∈ P) (core_arithmetic_eq_lem_15176 : v ∈ P) (h : LinearIndependent k ![u, v]) {a : k} (ha : a ≠ 0)
    (b : k) : B (a • u + b • v) v = B u v := by
  obtain rfl | hb := eq_or_ne b 0
  · rw [zero_smul, add_zero, scale a u v ha]
  have h' : LinearIndependent k ![a • u, b • v] := (LinearIndependent.pair_smul_smul_iff ha.isUnit hb.isUnit).2 h
  have := wittSubspaceDef_454 _ (P.smul_mem a hu) _ (P.smul_mem b core_arithmetic_eq_lem_15176) h'
  rwa [symm _ (b • v), scale b v _ hb, symm _ (b • v), scale b v _ hb, symm v, symm v, scale a u v ha] at this

theorem matrix_linear_eq_of_lin_indep_det_lem {u v : V} (hu : u ∈ P) (core_arithmetic_eq_lem_15176 : v ∈ P) (h : LinearIndependent k ![u, v]) {a b c d : k}
    (ha : a ≠ 0) (det : a * d ≠ b * c) : B (a • u + b • v) (c • u + d • v) = B u v := by
  have h' : LinearIndependent k ![v, a • u + b • v] := by
    have := LinearIndependent.pair_add_smul_add_smul_iff (a := 0) (b := 1) (c := a) (d := b) |>.2
      ⟨h, by simpa using ha.symm⟩
    simpa using this
  have e : c • u + d • v = ((a * d - b * c) / a) • v + (c / a) • (a • u + b • v) := by
    match_scalars <;> (field_simp; try ring)
  rw [← matrix_linear_eq_of_lin_indep_lem_18 symm scale wittSubspaceDef_454 hu core_arithmetic_eq_lem_15176 h ha b, symm _ v, symm, e]
  exact matrix_linear_eq_of_lin_indep_lem_18 symm scale wittSubspaceDef_454 core_arithmetic_eq_lem_15176 (P.add_mem (P.smul_mem a hu) (P.smul_mem b core_arithmetic_eq_lem_15176)) h'
    (div_ne_zero (sub_ne_zero.2 det) ha) _

theorem matrix_linear_eq_of_lin_indep_submodule_lem_22 {u v u' v' : V} (hu : u ∈ P) (core_arithmetic_eq_lem_15176 : v ∈ P) (h : LinearIndependent k ![u, v])
    (hs : Submodule.span k {u, v} = Submodule.span k {u', v'}) : B u v = B u' v' := by
  obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.1 (hs.ge (Submodule.subset_span (Set.mem_insert u' _)))
  obtain ⟨c, d, rfl⟩ := Submodule.mem_span_pair.1 (hs.ge (Submodule.subset_span (Set.mem_insert_of_mem _ rfl)))
  obtain ⟨a', b', e₁⟩ := Submodule.mem_span_pair.1 (hs.le (Submodule.subset_span (Set.mem_insert u _)))
  obtain ⟨c', d', e₂⟩ := Submodule.mem_span_pair.1 (hs.le (Submodule.subset_span (Set.mem_insert_of_mem _ rfl)))
  obtain ⟨h₁, h₂⟩ := h.eq_of_pair (s := a' * a + b' * c) (t := a' * b + b' * d) (s' := 1) (t' := 0)
    (by rw [one_smul, zero_smul, add_zero]; refine Eq.trans ?_ e₁; module)
  obtain ⟨h₃, h₄⟩ := h.eq_of_pair (s := c' * a + d' * c) (t := c' * b + d' * d) (s' := 0) (t' := 1)
    (by rw [one_smul, zero_smul, zero_add]; refine Eq.trans ?_ e₂; module)
  have det : a * d ≠ b * c := fun e => one_ne_zero (α := k) (by
    linear_combination (a' * d' - b' * c') * e - (c' * b + d' * d) * h₁ - h₄ + (c' * a + d' * c) * h₂)
  obtain rfl | ha := eq_or_ne a 0
  · have hb : b ≠ 0 := fun e => det (by simp [e])
    rw [add_comm _ (b • v), add_comm _ (d • v), symm u v,
      matrix_linear_eq_of_lin_indep_det_lem symm scale wittSubspaceDef_454 core_arithmetic_eq_lem_15176 hu (LinearIndependent.pair_symm_iff.1 h) hb det.symm]
  · rw [matrix_linear_eq_of_lin_indep_det_lem symm scale wittSubspaceDef_454 hu core_arithmetic_eq_lem_15176 h ha det]
end Plane

variable {p : ℕ} [Fact p.Prime] {u v : ArtinGaloisStruct14 p} {φ ψ : PolynomialRingsNs232 p}

structure MatrixLinearNs718 (u v : ArtinGaloisStruct14 p) (φ ψ : PolynomialRingsNs232 p) : Prop where
  integrable_eq_fld_4 : MatrixLinearNs2146 p φ
  integrable_eq_fld_2 : MatrixLinearNs2146 p ψ
  val_fld_1588 : φ u ≠ 0
  val_fld_186 : ψ v ≠ 0
  eq₁ : φ v = 0
  eq₂ : ψ u = 0

theorem MatrixLinearNs718.symm (h : MatrixLinearNs718 u v φ ψ) : MatrixLinearNs718 v u ψ φ := ⟨h.integrable_eq_fld_2, h.integrable_eq_fld_4, h.val_fld_186, h.val_fld_1588, h.eq₂, h.eq₁⟩

theorem zmod_ne_lem_68 {i j : ℕ} (h : i ≠ j) : MatrixLinearNs718 (e p i) (e p j) (IsZmodEventuallyPred p i) (IsZmodEventuallyPred p j) :=
  ⟨convex_measure_eq_lem_5268 i, convex_measure_eq_lem_5268 j, by simp, by simp, by simp [h], by simp [h.symm]⟩

theorem submodule_eq_of_zmod_lem {s t : OnePoint (ZMod p)} (h : s ≠ t) : MatrixLinearNs718 (absZmodDef_34 s) (absZmodDef_34 t) (absZmodDef_42 t) (absZmodDef_42 s) :=
  ⟨matrix_linear_eq_of_zmod_lem_28 t, matrix_linear_eq_of_zmod_lem_28 s, mt matrix_linear_iff_of_zmod_lem_2.1 h.symm, mt matrix_linear_iff_of_zmod_lem_2.1 h, matrix_linear_iff_of_zmod_lem_2.2 rfl,
    matrix_linear_iff_of_zmod_lem_2.2 rfl⟩

theorem submodule_eq_lem_442 {k V : Type*} [Field k] [AddCommGroup V] [Module k V] (x y : V) (c : k) :
    Submodule.span k {x, y} = Submodule.span k {x + c • y, y} := by
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_) <;>
    rintro _ (rfl | rfl) <;> refine Submodule.mem_span_pair.2 ?_
  exacts [⟨1, -c, by module⟩, ⟨0, 1, by module⟩, ⟨1, c, by module⟩, ⟨0, 1, by module⟩]

theorem submodule_zmod_eq_lem_8 (c : ZMod p) :
    Submodule.span (ZMod p) {e p 0, e p 1} = Submodule.span (ZMod p) {absZmodDef_34 c, absZmodDef_34 OnePoint.infty} :=
  submodule_eq_lem_442 _ _ c

theorem submodule_zmod_eq_lem (c : ZMod p) :
    Submodule.span (ZMod p) {IsZmodEventuallyPred p 0, IsZmodEventuallyPred p 1} = Submodule.span (ZMod p) {absZmodDef_42 OnePoint.infty, absZmodDef_42 c} := by
  have e : absZmodDef_42 c = -(IsZmodEventuallyPred p 1 + -c • IsZmodEventuallyPred p 0) := by
    change c • IsZmodEventuallyPred p 0 - IsZmodEventuallyPred p 1 = _
    module
  rw [Set.pair_comm, submodule_eq_lem_442 _ _ (-c), Set.pair_comm, e, Submodule.span_insert, Submodule.span_insert,
    ← Set.neg_singleton, Submodule.span_neg]
  rfl

theorem MatrixLinearNs718.matrix_linear_eq_lem_2362 (h : MatrixLinearNs718 u v φ ψ) (h₁ : φ u = 1) (h₂ : ψ v = 1) : ∃ g : MatrixLinearNs2728 p, g.1 (e p 0) = u ∧
    g.1 (e p 1) = v ∧ IsAbsZmodEqPred2 g (IsZmodEventuallyPred p 0) = φ ∧ IsAbsZmodEqPred2 g (IsZmodEventuallyPred p 1) = ψ := by
  obtain ⟨g, hg⟩ := MatrixLinearNs2728.zmod_eq_of_lin_indep_lem_2 ![u, v] ![φ, ψ] (Fin.forall_fin_two.2 ⟨h.integrable_eq_fld_4, h.integrable_eq_fld_2⟩)
    (by simp [Fin.forall_fin_two, h₁, h₂, h.eq₁, h.eq₂])
  exact ⟨g, (hg 0).1, (hg 1).1, (hg 0).2, (hg 1).2⟩

theorem matrix_linear_exists_of_lin_indep_zmod_lem_2 (h : LinearIndependent (ZMod p) ![u, v]) : ∃ φ ψ, MatrixLinearNs718 u v φ ψ ∧ φ u = 1 ∧ ψ v = 1 := by
  obtain ⟨φ, fin, dual⟩ := matrix_linear_eq_of_lin_indep_zmod_lem_18 _ h
  have h₁ : φ 0 u = 1 := dual 0 0
  have h₂ : φ 1 v = 1 := dual 1 1
  exact ⟨φ 0, φ 1, ⟨fin 0, fin 1, h₁ ▸ one_ne_zero, h₂ ▸ one_ne_zero, dual 0 1, dual 1 0⟩, h₁, h₂⟩

theorem matrix_linear_exists_of_lin_indep_zmod_lem (hφ : MatrixLinearNs2146 p φ) (hψ : MatrixLinearNs2146 p ψ) (h : LinearIndependent (ZMod p) ![φ, ψ]) :
    ∃ u v, MatrixLinearNs718 u v φ ψ ∧ φ u = 1 ∧ ψ v = 1 := by
  obtain ⟨v, dual⟩ := matrix_linear_eq_of_lin_indep_zmod_lem_10 _ h
  have h₁ : φ (v 0) = 1 := dual 0 0
  have h₂ : ψ (v 1) = 1 := dual 1 1
  exact ⟨v 0, v 1, ⟨hφ, hψ, h₁ ▸ one_ne_zero, h₂ ▸ one_ne_zero, dual 0 1, dual 1 0⟩, h₁, h₂⟩

theorem lin_indep_prop_lem_104 {k V : Type*} [Field k] [AddCommGroup V] [Module k V] (l : V →ₗ[k] k) {x y : V}
    (hx : l x ≠ 0) (hy : y ≠ 0) (h : l y = 0) : LinearIndependent k ![x, y] := by
  refine LinearIndependent.pair_iff.2 fun s t e => ?_
  have hs : s = 0 := by simpa [h, hx] using congrArg l e
  exact ⟨hs, by simpa [hs, hy] using e⟩

theorem MatrixLinearNs718.mvpoly_poly_val_le_lem (h : MatrixLinearNs718 u v φ ψ) : LinearIndependent (ZMod p) ![u, v] :=
  lin_indep_prop_lem_104 φ h.val_fld_1588 (fun e => h.val_fld_186 (by simp [e])) h.eq₁

theorem MatrixLinearNs718.indep' (h : MatrixLinearNs718 u v φ ψ) : LinearIndependent (ZMod p) ![φ, ψ] :=
  lin_indep_prop_lem_104 (LinearMap.applyₗ u) h.val_fld_1588 h.integrable_eq_fld_2.1 h.eq₂

theorem matrix_linear_exists_lem_300 (hφ : MatrixLinearNs2146 p φ) (hu : φ u ≠ 0) (core_arithmetic_eq_lem_15176 : v ≠ 0) (h : φ v = 0) : ∃ ψ, MatrixLinearNs718 u v φ ψ := by
  obtain ⟨_, ψ, fr, -⟩ := matrix_linear_exists_of_lin_indep_zmod_lem_2 (lin_indep_prop_lem_104 φ hu core_arithmetic_eq_lem_15176 h)
  exact ⟨ψ, hφ, fr.integrable_eq_fld_2, hu, fr.val_fld_186, h, fr.eq₂⟩

theorem matrix_linear_exists_lem_848 (hφ : MatrixLinearNs2146 p φ) (hu : φ u ≠ 0) (hψ : MatrixLinearNs2146 p ψ) (h : ψ u = 0) :
    ∃ v, MatrixLinearNs718 u v φ ψ := by
  obtain ⟨_, v, fr, -⟩ := matrix_linear_exists_of_lin_indep_zmod_lem hφ hψ (lin_indep_prop_lem_104 (LinearMap.applyₗ u) hu hψ.1 h)
  exact ⟨v, hφ, hψ, hu, fr.val_fld_186, fr.eq₁, h⟩

theorem matrix_linear_exists_lem_370 (hφ : MatrixLinearNs2146 p φ) (hu : φ u ≠ 0) : ∃ v ψ, MatrixLinearNs718 u v φ ψ := by
  obtain ⟨n, hn⟩ := hφ.2.exists
  exact ⟨e p n, matrix_linear_exists_lem_300 hφ hu (matrix_linear_ne_zero_lem n) hn⟩

theorem matrix_linear_exists_lem_324 (hφ : MatrixLinearNs2146 p φ) : ∃ u, φ u ≠ 0 := DFunLike.ne_iff.1 hφ.1

theorem matrix_linear_exists_lem_878 (hu : u ≠ 0) : ∃ v φ ψ, MatrixLinearNs718 u v φ ψ := by
  obtain ⟨n, hn⟩ := DFunLike.ne_iff.1 hu
  obtain ⟨v, ψ, h⟩ := matrix_linear_exists_lem_370 (u := u) (convex_measure_eq_lem_5268 n) hn
  exact ⟨v, _, ψ, h⟩

theorem matrix_linear_exists_lem_1420 (hφ : MatrixLinearNs2146 p φ) : ∃ u v ψ, MatrixLinearNs718 u v φ ψ :=
  (matrix_linear_exists_lem_324 hφ).imp fun _ hu => matrix_linear_exists_lem_370 hφ hu

theorem submodule_prime_zmod_exists_lem (hφ : MatrixLinearNs2146 p φ) (core_arithmetic_eq_lem_15176 : v ≠ 0) (h : φ v = 0) : ∃ u ψ, MatrixLinearNs718 u v φ ψ :=
  (matrix_linear_exists_lem_324 hφ).imp fun _ hu => matrix_linear_exists_lem_300 hφ hu core_arithmetic_eq_lem_15176 h

def submoduleZmodPrimeDef (p : ℕ) [Fact p.Prime] : Submodule (ZMod p) (PolynomialRingsNs232 p) where
  carrier := {φ | ∀ᶠ n in atTop, φ (e p n) = 0}
  add_mem' hφ hψ := (hφ.and hψ).mono fun n h => by rw [LinearMap.add_apply, h.1, h.2, add_zero]
  zero_mem' := .of_forall fun _ => rfl
  smul_mem' c _ hφ := hφ.mono fun n h => by rw [LinearMap.smul_apply, h, smul_zero]

theorem matrix_linear_eventually_of_zmod_lem {χ : PolynomialRingsNs232 p} (hχ : χ = 0 ∨ MatrixLinearNs2146 p χ) (hψ : MatrixLinearNs2146 p ψ) (h : ψ v ≠ 0) :
    ∃ N, ∀ n ≥ N, χ (e p n) = 0 ∧ ∃ ψ', MatrixLinearNs2146 p ψ' ∧ ψ' v ≠ 0 ∧ ψ' (e p n) ≠ 0 := by
  have h₁ : ∀ᶠ n in atTop, χ (e p n) = 0 := hχ.elim (fun e => e ▸ .of_forall fun _ => rfl) And.right
  have h₂ : ∀ᶠ n in atTop, v n = 0 := by
    simpa only [Nat.cofinite_eq_atTop, Finsupp.mem_support_iff, not_not, Finset.mem_coe] using
      v.support.finite_toSet.eventually_cofinite_notMem
  refine eventually_atTop.1 ?_
  filter_upwards [h₁, h₂, hψ.2] with n hn core_arithmetic_eq_lem_15176 h_step_hyp_29402
  have ne : (ψ + IsZmodEventuallyPred p n) v ≠ 0 := by rwa [LinearMap.add_apply, IsZmodEventuallyPred, Finsupp.lapply_apply, core_arithmetic_eq_lem_15176, add_zero]
  exact ⟨hn, ψ + IsZmodEventuallyPred p n, ⟨fun e => ne (by simp [e]), (submoduleZmodPrimeDef p).add_mem hψ.2 (convex_measure_eq_lem_5268 n).2⟩, ne,
    by simp [h_step_hyp_29402]⟩

end PlacedTensorLiouville.MatrixLinearNs370.MatrixLinearNs2060
