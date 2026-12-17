module

public import Proofs.Measure.MeasureMatrixDet7

@[expose] public section

open Filter
namespace aux_sym_4249.aux_sym_1256.AuxNs5046

section AuxNs1909
variable {k V X : Type*} [Field k] [AddCommGroup V] [Module k V] {P : Submodule k V} {B : V → V → X}
  (symm : ∀ u v, B u v = B v u) (scale : ∀ (c : k) u v, c ≠ 0 → B (c • u) v = B u v)
  (aux_sym_4519 : ∀ u ∈ P, ∀ v ∈ P, LinearIndependent k ![u, v] → B (u + v) v = B u v)
include symm scale aux_sym_4519

theorem eq_of_lin_indep_lem {u v : V} (hu : u ∈ P) (aux_sym_6589 : v ∈ P) (h : LinearIndependent k ![u, v]) {a : k} (ha : a ≠ 0)
    (b : k) : B (a • u + b • v) v = B u v := by
  obtain rfl | hb := eq_or_ne b 0
  · rw [zero_smul, add_zero, scale a u v ha]
  have h' : LinearIndependent k ![a • u, b • v] := (LinearIndependent.pair_smul_smul_iff ha.isUnit hb.isUnit).2 h
  have := aux_sym_4519 _ (P.smul_mem a hu) _ (P.smul_mem b aux_sym_6589) h'
  rwa [symm _ (b • v), scale b v _ hb, symm _ (b • v), scale b v _ hb, symm v, symm v, scale a u v ha] at this

theorem eq_of_det_lin_indep_lem {u v : V} (hu : u ∈ P) (aux_sym_6589 : v ∈ P) (h : LinearIndependent k ![u, v]) {a b c d : k}
    (ha : a ≠ 0) (det : a * d ≠ b * c) : B (a • u + b • v) (c • u + d • v) = B u v := by
  have h' : LinearIndependent k ![v, a • u + b • v] := by
    have := LinearIndependent.pair_add_smul_add_smul_iff (a := 0) (b := 1) (c := a) (d := b) |>.2
      ⟨h, by simpa using ha.symm⟩
    simpa using this
  have e : c • u + d • v = ((a * d - b * c) / a) • v + (c / a) • (a • u + b • v) := by
    match_scalars <;> (field_simp; try ring)
  rw [← eq_of_lin_indep_lem symm scale aux_sym_4519 hu aux_sym_6589 h ha b, symm _ v, symm, e]
  exact eq_of_lin_indep_lem symm scale aux_sym_4519 aux_sym_6589 (P.add_mem (P.smul_mem a hu) (P.smul_mem b aux_sym_6589)) h'
    (div_ne_zero (sub_ne_zero.2 det) ha) _

theorem aux_lem_20234 {u v u' v' : V} (hu : u ∈ P) (aux_sym_6589 : v ∈ P) (h : LinearIndependent k ![u, v])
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
      eq_of_det_lin_indep_lem symm scale aux_sym_4519 aux_sym_6589 hu (LinearIndependent.pair_symm_iff.1 h) hb det.symm]
  · rw [eq_of_det_lin_indep_lem symm scale aux_sym_4519 hu aux_sym_6589 h ha det]
end AuxNs1909

variable {p : ℕ} [Fact p.Prime] {u v : auxDef_270 p} {φ ψ : AuxNs781 p}

structure aux_sym_2504 (u v : auxDef_270 p) (φ ψ : AuxNs781 p) : Prop where
  aux_sym_4056 : AuxNs5229 p φ
  aux_sym_2722 : AuxNs5229 p ψ
  aux_sym_2855 : φ u ≠ 0
  aux_sym_690 : ψ v ≠ 0
  eq₁ : φ v = 0
  eq₂ : ψ u = 0

theorem aux_sym_2504.symm (h : aux_sym_2504 u v φ ψ) : aux_sym_2504 v u ψ φ := ⟨h.aux_sym_2722, h.aux_sym_4056, h.aux_sym_690, h.aux_sym_2855, h.eq₂, h.eq₁⟩

theorem aux_lem_19858 {i j : ℕ} (h : i ≠ j) : aux_sym_2504 (e p i) (e p j) (finsuppDef_53 p i) (finsuppDef_53 p j) :=
  ⟨aux_lem_23404 i, aux_lem_23404 j, by simp, by simp, by simp [h], by simp [h.symm]⟩

theorem of_zmod_lem_259 {s t : OnePoint (ZMod p)} (h : s ≠ t) : aux_sym_2504 (zmodDef_275 s) (zmodDef_275 t) (auxDef_13650 t) (auxDef_13650 s) :=
  ⟨of_zmod_lem_49 t, of_zmod_lem_49 s, mt iff_of_zmod_lem_13.1 h.symm, mt iff_of_zmod_lem_13.1 h, iff_of_zmod_lem_13.2 rfl,
    iff_of_zmod_lem_13.2 rfl⟩

theorem aux_eq_lem_15310 {k V : Type*} [Field k] [AddCommGroup V] [Module k V] (x y : V) (c : k) :
    Submodule.span k {x, y} = Submodule.span k {x + c • y, y} := by
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_) <;>
    rintro _ (rfl | rfl) <;> refine Submodule.mem_span_pair.2 ?_
  exacts [⟨1, -c, by module⟩, ⟨0, 1, by module⟩, ⟨1, c, by module⟩, ⟨0, 1, by module⟩]

theorem submodule_zmod_lem_2 (c : ZMod p) :
    Submodule.span (ZMod p) {e p 0, e p 1} = Submodule.span (ZMod p) {zmodDef_275 c, zmodDef_275 OnePoint.infty} :=
  aux_eq_lem_15310 _ _ c

theorem submodule_zmod_lem (c : ZMod p) :
    Submodule.span (ZMod p) {finsuppDef_53 p 0, finsuppDef_53 p 1} = Submodule.span (ZMod p) {auxDef_13650 OnePoint.infty, auxDef_13650 c} := by
  have e : auxDef_13650 c = -(finsuppDef_53 p 1 + -c • finsuppDef_53 p 0) := by
    change c • finsuppDef_53 p 0 - finsuppDef_53 p 1 = _
    module
  rw [Set.pair_comm, aux_eq_lem_15310 _ _ (-c), Set.pair_comm, e, Submodule.span_insert, Submodule.span_insert,
    ← Set.neg_singleton, Submodule.span_neg]
  rfl

theorem aux_sym_2504.aux_eq_lem_2953 (h : aux_sym_2504 u v φ ψ) (h₁ : φ u = 1) (h₂ : ψ v = 1) : ∃ g : AuxNs6406 p, g.1 (e p 0) = u ∧
    g.1 (e p 1) = v ∧ aux_decl_593 g (finsuppDef_53 p 0) = φ ∧ aux_decl_593 g (finsuppDef_53 p 1) = ψ := by
  obtain ⟨g, hg⟩ := AuxNs6406.aux_lem_30523 ![u, v] ![φ, ψ] (Fin.forall_fin_two.2 ⟨h.aux_sym_4056, h.aux_sym_2722⟩)
    (by simp [Fin.forall_fin_two, h₁, h₂, h.eq₁, h.eq₂])
  exact ⟨g, (hg 0).1, (hg 1).1, (hg 0).2, (hg 1).2⟩

theorem eq_of_lin_indep_zmod_lem_11 (h : LinearIndependent (ZMod p) ![u, v]) : ∃ φ ψ, aux_sym_2504 u v φ ψ ∧ φ u = 1 ∧ ψ v = 1 := by
  obtain ⟨φ, fin, dual⟩ := aux_lem_29244 _ h
  have h₁ : φ 0 u = 1 := dual 0 0
  have h₂ : φ 1 v = 1 := dual 1 1
  exact ⟨φ 0, φ 1, ⟨fin 0, fin 1, h₁ ▸ one_ne_zero, h₂ ▸ one_ne_zero, dual 0 1, dual 1 0⟩, h₁, h₂⟩

theorem eq_of_lin_indep_zmod_lem (hφ : AuxNs5229 p φ) (hψ : AuxNs5229 p ψ) (h : LinearIndependent (ZMod p) ![φ, ψ]) :
    ∃ u v, aux_sym_2504 u v φ ψ ∧ φ u = 1 ∧ ψ v = 1 := by
  obtain ⟨v, dual⟩ := eq_of_lin_indep_zmod_lem_6 _ h
  have h₁ : φ (v 0) = 1 := dual 0 0
  have h₂ : ψ (v 1) = 1 := dual 1 1
  exact ⟨v 0, v 1, ⟨hφ, hψ, h₁ ▸ one_ne_zero, h₂ ▸ one_ne_zero, dual 0 1, dual 1 0⟩, h₁, h₂⟩

theorem lin_indep_of_linear_map_lem_2 {k V : Type*} [Field k] [AddCommGroup V] [Module k V] (l : V →ₗ[k] k) {x y : V}
    (hx : l x ≠ 0) (hy : y ≠ 0) (h : l y = 0) : LinearIndependent k ![x, y] := by
  refine LinearIndependent.pair_iff.2 fun s t e => ?_
  have hs : s = 0 := by simpa [h, hx] using congrArg l e
  exact ⟨hs, by simpa [hs, hy] using e⟩

theorem aux_sym_2504.aux_lem_150 (h : aux_sym_2504 u v φ ψ) : LinearIndependent (ZMod p) ![u, v] :=
  lin_indep_of_linear_map_lem_2 φ h.aux_sym_2855 (fun e => h.aux_sym_690 (by simp [e])) h.eq₁

theorem aux_sym_2504.indep' (h : aux_sym_2504 u v φ ψ) : LinearIndependent (ZMod p) ![φ, ψ] :=
  lin_indep_of_linear_map_lem_2 (LinearMap.applyₗ u) h.aux_sym_2855 h.aux_sym_2722.1 h.eq₂

theorem aux_exists_lem_112 (hφ : AuxNs5229 p φ) (hu : φ u ≠ 0) (aux_sym_6589 : v ≠ 0) (h : φ v = 0) : ∃ ψ, aux_sym_2504 u v φ ψ := by
  obtain ⟨_, ψ, fr, -⟩ := eq_of_lin_indep_zmod_lem_11 (lin_indep_of_linear_map_lem_2 φ hu aux_sym_6589 h)
  exact ⟨ψ, hφ, fr.aux_sym_2722, hu, fr.aux_sym_690, h, fr.eq₂⟩

theorem aux_exists_lem_335 (hφ : AuxNs5229 p φ) (hu : φ u ≠ 0) (hψ : AuxNs5229 p ψ) (h : ψ u = 0) :
    ∃ v, aux_sym_2504 u v φ ψ := by
  obtain ⟨_, v, fr, -⟩ := eq_of_lin_indep_zmod_lem hφ hψ (lin_indep_of_linear_map_lem_2 (LinearMap.applyₗ u) hu hψ.1 h)
  exact ⟨v, hφ, hψ, hu, fr.aux_sym_690, fr.eq₁, h⟩

theorem aux_exists_lem_145 (hφ : AuxNs5229 p φ) (hu : φ u ≠ 0) : ∃ v ψ, aux_sym_2504 u v φ ψ := by
  obtain ⟨n, hn⟩ := hφ.2.exists
  exact ⟨e p n, aux_exists_lem_112 hφ hu (aux_ne_zero_lem_5 n) hn⟩

theorem aux_ne_zero_lem_250 (hφ : AuxNs5229 p φ) : ∃ u, φ u ≠ 0 := DFunLike.ne_iff.1 hφ.1

theorem aux_exists_lem_345 (hu : u ≠ 0) : ∃ v φ ψ, aux_sym_2504 u v φ ψ := by
  obtain ⟨n, hn⟩ := DFunLike.ne_iff.1 hu
  obtain ⟨v, ψ, h⟩ := aux_exists_lem_145 (u := u) (aux_lem_23404 n) hn
  exact ⟨v, _, ψ, h⟩

theorem aux_exists_lem_538 (hφ : AuxNs5229 p φ) : ∃ u v ψ, aux_sym_2504 u v φ ψ :=
  (aux_ne_zero_lem_250 hφ).imp fun _ hu => aux_exists_lem_145 hφ hu

theorem aux_exists_lem_336 (hφ : AuxNs5229 p φ) (aux_sym_6589 : v ≠ 0) (h : φ v = 0) : ∃ u ψ, aux_sym_2504 u v φ ψ :=
  (aux_ne_zero_lem_250 hφ).imp fun _ hu => aux_exists_lem_112 hφ hu aux_sym_6589 h

def submoduleLinearMapZmodDef (p : ℕ) [Fact p.Prime] : Submodule (ZMod p) (AuxNs781 p) where
  carrier := {φ | ∀ᶠ n in atTop, φ (e p n) = 0}
  add_mem' hφ hψ := (hφ.and hψ).mono fun n h => by rw [LinearMap.add_apply, h.1, h.2, add_zero]
  zero_mem' := .of_forall fun _ => rfl
  smul_mem' c _ hφ := hφ.mono fun n h => by rw [LinearMap.smul_apply, h, smul_zero]

theorem aux_lem_3416 {χ : AuxNs781 p} (hχ : χ = 0 ∨ AuxNs5229 p χ) (hψ : AuxNs5229 p ψ) (h : ψ v ≠ 0) :
    ∃ N, ∀ n ≥ N, χ (e p n) = 0 ∧ ∃ ψ', AuxNs5229 p ψ' ∧ ψ' v ≠ 0 ∧ ψ' (e p n) ≠ 0 := by
  have h₁ : ∀ᶠ n in atTop, χ (e p n) = 0 := hχ.elim (fun e => e ▸ .of_forall fun _ => rfl) And.right
  have h₂ : ∀ᶠ n in atTop, v n = 0 := by
    simpa only [Nat.cofinite_eq_atTop, Finsupp.mem_support_iff, not_not, Finset.mem_coe] using
      v.support.finite_toSet.eventually_cofinite_notMem
  refine eventually_atTop.1 ?_
  filter_upwards [h₁, h₂, hψ.2] with n hn aux_sym_6589 h_step_25973
  have ne : (ψ + finsuppDef_53 p n) v ≠ 0 := by rwa [LinearMap.add_apply, finsuppDef_53, Finsupp.lapply_apply, aux_sym_6589, add_zero]
  exact ⟨hn, ψ + finsuppDef_53 p n, ⟨fun e => ne (by simp [e]), (submoduleLinearMapZmodDef p).add_mem hψ.2 (aux_lem_23404 n).2⟩, ne,
    by simp [h_step_25973]⟩

end aux_sym_4249.aux_sym_1256.AuxNs5046
