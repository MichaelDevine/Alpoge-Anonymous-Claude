module

public import Proofs.Measure.MeasureMatrixDet27

@[expose] public section

open Filter
namespace aux_sym_4249.aux_sym_1256.AuxNs5046
section AuxNs1909
variable {k V X : Type*} [Field k] [AddCommGroup V] [Module k V] {P : Submodule k V}
  {B : V → V → X} (symm : ∀ u v, B u v = B v u)
  (scale : ∀ (c : k) u v, c ≠ 0 → B (c • u) v = B u v)
  (aux_sym_4519 : ∀ u ∈ P, ∀ v ∈ P, LinearIndependent k ![u, v] → B (u + v) v = B u v)
include symm scale aux_sym_4519
theorem eq_of_lin_indep_lem {u v : V} (hu : u ∈ P) (aux_sym_6589 : v ∈ P) (h : LinearIndependent k ![u, v])
    {a : k} (ha : a ≠ 0) (b : k) : B (a • u + b • v) v = B u v := by
  by_cases hb : b = 0
  · rw [hb, zero_smul, add_zero, scale a u v ha]
  calc B (a • u + b • v) v = B (a • u + b • v) (b • v) := by
        rw [symm _ (b • v), scale b v _ hb, symm]
    _ = B (a • u) (b • v) := aux_sym_4519 _ (P.smul_mem a hu) _ (P.smul_mem b aux_sym_6589)
        ((LinearIndependent.pair_smul_smul_iff ha.isUnit (Ne.isUnit hb)).2 h)
    _ = B u v := by rw [scale a u _ ha, symm u (b • v), scale b v u hb, symm]
theorem eq_of_det_lin_indep_lem {u v : V} (hu : u ∈ P) (aux_sym_6589 : v ∈ P) (h : LinearIndependent k ![u, v])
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
        rw [eq_of_lin_indep_lem symm scale aux_sym_4519 aux_sym_6589 (P.add_mem (P.smul_mem a hu) (P.smul_mem b aux_sym_6589)) hvx
          (sub_ne_zero.mpr det) c, symm]
    _ = B u v := eq_of_lin_indep_lem symm scale aux_sym_4519 hu aux_sym_6589 h ha b
theorem aux_lem_20234 {u v u' v' : V} (hu : u ∈ P) (aux_sym_6589 : v ∈ P) (h : LinearIndependent k ![u, v])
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
      eq_of_lin_indep_lem symm scale aux_sym_4519 hu aux_sym_6589 h (right_ne_zero_of_mul hbc) d]
  · exact (eq_of_det_lin_indep_lem symm scale aux_sym_4519 hu aux_sym_6589 h ha det).symm
end AuxNs1909
variable {p : ℕ} [Fact p.Prime] {u v : auxDef_270 p} {φ ψ : AuxNs781 p}
structure aux_sym_2504 (u v : auxDef_270 p) (φ ψ : AuxNs781 p) : Prop where
  aux_sym_4056 : AuxNs5229 p φ
  aux_sym_2722 : AuxNs5229 p ψ
  aux_sym_2855 : φ u ≠ 0
  aux_sym_690 : ψ v ≠ 0
  eq₁ : φ v = 0
  eq₂ : ψ u = 0
theorem aux_sym_2504.symm (h : aux_sym_2504 u v φ ψ) : aux_sym_2504 v u ψ φ :=
  ⟨h.aux_sym_2722, h.aux_sym_4056, h.aux_sym_690, h.aux_sym_2855, h.eq₂, h.eq₁⟩
theorem aux_lem_19858 {i j : ℕ} (h : i ≠ j) : aux_sym_2504 (e p i) (e p j) (finsuppDef_53 p i) (finsuppDef_53 p j) :=
  ⟨aux_lem_23404 i, aux_lem_23404 j, by simp, by simp, by simp [h], by simp [Ne.symm h]⟩
theorem of_zmod_lem_259 {s t : OnePoint (ZMod p)} (h : s ≠ t) :
    aux_sym_2504 (zmodDef_275 s) (zmodDef_275 t) (auxDef_13650 t) (auxDef_13650 s) :=
  ⟨of_zmod_lem_49 t, of_zmod_lem_49 s, fun h' => h (iff_of_zmod_lem_13.mp h').symm,
    fun h' => h (iff_of_zmod_lem_13.mp h'), iff_of_zmod_lem_13.mpr rfl, iff_of_zmod_lem_13.mpr rfl⟩
theorem aux_eq_lem_15310 {k V : Type*} [Field k] [AddCommGroup V] [Module k V] (x y : V) (c : k) :
    Submodule.span k {x, y} = Submodule.span k {x + c • y, y} := by
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_) <;>
    rintro _ (rfl | rfl) <;> simp only [SetLike.mem_coe, Submodule.mem_span_pair]
  exacts [⟨1, -c, by module⟩, ⟨0, 1, by module⟩, ⟨1, c, by module⟩, ⟨0, 1, by module⟩]
theorem submodule_zmod_lem_2 (c : ZMod p) : Submodule.span (ZMod p) {e p 0, e p 1} =
    Submodule.span (ZMod p) {zmodDef_275 c, zmodDef_275 OnePoint.infty} :=
  aux_eq_lem_15310 (e p 0) (e p 1) c
theorem submodule_zmod_lem (c : ZMod p) : Submodule.span (ZMod p) {finsuppDef_53 p 0, finsuppDef_53 p 1} =
    Submodule.span (ZMod p) {auxDef_13650 OnePoint.infty, auxDef_13650 c} := by
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_) <;>
    rintro _ (rfl | rfl) <;> simp only [SetLike.mem_coe, Submodule.mem_span_pair]
  exacts [⟨1, 0, by simp [auxDef_13650]⟩, ⟨c, -1, by simp [auxDef_13650]⟩, ⟨1, 0, by simp [auxDef_13650]⟩,
    ⟨c, -1, by simp [auxDef_13650, sub_eq_add_neg]⟩]
theorem aux_sym_2504.aux_eq_lem_2953 (h : aux_sym_2504 u v φ ψ) (h₁ : φ u = 1) (h₂ : ψ v = 1) : ∃ g : AuxNs6406 p,
    g.1 (e p 0) = u ∧ g.1 (e p 1) = v ∧ aux_decl_593 g (finsuppDef_53 p 0) = φ ∧ aux_decl_593 g (finsuppDef_53 p 1) = ψ := by
  obtain ⟨g, hg⟩ := AuxNs6406.aux_lem_30523 (n := 2) ![u, v] ![φ, ψ]
    (fun i => by fin_cases i; exacts [h.aux_sym_4056, h.aux_sym_2722])
    (fun i j => by fin_cases i <;> fin_cases j <;> simp [h₁, h₂, h.eq₁, h.eq₂])
  simp [Fin.forall_fin_two] at hg
  exact ⟨g, hg.1.1, hg.2.1, hg.1.2, hg.2.2⟩
theorem eq_of_lin_indep_zmod_lem_11 (h : LinearIndependent (ZMod p) ![u, v]) :
    ∃ φ ψ, aux_sym_2504 u v φ ψ ∧ φ u = 1 ∧ ψ v = 1 := by
  obtain ⟨φ, hfin, hφ⟩ := aux_lem_29244 (n := 2) ![u, v] h
  simp [Fin.forall_fin_two] at hφ
  exact ⟨φ 0, φ 1, ⟨hfin 0, hfin 1, by simp [hφ], by simp [hφ], hφ.1.2, hφ.2.1⟩, hφ.1.1, hφ.2.2⟩
theorem eq_of_lin_indep_zmod_lem (hφ : AuxNs5229 p φ) (hψ : AuxNs5229 p ψ)
    (h : LinearIndependent (ZMod p) ![φ, ψ]) : ∃ u v, aux_sym_2504 u v φ ψ ∧ φ u = 1 ∧ ψ v = 1 := by
  obtain ⟨w, hw⟩ := eq_of_lin_indep_zmod_lem_6 (n := 2) ![φ, ψ] h
  simp [Fin.forall_fin_two] at hw
  exact ⟨w 0, w 1, ⟨hφ, hψ, by simp [hw], by simp [hw], hw.1.2, hw.2.1⟩, hw.1.1, hw.2.2⟩
theorem lin_indep_of_linear_map_lem_2 {k V : Type*} [Field k] [AddCommGroup V] [Module k V] (l : V →ₗ[k] k) {x y : V}
    (hx : l x ≠ 0) (hy : y ≠ 0) (h : l y = 0) : LinearIndependent k ![x, y] := by
  refine LinearIndependent.pair_iff.2 fun s t hst => ?_
  obtain rfl : s = 0 := by simpa [h, hx] using congrArg l hst
  simpa [hy] using hst
theorem aux_sym_2504.aux_lem_150 (h : aux_sym_2504 u v φ ψ) : LinearIndependent (ZMod p) ![u, v] :=
  lin_indep_of_linear_map_lem_2 φ h.aux_sym_2855 (fun aux_sym_6589 => h.aux_sym_690 (by rw [aux_sym_6589, map_zero])) h.eq₁
theorem aux_sym_2504.indep' (h : aux_sym_2504 u v φ ψ) : LinearIndependent (ZMod p) ![φ, ψ] :=
  lin_indep_of_linear_map_lem_2 (Module.Dual.eval (ZMod p) (auxDef_270 p) u) h.aux_sym_2855 h.aux_sym_2722.1 h.eq₂
theorem aux_exists_lem_112 (hφ : AuxNs5229 p φ) (hu : φ u ≠ 0) (aux_sym_6589 : v ≠ 0) (h : φ v = 0) :
    ∃ ψ, aux_sym_2504 u v φ ψ := by
  obtain ⟨_, ψ, hfr, _, _⟩ := eq_of_lin_indep_zmod_lem_11 (lin_indep_of_linear_map_lem_2 φ hu aux_sym_6589 h)
  exact ⟨ψ, hφ, hfr.aux_sym_2722, hu, hfr.aux_sym_690, h, hfr.eq₂⟩
theorem aux_exists_lem_335 (hφ : AuxNs5229 p φ) (hu : φ u ≠ 0) (hψ : AuxNs5229 p ψ) (h : ψ u = 0) :
    ∃ v, aux_sym_2504 u v φ ψ := by
  obtain ⟨_, v, hfr, _, _⟩ :=
    eq_of_lin_indep_zmod_lem hφ hψ (lin_indep_of_linear_map_lem_2 (Module.Dual.eval (ZMod p) (auxDef_270 p) u) hu hψ.1 h)
  exact ⟨v, hφ, hψ, hu, hfr.aux_sym_690, hfr.eq₁, h⟩
theorem aux_exists_lem_145 (hφ : AuxNs5229 p φ) (hu : φ u ≠ 0) : ∃ v ψ, aux_sym_2504 u v φ ψ := by
  obtain ⟨n, hn⟩ := hφ.2.exists
  exact ⟨e p n, aux_exists_lem_112 hφ hu (aux_ne_zero_lem_5 n) hn⟩
theorem aux_ne_zero_lem_250 (hφ : AuxNs5229 p φ) : ∃ u, φ u ≠ 0 := by
  by_contra! hc
  exact hφ.1 (LinearMap.ext hc)
theorem aux_exists_lem_345 (hu : u ≠ 0) : ∃ v φ ψ, aux_sym_2504 u v φ ψ := by
  obtain ⟨n, hn⟩ := Finsupp.ne_iff.1 hu
  obtain ⟨v, ψ, h⟩ := aux_exists_lem_145 (aux_lem_23404 n) (u := u) hn
  exact ⟨v, _, ψ, h⟩
theorem aux_exists_lem_538 (hφ : AuxNs5229 p φ) : ∃ u v ψ, aux_sym_2504 u v φ ψ := by
  obtain ⟨u, hu⟩ := aux_ne_zero_lem_250 hφ
  exact ⟨u, aux_exists_lem_145 hφ hu⟩
theorem aux_exists_lem_336 (hφ : AuxNs5229 p φ) (aux_sym_6589 : v ≠ 0) (h : φ v = 0) : ∃ u ψ, aux_sym_2504 u v φ ψ := by
  obtain ⟨u, hu⟩ := aux_ne_zero_lem_250 hφ
  exact ⟨u, aux_exists_lem_112 hφ hu aux_sym_6589 h⟩
def submoduleLinearMapZmodDef (p : ℕ) [Fact p.Prime] : Submodule (ZMod p) (AuxNs781 p) where
  carrier := {φ | ∀ᶠ n in atTop, φ (e p n) = 0}
  add_mem' hφ hψ := (hφ.and hψ).mono fun n h => by rw [LinearMap.add_apply, h.1, h.2, add_zero]
  zero_mem' := .of_forall fun _ => rfl
  smul_mem' c _ hφ := hφ.mono fun n h => by rw [LinearMap.smul_apply, h, smul_zero]
theorem aux_lem_3416 {χ : AuxNs781 p} (hχ : χ = 0 ∨ AuxNs5229 p χ) (hψ : AuxNs5229 p ψ) (h : ψ v ≠ 0) :
    ∃ N, ∀ n ≥ N, χ (e p n) = 0 ∧ ∃ ψ', AuxNs5229 p ψ' ∧ ψ' v ≠ 0 ∧ ψ' (e p n) ≠ 0 := by
  obtain ⟨M, hM⟩ := v.support.bddAbove
  obtain ⟨N, hN⟩ := eventually_atTop.1
    ((hχ.elim (fun h => .of_forall fun n => by simp [h]) (·.2)).and (hψ.2.and
      ((eventually_gt_atTop M).mono fun n hn =>
      Finsupp.notMem_support_iff.1 fun h => (hM h).not_gt hn)))
  refine ⟨N, fun n hn => ⟨(hN n hn).1, ψ + finsuppDef_53 p n, ?_⟩⟩
  have h₁ : (ψ + finsuppDef_53 p n) v ≠ 0 := by simpa [finsuppDef_53, (hN n hn).2.2]
  refine ⟨⟨fun h₀ => h₁ (by rw [h₀, LinearMap.zero_apply]), ?_⟩, h₁, by simp [(hN n hn).2.1]⟩
  filter_upwards [hψ.2, eventually_gt_atTop n] with m hm hmn
  simp [hm, hmn.ne]
end aux_sym_4249.aux_sym_1256.AuxNs5046
