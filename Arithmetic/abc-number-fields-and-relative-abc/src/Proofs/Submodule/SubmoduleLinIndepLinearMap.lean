module

public import Mathlib

@[expose] public section

open Filter Finsupp
open scoped BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs6756

section Reduction
variable {R K : Type} [CommRing R] [CommRing K] (φ : R →+* K)

def aux_sym_2528 (a : ℕ →₀ R) : ℕ →₀ K := a.mapRange φ φ.map_zero
def auxDef_9097 (f : Module.End R (ℕ →₀ R)) : Module.End K (ℕ →₀ K) :=
  linearCombination K fun l => aux_sym_2528 φ (f (single l 1))

theorem aux_eq_lem_8268 (a b : ℕ →₀ R) : aux_sym_2528 φ (a + b) = aux_sym_2528 φ a + aux_sym_2528 φ b := by ext; simp [aux_sym_2528]
theorem aux_eq_lem_3440 (c : R) (a : ℕ →₀ R) : aux_sym_2528 φ (c • a) = φ c • aux_sym_2528 φ a := by ext; simp [aux_sym_2528]
theorem aux_eq_lem_6980 (l : ℕ) (c : R) : aux_sym_2528 φ (single l c) = single l (φ c) := mapRange_single
theorem aux_eq_lem_6150 (f : Module.End R (ℕ →₀ R)) (l : ℕ) : auxDef_9097 φ f (single l 1) = aux_sym_2528 φ (f (single l 1)) := by
  simp [auxDef_9097]
theorem aux_eq_lem_3173 (f : Module.End R (ℕ →₀ R)) (a : ℕ →₀ R) : auxDef_9097 φ f (aux_sym_2528 φ a) = aux_sym_2528 φ (f a) := by
  induction a using Finsupp.induction_linear with
  | zero => simp [aux_sym_2528]
  | add a b ha hb => rw [aux_eq_lem_8268, map_add, ha, hb, map_add, aux_eq_lem_8268]
  | single l c =>
    rw [aux_eq_lem_6980, ← smul_single_one, map_smul, aux_eq_lem_6150, ← smul_single_one l c, map_smul, aux_eq_lem_3440]
theorem aux_eq_lem_8765 : auxDef_9097 φ 1 = 1 := by
  ext l : 2
  simp [aux_eq_lem_6150, aux_eq_lem_6980]
theorem aux_eq_lem_13826 (f f' : Module.End R (ℕ →₀ R)) : auxDef_9097 φ (f * f') = auxDef_9097 φ f * auxDef_9097 φ f' := by
  ext l : 2
  simp [aux_eq_lem_6150, aux_eq_lem_3173]
theorem linear_map_eq_lem_55 {f f' : Module.End R (ℕ →₀ R)} (h : f ∘ₗ f' = LinearMap.id) :
    auxDef_9097 φ f ∘ₗ auxDef_9097 φ f' = LinearMap.id :=
  (aux_eq_lem_13826 φ f f').symm.trans ((congrArg (auxDef_9097 φ) h).trans (aux_eq_lem_8765 φ))
def auxDef_4781 (g : (ℕ →₀ R) ≃ₗ[R] (ℕ →₀ R)) : (ℕ →₀ K) ≃ₗ[K] (ℕ →₀ K) :=
  LinearEquiv.ofLinearMap (auxDef_9097 φ g.toLinearMap) (auxDef_9097 φ g.symm.toLinearMap)
    (linear_map_eq_lem_55 φ g.comp_symm) (linear_map_eq_lem_55 φ g.symm_comp)
theorem eq_of_linear_map_lem_7 (g : (ℕ →₀ R) ≃ₗ[R] (ℕ →₀ R)) (a : ℕ →₀ K) : auxDef_4781 φ g a = auxDef_9097 φ g.toLinearMap a := rfl

structure AuxNs5263 where
  sec : K → R
  fld_1523 : sec 0 = 0
  aux_sym_511 : sec 1 = 1
  fld_2428 : ∀ c, φ (sec c) = c
  π : R
  nil : IsNilpotent π
  dvd : ∀ x, φ x = 0 → π ∣ x

variable {φ} (T : AuxNs5263 φ)
def AuxNs5263.lift (a : ℕ →₀ K) : ℕ →₀ R := a.mapRange T.sec T.fld_1523
theorem AuxNs5263.aux_eq_lem_11972 (a : ℕ →₀ K) : aux_sym_2528 φ (T.lift a) = a := by ext; simp [aux_sym_2528, AuxNs5263.lift, T.fld_2428]
theorem AuxNs5263.aux_eq_lem_41 (l : ℕ) : T.lift (single l 1) = single l 1 := by simp [AuxNs5263.lift, T.aux_sym_511]
theorem AuxNs5263.aux_subset_lem_86 (a : ℕ →₀ K) : (T.lift a).support ⊆ a.support := support_mapRange

theorem AuxNs5263.aux_lem_11091 {a : ℕ →₀ R} (h : aux_sym_2528 φ a = 0) : ∃ b, a = T.π • b := by
  have dvd : ∀ l, ∃ c, a l = T.π * c := fun l => T.dvd _ (by simpa [aux_sym_2528] using DFunLike.congr_fun h l)
  choose c hc using dvd
  classical
  refine ⟨onFinset a.support (fun l => if l ∈ a.support then c l else 0) fun l hl => by_contra fun h =>
    hl (ite_eq_right h), Finsupp.ext fun l => ?_⟩
  rw [Finsupp.smul_apply, onFinset_apply]
  split_ifs with hl
  · exact hc l
  · rw [smul_zero, notMem_support_iff.1 hl]

include T in
theorem AuxNs5263.aux_lem_522 {f : Module.End R (ℕ →₀ R)} (h : auxDef_9097 φ f = 1) : IsUnit f := by
  have step : ∀ a, ∃ b, (f - 1) a = T.π • b := fun a => T.aux_lem_11091 <| by
    have := aux_eq_lem_3173 φ f a
    rw [h] at this
    ext l
    simpa [aux_sym_2528, sub_eq_zero] using (DFunLike.congr_fun this l).symm
  have pow : ∀ k a, ∃ b, ((f - 1) ^ k) a = T.π ^ k • b := fun k a => by
    induction k with
    | zero => exact ⟨a, by simp⟩
    | succ k ih =>
      obtain ⟨b, hb⟩ := ih
      obtain ⟨c, hc⟩ := step b
      exact ⟨c, by rw [pow_succ', Module.End.mul_apply, hb, map_smul, hc, smul_smul, pow_succ]⟩
  obtain ⟨k, hk⟩ := T.nil
  have nil : IsNilpotent (f - 1) := ⟨k, LinearMap.ext fun a => by
    obtain ⟨b, hb⟩ := pow k a
    rw [hb, hk, zero_smul, LinearMap.zero_apply]⟩
  simpa using nil.isUnit_add_one

include T in
theorem AuxNs5263.aux_lem_29120 (h : (ℕ →₀ K) ≃ₗ[K] (ℕ →₀ K)) (v : ℕ → ℕ →₀ R) (aux_sym_6589 : ∀ l, aux_sym_2528 φ (v l) = h (single l 1)) :
    ∃ g : (ℕ →₀ R) ≃ₗ[R] (ℕ →₀ R), auxDef_4781 φ g = h ∧ ∀ l, g (single l 1) = v l := by
  let f : Module.End R (ℕ →₀ R) := linearCombination R v
  let f' : Module.End R (ℕ →₀ R) := linearCombination R fun l => T.lift (h.symm (single l 1))
  have hf : auxDef_9097 φ f = h.toLinearMap := by
    ext l : 2
    simp [aux_eq_lem_6150, f, aux_sym_6589]
  have hf' : auxDef_9097 φ f' = h.symm.toLinearMap := by
    ext l : 2
    simp [aux_eq_lem_6150, f', T.aux_eq_lem_11972]
  have right : IsUnit (f * f') := T.aux_lem_522 (by rw [aux_eq_lem_13826, hf, hf']; ext; simp)
  have left : IsUnit (f' * f) := T.aux_lem_522 (by rw [aux_eq_lem_13826, hf, hf']; ext; simp)
  rw [Module.End.isUnit_iff] at right left
  have bij : Function.Bijective f := ⟨.of_comp (f := f') left.1, .of_comp (g := f') right.2⟩
  refine ⟨LinearEquiv.ofBijective f bij, LinearEquiv.toLinearMap_injective hf, fun l => by simp [f]⟩
end Reduction

theorem linear_map_eventually_eq_of_lin_indep_lem {K σ : Type} [Field K] [Finite σ] (a : σ → ℕ →₀ K) (h : LinearIndependent K a)
    (i : σ ↪ ℕ) : ∃ g : (ℕ →₀ K) ≃ₗ[K] (ℕ →₀ K), (∀ᶠ n in atTop, g (single n 1) = single n 1) ∧
      ∀ l, g (single (i l) 1) = a l := by
  obtain ⟨s, hs⟩ : ∃ s : Finset ℕ, ∀ l, (a l).support ⊆ s ∧ i l ∈ s := by
    cases nonempty_fintype σ
    refine ⟨Finset.univ.biUnion fun l => insert (i l) (a l).support, fun l => ⟨fun k hk => ?_, ?_⟩⟩
    · exact Finset.mem_biUnion.2 ⟨l, Finset.mem_univ l, Finset.mem_insert_of_mem hk⟩
    · exact Finset.mem_biUnion.2 ⟨l, Finset.mem_univ l, Finset.mem_insert_self _ _⟩
  let V := supported K K (s : Set ℕ)
  let C := supported K K (s : Set ℕ)ᶜ
  have compl : IsCompl V C := ⟨disjoint_supported_supported disjoint_compl_right, by
    rw [codisjoint_iff, ← supported_union, Set.union_compl_self, supported_univ]⟩
  let v : σ → V := fun l => ⟨single (i l) 1, single_mem_supported K 1 (hs l).2⟩
  let w : σ → V := fun l => ⟨a l, (hs l).1⟩
  have aux_sym_6589 : LinearIndependent K v :=
    .of_comp V.subtype ((linearIndependent_single_one K ℕ).comp i i.injective)
  have hw : LinearIndependent K w := .of_comp V.subtype h
  have : FiniteDimensional K (Submodule.span K (Set.range v)) := .span_of_finite _ (Set.finite_range v)
  obtain ⟨g₀, hg₀⟩ := Submodule.exists_linearEquiv_restrict_eq
    ((Module.Basis.span aux_sym_6589).equiv (Module.Basis.span hw) (Equiv.refl σ))
  have move : ∀ l, g₀ (v l) = w l := fun l => by
    have := hg₀ (Module.Basis.span aux_sym_6589 l)
    rw [Module.Basis.equiv_apply, Module.Basis.span_apply, Module.Basis.span_apply] at this
    exact this.symm
  let E := V.prodEquivOfIsCompl C compl
  refine ⟨E.symm ≪≫ₗ g₀.prodCongr (.refl K C) ≪≫ₗ E, ?_, fun l => ?_⟩
  · filter_upwards [s.eventually_cofinite_notMem.filter_mono Nat.cofinite_eq_atTop.ge] with n hn
    have := Submodule.prodEquivOfIsCompl_symm_apply_right V C compl ⟨single n 1, single_mem_supported K 1 hn⟩
    simp only [LinearEquiv.trans_apply, E]
    rw [this]
    simp
  · have := Submodule.prodEquivOfIsCompl_symm_apply_left V C compl (v l)
    simp only [LinearEquiv.trans_apply, E]
    rw [this]
    simp [move, w]

end aux_sym_4249.aux_sym_1256.AuxNs6756
