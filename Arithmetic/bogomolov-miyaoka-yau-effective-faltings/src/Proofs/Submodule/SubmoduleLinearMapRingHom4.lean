import Proofs.General.AuxDefs40

noncomputable section

namespace aux_sym_5167.AuxNs2369

open aux_sym_7962

namespace AuxNs5649

variable {k K : Type} [Field k] [Field K] [Algebra k K]

def rep (k K : Type) [Field k] [Field K] [Algebra k K] :
    Submodule k (ValuationSubring K → K) where
  carrier := {r | {W : ValuationSubring K | Over k W ∧ r W ∉ W}.Finite}
  zero_mem' := by
    simp only [Set.mem_setOf_eq, Pi.zero_apply, zero_mem, not_true_eq_false, and_false,
      Set.setOf_false, Set.finite_empty]
  add_mem' := by
    intro r s hr hs
    refine (Set.Finite.union hr hs).subset ?_
    rintro W ⟨hW, h⟩
    by_contra h'
    simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_and, not_not] at h'
    exact h (add_mem (h'.1 hW) (h'.2 hW))
  smul_mem' := by
    intro c r hr
    refine Set.Finite.subset hr ?_
    rintro W ⟨hW, h⟩
    refine ⟨hW, fun h' => h ?_⟩
    simp only [Pi.smul_apply, Algebra.smul_def]
    exact mul_mem (hW c) h'

def aux_decl_440 (k K : Type) [Field k] [Field K] [Algebra k K] :
    Submodule k (ValuationSubring K → K) where
  carrier := {r | ∀ W : ValuationSubring K, Over k W → r W ∈ W}
  zero_mem' := fun W _ => zero_mem W
  add_mem' := fun hr hs W hW => add_mem (hr W hW) (hs W hW)
  smul_mem' := fun c r hr W hW => by
    simp only [Pi.smul_apply, Algebra.smul_def]
    exact mul_mem (hW c) (hr W hW)

def aux_decl_431 (k K : Type) [Field k] [Field K] [Algebra k K] : K →ₗ[k] ValuationSubring K → K :=
  LinearMap.pi fun _ => LinearMap.id

def null (k K : Type) [Field k] [Field K] [Algebra k K] : Submodule k (ValuationSubring K → K) :=
  aux_decl_440 k K ⊔ LinearMap.range (aux_decl_431 k K)

abbrev aux_sym_96 (k K : Type) [Field k] [Field K] [Algebra k K] : Type :=
  rep k K ⧸ (null k K).comap (rep k K).subtype

open Classical in
def aux_sym_10485 (A : Subalgebra k K) : K →ₗ[k] ValuationSubring K → K where
  toFun f W := if (A : Set K) ⊆ W then f else 0
  map_add' f g := by
    funext W
    simp only [Pi.add_apply]
    split_ifs <;> simp
  map_smul' c f := by
    funext W
    simp only [Pi.smul_apply, RingHom.id_apply]
    split_ifs <;> simp

theorem of_subalgebra_lem_51 {A : Subalgebra k K} {W : ValuationSubring K} (h : (A : Set K) ⊆ W) : Over k W :=
  fun c => h (A.algebraMap_mem c)

theorem of_subalgebra_lem {A B : Subalgebra k K} {W : ValuationSubring K} (hA : (A : Set K) ⊆ W)
    (hB : (B : Set K) ⊆ W) : ((A ⊔ B : Subalgebra k K) : Set K) ⊆ W := by
  let V : Subalgebra k K := { W.toSubring with algebraMap_mem' := of_subalgebra_lem_51 hA }
  exact (sup_le (show A ≤ V from fun x hx => hA hx) (show B ≤ V from fun x hx => hB hx) :
    A ⊔ B ≤ V)

theorem aux_lem_40 (hO : subringDef_28) {A : Subalgebra k K} (hA : SubalgebraStruct2 A) (C : Subalgebra k K)
    (hAC : A ≤ C) (f : K) (h : ∀ W : ValuationSubring K, (C : Set K) ⊆ W → f ∈ W) : f ∈ C :=
  (hO K A.toSubring hA.fld_1644 hA.fraction).1 C.toSubring (fun _ hx => hAC hx) f h

theorem approx (hP : AuxNs5072) {A : Subalgebra k K} (hA : SubalgebraStruct2 A)
    (r : ValuationSubring K → K) (hr : {W : ValuationSubring K | Over k W ∧ r W ∉ W}.Finite) :
    ∃ f : K, ∀ W : ValuationSubring K, (A : Set K) ⊆ W → r W - f ∈ W := by
  classical
  let S := hr.toFinset.filter fun W : ValuationSubring K => (A : Set K) ⊆ W
  obtain ⟨f, h1, h2⟩ := hP K A.toSubring hA.fld_1644 hA.fraction S r 1
    (fun P hP => (Finset.mem_filter.mp hP).2)
  refine ⟨f, fun W hW => ?_⟩
  by_cases hS : W ∈ S
  · have := neg_mem (h1 W hS)
    rwa [one_mul, neg_sub] at this
  · have h_step_4301 : r W ∈ W := by
      by_contra h
      exact hS (Finset.mem_filter.mpr ⟨hr.mem_toFinset.mpr ⟨of_subalgebra_lem_51 hW, h⟩, hW⟩)
    exact sub_mem h_step_4301 (h2 W hS hW)

theorem aux_iff_lem_1220 {r : ValuationSubring K → K} :
    r ∈ aux_decl_440 k K ↔ ∀ W : ValuationSubring K, Over k W → r W ∈ W :=
  Iff.rfl

theorem aux_eq_lem_11 (f : K) (W : ValuationSubring K) : aux_decl_431 k K f W = f :=
  rfl

open Classical in
theorem aux_eq_lem_1098 (A : Subalgebra k K) (f : K) (W : ValuationSubring K) :
    aux_sym_10485 A f W = if (A : Set K) ⊆ W then f else 0 :=
  rfl

theorem mem_of_subalgebra_lem_30 (hF : ∀ f : K, {W : ValuationSubring K | Over k W ∧ f ∉ W}.Finite)
    (A : Subalgebra k K) (f : K) : aux_sym_10485 A f ∈ rep k K := by
  refine Set.Finite.subset (hF f) ?_
  rintro W ⟨hW, h⟩
  refine ⟨hW, fun hf => h ?_⟩
  rw [aux_eq_lem_1098]
  split_ifs
  · exact hf
  · exact zero_mem W

theorem iff_of_subalgebra_lem_7 (hO : subringDef_28) {A B : Subalgebra k K} (hc : AuxNs295 A B) {f : K}
    (hf : f ∈ A ⊔ B) : aux_sym_10485 A f ∈ null k K ↔ f ∈ A.toSubmodule ⊔ B.toSubmodule := by
  constructor
  · intro h
    obtain ⟨y, hy, z, ⟨g, rfl⟩, hsum⟩ := Submodule.mem_sup.mp h
    have e1 : ∀ W : ValuationSubring K, (A : Set K) ⊆ W → y W + g = f := fun W h_step_25723 => by
      have := congrFun hsum W
      rwa [Pi.add_apply, aux_eq_lem_11, aux_eq_lem_1098, if_pos h_step_25723] at this
    have e2 : ∀ W : ValuationSubring K, ¬ (A : Set K) ⊆ W → y W + g = 0 := fun W h_step_25723 => by
      have := congrFun hsum W
      rwa [Pi.add_apply, aux_eq_lem_11, aux_eq_lem_1098, if_neg h_step_25723] at this
    have hfg : f - g ∈ A := aux_lem_40 hO hc.1 A le_rfl _ fun W h_step_25723 => by
      rw [show f - g = y W by linear_combination -(e1 W h_step_25723)]
      exact aux_iff_lem_1220.mp hy W (of_subalgebra_lem_51 h_step_25723)
    have hg : g ∈ B := aux_lem_40 hO hc.2.1 B le_rfl _ fun W h_step_41714 => by
      by_cases h_step_25723 : (A : Set K) ⊆ W
      · rw [show g = f - y W by linear_combination e1 W h_step_25723]
        exact sub_mem (of_subalgebra_lem h_step_25723 h_step_41714 hf) (aux_iff_lem_1220.mp hy W (of_subalgebra_lem_51 h_step_25723))
      · rw [show g = -y W by linear_combination e2 W h_step_25723]
        exact neg_mem (aux_iff_lem_1220.mp hy W (of_subalgebra_lem_51 h_step_41714))
    exact Submodule.mem_sup.mpr ⟨f - g, hfg, g, hg, sub_add_cancel f g⟩
  · intro h
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp h
    refine Submodule.mem_sup.mpr ⟨aux_sym_10485 A (a + b) - aux_decl_431 k K b, ?_, aux_decl_431 k K b, ⟨b, rfl⟩,
      sub_add_cancel _ _⟩
    refine aux_iff_lem_1220.mpr fun W hW => ?_
    by_cases h_step_25723 : (A : Set K) ⊆ W
    · rw [Pi.sub_apply, aux_eq_lem_1098, if_pos h_step_25723, aux_eq_lem_11, add_sub_cancel_right]
      exact h_step_25723 ha
    · have h_step_41714 := (hc.2.2 W hW).resolve_left h_step_25723
      rw [Pi.sub_apply, aux_eq_lem_1098, if_neg h_step_25723, aux_eq_lem_11, zero_sub]
      exact neg_mem (h_step_41714 hb)

theorem aux_decl_377 (hO : subringDef_28) (hP : AuxNs5072)
    (hF : ∀ f : K, {W : ValuationSubring K | Over k W ∧ f ∉ W}.Finite)
    (A B : Subalgebra k K) (hc : AuxNs295 A B) : Nonempty (H A B ≃ₗ[k] aux_sym_96 k K) := by
  let φ : (A ⊔ B).toSubmodule →ₗ[k] aux_sym_96 k K :=
    ((null k K).comap (rep k K).subtype).mkQ ∘ₗ
      ((aux_sym_10485 A).codRestrict (rep k K) (mem_of_subalgebra_lem_30 hF A)) ∘ₗ (A ⊔ B).toSubmodule.subtype
  have aux_sym_5181 : LinearMap.ker φ =
      (A.toSubmodule ⊔ B.toSubmodule).submoduleOf (A ⊔ B).toSubmodule := by
    ext x
    rw [LinearMap.mem_ker, Submodule.submoduleOf, Submodule.mem_comap]
    simp only [φ, LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
      Submodule.mem_comap, Submodule.coe_subtype, LinearMap.codRestrict_apply]
    exact iff_of_subalgebra_lem_7 hO hc x.2
  have hsurj : Function.Surjective φ := by
    intro q
    obtain ⟨⟨r, hr⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    obtain ⟨f1, h1⟩ := approx hP hc.1 r hr
    have hr' : {W : ValuationSubring K | Over k W ∧ r W - f1 ∉ W}.Finite := by
      refine (Set.Finite.union hr (hF f1)).subset ?_
      rintro W ⟨hW, h⟩
      by_contra h'
      simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_and, not_not] at h'
      exact h (sub_mem (h'.1 hW) (h'.2 hW))
    obtain ⟨g, h2⟩ := approx hP hc.2.1 (fun W => r W - f1) hr'
    have hg : g ∈ A ⊔ B := aux_lem_40 hO hc.1 (A ⊔ B) le_sup_left g fun W hW => by
      have h_step_25723 : (A : Set K) ⊆ W := fun x hx => hW (le_sup_left (a := A) (b := B) hx)
      have h_step_41714 : (B : Set K) ⊆ W := fun x hx => hW (le_sup_right (a := A) (b := B) hx)
      rw [show g = (r W - f1) - (r W - f1 - g) by ring]
      exact sub_mem (h1 W h_step_25723) (h2 W h_step_41714)
    refine ⟨⟨-g, neg_mem hg⟩, ?_⟩
    simp only [φ, LinearMap.comp_apply, Submodule.mkQ_apply]
    rw [Submodule.Quotient.eq, Submodule.mem_comap]
    simp only [Submodule.coe_subtype, Submodule.coe_sub, LinearMap.codRestrict_apply]
    refine Submodule.mem_sup.mpr ⟨aux_sym_10485 A (-g) - r + aux_decl_431 k K (f1 + g), ?_,
      aux_decl_431 k K (-(f1 + g)), ⟨_, rfl⟩,
      by rw [add_assoc, ← map_add, add_neg_cancel, map_zero, add_zero]⟩
    refine aux_iff_lem_1220.mpr fun W hW => ?_
    by_cases h_step_25723 : (A : Set K) ⊆ W
    · rw [Pi.add_apply, Pi.sub_apply, aux_eq_lem_1098, if_pos h_step_25723, aux_eq_lem_11,
        show -g - r W + (f1 + g) = -(r W - f1) by ring]
      exact neg_mem (h1 W h_step_25723)
    · have h_step_41714 := (hc.2.2 W hW).resolve_left h_step_25723
      rw [Pi.add_apply, Pi.sub_apply, aux_eq_lem_1098, if_neg h_step_25723, aux_eq_lem_11,
        show (0 : K) - r W + (f1 + g) = -(r W - f1 - g) by ring]
      exact neg_mem (h2 W h_step_41714)
  exact ⟨(Submodule.quotEquivOfEq _ _ aux_sym_5181.symm).trans (φ.quotKerEquivOfSurjective hsurj)⟩

end AuxNs5649

theorem AuxNs5649 : auxDef_199 := by
  intro hO hP hPl k K _ _ _ _ hK A B A' B' hc hc'
  have hF := (hPl k K hK).1
  obtain ⟨e⟩ := AuxNs5649.aux_decl_377 hO hP hF A B hc
  obtain ⟨e'⟩ := AuxNs5649.aux_decl_377 hO hP hF A' B' hc'
  exact ⟨e.trans e'.symm⟩

end aux_sym_5167.AuxNs2369
