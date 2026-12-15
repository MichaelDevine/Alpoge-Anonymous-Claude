module

public import Proofs.MatrixLinear.MatrixLinearNs1650ModulesCoreArithmeticNs3798

@[expose] public section

open Filter
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650.MatrixLinearNs2354
open PlacedTensorLiouville.MatrixLinearNs370
variable {p m : ℕ}

abbrev co (p m : ℕ) (s : Set ℕ) : CoreArithmeticNs3798 p m := Finsupp.supported _ _ s

theorem submodule_supp_eq_lem_4 (a : ℕ) : hyp (1 : MatrixLinearNs806 p m) a = co p m {a}ᶜ := by
  rw [co, Finsupp.supported_eq_span_single]; rfl

theorem submodule_supp_iff_lem_2 (a : ℕ) : Submodule.span _ {(convexMeasureDef_40 a : IsSubmoduleIffPred42 p m)} = co p m {a} := by
  rw [co, Finsupp.supported_eq_span_single, Set.image_singleton]

theorem supp_iff_lem_42 {a : ℕ} {v : IsSubmoduleIffPred42 p m} : v ∈ hyp (1 : MatrixLinearNs806 p m) a ↔ v a = 0 := by
  simp [submodule_supp_eq_lem_4, Finsupp.mem_supported']

theorem submodule_supp_eq_lem (s : Finset ℕ) : (co p m s).FG := by
  rw [co, Finsupp.supported_eq_span_single]
  exact Submodule.fg_span (s.finite_toSet.image _)

theorem supp_zmod_eq_lem {s : Set ℕ} (hs : sᶜ.Finite) : MatrixLinearNs1254 (co p m s) := by
  rw [MatrixLinearNs1254, ← Nat.cofinite_eq_atTop]
  exact mem_of_superset hs.compl_mem_cofinite fun l hl =>
    show convexMeasureDef_40 l ∈ co p m s from Finsupp.single_mem_supported _ _ (by simpa using hl)

theorem submodule_supp_eq_lem_2 (s : Set ℕ) : IsCompl (co p m s) (co p m sᶜ) :=
  ⟨Finsupp.disjoint_supported_supported disjoint_compl_right, codisjoint_iff.2 (by
    rw [co, co, ← Finsupp.supported_union, Set.union_compl_self, Finsupp.supported_univ])⟩

theorem submodule_eq_lem_44 {a : ℕ} {v : IsSubmoduleIffPred42 p m} (h : v a = 1) :
    IsCompl (Submodule.span _ {v}) (hyp (1 : MatrixLinearNs806 p m) a) := by
  refine ⟨Submodule.disjoint_def.2 fun w hw hw' => ?_,
    codisjoint_iff.2 (eq_top_iff.2 fun w _ => ?_)⟩
  · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hw
    simp [(by simpa [h] using supp_iff_lem_42.1 hw' : c = 0)]
  · exact Submodule.mem_sup.2 ⟨_, Submodule.mem_span_singleton.2 ⟨w a, rfl⟩, _,
      supp_iff_lem_42.2 (by simp [h]), add_sub_cancel _ w⟩

theorem matrix_linear_eq_lem_1352 (a : ℕ) : MatrixLinearNs1254 (hyp (1 : MatrixLinearNs806 p m) a) :=
  submodule_supp_eq_lem_4 a ▸ supp_zmod_eq_lem (by simp)

def propIndicator (k : ℕ →₀ ℤ) (c : ℤ) : ℕ →₀ ℤ :=
  k.mapRange (fun z => if z = c ∧ z ≠ 0 then 1 else 0) (by simp)

theorem matrix_linear_ne_zero_lem_410 (k : ℕ →₀ ℤ) : propIndicator k 0 = 0 := by
  ext; simp [propIndicator]

theorem sum_mem_lem_1978 (k : ℕ →₀ ℤ) {c : ℤ} (hc : c ≠ 0) (l : ℕ) :
    propIndicator k c l = if k l = c then 1 else 0 := by
  by_cases h : k l = c <;> simp [propIndicator, h, hc]

theorem sum_eq_lem_2570 (k : ℕ →₀ ℤ) {s : Finset ℤ} (hs : k.frange ⊆ s) : ∑ c ∈ s, c • propIndicator k c = k := by
  ext l
  rw [Finsupp.finset_sum_apply]
  by_cases h0 : k l = 0
  · exact (Finset.sum_eq_zero fun c _ => by simp [propIndicator, h0]).trans h0.symm
  · rw [Finset.sum_eq_single_of_mem (k l) (hs (Finsupp.mem_frange.2 ⟨h0, l, rfl⟩))
      fun c _ hc => by simp [propIndicator, Ne.symm hc]]
    simp [propIndicator, h0]

theorem supp_abs_ne_lem (k : ℕ →₀ ℤ) (c : ℤ) :
    co p m {l | k l = c}ᶜ = ⨆ c' : {c' // c' ≠ c}, co p m {l | k l = c'} := by
  rw [← Finsupp.supported_iUnion]; congr; ext; simp

theorem abs_eq_lem_1302 {k : ℕ →₀ ℤ} {N : CoreArithmeticNs3798 p m} (e : N = ⨆ c, N ⊓ co p m {l | k l = c}) (c : ℤ) :
    N = N ⊓ co p m {l | k l = c} ⊔ N ⊓ co p m {l | k l = c}ᶜ := by
  refine le_antisymm ?_ (sup_le inf_le_left inf_le_left)
  conv_lhs => rw [e]
  refine iSup_le fun c' => ?_
  rcases eq_or_ne c' c with rfl | h
  · exact le_sup_left
  · exact le_sup_of_le_right (inf_le_inf_left _
      (Finsupp.supported_mono fun _ hl => Eq.trans_ne hl h))

end PlacedTensorLiouville.MatrixLinearNs1650.MatrixLinearNs2354
