module

public import Proofs.MatrixLinear.MatrixLinearNs1650ModulesCoreArithmeticNs3798

@[expose] public section

open Filter
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650.MatrixLinearNs2354
open PlacedTensorLiouville.MatrixLinearNs370
variable {p m : ℕ}

abbrev co (p m : ℕ) (s : Set ℕ) : CoreArithmeticNs3798 p m := Finsupp.supported _ _ s

theorem submodule_supp_eq_lem_4 (a : ℕ) : hyp (1 : MatrixLinearNs806 p m) a = co p m {a}ᶜ := (Finsupp.supported_eq_span_single _ _).symm

theorem submodule_supp_iff_lem_2 (a : ℕ) : Submodule.span _ {(convexMeasureDef_40 a : IsSubmoduleIffPred42 p m)} = co p m {a} := by
  rw [co, Finsupp.supported_eq_span_single, Set.image_singleton]

theorem supp_iff_lem_42 {a : ℕ} {v : IsSubmoduleIffPred42 p m} : v ∈ hyp (1 : MatrixLinearNs806 p m) a ↔ v a = 0 := by
  simp [submodule_supp_eq_lem_4, Finsupp.mem_supported']

theorem submodule_supp_eq_lem (s : Finset ℕ) : (co p m s).FG := by
  rw [co, Finsupp.supported_eq_span_single]
  exact Submodule.fg_span (s.finite_toSet.image _)

theorem supp_zmod_eq_lem {s : Set ℕ} (hs : sᶜ.Finite) : MatrixLinearNs1254 (co p m s) := by
  rw [MatrixLinearNs1254, ← Nat.cofinite_eq_atTop]
  exact hs.subset fun l hl hs => hl (Finsupp.single_mem_supported (ZMod (p ^ (m + 1))) 1 hs)

theorem submodule_supp_eq_lem_2 (s : Set ℕ) : IsCompl (co p m s) (co p m sᶜ) :=
  ⟨Finsupp.disjoint_supported_supported disjoint_compl_right, by
    rw [codisjoint_iff, ← Finsupp.supported_union, Set.union_compl_self, Finsupp.supported_univ]⟩

theorem submodule_eq_lem_44 {a : ℕ} {v : IsSubmoduleIffPred42 p m} (h : v a = 1) : IsCompl (Submodule.span _ {v}) (hyp (1 : MatrixLinearNs806 p m) a) := by
  constructor
  · rw [Submodule.disjoint_def]
    intro w hw hw'
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hw
    have hc : c = 0 := by simpa [h] using supp_iff_lem_42.1 hw'
    rw [hc, zero_smul]
  · rw [codisjoint_iff, eq_top_iff]
    intro w _
    rw [← add_sub_cancel (w a • v) w]
    exact Submodule.add_mem_sup (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v))
      (supp_iff_lem_42.2 (by simp [h]))

theorem matrix_linear_eq_lem_1352 (a : ℕ) : MatrixLinearNs1254 (hyp (1 : MatrixLinearNs806 p m) a) := submodule_supp_eq_lem_4 (p := p) (m := m) a ▸ supp_zmod_eq_lem (by simp)

def propIndicator (k : ℕ →₀ ℤ) (c : ℤ) : ℕ →₀ ℤ := k.mapRange (fun z => if z = c ∧ z ≠ 0 then 1 else 0) (by simp)

theorem matrix_linear_ne_zero_lem_410 (k : ℕ →₀ ℤ) : propIndicator k 0 = 0 := by
  ext l
  simp [propIndicator]

theorem sum_mem_lem_1978 (k : ℕ →₀ ℤ) {c : ℤ} (hc : c ≠ 0) (l : ℕ) : propIndicator k c l = if k l = c then 1 else 0 := by
  rw [propIndicator, Finsupp.mapRange_apply]
  exact if_congr ⟨And.left, fun h => ⟨h, h ▸ hc⟩⟩ rfl rfl

theorem sum_eq_lem_2570 (k : ℕ →₀ ℤ) {s : Finset ℤ} (hs : k.frange ⊆ s) : ∑ c ∈ s, c • propIndicator k c = k := by
  ext l
  rw [Finsupp.finsetSum_apply, Finset.sum_eq_single (k l)]
  · by_cases h : k l = 0 <;> simp [propIndicator, h]
  · intro c _ hc
    simp [propIndicator, hc.symm]
  · intro hl
    have h : k l = 0 := by_contra fun h => hl (hs (Finsupp.mem_frange.2 ⟨h, l, rfl⟩))
    simp [h]

theorem supp_abs_ne_lem (k : ℕ →₀ ℤ) (c : ℤ) : co p m {l | k l = c}ᶜ = ⨆ c' : {c' // c' ≠ c}, co p m {l | k l = c'} := by
  rw [← Finsupp.supported_iUnion]
  congr 1
  ext l
  simp

theorem abs_eq_lem_1302 {k : ℕ →₀ ℤ} {N : CoreArithmeticNs3798 p m} (e : N = ⨆ c, N ⊓ co p m {l | k l = c}) (c : ℤ) :
    N = N ⊓ co p m {l | k l = c} ⊔ N ⊓ co p m {l | k l = c}ᶜ := by
  refine le_antisymm (e.le.trans (iSup_le fun c' => ?_)) (sup_le inf_le_left inf_le_left)
  rcases eq_or_ne c' c with rfl | ne
  · exact le_sup_left
  · exact le_sup_of_le_right (inf_le_inf_left _ (Finsupp.supported_mono fun l (hl : k l = c') => hl.trans_ne ne))

end PlacedTensorLiouville.MatrixLinearNs1650.MatrixLinearNs2354
