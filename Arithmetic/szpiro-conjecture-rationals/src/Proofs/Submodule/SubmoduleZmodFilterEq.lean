module

public import Proofs.Measure.MeasureSubmoduleZmod

@[expose] public section

open Filter
noncomputable section
namespace aux_sym_4249.AuxNs4096.SubmoduleFilterNs
open aux_sym_4249.aux_sym_1256
variable {p m : ℕ}

abbrev co (p m : ℕ) (s : Set ℕ) : aux_sym_10453 p m := Finsupp.supported _ _ s

theorem aux_eq_lem_16334 (a : ℕ) : hyp (1 : aux_sym_2902 p m) a = co p m {a}ᶜ := (Finsupp.supported_eq_span_single _ _).symm

theorem submodule_eq_lem_26 (a : ℕ) : Submodule.span _ {(aux_sym_253 a : aux_sym_7019 p m)} = co p m {a} := by
  rw [co, Finsupp.supported_eq_span_single, Set.image_singleton]

theorem aux_iff_lem_1179 {a : ℕ} {v : aux_sym_7019 p m} : v ∈ hyp (1 : aux_sym_2902 p m) a ↔ v a = 0 := by
  simp [aux_eq_lem_16334, Finsupp.mem_supported']

theorem of_finset_lem_280 (s : Finset ℕ) : (co p m s).FG := by
  rw [co, Finsupp.supported_eq_span_single]
  exact Submodule.fg_span (s.finite_toSet.image _)

theorem aux_lem_1066 {s : Set ℕ} (hs : sᶜ.Finite) : AuxNs3202 (co p m s) := by
  rw [AuxNs3202, ← Nat.cofinite_eq_atTop]
  exact hs.subset fun l hl hs => hl (Finsupp.single_mem_supported (ZMod (p ^ (m + 1))) 1 hs)

theorem aux_lem_29568 (s : Set ℕ) : IsCompl (co p m s) (co p m sᶜ) :=
  ⟨Finsupp.disjoint_supported_supported disjoint_compl_right, by
    rw [codisjoint_iff, ← Finsupp.supported_union, Set.union_compl_self, Finsupp.supported_univ]⟩

theorem aux_lem_3289 {a : ℕ} {v : aux_sym_7019 p m} (h : v a = 1) : IsCompl (Submodule.span _ {v}) (hyp (1 : aux_sym_2902 p m) a) := by
  constructor
  · rw [Submodule.disjoint_def]
    intro w hw hw'
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hw
    have hc : c = 0 := by simpa [h] using aux_iff_lem_1179.1 hw'
    rw [hc, zero_smul]
  · rw [codisjoint_iff, eq_top_iff]
    intro w _
    rw [← add_sub_cancel (w a • v) w]
    exact Submodule.add_mem_sup (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v))
      (aux_iff_lem_1179.2 (by simp [h]))

theorem aux_lem_3249 (a : ℕ) : AuxNs3202 (hyp (1 : aux_sym_2902 p m) a) := aux_eq_lem_16334 (p := p) (m := m) a ▸ aux_lem_1066 (by simp)

def aux_sym_294 (k : ℕ →₀ ℤ) (c : ℤ) : ℕ →₀ ℤ := k.mapRange (fun z => if z = c ∧ z ≠ 0 then 1 else 0) (by simp)

theorem aux_eq_zero_lem_1016 (k : ℕ →₀ ℤ) : aux_sym_294 k 0 = 0 := by
  ext l
  simp [aux_sym_294]

theorem aux_eq_lem_15009 (k : ℕ →₀ ℤ) {c : ℤ} (hc : c ≠ 0) (l : ℕ) : aux_sym_294 k c l = if k l = c then 1 else 0 := by
  rw [aux_sym_294, Finsupp.mapRange_apply]
  exact if_congr ⟨And.left, fun h => ⟨h, h ▸ hc⟩⟩ rfl rfl

theorem sum_eq_lem_914 (k : ℕ →₀ ℤ) {s : Finset ℤ} (hs : k.frange ⊆ s) : ∑ c ∈ s, c • aux_sym_294 k c = k := by
  ext l
  rw [Finsupp.finsetSum_apply, Finset.sum_eq_single (k l)]
  · by_cases h : k l = 0 <;> simp [aux_sym_294, h]
  · intro c _ hc
    simp [aux_sym_294, hc.symm]
  · intro hl
    have h : k l = 0 := by_contra fun h => hl (hs (Finsupp.mem_frange.2 ⟨h, l, rfl⟩))
    simp [h]

theorem aux_lem_29386 (k : ℕ →₀ ℤ) (c : ℤ) : co p m {l | k l = c}ᶜ = ⨆ c' : {c' // c' ≠ c}, co p m {l | k l = c'} := by
  rw [← Finsupp.supported_iUnion]
  congr 1
  ext l
  simp

theorem eq_of_i_sup_lem_4 {k : ℕ →₀ ℤ} {N : aux_sym_10453 p m} (e : N = ⨆ c, N ⊓ co p m {l | k l = c}) (c : ℤ) :
    N = N ⊓ co p m {l | k l = c} ⊔ N ⊓ co p m {l | k l = c}ᶜ := by
  refine le_antisymm (e.le.trans (iSup_le fun c' => ?_)) (sup_le inf_le_left inf_le_left)
  rcases eq_or_ne c' c with rfl | ne
  · exact le_sup_left
  · exact le_sup_of_le_right (inf_le_inf_left _ (Finsupp.supported_mono fun l (hl : k l = c') => hl.trans_ne ne))

end aux_sym_4249.AuxNs4096.SubmoduleFilterNs
