module
public import Proofs.Submodule.SubmoduleLinearMapZmod8

@[expose] public section
open scoped BigOperators
noncomputable section
namespace aux_sym_4249.AuxNs4096.AuxNs3996
open aux_sym_1256
variable {p m : ℕ} {ι : ℕ ↪ ℕ} {g : aux_sym_2902 p m} {d : ℕ} {a : aux_sym_7019 p m}

theorem aux_lem_8707 : a ∈ low p m d ↔ ∀ l, d ≤ l → a l = 0 := by
  simp only [low, Finsupp.mem_supported', Set.mem_Iio, not_lt]

theorem sum_eq_lem_670 (h : a ∈ low p m d) : a = ∑ l : Fin d, a l • aux_sym_253 l := by
  ext k
  rw [Finsupp.finsetSum_apply]
  by_cases hk : k < d
  · rw [Finset.sum_eq_single ⟨k, hk⟩ (fun l _ e => by simp [Fin.val_ne_of_ne e]) (by simp)]
    simp
  · rw [aux_lem_8707.1 h k (not_lt.1 hk)]
    exact (Finset.sum_eq_zero fun l _ => by simp [(l.2.trans_le (not_lt.1 hk)).ne]).symm

theorem sum_eq_lem_91 (h : g.1.symm a ∈ low p m d) :
    aux_sym_4243 ι a = fun ω => ∑ l : Fin d, g.1.symm a l * aux_sym_4243 ι (aux_sym_1256.aux_sym_53 g l) ω := by
  have sum : ∀ (s : Finset (Fin d)) (b : Fin d → aux_sym_7019 p m), aux_sym_4243 ι (∑ l ∈ s, b l) = fun ω => ∑ l ∈ s, aux_sym_4243 ι (b l) ω := by
    intro s b
    induction s using Finset.induction_on with
    | empty => exact funext fun ω => by simp [aux_sym_198]
    | insert l s hl ih => simp only [Finset.sum_insert hl, aux_lem_32335, ih]
  have coords : a = ∑ l : Fin d, g.1.symm a l • aux_sym_1256.aux_sym_53 g l := by
    conv_lhs => rw [← g.1.apply_symm_apply a, sum_eq_lem_670 h]
    simp only [map_sum, map_smul]
  conv_lhs => rw [coords, sum]
  simp only [aux_eq_lem_4425]

theorem aux_mem_lem_1251 (hg : AuxNs4788.AuxStruct101 g d) (h : a ∈ low p m d) : g.1 a ∈ low p m d := by
  rw [sum_eq_lem_670 h, map_sum]
  refine Submodule.sum_mem _ fun l _ => ?_
  rw [map_smul]
  exact Submodule.smul_mem _ _ fun k hk => Finset.mem_range.1 (hg.2 l l.2 hk)

variable [Fact p.Prime]

theorem aux_eq_lem_11951 (hg : AuxNs4788.AuxStruct101 g d) (hg' : AuxNs4788.AuxStruct101 g⁻¹ d) : low p m d = aux_decl_431 g fun _ : Fin d => m + 1 := by
  ext a
  rw [zmod_iff_lem_12 fun _ => le_rfl, ← aux_lem_8707]
  simp only [Nat.sub_self, pow_zero, one_dvd, implies_true, true_and]
  exact ⟨aux_mem_lem_1251 hg', fun h => g.1.apply_symm_apply a ▸ aux_mem_lem_1251 hg h⟩

theorem aux_lem_32114 (hg : AuxNs4788.AuxStruct101 g d) (hg' : AuxNs4788.AuxStruct101 g⁻¹ d) :
    auxDef_10189 (aux_sym_9859 (finsetDef_233 (p ^ (m + 1)) ι d)) (fun ω (l : Fin d) => aux_sym_4243 ι (aux_sym_1256.aux_sym_53 g l) ω) ∧
    auxDef_10189 (fun ω (l : Fin d) => aux_sym_4243 ι (aux_sym_1256.aux_sym_53 g l) ω) (aux_sym_9859 (finsetDef_233 (p ^ (m + 1)) ι d)) := by
  have two : 2 ≤ p ^ (m + 1) := (Fact.out : p.Prime).two_le.trans (Nat.le_self_pow m.succ_ne_zero p)
  have one : ∀ l : Fin d, (aux_sym_253 l : aux_sym_7019 p m) ∈ low p m d := fun l =>
    aux_lem_8707.2 fun k hk => by simp [(l.2.trans_le hk).ne]
  refine ⟨fun ω ω' e => ?_, fun ω ω' e => funext fun l => ?_⟩
  · refine (Setoid.ext_iff.1 (aux_lem_7689 ι two d) ω ω').1 (funext fun l => ?_)
    beta_reduce
    rw [← finsupp_eq_lem_8, show aux_sym_198 _ ι (Finsupp.single (l : ℕ) 1) = _ from sum_eq_lem_91 (aux_mem_lem_1251 hg' (one l))]
    exact Finset.sum_congr rfl fun k _ => congrArg _ (congrFun e k)
  · exact of_zmod_finset_lem_26 ι (hg.2 l l.2) fun n hn => congrFun e ⟨n, hn⟩

theorem aux_le_lem_4678 {N : aux_sym_10453 p m} (h : N.FG) :
    ∃ (g : aux_sym_2902 p m) (d : ℕ) (j : Fin d → ℕ), (∀ l, j l ≤ m + 1) ∧ N = aux_decl_431 g j :=
  let ⟨d, hd⟩ := aux_iff_lem_159.1 h
  let ⟨g, j, _, _, hj, e⟩ := aux_lem_28873 hd
  ⟨g, d, j, hj, e⟩

end aux_sym_4249.AuxNs4096.AuxNs3996
