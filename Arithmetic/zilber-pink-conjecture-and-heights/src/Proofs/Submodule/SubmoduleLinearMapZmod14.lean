module
public import Proofs.Submodule.SubmoduleLinearMapZmod19

@[expose] public section
open scoped BigOperators
noncomputable section
namespace aux_sym_4249.AuxNs4096.AuxNs3996
open aux_sym_1256
variable {p m : ℕ} {ι : ℕ ↪ ℕ} {g : aux_sym_2902 p m} {d : ℕ} {a : aux_sym_7019 p m}

private def auxDef_5564 (ι : ℕ ↪ ℕ) (ω : aux_sym_1797) : aux_sym_7019 p m →ₗ[ZMod (p ^ (m + 1))] ZMod (p ^ (m + 1)) where
  toFun a := aux_sym_4243 ι a ω
  map_add' a b := congrFun (aux_lem_32335 ι a b) ω
  map_smul' c a := congrFun (aux_eq_lem_4425 ι c a) ω

theorem aux_lem_8707 : a ∈ low p m d ↔ ∀ l, d ≤ l → a l = 0 := by
  simp only [low, Finsupp.mem_supported', Set.mem_Iio, not_lt]

theorem sum_eq_lem_670 (h : a ∈ low p m d) : a = ∑ l : Fin d, a l • aux_sym_253 l := by
  ext k
  rw [Finsupp.finsetSum_apply]
  simp only [aux_sym_253, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one,
    mul_zero]
  rw [Fin.sum_univ_eq_sum_range (fun l => if l = k then a l else 0), Finset.sum_ite_eq']
  split_ifs with hk
  · rfl
  · exact aux_lem_8707.1 h k (by simpa using hk)

private theorem aux_mem_lem_228 (hg : AuxNs4788.AuxStruct101 g d) (l : Fin d) : aux_sym_1256.aux_sym_53 g l ∈ low p m d :=
  aux_lem_8707.2 fun k hk => Finsupp.notMem_support_iff.1 fun hm => by
    have := Finset.mem_range.1 (hg.2 l l.2 hm)
    omega

theorem sum_eq_lem_91 (h : g.1.symm a ∈ low p m d) :
    aux_sym_4243 ι a = fun ω => ∑ l : Fin d, g.1.symm a l * aux_sym_4243 ι (aux_sym_1256.aux_sym_53 g l) ω := by
  funext ω
  change auxDef_5564 ι ω a = _
  conv_lhs => rw [← g.1.apply_symm_apply a, sum_eq_lem_670 h]
  simp only [map_sum, map_smul, smul_eq_mul]
  rfl

theorem aux_mem_lem_1251 (hg : AuxNs4788.AuxStruct101 g d) (h : a ∈ low p m d) : g.1 a ∈ low p m d := by
  rw [sum_eq_lem_670 h, map_sum]
  exact Submodule.sum_mem _ fun l _ => by
    rw [map_smul]
    exact Submodule.smul_mem _ _ (aux_mem_lem_228 hg l)

variable [Fact p.Prime]

theorem aux_eq_lem_11951 (hg : AuxNs4788.AuxStruct101 g d) (hg' : AuxNs4788.AuxStruct101 g⁻¹ d) :
    low p m d = aux_decl_431 g fun _ : Fin d => m + 1 := by
  ext a
  rw [zmod_iff_lem_12 fun _ => le_rfl]
  simp [← aux_lem_8707]
  exact ⟨aux_mem_lem_1251 hg', fun h => by simpa using aux_mem_lem_1251 hg h⟩

theorem aux_lem_32114 (hg : AuxNs4788.AuxStruct101 g d) (hg' : AuxNs4788.AuxStruct101 g⁻¹ d) :
    auxDef_10189 (aux_sym_9859 (finsetDef_233 (p ^ (m + 1)) ι d)) (fun ω (l : Fin d) => aux_sym_4243 ι (aux_sym_1256.aux_sym_53 g l) ω) ∧
    auxDef_10189 (fun ω (l : Fin d) => aux_sym_4243 ι (aux_sym_1256.aux_sym_53 g l) ω) (aux_sym_9859 (finsetDef_233 (p ^ (m + 1)) ι d)) := by
  refine ⟨fun ω ω' e => funext fun ⟨n, hn⟩ => ?_, fun ω ω' e => funext fun l => ?_⟩
  · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hn
    have sum :=
      congrFun (sum_eq_lem_91 (ι := ι) (a := aux_sym_253 k) (aux_mem_lem_228 hg' ⟨k, Finset.mem_range.1 hk⟩))
    have : aux_sym_4243 ι (aux_sym_253 k : aux_sym_7019 p m) ω = aux_sym_4243 ι (aux_sym_253 k : aux_sym_7019 p m) ω' := by
      rw [sum, sum]
      exact Finset.sum_congr rfl fun l _ => congrArg (_ * ·) (congrFun e l)
    have lt : ∀ ω : aux_sym_1797, (ω (aux_sym_225 (p ^ (m + 1)) (ι k)) : ℕ) < p ^ (m + 1) := fun ω =>
      (ω _).2.trans_eq (Nat.sub_add_cancel ((Fact.out : p.Prime).two_le.trans (Nat.le_self_pow
        m.succ_ne_zero p)))
    rw [aux_sym_4243, aux_sym_253, finsupp_eq_lem_8, aux_sym_271, aux_sym_271, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (lt ω),
      Nat.mod_eq_of_lt (lt ω')] at this
    exact Fin.ext this
  · exact of_zmod_finset_lem_26 ι (hg.2 l l.2) fun n hn => congrFun e ⟨n, hn⟩

theorem aux_le_lem_4678 {N : aux_sym_10453 p m} (h : N.FG) :
    ∃ (g : aux_sym_2902 p m) (d : ℕ) (j : Fin d → ℕ), (∀ l, j l ≤ m + 1) ∧ N = aux_decl_431 g j := by
  obtain ⟨d, hd⟩ := aux_iff_lem_159.1 h
  obtain ⟨g, j, -, -, hj, rfl⟩ := aux_lem_28873 hd
  exact ⟨g, d, j, hj, rfl⟩

end aux_sym_4249.AuxNs4096.AuxNs3996
