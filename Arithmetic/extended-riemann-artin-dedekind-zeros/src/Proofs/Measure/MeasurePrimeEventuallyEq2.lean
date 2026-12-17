module
public import Proofs.Measure.MeasureMatrixZmod11
public import Proofs.Measure.MeasureSubmoduleLinearMap17

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs829.MeasurePrimeNs6

open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020

variable {p m : ℕ} [Fact p.Prime] {Ω : aux_sym_3844.{0} (aux_sym_7932 p)} {κ : ℝ} (X : AuxNs2134 m Ω κ)

theorem aux_sym_4866 (k k' : ℕ →₀ ℤ) : aux_sym_4249.AuxNs4096.aux_sym_378 (k + k') = aux_sym_4249.AuxNs4096.aux_sym_378 k + aux_sym_4249.AuxNs4096.aux_sym_378 k' := by
  funext x
  unfold aux_sym_4249.AuxNs4096.aux_sym_378
  rw [Finsupp.sum_add_index' (fun _ => by simp) (fun _ c₁ c₂ => by push_cast; ring)]
  rfl

theorem aux_eq_lem_8599 (k : ℕ →₀ ℤ) : (X.aux_decl_439 k).up = X.C.aux_sym_5807 ((X.aux_lem_16681 k).mem.toLp (aux_sym_4249.AuxNs4096.aux_sym_378 k)) := rfl

theorem aux_eq_lem_8072 (k k' : ℕ →₀ ℤ) : (X.aux_decl_439 (k + k')).up = (X.aux_decl_439 k).up ⊞₂ (X.aux_decl_439 k').up := by
  rw [aux_eq_lem_8599, aux_eq_lem_8599, aux_eq_lem_8599, ← X.C.aux_lem_8687, ← MemLp.toLp_add]
  congr 1
  exact MemLp.toLp_congr _ _ (Filter.Eventually.of_forall fun x => congrFun (aux_sym_4866 k k') x)

theorem aux_eq_zero_lem_1048 : (X.aux_decl_439 0).up = 0 := by
  have h0 : aux_sym_4249.AuxNs4096.aux_sym_378 (0 : ℕ →₀ ℤ) = 0 := by
    funext x
    unfold aux_sym_4249.AuxNs4096.aux_sym_378
    exact Finsupp.sum_zero_index
  have hm : MemLp (0 : (ℕ → ℝ) → ℝ) 2 X.C.ν := h0 ▸ (X.aux_lem_16681 0).mem
  rw [aux_eq_lem_8599, MemLp.toLp_congr _ hm (Filter.Eventually.of_forall fun x => congrFun h0 x), MemLp.toLp_zero,
    X.C.aux_sym_621]

theorem nnreal_finsupp_eq_lem (l n : ℕ) :
    (X.aux_decl_439 (Finsupp.single l (n : ℤ))).up = (n : ℝ≥0) • X.ζ (aux_sym_251 (aux_sym_253 l : aux_sym_7019 p m)) := by
  have aux_sym_8385 : aux_sym_4249.AuxNs4096.aux_sym_378 (Finsupp.single l (n : ℤ)) =
      ((n : ℝ≥0) : ℝ) • aux_sym_4249.AuxNs4096.aux_sym_378 (Finsupp.single l 1) := by
    funext x
    unfold aux_sym_4249.AuxNs4096.aux_sym_378
    simp [Finsupp.sum_single_index]
  rw [aux_eq_lem_8599, MemLp.toLp_congr _ ((X.aux_lem_16681 (Finsupp.single l 1)).mem.const_smul ((n : ℝ≥0) : ℝ))
    (Filter.Eventually.of_forall fun x => congrFun aux_sym_8385 x),
    MemLp.toLp_const_smul _ (X.aux_lem_16681 (Finsupp.single l 1)).mem, X.C.eq_of_nnreal_lem_173, ← aux_eq_lem_8599,
    show X.aux_decl_439 (Finsupp.single l 1) = X.aux_sym_1545 l from rfl, X.aux_eq_lem_13061]

theorem nnreal_eq_lem_11 {k : ℕ →₀ ℤ} (hk : ∀ l, 0 ≤ k l) :
    (X.aux_decl_439 k).up = aux_sym_4518 k.support fun l => ((k l).toNat : ℝ≥0) • X.ζ (aux_sym_251 (aux_sym_253 l : aux_sym_7019 p m)) := by
  have hL : ∀ L : List ℕ, (X.aux_decl_439 (L.map fun l => Finsupp.single l (k l)).sum).up =
      (L.map fun l => ((k l).toNat : ℝ≥0) • X.ζ (aux_sym_251 (aux_sym_253 l : aux_sym_7019 p m))).foldr (· ⊞₂ ·) 0 := by
    intro L
    induction L with
    | nil =>
      simp only [List.map_nil, List.sum_nil, List.foldr_nil]
      exact aux_eq_zero_lem_1048 X
    | cons l L ih =>
      simp only [List.map_cons, List.sum_cons, List.foldr_cons]
      rw [aux_eq_lem_8072, ih]
      congr 1
      have hs : Finsupp.single l (k l) = Finsupp.single l (((k l).toNat : ℕ) : ℤ) := by
        rw [Int.toNat_of_nonneg (hk l)]
      rw [hs, nnreal_finsupp_eq_lem]
  have hk' : k = (k.support.toList.map fun l => Finsupp.single l (k l)).sum := by
    rw [Finset.sum_map_toList]
    exact (Finsupp.sum_single k).symm
  unfold aux_sym_4518
  conv_lhs => rw [hk']
  exact hL _

end aux_sym_10207.AuxNs829.MeasurePrimeNs6
