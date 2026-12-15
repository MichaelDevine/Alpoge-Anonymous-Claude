module
public import Proofs.MatrixLinear.MatrixLinearNs1650PolynomialRingsIff

@[expose] public section
open scoped BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650.CoreArithmeticNs2346
open MatrixLinearNs370
variable {p m : ℕ} {ι : ℕ ↪ ℕ} {g : MatrixLinearNs806 p m} {d : ℕ} {a : IsSubmoduleIffPred42 p m}

theorem supp_sum_iff_lem : a ∈ low p m d ↔ ∀ l, d ≤ l → a l = 0 := by
  simp only [low, Finsupp.mem_supported', Set.mem_Iio, not_lt]

theorem sum_lt_lem_136 (h : a ∈ low p m d) : a = ∑ l : Fin d, a l • convexMeasureDef_40 l := by
  ext k
  rw [Finsupp.finsetSum_apply]
  by_cases hk : k < d
  · rw [Finset.sum_eq_single ⟨k, hk⟩ (fun l _ e => by simp [Fin.val_ne_of_ne e]) (by simp)]
    simp
  · rw [supp_sum_iff_lem.1 h k (not_lt.1 hk)]
    exact (Finset.sum_eq_zero fun l _ => by simp [(l.2.trans_le (not_lt.1 hk)).ne]).symm

theorem matrix_linear_prop_of_sum_lem_8 (h : g.1.symm a ∈ low p m d) :
    polynomial_rings_iff_lem_218 ι a = fun ω => ∑ l : Fin d, g.1.symm a l * polynomial_rings_iff_lem_218 ι (MatrixLinearNs370.matrix_linear_exists_lem g l) ω := by
  have sum : ∀ (s : Finset (Fin d)) (b : Fin d → IsSubmoduleIffPred42 p m), polynomial_rings_iff_lem_218 ι (∑ l ∈ s, b l) = fun ω => ∑ l ∈ s, polynomial_rings_iff_lem_218 ι (b l) ω := by
    intro s b
    induction s using Finset.induction_on with
    | empty => exact funext fun ω => by simp [sum_eq_lem_32]
    | insert l s hl ih => simp only [Finset.sum_insert hl, zmod_eq_lem_1160, ih]
  have coords : a = ∑ l : Fin d, g.1.symm a l • MatrixLinearNs370.matrix_linear_exists_lem g l := by
    conv_lhs => rw [← g.1.apply_symm_apply a, sum_lt_lem_136 h]
    simp only [map_sum, map_smul]
  conv_lhs => rw [coords, sum]
  simp only [norm_eq_lem_112]

theorem submodule_prime_mem_lem (hg : MatrixLinearDigitsNs.ArtinGaloisNs846 g d) (h : a ∈ low p m d) : g.1 a ∈ low p m d := by
  rw [sum_lt_lem_136 h, map_sum]
  refine Submodule.sum_mem _ fun l _ => ?_
  rw [map_smul]
  exact Submodule.smul_mem _ _ fun k hk => Finset.mem_range.1 (hg.2 l l.2 hk)

variable [Fact p.Prime]

theorem supp_eq_lem_50 (hg : MatrixLinearDigitsNs.ArtinGaloisNs846 g d) (hg' : MatrixLinearDigitsNs.ArtinGaloisNs846 g⁻¹ d) : low p m d = prod_eq_lem_8 g fun _ : Fin d => m + 1 := by
  ext a
  rw [zmod_iff_lem_32 fun _ => le_rfl, ← supp_sum_iff_lem]
  simp only [Nat.sub_self, pow_zero, one_dvd, implies_true, true_and]
  exact ⟨submodule_prime_mem_lem hg', fun h => g.1.apply_symm_apply a ▸ submodule_prime_mem_lem hg h⟩

theorem matrix_linear_eq_lem_13490 (hg : MatrixLinearDigitsNs.ArtinGaloisNs846 g d) (hg' : MatrixLinearDigitsNs.ArtinGaloisNs846 g⁻¹ d) :
    IsConvexMeasureEqPred184 (IsPrimeLePred116 (IsZmodLePred12 (p ^ (m + 1)) ι d)) (fun ω (l : Fin d) => polynomial_rings_iff_lem_218 ι (MatrixLinearNs370.matrix_linear_exists_lem g l) ω) ∧
    IsConvexMeasureEqPred184 (fun ω (l : Fin d) => polynomial_rings_iff_lem_218 ι (MatrixLinearNs370.matrix_linear_exists_lem g l) ω) (IsPrimeLePred116 (IsZmodLePred12 (p ^ (m + 1)) ι d)) := by
  have two : 2 ≤ p ^ (m + 1) := (Fact.out : p.Prime).two_le.trans (Nat.le_self_pow m.succ_ne_zero p)
  have one : ∀ l : Fin d, (convexMeasureDef_40 l : IsSubmoduleIffPred42 p m) ∈ low p m d := fun l =>
    supp_sum_iff_lem.2 fun k hk => by simp [(l.2.trans_le hk).ne]
  refine ⟨fun ω ω' e => ?_, fun ω ω' e => funext fun l => ?_⟩
  · refine (Setoid.ext_iff.1 (matrix_linear_eq_lem_3212 ι two d) ω ω').1 (funext fun l => ?_)
    beta_reduce
    rw [← matrix_linear_eq_lem_716, show sum_eq_lem_32 _ ι (Finsupp.single (l : ℕ) 1) = _ from matrix_linear_prop_of_sum_lem_8 (submodule_prime_mem_lem hg' (one l))]
    exact Finset.sum_congr rfl fun k _ => congrArg _ (congrFun e k)
  · exact matrix_linear_prop_of_supp_zmod_lem_2 ι (hg.2 l l.2) fun n hn => congrFun e ⟨n, hn⟩

theorem matrix_linear_exists_lem_666 {N : CoreArithmeticNs3798 p m} (h : N.FG) :
    ∃ (g : MatrixLinearNs806 p m) (d : ℕ) (j : Fin d → ℕ), (∀ l, j l ≤ m + 1) ∧ N = prod_eq_lem_8 g j :=
  let ⟨d, hd⟩ := submodule_supp_iff_lem.1 h
  let ⟨g, j, _, _, hj, e⟩ := core_arithmetic_prop_lem_3372 hd
  ⟨g, d, j, hj, e⟩

end PlacedTensorLiouville.MatrixLinearNs1650.CoreArithmeticNs2346
