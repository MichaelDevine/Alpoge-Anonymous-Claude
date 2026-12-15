module
public import Proofs.MatrixLinear.MatrixLinearNs1650PolynomialRingsIffPart2

@[expose] public section
open scoped BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650.CoreArithmeticNs2346
open MatrixLinearNs370
variable {p m : ℕ} {ι : ℕ ↪ ℕ} {g : MatrixLinearNs806 p m} {d : ℕ} {a : IsSubmoduleIffPred42 p m}

private def wittPolyWittDef (ι : ℕ ↪ ℕ) (ω : towerBound) : IsSubmoduleIffPred42 p m →ₗ[ZMod (p ^ (m + 1))] ZMod (p ^ (m + 1)) where
  toFun a := polynomial_rings_iff_lem_218 ι a ω
  map_add' a b := congrFun (zmod_eq_lem_1160 ι a b) ω
  map_smul' c a := congrFun (norm_eq_lem_112 ι c a) ω

theorem supp_sum_iff_lem : a ∈ low p m d ↔ ∀ l, d ≤ l → a l = 0 := by
  simp only [low, Finsupp.mem_supported', Set.mem_Iio, not_lt]

theorem sum_lt_lem_136 (h : a ∈ low p m d) : a = ∑ l : Fin d, a l • convexMeasureDef_40 l := by
  ext k
  rw [Finsupp.finsetSum_apply]
  simp only [convexMeasureDef_40, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one,
    mul_zero]
  rw [Fin.sum_univ_eq_sum_range (fun l => if l = k then a l else 0), Finset.sum_ite_eq']
  split_ifs with hk
  · rfl
  · exact supp_sum_iff_lem.1 h k (by simpa using hk)

private theorem supp_mem_lem_10 (hg : MatrixLinearDigitsNs.ArtinGaloisNs846 g d) (l : Fin d) : MatrixLinearNs370.matrix_linear_exists_lem g l ∈ low p m d :=
  supp_sum_iff_lem.2 fun k hk => Finsupp.notMem_support_iff.1 fun hm => by
    have := Finset.mem_range.1 (hg.2 l l.2 hm)
    omega

theorem matrix_linear_prop_of_sum_lem_8 (h : g.1.symm a ∈ low p m d) :
    polynomial_rings_iff_lem_218 ι a = fun ω => ∑ l : Fin d, g.1.symm a l * polynomial_rings_iff_lem_218 ι (MatrixLinearNs370.matrix_linear_exists_lem g l) ω := by
  funext ω
  change wittPolyWittDef ι ω a = _
  conv_lhs => rw [← g.1.apply_symm_apply a, sum_lt_lem_136 h]
  simp only [map_sum, map_smul, smul_eq_mul]
  rfl

theorem submodule_prime_mem_lem (hg : MatrixLinearDigitsNs.ArtinGaloisNs846 g d) (h : a ∈ low p m d) : g.1 a ∈ low p m d := by
  rw [sum_lt_lem_136 h, map_sum]
  exact Submodule.sum_mem _ fun l _ => by
    rw [map_smul]
    exact Submodule.smul_mem _ _ (supp_mem_lem_10 hg l)

variable [Fact p.Prime]

theorem supp_eq_lem_50 (hg : MatrixLinearDigitsNs.ArtinGaloisNs846 g d) (hg' : MatrixLinearDigitsNs.ArtinGaloisNs846 g⁻¹ d) :
    low p m d = prod_eq_lem_8 g fun _ : Fin d => m + 1 := by
  ext a
  rw [zmod_iff_lem_32 fun _ => le_rfl]
  simp [← supp_sum_iff_lem]
  exact ⟨submodule_prime_mem_lem hg', fun h => by simpa using submodule_prime_mem_lem hg h⟩

theorem matrix_linear_eq_lem_13490 (hg : MatrixLinearDigitsNs.ArtinGaloisNs846 g d) (hg' : MatrixLinearDigitsNs.ArtinGaloisNs846 g⁻¹ d) :
    IsConvexMeasureEqPred184 (IsPrimeLePred116 (IsZmodLePred12 (p ^ (m + 1)) ι d)) (fun ω (l : Fin d) => polynomial_rings_iff_lem_218 ι (MatrixLinearNs370.matrix_linear_exists_lem g l) ω) ∧
    IsConvexMeasureEqPred184 (fun ω (l : Fin d) => polynomial_rings_iff_lem_218 ι (MatrixLinearNs370.matrix_linear_exists_lem g l) ω) (IsPrimeLePred116 (IsZmodLePred12 (p ^ (m + 1)) ι d)) := by
  refine ⟨fun ω ω' e => funext fun ⟨n, hn⟩ => ?_, fun ω ω' e => funext fun l => ?_⟩
  · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hn
    have sum :=
      congrFun (matrix_linear_prop_of_sum_lem_8 (ι := ι) (a := convexMeasureDef_40 k) (supp_mem_lem_10 hg' ⟨k, Finset.mem_range.1 hk⟩))
    have : polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 k : IsSubmoduleIffPred42 p m) ω = polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 k : IsSubmoduleIffPred42 p m) ω' := by
      rw [sum, sum]
      exact Finset.sum_congr rfl fun l _ => congrArg (_ * ·) (congrFun e l)
    have lt : ∀ ω : towerBound, (ω (val_iff_lem_8 (p ^ (m + 1)) (ι k)) : ℕ) < p ^ (m + 1) := fun ω =>
      (ω _).2.trans_eq (Nat.sub_add_cancel ((Fact.out : p.Prime).two_le.trans (Nat.le_self_pow
        m.succ_ne_zero p)))
    rw [polynomial_rings_iff_lem_218, convexMeasureDef_40, matrix_linear_eq_lem_716, artinGaloisDef_50, artinGaloisDef_50, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (lt ω),
      Nat.mod_eq_of_lt (lt ω')] at this
    exact Fin.ext this
  · exact matrix_linear_prop_of_supp_zmod_lem_2 ι (hg.2 l l.2) fun n hn => congrFun e ⟨n, hn⟩

theorem matrix_linear_exists_lem_666 {N : CoreArithmeticNs3798 p m} (h : N.FG) :
    ∃ (g : MatrixLinearNs806 p m) (d : ℕ) (j : Fin d → ℕ), (∀ l, j l ≤ m + 1) ∧ N = prod_eq_lem_8 g j := by
  obtain ⟨d, hd⟩ := submodule_supp_iff_lem.1 h
  obtain ⟨g, j, -, -, hj, rfl⟩ := core_arithmetic_prop_lem_3372 hd
  exact ⟨g, d, j, hj, rfl⟩

end PlacedTensorLiouville.MatrixLinearNs1650.CoreArithmeticNs2346
