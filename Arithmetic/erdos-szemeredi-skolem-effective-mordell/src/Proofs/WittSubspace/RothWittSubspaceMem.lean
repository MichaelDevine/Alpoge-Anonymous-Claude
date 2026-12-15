module
public import Proofs.MatrixLinear.RothMvpolyPoly1302

@[expose] public section

noncomputable section
namespace Arithmetic2.Roth
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial

private theorem witt_subspace_mem_lem_422 {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {Q : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) dep}
    {γ γ' : ℝ} (h : Q ∈ IsSubmoduleAbsLePred p dep (MatrixLinearNs370.AlgClosureLoc6 p) 1 γ) (hγ : γ ≤ γ') : Q ∈ IsSubmoduleAbsLePred p dep (MatrixLinearNs370.AlgClosureLoc6 p) 1 γ' :=
  supp_iff_lem_50.2 fun a ha => (supp_iff_lem_50.1 h a ha).trans hγ

private theorem witt_subspace_mem_lem_518 {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ} (hn : 1 ≤ n)
    (l : ι) : IsPolynomialRingsExistsPred102 p (fun _ : ι => n) (MatrixLinearNs370.AlgClosureLoc6 p) (X l) ∈ IsSubmoduleAbsLePred p (fun _ : ι => n) (MatrixLinearNs370.AlgClosureLoc6 p) 1 1 := by
  have h := witt_subspace_mem_of_mvpoly_poly_lem_142 (p := p) (K := MatrixLinearNs370.AlgClosureLoc6 p) (dep := fun _ : ι => n) (fun _ => hn)
    (isHomogeneous_X (MatrixLinearNs370.AlgClosureLoc6 p) l)
  exact supp_iff_lem_50.2 fun a ha => (supp_iff_lem_32.1 h a ha).trans_le (by norm_num)

private theorem witt_subspace_mem_of_prime_lem_8 {p : ℕ} [Fact p.Prime] {ι κ : Type} [Fintype κ] [DecidableEq κ] {n k l : ℕ}
    (hn : 1 ≤ n) (r : ArtinGaloisNs1088 p κ (CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : ι => n)) (j : κ) (hl : 1 ≤ l) (hlk : l ≤ k) :
    ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : κ => n) r (IsPolynomialRingsExistsPred102 p (fun _ : κ => n) (MatrixLinearNs370.AlgClosureLoc6 p) (X j)) ^ l ∈
      submoduleAbsDef_20 p (MatrixLinearNs370.AlgClosureLoc6 p) n k r := by
  have h := witt_subspace_mem_of_mvpoly_poly_lem_142 (p := p) (K := MatrixLinearNs370.AlgClosureLoc6 p) (dep := fun _ : κ => n) (fun _ => hn)
    ((isHomogeneous_X (MatrixLinearNs370.AlgClosureLoc6 p) j).pow l)
  refine Submodule.mem_map.2 ⟨IsPolynomialRingsExistsPred102 p (fun _ : κ => n) (MatrixLinearNs370.AlgClosureLoc6 p) (X j ^ l), Submodule.mem_inf.2 ⟨?_, ?_⟩, ?_⟩
  · refine supp_iff_lem_72.2 fun a ha => ?_
    rw [supp_iff_lem_32.1 h a ha, one_mul]
    exact_mod_cast hl
  · refine supp_iff_lem_50.2 fun a ha => ?_
    rw [supp_iff_lem_32.1 h a ha, one_mul]
    exact_mod_cast hlk
  · rw [AlgHom.toLinearMap_apply, map_pow, map_pow]

private theorem witt_subspace_eq_of_mvpoly_poly_lem_480 {p : ℕ} [Fact p.Prime] {n R : ℕ} (hn : 1 ≤ n) (F : MvPolynomial (Fin 2) ℤ) :
    ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : PolynomialRingsStruct322 R => n) (mvpolyPolyDef_1302 p n R F)
        (IsPolynomialRingsExistsPred102 p (fun _ : PolynomialRingsStruct322 R => n) (MatrixLinearNs370.AlgClosureLoc6 p) (X (Sum.inl 1))) =
      IsPolynomialRingsExistsPred102 p (fun _ : PolynomialRingsStruct234 R => n) (MatrixLinearNs370.AlgClosureLoc6 p) (X (Sum.inl 1)) -
        IsPolynomialRingsExistsPred102 p (fun _ : PolynomialRingsStruct234 R => n) (MatrixLinearNs370.AlgClosureLoc6 p) (X (Sum.inl 3)) *
          IsPolynomialRingsExistsPred102 p (fun _ : PolynomialRingsStruct234 R => n) (MatrixLinearNs370.AlgClosureLoc6 p) (X (Sum.inl 4)) := by
  have h0 : 0 < n := hn
  have hrel : mvpolyPolyDef_1302 p n R F (Sum.inl 1) =
      threeSiteGhzOrWittVar p (fun _ : PolynomialRingsStruct234 R => n) (MatrixLinearNs370.AlgClosureLoc6 p) (Sum.inl 1) -
        threeSiteGhzOrWittVar p (fun _ : PolynomialRingsStruct234 R => n) (MatrixLinearNs370.AlgClosureLoc6 p) (Sum.inl 3) *
          threeSiteGhzOrWittVar p (fun _ : PolynomialRingsStruct234 R => n) (MatrixLinearNs370.AlgClosureLoc6 p) (Sum.inl 4) := by
    simp [mvpolyPolyDef_1302, mvpolyPolyAbsDef_42]
  have hX : (threeSiteGhzOrWittVar p (fun _ : PolynomialRingsStruct322 R => n) (MatrixLinearNs370.AlgClosureLoc6 p) (Sum.inl 1)).coeff 0 =
      X (⟨(Sum.inl 1, 0), h0⟩ : ConvexMeasureNs106 fun _ : PolynomialRingsStruct322 R => n) := by
    simp only [threeSiteGhzOrWittVar, WittVector.coeff_mk, h0, dite_true]
    rfl
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ q : ℕ, ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : PolynomialRingsStruct322 R => n) (mvpolyPolyDef_1302 p n R F)
      (X (⟨(Sum.inl 1, 0), h0⟩ : ConvexMeasureNs106 fun _ : PolynomialRingsStruct322 R => n) ^ q) =
        WittVector.constantCoeff (mvpolyPolyDef_1302 p n R F (Sum.inl 1)) ^ q := fun q =>
    (map_pow _ _ q).trans (congrArg (· ^ q) (ideal_eq_lem_354 _ _))
  simp only [IsPolynomialRingsExistsPred102, aeval_X]
  rw [hX]
  refine (matrix_linear_eq_of_mvpoly_poly_lem_12 _).trans ?_
  rw [hrel, map_sub, map_mul, sub_pow_char_pow, mul_pow]
  rfl

private theorem submodule_mem_of_mvpoly_poly_lem_12 {p : ℕ} [Fact p.Prime] {n k R K : ℕ} (F : MvPolynomial (Fin 2) ℤ)
    {B : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : PolynomialRingsStruct234 R => n} (hn : 1 ≤ n) (h_le_hyp_4358 : K ≤ k)
    (hB : B ∈ IsSubmoduleAbsLePred p (fun _ : PolynomialRingsStruct234 R => n) (MatrixLinearNs370.AlgClosureLoc6 p) 1 ((k - K : ℕ) : ℝ)) :
    IsPolynomialRingsExistsPred102 p (fun _ : PolynomialRingsStruct234 R => n) (MatrixLinearNs370.AlgClosureLoc6 p) (X (Sum.inl 1)) ^ K * B ∈
      (Submodule.span (MatrixLinearNs370.AlgClosureLoc6 p) {IsPolynomialRingsExistsPred102 p (fun _ : PolynomialRingsStruct234 R => n) (MatrixLinearNs370.AlgClosureLoc6 p) (X (Sum.inl 3)) ^ K} ⊔
        submoduleAbsDef_20 p (MatrixLinearNs370.AlgClosureLoc6 p) n k (mvpolyPolyDef_1302 p n R F)) * IsSubmoduleAbsLePred p (fun _ : PolynomialRingsStruct234 R => n) (MatrixLinearNs370.AlgClosureLoc6 p) 1 k := by
  set y := IsPolynomialRingsExistsPred102 p (fun _ : PolynomialRingsStruct234 R => n) (MatrixLinearNs370.AlgClosureLoc6 p) (X (Sum.inl 1)) with hy
  set a := IsPolynomialRingsExistsPred102 p (fun _ : PolynomialRingsStruct234 R => n) (MatrixLinearNs370.AlgClosureLoc6 p) (X (Sum.inl 3)) with ha
  set b := IsPolynomialRingsExistsPred102 p (fun _ : PolynomialRingsStruct234 R => n) (MatrixLinearNs370.AlgClosureLoc6 p) (X (Sum.inl 4)) with hb
  set ρ := ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : PolynomialRingsStruct322 R => n) (mvpolyPolyDef_1302 p n R F)
    (IsPolynomialRingsExistsPred102 p (fun _ : PolynomialRingsStruct322 R => n) (MatrixLinearNs370.AlgClosureLoc6 p) (X (Sum.inl 1))) with hρ
  have h_le_hyp_10960 : ρ = y - a * b := witt_subspace_eq_of_mvpoly_poly_lem_480 hn F
  have hab : a * b = -ρ + y := by
    rw [h_le_hyp_10960]
    ring
  have coreArithmeticDef_2274 : y ^ K * B = a ^ K * (b ^ K * B) - ∑ m ∈ Finset.range K,
      ((-1) ^ (m + 1) * (K.choose (m + 1) : ℤ)) • (ρ ^ (m + 1) * (y ^ (K - (m + 1)) * B)) := by
    have h1 : a ^ K * (b ^ K * B) = (-ρ + y) ^ K * B := by rw [← hab, mul_pow, mul_assoc]
    have h2 : ∀ m ∈ Finset.range K, (-ρ) ^ (m + 1) * y ^ (K - (m + 1)) * (K.choose (m + 1) : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : PolynomialRingsStruct234 R => n) * B =
        ((-1) ^ (m + 1) * (K.choose (m + 1) : ℤ)) • (ρ ^ (m + 1) * (y ^ (K - (m + 1)) * B)) := by
      intro m _
      rw [zsmul_eq_mul]
      push_cast
      ring
    rw [h1, add_pow, Finset.sum_range_succ', add_mul, Finset.sum_mul, ← Finset.sum_congr rfl h2]
    simp
  rw [coreArithmeticDef_2274]
  refine Submodule.sub_mem _ (Submodule.mul_mem_mul (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _))
    (witt_subspace_mem_lem_422 (witt_subspace_mem_lem_190 (abs_mem_lem_232 (witt_subspace_mem_lem_518 hn _) K) hB) ?_)) (Submodule.sum_mem _ fun m hm => ?_)
  · rw [mul_one, ← Nat.cast_add]
    exact_mod_cast (by omega : K + (k - K) ≤ k)
  · have h_nat_deg_hyp_70 := Finset.mem_range.1 hm
    refine zsmul_mem (Submodule.mul_mem_mul (Submodule.mem_sup_right
      (witt_subspace_mem_of_prime_lem_8 hn (mvpolyPolyDef_1302 p n R F) (Sum.inl 1) (by omega) (by omega)))
      (witt_subspace_mem_lem_422 (witt_subspace_mem_lem_190 (abs_mem_lem_232 (witt_subspace_mem_lem_518 hn _) _) hB) ?_)) _
    rw [mul_one, ← Nat.cast_add]
    exact_mod_cast (by omega : K - (m + 1) + (k - K) ≤ k)

theorem mvpoly_poly_eq_lem_604 : IsMvpolyPolySubmoduleLePred4 := by
  intro p _ n k R K F B hn h_le_hyp_4358 hB
  simp only [MvPolynomial.map_X]
  exact submodule_mem_of_mvpoly_poly_lem_12 F hn h_le_hyp_4358 hB

end Arithmetic2.Roth
