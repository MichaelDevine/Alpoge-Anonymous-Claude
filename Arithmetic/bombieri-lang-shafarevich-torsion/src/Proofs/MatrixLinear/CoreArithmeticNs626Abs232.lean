import Proofs.ComplexAnalytic.ProjectiveVarietiesDefsConvexMeasureNs106
noncomputable section
open MvPolynomial SmoothHypersurfaces
namespace ProjectiveVarieties.CoreArithmeticNs626
variable {s N d : ℕ} {A : Type} [CommRing A]
def absDef_232 : PolynomialRingsNs1434 s N A →ₐ[A] MvPolynomial (Fin s × Fin N) (CombinatoricsGraphNs8 N A) := aeval fun q => Fin.cases (C (X q.2)) (fun l => X (l, q.2)) q.1
theorem coeff_eq_lem_618 (F : PolynomialRingsNs1434 s N A) (β : CoreArithmeticNs30 s N d) : mvpoly_poly_log_height_le_lem_8 d F β = (absDef_232 F).coeff β.1 := rfl
theorem matrix_linear_eq_lem_13754 (i : Fin N) : absDef_232 (X (0, i) : PolynomialRingsNs1434 s N A) = C (X i) := aeval_X _ _
theorem core_arithmetic_eq_lem_24310 (l : Fin s) (i : Fin N) : absDef_232 (X (l.succ, i) : PolynomialRingsNs1434 s N A) = X (l, i) := aeval_X _ _
theorem matrix_linear_eq_lem_13976 (a : A) : absDef_232 (C a : PolynomialRingsNs1434 s N A) = C (C a) := aeval_C _ _
def ex (β : Fin s × Fin N →₀ ℕ) (α : Fin N →₀ ℕ) : ConvexMeasureNs106 s N →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun q => Fin.cases (α q.2) (fun l => β (l, q.2)) q.1
theorem core_arithmetic_eq_zero_lem_780 (β : Fin s × Fin N →₀ ℕ) (α : Fin N →₀ ℕ) (i : Fin N) : ex β α (0, i) = α i := rfl
theorem tot_deg_le_lem_164 (β : Fin s × Fin N →₀ ℕ) (α : Fin N →₀ ℕ) (l : Fin s) (i : Fin N) : ex β α (l.succ, i) = β (l, i) := rfl
theorem matrix_linear_exists_lem_1218 (γ : ConvexMeasureNs106 s N →₀ ℕ) : ∃ β α, ex β α = γ :=
  ⟨Finsupp.equivFunOnFinite.symm fun q => γ (q.1.succ, q.2), Finsupp.equivFunOnFinite.symm fun i => γ (0, i),
    Finsupp.ext fun ⟨l, i⟩ => Fin.cases rfl (fun _ => rfl) l⟩
theorem inj_le_lem_38 {β β' : Fin s × Fin N →₀ ℕ} {α α' : Fin N →₀ ℕ} (h : ex β α = ex β' α') : β = β' ∧ α = α' :=
  ⟨Finsupp.ext fun q => DFunLike.congr_fun h (q.1.succ, q.2), Finsupp.ext fun i => DFunLike.congr_fun h (0, i)⟩
theorem mvpoly_poly_deriv_eq_lem_106 (β : Fin s × Fin N →₀ ℕ) (α : Fin N →₀ ℕ) (c : A) : absDef_232 (monomial (ex β α) c) = monomial β (monomial α c) := by
  simp only [monomial_eq, Finsupp.prod_pow, map_mul, map_prod, map_pow, Fintype.prod_prod_type, Fin.prod_univ_succ, matrix_linear_eq_lem_13754, core_arithmetic_eq_lem_24310, matrix_linear_eq_lem_13976, core_arithmetic_eq_zero_lem_780, tot_deg_le_lem_164,
    mul_assoc]
theorem coeff_eq_lem_6 (F : PolynomialRingsNs1434 s N A) (β α) : ((absDef_232 F).coeff β).coeff α = F.coeff (ex β α) := by
  classical
  induction F using MvPolynomial.induction_on' with
  | add p q hp hq => simp only [map_add, MvPolynomial.coeff_add, hp, hq]
  | monomial γ c =>
    obtain ⟨β', α', rfl⟩ := matrix_linear_exists_lem_1218 γ
    rw [mvpoly_poly_deriv_eq_lem_106, coeff_monomial, coeff_monomial]
    by_cases h : β' = β
    · subst h
      rw [if_pos rfl, coeff_monomial]
      exact if_congr ⟨fun h => h ▸ rfl, fun h => (inj_le_lem_38 h).2⟩ rfl rfl
    · rw [if_neg h, if_neg fun e => h (inj_le_lem_38 e).1]
      rfl
theorem wt {σ : Type} [Fintype σ] (β : σ →₀ ℕ) : Finsupp.weight (1 : σ → ℕ) β = ∑ i, β i := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
  simp
theorem finrankDef_12 {β : Fin s × Fin N →₀ ℕ} {α : Fin N →₀ ℕ} (h : ex β α ∈ IsMatrixSumEqPred s N d) : ∑ i, α i = d ∧ ∑ q, β q = s * d := by
  have := (Finset.mem_filter.1 h).2
  refine ⟨this 0, ?_⟩
  rw [Fintype.sum_prod_type, Finset.sum_congr rfl fun l _ => show ∑ i, β (l, i) = d from this l.succ]
  simp
theorem hom {F : PolynomialRingsNs1434 s N A} (h : IsSuppSubsetPred d F) : (absDef_232 F).IsHomogeneous (s * d) := fun β n => by
  obtain ⟨α, hα⟩ := ne_zero_iff.1 n
  exact (wt β).trans (finrankDef_12 (h (mem_support_iff.2 (coeff_eq_lem_6 F β α ▸ hα)))).2
theorem coreArithmeticDef_62 {F : PolynomialRingsNs1434 s N A} (h : (absDef_232 F).IsHomogeneous (s * d)) (T : CombinatoricsGraphNs8 N A →ₐ[A] CombinatoricsGraphNs8 N A) (β) :
    T ((absDef_232 F).coeff β) ∈ Submodule.span A (Set.range fun β => T (mvpoly_poly_log_height_le_lem_8 d F β)) := by
  by_cases z : (absDef_232 F).coeff β = 0
  · rw [z, map_zero]
    exact zero_mem _
  · exact Submodule.subset_span ⟨⟨β, Finset.mem_finsuppAntidiag.2 ⟨(wt β).symm.trans (h z), Finset.subset_univ _⟩⟩, rfl⟩
def mvpolyPolyIdealDef_138 (g : Matrix (Fin N) (Fin N) A) : MvPolynomial (Fin s × Fin N) (CombinatoricsGraphNs8 N A) →ₐ[CombinatoricsGraphNs8 N A] MvPolynomial (Fin s × Fin N) (CombinatoricsGraphNs8 N A) :=
  aeval fun q => map C (∑ j, C (g q.2 j) * X (q.1, j))
theorem coeff_mem_of_mvpoly_poly_lem_90 (g : Matrix (Fin N) (Fin N) A) {Q : MvPolynomial (Fin s × Fin N) (CombinatoricsGraphNs8 N A)} {U : Submodule A (CombinatoricsGraphNs8 N A)} (h : ∀ β, Q.coeff β ∈ U) (β) :
    (mvpolyPolyIdealDef_138 g Q).coeff β ∈ U := by
  rw [mvpolyPolyIdealDef_138, aeval_def, eval₂_eq', coeff_sum]
  refine sum_mem fun γ _ => ?_
  simp only [← map_pow, ← map_prod]
  rw [algebraMap_eq, coeff_C_mul, coeff_map, mul_comm, C_mul']
  exact U.smul_mem _ (h γ)
theorem matrix_linear_eq_of_mvpoly_poly_lem_502 {g h : Matrix (Fin N) (Fin N) A} (e : g * h = 1) (Q : MvPolynomial (Fin s × Fin N) (CombinatoricsGraphNs8 N A)) : mvpolyPolyIdealDef_138 h (mvpolyPolyIdealDef_138 g Q) = Q := by
  refine AlgHom.congr_fun (φ₁ := (mvpolyPolyIdealDef_138 h).comp (mvpolyPolyIdealDef_138 g)) (φ₂ := AlgHom.id _ _) (algHom_ext fun q => ?_) Q
  simp only [mvpolyPolyIdealDef_138, AlgHom.comp_apply, aeval_X, map_sum, map_mul, map_C, map_X, aeval_C, algebraMap_eq, AlgHom.id_apply, Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, ← map_mul, ← map_sum, ← Matrix.mul_apply, e, Matrix.one_apply]
  rw [Finset.sum_eq_single q.2 (fun j _ n => by simp [n.symm]) (by simp)]
  simp
theorem matrix_eq_of_mvpoly_poly_lem_12 (g : Matrix (Fin N) (Fin N) A) {Q : MvPolynomial (Fin s × Fin N) (CombinatoricsGraphNs8 N A)} {n : ℕ} (h : Q.IsHomogeneous n) : (mvpolyPolyIdealDef_138 g Q).IsHomogeneous n :=
  one_mul n ▸ h.aeval _ fun q => IsHomogeneous.map (IsHomogeneous.sum _ _ _ fun j _ => isHomogeneous_C_mul_X _ _) _
def artin_galois_le_lem_2234 (g : Matrix (Fin N) (Fin N) A) : CombinatoricsGraphNs8 N A →ₐ[A] CombinatoricsGraphNs8 N A := aeval fun i => ∑ j, C (g i j) * X j
theorem mvpoly_poly_eq_of_matrix_lem_8 (g : Matrix (Fin N) (Fin N) A) (F : PolynomialRingsNs1434 s N A) : absDef_232 (matrixSumMatrixDef_20 g F) = mvpolyPolyIdealDef_138 g (map (artin_galois_le_lem_2234 g : CombinatoricsGraphNs8 N A →+* CombinatoricsGraphNs8 N A) (absDef_232 F)) := by
  unfold matrixSumMatrixDef_20
  induction F using MvPolynomial.induction_on with
  | C a => simp [matrix_linear_eq_lem_13976, mvpolyPolyIdealDef_138, artin_galois_le_lem_2234]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p q hp =>
    obtain ⟨l, i⟩ := q
    simp only [map_mul, hp]
    refine congrArg _ (Fin.cases ?_ (fun l => ?_) l) <;> simp [matrix_linear_eq_lem_13754, core_arithmetic_eq_lem_24310, matrix_linear_eq_lem_13976, mvpolyPolyIdealDef_138, artin_galois_le_lem_2234]
theorem matrix_linear_eq_lem_7164 (F : PolynomialRingsNs1434 s N A) (i : Fin N) (β) : (absDef_232 (pderiv (0, i) F)).coeff β = pderiv i ((absDef_232 F).coeff β) := by
  ext α
  rw [coeff_eq_lem_6, coeff_pderiv, coeff_pderiv, coeff_eq_lem_6, core_arithmetic_eq_zero_lem_780]
  refine congrArg (F.coeff · * _) (Finsupp.ext fun ⟨l, j⟩ => Fin.cases ?_ (fun l => ?_) l) <;>
    simp [core_arithmetic_eq_zero_lem_780, tot_deg_le_lem_164, Finsupp.single_apply, (Fin.succ_ne_zero _).symm]
theorem deriv_coeff_eq_lem_38 (F : PolynomialRingsNs1434 s N A) (l : Fin s) (i : Fin N) (β) :
    (absDef_232 (pderiv (l.succ, i) F)).coeff β = ((β (l, i) : A) + 1) • (absDef_232 F).coeff (β + Finsupp.single (l, i) 1) := by
  ext α
  rw [coeff_eq_lem_6, coeff_pderiv, MvPolynomial.coeff_smul, coeff_eq_lem_6, tot_deg_le_lem_164, smul_eq_mul, mul_comm]
  refine congrArg (_ * F.coeff ·) (Finsupp.ext fun ⟨l, j⟩ => Fin.cases ?_ (fun l => ?_) l) <;>
    simp [core_arithmetic_eq_zero_lem_780, tot_deg_le_lem_164, Finsupp.single_apply]
theorem ideal_exists_of_prime_lem : IsSubmoduleCoeffExistsPred := by
  classical
  refine fun s N d => ⟨⟨fun β => ex β.1, fun γ h => ?_, fun A _ F β => coeff_eq_lem_6 F β.1⟩, fun A _ F h => ⟨fun β α n =>
    (wt α).trans (finrankDef_12 (h (mem_support_iff.2 (coeff_eq_lem_6 F β.1 α ▸ n)))).1, fun g => le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_), fun Y β => ?_⟩⟩
  · obtain ⟨β, α, rfl⟩ := matrix_linear_exists_lem_1218 γ
    exact ⟨⟨β, Finset.mem_finsuppAntidiag.2 ⟨(finrankDef_12 h).2, Finset.subset_univ _⟩⟩, α, rfl⟩
  · rintro _ ⟨β, rfl⟩
    rw [coeff_eq_lem_618, mvpoly_poly_eq_of_matrix_lem_8]
    exact coeff_mem_of_mvpoly_poly_lem_90 _ (fun β => by rw [coeff_map]; exact coreArithmeticDef_62 (hom h) (artin_galois_le_lem_2234 g.val) β) _
  · rintro _ ⟨β, rfl⟩
    have := coeff_mem_of_mvpoly_poly_lem_90 (g⁻¹).val (coreArithmeticDef_62 (F := matrixSumMatrixDef_20 g.val F) (d := d) (mvpoly_poly_eq_of_matrix_lem_8 g.val F ▸ matrix_eq_of_mvpoly_poly_lem_12 _ ((hom h).map _)) (AlgHom.id _ _)) β.1
    rwa [mvpoly_poly_eq_of_matrix_lem_8, matrix_linear_eq_of_mvpoly_poly_lem_502 g.mul_inv, coeff_map] at this
  · simp only [coeff_eq_lem_618, derivSumMatrixDef, arithmeticAction, Fin.sum_univ_succ, map_add, map_sum, map_mul, matrix_linear_eq_lem_13976, matrix_linear_eq_lem_13754, core_arithmetic_eq_lem_24310, MvPolynomial.coeff_add, coeff_sum, coeff_C_mul, matrix_linear_eq_lem_7164,
      add_sub_cancel_left]
    refine sum_mem fun l _ => sum_mem fun i _ => sum_mem fun j _ => ?_
    rw [C_mul', coeff_X_mul']
    split_ifs
    · rw [deriv_coeff_eq_lem_38]
      exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (coreArithmeticDef_62 (hom h) (AlgHom.id _ _) _))
    · exact Submodule.smul_mem _ _ (zero_mem _)
end ProjectiveVarieties.CoreArithmeticNs626
