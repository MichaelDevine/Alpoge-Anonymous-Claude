module
public import Proofs.MatrixLinear.WittSubspaceNs1048CountNormLt

@[expose] public section

noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.WittSubspaceNs148
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}
  {K : Type} [Field K] {N : ℝ}

variable (p K N) in
def coeff_eq_lem_6 (I : CombinatoricsGraphNs4 dep) : SubmoduleStruct50 p dep K N := (lcoeff K I).comp (submoduleDef_258 p dep K N).subtype

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
theorem submodule_prime_coeff_iff_lem (I : CombinatoricsGraphNs4 dep) (Q : submoduleDef_258 p dep K N) : coeff_eq_lem_6 p K N I Q = (Q : CoreArithmeticNs16 K dep).coeff I := rfl

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
theorem matrix_linear_eq_zero_of_submodule_lem_52 {M : Submodule K (CoreArithmeticNs16 K dep)} {φ : SubmoduleStruct50 p dep K N} :
    φ ∈ poly_deriv_ne_zero_of_inf_place_finrank_lem p dep K N M ↔ ∀ Q : submoduleDef_258 p dep K N, (Q : CoreArithmeticNs16 K dep) ∈ M → φ Q = 0 :=
  Submodule.mem_dualAnnihilator φ

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
theorem abs_lt_lem_6 {I : CombinatoricsGraphNs4 dep} (hI : deg_ne_lem p 1 I < N) :
    (monomial I 1 : CoreArithmeticNs16 K dep) ∈ submoduleDef_258 p dep K N := by
  simp [IsSubmoduleAbsLtPred2, hI]

omit [DecidableEq ι] in
theorem abs_lt_lem_366 (N : ℝ) : {I : CombinatoricsGraphNs4 dep | deg_ne_lem p 1 I < N}.Finite :=
  (abs_le_lem_1396 (p := p) N).subset (Set.ofPred_subset_ofPred.2 fun _ => le_of_lt)

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
private theorem matrix_linear_eq_lem_10778 (s : Set (CombinatoricsGraphNs4 dep)) (J : s) :
    ((basisRestrictSupport K s J : restrictSupport K s) : CoreArithmeticNs16 K dep) = monomial J.1 1 := by
  classical
  rw [← Module.Basis.repr_symm_single_one, basisRestrictSupport]
  ext m
  change (AddMonoidAlgebra.ofCoeff ((Finsupp.supportedEquivFinsupp (M := K) (R := K) s).symm
    (Finsupp.single J 1) : CombinatoricsGraphNs4 dep →₀ K)).coeff m = _
  rw [Finsupp.supportedEquivFinsupp_symm_single]
  rw [coeff_monomial, Finsupp.single_apply]

omit [DecidableEq ι] in
theorem sum_mem_lem_372 (φ : SubmoduleStruct50 p dep K N) :
    φ = ∑ I ∈ (abs_lt_lem_366 (p := p) (dep := dep) N).toFinset.attach,
      φ ⟨monomial I.1 1, abs_lt_lem_6 ((abs_lt_lem_366 N).mem_toFinset.1 I.2)⟩ •
        coeff_eq_lem_6 p K N I.1 := by
  classical
  let b : Module.Basis {a : CombinatoricsGraphNs4 dep | deg_ne_lem p 1 a < N} K (submoduleDef_258 p dep K N) :=
    basisRestrictSupport K _
  refine b.ext fun J => ?_
  have matrix_eq_zero_lem_168 : b J = ⟨monomial J.1 1, abs_lt_lem_6 J.2⟩ :=
    Subtype.ext (matrix_linear_eq_lem_10778 _ J)
  rw [matrix_eq_zero_lem_168]
  simp only [LinearMap.sum_apply]
  rw [Finset.sum_eq_single_of_mem ⟨J.1, (abs_lt_lem_366 N).mem_toFinset.2 J.2⟩
    (Finset.mem_attach _ _)]
  · simp [submodule_prime_coeff_iff_lem]
  · intro I _ hI
    simp [submodule_prime_coeff_iff_lem, coeff_monomial, show ¬(J : CombinatoricsGraphNs4 dep) = I.1 from fun h => hI (Subtype.ext h.symm)]

omit [DecidableEq ι] in
theorem submodule_eq_lem_414 (U : Set (CombinatoricsGraphNs4 dep)) :
    poly_deriv_ne_zero_of_inf_place_finrank_lem p dep K N (restrictSupport K U) = Submodule.span K (coeff_eq_lem_6 p K N '' Uᶜ) := by
  refine le_antisymm (fun φ hφ => ?_) (Submodule.span_le.2 ?_)
  · rw [sum_mem_lem_372 φ]
    refine Submodule.sum_mem _ fun I _ => ?_
    by_cases hI : I.1 ∈ U
    · simp [matrix_linear_eq_zero_of_submodule_lem_52.1 hφ ⟨monomial I.1 1, abs_lt_lem_6 ((abs_lt_lem_366 N).mem_toFinset.1 I.2)⟩
        ((monomial_mem_restrictSupport K).2 (Or.inl hI))]
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨I.1, hI, rfl⟩)
  · rintro _ ⟨I, hI, rfl⟩
    exact matrix_linear_eq_zero_of_submodule_lem_52.2 fun Q hQ => not_not.1 fun h => hI (hQ (mem_support_iff.2 h))

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
theorem matrix_linear_eq_lem_5922 : poly_deriv_ne_zero_of_inf_place_finrank_lem p dep K N (IsSubmoduleAbsLtPred2 p dep K 1 N) = ⊥ :=
  (Submodule.eq_bot_iff _).2 fun _ hφ => LinearMap.ext fun Q => matrix_linear_eq_zero_of_submodule_lem_52.1 hφ Q Q.2

omit [Fintype ι] [DecidableEq ι] in
theorem matrix_linear_eq_zero_lem_1378 : poly_deriv_ne_zero_of_inf_place_finrank_lem p dep K N (IsSubmoduleAbsLePred4 p dep K 1 N) = ⊤ := by
  refine eq_top_iff.2 fun _ _ => matrix_linear_eq_zero_of_submodule_lem_52.2 fun Q hQ => ?_
  have h0 : (Q : CoreArithmeticNs16 K dep) = 0 := support_eq_empty.1 <| Finset.eq_empty_of_forall_notMem
    fun a ha => not_le.2 (supp_iff_lem_40.1 Q.2 a ha) (supp_iff_lem_72.1 hQ a ha)
  rw [show Q = 0 from Submodule.coe_eq_zero.1 h0, map_zero]

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
theorem matrix_linear_eq_of_submodule_lem_66 {u u' : Module.End K (submoduleDef_258 p dep K N)} {g : CoreArithmeticNs16 K dep →ₗ[K] CoreArithmeticNs16 K dep}
    (hu : ∀ Q, (u Q : CoreArithmeticNs16 K dep) = g Q) (h : ∀ Q, u (u' Q) = Q) (h' : ∀ Q, u' (u Q) = Q)
    (M : Submodule K (CoreArithmeticNs16 K dep)) :
    (poly_deriv_ne_zero_of_inf_place_finrank_lem p dep K N M).map u.dualMap = poly_deriv_ne_zero_of_inf_place_finrank_lem p dep K N (M.comap g) := by
  refine le_antisymm (Submodule.map_le_iff_le_comap.2 fun φ hφ => Submodule.mem_comap.2 <|
    matrix_linear_eq_zero_of_submodule_lem_52.2 fun Q hQ => matrix_linear_eq_zero_of_submodule_lem_52.1 hφ (u Q) (by rwa [hu])) fun ψ hψ => ?_
  refine ⟨ψ.comp u', matrix_linear_eq_zero_of_submodule_lem_52.2 fun Q hQ => matrix_linear_eq_zero_of_submodule_lem_52.1 hψ _ ?_,
    LinearMap.ext fun Q => congrArg ψ (h' Q)⟩
  rwa [Submodule.mem_comap, ← hu, h]

def matrixLinearDef_1284 (p : ℕ) (a : CombinatoricsGraphNs4 dep) : ι → ℕ := absDef_436 p (a.mapDomain matrixLinearDef_60)

variable (p dep) in
def sumDef_514 (ω : ι → ℝ) (w : ι → ℕ) : ℝ := ∑ l, ω l * ((w l : ℝ) * p / (p : ℝ) ^ dep l)

theorem matrix_linear_eq_lem_4082 (ω : ι → ℝ) (a : CombinatoricsGraphNs4 dep) : deg_ne_lem p ω a = sumDef_514 p dep ω (absDef_436 p a) := sum_eq_lem_1924 ω a

omit [Fintype ι] [DecidableEq ι] in
theorem matrix_linear_eq_lem_12192 (a : CombinatoricsGraphNs4 dep) : (a.mapDomain (matrixLinearDef_60 (dep := dep))).mapDomain matrixLinearDef_60 = a := by
  rw [← Finsupp.mapDomain_comp, show (matrixLinearDef_60 ∘ matrixLinearDef_60 : ConvexMeasureNs106 dep → ConvexMeasureNs106 dep) = id from funext matrix_linear_eq_lem_30,
    Finsupp.mapDomain_id]

theorem prime_eq_lem_228 (ω : ι → ℝ) (a : CombinatoricsGraphNs4 dep) : matrixLinearDef_1512 p ω a = sumDef_514 p dep ω (matrixLinearDef_1284 p a) :=
  (congrArg (matrixLinearDef_1512 p ω) (matrix_linear_eq_lem_12192 a)).symm.trans
    ((matrix_linear_ne_zero_lem_294 ω _).trans (matrix_linear_eq_lem_4082 ω _))

omit [Fact p.Prime] [Fintype ι] in
theorem witt_subspace_eq_lem_1726 (a b : CombinatoricsGraphNs4 dep) : absDef_436 p (a + b) = absDef_436 p a + absDef_436 p b :=
  funext fun _ => map_add (Finsupp.weight _) a b

omit [Fact p.Prime] [Fintype ι] in
theorem witt_subspace_eq_zero_lem_90 : absDef_436 p (0 : CombinatoricsGraphNs4 dep) = 0 := funext fun _ => map_zero (Finsupp.weight _)

omit [Fact p.Prime] [Fintype ι] in
theorem witt_subspace_eq_lem_458 (v : ConvexMeasureNs106 dep) (s : ℕ) :
    absDef_436 p (Finsupp.single v s) = Pi.single v.1.1 (p ^ v.1.2 * s) := by
  funext l
  simp only [absDef_436, Finsupp.weight_single, Pi.single_apply, eq_comm (a := l), smul_eq_mul]
  split_ifs <;> ring

omit [Fact p.Prime] [Fintype ι] in
theorem prime_eq_zero_lem_54 (a b : CombinatoricsGraphNs4 dep) : matrixLinearDef_1284 p (a + b) = matrixLinearDef_1284 p a + matrixLinearDef_1284 p b := by
  simp only [matrixLinearDef_1284, Finsupp.mapDomain_add, witt_subspace_eq_lem_1726]

omit [Fact p.Prime] [Fintype ι] in
theorem prime_eq_zero_lem_32 : matrixLinearDef_1284 p (0 : CombinatoricsGraphNs4 dep) = 0 := by
  simp only [matrixLinearDef_1284, Finsupp.mapDomain_zero, witt_subspace_eq_zero_lem_90]

omit [Fact p.Prime] [Fintype ι] in
theorem matrix_linear_eq_lem_8364 (v : ConvexMeasureNs106 dep) (s : ℕ) :
    matrixLinearDef_1284 p (Finsupp.single v s) = Pi.single v.1.1 (p ^ (matrixLinearDef_60 v).1.2 * s) :=
  (congrArg (absDef_436 p) (Finsupp.mapDomain_single (f := matrixLinearDef_60))).trans (witt_subspace_eq_lem_458 _ _)

omit [DecidableEq ι] in
theorem abs_lt_lem_538 (N : ℝ) : {a : CombinatoricsGraphNs4 dep | matrixLinearDef_1512 p 1 a < N}.Finite := by
  have hinj : Function.Injective (Finsupp.mapDomain (matrixLinearDef_60 (dep := dep)) : CombinatoricsGraphNs4 dep → CombinatoricsGraphNs4 dep) :=
    Function.LeftInverse.injective (g := Finsupp.mapDomain matrixLinearDef_60) matrix_linear_eq_lem_12192
  refine ((abs_lt_lem_366 (p := p) (dep := dep) N).preimage hinj.injOn).subset fun a ha => ?_
  rw [Set.mem_preimage, Set.mem_ofPred_eq, ← matrix_linear_ne_zero_lem_294, matrix_linear_eq_lem_12192]
  exact ha

omit [DecidableEq ι] in
theorem matrix_linear_eq_lem_9134 (N : ℝ) : Module.Finite K (IsSubmoduleAbsLtPred8 p dep K 1 N) := by
  rw [IsSubmoduleAbsLtPred8, restrictSupport_eq_span]
  exact Module.Finite.span_of_finite K ((abs_lt_lem_538 N).image _)

theorem finrank_eq_lem_40 (N : ℝ) :
    Module.finrank K (IsSubmoduleAbsLtPred8 p dep K 1 N) = Module.finrank K (SubmoduleStruct50 p dep K N) := by
  rw [finrank_ncard_abs_lt_lem_2]
  exact (Module.finrank_eq_nat_card_basis (basisRestrictSupport K _)).trans (Nat.card_coe_set_eq _)

theorem matrix_linear_eq_lem_578 (π : CoreArithmeticNs16 K dep →ₗ[K] SubmoduleStruct50 p dep K N) (hlt : (IsSubmoduleAbsLtPred8 p dep K 1 N).map π = ⊤)
    (IsSumExistsPred28 : (IsSubmodulePrimeAbsLePred p dep K 1 N).map π = ⊥) : LinearMap.ker π = IsSubmodulePrimeAbsLePred p dep K 1 N := by
  classical
  have := matrix_linear_eq_lem_9134 (p := p) (dep := dep) (K := K) N
  have hle : IsSubmodulePrimeAbsLePred p dep K 1 N ≤ LinearMap.ker π := LinearMap.le_ker_iff_map.2 IsSumExistsPred28
  have hinj : Function.Injective (π.domRestrict (IsSubmoduleAbsLtPred8 p dep K 1 N)) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (finrank_eq_lem_40 N)).2 <|
      LinearMap.range_eq_top.1 (by rw [LinearMap.range_domRestrict, hlt])
  have hdis : IsSubmoduleAbsLtPred8 p dep K 1 N ⊓ LinearMap.ker π = ⊥ := (Submodule.eq_bot_iff _).2 fun φ hφ =>
    congrArg Subtype.val (hinj (a₁ := ⟨φ, (Submodule.mem_inf.1 hφ).1⟩) (a₂ := 0)
      (by simpa using (Submodule.mem_inf.1 hφ).2))
  have htop : IsSubmodulePrimeAbsLePred p dep K 1 N ⊔ IsSubmoduleAbsLtPred8 p dep K 1 N = ⊤ := eq_top_iff.2 fun Q _ => by
    rw [Q.as_sum]
    refine Submodule.sum_mem _ fun a _ => ?_
    rcases lt_or_ge (matrixLinearDef_1512 p 1 a) N with ha | ha
    · exact Submodule.mem_sup_right (by simp [IsSubmoduleAbsLtPred8, ha])
    · exact Submodule.mem_sup_left (by simp [IsSubmodulePrimeAbsLePred, ha])
  rw [← top_inf_eq (LinearMap.ker π), ← htop, sup_inf_assoc_of_le _ hle, hdis, sup_bot_eq]

end PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.WittSubspaceNs148
