module
public import Proofs.MatrixLinear.WittSubspaceNs1048CountCardNcardAbs

@[expose] public section

noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.WittSubspaceNs148
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {K : Type} [Field K] {N : ℝ}

variable (p K N) in
def coeff_eq_lem_6 (I : CombinatoricsGraphNs4 dep) : SubmoduleStruct50 p dep K N := (lcoeff K I).comp (submoduleDef_258 p dep K N).subtype

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
theorem submodule_prime_coeff_iff_lem (I : CombinatoricsGraphNs4 dep) (Q : submoduleDef_258 p dep K N) : coeff_eq_lem_6 p K N I Q = (Q : CoreArithmeticNs16 K dep).coeff I := rfl

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
theorem matrix_linear_eq_zero_of_submodule_lem_52 {M : Submodule K (CoreArithmeticNs16 K dep)} {φ : SubmoduleStruct50 p dep K N} :
    φ ∈ poly_deriv_ne_zero_of_inf_place_finrank_lem p dep K N M ↔ ∀ Q : submoduleDef_258 p dep K N, (Q : CoreArithmeticNs16 K dep) ∈ M → φ Q = 0 :=
  Submodule.mem_dualAnnihilator φ

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
theorem abs_lt_lem_6 {I : CombinatoricsGraphNs4 dep} (hI : deg_ne_lem p 1 I < N) : (monomial I 1 : CoreArithmeticNs16 K dep) ∈ submoduleDef_258 p dep K N :=
  (monomial_mem_restrictSupport K).2 (Or.inl hI)

omit [DecidableEq ι] in
theorem abs_lt_lem_366 (N : ℝ) : {I : CombinatoricsGraphNs4 dep | deg_ne_lem p 1 I < N}.Finite :=
  (abs_le_lem_1396 (p := p) N).subset fun a (h : deg_ne_lem p 1 a < N) => (h.le : deg_ne_lem p 1 a ≤ N)

omit [DecidableEq ι] in
theorem sum_mem_lem_372 (φ : SubmoduleStruct50 p dep K N) :
    φ = ∑ I ∈ (abs_lt_lem_366 (p := p) (dep := dep) N).toFinset.attach,
      φ ⟨monomial I.1 1, abs_lt_lem_6 ((abs_lt_lem_366 N).mem_toFinset.1 I.2)⟩ • coeff_eq_lem_6 p K N I.1 := by
  refine LinearMap.ext fun Q => ?_
  have hQ : Q = ∑ I ∈ (abs_lt_lem_366 (p := p) (dep := dep) N).toFinset.attach,
      (Q : CoreArithmeticNs16 K dep).coeff I.1 • (⟨monomial I.1 1, abs_lt_lem_6 ((abs_lt_lem_366 N).mem_toFinset.1 I.2)⟩ :
        submoduleDef_258 p dep K N) := by
    apply Subtype.ext
    rw [Submodule.coe_sum]
    simp only [Submodule.coe_smul, smul_monomial, smul_eq_mul, mul_one]
    rw [Finset.sum_attach _ fun I => (monomial I ((Q : CoreArithmeticNs16 K dep).coeff I) : CoreArithmeticNs16 K dep)]
    conv_lhs => rw [(Q : CoreArithmeticNs16 K dep).as_sum]
    refine Finset.sum_subset (fun I hI => (Set.Finite.mem_toFinset _).2 (supp_iff_lem_40.1 Q.2 I hI)) fun I _ hI => ?_
    rw [notMem_support_iff.1 hI, map_zero]
  conv_lhs => rw [hQ]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, submodule_prime_coeff_iff_lem, smul_eq_mul, mul_comm]

omit [DecidableEq ι] in
theorem submodule_eq_lem_414 (U : Set (CombinatoricsGraphNs4 dep)) :
    poly_deriv_ne_zero_of_inf_place_finrank_lem p dep K N (restrictSupport K U) = Submodule.span K (coeff_eq_lem_6 p K N '' Uᶜ) := by
  apply le_antisymm
  · intro φ hφ
    rw [sum_mem_lem_372 φ]
    refine Submodule.sum_mem _ fun I _ => ?_
    by_cases hI : I.1 ∈ U
    · rw [matrix_linear_eq_zero_of_submodule_lem_52.1 hφ _ ((monomial_mem_restrictSupport K).2 (Or.inl hI)), zero_smul]
      exact Submodule.zero_mem _
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨I.1, hI, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨I, hI, rfl⟩
    refine matrix_linear_eq_zero_of_submodule_lem_52.2 fun Q hQ => ?_
    rw [submodule_prime_coeff_iff_lem]
    by_contra h
    exact hI (hQ (mem_support_iff.2 h))

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
theorem matrix_linear_eq_lem_5922 : poly_deriv_ne_zero_of_inf_place_finrank_lem p dep K N (IsSubmoduleAbsLtPred2 p dep K 1 N) = ⊥ := by
  rw [eq_bot_iff]
  intro φ hφ
  exact LinearMap.ext fun Q => matrix_linear_eq_zero_of_submodule_lem_52.1 hφ Q Q.2

omit [Fintype ι] [DecidableEq ι] in
theorem matrix_linear_eq_zero_lem_1378 : poly_deriv_ne_zero_of_inf_place_finrank_lem p dep K N (IsSubmoduleAbsLePred4 p dep K 1 N) = ⊤ := by
  rw [eq_top_iff]
  intro φ _
  refine matrix_linear_eq_zero_of_submodule_lem_52.2 fun Q hQ => ?_
  have : Q = 0 := by
    apply Subtype.ext
    rw [Submodule.coe_zero, ← support_eq_empty, Finset.eq_empty_iff_forall_notMem]
    exact fun a ha => absurd (supp_iff_lem_40.1 Q.2 a ha) (not_lt.2 (supp_iff_lem_72.1 hQ a ha))
  rw [this, map_zero]

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
theorem matrix_linear_eq_of_submodule_lem_66 {u u' : Module.End K (submoduleDef_258 p dep K N)} {g : CoreArithmeticNs16 K dep →ₗ[K] CoreArithmeticNs16 K dep}
    (hu : ∀ Q, (u Q : CoreArithmeticNs16 K dep) = g Q) (h : ∀ Q, u (u' Q) = Q) (h' : ∀ Q, u' (u Q) = Q) (M : Submodule K (CoreArithmeticNs16 K dep)) :
    (poly_deriv_ne_zero_of_inf_place_finrank_lem p dep K N M).map u.dualMap = poly_deriv_ne_zero_of_inf_place_finrank_lem p dep K N (M.comap g) := by
  apply le_antisymm
  · rintro _ ⟨φ, hφ, rfl⟩
    refine matrix_linear_eq_zero_of_submodule_lem_52.2 fun Q hQ => matrix_linear_eq_zero_of_submodule_lem_52.1 hφ (u Q) ?_
    rwa [hu]
  · intro ψ hψ
    refine ⟨u'.dualMap ψ, matrix_linear_eq_zero_of_submodule_lem_52.2 fun Q hQ => matrix_linear_eq_zero_of_submodule_lem_52.1 hψ (u' Q) ?_, LinearMap.ext fun Q => ?_⟩
    · rwa [Submodule.mem_comap, ← hu, h]
    · simp only [LinearMap.dualMap_apply, h']

def matrixLinearDef_1284 (p : ℕ) (a : CombinatoricsGraphNs4 dep) : ι → ℕ := absDef_436 p (a.mapDomain matrixLinearDef_60)

variable (p dep) in
def sumDef_514 (ω : ι → ℝ) (w : ι → ℕ) : ℝ := ∑ l, ω l * ((w l : ℝ) * p / (p : ℝ) ^ dep l)

theorem matrix_linear_eq_lem_4082 (ω : ι → ℝ) (a : CombinatoricsGraphNs4 dep) : deg_ne_lem p ω a = sumDef_514 p dep ω (absDef_436 p a) := sum_eq_lem_1924 ω a

omit [Fintype ι] [DecidableEq ι] in
theorem matrix_linear_eq_lem_12192 (a : CombinatoricsGraphNs4 dep) : (a.mapDomain (matrixLinearDef_60 (dep := dep))).mapDomain matrixLinearDef_60 = a := by
  rw [← Finsupp.mapDomain_comp]
  have : (matrixLinearDef_60 ∘ matrixLinearDef_60 : ConvexMeasureNs106 dep → ConvexMeasureNs106 dep) = id := funext matrix_linear_eq_lem_30
  rw [this, Finsupp.mapDomain_id]

theorem prime_eq_lem_228 (ω : ι → ℝ) (a : CombinatoricsGraphNs4 dep) : matrixLinearDef_1512 p ω a = sumDef_514 p dep ω (matrixLinearDef_1284 p a) := by
  rw [matrixLinearDef_1284, ← matrix_linear_eq_lem_4082, ← matrix_linear_ne_zero_lem_294, matrix_linear_eq_lem_12192]

omit [Fact p.Prime] [Fintype ι] in
theorem witt_subspace_eq_lem_1726 (a b : CombinatoricsGraphNs4 dep) : absDef_436 p (a + b) = absDef_436 p a + absDef_436 p b := funext fun _ => map_add _ _ _

omit [Fact p.Prime] [Fintype ι] in
theorem witt_subspace_eq_zero_lem_90 : absDef_436 p (0 : CombinatoricsGraphNs4 dep) = 0 := funext fun _ => map_zero _

omit [Fact p.Prime] [Fintype ι] in
theorem witt_subspace_eq_lem_458 (v : ConvexMeasureNs106 dep) (s : ℕ) : absDef_436 p (Finsupp.single v s) = Pi.single v.1.1 (p ^ v.1.2 * s) := by
  funext l
  rw [absDef_436, Finsupp.weight_single, Pi.single_apply]
  by_cases h : v.1.1 = l
  · simp [h, mul_comm]
  · simp [h, Ne.symm h]

omit [Fact p.Prime] [Fintype ι] in
theorem prime_eq_zero_lem_54 (a b : CombinatoricsGraphNs4 dep) : matrixLinearDef_1284 p (a + b) = matrixLinearDef_1284 p a + matrixLinearDef_1284 p b := by
  rw [matrixLinearDef_1284, Finsupp.mapDomain_add, witt_subspace_eq_lem_1726, matrixLinearDef_1284, matrixLinearDef_1284]

omit [Fact p.Prime] [Fintype ι] in
theorem prime_eq_zero_lem_32 : matrixLinearDef_1284 p (0 : CombinatoricsGraphNs4 dep) = 0 := by
  rw [matrixLinearDef_1284, Finsupp.mapDomain_zero, witt_subspace_eq_zero_lem_90]

omit [Fact p.Prime] [Fintype ι] in
theorem matrix_linear_eq_lem_8364 (v : ConvexMeasureNs106 dep) (s : ℕ) :
    matrixLinearDef_1284 p (Finsupp.single v s) = Pi.single v.1.1 (p ^ (matrixLinearDef_60 v).1.2 * s) := by
  rw [matrixLinearDef_1284, Finsupp.mapDomain_single, witt_subspace_eq_lem_458]
  rfl

omit [DecidableEq ι] in
theorem abs_lt_lem_538 (N : ℝ) : {a : CombinatoricsGraphNs4 dep | matrixLinearDef_1512 p 1 a < N}.Finite := by
  refine ((abs_lt_lem_366 (p := p) (dep := dep) N).image (Finsupp.mapDomain matrixLinearDef_60)).subset fun a ha => ?_
  refine ⟨a.mapDomain matrixLinearDef_60, ?_, matrix_linear_eq_lem_12192 a⟩
  rwa [Set.mem_ofPred_eq, ← matrix_linear_ne_zero_lem_294, matrix_linear_eq_lem_12192]

omit [DecidableEq ι] in
theorem matrix_linear_eq_lem_9134 (N : ℝ) : Module.Finite K (IsSubmoduleAbsLtPred8 p dep K 1 N) :=
  have := (abs_lt_lem_538 (p := p) (dep := dep) N).to_subtype
  Module.Finite.of_basis (basisRestrictSupport K _)

theorem finrank_eq_lem_40 (N : ℝ) : Module.finrank K (IsSubmoduleAbsLtPred8 p dep K 1 N) = Module.finrank K (SubmoduleStruct50 p dep K N) := by
  rw [finrank_ncard_abs_lt_lem_2]
  exact Module.finrank_eq_nat_card_basis (basisRestrictSupport K _)

theorem matrix_linear_eq_lem_578 (π : CoreArithmeticNs16 K dep →ₗ[K] SubmoduleStruct50 p dep K N) (hlt : (IsSubmoduleAbsLtPred8 p dep K 1 N).map π = ⊤)
    (IsSumExistsPred28 : (IsSubmodulePrimeAbsLePred p dep K 1 N).map π = ⊥) : LinearMap.ker π = IsSubmodulePrimeAbsLePred p dep K 1 N := by
  classical
  have hle : IsSubmodulePrimeAbsLePred p dep K 1 N ≤ LinearMap.ker π := LinearMap.le_ker_iff_map.2 IsSumExistsPred28
  refine le_antisymm (fun φ hφ => ?_) hle
  have := matrix_linear_eq_lem_9134 (p := p) (dep := dep) (K := K) N
  have hinj : Function.Injective (π.domRestrict (IsSubmoduleAbsLtPred8 p dep K 1 N)) := by
    rw [LinearMap.injective_iff_surjective_of_finrank_eq_finrank (finrank_eq_lem_40 N), ← LinearMap.range_eq_top,
      LinearMap.range_domRestrict, hlt]
  have hsup : IsSubmoduleAbsLtPred8 p dep K 1 N ⊔ IsSubmodulePrimeAbsLePred p dep K 1 N = ⊤ := by
    rw [IsSubmoduleAbsLtPred8, IsSubmodulePrimeAbsLePred, restrictSupport_eq_span, restrictSupport_eq_span, ← Submodule.span_union, ← Set.image_union,
      ← restrictSupport_eq_span, ← restrictSupport_univ]
    congr 1
    ext a
    simpa using lt_or_ge _ _
  obtain ⟨φ₁, h₁, φ₂, h₂, rfl⟩ := Submodule.mem_sup.1 (hsup ▸ Submodule.mem_top : φ ∈ _ ⊔ _)
  have h0 : π φ₁ = 0 := by
    rw [LinearMap.mem_ker, map_add, LinearMap.mem_ker.1 (hle h₂), add_zero] at hφ
    exact hφ
  have : (⟨φ₁, h₁⟩ : IsSubmoduleAbsLtPred8 p dep K 1 N) = 0 := hinj (by rw [map_zero]; exact h0)
  rw [show φ₁ = 0 from congrArg Subtype.val this, zero_add]
  exact h₂

end PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.WittSubspaceNs148
