module
public import Proofs.MatrixLinear.CurveReductionMatrixLinearNs2676
public import Proofs.CoreArithmetic.CurveReductionCoreArithmeticNs2582

@[expose] public section

noncomputable section
namespace Arithmetic2.CurveReduction
open ArtinGaloisNs1868.V ArtinGaloisNs2170 Polynomial WittSubspaceCarryNs
open scoped WithZero Polynomial.Bivariate
variable {p : ℕ} [Fact p.Prime] {k K A α : Type} [Field k] [Field K] [Algebra k K] [CommRing A]
  [Algebra (WittSubspaceCarryNs p k) A] [CharP K p] [IsAlgClosed k] [CoreArithmeticNs2252 k K]

def coreArithmeticDef_1944 (a : WittSubspaceCarryNs p k) (t : K) : K :=
  algebraMap k K (coeffDef_92 a) + sumDef_32 p (t - algebraMap k K (wittSubspaceDef_76 a)) (algebraMap k K (wittSubspaceDef_76 a))

open Classical in
def IsCoreArithmeticEqZeroPred12 (t : K) (a : k) (f : K) : CoreArithmeticNs226 k K → K := fun P => if P.1 (t - algebraMap k K a) < 1 then f else 0

variable {M : CoreArithmeticNs3300 p k K A} {E : α → A}

omit [CharP K p] [IsAlgClosed k] [CoreArithmeticNs2252 k K] in
theorem core_arithmetic_eq_lem_11178 {φ : M.Lift} {t : A} {a : WittSubspaceCarryNs p k}
    (h : φ.IsAbsPropPred (t - algebraMap (WittSubspaceCarryNs p k) A a) = 0) : φ.IsAbsPropPred t = coreArithmeticDef_1944 a (M.red t) := by
  conv_lhs => rw [← sub_add_cancel t (algebraMap (WittSubspaceCarryNs p k) A a)]
  rw [φ.core_arithmetic_eq_lem_11184, h, φ.core_arithmetic_eq_lem_9032, map_sub, M.artin_galois_eq_lem_5758, zero_add, coreArithmeticDef_1944]

theorem MatrixLinearNs2676.core_arithmetic_prop_of_inj_lem_48 (F : MatrixLinearNs2676 M E) (hx : IsDerivCoeffExistsPred2 k M.ArtinGaloisStruct12)
    (hc : ∀ P : CoreArithmeticNs226 k K, M.IsMatrixLinearIffPred82 E P) {t : A} (ht : IsDerivCoeffExistsPred2 k (M.red t)) {ι : Type} [Fintype ι]
    {a : ι → WittSubspaceCarryNs p k} (ha : Function.Injective fun i => wittSubspaceDef_76 (a i))
    (h_step_hyp_3848 : ∀ (i : ι) (P : CoreArithmeticNs226 k K), P.1 (M.red t - algebraMap k K (wittSubspaceDef_76 (a i))) < 1 →
      M.CoreArithmeticNs2582 E P (t - algebraMap (WittSubspaceCarryNs p k) A (a i)) ∧
        ((P.nat_deg_exists_lem (M.red t - algebraMap k K (wittSubspaceDef_76 (a i))) : ℤ) : k) ≠ 0)
    (h_step_hyp_59630 : ∀ P : CoreArithmeticNs226 k K, 1 < P.1 (M.red t) → M.CoreArithmeticNs2582 E P t ∧ ((P.nat_deg_exists_lem (M.red t) : ℤ) : k) ≠ 0)
    (h_prod_mem_hyp_4 : ∀ P : CoreArithmeticNs226 k K, (∀ i, P.1 (M.red t - algebraMap k K (wittSubspaceDef_76 (a i))) = 1) → P.1 (M.red t) ≤ 1 →
      t ∈ M.artinGaloisDef_962 E P ∧ submoduleSuppDef k (M.red t) P = 0)
    {h : K} (hh : h ∈ submoduleDef_316 k M.ArtinGaloisStruct12 (p + 1)) :
    F.matrixLinearDef_586 h = ∑ i, sumDef_82 k (M.red t) (IsCoreArithmeticEqZeroPred12 (M.red t) (wittSubspaceDef_76 (a i))
      (h / matrixLinearDef_196 k M.ArtinGaloisStruct12 (M.red t) ^ (p + 1) * coreArithmeticDef_1944 (a i) (M.red t))) := by
  classical
  have h_step_hyp_26672 : ∀ i, M.red (t - algebraMap (WittSubspaceCarryNs p k) A (a i)) = M.red t - algebraMap k K (wittSubspaceDef_76 (a i)) :=
    fun i => by rw [map_sub, M.artin_galois_eq_lem_5758]
  have hdt : matrixLinearDef_196 k M.ArtinGaloisStruct12 (M.red t) ≠ 0 := (artin_galois_iff_lem_552 hx).1 ht
  have hdi : ∀ i, matrixLinearDef_196 k M.ArtinGaloisStruct12 (M.red (t - algebraMap (WittSubspaceCarryNs p k) A (a i))) ≠ 0 := fun i => by
    rwa [h_step_hyp_26672, map_sub, Derivation.map_algebraMap, sub_zero]
  have coeff_ne_zero_of_val_lem : ∀ i, M.red t - algebraMap k K (wittSubspaceDef_76 (a i)) ≠ 0 := fun i h0 => hdi i (by rw [h_step_hyp_26672, h0, map_zero])
  have hconst : ∀ (P : CoreArithmeticNs226 k K) (c : k), P.1 (algebraMap k K c) ≤ 1 := fun P c => by
    rcases eq_or_ne c 0 with rfl | hc0
    · simp
    · exact (P.2.2 c hc0).le
  have huniq : ∀ (P : CoreArithmeticNs226 k K) (i j : ι), P.1 (M.red t - algebraMap k K (wittSubspaceDef_76 (a i))) < 1 →
      P.1 (M.red t - algebraMap k K (wittSubspaceDef_76 (a j))) < 1 → i = j := by
    intro P i j hi hj
    refine ha (sub_eq_zero.mp (by_contra fun hij => ?_))
    have h2 : algebraMap k K (wittSubspaceDef_76 (a i) - wittSubspaceDef_76 (a j)) =
        (M.red t - algebraMap k K (wittSubspaceDef_76 (a j))) - (M.red t - algebraMap k K (wittSubspaceDef_76 (a i))) := by
      rw [map_sub]; ring
    have h3 := lt_of_le_of_lt (Valuation.map_sub P.1 _ _) (max_lt hj hi)
    rw [← h2, P.2.2 _ hij] at h3
    exact lt_irrefl _ h3
  obtain ⟨h_step_hyp_12094, hφt⟩ := M.core_arithmetic_eq_zero_lem_650 hdt
  choose φ hφ using fun i => M.core_arithmetic_eq_zero_lem_650 (hdi i)
  obtain ⟨ψ, h_inj_hyp_124, h_step_hyp_2088⟩ : ∃ ψ : CoreArithmeticNs226 k K → M.Lift,
      (∀ P i, P.1 (M.red t - algebraMap k K (wittSubspaceDef_76 (a i))) < 1 → ψ P = φ i) ∧
      ∀ P, (∀ i, ¬P.1 (M.red t - algebraMap k K (wittSubspaceDef_76 (a i))) < 1) → ψ P = h_step_hyp_12094 := by
    refine ⟨fun P => if hP : ∃ i, P.1 (M.red t - algebraMap k K (wittSubspaceDef_76 (a i))) < 1 then φ hP.choose else h_step_hyp_12094,
      fun P i hi => ?_, fun P hP => ?_⟩
    · have hP : ∃ j, P.1 (M.red t - algebraMap k K (wittSubspaceDef_76 (a j))) < 1 := ⟨i, hi⟩
      simp only [hP, ↓reduceDIte]
      exact congrArg φ (huniq P _ _ hP.choose_spec hi)
    · have hP' : ¬∃ j, P.1 (M.red t - algebraMap k K (wittSubspaceDef_76 (a j))) < 1 := not_exists.mpr hP
      simp only [hP', ↓reduceDIte]
  have hψ : ∀ P, M.LinearRecurrenceNs E P (ψ P) := by
    intro P
    have hex : ∃ φ' : M.Lift, M.LinearRecurrenceNs E P φ' := ⟨F.lift P, F.isRegular P⟩
    by_cases hP : ∃ i, P.1 (M.red t - algebraMap k K (wittSubspaceDef_76 (a i))) < 1
    · obtain ⟨i, hi⟩ := hP
      have hb := h_step_hyp_3848 i P hi
      rw [← h_step_hyp_26672 i] at hb
      rw [h_inj_hyp_124 P i hi]
      exact CoreArithmeticNs3300.CoreArithmeticNs2582.core_arithmetic_prop_lem_50 hx hb.1 hb.2 hex (hφ i)
    · rw [not_exists] at hP
      rw [h_step_hyp_2088 P hP]
      by_cases matrix_linear_eq_lem_8968 : 1 < P.1 (M.red t)
      · exact CoreArithmeticNs3300.CoreArithmeticNs2582.core_arithmetic_prop_lem_50 hx (h_step_hyp_59630 P matrix_linear_eq_lem_8968).1 (h_step_hyp_59630 P matrix_linear_eq_lem_8968).2 hex hφt
      · rw [not_lt] at matrix_linear_eq_lem_8968
        have h1 : ∀ i, P.1 (M.red t - algebraMap k K (wittSubspaceDef_76 (a i))) = 1 := fun i =>
          le_antisymm (P.1.map_sub_le matrix_linear_eq_lem_8968 (hconst P _)) (not_lt.mp (hP i))
        obtain ⟨hmem, log_height_le_lem_26⟩ := h_prod_mem_hyp_4 P h1 matrix_linear_eq_lem_8968
        refine CoreArithmeticNs3300.LinearRecurrenceNs.core_arithmetic_prop_lem_2786 hx (F.isRegular P) hmem ?_ hφt
        have := congrArg (fun D : CoreArithmeticNs1746 k K => D P) (artin_galois_eq_lem_1198 hx ht)
        simp only [Finsupp.add_apply, supp_eq_lem_4, log_height_le_lem_26] at this
        rw [P.sum_eq_zero_lem_206 hdt]
        congr 1
        omega
  have hfin : {P | (ψ P).IsAbsPropPred t ≠ 0}.Finite := by
    refine (Set.finite_iUnion fun i => convex_measure_lt_lem_4 (coeff_ne_zero_of_val_lem i)).subset fun P hP => ?_
    by_contra hno
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_not] at hno hP
    exact hP (by rw [h_step_hyp_2088 P fun i => by rw [hno i]; exact lt_irrefl _, hφt])
  have hmem : ∀ i, IsCoreArithmeticEqZeroPred12 (M.red t) (wittSubspaceDef_76 (a i))
      (h / matrixLinearDef_196 k M.ArtinGaloisStruct12 (M.red t) ^ (p + 1) * coreArithmeticDef_1944 (a i) (M.red t)) ∈ submoduleDef_132 k K := fun i =>
    artin_galois_mem_of_abs_lem ((convex_measure_lt_lem_4 (coeff_ne_zero_of_val_lem i)).subset fun P hP => by
      simp only [Set.mem_ofPred_eq] at hP ⊢
      intro h1
      apply hP
      simp only [IsCoreArithmeticEqZeroPred12, h1, lt_irrefl, ↓reduceIte, map_zero, zero_le])
  rw [F.matrix_linear_eq_of_abs_lem_12 hx hc hh ht hψ hfin]
  refine Eq.trans ?_ (sum_mem_lem_606 ht Finset.univ fun i _ => hmem i)
  congr 1
  funext P
  rw [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hP : ∃ i, P.1 (M.red t - algebraMap k K (wittSubspaceDef_76 (a i))) < 1
  · obtain ⟨i, hi⟩ := hP
    rw [Finset.sum_eq_single i]
    · simp only [IsCoreArithmeticEqZeroPred12, hi, ↓reduceIte, h_inj_hyp_124 P i hi, core_arithmetic_eq_lem_11178 (hφ i)]
    · intro j _ hji
      have hj : ¬P.1 (M.red t - algebraMap k K (wittSubspaceDef_76 (a j))) < 1 := fun hj => hji (huniq P j i hj hi)
      simp only [IsCoreArithmeticEqZeroPred12, hj, ↓reduceIte]
    · intro hi'
      exact absurd (Finset.mem_univ i) hi'
  · rw [not_exists] at hP
    rw [h_step_hyp_2088 P hP, hφt, mul_zero]
    exact (Finset.sum_eq_zero fun i _ => by simp only [IsCoreArithmeticEqZeroPred12, hP i, ↓reduceIte]).symm

end Arithmetic2.CurveReduction
