import Proofs.CoreArithmetic.CoreArithmeticNs1530CoreArithmeticIff

noncomputable section
namespace Arithmetic2.CoreArithmeticNs50.CoreArithmeticNs1530
open ArtinGaloisNs1868.V ArtinGaloisNs1868.V.MatrixLinearNs398 IntermediateField Module

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IsAlgClosed k] [CharZero k] [CoreArithmeticNs2252 k F]

theorem artin_galois_lt_lem_766 (hH : CoreArithmeticNs50.IsTendstoNeZeroPred4) {x : F} (hx : Transcendental k x) : ∃ T : Finset k, ∀ a, a ∉ T →
    ∀ P : CoreArithmeticNs226 k F, P.1 (x - algebraMap k F a) < 1 → P.nat_deg_exists_lem (x - algebraMap k F a) = 1 := by
  classical
  obtain ⟨T₀, hT⟩ := hH k F x hx
  refine ⟨insert 0 T₀, fun a ha => ?_⟩
  rw [Finset.mem_insert, not_or] at ha
  have x0 : x ≠ 0 := fun e => hx (e ▸ isAlgebraic_zero)
  have h_step_hyp_35198 : Transcendental k (x - algebraMap k F a) := (abs_mem_lem_152 (ConvexMeasureNs1422.mk hx) a).tr
  have sumDef_200 : x - algebraMap k F a ≠ 0 := fun e => h_step_hyp_35198 (e ▸ isAlgebraic_zero)
  have fin : ∀ T : Finset k, {P : CoreArithmeticNs226 k F | 1 < P.1 x ∨ P.ev x ∈ T}.Finite := fun T =>
    ((convex_measure_lt_lem_4 x0).subset fun P h => ne_of_gt h).union (abs_eq_lem_320 hx T.finite_toSet)
  have hZ' : ∀ P : CoreArithmeticNs226 k F, P.1 (x - algebraMap k F a) < 1 ↔ P.ev x = a := fun P => by
    refine ⟨P.mvpoly_poly_eq_lem_994, fun e => ?_⟩
    have : P.1 x ≤ 1 := not_lt.1 fun c => ha.1 (e ▸ P.artin_galois_iff_lem_592 c)
    simpa [e] using P.schemes_curves_le_lem_178 this
  set Z := (val_iff_lem_160 k (x - algebraMap k F a))⁺.support
  have IsConvexMeasureExistsPred82 : ∀ P, P ∈ Z ↔ P.1 (x - algebraMap k F a) < 1 := fun P => by
    rw [Finsupp.mem_support_iff, posPart_def, Finsupp.sup_apply, supp_eq_lem_4, Finsupp.zero_apply,
      ← P.val_lt_lem_2 sumDef_200]
    omega
  set A₀ := (fin T₀).toFinset
  set A₁ := (fin (insert a T₀)).toFinset
  have hA : A₁ = A₀ ∪ Z := by
    ext P
    simp only [A₀, A₁, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_union, IsConvexMeasureExistsPred82, hZ',
      Finset.mem_insert]
    tauto
  have hd : Disjoint A₀ Z := Finset.disjoint_left.2 fun P h h' => by
    simp only [A₀, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at h
    rw [IsConvexMeasureExistsPred82, hZ'] at h'
    rcases h with h | h
    · exact ha.1 (h' ▸ P.artin_galois_iff_lem_592 h)
    · exact ha.2 (h' ▸ h)
  have e0 := (hT T₀ A₀ fun P => by simp [A₀]).2 le_rfl
  have e1 := (hT (insert a T₀) A₁ fun P => by simp [A₁]).2 (Finset.subset_insert _ _)
  have matrixLinearDef_836 : (Z.card : ℤ) = finrank k⟮x⟯ F := by
    rw [hA, Finset.card_union_of_disjoint hd, Finset.card_insert_of_notMem ha.2] at e1
    push_cast at e1
    linarith
  have sZ : ∑ P ∈ Z, P.nat_deg_exists_lem (x - algebraMap k F a) = finrank k⟮x⟯ F := by
    have m1 : x ∈ k⟮x - algebraMap k F a⟯ := by
      simpa using add_mem (mem_adjoin_simple_self k (x - algebraMap k F a)) (IntermediateField.algebraMap_mem _ a)
    have log_sum_prod_exists_lem : x - algebraMap k F a ∈ k⟮x⟯ :=
      sub_mem (mem_adjoin_simple_self k x) (IntermediateField.algebraMap_mem _ a)
    rw [matrix_linear_eventually_lem_2 m1 log_sum_prod_exists_lem, ← finrank_deg_eq_lem_6 h_step_hyp_35198]
    change _ = ∑ P ∈ Z, _
    refine Finset.sum_congr rfl fun P hP => ?_
    rw [posPart_def, Finsupp.sup_apply, supp_eq_lem_4, Finsupp.zero_apply]
    have := (P.val_lt_lem_2 sumDef_200).2 ((IsConvexMeasureExistsPred82 P).1 hP)
    omega
  have h1 : ∑ P ∈ Z, (P.nat_deg_exists_lem (x - algebraMap k F a) - 1) = 0 := by
    rw [Finset.sum_sub_distrib, sZ, Finset.sum_const, nsmul_eq_mul, mul_one, matrixLinearDef_836, sub_self]
  intro P hP
  have := (Finset.sum_eq_zero_iff_of_nonneg fun Q hQ => by
    have := (Q.val_lt_lem_2 sumDef_200).2 ((IsConvexMeasureExistsPred82 Q).1 hQ); omega).1 h1 P ((IsConvexMeasureExistsPred82 P).2 hP)
  omega

end Arithmetic2.CoreArithmeticNs50.CoreArithmeticNs1530
