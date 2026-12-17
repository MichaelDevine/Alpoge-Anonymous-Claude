import Proofs.General.AuxLemmas407
import Proofs.Derivation.DerivationMvpolyMatrix9
import Proofs.Derivation.DerivationMvpolyMatrixIff3
import Proofs.Measure.MeasureMvpolyMatrix29
import Proofs.MvPolynomial.MvpolyMatrixLinIndepEq4
import Proofs.MvPolynomial.MvpolyMatrixFinrankSurjective

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex

namespace aux_sym_5167.AuxNs5459

variable {N n : ℕ}

private lemma compact_eq_lem (C : Cone N n) : IsCompact {y ∈ C.aux_sym_8060 | aux_sym_1914 y = 1} := by
  apply Metric.isCompact_of_isClosed_isBounded
  · have h_step_10179 : {y ∈ C.aux_sym_8060 | aux_sym_1914 y = 1} =
        {y | aux_sym_1914 y = 1} ∩ ⋂ j, {y | MvPolynomial.eval y (C.eqn j) = 0} := by
      ext y
      simp only [Cone.aux_sym_8060, mem_ofPred_eq, mem_inter_iff, mem_iInter]
      constructor
      · rintro ⟨⟨-, h⟩, h1⟩
        exact ⟨h1, h⟩
      · rintro ⟨h1, h⟩
        refine ⟨⟨?_, h⟩, h1⟩
        rintro rfl
        simp [aux_sym_1914] at h1
    rw [h_step_10179]
    refine IsClosed.inter (isClosed_eq ?_ continuous_const)
      (isClosed_iInter fun j => isClosed_eq (MvPolynomial.continuous_eval _) continuous_const)
    unfold aux_sym_1914
    fun_prop
  · refine (Metric.isBounded_closedBall (x := (0 : AuxStruct22 N)) (r := 1)).subset ?_
    rintro y ⟨-, h1⟩
    rw [mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    have hi : ‖y i‖ ^ 2 ≤ aux_sym_1914 y :=
      Finset.single_le_sum (f := fun i => ‖y i‖ ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ i)
    nlinarith [norm_nonneg (y i)]

private lemma aux_sym_6325 (C : Cone N n) (y V : AuxStruct22 N) :
    C.AuxNs410 y V ↔ V ∈ LinearMap.ker (Matrix.of fun j => aux_sym_5438 (C.eqn j) y).mulVecLin := by
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, funext_iff]
  rfl

private lemma mem_of_complex_lem_122 (C : Cone N n) {y : AuxStruct22 N} (hy : y ∈ C.aux_sym_8060) (c : ℂ) (hc : c ≠ 0) :
    c • y ∈ C.aux_sym_8060 ∧ ∀ V, C.AuxNs410 y V → C.AuxNs410 (c • y) V := by
  refine ⟨⟨smul_ne_zero hc hy.1, fun j => ?_⟩, fun V hV j => ?_⟩
  · obtain ⟨e, he⟩ := C.homogeneous j
    rw [DerivationMvpolyNs21.eval_lem he, hy.2 j, mul_zero]
  · obtain ⟨e, he⟩ := C.homogeneous j
    rw [DerivationMvpolyNs21.eq_of_complex_lem_623 he, smul_dotProduct, hV j, smul_zero]

private lemma aux_lem_28907 (C : Cone N n) {y : AuxStruct22 N} (hy : y ∈ C.aux_sym_8060) : C.AuxNs410 y y := fun j => by
  obtain ⟨e, he⟩ := C.homogeneous j
  rw [DerivationMvpolyNs21.eval_eq_of_mvpoly_complex_lem_31 he, hy.2 j, mul_zero]

private lemma aux_lem_30523 (C : Cone N n) {y : AuxStruct22 N} (hy : y ∈ C.aux_sym_8060) :
    ∃ V : Fin n → AuxStruct22 N, C.AuxNs564 y (Fin.cons y V) := by
  set T := LinearMap.ker (Matrix.of fun j => aux_sym_5438 (C.eqn j) y).mulVecLin with hT
  have hyT : y ∈ T := (aux_sym_6325 C y y).1 (aux_lem_28907 C hy)
  have hfin : Module.finrank ℂ T = n + 1 := DerivationMvpolyNs2.finrank_complex_eq_lem_6 C hy
  have key : ∀ k ≤ n, ∃ v : Fin (k + 1) → T, LinearIndependent ℂ v ∧ v 0 = ⟨y, hyT⟩ := by
    intro k hk
    induction k with
    | zero =>
      refine ⟨fun _ => ⟨y, hyT⟩, ?_, rfl⟩
      have : Unique (Fin (0 + 1)) := inferInstanceAs (Unique (Fin 1))
      refine linearIndependent_unique_iff.2 fun h => hy.1 (congrArg Subtype.val h)
    | succ k ih =>
      obtain ⟨v, aux_sym_6589, h0⟩ := ih (by omega)
      obtain ⟨x, hx⟩ := exists_linearIndependent_snoc_of_lt_finrank aux_sym_6589 (by rw [hfin]; omega)
      refine ⟨Fin.snoc v x, hx, ?_⟩
      rw [← Fin.castSucc_zero, Fin.snoc_castSucc, h0]
  obtain ⟨v, aux_sym_6589, h0⟩ := key n le_rfl
  refine ⟨fun j => (v j.succ : AuxStruct22 N), hy, fun a => ?_, ?_⟩
  · refine (aux_sym_6325 C y _).2 ?_
    refine Fin.cases ?_ (fun j => ?_) a
    · exact hyT
    · exact (v j.succ).2
  · have hcons : (Fin.cons y fun j => (v j.succ : AuxStruct22 N) : Fin (n + 1) → AuxStruct22 N) = T.subtype ∘ v := by
      ext1 a
      refine Fin.cases ?_ (fun j => ?_) a
      · simp [h0]
      · simp
    rw [hcons]
    exact aux_sym_6589.map' T.subtype T.ker_subtype

private lemma submodule_complex_mem_lem_7 (C : Cone N n) {y : AuxStruct22 N} (hy : y ∈ C.aux_sym_8060) (B : Fin (n + 1) → AuxStruct22 N)
    (hB : C.AuxNs564 y B) (V : AuxStruct22 N) (hV : C.AuxNs410 y V) : V ∈ Submodule.span ℂ (Set.range B) := by
  have hle : Submodule.span ℂ (Set.range B) ≤ LinearMap.ker (Matrix.of fun j => aux_sym_5438 (C.eqn j) y).mulVecLin :=
    Submodule.span_le.2 (by rintro _ ⟨a, rfl⟩; exact (aux_sym_6325 C y _).1 (hB.2.1 a))
  have heq := Submodule.eq_of_le_of_finrank_eq hle
    (by rw [finrank_span_eq_card hB.2.2, Fintype.card_fin, DerivationMvpolyNs2.finrank_complex_eq_lem_6 C hy])
  rw [heq]
  exact (aux_sym_6325 C y V).1 hV

theorem aux_lem_12334 : complexDef_582 := by
  intro N n C
  refine ⟨compact_eq_lem C, MeasureMvpolyNs9.mvpoly_submodule_iff_lem_4 C, fun y hy =>
    ⟨mem_of_complex_lem_122 C hy, aux_lem_30523 C hy, fun B hB V hV => submodule_complex_mem_lem_7 C hy B hB V hV,
      fun V hV => MvpolyMatrixNs32.complex_analytic_eq_lem_16 C V hV, ?_⟩⟩
  intro χ t₀ hχ h0 hF
  subst h0
  exact AuxNs116.complex_eventually_eq_of_analytic_lem C χ t₀ hχ hF

end aux_sym_5167.AuxNs5459
