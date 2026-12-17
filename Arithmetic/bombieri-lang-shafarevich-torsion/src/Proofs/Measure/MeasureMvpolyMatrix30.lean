import Proofs.General.AuxLemmas407
import Proofs.Measure.MeasureIntegrableIntegralLe4
import Proofs.MvPolynomial.MvpolyMatrixDetEq7

noncomputable section
open MeasureTheory Metric Set Filter Topology Complex Matrix

namespace aux_sym_5167.AuxNs5459

open MeasureIntegrableNs44 MvpolyMatrixNs16

variable {N n : ℕ}

private lemma aux_lem_26096 (C : Cone N n) {y V W : AuxStruct22 N} (hV : C.AuxNs410 y V) (hW : C.AuxNs410 y W) :
    C.AuxNs410 y (V + W) := fun j => by rw [dotProduct_add, hV j, hW j, add_zero]

private lemma of_complex_lem_172 (C : Cone N n) {y V : AuxStruct22 N} (c : ℂ) (hV : C.AuxNs410 y V) :
    C.AuxNs410 y (c • V) := fun j => by rw [dotProduct_smul, hV j, smul_zero]

private lemma aux_lem_26270 (C : Cone N n) {y V W : AuxStruct22 N} (hV : C.AuxNs410 y V) (hW : C.AuxNs410 y W) :
    C.AuxNs410 y (V - W) := fun j => by rw [dotProduct_sub, hV j, hW j, sub_zero]

private lemma sum_lem_167 (C : Cone N n) {y : AuxStruct22 N} {ι : Type} (s : Finset ι) (c : ι → ℂ)
    (V : ι → AuxStruct22 N) (hV : ∀ i, C.AuxNs410 y (V i)) : C.AuxNs410 y (∑ i ∈ s, c i • V i) :=
  Finset.sum_induction _ (C.AuxNs410 y) (fun _ _ => aux_lem_26096 C) (fun j => by simp)
    fun i _ => of_complex_lem_172 C (c i) (hV i)

private lemma eq_of_matrix_complex_lem_14 {A B : Matrix (Fin N) (Fin N) ℂ} (h : ∀ v, A *ᵥ v = B *ᵥ v) : A = B :=
  Matrix.toLin'.injective (LinearMap.ext fun v => by simpa using h v)

private lemma lin_indep_lem_67 {m : ℕ} {F L : Fin m → AuxStruct22 N}
    (h : ∀ a b, L a ⬝ᵥ F b = if a = b then 1 else 0) : LinearIndependent ℂ F := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have := congrArg (fun v => L i ⬝ᵥ v) hg
  simpa [dotProduct_sum, dotProduct_smul, h] using this

private lemma matrix_of_complex_lem_7 {M : ℂ → Fin N → Fin N → ℂ} {v : ℂ → AuxStruct22 N} (hM : AuxNs627 M) (aux_sym_6589 : AuxNs627 v) :
    AuxNs627 (fun z => Matrix.of (M z) *ᵥ v z) := by
  refine of_complex_lem_732 fun k => ?_
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply]
  exact sum_mem_of_complex_norm_lem _ fun l _ => of_complex_lem_361 (of_complex_lem_444 (of_complex_lem_444 hM k) l) (of_complex_lem_444 aux_sym_6589 l)

private lemma matrix_of_complex_lem_4 {M : ℂ → Fin N → Fin N → ℂ} {v : ℂ → AuxStruct22 N} (hM : AuxNs627 M) (aux_sym_6589 : AuxNs627 v) :
    AuxNs627 (fun z => v z ᵥ* Matrix.of (M z)) := by
  refine of_complex_lem_732 fun k => ?_
  simp only [Matrix.vecMul, dotProduct, Matrix.of_apply]
  exact sum_mem_of_complex_norm_lem _ fun l _ => of_complex_lem_361 (of_complex_lem_444 aux_sym_6589 l) (of_complex_lem_444 (of_complex_lem_444 hM l) k)

private lemma matrix_of_complex_lem_5 {M M' : ℂ → Fin N → Fin N → ℂ} (hM : AuxNs627 M) (hM' : AuxNs627 M') :
    AuxNs627 (fun z k l => (Matrix.of (M z) * Matrix.of (M' z)) k l) := by
  refine of_complex_lem_732 fun k => of_complex_lem_732 fun l => ?_
  simp only [Matrix.mul_apply, Matrix.of_apply]
  exact sum_mem_of_complex_norm_lem _ fun j _ => of_complex_lem_361 (of_complex_lem_444 (of_complex_lem_444 hM k) j) (of_complex_lem_444 (of_complex_lem_444 hM' j) l)

private lemma matrix_complex_eq_lem_39 (h_step_25877 : complexDistDef_26) (C : Cone N n) {X : ℂ → AuxStruct22 N}
    (hX : AuxNs627 X) (hXC : ∀ z ∈ closedBall (0 : ℂ) 1, X z ∈ C.aux_sym_8060) :
    ∃ R : ℂ → Fin N → Fin N → ℂ, AuxNs627 R ∧ ∀ z ∈ closedBall (0 : ℂ) 1,
      (∀ V, C.AuxNs410 (X z) (Matrix.of (R z) *ᵥ V)) ∧
      ∀ V, C.AuxNs410 (X z) V → Matrix.of (R z) *ᵥ V = V := by
  obtain ⟨ι, _, m, Q, hQ⟩ := mvpoly_matrix_ne_zero_lem_4 C
  obtain ⟨g, hg, hg1⟩ := h_step_25877 ι (fun z i => MvPolynomial.eval (X z) (m i))
    (of_complex_lem_732 fun i => eval_of_complex_lem_3 hX (m i)) (by
      intro z hz h
      obtain ⟨i, hi⟩ := (hQ _ (hXC z hz)).1
      exact hi (congrFun h i))
  refine ⟨fun z k l => ∑ i, g z i * MvPolynomial.eval (X z) (Q i k l), ?_, ?_⟩
  · exact of_complex_lem_732 fun k => of_complex_lem_732 fun l =>
      sum_mem_of_complex_norm_lem _ fun i _ => of_complex_lem_361 (of_complex_lem_444 hg i) (eval_of_complex_lem_3 hX _)
  intro z hz
  have key : ∀ V, Matrix.of (fun k l => ∑ i, g z i * MvPolynomial.eval (X z) (Q i k l)) *ᵥ V =
      ∑ i, g z i • (Matrix.of (fun k l => MvPolynomial.eval (X z) (Q i k l)) *ᵥ V) := by
    intro V
    ext k
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  obtain ⟨-, hT, hF⟩ := hQ _ (hXC z hz)
  refine ⟨fun V => ?_, fun V hV => ?_⟩
  · rw [key]
    exact sum_lem_167 C _ _ _ fun i => hT i V
  · rw [key]
    simp_rw [hF _ V hV, smul_smul, ← Finset.sum_smul]
    have h1 := hg1 z hz
    simp only [dotProduct] at h1
    rw [h1, one_smul]

theorem aux_lem_1326 : auxDef_1019 := by
  intro h_step_41740 h_step_25877 h_step_45705 N n C X hX hXC
  obtain ⟨R, hR, hRT⟩ := matrix_complex_eq_lem_39 h_step_25877 C hX hXC
  obtain ⟨a, ha, aux_sym_4153⟩ := h_step_25877 (Fin N) X hX fun z hz => (hXC z hz).1
  have h_step_1663 : ∀ z ∈ closedBall (0 : ℂ) 1, C.AuxNs410 (X z) (X z) := by
    intro z hz
    obtain ⟨V, hV⟩ := ((h_step_41740 N n C).2.2 (X z) (hXC z hz)).2.1
    simpa using hV.2.1 0
  set P : ℂ → Fin N → Fin N → ℂ := fun z k l => R z k l - X z k * ∑ j, a z j * R z j l with h_step_45036
  have h_step_22719 : ∀ z V, Matrix.of (P z) *ᵥ V = Matrix.of (R z) *ᵥ V - (a z ⬝ᵥ (Matrix.of (R z) *ᵥ V)) • X z := by
    intro z V
    ext k
    simp only [h_step_45036, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      sub_mul, Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm (f := fun x y => _)]
    congr 1
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have h_step_44540 : ∀ z ∈ closedBall (0 : ℂ) 1, ∀ V, C.AuxNs410 (X z) (Matrix.of (P z) *ᵥ V) := fun z hz V => by
    rw [h_step_22719]; exact aux_lem_26270 C ((hRT z hz).1 V) (of_complex_lem_172 C _ (h_step_1663 z hz))
  have h_step_42067 : ∀ z ∈ closedBall (0 : ℂ) 1, ∀ V, a z ⬝ᵥ (Matrix.of (P z) *ᵥ V) = 0 := fun z hz V => by
    rw [h_step_22719, dotProduct_sub, dotProduct_smul, aux_sym_4153 z hz, smul_eq_mul, mul_one, sub_self]
  have h_step_43411 : ∀ z ∈ closedBall (0 : ℂ) 1, Matrix.of (P z) *ᵥ X z = 0 := fun z hz => by
    rw [h_step_22719, (hRT z hz).2 _ (h_step_1663 z hz), aux_sym_4153 z hz, one_smul, sub_self]
  have h_step_40482 : ∀ z ∈ closedBall (0 : ℂ) 1, ∀ V,
      Matrix.of (P z) *ᵥ (Matrix.of (P z) *ᵥ V) = Matrix.of (P z) *ᵥ V := fun z hz V => by
    rw [h_step_22719 (z := z) (V := Matrix.of (P z) *ᵥ V), (hRT z hz).2 _ (h_step_44540 z hz V), h_step_42067 z hz V, zero_smul, sub_zero]
  have h_step_5899 : AuxNs627 P := of_complex_lem_732 fun k => of_complex_lem_732 fun l => of_complex_norm_lem_12 (of_complex_lem_444 (of_complex_lem_444 hR k) l)
    (of_complex_lem_361 (of_complex_lem_444 hX k) (sum_mem_of_complex_norm_lem _ fun j _ => of_complex_lem_361 (of_complex_lem_444 ha j)
      (of_complex_lem_444 (of_complex_lem_444 hR j) l)))
  obtain ⟨U, W, hU, hW, hUW⟩ := h_step_45705 N P h_step_5899 fun z hz =>
    eq_of_matrix_complex_lem_14 fun V => by rw [← Matrix.mulVec_mulVec, h_step_40482 z hz]
  have h0 : (0 : ℂ) ∈ closedBall (0 : ℂ) 1 := mem_closedBall_self zero_le_one
  obtain ⟨V, hV⟩ := ((h_step_41740 N n C).2.2 (X 0) (hXC 0 h0)).2.1
  obtain ⟨ℓ, hℓ⟩ := eq_of_lin_indep_complex_lem_2 _ hV.2.2
  set f : Fin n → AuxStruct22 N := fun j => Matrix.of (P 0) *ᵥ V j with h_step_21895
  have hPf : ∀ j, Matrix.of (P 0) *ᵥ f j = f j := fun j => h_step_40482 0 h0 (V j)
  have h_step_5917 : ∀ j k, ℓ j.succ ⬝ᵥ f k = if j = k then 1 else 0 := by
    intro j k
    have h_step_43665 : C.AuxNs410 (X 0) (V k) := by simpa using hV.2.1 k.succ
    have e1 := hℓ j.succ k.succ
    have e0 := hℓ j.succ 0
    simp only [Fin.cons_succ, Fin.cons_zero, Fin.succ_inj, Fin.succ_ne_zero, ite_false] at e1 e0
    rw [h_step_21895]
    simp only
    rw [h_step_22719, (hRT 0 h0).2 _ h_step_43665, dotProduct_sub, dotProduct_smul, e0, e1, smul_zero, sub_zero]
  set B : ℂ → Fin n → AuxStruct22 N := fun z j => Matrix.of (U z) *ᵥ f j with h_step_18648
  set L : ℂ → Fin (n + 1) → AuxStruct22 N := fun z =>
    Fin.cons (a z ᵥ* Matrix.of (R z)) fun j => ℓ j.succ ᵥ* (Matrix.of (W z) * Matrix.of (P z)) with h_step_47527
  have h_step_35973 : ∀ z ∈ closedBall (0 : ℂ) 1, ∀ j, B z j = Matrix.of (P z) *ᵥ B z j := fun z hz j => by
    simp only [h_step_18648]
    calc Matrix.of (U z) *ᵥ f j = Matrix.of (U z) *ᵥ (Matrix.of (P 0) *ᵥ f j) := by rw [hPf]
      _ = (Matrix.of (P z) * Matrix.of (U z)) *ᵥ f j := by rw [Matrix.mulVec_mulVec, (hUW z hz).2]
      _ = Matrix.of (P z) *ᵥ (Matrix.of (U z) *ᵥ f j) := by rw [← Matrix.mulVec_mulVec]
  have h_step_42902 : ∀ z ∈ closedBall (0 : ℂ) 1, C.AuxNs564 (X z) (Fin.cons (X z) (B z)) ∧
      ∀ a b, L z a ⬝ᵥ (Fin.cons (X z) (B z) : Fin (n + 1) → AuxStruct22 N) b = if a = b then 1 else 0 := by
    intro z hz
    have h_step_34827 : ∀ j, C.AuxNs410 (X z) (B z j) := fun j => by rw [h_step_35973 z hz j]; exact h_step_44540 z hz _
    have h_step_35907 : ∀ a b, L z a ⬝ᵥ (Fin.cons (X z) (B z) : Fin (n + 1) → AuxStruct22 N) b = if a = b then 1 else 0 := by
      intro b c
      refine Fin.cases ?_ (fun j => ?_) b <;> refine Fin.cases ?_ (fun k => ?_) c
      · simp only [h_step_47527, Fin.cons_zero, ite_true]
        rw [← Matrix.dotProduct_mulVec, (hRT z hz).2 _ (h_step_1663 z hz), aux_sym_4153 z hz]
      · simp only [h_step_47527, Fin.cons_zero, Fin.cons_succ, (Fin.succ_ne_zero k).symm, ite_false]
        rw [← Matrix.dotProduct_mulVec, (hRT z hz).2 _ (h_step_34827 k), h_step_35973 z hz k, h_step_42067 z hz]
      · simp only [h_step_47527, Fin.cons_zero, Fin.cons_succ, Fin.succ_ne_zero j, ite_false]
        rw [← Matrix.dotProduct_mulVec, ← Matrix.mulVec_mulVec, h_step_43411 z hz, Matrix.mulVec_zero, dotProduct_zero]
      · simp only [h_step_47527, Fin.cons_succ, Fin.succ_inj]
        rw [← Matrix.dotProduct_mulVec, ← Matrix.mulVec_mulVec, ← h_step_35973 z hz k, h_step_18648]
        simp only
        rw [Matrix.mulVec_mulVec, (hUW z hz).1, Matrix.one_mulVec, h_step_5917]
    refine ⟨⟨hXC z hz, fun b => ?_, lin_indep_lem_67 h_step_35907⟩, h_step_35907⟩
    refine Fin.cases ?_ (fun j => ?_) b
    · simpa using h_step_1663 z hz
    · simpa using h_step_34827 j
  have h_step_28968 : AuxNs627 B := of_complex_lem_732 fun j => matrix_of_complex_lem_7 hU (complex_lem_114 (f j))
  have h_step_31849 : AuxNs627 L := by
    refine of_complex_lem_732 fun b => ?_
    refine Fin.cases ?_ (fun j => ?_) b
    · simpa [h_step_47527] using matrix_of_complex_lem_4 hR ha
    · have h := matrix_of_complex_lem_4 (matrix_of_complex_lem_5 hW h_step_5899) (complex_lem_114 (E := AuxStruct22 N) (ℓ j.succ))
      simp only [h_step_47527, Fin.cons_succ]
      exact h
  obtain ⟨T1, aux_sym_9572⟩ := mem_of_complex_norm_lem_2 hX
  obtain ⟨aux_sym_1183, aux_sym_10464⟩ := mem_of_complex_norm_lem_2 h_step_28968
  obtain ⟨aux_sym_6445, aux_sym_9278⟩ := mem_of_complex_norm_lem_2 h_step_31849
  refine ⟨max (max T1 aux_sym_1183) aux_sym_6445, fun r hr => ⟨fun z => B (r * z), fun z => L (r * z), ?_, ?_, ?_, ?_⟩⟩
  · intro z hz
    have h_step_28515 : ((r : ℂ) * z) ∈ closedBall (0 : ℂ) 1 := by
      rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr.1]
      have h1 := mem_closedBall_zero_iff.mp hz
      nlinarith [norm_nonneg z, hr.1, hr.2]
    exact h_step_42902 _ h_step_28515
  · exact of_complex_norm_lem_11 (aux_sym_9572 r hr) (le_trans (le_max_left _ _) (le_max_left _ _))
  · exact of_complex_norm_lem_11 (aux_sym_10464 r hr) (le_trans (le_max_right _ _) (le_max_left _ _))
  · exact of_complex_norm_lem_11 (aux_sym_9278 r hr) (le_max_right _ _)

end aux_sym_5167.AuxNs5459
