import Proofs.General.AuxLemmas649
import Proofs.Measure.MeasureIntegrableIntegralLe4
import Proofs.MvPolynomial.MvpolyMatrixDetEq7
import Proofs.Matrix.MatrixDetSubmoduleEq3
import Proofs.Matrix.MatrixDetFinrankEq

noncomputable section
open MeasureTheory Metric Set Filter Topology Complex Matrix

namespace aux_sym_5167.AuxNs5459.AuxNs376

open aux_sym_5167.AuxNs5459 aux_sym_5167.AuxNs5459.MeasureIntegrableNs44 aux_sym_5167.AuxNs5459.MvpolyMatrixNs16 MatrixDetNs41 MatrixDetNs60

variable {N n : ℕ}

private lemma mvpoly_submodule_mem_lem_5 (C : Pair N n) (y : AuxStruct22 N) (c : AuxStruct22 C.R) :
    aux_decl_119 C.value y c ∈ Submodule.span ℂ (Set.range fun i l => MvPolynomial.eval y (C.value i l)) :=
  (Submodule.mem_span_range_iff_exists_fun ℂ).2 ⟨c, by ext l; simp [aux_decl_119]⟩

private lemma mvpoly_submodule_mem_lem_4 (C : Pair N n) {y : AuxStruct22 N} (hy : y ∈ C.aux_sym_8060) :
    (fun a => MvPolynomial.eval y (C.euler a)) ∈
      Submodule.span ℂ (Set.range fun i l => MvPolynomial.eval y (C.value i l)) := by
  obtain ⟨c, -, hc⟩ := (C.fibre y hy).2.2.2.1
  rw [← hc]
  exact mvpoly_submodule_mem_lem_5 C y c

private lemma mvpoly_eval_ne_zero_lem_13 (C : Pair N n) {y : AuxStruct22 N} (hy : y ∈ C.aux_sym_8060) :
    (fun a => MvPolynomial.eval y (C.euler a)) ≠ 0 := by
  intro h0
  obtain ⟨c, hf, hc⟩ := (C.fibre y hy).2.2.2.1
  have := (C.fibre y hy).2.2.1 c (hc.trans h0)
  exact hy.1 (hf.symm.trans this)

private lemma prod_mem_of_complex_finset_lem_2 {ι : Type} (s : Finset ι) {f : ι → ℂ → ℂ} (hf : ∀ i ∈ s, AuxNs627 (f i)) :
    AuxNs627 (fun z => ∏ i ∈ s, f i z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using complex_lem_114 (1 : ℂ)
  | insert i s hi ih =>
    simp_rw [Finset.prod_insert hi]
    exact of_complex_lem_361 (hf i (Finset.mem_insert_self i s)) (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

private lemma det_of_matrix_complex_lem_8 {m : ℕ} {M : ℂ → Matrix (Fin m) (Fin m) ℂ} (hM : ∀ i j, AuxNs627 fun z => M z i j) :
    AuxNs627 fun z => (M z).det := by
  simp only [Matrix.det_apply']
  exact sum_mem_of_complex_norm_lem _ fun σ _ => of_complex_lem_361 (complex_lem_114 _) (prod_mem_of_complex_finset_lem_2 _ fun i _ => hM _ _)

private lemma mvpoly_finrank_eq_lem (C : Pair N n) {y : AuxStruct22 N} (hy : y ∈ C.aux_sym_8060) :
    Module.finrank ℂ (Submodule.span ℂ (Set.range fun i l => MvPolynomial.eval y (C.value i l))) = n + 1 := by
  have h := (C.fibre y hy).2.1
  rw [Matrix.rank_eq_finrank_span_row] at h
  exact h

private lemma mvpoly_eval_eq_lem_42 (C : Pair N n) (y : AuxStruct22 N) (c : AuxStruct22 C.R) :
    aux_decl_119 C.value y c = ∑ i, c i • fun l => MvPolynomial.eval y (C.value i l) := by
  ext l; simp [aux_decl_119]

private lemma mvpoly_matrix_eq_lem_7 (h_step_25877 : complexDistDef_26) (C : Pair N n) {X : ℂ → AuxStruct22 N} (hX : AuxNs627 X)
    (hXC : ∀ z ∈ closedBall (0 : ℂ) 1, X z ∈ C.aux_sym_8060) :
    ∃ S : ℂ → Fin C.R → Fin C.P → ℂ, AuxNs627 S ∧ ∀ z ∈ closedBall (0 : ℂ) 1,
      ∀ w ∈ Submodule.span ℂ (Set.range fun i l => MvPolynomial.eval (X z) (C.value i l)),
        aux_decl_119 C.value (X z) (Matrix.of (S z) *ᵥ w) = w := by
  classical
  set V : ℂ → Fin C.R → AuxStruct22 C.P := fun z i l => MvPolynomial.eval (X z) (C.value i l) with h_step_49860
  have h_step_28709 : ∀ i l, AuxNs627 fun z => V z i l := fun i l => eval_of_complex_lem_3 hX _
  set aux_sym_2926 : (Fin (n + 1) → Fin C.R) × (Fin (n + 1) → Fin C.P) → ℂ → Fin (n + 1) → AuxStruct22 C.P → ℂ :=
    fun p z a w => (aux_sym_1050 (fun a' => V z (p.1 (a.succAbove a'))) p.2 w).det with aux_sym_7917
  have h_step_3947 : ∀ p a w, AuxNs627 fun z => aux_sym_2926 p z a w := by
    intro p a w
    refine det_of_matrix_complex_lem_8 fun i j => ?_
    refine Fin.cases ?_ (fun i => ?_) i
    · simpa [aux_sym_1050] using complex_lem_114 (w (p.2 j))
    · simpa [aux_sym_1050] using h_step_28709 (p.1 (a.succAbove i)) (p.2 j)
  set m : ℂ → (Fin (n + 1) → Fin C.R) × (Fin (n + 1) → Fin C.P) → ℂ :=
    fun z p => (Matrix.of fun a b => V z (p.1 a) (p.2 b)).det with hm
  have hmt : AuxNs627 m := of_complex_lem_732 fun p => det_of_matrix_complex_lem_8 fun a b => h_step_28709 _ _
  obtain ⟨g, hg, hg1⟩ := h_step_25877 _ m hmt fun z hz h => by
    obtain ⟨p, hp⟩ := matrix_det_ne_zero_of_finrank_lem_2 (V z) (mvpoly_finrank_eq_lem C (hXC z hz))
    exact hp (congrFun h p)
  refine ⟨fun z i k => ∑ p, g z p * ∑ a : Fin (n + 1), (if p.1 a = i then (-1 : ℂ) ^ (a : ℕ) else 0) *
    aux_sym_2926 p z a (Pi.single k 1), ?_, ?_⟩
  · exact of_complex_lem_732 fun i => of_complex_lem_732 fun k => sum_mem_of_complex_norm_lem _ fun p _ => of_complex_lem_361 (of_complex_lem_444 hg p)
      (sum_mem_of_complex_norm_lem _ fun a _ => of_complex_lem_361 (complex_lem_114 _) (h_step_3947 p a _))
  intro z hz w hw
  obtain ⟨s, hs⟩ := submodule_complex_eq_of_finrank_lem _ (mvpoly_finrank_eq_lem C (hXC z hz))
  have key : ∀ p, m z p • w = ∑ a : Fin (n + 1), ((-1) ^ (a : ℕ) * aux_sym_2926 p z a w) • V z (p.1 a) := fun p =>
    sum_lem_174 (fun a => V z (p.1 a)) p.2 s w
      (fun a => hs ▸ Submodule.subset_span ⟨p.1 a, rfl⟩) (hs ▸ hw)
  have aux_sym_8385 : ∀ p a, aux_sym_2926 p z a w = ∑ k, w k * aux_sym_2926 p z a (Pi.single k 1) := fun p a => by
    simp only [aux_sym_7917]
    rw [det_eq_lem_66]
    rfl
  have hS : aux_decl_119 C.value (X z) (Matrix.of (fun i k => ∑ p, g z p * ∑ a : Fin (n + 1),
      (if p.1 a = i then (-1 : ℂ) ^ (a : ℕ) else 0) * aux_sym_2926 p z a (Pi.single k 1)) *ᵥ w) =
      ∑ p, g z p • ∑ a : Fin (n + 1), ((-1) ^ (a : ℕ) * aux_sym_2926 p z a w) • V z (p.1 a) := by
    rw [mvpoly_eval_eq_lem_42]
    ext l
    simp only [aux_sym_8385, Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Finset.sum_mul, Finset.mul_sum, ite_mul, zero_mul, mul_ite, mul_zero]
    conv_lhs => rw [Finset.sum_comm]; arg 2; ext k; rw [Finset.sum_comm]; arg 2; ext p; rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun k _ => ?_
    simp only [h_step_49860]
    ring
  rw [hS]
  simp_rw [← key, smul_smul, ← Finset.sum_smul]
  have := hg1 z hz
  simp only [dotProduct] at this
  rw [this, one_smul]

private lemma lin_indep_lem_67 {m P : ℕ} {F L : Fin m → AuxStruct22 P}
    (h : ∀ a b, L a ⬝ᵥ F b = if a = b then 1 else 0) : LinearIndependent ℂ F := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have := congrArg (fun v => L i ⬝ᵥ v) hg
  simpa [dotProduct_sum, dotProduct_smul, h] using this

private lemma eq_of_matrix_complex_lem_14 {P : ℕ} {A B : Matrix (Fin P) (Fin P) ℂ} (h : ∀ v, A *ᵥ v = B *ᵥ v) : A = B :=
  Matrix.toLin'.injective (LinearMap.ext fun v => by simpa using h v)

private lemma matrix_of_complex_lem_7 {m k : ℕ} {M : ℂ → Fin m → Fin k → ℂ} {v : ℂ → AuxStruct22 k} (hM : AuxNs627 M)
    (aux_sym_6589 : AuxNs627 v) : AuxNs627 (fun z => Matrix.of (M z) *ᵥ v z) := by
  refine of_complex_lem_732 fun i => ?_
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply]
  exact sum_mem_of_complex_norm_lem _ fun l _ => of_complex_lem_361 (of_complex_lem_444 (of_complex_lem_444 hM i) l) (of_complex_lem_444 aux_sym_6589 l)

private lemma matrix_of_complex_lem_4 {m k : ℕ} {M : ℂ → Fin m → Fin k → ℂ} {v : ℂ → AuxStruct22 m} (hM : AuxNs627 M)
    (aux_sym_6589 : AuxNs627 v) : AuxNs627 (fun z => v z ᵥ* Matrix.of (M z)) := by
  refine of_complex_lem_732 fun i => ?_
  simp only [Matrix.vecMul, dotProduct, Matrix.of_apply]
  exact sum_mem_of_complex_norm_lem _ fun l _ => of_complex_lem_361 (of_complex_lem_444 aux_sym_6589 l) (of_complex_lem_444 (of_complex_lem_444 hM l) i)

private lemma matrix_of_complex_lem_5 {P : ℕ} {M M' : ℂ → Fin P → Fin P → ℂ} (hM : AuxNs627 M) (hM' : AuxNs627 M') :
    AuxNs627 (fun z k l => (Matrix.of (M z) * Matrix.of (M' z)) k l) := by
  refine of_complex_lem_732 fun k => of_complex_lem_732 fun l => ?_
  simp only [Matrix.mul_apply, Matrix.of_apply]
  exact sum_mem_of_complex_norm_lem _ fun j _ => of_complex_lem_361 (of_complex_lem_444 (of_complex_lem_444 hM k) j) (of_complex_lem_444 (of_complex_lem_444 hM' j) l)

theorem aux_lem_1035 : auxDef_10270 := by
  intro h_step_25877 h_step_45705 N n C X hX hXC
  set aux_sym_7093 : ℂ → Submodule ℂ (AuxStruct22 C.P) := fun z =>
    Submodule.span ℂ (Set.range fun i l => MvPolynomial.eval (X z) (C.value i l)) with h_step_33335
  obtain ⟨S, hS, h_step_12641⟩ := mvpoly_matrix_eq_lem_7 h_step_25877 C hX hXC
  set e : ℂ → AuxStruct22 C.P := fun z l => MvPolynomial.eval (X z) (C.euler l) with h_step_43349
  have he : AuxNs627 e := of_complex_lem_732 fun l => eval_of_complex_lem_3 hX _
  have h_step_39866 : ∀ z ∈ closedBall (0 : ℂ) 1, e z ∈ aux_sym_7093 z := fun z hz => mvpoly_submodule_mem_lem_4 C (hXC z hz)
  obtain ⟨a, ha, aux_sym_4153⟩ := h_step_25877 (Fin C.P) e he fun z hz => mvpoly_eval_ne_zero_lem_13 C (hXC z hz)
  set R : ℂ → Fin C.P → Fin C.P → ℂ := fun z l k => ∑ i, MvPolynomial.eval (X z) (C.value i l) * S z i k
    with h_step_40938
  have h_step_37551 : ∀ z w, Matrix.of (R z) *ᵥ w = aux_decl_119 C.value (X z) (Matrix.of (S z) *ᵥ w) := by
    intro z w
    ext l
    simp only [h_step_40938, aux_decl_119, Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have h_step_35203 : AuxNs627 R := of_complex_lem_732 fun l => of_complex_lem_732 fun k =>
    sum_mem_of_complex_norm_lem _ fun i _ => of_complex_lem_361 (eval_of_complex_lem_3 hX _) (of_complex_lem_444 (of_complex_lem_444 hS i) k)
  have hRT : ∀ z ∈ closedBall (0 : ℂ) 1, (∀ w, Matrix.of (R z) *ᵥ w ∈ aux_sym_7093 z) ∧
      ∀ w ∈ aux_sym_7093 z, Matrix.of (R z) *ᵥ w = w := fun z hz =>
    ⟨fun w => by rw [h_step_37551]; exact mvpoly_submodule_mem_lem_5 C _ _, fun w hw => by rw [h_step_37551]; exact h_step_12641 z hz w hw⟩
  set P : ℂ → Fin C.P → Fin C.P → ℂ := fun z k l => R z k l - e z k * ∑ j, a z j * R z j l with h_step_45036
  have h_step_22719 : ∀ z w, Matrix.of (P z) *ᵥ w = Matrix.of (R z) *ᵥ w - (a z ⬝ᵥ (Matrix.of (R z) *ᵥ w)) • e z := by
    intro z w
    ext k
    simp only [h_step_45036, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      sub_mul, Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm (f := fun x y => _)]
    congr 1
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have h_step_44540 : ∀ z ∈ closedBall (0 : ℂ) 1, ∀ w, Matrix.of (P z) *ᵥ w ∈ aux_sym_7093 z := fun z hz w => by
    rw [h_step_22719]; exact Submodule.sub_mem _ ((hRT z hz).1 w) (Submodule.smul_mem _ _ (h_step_39866 z hz))
  have h_step_42067 : ∀ z ∈ closedBall (0 : ℂ) 1, ∀ w, a z ⬝ᵥ (Matrix.of (P z) *ᵥ w) = 0 := fun z hz w => by
    rw [h_step_22719, dotProduct_sub, dotProduct_smul, aux_sym_4153 z hz, smul_eq_mul, mul_one, sub_self]
  have hPe : ∀ z ∈ closedBall (0 : ℂ) 1, Matrix.of (P z) *ᵥ e z = 0 := fun z hz => by
    rw [h_step_22719, (hRT z hz).2 _ (h_step_39866 z hz), aux_sym_4153 z hz, one_smul, sub_self]
  have h_step_40482 : ∀ z ∈ closedBall (0 : ℂ) 1, ∀ w,
      Matrix.of (P z) *ᵥ (Matrix.of (P z) *ᵥ w) = Matrix.of (P z) *ᵥ w := fun z hz w => by
    rw [h_step_22719 (z := z) (w := Matrix.of (P z) *ᵥ w), (hRT z hz).2 _ (h_step_44540 z hz w), h_step_42067 z hz w, zero_smul, sub_zero]
  have h_step_5899 : AuxNs627 P := of_complex_lem_732 fun k => of_complex_lem_732 fun l => of_complex_norm_lem_12 (of_complex_lem_444 (of_complex_lem_444 h_step_35203 k) l)
    (of_complex_lem_361 (of_complex_lem_444 he k) (sum_mem_of_complex_norm_lem _ fun j _ => of_complex_lem_361 (of_complex_lem_444 ha j)
      (of_complex_lem_444 (of_complex_lem_444 h_step_35203 j) l)))
  obtain ⟨U, W, hU, hW, hUW⟩ := h_step_45705 C.P P h_step_5899 fun z hz =>
    eq_of_matrix_complex_lem_14 fun w => by rw [← Matrix.mulVec_mulVec, h_step_40482 z hz]
  have h0 : (0 : ℂ) ∈ closedBall (0 : ℂ) 1 := mem_closedBall_self zero_le_one
  obtain ⟨f, h_step_23557, h_step_44254⟩ := lin_indep_complex_eq_zero_of_finrank_lem (aux_sym_7093 0) (mvpoly_finrank_eq_lem C (hXC 0 h0)) (a 0) (e 0)
    (h_step_39866 0 h0) (aux_sym_4153 0 h0)
  obtain ⟨ℓ, hℓ⟩ := eq_of_lin_indep_complex_lem_2 f h_step_23557
  have hPf : ∀ j, Matrix.of (P 0) *ᵥ f j = f j := fun j => by
    rw [h_step_22719, (hRT 0 h0).2 _ (h_step_44254 j).1, (h_step_44254 j).2, zero_smul, sub_zero]
  set B : ℂ → Fin n → AuxStruct22 C.P := fun z j => Matrix.of (U z) *ᵥ f j with h_step_18648
  set L : ℂ → Fin (n + 1) → AuxStruct22 C.P := fun z =>
    Fin.cons (a z ᵥ* Matrix.of (R z)) fun j => ℓ j ᵥ* (Matrix.of (W z) * Matrix.of (P z)) with h_step_47527
  set c : ℂ → Fin n → AuxStruct22 C.R := fun z j => Matrix.of (S z) *ᵥ B z j with h_step_47321
  have h_step_35973 : ∀ z ∈ closedBall (0 : ℂ) 1, ∀ j, B z j = Matrix.of (P z) *ᵥ B z j := fun z hz j => by
    simp only [h_step_18648]
    calc Matrix.of (U z) *ᵥ f j = Matrix.of (U z) *ᵥ (Matrix.of (P 0) *ᵥ f j) := by rw [hPf]
      _ = (Matrix.of (P z) * Matrix.of (U z)) *ᵥ f j := by rw [Matrix.mulVec_mulVec, (hUW z hz).2]
      _ = Matrix.of (P z) *ᵥ (Matrix.of (U z) *ᵥ f j) := by rw [← Matrix.mulVec_mulVec]
  have h_step_41714 : ∀ z ∈ closedBall (0 : ℂ) 1, ∀ j, B z j ∈ aux_sym_7093 z := fun z hz j => by
    rw [h_step_35973 z hz j]; exact h_step_44540 z hz _
  have h_step_16246 : ∀ z ∈ closedBall (0 : ℂ) 1, C.aux_sym_77 (X z) (c z) = Fin.cons (e z) (B z) := by
    intro z hz
    refine funext fun b => Fin.cases ?_ (fun j => ?_) b
    · rfl
    · simp only [Pair.aux_sym_77, Fin.cons_succ, h_step_47321]
      rw [h_step_12641 z hz _ (h_step_41714 z hz j)]
  have h_step_35907 : ∀ z ∈ closedBall (0 : ℂ) 1, ∀ b d,
      L z b ⬝ᵥ C.aux_sym_77 (X z) (c z) d = if b = d then 1 else 0 := by
    intro z hz b d
    rw [h_step_16246 z hz]
    refine Fin.cases ?_ (fun j => ?_) b <;> refine Fin.cases ?_ (fun k => ?_) d
    · simp only [h_step_47527, Fin.cons_zero, ite_true]
      rw [← Matrix.dotProduct_mulVec, (hRT z hz).2 _ (h_step_39866 z hz), aux_sym_4153 z hz]
    · simp only [h_step_47527, Fin.cons_zero, Fin.cons_succ, (Fin.succ_ne_zero k).symm, ite_false]
      rw [← Matrix.dotProduct_mulVec, (hRT z hz).2 _ (h_step_41714 z hz k), h_step_35973 z hz k, h_step_42067 z hz]
    · simp only [h_step_47527, Fin.cons_zero, Fin.cons_succ, Fin.succ_ne_zero j, ite_false]
      rw [← Matrix.dotProduct_mulVec, ← Matrix.mulVec_mulVec, hPe z hz, Matrix.mulVec_zero, dotProduct_zero]
    · simp only [h_step_47527, Fin.cons_succ, Fin.succ_inj]
      rw [← Matrix.dotProduct_mulVec, ← Matrix.mulVec_mulVec, ← h_step_35973 z hz k, h_step_18648]
      simp only
      rw [Matrix.mulVec_mulVec, (hUW z hz).1, Matrix.one_mulVec, hℓ]
  have h_step_28968 : AuxNs627 B := of_complex_lem_732 fun j => matrix_of_complex_lem_7 hU (complex_lem_114 (f j))
  have h_step_8105 : AuxNs627 c := of_complex_lem_732 fun j => matrix_of_complex_lem_7 hS (of_complex_lem_444 h_step_28968 j)
  have h_step_31849 : AuxNs627 L := by
    refine of_complex_lem_732 fun b => ?_
    refine Fin.cases ?_ (fun j => ?_) b
    · simpa [h_step_47527] using matrix_of_complex_lem_4 h_step_35203 ha
    · have h := matrix_of_complex_lem_4 (matrix_of_complex_lem_5 hW h_step_5899) (complex_lem_114 (E := AuxStruct22 C.P) (ℓ j))
      simp only [h_step_47527, Fin.cons_succ]
      exact h
  obtain ⟨T1, aux_sym_9572⟩ := mem_of_complex_norm_lem_2 hX
  obtain ⟨aux_sym_1183, aux_sym_10464⟩ := mem_of_complex_norm_lem_2 h_step_8105
  obtain ⟨aux_sym_6445, aux_sym_9278⟩ := mem_of_complex_norm_lem_2 h_step_31849
  refine ⟨max (max T1 aux_sym_1183) aux_sym_6445, fun r hr => ⟨fun z => c (r * z), fun z => L (r * z), ?_, ?_, ?_, ?_⟩⟩
  · intro z hz
    have h_step_28515 : ((r : ℂ) * z) ∈ closedBall (0 : ℂ) 1 := by
      rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr.1]
      have h1 := mem_closedBall_zero_iff.mp hz
      nlinarith [norm_nonneg z, hr.1, hr.2]
    exact ⟨hXC _ h_step_28515, h_step_35907 _ h_step_28515⟩
  · exact of_complex_norm_lem_11 (aux_sym_9572 r hr) (le_trans (le_max_left _ _) (le_max_left _ _))
  · exact of_complex_norm_lem_11 (aux_sym_10464 r hr) (le_trans (le_max_right _ _) (le_max_left _ _))
  · exact of_complex_norm_lem_11 (aux_sym_9278 r hr) (le_max_right _ _)

end aux_sym_5167.AuxNs5459.AuxNs376
