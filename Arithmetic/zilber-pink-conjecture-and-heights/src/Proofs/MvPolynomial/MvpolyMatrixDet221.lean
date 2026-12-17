import Mathlib
import Proofs.Derivation.DerivationMvpolyMatrix81
import Proofs.MvPolynomial.MvpolyMatrixDetEq76
import Proofs.MvPolynomial.MvpolyMatrixLinearMap13
import Proofs.MvPolynomial.MvpolyPolyMatrix234
import Proofs.Matrix.MatrixDetFinrankEqZero
import Proofs.Matrix.MatrixComplexTendsto4
import Proofs.Matrix.MatrixRingHomComplex5

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_9728
open Matrix MvPolynomial Filter Topology Asymptotics

section h_step_41401
variable {D : AuxStruct54}

theorem of_complex_lem_703 (ch : aux_sym_298.AuxStruct68 D) (aux_sym_1335 : aux_sym_2832.aux_sym_5475.complexDef_17) {f : aux_sym_3583 D.n ℝ → ℂ} (hf : D.aux_sym_8435 f) {y : aux_sym_3583 D.n ℝ} (hy : y ∈ D.X) :
    ContinuousWithinAt f D.X y := by
  have aux_sym_10778 := (aux_sym_298.aux_sym_3719.aux_sym_5811 ch aux_sym_1335 f).1 hf
  refine ((aux_sym_10778 _ (ch.bij.2 y hy).1).continuousAt.comp_continuousWithinAt (ch.aux_sym_5420.2 y hy)).congr (fun z hz => ?_) ?_
  · simp [Function.comp, (ch.bij.2 z hz).2.1]
  · simp [Function.comp, (ch.bij.2 y hy).2.1]

theorem of_complex_lem_715 {f g : aux_sym_3583 D.n ℝ → ℂ} (hf : D.aux_sym_8435 f) (e : ∀ y ∈ D.X, g y = f y) : D.aux_sym_8435 g := by
  obtain ⟨φ, a, b⟩ := hf
  exact ⟨φ, a, fun y hy => (e y hy).trans (b y hy)⟩

theorem of_complex_lem_655 {f c : aux_sym_3583 D.n ℝ → ℂ} {y : aux_sym_3583 D.n ℝ} {j : ℕ} (h : aux_sym_7836.aux_sym_83 D f y j) (hc : ContinuousWithinAt c D.X y) :
    aux_sym_7836.aux_sym_83 D (fun z => c z * f z) y j := by
  unfold aux_sym_7836.aux_sym_83 at *
  exact ((hc.tendsto.isBigO_one ℝ).mul h).congr_right fun _ => one_mul _

theorem sum_of_complex_lem_8 {ι : Type} [Fintype ι] {f : ι → aux_sym_3583 D.n ℝ → ℂ} {y : aux_sym_3583 D.n ℝ} {j : ℕ} (h : ∀ i, aux_sym_7836.aux_sym_83 D (f i) y j) :
    aux_sym_7836.aux_sym_83 D (fun z => ∑ i, f i z) y j := by
  unfold aux_sym_7836.aux_sym_83 at *
  exact (IsBigO.sum fun i _ => h i).congr_left fun _ => Finset.sum_apply _ _ _

theorem iff_of_complex_nhds_lem {f f' : aux_sym_3583 D.n ℝ → ℂ} {y : aux_sym_3583 D.n ℝ} {j : ℕ} (e : f =ᶠ[𝓝[D.X] y] f') :
    aux_sym_7836.aux_sym_83 D f y j ↔ aux_sym_7836.aux_sym_83 D f' y j := by
  unfold aux_sym_7836.aux_sym_83; exact isBigO_congr e EventuallyEq.rfl

theorem iff_of_complex_lem_88 {f f' : aux_sym_3583 D.n ℝ → ℂ} {y : aux_sym_3583 D.n ℝ} {j : ℕ} (e : ∀ z ∈ D.X, f z = f' z) :
    aux_sym_7836.aux_sym_83 D f y j ↔ aux_sym_7836.aux_sym_83 D f' y j :=
  iff_of_complex_nhds_lem (eventually_mem_nhdsWithin.mono fun z hz => e z hz)

theorem of_complex_lem_637 {f : aux_sym_3583 D.n ℝ → ℂ} {y : aux_sym_3583 D.n ℝ} {j : ℕ} (h : aux_sym_7836.aux_sym_83 D f y (j + 1)) : aux_sym_7836.aux_sym_83 D f y j := by
  unfold aux_sym_7836.aux_sym_83 at *
  exact h.trans (((isBigO_refl (fun z => ‖z - y‖ ^ j) _).mul
    (((by fun_prop : Continuous fun z : aux_sym_3583 D.n ℝ => ‖z - y‖).continuousAt.tendsto.isBigO_one ℝ).mono
      nhdsWithin_le_nhds)).congr (fun _ => (pow_succ _ _).symm) fun _ => mul_one _)

theorem eq_zero_of_complex_lem_8 {f : aux_sym_3583 D.n ℝ → ℂ} {y : aux_sym_3583 D.n ℝ} {j : ℕ} (h : aux_sym_7836.aux_sym_83 D f y (j + 1)) (hy : y ∈ D.X) : f y = 0 := by
  unfold aux_sym_7836.aux_sym_83 at h
  exact h.eq_zero_imp.self_of_nhdsWithin hy (by simp)

theorem of_complex_lem_326 {f c : aux_sym_3583 D.n ℝ → ℂ} {y : aux_sym_3583 D.n ℝ} {j : ℕ} (h : aux_sym_7836.aux_sym_83 D (fun z => c z * f z) y j)
    (hc : ContinuousWithinAt c D.X y) (h0 : c y ≠ 0) : aux_sym_7836.aux_sym_83 D f y j := by
  have := of_complex_lem_655 h (hc.inv₀ h0)
  refine (iff_of_complex_nhds_lem ?_).1 this
  exact (hc.eventually_ne h0).mono fun z hz => inv_mul_cancel_left₀ hz _

theorem matrix_det_eq_of_complex_lem_7 {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (v : Fin n → ℂ) (i : Fin n) :
    (A.updateRow i v).det = ∑ l, (adjugate Aᵀ) i l * v l := by
  have : A.updateRow i v = ((Aᵀ).updateCol i v)ᵀ := by rw [← updateRow_transpose, transpose_transpose]
  rw [this, det_transpose, ← cramer_apply, cramer_eq_adjugate_mulVec]
  rfl

theorem det_sum_eq_of_matrix_lem_11 {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (v : Fin n → ℂ) (hA : A.det ≠ 0) (l : Fin n) :
    v l = (A.det)⁻¹ * ∑ i, A i l * (A.updateRow i v).det := by
  have e : Aᵀ *ᵥ (fun i => (A.updateRow i v).det) = A.det • v := by
    have : (fun i => (A.updateRow i v).det) = adjugate Aᵀ *ᵥ v := funext fun i => by rw [matrix_det_eq_of_complex_lem_7]; rfl
    rw [this, mulVec_mulVec, mul_adjugate, det_transpose, smul_mulVec, one_mulVec]
  have := congrFun e l
  simp only [mulVec, dotProduct, transpose_apply, Pi.smul_apply, smul_eq_mul] at this
  rw [this, inv_mul_cancel_left₀ hA]

theorem aux_eq_lem_8612 {M w : ℕ} (r : aux_sym_7723 D M w) (y : D.X) : aux_sym_262 r y = r.1 (y, 1) := by
  simp [aux_sym_262, y.2]

end h_step_41401

theorem aux_lem_24453 (hc : Lie.aux_sym_8163) (ce : Lie.AuxNs2224) (aux_sym_1335 : aux_sym_2832.aux_sym_5475.complexDef_17) (h_step_14792 : finsetISupSumDef) (aux_sym_3283 : auxDef_9132) (h_step_50843 : auxDef_1462) (S : aux_sym_10109) : auxDef_13303 S := by
  intro n
  refine ⟨0, fun D Γ M w Ξ Y s 𝔇 β hh x δ _ h_step_24630 h_step_44293 _ => ?_⟩
  obtain ⟨ch⟩ := aux_sym_298.MvpolyMatrixNs34.ex hc ce aux_sym_1335 D
  obtain ⟨_, _, h_step_18724, h_step_43397⟩ := h_step_24630.aux_sym_5807.1
  have R := h_step_14792 D M w
  have aux_sym_4913 : ∀ r : aux_sym_7723 D M w, aux_sym_262 r ∈ D.aux_sym_4913 := R.2.1
  have aux_sym_9042 : ∀ k r, r ∈ complexDef_360 M w Γ k ↔ aux_sym_2639.complexDef_150 D Γ (w * k) (aux_sym_262 r) ∧ r.1 = hat D k (aux_sym_262 r) := R.2.2.2.2 Γ h_step_43397
  have h_step_32076 : ∀ k r, r ∈ complexDef_360 M w (D.aux_sym_5807 M) k ↔ aux_sym_2639.complexDef_150 D (D.aux_sym_5807 M) (w * k) (aux_sym_262 r) ∧ r.1 = hat D k (aux_sym_262 r) :=
    R.2.2.2.2 (D.aux_sym_5807 M) (h_step_18724.trans h_step_43397)
  have h_step_34819 : ∀ r : aux_sym_7723 D M w, ∀ y ∈ D.X, ContinuousWithinAt (aux_sym_262 r) D.X y := fun r y hy => of_complex_lem_703 ch aux_sym_1335 (aux_sym_4913 r).1 hy
  have aux_sym_3092 : ∀ a b : aux_sym_7723 D M w, aux_sym_262 (a + b) = fun z => aux_sym_262 a z + aux_sym_262 b z := fun a b => funext fun z => by
    unfold aux_sym_262; split_ifs <;> simp
  have aux_sym_1490 : ∀ a b : aux_sym_7723 D M w, aux_sym_262 (a * b) = fun z => aux_sym_262 a z * aux_sym_262 b z := fun a b => funext fun z => by
    unfold aux_sym_262; split_ifs <;> simp
  have aux_sym_10917 : aux_sym_262 (0 : aux_sym_7723 D M w) = fun _ => 0 := funext fun z => by unfold aux_sym_262; split_ifs <;> simp
  have key : ∀ (y : D.X) j (r : aux_sym_7723 D M w), r ∈ aux_sym_4312 y j ↔ aux_sym_7836.aux_sym_83 D (aux_sym_262 r) y j := by
    intro y j
    let I : Ideal (aux_sym_7723 D M w) :=
      { carrier := {r | aux_sym_7836.aux_sym_83 D (aux_sym_262 r) y j}
        zero_mem' := by
          show aux_sym_7836.aux_sym_83 D (aux_sym_262 (0 : aux_sym_7723 D M w)) y j
          rw [aux_sym_10917]; unfold aux_sym_7836.aux_sym_83; exact isBigO_zero _ _
        add_mem' := fun {a b} ha hb => by
          show aux_sym_7836.aux_sym_83 D (aux_sym_262 (a + b)) y j
          rw [aux_sym_3092]; unfold aux_sym_7836.aux_sym_83 at *; exact ha.add hb
        smul_mem' := fun c r hr => by
          show aux_sym_7836.aux_sym_83 D (aux_sym_262 (c * r)) y j
          rw [aux_sym_1490]; exact of_complex_lem_655 hr (h_step_34819 c y y.2) }
    have : (aux_sym_4312 y j : Ideal (aux_sym_7723 D M w)) = I := Ideal.span_eq I
    intro r; rw [this]; rfl
  obtain ⟨hβ, ⟨m, h_step_6425, -⟩, hwr⟩ := h_step_24630.aux_sym_3870
  have h_step_52819 : D.aux_sym_8435 hh := h_step_6425.1.1
  have hs : ∀ i, D.aux_sym_8435 (s · i) := fun i => of_complex_lem_715 (aux_sym_4913 (x i)).1 fun z hz => by
    rw [aux_eq_lem_8612 (x i) ⟨z, hz⟩, (h_step_44293 i).1]; simp [hat]
  let aux_sym_3730 : aux_sym_3583 D.n ℝ → Matrix (Fin (W.aux_decl_190 D + 1)) (Fin (W.aux_decl_190 D + 1)) ℂ := fun z =>
    of fun j => Fin.cons (s z j) fun a => W.aux_decl_266 D (β a) (s · j) z
  have hW : ∀ y ∈ D.X, ContinuousWithinAt aux_sym_3730 D.X y := fun y hy => by
    refine continuousWithinAt_pi.2 fun j => continuousWithinAt_pi.2 fun l => ?_
    refine Fin.cases ?_ (fun a => ?_) l
    · simp only [aux_sym_3730, of_apply, Fin.cons_zero]; exact of_complex_lem_703 ch aux_sym_1335 (hs j) hy
    · simp only [aux_sym_3730, of_apply, Fin.cons_succ]; exact of_complex_lem_703 ch aux_sym_1335 ((aux_sym_3283 D β hβ).1 a _ _ 0 (hs j) (hs j)).1 hy
  refine ⟨⟨fun y t k r hr => ?_, fun y => ?_, fun y j k r hr => ?_⟩, fun r y j => key y j r⟩
  · have e := ((aux_sym_9042 k r).1 hr).2
    show r.1 (y, t) = t ^ k * r.1 (y, 1)
    rw [e]; simp [hat]
  · refine ⟨eq_top_iff.2 fun r _ => (key y 0 r).2 ?_, fun j r hr => ⟨(key y j r).2 (of_complex_lem_637 ((key y (j + 1) r).1 hr)), ?_⟩⟩
    · unfold aux_sym_7836.aux_sym_83; exact ((h_step_34819 r y y.2).tendsto.isBigO_one ℝ).congr_right fun _ => (pow_zero _).symm
    · have := eq_zero_of_complex_lem_8 ((key y (j + 1) r).1 hr) y.2
      rw [aux_eq_lem_8612] at this
      exact this
  · have hrM : r ∈ complexDef_360 M w (D.aux_sym_5807 M) k := (h_step_32076 k r).2
      ⟨⟨((aux_sym_9042 k r).1 hr).1.1, fun γ hγ => ((aux_sym_9042 k r).1 hr).1.2 γ (h_step_18724 hγ)⟩, ((aux_sym_9042 k r).1 hr).2⟩
    have hD : ∀ i, ∀ z ∈ D.X, aux_sym_262 (δ i r) z = hh z * ((aux_sym_3730 z).updateRow i
        (Fin.cons (k * aux_sym_262 r z) fun a => W.aux_decl_266 D (β a) (aux_sym_262 r) z)).det := fun i z hz => (h_step_44293 i).2 k r hrM z hz
    have hg := (aux_sym_4913 r).1
    have aux_sym_9003 := ((h_step_50843 D).1 β (aux_sym_262 r) hβ hg y y.2).2 j
    have hadj : ContinuousWithinAt (fun z => adjugate (aux_sym_3730 z)ᵀ) D.X y :=
      (continuous_id.matrix_transpose.matrix_adjugate).continuousAt.comp_continuousWithinAt (hW y y.2)
    refine ⟨fun hr1 i => ?_, fun hD0 hr0 hδ => ?_⟩
    · rw [key]
      obtain ⟨-, ga⟩ := aux_sym_9003.1 ((key y (j + 1) r).1 hr1)
      rw [iff_of_complex_lem_88 (hD i)]
      refine of_complex_lem_655 ?_ (of_complex_lem_703 ch aux_sym_1335 h_step_52819 y.2)
      rw [iff_of_complex_lem_88 (fun z _ => matrix_det_eq_of_complex_lem_7 (aux_sym_3730 z) _ i)]
      refine sum_of_complex_lem_8 fun l => of_complex_lem_655 ?_
        (((continuous_apply l).comp (continuous_apply i) :
          Continuous fun A : Matrix (Fin (W.aux_decl_190 D + 1)) (Fin (W.aux_decl_190 D + 1)) ℂ => A i l).continuousAt.comp_continuousWithinAt hadj)
      refine Fin.cases ?_ (fun a => ?_) l
      · simp only [Fin.cons_zero]
        exact of_complex_lem_655 (of_complex_lem_637 ((key y (j + 1) r).1 hr1)) continuousWithinAt_const
      · simp only [Fin.cons_succ]; exact ga a
    · have e1 : aux_sym_1812 y 1 (aeval x 𝔇) = eval (s y) 𝔇 := by
        rw [show aux_sym_1812 y 1 (aeval x 𝔇) = ((aux_sym_1812 y 1).comp (aeval x)) 𝔇 from rfl, MvPolynomial.comp_aeval]
        have hx : (fun i => aux_sym_1812 y 1 (x i)) = s y := funext fun i => by
          show (x i).1 (y, 1) = s y i
          rw [(h_step_44293 i).1]; simp [hat]
        rw [hx, MvPolynomial.aeval_def, Algebra.algebraMap_self]; rfl
      rw [e1, hwr y y.2] at hD0
      obtain ⟨aux_sym_8602, hw0⟩ := mul_ne_zero_iff.1 hD0
      have aux_sym_6713 : aux_sym_262 r y = 0 := by rw [aux_eq_lem_8612]; exact hr0
      have h_step_42392 : ∀ i, aux_sym_7836.aux_sym_83 D (fun z => ((aux_sym_3730 z).updateRow i
          (Fin.cons (k * aux_sym_262 r z) fun a => W.aux_decl_266 D (β a) (aux_sym_262 r) z)).det) y j := fun i => by
        have := (key y j _).1 (hδ i)
        rw [iff_of_complex_lem_88 (hD i)] at this
        exact of_complex_lem_326 this (of_complex_lem_703 ch aux_sym_1335 h_step_52819 y.2) aux_sym_8602
      have aux_sym_6395 : ContinuousWithinAt (fun z => (aux_sym_3730 z).det) D.X y :=
        (continuous_id.matrix_det).continuousAt.comp_continuousWithinAt (hW y y.2)
      have h_step_27701 : (aux_sym_3730 y).det ≠ 0 := hw0
      rw [key]
      refine aux_sym_9003.2 ⟨aux_sym_6713, fun a => ?_⟩
      have ev : (fun z => W.aux_decl_266 D (β a) (aux_sym_262 r) z) =ᶠ[𝓝[D.X] (y : aux_sym_3583 D.n ℝ)] fun z => ((aux_sym_3730 z).det)⁻¹ *
          ∑ i, aux_sym_3730 z i a.succ * ((aux_sym_3730 z).updateRow i (Fin.cons (k * aux_sym_262 r z) fun a => W.aux_decl_266 D (β a) (aux_sym_262 r) z)).det :=
        (aux_sym_6395.eventually_ne h_step_27701).mono fun z hz => by
          have := det_sum_eq_of_matrix_lem_11 (aux_sym_3730 z) (Fin.cons (k * aux_sym_262 r z) fun a => W.aux_decl_266 D (β a) (aux_sym_262 r) z) hz a.succ
          simpa using this
      rw [iff_of_complex_nhds_lem ev]
      refine of_complex_lem_655 (sum_of_complex_lem_8 fun i => of_complex_lem_655 (h_step_42392 i) ?_) (aux_sym_6395.inv₀ h_step_27701)
      exact ((continuous_apply a.succ).comp (continuous_apply i) :
        Continuous fun A : Matrix (Fin (W.aux_decl_190 D + 1)) (Fin (W.aux_decl_190 D + 1)) ℂ => A i a.succ).continuousAt.comp_continuousWithinAt (hW y y.2)

theorem aux_lem_29239 (S : aux_sym_10109) : auxDef_13303 S :=
  aux_lem_24453 aux_sym_6671.L.aux_lem_25823 aux_sym_6671.L.aux_lem_31058 aux_sym_2832.aux_sym_5475.Q.aux_sym_1335
    (aux_lem_12336 (aux_sym_6671.L.aux_lem_15211 aux_sym_6671.L.aux_lem_25823 aux_sym_6671.L.aux_lem_31058 aux_sym_6671.L.aux_lem_6194 aux_sym_6671.L.aux_lem_11768)) aux_lem_25642 aux_lem_16644 S

end aux_sym_6671.aux_sym_9728
