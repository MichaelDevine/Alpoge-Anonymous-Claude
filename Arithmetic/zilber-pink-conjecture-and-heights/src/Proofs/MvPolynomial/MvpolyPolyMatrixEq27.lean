import Mathlib
import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly38
import Proofs.General.AuxLemmas140
import Proofs.General.AuxLemmas193
import Proofs.Matrix.MatrixDetSubmodule5
import Proofs.General.AuxLemmas466
import Proofs.Matrix.MatrixComplexAnalytic5
import Proofs.Weierstrass.WeierstrassMatrixSubmoduleNeZero
import Proofs.IntermediateField.IntermediateFieldPolyFinrank2
import Proofs.Convex.ConvexIntermediateFieldPoly
import Proofs.Matrix.MatrixComplexDerivNeZero
import Proofs.MvPolynomial.MvpolyPolyIdeal3
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_2662.Z.MvpolyPolyNs92

open MvPolynomial

noncomputable section

theorem eq_of_complex_lem_566 {z : ℂ} (h : 0 < z.im) : aux_sym_2662.aux_sym_5590 z = aux_sym_1422.aux_sym_5590 z := by
  rw [aux_sym_2662.aux_sym_5590, dif_pos h, aux_sym_1422.J.MatrixDetNs27.eq_of_complex_lem_868 (show z ∈ aux_sym_1422.AuxNs14 from h)]

theorem mem_of_complex_lem_67 (h_step_13057 : aux_sym_2662.Z.aux_sym_9337) {z : aux_sym_2662.Z.auxDef_1609 → ℂ} (h_step_19002 : z ∈ aux_sym_2662.Z.aux_sym_10665)
    (hnc : ∃ s s' : aux_sym_2662.Z.auxDef_1609, z s ≠ z s') {C : Set ℂ} (hC : C.Countable) :
    {s : aux_sym_2662.Z.auxDef_1609 | z s ∈ C}.Countable := by
  have e : {s : aux_sym_2662.Z.auxDef_1609 | z s ∈ C} =
      ⋃ c ∈ C, {s : aux_sym_2662.Z.auxDef_1609 | (z - algebraMap ℂ (aux_sym_2662.Z.auxDef_1609 → ℂ) c) s = 0} := by
    ext s; simp [sub_eq_zero]
  rw [e]
  refine hC.biUnion fun c _ => h_step_13057 _ ?_ ?_
  · exact aux_sym_2662.Z.aux_sym_10665.sub_mem h_step_19002 (aux_sym_2662.Z.aux_sym_10665.algebraMap_mem c)
  · intro h0
    obtain ⟨s, s', hss⟩ := hnc
    apply hss
    have h1 := congrFun h0 s
    have h2 := congrFun h0 s'
    simp [sub_eq_zero] at h1 h2
    rw [h1, h2]

theorem complex_eq_lem_243 (a : ℂ) : {u : ℂ | u ∈ aux_sym_1422.AuxNs14 ∧ aux_sym_1422.aux_sym_5590 u = a}.Countable := by
  have := aux_sym_1422.C.AuxNs4196.matrix_lem_125
  rcases Set.eq_empty_or_nonempty {u : ℂ | u ∈ aux_sym_1422.AuxNs14 ∧ aux_sym_1422.aux_sym_5590 u = a} with h | ⟨u0, hu0, h_step_6138⟩
  · rw [h]; exact Set.countable_empty
  · refine (Set.countable_range (fun γ : Matrix.SpecialLinearGroup (Fin 2) ℤ =>
      ((γ • (⟨u0, hu0⟩ : UpperHalfPlane) : UpperHalfPlane) : ℂ))).mono ?_
    rintro u ⟨hu, h_step_47659⟩
    obtain ⟨γ, hγ⟩ := aux_sym_1422.J.aux_lem_28575 ⟨u0, hu0⟩ ⟨u, hu⟩
      (by rw [← aux_sym_1422.J.MatrixDetNs27.eq_of_complex_lem_868 hu0, ← aux_sym_1422.J.MatrixDetNs27.eq_of_complex_lem_868 hu, h_step_6138, h_step_47659])
    exact ⟨γ, (congrArg (fun τ : UpperHalfPlane => (τ : ℂ)) hγ).symm⟩

theorem mem_of_complex_lem_24 (h_step_13057 : aux_sym_2662.Z.aux_sym_9337) {z : aux_sym_2662.Z.auxDef_1609 → ℂ} (h_step_19002 : z ∈ aux_sym_2662.Z.aux_sym_10665)
    (hz : ∀ s, 0 < (z s).im) (hnc : ∃ s s' : aux_sym_2662.Z.auxDef_1609, z s ≠ z s') {B : Set ℂ}
    (hB : B.Countable) : {s : aux_sym_2662.Z.auxDef_1609 | aux_sym_1422.aux_sym_5590 (z s) ∈ B}.Countable := by
  refine (mem_of_complex_lem_67 h_step_13057 h_step_19002 hnc (hB.biUnion fun a _ => complex_eq_lem_243 a)).mono ?_
  intro s hs
  simp only [Set.mem_setOf_eq, Set.mem_iUnion]
  exact ⟨_, hs, hz s, rfl⟩

theorem aux_lem_12637 : ¬ (Set.univ : Set aux_sym_2662.Z.auxDef_1609).Countable := by
  intro h
  have h1 : Countable aux_sym_2662.Z.auxDef_1609 := Set.countable_univ_iff.mp h
  have h2 := Cardinal.mk_Ioo_real (show (0 : ℝ) < 1 by norm_num)
  have h3 : Cardinal.mk aux_sym_2662.Z.auxDef_1609 ≤ Cardinal.aleph0 := Cardinal.mk_le_aleph0
  rw [h2] at h3
  exact absurd h3 (not_le.mpr Cardinal.aleph0_lt_continuum)

theorem aux_sym_10126 {α ι : Type} {A : Set α} (hA : ¬ A.Countable) {I : Set ι} (hI : I.Countable)
    (B : ι → Set α) (hsub : A ⊆ ⋃ i ∈ I, B i) : ∃ i ∈ I, ¬ (B i).Countable := by
  by_contra h
  push Not at h
  exact hA ((hI.biUnion h).mono hsub)

theorem mvpoly_complex_lem_29 {n : ℕ} (P : MvPolynomial (Fin n) ℂ) {f : ℂ → Fin n → ℂ} {u : ℂ}
    (hf : ∀ k, DifferentiableAt ℂ (fun v => f v k) u) :
    DifferentiableAt ℂ (fun v => MvPolynomial.eval (f v) P) u := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p k hp => simp only [map_mul, MvPolynomial.eval_X]; exact hp.mul (hf k)

theorem aux_lem_25862 : aux_sym_1422.AuxNs14.Infinite := by
  refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ => ((n : ℂ) + 1) * Complex.I) ?_ ?_
  · intro a b h
    have h' := congrArg Complex.im h
    simp at h'
    exact_mod_cast h'
  · intro n
    show 0 < (((n : ℂ) + 1) * Complex.I).im
    simp
    positivity

end

end aux_sym_2662.Z.MvpolyPolyNs92

namespace aux_sym_2662.Z.MvpolyPolyNs92

open MvPolynomial

noncomputable section

theorem mvpoly_aeval_eq_of_complex_lem_5 {n : ℕ} (x : Fin n → ℂ) (F : MvPolynomial (Fin n) ℂ) :
    MvPolynomial.aeval x F = MvPolynomial.eval x F := by
  rw [MvPolynomial.aeval_def, Algebra.algebraMap_self]
  rfl

theorem mvpoly_ideal_le_lem_3 (f : MvPolynomial (Fin 2) ℂ) (hf : f ≠ 0) :
    ringKrullDim (MvPolynomial (Fin 2) ℂ ⧸ Ideal.span {f}) ≤ 1 := by
  have h1 := ringKrullDim_quotient_succ_le_of_nonZeroDivisor (mem_nonZeroDivisors_of_ne_zero hf)
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field] at h1
  simp only [Nat.card_eq_fintype_card, ENat.card_eq_coe_fintype_card, Fintype.card_fin, Nat.cast_ofNat,
    zero_add] at h1
  generalize ringKrullDim (MvPolynomial (Fin 2) ℂ ⧸ Ideal.span {f}) = d at h1 ⊢
  induction d using WithBot.recBotCoe with
  | bot => exact bot_le
  | coe e =>
    induction e using ENat.recTopCoe with
    | top =>
      exfalso
      have h5 : (((⊤ : ℕ∞) + 1 : ℕ∞) : WithBot ℕ∞) ≤ ((2 : ℕ∞) : WithBot ℕ∞) := h1
      have aux_sym_10106 := WithBot.coe_le_coe.mp h5
      simp at aux_sym_10106
    | coe n =>
      have h5 : (((n : ℕ∞) + 1 : ℕ∞) : WithBot ℕ∞) ≤ ((2 : ℕ∞) : WithBot ℕ∞) := h1
      have aux_sym_10106 := WithBot.coe_le_coe.mp h5
      have h3 : n + 1 ≤ 2 := by exact_mod_cast aux_sym_10106
      have h4 : n ≤ 1 := by omega
      show (((n : ℕ∞)) : WithBot ℕ∞) ≤ ((1 : ℕ∞) : WithBot ℕ∞)
      exact WithBot.coe_le_coe.mpr (by exact_mod_cast h4)

theorem aux_lem_18753 (f : MvPolynomial (Fin 2) ℂ) (hf : Prime f) :
    ∃ C : aux_sym_1422.AuxStruct209 2, (∀ x, x ∈ C.V ↔ MvPolynomial.eval x f = 0) ∧
      ∀ k : Fin 2, k ∈ C.S ↔ ∀ a : ℂ, MvPolynomial.X k - MvPolynomial.C a ∉ Ideal.span {f} := by
  have hp : (Ideal.span {f}).IsPrime := (Ideal.span_singleton_prime hf.ne_zero).mpr hf
  obtain ⟨C, hV, hS, -⟩ := aux_sym_1422.E.aux_lem_17788 ℂ 2 (Ideal.span {f}) hp (mvpoly_ideal_le_lem_3 f hf.ne_zero)
  refine ⟨C, fun x => ?_, hS⟩
  rw [aux_sym_1422.AuxStruct209.V] at *
  rw [hV]
  constructor
  · intro hx
    have := hx f (Ideal.subset_span rfl)
    rwa [mvpoly_aeval_eq_of_complex_lem_5] at this
  · intro hx F hF
    obtain ⟨g, rfl⟩ := Ideal.mem_span_singleton'.mp hF
    rw [mvpoly_aeval_eq_of_complex_lem_5, map_mul, hx, mul_zero]

theorem aux_lem_6728 (G : MvPolynomial (Fin 2) ℂ) (hG : G ≠ 0) (v : aux_sym_2662.Z.auxDef_1609 → Fin 2 → ℂ)
    (h_step_7652 : ∀ s, MvPolynomial.eval (v s) G = 0) :
    ∃ f : MvPolynomial (Fin 2) ℂ, Prime f ∧ ¬ {s | MvPolynomial.eval (v s) f = 0}.Countable := by
  classical
  obtain ⟨fs, aux_sym_6822, u, hu⟩ := UniqueFactorizationMonoid.exists_prime_factors G hG
  have hsub : (Set.univ : Set aux_sym_2662.Z.auxDef_1609) ⊆ ⋃ f ∈ (fs.toFinset :
      Set (MvPolynomial (Fin 2) ℂ)), {s | MvPolynomial.eval (v s) f = 0} := by
    intro s _
    have h0 : MvPolynomial.eval (v s) (fs.prod * ↑u) = 0 := by
      rw [hu]; exact h_step_7652 s
    rw [map_mul, map_multiset_prod] at h0
    have hu0 : MvPolynomial.eval (v s) (↑u : MvPolynomial (Fin 2) ℂ) ≠ 0 :=
      (u.isUnit.map (MvPolynomial.eval (v s))).ne_zero
    have h1 := (mul_eq_zero.mp h0).resolve_right hu0
    obtain ⟨a, ha, ha0⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp h1)
    simp only [Set.mem_iUnion]
    exact ⟨a, by simpa using ha, ha0⟩
  obtain ⟨f, hf, hfc⟩ := aux_sym_10126 aux_lem_12637 (Finset.countable_toSet _) _ hsub
  exact ⟨f, aux_sym_6822 f (by simpa using hf), hfc⟩

def aux_sym_6048 (γ : Fin 2 → Matrix.SpecialLinearGroup (Fin 2) ℤ) (k : Fin 2) : MvPolynomial (Fin 2) ℂ :=
  MvPolynomial.C ((γ k 0 0 : ℤ) : ℂ) * MvPolynomial.X k + MvPolynomial.C ((γ k 0 1 : ℤ) : ℂ)

def mvpoly_aux (γ : Fin 2 → Matrix.SpecialLinearGroup (Fin 2) ℤ) (k : Fin 2) : MvPolynomial (Fin 2) ℂ :=
  MvPolynomial.C ((γ k 1 0 : ℤ) : ℂ) * MvPolynomial.X k + MvPolynomial.C ((γ k 1 1 : ℤ) : ℂ)

def mvpolyMatrixComplexDef_33 (γ : Fin 2 → Matrix.SpecialLinearGroup (Fin 2) ℤ) (H : MvPolynomial (Fin 2) ℂ) :
    MvPolynomial (Fin 2) ℂ :=
  ∑ m ∈ H.support, MvPolynomial.C (H.coeff m) *
    ∏ k, (aux_sym_6048 γ k ^ m k * mvpoly_aux γ k ^ (H.degreeOf k - m k))

theorem mvpoly_complex_of_matrix_lem_4 (γ : Fin 2 → Matrix.SpecialLinearGroup (Fin 2) ℤ) (H : MvPolynomial (Fin 2) ℂ)
    (v : Fin 2 → ℂ) (aux_sym_6589 : ∀ k, v k ∈ aux_sym_1422.AuxNs14) :
    MvPolynomial.eval v (mvpolyMatrixComplexDef_33 γ H) =
      (∏ k, (((γ k 1 0 : ℤ) : ℂ) * v k + ((γ k 1 1 : ℤ) : ℂ)) ^ H.degreeOf k) *
        MvPolynomial.eval (aux_sym_1422.aux_sym_47 γ v) H := by
  rw [MvPolynomial.eval_eq' (aux_sym_1422.aux_sym_47 γ v) H, Finset.mul_sum]
  simp only [mvpolyMatrixComplexDef_33, aux_sym_6048, mvpoly_aux, map_sum, map_mul, map_prod, map_pow, map_add, MvPolynomial.eval_C,
    MvPolynomial.eval_X]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [mul_left_comm, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun k _ => ?_
  have hle : m k ≤ H.degreeOf k := MvPolynomial.monomial_le_degreeOf k hm
  have hd := aux_sym_1422.I.AuxNs3720.aux_sym_3930 (γ k) (aux_sym_6589 k)
  have hd' : v k * ((γ k 1 0 : ℤ) : ℂ) + ((γ k 1 1 : ℤ) : ℂ) ≠ 0 := by rwa [mul_comm] at hd
  simp only [aux_sym_1422.aux_sym_47, aux_sym_1422.aux_sym_1354]
  rw [div_pow]
  conv_rhs => rw [← Nat.sub_add_cancel hle, pow_add]
  field_simp

theorem eq_of_matrix_complex_lem_148 (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) {t : ℂ} (ht : t ∈ aux_sym_1422.AuxNs14) :
    aux_sym_1422.aux_sym_1354 γ (aux_sym_1422.aux_sym_1354 γ⁻¹ t) = t := by
  have h1 := aux_sym_1422.I.complex_eq_lem_405 γ⁻¹ ⟨t, ht⟩
  have h2 := aux_sym_1422.I.complex_eq_lem_405 γ (γ⁻¹ • (⟨t, ht⟩ : UpperHalfPlane))
  rw [h1, h2, smul_inv_smul]

theorem ne_zero_of_mvpoly_matrix_lem_6 (γ : Fin 2 → Matrix.SpecialLinearGroup (Fin 2) ℤ) (H : MvPolynomial (Fin 2) ℂ)
    (hH : H ≠ 0) : mvpolyMatrixComplexDef_33 γ H ≠ 0 := by
  intro hQ
  apply hH
  refine MvPolynomial.funext_set (fun _ => aux_sym_1422.AuxNs14) (fun _ => aux_lem_25862) fun t ht => ?_
  have ht' : ∀ k, t k ∈ aux_sym_1422.AuxNs14 := fun k => ht k (Set.mem_univ k)
  let v : Fin 2 → ℂ := fun k => aux_sym_1422.aux_sym_1354 (γ k)⁻¹ (t k)
  have aux_sym_6589 : ∀ k, v k ∈ aux_sym_1422.AuxNs14 := fun k => aux_sym_1422.I.AuxNs3720.mem_of_complex_lem_6 _ (ht' k)
  have hact : aux_sym_1422.aux_sym_47 γ v = t := funext fun k => eq_of_matrix_complex_lem_148 (γ k) (ht' k)
  have e := mvpoly_complex_of_matrix_lem_4 γ H v aux_sym_6589
  rw [hQ, map_zero, hact] at e
  have aux_sym_8200 : (∏ k, (((γ k 1 0 : ℤ) : ℂ) * v k + ((γ k 1 1 : ℤ) : ℂ)) ^ H.degreeOf k) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k _ => pow_ne_zero _ (aux_sym_1422.I.AuxNs3720.aux_sym_3930 (γ k) (aux_sym_6589 k))
  rw [map_zero]
  exact ((mul_eq_zero.mp e.symm).resolve_left aux_sym_8200)

end

end aux_sym_2662.Z.MvpolyPolyNs92

namespace aux_sym_2662.Z.MvpolyPolyNs92

open MvPolynomial

noncomputable section

abbrev AuxNs358 : Type := Matrix (Fin 2) (Fin 2) ℤ

theorem aux_lem_3893 : IsOpen aux_sym_1422.AuxNs14 := isOpen_lt continuous_const Complex.continuous_im

theorem matrix_eq_of_complex_lem_13 {a b : ℂ} (ha : a ∈ aux_sym_1422.AuxNs14) (hb : b ∈ aux_sym_1422.AuxNs14) (h : aux_sym_1422.aux_sym_5590 a = aux_sym_1422.aux_sym_5590 b) :
    ∃ g : Matrix.SpecialLinearGroup (Fin 2) ℤ, a = aux_sym_1422.aux_sym_1354 g b := by
  obtain ⟨γ, hγ⟩ := aux_sym_1422.J.aux_lem_28575 ⟨b, hb⟩ ⟨a, ha⟩
    (by rw [← aux_sym_1422.J.MatrixDetNs27.eq_of_complex_lem_868 hb, ← aux_sym_1422.J.MatrixDetNs27.eq_of_complex_lem_868 ha, h])
  refine ⟨γ, ?_⟩
  rw [aux_sym_1422.I.complex_eq_lem_405 γ ⟨b, hb⟩, ← hγ]

theorem of_matrix_complex_lem_39 (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) {a : ℂ} (ha : a ∈ aux_sym_1422.AuxNs14) :
    aux_sym_1422.matrixDetComplexDef_46 (γ : AuxNs358) a (aux_sym_1422.aux_sym_1354 γ a) := by
  have := aux_sym_1422.J.MatrixDetNs27.complex_lem_66 γ ⟨a, ha⟩
  rwa [← aux_sym_1422.I.complex_eq_lem_405] at this

theorem mvpoly_ideal_of_complex_lem (h_step_13057 : aux_sym_2662.Z.aux_sym_9337) {z w : aux_sym_2662.Z.auxDef_1609 → ℂ} (h_step_19002 : z ∈ aux_sym_2662.Z.aux_sym_10665)
    (h_step_3140 : w ∈ aux_sym_2662.Z.aux_sym_10665) (hz : ∀ s, 0 < (z s).im) (hw : ∀ s, 0 < (w s).im)
    (h_step_2248 : ∃ s s' : aux_sym_2662.Z.auxDef_1609, z s ≠ z s') (h_step_42619 : ∃ s s' : aux_sym_2662.Z.auxDef_1609, w s ≠ w s')
    (f : MvPolynomial (Fin 2) ℂ)
    (hA : ¬ {s | MvPolynomial.eval ![aux_sym_1422.aux_sym_5590 (z s), aux_sym_1422.aux_sym_5590 (w s)] f = 0}.Countable) (k : Fin 2)
    (a : ℂ) : MvPolynomial.X k - MvPolynomial.C a ∉ Ideal.span {f} := by
  intro hmem
  obtain ⟨g, hg⟩ := Ideal.mem_span_singleton'.mp hmem
  apply hA
  have key : ∀ s, MvPolynomial.eval ![aux_sym_1422.aux_sym_5590 (z s), aux_sym_1422.aux_sym_5590 (w s)] f = 0 →
      ![aux_sym_1422.aux_sym_5590 (z s), aux_sym_1422.aux_sym_5590 (w s)] k = a := by
    intro s hs
    have e : MvPolynomial.eval ![aux_sym_1422.aux_sym_5590 (z s), aux_sym_1422.aux_sym_5590 (w s)] (MvPolynomial.X k - MvPolynomial.C a) = 0 := by
      rw [← hg, map_mul, hs, mul_zero]
    simpa [sub_eq_zero] using e
  fin_cases k
  · refine (mem_of_complex_lem_24 h_step_13057 h_step_19002 hz h_step_2248 (Set.countable_singleton a)).mono ?_
    intro s hs
    simpa using key s hs
  · refine (mem_of_complex_lem_24 h_step_13057 h_step_3140 hw h_step_42619 (Set.countable_singleton a)).mono ?_
    intro s hs
    simpa using key s hs

theorem matrix_eq_of_mvpoly_complex_lem (h_step_13057 : aux_sym_2662.Z.aux_sym_9337) {z w : aux_sym_2662.Z.auxDef_1609 → ℂ} (h_step_19002 : z ∈ aux_sym_2662.Z.aux_sym_10665)
    (hz : ∀ s, 0 < (z s).im) (hw : ∀ s, 0 < (w s).im)
    (h_step_2248 : ∃ s s' : aux_sym_2662.Z.auxDef_1609, z s ≠ z s') (f : MvPolynomial (Fin 2) ℂ) (C : aux_sym_1422.AuxStruct209 2)
    (hS : C.S.Nonempty) (hV : ∀ x, x ∈ C.V ↔ MvPolynomial.eval x f = 0)
    (hA : ¬ {s | MvPolynomial.eval ![aux_sym_1422.aux_sym_5590 (z s), aux_sym_1422.aux_sym_5590 (w s)] f = 0}.Countable) :
    ∃ β : aux_sym_1422.AuxStruct203 2, aux_sym_1422.Over β C ∧ ∃ γ : Fin 2 → Matrix.SpecialLinearGroup (Fin 2) ℤ,
      ¬ {s | ∃ u ∈ aux_sym_1422.R, ![z s, w s] = aux_sym_1422.aux_sym_47 γ (β.β u)}.Countable := by
  obtain ⟨𝓑, h_step_53028, h_step_33561, aux_sym_1489, hV0, hcov⟩ := aux_sym_1422.P.aux_lem_14221 2 C hS
  have := aux_sym_1422.C.AuxNs4196.matrix_lem_125
  set A := {s | MvPolynomial.eval ![aux_sym_1422.aux_sym_5590 (z s), aux_sym_1422.aux_sym_5590 (w s)] f = 0} with h_step_53407
  set aux_sym_9380 := {s : aux_sym_2662.Z.auxDef_1609 | aux_sym_1422.aux_sym_5590 (z s) ∈ (fun p : Fin 2 → ℂ => p 0) '' aux_sym_1489} with h_step_48517
  have h_step_54407 : aux_sym_9380.Countable := mem_of_complex_lem_24 h_step_13057 h_step_19002 hz h_step_2248 ((hV0.image _).countable)
  have hA' : ¬ (A \ aux_sym_9380).Countable := by
    intro h
    refine hA ((h.union h_step_54407).mono fun s hs => ?_)
    by_cases hb : s ∈ aux_sym_9380
    · exact Or.inr hb
    · exact Or.inl ⟨hs, hb⟩
  have hI : (𝓑 ×ˢ (Set.univ : Set (Fin 2 → Matrix.SpecialLinearGroup (Fin 2) ℤ))).Countable :=
    h_step_53028.countable.prod Set.countable_univ
  have hsub : A \ aux_sym_9380 ⊆ ⋃ p ∈ 𝓑 ×ˢ (Set.univ : Set (Fin 2 → Matrix.SpecialLinearGroup (Fin 2) ℤ)),
      {s | ∃ u ∈ aux_sym_1422.R, ![z s, w s] = aux_sym_1422.aux_sym_47 p.2 (p.1.β u)} := by
    rintro s ⟨hsA, hsB⟩
    have hmem : ![aux_sym_1422.aux_sym_5590 (z s), aux_sym_1422.aux_sym_5590 (w s)] ∈ C.V := (hV _).mpr hsA
    rcases hcov hmem with h0 | h1
    · exact absurd ⟨_, h0, rfl⟩ hsB
    · simp only [Set.mem_iUnion] at h1
      obtain ⟨β, hβ, y, ⟨u, hu, rfl⟩, huv⟩ := h1
      have h_step_45611 : ∀ k : Fin 2, ![z s, w s] k ∈ aux_sym_1422.AuxNs14 := by
        intro k; fin_cases k
        · exact hz s
        · exact hw s
      have hk : ∀ k : Fin 2, ∃ g : Matrix.SpecialLinearGroup (Fin 2) ℤ,
          ![z s, w s] k = aux_sym_1422.aux_sym_1354 g (β.β u k) := by
        intro k
        have e := congrFun huv k
        apply matrix_eq_of_complex_lem_13 (h_step_45611 k) (aux_sym_1422.P.AuxNs1651.mem_of_complex_lem_175 β (aux_sym_1422.aux_subset_lem_185 hu) k)
        fin_cases k
        · simpa [aux_sym_1422.aux_sym_3524] using e.symm
        · simpa [aux_sym_1422.aux_sym_3524] using e.symm
      choose g hg using hk
      simp only [Set.mem_iUnion]
      exact ⟨(β, g), ⟨hβ, Set.mem_univ _⟩, u, hu, funext fun k => hg k⟩
  obtain ⟨⟨β, γ⟩, ⟨hβ, -⟩, hc⟩ := aux_sym_10126 hA' hI _ hsub
  exact ⟨β, h_step_33561 β hβ, γ, hc⟩

theorem eq_of_matrix_complex_lem_112 (h_step_13057 : aux_sym_2662.Z.aux_sym_9337) {z w : aux_sym_2662.Z.auxDef_1609 → ℂ} (h_step_19002 : z ∈ aux_sym_2662.Z.aux_sym_10665)
    (h_step_2248 : ∃ s s' : aux_sym_2662.Z.auxDef_1609, z s ≠ z s') (β : aux_sym_1422.AuxStruct203 2)
    (γ : Fin 2 → Matrix.SpecialLinearGroup (Fin 2) ℤ)
    (hA' : ¬ {s | ∃ u ∈ aux_sym_1422.R, ![z s, w s] = aux_sym_1422.aux_sym_47 γ (β.β u)}.Countable) :
    ¬ {u | u ∈ aux_sym_1422.R ∧ ∃ s : aux_sym_2662.Z.auxDef_1609, ![z s, w s] = aux_sym_1422.aux_sym_47 γ (β.β u)}.Countable := by
  intro hU
  apply hA'
  refine (hU.biUnion fun u _ => mem_of_complex_lem_67 h_step_13057 h_step_19002 h_step_2248
    (Set.countable_singleton (aux_sym_1422.aux_sym_1354 (γ 0) (β.β u 0)))).mono ?_
  rintro s ⟨u, hu, he⟩
  simp only [Set.mem_iUnion]
  refine ⟨u, ⟨hu, s, he⟩, ?_⟩
  have := congrFun he 0
  simpa [aux_sym_1422.aux_sym_47] using this

theorem of_complex_lem_35 (β : aux_sym_1422.AuxStruct203 2) (γ : Fin 2 → Matrix.SpecialLinearGroup (Fin 2) ℤ)
    (H : MvPolynomial (Fin 2) ℂ) (hH : H ≠ 0) (U : Set ℂ) (hU : ¬ U.Countable)
    (h_step_23503 : U ⊆ aux_sym_1422.R) (h_step_28804 : ∀ u ∈ U, MvPolynomial.eval (aux_sym_1422.aux_sym_47 γ (β.β u)) H = 0) :
    ¬ aux_sym_1422.Indep β Finset.univ := by
  intro hI
  let e : Fin 2 → (Finset.univ : Finset (Fin 2)) := fun k => ⟨k, Finset.mem_univ k⟩
  have he : Function.Injective e := fun a b h => congrArg Subtype.val h
  have hz : ∀ u ∈ aux_sym_1422.AuxNs14, MvPolynomial.eval (β.β u) (mvpolyMatrixComplexDef_33 γ H) = 0 := by
    refine aux_sym_1422.I.AuxNs3720.eq_zero_of_complex_deriv_lem_2 ?_ (h_step_23503.trans aux_sym_1422.aux_subset_lem_185) hU ?_
    · intro u hu
      exact (mvpoly_complex_lem_29 _ fun k => aux_sym_1422.I.AuxNs3720.complex_deriv_lem_24 β hu k).differentiableWithinAt
    · intro u hu
      rw [mvpoly_complex_of_matrix_lem_4 γ H _ (fun k => aux_sym_1422.P.AuxNs1651.mem_of_complex_lem_175 β (aux_sym_1422.aux_subset_lem_185 (h_step_23503 hu)) k),
        h_step_28804 u hu, mul_zero]
  have h0 := hI (MvPolynomial.rename e (mvpolyMatrixComplexDef_33 γ H)) (fun u hu => by
    rw [MvPolynomial.eval_rename]; exact hz u hu)
  exact ne_zero_of_mvpoly_matrix_lem_6 γ H hH ((MvPolynomial.rename_injective e he) (h0.trans (map_zero _).symm))

def auxDef_12936 (g : AuxNs358) : AuxNs358 := !![g 1 1, -g 0 1; -g 1 0, g 0 0]

theorem of_complex_lem_113 {g : AuxNs358} {a b : ℂ} (h : aux_sym_1422.matrixDetComplexDef_46 g a b) : aux_sym_1422.matrixDetComplexDef_46 (auxDef_12936 g) b a := by
  have hd : (auxDef_12936 g).det = g.det := by
    simp [auxDef_12936, Matrix.det_fin_two] <;> ring
  refine ⟨hd ▸ h.1, ?_⟩
  have h2 := h.2
  simp only [auxDef_12936, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.head_fin_const]
  push_cast
  linear_combination (-1 : ℂ) * h2

theorem mem_of_finset_lem_46 (C : aux_sym_1422.AuxStruct209 2) (hS : ∀ k, k ∈ C.S) (β : aux_sym_1422.AuxStruct203 2) (hβ : aux_sym_1422.Over β C)
    (hni : ¬ aux_sym_1422.Indep β Finset.univ) :
    ∃ g : AuxNs358, ∀ u ∈ aux_sym_1422.AuxNs14, aux_sym_1422.matrixDetComplexDef_46 g (β.β u 0) (β.β u 1) := by
  rcases aux_sym_1422.I.aux_sym_3500 2 C β Finset.univ hβ Finset.univ_nonempty (fun k _ => hS k) with
    h | ⟨i, -, k, -, hik, g, hg⟩
  · exact absurd h hni
  · fin_cases i <;> fin_cases k
    · exact absurd rfl hik
    · exact ⟨auxDef_12936 g, fun u hu => of_complex_lem_113 (hg u hu)⟩
    · exact ⟨g, hg⟩
    · exact absurd rfl hik

theorem matrix_of_complex_lem_6 (β : aux_sym_1422.AuxStruct203 2) (γ : Fin 2 → Matrix.SpecialLinearGroup (Fin 2) ℤ) (g : AuxNs358)
    (hg : ∀ u ∈ aux_sym_1422.AuxNs14, aux_sym_1422.matrixDetComplexDef_46 g (β.β u 0) (β.β u 1)) {a b u : ℂ} (hu : u ∈ aux_sym_1422.R)
    (he : ![a, b] = aux_sym_1422.aux_sym_47 γ (β.β u)) :
    aux_sym_1422.matrixDetComplexDef_46 ((γ 1 : AuxNs358) * (g * (((γ 0)⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ) : AuxNs358))) a b := by
  have hu' := aux_sym_1422.aux_subset_lem_185 hu
  have h0 := aux_sym_1422.P.AuxNs1651.mem_of_complex_lem_175 β hu' 0
  have h_step_22576 := aux_sym_1422.P.AuxNs1651.mem_of_complex_lem_175 β hu' 1
  have ha : a = aux_sym_1422.aux_sym_1354 (γ 0) (β.β u 0) := by simpa [aux_sym_1422.aux_sym_47] using congrFun he 0
  have hb : b = aux_sym_1422.aux_sym_1354 (γ 1) (β.β u 1) := by simpa [aux_sym_1422.aux_sym_47] using congrFun he 1
  have c1 : aux_sym_1422.matrixDetComplexDef_46 (((γ 0)⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ) : AuxNs358) a (β.β u 0) := by
    have := aux_sym_1422.J.MatrixDetNs27.complex_lem_191 (γ 0) ⟨β.β u 0, h0⟩
    rw [← aux_sym_1422.I.complex_eq_lem_405] at this
    rw [ha]; exact this
  have aux_sym_10146 : aux_sym_1422.matrixDetComplexDef_46 (γ 1 : AuxNs358) (β.β u 1) b := by rw [hb]; exact of_matrix_complex_lem_39 (γ 1) h_step_22576
  exact aux_sym_1422.J.MatrixDetNs27.of_complex_lem_318 (aux_sym_1422.J.MatrixDetNs27.of_complex_lem_318 c1 (hg u hu')) aux_sym_10146

theorem of_complex_lem_923 (h_step_13057 : aux_sym_2662.Z.aux_sym_9337) {z w : aux_sym_2662.Z.auxDef_1609 → ℂ} (h_step_19002 : z ∈ aux_sym_2662.Z.aux_sym_10665)
    (h_step_3140 : w ∈ aux_sym_2662.Z.aux_sym_10665) (g : AuxNs358) (A : Set aux_sym_2662.Z.auxDef_1609) (hA : ¬ A.Countable)
    (h_step_25218 : ∀ s ∈ A, aux_sym_1422.matrixDetComplexDef_46 g (z s) (w s)) : ∀ s, aux_sym_1422.matrixDetComplexDef_46 g (z s) (w s) := by
  obtain ⟨s0, hs0⟩ : A.Nonempty :=
    Set.nonempty_iff_ne_empty.mpr fun h => hA (h ▸ Set.countable_empty)
  let F : aux_sym_2662.Z.auxDef_1609 → ℂ := fun s =>
    ((g 0 0 : ℂ) * z s + (g 0 1 : ℂ)) - w s * ((g 1 0 : ℂ) * z s + (g 1 1 : ℂ))
  have hF : F ∈ aux_sym_2662.Z.aux_sym_10665 := by
    have e : F = (algebraMap ℂ (aux_sym_2662.Z.auxDef_1609 → ℂ) (g 0 0 : ℂ) * z + algebraMap ℂ _ (g 0 1 : ℂ)) -
        w * (algebraMap ℂ (aux_sym_2662.Z.auxDef_1609 → ℂ) (g 1 0 : ℂ) * z + algebraMap ℂ _ (g 1 1 : ℂ)) := by
      funext s; simp [F]
    rw [e]
    exact aux_sym_2662.Z.aux_sym_10665.sub_mem
      (aux_sym_2662.Z.aux_sym_10665.add_mem (aux_sym_2662.Z.aux_sym_10665.mul_mem (aux_sym_2662.Z.aux_sym_10665.algebraMap_mem _) h_step_19002) (aux_sym_2662.Z.aux_sym_10665.algebraMap_mem _))
      (aux_sym_2662.Z.aux_sym_10665.mul_mem h_step_3140
        (aux_sym_2662.Z.aux_sym_10665.add_mem (aux_sym_2662.Z.aux_sym_10665.mul_mem (aux_sym_2662.Z.aux_sym_10665.algebraMap_mem _) h_step_19002) (aux_sym_2662.Z.aux_sym_10665.algebraMap_mem _)))
  have hF0 : F = 0 := by
    by_contra aux_sym_8036
    exact hA ((h_step_13057 F hF aux_sym_8036).mono fun s hs => by
      show F s = 0
      simp only [F]
      rw [(h_step_25218 s hs).2, sub_self])
  intro s
  exact ⟨(h_step_25218 s0 hs0).1, sub_eq_zero.mp (congrFun hF0 s)⟩

def complexDef_646 (g : AuxNs358) (u : ℂ) : ℂ := ((g 0 0 : ℂ) * u + (g 0 1 : ℂ)) / ((g 1 0 : ℂ) * u + (g 1 1 : ℂ))

theorem eq_of_complex_lem_483 {g : AuxNs358} {u x : ℂ} (hu : 0 < u.im) (h : aux_sym_1422.matrixDetComplexDef_46 g u x) : complexDef_646 g u = x := by
  have hd := aux_sym_1422.J.MatrixDetNs27.aux_sym_3930 hu h
  rw [complexDef_646, h.2, mul_div_assoc, div_self hd, mul_one]

theorem lt_of_det_complex_lem {g : AuxNs358} (aux_sym_6395 : 0 < g.det) {u : ℂ} (hu : 0 < u.im) : 0 < (complexDef_646 g u).im := by
  have hd : ((g 1 0 : ℂ) * u + (g 1 1 : ℂ)) ≠ 0 := aux_sym_1422.J.MatrixDetNs27.complex_ne_zero_of_det_lem hu aux_sym_6395.ne'
  have hn : 0 < Complex.normSq ((g 1 0 : ℂ) * u + (g 1 1 : ℂ)) := Complex.normSq_pos.mpr hd
  have hdr : (0 : ℝ) < (g.det : ℝ) := by exact_mod_cast aux_sym_6395
  have e : (complexDef_646 g u).im = ((g.det : ℝ) * u.im) / Complex.normSq ((g 1 0 : ℂ) * u + (g 1 1 : ℂ)) := by
    rw [complexDef_646, Complex.div_im, Matrix.det_fin_two]
    simp only [Complex.add_im, Complex.add_re, Complex.mul_im, Complex.mul_re, Complex.intCast_re,
      Complex.intCast_im, zero_mul, add_zero, sub_zero, zero_add, mul_zero]
    push_cast
    field_simp
    ring
  rw [e]
  positivity

theorem complex_deriv_of_det_lem {g : AuxNs358} (aux_sym_6395 : 0 < g.det) {u : ℂ} (hu : 0 < u.im) :
    DifferentiableAt ℂ (complexDef_646 g) u := by
  have hd : ((g 1 0 : ℂ) * u + (g 1 1 : ℂ)) ≠ 0 := aux_sym_1422.J.MatrixDetNs27.complex_ne_zero_of_det_lem hu aux_sym_6395.ne'
  show DifferentiableAt ℂ (fun u : ℂ => ((g 0 0 : ℂ) * u + (g 0 1 : ℂ)) / ((g 1 0 : ℂ) * u + (g 1 1 : ℂ))) u
  exact DifferentiableAt.div (by fun_prop) (by fun_prop) hd

end

end aux_sym_2662.Z.MvpolyPolyNs92

namespace aux_sym_2662.Z.MvpolyPolyNs92

open MvPolynomial

noncomputable section

theorem mvpoly_eval_eq_zero_of_det_lem (h_step_13057 : aux_sym_2662.Z.aux_sym_9337) {z w : aux_sym_2662.Z.auxDef_1609 → ℂ} (h_step_19002 : z ∈ aux_sym_2662.Z.aux_sym_10665)
    (hz : ∀ s, 0 < (z s).im) (h_step_2248 : ∃ s s' : aux_sym_2662.Z.auxDef_1609, z s ≠ z s') (G : MvPolynomial (Fin 2) ℂ)
    (aux_sym_6713 : AuxNs358) (aux_sym_6395 : 0 < aux_sym_6713.det) (aux_sym_2105 : Set aux_sym_2662.Z.auxDef_1609) (h_step_37854 : ¬ aux_sym_2105.Countable)
    (hrel : ∀ s ∈ aux_sym_2105, aux_sym_1422.matrixDetComplexDef_46 aux_sym_6713 (z s) (w s))
    (h_step_7652 : ∀ s, MvPolynomial.eval ![aux_sym_1422.aux_sym_5590 (z s), aux_sym_1422.aux_sym_5590 (w s)] G = 0) :
    ∀ u ∈ aux_sym_1422.AuxNs14, MvPolynomial.eval ![aux_sym_1422.aux_sym_5590 u, aux_sym_1422.aux_sym_5590 (complexDef_646 aux_sym_6713 u)] G = 0 := by
  have aux_sym_5952 := aux_sym_1422.J.aux_lem_6848.1.1
  have h_step_8379 : ∀ v ∈ aux_sym_1422.AuxNs14, DifferentiableAt ℂ aux_sym_1422.aux_sym_5590 v := fun v aux_sym_6589 =>
    aux_sym_5952.differentiableAt (aux_lem_3893.mem_nhds aux_sym_6589)
  refine aux_sym_1422.I.AuxNs3720.eq_zero_of_complex_deriv_lem_2 (T := z '' aux_sym_2105) ?_ ?_ ?_ ?_
  · intro u hu
    refine (mvpoly_complex_lem_29 G (f := fun u => ![aux_sym_1422.aux_sym_5590 u, aux_sym_1422.aux_sym_5590 (complexDef_646 aux_sym_6713 u)]) fun k => ?_).differentiableWithinAt
    fin_cases k
    · simpa using h_step_8379 u hu
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      exact (h_step_8379 _ (lt_of_det_complex_lem aux_sym_6395 hu)).comp u (complex_deriv_of_det_lem aux_sym_6395 hu)
  · rintro _ ⟨s, -, rfl⟩; exact hz s
  · intro hT
    apply h_step_37854
    refine (hT.biUnion fun t _ => mem_of_complex_lem_67 h_step_13057 h_step_19002 h_step_2248 (Set.countable_singleton t)).mono ?_
    intro s hs
    simp only [Set.mem_iUnion]
    exact ⟨z s, ⟨s, hs, rfl⟩, rfl⟩
  · rintro _ ⟨s, hs, rfl⟩
    rw [eq_of_complex_lem_483 (hz s) (hrel s hs)]
    exact h_step_7652 s

theorem transfer (P : ℂ → ℂ → Prop) (N : ℕ) (hN : 0 < N) (g1 g2 : AuxNs358) (hp1 : aux_sym_1422.J.AuxNs369 g1)
    (hp2 : aux_sym_1422.J.AuxNs369 g2) (aux_sym_1538 : g1.det = N) (aux_sym_5488 : g2.det = N)
    (h : ∀ u ∈ aux_sym_1422.AuxNs14, P (aux_sym_1422.aux_sym_5590 u) (aux_sym_1422.aux_sym_5590 (complexDef_646 g1 u))) :
    ∀ τ ∈ aux_sym_1422.AuxNs14, P (aux_sym_1422.aux_sym_5590 τ) (aux_sym_1422.aux_sym_5590 (complexDef_646 g2 τ)) := by
  intro τ hτ
  have h_step_55697 : (0 : ℤ) < N := by exact_mod_cast hN
  obtain ⟨γ, γ', hg1⟩ := aux_sym_1422.J.aux_lem_8606 g1 hp1 (by rw [aux_sym_1538]; exact h_step_55697)
  obtain ⟨δ, δ', hg2⟩ := aux_sym_1422.J.aux_lem_8606 g2 hp2 (by rw [aux_sym_5488]; exact h_step_55697)
  rw [aux_sym_1538] at hg1
  rw [aux_sym_5488] at hg2
  have hJ1 := aux_sym_1422.J.aux_lem_6848
  set v := aux_sym_1422.aux_sym_1354 δ τ with h_step_46596
  have aux_sym_6589 : v ∈ aux_sym_1422.AuxNs14 := aux_sym_1422.I.AuxNs3720.mem_of_complex_lem_6 δ hτ
  set u := aux_sym_1422.aux_sym_1354 γ⁻¹ v with h_step_37092
  have hu : u ∈ aux_sym_1422.AuxNs14 := aux_sym_1422.I.AuxNs3720.mem_of_complex_lem_6 _ aux_sym_6589
  have h_step_34140 : (N : ℂ) * v ∈ aux_sym_1422.AuxNs14 := by
    show 0 < ((N : ℂ) * v).im
    simp only [Complex.mul_im, Complex.natCast_re, Complex.natCast_im, zero_mul, add_zero]
    exact mul_pos (by exact_mod_cast hN) aux_sym_6589
  have e1 : complexDef_646 g1 u = aux_sym_1422.aux_sym_1354 γ' ((N : ℂ) * v) := by
    apply eq_of_complex_lem_483 hu
    have c1 : aux_sym_1422.matrixDetComplexDef_46 (γ : AuxNs358) u v := by
      have := of_matrix_complex_lem_39 γ hu
      rwa [h_step_37092, eq_of_matrix_complex_lem_148 γ aux_sym_6589] at this
    have c2 := aux_sym_1422.J.MatrixDetNs27.complex_lem_163 N hN v
    have aux_sym_10146 := of_matrix_complex_lem_39 γ' h_step_34140
    have := aux_sym_1422.J.MatrixDetNs27.of_complex_lem_318 (aux_sym_1422.J.MatrixDetNs27.of_complex_lem_318 c1 c2) aux_sym_10146
    rw [hg1, Matrix.mul_assoc]
    exact this
  have e2 : complexDef_646 g2 τ = aux_sym_1422.aux_sym_1354 δ' ((N : ℂ) * v) := by
    apply eq_of_complex_lem_483 hτ
    have c1 : aux_sym_1422.matrixDetComplexDef_46 (δ : AuxNs358) τ v := of_matrix_complex_lem_39 δ hτ
    have c2 := aux_sym_1422.J.MatrixDetNs27.complex_lem_163 N hN v
    have aux_sym_10146 := of_matrix_complex_lem_39 δ' h_step_34140
    have := aux_sym_1422.J.MatrixDetNs27.of_complex_lem_318 (aux_sym_1422.J.MatrixDetNs27.of_complex_lem_318 c1 c2) aux_sym_10146
    rw [hg2, Matrix.mul_assoc]
    exact this
  have h0 := h u hu
  have ju : aux_sym_1422.aux_sym_5590 u = aux_sym_1422.aux_sym_5590 τ := by
    rw [h_step_37092, aux_sym_1422.P.AuxNs1651.eq_of_complex_lem_948 hJ1 γ⁻¹ aux_sym_6589, h_step_46596, aux_sym_1422.P.AuxNs1651.eq_of_complex_lem_948 hJ1 δ hτ]
  rw [e1, aux_sym_1422.P.AuxNs1651.eq_of_complex_lem_948 hJ1 γ' h_step_34140, ju] at h0
  rw [e2, aux_sym_1422.P.AuxNs1651.eq_of_complex_lem_948 hJ1 δ' h_step_34140]
  exact h0

theorem aux_lem_11381 {τ : ℂ} (hτ : 0 < τ.im) (c1 c0 : ℤ) (h : (c1 : ℂ) * τ + (c0 : ℂ) = 0) :
    c1 = 0 ∧ c0 = 0 := by
  have aux_sym_6739 := congrArg Complex.im h
  simp only [Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im, zero_mul,
    add_zero, Complex.zero_im] at aux_sym_6739
  have hc1 : c1 = 0 := by
    rcases mul_eq_zero.mp aux_sym_6739 with h1 | h1
    · exact_mod_cast h1
    · exact absurd h1 hτ.ne'
  refine ⟨hc1, ?_⟩
  rw [hc1] at h
  simpa using h

theorem aux_eq_lem_4357 (p q r s : ℤ) (aux_sym_6395 : p * s - q * r = 1) (N b b' : ℕ) (hN : 0 < N) (hb : b < N)
    (hb' : b' < N) (hr : r = 0) (h1 : r * b + s * N + r * b' - N * p = 0)
    (h0 : r * b * b' + s * N * b' - N * p * b - q * N ^ 2 = 0) : b = b' := by
  subst hr
  have h_step_55697 : (0 : ℤ) < N := by exact_mod_cast hN
  have aux_sym_2720 : s = p := by
    have : (N : ℤ) * (s - p) = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · omega
    · linarith
  subst aux_sym_2720
  have hpp : s * s = 1 := by linarith
  have hq : (N : ℤ) * (s * b' - s * b - q * N) = 0 := by linear_combination h0
  have hq' : s * b' - s * b - q * N = 0 := by
    rcases mul_eq_zero.mp hq with h | h
    · omega
    · exact h
  have hbz : (b : ℤ) < N := by exact_mod_cast hb
  have h_step_54882 : (b' : ℤ) < N := by exact_mod_cast hb'
  have hs : s = 1 ∨ s = -1 := by
    rcases Int.eq_one_or_neg_one_of_mul_eq_one' hpp with h | h
    · exact Or.inl h.1
    · exact Or.inr h.1
  have aux_sym_2439 : q = 0 := by
    rcases hs with h | h <;> subst h <;>
    rcases lt_trichotomy q 0 with hq | hq | hq <;> first | exact hq | nlinarith
  subst aux_sym_2439
  rcases hs with h | h <;> subst h <;> omega

theorem eq_of_complex_lem_387 {τ : ℂ} (hτ : 0 < τ.im) (aux_sym_7610 : ¬ aux_sym_1422.complexDef_637 (aux_sym_1422.aux_sym_5590 τ)) {N : ℕ} (hN : 0 < N)
    {b b' : ℕ} (hb : b < N) (hb' : b' < N)
    (h : aux_sym_1422.aux_sym_5590 ((τ + b) / N) = aux_sym_1422.aux_sym_5590 ((τ + b') / N)) : b = b' := by
  have h_step_16341 : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have aux_sym_3331 : (0 : ℝ) < N := by exact_mod_cast hN
  have hmem : ∀ c : ℕ, (τ + c) / N ∈ aux_sym_1422.AuxNs14 := by
    intro c
    show 0 < ((τ + c) / N).im
    rw [Complex.div_natCast_im]
    simp only [Complex.add_im, Complex.natCast_im, add_zero]
    exact div_pos hτ aux_sym_3331
  obtain ⟨δ, hδ⟩ := matrix_eq_of_complex_lem_13 (hmem b') (hmem b) h.symm
  set t := (τ + b) / N with h_step_40009
  set t' := (τ + b') / N with h_step_30283
  set p : ℤ := (δ : AuxNs358) 0 0
  set q : ℤ := (δ : AuxNs358) 0 1
  set r : ℤ := (δ : AuxNs358) 1 0
  set s : ℤ := (δ : AuxNs358) 1 1
  have aux_sym_6395 : p * s - q * r = 1 := by
    have := δ.prop
    rw [Matrix.det_fin_two] at this
    linarith
  have hd : (r : ℂ) * t + s ≠ 0 := aux_sym_1422.I.AuxNs3720.aux_sym_3930 δ (hmem b)
  have e0 : t' * ((r : ℂ) * t + s) = p * t + q := by
    rw [hδ]
    show ((p : ℂ) * t + q) / ((r : ℂ) * t + s) * ((r : ℂ) * t + s) = p * t + q
    exact div_mul_cancel₀ _ hd
  have hA : (N : ℂ) * t = τ + b := by rw [h_step_40009]; field_simp
  have hB : (N : ℂ) * t' = τ + b' := by rw [h_step_30283]; field_simp
  have key : (r : ℂ) * τ ^ 2 + ((r * b + s * N + r * b' - N * p : ℤ) : ℂ) * τ +
      ((r * b * b' + s * N * b' - N * p * b - q * N ^ 2 : ℤ) : ℂ) = 0 := by
    push_cast
    linear_combination (N : ℂ) ^ 2 * e0 - ((r : ℂ) * (τ + b') - N * p) * hA - ((r : ℂ) * N * t + s * N) * hB
  by_cases hr : r = 0
  · have aux_sym_4918 : ((r * b + s * N + r * b' - N * p : ℤ) : ℂ) * τ +
        ((r * b * b' + s * N * b' - N * p * b - q * N ^ 2 : ℤ) : ℂ) = 0 := by
      rw [hr] at key ⊢
      simpa using key
    obtain ⟨h1, h0⟩ := aux_lem_11381 hτ _ _ aux_sym_4918
    exact aux_eq_lem_4357 p q r s aux_sym_6395 N b b' hN hb hb' hr h1 h0
  · exfalso
    apply aux_sym_7610
    refine ⟨⟨τ, hτ⟩, r, (r * b + s * N + r * b' - N * p : ℤ),
      (r * b * b' + s * N * b' - N * p * b - q * N ^ 2 : ℤ), hr, ?_, ?_⟩
    · exact key
    · exact aux_sym_1422.J.MatrixDetNs27.eq_of_complex_lem_868 hτ

def aux_sym_1177 (G : MvPolynomial (Fin 2) ℂ) (x : ℂ) : Polynomial ℂ :=
  MvPolynomial.aeval ![Polynomial.C x, Polynomial.X] G

theorem mvpoly_eval_eq_of_complex_lem_11 (G : MvPolynomial (Fin 2) ℂ) (x y : ℂ) :
    (aux_sym_1177 G x).eval y = MvPolynomial.eval ![x, y] G := by
  induction G using MvPolynomial.induction_on with
  | C a => simp [aux_sym_1177]
  | add p q hp hq => simp only [aux_sym_1177, map_add, Polynomial.eval_add] at *; rw [hp, hq]
  | mul_X p k hp =>
    simp only [aux_sym_1177, map_mul, Polynomial.eval_mul, MvPolynomial.aeval_X, MvPolynomial.eval_X] at *
    rw [hp]
    fin_cases k <;> simp

theorem poly_le_of_mvpoly_complex_lem (G : MvPolynomial (Fin 2) ℂ) (x : ℂ) : (aux_sym_1177 G x).natDegree ≤ G.degreeOf 1 := by
  rw [aux_sym_1177, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
  rw [Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [← Polynomial.C_pow, Polynomial.algebraMap_eq, ← mul_assoc, ← Polynomial.C_mul]
  exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (MvPolynomial.monomial_le_degreeOf 1 hm)

theorem eq_zero_of_mvpoly_complex_lem_16 (G : MvPolynomial (Fin 2) ℂ) (hG : G ≠ 0) : {x | aux_sym_1177 G x = 0}.Finite := by
  by_contra hinf
  apply hG
  refine MvPolynomial.funext_set (fun i => if i = 0 then {x | aux_sym_1177 G x = 0} else Set.univ) ?_ ?_
  · intro i
    fin_cases i
    · simpa using hinf
    · simpa using Set.infinite_univ
  · intro v aux_sym_6589
    have h0 := aux_sym_6589 0 (Set.mem_univ _)
    simp only [if_pos rfl, Set.mem_setOf_eq] at h0
    have hv' : v = ![v 0, v 1] := by ext k; fin_cases k <;> rfl
    rw [hv', ← mvpoly_eval_eq_of_complex_lem_11, h0]
    simp

end

end aux_sym_2662.Z.MvpolyPolyNs92

namespace aux_sym_2662.Z

open MvPolynomial aux_sym_2662.Z.MvpolyPolyNs92

theorem aux_decl_861 (h_step_13057 : aux_sym_9337) : AuxNs475 := by
  intro z w h_step_19002 h_step_3140 hz hw h_step_2248 h_step_42619 H G hH hG h_step_21811 h_step_7652
  have h_step_27397 : ∀ s, MvPolynomial.eval ![aux_sym_1422.aux_sym_5590 (z s), aux_sym_1422.aux_sym_5590 (w s)] G = 0 := fun s => by
    rw [← eq_of_complex_lem_566 (hz s), ← eq_of_complex_lem_566 (hw s)]; exact h_step_7652 s
  obtain ⟨f, hfp, hfA⟩ := aux_lem_6728 G hG _ h_step_27397
  obtain ⟨C, hV, hS⟩ := aux_lem_18753 f hfp
  have h_step_47099 : ∀ k, k ∈ C.S := fun k =>
    (hS k).mpr (mvpoly_ideal_of_complex_lem h_step_13057 h_step_19002 h_step_3140 hz hw h_step_2248 h_step_42619 f hfA k)
  obtain ⟨β, hβ, γ, hA'⟩ := matrix_eq_of_mvpoly_complex_lem h_step_13057 h_step_19002 hz hw h_step_2248 f C ⟨0, h_step_47099 0⟩ hV hfA
  have hU := eq_of_matrix_complex_lem_112 h_step_13057 h_step_19002 h_step_2248 β γ hA'
  have h_step_28804 : ∀ u ∈ {u | u ∈ aux_sym_1422.R ∧ ∃ s : auxDef_1609, ![z s, w s] = aux_sym_1422.aux_sym_47 γ (β.β u)},
      MvPolynomial.eval (aux_sym_1422.aux_sym_47 γ (β.β u)) H = 0 := by
    rintro u ⟨-, s, he⟩
    rw [← he]
    exact h_step_21811 s
  have hni := of_complex_lem_35 β γ H hH _ hU (fun u hu => hu.1) h_step_28804
  obtain ⟨g, hg⟩ := mem_of_finset_lem_46 C h_step_47099 β hβ hni
  have h_step_6339 : ∀ s ∈ {s | ∃ u ∈ aux_sym_1422.R, ![z s, w s] = aux_sym_1422.aux_sym_47 γ (β.β u)},
      aux_sym_1422.matrixDetComplexDef_46 ((γ 1 : AuxNs358) * (g * (((γ 0)⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ) : AuxNs358)))
        (z s) (w s) := by
    rintro s ⟨u, hu, he⟩
    exact matrix_of_complex_lem_6 β γ g hg hu he
  have aux_sym_3246 := of_complex_lem_923 h_step_13057 h_step_19002 h_step_3140 _ _ hA' h_step_6339
  set g' : AuxNs358 := (γ 1 : AuxNs358) * (g * (((γ 0)⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ) : AuxNs358))
  set N : ℕ := (g'.det / (aux_sym_1422.J.aux_decl_22 g' : ℤ) ^ 2).toNat
  have aux_sym_3024 : ∀ s, aux_sym_1422.complexDef_349 N (aux_sym_1422.aux_sym_5590 (z s)) (aux_sym_1422.aux_sym_5590 (w s)) := fun s =>
    aux_sym_1422.J.aux_lem_19443.1 g' (z s) (w s) (hz s) (aux_sym_3246 s)
  have hex : ∀ s, ∃ aux_sym_6713 : AuxNs358, aux_sym_1422.J.AuxNs369 aux_sym_6713 ∧ aux_sym_6713.det = N ∧ aux_sym_1422.matrixDetComplexDef_46 aux_sym_6713 (z s) (w s) := fun s =>
    aux_sym_1422.J.aux_lem_19443.2 N (z s) (w s) (hz s) (hw s) (aux_sym_3024 s)
  have hcM : Countable AuxNs358 := by
    show Countable (Fin 2 → Fin 2 → ℤ)
    infer_instance
  obtain ⟨aux_sym_6713, -, hg0⟩ := aux_sym_10126 aux_lem_12637 Set.countable_univ
    (fun aux_sym_6713 : AuxNs358 => {s | aux_sym_1422.J.AuxNs369 aux_sym_6713 ∧ aux_sym_6713.det = N ∧ aux_sym_1422.matrixDetComplexDef_46 aux_sym_6713 (z s) (w s)})
    (fun s _ => by
      obtain ⟨aux_sym_6713, h⟩ := hex s
      simp only [Set.mem_iUnion]
      exact ⟨aux_sym_6713, Set.mem_univ _, h⟩)
  obtain ⟨s1, hs1⟩ : {s | aux_sym_1422.J.AuxNs369 aux_sym_6713 ∧ aux_sym_6713.det = N ∧ aux_sym_1422.matrixDetComplexDef_46 aux_sym_6713 (z s) (w s)}.Nonempty :=
    Set.nonempty_iff_ne_empty.mpr fun h => hg0 (h ▸ Set.countable_empty)
  have hN : 0 < N := aux_sym_1422.J.MatrixDetNs27.lt_of_complex_lem_23 (aux_sym_3024 s1)
  have h_step_5008 : 0 < aux_sym_6713.det := by rw [hs1.2.1]; exact_mod_cast hN
  have h_step_7106 := mvpoly_eval_eq_zero_of_det_lem h_step_13057 h_step_19002 hz h_step_2248 G aux_sym_6713 h_step_5008 _ hg0 (fun s hs => hs.2.2) h_step_27397
  have h_step_21078 : {s : auxDef_1609 | aux_sym_1422.aux_sym_5590 (z s) ∈ {x | aux_sym_1177 G x = 0} ∪ {x | aux_sym_1422.complexDef_637 x}}.Countable :=
    mem_of_complex_lem_24 h_step_13057 h_step_19002 hz h_step_2248
      ((eq_zero_of_mvpoly_complex_lem_16 G hG).countable.union aux_sym_1422.C.IntermediateFieldPolyNs2.complex_lem_280)
  obtain ⟨s0, hs0⟩ : ∃ s0 : auxDef_1609, s0 ∉ {s : auxDef_1609 | aux_sym_1422.aux_sym_5590 (z s) ∈ {x | aux_sym_1177 G x = 0} ∪ {x | aux_sym_1422.complexDef_637 x}} := by
    by_contra aux_sym_8036
    push Not at aux_sym_8036
    exact aux_lem_12637 (h_step_21078.mono fun s _ => aux_sym_8036 s)
  have aux_sym_2439 : aux_sym_1177 G (aux_sym_1422.aux_sym_5590 (z s0)) ≠ 0 := fun h => hs0 (Or.inl h)
  have aux_sym_7610 : ¬ aux_sym_1422.complexDef_637 (aux_sym_1422.aux_sym_5590 (z s0)) := fun h => hs0 (Or.inr h)
  have aux_sym_5102 : ∀ b < N, MvPolynomial.eval ![aux_sym_1422.aux_sym_5590 (z s0), aux_sym_1422.aux_sym_5590 ((z s0 + b) / N)] G = 0 := by
    intro b _
    let aux_sym_8984 : AuxNs358 := !![1, (b : ℤ); 0, (N : ℤ)]
    have hMp : aux_sym_1422.J.AuxNs369 aux_sym_8984 := fun d hd => isUnit_of_dvd_one (by simpa [aux_sym_8984] using hd 0 0)
    have h_step_33150 : aux_sym_8984.det = N := by simp [aux_sym_8984, Matrix.det_fin_two]
    have h_step_24035 : complexDef_646 aux_sym_8984 (z s0) = (z s0 + b) / N := by simp [complexDef_646, aux_sym_8984]
    have := transfer (fun a c => MvPolynomial.eval ![a, c] G = 0) N hN aux_sym_6713 aux_sym_8984 hs1.1 hMp hs1.2.1 h_step_33150
      h_step_7106 (z s0) (hz s0)
    rwa [h_step_24035] at this
  have hinj : Set.InjOn (fun b : ℕ => aux_sym_1422.aux_sym_5590 ((z s0 + b) / N)) (Finset.range N : Set ℕ) :=
    fun b hb b' hb' h => eq_of_complex_lem_387 (hz s0) aux_sym_7610 hN (Finset.mem_range.mp hb)
      (Finset.mem_range.mp hb') h
  have hcard : ((Finset.range N).image fun b : ℕ => aux_sym_1422.aux_sym_5590 ((z s0 + b) / N)).card = N := by
    rw [Finset.card_image_of_injOn hinj, Finset.card_range]
  have hsub : ((Finset.range N).image fun b : ℕ => aux_sym_1422.aux_sym_5590 ((z s0 + b) / N)).val ⊆
      (aux_sym_1177 G (aux_sym_1422.aux_sym_5590 (z s0))).roots := by
    intro y hy
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp (Finset.mem_val.mp hy)
    exact (Polynomial.mem_roots aux_sym_2439).mpr (by
      rw [Polynomial.IsRoot, mvpoly_eval_eq_of_complex_lem_11]; exact aux_sym_5102 b (Finset.mem_range.mp hb))
  refine ⟨N, ?_, fun s => ?_⟩
  · calc N = _ := hcard.symm
      _ ≤ _ := Polynomial.card_le_degree_of_subset_roots hsub
      _ ≤ _ := poly_le_of_mvpoly_complex_lem G _
  · rw [eq_of_complex_lem_566 (hz s), eq_of_complex_lem_566 (hw s)]
    exact aux_sym_3024 s

end aux_sym_2662.Z
