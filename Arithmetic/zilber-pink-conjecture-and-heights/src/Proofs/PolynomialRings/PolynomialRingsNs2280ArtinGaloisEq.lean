import Mathlib
import Proofs.ArtinGalois.ZHyp
import Proofs.CoreArithmetic.ICoreArithmeticEqPart3
import Proofs.CoreArithmetic.PCoreArithmeticEq
import Proofs.MatrixLinear.MatrixLinearNs1378CoreArithmeticNs180
import Proofs.CoreArithmetic.JCoreArithmeticEqPart2
import Proofs.CoreArithmetic.CoreArithmeticNs3272DiscrDiffOn
import Proofs.MatrixLinear.AbelianHeightsNs220RiemannZetaNe
import Proofs.ArtinGalois.ArtinGaloisNs240AbsNeZero
import Proofs.ArtinGalois.CMatrixInjEq
import Proofs.MatrixLinear.CoreArithmeticNs2184ArtinGaloisNe
import Proofs.PolynomialRings.PolynomialRingsNs2138PolynomialRingsMvpoly
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace TensorLiouvilleNs66.Z.PolynomialRingsNs2280

open MvPolynomial

noncomputable section

theorem artin_galois_eq_lem_5492 {z : ℂ} (h : 0 < z.im) : TensorLiouvilleNs66.artinGaloisDef_834 z = PolynomialRingsNs360.artinGaloisDef_834 z := by
  rw [TensorLiouvilleNs66.artinGaloisDef_834, dif_pos h, PolynomialRingsNs360.J.MatrixLinearNs1378.matrix_linear_eq_lem_11022 (show z ∈ PolynomialRingsNs360.MatrixLinearNs4 from h)]

theorem abs_mem_lem_146 (h_step_hyp_14808 : TensorLiouvilleNs66.Z.IsAbsNeZeroPred66) {z : TensorLiouvilleNs66.Z.ArtinGaloisStruct74 → ℂ} (h_mem_hyp_1534 : z ∈ TensorLiouvilleNs66.Z.CombinatoricsGraphNs1064)
    (hnc : ∃ s s' : TensorLiouvilleNs66.Z.ArtinGaloisStruct74, z s ≠ z s') {C : Set ℂ} (hC : C.Countable) :
    {s : TensorLiouvilleNs66.Z.ArtinGaloisStruct74 | z s ∈ C}.Countable := by
  have e : {s : TensorLiouvilleNs66.Z.ArtinGaloisStruct74 | z s ∈ C} =
      ⋃ c ∈ C, {s : TensorLiouvilleNs66.Z.ArtinGaloisStruct74 | (z - algebraMap ℂ (TensorLiouvilleNs66.Z.ArtinGaloisStruct74 → ℂ) c) s = 0} := by
    ext s; simp [sub_eq_zero]
  rw [e]
  refine hC.biUnion fun c _ => h_step_hyp_14808 _ ?_ ?_
  · exact TensorLiouvilleNs66.Z.CombinatoricsGraphNs1064.sub_mem h_mem_hyp_1534 (TensorLiouvilleNs66.Z.CombinatoricsGraphNs1064.algebraMap_mem c)
  · intro h0
    obtain ⟨s, s', hss⟩ := hnc
    apply hss
    have h1 := congrFun h0 s
    have h2 := congrFun h0 s'
    simp [sub_eq_zero] at h1 h2
    rw [h1, h2]

theorem abs_mem_lem_126 (a : ℂ) : {u : ℂ | u ∈ PolynomialRingsNs360.MatrixLinearNs4 ∧ PolynomialRingsNs360.artinGaloisDef_834 u = a}.Countable := by
  have := PolynomialRingsNs360.C.AbelianHeightsNs342.matrix_inj_eq_lem_42
  rcases Set.eq_empty_or_nonempty {u : ℂ | u ∈ PolynomialRingsNs360.MatrixLinearNs4 ∧ PolynomialRingsNs360.artinGaloisDef_834 u = a} with h | ⟨u0, hu0, h_ne_hyp_46⟩
  · rw [h]; exact Set.countable_empty
  · refine (Set.countable_range (fun γ : Matrix.SpecialLinearGroup (Fin 2) ℤ =>
      ((γ • (⟨u0, hu0⟩ : UpperHalfPlane) : UpperHalfPlane) : ℂ))).mono ?_
    rintro u ⟨hu, h_step_hyp_53842⟩
    obtain ⟨γ, hγ⟩ := PolynomialRingsNs360.J.matrix_linear_eq_lem_12044 ⟨u0, hu0⟩ ⟨u, hu⟩
      (by rw [← PolynomialRingsNs360.J.MatrixLinearNs1378.matrix_linear_eq_lem_11022 hu0, ← PolynomialRingsNs360.J.MatrixLinearNs1378.matrix_linear_eq_lem_11022 hu, h_ne_hyp_46, h_step_hyp_53842])
    exact ⟨γ, (congrArg (fun τ : UpperHalfPlane => (τ : ℂ)) hγ).symm⟩

theorem abs_mem_lem_62 (h_step_hyp_14808 : TensorLiouvilleNs66.Z.IsAbsNeZeroPred66) {z : TensorLiouvilleNs66.Z.ArtinGaloisStruct74 → ℂ} (h_mem_hyp_1534 : z ∈ TensorLiouvilleNs66.Z.CombinatoricsGraphNs1064)
    (hz : ∀ s, 0 < (z s).im) (hnc : ∃ s s' : TensorLiouvilleNs66.Z.ArtinGaloisStruct74, z s ≠ z s') {B : Set ℂ}
    (hB : B.Countable) : {s : TensorLiouvilleNs66.Z.ArtinGaloisStruct74 | PolynomialRingsNs360.artinGaloisDef_834 (z s) ∈ B}.Countable := by
  refine (abs_mem_lem_146 h_step_hyp_14808 h_mem_hyp_1534 hnc (hB.biUnion fun a _ => abs_mem_lem_126 a)).mono ?_
  intro s hs
  simp only [Set.mem_setOf_eq, Set.mem_iUnion]
  exact ⟨_, hs, hz s, rfl⟩

theorem polynomial_rings_eq_lem_2810 : ¬ (Set.univ : Set TensorLiouvilleNs66.Z.ArtinGaloisStruct74).Countable := by
  intro h
  have h1 : Countable TensorLiouvilleNs66.Z.ArtinGaloisStruct74 := Set.countable_univ_iff.mp h
  have h2 := Cardinal.mk_Ioo_real (show (0 : ℝ) < 1 by norm_num)
  have h3 : Cardinal.mk TensorLiouvilleNs66.Z.ArtinGaloisStruct74 ≤ Cardinal.aleph0 := Cardinal.mk_le_aleph0
  rw [h2] at h3
  exact absurd h3 (not_le.mpr Cardinal.aleph0_lt_continuum)

theorem norm_abs_exists_of_card_lem {α ι : Type} {A : Set α} (hA : ¬ A.Countable) {I : Set ι} (hI : I.Countable)
    (B : ι → Set α) (hsub : A ⊆ ⋃ i ∈ I, B i) : ∃ i ∈ I, ¬ (B i).Countable := by
  by_contra h
  push Not at h
  exact hA ((hI.biUnion h).mono hsub)

theorem mvpoly_poly_diff_eq_lem_4 {n : ℕ} (P : MvPolynomial (Fin n) ℂ) {f : ℂ → Fin n → ℂ} {u : ℂ}
    (hf : ∀ k, DifferentiableAt ℂ (fun v => f v k) u) :
    DifferentiableAt ℂ (fun v => MvPolynomial.eval (f v) P) u := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p k hp => simp only [map_mul, MvPolynomial.eval_X]; exact hp.mul (hf k)

theorem polynomial_rings_eq_lem_5806 : PolynomialRingsNs360.MatrixLinearNs4.Infinite := by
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

end TensorLiouvilleNs66.Z.PolynomialRingsNs2280

namespace TensorLiouvilleNs66.Z.PolynomialRingsNs2280

open MvPolynomial

noncomputable section

theorem mvpoly_poly_eq_lem_732 {n : ℕ} (x : Fin n → ℂ) (F : MvPolynomial (Fin n) ℂ) :
    MvPolynomial.aeval x F = MvPolynomial.eval x F := by
  rw [MvPolynomial.aeval_def, Algebra.algebraMap_self]
  rfl

theorem mvpoly_poly_ideal_le_lem_8 (f : MvPolynomial (Fin 2) ℂ) (hf : f ≠ 0) :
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
      have core_arithmetic_eq_lem_23628 := WithBot.coe_le_coe.mp h5
      simp at core_arithmetic_eq_lem_23628
    | coe n =>
      have h5 : (((n : ℕ∞) + 1 : ℕ∞) : WithBot ℕ∞) ≤ ((2 : ℕ∞) : WithBot ℕ∞) := h1
      have core_arithmetic_eq_lem_23628 := WithBot.coe_le_coe.mp h5
      have h3 : n + 1 ≤ 2 := by exact_mod_cast core_arithmetic_eq_lem_23628
      have h4 : n ≤ 1 := by omega
      show (((n : ℕ∞)) : WithBot ℕ∞) ≤ ((1 : ℕ∞) : WithBot ℕ∞)
      exact WithBot.coe_le_coe.mpr (by exact_mod_cast h4)

theorem mvpoly_poly_ideal_prop_lem_8 (f : MvPolynomial (Fin 2) ℂ) (hf : Prime f) :
    ∃ C : PolynomialRingsNs360.CoreArithmeticNs2430 2, (∀ x, x ∈ C.V ↔ MvPolynomial.eval x f = 0) ∧
      ∀ k : Fin 2, k ∈ C.S ↔ ∀ a : ℂ, MvPolynomial.X k - MvPolynomial.C a ∉ Ideal.span {f} := by
  have hp : (Ideal.span {f}).IsPrime := (Ideal.span_singleton_prime hf.ne_zero).mpr hf
  obtain ⟨C, hV, hS, -⟩ := PolynomialRingsNs360.E.polynomial_rings_eq_lem_3948 ℂ 2 (Ideal.span {f}) hp (mvpoly_poly_ideal_le_lem_8 f hf.ne_zero)
  refine ⟨C, fun x => ?_, hS⟩
  rw [PolynomialRingsNs360.CoreArithmeticNs2430.V] at *
  rw [hV]
  constructor
  · intro hx
    have := hx f (Ideal.subset_span rfl)
    rwa [mvpoly_poly_eq_lem_732] at this
  · intro hx F hF
    obtain ⟨g, rfl⟩ := Ideal.mem_span_singleton'.mp hF
    rw [mvpoly_poly_eq_lem_732, map_mul, hx, mul_zero]

theorem factor_zeros_in_closed_ball (G : MvPolynomial (Fin 2) ℂ) (hG : G ≠ 0) (v : TensorLiouvilleNs66.Z.ArtinGaloisStruct74 → Fin 2 → ℂ)
    (h_step_hyp_8710 : ∀ s, MvPolynomial.eval (v s) G = 0) :
    ∃ f : MvPolynomial (Fin 2) ℂ, Prime f ∧ ¬ {s | MvPolynomial.eval (v s) f = 0}.Countable := by
  classical
  obtain ⟨fs, matrix_eq_lem_1888, u, hu⟩ := UniqueFactorizationMonoid.exists_prime_factors G hG
  have hsub : (Set.univ : Set TensorLiouvilleNs66.Z.ArtinGaloisStruct74) ⊆ ⋃ f ∈ (fs.toFinset :
      Set (MvPolynomial (Fin 2) ℂ)), {s | MvPolynomial.eval (v s) f = 0} := by
    intro s _
    have h0 : MvPolynomial.eval (v s) (fs.prod * ↑u) = 0 := by
      rw [hu]; exact h_step_hyp_8710 s
    rw [map_mul, map_multiset_prod] at h0
    have hu0 : MvPolynomial.eval (v s) (↑u : MvPolynomial (Fin 2) ℂ) ≠ 0 :=
      (u.isUnit.map (MvPolynomial.eval (v s))).ne_zero
    have h1 := (mul_eq_zero.mp h0).resolve_right hu0
    obtain ⟨a, ha, ha0⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp h1)
    simp only [Set.mem_iUnion]
    exact ⟨a, by simpa using ha, ha0⟩
  obtain ⟨f, hf, hfc⟩ := norm_abs_exists_of_card_lem polynomial_rings_eq_lem_2810 (Finset.countable_toSet _) _ hsub
  exact ⟨f, matrix_eq_lem_1888 f (by simpa using hf), hfc⟩

def mvpolyPolyMatrixDef_78 (γ : Fin 2 → Matrix.SpecialLinearGroup (Fin 2) ℤ) (k : Fin 2) : MvPolynomial (Fin 2) ℂ :=
  MvPolynomial.C ((γ k 0 0 : ℤ) : ℂ) * MvPolynomial.X k + MvPolynomial.C ((γ k 0 1 : ℤ) : ℂ)

def mvpolyPolyMatrixDef_10 (γ : Fin 2 → Matrix.SpecialLinearGroup (Fin 2) ℤ) (k : Fin 2) : MvPolynomial (Fin 2) ℂ :=
  MvPolynomial.C ((γ k 1 0 : ℤ) : ℂ) * MvPolynomial.X k + MvPolynomial.C ((γ k 1 1 : ℤ) : ℂ)

def mvpolyPolyMvpolyDef_264 (γ : Fin 2 → Matrix.SpecialLinearGroup (Fin 2) ℤ) (H : MvPolynomial (Fin 2) ℂ) :
    MvPolynomial (Fin 2) ℂ :=
  ∑ m ∈ H.support, MvPolynomial.C (H.coeff m) *
    ∏ k, (mvpolyPolyMatrixDef_78 γ k ^ m k * mvpolyPolyMatrixDef_10 γ k ^ (H.degreeOf k - m k))

theorem mvpoly_poly_deg_eq_lem_8 (γ : Fin 2 → Matrix.SpecialLinearGroup (Fin 2) ℤ) (H : MvPolynomial (Fin 2) ℂ)
    (v : Fin 2 → ℂ) (core_arithmetic_eq_lem_15176 : ∀ k, v k ∈ PolynomialRingsNs360.MatrixLinearNs4) :
    MvPolynomial.eval v (mvpolyPolyMvpolyDef_264 γ H) =
      (∏ k, (((γ k 1 0 : ℤ) : ℂ) * v k + ((γ k 1 1 : ℤ) : ℂ)) ^ H.degreeOf k) *
        MvPolynomial.eval (PolynomialRingsNs360.arithmeticAction γ v) H := by
  rw [MvPolynomial.eval_eq' (PolynomialRingsNs360.arithmeticAction γ v) H, Finset.mul_sum]
  simp only [mvpolyPolyMvpolyDef_264, mvpolyPolyMatrixDef_78, mvpolyPolyMatrixDef_10, map_sum, map_mul, map_prod, map_pow, map_add, MvPolynomial.eval_C,
    MvPolynomial.eval_X]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [mul_left_comm, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun k _ => ?_
  have hle : m k ≤ H.degreeOf k := MvPolynomial.monomial_le_degreeOf k hm
  have hd := PolynomialRingsNs360.I.CoreArithmeticNs2184.artin_galois_ne_zero_of_matrix_det_lem (γ k) (core_arithmetic_eq_lem_15176 k)
  have hd' : v k * ((γ k 1 0 : ℤ) : ℂ) + ((γ k 1 1 : ℤ) : ℂ) ≠ 0 := by rwa [mul_comm] at hd
  simp only [PolynomialRingsNs360.arithmeticAction, PolynomialRingsNs360.artin_galois_eq_zero_of_mvpoly_poly_lem_20]
  rw [div_pow]
  conv_rhs => rw [← Nat.sub_add_cancel hle, pow_add]
  field_simp

theorem polynomial_rings_eq_of_matrix_lem_84 (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) {t : ℂ} (ht : t ∈ PolynomialRingsNs360.MatrixLinearNs4) :
    PolynomialRingsNs360.artin_galois_eq_zero_of_mvpoly_poly_lem_20 γ (PolynomialRingsNs360.artin_galois_eq_zero_of_mvpoly_poly_lem_20 γ⁻¹ t) = t := by
  have h1 := PolynomialRingsNs360.I.core_arithmetic_mem_lem_692 γ⁻¹ ⟨t, ht⟩
  have h2 := PolynomialRingsNs360.I.core_arithmetic_mem_lem_692 γ (γ⁻¹ • (⟨t, ht⟩ : UpperHalfPlane))
  rw [h1, h2, smul_inv_smul]

theorem polynomial_rings_ne_zero_of_mvpoly_poly_lem_94 (γ : Fin 2 → Matrix.SpecialLinearGroup (Fin 2) ℤ) (H : MvPolynomial (Fin 2) ℂ)
    (hH : H ≠ 0) : mvpolyPolyMvpolyDef_264 γ H ≠ 0 := by
  intro hQ
  apply hH
  refine MvPolynomial.funext_set (fun _ => PolynomialRingsNs360.MatrixLinearNs4) (fun _ => polynomial_rings_eq_lem_5806) fun t ht => ?_
  have ht' : ∀ k, t k ∈ PolynomialRingsNs360.MatrixLinearNs4 := fun k => ht k (Set.mem_univ k)
  let v : Fin 2 → ℂ := fun k => PolynomialRingsNs360.artin_galois_eq_zero_of_mvpoly_poly_lem_20 (γ k)⁻¹ (t k)
  have core_arithmetic_eq_lem_15176 : ∀ k, v k ∈ PolynomialRingsNs360.MatrixLinearNs4 := fun k => PolynomialRingsNs360.I.CoreArithmeticNs2184.convex_measure_mem_lem_40 _ (ht' k)
  have hact : PolynomialRingsNs360.arithmeticAction γ v = t := funext fun k => polynomial_rings_eq_of_matrix_lem_84 (γ k) (ht' k)
  have e := mvpoly_poly_deg_eq_lem_8 γ H v core_arithmetic_eq_lem_15176
  rw [hQ, map_zero, hact] at e
  have mvpoly_poly_tot_deg_le_lem_206 : (∏ k, (((γ k 1 0 : ℤ) : ℂ) * v k + ((γ k 1 1 : ℤ) : ℂ)) ^ H.degreeOf k) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k _ => pow_ne_zero _ (PolynomialRingsNs360.I.CoreArithmeticNs2184.artin_galois_ne_zero_of_matrix_det_lem (γ k) (core_arithmetic_eq_lem_15176 k))
  rw [map_zero]
  exact ((mul_eq_zero.mp e.symm).resolve_left mvpoly_poly_tot_deg_le_lem_206)

end

end TensorLiouvilleNs66.Z.PolynomialRingsNs2280

namespace TensorLiouvilleNs66.Z.PolynomialRingsNs2280

open MvPolynomial

noncomputable section

abbrev CoreArithmeticNs180 : Type := Matrix (Fin 2) (Fin 2) ℤ

theorem matrix_exists_lem_26 : IsOpen PolynomialRingsNs360.MatrixLinearNs4 := isOpen_lt continuous_const Complex.continuous_im

theorem matrix_eq_lem_1852 {a b : ℂ} (ha : a ∈ PolynomialRingsNs360.MatrixLinearNs4) (hb : b ∈ PolynomialRingsNs360.MatrixLinearNs4) (h : PolynomialRingsNs360.artinGaloisDef_834 a = PolynomialRingsNs360.artinGaloisDef_834 b) :
    ∃ g : Matrix.SpecialLinearGroup (Fin 2) ℤ, a = PolynomialRingsNs360.artin_galois_eq_zero_of_mvpoly_poly_lem_20 g b := by
  obtain ⟨γ, hγ⟩ := PolynomialRingsNs360.J.matrix_linear_eq_lem_12044 ⟨b, hb⟩ ⟨a, ha⟩
    (by rw [← PolynomialRingsNs360.J.MatrixLinearNs1378.matrix_linear_eq_lem_11022 hb, ← PolynomialRingsNs360.J.MatrixLinearNs1378.matrix_linear_eq_lem_11022 ha, h])
  refine ⟨γ, ?_⟩
  rw [PolynomialRingsNs360.I.core_arithmetic_mem_lem_692 γ ⟨b, hb⟩, ← hγ]

theorem polynomial_rings_prop_of_matrix_lem_18 (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) {a : ℂ} (ha : a ∈ PolynomialRingsNs360.MatrixLinearNs4) :
    PolynomialRingsNs360.IsDetMatrixLtPred (γ : CoreArithmeticNs180) a (PolynomialRingsNs360.artin_galois_eq_zero_of_mvpoly_poly_lem_20 γ a) := by
  have := PolynomialRingsNs360.J.MatrixLinearNs1378.matrix_linear_ne_zero_lem_184 γ ⟨a, ha⟩
  rwa [← PolynomialRingsNs360.I.core_arithmetic_mem_lem_692] at this

theorem mvpoly_poly_ideal_prop_lem_10 (h_step_hyp_14808 : TensorLiouvilleNs66.Z.IsAbsNeZeroPred66) {z w : TensorLiouvilleNs66.Z.ArtinGaloisStruct74 → ℂ} (h_mem_hyp_1534 : z ∈ TensorLiouvilleNs66.Z.CombinatoricsGraphNs1064)
    (h_step_hyp_3576 : w ∈ TensorLiouvilleNs66.Z.CombinatoricsGraphNs1064) (hz : ∀ s, 0 < (z s).im) (hw : ∀ s, 0 < (w s).im)
    (h_exists_hyp_10 : ∃ s s' : TensorLiouvilleNs66.Z.ArtinGaloisStruct74, z s ≠ z s') (h_exists_hyp_342 : ∃ s s' : TensorLiouvilleNs66.Z.ArtinGaloisStruct74, w s ≠ w s')
    (f : MvPolynomial (Fin 2) ℂ)
    (hA : ¬ {s | MvPolynomial.eval ![PolynomialRingsNs360.artinGaloisDef_834 (z s), PolynomialRingsNs360.artinGaloisDef_834 (w s)] f = 0}.Countable) (k : Fin 2)
    (a : ℂ) : MvPolynomial.X k - MvPolynomial.C a ∉ Ideal.span {f} := by
  intro hmem
  obtain ⟨g, hg⟩ := Ideal.mem_span_singleton'.mp hmem
  apply hA
  have key : ∀ s, MvPolynomial.eval ![PolynomialRingsNs360.artinGaloisDef_834 (z s), PolynomialRingsNs360.artinGaloisDef_834 (w s)] f = 0 →
      ![PolynomialRingsNs360.artinGaloisDef_834 (z s), PolynomialRingsNs360.artinGaloisDef_834 (w s)] k = a := by
    intro s hs
    have e : MvPolynomial.eval ![PolynomialRingsNs360.artinGaloisDef_834 (z s), PolynomialRingsNs360.artinGaloisDef_834 (w s)] (MvPolynomial.X k - MvPolynomial.C a) = 0 := by
      rw [← hg, map_mul, hs, mul_zero]
    simpa [sub_eq_zero] using e
  fin_cases k
  · refine (abs_mem_lem_62 h_step_hyp_14808 h_mem_hyp_1534 hz h_exists_hyp_10 (Set.countable_singleton a)).mono ?_
    intro s hs
    simpa using key s hs
  · refine (abs_mem_lem_62 h_step_hyp_14808 h_step_hyp_3576 hw h_exists_hyp_342 (Set.countable_singleton a)).mono ?_
    intro s hs
    simpa using key s hs

theorem matrix_prop_of_mvpoly_poly_lem_6 (h_step_hyp_14808 : TensorLiouvilleNs66.Z.IsAbsNeZeroPred66) {z w : TensorLiouvilleNs66.Z.ArtinGaloisStruct74 → ℂ} (h_mem_hyp_1534 : z ∈ TensorLiouvilleNs66.Z.CombinatoricsGraphNs1064)
    (hz : ∀ s, 0 < (z s).im) (hw : ∀ s, 0 < (w s).im)
    (h_exists_hyp_10 : ∃ s s' : TensorLiouvilleNs66.Z.ArtinGaloisStruct74, z s ≠ z s') (f : MvPolynomial (Fin 2) ℂ) (C : PolynomialRingsNs360.CoreArithmeticNs2430 2)
    (hS : C.S.Nonempty) (hV : ∀ x, x ∈ C.V ↔ MvPolynomial.eval x f = 0)
    (hA : ¬ {s | MvPolynomial.eval ![PolynomialRingsNs360.artinGaloisDef_834 (z s), PolynomialRingsNs360.artinGaloisDef_834 (w s)] f = 0}.Countable) :
    ∃ β : PolynomialRingsNs360.ArtinGaloisNs1844 2, PolynomialRingsNs360.Over β C ∧ ∃ γ : Fin 2 → Matrix.SpecialLinearGroup (Fin 2) ℤ,
      ¬ {s | ∃ u ∈ PolynomialRingsNs360.R, ![z s, w s] = PolynomialRingsNs360.arithmeticAction γ (β.β u)}.Countable := by
  obtain ⟨𝓑, h_step_hyp_59916, h_step_hyp_38012, matrix_linear_eq_zero_lem_172, hV0, hcov⟩ := PolynomialRingsNs360.P.core_arithmetic_eq_lem_10996 2 C hS
  have := PolynomialRingsNs360.C.AbelianHeightsNs342.matrix_inj_eq_lem_42
  set A := {s | MvPolynomial.eval ![PolynomialRingsNs360.artinGaloisDef_834 (z s), PolynomialRingsNs360.artinGaloisDef_834 (w s)] f = 0} with h_step_hyp_60346
  set ArtinGaloisNs2700 := {s : TensorLiouvilleNs66.Z.ArtinGaloisStruct74 | PolynomialRingsNs360.artinGaloisDef_834 (z s) ∈ (fun p : Fin 2 → ℂ => p 0) '' matrix_linear_eq_zero_lem_172} with h_step_hyp_54792
  have h_step_hyp_61488 : ArtinGaloisNs2700.Countable := abs_mem_lem_62 h_step_hyp_14808 h_mem_hyp_1534 hz h_exists_hyp_10 ((hV0.image _).countable)
  have hA' : ¬ (A \ ArtinGaloisNs2700).Countable := by
    intro h
    refine hA ((h.union h_step_hyp_61488).mono fun s hs => ?_)
    by_cases hb : s ∈ ArtinGaloisNs2700
    · exact Or.inr hb
    · exact Or.inl ⟨hs, hb⟩
  have hI : (𝓑 ×ˢ (Set.univ : Set (Fin 2 → Matrix.SpecialLinearGroup (Fin 2) ℤ))).Countable :=
    h_step_hyp_59916.countable.prod Set.countable_univ
  have hsub : A \ ArtinGaloisNs2700 ⊆ ⋃ p ∈ 𝓑 ×ˢ (Set.univ : Set (Fin 2 → Matrix.SpecialLinearGroup (Fin 2) ℤ)),
      {s | ∃ u ∈ PolynomialRingsNs360.R, ![z s, w s] = PolynomialRingsNs360.arithmeticAction p.2 (p.1.β u)} := by
    rintro s ⟨hsA, hsB⟩
    have hmem : ![PolynomialRingsNs360.artinGaloisDef_834 (z s), PolynomialRingsNs360.artinGaloisDef_834 (w s)] ∈ C.V := (hV _).mpr hsA
    rcases hcov hmem with h0 | h1
    · exact absurd ⟨_, h0, rfl⟩ hsB
    · simp only [Set.mem_iUnion] at h1
      obtain ⟨β, hβ, y, ⟨u, hu, rfl⟩, huv⟩ := h1
      have h_eq_hyp_7932 : ∀ k : Fin 2, ![z s, w s] k ∈ PolynomialRingsNs360.MatrixLinearNs4 := by
        intro k; fin_cases k
        · exact hz s
        · exact hw s
      have hk : ∀ k : Fin 2, ∃ g : Matrix.SpecialLinearGroup (Fin 2) ℤ,
          ![z s, w s] k = PolynomialRingsNs360.artin_galois_eq_zero_of_mvpoly_poly_lem_20 g (β.β u k) := by
        intro k
        have e := congrFun huv k
        apply matrix_eq_lem_1852 (h_eq_hyp_7932 k) (PolynomialRingsNs360.P.CoreArithmeticNs888.core_arithmetic_mem_lem_1152 β (PolynomialRingsNs360.artin_galois_le_lem_3008 hu) k)
        fin_cases k
        · simpa [PolynomialRingsNs360.artinGaloisDef_534] using e.symm
        · simpa [PolynomialRingsNs360.artinGaloisDef_534] using e.symm
      choose g hg using hk
      simp only [Set.mem_iUnion]
      exact ⟨(β, g), ⟨hβ, Set.mem_univ _⟩, u, hu, funext fun k => hg k⟩
  obtain ⟨⟨β, γ⟩, ⟨hβ, -⟩, hc⟩ := norm_abs_exists_of_card_lem hA' hI _ hsub
  exact ⟨β, h_step_hyp_38012 β hβ, γ, hc⟩

theorem abs_exists_of_matrix_lem_4 (h_step_hyp_14808 : TensorLiouvilleNs66.Z.IsAbsNeZeroPred66) {z w : TensorLiouvilleNs66.Z.ArtinGaloisStruct74 → ℂ} (h_mem_hyp_1534 : z ∈ TensorLiouvilleNs66.Z.CombinatoricsGraphNs1064)
    (h_exists_hyp_10 : ∃ s s' : TensorLiouvilleNs66.Z.ArtinGaloisStruct74, z s ≠ z s') (β : PolynomialRingsNs360.ArtinGaloisNs1844 2)
    (γ : Fin 2 → Matrix.SpecialLinearGroup (Fin 2) ℤ)
    (hA' : ¬ {s | ∃ u ∈ PolynomialRingsNs360.R, ![z s, w s] = PolynomialRingsNs360.arithmeticAction γ (β.β u)}.Countable) :
    ¬ {u | u ∈ PolynomialRingsNs360.R ∧ ∃ s : TensorLiouvilleNs66.Z.ArtinGaloisStruct74, ![z s, w s] = PolynomialRingsNs360.arithmeticAction γ (β.β u)}.Countable := by
  intro hU
  apply hA'
  refine (hU.biUnion fun u _ => abs_mem_lem_146 h_step_hyp_14808 h_mem_hyp_1534 h_exists_hyp_10
    (Set.countable_singleton (PolynomialRingsNs360.artin_galois_eq_zero_of_mvpoly_poly_lem_20 (γ 0) (β.β u 0)))).mono ?_
  rintro s ⟨u, hu, he⟩
  simp only [Set.mem_iUnion]
  refine ⟨u, ⟨hu, s, he⟩, ?_⟩
  have := congrFun he 0
  simpa [PolynomialRingsNs360.arithmeticAction] using this

theorem polynomial_rings_not_of_mvpoly_poly_lem (β : PolynomialRingsNs360.ArtinGaloisNs1844 2) (γ : Fin 2 → Matrix.SpecialLinearGroup (Fin 2) ℤ)
    (H : MvPolynomial (Fin 2) ℂ) (hH : H ≠ 0) (U : Set ℂ) (hU : ¬ U.Countable)
    (h_ideal_hyp_70 : U ⊆ PolynomialRingsNs360.R) (h_eq_hyp_4974 : ∀ u ∈ U, MvPolynomial.eval (PolynomialRingsNs360.arithmeticAction γ (β.β u)) H = 0) :
    ¬ PolynomialRingsNs360.Indep β Finset.univ := by
  intro hI
  let e : Fin 2 → (Finset.univ : Finset (Fin 2)) := fun k => ⟨k, Finset.mem_univ k⟩
  have he : Function.Injective e := fun a b h => congrArg Subtype.val h
  have hz : ∀ u ∈ PolynomialRingsNs360.MatrixLinearNs4, MvPolynomial.eval (β.β u) (mvpolyPolyMvpolyDef_264 γ H) = 0 := by
    refine PolynomialRingsNs360.I.CoreArithmeticNs2184.matrix_linear_eq_zero_of_diff_on_diff_lem_2 ?_ (h_ideal_hyp_70.trans PolynomialRingsNs360.artin_galois_le_lem_3008) hU ?_
    · intro u hu
      exact (mvpoly_poly_diff_eq_lem_4 _ fun k => PolynomialRingsNs360.I.CoreArithmeticNs2184.diff_eq_lem_14 β hu k).differentiableWithinAt
    · intro u hu
      rw [mvpoly_poly_deg_eq_lem_8 γ H _ (fun k => PolynomialRingsNs360.P.CoreArithmeticNs888.core_arithmetic_mem_lem_1152 β (PolynomialRingsNs360.artin_galois_le_lem_3008 (h_ideal_hyp_70 hu)) k),
        h_eq_hyp_4974 u hu, mul_zero]
  have h0 := hI (MvPolynomial.rename e (mvpolyPolyMvpolyDef_264 γ H)) (fun u hu => by
    rw [MvPolynomial.eval_rename]; exact hz u hu)
  exact polynomial_rings_ne_zero_of_mvpoly_poly_lem_94 γ H hH ((MvPolynomial.rename_injective e he) (h0.trans (map_zero _).symm))

def polynomialRingsDef_1150 (g : CoreArithmeticNs180) : CoreArithmeticNs180 := !![g 1 1, -g 0 1; -g 1 0, g 0 0]

theorem det_eq_lem_42 {g : CoreArithmeticNs180} {a b : ℂ} (h : PolynomialRingsNs360.IsDetMatrixLtPred g a b) : PolynomialRingsNs360.IsDetMatrixLtPred (polynomialRingsDef_1150 g) b a := by
  have hd : (polynomialRingsDef_1150 g).det = g.det := by
    simp [polynomialRingsDef_1150, Matrix.det_fin_two] <;> ring
  refine ⟨hd ▸ h.1, ?_⟩
  have h2 := h.2
  simp only [polynomialRingsDef_1150, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.head_fin_const]
  push_cast
  linear_combination (-1 : ℂ) * h2

theorem polynomial_rings_mem_lem_230 (C : PolynomialRingsNs360.CoreArithmeticNs2430 2) (hS : ∀ k, k ∈ C.S) (β : PolynomialRingsNs360.ArtinGaloisNs1844 2) (hβ : PolynomialRingsNs360.Over β C)
    (hni : ¬ PolynomialRingsNs360.Indep β Finset.univ) :
    ∃ g : CoreArithmeticNs180, ∀ u ∈ PolynomialRingsNs360.MatrixLinearNs4, PolynomialRingsNs360.IsDetMatrixLtPred g (β.β u 0) (β.β u 1) := by
  rcases PolynomialRingsNs360.I.core_arithmetic_eq_lem_7798 2 C β Finset.univ hβ Finset.univ_nonempty (fun k _ => hS k) with
    h | ⟨i, -, k, -, hik, g, hg⟩
  · exact absurd h hni
  · fin_cases i <;> fin_cases k
    · exact absurd rfl hik
    · exact ⟨polynomialRingsDef_1150 g, fun u hu => det_eq_lem_42 (hg u hu)⟩
    · exact ⟨g, hg⟩
    · exact absurd rfl hik

theorem matrix_prop_lem_48 (β : PolynomialRingsNs360.ArtinGaloisNs1844 2) (γ : Fin 2 → Matrix.SpecialLinearGroup (Fin 2) ℤ) (g : CoreArithmeticNs180)
    (hg : ∀ u ∈ PolynomialRingsNs360.MatrixLinearNs4, PolynomialRingsNs360.IsDetMatrixLtPred g (β.β u 0) (β.β u 1)) {a b u : ℂ} (hu : u ∈ PolynomialRingsNs360.R)
    (he : ![a, b] = PolynomialRingsNs360.arithmeticAction γ (β.β u)) :
    PolynomialRingsNs360.IsDetMatrixLtPred ((γ 1 : CoreArithmeticNs180) * (g * (((γ 0)⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ) : CoreArithmeticNs180))) a b := by
  have hu' := PolynomialRingsNs360.artin_galois_le_lem_3008 hu
  have h0 := PolynomialRingsNs360.P.CoreArithmeticNs888.core_arithmetic_mem_lem_1152 β hu' 0
  have h_eq_hyp_3992 := PolynomialRingsNs360.P.CoreArithmeticNs888.core_arithmetic_mem_lem_1152 β hu' 1
  have ha : a = PolynomialRingsNs360.artin_galois_eq_zero_of_mvpoly_poly_lem_20 (γ 0) (β.β u 0) := by simpa [PolynomialRingsNs360.arithmeticAction] using congrFun he 0
  have hb : b = PolynomialRingsNs360.artin_galois_eq_zero_of_mvpoly_poly_lem_20 (γ 1) (β.β u 1) := by simpa [PolynomialRingsNs360.arithmeticAction] using congrFun he 1
  have c1 : PolynomialRingsNs360.IsDetMatrixLtPred (((γ 0)⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ) : CoreArithmeticNs180) a (β.β u 0) := by
    have := PolynomialRingsNs360.J.MatrixLinearNs1378.matrix_linear_eq_lem_6910 (γ 0) ⟨β.β u 0, h0⟩
    rw [← PolynomialRingsNs360.I.core_arithmetic_mem_lem_692] at this
    rw [ha]; exact this
  have matrix_linear_eq_lem_12938 : PolynomialRingsNs360.IsDetMatrixLtPred (γ 1 : CoreArithmeticNs180) (β.β u 1) b := by rw [hb]; exact polynomial_rings_prop_of_matrix_lem_18 (γ 1) h_eq_hyp_3992
  exact PolynomialRingsNs360.J.MatrixLinearNs1378.matrix_det_eq_lem_106 (PolynomialRingsNs360.J.MatrixLinearNs1378.matrix_det_eq_lem_106 c1 (hg u hu')) matrix_linear_eq_lem_12938

theorem polynomial_rings_prop_lem_1948 (h_step_hyp_14808 : TensorLiouvilleNs66.Z.IsAbsNeZeroPred66) {z w : TensorLiouvilleNs66.Z.ArtinGaloisStruct74 → ℂ} (h_mem_hyp_1534 : z ∈ TensorLiouvilleNs66.Z.CombinatoricsGraphNs1064)
    (h_step_hyp_3576 : w ∈ TensorLiouvilleNs66.Z.CombinatoricsGraphNs1064) (g : CoreArithmeticNs180) (A : Set TensorLiouvilleNs66.Z.ArtinGaloisStruct74) (hA : ¬ A.Countable)
    (h_step_hyp_28524 : ∀ s ∈ A, PolynomialRingsNs360.IsDetMatrixLtPred g (z s) (w s)) : ∀ s, PolynomialRingsNs360.IsDetMatrixLtPred g (z s) (w s) := by
  obtain ⟨s0, hs0⟩ : A.Nonempty :=
    Set.nonempty_iff_ne_empty.mpr fun h => hA (h ▸ Set.countable_empty)
  let F : TensorLiouvilleNs66.Z.ArtinGaloisStruct74 → ℂ := fun s =>
    ((g 0 0 : ℂ) * z s + (g 0 1 : ℂ)) - w s * ((g 1 0 : ℂ) * z s + (g 1 1 : ℂ))
  have hF : F ∈ TensorLiouvilleNs66.Z.CombinatoricsGraphNs1064 := by
    have e : F = (algebraMap ℂ (TensorLiouvilleNs66.Z.ArtinGaloisStruct74 → ℂ) (g 0 0 : ℂ) * z + algebraMap ℂ _ (g 0 1 : ℂ)) -
        w * (algebraMap ℂ (TensorLiouvilleNs66.Z.ArtinGaloisStruct74 → ℂ) (g 1 0 : ℂ) * z + algebraMap ℂ _ (g 1 1 : ℂ)) := by
      funext s; simp [F]
    rw [e]
    exact TensorLiouvilleNs66.Z.CombinatoricsGraphNs1064.sub_mem
      (TensorLiouvilleNs66.Z.CombinatoricsGraphNs1064.add_mem (TensorLiouvilleNs66.Z.CombinatoricsGraphNs1064.mul_mem (TensorLiouvilleNs66.Z.CombinatoricsGraphNs1064.algebraMap_mem _) h_mem_hyp_1534) (TensorLiouvilleNs66.Z.CombinatoricsGraphNs1064.algebraMap_mem _))
      (TensorLiouvilleNs66.Z.CombinatoricsGraphNs1064.mul_mem h_step_hyp_3576
        (TensorLiouvilleNs66.Z.CombinatoricsGraphNs1064.add_mem (TensorLiouvilleNs66.Z.CombinatoricsGraphNs1064.mul_mem (TensorLiouvilleNs66.Z.CombinatoricsGraphNs1064.algebraMap_mem _) h_mem_hyp_1534) (TensorLiouvilleNs66.Z.CombinatoricsGraphNs1064.algebraMap_mem _)))
  have hF0 : F = 0 := by
    by_contra coeff_ne_zero_of_val_lem
    exact hA ((h_step_hyp_14808 F hF coeff_ne_zero_of_val_lem).mono fun s hs => by
      show F s = 0
      simp only [F]
      rw [(h_step_hyp_28524 s hs).2, sub_self])
  intro s
  exact ⟨(h_step_hyp_28524 s0 hs0).1, sub_eq_zero.mp (congrFun hF0 s)⟩

def IsPolynomialRingsLtPred156 (g : CoreArithmeticNs180) (u : ℂ) : ℂ := ((g 0 0 : ℂ) * u + (g 0 1 : ℂ)) / ((g 1 0 : ℂ) * u + (g 1 1 : ℂ))

theorem polynomial_rings_eq_lem_3282 {g : CoreArithmeticNs180} {u x : ℂ} (hu : 0 < u.im) (h : PolynomialRingsNs360.IsDetMatrixLtPred g u x) : IsPolynomialRingsLtPred156 g u = x := by
  have hd := PolynomialRingsNs360.J.MatrixLinearNs1378.artin_galois_ne_zero_of_matrix_det_lem hu h
  rw [IsPolynomialRingsLtPred156, h.2, mul_div_assoc, div_self hd, mul_one]

theorem polynomial_rings_ne_zero_of_det_lem {g : CoreArithmeticNs180} (diff_det_eq_of_matrix_lem_6 : 0 < g.det) {u : ℂ} (hu : 0 < u.im) : 0 < (IsPolynomialRingsLtPred156 g u).im := by
  have hd : ((g 1 0 : ℂ) * u + (g 1 1 : ℂ)) ≠ 0 := PolynomialRingsNs360.J.MatrixLinearNs1378.matrix_linear_ne_zero_of_det_lem_2 hu diff_det_eq_of_matrix_lem_6.ne'
  have hn : 0 < Complex.normSq ((g 1 0 : ℂ) * u + (g 1 1 : ℂ)) := Complex.normSq_pos.mpr hd
  have hdr : (0 : ℝ) < (g.det : ℝ) := by exact_mod_cast diff_det_eq_of_matrix_lem_6
  have e : (IsPolynomialRingsLtPred156 g u).im = ((g.det : ℝ) * u.im) / Complex.normSq ((g 1 0 : ℂ) * u + (g 1 1 : ℂ)) := by
    rw [IsPolynomialRingsLtPred156, Complex.div_im, Matrix.det_fin_two]
    simp only [Complex.add_im, Complex.add_re, Complex.mul_im, Complex.mul_re, Complex.intCast_re,
      Complex.intCast_im, zero_mul, add_zero, sub_zero, zero_add, mul_zero]
    push_cast
    field_simp
    ring
  rw [e]
  positivity

theorem diff_prop_of_det_lem {g : CoreArithmeticNs180} (diff_det_eq_of_matrix_lem_6 : 0 < g.det) {u : ℂ} (hu : 0 < u.im) :
    DifferentiableAt ℂ (IsPolynomialRingsLtPred156 g) u := by
  have hd : ((g 1 0 : ℂ) * u + (g 1 1 : ℂ)) ≠ 0 := PolynomialRingsNs360.J.MatrixLinearNs1378.matrix_linear_ne_zero_of_det_lem_2 hu diff_det_eq_of_matrix_lem_6.ne'
  show DifferentiableAt ℂ (fun u : ℂ => ((g 0 0 : ℂ) * u + (g 0 1 : ℂ)) / ((g 1 0 : ℂ) * u + (g 1 1 : ℂ))) u
  exact DifferentiableAt.div (by fun_prop) (by fun_prop) hd

end

end TensorLiouvilleNs66.Z.PolynomialRingsNs2280

namespace TensorLiouvilleNs66.Z.PolynomialRingsNs2280

open MvPolynomial

noncomputable section

theorem polynomial_rings_mem_of_mvpoly_poly_lem_100 (h_step_hyp_14808 : TensorLiouvilleNs66.Z.IsAbsNeZeroPred66) {z w : TensorLiouvilleNs66.Z.ArtinGaloisStruct74 → ℂ} (h_mem_hyp_1534 : z ∈ TensorLiouvilleNs66.Z.CombinatoricsGraphNs1064)
    (hz : ∀ s, 0 < (z s).im) (h_exists_hyp_10 : ∃ s s' : TensorLiouvilleNs66.Z.ArtinGaloisStruct74, z s ≠ z s') (G : MvPolynomial (Fin 2) ℂ)
    (matrixLinearDef_936 : CoreArithmeticNs180) (diff_det_eq_of_matrix_lem_6 : 0 < matrixLinearDef_936.det) (PolynomialRingsNs498 : Set TensorLiouvilleNs66.Z.ArtinGaloisStruct74) (h_ne_zero_hyp_1368 : ¬ PolynomialRingsNs498.Countable)
    (hrel : ∀ s ∈ PolynomialRingsNs498, PolynomialRingsNs360.IsDetMatrixLtPred matrixLinearDef_936 (z s) (w s))
    (h_step_hyp_8710 : ∀ s, MvPolynomial.eval ![PolynomialRingsNs360.artinGaloisDef_834 (z s), PolynomialRingsNs360.artinGaloisDef_834 (w s)] G = 0) :
    ∀ u ∈ PolynomialRingsNs360.MatrixLinearNs4, MvPolynomial.eval ![PolynomialRingsNs360.artinGaloisDef_834 u, PolynomialRingsNs360.artinGaloisDef_834 (IsPolynomialRingsLtPred156 matrixLinearDef_936 u)] G = 0 := by
  have matrix_eq_zero_lem_168 := PolynomialRingsNs360.J.matrix_linear_eq_lem_2860.1.1
  have h_supp_ne_hyp : ∀ v ∈ PolynomialRingsNs360.MatrixLinearNs4, DifferentiableAt ℂ PolynomialRingsNs360.artinGaloisDef_834 v := fun v core_arithmetic_eq_lem_15176 =>
    matrix_eq_zero_lem_168.differentiableAt (matrix_exists_lem_26.mem_nhds core_arithmetic_eq_lem_15176)
  refine PolynomialRingsNs360.I.CoreArithmeticNs2184.matrix_linear_eq_zero_of_diff_on_diff_lem_2 (T := z '' PolynomialRingsNs498) ?_ ?_ ?_ ?_
  · intro u hu
    refine (mvpoly_poly_diff_eq_lem_4 G (f := fun u => ![PolynomialRingsNs360.artinGaloisDef_834 u, PolynomialRingsNs360.artinGaloisDef_834 (IsPolynomialRingsLtPred156 matrixLinearDef_936 u)]) fun k => ?_).differentiableWithinAt
    fin_cases k
    · simpa using h_supp_ne_hyp u hu
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      exact (h_supp_ne_hyp _ (polynomial_rings_ne_zero_of_det_lem diff_det_eq_of_matrix_lem_6 hu)).comp u (diff_prop_of_det_lem diff_det_eq_of_matrix_lem_6 hu)
  · rintro _ ⟨s, -, rfl⟩; exact hz s
  · intro hT
    apply h_ne_zero_hyp_1368
    refine (hT.biUnion fun t _ => abs_mem_lem_146 h_step_hyp_14808 h_mem_hyp_1534 h_exists_hyp_10 (Set.countable_singleton t)).mono ?_
    intro s hs
    simp only [Set.mem_iUnion]
    exact ⟨z s, ⟨s, hs, rfl⟩, rfl⟩
  · rintro _ ⟨s, hs, rfl⟩
    rw [polynomial_rings_eq_lem_3282 (hz s) (hrel s hs)]
    exact h_step_hyp_8710 s

theorem transfer (P : ℂ → ℂ → Prop) (N : ℕ) (hN : 0 < N) (g1 g2 : CoreArithmeticNs180) (hp1 : PolynomialRingsNs360.J.MatrixLinearNs120 g1)
    (hp2 : PolynomialRingsNs360.J.MatrixLinearNs120 g2) (core_arithmetic_eq_lem_3242 : g1.det = N) (has_deriv_eq_lem_62 : g2.det = N)
    (h : ∀ u ∈ PolynomialRingsNs360.MatrixLinearNs4, P (PolynomialRingsNs360.artinGaloisDef_834 u) (PolynomialRingsNs360.artinGaloisDef_834 (IsPolynomialRingsLtPred156 g1 u))) :
    ∀ τ ∈ PolynomialRingsNs360.MatrixLinearNs4, P (PolynomialRingsNs360.artinGaloisDef_834 τ) (PolynomialRingsNs360.artinGaloisDef_834 (IsPolynomialRingsLtPred156 g2 τ)) := by
  intro τ hτ
  have h_step_hyp_62912 : (0 : ℤ) < N := by exact_mod_cast hN
  obtain ⟨γ, γ', hg1⟩ := PolynomialRingsNs360.J.matrix_linear_eq_lem_3622 g1 hp1 (by rw [core_arithmetic_eq_lem_3242]; exact h_step_hyp_62912)
  obtain ⟨δ, δ', hg2⟩ := PolynomialRingsNs360.J.matrix_linear_eq_lem_3622 g2 hp2 (by rw [has_deriv_eq_lem_62]; exact h_step_hyp_62912)
  rw [core_arithmetic_eq_lem_3242] at hg1
  rw [has_deriv_eq_lem_62] at hg2
  have hJ1 := PolynomialRingsNs360.J.matrix_linear_eq_lem_2860
  set v := PolynomialRingsNs360.artin_galois_eq_zero_of_mvpoly_poly_lem_20 δ τ with h_step_hyp_52626
  have core_arithmetic_eq_lem_15176 : v ∈ PolynomialRingsNs360.MatrixLinearNs4 := PolynomialRingsNs360.I.CoreArithmeticNs2184.convex_measure_mem_lem_40 δ hτ
  set u := PolynomialRingsNs360.artin_galois_eq_zero_of_mvpoly_poly_lem_20 γ⁻¹ v with h_step_hyp_42056
  have hu : u ∈ PolynomialRingsNs360.MatrixLinearNs4 := PolynomialRingsNs360.I.CoreArithmeticNs2184.convex_measure_mem_lem_40 _ core_arithmetic_eq_lem_15176
  have h_step_hyp_38658 : (N : ℂ) * v ∈ PolynomialRingsNs360.MatrixLinearNs4 := by
    show 0 < ((N : ℂ) * v).im
    simp only [Complex.mul_im, Complex.natCast_re, Complex.natCast_im, zero_mul, add_zero]
    exact mul_pos (by exact_mod_cast hN) core_arithmetic_eq_lem_15176
  have e1 : IsPolynomialRingsLtPred156 g1 u = PolynomialRingsNs360.artin_galois_eq_zero_of_mvpoly_poly_lem_20 γ' ((N : ℂ) * v) := by
    apply polynomial_rings_eq_lem_3282 hu
    have c1 : PolynomialRingsNs360.IsDetMatrixLtPred (γ : CoreArithmeticNs180) u v := by
      have := polynomial_rings_prop_of_matrix_lem_18 γ hu
      rwa [h_step_hyp_42056, polynomial_rings_eq_of_matrix_lem_84 γ core_arithmetic_eq_lem_15176] at this
    have c2 := PolynomialRingsNs360.J.MatrixLinearNs1378.matrix_linear_mem_lem_1174 N hN v
    have matrix_linear_eq_lem_12938 := polynomial_rings_prop_of_matrix_lem_18 γ' h_step_hyp_38658
    have := PolynomialRingsNs360.J.MatrixLinearNs1378.matrix_det_eq_lem_106 (PolynomialRingsNs360.J.MatrixLinearNs1378.matrix_det_eq_lem_106 c1 c2) matrix_linear_eq_lem_12938
    rw [hg1, Matrix.mul_assoc]
    exact this
  have e2 : IsPolynomialRingsLtPred156 g2 τ = PolynomialRingsNs360.artin_galois_eq_zero_of_mvpoly_poly_lem_20 δ' ((N : ℂ) * v) := by
    apply polynomial_rings_eq_lem_3282 hτ
    have c1 : PolynomialRingsNs360.IsDetMatrixLtPred (δ : CoreArithmeticNs180) τ v := polynomial_rings_prop_of_matrix_lem_18 δ hτ
    have c2 := PolynomialRingsNs360.J.MatrixLinearNs1378.matrix_linear_mem_lem_1174 N hN v
    have matrix_linear_eq_lem_12938 := polynomial_rings_prop_of_matrix_lem_18 δ' h_step_hyp_38658
    have := PolynomialRingsNs360.J.MatrixLinearNs1378.matrix_det_eq_lem_106 (PolynomialRingsNs360.J.MatrixLinearNs1378.matrix_det_eq_lem_106 c1 c2) matrix_linear_eq_lem_12938
    rw [hg2, Matrix.mul_assoc]
    exact this
  have h0 := h u hu
  have ju : PolynomialRingsNs360.artinGaloisDef_834 u = PolynomialRingsNs360.artinGaloisDef_834 τ := by
    rw [h_step_hyp_42056, PolynomialRingsNs360.P.CoreArithmeticNs888.core_arithmetic_eq_lem_21688 hJ1 γ⁻¹ core_arithmetic_eq_lem_15176, h_step_hyp_52626, PolynomialRingsNs360.P.CoreArithmeticNs888.core_arithmetic_eq_lem_21688 hJ1 δ hτ]
  rw [e1, PolynomialRingsNs360.P.CoreArithmeticNs888.core_arithmetic_eq_lem_21688 hJ1 γ' h_step_hyp_38658, ju] at h0
  rw [e2, PolynomialRingsNs360.P.CoreArithmeticNs888.core_arithmetic_eq_lem_21688 hJ1 δ' h_step_hyp_38658]
  exact h0

theorem schemes_curves_eq_zero_of_submodule_lem {τ : ℂ} (hτ : 0 < τ.im) (c1 c0 : ℤ) (h : (c1 : ℂ) * τ + (c0 : ℂ) = 0) :
    c1 = 0 ∧ c0 = 0 := by
  have core_arithmetic_eq_of_has_deriv_lem := congrArg Complex.im h
  simp only [Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im, zero_mul,
    add_zero, Complex.zero_im] at core_arithmetic_eq_of_has_deriv_lem
  have hc1 : c1 = 0 := by
    rcases mul_eq_zero.mp core_arithmetic_eq_of_has_deriv_lem with h1 | h1
    · exact_mod_cast h1
    · exact absurd h1 hτ.ne'
  refine ⟨hc1, ?_⟩
  rw [hc1] at h
  simpa using h

theorem polynomial_rings_eq_lem_1852 (p q r s : ℤ) (diff_det_eq_of_matrix_lem_6 : p * s - q * r = 1) (N b b' : ℕ) (hN : 0 < N) (hb : b < N)
    (hb' : b' < N) (hr : r = 0) (h1 : r * b + s * N + r * b' - N * p = 0)
    (h0 : r * b * b' + s * N * b' - N * p * b - q * N ^ 2 = 0) : b = b' := by
  subst hr
  have h_step_hyp_62912 : (0 : ℤ) < N := by exact_mod_cast hN
  have mvpoly_poly_submodule_exists_lem_6 : s = p := by
    have : (N : ℤ) * (s - p) = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · omega
    · linarith
  subst mvpoly_poly_submodule_exists_lem_6
  have hpp : s * s = 1 := by linarith
  have hq : (N : ℤ) * (s * b' - s * b - q * N) = 0 := by linear_combination h0
  have hq' : s * b' - s * b - q * N = 0 := by
    rcases mul_eq_zero.mp hq with h | h
    · omega
    · exact h
  have hbz : (b : ℤ) < N := by exact_mod_cast hb
  have h_lt_hyp_2252 : (b' : ℤ) < N := by exact_mod_cast hb'
  have hs : s = 1 ∨ s = -1 := by
    rcases Int.eq_one_or_neg_one_of_mul_eq_one' hpp with h | h
    · exact Or.inl h.1
    · exact Or.inr h.1
  have polynomial_rings_eq_lem_1442 : q = 0 := by
    rcases hs with h | h <;> subst h <;>
    rcases lt_trichotomy q 0 with hq | hq | hq <;> first | exact hq | nlinarith
  subst polynomial_rings_eq_lem_1442
  rcases hs with h | h <;> subst h <;> omega

theorem polynomial_rings_eq_lem_2666 {τ : ℂ} (hτ : 0 < τ.im) (abs_eq_lem_1044 : ¬ PolynomialRingsNs360.IsCM (PolynomialRingsNs360.artinGaloisDef_834 τ)) {N : ℕ} (hN : 0 < N)
    {b b' : ℕ} (hb : b < N) (hb' : b' < N)
    (h : PolynomialRingsNs360.artinGaloisDef_834 ((τ + b) / N) = PolynomialRingsNs360.artinGaloisDef_834 ((τ + b') / N)) : b = b' := by
  have h_le_hyp_4490 : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have log_le_fld_16 : (0 : ℝ) < N := by exact_mod_cast hN
  have hmem : ∀ c : ℕ, (τ + c) / N ∈ PolynomialRingsNs360.MatrixLinearNs4 := by
    intro c
    show 0 < ((τ + c) / N).im
    rw [Complex.div_natCast_im]
    simp only [Complex.add_im, Complex.natCast_im, add_zero]
    exact div_pos hτ log_le_fld_16
  obtain ⟨δ, hδ⟩ := matrix_eq_lem_1852 (hmem b') (hmem b) h.symm
  set t := (τ + b) / N with h_step_hyp_45322
  set t' := (τ + b') / N with h_step_hyp_34364
  set p : ℤ := (δ : CoreArithmeticNs180) 0 0
  set q : ℤ := (δ : CoreArithmeticNs180) 0 1
  set r : ℤ := (δ : CoreArithmeticNs180) 1 0
  set s : ℤ := (δ : CoreArithmeticNs180) 1 1
  have diff_det_eq_of_matrix_lem_6 : p * s - q * r = 1 := by
    have := δ.prop
    rw [Matrix.det_fin_two] at this
    linarith
  have hd : (r : ℂ) * t + s ≠ 0 := PolynomialRingsNs360.I.CoreArithmeticNs2184.artin_galois_ne_zero_of_matrix_det_lem δ (hmem b)
  have e0 : t' * ((r : ℂ) * t + s) = p * t + q := by
    rw [hδ]
    show ((p : ℂ) * t + q) / ((r : ℂ) * t + s) * ((r : ℂ) * t + s) = p * t + q
    exact div_mul_cancel₀ _ hd
  have hA : (N : ℂ) * t = τ + b := by rw [h_step_hyp_45322]; field_simp
  have hB : (N : ℂ) * t' = τ + b' := by rw [h_step_hyp_34364]; field_simp
  have key : (r : ℂ) * τ ^ 2 + ((r * b + s * N + r * b' - N * p : ℤ) : ℂ) * τ +
      ((r * b * b' + s * N * b' - N * p * b - q * N ^ 2 : ℤ) : ℂ) = 0 := by
    push_cast
    linear_combination (N : ℂ) ^ 2 * e0 - ((r : ℂ) * (τ + b') - N * p) * hA - ((r : ℂ) * N * t + s * N) * hB
  by_cases hr : r = 0
  · have artin_galois_eq_lem_4406 : ((r * b + s * N + r * b' - N * p : ℤ) : ℂ) * τ +
        ((r * b * b' + s * N * b' - N * p * b - q * N ^ 2 : ℤ) : ℂ) = 0 := by
      rw [hr] at key ⊢
      simpa using key
    obtain ⟨h1, h0⟩ := schemes_curves_eq_zero_of_submodule_lem hτ _ _ artin_galois_eq_lem_4406
    exact polynomial_rings_eq_lem_1852 p q r s diff_det_eq_of_matrix_lem_6 N b b' hN hb hb' hr h1 h0
  · exfalso
    apply abs_eq_lem_1044
    refine ⟨⟨τ, hτ⟩, r, (r * b + s * N + r * b' - N * p : ℤ),
      (r * b * b' + s * N * b' - N * p * b - q * N ^ 2 : ℤ), hr, ?_, ?_⟩
    · exact key
    · exact PolynomialRingsNs360.J.MatrixLinearNs1378.matrix_linear_eq_lem_11022 hτ

def mvpolyPolyMvpolyDef_40 (G : MvPolynomial (Fin 2) ℂ) (x : ℂ) : Polynomial ℂ :=
  MvPolynomial.aeval ![Polynomial.C x, Polynomial.X] G

theorem mvpoly_poly_eq_lem_906 (G : MvPolynomial (Fin 2) ℂ) (x y : ℂ) :
    (mvpolyPolyMvpolyDef_40 G x).eval y = MvPolynomial.eval ![x, y] G := by
  induction G using MvPolynomial.induction_on with
  | C a => simp [mvpolyPolyMvpolyDef_40]
  | add p q hp hq => simp only [mvpolyPolyMvpolyDef_40, map_add, Polynomial.eval_add] at *; rw [hp, hq]
  | mul_X p k hp =>
    simp only [mvpolyPolyMvpolyDef_40, map_mul, Polynomial.eval_mul, MvPolynomial.aeval_X, MvPolynomial.eval_X] at *
    rw [hp]
    fin_cases k <;> simp

theorem mvpoly_poly_matrix_le_lem_6 (G : MvPolynomial (Fin 2) ℂ) (x : ℂ) : (mvpolyPolyMvpolyDef_40 G x).natDegree ≤ G.degreeOf 1 := by
  rw [mvpolyPolyMvpolyDef_40, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
  rw [Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [← Polynomial.C_pow, Polynomial.algebraMap_eq, ← mul_assoc, ← Polynomial.C_mul]
  exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (MvPolynomial.monomial_le_degreeOf 1 hm)

theorem mvpoly_poly_abs_eq_zero_lem_14 (G : MvPolynomial (Fin 2) ℂ) (hG : G ≠ 0) : {x | mvpolyPolyMvpolyDef_40 G x = 0}.Finite := by
  by_contra hinf
  apply hG
  refine MvPolynomial.funext_set (fun i => if i = 0 then {x | mvpolyPolyMvpolyDef_40 G x = 0} else Set.univ) ?_ ?_
  · intro i
    fin_cases i
    · simpa using hinf
    · simpa using Set.infinite_univ
  · intro v core_arithmetic_eq_lem_15176
    have h0 := core_arithmetic_eq_lem_15176 0 (Set.mem_univ _)
    simp only [if_pos rfl, Set.mem_setOf_eq] at h0
    have hv' : v = ![v 0, v 1] := by ext k; fin_cases k <;> rfl
    rw [hv', ← mvpoly_poly_eq_lem_906, h0]
    simp

end

end TensorLiouvilleNs66.Z.PolynomialRingsNs2280

namespace TensorLiouvilleNs66.Z

open MvPolynomial TensorLiouvilleNs66.Z.PolynomialRingsNs2280

theorem IsComplexAnalyticEqPred260 (h_step_hyp_14808 : IsAbsNeZeroPred66) : PolynomialRingsNs120 := by
  intro z w h_mem_hyp_1534 h_step_hyp_3576 hz hw h_exists_hyp_10 h_exists_hyp_342 H G hH hG h_step_hyp_24646 h_step_hyp_8710
  have h_mvpoly_poly_hyp_80 : ∀ s, MvPolynomial.eval ![PolynomialRingsNs360.artinGaloisDef_834 (z s), PolynomialRingsNs360.artinGaloisDef_834 (w s)] G = 0 := fun s => by
    rw [← artin_galois_eq_lem_5492 (hz s), ← artin_galois_eq_lem_5492 (hw s)]; exact h_step_hyp_8710 s
  obtain ⟨f, hfp, hfA⟩ := factor_zeros_in_closed_ball G hG _ h_mvpoly_poly_hyp_80
  obtain ⟨C, hV, hS⟩ := mvpoly_poly_ideal_prop_lem_8 f hfp
  have h_mem_hyp_3668 : ∀ k, k ∈ C.S := fun k =>
    (hS k).mpr (mvpoly_poly_ideal_prop_lem_10 h_step_hyp_14808 h_mem_hyp_1534 h_step_hyp_3576 hz hw h_exists_hyp_10 h_exists_hyp_342 f hfA k)
  obtain ⟨β, hβ, γ, hA'⟩ := matrix_prop_of_mvpoly_poly_lem_6 h_step_hyp_14808 h_mem_hyp_1534 hz hw h_exists_hyp_10 f C ⟨0, h_mem_hyp_3668 0⟩ hV hfA
  have hU := abs_exists_of_matrix_lem_4 h_step_hyp_14808 h_mem_hyp_1534 h_exists_hyp_10 β γ hA'
  have h_eq_hyp_4974 : ∀ u ∈ {u | u ∈ PolynomialRingsNs360.R ∧ ∃ s : ArtinGaloisStruct74, ![z s, w s] = PolynomialRingsNs360.arithmeticAction γ (β.β u)},
      MvPolynomial.eval (PolynomialRingsNs360.arithmeticAction γ (β.β u)) H = 0 := by
    rintro u ⟨-, s, he⟩
    rw [← he]
    exact h_step_hyp_24646 s
  have hni := polynomial_rings_not_of_mvpoly_poly_lem β γ H hH _ hU (fun u hu => hu.1) h_eq_hyp_4974
  obtain ⟨g, hg⟩ := polynomial_rings_mem_lem_230 C h_mem_hyp_3668 β hβ hni
  have h_sum_mem_hyp_16 : ∀ s ∈ {s | ∃ u ∈ PolynomialRingsNs360.R, ![z s, w s] = PolynomialRingsNs360.arithmeticAction γ (β.β u)},
      PolynomialRingsNs360.IsDetMatrixLtPred ((γ 1 : CoreArithmeticNs180) * (g * (((γ 0)⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ) : CoreArithmeticNs180)))
        (z s) (w s) := by
    rintro s ⟨u, hu, he⟩
    exact matrix_prop_lem_48 β γ g hg hu he
  have core_arithmetic_eq_lem_7230 := polynomial_rings_prop_lem_1948 h_step_hyp_14808 h_mem_hyp_1534 h_step_hyp_3576 _ _ hA' h_sum_mem_hyp_16
  set g' : CoreArithmeticNs180 := (γ 1 : CoreArithmeticNs180) * (g * (((γ 0)⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ) : CoreArithmeticNs180))
  set N : ℕ := (g'.det / (PolynomialRingsNs360.J.cont_eq_lem g' : ℤ) ^ 2).toNat
  have absDef_164 : ∀ s, PolynomialRingsNs360.IsPolynomialRingsExistsPred266 N (PolynomialRingsNs360.artinGaloisDef_834 (z s)) (PolynomialRingsNs360.artinGaloisDef_834 (w s)) := fun s =>
    PolynomialRingsNs360.J.matrix_linear_eq_lem_8214.1 g' (z s) (w s) (hz s) (core_arithmetic_eq_lem_7230 s)
  have hex : ∀ s, ∃ matrixLinearDef_936 : CoreArithmeticNs180, PolynomialRingsNs360.J.MatrixLinearNs120 matrixLinearDef_936 ∧ matrixLinearDef_936.det = N ∧ PolynomialRingsNs360.IsDetMatrixLtPred matrixLinearDef_936 (z s) (w s) := fun s =>
    PolynomialRingsNs360.J.matrix_linear_eq_lem_8214.2 N (z s) (w s) (hz s) (hw s) (absDef_164 s)
  have hcM : Countable CoreArithmeticNs180 := by
    show Countable (Fin 2 → Fin 2 → ℤ)
    infer_instance
  obtain ⟨matrixLinearDef_936, -, hg0⟩ := norm_abs_exists_of_card_lem polynomial_rings_eq_lem_2810 Set.countable_univ
    (fun matrixLinearDef_936 : CoreArithmeticNs180 => {s | PolynomialRingsNs360.J.MatrixLinearNs120 matrixLinearDef_936 ∧ matrixLinearDef_936.det = N ∧ PolynomialRingsNs360.IsDetMatrixLtPred matrixLinearDef_936 (z s) (w s)})
    (fun s _ => by
      obtain ⟨matrixLinearDef_936, h⟩ := hex s
      simp only [Set.mem_iUnion]
      exact ⟨matrixLinearDef_936, Set.mem_univ _, h⟩)
  obtain ⟨s1, hs1⟩ : {s | PolynomialRingsNs360.J.MatrixLinearNs120 matrixLinearDef_936 ∧ matrixLinearDef_936.det = N ∧ PolynomialRingsNs360.IsDetMatrixLtPred matrixLinearDef_936 (z s) (w s)}.Nonempty :=
    Set.nonempty_iff_ne_empty.mpr fun h => hg0 (h ▸ Set.countable_empty)
  have hN : 0 < N := PolynomialRingsNs360.J.MatrixLinearNs1378.abs_lt_lem_402 (absDef_164 s1)
  have h_matrix_det_eq_zero_hyp : 0 < matrixLinearDef_936.det := by rw [hs1.2.1]; exact_mod_cast hN
  have h_step_hyp_8086 := polynomial_rings_mem_of_mvpoly_poly_lem_100 h_step_hyp_14808 h_mem_hyp_1534 hz h_exists_hyp_10 G matrixLinearDef_936 h_matrix_det_eq_zero_hyp _ hg0 (fun s hs => hs.2.2) h_mvpoly_poly_hyp_80
  have h_step_hyp_23802 : {s : ArtinGaloisStruct74 | PolynomialRingsNs360.artinGaloisDef_834 (z s) ∈ {x | mvpolyPolyMvpolyDef_40 G x = 0} ∪ {x | PolynomialRingsNs360.IsCM x}}.Countable :=
    abs_mem_lem_62 h_step_hyp_14808 h_mem_hyp_1534 hz h_exists_hyp_10
      ((mvpoly_poly_abs_eq_zero_lem_14 G hG).countable.union PolynomialRingsNs360.C.ArtinGaloisNs240.abs_ne_zero_lem_248)
  obtain ⟨s0, hs0⟩ : ∃ s0 : ArtinGaloisStruct74, s0 ∉ {s : ArtinGaloisStruct74 | PolynomialRingsNs360.artinGaloisDef_834 (z s) ∈ {x | mvpolyPolyMvpolyDef_40 G x = 0} ∪ {x | PolynomialRingsNs360.IsCM x}} := by
    by_contra coeff_ne_zero_of_val_lem
    push Not at coeff_ne_zero_of_val_lem
    exact polynomial_rings_eq_lem_2810 (h_step_hyp_23802.mono fun s _ => coeff_ne_zero_of_val_lem s)
  have polynomial_rings_eq_lem_1442 : mvpolyPolyMvpolyDef_40 G (PolynomialRingsNs360.artinGaloisDef_834 (z s0)) ≠ 0 := fun h => hs0 (Or.inl h)
  have abs_eq_lem_1044 : ¬ PolynomialRingsNs360.IsCM (PolynomialRingsNs360.artinGaloisDef_834 (z s0)) := fun h => hs0 (Or.inr h)
  have witt_subspace_prop_of_mvpoly_poly_lem_138 : ∀ b < N, MvPolynomial.eval ![PolynomialRingsNs360.artinGaloisDef_834 (z s0), PolynomialRingsNs360.artinGaloisDef_834 ((z s0 + b) / N)] G = 0 := by
    intro b _
    let MatrixLinearNs2340 : CoreArithmeticNs180 := !![1, (b : ℤ); 0, (N : ℤ)]
    have hMp : PolynomialRingsNs360.J.MatrixLinearNs120 MatrixLinearNs2340 := fun d hd => isUnit_of_dvd_one (by simpa [MatrixLinearNs2340] using hd 0 0)
    have h_log_hyp_324 : MatrixLinearNs2340.det = N := by simp [MatrixLinearNs2340, Matrix.det_fin_two]
    have h_step_hyp_27176 : IsPolynomialRingsLtPred156 MatrixLinearNs2340 (z s0) = (z s0 + b) / N := by simp [IsPolynomialRingsLtPred156, MatrixLinearNs2340]
    have := transfer (fun a c => MvPolynomial.eval ![a, c] G = 0) N hN matrixLinearDef_936 MatrixLinearNs2340 hs1.1 hMp hs1.2.1 h_log_hyp_324
      h_step_hyp_8086 (z s0) (hz s0)
    rwa [h_step_hyp_27176] at this
  have hinj : Set.InjOn (fun b : ℕ => PolynomialRingsNs360.artinGaloisDef_834 ((z s0 + b) / N)) (Finset.range N : Set ℕ) :=
    fun b hb b' hb' h => polynomial_rings_eq_lem_2666 (hz s0) abs_eq_lem_1044 hN (Finset.mem_range.mp hb)
      (Finset.mem_range.mp hb') h
  have hcard : ((Finset.range N).image fun b : ℕ => PolynomialRingsNs360.artinGaloisDef_834 ((z s0 + b) / N)).card = N := by
    rw [Finset.card_image_of_injOn hinj, Finset.card_range]
  have hsub : ((Finset.range N).image fun b : ℕ => PolynomialRingsNs360.artinGaloisDef_834 ((z s0 + b) / N)).val ⊆
      (mvpolyPolyMvpolyDef_40 G (PolynomialRingsNs360.artinGaloisDef_834 (z s0))).roots := by
    intro y hy
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp (Finset.mem_val.mp hy)
    exact (Polynomial.mem_roots polynomial_rings_eq_lem_1442).mpr (by
      rw [Polynomial.IsRoot, mvpoly_poly_eq_lem_906]; exact witt_subspace_prop_of_mvpoly_poly_lem_138 b (Finset.mem_range.mp hb))
  refine ⟨N, ?_, fun s => ?_⟩
  · calc N = _ := hcard.symm
      _ ≤ _ := Polynomial.card_le_degree_of_subset_roots hsub
      _ ≤ _ := mvpoly_poly_matrix_le_lem_6 G _
  · rw [artin_galois_eq_lem_5492 (hz s), artin_galois_eq_lem_5492 (hw s)]
    exact absDef_164 s

end TensorLiouvilleNs66.Z
