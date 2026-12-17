import Proofs.Measure.MeasurableMeasureIntegrable53
import Proofs.NumberField.NumberFieldMvpolyPolyIff4

open aux_sym_4781.AuxNs5192
namespace aux_sym_4781.AuxNs5210

open Complex Matrix

variable {n : Type} [Fintype n] [DecidableEq n] {Ω Ω' : Matrix n n ℂ}

section
open MeasureTheory Filter Topology

variable {k : ℝ} {F : auxDef_5114 n → ℂ}

noncomputable def integralComplexDef_9 (k : ℝ) (F : auxDef_5114 n → ℂ) (a : n → ℝ) (l : n → ℤ) : ℂ :=
  ∫ x in auxDef_12199 0,
    complexExpDef_7 (-(k * (complexDef_592 a ⬝ᵥ complexDef_592 x) + 2 * (complexDef_89 l ⬝ᵥ complexDef_592 x))) *
    F (a, x)

structure AuxNs6665 (k : ℝ) (F : auxDef_5114 n → ℂ) : Prop where
  p₁ : ∀ a x m, F (a, x + auxDef_7479 m) = complexExpDef_7 (k * (complexDef_592 a ⬝ᵥ complexDef_89 m)) * F (a, x)
  p₂ : ∀ x m, F (auxDef_7479 m, x) = complexExpDef_7 (-(k * (complexDef_89 m ⬝ᵥ complexDef_592 x))) * F (0, x)

omit [DecidableEq n] in
theorem complex_eq_lem_138 (a b : n → ℝ) :
    ((a ⬝ᵥ b : ℝ) : ℂ) = complexDef_592 a ⬝ᵥ complexDef_592 b := by simp [dotProduct, complexDef_592]

omit [DecidableEq n] in
theorem of_complex_lem_775 {e : (n → ℤ) × (n → ℤ) → ℤ} (he : ∀ l, l.1 ⬝ᵥ l.2 = 0 →
    e l = 0)
    (h : ∀ l, aux_decl_655 k (aux_sym_1429 l) F = (-1 : ℂ) ^ e l • F) : AuxNs6665 k F := by
  have l1 (m : n → ℤ) : aux_sym_1429 (0, m) = (0, auxDef_7479 m) := by
    ext i <;> simp [aux_sym_1429, auxDef_7479]
  have aux_sym_1247 (m : n → ℤ) : aux_sym_1429 (m, 0) = (auxDef_7479 m, 0) := by
    ext i <;> simp [aux_sym_1429, auxDef_7479]
  refine ⟨fun a x m => ?_, fun x m => ?_⟩
  · have := congrFun (h (0, m)) (a, x)
    rw [he _ (by simp), zpow_zero, one_smul, aux_decl_655, l1, auxDef_850] at this
    simp only [zero_dotProduct, zero_sub, ofReal_neg, complex_eq_lem_138, aux_eq_lem_14037,
      Prod.mk_add_mk, add_zero] at this
    rw [← this, ← mul_assoc, ← eq_of_complex_lem_1045, dotProduct_comm]
    simp [aux_eq_lem_15405]
  · have := congrFun (h (m, 0)) (0, x)
    rw [he _ (by simp), zpow_zero, one_smul, aux_decl_655, aux_sym_1247, auxDef_850] at this
    simp only [zero_dotProduct, sub_zero, complex_eq_lem_138, aux_eq_lem_14037,
      Prod.mk_add_mk, add_zero, zero_add] at this
    rw [← this, ← mul_assoc, ← eq_of_complex_lem_1045]
    simp [aux_eq_lem_15405]

theorem aux_eq_lem_1101 (h : AuxNs628 Ω) (hF : AuxNs4011 Ω k F)
    (hi : AuxNs6665 k F) (a : n → ℝ) (l : n → ℤ) :
    integralComplexDef_9 k F a l = complexExpDef_7 (k * (complexDef_592 a ⬝ᵥ Ω *ᵥ complexDef_592 a) + 2 *
      (complexDef_89 l ⬝ᵥ Ω *ᵥ complexDef_592 a)) * integralComplexDef_9 k F 0 l := by
  obtain ⟨f, hf, e⟩ := hF
  obtain ⟨P, hP⟩ := h.complex_eq_lem_496
  have p (z : n → ℂ) (m : n → ℤ) : f (z + complexDef_89 m) = f z := by
    obtain ⟨⟨a, x⟩, rfl⟩ := P.surjective z
    have := hi.p₁ a x m
    simp only [e, matrixComplexDef_131, aux_eq_lem_647, aux_eq_lem_14037, ← add_assoc] at this
    rw [dotProduct_add _ _ (complexDef_89 m), mul_add, eq_of_complex_lem_1045, mul_comm (complexExpDef_7 _),
      mul_assoc] at this
    simpa only [hP, matrixComplexDef_131] using mul_left_cancel₀ (ne_zero_of_complex_lem_64 _)
      (mul_left_cancel₀ (ne_zero_of_complex_lem_64 _) this)
  have c := integral_eq_of_complex_lem_5 (h := fun z =>
    complexExpDef_7 (-(2 * (complexDef_89 l ⬝ᵥ z))) * f z)
    (complex_of_deriv_lem_2 isOpen_univ (Differentiable.differentiableOn (by
      refine (complex_deriv_lem_52.comp ?_).mul hf
      unfold dotProduct
      fun_prop))) (fun z m => by
      rw [p, dotProduct_add, mul_add, neg_add, eq_of_complex_lem_1045, ← mul_neg _ (_ ⬝ᵥ complexDef_89 m),
        ← dotProduct_neg, show -complexDef_89 m = complexDef_89 (-m) from funext fun i => by
          simp [complexDef_89], aux_eq_lem_11276, mul_one])
    (Ω *ᵥ complexDef_592 a)
  simp only [integralComplexDef_9, e, matrixComplexDef_131, aux_eq_zero_lem_995, mulVec_zero, zero_dotProduct,
    mul_zero, zero_add, aux_eq_lem_15405, one_mul]
  rw [← c, ← integral_const_mul]
  congr 1
  funext x
  rw [← mul_assoc, ← mul_assoc, ← eq_of_complex_lem_1045, ← eq_of_complex_lem_1045]
  simp only [dotProduct_add]
  ring_nf

theorem aux_eq_zero_lem_1212 {k : ℕ} (hk : k ≠ 0) (h : AuxNs628 Ω)
    (hF : AuxNs4011 Ω k F) (hi : AuxNs6665 k F)
    (h0 : ∀ r : n → Fin k, integralComplexDef_9 k F 0 (fun i => r i) = 0) : F = 0 := by
  have aux_sym_5270 : (0 : ℤ) < k := by omega
  have h1 (l : n → ℤ) : integralComplexDef_9 k F 0 l = 0 := by
    let r : n → Fin k := fun i => ⟨(l i % k).toNat, by
      have := Int.emod_lt_of_pos (l i) aux_sym_5270
      have := Int.emod_nonneg (l i) aux_sym_5270.ne'
      omega⟩
    have e : complexDef_89 l = complexDef_89 (fun i => r i) + (k : ℂ) • complexDef_89 fun i =>
      l i / k := funext fun i => by
      have h2 : l i = (r i : ℕ) + k * (l i / k) := by
        simp only [r, Int.toNat_of_nonneg (Int.emod_nonneg (l i) aux_sym_5270.ne'), Int.emod_add_mul_ediv]
      simp only [complexDef_89, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact_mod_cast h2
    have := aux_eq_lem_1101 h hF hi (auxDef_7479 fun i => l i / k) fun i => r i
    rw [h0, mul_zero] at this
    rw [← this, integralComplexDef_9, integralComplexDef_9]
    congr 1
    funext x
    rw [hi.p₂, ← mul_assoc, ← eq_of_complex_lem_1045, e, aux_eq_lem_14037, aux_eq_zero_lem_995]
    simp only [add_dotProduct, smul_dotProduct, smul_eq_mul, zero_dotProduct, ofReal_natCast]
    ring_nf
  funext ⟨a, x⟩
  have c := hF.continuous_lem_6
  have := eq_zero_of_integral_complex_lem (g := fun x =>
    complexExpDef_7 (-(k * (complexDef_592 a ⬝ᵥ complexDef_592 x))) * F (a, x)) (fun x m => by
    simp only [hi.p₁, aux_eq_lem_647, aux_eq_lem_14037, dotProduct_add, ← mul_assoc,
      ← eq_of_complex_lem_1045, ofReal_natCast]
    ring_nf) (by fun_prop) fun l => by
      have := aux_eq_lem_1101 h hF hi a l
      rw [h1, mul_zero] at this
      simpa only [integralComplexDef_9, ← mul_assoc, ← eq_of_complex_lem_1045, neg_add, add_comm,
        ofReal_natCast] using this
  exact (mul_eq_zero.1 (congrFun this x)).resolve_left (ne_zero_of_complex_lem_64 _)

omit [DecidableEq n] in
theorem sum_eq_of_complex_continuous_lem {α : Type} [Fintype α] {F : α → auxDef_5114 n → ℂ} (c : ∀ i,
    Continuous (F i)) (g : α → ℂ)
    (a : n → ℝ) (l : n → ℤ) :
      integralComplexDef_9 k (∑ i, g i • F i) a l = ∑ i, g i * integralComplexDef_9 k (F i) a l := by
  simp only [integralComplexDef_9, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
    ← integral_const_mul, mul_left_comm _ (g _)]
  exact integral_finsetSum _ fun i _ => integrable_of_complex_continuous_lem_7 (by have := c i; fun_prop)

omit [DecidableEq n] in
theorem AuxNs6665.aux_sym_39 {α : Type} [Fintype α] {F : α → auxDef_5114 n → ℂ} (h : ∀ i,
    AuxNs6665 k (F i)) (g : α → ℂ) :
    AuxNs6665 k (∑ i, g i • F i) :=
  ⟨fun a x m => by simp [(h _).p₁, Finset.mul_sum, mul_left_comm],
    fun x m => by simp [(h _).p₂, Finset.mul_sum, mul_left_comm]⟩

theorem sum_of_complex_lem_24 {α : Type} [Fintype α] {F : α → auxDef_5114 n → ℂ} (h : ∀ i,
    AuxNs4011 Ω k (F i)) (g : α → ℂ) :
    AuxNs4011 Ω k (∑ i, g i • F i) :=
  Finset.sum_induction _ (AuxNs4011 Ω k) (fun _ _ => AuxNs4011.add) ⟨0,
    differentiable_const _, by simp⟩
    fun i _ => (h i).smul _

theorem aux_lem_26075 (h : AuxNs628 Ω) : AuxNs6665 1 (matrixComplexDef_110 Ω) :=
  of_complex_lem_775 (fun _ => id) h.complex_eq_lem_72

theorem aux_eq_lem_4053 (h : AuxNs628 Ω) (a : n → ℝ) :
    integralComplexDef_9 1 (matrixComplexDef_110 Ω) a 0 = complexExpDef_7 (complexDef_592 a ⬝ᵥ Ω *ᵥ complexDef_592 a) := by
  have z : complexDef_89 (0 : n → ℤ) = 0 := funext fun i => by simp [complexDef_89]
  have e (l : n → ℤ) (x : n → ℝ) :
    complexExpDef_7 (complexDef_89 l ⬝ᵥ (Ω *ᵥ complexDef_89 l + 2 • complexDef_592 x)) =
      complexExpDef_7 (complexDef_89 l ⬝ᵥ Ω *ᵥ complexDef_89 l) * complexExpDef_7
        (2 * (complexDef_89 l ⬝ᵥ complexDef_592 x)) := by
    rw [dotProduct_add, eq_of_complex_lem_1045, dotProduct_smul, nsmul_eq_mul, Nat.cast_ofNat]
  have n1 (l : n → ℤ) (x : n → ℝ) : ‖complexExpDef_7 (2 * (complexDef_89 l ⬝ᵥ complexDef_592 x))‖ = 1 := by
    rw [← aux_eq_lem_14037, ← complex_eq_lem_138, complexExpDef_7, norm_exp]
    simp
  have aux_sym_6544 (l : n → ℤ) : ‖complexExpDef_7 (complexDef_89 l ⬝ᵥ Ω *ᵥ complexDef_89 l)‖ =
      Real.exp (-(Real.pi * (auxDef_7479 l ⬝ᵥ Ω.map im *ᵥ auxDef_7479 l))) := by
    rw [complexExpDef_7, norm_exp]
    simp [complexDef_89, auxDef_7479, dotProduct, mulVec]
  have h1 : integralComplexDef_9 1 (matrixComplexDef_110 Ω) 0 0 = 1 := by
    simp only [integralComplexDef_9, matrixComplexDef_110, matrixComplexSumDef_18, matrixComplexDef_131, aux_eq_zero_lem_995, z,
      zero_dotProduct, mulVec_zero, mul_zero, zero_add,
      neg_zero, aux_eq_lem_15405, one_mul]
    change ∫ x in auxDef_12199 0, ∑' l :
      n → ℤ, complexExpDef_7 (complexDef_89 l ⬝ᵥ (Ω *ᵥ complexDef_89 l + 2 • complexDef_592 x)) = 1
    simp only [e]
    rw [← integral_tsum_of_summable_integral_norm (fun l => integrable_of_complex_continuous_lem_7 (by fun_prop)) (by
      simpa [n1, aux_sym_6544, measureReal_def, measure_eq_lem_7] using exp_of_matrix_lem_2 h.2)]
    simp only [integral_const_mul, integral_eq_zero_lem]
    rw [tsum_eq_single 0 fun l hl => by simp [hl]]
    simp [z, aux_eq_lem_15405]
  rw [aux_eq_lem_1101 h h.aux_lem_17611 (aux_lem_26075 h),
    h1]
  simp [z]

theorem deriv_of_complex_lem_30 {q : ℂ → ℂ} {q' τ : ℂ} (h : HasDerivAt q q' τ) :
    HasDerivAt (fun u => complexExpDef_7 (q u)) (Real.pi * I * q' * complexExpDef_7 (q τ)) τ := by
  rw [mul_comm]
  exact (h.const_mul _).cexp

end

theorem AuxNs628.aux_ne_zero_lem_116 (h : AuxNs628 Ω) : matrixComplexDef_110 Ω ≠ 0 := by
  intro e
  have := aux_eq_lem_4053 h 0
  rw [e] at this
  exact ne_zero_of_complex_lem_64 _ (this.symm.trans (by simp [integralComplexDef_9]))

theorem AuxNs628.card_le_of_lin_indep_complex_lem_6 (h : AuxNs628 Ω) {k : ℕ} (hk : k ≠ 0)
    {α : Type} [Fintype α] {F : α → auxDef_5114 n → ℂ}
    (hF : ∀ i, AuxNs4011 Ω k (F i))
    (hl : ∀ i l, aux_decl_655 k (aux_sym_1429 l) (F i) = (-1 : ℂ) ^ (k * (l.1 ⬝ᵥ l.2)) • F i)
    (hi : LinearIndependent ℂ F) : Fintype.card α ≤ k ^ Fintype.card n := by
  have aux_sym_7635 := fun i => of_complex_lem_775 (k := k) (e := fun l =>
    k * (l.1 ⬝ᵥ l.2)) (fun l e => by simp [e]) (hl i)
  have : LinearIndependent ℂ fun i (r : n → Fin k) => integralComplexDef_9 k (F i) 0 fun j => r j :=
    Fintype.linearIndependent_iff.2 fun g hg => Fintype.linearIndependent_iff.1 hi g
      (aux_eq_zero_lem_1212 hk h (sum_of_complex_lem_24 hF g)
        (AuxNs6665.aux_sym_39 aux_sym_7635 g) fun r => by
        rw [sum_eq_of_complex_continuous_lem fun i => (hF i).continuous_lem_6]
        simpa using congrFun hg r)
  simpa using this.fintype_card_le_finrank

theorem AuxNs628.complex_eq_lem_665 (h : AuxNs628 Ω) {F : auxDef_5114 n →
    ℂ} (hF : AuxNs4011 Ω 1 F)
    (hl : ∀ l, aux_decl_655 1 (aux_sym_1429 l) F = (-1 : ℂ) ^ (l.1 ⬝ᵥ l.2) • F) :
      ∃ c : ℂ, F = c • matrixComplexDef_110 Ω := by
  have h1 : ∀ i : Fin 2, AuxNs4011 Ω 1 (![F, matrixComplexDef_110 Ω] i) :=
    Fin.forall_fin_two.2 ⟨hF, h.aux_lem_17611⟩
  have h2 : ∀ i : Fin 2, AuxNs6665 1 (![F, matrixComplexDef_110 Ω] i) :=
    Fin.forall_fin_two.2 ⟨of_complex_lem_775 (fun _ => id) hl,
      aux_lem_26075 h⟩
  have := aux_eq_zero_lem_1212 (k := 1) one_ne_zero h (F := ∑ i,
    ![1, -integralComplexDef_9 1 F 0 0] i • ![F, matrixComplexDef_110 Ω] i)
    (by rw [Nat.cast_one]; exact sum_of_complex_lem_24 h1 _) (by
      rw [Nat.cast_one]; exact AuxNs6665.aux_sym_39 h2 _) fun r => by
      rw [Nat.cast_one, sum_eq_of_complex_continuous_lem fun i => (h1 i).continuous_lem_6,
        show (fun i => ((r i : ℕ) : ℤ)) = 0 from funext fun i => by simp]
      simp [aux_eq_lem_4053 h, aux_eq_zero_lem_995, aux_eq_lem_15405]
  exact ⟨integralComplexDef_9 1 F 0 0, by simpa [add_neg_eq_zero] using this⟩

theorem deriv_eq_zero_of_matrix_complex_lem_2 {U : Set ℂ} (hU : IsOpen U) {W : ℂ → Matrix n n ℂ}
    (hW : ∀ i j, DifferentiableOn ℂ (fun u => W u i j) U) (h : ∀ u ∈ U,
      AuxNs628 (W u)) {τ c : ℂ}
    (hτ : τ ∈ U) (k : ∀ a, auxDef_3480 a → deriv (fun u => matrixComplexDef_110 (W u) a) τ = c * matrixComplexDef_110
      (W τ) a) (i j : n) :
    deriv (fun u => W u i j) τ = 0 := by
  let Φ : ℂ × (n → ℂ) × (n → ℂ) → ℂ := fun z =>
    complexExpDef_7 (z.2.1 ⬝ᵥ (W z.1 *ᵥ z.2.1 + z.2.2)) * matrixComplexSumDef_18 (W z.1) (W z.1 *ᵥ z.2.1 + z.2.2)
  have o : IsOpen (U ×ˢ (Set.univ : Set ((n → ℂ) × (n → ℂ)))) := hU.prod isOpen_univ
  have w (i j) : DifferentiableOn ℂ (fun z : ℂ × (n → ℂ) × (n → ℂ) => W z.1 i j) (U ×ˢ Set.univ) :=
    (hW i j).comp differentiableOn_fst fun _ hz => hz.1
  have aux_sym_7014 : DifferentiableOn ℂ (fun z : ℂ × (n → ℂ) × (n → ℂ) => W z.1 *ᵥ z.2.1 + z.2.2)
      (U ×ˢ Set.univ) := differentiableOn_pi.2 fun i => by
    simp only [Pi.add_apply, mulVec, dotProduct]
    exact (DifferentiableOn.fun_sum fun j _ => (w i j).fun_mul (by fun_prop)).fun_add (by fun_prop)
  have aux_sym_5420 : AnalyticOnNhd ℂ Φ (U ×ˢ Set.univ) :=
    (complex_of_deriv_lem_2 o (complex_deriv_lem_52.comp_differentiableOn
      (DifferentiableOn.fun_sum fun j _ => DifferentiableOn.fun_mul (by fun_prop)
        (differentiableOn_pi.1 aux_sym_7014 j)))).mul (complex_of_matrix_deriv_lem o w aux_sym_7014 fun z hz => h _ hz.1)
  have e1 : (fun a : auxDef_5114 n => fderiv ℂ Φ (τ, complexDef_592 a.1, complexDef_592 a.2) (1,
    0)) = fun a => c * matrixComplexDef_110 (W τ) a :=
    Continuous.ext_on aux_lem_19598 ((complex_deriv_lem_141 aux_sym_5420).comp_continuous
      (f := fun a : auxDef_5114 n => (τ, complexDef_592 a.1, complexDef_592 a.2)) (by
        fun_prop) fun _ => ⟨hτ, trivial⟩)
      (continuous_const.mul (h τ hτ).aux_lem_17611.continuous_lem_6)
      fun a ha => (complex_deriv_lem_13 aux_sym_5420 hτ (complexDef_592 a.1,
        complexDef_592 a.2)).deriv.symm.trans (k a ha)
  let D : Matrix n n ℂ := of fun i j => deriv (fun u => W u i j) τ
  have e2 (a : n → ℝ) : Real.pi * I * (complexDef_592 a ⬝ᵥ D *ᵥ complexDef_592 a) = c := by
    have d1 := integral_complex_of_continuous_lem hU aux_sym_5420 (p := fun x => (complexDef_592 a, complexDef_592 x))
      (by fun_prop)
      (w := fun x =>
        complexExpDef_7 (-((1 : ℝ) * (complexDef_592 a ⬝ᵥ complexDef_592 x) + 2 *
          (complexDef_89 0 ⬝ᵥ complexDef_592 x)))) (by fun_prop) hτ
    have d2 : HasDerivAt (fun u => complexDef_592 a ⬝ᵥ W u *ᵥ complexDef_592 a)
      (complexDef_592 a ⬝ᵥ D *ᵥ complexDef_592 a) τ :=
      HasDerivAt.fun_sum fun i _ => (HasDerivAt.fun_sum fun j _ =>
        ((hW i j).hasDerivAt (hU.mem_nhds hτ)).mul_const _).const_mul _
    have d3 := d1.unique ((deriv_of_complex_lem_30 d2).congr_of_eventuallyEq
      (Filter.mem_of_superset (hU.mem_nhds hτ) fun u hu => aux_eq_lem_4053 (h u hu) a))
    simp only [fun x => congrFun e1 (a, x), mul_left_comm _ c,
      MeasureTheory.integral_const_mul] at d3
    change c * integralComplexDef_9 1 (matrixComplexDef_110 (W τ)) a 0 = _ at d3
    rw [aux_eq_lem_4053 (h τ hτ)] at d3
    exact (mul_right_cancel₀ (ne_zero_of_complex_lem_64 _) d3).symm
  have c0 : c = 0 := by simpa [aux_eq_zero_lem_995] using (e2 0).symm
  have s : D.IsSymm := IsSymm.ext fun i j => Filter.EventuallyEq.deriv_eq
    (Filter.mem_of_superset (hU.mem_nhds hτ) fun u hu => (h u hu).1.apply i j)
  exact congrFun (congrFun (eq_zero_of_matrix_complex_lem_9 s fun a => by simpa [c0] using e2 a) i) j

end aux_sym_4781.AuxNs5210
