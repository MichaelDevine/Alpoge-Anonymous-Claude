import Proofs.Matrix.MatrixFinrankLinearMap
import Proofs.Measure.MeasurableMeasureIntegrable6

namespace AuxNs2092.K

open Complex Matrix

variable {n : Type} [Fintype n] [DecidableEq n] {Ω Ω' : Matrix n n ℂ}

namespace AuxNs824

open MeasureTheory Filter Topology

variable {k : ℝ} {F : V n → ℂ}

noncomputable def co (k : ℝ) (F : V n → ℂ) (a : n → ℝ) (l : n → ℤ) : ℂ :=
  ∫ x in aux_sym_8728 0, ex (-(k * (aux_sym_822 a ⬝ᵥ aux_sym_822 x) + 2 * (aux_decl_329 l ⬝ᵥ aux_sym_822 x))) * F (a, x)

structure AuxNs262 (k : ℝ) (F : V n → ℂ) : Prop where
  p₁ : ∀ a x m, F (a, x + aux_sym_1168 m) = ex (k * (aux_sym_822 a ⬝ᵥ aux_decl_329 m)) * F (a, x)
  p₂ : ∀ x m, F (aux_sym_1168 m, x) = ex (-(k * (aux_decl_329 m ⬝ᵥ aux_sym_822 x))) * F (0, x)

omit [DecidableEq n] in
theorem aux_decl_262 (a b : n → ℝ) : ((a ⬝ᵥ b : ℝ) : ℂ) = aux_sym_822 a ⬝ᵥ aux_sym_822 b := by simp [dotProduct, aux_sym_822]

omit [DecidableEq n] in
theorem aux_lem_26548 {e : (n → ℤ) × (n → ℤ) → ℤ} (he : ∀ l, l.1 ⬝ᵥ l.2 = 0 → e l = 0)
    (h : ∀ l, aux_sym_79 k (aux_sym_5846 l) F = (-1 : ℂ) ^ e l • F) : AuxNs262 k F := by
  have l1 (m : n → ℤ) : aux_sym_5846 (0, m) = (0, aux_sym_1168 m) := by ext i <;> simp [aux_sym_5846, aux_sym_1168]
  have aux_sym_1247 (m : n → ℤ) : aux_sym_5846 (m, 0) = (aux_sym_1168 m, 0) := by ext i <;> simp [aux_sym_5846, aux_sym_1168]
  refine ⟨fun a x m => ?_, fun x m => ?_⟩
  · have := congrFun (h (0, m)) (a, x)
    rw [he _ (by simp), zpow_zero, one_smul, aux_sym_79, l1, sym] at this
    simp only [zero_dotProduct, zero_sub, ofReal_neg, aux_decl_262, aux_eq_lem_14986, Prod.mk_add_mk, add_zero] at this
    rw [← this, ← mul_assoc, ← aux_lem_32162, dotProduct_comm]
    simp [aux_eq_lem_5043]
  · have := congrFun (h (m, 0)) (0, x)
    rw [he _ (by simp), zpow_zero, one_smul, aux_sym_79, aux_sym_1247, sym] at this
    simp only [zero_dotProduct, sub_zero, aux_decl_262, aux_eq_lem_14986, Prod.mk_add_mk, add_zero, zero_add] at this
    rw [← this, ← mul_assoc, ← aux_lem_32162]
    simp [aux_eq_lem_5043]

theorem aux_sym_2649 (h : aux_sym_4990 Ω) (hF : aux_sym_8435 Ω k F) (hi : AuxNs262 k F) (a : n → ℝ) (l : n → ℤ) :
    co k F a l = ex (k * (aux_sym_822 a ⬝ᵥ Ω *ᵥ aux_sym_822 a) + 2 * (aux_decl_329 l ⬝ᵥ Ω *ᵥ aux_sym_822 a)) * co k F 0 l := by
  obtain ⟨f, hf, e⟩ := hF
  obtain ⟨P, hP⟩ := h.aux_lem_29120
  have p (z : n → ℂ) (m : n → ℤ) : f (z + aux_decl_329 m) = f z := by
    obtain ⟨⟨a, x⟩, rfl⟩ := P.surjective z
    have := hi.p₁ a x m
    simp only [e, aux_sym_5201, aux_eq_lem_15268, aux_eq_lem_14986, ← add_assoc] at this
    rw [dotProduct_add _ _ (aux_decl_329 m), mul_add, aux_lem_32162, mul_comm (ex _), mul_assoc] at this
    simpa only [hP, aux_sym_5201] using mul_left_cancel₀ (aux_ne_zero_lem_866 _) (mul_left_cancel₀ (aux_ne_zero_lem_866 _) this)
  have c := const (h := fun z => ex (-(2 * (aux_decl_329 l ⬝ᵥ z))) * f z)
    (complex_of_deriv_lem_4 isOpen_univ (Differentiable.differentiableOn (by
      refine (complex_deriv_lem_142.comp ?_).mul hf
      unfold dotProduct
      fun_prop))) (fun z m => by
      rw [p, dotProduct_add, mul_add, neg_add, aux_lem_32162, ← mul_neg _ (_ ⬝ᵥ aux_decl_329 m),
        ← dotProduct_neg, show -aux_decl_329 m = aux_decl_329 (-m) from funext fun i => by simp [aux_decl_329], aux_eq_lem_16122, mul_one])
    (Ω *ᵥ aux_sym_822 a)
  simp only [co, e, aux_sym_5201, aux_eq_zero_lem_647, mulVec_zero, zero_dotProduct, mul_zero, zero_add, aux_eq_lem_5043, one_mul]
  rw [← c, ← integral_const_mul]
  congr 1
  funext x
  rw [← mul_assoc, ← mul_assoc, ← aux_lem_32162, ← aux_lem_32162]
  simp only [dotProduct_add]
  ring_nf

theorem aux_lem_98 {k : ℕ} (hk : k ≠ 0) (h : aux_sym_4990 Ω) (hF : aux_sym_8435 Ω k F) (hi : AuxNs262 k F)
    (h0 : ∀ r : n → Fin k, co k F 0 (fun i => r i) = 0) : F = 0 := by
  have aux_sym_5270 : (0 : ℤ) < k := by omega
  have h1 (l : n → ℤ) : co k F 0 l = 0 := by
    let r : n → Fin k := fun i => ⟨(l i % k).toNat, by
      have := Int.emod_lt_of_pos (l i) aux_sym_5270
      have := Int.emod_nonneg (l i) aux_sym_5270.ne'
      omega⟩
    have e : aux_decl_329 l = aux_decl_329 (fun i => r i) + (k : ℂ) • aux_decl_329 fun i => l i / k := funext fun i => by
      have h2 : l i = (r i : ℕ) + k * (l i / k) := by
        simp only [r, Int.toNat_of_nonneg (Int.emod_nonneg (l i) aux_sym_5270.ne'), Int.emod_add_mul_ediv]
      simp only [aux_decl_329, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact_mod_cast h2
    have := aux_sym_2649 h hF hi (aux_sym_1168 fun i => l i / k) fun i => r i
    rw [h0, mul_zero] at this
    rw [← this, co, co]
    congr 1
    funext x
    rw [hi.p₂, ← mul_assoc, ← aux_lem_32162, e, aux_eq_lem_14986, aux_eq_zero_lem_647]
    simp only [add_dotProduct, smul_dotProduct, smul_eq_mul, zero_dotProduct, ofReal_natCast]
    ring_nf
  funext ⟨a, x⟩
  have c := hF.continuous_lem_6
  have := aux_eq_zero_lem_13 (g := fun x => ex (-(k * (aux_sym_822 a ⬝ᵥ aux_sym_822 x))) * F (a, x)) (fun x m => by
    simp only [hi.p₁, aux_eq_lem_15268, aux_eq_lem_14986, dotProduct_add, ← mul_assoc, ← aux_lem_32162, ofReal_natCast]
    ring_nf) (by fun_prop) fun l => by
      have := aux_sym_2649 h hF hi a l
      rw [h1, mul_zero] at this
      simpa only [co, ← mul_assoc, ← aux_lem_32162, neg_add, add_comm, ofReal_natCast] using this
  exact (mul_eq_zero.1 (congrFun this x)).resolve_left (aux_ne_zero_lem_866 _)

omit [DecidableEq n] in
theorem sum_eq_lem_158 {α : Type} [Fintype α] {F : α → V n → ℂ} (c : ∀ i, Continuous (F i)) (g : α → ℂ)
    (a : n → ℝ) (l : n → ℤ) : co k (∑ i, g i • F i) a l = ∑ i, g i * co k (F i) a l := by
  simp only [co, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
    ← integral_const_mul, mul_left_comm _ (g _)]
  exact integral_finsetSum _ fun i _ => int (by have := c i; fun_prop)

omit [DecidableEq n] in
theorem AuxNs262.aux_sym_39 {α : Type} [Fintype α] {F : α → V n → ℂ} (h : ∀ i, AuxNs262 k (F i)) (g : α → ℂ) :
    AuxNs262 k (∑ i, g i • F i) :=
  ⟨fun a x m => by simp [(h _).p₁, Finset.mul_sum, mul_left_comm],
    fun x m => by simp [(h _).p₂, Finset.mul_sum, mul_left_comm]⟩

theorem of_complex_lem_818 {α : Type} [Fintype α] {F : α → V n → ℂ} (h : ∀ i, aux_sym_8435 Ω k (F i)) (g : α → ℂ) :
    aux_sym_8435 Ω k (∑ i, g i • F i) :=
  Finset.sum_induction _ (aux_sym_8435 Ω k) (fun _ _ => aux_sym_8435.add) ⟨0, differentiable_const _, by simp⟩
    fun i _ => (h i).smul _

theorem aux_lem_19091 (h : aux_sym_4990 Ω) : AuxNs262 1 (aux_sym_4578 Ω) := aux_lem_26548 (fun _ => id) h.complex_eq_lem_402

theorem aux_eq_lem_16211 (h : aux_sym_4990 Ω) (a : n → ℝ) : co 1 (aux_sym_4578 Ω) a 0 = ex (aux_sym_822 a ⬝ᵥ Ω *ᵥ aux_sym_822 a) := by
  have z : aux_decl_329 (0 : n → ℤ) = 0 := funext fun i => by simp [aux_decl_329]
  have e (l : n → ℤ) (x : n → ℝ) : ex (aux_decl_329 l ⬝ᵥ (Ω *ᵥ aux_decl_329 l + 2 • aux_sym_822 x)) =
      ex (aux_decl_329 l ⬝ᵥ Ω *ᵥ aux_decl_329 l) * ex (2 * (aux_decl_329 l ⬝ᵥ aux_sym_822 x)) := by
    rw [dotProduct_add, aux_lem_32162, dotProduct_smul, nsmul_eq_mul, Nat.cast_ofNat]
  have n1 (l : n → ℤ) (x : n → ℝ) : ‖ex (2 * (aux_decl_329 l ⬝ᵥ aux_sym_822 x))‖ = 1 := by
    rw [← aux_eq_lem_14986, ← aux_decl_262, ex, norm_exp]
    simp
  have aux_sym_6544 (l : n → ℤ) : ‖ex (aux_decl_329 l ⬝ᵥ Ω *ᵥ aux_decl_329 l)‖ =
      Real.exp (-(Real.pi * (aux_sym_1168 l ⬝ᵥ Ω.map im *ᵥ aux_sym_1168 l))) := by
    rw [ex, norm_exp]
    simp [aux_decl_329, aux_sym_1168, dotProduct, mulVec]
  have h1 : co 1 (aux_sym_4578 Ω) 0 0 = 1 := by
    simp only [co, aux_sym_4578, aux_sym_153, aux_sym_5201, aux_eq_zero_lem_647, z, zero_dotProduct, mulVec_zero, mul_zero, zero_add,
      neg_zero, aux_eq_lem_5043, one_mul]
    change ∫ x in aux_sym_8728 0, ∑' l : n → ℤ, ex (aux_decl_329 l ⬝ᵥ (Ω *ᵥ aux_decl_329 l + 2 • aux_sym_822 x)) = 1
    simp only [e]
    rw [← integral_tsum_of_summable_integral_norm (fun l => int (by fun_prop)) (by
      simpa [n1, aux_sym_6544, measureReal_def, aux_sym_10069] using exp_lem_14 h.2)]
    simp only [integral_const_mul, aux_sym_8686]
    rw [tsum_eq_single 0 fun l hl => by simp [hl]]
    simp [z, aux_eq_lem_5043]
  rw [aux_sym_2649 h h.aux_sym_5811 (aux_lem_19091 h), h1]
  simp [z]

theorem deriv_of_complex_lem_17 {q : ℂ → ℂ} {q' τ : ℂ} (h : HasDerivAt q q' τ) :
    HasDerivAt (fun u => ex (q u)) (Real.pi * I * q' * ex (q τ)) τ := by
  rw [mul_comm]
  exact (h.const_mul _).cexp

end AuxNs824

open AuxNs824

theorem aux_sym_4990.aux_ne_zero_lem_255 (h : aux_sym_4990 Ω) : aux_sym_4578 Ω ≠ 0 := by
  intro e
  have := aux_eq_lem_16211 h 0
  rw [e] at this
  exact aux_ne_zero_lem_866 _ (this.symm.trans (by simp [co]))

theorem aux_sym_4990.aux_le_lem_110 (h : aux_sym_4990 Ω) {k : ℕ} (hk : k ≠ 0) {α : Type} [Fintype α] {F : α → V n → ℂ}
    (hF : ∀ i, aux_sym_8435 Ω k (F i))
    (hl : ∀ i l, aux_sym_79 k (aux_sym_5846 l) (F i) = (-1 : ℂ) ^ (k * (l.1 ⬝ᵥ l.2)) • F i)
    (hi : LinearIndependent ℂ F) : Fintype.card α ≤ k ^ Fintype.card n := by
  have aux_sym_7635 := fun i => aux_lem_26548 (k := k) (e := fun l => k * (l.1 ⬝ᵥ l.2)) (fun l e => by simp [e]) (hl i)
  have : LinearIndependent ℂ fun i (r : n → Fin k) => co k (F i) 0 fun j => r j :=
    Fintype.linearIndependent_iff.2 fun g hg => Fintype.linearIndependent_iff.1 hi g
      (aux_lem_98 hk h (of_complex_lem_818 hF g) (AuxNs262.aux_sym_39 aux_sym_7635 g) fun r => by
        rw [sum_eq_lem_158 fun i => (hF i).continuous_lem_6]
        simpa using congrFun hg r)
  simpa using this.fintype_card_le_finrank

theorem aux_sym_4990.aux_lem_392 (h : aux_sym_4990 Ω) {F : V n → ℂ} (hF : aux_sym_8435 Ω 1 F)
    (hl : ∀ l, aux_sym_79 1 (aux_sym_5846 l) F = (-1 : ℂ) ^ (l.1 ⬝ᵥ l.2) • F) : ∃ c : ℂ, F = c • aux_sym_4578 Ω := by
  have h1 : ∀ i : Fin 2, aux_sym_8435 Ω 1 (![F, aux_sym_4578 Ω] i) := Fin.forall_fin_two.2 ⟨hF, h.aux_sym_5811⟩
  have h2 : ∀ i : Fin 2, AuxNs262 1 (![F, aux_sym_4578 Ω] i) :=
    Fin.forall_fin_two.2 ⟨aux_lem_26548 (fun _ => id) hl, aux_lem_19091 h⟩
  have := aux_lem_98 (k := 1) one_ne_zero h (F := ∑ i, ![1, -co 1 F 0 0] i • ![F, aux_sym_4578 Ω] i)
    (by rw [Nat.cast_one]; exact of_complex_lem_818 h1 _) (by rw [Nat.cast_one]; exact AuxNs262.aux_sym_39 h2 _) fun r => by
      rw [Nat.cast_one, sum_eq_lem_158 fun i => (h1 i).continuous_lem_6,
        show (fun i => ((r i : ℕ) : ℤ)) = 0 from funext fun i => by simp]
      simp [aux_eq_lem_16211 h, aux_eq_zero_lem_647, aux_eq_lem_5043]
  exact ⟨co 1 F 0 0, by simpa [add_neg_eq_zero] using this⟩

theorem aux_sym_4990.eq_of_complex_lem_924 (h : aux_sym_4990 Ω) (h' : aux_sym_4990 Ω') {c : ℂ} (k : aux_sym_4578 Ω = c • aux_sym_4578 Ω') : Ω = Ω' := by
  have e (a : n → ℝ) : ex (aux_sym_822 a ⬝ᵥ Ω *ᵥ aux_sym_822 a) = c * ex (aux_sym_822 a ⬝ᵥ Ω' *ᵥ aux_sym_822 a) := by
    rw [← aux_eq_lem_16211 h, ← aux_eq_lem_16211 h', k, co, co, ← MeasureTheory.integral_const_mul]
    simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm]
  have c1 : c = 1 := by simpa [aux_eq_zero_lem_647, aux_eq_lem_5043] using (e 0).symm
  refine sub_eq_zero.1 (aux_sym_1413 (h.1.sub h'.1) fun a => ?_)
  obtain ⟨q, hq⟩ : ∃ q, q = aux_sym_822 a ⬝ᵥ (Ω - Ω') *ᵥ aux_sym_822 a := ⟨_, rfl⟩
  have e1 (t : ℝ) : ex (t ^ 2 * q) = 1 := by
    have := e (t • a)
    rw [c1, one_mul, show aux_sym_822 (t • a) = (t : ℂ) • aux_sym_822 a from funext fun i => by simp [aux_sym_822]] at this
    refine mul_right_cancel₀ (aux_ne_zero_lem_866 (((t : ℂ) • aux_sym_822 a) ⬝ᵥ Ω' *ᵥ ((t : ℂ) • aux_sym_822 a))) ?_
    rw [one_mul, ← aux_lem_32162, ← this, hq]
    simp only [sub_mulVec, dotProduct_sub, mulVec_smul, smul_dotProduct, dotProduct_smul,
      smul_eq_mul]
    ring_nf
  have d := (deriv_of_complex_lem_17 (((hasDerivAt_id ((1 : ℝ) : ℂ)).fun_pow 2).mul_const q)).comp_ofReal
  simp only [id, e1] at d
  rw [← hq]
  simpa using d.unique (hasDerivAt_const _ _)

theorem deriv_eq_zero_of_matrix_complex_lem {U : Set ℂ} (hU : IsOpen U) {W : ℂ → Matrix n n ℂ}
    (hW : ∀ i j, DifferentiableOn ℂ (fun u => W u i j) U) (h : ∀ u ∈ U, aux_sym_4990 (W u)) {τ c : ℂ}
    (hτ : τ ∈ U) (k : ∀ a, IsRat a → deriv (fun u => aux_sym_4578 (W u) a) τ = c * aux_sym_4578 (W τ) a) (i j : n) :
    deriv (fun u => W u i j) τ = 0 := by
  let Φ : ℂ × (n → ℂ) × (n → ℂ) → ℂ := fun z =>
    ex (z.2.1 ⬝ᵥ (W z.1 *ᵥ z.2.1 + z.2.2)) * aux_sym_153 (W z.1) (W z.1 *ᵥ z.2.1 + z.2.2)
  have o : IsOpen (U ×ˢ (Set.univ : Set ((n → ℂ) × (n → ℂ)))) := hU.prod isOpen_univ
  have w (i j) : DifferentiableOn ℂ (fun z : ℂ × (n → ℂ) × (n → ℂ) => W z.1 i j) (U ×ˢ Set.univ) :=
    (hW i j).comp differentiableOn_fst fun _ hz => hz.1
  have aux_sym_7014 : DifferentiableOn ℂ (fun z : ℂ × (n → ℂ) × (n → ℂ) => W z.1 *ᵥ z.2.1 + z.2.2)
      (U ×ˢ Set.univ) := differentiableOn_pi.2 fun i => by
    simp only [Pi.add_apply, mulVec, dotProduct]
    exact (DifferentiableOn.fun_sum fun j _ => (w i j).fun_mul (by fun_prop)).fun_add (by fun_prop)
  have aux_sym_5420 : AnalyticOnNhd ℂ Φ (U ×ˢ Set.univ) :=
    (complex_of_deriv_lem_4 o (complex_deriv_lem_142.comp_differentiableOn
      (DifferentiableOn.fun_sum fun j _ => DifferentiableOn.fun_mul (by fun_prop)
        (differentiableOn_pi.1 aux_sym_7014 j)))).mul (complex_of_matrix_deriv_lem_4 o w aux_sym_7014 fun z hz => h _ hz.1)
  have e1 : (fun a : V n => fderiv ℂ Φ (τ, aux_sym_822 a.1, aux_sym_822 a.2) (1, 0)) = fun a => c * aux_sym_4578 (W τ) a :=
    Continuous.ext_on aux_lem_20540 ((complex_deriv_lem_126 aux_sym_5420).comp_continuous
      (f := fun a : V n => (τ, aux_sym_822 a.1, aux_sym_822 a.2)) (by fun_prop) fun _ => ⟨hτ, trivial⟩)
      (continuous_const.mul (h τ hτ).aux_sym_5811.continuous_lem_6)
      fun a ha => (complex_deriv_lem_168 aux_sym_5420 hτ (aux_sym_822 a.1, aux_sym_822 a.2)).deriv.symm.trans (k a ha)
  let D : Matrix n n ℂ := of fun i j => deriv (fun u => W u i j) τ
  have e2 (a : n → ℝ) : Real.pi * I * (aux_sym_822 a ⬝ᵥ D *ᵥ aux_sym_822 a) = c := by
    have d1 := aux_lem_22989 hU aux_sym_5420 (p := fun x => (aux_sym_822 a, aux_sym_822 x)) (by fun_prop)
      (w := fun x => ex (-((1 : ℝ) * (aux_sym_822 a ⬝ᵥ aux_sym_822 x) + 2 * (aux_decl_329 0 ⬝ᵥ aux_sym_822 x)))) (by fun_prop) hτ
    have d2 : HasDerivAt (fun u => aux_sym_822 a ⬝ᵥ W u *ᵥ aux_sym_822 a) (aux_sym_822 a ⬝ᵥ D *ᵥ aux_sym_822 a) τ :=
      HasDerivAt.fun_sum fun i _ => (HasDerivAt.fun_sum fun j _ =>
        ((hW i j).hasDerivAt (hU.mem_nhds hτ)).mul_const _).const_mul _
    have d3 := d1.unique ((deriv_of_complex_lem_17 d2).congr_of_eventuallyEq
      (Filter.mem_of_superset (hU.mem_nhds hτ) fun u hu => aux_eq_lem_16211 (h u hu) a))
    simp only [fun x => congrFun e1 (a, x), mul_left_comm _ c,
      MeasureTheory.integral_const_mul] at d3
    change c * co 1 (aux_sym_4578 (W τ)) a 0 = _ at d3
    rw [aux_eq_lem_16211 (h τ hτ)] at d3
    exact (mul_right_cancel₀ (aux_ne_zero_lem_866 _) d3).symm
  have c0 : c = 0 := by simpa [aux_eq_zero_lem_647] using (e2 0).symm
  have s : D.IsSymm := IsSymm.ext fun i j => Filter.EventuallyEq.deriv_eq
    (Filter.mem_of_superset (hU.mem_nhds hτ) fun u hu => (h u hu).1.apply i j)
  exact congrFun (congrFun (aux_sym_1413 s fun a => by simpa [c0] using e2 a) i) j

end AuxNs2092.K
