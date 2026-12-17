import Proofs.Measure.MeasureIntegralMvpoly6
import Proofs.MvPolynomial.MvpolyMatrixLinearMapEq12
import Proofs.General.AuxModule12

section

open aux_sym_4781.AuxNs5210
namespace AuxNs4304

open MvPolynomial NumberField Height Module Matrix

section
variable {ν : Type} [Fintype ν] [DecidableEq ν]

noncomputable def aux_sym_1156 (M : ℕ) (Ω : Matrix ν ν ℂ) (b : auxDef_246 ν M) : ℂ :=
  matrixComplexDef_110 Ω (auxDef_9866 b)

noncomputable def matrixComplexOptionDef_12 (Ω : Matrix ν ν ℂ) (a : auxDef_5114 ν) (j : Option ν) : ℂ :=
  ∑' l : ν → ℤ, j.elim 1 (fun i => (l i : ℂ) + a.1 i) *
    complexExpDef_7 ((fun i => (l i : ℂ) + a.1 i) ⬝ᵥ Ω *ᵥ (fun i => (l i : ℂ) + a.1 i) + (fun i =>
      2 * (l i : ℂ) + a.1 i) ⬝ᵥ complexDef_592 a.2)

noncomputable def aux_sym_288 (N : ℕ) (Ω : Matrix ν ν ℂ) (a : auxDef_5114 ν) :
    Matrix (auxDef_246 ν N) (Option ν) ℂ :=
  of fun b j => complexExpDef_7 (auxDef_850 (auxDef_9866 b) a) * matrixComplexOptionDef_12 Ω
    (a + auxDef_9866 b) j

noncomputable def aux_sym_296 (N : ℕ) (Ω : Matrix ν ν ℂ) (a : auxDef_5114 ν) (b : auxDef_246 ν N) : ℂ :=
  aux_sym_288 N Ω a b none

noncomputable def aux_decl_207 (N : ℕ) (Ω : Matrix ν ν ℂ) (a : auxDef_5114 ν) (I : Option ν →
    auxDef_246 ν N) : ℂ :=
  ((aux_sym_288 N Ω a).submatrix I id).det

noncomputable def aux_decl_185 (M : ℕ) (l : (ν → ℤ) × (ν → ℤ)) : auxDef_5114 ν :=
  (M : ℝ)⁻¹ • aux_sym_1429 l

end

def AuxNs352 {L ι : Type} [Field L] (i : L →+* ℂ) (y : ι → L) (v : ι → ℂ) : Prop :=
  ∃ κ : ℂ, κ ≠ 0 ∧ v = κ • (i ∘ y)

structure AuxNs4635 (g M : ℕ) (L : Type) [Field L] where
  Ω : Matrix (Fin g) (Fin g) ℂ
  i : L →+* ℂ
  y : auxDef_246 (Fin g) M → L
  aux_sym_5808 : AuxNs628 Ω
  root : ∃ ζ, i ζ = complexExpDef_7 (1 / M ^ 2)
  aux_sym_8965 : AuxNs352 i y (aux_sym_1156 M Ω)

def AuxNs1855 (g M : ℕ) (C : ℕ → ℕ) : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (z : AuxNs4635 g M L),
  logHeight z.y ≤ C (finrank ℚ L) * (1 + Real.log |(discr L : ℝ)|)

def auxDef_7746 (M : ℕ → ℕ) (C : ℕ → ℕ → ℕ) : Prop := ∀ g, M g ≠ 0 ∧ 8 ∣ M g ∧ AuxNs1855 g (M g) (C g)

def matrixComplexDef_2 (g N : ℕ) : Prop :=
  ∀ Ω : Matrix (Fin g) (Fin g) ℂ, AuxNs628 Ω → ∀ a, aux_decl_207 N Ω a ≠ 0

def numberFieldDef_87 (g N M c : ℕ) : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (z : AuxNs4635 g M L) l w,
  AuxNs352 z.i w (aux_decl_207 N z.Ω (aux_decl_185 M l)) →
    (g + 2) * logHeight z.y ≤ logHeight w + c * finrank ℚ L

def computableDef_57 : Prop := ∃ (N : ℕ → ℕ) (c : ℕ → ℕ → ℕ), Computable N ∧ Computable₂ c ∧
  ∀ g, N g ≠ 0 ∧ 8 ∣ N g ∧ matrixComplexDef_2 g (N g) ∧ ∀ M ≠ 0, N g ∣ M → numberFieldDef_87 g (N g) M (c g M)

def mvpolyMatrixComplexDef_36 : Prop :=
  ∀ (g N k : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ) (Q : MvPolynomial (auxDef_246 (Fin g) N) ℂ),
  AuxNs628 Ω →
  Q.IsHomogeneous k → (∀ a, eval (aux_sym_296 N Ω a) Q = 0) →
    ∀ a j, ∑ b, eval (aux_sym_296 N Ω a) (pderiv b Q) * aux_sym_288 N Ω a b j = 0

def numberFieldDef_16 : Prop :=
  ∀ (g N M : ℕ) (L : Type) [Field L] [NumberField L] (z : AuxNs4635 g M L), M ≠ 0 → N ∣ M →
  ∀ l, ∃ x, AuxNs352 z.i x (aux_sym_296 N z.Ω (aux_decl_185 M l)) ∧ logHeight x ≤ logHeight z.y

def AuxNs2320 : Prop := ∀ (g N M k r : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ)
  (S : Finset (MvPolynomial (Fin r × auxDef_246 (Fin g) N) ℂ)), AuxNs628 Ω → Even N → M ≠ 0 →
    N * k.factorial ∣ M →
  ∑ H ∈ S, H.totalDegree ≤ k →
  (∀ H ∈ S, (∃ d : Fin r → ℕ, H.IsWeightedHomogeneous (fun v => Pi.single v.1 1) d) ∧
    ∃ a : Fin r → auxDef_5114 (Fin g), eval (fun v => aux_sym_296 N Ω (a v.1) v.2) H ≠ 0) →
  ∃ l : Fin r → _, ∀ H ∈ S, eval (fun v => aux_sym_296 N Ω (aux_decl_185 M (l v.1)) v.2) H ≠ 0

def AuxNs1574 (k : ℕ → ℕ → ℕ) : Prop :=
  ∀ (g N M : ℕ) (L : Type) [Field L] [NumberField L] (z : AuxNs4635 g M L),
  Even N → matrixComplexDef_2 g N → M ≠ 0 → N * (k g N).factorial ∣ M →
  ∃ (f : Option (Fin g) → auxDef_246 (Fin g) N) (d : ℕ) (ρ : auxDef_246 (Fin g) N →
    (Fin d → Option (Option (Fin g))) → L), d ≤ k g N ∧
    (∀ (Q : MvPolynomial (Option (Fin g)) ℂ) n, Q.IsHomogeneous n →
      (∀ a, eval (aux_sym_296 N z.Ω a ∘ f) Q = 0) → Q = 0) ∧
    logHeight (fun s : _ × _ => ρ s.1 s.2) ≤ k g N * (logHeight z.y + finrank ℚ L) ∧
    ∀ b ∉ Set.range f, let Q : MvPolynomial _ ℂ := ∑ m, C (z.i (ρ b m)) * ∏ j, X ((m j).elim b f)
      (∀ a, eval (aux_sym_296 N z.Ω a) Q = 0) ∧ ∃ a, eval (aux_sym_296 N z.Ω a) (pderiv b Q) ≠ 0

def AuxNs279 : Prop := ∀ (e : ℕ → ℕ) (k : ℕ → ℕ → ℕ), ∃ m r : ℕ → ℕ → ℕ,
  (Computable e → Computable₂ k → Computable₂ m ∧ Computable₂ r) ∧ ∀ C, AuxNs2565.AuxNs2475 e C →
    mvpolyMatrixComplexDef_36 →
    numberFieldDef_16 → AuxNs2320 → AuxNs1574 k → ∀ g N c, N ≠ 0 → Even N → matrixComplexDef_2 g N →
      numberFieldDef_87 g N (N * (m g N + 1)) c →
        AuxNs1855 g (N * (m g N + 1)) fun d => r g N * (c + 1) * d + ∑ n ∈ Finset.range (r g N), C n d

def auxDef_255 : Prop := ∀ e C, AuxNs2565.AuxNs2475 e C →
  (∃ M C', auxDef_7746 M C' ∧ (Computable₂ C → ∀ g, Computable (C' g))) ∧
    (Computable e → Computable₂ C → ∃ M C', Computable M ∧ Computable₂ C' ∧ auxDef_7746 M C')

end AuxNs4304

end

section

open aux_sym_4781.AuxNs5210
namespace AuxNs4304

open Matrix Complex Topology

variable {ν : Type} [Fintype ν] [DecidableEq ν] {Ω : Matrix ν ν ℂ}

def aux_sym_4232 (a : auxDef_5114 ν) (l : ν → ℤ) (i : ν) : ℂ := (l i : ℂ) + a.1 i

noncomputable def term (Ω : Matrix ν ν ℂ) (a : auxDef_5114 ν) (l : ν → ℤ) : ℂ :=
  complexExpDef_7 (aux_sym_4232 a l ⬝ᵥ Ω *ᵥ aux_sym_4232 a l + (fun i => 2 * (l i : ℂ) + a.1 i) ⬝ᵥ complexDef_592 a.2)

omit [DecidableEq ν] in
theorem sum_eq_of_option_lem_3 (a : auxDef_5114 ν) (j : Option ν) :
    matrixComplexOptionDef_12 Ω a j = ∑' l, j.elim 1 (aux_sym_4232 a l) * term Ω a l := rfl

omit [DecidableEq ν] in
theorem norm_lem_20 (a : auxDef_5114 ν) (l : ν → ℤ) : ‖term Ω a l‖ =
    Real.exp (-(Real.pi * ((fun i => (l i : ℝ) + a.1 i) ⬝ᵥ Ω.map im *ᵥ fun i =>
      (l i : ℝ) + a.1 i))) := by
  have e : aux_sym_4232 a l = complexDef_592 fun i => (l i : ℝ) + a.1 i := by
    funext i; simp [aux_sym_4232, complexDef_592]
  have e' : (fun i => 2 * (l i : ℂ) + a.1 i) = complexDef_592 fun i => 2 * (l i : ℝ) + a.1 i := by
    funext i; simp [complexDef_592]
  rw [term, norm_exp_eq_of_complex_lem_7, e, e', complex_eq_lem_435, add_im, ofReal_im, add_zero,
    eq_of_complex_lem_493, aux_eq_lem_7457]

omit [DecidableEq ν] in
theorem matrix_complex_le_lem_16 (h : (Ω.map im).PosDef) (a : auxDef_5114 ν) (R : ℝ) :
    ∃ ε > 0, ∃ K : ℝ, ∀ W : Matrix ν ν ℂ,
    (∀ i j, ‖W i j - Ω i j‖ ≤ ε) → ∀ l : ν → ℤ,
      Real.exp (R * ∑ i, |(l i : ℝ)|) * ‖term W a l‖ ≤ K * Real.exp (-∑ i, |(l i : ℝ)|) := by
  obtain ⟨c, c0, hc⟩ := sum_le_of_matrix_lem_5 h
  refine ⟨c / 2, by
    positivity, Real.exp ((|R| + 1) * ∑ i, |a.1 i| + (|R| + 1) ^ 2 / (4 * c)), fun W hW l => ?_⟩
  rw [norm_lem_20, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  set x : ν → ℝ := fun i => (l i : ℝ) + a.1 i with hx
  have h1 := hc x
  have h2 : |x ⬝ᵥ (W.map im - Ω.map im) *ᵥ x| ≤ c / 2 * (∑ i, |x i|) * ∑ i, |x i| := by
    refine sum_le_lem_296 _ _ fun i => ?_
    change |(W.map im - Ω.map im) i ⬝ᵥ x| ≤ _
    rw [dotProduct_comm]
    exact sum_le_lem_296 _ _ fun j => (abs_im_le_norm (W i j - Ω i j)).trans (hW i j)
  have h3 : ∑ i, |(l i : ℝ)| ≤ ∑ i, |x i| + ∑ i, |a.1 i| := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => by simpa [hx] using abs_sub (x i) (a.1 i)
  have t0 : 0 ≤ ∑ i, |(l i : ℝ)| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  rw [sub_mulVec, dotProduct_sub] at h2
  generalize ∑ i, |x i| = s at h1 h2 h3
  have h4 : (|R| + 1) * s - (|R| + 1) ^ 2 / (4 * c) ≤ c * s ^ 2 := by
    have : 0 ≤ (2 * c * s - (|R| + 1)) ^ 2 / (4 * c) := by positivity
    have e : (2 * c * s - (|R| + 1)) ^ 2 / (4 * c) =
      c * s ^ 2 - (|R| + 1) * s + (|R| + 1) ^ 2 / (4 * c) := by field_simp; ring
    linarith
  have h5 : c / 2 * s ^ 2 ≤ x ⬝ᵥ W.map im *ᵥ x := by nlinarith [(abs_le.1 h2).1]
  have aux_sym_10106 := mul_le_mul Real.two_le_pi h5 (by positivity) Real.pi_pos.le
  have h7 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ |R| + 1 by positivity)
  have h_step_21241 := mul_le_mul_of_nonneg_right (le_abs_self R) t0
  linarith

omit [DecidableEq ν] in
theorem norm_le_lem_176 (a : auxDef_5114 ν) (m : List ν) : ∃ K : ℝ, ∀ l : ν → ℤ,
    ‖(m.map (aux_sym_4232 a l)).prod‖ ≤ K * Real.exp (m.length * ∑ i, |(l i : ℝ)|) := by
  induction m with
  | nil => exact ⟨1, by simp⟩
  | cons i m ih =>
    obtain ⟨K, hK⟩ := ih
    refine ⟨(1 + |a.1 i|) * K, fun l => ?_⟩
    have t0 : 0 ≤ ∑ i, |(l i : ℝ)| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have h1 : |(l i : ℝ)| ≤ ∑ i, |(l i : ℝ)| :=
      Finset.single_le_sum (f := fun i => |(l i : ℝ)|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
    have h2 := Real.add_one_le_exp (∑ i, |(l i : ℝ)|)
    have h3 : ‖aux_sym_4232 a l i‖ ≤ (1 + |a.1 i|) * Real.exp (∑ i, |(l i : ℝ)|) := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_intCast, norm_real, Real.norm_eq_abs]
      nlinarith [abs_nonneg (a.1 i)]
    rw [List.map_cons, List.prod_cons, norm_mul, List.length_cons, Nat.cast_succ,
      add_mul (m.length : ℝ), one_mul,
      Real.exp_add]
    exact (mul_le_mul h3 (hK l) (norm_nonneg _) (by positivity)).trans_eq (by ring)

theorem norm_prod_of_list_lem (h : (Ω.map im).PosDef) (a : auxDef_5114 ν) (m : List ν) :
    Summable fun l => ‖(m.map (aux_sym_4232 a l)).prod * term Ω a l‖ := by
  obtain ⟨K, hK⟩ := norm_le_lem_176 a m
  obtain ⟨ε, ε0, K', hK'⟩ := matrix_complex_le_lem_16 h a m.length
  refine (exp_sum_lem_4.mul_left (|K| * K')).of_nonneg_of_le (fun _ =>
    norm_nonneg _) fun l => ?_
  rw [norm_mul, mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hK' Ω (fun i j => by
    simpa using ε0.le) l) (abs_nonneg K))
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((hK l).trans
    (mul_le_mul_of_nonneg_right (le_abs_self K) (Real.exp_pos _).le)) (norm_nonneg _)

theorem norm_of_option_lem_2 (h : (Ω.map im).PosDef) (a : auxDef_5114 ν) (j : Option ν) :
    Summable fun l => ‖j.elim 1 (aux_sym_4232 a l) * term Ω a l‖ := by
  simpa using norm_prod_of_list_lem h a j.toList |>.congr fun l => by cases j <;> simp

omit [DecidableEq ν] in
theorem aux_eq_lem_12859 (h : Ω.IsSymm) (a : auxDef_5114 ν) : matrixComplexOptionDef_12 Ω a none = matrixComplexDef_110 Ω a := by
  rw [sum_eq_of_option_lem_3, matrixComplexDef_110, matrixComplexSumDef_18, ← tsum_mul_left]
  refine tsum_congr fun l => ?_
  have e : aux_sym_4232 a l = (fun i => (l i : ℂ)) + complexDef_592 a.1 := rfl
  have e' : (fun i => 2 * (l i : ℂ) + a.1 i) = (fun i => (l i : ℂ)) + (fun i =>
    (l i : ℂ)) + complexDef_592 a.1 := by
    funext i; simp [complexDef_592, two_mul]
  rw [Option.elim_none, one_mul, term, ← eq_of_complex_lem_1045, e, e']
  simp only [matrixComplexDef_131, two_smul, mulVec_add, dotProduct_add, add_dotProduct]
  rw [eq_of_complex_lem_152 h (complexDef_592 a.1) (fun i => (l i : ℂ))]
  congr 1
  ring

omit [DecidableEq ν] in
theorem eq_of_option_lem_77 (a : auxDef_5114 ν) (l : (ν → ℤ) × (ν → ℤ)) (j : Option ν) :
    matrixComplexOptionDef_12 Ω (a + aux_sym_1429 l) j = complexExpDef_7 ((l.1 ⬝ᵥ l.2 : ℤ) + auxDef_850 a
      (aux_sym_1429 l)) * matrixComplexOptionDef_12 Ω a j := by
  rw [sum_eq_of_option_lem_3, sum_eq_of_option_lem_3, ← (Equiv.addRight l.1).tsum_eq (fun n =>
    j.elim 1 (aux_sym_4232 a n) * term Ω a n), ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  have e : aux_sym_4232 (a + aux_sym_1429 l) n = aux_sym_4232 a (n + l.1) := by
    funext i; simp [aux_sym_4232, aux_sym_1429]; ring
  have e' : (fun i => 2 * (n i : ℂ) + (a + aux_sym_1429 l).1 i) ⬝ᵥ complexDef_592
    (a + aux_sym_1429 l).2 =
      ((l.1 ⬝ᵥ l.2 : ℤ) + auxDef_850 a (aux_sym_1429 l)) + (fun i =>
        2 * ((n + l.1) i : ℂ) + a.1 i) ⬝ᵥ complexDef_592 a.2 +
        2 * (n ⬝ᵥ l.2 : ℤ) := by
    simp only [dotProduct, auxDef_850, complexDef_592, aux_sym_1429, Prod.fst_add, Prod.snd_add,
      Pi.add_apply]
    push_cast
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [Equiv.coe_addRight, term, term, e, e', mul_left_comm, ← eq_of_complex_lem_1045, ← add_assoc,
    eq_of_complex_lem_1045 _ (2 * _),
    aux_eq_lem_8318, mul_one, add_left_comm]

end AuxNs4304

end

section

open aux_sym_4781.AuxNs5192 aux_sym_4781.AuxNs5210
namespace AuxNs4304

open Matrix Complex Topology

variable {ν : Type} [Fintype ν] [DecidableEq ν] {Ω : Matrix ν ν ℂ}

theorem complex_of_matrix_deriv_lem_2 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] {U : Set E}
    (hU : IsOpen U) {W : E → Matrix ν ν ℂ} (hW : ∀ i j, DifferentiableOn ℂ (fun u => W u i j) U)
    (h : ∀ u ∈ U, ((W u).map im).PosDef) (a : auxDef_5114 ν) (j : Option ν) :
      AnalyticOnNhd ℂ (fun u => matrixComplexOptionDef_12 (W u) a j) U := by
  simp only [sum_eq_of_option_lem_3]
  refine complex_sum_of_deriv_lem_2 hU (fun l =>
    DifferentiableOn.const_mul (complex_deriv_lem_52.comp_differentiableOn ?_) _) fun u hu => ?_
  · simp only [dotProduct, mulVec]
    exact (DifferentiableOn.fun_sum fun i _ => DifferentiableOn.const_mul
      (DifferentiableOn.fun_sum fun j _ => (hW i j).mul_const _) _).add_const _
  · obtain ⟨ε, hε, K, hK⟩ := matrix_complex_le_lem_16 (h u hu) a j.toList.length
    obtain ⟨K', hK'⟩ := norm_le_lem_176 a j.toList
    have h1 : ∀ᶠ x in 𝓝 u, ∀ i j, ‖W x i j - W u i j‖ ≤ ε := by
      simp only [Filter.eventually_all]
      intro i j
      filter_upwards [Metric.tendsto_nhds.1 ((hW i j).continuousOn.continuousAt
        (hU.mem_nhds hu)).tendsto ε hε]
        with x hx using ((dist_eq_norm _ _).symm.trans_lt hx).le
    refine ⟨fun l => |K'| * (K * Real.exp (-∑ i, |(l i : ℝ)|)),
      (exp_sum_lem_4.mul_left _).mul_left _, ?_⟩
    filter_upwards [h1] with x hx l
    have h2 : ‖j.elim 1 (aux_sym_4232 a l)‖ ≤ |K'| * Real.exp (j.toList.length * ∑ i, |(l i : ℝ)|) :=
      (le_of_eq (by cases j <;> simp)).trans ((hK' l).trans (by gcongr; exact le_abs_self _))
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_right h2 (norm_nonneg _)).trans
      ((mul_assoc _ _ _).trans_le (mul_le_mul_of_nonneg_left (hK _ hx l) (abs_nonneg _)))

theorem deriv_sum_of_complex_lem_5 {ι : Type} {c t : ι → ℂ} {u : ι →
    ℝ} {r : ℝ} (hr : 0 < r) (hu : Summable u)
    (hb : ∀ l, ∀ s ∈ Metric.ball (0 : ℂ) r, ‖complexExpDef_7 (s * c l) * t l‖ ≤ u l) :
    HasDerivAt (fun s => ∑' l, complexExpDef_7 (s * c l) * t l) (Real.pi * I * ∑' l, c l * t l) 0 := by
  have hd : ∀ l, DifferentiableOn ℂ (fun s => complexExpDef_7 (s * c l) * t l) (Metric.ball 0 r) := fun l =>
    ((complex_deriv_lem_52.comp (by fun_prop)).mul_const _).differentiableOn
  have h1 := (differentiableOn_tsum_of_summable_norm hu hd Metric.isOpen_ball hb).differentiableAt
    (Metric.ball_mem_nhds 0 hr)
  have h2 := hasSum_deriv_of_summable_norm hu hd Metric.isOpen_ball hb (Metric.mem_ball_self hr)
  have h3 : ∀ l, deriv (fun s => complexExpDef_7 (s * c l) * t l) 0 = Real.pi * I * (c l * t l) :=
    fun l => by
    have := ((((hasDerivAt_id (0 : ℂ)).mul_const (c l)).const_mul (Real.pi * I)).cexp.mul_const
      (t l)).deriv
    simpa [complexExpDef_7, mul_assoc] using this
  simp only [h3] at h2
  rw [← tsum_mul_left, h2.tsum_eq]
  exact h1.hasDerivAt

theorem complex_deriv_of_matrix_lem_24 (h : (Ω.map im).PosDef) (D : Matrix ν ν ℂ) (a : auxDef_5114 ν) :
    HasDerivAt (fun s : ℂ => matrixComplexOptionDef_12 (Ω + s • D) a none)
      (Real.pi * I * ∑' l, (aux_sym_4232 a l ⬝ᵥ D *ᵥ aux_sym_4232 a l) * term Ω a l) 0 := by
  obtain ⟨ε, hε, K, hK⟩ := matrix_complex_le_lem_16 h a 0
  have e : ∀ (s : ℂ) l, term (Ω + s • D) a l = complexExpDef_7 (s * (aux_sym_4232 a l ⬝ᵥ D *ᵥ aux_sym_4232 a l)) * term
    Ω a l := fun s l => by
    rw [term, term, ← eq_of_complex_lem_1045, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul,
      smul_eq_mul]
    congr 1
    ring
  have h0 : 0 < ∑ p : ν × ν, ‖D p.1 p.2‖ + 1 := by positivity
  simp only [sum_eq_of_option_lem_3, Option.elim, one_mul, e]
  refine deriv_sum_of_complex_lem_5 (div_pos hε h0) (exp_sum_lem_4.mul_left K) fun l s hs =>
    ?_
  rw [mem_ball_zero_iff, lt_div_iff₀ h0] at hs
  simpa [e] using hK (Ω + s • D) (fun i j => by
    have := Finset.single_le_sum (f := fun p : ν × ν => ‖D p.1 p.2‖) (fun _ _ =>
      norm_nonneg _) (Finset.mem_univ (i, j))
    rw [Matrix.add_apply, add_sub_cancel_left, Matrix.smul_apply, norm_smul]
    exact (mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg s)).trans hs.le) l

theorem sum_lem_56 (h : Ω.IsSymm) (c a : auxDef_5114 ν) :
    aux_decl_655 1 c (matrixComplexDef_110 Ω) a =
    complexExpDef_7 (complexDef_592 a.1 ⬝ᵥ matrixComplexDef_131 Ω a) * ∑' l,
      complexExpDef_7 (2 * (aux_sym_4232 c l ⬝ᵥ matrixComplexDef_131 Ω a)) * term Ω c l := by
  rw [aux_decl_655, ← aux_eq_lem_12859 h, sum_eq_of_option_lem_3, ← tsum_mul_left, ← tsum_mul_left]
  refine tsum_congr fun l => ?_
  have e₁ : aux_sym_4232 (a + c) l = complexDef_592 a.1 + aux_sym_4232 c l :=
    funext fun i => by simp [aux_sym_4232, complexDef_592]; ring
  have e₂ : ∀ b : auxDef_5114 ν,
    (fun i => 2 * (l i : ℂ) + b.1 i) = 2 • aux_sym_4232 b l - complexDef_592 b.1 := fun b =>
    funext fun i => by simp [aux_sym_4232, complexDef_592]; ring
  rw [term, term, e₂, e₂, e₁]
  simp only [Option.elim, one_mul, ← eq_of_complex_lem_1045, auxDef_850, matrixComplexDef_131, ofReal_sub,
    ← complex_eq_lem_435, ofReal_one,
    Prod.fst_add, Prod.snd_add, aux_eq_lem_15005, mulVec_add, add_dotProduct, dotProduct_add,
      two_smul, sub_dotProduct,
    eq_of_complex_lem_152 h (complexDef_592 a.1) (aux_sym_4232 c l),
      dotProduct_comm (complexDef_592 c.2)]
  congr 1
  ring

theorem deriv_of_complex_lem_21 (h : (Ω.map im).PosDef) (c : auxDef_5114 ν) (z : ν → ℂ) :
    HasDerivAt (fun s : ℂ => ∑' l, complexExpDef_7 (s * (2 * (aux_sym_4232 c l ⬝ᵥ z))) * term Ω c l)
      (2 * Real.pi * I * ((fun i => matrixComplexOptionDef_12 Ω c (some i)) ⬝ᵥ z)) 0 := by
  obtain ⟨ε, hε, K, hK⟩ := matrix_complex_le_lem_16 h c (Real.pi * (2 * ‖z‖))
  have h1 := deriv_sum_of_complex_lem_5 (c := fun l => 2 * (aux_sym_4232 c l ⬝ᵥ z)) (t := term Ω c) one_pos
    ((exp_sum_lem_4.mul_left K).mul_left (Real.exp (Real.pi * (2 * ‖z‖) * ∑ i,
      |c.1 i|))) fun l s hs => by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (hK Ω (fun _ _ => by
        simpa using hε.le) l) (Real.exp_pos _).le)
      rw [norm_mul, ← mul_assoc (Real.exp _), ← Real.exp_add, norm_exp_eq_of_complex_lem_7, ← mul_add,
        ← Finset.sum_add_distrib,
        mul_assoc, ← mul_neg]
      gcongr
      have h2 : ‖aux_sym_4232 c l ⬝ᵥ z‖ ≤ ‖z‖ * ∑ i, (|c.1 i| + |(l i : ℝ)|) := by
        rw [Finset.mul_sum]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        rw [norm_mul, mul_comm, add_comm]
        exact mul_le_mul (norm_le_pi_norm z i) ((norm_add_le _ _).trans (by
          simp)) (norm_nonneg _) (norm_nonneg _)
      refine (neg_le_abs _).trans ((abs_im_le_norm _).trans ?_)
      rw [norm_mul, norm_mul, mul_assoc, Complex.norm_two]
      exact (mul_le_of_le_one_left (by positivity) (mem_ball_zero_iff.1 hs).le).trans (by gcongr)
  convert h1 using 1
  have h3 : HasSum (fun l => ∑ i, aux_sym_4232 c l i * term Ω c l * z i) ((fun i =>
    matrixComplexOptionDef_12 Ω c (some i)) ⬝ᵥ z) :=
    hasSum_sum fun i _ => (norm_of_option_lem_2 h c (some i)).of_norm.hasSum.mul_right _
  rw [← h3.tsum_eq, mul_comm 2, mul_right_comm _ 2, mul_assoc _ 2, ← tsum_mul_left (a := 2)]
  congr 2
  funext l
  rw [dotProduct, mul_assoc, Finset.sum_mul]
  exact congrArg _ (Finset.sum_congr rfl fun i _ => by ring)

theorem deriv_lem_2 (h : AuxNs628 Ω) (c a : auxDef_5114 ν) :
    HasDerivAt (fun t : ℝ => aux_decl_655 1 c (matrixComplexDef_110 Ω) (t • a))
    (2 * Real.pi * I * ((fun i => matrixComplexOptionDef_12 Ω c (some i)) ⬝ᵥ matrixComplexDef_131 Ω a)) 0 := by
  have h1 : HasDerivAt (fun s : ℂ => complexExpDef_7 (s * s * (complexDef_592 a.1 ⬝ᵥ matrixComplexDef_131 Ω a))) 0
    0 := by
    simpa [complexExpDef_7] using ((((hasDerivAt_id' (0 : ℂ)).mul (hasDerivAt_id' 0)).mul_const
      (complexDef_592 a.1 ⬝ᵥ matrixComplexDef_131 Ω a)).const_mul
      (Real.pi * I)).cexp
  have h2 := HasDerivAt.comp_ofReal (z := 0) (h1.mul (deriv_of_complex_lem_21 h.2 c (matrixComplexDef_131 Ω a)))
  convert h2 using 1
  · funext t
    simp only [sum_lem_56 h.1, complex_eq_lem_556, Prod.smul_fst, complex_eq_lem_749,
      smul_dotProduct, dotProduct_smul,
      smul_eq_mul, Pi.mul_apply, mul_assoc, mul_left_comm (t : ℂ) 2]
  · simp [complexExpDef_7]

end AuxNs4304

end
