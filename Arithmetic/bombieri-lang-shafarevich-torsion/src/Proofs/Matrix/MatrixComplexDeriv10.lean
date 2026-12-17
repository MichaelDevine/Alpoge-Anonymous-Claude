import Proofs.General.AuxModule57
import Proofs.MvPolynomial.MvpolyMatrix
import Proofs.Matrix.MatrixRingHomPrimeDefs
import Proofs.Matrix.MatrixRingHomAlgHom6
import Proofs.Matrix.MatrixRingHomAlgHomEq3
import Proofs.Convex.ConvexMatrixComplex

set_option linter.unusedSectionVars false
open Module Matrix AuxNs2092.K aux_sym_1701 AuxNs1944
noncomputable section
namespace aux_sym_4240.K.aux_sym_2504

variable {g r : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

theorem of_complex_lem_840 (s : aux_sym_4990 Ω) (c : ℂ) : aux_sym_4644 (fun t : ℚ => ex t) fun a => c * aux_sym_4578 Ω (aux_sym_152 a) := by
  have t := aux_lem_20576 s (r := 2) two_ne_zero
  have k : ∀ a : Fin 4 → aux_sym_9092 (Fin g),
      2 ^ Fintype.card (Fin g) * ∏ i, c * aux_sym_4578 Ω (aux_sym_152 (a i - (2 : ℚ)⁻¹ • ∑ j, a j)) =
      ∑ b : aux_sym_6119 (Fin g) 2, ex (aux_sym_4960 (aux_sym_9366 b) (∑ j, a j) : ℚ) * ∏ i, c * aux_sym_4578 Ω (aux_sym_152 (a i + aux_sym_9366 b)) := fun a => by
    have e : 2 • (2 : ℚ)⁻¹ • ∑ j, a j = ∑ j, a j := by
      rw [← Nat.cast_smul_eq_nsmul ℚ, Nat.cast_ofNat, smul_inv_smul₀ two_ne_zero]
    have := aux_sym_2950.T.card_sum_of_matrix_lem_3 s (r := 2) (m := 4) two_ne_zero (fun _ => 1)
      (by simp) (fun _ => by simp) a ((2 : ℚ)⁻¹ • ∑ j, a j)
      (by simp only [aux_sym_2950.T.aux_eq_lem_10326, e])
    simp only [aux_sym_2950.T.aux_eq_lem_10326, e, Nat.cast_ofNat] at this
    simp only [Finset.prod_mul_distrib, Finset.prod_const, mul_left_comm _ (c ^ _),
      ← Finset.mul_sum, this]
  refine ⟨⟨t.add, t.one, fun a => congrArg _ (t.even a), fun a l h => ?_, 0, fun a => ?_⟩, k⟩
  · exact (congrArg _ (t.aux_sym_5201 a l h)).trans (mul_left_comm _ _ _)
  · simpa only [Pi.zero_apply, zero_add, Nat.cast_ofNat] using k a

theorem of_complex_lem_686 (s : aux_sym_4990 Ω) {c : ℂ} (h : c ≠ 0) : AuxNs2836 2 fun a => c * aux_sym_4578 Ω (aux_sym_152 a) := fun a => by
  obtain ⟨b, hb⟩ := Function.ne_iff.1 (s.aux_ne_zero_lem_1108 even_two two_ne_zero ((2 : ℝ)⁻¹ • aux_sym_152 a))
  refine ⟨aux_sym_9366 b, aux_iff_lem_1005.2 ⟨(fun i => (b.1 i : ℕ), fun i => (b.2 i : ℕ)), ?_⟩, mul_ne_zero h ?_⟩
  · ext i <;> simp [aux_sym_9366, auxDef_6564] <;> ring
  · rw [AuxNs2092.K.aux_sym_317, aux_sym_79, Nat.cast_ofNat, smul_inv_smul₀ two_ne_zero] at hb
    rw [aux_eq_lem_15161, aux_eq_lem_1528]
    exact right_ne_zero_of_mul hb

theorem complex_deriv_exists_of_matrix_lem_2 {U : Set ℂ} (hU : IsOpen U) {W : ℂ → Matrix (Fin g) (Fin g) ℂ}
    (hW : ∀ i j, Differentiable ℂ fun u => W u i j) (h : ∀ u ∈ U, aux_sym_4990 (W u)) {τ : ℂ} (hτ : τ ∈ U) :
    ∃ D : V (Fin g) → ℂ, Continuous D ∧ ∀ a, HasDerivAt (fun u => aux_sym_4578 (W u) a) (D a) τ := by
  let Φ : ℂ × (Fin g → ℂ) × (Fin g → ℂ) → ℂ := fun z =>
    ex (z.2.1 ⬝ᵥ (W z.1 *ᵥ z.2.1 + z.2.2)) * aux_sym_153 (W z.1) (W z.1 *ᵥ z.2.1 + z.2.2)
  have o : IsOpen (U ×ˢ (Set.univ : Set ((Fin g → ℂ) × (Fin g → ℂ)))) := hU.prod isOpen_univ
  have w (i j) : DifferentiableOn ℂ (fun z : ℂ × (Fin g → ℂ) × (Fin g → ℂ) => W z.1 i j)
      (U ×ˢ Set.univ) := ((hW i j).comp differentiable_fst).differentiableOn
  have aux_sym_7014 : DifferentiableOn ℂ (fun z : ℂ × (Fin g → ℂ) × (Fin g → ℂ) => W z.1 *ᵥ z.2.1 + z.2.2)
      (U ×ˢ Set.univ) := differentiableOn_pi.2 fun i => by
    simp only [Pi.add_apply, mulVec, dotProduct]
    exact (DifferentiableOn.fun_sum fun j _ => (w i j).fun_mul (by fun_prop)).fun_add (by fun_prop)
  have aux_sym_5420 : AnalyticOnNhd ℂ Φ (U ×ˢ Set.univ) :=
    (complex_of_deriv_lem_4 o (complex_deriv_lem_148.comp_differentiableOn
      (DifferentiableOn.fun_sum fun j _ => DifferentiableOn.fun_mul (by fun_prop)
        (differentiableOn_pi.1 aux_sym_7014 j)))).mul (complex_of_matrix_deriv_lem_4 o w aux_sym_7014 fun z hz => h _ hz.1)
  exact ⟨fun a => fderiv ℂ Φ (τ, aux_sym_822 a.1, aux_sym_822 a.2) (1, 0), (AuxNs824.complex_deriv_lem_126 aux_sym_5420).comp_continuous
    (f := fun a : V (Fin g) => (τ, aux_sym_822 a.1, aux_sym_822 a.2)) (by fun_prop) fun _ => ⟨hτ, trivial⟩,
    fun a => AuxNs824.complex_deriv_lem_168 aux_sym_5420 hτ (aux_sym_822 a.1, aux_sym_822 a.2)⟩

theorem complex_deriv_injective_lem (d : 4 ∣ r) (z : r ≠ 0) {u : AuxNs30 g} (s : aux_sym_4990 (aux_sym_10448 u)) :
    Function.Injective (fderiv ℂ (aux_decl_458 r) u) := by
  refine (injective_iff_map_eq_zero _).2 fun t ht => ?_
  let W : ℂ → Matrix (Fin g) (Fin g) ℂ := fun x => aux_sym_10448 (u + x • t)
  have aux_sym_5737 : W 0 = aux_sym_10448 u := by simp [W]
  have aux_sym_4404 (i j) (x : ℂ) : HasDerivAt (fun x => W x i j) (t.2 s(i, j)) x := by
    simpa [W, aux_sym_10448] using ((hasDerivAt_id x).mul_const (t.2 s(i, j))).const_add (u.2 s(i, j))
  have hW (i j) : Differentiable ℂ fun x => W x i j := fun x => (aux_sym_4404 i j x).differentiableAt
  have o : IsOpen {x : ℂ | aux_sym_4990 (W x)} :=
    aux_nonempty_lem_62.1.preimage (f := fun x : ℂ => u + x • t) (by fun_prop)
  have m : (0 : ℂ) ∈ {x : ℂ | aux_sym_4990 (W x)} := show aux_sym_4990 (W 0) from aux_sym_5737 ▸ s
  obtain ⟨D, c, hD⟩ := complex_deriv_exists_of_matrix_lem_2 o hW (fun _ => id) m
  have h_step_53478 (a) : HasDerivAt (fun x : ℂ => Complex.exp (u.1 + x * t.1) * aux_sym_4578 (W x) a)
      (Complex.exp u.1 * (t.1 * aux_sym_4578 (aux_sym_10448 u) a + D a)) 0 := by
    refine ((((hasDerivAt_id (0 : ℂ)).mul_const t.1).const_add u.1).cexp.fun_mul (hD a)).congr_deriv ?_
    simp only [id, zero_mul, add_zero, aux_sym_5737]
    ring
  have l : HasDerivAt (fun x : ℂ => aux_decl_458 r (u + x • t)) 0 0 :=
    ht ▸ (complex_lem_169 u s).differentiableAt.hasFDerivAt.hasLineDerivAt t
  have k := deriv_eq_zero_of_complex_eventually_lem (θ := fun x a => Complex.exp (u.1 + x * t.1) * aux_sym_4578 (W x) (aux_sym_152 a))
    (Filter.mem_of_superset (o.mem_nhds m) fun x hx => of_complex_lem_840 hx _)
    (of_complex_lem_686 m (Complex.exp_ne_zero _)) (fun a => (h_step_53478 _).differentiableAt) fun a ha => by
      obtain ⟨q, rfl⟩ := d
      obtain ⟨b, y, rfl⟩ := aux_eq_lem_5893 z (b := a) (by rw [mul_comm, mul_smul]; exact nsmul_mem ha _)
      have := (hasDerivAt_pi.1 l b).const_mul (ex ((y.1 ⬝ᵥ y.2 : ℤ) - sym (aux_sym_5846 y) (aux_sym_152 (aux_sym_9366 b))))
      rw [Pi.zero_apply, mul_zero] at this
      refine (this.congr_of_eventuallyEq (Filter.mem_of_superset (o.mem_nhds m) fun x hx => ?_)).deriv
      simp only [Set.mem_ofPred_eq]
      rw [aux_eq_lem_15161, aux_eq_lem_16112, aux_eq_lem_395 hx, mul_left_comm]
      rfl
  have e : (fun a => t.1 * aux_sym_4578 (aux_sym_10448 u) a + D a) = fun _ => 0 :=
    Continuous.ext_on (aux_sym_2702 le_rfl) ((s.aux_sym_5811.continuous_lem_6.const_mul _).add c) continuous_const (by
      rintro _ ⟨a, ha, rfl⟩
      exact (mul_eq_zero.1 ((h_step_53478 _).deriv.symm.trans (k a ha))).resolve_left (Complex.exp_ne_zero _))
  have t2 : t.2 = 0 := funext fun i => Sym2.inductionOn i fun i j => (aux_sym_4404 i j 0).deriv.symm.trans
    (deriv_eq_zero_of_matrix_complex_lem (c := -t.1) o (fun i j => (hW i j).differentiableOn) (fun _ => id) m
      (fun a _ => by rw [(hD a).deriv, aux_sym_5737]; linear_combination congrFun e a) i j)
  obtain ⟨a, ha⟩ := Function.ne_iff.1 s.aux_ne_zero_lem_255
  have aux_sym_5425 : W = fun _ => aux_sym_10448 u := by
    funext x
    ext i j
    simp [W, aux_sym_10448, t2]
  have aux_sym_1531 : D a = 0 := by
    have := hD a
    rw [aux_sym_5425] at this
    exact this.unique (hasDerivAt_const _ _)
  have := congrFun e a
  rw [aux_sym_1531, add_zero] at this
  exact Prod.ext ((mul_eq_zero.1 this).resolve_right ha) t2

end aux_sym_4240.K.aux_sym_2504

end
