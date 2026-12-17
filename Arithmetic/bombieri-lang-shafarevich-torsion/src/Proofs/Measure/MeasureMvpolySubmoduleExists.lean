import Proofs.Measure.MeasurableMeasureIntegrable7
import Proofs.Measure.MeasurableMeasureIntegral16
import Proofs.Measure.MeasurableMeasureIntegral12
import Proofs.MvPolynomial.MvpolyPolyIdealNeZero6

set_option autoImplicit false
noncomputable section
namespace aux_sym_10601.AuxNs2002
open MvPolynomial MeasureTheory Filter Topology aux_sym_10601.A aux_sym_10583
open scoped ENNReal BoundedContinuousFunction

theorem aux_sym_3555 (r : ℕ) : ∃ (ν : Measure (Fin r → ℂ)) (c : ℝ), aux_sym_6687 ν c := by
  let S : Set (Fin r → ℂ) := Set.univ.pi fun _ => {t | 1 < ‖t‖ ∧ ‖t‖ < 2}
  have o : IsOpen S := isOpen_set_pi Set.finite_univ fun _ _ =>
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have b : volume S ≠ ⊤ := ((measure_mono fun t h => mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg zero_le_two).2
    fun i => (h i trivial).2.le)).trans_lt (measure_closedBall_lt_top (x := 0) (r := 2))).ne
  have n : volume S ≠ 0 := (o.measure_pos _ ⟨fun _ => 3 / 2, fun _ _ => by norm_num⟩).ne'
  have pr := ProbabilityTheory.cond_isProbabilityMeasure_of_finite n b
  refine ⟨ProbabilityTheory.cond volume S, r, pr, ProbabilityTheory.cond_absolutelyContinuous, fun θ h => ?_, ?_, Nat.cast_nonneg _⟩
  · have m : MeasurePreserving (θ * ·) volume volume := volume_preserving_pi fun i =>
      (rotation ⟨θ i, mem_sphere_zero_iff_norm.2 (h i)⟩).measurePreserving
    have e : (θ * ·) ⁻¹' S = S := by ext t; simp [S, h]
    have := (m.restrict_preimage o.measurableSet).map_eq
    rw [e] at this
    rw [ProbabilityTheory.cond, Measure.map_smul, this]
    exact m.measurable.aemeasurable
  · refine (lintegral_mono_ae (g := fun _ => .ofReal r) ?_).trans (by simp)
    filter_upwards [ProbabilityTheory.ae_cond_mem o.measurableSet] with t ht
    refine ENNReal.ofReal_le_ofReal ((Finset.sum_le_card_nsmul _ _ 1 fun i _ => ?_).trans (by simp))
    have := ht i trivial
    rw [abs_of_nonneg (Real.log_nonneg this.1.le)]
    exact (Real.log_le_sub_one_of_pos (by linarith [this.1])).trans (by linarith [this.2])

variable {ι : Type}
theorem eval_lem {P : aux_sym_360 ι} {m : ℕ} (h : P.IsHomogeneous m) (c : ℂ) (x : ι → ℂ) : eval (c • x) P = c ^ m * eval x P := by
  have := MvpolyPolyNs69.hom h c x
  rwa [mul_comm, show (fun i => x i * c) = c • x from funext fun i => mul_comm _ _] at this
theorem small {d : ℕ} (hd : 2 ≤ d) {a c : ℝ} (h : ∀ l, (d : ℝ) ^ l * a ≤ c) : a ≤ 0 := le_of_not_gt fun a0 => by
  obtain ⟨l, hl⟩ := pow_unbounded_of_one_lt (c / a) (show (1 : ℝ) < d by exact_mod_cast hd)
  exact (h l).not_gt ((div_lt_iff₀ a0).1 hl)

section cn
variable {d : ℕ} (A : aux_sym_6599) (C : aux_sym_10149 d) {x : C.κ → ℂ}
theorem aux_ne_zero_lem_774 (m : x ∈ aux_sym_1908 C.J) (n : x ≠ 0) (l : ℕ) : (ev C.F)^[l] x ∈ aux_sym_1908 C.J ∧ (ev C.F)^[l] x ≠ 0 := by
  induction l with
  | zero => exact ⟨m, n⟩
  | succ l h => rw [Function.iterate_succ_apply']; exact ⟨C.maps h.1, fun z => h.2 (C.nz _ h.1 z)⟩
theorem aux_eq_lem_8483 (c : ℂ) (l : ℕ) : (ev C.F)^[l] (c • x) = c ^ d ^ l • (ev C.F)^[l] x := by
  induction l with
  | zero => simp
  | succ l h =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', h, pow_succ d, pow_mul]
    exact funext fun k => eval_lem (C.hom k) (c ^ d ^ l) ((ev C.F)^[l] x)
theorem eq_of_complex_lem_1030 (h0 : integrableIntegralMatrixDef) (m : x ∈ aux_sym_1908 C.J) (n : x ≠ 0) {c : ℂ} (c0 : c ≠ 0) : aux_sym_260 A C (c • x) = aux_sym_260 A C x := by
  unfold aux_sym_260
  congr 1
  funext l
  rw [aux_eq_lem_8483, (h0 A.toAuxStruct122 _ Unit _ (aux_ne_zero_lem_774 C m n l).2).2.2.1 _ (pow_ne_zero _ c0)]
theorem aux_le_lem_2041 (h0 : integrableIntegralMatrixDef) (h : aux_decl_241) (hd : 2 ≤ d) (m : x ∈ aux_sym_1908 C.J) (n : x ≠ 0) : 0 ≤ aux_sym_260 A C x := by
  obtain ⟨c, hc⟩ := (h d C hd).1 A
  refine neg_nonpos.1 (small hd (c := c) fun l => ?_)
  linarith [(abs_le.1 ((hc x m n).1 l)).2, (h0 A.toAuxStruct122 _ Unit _ (aux_ne_zero_lem_774 C m n l).2).2.1]
theorem aux_eq_lem_7689 (h : aux_decl_241) (hd : 2 ≤ d) (m : x ∈ aux_sym_1908 C.J) (n : x ≠ 0) (k : ℕ) : aux_sym_260 A C ((ev C.F)^[k] x) = d ^ k * aux_sym_260 A C x := by
  obtain ⟨c, hc⟩ := (h d C hd).1 A
  have e : ∀ l, |(d : ℝ) ^ l * (aux_sym_260 A C ((ev C.F)^[k] x) - d ^ k * aux_sym_260 A C x)| ≤ 2 * c := fun l => by
    have h1 := abs_le.1 ((hc x m n).1 (l + k))
    have h2 := abs_le.1 ((hc _ (aux_ne_zero_lem_774 C m n k).1 (aux_ne_zero_lem_774 C m n k).2).1 l)
    rw [Function.iterate_add_apply, pow_add] at h1
    exact abs_le.2 ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩
  refine sub_eq_zero.1 (abs_nonpos_iff.1 (small hd (c := 2 * c) fun l => ?_))
  simpa [abs_mul] using e l
abbrev aux_decl_399 (p : Ideal (aux_sym_360 C.κ)) := aux_sym_10448 A p (fun _ : Unit => C) fun _ => X
theorem aux_lem_23598 : ev (X : ι → aux_sym_360 ι) = id := by ext x k; simp [ev]
theorem aux_eq_lem_13447 (p : Ideal (aux_sym_360 C.κ)) : aux_decl_399 A C p = gen p ⊓ Filter.comap (aux_sym_260 A C) (𝓝 0) := by simp [aux_decl_399, aux_sym_10448, aux_lem_23598]
theorem frequently_iff_of_ideal_lem (p : Ideal (aux_sym_360 C.κ)) : (aux_decl_399 A C p).NeBot ↔ ∀ ε > 0, ∃ᶠ x in gen p, |aux_sym_260 A C x| < ε := by
  rw [aux_eq_lem_13447, inf_comm, (Metric.nhds_basis_ball.comap _).inf_neBot_iff]
  simp only [frequently_iff]
  exact forall₂_congr fun ε _ => forall₂_congr fun s _ => exists_congr fun x => by simp [and_comm]
end cn

theorem aux_lem_27281 {p : Ideal (aux_sym_360 ι)} {g : aux_sym_360 ι} (h : g ∉ p) : ∀ᶠ x in gen p, x ∈ aux_sym_1908 p ∧ eval x g ≠ 0 :=
  mem_iInf_of_mem g (mem_iInf_of_mem h (mem_principal_self _))
def auxDef_6198 (F : ι → aux_sym_360 ι) (n : ℕ) (k : ι) : aux_sym_360 ι := (bind₁ F)^[n] (X k)
theorem aux_eq_lem_6268 (F : ι → aux_sym_360 ι) (n : ℕ) (P : aux_sym_360 ι) : bind₁ (auxDef_6198 F n) P = (bind₁ F)^[n] P := by
  rw [← AlgHom.coe_pow]
  exact DFunLike.congr_fun (algHom_ext fun k => by rw [bind₁_X_right, AlgHom.coe_pow]; rfl) P
theorem ideal_comap_eq_lem_2 (F : ι → aux_sym_360 ι) (n : ℕ) (p : Ideal (aux_sym_360 ι)) : (Ideal.comap (bind₁ F))^[n] p = p.comap (bind₁ (auxDef_6198 F n)) := by
  ext P
  rw [Ideal.mem_comap, aux_eq_lem_6268]
  induction n generalizing P with
  | zero => rfl
  | succ n h => rw [Function.iterate_succ_apply', Ideal.mem_comap, h, Function.iterate_succ_apply]
theorem eval_eq_lem_132 {κ : Type} (a : κ → aux_sym_360 ι) (x : ι → ℂ) (P : aux_sym_360 κ) : eval x (bind₁ a P) = eval (ev a x) P := aeval_bind₁ x a P
theorem aux_eq_lem_16010 (F : ι → aux_sym_360 ι) (n : ℕ) (x : ι → ℂ) : ev (auxDef_6198 F n) x = (ev F)^[n] x := by
  induction n generalizing x with
  | zero => exact congrFun aux_lem_23598 x
  | succ n h =>
    rw [Function.iterate_succ_apply, ← h]
    funext k
    rw [ev, auxDef_6198, Function.iterate_succ_apply', eval_eq_lem_132]; rfl
theorem aux_lem_17782 {F : ι → aux_sym_360 ι} {d : ℕ} (h : ∀ k, (F k).IsHomogeneous d) (n : ℕ) (k : ι) : (auxDef_6198 F n k).IsHomogeneous (d ^ n) := by
  induction n with
  | zero => exact isHomogeneous_X _ _
  | succ n ih => rw [auxDef_6198, Function.iterate_succ_apply', pow_succ']; exact ih.aeval F h
theorem comap_of_ideal_lem_3 {κ : Type} {a : κ → aux_sym_360 ι} {e : ℕ} (e0 : 0 < e) (h : ∀ k, (a k).IsHomogeneous e) {p : Ideal (aux_sym_360 ι)} (hp : Hom p) :
    Hom (p.comap (bind₁ a)) := fun P m j => by
  have := hp _ m (e * j)
  have H : ∀ i, bind₁ a (homogeneousComponent i P) ∈ homogeneousSubmodule ι ℂ (e * i) := fun i => (homogeneousComponent_isHomogeneous i P).aeval a h
  rw [← sum_homogeneousComponent P, map_sum, map_sum, Finset.sum_eq_single j] at this
  · rwa [homogeneousComponent_of_mem (H j), ite_eq_left rfl] at this
  · intro i _ n
    rw [homogeneousComponent_of_mem (H i), ite_eq_right fun z => n (Nat.eq_of_mul_eq_mul_left e0 z).symm]
  · intro n
    rw [homogeneousComponent_eq_zero j P (by simpa using n), map_zero, map_zero]

abbrev aux_sym_120 (p : Ideal (aux_sym_360 ι)) (o : ι) : Ideal (aux_sym_360 ι) := p ⊔ .span {X o - 1}
theorem aux_lem_31686 (p : Ideal (aux_sym_360 ι)) (o : ι) : X o - 1 ∈ aux_sym_120 p o := Ideal.mem_sup_right (Ideal.subset_span rfl)
theorem aux_sym_6613 (o : ι) (P : aux_sym_360 ι) : ∃ (D : ℕ) (H : aux_sym_360 ι), H.IsHomogeneous D ∧ ∀ q : Ideal (aux_sym_360 ι), X o - 1 ∈ q → (H ∈ q ↔ P ∈ q) := by
  obtain ⟨D, H, h, e⟩ := MvpolyPolyNs69.aux_sym_5556 o P
  refine ⟨D, H, h, fun q m => ?_⟩
  rw [← Ideal.Quotient.eq_zero_iff_mem, ← Ideal.Quotient.eq_zero_iff_mem, e _ _ ((Ideal.Quotient.eq.2 m).trans (map_one _))]
theorem aux_sym_7887 {p q : Ideal (aux_sym_360 ι)} {o : ι} (hp : Hom p) (m : X o - 1 ∈ q) (h : ∀ e (P : aux_sym_360 ι), P.IsHomogeneous e → (P ∈ q ↔ P ∈ p)) :
    q = aux_sym_120 p o := by
  refine le_antisymm (fun P n => ?_) (sup_le (fun P n => ?_) ((Ideal.span_singleton_le_iff_mem _).2 m))
  · obtain ⟨D, H, hH, e⟩ := aux_sym_6613 o P
    exact (e _ (aux_lem_31686 p o)).1 (Ideal.mem_sup_left ((h _ _ hH).1 ((e q m).2 n)))
  · rw [← sum_homogeneousComponent P]
    exact sum_mem fun j _ => (h _ _ (homogeneousComponent_isHomogeneous j P)).2 (hp P n j)
theorem complex_iff_lem_38 {Ω : Type} [Field Ω] [Algebra ℂ Ω] {y : ι → Ω} {c : Ω} (n : c ≠ 0) {e : ℕ} {P : aux_sym_360 ι} (h : P.IsHomogeneous e) :
    P ∈ aux_sym_407 ℂ (fun k => y k / c) ↔ P ∈ aux_sym_407 ℂ y := by
  simp only [aux_sym_407, RingHom.mem_ker, div_eq_mul_inv]
  rw [MvpolyPolyNs69.hom h, mul_eq_zero, or_iff_left (pow_ne_zero _ (inv_ne_zero n))]
theorem aux_sym_7162 {p : Ideal (aux_sym_360 ι)} (h : p.IsPrime) : ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra ℂ Ω) (y : ι → Ω), aux_sym_407 ℂ y = p := by
  let f := (IsScalarTower.toAlgHom ℂ (aux_sym_360 ι ⧸ p) (FractionRing (aux_sym_360 ι ⧸ p))).comp (Ideal.Quotient.mkₐ ℂ p)
  refine ⟨_, inferInstance, inferInstance, f ∘ X, Ideal.ext fun P => ?_⟩
  rw [aux_sym_407, RingHom.mem_ker, ← aeval_unique f]
  exact (map_eq_zero_iff _ (IsFractionRing.injective (aux_sym_360 ι ⧸ p) (FractionRing (aux_sym_360 ι ⧸ p)))).trans Ideal.Quotient.eq_zero_iff_mem
theorem eq_of_ideal_lem_42 (τ : AuxNs120) (p : Ideal (aux_sym_360 ι)) (o : ι) : aux_sym_1908 (mvpolyIdealRingHomDef_16 τ (aux_sym_120 p o)) = {x ∈ aux_sym_1908 (mvpolyIdealRingHomDef_16 τ p) | x o = 1} := by
  ext x
  simp [aux_sym_1908, mvpolyIdealRingHomDef_16, Ideal.map_sup, Ideal.map_span, aux_sym_407, sub_eq_zero]
theorem of_ideal_lem_116 {d : ℕ} (C : aux_sym_10149 d) {q : Ideal (aux_sym_360 C.κ)} (h : q.IsPrime) {o : C.κ} (m : X o - 1 ∈ q) :
    aux_sym_6058 q (aux_sym_4751 (fun _ : Unit => C) (fun _ => X) 0) := by
  refine ⟨0, 1, 1, one_ne_zero, ?_, ⟨{1}, by simp [Submodule.one_eq_span]⟩, ?_⟩
  · rw [Submodule.one_eq_span, Ne, Submodule.span_singleton_eq_bot]; exact one_ne_zero
  rw [← Submodule.one_eq_span, one_mul, mul_one, mul_one, zero_add, pow_one]
  refine Submodule.span_mono ?_
  rintro _ ⟨_ | k, rfl⟩
  · exact ⟨fun _ => o, by simpa [aux_sym_4751, aux_sym_3151] using Ideal.Quotient.eq.2 m⟩
  · exact ⟨fun _ => k, by simp [aux_sym_4751, aux_sym_3151]⟩
theorem aux_lem_12433 {S T : Set ℕ} (l : S ⊆ T) (h : A.AuxNs282 T) : A.AuxNs282 S := squeeze_zero (fun _ => by positivity) (fun n =>
  div_le_div_of_nonneg_right (Nat.cast_le.2 (Set.ncard_le_ncard (Set.inter_subset_inter_left _ l) ((Set.finite_Iio n).inter_of_right _)))
    (Nat.cast_nonneg _)) h
theorem of_ideal_complex_lem_4 {A : aux_sym_6599} {p : Ideal (aux_sym_360 ι)} {𝓕 : Filter (ι → ℂ)} {μ μ' : aux_sym_7172 ι} (h : idealComplexTendstoDef A p 𝓕 μ) (e : ∀ᵐ τ ∂A.P, μ' τ = μ τ) :
    idealComplexTendstoDef A p 𝓕 μ' := by
  refine ⟨⟨?_, fun ψ => (h.1.2.1 ψ).congr (e.mono fun τ z => by simp only [z]), fun g n => ?_⟩, fun χ ψ w => (h.2 χ ψ w).congr fun y => ?_⟩
  · filter_upwards [h.1.1, e] with τ a b using b ▸ a
  · filter_upwards [h.1.2.2 g n, e] with τ a b using b ▸ a
  · exact integral_congr_ae (e.mono fun τ z => by simp only [z])
end aux_sym_10601.AuxNs2002
