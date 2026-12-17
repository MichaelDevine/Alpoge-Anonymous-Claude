import Proofs.Measure.MeasurableMeasureIntegrable7

set_option autoImplicit false
noncomputable section
namespace aux_sym_10601.MeasurableMeasureNs88.MeasurableMeasureNs
open MvPolynomial MeasureTheory Filter Topology Set aux_sym_10601.A
variable {ι : Type}

theorem aux_sym_6534 {p : Ideal (aux_sym_360 ι)} {x : ι → ℂ} : x ∈ aux_sym_1908 p ↔ ∀ g ∈ p, eval x g = 0 := Iff.rfl

theorem aux_sym_1793 [Finite ι] {p : Ideal (aux_sym_360 ι)} (hp : p.IsPrime) (g : aux_sym_360 ι) (h : ∀ x ∈ aux_sym_1908 p, eval x g = 0) : g ∈ p := by
  rw [← MvPolynomial.IsPrime.vanishingIdeal_zeroLocus (K := ℂ) p]
  exact h

theorem aux_decl_210 {p : Ideal (aux_sym_360 ι)} (hp : p.IsPrime) : (gen p).HasBasis (· ∉ p) fun g => {x ∈ aux_sym_1908 p | eval x g ≠ 0} :=
  hasBasis_biInf_principal' (fun a ha b hb => ⟨a * b, fun h => (hp.mem_or_mem h).elim ha hb,
    fun _ h => ⟨h.1, fun e => h.2 (by rw [map_mul, e, zero_mul])⟩, fun _ h => ⟨h.1, fun e => h.2 (by rw [map_mul, e, mul_zero])⟩⟩)
    ⟨1, (Ideal.ne_top_iff_one p).1 hp.ne_top⟩

theorem aux_sym_6674 {κ : Type} [Fintype κ] [DecidableEq κ] {T : Set (κ → ℂ)} (h : ∀ v : κ → ℂ, (∀ y ∈ T, ∑ i, v i * y i = 0) → v = 0) :
    ∃ y : κ → κ → ℂ, (∀ i, y i ∈ T) ∧ (Matrix.of y).det ≠ 0 := by
  have sp : Submodule.span ℂ T = ⊤ := by
    by_contra n
    obtain ⟨φ, n, k⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 n)
    have e : ∀ x, φ x = ∑ i, (φ fun j => if i = j then 1 else 0) * x i := fun x => by
      rw [LinearMap.pi_apply_eq_sum_univ φ x]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    have := h _ fun y hy => (e y).symm.trans (k (Submodule.subset_span hy))
    exact n (LinearMap.ext fun x => (e x).trans (Finset.sum_eq_zero fun i _ => by rw [congrFun this i, Pi.zero_apply, zero_mul]))
  obtain ⟨b, hb, e, li⟩ := exists_linearIndependent ℂ T
  let B : Module.Basis b ℂ (κ → ℂ) := Module.Basis.mk li (by rw [Subtype.range_coe, e, sp])
  let σ := (Pi.basisFun ℂ κ).indexEquiv B
  exact ⟨fun i => σ i, fun i => hb (σ i).2,
    ((Matrix.isUnit_iff_isUnit_det _).1 (Matrix.linearIndependent_rows_iff_isUnit.1 (li.comp σ σ.injective))).ne_zero⟩

theorem aux_lem_7174 (τ : AuxNs120) (x : ι → ℂ) (g : aux_sym_360 ι) : eval (τ ∘ x) (map (τ : ℂ →+* ℂ) g) = τ (eval x g) :=
  (MvPolynomial.map_eval (τ : ℂ →+* ℂ) x g).symm

theorem eq_of_complex_lem_228 {κ : Type} (s : κ → aux_sym_360 ι) (τ : AuxNs120) (x : ι → ℂ) : ev (aux_sym_8248 τ s) (τ ∘ x) = τ ∘ ev s x := by
  funext k
  simp only [ev, aux_sym_8248, Function.comp_apply, aux_lem_7174]

theorem eq_of_ideal_lem_84 (τ : AuxNs120) (p : Ideal (aux_sym_360 ι)) : aux_sym_1908 (mvpolyIdealRingHomDef_16 τ p) = (τ ∘ ·) '' aux_sym_1908 p := by
  have k : ∀ x, τ ∘ x ∈ aux_sym_1908 (mvpolyIdealRingHomDef_16 τ p) ↔ x ∈ aux_sym_1908 p := fun x => by
    refine Ideal.map_le_iff_le_comap.trans (forall₂_congr fun g _ => ?_)
    change eval (τ ∘ x) (map (τ : ℂ →+* ℂ) g) = 0 ↔ eval x g = 0
    rw [aux_lem_7174, map_eq_zero]
  ext x
  refine ⟨fun h => ?_, fun ⟨y, hy, e⟩ => e ▸ (k y).2 hy⟩
  have e : τ ∘ τ.symm ∘ x = x := funext fun i => τ.apply_symm_apply _
  exact ⟨τ.symm ∘ x, (k _).1 (e.symm ▸ h), e⟩

theorem continuous_lem_75 {κ : Type} (s : κ → aux_sym_360 ι) : Continuous (ev s) := continuous_pi fun k => MvPolynomial.continuous_eval (s k)

theorem low {a b t : ℝ} (hb : 0 ≤ b) (ht : 0 ≤ t) : Real.exp (-t) * max a b ≤ max (Real.exp (-t) * a) b := by
  rw [mul_max_of_nonneg _ _ (Real.exp_pos _).le]
  exact max_le_max le_rfl (mul_le_of_le_one_left hb (Real.exp_le_one_iff.2 (by linarith)))

theorem aux_sym_23 {a b t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : 0 ≤ t) : Real.log (max a b) - Real.log (max (Real.exp (-t) * a) b) ∈ Icc 0 t := by
  rcases (le_max_of_le_left ha : 0 ≤ max a b).eq_or_lt with e | e
  · have a0 : a = 0 := le_antisymm ((le_max_left a b).trans e.ge) ha
    simp [a0, ht]
  · have p := mul_pos (Real.exp_pos (-t)) e
    have l := Real.log_le_log p (low hb ht)
    have u := Real.log_le_log (p.trans_le (low hb ht))
      (max_le_max (mul_le_of_le_one_left ha (Real.exp_le_one_iff.2 (by linarith : -t ≤ 0))) (le_refl b))
    rw [Real.log_mul (Real.exp_pos _).ne' e.ne', Real.log_exp] at l
    constructor <;> linarith

theorem measurable_norm_of_complex_lem {Y : Type} [MeasurableSpace Y] {n : ℕ} {a b : Y → Fin n → ℂ} (aux_sym_9440 : Measurable a) (aux_sym_9404 : Measurable b) (c : ℝ) :
    Measurable fun y => Real.log (max ‖a y‖ ‖b y‖) - Real.log (max (c * ‖a y‖) ‖b y‖) :=
  (aux_sym_9440.norm.max aux_sym_9404.norm).log.sub ((aux_sym_9440.norm.const_mul c).max aux_sym_9404.norm).log

theorem measurable_of_complex_lem {κ : Type} (v : κ → ℂ) : Measurable fun τ : AuxNs120 => τ ∘ v :=
  Measurable.of_eval fun k => (measurable_pi_apply (v k)).comp (comap_measurable fun (τ : AuxNs120) a => τ a)

theorem aux_sym_9338 : aux_sym_3208 := by
  intro ι _ p
  refine ⟨fun hp => ⟨(aux_decl_210 hp).neBot_iff.2 fun {g} hg => ?_, aux_sym_1793 hp, fun S => ⟨(aux_decl_210 hp).mem_iff.trans ?_, (aux_decl_210 hp).frequently_iff.trans ?_⟩⟩,
    fun ρ β S h => ?_, fun _ => eq_of_complex_lem_228, ⟨?_, fun τ => eq_of_ideal_lem_84 τ p⟩, fun ψ => ⟨fun τ z => aux_sym_23 (norm_nonneg _) (norm_nonneg _) ψ.t.2,
      fun τ => measurable_norm_of_complex_lem (continuous_lem_75 _).measurable (continuous_lem_75 _).measurable _, fun x => ?_, fun τ z h => ?_⟩⟩
  · by_contra n
    exact hg (aux_sym_1793 hp g fun x hx => by_contra fun e => n ⟨x, hx, e⟩)
  · exact exists_congr fun g => and_congr_right fun _ => ⟨fun h x a b => h ⟨a, b⟩, fun h x a => h x a.1 a.2⟩
  · exact forall₂_congr fun g _ => exists_congr fun x => and_comm
  · obtain ⟨y, hy, d⟩ := aux_sym_6674 (T := ev β '' S) fun v aux_sym_6589 => h v fun x hx => by
      simpa [ev] using aux_sym_6589 _ ⟨x, hx, rfl⟩
    choose x hx e using hy
    exact ⟨x, hx, by rwa [funext e]⟩
  · have : aux_sym_1908 p = ⋂ g ∈ p, {x | eval x g = 0} := Set.ext fun x => by rw [mem_iInter₂]; exact aux_sym_6534
    rw [this]
    exact isClosed_biInter fun g _ => isClosed_eq (MvPolynomial.continuous_eval g) continuous_const
  · simp only [AuxNs790.at, eq_of_complex_lem_228]
    exact measurable_norm_of_complex_lem (measurable_of_complex_lem _) (measurable_of_complex_lem _) _
  · have e : 0 < max ‖ev (aux_sym_8248 τ ψ.a) z‖ ‖ev (aux_sym_8248 τ ψ.b) z‖ := by
      by_contra n
      obtain ⟨a, b⟩ := max_le_iff.1 (not_lt.1 n)
      refine h (funext fun k => ?_)
      cases k with
      | inl k => exact congrFun (norm_le_zero_iff.1 a) k
      | inr k => exact congrFun (norm_le_zero_iff.1 b) k
    have aux_sym_741 := (continuous_lem_75 (aux_sym_8248 τ ψ.a)).norm
    have aux_sym_3044 := (continuous_lem_75 (aux_sym_8248 τ ψ.b)).norm
    exact ((aux_sym_741.max aux_sym_3044).continuousAt.log e.ne').sub (((continuous_const.mul aux_sym_741).max aux_sym_3044).continuousAt.log
      ((mul_pos (Real.exp_pos _) e).trans_le (low (norm_nonneg _) ψ.t.2)).ne')

end aux_sym_10601.MeasurableMeasureNs88.MeasurableMeasureNs
