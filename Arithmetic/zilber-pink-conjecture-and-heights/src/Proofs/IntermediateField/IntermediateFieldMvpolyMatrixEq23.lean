import Proofs.General.AuxDefs62
import Proofs.Scheme.SchemeMvpolyPolyEq8

set_option autoImplicit false
noncomputable section
namespace AuxNs1671.AuxNs6376
open aux_sym_6671 AuxNs6218 Matrix MvPolynomial
open aux_sym_9078 (aux_sym_5591 aux_sym_3628)
open aux_sym_9078.F (aux_sym_4014 AuxNs39 mvpolyComplexCoeffDef_7)

section
variable {κ κ' ι : Type} {x y z : κ → ℂ} {x' y' : κ' → ℂ} {α : ι → κ →₀ ℕ} {N : ℕ}
theorem aux_lem_30461 (h : aux_sym_5591 x y) (c₀ c : κ) : y c / y c₀ = x c / x c₀ := by
  obtain ⟨s, s0, rfl⟩ := h
  exact mul_div_mul_left _ _ s0
theorem aux_lem_7253 (h : aux_sym_5591 x y) : aux_sym_5591 y x :=
  let ⟨s, s0, e⟩ := h
  ⟨s⁻¹, inv_ne_zero s0, by rw [e, inv_smul_smul₀ s0]⟩
theorem aux_lem_29024 (h : aux_sym_5591 x y) (h' : aux_sym_5591 y z) : aux_sym_5591 x z :=
  let ⟨s, s0, e⟩ := h
  let ⟨t, t0, e'⟩ := h'
  ⟨t * s, mul_ne_zero t0 s0, by rw [e', e, smul_smul]⟩
theorem aux_lem_13760 (f : κ' → κ) (h : aux_sym_5591 x y) : aux_sym_5591 (fun i => x (f i)) fun i => y (f i) := by
  obtain ⟨s, s0, rfl⟩ := h
  exact ⟨s, s0, rfl⟩
theorem aux_lem_26092 {c : κ} (h : x c ≠ 0) : aux_sym_5591 (fun k => x k / x c) x := ⟨x c, h, funext fun _ => (mul_div_cancel₀ _ h).symm⟩
def aux_sym_5630 (x : κ → ℂ) (x' : κ' → ℂ) (i : κ × κ') : ℂ := x i.1 * x' i.2
theorem aux_ne_zero_lem_73 (n : x ≠ 0) (n' : x' ≠ 0) : aux_sym_5630 x x' ≠ 0 :=
  let ⟨c, h⟩ := Function.ne_iff.1 n
  let ⟨c', h'⟩ := Function.ne_iff.1 n'
  Function.ne_iff.2 ⟨(c, c'), mul_ne_zero h h'⟩
theorem aux_eq_lem_2766 (i j : κ × κ') : aux_sym_5630 x x' i / aux_sym_5630 x x' j = x i.1 / x j.1 * (x' i.2 / x' j.2) := mul_div_mul_comm _ _ _ _
theorem aux_lem_31065 (h : aux_sym_5591 x y) (h' : aux_sym_5591 x' y') : aux_sym_5591 (aux_sym_5630 x x') (aux_sym_5630 y y') := by
  obtain ⟨s, s0, rfl⟩ := h
  obtain ⟨t, t0, rfl⟩ := h'
  exact ⟨s * t, mul_ne_zero s0 t0, funext fun i => mul_mul_mul_comm _ _ _ _⟩
theorem aux_lem_17904 (n : y ≠ 0) (n' : y' ≠ 0) (h : aux_sym_5591 (aux_sym_5630 x x') (aux_sym_5630 y y')) : aux_sym_5591 x y ∧ aux_sym_5591 x' y' := by
  obtain ⟨s, s0, e⟩ := h
  obtain ⟨c, hc⟩ := Function.ne_iff.1 n
  obtain ⟨c', hc'⟩ := Function.ne_iff.1 n'
  replace hc : y c ≠ 0 := hc
  replace hc' : y' c' ≠ 0 := hc'
  replace e : ∀ i j, y i * y' j = s * (x i * x' j) := fun i j => congrFun e (i, j)
  have n0 := right_ne_zero_of_mul ((e c c').symm.trans_ne (mul_ne_zero hc hc'))
  refine ⟨⟨s * x' c' / y' c', div_ne_zero (mul_ne_zero s0 (right_ne_zero_of_mul n0)) hc', funext fun i => ?_⟩,
    s * x c / y c, div_ne_zero (mul_ne_zero s0 (left_ne_zero_of_mul n0)) hc, funext fun j => ?_⟩
  · rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hc', e]; ring
  · rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hc, mul_comm, e]; ring
theorem eval_eq_of_complex_lem_5 (α : ι → κ →₀ ℕ) (x : κ → ℂ) (i : ι) : aux_sym_2832.aux_sym_176 α x i = eval x (monomial (α i) 1) := by
  rw [eval_monomial, one_mul]; rfl
theorem aux_lem_7989 (h : ∀ i, (α i).degree = N) (p : aux_sym_5591 x y) : aux_sym_5591 (aux_sym_2832.aux_sym_176 α x) (aux_sym_2832.aux_sym_176 α y) := by
  obtain ⟨s, s0, rfl⟩ := p
  exact ⟨s ^ N, pow_ne_zero _ s0, funext fun i => by
    rw [Pi.smul_apply, eval_eq_of_complex_lem_5, eval_eq_of_complex_lem_5, aux_sym_2832.aux_lem_5346 (isHomogeneous_monomial _ (h i))]; rfl⟩
theorem mem_of_subfield_complex_lem_4 (h : ∀ i, (α i).degree = N) {K : Subfield ℂ} (x0 : x ≠ 0) (m : ∀ c₀ c, x c / x c₀ ∈ K) (i₀ i : ι) :
    aux_sym_2832.aux_sym_176 α x i / aux_sym_2832.aux_sym_176 α x i₀ ∈ K := by
  obtain ⟨c, hc⟩ := Function.ne_iff.1 x0
  rw [aux_lem_30461 (aux_lem_7989 h (aux_lem_26092 hc))]
  exact div_mem (prod_mem fun k _ => pow_mem (m c k) _) (prod_mem fun k _ => pow_mem (m c k) _)
end

theorem of_complex_continuous_lem_11 (aux_sym_3657 : aux_sym_9078.F.aux_sym_5953) {A κ : Type} [Fintype κ] [TopologicalSpace A] {θ : A → κ → ℂ} {W : Set A}
    (hc : ∀ i, ContinuousOn (fun T => θ T i) W) (ne : ∀ T ∈ W, θ T ≠ 0)
    (d : ∀ T ∈ W, T ∈ closure {x ∈ W | ∀ c₀ c, θ x c / θ x c₀ ∈ aux_sym_4014}) : mvpolyComplexCoeffDef_7 θ aux_sym_4014 W :=
  (aux_sym_3657 _ _ W θ).2 aux_sym_4014 W {x ∈ W | ∀ c₀ c, θ x c / θ x c₀ ∈ aux_sym_4014} (fun _ h => h.1) (fun x h => ⟨ne x h.1, h.2⟩) (by
    rintro _ ⟨k, P, -, -, rfl⟩ h T hT
    exact closure_minimal (t := {0}) (by rintro _ ⟨x, hx, rfl⟩; exact h x hx) isClosed_singleton
      ((((MvPolynomial.continuous_eval P).comp_continuousOn (continuousOn_pi.2 hc) T hT).mono
        fun _ h => h.1).mem_closure_image (d T hT)))

theorem aux_sym_168 {a b : ℂ} (ha : IsAlgebraic ℚ a) (hb : IsAlgebraic ℚ b) :
    ∃ c, IsAlgebraic ℚ c ∧ ∀ σ : ℂ ≃+* ℂ, σ c = c → σ a = a ∧ σ b = b := by
  have := IntermediateField.finiteDimensional_adjoin_pair ha.isIntegral hb.isIntegral
  obtain ⟨c, hc⟩ := Field.exists_primitive_element ℚ (IntermediateField.adjoin ℚ {a, b})
  refine ⟨c, (IsAlgebraic.of_finite ℚ c).algebraMap, fun σ s => ?_⟩
  have f : ∀ t ∈ IntermediateField.adjoin ℚ {c}, σ t = t := fun t h => by
    induction h using IntermediateField.adjoin_induction with
    | mem t h => exact h ▸ s
    | algebraMap q => simp
    | add _ _ _ _ u v => simp [u, v]
    | inv _ _ u => simp [u]
    | mul _ _ _ _ u v => simp [u, v]
  exact ⟨f ⟨a, IntermediateField.subset_adjoin _ _ (by simp)⟩ (hc.ge trivial),
    f ⟨b, IntermediateField.subset_adjoin _ _ (by simp)⟩ (hc.ge trivial)⟩

variable {g r M : ℕ} {𝔲 : aux_sym_2832.Sub r} {B : AuxNs6218 g} {σ : ℂ ≃+* ℂ}
theorem aux_eq_lem_16590 (D : aux_sym_2832.AuxNs462 g r M 𝔲) : ∃ N, ∀ i, (D.α i).degree = N := by
  rcases isEmpty_or_nonempty (Fin D.n) with _ | ⟨⟨i⟩⟩
  exacts [⟨0, isEmptyElim⟩, ⟨_, fun j => (D.hom j i).1⟩]
theorem of_complex_lem_422 (D : aux_sym_2832.AuxNs462 g r M 𝔲) {κ : Type} {θ : aux_sym_3583 B.D.n ℝ → κ → ℂ} {p p' : B.P r}
    (h : AuxNs39 (aux_sym_2832.aux_sym_10858 g r) (aux_sym_2832.co M) σ p.1 p'.1) (h' : AuxNs39 B.D.X θ σ p.2 p'.2) : AuxNs39 (B.X r) (aux_sym_2838 D.θ θ) σ p p' := by
  obtain ⟨N, hN⟩ := aux_eq_lem_16590 D
  refine ⟨⟨h.1, h'.1⟩, ⟨h.2.1, h'.2.1⟩, ?_⟩
  rw [show (fun i => σ (aux_sym_2838 D.θ θ p i)) = aux_sym_5630 (aux_sym_2832.aux_sym_176 D.α fun i => σ (aux_sym_2832.co M p.1 i)) fun i => σ (θ p.2 i) from
    funext fun i => by simp only [aux_sym_2838, aux_sym_5630, aux_sym_2832.AuxNs462.θ, aux_sym_2832.aux_sym_176, map_mul, map_finsuppProd, map_pow]]
  exact aux_lem_31065 (aux_lem_7989 hN h.2.2) h'.2.2
theorem aux_lem_4089 {p : B.P r} (h : p ∈ B.X r) : B.aux_decl_311 p ∈ B.E.X := (B.aux_sym_10405.2.1 _ _).2 ⟨B.aux_sym_10830.2.2.2.2.1.1 h.1.2, h.2⟩

theorem aux_sym_7193 (a : AuxStruct182) (x : AuxStruct44) (y : AuxStruct119) : auxDef_11857 := fun D C M p m0 aux_sym_9946 h i j => by
  refine aux_sym_2832.mem_of_subfield_complex_lem_15 ((a.G.f.fld_2850 aux_sym_4014 inferInstance).2.1 _ (((x.aux_sym_1033 D).1.image fun z => C.θ M z i / C.θ M z j).mono ?_))
  rintro _ ⟨σ, s, rfl⟩
  have e := C.ex M σ m0 aux_sym_9946 (s _ (aux_sym_2832.iff_of_complex_lem_70.2 (C.base M m0 aux_sym_9946).2))
  obtain ⟨p', u, m, c⟩ := e.1 p h.1
  exact ⟨p', (y.aux_sym_9575 D C σ p p' u m h).1, (aux_lem_30461 (e.2 p p' u m c).2.2 j i).trans (map_div₀ σ _ _).symm⟩
end AuxNs1671.AuxNs6376
