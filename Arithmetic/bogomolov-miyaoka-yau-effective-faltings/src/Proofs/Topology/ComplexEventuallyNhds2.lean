import Proofs.Topology.Continuous4

noncomputable section

open Set Filter Topology

namespace aux_sym_5167.aux_sym_7962.AuxNs2938
open AuxNs5459 (AuxStruct22 aux_sym_1914)

variable {X : Type} [TopologicalSpace X] {n : ℕ}

private lemma aux_lem_19057 (U : aux_sym_2191 X n) : U.AuxNs151 id 1 := by
  refine ⟨fun x _ => ?_, fun x _ => by simp⟩
  have : Subsingleton (id ⁻¹' {x} : Set X) := ⟨fun a b => Subtype.ext (a.2.trans b.2.symm)⟩
  exact ⟨inferInstance, univ, mem_univ x, isOpen_univ, isOpen_univ,
    { toFun := fun z => (⟨z.1, trivial⟩, ⟨x, rfl⟩)
      invFun := fun p => ⟨p.1.1, trivial⟩
      left_inv := fun _ => rfl
      right_inv := fun p => Prod.ext rfl (Subsingleton.elim _ _)
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }, fun _ => rfl⟩

private lemma of_continuous_lem_11 {d : ℕ} {y : X → AuxStruct22 d} (hy : Continuous y) : continuousDef_19 y (id : X → X) := by
  refine ⟨⟨AuxStruct22 d, id, 1, one_pos, fun ξ _ => ?_, fun ξ _ => by simp⟩, y, hy, fun _ => rfl,
    fun a b h => (Prod.ext_iff.1 h).1⟩
  have : Subsingleton (id ⁻¹' {ξ} : Set (AuxStruct22 d)) := ⟨fun a b => Subtype.ext (a.2.trans b.2.symm)⟩
  exact ⟨inferInstance, univ, mem_univ ξ, isOpen_univ, isOpen_univ,
    { toFun := fun z => (⟨z.1, trivial⟩, ⟨ξ, rfl⟩)
      invFun := fun p => ⟨p.1.1, trivial⟩
      left_inv := fun _ => rfl
      right_inv := fun p => Prod.ext rfl (Subsingleton.elim _ _)
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }, fun _ => rfl⟩

private lemma continuous_lem_32 (U : aux_sym_2191 X n) (hp : ContinuousOn U.p U.Ω) : ContinuousOn U.α U.Ω := by
  have hn : ContinuousOn (fun x => aux_sym_1914 (U.p x)) U.Ω :=
    continuousOn_finsetSum _ fun i _ => ((continuous_apply i).comp_continuousOn hp).norm.pow 2
  refine (continuousOn_const.add hn).log fun x _ => ?_
  have : 0 ≤ aux_sym_1914 (U.p x) := Finset.sum_nonneg fun i _ => by positivity
  simp only [Pi.add_apply]
  linarith

private lemma continuous_of_complex_lem_22 {ι : Type} [Fintype ι] {s : ι → X → ℂ} {A : Set X}
    (hs : ∀ i, ContinuousOn (s i) A) : ContinuousOn (aux_sym_273 s) A :=
  continuousOn_finsetSum _ fun i _ => (hs i).norm.pow 2

private lemma aux_le_lem_7200 {d : ℕ} (v : AuxStruct22 (d + 2)) (aux_sym_6589 : v 1 = 1) : 1 ≤ aux_sym_1914 v := by
  have h := Finset.single_le_sum (f := fun i => ‖v i‖ ^ 2) (fun i _ => by positivity) (Finset.mem_univ (1 : Fin (d + 2)))
  show 1 ≤ ∑ i, ‖v i‖ ^ 2
  simpa [aux_sym_6589] using h

private lemma aux_lem_5801 (U : aux_sym_2191 X n) {φ φ' : X → ℝ} (hφ : ∀ x ∈ U.Ω, φ x ≤ φ' x) {f : X → ℂ}
    (hf : f ∈ U.aux_decl_379 φ) : f ∈ U.aux_decl_379 φ' := by
  obtain ⟨aux_sym_5811, zero, C, hC⟩ := hf
  refine ⟨aux_sym_5811, zero, max C 0, fun x hx => ?_⟩
  calc ‖f x‖ ^ 2 ≤ C * Real.exp (φ x) := hC x hx
    _ ≤ max C 0 * Real.exp (φ x) := mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
    _ ≤ max C 0 * Real.exp (φ' x) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (hφ x hx)) (le_max_right _ _)

private lemma mem_of_complex_lem_100 (U : aux_sym_2191 X n) {φ φ' : X → ℝ} {f g : X → ℂ} (hf : f ∈ U.aux_decl_379 φ) (hg : g ∈ U.aux_decl_379 φ') :
    f * g ∈ U.aux_decl_379 (φ + φ') := by
  obtain ⟨aux_sym_5811, zero, C, hC⟩ := hf
  obtain ⟨aux_sym_4857, zero', C', hC'⟩ := hg
  refine ⟨fun O σ hσ => (aux_sym_5811 O σ hσ).mul (aux_sym_4857 O σ hσ), fun x hx => by simp [zero x hx], C * C', fun x hx => ?_⟩
  have h₁ := hC x hx
  have h₂ := hC' x hx
  calc ‖(f * g) x‖ ^ 2 = ‖f x‖ ^ 2 * ‖g x‖ ^ 2 := by simp [mul_pow]
    _ ≤ (C * Real.exp (φ x)) * (C' * Real.exp (φ' x)) :=
      mul_le_mul h₁ h₂ (by positivity) ((sq_nonneg _).trans h₁)
    _ = C * C' * Real.exp ((φ + φ') x) := by simp only [Pi.add_apply, Real.exp_add]; ring

private lemma of_complex_lem_457 (U : aux_sym_2191 X n) {φ : X → ℝ} {f : X → ℂ} (hf : f ∈ U.aux_decl_379 φ) :
    ∀ m : ℕ, 0 < m → f ^ m ∈ U.aux_decl_379 ((m : ℝ) • φ) := by
  intro m hm
  induction m with
  | zero => exact absurd hm (lt_irrefl 0)
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm'
    · simpa using hf
    · rw [pow_succ]
      refine aux_lem_5801 U (fun x _ => le_of_eq ?_) (mem_of_complex_lem_100 U (ih hm') hf)
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      push_cast
      ring

theorem aux_lem_31395 : auxDef_2096 := by
  intro aux_sym_8186 adjoint n d e X _ U y κ b hU hy hb hκ hpos hψ j
  have aux_sym_8886 := aux_sym_8186.aux_sym_8886 n X U hU.1
  have h_step_43690 : ∀ x, 0 ≤ aux_sym_18 y x := fun x => Real.log_nonneg (aux_le_lem_7200 (y x) ((hy.2.1 x).2.2))
  have h_step_20513 : Continuous (aux_sym_18 y) := by
    have : Continuous fun x => aux_sym_1914 (y x) :=
      continuous_finsetSum _ fun i _ => ((continuous_apply i).comp hy.1).norm.pow 2
    exact this.log fun x => (zero_lt_one.trans_le (aux_le_lem_7200 (y x) ((hy.2.1 x).2.2))).ne'
  have h_step_46623 : ContinuousOn κ U.Ω := by
    obtain ⟨c, r, W, hW, hWx⟩ := hκ.free
    have hsq : ContinuousOn (aux_sym_273 W) U.Ω := continuous_of_complex_lem_22 fun i => aux_sym_8886.2.2.2.2.2.1 _ (hW i).1
    have h' : ContinuousOn (fun x => Real.log (aux_sym_273 W x) - (c : ℝ) * U.α x) U.Ω :=
      (hsq.log fun x hx => (hWx x hx).1.ne').sub (continuousOn_const.mul (continuous_lem_32 U aux_sym_8886.1))
    refine h'.congr fun x hx => ?_
    have := (hWx x hx).2
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this
    linarith
  set M : ℕ := j + n + 2 with hM
  set q : ℕ := M * (e + 1) with hq
  have h_step_27044 : (0 : ℝ) < q := by positivity
  obtain ⟨k₁, hk₁, h₁, hh₁, h_step_34968⟩ := hpos (1 / q) (by positivity)
  obtain ⟨k₂, hk₂, h₂, hh₂, h_step_51539⟩ := hψ
  set Λ : X → ℝ := (M : ℝ) • (κ - aux_sym_18 y) + aux_sym_18 y with hΛ
  have h_step_36391 : ContinuousOn Λ U.Ω :=
    (continuousOn_const.smul (h_step_46623.sub h_step_20513.continuousOn)).add h_step_20513.continuousOn
  have support : ∀ h : X → ℂ, (∀ x ∉ U.Ω, h x = 0) → h ≠ 0 → ∃ x ∈ U.Ω, h x ≠ 0 := by
    intro h hz aux_sym_8036
    obtain ⟨x, hx⟩ := Function.ne_iff.1 aux_sym_8036
    exact ⟨x, by_contra fun h_step_30220 => hx (hz x h_step_30220), hx⟩
  obtain ⟨x₂, hx₂, h_step_9202⟩ := support h₂ hh₂.2.1 h_step_51539
  have dense := (aux_sym_8886.2.2.2.2.2.2.1 hU.2.isPreconnected h₁ hh₁.1 (support h₁ hh₁.2.1 h_step_34968)).1 hx₂
  have aux_sym_3679 : ∀ᶠ x in 𝓝[U.Ω] x₂, h₂ x ≠ 0 :=
    (aux_sym_8886.2.2.2.2.2.1 h₂ hh₂.1 x₂ hx₂).eventually_ne h_step_9202
  have : (𝓝[{x ∈ U.Ω | h₁ x ≠ 0}] x₂).NeBot := mem_closure_iff_nhdsWithin_neBot.1 dense
  have ev : ∀ᶠ x in 𝓝[{x ∈ U.Ω | h₁ x ≠ 0}] x₂, h₂ x ≠ 0 ∧ x ∈ {x ∈ U.Ω | h₁ x ≠ 0} :=
    (aux_sym_3679.filter_mono (nhdsWithin_mono _ fun x (hx : x ∈ {x ∈ U.Ω | h₁ x ≠ 0}) => hx.1)).and self_mem_nhdsWithin
  obtain ⟨x₀, h_step_54485, h_step_6873, h_step_12091⟩ := ev.exists
  have h_step_51657 : U.aux_sym_7037 Λ := by
    refine ⟨q * k₁ * k₂, by positivity, h₁ ^ (M * q * k₂) * h₂ ^ (M * k₁), ?_, ?_⟩
    · refine aux_lem_5801 U (fun x hx => ?_) (mem_of_complex_lem_100 U (of_complex_lem_457 U hh₁ _ (by positivity))
        (of_complex_lem_457 U hh₂ _ (by positivity)))
      simp only [hΛ, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      have hP := h_step_43690 x
      have h_step_55426 : (q : ℝ) * (1 / q) = 1 := by field_simp
      have h_step_44009 : (q : ℝ) = M * (e + 1) := by simp [hq]
      push_cast
      have key : ((q : ℝ) * k₁ * k₂) * (M * (κ x - aux_sym_18 y x) + aux_sym_18 y x) -
          ((M : ℝ) * q * k₂ * (k₁ * (κ x - aux_sym_18 y x + 1 / q * U.α x)) + (M : ℝ) * k₁ * (k₂ * (e * aux_sym_18 y x - U.α x))) =
          (k₁ : ℝ) * k₂ * M * aux_sym_18 y x := by
        have : (M : ℝ) * q * k₂ * (k₁ * (1 / q * U.α x)) = (M : ℝ) * k₂ * k₁ * U.α x := by
          rw [show (M : ℝ) * q * k₂ * (k₁ * (1 / q * U.α x)) = (M : ℝ) * k₂ * k₁ * U.α x * (q * (1 / q)) by ring, h_step_55426,
            mul_one]
        linear_combination (-1 : ℝ) * this + (k₁ : ℝ) * k₂ * aux_sym_18 y x * h_step_44009
      nlinarith [mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg k₁ : (0:ℝ) ≤ k₁) (Nat.cast_nonneg k₂)) (Nat.cast_nonneg M)) hP]
    · intro h0
      have := congrFun h0 x₀
      simp only [Pi.mul_apply, Pi.pow_apply, Pi.zero_apply] at this
      exact mul_ne_zero (pow_ne_zero _ h_step_12091) (pow_ne_zero _ h_step_54485) this
  obtain ⟨g, hg, hg0⟩ := adjoint n d X U y b Λ hU hy hb h_step_36391 h_step_51657
  have aux_sym_7917 : U.aux_decl_76 (U.aux_sym_113 y κ (0, -(j : ℤ), (M : ℤ))) ⊆ U.aux_decl_379 (κ + U.aux_sym_113 y κ (0, -(j : ℤ), (M : ℤ))) :=
    hκ.bounded (0, -(j : ℤ), (M : ℤ)) X id 1 (aux_lem_19057 U) (of_continuous_lem_11 hy.1)
  have e₁ : Λ + (n + 1 : ℝ) • aux_sym_18 y = U.aux_sym_113 y κ (0, -(j : ℤ), (M : ℤ)) := by
    funext x
    simp only [hΛ, hM, aux_sym_2191.aux_sym_113, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    push_cast
    ring
  have e₂ : κ + U.aux_sym_113 y κ (0, -(j : ℤ), (M : ℤ)) = (j + n + 3 : ℝ) • κ - (j : ℝ) • aux_sym_18 y := by
    funext x
    simp only [hM, aux_sym_2191.aux_sym_113, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    push_cast
    ring
  rw [e₁] at hg
  exact ⟨g, e₂ ▸ aux_sym_7917 hg, hg0⟩

end aux_sym_5167.aux_sym_7962.AuxNs2938
