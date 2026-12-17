import Proofs.NumberField.NumberFieldMatrixFinrank29
import Proofs.Matrix.MatrixLinearMapSubgroupIff
import Proofs.MvPolynomial.MvpolyPolyMatrixEqZero5
import Proofs.Scheme.SchemeNumberFieldMvpolyEqZero
import Proofs.MvPolynomial.MvpolyMatrixSubmodule2

namespace AuxNs4304.AuxNs98

open AuxNs2092.K aux_sym_1701 Matrix SchemeGaloisNs NumberField CategoryTheory AlgebraicGeometry AuxNs3983 MvPolynomial
open scoped Pointwise

namespace AuxNs6780

variable {g : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {L : AddSubgroup (aux_sym_9092 (Fin g))} {q : ℕ}

theorem aux_lem_855 : AuxNs3529 Ω L 0 1 :=
  ⟨⟨fun _ => 1, differentiable_const 1, fun a => by simp [ex]⟩, fun l _ => funext fun x => by simp [aux_sym_79, ex]⟩

theorem card_prod_mem_of_complex_lem_2 {β : Type} (s : Finset β) {f : β → V (Fin g) → ℂ} (h : ∀ b, AuxNs3529 Ω L q (f b)) :
    AuxNs3529 Ω L (s.card * q) (∏ b ∈ s, f b) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (aux_lem_855 : AuxNs3529 Ω L 0 1)
  | insert b s hb ih =>
    rw [Finset.prod_insert hb, Finset.card_insert_of_notMem hb, add_mul, one_mul, add_comm]
    exact (h b).mul ih

end AuxNs6780

open AuxNs6780 in
theorem aux_sym_10337 : AuxNs1616 → AuxNs6780 := by
  intro lift K _ A e m c U t u hu k Z X α P a law param dense r r₀ hr F hF zero
  obtain ⟨rat, nz, -⟩ := lift K A e m c U t u hu k Z X law
  obtain ⟨s, rfl⟩ := hr
  classical
  have s₀ : s ≠ 0 := by rintro rfl; exact r₀ rfl
  let aux_sym_425 : Option (Fin (s ^ 2) → Fin 4 → Fin m) → V (Fin (dim A)) → ℂ :=
    fun o => o.elim F fun μ => ∏ j, Z.aux_decl_263 (μ j)
  have aux_sym_1432 (μ : Fin (s ^ 2) → Fin 4 → Fin m) (x) : aux_sym_425 (some μ) x = ∏ j, Z.aux_decl_263 (μ j) x :=
    Finset.prod_apply ..
  have aux_sym_9871 (o) : AuxNs3529 X.Ω X.lattice ((s + s) ^ 2) (aux_sym_425 o) := by
    cases o with
    | none => exact hF
    | some μ =>
      have := card_prod_mem_of_complex_lem_2 Finset.univ fun j => rat.form (μ j)
      rwa [Finset.card_univ, Fintype.card_fin, show s ^ 2 * 2 ^ 2 = (s + s) ^ 2 by ring] at this
  choose h hd he using fun o => (aux_sym_9871 o).1
  obtain ⟨E, E₀, value⟩ : ∃ E : V (Fin (dim A)) → ℂ, (∀ x, E x ≠ 0) ∧ ∀ o x, aux_sym_425 o x = E x * h o (aux_sym_5201 X.Ω x) :=
    ⟨fun x => ex ((((s + s) ^ 2 : ℕ) : ℝ) * (aux_sym_822 x.1 ⬝ᵥ aux_sym_5201 X.Ω x)), fun x => ne_zero_of_complex_lem_37 _, he⟩
  obtain ⟨R, hR⟩ := X.aux_sym_5808.aux_lem_29120
  have h_step_47767 (w) : ∃ μ, h (some μ) w ≠ 0 := by
    obtain ⟨x, rfl⟩ : ∃ x, aux_sym_5201 X.Ω x = w := ⟨R.symm w, by rw [← hR]; exact R.apply_symm_apply w⟩
    obtain ⟨i, hi⟩ := nz x
    refine ⟨fun _ => i, fun h0 => hi ?_⟩
    have := value (some fun _ => i) x
    rw [h0, mul_zero, aux_sym_1432, Finset.prod_const, Finset.card_univ] at this
    exact (pow_eq_zero_iff (by simp [s₀])).1 this
  let W := (Z.linear.toLinearEquiv' (Z.linear.invertibleOfIsUnitDet Z.det_ne_zero.isUnit)).toContinuousLinearEquiv
  have cover (x) : Z.cover x = u (W (aux_sym_5201 X.Ω x)) := by
    rw [Z.aux_sym_7629, law.period]
    rfl
  have T1 : ∀ (Q : MvPolynomial (Fin (s ^ 2) → Fin 4 → Fin m) ℂ) d, Q.IsHomogeneous d →
      (∀ j, eval (fun μ => h (some μ) (aux_sym_5201 X.Ω (a j))) Q = 0) → ∀ w, eval (fun μ => h (some μ) w) Q = 0 := by
    intro Q d hQ hz w
    have key := eval_eq_zero_of_number_field_mvpoly_lem_2 (A := aux_sym_4240.aux_sym_7528.aux_sym_3836 A) (P := P) ⟨hu.1, hu.2, hu.3, hu.4⟩ (e.comp (algebraMap K aux_sym_4014))
      (f := fun v μ => h (some μ) (W.symm v)) (differentiable_pi.2 fun μ => (hd (some μ)).comp W.symm.differentiable)
      (fun v h0 => (h_step_47767 (W.symm v)).elim fun μ hμ => hμ (congrFun h0 μ)) (fun τ v hτ hp b c' => ?_) dense
      (z := fun j => W (aux_sym_5201 X.Ω (a j))) (fun j => (congrArg aux_sym_3628.aux_decl_92 (cover (a j))).symm.trans (param j)) hQ
      (fun j => by simpa using hz j) (W w)
    · simpa using key
    · obtain ⟨x, hx⟩ : ∃ x, W (aux_sym_5201 X.Ω x) = v := ⟨R.symm (W.symm v), by rw [← hR, R.apply_symm_apply, W.apply_symm_apply]⟩
      subst hx
      simp only [W.symm_apply_apply]
      have h_step_47946 : (τ : ℂ →+* ℂ).comp (e.comp (algebraMap K aux_sym_4014)) = e.comp (algebraMap K aux_sym_4014) := RingHom.ext hτ
      have h_step_46062 : schemeRingHomDef_27 (τ : ℂ →+* ℂ) ≫ (Z.cover x).aux_decl_92 = (Z.cover x).aux_decl_92 := by rw [cover]; exact hp
      have h_step_37264 : schemeRingHomDef_27 (τ : ℂ →+* ℂ) ≫ (Z.cover (-x)).aux_decl_92 = (Z.cover (-x)).aux_decl_92 := by
        have h1 : aux_sym_3628.map A (τ : ℂ →+* ℂ) h_step_47946 (Z.cover x) = Z.cover x := aux_sym_3628.ext h_step_46062
        rw [map_neg]
        exact congrArg aux_sym_3628.aux_decl_92 ((map_neg _ _).trans (congrArg Neg.neg h1))
      let co : aux_sym_1701.AuxStruct9 A.X (Fin m) := ⟨c.1, c.2, c.3, c.4, c.5, c.6, c.7, c.8⟩
      have scale (y) (hy : schemeRingHomDef_27 (τ : ℂ →+* ℂ) ≫ (Z.cover y).aux_decl_92 = (Z.cover y).aux_decl_92) :
          ∃ l : ℂ, l ≠ 0 ∧ ∀ i, τ (Z.form i y) = l * Z.form i y := by
        have h1 := aux_sym_1701.AuxStruct9.aux_sym_6738.map co (τ : ℂ →+* ℂ) (Z.aux_sym_9165 y)
        rw [hy] at h1
        obtain ⟨l, hl⟩ := (aux_sym_1701.AuxStruct9.aux_sym_6738.smul co (Z.aux_sym_9165 y)).1 h1
        exact ⟨l, l.ne_zero, fun i => by simpa [Units.smul_def] using congrFun hl i⟩
      obtain ⟨l₁, h_step_20655, hl₁⟩ := scale x h_step_46062
      obtain ⟨l₂, h_step_23676, hl₂⟩ := scale (-x) h_step_37264
      have h_step_24579 (μ : Fin (s ^ 2) → Fin 4 → Fin m) :
          τ (aux_sym_425 (some μ) x) = ((l₁ * l₂) ^ 2) ^ (s ^ 2) * aux_sym_425 (some μ) x := by
        have h_step_18037 (i : Fin 4 → Fin m) : τ (Z.aux_decl_263 i x) = (l₁ * l₂) ^ 2 * Z.aux_decl_263 i x := by
          simp only [AuxNs6204.aux_decl_263, map_mul, hl₁, hl₂]
          ring
        rw [aux_sym_1432, map_prod, Finset.prod_congr rfl fun j _ => h_step_18037 (μ j), Finset.prod_mul_distrib,
          Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      have hh (μ : Fin (s ^ 2) → Fin 4 → Fin m) : h (some μ) (aux_sym_5201 X.Ω x) = (E x)⁻¹ * aux_sym_425 (some μ) x := by
        rw [value, inv_mul_cancel_left₀ (E₀ x)]
      rw [hh, hh, mul_div_mul_left _ _ (inv_ne_zero (E₀ x)), map_div₀, h_step_24579, h_step_24579,
        mul_div_mul_left _ _ (pow_ne_zero _ (pow_ne_zero _ (mul_ne_zero h_step_20655 h_step_23676)))]
  have transfer : ∀ (Q : MvPolynomial (Fin (s ^ 2) → Fin 4 → Fin m) ℂ) d, Q.IsHomogeneous d →
      (∀ w, h none w = 0 → eval (fun μ => h (some μ) w) Q = 0) → ∀ w, eval (fun μ => h (some μ) w) Q = 0 :=
    fun Q d hQ H => T1 Q d hQ fun j => H _ (by
      have := value none (a j)
      rw [show aux_sym_425 none (a j) = F (a j) from rfl, zero (a j) ⟨j, rfl⟩] at this
      exact (mul_eq_zero.1 this.symm).resolve_left (E₀ _))
  have aux_sym_5537 (x : V (Fin (dim A))) (l : (Fin (dim A) → ℤ) × (Fin (dim A) → ℤ)) :
      ∃ c : ℂ, (fun o => h o (aux_sym_5201 X.Ω (x + (k : ℝ) • aux_sym_5846 l))) = c • fun o => h o (aux_sym_5201 X.Ω x) := by
    have mem : k • auxDef_9362 l ∈ X.lattice := X.exponent _ (aux_mem_lem_1041 l)
    have aux_sym_8919 : aux_sym_152 (k • auxDef_9362 l) = (k : ℝ) • aux_sym_5846 l := by rw [aux_eq_lem_14763, aux_eq_lem_2621]
    refine ⟨(E (x + (k : ℝ) • aux_sym_5846 l))⁻¹ *
      (ex ((((((s + s) ^ 2 : ℕ) : ℝ) * sym ((k : ℝ) • aux_sym_5846 l) x : ℝ) : ℂ)))⁻¹ * E x, funext fun o => ?_⟩
    have t := congrFun ((aux_sym_9871 o).2 _ mem) x
    rw [aux_sym_8919, aux_sym_79] at t
    rw [Pi.smul_apply, smul_eq_mul, ← inv_mul_cancel_left₀ (E₀ (x + (k : ℝ) • aux_sym_5846 l)) (h o _), ← value,
      ← inv_mul_cancel_left₀ (ne_zero_of_complex_lem_37 _) (aux_sym_425 o _), t, value]
    push_cast
    ring
  obtain ⟨K₀, hK₀, h_step_47756⟩ := aux_sym_1701.compact_eq_lem_3 (n := Fin (dim A))
  have k₀ : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Z.ne_zero
  have cp : ∃ C, IsCompact C ∧ C ⊆ Set.univ ∧ ∀ w ∈ Set.univ, ∃ y ∈ C,
      (∀ _ : Unit, ∃ c : ℂ, (fun o => h o w) = c • fun o => h o y) ∧
        ∀ _ : Unit, ∃ c : ℂ, aux_sym_7047 2 X.Ω w = c • aux_sym_7047 2 X.Ω y := by
    refine ⟨R '' ((k : ℝ) • K₀), (hK₀.smul (k : ℝ)).image R.continuous, Set.subset_univ _, fun w _ => ?_⟩
    obtain ⟨x, rfl⟩ := R.surjective w
    obtain ⟨y, hy, l, hl⟩ := h_step_47756 ((k : ℝ)⁻¹ • x)
    have hx : x = (k : ℝ) • y + (k : ℝ) • aux_sym_5846 l := by rw [← smul_add, ← hl, smul_inv_smul₀ k₀]
    have h_step_6662 : (k : ℝ) • aux_sym_5846 l = aux_sym_5846 ((k : ℤ) • l) := by ext i <;> simp [aux_sym_5846]
    refine ⟨R ((k : ℝ) • y), ⟨_, Set.smul_mem_smul_set hy, rfl⟩, fun _ => ?_, fun _ => ?_⟩
    · rw [hx, hR]
      exact aux_sym_5537 _ l
    · rw [hx, h_step_6662, hR]
      exact ⟨_, by rw [aux_eq_lem_13165 X.aux_sym_5808, X.aux_sym_5808.aux_eq_lem_8871 even_two, X.aux_sym_5808.aux_eq_lem_3278, smul_smul, smul_smul]⟩
  have aux_sym_5896 : AnalyticOnNhd ℂ (aux_sym_7047 2 X.Ω) Set.univ := complex_of_matrix_deriv_lem_6 (Ω := fun _ => X.Ω) (z := fun z => z) isOpen_univ
    (fun _ _ => differentiableOn_const _) differentiableOn_id (fun _ _ => X.aux_sym_5808) 2
  have aux_sym_9244 (w) : aux_sym_7047 2 X.Ω w ≠ 0 := by
    obtain ⟨x, rfl⟩ := R.surjective w
    rw [hR, aux_eq_lem_13165 X.aux_sym_5808]
    exact smul_ne_zero (inv_ne_zero (ne_zero_of_complex_lem_37 _)) (X.aux_sym_5808.aux_ne_zero_lem_1108 even_two two_ne_zero x)
  have h_step_41394 : AnalyticOnNhd ℂ (fun w o => h o w) Set.univ :=
    complex_of_deriv_lem_4 isOpen_univ (differentiable_pi.2 hd).differentiableOn
  have aux_sym_1016 (w) : (fun o => h o w) ≠ 0 := fun h0 => (h_step_47767 w).elim fun μ hμ => hμ (congrFun h0 (some μ))
  obtain ⟨S, hS⟩ := AuxStruct5.mvpoly_ring_hom_iff_of_compact_lem_2 (K := Unit) (J := Unit) (g := fun _ => aux_sym_7047 2 X.Ω) (f := fun _ w o => h o w)
    ⟨isOpen_univ, isPreconnected_univ, fun _ => aux_sym_5896, fun w _ _ => aux_sym_9244 w,
      cp.imp fun C k => ⟨k.1, k.2.1, fun w hw => (k.2.2 w hw).imp fun y hy => ⟨hy.1, hy.2.2⟩⟩,
      fun w _ t k => (k ()).elim fun c hc => X.aux_sym_5808.eq_zero_of_complex_deriv_lem_17 hc⟩ (fun _ => h_step_41394) (fun w _ _ => aux_sym_1016 w) cp
  obtain ⟨d, Q, rel⟩ := AuxNs6780.aux_lem_4896 (x := fun w o => h o w)
    (fun o => complex_of_deriv_lem_4 isOpen_univ (hd o).differentiableOn) hS h_step_47767
  have F₀ := AuxNs6780.eq_zero_of_mvpoly_complex_lem_5 (F := h none) (M := fun w μ => h (some μ) w) (hd none)
    (differentiable_pi.2 fun μ => hd (some μ)) transfer rel
  funext x
  rw [show F x = aux_sym_425 none x from rfl, value, congrFun F₀, Pi.zero_apply, mul_zero, Pi.zero_apply]

end AuxNs4304.AuxNs98
