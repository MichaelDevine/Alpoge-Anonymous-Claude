module
public import Proofs.NumberField.NumberFieldMvpolyPolyDefs
public import Proofs.NumberField.NumberFieldPlaceMvpolyLe7

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.AuxNs391
open MvPolynomial NumberField aux_sym_4157 aux_sym_5167.V.aux_sym_7037 Module
open aux_sym_5167.V.aux_sym_6479 (aux_sym_5179)
open Fintype (card)
open scoped Pointwise

variable {γ σ : Type} {s r : ℕ}

private theorem eq_of_mvpoly_poly_lem_34 {S S' : Type} [CommRing S] [CommRing S'] (φ : S →+* S') (c : γ → S)
    (x : Fin s → S) (Θ : S) (W : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    φ (mvpolyPolyEvalDef_14 c x Θ W) = mvpolyPolyEvalDef_14 (φ ∘ c) (φ ∘ x) (φ Θ) W := by
  rw [mvpolyPolyEvalDef_14, mvpolyPolyEvalDef_14, Polynomial.hom_eval₂]
  congr 1
  ext i
  · simp [aux_sym_636]
  · cases i <;> simp [aux_sym_636]

private theorem sum_eq_of_mvpoly_poly_lem_3 [Fintype γ] [DecidableEq γ] {S : Type} [Field S] (𝒮 : AuxNs1544 γ s (σ ⊕ Fin r)) (c : γ → S) (t : Fin s → S) (ϑ : S)
    (z : γ ⊕ Fin s → S) (f : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    𝒮.AuxNs336 c t ϑ z f = ∑ k, z k * 𝒮.AuxNs336 c t ϑ (Pi.single k 1) f := by
  classical
  simp only [AuxNs1544.AuxNs336, Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [Finset.mul_sum, Finset.sum_div, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

private theorem sum_eq_lem_62 [Fintype γ] [DecidableEq γ] {S : Type} [Field S] (𝒮 : AuxNs1544 γ s (σ ⊕ Fin r)) (c : γ → S) (t : Fin s → S) (ϑ : S)
    (z : γ ⊕ Fin s → S) (l : σ ⊕ Fin r) :
    𝒮.auxDef_7086 c t ϑ z l = ∑ k, z k * 𝒮.auxDef_7086 c t ϑ (Pi.single k 1) l := by
  simp only [AuxNs1544.auxDef_7086, sum_eq_of_mvpoly_poly_lem_3 𝒮 c t ϑ z, Finset.sum_div, mul_sub, Finset.sum_sub_distrib, mul_div_assoc]

private theorem aux_lem_16064 [Fintype γ] {S S' : Type} [Field S] [Field S'] (φ : S →+* S') (𝒮 : AuxNs1544 γ s (σ ⊕ Fin r))
    (c : γ → S) (t : Fin s → S) (ϑ : S) (z : γ ⊕ Fin s → S) (l : σ ⊕ Fin r) :
    φ (𝒮.auxDef_7086 c t ϑ z l) = 𝒮.auxDef_7086 (φ ∘ c) (φ ∘ t) (φ ϑ) (φ ∘ z) l := by
  simp [AuxNs1544.auxDef_7086, AuxNs1544.AuxNs336, map_div₀, map_sub, map_mul, map_sum, eq_of_mvpoly_poly_lem_34]

private theorem eq_of_ring_hom_lem_341 {S S' : Type} [Field S] [Field S'] (φ : S →+* S') (𝒮 : AuxNs1544 γ s (σ ⊕ Fin r))
    (c : γ → S) (t : Fin s → S) (ϑ : S) (l : σ ⊕ Fin r) :
    φ (𝒮.aux_sym_271 c t ϑ l) = 𝒮.aux_sym_271 (φ ∘ c) (φ ∘ t) (φ ϑ) l := by
  simp [AuxNs1544.aux_sym_271, map_div₀, eq_of_mvpoly_poly_lem_34]

private theorem aux_lem_1757 {S S' : Type} [Field S] [Field S'] (φ : S →+* S') (𝒮 : AuxNs1544 γ s (σ ⊕ Fin r))
    (c : γ → S) (t : Fin s → S) (ϑ : S) (h : 𝒮.AuxNs315 c t ϑ) : 𝒮.AuxNs315 (φ ∘ c) (φ ∘ t) (φ ϑ) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨?_, ?_, fun l => ?_⟩
  · rw [← eq_of_mvpoly_poly_lem_34, h1, map_zero]
  · rw [← eq_of_mvpoly_poly_lem_34]; exact (map_ne_zero φ).2 h2
  · rw [← eq_of_ring_hom_lem_341]; exact (map_ne_zero φ).2 (h3 l)


private theorem eq_of_ring_hom_lem_115 [DecidableEq γ] {S S' : Type} [Field S] [Field S'] (φ : S →+* S') (k : γ ⊕ Fin s) :
    φ ∘ (Pi.single k 1 : γ ⊕ Fin s → S) = Pi.single k 1 := by
  funext x
  by_cases hx : x = k
  · subst hx; simp
  · simp [hx]

private theorem sum_lem_232 [Fintype γ] [DecidableEq γ] {S : Type} [Field S] (𝒮 : AuxNs1544 γ s (σ ⊕ Fin r)) (c : γ → S) (t : Fin s → S) (ϑ : S)
    (u : γ → S) (v : Fin s → S) (l : σ ⊕ Fin r) :
    𝒮.auxDef_7086 c t ϑ (Sum.elim u v) l = ∑ k, u k * 𝒮.auxDef_7086 c t ϑ (Pi.single (.inl k) 1) l +
      ∑ j, v j * 𝒮.auxDef_7086 c t ϑ (Pi.single (.inr j) 1) l := by
  rw [sum_eq_lem_62, Fintype.sum_sum_type]
  rfl

private theorem aux_sym_4906 [Fintype γ] [DecidableEq γ] {S : Type} [Field S] (𝒮 : AuxNs1544 γ s (σ ⊕ Fin r)) (c : γ → S) (t : Fin s → S) (ϑ : S)
    (I : Fin s → σ ⊕ Fin r) :
    𝒮.aux_sym_14 c t ϑ I = (Matrix.of fun j i => 𝒮.auxDef_7086 c t ϑ (Pi.single (.inr j) 1) (I i)).det := by
  unfold AuxNs1544.aux_sym_14
  congr 1
  ext j i
  rw [Matrix.of_apply, Matrix.of_apply, sum_lem_232]
  simp [Pi.single_apply]

private theorem eq_of_ring_hom_lem_391 [Fintype γ] [DecidableEq γ] {S S' : Type} [Field S] [Field S'] (φ : S →+* S') (𝒮 : AuxNs1544 γ s (σ ⊕ Fin r))
    (c : γ → S) (t : Fin s → S) (ϑ : S) (k : γ ⊕ Fin s) (l : σ ⊕ Fin r) :
    𝒮.auxDef_7086 (φ ∘ c) (φ ∘ t) (φ ϑ) (Pi.single k 1) l = φ (𝒮.auxDef_7086 c t ϑ (Pi.single k 1) l) := by
  rw [aux_lem_16064, eq_of_ring_hom_lem_115]

private theorem aeval_of_mvpoly_lem_11 {ι S S' : Type} [CommRing S] [CommRing S'] (φ : S →+* S') (f : ι → S)
    (P : MvPolynomial ι ℤ) : φ (aeval f P) = aeval (φ ∘ f) P := by
  rw [aeval_def, aeval_def, eval₂_comp_left]
  congr 1
  exact RingHom.ext_int _ _

private theorem trace_alg_hom_eq_of_number_field_lem_2 [Fintype γ] [DecidableEq γ] {E : Type} [Field E] [NumberField E] (𝒮 : AuxNs1544 γ s (σ ⊕ Fin r)) (c : γ → ℚ)
    (t : Fin s → ℚ) (ϑ : ℚ) (K : ℕ) (ω : E) (x : γ ⊕ Fin s → E) (l : σ ⊕ Fin r) :
    𝒮.auxDef_7086 c t ϑ (fun k => K * Algebra.trace ℚ E (ω * x k)) l = K * Algebra.trace ℚ E
      (ω * 𝒮.auxDef_7086 (algebraMap ℚ E ∘ c) (algebraMap ℚ E ∘ t) (algebraMap ℚ E ϑ) x l) := by
  rw [sum_eq_lem_62, sum_eq_lem_62 (z := x)]
  simp_rw [eq_of_ring_hom_lem_391]
  rw [AuxNs1765.trace_alg_hom_eq_of_number_field_lem, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

private theorem trace_of_number_field_mvpoly_lem [Fintype γ] [DecidableEq γ] [Fintype σ] [DecidableEq σ] {E : Type} [Field E] [NumberField E] (𝒮 : AuxNs1544 γ s (σ ⊕ Fin r))
    (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) (c : γ → ℚ) (t : Fin s → ℚ) (ϑ : ℚ) (K : ℕ) (ω : E) (u : γ → E)
    (h : 𝒮.mvpolyAevalSumDef_11 ρ (algebraMap ℚ E ∘ c) (algebraMap ℚ E ∘ t) (algebraMap ℚ E ϑ) u) :
    𝒮.mvpolyAevalSumDef_11 ρ c t ϑ (fun k => K * Algebra.trace ℚ E (ω * u k)) := by
  intro i
  have e1 : ∀ l, 𝒮.auxDef_7086 c t ϑ (Sum.elim (fun k => K * Algebra.trace ℚ E (ω * u k)) 0) l = K *
      Algebra.trace ℚ E (ω * 𝒮.auxDef_7086 (algebraMap ℚ E ∘ c) (algebraMap ℚ E ∘ t) (algebraMap ℚ E ϑ)
        (Sum.elim u 0) l) := by
    intro l
    rw [← trace_alg_hom_eq_of_number_field_lem_2]
    congr 1
    funext k
    cases k <;> simp
  simp_rw [e1]
  rw [← mul_zero (K : ℚ), ← map_zero (Algebra.trace ℚ E), ← mul_zero ω, ← h i, Finset.mul_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  have hc : 𝒮.aux_sym_271 (algebraMap ℚ E ∘ c) (algebraMap ℚ E ∘ t) (algebraMap ℚ E ϑ) = algebraMap ℚ E ∘ 𝒮.aux_sym_271 c t ϑ :=
    funext fun l => (eq_of_ring_hom_lem_341 _ _ _ _ _ l).symm
  rw [hc, ← aeval_of_mvpoly_lem_11, Function.comp_apply,
    show ω * (algebraMap ℚ E (aeval (𝒮.aux_sym_271 c t ϑ) (pderiv l (ρ i))) * (algebraMap ℚ E (𝒮.aux_sym_271 c t ϑ l) *
      𝒮.auxDef_7086 (algebraMap ℚ E ∘ c) (algebraMap ℚ E ∘ t) (algebraMap ℚ E ϑ) (Sum.elim u 0) l)) =
      (aeval (𝒮.aux_sym_271 c t ϑ) (pderiv l (ρ i)) * 𝒮.aux_sym_271 c t ϑ l) • (ω *
      𝒮.auxDef_7086 (algebraMap ℚ E ∘ c) (algebraMap ℚ E ∘ t) (algebraMap ℚ E ϑ) (Sum.elim u 0) l) by
      rw [Algebra.smul_def, map_mul]; ring, map_smul, smul_eq_mul]
  ring

private theorem eq_of_ring_hom_lem_219 [Fintype γ] [DecidableEq γ] {S S' : Type} [Field S] [Field S'] (φ : S →+* S') (𝒮 : AuxNs1544 γ s (σ ⊕ Fin r))
    (c : γ → S) (t : Fin s → S) (ϑ : S) (I : Fin s → σ ⊕ Fin r) :
    𝒮.aux_sym_14 (φ ∘ c) (φ ∘ t) (φ ϑ) I = φ (𝒮.aux_sym_14 c t ϑ I) := by
  rw [aux_sym_4906, aux_sym_4906, RingHom.map_det]
  congr 1
  ext j i
  rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Matrix.of_apply, eq_of_ring_hom_lem_391]

private theorem aux_lem_27297 {E : Type} [Field E] (m : ℕ) : IsIntegral ℤ (m : E) := by
  have : IsIntegral ℤ (algebraMap ℤ E (m : ℤ)) := isIntegral_algebraMap
  simpa using this

private theorem aux_le_lem_6718 (m : ℤ) {B : ℝ} (hB1 : 1 ≤ B) (hm : |(m : ℝ)| ≤ B) : ht (m : ℚ) ≤ Real.log B := by
  rw [ht, Module.finrank_self, Nat.cast_one, div_one, Height.logHeight₁_eq_log_mulHeight₁, Rat.mulHeight₁_eq_max]
  apply Real.log_le_log (by simp)
  rw [Rat.num_intCast, Rat.den_intCast]
  rcases le_total m.natAbs 1 with h | h
  · rw [max_eq_right h]; simpa using hB1
  · rw [max_eq_left h, Nat.cast_natAbs, Int.cast_abs]; exact hm

theorem aux_lem_17415 : numberFieldFinrankAlgHomDef_29 := by
  intro γ σ E _ _ _ _ _ s r n N 𝒮 ρ c h y z q t₀ h_step_41793 hW hd hy hN h1 hyh hz hq
  classical
  have aux_sym_1538 : 1 ≤ finrank ℚ E := Module.finrank_pos
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast aux_sym_1538.trans hd
  set R : ℝ := Real.exp (N * h) with h_step_40938
  have h_step_45501 : (N : ℝ) ≤ N * h := by nlinarith
  have h_step_2433 : 2 ≤ R := by have := Real.add_one_le_exp (N * h); linarith
  have hR1 : 1 ≤ R := by linarith
  have h_step_42370 : (N : ℝ) ≤ R := by have := Real.add_one_le_exp (N * h); linarith
  have hmul : ∀ x ∈ y, Height.mulHeight₁ x ≤ R := by
    intro x hx
    rw [← Real.exp_log (Height.mulHeight₁_pos x), ← Height.logHeight₁_eq_log_mulHeight₁]
    apply Real.exp_le_exp.2
    have hx' := hyh x hx
    rw [ht, div_le_iff₀ (by exact_mod_cast Module.finrank_pos)] at hx'
    have : (finrank ℚ E : ℝ) * h ≤ N * h := mul_le_mul_of_nonneg_right (by exact_mod_cast hd) (by linarith)
    linarith
  have hconj : ∀ x ∈ y, ∀ τ : E →+* ℂ, ‖τ x‖ ≤ R := fun x hx τ =>
    (AuxNs1765.norm_le_of_number_field_ring_hom_lem_3 x τ).trans (hmul x hx)
  choose aux_sym_8270 h_step_55042 h_step_11808 h_step_23498 using fun x : E => NumberField.exists_nat_le_mulHeight₁ x
  set D₀ : ℕ := ∏ x ∈ y, aux_sym_8270 x with h_step_24597
  have h_step_23206 : ∀ x ∈ y, IsIntegral ℤ ((D₀ : E) * x) := by
    intro x hx
    rw [h_step_24597, ← Finset.mul_prod_erase y aux_sym_8270 hx, Nat.cast_mul, mul_comm (aux_sym_8270 x : E), mul_assoc]
    exact (aux_lem_27297 _).mul (h_step_23498 x)
  have h_step_6894 : (D₀ : ℝ) ≤ R ^ N := by
    rw [h_step_24597, Nat.cast_prod]
    calc ∏ x ∈ y, (aux_sym_8270 x : ℝ) ≤ ∏ _x ∈ y, R :=
          Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun x hx => (h_step_11808 x).trans (hmul x hx)
      _ = R ^ y.card := Finset.prod_const R
      _ ≤ R ^ N := pow_le_pow_right₀ hR1 hy
  set Y : Set E := (y : Set E)
  set M : Submodule ℚ E := Submodule.span ℚ (insert 1 Y)
  obtain ⟨j, h_step_4516, hj⟩ := AuxNs1765.finrank_le_of_submodule_lem_17 M (Submodule.subset_span (Set.mem_insert _ _))
  have h_step_29609 : j ≤ N := h_step_4516.trans hd
  set F := M ^ j with h_step_29193
  have h_step_35481 : F * M ≤ F := by rw [h_step_29193, ← pow_succ, hj]
  have h_step_36822 : ∀ a ∈ F, ∀ b ∈ F, a * b ∈ F := fun a ha b hb =>
    AuxNs1765.aux_le_lem_2126 h_step_35481 j (Submodule.mul_mem_mul ha hb)
  have h_step_40395 : (1 : E) ∈ F := by
    simpa using Submodule.pow_mem_pow M (Submodule.subset_span (Set.mem_insert 1 Y)) j
  have aux_sym_8175 : ∀ x ∈ y, x ∈ F := fun x hx => by
    simpa using h_step_35481 (Submodule.mul_mem_mul h_step_40395 (Submodule.subset_span (Set.mem_insert_of_mem _ hx)))
  have hinv : ∀ x ∈ F, x⁻¹ ∈ F := fun x hx => by
    let A : Subalgebra ℚ E :=
      { carrier := F
        mul_mem' := fun ha hb => h_step_36822 _ ha _ hb
        one_mem' := h_step_40395
        add_mem' := F.add_mem
        zero_mem' := F.zero_mem
        algebraMap_mem' := fun a => by rw [Algebra.algebraMap_eq_smul_one]; exact F.smul_mem a h_step_40395 }
    exact A.inv_mem_of_algebraic (x := ⟨x, hx⟩) (Algebra.IsAlgebraic.isAlgebraic x)
  obtain ⟨ι, _, ω, β, h_step_1926, hrec⟩ := AuxNs1765.trace_alg_hom_eq_of_number_field_lem_3 F _ (Submodule.span_pow _ j).symm hinv
  have h_step_25563 : ∀ i, (∀ τ : E →+* ℂ, ‖τ (ω i)‖ ≤ R ^ N) ∧ IsIntegral ℤ ((D₀ : E) ^ N * ω i) := by
    intro i
    obtain ⟨h_step_48525, h2'⟩ := AuxNs1765.ring_hom_complex_le_of_number_field_lem_3 Y D₀ hR1 (fun x hx => ⟨hconj x hx, h_step_23206 x hx⟩) j (ω i) (h_step_1926 i)
    refine ⟨fun τ => (h_step_48525 τ).trans (pow_le_pow_right₀ hR1 h_step_29609), ?_⟩
    rw [show (D₀ : E) ^ N * ω i = (D₀ : E) ^ (N - j) * ((D₀ : E) ^ j * ω i) by
      rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel h_step_29609]]
    exact ((aux_lem_27297 D₀).pow _).mul h2'
  set φ : ℚ →+* E := algebraMap ℚ E with hφ
  let U : ι × Fin (card σ) → γ → E := fun p k => φ (Algebra.trace ℚ E (ω p.1 * z p.2 k))
  have h_step_53158 : ∀ b, z b ∈ Submodule.span E (Set.range U) := by
    intro b
    have e : z b = ∑ i, β i • U (i, b) := by
      funext k
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, U]
      conv_lhs => rw [hrec _ (aux_sym_8175 _ (hz b k))]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    rw [e]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨(i, b), rfl⟩)
  let A : Matrix γ σ E := Matrix.of fun k i => 𝒮.auxDef_7086 (φ ∘ c) t₀ h_step_41793 (Pi.single (.inl k) 1) (.inl i)
  let T : Matrix (Fin s) σ E := Matrix.of fun j i => 𝒮.auxDef_7086 (φ ∘ c) t₀ h_step_41793 (Pi.single (.inr j) 1) (.inl i)
  have aux_sym_2720 : ∀ (u : γ → E) (v : Fin s → E) (i : σ),
      𝒮.auxDef_7086 (φ ∘ c) t₀ h_step_41793 (Sum.elim u v) (.inl i) = Matrix.vecMul u A i + Matrix.vecMul v T i := by
    intro u v i
    rw [sum_lem_232]
    rfl
  obtain ⟨e, he⟩ := AuxNs1765.aux_lem_6996 A T U z h_step_53158 fun v => by
    obtain ⟨aux_sym_5721, y', aux_sym_6589⟩ := hW.2.2.1 v
    exact ⟨aux_sym_5721, y', funext fun i => by rw [aux_sym_6589 i, aux_sym_2720, Pi.add_apply]⟩
  let ω' : Fin (card σ) → E := fun b => (e b).elim 0 fun p => ω p.1
  let b' : Fin (card σ) → Fin (card σ) := fun b => (e b).elim b fun p => p.2
  have h_step_27866 : ∀ b, (e b).elim 0 U = fun k => φ (Algebra.trace ℚ E (ω' b * z (b' b) k)) := by
    intro b
    simp only [U, ω', b']
    cases e b <;> funext k <;> simp
  have h_step_3817 : ∀ b, (∀ τ : E →+* ℂ, ‖τ (ω' b)‖ ≤ R ^ N) ∧ IsIntegral ℤ ((D₀ : E) ^ N * ω' b) := by
    intro b
    cases hb : e b with
    | none => simp [ω', hb, isIntegral_zero, pow_nonneg (zero_le_one.trans hR1)]
    | some p => simpa [ω', hb] using h_step_25563 p.1
  set K : ℕ := D₀ ^ (N + 1) with hK
  have h_step_11496 : (K : ℝ) ≤ R ^ (N * (N + 1)) := by
    rw [hK, Nat.cast_pow, pow_mul]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) h_step_6894 _
  have hint : ∀ b k, ∃ m : ℤ, (m : ℚ) = K * Algebra.trace ℚ E (ω' b * z (b' b) k) := by
    intro b k
    obtain ⟨m, hm⟩ := AuxNs1765.trace_eq_of_number_field_lem ((h_step_3817 b).2.mul (h_step_23206 _ (hz _ k)))
    refine ⟨m, ?_⟩
    rw [hm, show (D₀ : E) ^ N * ω' b * ((D₀ : E) * z (b' b) k) = ((K : ℕ) : E) * (ω' b * z (b' b) k) by
      rw [hK]; push_cast; ring, AuxNs1765.trace_eq_of_number_field_lem_2]
  choose z' hz' using hint
  have h_step_25779 : ∀ (a x : E) {A' B' : ℝ}, 0 ≤ A' → 0 ≤ B' → (∀ τ : E →+* ℂ, ‖τ a‖ ≤ A') →
      (∀ τ : E →+* ℂ, ‖τ x‖ ≤ B') → |((Algebra.trace ℚ E (a * x) : ℚ) : ℝ)| ≤ N * (A' * B') := by
    intro a x A' B' hA hB ha hx
    refine (AuxNs1765.trace_le_lem_7 _).trans ?_
    calc ∑ τ : E →ₐ[ℚ] ℂ, ‖τ (a * x)‖ ≤ ∑ h_step_19962 : E →ₐ[ℚ] ℂ, A' * B' := Finset.sum_le_sum fun τ _ => by
          rw [map_mul, norm_mul]
          exact mul_le_mul (ha (τ : E →+* ℂ)) (hx (τ : E →+* ℂ)) (norm_nonneg _) hA
      _ = finrank ℚ E * (A' * B') := by rw [Finset.sum_const, Finset.card_univ, AlgHom.card ℚ E ℂ, nsmul_eq_mul]
      _ ≤ N * (A' * B') := mul_le_mul_of_nonneg_right (by exact_mod_cast hd) (mul_nonneg hA hB)
  have h_step_8789 : 0 ≤ R := by linarith
  have h_step_34010 : N * (N + 1) + N + 5 ≤ (N + 2) ^ 5 := by
    have h_step_3412 : 1 ≤ N := by exact_mod_cast hN1
    calc N * (N + 1) + N + 5 ≤ (N + 2) ^ 2 := by nlinarith
      _ ≤ (N + 2) ^ 5 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have aux_sym_4200 : ((N * (N + 1) + N + 5 : ℕ) : ℝ) * (N * h) ≤ (N + 2) ^ 6 * h := by
    have : (N * (N + 1) + N + 5) * N ≤ (N + 2) ^ 6 := by
      calc (N * (N + 1) + N + 5) * N ≤ (N + 2) ^ 5 * (N + 2) := Nat.mul_le_mul h_step_34010 (by omega)
        _ = (N + 2) ^ 6 := by ring
    have h' : ((N * (N + 1) + N + 5 : ℕ) : ℝ) * N ≤ (N + 2) ^ 6 := by exact_mod_cast this
    calc ((N * (N + 1) + N + 5 : ℕ) : ℝ) * (N * h) = ((N * (N + 1) + N + 5 : ℕ) : ℝ) * N * h := by ring
      _ ≤ (N + 2) ^ 6 * h := mul_le_mul_of_nonneg_right h' (by linarith)
  have h_step_33487 : ∀ a : ℕ, Real.log (R ^ a) = a * (N * h) := fun a => by rw [Real.log_pow, h_step_40938, Real.log_exp]
  set m₁ : ℕ := ⌈R ^ (N * (N + 1) + N + 4)⌉₊ with hm₁
  have h_step_15777 : 0 < m₁ := Nat.ceil_pos.2 (pow_pos (by linarith) _)
  have h_step_47609 : (m₁ : ℝ) ≤ R ^ (N * (N + 1) + N + 5) := by
    have h_step_48525 : 1 ≤ R ^ (N * (N + 1) + N + 4) := one_le_pow₀ hR1
    calc (m₁ : ℝ) ≤ R ^ (N * (N + 1) + N + 4) + 1 := (Nat.ceil_lt_add_one (by linarith)).le
      _ ≤ R ^ (N * (N + 1) + N + 4) * R := by nlinarith
      _ = R ^ (N * (N + 1) + N + 5) := by rw [← pow_succ]
  refine ⟨z', 1, m₁, one_pos, h_step_15777, ?_, ?_, ?_, ?_⟩
  · simp only [Nat.cast_one, one_mul]
    calc Real.log m₁ ≤ Real.log (R ^ (N * (N + 1) + N + 5)) := Real.log_le_log (by exact_mod_cast h_step_15777) h_step_47609
      _ = ((N * (N + 1) + N + 5 : ℕ) : ℝ) * (N * h) := h_step_33487 _
      _ ≤ _ := aux_sym_4200
  · intro b k
    have hb : |((z' b k : ℤ) : ℝ)| ≤ R ^ (N * (N + 1) + N + 2) := by
      have e1 : ((z' b k : ℤ) : ℝ) = (K : ℝ) * ((Algebra.trace ℚ E (ω' b * z (b' b) k) : ℚ) : ℝ) := by
        have := congrArg (fun x : ℚ => (x : ℝ)) (hz' b k)
        push_cast at this ⊢
        exact this
      rw [e1, abs_mul, Nat.abs_cast]
      have aux_sym_6778 := h_step_25779 (ω' b) (z (b' b) k) (pow_nonneg h_step_8789 N) h_step_8789 (h_step_3817 b).1 (hconj _ (hz _ k))
      calc (K : ℝ) * |((Algebra.trace ℚ E (ω' b * z (b' b) k) : ℚ) : ℝ)| ≤ R ^ (N * (N + 1)) * (N * (R ^ N * R)) :=
            mul_le_mul h_step_11496 aux_sym_6778 (abs_nonneg _) (pow_nonneg h_step_8789 _)
        _ ≤ R ^ (N * (N + 1)) * (R * (R ^ N * R)) := by gcongr
        _ = R ^ (N * (N + 1) + N + 2) := by ring
    calc ht ((z' b k : ℤ) : ℚ) ≤ Real.log (R ^ (N * (N + 1) + N + 2)) := aux_le_lem_6718 _ (one_le_pow₀ hR1) hb
      _ = ((N * (N + 1) + N + 2 : ℕ) : ℝ) * (N * h) := h_step_33487 _
      _ ≤ ((N * (N + 1) + N + 5 : ℕ) : ℝ) * (N * h) := by
          apply mul_le_mul_of_nonneg_right _ (by nlinarith)
          exact_mod_cast (by omega : N * (N + 1) + N + 2 ≤ N * (N + 1) + N + 5)
      _ ≤ _ := aux_sym_4200
  · intro v
    obtain ⟨aux_sym_5721, y', aux_sym_6589⟩ := he v
    have h_step_55163 : 0 < D₀ := Finset.prod_pos fun x _ => Nat.pos_of_ne_zero (h_step_55042 x)
    have hK0 : (K : E) ≠ 0 := by rw [hK]; exact_mod_cast (pow_pos h_step_55163 _).ne'
    refine ⟨aux_sym_5721, fun b => y' b / K, fun i => ?_⟩
    rw [aux_sym_2720, congrFun aux_sym_6589 i, Pi.add_apply]
    congr 2
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [h_step_27866]
    funext k
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [← map_intCast φ, hz' b k, φ.map_mul, map_natCast]
    field_simp
  · intro t ϑ hreg b
    have h_step_39524 := aux_lem_1757 φ 𝒮 c t ϑ hreg
    obtain ⟨h_step_37986, h_step_12015⟩ := hW.2.2.2 E (φ ∘ t) (φ ϑ) h_step_39524 (b' b)
    refine ⟨?_, ?_⟩
    · have e : (fun k => ((z' b k : ℤ) : ℚ)) = fun k => (K : ℚ) * Algebra.trace ℚ E (ω' b * z (b' b) k) :=
        funext (hz' b)
      rw [e]
      exact trace_of_number_field_mvpoly_lem 𝒮 ρ c t ϑ K (ω' b) (z (b' b)) h_step_37986
    intro w I v aux_sym_2099 hmax aux_sym_6589 l
    set aQ : γ ⊕ Fin s → σ ⊕ Fin r → ℚ := fun k l => 𝒮.auxDef_7086 c t ϑ (Pi.single k 1) l with h_step_26397
    let aux_sym_10200 : Matrix (Fin s) (Fin s) ℚ := Matrix.of fun j i => aQ (.inr j) (I i)
    have h_step_12521 : aux_sym_10200.det ≠ 0 := by rw [← aux_sym_4906]; exact aux_sym_2099
    let aux_sym_3000 : Matrix (Fin s) (Fin s) E := Matrix.of fun j i => φ (aQ (.inr j) (I i))
    have h_step_48714 : aux_sym_3000.det ≠ 0 := by
      have : aux_sym_3000 = φ.mapMatrix aux_sym_10200 := by ext; rfl
      rw [this, ← RingHom.map_det]
      exact (map_ne_zero φ).2 h_step_12521
    have hLE : ∀ (u : γ → E) (v : Fin s → E) l, 𝒮.auxDef_7086 (φ ∘ c) (φ ∘ t) (φ ϑ) (Sum.elim u v) l =
        ∑ k, u k * φ (aQ (.inl k) l) + ∑ j, v j * φ (aQ (.inr j) l) := by
      intro u v l
      rw [sum_lem_232]
      simp only [eq_of_ring_hom_lem_391, h_step_26397]
    let aux_sym_3392 : Fin s → E := fun i => ∑ k, z (b' b) k * φ (aQ (.inl k) (I i))
    let aux_sym_4653 : Fin s → E := Matrix.vecMul (-aux_sym_3392) aux_sym_3000⁻¹
    have h_step_40408 : Matrix.vecMul aux_sym_4653 aux_sym_3000 = -aux_sym_3392 := by
      simp only [aux_sym_4653, Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 h_step_48714), Matrix.vecMul_one]
    have aux_sym_6647 : ∀ i, 𝒮.auxDef_7086 (φ ∘ c) (φ ∘ t) (φ ϑ) (Sum.elim (z (b' b)) aux_sym_4653) (I i) = 0 := by
      intro i
      rw [hLE]
      have := congrFun h_step_40408 i
      simp only [Matrix.vecMul, dotProduct, aux_sym_3000, Matrix.of_apply, Pi.neg_apply] at this
      rw [this]
      simp [aux_sym_3392]
    have h_step_791 : ∀ I', 𝒮.aux_sym_14 (φ ∘ c) (φ ∘ t) (φ ϑ) I' = φ (𝒮.aux_sym_14 c t ϑ I') := fun I' =>
      eq_of_ring_hom_lem_219 φ 𝒮 c t ϑ I'
    have h_step_43790 : 𝒮.aux_sym_14 (φ ∘ c) (φ ∘ t) (φ ϑ) I ≠ 0 := by rw [h_step_791]; exact (map_ne_zero φ).2 aux_sym_2099
    have h_step_568 := h_step_12015 I aux_sym_4653 h_step_43790 aux_sym_6647 l
    set h_step_30165 : (Fin s → σ ⊕ Fin r) → ℚ := fun I' => 𝒮.aux_sym_14 c t ϑ I' / 𝒮.aux_sym_14 c t ϑ I with h_step_23285
    have h_step_28292 : (fun I' => 𝒮.aux_sym_14 (φ ∘ c) (φ ∘ t) (φ ϑ) I' / 𝒮.aux_sym_14 (φ ∘ c) (φ ∘ t) (φ ϑ) I) =
        fun I' => φ (h_step_30165 I') := by
      funext I'
      rw [h_step_23285, map_div₀, h_step_791, h_step_791]
    simp only [Algebra.algebraMap_self, RingHom.coe_id, Function.id_comp] at h_step_568
    simp only [h_step_28292] at h_step_568
    set AuxNs5844 := 𝒮.auxDef_7086 (φ ∘ c) (φ ∘ t) (φ ϑ) (Sum.elim (z (b' b)) aux_sym_4653) l with h_step_20569
    let v' : Fin s → ℚ := fun j => K * Algebra.trace ℚ E (ω' b * aux_sym_4653 j)
    have hdir : Sum.elim (fun k => ((z' b k : ℤ) : ℚ)) v' =
        fun k => (K : ℚ) * Algebra.trace ℚ E (ω' b * (Sum.elim (z (b' b)) aux_sym_4653) k) := by
      funext k
      cases k with
      | inl k => exact hz' b k
      | inr j => rfl
    have aux_sym_1515 : ∀ l', 𝒮.auxDef_7086 c t ϑ (Sum.elim (fun k => ((z' b k : ℤ) : ℚ)) v') l' =
        K * Algebra.trace ℚ E (ω' b * 𝒮.auxDef_7086 (φ ∘ c) (φ ∘ t) (φ ϑ) (Sum.elim (z (b' b)) aux_sym_4653) l') := by
      intro l'
      rw [hdir, trace_alg_hom_eq_of_number_field_lem_2]
    have hv' : ∀ i, 𝒮.auxDef_7086 c t ϑ (Sum.elim (fun k => ((z' b k : ℤ) : ℚ)) v') (I i) = 0 := by
      intro i
      rw [aux_sym_1515, aux_sym_6647, mul_zero, map_zero, mul_zero]
    have h_step_51869 : v = v' := by
      have hdiff : Matrix.vecMul (v - v') aux_sym_10200 = 0 := by
        funext i
        have h1 := aux_sym_6589 i
        have h2 := hv' i
        rw [sum_lem_232] at h1 h2
        simp only [Matrix.vecMul, dotProduct, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, Pi.zero_apply, aux_sym_10200,
          Matrix.of_apply, h_step_26397]
        linarith
      have := congrArg (fun x => Matrix.vecMul x aux_sym_10200⁻¹) hdiff
      simp only [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 h_step_12521), Matrix.vecMul_one,
        Matrix.zero_vecMul] at this
      exact sub_eq_zero.1 this
    rw [h_step_51869, aux_sym_1515]
    have hcard : (n : ℝ) * ((n + 1 : ℝ) ^ card (Fin s → σ ⊕ Fin r)) ≤ N := by
      have : n * (n + 1) ^ card (Fin s → σ ⊕ Fin r) ≤ N := by
        rw [show card (Fin s → σ ⊕ Fin r) = (card σ + r) ^ s by simp [Fintype.card_sum]]
        calc n * (n + 1) ^ ((card σ + r) ^ s) ≤ (n + 1) * (n + 1) ^ ((card σ + r) ^ s) :=
              Nat.mul_le_mul_right _ (by omega)
          _ = (n + 1) ^ ((card σ + r) ^ s + 1) := by ring
          _ ≤ N := hN
      exact_mod_cast this
    cases w with
    | none =>
      simp only [aux_sym_5179, Option.elim, Nat.cast_one, one_mul]
      have hρ : ∀ I', |(h_step_30165 I' : ℝ)| ≤ 1 := by
        intro I'
        have := hmax I'
        simp only [aux_sym_5179, Option.elim] at this
        rw [h_step_23285, Rat.cast_div, abs_div, div_le_one (abs_pos.2 (by exact_mod_cast aux_sym_2099))]
        exact this
      have h_step_33882 : ∀ τ : E →+* ℂ, ‖τ AuxNs5844‖ ≤ R ^ 3 := by
        intro τ
        have heq := congrArg τ h_step_568
        simp only [map_add, map_sum, map_mul, map_pow, map_zero] at heq
        have hb1 := AuxNs1765.norm_sum_le_lem_6 (τ AuxNs5844) _ heq
        have hb2 : ∑ k : Fin n, ‖τ (aeval (fun I' => φ (h_step_30165 I')) (q (b' b) I l k))‖ ≤ N * R := by
          calc ∑ k : Fin n, ‖τ (aeval (fun I' => φ (h_step_30165 I')) (q (b' b) I l k))‖
              ≤ ∑ _k : Fin n, ((n + 1 : ℝ) ^ card (Fin s → σ ⊕ Fin r)) * R := Finset.sum_le_sum fun k _ => by
                have := AuxNs1765.norm_aeval_le_of_mvpoly_lem_4 (q (b' b) I l k) (hW.1 _ _ _ _) Y (hq _ _ _ _) τ h_step_8789
                  (fun x hx => hconj x hx τ) h_step_30165 hρ
                exact_mod_cast this
            _ = n * ((n + 1 : ℝ) ^ card (Fin s → σ ⊕ Fin r)) * R := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
            _ ≤ N * R := mul_le_mul_of_nonneg_right hcard h_step_8789
        have h3 : (N : ℝ) * R ≤ R * R := mul_le_mul_of_nonneg_right h_step_42370 h_step_8789
        have h4 : 1 + R * R ≤ R ^ 3 := by nlinarith
        linarith
      calc |(((K : ℚ) * Algebra.trace ℚ E (ω' b * AuxNs5844) : ℚ) : ℝ)|
          = K * |((Algebra.trace ℚ E (ω' b * AuxNs5844) : ℚ) : ℝ)| := by push_cast; rw [abs_mul, Nat.abs_cast]
        _ ≤ R ^ (N * (N + 1)) * (N * (R ^ N * R ^ 3)) :=
            mul_le_mul h_step_11496 (h_step_25779 _ _ (pow_nonneg h_step_8789 _) (pow_nonneg h_step_8789 _) (h_step_3817 b).1 h_step_33882) (abs_nonneg _)
              (pow_nonneg h_step_8789 _)
        _ ≤ R ^ (N * (N + 1)) * (R * (R ^ N * R ^ 3)) := by gcongr
        _ = R ^ (N * (N + 1) + N + 4) := by ring
        _ ≤ m₁ := Nat.le_ceil _
    | some p =>
      have : Fact (p : ℕ).Prime := ⟨p.2⟩
      simp only [aux_sym_5179, Option.elim, Nat.cast_one, one_mul]
      have h_step_2065 : ∀ I', padicNorm p (h_step_30165 I') ≤ 1 := by
        intro I'
        have h' := hmax I'
        simp only [aux_sym_5179, Option.elim] at h'
        have h'' : padicNorm p (𝒮.aux_sym_14 c t ϑ I') ≤ padicNorm p (𝒮.aux_sym_14 c t ϑ I) := by exact_mod_cast h'
        rw [h_step_23285, padicNorm.div, div_le_one (lt_of_le_of_ne (padicNorm.nonneg _) (padicNorm.nonzero aux_sym_2099).symm)]
        exact h''
      set β : ℕ := ∏ I', (h_step_30165 I').den with h_step_28129
      have hβ : padicNorm p ((β ^ n : ℕ) : ℚ) = 1 := by
        have := (padicNorm.int_eq_one_iff (p := p) ((β ^ n : ℕ) : ℤ)).2 (by
          intro hdvd
          have h_step_48525 : (p : ℕ) ∣ β ^ n := Int.natCast_dvd_natCast.1 hdvd
          have h_step_16722 := (Nat.Prime.prime p.2).dvd_of_dvd_pow h_step_48525
          obtain ⟨I', -, hI'⟩ := ((Nat.Prime.prime p.2).dvd_finsetProd_iff _).1 h_step_16722
          have h2' := AuxNs1765.eq_of_prime_lem_63 (h_step_2065 I')
          rw [padicNorm.int_eq_one_iff] at h2'
          exact h2' (Int.natCast_dvd_natCast.2 hI'))
        simpa using this
      set μ : E := ((β : ℕ) : E) ^ n * D₀ with hμ
      have h_step_34580 : ∀ k, IsIntegral ℤ (μ * aeval (fun I' => φ (h_step_30165 I')) (q (b' b) I l k)) := fun k =>
        AuxNs1765.aeval_lem_55 _ (hW.1 _ _ _ _) Y (hq _ _ _ _) D₀ h_step_23206 h_step_30165
      have h_step_27829 : IsIntegral ℤ μ := ((aux_lem_27297 _).pow _).mul (aux_lem_27297 _)
      have h_step_48129 : IsIntegral ℤ (μ * AuxNs5844) := by
        refine AuxNs1765.aux_lem_27087 (μ * AuxNs5844)
          (fun k => μ ^ (n - 1 - k) * (μ * aeval (fun I' => φ (h_step_30165 I')) (q (b' b) I l k)))
          (fun k => (h_step_27829.pow _).mul (h_step_34580 k)) ?_
        have e : (μ * AuxNs5844) ^ n + ∑ k : Fin n, μ ^ (n - 1 - k) * (μ * aeval (fun I' => φ (h_step_30165 I')) (q (b' b) I l k)) *
            (μ * AuxNs5844) ^ (k : ℕ) = μ ^ n * (AuxNs5844 ^ n + ∑ k : Fin n, aeval (fun I' => φ (h_step_30165 I')) (q (b' b) I l k) *
              AuxNs5844 ^ (k : ℕ)) := by
          rw [mul_add, Finset.mul_sum, mul_pow]
          congr 1
          refine Finset.sum_congr rfl fun k _ => ?_
          have hk := k.2
          rw [show μ ^ n = μ ^ (n - 1 - k) * μ * μ ^ (k : ℕ) by
            rw [← pow_succ, ← pow_add]; congr 1; omega]
          ring
        rw [e, h_step_568, mul_zero]
      obtain ⟨m, hm⟩ := AuxNs1765.trace_eq_of_number_field_lem ((h_step_3817 b).2.mul h_step_48129)
      have hX : ((β ^ n : ℕ) : ℚ) * (K * Algebra.trace ℚ E (ω' b * AuxNs5844)) = m := by
        rw [hm, show (D₀ : E) ^ N * ω' b * (μ * AuxNs5844) = ((β ^ n * K : ℕ) : E) * (ω' b * AuxNs5844) by
          rw [hμ, hK]; push_cast; ring, AuxNs1765.trace_eq_of_number_field_lem_2]
        push_cast
        ring
      have hpn : padicNorm p (K * Algebra.trace ℚ E (ω' b * AuxNs5844)) ≤ 1 := by
        have := padicNorm.of_int (p := p) m
        rw [← hX, padicNorm.mul, hβ, one_mul] at this
        exact this
      exact_mod_cast hpn

end aux_sym_5167.V.AuxNs391
