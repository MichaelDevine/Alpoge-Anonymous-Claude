import Proofs.NumberField.NumberFieldPlaceMvpoly5
import Proofs.NumberField.NumberFieldPlaceMvpolyLe7

noncomputable section
namespace aux_sym_5167.V.AuxNs1303.AuxNs5999
open MvPolynomial NumberField Module aux_sym_5167.V.AuxNs391 aux_sym_5167.V.aux_sym_7037
open Fintype (card)

variable {γ σ : Type} {s r : ℕ}

theorem eq_of_mvpoly_poly_lem_29 {S S' : Type} [CommRing S] [CommRing S'] (φ : S →+* S') (c : γ → S)
    (x : Fin s → S) (Θ : S) (W : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    φ (mvpolyPolyEvalDef_14 c x Θ W) = mvpolyPolyEvalDef_14 (φ ∘ c) (φ ∘ x) (φ Θ) W := by
  rw [mvpolyPolyEvalDef_14, mvpolyPolyEvalDef_14, Polynomial.hom_eval₂]
  congr 1
  ext i
  · simp [aux_sym_636]
  · cases i <;> simp [aux_sym_636]

theorem sum_eq_of_mvpoly_poly_lem_3 [Fintype γ] [DecidableEq γ] {S : Type} [Field S] (𝒮 : AuxNs1544 γ s (σ ⊕ Fin r)) (c : γ → S)
    (t : Fin s → S) (ϑ : S) (z : γ ⊕ Fin s → S) (f : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    𝒮.AuxNs336 c t ϑ z f = ∑ k, z k * 𝒮.AuxNs336 c t ϑ (Pi.single k 1) f := by
  simp only [AuxNs1544.AuxNs336, Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [Finset.mul_sum, Finset.sum_div, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

theorem sum_eq_lem_62 [Fintype γ] [DecidableEq γ] {S : Type} [Field S] (𝒮 : AuxNs1544 γ s (σ ⊕ Fin r)) (c : γ → S)
    (t : Fin s → S) (ϑ : S) (z : γ ⊕ Fin s → S) (l : σ ⊕ Fin r) :
    𝒮.auxDef_7086 c t ϑ z l = ∑ k, z k * 𝒮.auxDef_7086 c t ϑ (Pi.single k 1) l := by
  simp only [AuxNs1544.auxDef_7086, sum_eq_of_mvpoly_poly_lem_3 𝒮 c t ϑ z, Finset.sum_div, mul_sub, Finset.sum_sub_distrib, mul_div_assoc]

theorem sum_eq_lem_223 [Fintype γ] [DecidableEq γ] {S κ : Type} [Field S] [Fintype κ] (𝒮 : AuxNs1544 γ s (σ ⊕ Fin r))
    (c : γ → S) (t : Fin s → S) (ϑ : S) (a : κ → S) (Z : κ → γ ⊕ Fin s → S) (l : σ ⊕ Fin r) :
    𝒮.auxDef_7086 c t ϑ (∑ τ, a τ • Z τ) l = ∑ τ, a τ * 𝒮.auxDef_7086 c t ϑ (Z τ) l := by
  have e : ∀ τ, 𝒮.auxDef_7086 c t ϑ (Z τ) l = ∑ k, Z τ k * 𝒮.auxDef_7086 c t ϑ (Pi.single k 1) l := fun τ =>
    sum_eq_lem_62 𝒮 c t ϑ (Z τ) l
  rw [sum_eq_lem_62]
  simp only [e, Finset.mul_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem aux_lem_16064 [Fintype γ] {S S' : Type} [Field S] [Field S'] (φ : S →+* S') (𝒮 : AuxNs1544 γ s (σ ⊕ Fin r))
    (c : γ → S) (t : Fin s → S) (ϑ : S) (z : γ ⊕ Fin s → S) (l : σ ⊕ Fin r) :
    φ (𝒮.auxDef_7086 c t ϑ z l) = 𝒮.auxDef_7086 (φ ∘ c) (φ ∘ t) (φ ϑ) (φ ∘ z) l := by
  simp [AuxNs1544.auxDef_7086, AuxNs1544.AuxNs336, map_div₀, map_sub, map_mul, map_sum, eq_of_mvpoly_poly_lem_29]

theorem eq_of_ring_hom_lem_341 {S S' : Type} [Field S] [Field S'] (φ : S →+* S') (𝒮 : AuxNs1544 γ s (σ ⊕ Fin r))
    (c : γ → S) (t : Fin s → S) (ϑ : S) (l : σ ⊕ Fin r) :
    φ (𝒮.aux_sym_271 c t ϑ l) = 𝒮.aux_sym_271 (φ ∘ c) (φ ∘ t) (φ ϑ) l := by
  simp [AuxNs1544.aux_sym_271, map_div₀, eq_of_mvpoly_poly_lem_29]

theorem aux_lem_1757 {S S' : Type} [Field S] [Field S'] (φ : S →+* S') (𝒮 : AuxNs1544 γ s (σ ⊕ Fin r))
    (c : γ → S) (t : Fin s → S) (ϑ : S) (h : 𝒮.AuxNs315 c t ϑ) : 𝒮.AuxNs315 (φ ∘ c) (φ ∘ t) (φ ϑ) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨?_, ?_, fun l => ?_⟩
  · rw [← eq_of_mvpoly_poly_lem_29, h1, map_zero]
  · rw [← eq_of_mvpoly_poly_lem_29]; exact (map_ne_zero φ).2 h2
  · rw [← eq_of_ring_hom_lem_341]; exact (map_ne_zero φ).2 (h3 l)

theorem eq_of_ring_hom_lem_115 [DecidableEq γ] {S S' : Type} [Field S] [Field S'] (φ : S →+* S') (k : γ ⊕ Fin s) :
    φ ∘ (Pi.single k 1 : γ ⊕ Fin s → S) = Pi.single k 1 := by
  funext x
  by_cases hx : x = k
  · subst hx; simp
  · simp [hx]

theorem sum_lem_232 [Fintype γ] [DecidableEq γ] {S : Type} [Field S] (𝒮 : AuxNs1544 γ s (σ ⊕ Fin r)) (c : γ → S)
    (t : Fin s → S) (ϑ : S) (u : γ → S) (v : Fin s → S) (l : σ ⊕ Fin r) :
    𝒮.auxDef_7086 c t ϑ (Sum.elim u v) l = ∑ k, u k * 𝒮.auxDef_7086 c t ϑ (Pi.single (.inl k) 1) l +
      ∑ j, v j * 𝒮.auxDef_7086 c t ϑ (Pi.single (.inr j) 1) l := by
  rw [sum_eq_lem_62, Fintype.sum_sum_type]
  rfl

theorem aux_sym_4906 [Fintype γ] [DecidableEq γ] {S : Type} [Field S] (𝒮 : AuxNs1544 γ s (σ ⊕ Fin r)) (c : γ → S)
    (t : Fin s → S) (ϑ : S) (I : Fin s → σ ⊕ Fin r) :
    𝒮.aux_sym_14 c t ϑ I = (Matrix.of fun j i => 𝒮.auxDef_7086 c t ϑ (Pi.single (.inr j) 1) (I i)).det := by
  unfold AuxNs1544.aux_sym_14
  congr 1
  ext j i
  rw [Matrix.of_apply, Matrix.of_apply, sum_lem_232]
  simp [Pi.single_apply]

theorem eq_of_ring_hom_lem_391 [Fintype γ] [DecidableEq γ] {S S' : Type} [Field S] [Field S'] (φ : S →+* S')
    (𝒮 : AuxNs1544 γ s (σ ⊕ Fin r)) (c : γ → S) (t : Fin s → S) (ϑ : S) (k : γ ⊕ Fin s) (l : σ ⊕ Fin r) :
    𝒮.auxDef_7086 (φ ∘ c) (φ ∘ t) (φ ϑ) (Pi.single k 1) l = φ (𝒮.auxDef_7086 c t ϑ (Pi.single k 1) l) := by
  rw [aux_lem_16064, eq_of_ring_hom_lem_115]

theorem aeval_of_mvpoly_lem_11 {ι S S' : Type} [CommRing S] [CommRing S'] (φ : S →+* S') (f : ι → S)
    (P : MvPolynomial ι ℤ) : φ (aeval f P) = aeval (φ ∘ f) P := by
  rw [aeval_def, aeval_def, eval₂_comp_left]
  congr 1
  exact RingHom.ext_int _ _

theorem eq_of_ring_hom_lem_219 [Fintype γ] [DecidableEq γ] {S S' : Type} [Field S] [Field S'] (φ : S →+* S')
    (𝒮 : AuxNs1544 γ s (σ ⊕ Fin r)) (c : γ → S) (t : Fin s → S) (ϑ : S) (I : Fin s → σ ⊕ Fin r) :
    𝒮.aux_sym_14 (φ ∘ c) (φ ∘ t) (φ ϑ) I = φ (𝒮.aux_sym_14 c t ϑ I) := by
  rw [aux_sym_4906, aux_sym_4906, RingHom.map_det]
  congr 1
  ext j i
  rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Matrix.of_apply, eq_of_ring_hom_lem_391]

theorem aux_lem_3257 [Fintype γ] [DecidableEq γ] {S : Type} [Field S] (𝒮 : AuxNs1544 γ s (σ ⊕ Fin r)) (c : γ → S)
    (t : Fin s → S) (ϑ : S) {I : Fin s → σ ⊕ Fin r} (hI : 𝒮.aux_sym_14 c t ϑ I ≠ 0) (u : γ → S) :
    ∃ y : Fin s → S, ∀ j, 𝒮.auxDef_7086 c t ϑ (Sum.elim u y) (I j) = 0 := by
  set M : Matrix (Fin s) (Fin s) S := Matrix.of fun j i => 𝒮.auxDef_7086 c t ϑ (Pi.single (.inr j) 1) (I i) with hM
  have aux_sym_6395 : M.det ≠ 0 := by rw [hM, ← aux_sym_4906]; exact hI
  set g : Fin s → S := fun i => ∑ k, u k * 𝒮.auxDef_7086 c t ϑ (Pi.single (.inl k) 1) (I i) with hg
  refine ⟨Matrix.vecMul (-g) M⁻¹, fun j => ?_⟩
  have hy : Matrix.vecMul (Matrix.vecMul (-g) M⁻¹) M = -g := by
    rw [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 aux_sym_6395), Matrix.vecMul_one]
  have h2 : ∑ j', Matrix.vecMul (-g) M⁻¹ j' * 𝒮.auxDef_7086 c t ϑ (Pi.single (.inr j') 1) (I j) = -g j := by
    exact congrFun hy j
  rw [sum_lem_232, h2, hg]
  exact add_neg_cancel _

theorem aux_eq_lem_7524 [Fintype γ] [DecidableEq γ] {S : Type} [Field S] (𝒮 : AuxNs1544 γ s (σ ⊕ Fin r)) (c : γ → S)
    (t : Fin s → S) (ϑ : S) {I : Fin s → σ ⊕ Fin r} (hI : 𝒮.aux_sym_14 c t ϑ I ≠ 0) {u : γ → S} {y y' : Fin s → S}
    (h : ∀ j, 𝒮.auxDef_7086 c t ϑ (Sum.elim u y) (I j) = 𝒮.auxDef_7086 c t ϑ (Sum.elim u y') (I j)) : y = y' := by
  set M : Matrix (Fin s) (Fin s) S := Matrix.of fun j i => 𝒮.auxDef_7086 c t ϑ (Pi.single (.inr j) 1) (I i) with hM
  have aux_sym_6395 : M.det ≠ 0 := by rw [hM, ← aux_sym_4906]; exact hI
  have hdiff : Matrix.vecMul (y - y') M = 0 := by
    funext i
    have h1 := h i
    rw [sum_lem_232, sum_lem_232] at h1
    simp only [Matrix.vecMul, dotProduct, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, Pi.zero_apply, hM,
      Matrix.of_apply]
    linear_combination h1
  have h2 := congrArg (fun x => Matrix.vecMul x M⁻¹) hdiff
  simp only [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 aux_sym_6395), Matrix.vecMul_one,
    Matrix.zero_vecMul] at h2
  exact sub_eq_zero.1 h2

theorem sum_of_mvpoly_lem_4 [Fintype γ] [DecidableEq γ] [Fintype σ] [DecidableEq σ] {S κ : Type} [Field S] [Fintype κ]
    (𝒮 : AuxNs1544 γ s (σ ⊕ Fin r)) (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) (c : γ → S) (t : Fin s → S) (ϑ : S)
    (a : κ → S) (u : κ → γ → S) (h : ∀ τ, 𝒮.mvpolyAevalSumDef_11 ρ c t ϑ (u τ)) :
    𝒮.mvpolyAevalSumDef_11 ρ c t ϑ (∑ τ, a τ • u τ) := by
  intro i
  have e : Sum.elim (∑ τ, a τ • u τ) (0 : Fin s → S) = ∑ τ, a τ • Sum.elim (u τ) 0 := by
    funext k
    cases k <;> simp [Finset.sum_apply]
  simp only [e, sum_eq_lem_223, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun τ _ => ?_
  have h' := h τ i
  calc ∑ l, aeval (𝒮.aux_sym_271 c t ϑ) (pderiv l (ρ i)) * (𝒮.aux_sym_271 c t ϑ l * (a τ * 𝒮.auxDef_7086 c t ϑ (Sum.elim (u τ) 0) l))
      = a τ * ∑ l, aeval (𝒮.aux_sym_271 c t ϑ) (pderiv l (ρ i)) * (𝒮.aux_sym_271 c t ϑ l *
          𝒮.auxDef_7086 c t ϑ (Sum.elim (u τ) 0) l) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    _ = 0 := by rw [h', mul_zero]

theorem of_mvpoly_ring_hom_lem_15 [Fintype γ] [Fintype σ] [DecidableEq σ] {S S' : Type} [Field S] [Field S']
    (φ : S →+* S') (𝒮 : AuxNs1544 γ s (σ ⊕ Fin r)) (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) (c : γ → S)
    (t : Fin s → S) (ϑ : S) (u : γ → S) (h : 𝒮.mvpolyAevalSumDef_11 ρ (φ ∘ c) (φ ∘ t) (φ ϑ) (φ ∘ u)) :
    𝒮.mvpolyAevalSumDef_11 ρ c t ϑ u := by
  intro i
  apply φ.injective
  rw [map_zero, ← h i, map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  have hc : 𝒮.aux_sym_271 (φ ∘ c) (φ ∘ t) (φ ϑ) = φ ∘ 𝒮.aux_sym_271 c t ϑ := funext fun l => (eq_of_ring_hom_lem_341 φ 𝒮 c t ϑ l).symm
  have hz : Sum.elim (φ ∘ u) (0 : Fin s → S') = φ ∘ Sum.elim u 0 := by
    funext k
    cases k <;> simp
  rw [hc, hz, ← aux_lem_16064, map_mul, map_mul, aeval_of_mvpoly_lem_11]
  rfl


section AuxNs6657
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]

omit [NumberField F] in
theorem alg_hom_complex_eq_of_trace_lem (φ : F →+* ℂ) {x : E} {m : ℤ} (hm : (m : ℚ) = Algebra.trace ℚ E x) :
    φ (m : F) = ∑ τ : E →ₐ[ℚ] ℂ, τ x := by
  rw [map_intCast, ← trace_eq_sum_embeddings ℂ (K := ℚ) (L := E) (x := x), ← hm, map_intCast]

theorem ring_hom_alg_hom_ne_zero_of_mvpoly_lem [Fintype γ] [DecidableEq γ] [Fintype σ] [DecidableEq σ]
    (𝒮 : AuxNs1544 γ s (σ ⊕ Fin r)) (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) (c : γ → ℚ) {n : ℕ}
    {z : Fin (card σ) → γ → E}
    {q : Fin (card σ) → (Fin s → σ ⊕ Fin r) → σ ⊕ Fin r → Fin n → MvPolynomial (Fin s → σ ⊕ Fin r) E}
    {t₀ : Fin s → E} {h_step_41793 : E} (hW : 𝒮.AuxNs26 ρ (algebraMap ℚ E ∘ c) n z q t₀ h_step_41793) (i : Fin (card σ)) (a : E)
    {z' : γ → ℤ} (hz' : ∀ k, (z' k : ℚ) = Algebra.trace ℚ E (a * z i k)) {t : Fin s → F} {ϑ : F}
    (hreg : 𝒮.AuxNs315 (algebraMap ℚ F ∘ c) t ϑ) (φ : F →+* ℂ) :
    𝒮.mvpolyAevalSumDef_11 ρ (algebraMap ℚ F ∘ c) t ϑ (fun k => (z' k : F)) ∧ ∀ (I : Fin s → σ ⊕ Fin r) (v : Fin s → F),
      𝒮.aux_sym_14 (algebraMap ℚ F ∘ c) t ϑ I ≠ 0 →
      (∀ j, 𝒮.auxDef_7086 (algebraMap ℚ F ∘ c) t ϑ (Sum.elim (fun k => (z' k : F)) v) (I j) = 0) → ∀ l,
      ∃ u : (E →ₐ[ℚ] ℂ) → ℂ, φ (𝒮.auxDef_7086 (algebraMap ℚ F ∘ c) t ϑ (Sum.elim (fun k => (z' k : F)) v) l) =
        ∑ τ, τ a * u τ ∧ ∀ τ : E →ₐ[ℚ] ℂ, u τ ^ n + ∑ k, eval₂ (τ : E →+* ℂ) (fun I' => φ
          (𝒮.aux_sym_14 (algebraMap ℚ F ∘ c) t ϑ I' / 𝒮.aux_sym_14 (algebraMap ℚ F ∘ c) t ϑ I)) (q i I l k) *
            u τ ^ (k : ℕ) = 0 := by
  set cF := algebraMap ℚ F ∘ c with hcF
  have h_step_37861 := aux_lem_1757 φ 𝒮 cF t ϑ hreg
  have key : ∀ τ : E →+* ℂ, 𝒮.mvpolyAevalSumDef_11 ρ (φ ∘ cF) (φ ∘ t) (φ ϑ) (τ ∘ z i) ∧
      ∀ (I : Fin s → σ ⊕ Fin r) (y : Fin s → ℂ), 𝒮.aux_sym_14 (φ ∘ cF) (φ ∘ t) (φ ϑ) I ≠ 0 →
      (∀ j, 𝒮.auxDef_7086 (φ ∘ cF) (φ ∘ t) (φ ϑ) (Sum.elim (τ ∘ z i) y) (I j) = 0) → ∀ l,
      𝒮.auxDef_7086 (φ ∘ cF) (φ ∘ t) (φ ϑ) (Sum.elim (τ ∘ z i) y) l ^ n + ∑ k, eval₂ τ
        (fun I' => 𝒮.aux_sym_14 (φ ∘ cF) (φ ∘ t) (φ ϑ) I' / 𝒮.aux_sym_14 (φ ∘ cF) (φ ∘ t) (φ ϑ) I) (q i I l k) *
        𝒮.auxDef_7086 (φ ∘ cF) (φ ∘ t) (φ ϑ) (Sum.elim (τ ∘ z i) y) l ^ (k : ℕ) = 0 := by
    intro τ
    let _ : Algebra E ℂ := τ.toAlgebra
    have hc : ⇑τ ∘ (algebraMap ℚ E ∘ c) = φ ∘ cF := by
      funext k
      simp only [Function.comp_apply, hcF, eq_ratCast, map_ratCast]
    have hc' : algebraMap E ℂ ∘ (algebraMap ℚ E ∘ c) = φ ∘ cF := hc
    have h := hW.2.2.2 ℂ (φ ∘ t) (φ ϑ) (by rw [hc']; exact h_step_37861) i
    simp only [aeval_def, RingHom.algebraMap_toAlgebra, hc] at h
    exact h
  have h_step_50723 : φ ∘ (fun k => (z' k : F)) = ∑ τ : E →ₐ[ℚ] ℂ, τ a • ((τ : E →+* ℂ) ∘ z i) := by
    funext k
    rw [Function.comp_apply, alg_hom_complex_eq_of_trace_lem φ (hz' k), Finset.sum_apply]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [Pi.smul_apply, smul_eq_mul, map_mul]
    rfl
  refine ⟨of_mvpoly_ring_hom_lem_15 φ 𝒮 ρ cF t ϑ _ ?_, fun I v aux_sym_2099 aux_sym_6589 l => ?_⟩
  · rw [h_step_50723]
    exact sum_of_mvpoly_lem_4 𝒮 ρ (φ ∘ cF) (φ ∘ t) (φ ϑ) (fun τ : E →ₐ[ℚ] ℂ => τ a) _ fun τ => (key τ).1
  have h_step_35978 : 𝒮.aux_sym_14 (φ ∘ cF) (φ ∘ t) (φ ϑ) I ≠ 0 := by rw [eq_of_ring_hom_lem_219]; exact (map_ne_zero φ).2 aux_sym_2099
  choose y hy using fun τ : E →ₐ[ℚ] ℂ => aux_lem_3257 𝒮 (φ ∘ cF) (φ ∘ t) (φ ϑ) h_step_35978 ((τ : E →+* ℂ) ∘ z i)
  have helim : Sum.elim (φ ∘ fun k => (z' k : F)) (∑ τ, τ a • y τ) =
      ∑ τ : E →ₐ[ℚ] ℂ, τ a • Sum.elim ((τ : E →+* ℂ) ∘ z i) (y τ) := by
    rw [h_step_50723]
    funext k
    cases k <;> simp [Finset.sum_apply]
  have h_step_50466 : ∀ l', 𝒮.auxDef_7086 (φ ∘ cF) (φ ∘ t) (φ ϑ) (Sum.elim (φ ∘ fun k => (z' k : F)) (∑ τ, τ a • y τ)) l' =
      ∑ τ : E →ₐ[ℚ] ℂ, τ a * 𝒮.auxDef_7086 (φ ∘ cF) (φ ∘ t) (φ ϑ) (Sum.elim ((τ : E →+* ℂ) ∘ z i) (y τ)) l' := by
    intro l'
    rw [helim, sum_eq_lem_223]
  have aux_sym_5060 : φ ∘ Sum.elim (fun k => (z' k : F)) v = Sum.elim (φ ∘ fun k => (z' k : F)) (φ ∘ v) := by
    funext k
    cases k <;> rfl
  have h_step_5731 : φ ∘ v = ∑ τ, τ a • y τ := by
    refine aux_eq_lem_7524 𝒮 (φ ∘ cF) (φ ∘ t) (φ ϑ) h_step_35978 (u := φ ∘ fun k => (z' k : F)) fun j => ?_
    rw [h_step_50466, Finset.sum_eq_zero fun τ _ => by rw [hy τ j, mul_zero], ← aux_sym_5060, ← aux_lem_16064, aux_sym_6589 j, map_zero]
  refine ⟨fun τ => 𝒮.auxDef_7086 (φ ∘ cF) (φ ∘ t) (φ ϑ) (Sum.elim ((τ : E →+* ℂ) ∘ z i) (y τ)) l, ?_, fun τ => ?_⟩
  · rw [aux_lem_16064, aux_sym_5060, h_step_5731, h_step_50466]
  · have h := (key τ).2 I (y τ) h_step_35978 (hy τ) l
    simp only [eq_of_ring_hom_lem_219] at h
    simpa only [map_div₀] using h

end AuxNs6657

theorem aux_lem_27087 {R A : Type} [CommRing R] [CommRing A] [Algebra R A] {n : ℕ} (x : A) (e : Fin n → A)
    (he : ∀ k, IsIntegral R (e k)) (h : x ^ n + ∑ k, e k * x ^ (k : ℕ) = 0) : IsIntegral R x := by
  let B := integralClosure R A
  let f : Fin n → B := fun k => ⟨e k, he k⟩
  have hm : (Polynomial.X ^ n + ∑ k, Polynomial.C (f k) * Polynomial.X ^ (k : ℕ)).Monic :=
    Polynomial.monic_X_pow_add (Polynomial.degree_sum_fin_lt f)
  refine isIntegral_trans (R := R) (A := B) x ⟨_, hm, ?_⟩
  simpa [Polynomial.eval₂_finsetSum, f] using h

theorem of_sum_lem_49 {R A : Type} [CommRing R] [CommRing A] [Algebra R A] {n : ℕ} {m x : A}
    (e : Fin n → A) (hm : IsIntegral R m) (he : ∀ k, IsIntegral R (m * e k))
    (h : x ^ n + ∑ k, e k * x ^ (k : ℕ) = 0) : IsIntegral R (m * x) := by
  refine aux_lem_27087 (m * x) (fun k => m ^ (n - 1 - k) * (m * e k)) (fun k => (hm.pow _).mul (he k)) ?_
  have e' : (m * x) ^ n + ∑ k : Fin n, m ^ (n - 1 - k) * (m * e k) * (m * x) ^ (k : ℕ) =
      m ^ n * (x ^ n + ∑ k : Fin n, e k * x ^ (k : ℕ)) := by
    rw [mul_add, Finset.mul_sum, mul_pow]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    have hk := k.2
    rw [show m ^ n = m ^ (n - 1 - k) * m * m ^ (k : ℕ) by rw [← pow_succ, ← pow_add]; congr 1; omega]
    ring
  rw [e', h, mul_zero]

section AuxNs6657
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]

theorem aux_le_lem_6229 (w : FinitePlace F) (m : ℤ) : w (m : F) ≤ 1 := by
  refine Int.induction_on m (by simp) (fun k ih => ?_) (fun k ih => ?_)
  · push_cast at ih ⊢
    exact (FinitePlace.add_le w _ _).trans (max_le ih (by simp))
  · push_cast at ih ⊢
    rw [sub_eq_add_neg]
    exact (FinitePlace.add_le w _ _).trans (max_le ih (by simp))

def auxDef_12082 (w : FinitePlace F) : Subalgebra ℤ F where
  carrier := {x | w x ≤ 1}
  mul_mem' {a b} ha hb := by
    change w a ≤ 1 at ha
    change w b ≤ 1 at hb
    change w (a * b) ≤ 1
    rw [map_mul]
    calc w a * w b ≤ 1 * 1 := mul_le_mul ha hb (apply_nonneg w b) zero_le_one
      _ = 1 := one_mul 1
  one_mem' := by simp
  add_mem' {a b} ha hb := (FinitePlace.add_le w a b).trans (max_le ha hb)
  zero_mem' := by simp
  algebraMap_mem' m := by simpa using aux_le_lem_6229 w m

theorem aux_le_lem_8623 (w : FinitePlace F) {x : F} (hx : IsIntegral (auxDef_12082 w) x) : w x ≤ 1 := by
  obtain ⟨p, hp, hpx⟩ := hx
  by_contra h
  push Not at h
  rw [hp.as_sum, Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_finsetSum] at hpx
  simp only [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow] at hpx
  set n := p.natDegree
  have hsum : w (∑ i ∈ Finset.range n, algebraMap (auxDef_12082 w) F (p.coeff i) * x ^ i) ≤ w x ^ (n - 1) := by
    refine Finset.sum_induction _ (fun y => w y ≤ w x ^ (n - 1))
      (fun a b ha hb => (FinitePlace.add_le w a b).trans (max_le ha hb))
      (by rw [map_zero]; exact pow_nonneg (apply_nonneg w x) _) fun i hi => ?_
    rw [map_mul, map_pow]
    have hc : w (algebraMap (auxDef_12082 w) F (p.coeff i)) ≤ 1 := (p.coeff i).2
    have hi' : i ≤ n - 1 := by have := Finset.mem_range.1 hi; omega
    calc w (algebraMap (auxDef_12082 w) F (p.coeff i)) * w x ^ i ≤ 1 * w x ^ (n - 1) :=
          mul_le_mul hc (pow_le_pow_right₀ h.le hi') (pow_nonneg (apply_nonneg w x) _) zero_le_one
      _ = w x ^ (n - 1) := one_mul _
  have hn : n ≠ 0 := by
    intro h0
    rw [h0] at hpx
    simp at hpx
  have e := eq_neg_of_add_eq_zero_left hpx
  have h1 : w x ^ n ≤ w x ^ (n - 1) := by rw [← map_pow, e, map_neg_eq_map]; exact hsum
  have h2 : w x ^ (n - 1) < w x ^ n := pow_lt_pow_right₀ h (by omega)
  linarith

theorem aux_sym_810 (w : FinitePlace F) (φ : F →+* ℂ) {ι : Type} [Fintype ι] (g : ι → F)
    (hg : ∀ j, w (g j) ≤ 1) {n D : ℕ} (P : Fin n → MvPolynomial ι E)
    (hP : ∀ k α, IsIntegral ℤ ((D : E) * (P k).coeff α)) {ω : E} (hω : IsIntegral ℤ ω) (X : F)
    (u : (E →ₐ[ℚ] ℂ) → ℂ) (hX : φ X = ∑ τ, τ (ω * D) * u τ)
    (hu : ∀ τ : E →ₐ[ℚ] ℂ, u τ ^ n + ∑ k, eval₂ (τ : E →+* ℂ) (φ ∘ g) (P k) * u τ ^ (k : ℕ) = 0) : w X ≤ 1 := by
  classical
  let _ : Algebra F ℂ := φ.toAlgebra
  have aux_sym_5944 : ∀ {x : ℂ}, IsIntegral ℤ x → IsIntegral (auxDef_12082 w) x := fun hx => hx.tower_top
  have h_step_54261 : ∀ j, IsIntegral (auxDef_12082 w) (φ (g j)) := fun j => by
    have := isIntegral_algebraMap (R := auxDef_12082 w) (A := ℂ) (x := ⟨g j, hg j⟩)
    exact this
  have h_step_36023 : ∀ (τ : E →ₐ[ℚ] ℂ) k, IsIntegral (auxDef_12082 w) ((D : ℂ) * eval₂ (τ : E →+* ℂ) (φ ∘ g) (P k)) := by
    intro τ k
    rw [eval₂_eq', Finset.mul_sum]
    refine IsIntegral.sum _ fun α _ => ?_
    rw [← mul_assoc, ← map_natCast (τ : E →+* ℂ) D, ← map_mul]
    exact (aux_sym_5944 ((hP k α).map (τ : E →+* ℂ).toIntAlgHom)).mul (IsIntegral.prod _ fun j _ => (h_step_54261 j).pow _)
  have h_step_44711 : IsIntegral (auxDef_12082 w) (D : ℂ) := by
    have : IsIntegral ℤ (algebraMap ℤ ℂ (D : ℤ)) := isIntegral_algebraMap
    exact aux_sym_5944 (by simpa using this)
  have h_step_7735 : IsIntegral (auxDef_12082 w) (φ X) := by
    rw [hX]
    refine IsIntegral.sum _ fun τ _ => ?_
    rw [map_mul, map_natCast, mul_assoc]
    exact (aux_sym_5944 (hω.map (τ : E →+* ℂ).toIntAlgHom)).mul (of_sum_lem_49 _ h_step_44711 (h_step_36023 τ) (hu τ))
  exact aux_le_lem_8623 w
    ((isIntegral_algHom_iff (IsScalarTower.toAlgHom (auxDef_12082 w) F ℂ) φ.injective).1 h_step_7735)

end AuxNs6657


section AuxNs6657
variable {E : Type} [Field E] [NumberField E]

omit [NumberField E] in
theorem norm_eval_le_of_complex_lem_2 {ι : Type} [Fintype ι] {n : ℕ} (τ : E →+* ℂ) (P : MvPolynomial ι E)
    (hP : P.totalDegree ≤ n) {R : ℝ} (h_step_12408 : 0 ≤ R) (hR : ∀ α, ‖τ (P.coeff α)‖ ≤ R) (g : ι → ℂ)
    (hg : ∀ j, ‖g j‖ ≤ 1) : ‖eval₂ τ g P‖ ≤ (n + 1) ^ card ι * R := by
  rw [eval₂_eq']
  calc ‖∑ α ∈ P.support, τ (P.coeff α) * ∏ j, g j ^ α j‖ ≤ ∑ _α ∈ P.support, R := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun α _ => ?_)
        rw [norm_mul, norm_prod]
        calc ‖τ (P.coeff α)‖ * ∏ j, ‖g j ^ α j‖ ≤ R * 1 :=
              mul_le_mul (hR α) (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun j _ => by
                rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hg j))
                (Finset.prod_nonneg fun _ _ => norm_nonneg _) h_step_12408
          _ = R := mul_one R
    _ = P.support.card * R := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (n + 1) ^ card ι * R :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast AuxNs1765.aux_le_lem_8643 P hP) h_step_12408

omit [NumberField E] in
theorem norm_le_lem_119 {ι : Type} [Fintype ι] {n N D : ℕ} {b : ℝ} (τ : E →+* ℂ) (P : Fin n → MvPolynomial ι E)
    (hP : ∀ k, (P k).totalDegree ≤ n) (hPc : ∀ k α, ‖τ ((D : E) * (P k).coeff α)‖ ≤ Real.exp b) (hD : 0 < D)
    (hN : n * (n + 1) ^ card ι ≤ N) (g : ι → ℂ) (hg : ∀ j, ‖g j‖ ≤ 1) (x : ℂ)
    (hx : x ^ n + ∑ k, eval₂ τ g (P k) * x ^ (k : ℕ) = 0) : ‖x‖ ≤ 1 + N * Real.exp b := by
  have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hc : ∀ k α, ‖τ ((P k).coeff α)‖ ≤ Real.exp b := by
    intro k α
    have h1 := hPc k α
    rw [map_mul, map_natCast, norm_mul, Complex.norm_natCast] at h1
    nlinarith [norm_nonneg (τ ((P k).coeff α))]
  refine (AuxNs1765.norm_sum_le_lem_6 x _ hx).trans ?_
  have aux_sym_989 : 0 ≤ Real.exp b := (Real.exp_pos b).le
  have hs : ∑ k, ‖eval₂ τ g (P k)‖ ≤ n * (n + 1) ^ card ι * Real.exp b := by
    calc ∑ k, ‖eval₂ τ g (P k)‖ ≤ ∑ _k : Fin n, ((n + 1 : ℝ) ^ card ι * Real.exp b) :=
          Finset.sum_le_sum fun k _ => norm_eval_le_of_complex_lem_2 τ (P k) (hP k) aux_sym_989 (hc k) g hg
      _ = n * (n + 1) ^ card ι * Real.exp b := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hN' : (n : ℝ) * (n + 1) ^ card ι ≤ N := by exact_mod_cast hN
  nlinarith

theorem alg_hom_complex_le_of_finrank_lem {N D : ℕ} {b : ℝ} (hb : 1 ≤ b) (hd : finrank ℚ E ≤ N) (hD : 0 < D) (h_step_46571 : Real.log D ≤ b)
    {ω : E} (hω : ∀ τ : E →+* ℂ, ‖τ ω‖ ≤ Real.exp (N * b)) (u : (E →ₐ[ℚ] ℂ) → ℂ)
    (hu : ∀ τ, ‖u τ‖ ≤ 1 + N * Real.exp b) :
    ‖∑ τ : E →ₐ[ℚ] ℂ, τ (ω * D) * u τ‖ ≤ Real.exp ((3 * N + 3) * b) := by
  have hD' : (D : ℝ) ≤ Real.exp b := by
    rw [← Real.exp_log (by exact_mod_cast hD : (0 : ℝ) < D)]
    exact Real.exp_le_exp.2 h_step_46571
  have aux_sym_6804 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have h_step_16038 : (N : ℝ) + 1 ≤ Real.exp (N * b) := by
    have h1 := Real.add_one_le_exp (N * b)
    nlinarith
  have h_step_37854 : 0 ≤ Real.exp (N * b) := (Real.exp_pos _).le
  have hB0 : 0 ≤ Real.exp b := (Real.exp_pos _).le
  have hB1 : 1 ≤ Real.exp b := Real.one_le_exp (by linarith)
  have h_step_12338 : ∀ τ : E →ₐ[ℚ] ℂ, ‖τ (ω * D) * u τ‖ ≤
      Real.exp (N * b) * Real.exp b * (Real.exp (N * b) * Real.exp b) := by
    intro τ
    rw [norm_mul, map_mul, map_natCast, norm_mul, Complex.norm_natCast]
    have h1 : ‖u τ‖ ≤ Real.exp (N * b) * Real.exp b :=
      calc ‖u τ‖ ≤ 1 + N * Real.exp b := hu τ
        _ ≤ (N + 1) * Real.exp b := by nlinarith
        _ ≤ Real.exp (N * b) * Real.exp b := mul_le_mul_of_nonneg_right h_step_16038 hB0
    exact mul_le_mul (mul_le_mul (hω (τ : E →+* ℂ)) hD' (Nat.cast_nonneg _) h_step_37854) h1 (norm_nonneg _)
      (mul_nonneg h_step_37854 hB0)
  have h_step_27621 : (finrank ℚ E : ℝ) ≤ Real.exp (N * b) := by
    have : (finrank ℚ E : ℝ) ≤ N := by exact_mod_cast hd
    linarith
  calc ‖∑ τ : E →ₐ[ℚ] ℂ, τ (ω * D) * u τ‖
      ≤ ∑ h_step_19962 : E →ₐ[ℚ] ℂ, Real.exp (N * b) * Real.exp b * (Real.exp (N * b) * Real.exp b) :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun τ _ => h_step_12338 τ)
    _ = finrank ℚ E * (Real.exp (N * b) * Real.exp b * (Real.exp (N * b) * Real.exp b)) := by
        rw [Finset.sum_const, Finset.card_univ, AlgHom.card ℚ E ℂ, nsmul_eq_mul]
    _ ≤ Real.exp (N * b) * (Real.exp (N * b) * Real.exp b * (Real.exp (N * b) * Real.exp b)) :=
        mul_le_mul_of_nonneg_right h_step_27621 (by positivity)
    _ = Real.exp (N * b + (N * b + b + (N * b + b))) := by simp only [Real.exp_add]
    _ ≤ Real.exp ((3 * N + 3) * b) := Real.exp_le_exp.2 (by nlinarith)

end AuxNs6657

end aux_sym_5167.V.AuxNs1303.AuxNs5999

namespace aux_sym_5167.V.AuxNs1303
open MvPolynomial NumberField aux_sym_5167.V.AuxNs391 AuxNs5999
open Fintype (card)

theorem aux_decl_630 : AuxNs5999 := by
  intro F γ σ E _ _ _ _ _ _ _ s r n N D 𝒮 ρ c z q t₀ h_step_41793 b ω i z' t ϑ hW hd hN hb hD h_step_46571 hq hω hz' hreg
  classical
  have h_step_27525 : ∀ k, (z' k : ℚ) = Algebra.trace ℚ E (ω * D * z i k) := fun k => by rw [hz' k, mul_assoc]
  have h_step_31253 := fun φ : F →+* ℂ => ring_hom_alg_hom_ne_zero_of_mvpoly_lem 𝒮 ρ c hW i (ω * D) h_step_27525 hreg φ
  obtain ⟨φ₀⟩ := (inferInstance : Nonempty (F →+* ℂ))
  have hcard : n * (n + 1) ^ card (Fin s → σ ⊕ Fin r) ≤ N := by
    rw [show card (Fin s → σ ⊕ Fin r) = (card σ + r) ^ s by simp [Fintype.card_sum]]
    calc n * (n + 1) ^ ((card σ + r) ^ s) ≤ (n + 1) * (n + 1) ^ ((card σ + r) ^ s) :=
          Nat.mul_le_mul_right _ (by omega)
      _ = (n + 1) ^ ((card σ + r) ^ s + 1) := by ring
      _ ≤ N := hN
  refine ⟨(h_step_31253 φ₀).1, fun I v aux_sym_2099 aux_sym_6589 l => ⟨fun w hw => ?_, fun w hw => ?_⟩⟩
  · obtain ⟨u, hu, h_step_568⟩ := (h_step_31253 φ₀).2 I v aux_sym_2099 aux_sym_6589 l
    have hg : ∀ I', w (𝒮.aux_sym_14 (algebraMap ℚ F ∘ c) t ϑ I' / 𝒮.aux_sym_14 (algebraMap ℚ F ∘ c) t ϑ I) ≤ 1 :=
      fun I' => by rw [map_div₀]; exact div_le_one_of_le₀ (hw I') (apply_nonneg w _)
    exact aux_sym_810 w φ₀ _ hg (q i I l) (fun k α => (hq I l k α).1) hω.1 _ u hu h_step_568
  · obtain ⟨u, hu, h_step_568⟩ := (h_step_31253 w.embedding).2 I v aux_sym_2099 aux_sym_6589 l
    have hg : ∀ I', ‖w.embedding (𝒮.aux_sym_14 (algebraMap ℚ F ∘ c) t ϑ I' /
        𝒮.aux_sym_14 (algebraMap ℚ F ∘ c) t ϑ I)‖ ≤ 1 := fun I' => by
      rw [InfinitePlace.norm_embedding_eq, map_div₀]; exact div_le_one_of_le₀ (hw I') (apply_nonneg w _)
    rw [← InfinitePlace.norm_embedding_eq, hu]
    exact alg_hom_complex_le_of_finrank_lem hb hd hD h_step_46571 hω.2 u fun τ => norm_le_lem_119 (τ : E →+* ℂ) (q i I l) (fun k => hW.1 i I l k)
      (fun k α => (hq I l k α).2 τ) hD hcard _ hg _ (h_step_568 τ)

end aux_sym_5167.V.AuxNs1303
