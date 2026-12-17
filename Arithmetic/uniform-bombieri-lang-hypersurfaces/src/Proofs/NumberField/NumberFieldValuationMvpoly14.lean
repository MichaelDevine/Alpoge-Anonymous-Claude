module
public import Proofs.NumberField.NumberFieldValuationMatrix4
public import Proofs.NumberField.NumberFieldMvpolyPoly74
import Mathlib.RingTheory.Valuation.Integral

@[expose] public section

namespace AuxNs3019.AuxNs273

open aux_sym_4157 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical NNReal

section Linear

variable {ι : Type} [Fintype ι]

private noncomputable def mvpolyFinsetOptionDef_5 {R : Type} [CommRing R] (E : Finset (Equiv.Perm ι))
    (y : ι → R) : MvPolynomial (Option ι) R :=
  ∏ e ∈ E, (MvPolynomial.X none - ∑ a, MvPolynomial.X (some a) * MvPolynomial.C (y (e a)))

private lemma mvpoly_eq_of_ring_hom_finset_lem_3 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (E : Finset (Equiv.Perm ι)) (y : ι → R) :
    MvPolynomial.map f (mvpolyFinsetOptionDef_5 E y) = mvpolyFinsetOptionDef_5 E (f ∘ y) := by
  simp [mvpolyFinsetOptionDef_5, map_prod, map_sub, map_sum, map_mul]

private lemma mvpoly_poly_eq_of_finset_lem {K S A : Type} [CommRing K] [CommRing S] [CommRing A]
    (f : K →+* S) (hf : Function.Injective f) (φ : A →+* K) (j : K) {E : Finset (Equiv.Perm ι)}
    (H : MvPolynomial (Option ι) (Polynomial A)) {y : ι → K}
    (h : mvpolyFinsetOptionDef_5 E (f ∘ y) = MvPolynomial.map (Polynomial.eval₂RingHom (f.comp φ) (f j)) H) :
    mvpolyFinsetOptionDef_5 E y = MvPolynomial.map (Polynomial.eval₂RingHom φ j) H := by
  apply MvPolynomial.map_injective f hf
  have e : f.comp (Polynomial.eval₂RingHom φ j) = Polynomial.eval₂RingHom (f.comp φ) (f j) :=
    Polynomial.ringHom_ext (fun c => by simp) (by simp)
  rw [mvpoly_eq_of_ring_hom_finset_lem_3, MvPolynomial.map_map, e, h]

private lemma of_mvpoly_poly_lem_88 {R K A : Type} [CommRing R] [Field K] [Algebra R K]
    [CommRing A] (hR : Function.Injective (algebraMap R K)) (φ : A →+* R) (j : R)
    {E : Finset (Equiv.Perm ι)} (hE : 1 ∈ E) (H : MvPolynomial (Option ι) (Polynomial A))
    {y : ι → K}
    (h : mvpolyFinsetOptionDef_5 E y = MvPolynomial.map ((algebraMap R K).comp (Polynomial.eval₂RingHom φ j)) H)
    (a : ι) : IsIntegral R (y a) := by
  let aux_sym_533 : Option ι → Polynomial R := fun o => o.elim Polynomial.X fun b => if b = a then 1 else 0
  let aux_sym_8570 : Option ι → Polynomial K := fun o => o.elim Polynomial.X fun b => if b = a then 1 else 0
  let Q : Polynomial R :=
    MvPolynomial.eval₂Hom Polynomial.C aux_sym_533 (MvPolynomial.map (Polynomial.eval₂RingHom φ j) H)
  have key : (Polynomial.mapRingHom (algebraMap R K)).comp (MvPolynomial.eval₂Hom Polynomial.C aux_sym_533) =
      (MvPolynomial.eval₂Hom Polynomial.C aux_sym_8570).comp (MvPolynomial.map (algebraMap R K)) := by
    refine MvPolynomial.ringHom_ext (fun c => by simp) (fun o => ?_)
    cases o with
    | none => simp [aux_sym_533, aux_sym_8570]
    | some b => by_cases hb : b = a <;> simp [aux_sym_533, aux_sym_8570, hb]
  have hQ : Q.map (algebraMap R K) = ∏ e ∈ E, (Polynomial.X - Polynomial.C (y (e a))) := by
    have := congrArg (fun f => f (MvPolynomial.map (Polynomial.eval₂RingHom φ j) H)) key
    simp only [RingHom.comp_apply, Polynomial.coe_mapRingHom] at this
    rw [this, MvPolynomial.map_map, ← h]
    simp [mvpolyFinsetOptionDef_5, map_prod, aux_sym_8570, ite_mul, Finset.sum_ite_eq']
  have h_step_16576 : (Q.map (algebraMap R K)).Monic := by
    rw [hQ]
    exact Polynomial.monic_prod_of_monic _ _ fun e _ => Polynomial.monic_X_sub_C _
  refine ⟨Q, Polynomial.monic_of_injective hR h_step_16576, ?_⟩
  rw [Polynomial.eval₂_eq_eval_map, hQ, Polynomial.eval_prod]
  exact Finset.prod_eq_zero hE (by simp)

end Linear

private def valuationIdealNnrealDef {K : Type} [Field K] (v : Valuation K ℝ≥0) : Ideal v.integer where
  carrier := {x | v (x : K) < 1}
  add_mem' {x y} hx hy := by
    change v ((x : K) + y) < 1
    exact lt_of_le_of_lt (v.map_add _ _) (max_lt hx hy)
  zero_mem' := by simp
  smul_mem' c x hx := by
    change v ((c : K) * x) < 1
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le (show v (c : K) ≤ 1 from c.2)) hx

private lemma of_valuation_nnreal_lem {K : Type} [Field K] (v : Valuation K ℝ≥0) :
    (valuationIdealNnrealDef v).IsPrime where
  ne_top' h := by
    have h1 : (1 : v.integer) ∈ valuationIdealNnrealDef v := h ▸ Submodule.mem_top
    change v ((1 : v.integer) : K) < 1 at h1
    simp at h1
  mem_or_mem' {x y} hxy := by
    by_contra hn
    rcases not_or.1 hn with ⟨hx, hy⟩
    change ¬ v (x : K) < 1 at hx
    change ¬ v (y : K) < 1 at hy
    change v ((x : K) * y) < 1 at hxy
    have hx1 : v (x : K) ≤ 1 := x.2
    have hy1 : v (y : K) ≤ 1 := y.2
    rw [map_mul, le_antisymm hx1 (not_lt.1 hx), le_antisymm hy1 (not_lt.1 hy), one_mul] at hxy
    exact lt_irrefl _ hxy

private lemma le_of_valuation_mvpoly_lem_6 {ι : Type} [Fintype ι] {K A : Type} [Field K]
    [CommRing A] (v : Valuation K ℝ≥0) (φ : A →+* K) (hφ : ∀ c, v (φ c) ≤ 1)
    {E : Finset (Equiv.Perm ι)} (hE : 1 ∈ E) (H : MvPolynomial (Option ι) (Polynomial A))
    {j₁ j₀ : K} (hj₁ : v j₁ ≤ 1) (aux_sym_1391 : v j₀ ≤ 1) (hj : v (j₁ - j₀) < 1) {y₁ y₀ : ι → K}
    (h₁ : mvpolyFinsetOptionDef_5 E y₁ = MvPolynomial.map (Polynomial.eval₂RingHom φ j₁) H)
    (h₀ : mvpolyFinsetOptionDef_5 E y₀ = MvPolynomial.map (Polynomial.eval₂RingHom φ j₀) H) :
    ∃ e ∈ E, ∀ a, v (y₀ (e a)) ≤ 1 ∧ v (y₁ a - y₀ (e a)) < 1 := by
  let O := v.integer
  let h_step_32393 : A →+* O := φ.codRestrict O hφ
  have h_step_40608 : ∀ c, (h_step_32393 c : K) = φ c := fun c => rfl
  have hψ : ∀ (j : K) (hj : v j ≤ 1),
      O.subtype.comp (Polynomial.eval₂RingHom h_step_32393 ⟨j, hj⟩) = Polynomial.eval₂RingHom φ j :=
    fun j hj => Polynomial.ringHom_ext (fun c => by simp [h_step_40608]) (by simp)
  have hint : ∀ (j : K) (hj : v j ≤ 1) (y : ι → K),
      mvpolyFinsetOptionDef_5 E y = MvPolynomial.map (Polynomial.eval₂RingHom φ j) H → ∀ a, v (y a) ≤ 1 := by
    intro j hj y h a
    have hI := of_mvpoly_poly_lem_88 (R := O) Subtype.val_injective h_step_32393 ⟨j, hj⟩ hE H (y := y)
      (by rw [h, show (algebraMap O K).comp (Polynomial.eval₂RingHom h_step_32393 ⟨j, hj⟩) =
        Polynomial.eval₂RingHom φ j from hψ j hj]) a
    exact (Valuation.integer.integers v).mem_of_integral hI
  have hi₁ := hint j₁ hj₁ y₁ h₁
  have hi₀ := hint j₀ aux_sym_1391 y₀ h₀
  let Y₁ : ι → O := fun a => ⟨y₁ a, hi₁ a⟩
  let Y₀ : ι → O := fun a => ⟨y₀ a, hi₀ a⟩
  have hO : ∀ (j : K) (hj : v j ≤ 1) (Y : ι → O),
      mvpolyFinsetOptionDef_5 E (O.subtype ∘ Y) = MvPolynomial.map (Polynomial.eval₂RingHom φ j) H →
        mvpolyFinsetOptionDef_5 E Y = MvPolynomial.map (Polynomial.eval₂RingHom h_step_32393 ⟨j, hj⟩) H :=
    fun j hj Y h => mvpoly_poly_eq_of_finset_lem O.subtype Subtype.val_injective h_step_32393 ⟨j, hj⟩ H (by
      have e : Polynomial.eval₂RingHom (O.subtype.comp h_step_32393) (O.subtype ⟨j, hj⟩) =
          Polynomial.eval₂RingHom φ j :=
        Polynomial.ringHom_ext (fun c => by simp [h_step_40608]) (by simp)
      rw [e]
      exact h)
  have g₁ := hO j₁ hj₁ Y₁ h₁
  have g₀ := hO j₀ aux_sym_1391 Y₀ h₀
  have := of_valuation_nnreal_lem v
  let red := Ideal.Quotient.mk (valuationIdealNnrealDef v)
  have h_step_23599 : red.comp (Polynomial.eval₂RingHom h_step_32393 ⟨j₁, hj₁⟩) =
      red.comp (Polynomial.eval₂RingHom h_step_32393 ⟨j₀, aux_sym_1391⟩) := by
    refine Polynomial.ringHom_ext (fun c => by simp) ?_
    simp only [RingHom.comp_apply, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
    exact Ideal.Quotient.eq.2 hj
  let σ : Option ι → MvPolynomial ι (O ⧸ valuationIdealNnrealDef v) :=
    fun o => o.elim (∑ a, MvPolynomial.X a * MvPolynomial.C (red (Y₁ a))) MvPolynomial.X
  let aux_sym_9184 := MvPolynomial.eval₂Hom (MvPolynomial.C.comp red) σ
  have h_step_54047 : ∀ Y : ι → O, aux_sym_9184 (mvpolyFinsetOptionDef_5 E Y) = ∏ e ∈ E,
      (∑ a, MvPolynomial.X a * MvPolynomial.C (red (Y₁ a)) -
        ∑ a, MvPolynomial.X a * MvPolynomial.C (red (Y (e a)))) := by
    intro Y
    simp [aux_sym_9184, σ, mvpolyFinsetOptionDef_5, map_prod]
  have hz₁ : aux_sym_9184 (mvpolyFinsetOptionDef_5 E Y₁) = 0 := by
    rw [h_step_54047]
    exact Finset.prod_eq_zero hE (by simp)
  have hz₀ : aux_sym_9184 (mvpolyFinsetOptionDef_5 E Y₀) = 0 := by
    rw [← hz₁, g₁, g₀]
    simp only [aux_sym_9184, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_map, RingHom.comp_assoc, h_step_23599]
  rw [h_step_54047, Finset.prod_eq_zero_iff] at hz₀
  obtain ⟨e, he, hz⟩ := hz₀
  refine ⟨e, he, fun a => ⟨hi₀ _, ?_⟩⟩
  have hc := congrArg (MvPolynomial.eval fun b => if b = a then (1 : O ⧸ valuationIdealNnrealDef v) else 0) hz
  simp only [map_sub, map_sum, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C, ite_mul, one_mul,
    zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, map_zero, sub_eq_zero] at hc
  exact Ideal.Quotient.eq.1 hc

section Helpers

@[instance_reducible]
private noncomputable def matrixZmodDef_27 (p : ℕ) : MulAction SL(2, ℤ) (Fin 2 → ZMod p) where
  smul g b := (g.1.map ((↑) : ℤ → ZMod p)).mulVec b
  one_smul b := by
    change ((1 : SL(2, ℤ)).1.map ((↑) : ℤ → ZMod p)).mulVec b = b
    simp
  mul_smul g h b := by
    change ((g * h).1.map ((↑) : ℤ → ZMod p)).mulVec b =
      (g.1.map ((↑) : ℤ → ZMod p)).mulVec ((h.1.map ((↑) : ℤ → ZMod p)).mulVec b)
    rw [Matrix.mulVec_mulVec, Matrix.SpecialLinearGroup.coe_mul]
    exact congrArg (· *ᵥ b) (Matrix.map_mul (f := Int.castRingHom (ZMod p)))

private lemma matrix_ne_zero_lem_7 {p : ℕ} (g : SL(2, ℤ)) {b : Fin 2 → ZMod p} (hb : b ≠ 0) :
    (g.1.map ((↑) : ℤ → ZMod p)).mulVec b ≠ 0 := by
  intro h
  have aux_sym_6395 : (g.1.map ((↑) : ℤ → ZMod p)).det = 1 := by
    rw [show g.1.map ((↑) : ℤ → ZMod p) = (Int.castRingHom (ZMod p)).mapMatrix g.1 from rfl,
      ← RingHom.map_det, Matrix.SpecialLinearGroup.det_coe, map_one]
  apply hb
  have := congrArg (Matrix.mulVec (g.1.map ((↑) : ℤ → ZMod p)).adjugate) h
  rwa [Matrix.mulVec_mulVec, Matrix.adjugate_mul, aux_sym_6395, one_smul, Matrix.one_mulVec,
    Matrix.mulVec_zero] at this

end Helpers

theorem zmod_ne_zero_of_valuation_subfield_lem (h_step_8035 : matrixZmodDef_19) (h_step_25124 : zmodComplexDef_3) (h_step_19722 : mvpolyPolyRingHomDef) {p : ℕ}
    [Fact p.Prime] (k : Fin 3) {τ τ₀ : ℍ} (K : Subfield ℂ) (v' : Valuation K ℝ≥0)
    (hcyc : ∀ z ∈ aux_sym_540 p, ∃ h : z ∈ K, v' ⟨z, h⟩ ≤ 1)
    (hm : v' (aux_sym_3180 k p : K) = 1) (h₁ : ∀ b, zmodComplexDef_17 k p b τ ∈ K)
    (h₀ : ∀ (g : SL(2, ℤ)) b, zmodComplexDef_17 k p b (g • τ₀) ∈ K) (hj₁ : aux_sym_10519 τ ∈ K) (aux_sym_1391 : aux_sym_10519 τ₀ ∈ K)
    (hv₁ : v' ⟨_, hj₁⟩ ≤ 1) (hv₀ : v' ⟨_, aux_sym_1391⟩ ≤ 1) (hd : v' (⟨_, hj₁⟩ - ⟨_, aux_sym_1391⟩) < 1) :
    ∃ g : SL(2, ℤ), ∀ a : Fin 2 → ZMod p, a ≠ 0 →
      v' ⟨_, h₀ g a⟩ ≤ 1 ∧ v' (⟨_, h₁ a⟩ - ⟨_, h₀ g a⟩) < 1 := by
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  set m : ℕ := aux_sym_3180 k p with hm'
  have hm0 : (m : ℂ) ≠ 0 := by simp [m, aux_sym_3180, hp0]
  let := matrixZmodDef_27 p
  set Ξ : (Fin 2 → ZMod p) → ℍ → ℂ :=
    fun b τ => if b = 0 then 0 else (m : ℂ) * zmodComplexDef_17 k p b τ with h_step_53136
  have aux_sym_4200 : ∀ b, ∃ β : ℕ → ℂ, (∀ n, β n ∈ aux_sym_540 p) ∧ AuxNs6266 p p (Ξ b) β := by
    intro b
    by_cases hb : b = 0
    · have h0 : Ξ b = fun _ => 0 := funext fun τ => by simp [Ξ, hb]
      refine ⟨0, fun _ => zero_mem _, ?_⟩
      rw [h0]
      exact ⟨mdifferentiable_const, fun τ => by simp [hasSum_zero]⟩
    · obtain ⟨β, hβ, hE⟩ := h_step_25124 k p b hb
      have h1 : Ξ b = fun τ => (m : ℂ) * zmodComplexDef_17 k p b τ := funext fun τ => by simp [Ξ, hb]
      exact ⟨β, hβ, h1 ▸ hE⟩
  have hinv : ∀ (g : SL(2, ℤ)) b τ, Ξ (g • b) (g • τ) = Ξ b τ := by
    intro g b τ
    change Ξ ((g.1.map ((↑) : ℤ → ZMod p)).mulVec b) (g • τ) = Ξ b τ
    by_cases hb : b = 0
    · simp [Ξ, hb]
    · simp only [Ξ, hb, matrix_ne_zero_lem_7 g hb, ↓reduceIte]
      rw [h_step_8035 k p g b τ]
  obtain ⟨H, hH⟩ := h_step_19722 (aux_sym_540 p) (Fin 2 → ZMod p) p p Ξ
    (Fact.out : p.Prime).pos aux_sym_4200 hinv
  obtain ⟨E, h_step_6029, aux_sym_4735, h_step_47210⟩ : ∃ E : Finset (Equiv.Perm (Fin 2 → ZMod p)),
      (∀ e ∈ E, ∃ g : SL(2, ℤ), ∀ b, g • b = e b) ∧ 1 ∈ E ∧ ∀ τ : ℍ,
        mvpolyFinsetOptionDef_5 E (fun b => Ξ b τ) =
          MvPolynomial.map (Polynomial.eval₂RingHom (aux_sym_540 p).subtype (aux_sym_10519 τ)) H := by
    refine ⟨_, ?_, ?_, hH⟩
    · intro e he
      exact (Finset.mem_filter.1 he).2
    · exact Finset.mem_filter.2 ⟨by convert Finset.mem_univ _, 1, fun b => one_smul _ b⟩
  let φK : aux_sym_540 p →+* K :=
    (aux_sym_540 p).subtype.codRestrict K fun a => (hcyc _ a.2).1
  have h_step_15997 : ∀ a, v' (φK a) ≤ 1 := fun a => (hcyc _ a.2).2
  have h_step_43184 : K.subtype.comp φK = (aux_sym_540 p).subtype := RingHom.ext fun _ => rfl
  have h_step_54603 : ∀ b, Ξ b τ ∈ K := by
    intro b
    by_cases hb : b = 0
    · simp only [Ξ, hb, ↓reduceIte]
      exact K.zero_mem
    · simp only [Ξ, hb, ↓reduceIte]
      exact K.mul_mem (natCast_mem K m) (h₁ b)
  have h_step_27533 : ∀ b, Ξ b τ₀ ∈ K := by
    intro b
    by_cases hb : b = 0
    · simp only [Ξ, hb, ↓reduceIte]
      exact K.zero_mem
    · simp only [Ξ, hb, ↓reduceIte]
      have h := h₀ 1 b
      rw [one_smul] at h
      exact K.mul_mem (natCast_mem K m) h
  let y₁ : (Fin 2 → ZMod p) → K := fun b => ⟨Ξ b τ, h_step_54603 b⟩
  let y₀ : (Fin 2 → ZMod p) → K := fun b => ⟨Ξ b τ₀, h_step_27533 b⟩
  have e₁ : mvpolyFinsetOptionDef_5 E y₁ = MvPolynomial.map (Polynomial.eval₂RingHom φK ⟨_, hj₁⟩) H :=
    mvpoly_poly_eq_of_finset_lem K.subtype Subtype.val_injective φK _ H (by
      rw [h_step_43184]
      exact h_step_47210 τ)
  have e₀ : mvpolyFinsetOptionDef_5 E y₀ = MvPolynomial.map (Polynomial.eval₂RingHom φK ⟨_, aux_sym_1391⟩) H :=
    mvpoly_poly_eq_of_finset_lem K.subtype Subtype.val_injective φK _ H (by
      rw [h_step_43184]
      exact h_step_47210 τ₀)
  obtain ⟨e, heE, he⟩ := le_of_valuation_mvpoly_lem_6 v' φK h_step_15997 aux_sym_4735 H hv₁ hv₀ hd e₁ e₀
  obtain ⟨g, hg⟩ := h_step_6029 e heE
  refine ⟨g⁻¹, fun a ha => ?_⟩
  have hga : e a ≠ 0 := by
    rw [← hg a]
    exact matrix_ne_zero_lem_7 g ha
  have h_step_25479 : zmodComplexDef_17 k p a (g⁻¹ • τ₀) = zmodComplexDef_17 k p (e a) τ₀ := by
    rw [← hg a]
    have h := h_step_8035 k p g⁻¹ (g • a) τ₀
    rwa [show ((g⁻¹).1.map ((↑) : ℤ → ZMod p)).mulVec (g • a) = a from inv_smul_smul g a] at h
  have h_step_7683 : ∀ z : K, v' ((m : K)⁻¹ * z) = v' z := fun z => by
    rw [map_mul, map_inv₀, hm, inv_one, one_mul]
  have f₁ : (⟨_, h₁ a⟩ : K) = (m : K)⁻¹ * y₁ a :=
    Subtype.ext (by simp [y₁, Ξ, ha, hm0])
  have f₂ : (⟨_, h₀ g⁻¹ a⟩ : K) = (m : K)⁻¹ * y₀ (e a) :=
    Subtype.ext (by
      change zmodComplexDef_17 k p a (g⁻¹ • τ₀) = _
      rw [h_step_25479]
      simp [y₀, Ξ, hga, hm0])
  refine ⟨?_, ?_⟩
  · rw [f₂, h_step_7683]
    exact (he a).1
  · rw [f₁, f₂, ← mul_sub, h_step_7683]
    exact (he a).2

end AuxNs3019.AuxNs273
