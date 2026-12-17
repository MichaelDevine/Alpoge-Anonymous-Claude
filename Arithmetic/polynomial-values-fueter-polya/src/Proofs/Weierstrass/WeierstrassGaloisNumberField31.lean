module
public import Proofs.NumberField.NumberFieldValuationMatrix4
public import Proofs.NumberField.NumberFieldMvpolyPoly74
import Proofs.Weierstrass.WeierstrassNumberFieldMatrixNeZero9
import Proofs.NumberField.NumberFieldPlaceMatrixEq15
import Proofs.Weierstrass.WeierstrassNumberFieldMatrix7
import Proofs.Matrix.MatrixComplexFilterEqZero
import Mathlib.NumberTheory.RamificationInertia.Valuation
import Mathlib.RingTheory.Valuation.Integral

@[expose] public section

namespace AuxNs3019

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

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]

private lemma alg_hom_eq_lem_415 {w : HeightOneSpectrum (𝓞 L)} {v : HeightOneSpectrum (𝓞 F)}
    (hwv : algHomComapDef_4 w v) (x : F) :
    w.valuation L (algebraMap F L x) = v.valuation F x ^ v.asIdeal.ramificationIdx' w.asIdeal := by
  have : w.asIdeal.LiesOver v.asIdeal := ⟨hwv.symm⟩
  exact (HeightOneSpectrum.valuation_liesOver L v w x).symm

private lemma aux_iff_lem_1210 {v : HeightOneSpectrum (𝓞 F)} (x : F) :
    0 ≤ aux_sym_7900 v x ↔ v.valuation F x ≤ 1 := by
  unfold aux_sym_7900
  by_cases hx : v.valuation F x = 0
  · simp [hx]
  · rw [neg_nonneg, WithZero.log_le_iff_le_exp hx, WithZero.exp_zero]

private lemma aux_sym_5099 {v : HeightOneSpectrum (𝓞 F)} (n : ℕ) :
    v.valuation F (n : F) ≤ 1 := by
  simpa using v.valuation_le_one (K := F) (n : 𝓞 F)

private lemma aux_eq_lem_14717 {v : HeightOneSpectrum (𝓞 F)} {p : ℕ} (hp : p ≠ 0)
    (h_step_35262 : aux_sym_7900 v (6 * p : F) = 0) : v.valuation F (12 * p : F) = 1 := by
  have aux_sym_10106 : v.valuation F (6 * p : F) = 1 := by
    have aux_sym_8036 : v.valuation F (6 * p : F) ≠ 0 := by
      rw [Valuation.ne_zero_iff]
      exact mul_ne_zero (by norm_num) (Nat.cast_ne_zero.2 hp)
    unfold aux_sym_7900 at h_step_35262
    rw [← WithZero.exp_log aux_sym_8036, neg_eq_zero.1 h_step_35262, WithZero.exp_zero]
  have h2 : v.valuation F (2 : F) ≤ 1 := by exact_mod_cast aux_sym_5099 (v := v) 2
  have h3 : v.valuation F (3 * p : F) ≤ 1 := by
    exact_mod_cast aux_sym_5099 (v := v) (3 * p)
  have h2' : v.valuation F (2 : F) = 1 := by
    refine le_antisymm h2 (not_lt.1 fun hlt => ?_)
    have := mul_lt_one_of_lt_of_le hlt h3
    rw [← map_mul, show (2 : F) * (3 * p) = 6 * p by ring, aux_sym_10106] at this
    exact lt_irrefl _ this
  rw [show (12 * p : F) = 2 * (6 * p) by ring, map_mul, h2', aux_sym_10106, one_mul]

private lemma aux_lt_lem_43 {v : HeightOneSpectrum (𝓞 F)} {x : F} (hx : x ≠ 0)
    (h : v.valuation F x < 1) : 0 < aux_sym_7900 v x := by
  have aux_sym_8036 : v.valuation F x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
  unfold aux_sym_7900
  rw [neg_pos, WithZero.log_lt_iff_lt_exp aux_sym_8036, WithZero.exp_zero]
  exact h

end Helpers

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
  [FiniteDimensional F L] [IsGalois F L]

theorem exists_of_weierstrass_valuation_lem
    (h_step_8035 : matrixZmodDef_19) (h_step_25124 : zmodComplexDef_3) (aux_sym_7253 : zmodDef_293) (h_step_18403 : zmodComplexDef_18)
    (h_step_19722 : mvpolyPolyRingHomDef) (h_step_40867 : complexDef_569) (aux_sym_5952 : auxDef_3268) (h_step_8187 : polyIdealAlgHomDef_3)
    (h_step_22712 : polyIdealAlgHomDef)
    {W : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) {p : ℕ} [Fact p.Prime] (hp : 1000 ≤ p) {ι : L →+* ℂ}
    {ζ : L} (hζ : IsPrimitiveRoot ζ p) (P : aux_decl_720 F L W p ι ζ) {w : HeightOneSpectrum (𝓞 L)}
    {v : HeightOneSpectrum (𝓞 F)} (hwv : algHomComapDef_4 w v) (h_step_35262 : aux_sym_7900 v (6 * p : F) = 0)
    {c : ℕ} (hc : c = 0 ∨ c = 1728) (hjc : v.valuation F (aux_sym_4971 W - c) < 1)
    (K : Subfield ℂ) (hK : ∀ x : L, ι x ∈ K) (v' : Valuation K ℝ≥0)
    (aux_sym_9549 : numberFieldValuationRingHomDef ι w K hK v') (h_step_828 : subfieldZmodComplexDef K p c) :
    ∃ g : SL(2, ℤ), numberFieldValuationRingHomDef_4 ι w p (auxDef_13531 c) P.τ (complexDef_102 c) g K v' := by
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have h_step_49293 : aux_sym_10519 (complexDef_102 c) = c := by
    rcases hc with rfl | rfl
    · have e : complexDef_102 0 = UpperHalfPlane.ρ := UpperHalfPlane.ext (Complex.ext
        (by simp [complexDef_102, UpperHalfPlane.ρ]) (by simp [complexDef_102, UpperHalfPlane.ρ]))
      rw [e, aux_eq_zero_lem_29, Nat.cast_zero]
    · have e : complexDef_102 1728 = UpperHalfPlane.I := by simp [complexDef_102]
      rw [e, aux_eq_lem_5386, Nat.cast_ofNat]
  obtain ⟨Λ, hΛ, hτ, -⟩ := P.lattice
  have h_step_49070 : (W.map (ι.comp (algebraMap F L))).Δ ≠ 0 := by
    rw [WeierstrassCurve.map_Δ]
    exact (map_ne_zero _).2 hΔ
  have h_step_34390 : aux_sym_10519 P.τ = ι (algebraMap F L (aux_sym_4971 W)) := by
    rw [eq_of_weierstrass_complex_lem_7 aux_sym_5952 _ h_step_49070 Λ hΛ P.τ hτ]
    simp [aux_sym_4971, WeierstrassCurve.map_c₄, WeierstrassCurve.map_Δ]
  set k := auxDef_13531 c with hk
  set τ₀ := complexDef_102 c with h_step_13602
  set m : ℕ := aux_sym_3180 k p with hm
  have hm0 : (m : ℂ) ≠ 0 := by simp [m, aux_sym_3180, hp0]
  have h_step_14786 : ∀ x : L, w.valuation L x ≤ 1 → v' ⟨ι x, hK x⟩ ≤ 1 := by
    intro x hx
    by_cases h0 : x = 0
    · have e : (⟨ι x, hK x⟩ : K) = 0 := Subtype.ext (by simp [h0])
      rw [e, map_zero]
      exact zero_le_one
    · rw [aux_sym_9549 x h0]
      exact zpow_le_one_of_nonpos₀ one_le_two (neg_nonpos.2 ((aux_iff_lem_1210 x).2 hx))
  have h_step_50450 : v' (m : K) = 1 := by
    have h_step_49257 : w.valuation L (m : L) = 1 := by
      have h : (m : L) = algebraMap F L ((12 * p : F) ^ (k.val + 1)) := by
        simp only [m, aux_sym_3180, map_pow, map_mul, map_natCast, map_ofNat, Nat.cast_pow,
          Nat.cast_mul, Nat.cast_ofNat]
      rw [h, alg_hom_eq_lem_415 hwv, map_pow, aux_eq_lem_14717 hp0 h_step_35262, one_pow, one_pow]
    have e : (m : K) = ⟨ι (m : L), hK _⟩ := Subtype.ext (by simp)
    have h_step_55389 : (m : L) ≠ 0 := by
      intro h
      rw [h, map_zero] at h_step_49257
      exact zero_ne_one h_step_49257
    rw [e, aux_sym_9549 _ h_step_55389]
    simp [aux_sym_7900, h_step_49257]
  let := matrixZmodDef_27 p
  set Ξ : (Fin 2 → ZMod p) → ℍ → ℂ :=
    fun b τ => if b = 0 then 0 else (m : ℂ) * zmodComplexDef_17 k p b τ with h_step_53136
  have aux_sym_4200 : ∀ b, ∃ β : ℕ → ℂ, (∀ n, β n ∈ aux_sym_540 p) ∧ AuxNs6518 p p (Ξ b) β := by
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
  set R₀ : Subring ℂ := ((w.valuation L).integer).map ι with hR₀
  have h_step_10155 : aux_sym_540 p ≤ R₀ := by
    rw [aux_sym_540, Subring.closure_le, Set.singleton_subset_iff]
    have hprim : IsPrimitiveRoot (ι ζ) p := hζ.map_of_injective ι.injective
    have aux_sym_5406 : ((ZMod.stdAddChar (1 : ZMod p) : ℂ)) ^ p = 1 := by
      rw [← AddChar.map_nsmul_eq_pow]
      simp
    obtain ⟨i, -, hi⟩ := hprim.eq_pow_of_pow_eq_one aux_sym_5406
    refine ⟨ζ ^ i, ?_, by rw [map_pow, hi]⟩
    have h_step_8929 : (w.valuation L).Integers (w.valuation L).integer := Valuation.integer.integers _
    have h_step_27910 : IsIntegral (w.valuation L).integer ζ := ⟨Polynomial.X ^ p - Polynomial.C 1,
      Polynomial.monic_X_pow_sub_C 1 hp0, by simp [hζ.pow_eq_one]⟩
    exact Subring.pow_mem _ (h_step_8929.mem_of_integral h_step_27910) i
  have hRK : ∀ z ∈ R₀, ∃ h : z ∈ K, v' ⟨z, h⟩ ≤ 1 := by
    rintro z ⟨x, hx, rfl⟩
    exact ⟨hK x, h_step_14786 x hx⟩
  let φK : aux_sym_540 p →+* K :=
    (aux_sym_540 p).subtype.codRestrict K fun a => (hRK _ (h_step_10155 a.2)).1
  have h_step_15997 : ∀ a, v' (φK a) ≤ 1 := fun a => (hRK _ (h_step_10155 a.2)).2
  have h_step_43184 : K.subtype.comp φK = (aux_sym_540 p).subtype := RingHom.ext fun _ => rfl
  let j₁ : K := ⟨ι (algebraMap F L (aux_sym_4971 W)), hK _⟩
  let j₀ : K := ⟨ι (c : L), hK _⟩
  have h_step_9721 : v.valuation F (aux_sym_4971 W) ≤ 1 := by
    have e : aux_sym_4971 W = (aux_sym_4971 W - c) + c := by ring
    rw [e]
    exact le_trans (Valuation.map_add _ _ _) (max_le hjc.le (aux_sym_5099 c))
  have hj₁ : v' j₁ ≤ 1 := h_step_14786 _ (by rw [alg_hom_eq_lem_415 hwv]; exact pow_le_one' h_step_9721 _)
  have aux_sym_1391 : v' j₀ ≤ 1 := h_step_14786 _ (by
    have h := aux_sym_5099 (v := v) c
    have e : ((c : ℕ) : L) = algebraMap F L (c : F) := by simp
    rw [e, alg_hom_eq_lem_415 hwv]
    exact pow_le_one' h _)
  have h_step_4516 : v' (j₁ - j₀) < 1 := by
    have e : j₁ - j₀ = ⟨ι (algebraMap F L (aux_sym_4971 W - c)), hK _⟩ := Subtype.ext (by simp [j₁, j₀])
    rw [e]
    by_cases hz : aux_sym_4971 W - (c : F) = 0
    · have e0 : (⟨ι (algebraMap F L (aux_sym_4971 W - c)), hK _⟩ : K) = 0 := Subtype.ext (by simp [hz])
      rw [e0, map_zero]
      exact zero_lt_one
    · rw [aux_sym_9549 _ ((map_ne_zero _).2 hz)]
      refine zpow_lt_one_of_neg₀ one_lt_two (neg_neg_of_pos ?_)
      rw [alg_hom_eq_lem_345 hwv]
      have he : 0 < auxDef_3039 (F := F) w := by
        unfold auxDef_3039
        exact Ideal.ramificationIdx_pos _ _
      exact mul_pos (by exact_mod_cast he) (aux_lt_lem_43 hz hjc)
  have h_step_54603 : ∀ b, Ξ b P.τ ∈ K := by
    intro b
    by_cases hb : b = 0
    · simp only [Ξ, hb, ↓reduceIte]
      exact K.zero_mem
    · have e : Ξ b P.τ = ι ((m : L) * weierstrassAlgHomZmodDef_6 P.e k b) := by
        simp [Ξ, hb, eq_of_weierstrass_ring_hom_lem_19 hΔ P k hb]
      rw [e]
      exact hK _
  have h_step_27533 : ∀ b, Ξ b τ₀ ∈ K := by
    intro b
    by_cases hb : b = 0
    · simp only [Ξ, hb, ↓reduceIte]
      exact K.zero_mem
    · simp only [Ξ, hb, ↓reduceIte]
      have h := (h_step_828 1 k b b).1
      rw [one_smul] at h
      exact K.mul_mem (natCast_mem K m) h
  let y₁ : (Fin 2 → ZMod p) → K := fun b => ⟨Ξ b P.τ, h_step_54603 b⟩
  let y₀ : (Fin 2 → ZMod p) → K := fun b => ⟨Ξ b τ₀, h_step_27533 b⟩
  have h₁ : mvpolyFinsetOptionDef_5 E y₁ = MvPolynomial.map (Polynomial.eval₂RingHom φK j₁) H :=
    mvpoly_poly_eq_of_finset_lem K.subtype Subtype.val_injective φK j₁ H (by
      rw [h_step_43184, show K.subtype j₁ = aux_sym_10519 P.τ from h_step_34390.symm]
      exact h_step_47210 P.τ)
  have h₀ : mvpolyFinsetOptionDef_5 E y₀ = MvPolynomial.map (Polynomial.eval₂RingHom φK j₀) H :=
    mvpoly_poly_eq_of_finset_lem K.subtype Subtype.val_injective φK j₀ H (by
      rw [h_step_43184, show K.subtype j₀ = aux_sym_10519 τ₀ by simp [j₀, h_step_49293]]
      exact h_step_47210 τ₀)
  obtain ⟨e, heE, he⟩ := le_of_valuation_mvpoly_lem_6 v' φK h_step_15997 aux_sym_4735 H hj₁ aux_sym_1391 h_step_4516 h₁ h₀
  obtain ⟨g, hg⟩ := h_step_6029 e heE
  refine ⟨g⁻¹, fun a ha => ?_⟩
  have hga : e a ≠ 0 := by
    rw [← hg a]
    exact matrix_ne_zero_lem_7 g ha
  have h_step_25479 : zmodComplexDef_17 k p a (g⁻¹ • τ₀) = zmodComplexDef_17 k p (e a) τ₀ := by
    rw [← hg a]
    have h := h_step_8035 k p g⁻¹ (g • a) τ₀
    rwa [show ((g⁻¹).1.map ((↑) : ℤ → ZMod p)).mulVec (g • a) = a from inv_smul_smul g a] at h
  have h_step_46510 : zmodComplexDef_17 k p a P.τ ∈ K := by
    rw [← eq_of_weierstrass_ring_hom_lem_19 hΔ P k ha]
    exact hK _
  have h_step_25855 : zmodComplexDef_17 k p a (g⁻¹ • τ₀) ∈ K := (h_step_828 g⁻¹ k a a).1
  have h_step_7683 : ∀ z : K, v' ((m : K)⁻¹ * z) = v' z := fun z => by
    rw [map_mul, map_inv₀, h_step_50450, inv_one, one_mul]
  have e₁ : (⟨_, h_step_46510⟩ : K) = (m : K)⁻¹ * y₁ a :=
    Subtype.ext (by simp [y₁, Ξ, ha, hm0])
  have e₂ : (⟨_, h_step_25855⟩ : K) = (m : K)⁻¹ * y₀ (e a) :=
    Subtype.ext (by
      change zmodComplexDef_17 k p a (g⁻¹ • τ₀) = _
      rw [h_step_25479]
      simp [y₀, Ξ, hga, hm0])
  refine ⟨h_step_46510, h_step_25855, ?_, ?_⟩
  · rw [e₂, h_step_7683]
    exact (he a).1
  · rw [e₁, e₂, ← mul_sub, h_step_7683]
    exact (he a).2

end AuxNs3019
