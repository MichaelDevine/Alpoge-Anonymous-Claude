import Proofs.MvPolynomial.MvpolyPolyPowerSeries21
import Proofs.Ideal.IdealRingHomPrimeMem
import Proofs.Derivation.DerivationMatrixDetDefs2
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_5162
open Matrix aux_sym_6671.aux_sym_4504 aux_sym_6671.aux_sym_4504.aux_sym_6424 PowerSeries

namespace aux_sym_8100
variable {n l : ℕ} {H : aux_sym_7836.AuxNs4060 n l} {μ : Fin l → ℤ} {Λ : aux_sym_5566.AuxStruct24 l} {A : Type} [CommRing A] {Z : aux_sym_3583 n A}
theorem aux_sym_2931 (G : AuxStruct77 H μ A) (t : ad H.L A Z ^ 3 = 0) : ex H (-Z) * ex H Z = 1 := by
  rw [pow_three] at t
  simp only [ex, L.aux_eq_lem_14178, sq, mul_add, add_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc, mul_assoc, neg_mul, mul_neg,
    neg_neg, t, mul_zero, smul_zero, neg_zero, add_zero]
  linear_combination (norm := module) G.aux_sym_105 • (ad H.L A Z * ad H.L A Z)
theorem aux_lem_11257 (G : AuxStruct77 H μ A) (t : ad H.L A Z ^ 3 = 0) (z : aux_sym_8288 H Λ Z) : auxDef_3608 H Λ (ex H Z) := by
  have s : aux_sym_5458 H Λ (ad H.L A Z) := z.ad
  refine ⟨⟨(isUnit_iff_isUnit_det _).2 (isUnit_det_of_left_inverse (aux_sym_2931 G t)), fun x => ?_⟩,
    ((aux_lem_25459 (H := H) (S := Λ) Λ.zero_mem _).add s).add (aux_sym_5458.smul (sq (ad H.L A Z) ▸ s.mul s fun _ s _ t => Λ.add_mem s t) _)⟩
  rw [pow_three] at t
  have e := congrArg (fun M => ad H.L A (M *ᵥ x)) t
  simp only [← mulVec_mulVec, L.aux_eq_lem_5927, zero_mulVec, L.aux_eq_zero_lem_1359] at e
  simp only [ex, sq, add_mulVec, smul_mulVec, one_mulVec, ← mulVec_mulVec, L.aux_sym_5935, L.aux_sym_8511, L.aux_eq_lem_5927]
  generalize ad H.L A Z = a at *
  generalize ad H.L A x = b at *
  have t' : ∀ X, a * (a * (a * X)) = 0 := fun X => by rw [← mul_assoc a a X, ← mul_assoc, t, zero_mul]
  simp only [mul_sub, sub_mul, mul_assoc, t, t', mul_zero] at e
  have e1 : a * (b * (a * a)) = a * (a * (b * a)) := aux_eq_lem_12856 G.aux_sym_843.isRegular (by linear_combination (norm := module) (2 : A) • e)
  simp only [mul_sub, sub_mul, mul_add, add_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc, mul_assoc, t, t', e1,
    mul_zero, smul_zero, smul_sub, smul_add]
  linear_combination (norm := module) G.aux_sym_105 • (a * (b * a) - b * (a * a))
end aux_sym_8100

theorem aux_sym_8100.aux_sym_5077 {n l : ℕ} {H : aux_sym_7836.AuxNs4060 n l} {μ : Fin l → ℤ} {A B : Type} [CommRing A] [CommRing B] (G : AuxStruct77 H μ A) (τ : A →+* B) (Z : aux_sym_3583 n A) :
    (ex H Z).map τ = ex H (τ ∘ Z) := by
  have i : τ (Ring.inverse 2) = Ring.inverse 2 := left_inv_eq_right_inv (a := 2)
    (by rw [← map_ofNat τ 2, ← map_mul, G.aux_sym_105, map_one]) ((mul_comm _ _).trans (G.map τ).aux_sym_105)
  rw [ex, ex, aux_eq_lem_10227, ← i]
  ext
  simp [sq, mul_apply, one_apply, apply_ite τ]

theorem aux_sym_8100.aux_sym_9322 {A B : Type} [CommRing A] [CommRing B] [Algebra A B] (δ : Derivation A B B) (p : ℕ) :
    ∃ d : aux_sym_10287 B, (d : B → B) = δ ∧ d p = 0 := ⟨δ.restrictScalars ℤ, rfl, δ.map_natCast p⟩

theorem aux_sym_8100.power_series_ideal_eq_zero_of_prime_lem (s : AuxStruct242) {p m : ℕ} {A R : Type} [CommRing A] [IsAddTorsionFree A] [CommRing R] (hp : p.Prime) (aux_sym_838 : 3 < p) (pd : AuxNs4262 p A)
    (g : ∀ (A : Type) [CommRing A] (I : Ideal A), IsAdicComplete I A → (p : A) ∈ I → AuxStruct77 s.H s.μ A) (a : AuxStruct76 s.s.N m R) (x : R →+* A)
    (Z : aux_sym_3583 s.s.N A) (ok : a.AuxNs149 p s.H s.μ ⊤) (t : ad s.H.L _ Z ^ 3 = 0) : ∃ ψ : R →+* A⟦X⟧, constantCoeff.comp ψ = x ∧
    (∀ c, (∀ i, a.d i c = 0) → ψ c = C (x c)) ∧ aux_sym_9970 s a.t a.A ψ ((p : A) • Z) ∧ ∀ ev : A⟦X⟧ →ₐ[A] A,
      ∃ Y, aux_sym_6522 s.H a (Ideal.span {(p : A)}) x (ev.toRingHom.comp ψ) Y ∧ AuxNs6441 s.H s.μ (Y * ex s.H ((ev X * p) • Z)) := by
  have pd' : AuxNs4262 p (PowerSeries A) := aux_sym_5200.aux_sym_287 pd
  have P := aux_sym_6522.of_prime_lem_49 hp (by omega) pd
  have P' := aux_sym_6522.of_prime_lem_49 hp (by omega) pd'
  have G := g _ _ pd.2 (Ideal.mem_span_singleton_self _)
  have G' := g _ _ pd'.2 (Ideal.mem_span_singleton_self _)
  have := pd'.2
  have o := aux_sym_6522.aux_sym_3139 ok
  obtain ⟨ε, hε⟩ := ok.aux_sym_1211
  have t' : ∀ u : PowerSeries A, ad s.H.L _ (u • (C ∘ Z)) ^ 3 = 0 := fun u => by
    rw [L.aux_sym_8511, smul_pow, aux_eq_lem_10227, ← RingHom.mapMatrix_apply, ← map_pow, t, map_zero, smul_zero]
  have aux_sym_9616 := aux_sym_8100.aux_sym_2931 G' (t' ((p : A⟦X⟧) * X))
  rw [← neg_smul] at aux_sym_9616
  obtain ⟨Z', ⟨aux_sym_7014, aux_sym_619⟩, -⟩ := G'.exists_of_ideal_lem P'.2.1 (IsAdicComplete.le_jacobson_bot _ P'.2.2.2.2.1) (aux_sym_8100.aux_lem_11257 (Λ := ⊤) G' (t' (-((p : A⟦X⟧) * X))) fun _ _ => trivial)
    (aux_sym_6522.low fun i j => by
      rw [ex, add_assoc, add_sub_cancel_left, L.aux_sym_8511, smul_pow, ← mul_neg, sq]
      exact dvd_add ((dvd_mul_right _ _).mul_right _) ((((dvd_mul_right _ _).mul_right _).mul_right _).mul_left _))
  obtain ⟨ψ, ⟨aux_sym_5355, Y, aux_sym_2778, y2⟩, -⟩ := o.aux_lem_18544 hp P' G' ε hε (C.comp x) Z' aux_sym_7014
  have h_step_28263 : AuxNs6441 s.H s.μ (Y * ex s.H (((p : A⟦X⟧) * X) • (C ∘ Z))) := of_det_lem_7 aux_sym_619 (by
    rw [det_mul]
    exact ((isUnit_det_of_right_inverse aux_sym_9616).mul (isUnit_det_of_left_inverse (G'.aux_eq_lem_14751 (Λ := ⊤)
      (aux_sym_8288.smul (S := {v | v ⬝ᵥ s.μ = -1 ∧ v ∈ (⊤ : aux_sym_5566.AuxStruct24 _)}) aux_sym_7014 _)))).isRegular) (by
      rwa [mul_assoc, ← mul_assoc (ex _ _), mul_eq_one_comm.1 aux_sym_9616, one_mul])
  have aux_sym_10091 : ∀ f : PowerSeries A →+* A, (∀ u, f (C u) = u) → aux_sym_6522 s.H a (Ideal.span {(p : A)}) x (f.comp ψ) (Y.map f) ∧
      AuxNs6441 s.H s.μ (Y.map f * ex s.H ((f X * p) • Z)) := fun f h => by
    have b := aux_sym_6522.of_ideal_ring_hom_lem_14 f (aux_sym_6522.aux_le_lem f) aux_sym_2778
    have d := aux_decl_667 h_step_28263 f
    rw [show f.comp (C.comp x) = x from RingHom.ext fun r => h _] at b
    rw [Matrix.map_mul, aux_sym_8100.aux_sym_5077 G', show f ∘ _ = (f X * p) • Z from funext fun i => by simp [h, mul_comm]] at d
    exact ⟨b, d⟩
  have m0 : AuxNs462 (Ideal.span {(p : A)}) x x := fun _ => by rw [sub_self]; exact zero_mem _
  obtain ⟨Y₀, t0, u0⟩ := o.aux_exists_lem_380 hp P m0
  obtain rfl : Y₀ = 1 := (o.aux_lem_20795 hp P m0 t0).1.1.1.mul_left_cancel ((u0 _ (o.aux_lem_31803 hp P m0 t0 m0 t0)).trans (mul_one _).symm)
  obtain ⟨aux_sym_8407, aux_sym_6691⟩ := aux_sym_10091 constantCoeff constantCoeff_C
  rw [constantCoeff_X, zero_mul, zero_smul] at aux_sym_6691
  have e0 : constantCoeff.comp ψ = x := (o.aux_lem_18544 hp P G ε hε x 0 fun _ h => (h rfl).elim).unique ⟨aux_sym_8407.1, _, aux_sym_8407, by rwa [smul_zero]⟩
    ⟨m0, 1, t0, by rw [smul_zero, one_mul, show ex s.H 0 = 1 by simp [ex, L.aux_eq_zero_lem_1359]]; exact aux_iff_lem_1697.2 (aux_lem_25459 (zero_mem _) _)⟩
  rw [e0] at aux_sym_8407
  obtain ⟨d, hd, d0⟩ := aux_sym_8100.aux_sym_9322 (derivative (R := A)) p
  refine ⟨ψ, e0, fun c h => derivative.ext (by
      rw [derivative_C, ← hd, o.aux_decl_49 (x := ψ) (Ideal.mem_span_singleton_self _) d c]; simp [h])
    (DFunLike.congr_fun e0 c), ⟨Y, u0 _ aux_sym_8407, ?_, ?_⟩, fun ev => ⟨_, aux_sym_10091 ev ev.commutes⟩⟩
  · convert h_step_28263 using 3
    funext i
    simp [mul_left_comm, mul_assoc]
  · have := o.aux_lem_20093 hp P' aux_sym_5355 aux_sym_2778 (d := d) d0 (aux_sym_6522.ideal_mem_lem_28 d)
    rw [derivationRingHomSumDef, hd, Finset.sum_eq_zero fun j _ => by rw [RingHom.comp_apply, derivative_C, zero_smul], L.aux_eq_zero_lem_1359, mul_zero,
      add_zero] at this
    exact this

theorem aux_sym_6297 (aux_sym_7314 : auxDef_6781) : powerSeriesIdealRingHomDef_3 := fun s => by
  obtain ⟨c, c0, g⟩ := aux_decl_173 s.hH.1
  refine ⟨c, c0, ?_⟩
  rintro p e rfl l R _
  obtain ⟨aux_sym_838, g⟩ := g p e.μ e.v.hp.1 l fun i => by
    have := e.hH.2.2 i
    have := (e.s.w i).2
    rw [abs_le]; omega
  exact aux_sym_8100.power_series_ideal_eq_zero_of_prime_lem e.toAuxStruct242 e.v.hp.1 aux_sym_838 (aux_sym_7314.2 p e).2.2.1 g
end aux_sym_6671.aux_sym_5162
