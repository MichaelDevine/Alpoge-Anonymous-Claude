module
public import Proofs.Weierstrass.WeierstrassGaloisIntermediateField8
public import Proofs.Weierstrass.WeierstrassGaloisNumberFieldLe4
public import Proofs.MvPolynomial.MvpolyPolyMatrix108
public import Proofs.MvPolynomial.MvpolyPolyMatrix111
public import Proofs.Weierstrass.WeierstrassGaloisNumberFieldEq9
public import Proofs.IntermediateField.IntermediateFieldNumberFieldLinearMapEq
import Proofs.General.AuxLemmas1051
import Mathlib.FieldTheory.AlgebraicClosure

@[expose] public section

namespace AuxNs3019.AuxNs273

open aux_sym_4157 IsDedekindDomain NumberField Real Module Polynomial UpperHalfPlane Filter
open scoped MatrixGroups NNReal Classical

private lemma eq_of_mvpoly_poly_lem {R K E : Type*} [CommRing R] [Field K] [Field E] (f : R →+* K)
    (σ : K →+* E) (Q : Polynomial (MvPolynomial (Fin 2) R)) (a : K) :
    (mvpolyPolyRingHomDef_7 f Q a).map (mapRingHom σ) = mvpolyPolyRingHomDef_7 (σ.comp f) Q (σ a) := by
  unfold mvpolyPolyRingHomDef_7
  rw [Polynomial.map_map, MvPolynomial.comp_eval₂Hom]
  congr 2
  · ext x
    simp
  · funext i
    fin_cases i <;> simp

private lemma zmod_complex_of_prime_lem_6 (p : ℕ) [Fact p.Prime] :
    IsAlgebraic ℚ (ZMod.stdAddChar (1 : ZMod p) : ℂ) := by
  refine (IsIntegral.of_pow (Fact.out : p.Prime).pos ?_).isAlgebraic
  rw [← AddChar.map_nsmul_eq_pow, show p • (1 : ZMod p) = 0 by simp, AddChar.map_zero_eq_one]
  exact isIntegral_one

private lemma of_ring_hom_lem_178 {L : Type} [Field L] [NumberField L] (ι : L →+* ℂ) (x : L) :
    IsAlgebraic ℚ (ι x) :=
  ((Algebra.IsIntegral.isIntegral (R := ℚ) x).map ι.toRatAlgHom).isAlgebraic

private lemma of_matrix_det_lem_37 {p : ℕ} [Fact p.Prime] {t : ZMod p} {N A r : ℕ}
    {b : Fin r → ℍ → ℂ} {β : Fin r → ℕ → aux_sym_540 p} {n : ℕ}
    {m : Matrix (Fin 2) (Fin 2) (ZMod p) → Fin r → Fin r → aux_sym_540 p}
    {R : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℍ → ℂ} (hR : AuxNs1031 t N A r b β n m R)
    (ψ : Matrix (Fin 2) (Fin 2) (ZMod p)) (hψ : ψ.det = t) (τ₀ τ₁ : ℍ) (h0 : aux_sym_10519 τ₁ ≠ 0)
    (h1728 : aux_sym_10519 τ₁ ≠ 1728) (e : ℕ)
    (hle : ∀ ψ' : Matrix (Fin 2) (Fin 2) (ZMod p), ψ'.det = t →
      AnalyticAt ℂ (fun z => R ψ' τ₀ (ofComplex z)) τ₁ ∧
        (e : ℕ∞) ≤ analyticOrderAt (fun z => R ψ' τ₀ (ofComplex z)) τ₁)
    (H : ℂ → ℂ) (hH : ContinuousAt H τ₁)
    (h_step_2868 : ∀ᶠ z in nhds (τ₁ : ℂ), R ψ τ₀ (ofComplex z) = (aux_sym_10519 (ofComplex z) - aux_sym_10519 τ₁) ^ e * H z)
    (ha₀ : IsAlgebraic ℚ (aux_sym_10519 τ₀)) (ha₁ : IsAlgebraic ℚ (aux_sym_10519 τ₁)) :
    IsAlgebraic ℚ (H τ₁) := by
  obtain ⟨Q, hQ, -, hσ⟩ := AuxNs1031.mvpoly_poly_le_of_prime_lem hR
  obtain ⟨φ, -, aux_sym_8526, hfac⟩ := hσ (RingEquiv.refl _)
  have h_step_4492 : ∀ z₁ z₂ : ℍ, Q.map (MvPolynomial.eval₂Hom (aux_sym_540 p).subtype
      ![aux_sym_10519 z₁, aux_sym_10519 z₂]) =
      ∏ ψ ∈ Finset.univ.filter (fun ψ : Matrix (Fin 2) (Fin 2) (ZMod p) => ψ.det = t),
        (X - C (R ψ z₁ z₂)) := by
    intro z₁ z₂
    simpa [aux_sym_8526 rfl] using hfac z₁ z₂
  set K := algebraicClosure ℚ ℂ
  have hcyc : ∀ x ∈ aux_sym_540 p, x ∈ K := fun x hx =>
    (Subring.closure_le (t := K.toSubalgebra.toSubring)).2
      (by simpa [K, mem_algebraicClosure_iff] using zmod_complex_of_prime_lem_6 p) hx
  let aux_sym_4889 : aux_sym_540 p →+* K := RingHom.codRestrict (aux_sym_540 p).subtype K
    fun x => hcyc x.1 x.2
  let σ : K →+* (⊤ : Subfield ℂ) := RingHom.codRestrict K.val.toRingHom ⊤
    fun _ => Subfield.mem_top _
  have hE : ∀ x ∈ aux_sym_540 p, x ∈ (⊤ : Subfield ℂ) := fun _ _ => Subfield.mem_top _
  let a₀ : K := ⟨aux_sym_10519 τ₀, mem_algebraicClosure_iff.2 ha₀⟩
  let a₁ : K := ⟨aux_sym_10519 τ₁, mem_algebraicClosure_iff.2 ha₁⟩
  have aux_sym_5102 := (poly_coeff_of_mvpoly_lem_14 hR Q hQ h_step_4492 ψ hψ τ₀ τ₁ h0 h1728 e hle H hH h_step_2868 ⊤ hE
    (σ a₀) (σ a₁) rfl rfl (Subfield.mem_top _)).2
  have h_step_5480 : mvpolyPolyRingHomDef_7 (ringHomSubfieldPrimeDef p ⊤ hE) Q (σ a₀) = (mvpolyPolyRingHomDef_7 aux_sym_4889 Q a₀).map (mapRingHom σ) := by
    rw [eq_of_mvpoly_poly_lem]
    rfl
  rw [h_step_5480, ← eq_of_poly_ring_hom_lem_46, IsRoot.def, eval_map] at aux_sym_5102
  have h_step_16576 : (polyFinsetCoeffDef_4 (mvpolyPolyRingHomDef_7 aux_sym_4889 Q a₀) a₁ e).Monic :=
    poly_lem_126 (hQ.map _) a₁ e
  have aux_sym_1515 := congrArg (fun y : (⊤ : Subfield ℂ) => (y : ℂ)) aux_sym_5102
  simp only [Subfield.coe_zero] at aux_sym_1515
  refine (IsIntegral.isAlgebraic ⟨_, h_step_16576, ?_⟩).restrictScalars ℚ
  rw [← aux_sym_1515]
  change _ = (⊤ : Subfield ℂ).subtype (eval₂ σ _ _)
  rw [hom_eval₂]
  rfl

theorem weierstrass_galois_ne_zero_of_prime_lem_2 {L : Type} [Field L] [NumberField L] (ι : L →+* ℂ) {p : ℕ}
    [Fact p.Prime] (hp : 10 ^ 40 ≤ p) (τ : Fin 2 → ℍ) (j : Fin 2 → L) (ξ : Fin 2 → Fin 3 → (Fin 2 → ZMod p) → L)
    (hτ : ∀ i, ι (j i) = aux_sym_10519 (τ i) ∧ j i ≠ 0 ∧ j i ≠ 1728 ∧ ∀ k v, ι (ξ i k v) = zmodComplexDef_17 k p v (τ i))
    {t : ZMod p} {N A r : ℕ}
    {b : Fin r → ℍ → ℂ} {β : Fin r → ℕ → aux_sym_540 p} {n : ℕ}
    {m : Matrix (Fin 2) (Fin 2) (ZMod p) → Fin r → Fin r → aux_sym_540 p}
    {R : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℍ → ℂ} (hR : AuxNs1031 t N A r b β n m R)
    (h_step_46242 : matrixDetZmodDef_6 t R) (ψ : Matrix (Fin 2) (Fin 2) (ZMod p)) (hψ : ψ.det = t)
    (hmo : matrixZmodDef_4 ψ (τ 0) (τ 1)) :
    ∃ (e : ℕ) (H : ℂ → ℂ) (M : Type) (_ : Field M) (_ : NumberField M) (_ : Algebra L M)
      (_ : FiniteDimensional L M) (_ : IsGalois L M) (κ : M →+* ℂ) (ζ : M)
      (W : WeierstrassCurve L) (P : aux_decl_720 L M W p κ ζ) (γ₀ : SL(2, ℤ)) (M' : Type)
      (_ : Field M') (_ : NumberField M') (_ : Algebra M M') (κ' : M' →+* ℂ) (ρ : M'),
      IsPrimitiveRoot ζ p ∧ κ.comp (algebraMap L M) = ι ∧ W.Δ ≠ 0 ∧ aux_sym_4971 W = j 0 ∧
      P.τ = γ₀ • τ 0 ∧ κ'.comp (algebraMap M M') = κ ∧
      (∀ c : ℕ, c = 0 ∨ c = 1728 → subfieldZmodComplexDef κ'.fieldRange p c) ∧
      κ' ρ = H (τ 1) ∧ ρ ≠ 0 ∧ AnalyticAt ℂ H (τ 1) ∧
      (∀ᶠ z in nhds ((τ 1 : ℍ) : ℂ),
        R ψ (τ 0) (ofComplex z) = (aux_sym_10519 (ofComplex z) - aux_sym_10519 (τ 1)) ^ e * H z) ∧
      (∀ ψ' : Matrix (Fin 2) (Fin 2) (ZMod p), ψ'.det = t →
        AnalyticAt ℂ (fun z => R ψ' (τ 0) (ofComplex z)) (τ 1) ∧
          (e : ℕ∞) ≤ analyticOrderAt (fun z => R ψ' (τ 0) (ofComplex z)) (τ 1)) ∧
      e ≤ A / p := by
  have hp' : 1000 ≤ p := le_trans (by norm_num) hp
  have h0 : aux_sym_10519 (τ 1) ≠ 0 := by
    rw [← (hτ 1).1]
    exact (map_ne_zero ι).2 (hτ 1).2.1
  have h1728 : aux_sym_10519 (τ 1) ≠ 1728 := by
    rw [← (hτ 1).1, ← map_ofNat ι 1728]
    exact ι.injective.ne (hτ 1).2.2.1
  obtain ⟨e, H, h_step_35348, h_step_8519, h_step_2868, hle, he⟩ :=
    matrix_det_ne_zero_of_prime_lem_2 hR h_step_46242 ψ hψ (τ 0) (τ 1) hmo h0 h1728
  obtain ⟨M, _, _, _, _, _, κ, ζ, W, P, γ₀, hκ, hζ, hΔ, hj, hP⟩ :=
    weierstrass_galois_ne_zero_of_prime_lem ι p hp' (τ 0) (j 0) (hτ 0).1 (hτ 0).2.1 (hτ 0).2.2.1
  have h_step_29880 : IsAlgebraic ℚ (H (τ 1)) := by
    refine of_matrix_det_lem_37 hR ψ hψ (τ 0) (τ 1) h0 h1728 e hle H h_step_35348.continuousAt h_step_2868
      ?_ ?_
    · rw [← (hτ 0).1]
      exact of_ring_hom_lem_178 ι (j 0)
    · rw [← (hτ 1).1]
      exact of_ring_hom_lem_178 ι (j 1)
  have hW := aux_lem_16417
  obtain ⟨S₀, h_step_39295, h_step_30206, h_step_11691⟩ := zmod_complex_mem_of_prime_lem hW.2.1 hW.2.2.1
    hW.2.2.2.2.2.1 aux_lem_5317 aux_lem_33229 aux_lem_17339 p
    (c := 0) (Or.inl rfl)
  obtain ⟨S₁, h_step_7009, h_step_32444, hS₁⟩ := zmod_complex_mem_of_prime_lem hW.2.1 hW.2.2.1
    hW.2.2.2.2.2.1 aux_lem_5317 aux_lem_33229 aux_lem_17339 p
    (c := 1728) (Or.inr rfl)
  obtain ⟨M', _, _, _, κ', hκ', hS⟩ := number_field_ring_hom_eq_lem_4 κ
    (insert (H (τ 1)) (S₀ ∪ S₁)) ((h_step_39295.union h_step_7009).insert _)
    (by
      rintro s (rfl | hs | hs)
      · exact h_step_29880
      · exact h_step_30206 s hs
      · exact h_step_32444 s hs)
  obtain ⟨ρ, hρ⟩ := hS (Set.mem_insert _ _)
  have hmem : ∀ s ∈ S₀ ∪ S₁, s ∈ κ'.fieldRange := fun s hs =>
    RingHom.mem_fieldRange.2 (hS (Set.mem_insert_of_mem _ hs))
  refine ⟨e, H, M, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, κ, ζ,
    W, P, γ₀, M', inferInstance, inferInstance, inferInstance, κ', ρ, hζ, hκ, hΔ, hj, hP, hκ',
    ?_, hρ, ?_, h_step_35348, h_step_2868, hle, he⟩
  · rintro c (rfl | rfl) γ k a b
    · exact ⟨hmem _ (Or.inl (h_step_11691 γ k a b).1), hmem _ (Or.inl (h_step_11691 γ k a b).2)⟩
    · exact ⟨hmem _ (Or.inr (hS₁ γ k a b).1), hmem _ (Or.inr (hS₁ γ k a b).2)⟩
  · rintro rfl
    exact h_step_8519 (by rw [← hρ, map_zero])

end AuxNs3019.AuxNs273
