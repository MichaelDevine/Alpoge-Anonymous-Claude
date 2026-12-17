module
public import Proofs.Derivation.DerivationKaehlerMvpoly7
import Proofs.Kaehler.KaehlerMvpolyIdeal
import Proofs.MvPolynomial.MvpolyPolyMatrix83

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_6953.AuxNs5683
open MvPolynomial aux_sym_5167.V.aux_sym_7037 aux_sym_5167.AuxNs2876 Fintype
open scoped Nat

variable {g M : ℕ}

private theorem aux_sym_3933 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (b : ℕ) : b < G b :=
  calc b < b + 2 := by omega
    _ ≤ (b + 2) ^ (b + 2) := Nat.le_self_pow (by omega) _
    _ ≤ G b := hG.2 b

private theorem aux_le_lem_3377 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (b : ℕ) : 4 ≤ G b :=
  calc 4 = 2 ^ 2 := rfl
    _ ≤ (b + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    _ ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G b := hG.2 b

private theorem aux_sym_10705 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {a b : ℕ} (h : a ≤ b)
    (hx : aux_sym_9536 a y x) : aux_sym_9536 b y x := by
  obtain ⟨H, hH, hb, h0⟩ := hx
  exact ⟨H, hH, (aux_lem_31905 (Option τ) (Option τ) a b H H).1 h hb, h0⟩

private theorem aux_sym_413 {σ : Type} (b : ℕ) : aux_sym_388 b (1 : MvPolynomial σ ℤ) := by
  have h := (aux_lem_31905 σ σ b b 0 0).2.2.2.1 1 (by simpa using Nat.one_le_two_pow)
  simpa using h

private theorem aux_lem_32964 {b : ℕ} (hb : 3 ≤ b) :
    aux_sym_388 b (X 0 * X 1 * X 2 : MvPolynomial (Fin 3) ℤ) := by
  have h1 : ∀ i : Fin 3, aux_sym_388 1 (X i : MvPolynomial (Fin 3) ℤ) := (aux_lem_31905 (Fin 3) (Fin 3) 1 1 0 0).2.2.1
  have h2 := (aux_lem_31905 (Fin 3) (Fin 3) 1 1 (X 0) (X 1)).2.2.2.2.2.2.1 (h1 0) (h1 1)
  have h3 := (aux_lem_31905 (Fin 3) (Fin 3) 2 1 (X 0 * X 1) (X 2)).2.2.2.2.2.2.1 h2 (h1 2)
  exact (aux_lem_31905 (Fin 3) (Fin 3) 3 b _ 0).1 hb h3

private theorem of_ring_hom_lem_7 {R S : Type*} [CommRing R] [CommRing S] [Subsingleton S]
    (f : R →+* S) : f.Etale := by
  let := f.toAlgebra
  exact RingHom.etale_algebraMap.2 inferInstance

open KaehlerMvpolyNs in
private theorem mvpoly_ideal_lem_14 {K σ ι : Type} [Field K] [CharZero K] (v : σ → K) (e : ι → σ)
    (t : MvPolynomial σ ℤ) (I : Ideal (MvPolynomial σ ℤ)) (hI : ∀ p, p ∈ I ↔ aeval v p = 0)
    (hu : aeval v t ≠ 0) (a : ℤ) (ha : a ≠ 0)
    (het : (aeval fun i => algebraMap (MvPolynomial σ ℤ ⧸ I) (Localization.Away (Ideal.Quotient.mk I (C a * t)))
      (Ideal.Quotient.mk I (X (e i))) : MvPolynomial ι ℤ →ₐ[ℤ] _).toRingHom.Etale)
    (N : ℕ) (hN : N ≠ 0)
    (aux_sym_4595 : Function.Injective (v ∘ e) → Algebra.FormallySmooth (subalgebraDef_35 (v ∘ e)) (subalgebraDef_26 v e t) →
      Algebra.Smooth (subringDef_8 N (v ∘ e)) (mvpolySubalgebraDef_5 v e t N)) :
    (aeval fun i => algebraMap (MvPolynomial σ ℤ ⧸ I)
      (Localization.Away (Ideal.Quotient.mk I (C (N : ℤ) * t)))
      (Ideal.Quotient.mk I (X (e i))) : MvPolynomial ι ℤ →ₐ[ℤ] _).toRingHom.Etale := by
  have h_step_38690 : (mvpolyRingHomAevalDef_2 v e t a.natAbs).Etale := (alg_hom_iff_of_aeval_lem v e t I hI a ha hu).1 het
  have hinj := mvpoly_alg_hom_injective_lem_3 v e t a.natAbs h_step_38690
  have h_step_4927 : Function.Injective (v ∘ e) := fun i j h => X_injective (R := ℤ) (hinj (by simpa using h))
  have := of_mvpoly_alg_hom_lem_26 v e t a.natAbs h_step_38690 hinj
  have := aux_sym_4595 h_step_4927 inferInstance
  have hU := aux_lem_5227 v e t N
  have h_step_31211 : Algebra.Etale (subringDef_8 N (v ∘ e)) (mvpolySubalgebraDef_5 v e t N) :=
    Algebra.Etale.iff_formallyUnramified_and_smooth.2 ⟨hU, inferInstance⟩
  have hN' : (N : ℤ) ≠ 0 := by exact_mod_cast hN
  have hcomp : mvpolyRingHomAevalDef_2 v e t N = (algebraMap (subringDef_8 N (v ∘ e)) (mvpolySubalgebraDef_5 v e t N)).comp (mvpolyRingHomSubringDef v e N) :=
    eq_of_mvpoly_ring_hom_lem_61 fun i => Subtype.ext (by
      change (mvpolyRingHomAevalDef_2 v e t N (X i) : K) = (mvpolyRingHomSubringDef v e N (X i) : K)
      rw [aeval_eq_of_mvpoly_lem_105, aeval_eq_of_mvpoly_lem_178])
  have hθ : (mvpolyRingHomAevalDef_2 v e t N).Etale := by
    rw [hcomp]
    exact RingHom.Etale.stableUnderComposition _ _ (of_mvpoly_alg_hom_lem_12 v e (N : ℤ) hN' hinj)
      (RingHom.etale_algebraMap.2 h_step_31211)
  exact (alg_hom_iff_of_aeval_lem v e t I hI (N : ℤ) hN' hu).2 hθ

theorem mvpoly_ideal_lem_5 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (hT : auxDef_3832 G) {P : AuxNs3551 g M}
    {s B : ℕ} (hP : AuxNs2734 P s) (hsB : s ≤ B) (h_step_52168 : auxDef_2144 g M)
    {c : ℕ} (hc : 0 < c) (W : Frame g M → MvPolynomial P.AuxNs73 ℤ)
    (hW : ∀ f, aeval P.auxDef_10981 (W f) = c * algebraMap (aux_sym_765 g) (aux_sym_10545 g) (auxDef_10476 M f))
    (h_step_39649 : ∀ f, aux_sym_388 B (W f)) (D : (Fin g → aux_sym_10374 g M) → MvPolynomial P.AuxNs73 ℤ)
    (hD : ∀ E, aeval P.auxDef_10981 (D E) = c * algebraMap (aux_sym_765 g) (aux_sym_10545 g) (matrixDetDef_33 M E))
    (h_step_46571 : ∀ E, aux_sym_388 B (D E)) {r : ℕ} (ch : Fin r → MvPolynomial P.AuxNs73 ℤ)
    (hch : ∀ k, ∃ n : (aux_sym_10374 g 2 → aux_sym_10374 g M) → ℤ, (∀ σ, n σ ≠ 0 → auxDef_13019 σ) ∧
      aeval P.auxDef_10981 (ch k) = algebraMap (aux_sym_765 g) (aux_sym_10545 g) (sumDef_171 M n))
    (h_step_24646 : ∀ k, aux_sym_388 B (ch k))
    (h_step_21476 : ∀ f, (W f).IsWeightedHomogeneous P.aux_sym_257 (auxDef_4242 g))
    (h_step_39816 : ∀ E, (D E).IsWeightedHomogeneous P.aux_sym_257 (g + 2))
    (h_step_54433 : ∀ k, (ch k).IsWeightedHomogeneous P.aux_sym_257 (4 ^ g))
    (N : ℕ) (hN : (G^[3] B)! ∣ N) :
    ∀ k f E, (aeval fun i : optionDef_95 g => algebraMap P.aux_decl_310
      (Localization.Away (Ideal.Quotient.mk P.aux_decl_323 (C (N : ℤ) * (ch k * D E * W f))))
      (Ideal.Quotient.mk P.aux_decl_323 (X (Sum.inl (f i)))) : MvPolynomial (optionDef_95 g) ℤ →ₐ[ℤ]
      Localization.Away (Ideal.Quotient.mk P.aux_decl_323 (C (N : ℤ) * (ch k * D E * W f)))).toRingHom.Etale := by
  classical
  intro k f E
  have h_step_50180 : AuxNs32.aux_sym_309 G := hT.1.1.2.1
  have hSA : auxDef_8685 G := hT.2.2.2.2.2.1
  let v : P.AuxNs73 → auxDef_9557 g := fun l => localizationRingHomDef_4 g (P.auxDef_10981 l)
  have hI : ∀ p, p ∈ P.aux_decl_323 ↔ aeval v p = 0 := by
    intro p
    rw [P.aeval_iff_of_mvpoly_lem_2, ← KaehlerMvpolyNs.aeval_of_mvpoly_lem_11 (localizationRingHomDef_4 g) P.auxDef_10981 p,
      map_eq_zero_iff _ (localizationRingHomDef_4 g).injective]
    exact Iff.rfl
  by_cases hz : Ideal.Quotient.mk P.aux_decl_323 (C (N : ℤ) * (ch k * D E * W f)) = 0
  · have : Subsingleton (Localization.Away (Ideal.Quotient.mk P.aux_decl_323 (C (N : ℤ) * (ch k * D E * W f)))) :=
      IsLocalization.subsingleton
        (M := Submonoid.powers (Ideal.Quotient.mk P.aux_decl_323 (C (N : ℤ) * (ch k * D E * W f))))
        (by rw [hz]; exact Submonoid.mem_powers 0)
    exact of_ring_hom_lem_7 _
  have aux_sym_6804 : N ≠ 0 := by
    rintro rfl
    apply hz
    simp
  have hu : aeval v (ch k * D E * W f) ≠ 0 := by
    intro h
    apply hz
    rw [Ideal.Quotient.eq_zero_iff_mem, hI, map_mul, h, mul_zero]
  obtain ⟨a, m, aux_sym_7565, eqn, Δ, ha, -, -, -, -, -, -, het⟩ := P.aux_lem_15981 h_step_52168.2.2.2.1 h_step_52168.2.2.2.2.1
    h_step_52168.2.2.2.2.2.2.2.1 hc W h_step_21476 hW D h_step_39816 hD ch h_step_54433 hch
  refine mvpoly_ideal_lem_14 v (fun i => Sum.inl (f i)) (ch k * D E * W f) P.aux_decl_323 hI hu a ha (het k f E)
    N aux_sym_6804 fun hinj aux_sym_6822 => ?_
  obtain ⟨τ, _, y, hy, aux_sym_10797⟩ := hP.sized
  let aux_sym_8165 : AuxNs1828 := { K := auxDef_9557 g, τ := τ, y := y, indep := hy }
  have h_step_27561 : B < G B := aux_sym_3933 hG B
  have h_step_35702 : G B ≤ G (G B) := hG.1 h_step_27561.le
  have h4 : 4 ≤ G B := aux_le_lem_3377 hG B
  have hcard : card P.AuxNs73 ≤ s := by
    have := aux_sym_10797.2.1
    rw [card_sum] at this
    omega
  have aux_sym_1515 : ∀ l, aux_sym_9536 B y (v l) := fun l => aux_sym_10705 hsB (aux_sym_10797.2.2 (Sum.inl l))
  have aux_sym_4336 : ∀ F : MvPolynomial P.AuxNs73 ℤ, aux_sym_388 B F → aux_sym_9536 (G B) y (aeval v F) := fun F hF =>
    (h_step_50180 aux_sym_8165 B P.AuxNs73).1 v (aeval v F) aux_sym_1515 ⟨F, 1, hF, aux_sym_413 B, by simp, by simp⟩
  have hinv : aux_sym_9536 (G (G B)) y (aeval v (ch k * D E * W f))⁻¹ := by
    have e : aeval ![aeval v (ch k), aeval v (D E), aeval v (W f)] (X 0 * X 1 * X 2 : MvPolynomial (Fin 3) ℤ) =
        aeval v (ch k * D E * W f) := by
      simp [map_mul]
    refine (h_step_50180 aux_sym_8165 (G B) (Fin 3)).1 ![aeval v (ch k), aeval v (D E), aeval v (W f)] _ ?_
      ⟨1, X 0 * X 1 * X 2, aux_sym_413 _, aux_lem_32964 (by omega), by rw [e]; exact hu, ?_⟩
    · intro j
      fin_cases j
      exacts [aux_sym_4336 _ (h_step_24646 k), aux_sym_4336 _ (h_step_46571 E), aux_sym_4336 _ (h_step_39649 f)]
    · rw [e, map_one]
      exact mul_inv_cancel₀ hu
  refine hSA aux_sym_8165 (G (G B)) (optionDef_95 g) (Option P.AuxNs73) _ _ ⟨?_, ?_, ?_⟩ ⟨?_, ?_, ?_⟩ aux_sym_6822 N aux_sym_6804 hN
  · exact le_trans aux_sym_10797.1 (by omega)
  · exact le_trans (card_le_of_injective _ hinj.of_comp) (by omega)
  · intro i
    exact aux_sym_10705 (by omega) (aux_sym_1515 _)
  · exact le_trans aux_sym_10797.1 (by omega)
  · rw [card_option]
    omega
  · intro o
    cases o with
    | none => exact hinv
    | some l => exact aux_sym_10705 (by omega) (aux_sym_1515 l)

end aux_sym_5167.aux_sym_6953.AuxNs5683
