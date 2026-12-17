import Mathlib
import Proofs.Derivation.DerivationRingHomAlgHom3
import Proofs.Weierstrass.WeierstrassDerivationMvpolyEq
import Proofs.Submodule.SubmoduleIdealRingHomEq2

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_8266.aux_sym_6392.AuxNs831

open MvPowerSeries aux_sym_8266.aux_sym_6392 aux_sym_8266.aux_sym_6392.Z aux_sym_8266.aux_sym_6392.AuxNs4676 aux_sym_8266.aux_sym_6392.AuxNs1321

noncomputable section

section aux_sym_8238

variable {B : Type} [CommRing B] [Algebra ℂ B]

theorem derivation_complex_eq_zero_lem : ∀ {n : ℕ} (δ : Fin n → Derivation ℂ B B) (b : B), derivationComplexListDef δ 0 b = b
  | 0, _, _ => rfl
  | n + 1, δ, b => by
    rw [eq_of_derivation_complex_lem_14]
    have : (0 : Fin (n + 1) →₀ ℕ).tail = 0 := by
      ext i
      rfl
    rw [this, derivation_complex_eq_zero_lem]
    rfl

theorem finsupp_lem_34 : ∀ {n : ℕ} (δ : Fin n → Derivation ℂ B B) (k : Fin n) (b : B),
    derivationComplexListDef δ (Finsupp.single k 1) b = δ k b
  | 0, _, k, _ => k.elim0
  | n + 1, δ, k, b => by
    rw [eq_of_derivation_complex_lem_14]
    refine Fin.cases ?_ (fun k' => ?_) k
    · have ht : (Finsupp.single (0 : Fin (n + 1)) 1).tail = 0 := by
        ext i
        simp [Finsupp.tail_apply]
      rw [ht, derivation_complex_eq_zero_lem, Finsupp.single_eq_same]
      rfl
    · have ht : (Finsupp.single k'.succ 1).tail = Finsupp.single k' 1 := by
        ext i
        simp [Finsupp.tail_apply, Finsupp.single_apply, Fin.succ_inj]
      have h0 : (Finsupp.single k'.succ 1 : Fin (n + 1) →₀ ℕ) 0 = 0 := by
        simp [Fin.succ_ne_zero]
      rw [ht, h0, finsupp_lem_34]
      rfl

theorem eq_zero_of_derivation_complex_lem_6 (D : Derivation ℂ B B) : ∀ k : ℕ, (⇑D)^[k] 0 = 0
  | 0 => rfl
  | k + 1 => by rw [Function.iterate_succ_apply, map_zero, eq_zero_of_derivation_complex_lem_6 D k]

theorem aux_sym_6422 : ∀ {n : ℕ} (δ : Fin n → Derivation ℂ B B) (μ : Fin n →₀ ℕ) (b : B),
    μ ≠ 0 → (∀ k, δ k b = 0) → derivationComplexListDef δ μ b = 0
  | 0, _, μ, _, hμ, _ => absurd (Subsingleton.elim μ 0) hμ
  | n + 1, δ, μ, b, hμ, hk => by
    rw [eq_of_derivation_complex_lem_14]
    by_cases ht : μ.tail = 0
    · rw [ht, derivation_complex_eq_zero_lem]
      have h0 : μ 0 ≠ 0 := by
        intro h
        apply hμ
        rw [← Finsupp.cons_tail μ, ht, h, Finsupp.cons_zero_zero]
      obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero h0
      rw [hj, Function.iterate_succ_apply, hk 0, eq_zero_of_derivation_complex_lem_6]
    · rw [aux_sym_6422 (fun j => δ j.succ) μ.tail b ht (fun k => hk k.succ), eq_zero_of_derivation_complex_lem_6]

end aux_sym_8238

variable {l : ℂ} (Λ : AuxNs420 l) {m : ℕ}

def AuxNs3026 (u : Fin m → Fin 4 → ℂ) (w : Fin 4 → ℂ) : aux_sym_7951 →+* MvPowerSeries (Fin m) ℂ :=
  derivationRingHomComplexDef_2 (fun j => Λ.aux_sym_3308 (u j)) (MvPolynomial.aeval (Λ.aux_sym_18 w)).toRingHom

theorem eq_of_complex_lem_842 (u : Fin m → Fin 4 → ℂ) (w : Fin 4 → ℂ) (b : aux_sym_7951) :
    AuxNs3026 Λ u w b = mvpolyComplexAevalDef_6 Λ u w b := rfl

theorem mvpoly_coeff_of_complex_lem_3 (u : Fin m → Fin 4 → ℂ) (w : Fin 4 → ℂ) (b : aux_sym_7951) (μ : Fin m →₀ ℕ) :
    coeff μ (AuxNs3026 Λ u w b) =
      MvPolynomial.aeval (Λ.aux_sym_18 w) (derivationComplexProdDef (fun j => Λ.aux_sym_3308 (u j)) μ b) :=
  coeff_eq_of_derivation_ring_hom_lem _ _ _ _

theorem eq_of_complex_lem_259 (u : Fin m → Fin 4 → ℂ) (w : Fin 4 → ℂ) (c : ℂ) (b : aux_sym_7951) :
    AuxNs3026 Λ u w (c • b) = c • AuxNs3026 Λ u w b := by
  ext μ
  rw [mvpoly_coeff_of_complex_lem_3, eq_of_derivation_complex_lem_24, map_smul, coeff_smul, mvpoly_coeff_of_complex_lem_3, smul_eq_mul]

theorem mvpoly_aeval_eq_of_complex_lem_11 (u : Fin m → Fin 4 → ℂ) (w : Fin 4 → ℂ) (b : aux_sym_7951) :
    constantCoeff (AuxNs3026 Λ u w b) = MvPolynomial.aeval (Λ.aux_sym_18 w) b := by
  rw [← coeff_zero_eq_constantCoeff_apply, mvpoly_coeff_of_complex_lem_3, derivationComplexProdDef]
  simp [derivation_complex_eq_zero_lem]

theorem mvpoly_coeff_eq_of_complex_lem (u : Fin m → Fin 4 → ℂ) (w : Fin 4 → ℂ) (b : aux_sym_7951) (k : Fin m) :
    coeff (Finsupp.single k 1) (AuxNs3026 Λ u w b) = MvPolynomial.aeval (Λ.aux_sym_18 w) (Λ.aux_sym_3308 (u k) b) := by
  rw [mvpoly_coeff_of_complex_lem_3, derivationComplexProdDef, finsupp_lem_34]
  have : (∏ j, (((Finsupp.single k 1 : Fin m →₀ ℕ) j).factorial : ℂ)) = 1 := by
    refine Finset.prod_eq_one fun j _ => ?_
    rw [Finsupp.single_apply]
    split_ifs <;> simp
  rw [this, inv_one, one_smul]

theorem poly_aeval_eq_zero_of_complex_lem_3 (v : Fin 4 → ℂ) (i : Fin 4) :
    Λ.aux_sym_3308 v (aux_sym_5721 i ^ 2 - Polynomial.aeval (aux_sym_1878 i) (Λ.aux_sym_3081 i)) = 0 := by
  rw [map_sub, Derivation.leibniz_pow, Derivation.map_aeval, poly_aeval_eq_of_complex_lem_6, eq_of_complex_lem_927]
  simp only [smul_eq_mul, nsmul_eq_mul, MvPolynomial.smul_eq_C_mul]
  push_cast
  ring

theorem mvpoly_poly_eq_zero_of_complex_lem_4 (w : Fin 4 → ℂ) (i : Fin 4) (hw : w i ∉ (Λ.aux_sym_7739 i).lattice) :
    MvPolynomial.aeval (Λ.aux_sym_18 w) (aux_sym_5721 i ^ 2 - Polynomial.aeval (aux_sym_1878 i) (Λ.aux_sym_3081 i)) = 0 := by
  rw [map_sub, map_pow, ← Polynomial.aeval_algHom_apply]
  simp only [aux_sym_5721, aux_sym_1878, MvPolynomial.aeval_X, eq_of_complex_lem_947, eq_of_complex_lem_159, Polynomial.coe_aeval_eq_eval]
  rw [AuxNs420.aux_sym_3081, AuxNs420.aux_decl_281, AuxNs420.complexDef_3, eval_of_complex_lem_2 _ _ _ hw, sub_self]

theorem poly_aeval_eq_zero_of_complex_lem (u : Fin m → Fin 4 → ℂ) (w : Fin 4 → ℂ) (i : Fin 4)
    (hw : w i ∉ (Λ.aux_sym_7739 i).lattice) :
    AuxNs3026 Λ u w (aux_sym_5721 i ^ 2 - Polynomial.aeval (aux_sym_1878 i) (Λ.aux_sym_3081 i)) = 0 := by
  ext μ
  rw [mvpoly_coeff_of_complex_lem_3, map_zero]
  by_cases hμ : μ = 0
  · subst hμ
    simp only [derivationComplexProdDef, derivation_complex_eq_zero_lem, Finsupp.coe_zero, Pi.zero_apply, Nat.factorial_zero,
      Nat.cast_one, Finset.prod_const_one, inv_one, one_smul]
    exact mvpoly_poly_eq_zero_of_complex_lem_4 Λ w i hw
  · rw [derivationComplexProdDef, aux_sym_6422 _ μ _ hμ (fun k => poly_aeval_eq_zero_of_complex_lem_3 Λ _ i), smul_zero, map_zero]

theorem of_complex_lem_48 (L : PeriodPair) (z : ℂ) (h : 2 * z ∉ L.lattice) : z ∉ L.lattice := by
  intro hz
  apply h
  have : (2 : ℂ) * z = z + z := two_mul z
  rw [this]
  exact L.lattice.add_mem hz hz

theorem ne_zero_of_complex_lem_66 (hinj : weierstrassComplexDef_14) (L : PeriodPair) (z : ℂ) (h : 2 * z ∉ L.lattice) :
    PeriodPair.derivWeierstrassP L z ≠ 0 := by
  intro h0
  have hz := of_complex_lem_48 L z h
  have hz' : -z ∉ L.lattice := fun h' => hz (by simpa using L.lattice.neg_mem h')
  have := hinj L z (-z) hz hz' (PeriodPair.weierstrassP_neg L z).symm
    (by rw [PeriodPair.derivWeierstrassP_neg, h0, neg_zero])
  apply h
  rwa [sub_neg_eq_add, ← two_mul] at this

theorem ne_of_complex_finset_lem (hinj : weierstrassComplexDef_14) (J : Finset (Fin 4)) (p1 γ γ' : Fin 4 → ℂ)
    (hγ : γ ∈ auxDef_222 J) (hγ' : γ' ∈ auxDef_222 J)
    (hoff : ∀ i ∈ J, p1 i + γ i ∉ (Λ.aux_sym_7739 i).lattice)
    (h_step_18213 : ∀ i ∈ J, p1 i + γ' i ∉ (Λ.aux_sym_7739 i).lattice)
    (hdist : γ - γ' ∈ complexFinsetDef_12 Λ J → γ = γ') (aux_sym_8036 : γ ≠ γ') :
    ∃ i ∈ J, Λ.aux_decl_281 i (p1 i + γ i) ≠ Λ.aux_decl_281 i (p1 i + γ' i) ∨
      Λ.complexDef_3 i (p1 i + γ i) ≠ Λ.complexDef_3 i (p1 i + γ' i) := by
  by_contra aux_sym_3246
  push Not at aux_sym_3246
  apply aux_sym_8036
  apply hdist
  refine ⟨?_, ?_⟩
  · intro i _
    show (γ - γ') i ∈ (Λ.aux_sym_7739 i).lattice
    by_cases hi : i ∈ J
    · obtain ⟨hx, hy⟩ := aux_sym_3246 i hi
      have hx' : PeriodPair.weierstrassP (Λ.aux_sym_7739 i) (p1 i + γ i) =
          PeriodPair.weierstrassP (Λ.aux_sym_7739 i) (p1 i + γ' i) := by
        simpa [AuxNs420.aux_decl_281] using hx
      have hy' : PeriodPair.derivWeierstrassP (Λ.aux_sym_7739 i) (p1 i + γ i) =
          PeriodPair.derivWeierstrassP (Λ.aux_sym_7739 i) (p1 i + γ' i) := by
        simpa [AuxNs420.complexDef_3] using hy
      have := hinj _ _ _ (hoff i hi) (h_step_18213 i hi) hx' hy'
      simpa [Pi.sub_apply] using this
    · rw [Pi.sub_apply, hγ i hi, hγ' i hi, sub_zero]
      exact (Λ.aux_sym_7739 i).lattice.zero_mem
  · intro i hi
    show (γ - γ') i = 0
    rw [Pi.sub_apply, hγ i hi, hγ' i hi, sub_zero]

end

end aux_sym_8266.aux_sym_6392.AuxNs831
