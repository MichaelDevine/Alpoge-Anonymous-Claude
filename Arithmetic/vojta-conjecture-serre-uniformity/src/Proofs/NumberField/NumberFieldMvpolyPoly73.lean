module
public import Proofs.Weierstrass.WeierstrassNumberFieldPoly10
public import Proofs.Weierstrass.WeierstrassGaloisNumberField25
public import Proofs.NumberField.NumberFieldMvpolyPoly74
public import Proofs.NumberField.NumberFieldMvpolyMatrix92
public import Proofs.NumberField.NumberFieldValuationPolyEqZero
public import Proofs.NumberField.NumberFieldValuationMvpolyEq3

@[expose] public section

namespace AuxNs3019

open aux_sym_4157 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups

private lemma of_ring_hom_prime_lem {p : ℕ} [Fact p.Prime] {L : Type} [Field L]
    (θ : aux_sym_540 p →+* L) (x : aux_sym_540 p) : IsIntegral ℤ (θ x) := by
  obtain ⟨y, hy⟩ := x
  induction hy using Subring.closure_induction with
  | mem y hy =>
    rw [Set.mem_singleton_iff] at hy
    subst hy
    refine IsIntegral.of_pow (Fact.out : p.Prime).pos ?_
    have hg : ∀ g : aux_sym_540 p, (g : ℂ) = ZMod.stdAddChar (1 : ZMod p) → g ^ p = 1 := by
      intro g hg
      apply Subtype.ext
      simp only [SubmonoidClass.coe_pow, OneMemClass.coe_one, hg]
      rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one, ZMod.natCast_self,
        AddChar.map_zero_eq_one]
    rw [← map_pow, hg _ rfl, map_one]
    exact isIntegral_one
  | zero =>
    change IsIntegral ℤ (θ 0)
    rw [map_zero]
    exact isIntegral_zero
  | one =>
    change IsIntegral ℤ (θ 1)
    rw [map_one]
    exact isIntegral_one
  | add y z hy hz ihy ihz =>
    change IsIntegral ℤ (θ (⟨y, hy⟩ + ⟨z, hz⟩))
    rw [map_add]
    exact ihy.add ihz
  | neg y hy ih =>
    change IsIntegral ℤ (θ (-⟨y, hy⟩))
    rw [map_neg]
    exact ih.neg
  | mul y z hy hz ihy ihz =>
    change IsIntegral ℤ (θ (⟨y, hy⟩ * ⟨z, hz⟩))
    rw [map_mul]
    exact ihy.mul ihz

theorem AuxNs1031.le_of_number_field_matrix_lem_3 (aux_sym_2643 : mvpolyIdealAlgHomDef_6) {p : ℕ} [Fact p.Prime]
    {t : ZMod p} {N A r : ℕ}
    {b : Fin r → ℍ → ℂ} {β : Fin r → ℕ → aux_sym_540 p} {n : ℕ}
    {m : Matrix (Fin 2) (Fin 2) (ZMod p) → Fin r → Fin r → aux_sym_540 p}
    {R : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℍ → ℂ}
    {L : Type} [Field L] [NumberField L] (ι : L →+* ℂ) (θ : aux_sym_540 p →+* L)
    (hθ : ∀ x, ι (θ x) = x) (hL : AuxNs1031 t N A r b β n m R) (τ₁ τ₂ : ℍ) (j₁ j₂ : L)
    (hj₁ : ι j₁ = aux_sym_10519 τ₁) (hj₂ : ι j₂ = aux_sym_10519 τ₂) (ψ : Matrix (Fin 2) (Fin 2) (ZMod p))
    (hψ : ψ.det = t) (ρ : L) (hρ : ι ρ = R ψ τ₁ τ₂) (w : HeightOneSpectrum (𝓞 L)) :
    auxDef_9287 p A w j₁ j₂ ≤ aux_sym_7900 w ρ := by
  classical
  choose P hP₀ hP₁ hPe using hL.mvpoly_matrix_le_of_prime_lem aux_sym_2643
  set S := Finset.univ.filter fun ψ' : Matrix (Fin 2) (Fin 2) (ZMod p) => ψ'.det = t with hS
  set s : Multiset ℂ := S.val.map fun ψ' => R ψ' τ₁ τ₂ with hs
  set c : ℕ → L := fun k => MvPolynomial.eval₂ θ ![j₁, j₂] (MvPolynomial.C ((-1) ^ k) * P k)
    with hc
  have hinj : Function.Injective ι := ι.injective
  have h_step_47313 : ∀ k, ι (c k) = (-1) ^ k * s.esymm k := by
    intro k
    have hcomp : ι.comp θ = (aux_sym_540 p).subtype := RingHom.ext hθ
    have aux_sym_7047 : ι ∘ ![j₁, j₂] = ![aux_sym_10519 τ₁, aux_sym_10519 τ₂] := by
      funext i
      fin_cases i <;> simp [hj₁, hj₂]
    simp only [hc]
    rw [MvPolynomial.eval₂_comp_left, hcomp, aux_sym_7047, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C,
      ← hPe k τ₁ τ₂]
    simp
    rfl
  set d := S.card with hd
  have hcard : Multiset.card s = d := by simp [hs, hd]
  set Q : Polynomial L :=
    ∑ k ∈ Finset.range (d + 1), Polynomial.C (c k) * Polynomial.X ^ (d - k) with hQ
  have h_step_25853 : Q.map ι = (s.map fun x => Polynomial.X - Polynomial.C x).prod := by
    rw [Multiset.prod_X_sub_X_eq_sum_esymm, hcard, hQ, Polynomial.map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X, h_step_47313]
    simp [Polynomial.C_mul, mul_assoc]
  have h_step_7442 : Q.Monic := by
    have hm : (Q.map ι).Monic := by
      rw [h_step_25853]
      exact Polynomial.monic_multiset_prod_of_monic _ _ fun x _ => Polynomial.monic_X_sub_C x
    have hl := Polynomial.leadingCoeff_map_of_injective hinj Q
    rw [Polynomial.Monic] at hm ⊢
    rw [hm] at hl
    exact (map_eq_one_iff ι hinj).mp hl.symm
  have h_step_21559 : Q.natDegree = d := by
    rw [← Polynomial.natDegree_map_eq_of_injective hinj, h_step_25853,
      Polynomial.natDegree_multiset_prod_X_sub_C_eq_card, hcard]
  have hcoeff : ∀ k ≤ d, Q.coeff k = c (d - k) := by
    intro k hk
    rw [hQ, Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single (d - k)]
    · simp [Nat.sub_sub_self hk]
    · intro b hb aux_sym_8036
      rw [Finset.mem_range] at hb
      rw [ite_eq_right_iff]
      intro h
      omega
    · intro h
      rw [Finset.mem_range] at h
      omega
  have aux_sym_5102 : Q.eval ρ = 0 := by
    apply hinj
    have hmem : ι ρ ∈ s := by
      rw [hρ, hs]
      exact Multiset.mem_map_of_mem _ (by simp [hS, hψ])
    have hdvd : Polynomial.X - Polynomial.C (ι ρ) ∣
        (s.map fun x => Polynomial.X - Polynomial.C x).prod :=
      Multiset.dvd_prod (Multiset.mem_map_of_mem _ hmem)
    rw [map_zero, ← Polynomial.eval₂_at_apply, ← Polynomial.eval_map, h_step_25853]
    exact Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero hdvd (by simp)
  have hM : min 0 (aux_sym_7900 w j₁ : ℝ) + min 0 (aux_sym_7900 w j₂ : ℝ) ≤ 0 := by
    linarith [min_le_left 0 (aux_sym_7900 w j₁ : ℝ), min_le_left 0 (aux_sym_7900 w j₂ : ℝ)]
  have hB : auxDef_9287 p A w j₁ j₂ ≤ 0 := by
    unfold auxDef_9287
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hM
  refine le_of_number_field_poly_lem_13 w Q h_step_7442 _ hB ?_ ρ aux_sym_5102
  intro k hk
  rw [h_step_21559] at hk ⊢
  rw [hcoeff k hk.le]
  have h1 := mvpoly_eval_le_of_number_field_lem w θ (of_ring_hom_prime_lem θ)
    (MvPolynomial.C ((-1) ^ (d - k)) * P (d - k)) ((d - k) * A / p)
    ((MvPolynomial.degreeOf_C_mul_le _ _ _).trans (hP₀ _))
    ((MvPolynomial.degreeOf_C_mul_le _ _ _).trans (hP₁ _)) j₁ j₂
  refine le_trans ?_ h1
  unfold auxDef_9287
  have hle : ((((d - k) * A / p : ℕ)) : ℝ) ≤ ((d - k : ℕ) : ℝ) * (A / p : ℝ) := by
    calc ((((d - k) * A / p : ℕ)) : ℝ) ≤ (((d - k) * A : ℕ) : ℝ) / p := Nat.cast_div_le
      _ = ((d - k : ℕ) : ℝ) * (A / p : ℝ) := by push_cast; ring
  rw [← mul_assoc]
  exact mul_le_mul_of_nonpos_right hle hM

end AuxNs3019
