import Proofs.MvPolynomial.MvpolyDetLinearMap3

open MvPolynomial Finsupp
noncomputable section
namespace aux_sym_5167.aux_sym_9444
open aux_sym_4249.AuxNs4096.aux_sym_9450

private def auxDef_6143 (m : ℕ) : aux_sym_384 (auxDef_2553 1 (m + 1)) := ⟨(0, 0), Nat.succ_pos m⟩

private theorem aux_eq_lem_8244 {m : ℕ} {v : aux_sym_384 (auxDef_2553 1 (m + 1))} (h : v.1.2 = 0) : v = auxDef_6143 m := by
  obtain ⟨⟨l, j⟩, aux_sym_6589⟩ := v
  simp only at h
  subst h
  obtain rfl : l = 0 := Subsingleton.elim _ _
  rfl

private theorem poly_coeff_lem_13 {K : Type} [Field K] (m : ℕ) (g : Polynomial K) (k : ℕ) :
    (Polynomial.aeval (X (auxDef_6143 m) : AuxStruct4 K (auxDef_2553 1 (m + 1))) g).coeff (single (auxDef_6143 m) k) = g.coeff k := by
  induction g using Polynomial.induction_on' with
  | add f g hf hg =>
    simp only [map_add, AddMonoidAlgebra.coeff_add, Pi.add_apply, Finsupp.coe_add, hf, hg, Polynomial.coeff_add]
  | monomial n a =>
    rw [Polynomial.aeval_monomial, algebraMap_eq, X_pow_eq_monomial, C_mul_monomial, coeff_monomial,
      Polynomial.coeff_monomial, mul_one]
    exact if_congr (Finsupp.single_injective _).eq_iff rfl rfl

private theorem eq_of_prime_lem_142 (p : ℕ) [Fact p.Prime] (m k : ℕ) :
    aux_sym_377 p 1 (single (auxDef_6143 m) k) = k / (p : ℝ) ^ m := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  rw [aux_sym_377, weight_single, aux_sym_3308, nsmul_eq_mul, Pi.one_apply, one_mul]
  simp only [auxDef_6143, auxDef_2553, zero_add, pow_succ]
  field_simp

theorem aux_lem_7128 : primeDef_78 := by
  intro p _ K _ _ m B θ R hB hθ hR aux_sym_8921 hind
  set v0 := auxDef_6143 m
  set f : Polynomial K := MvPolynomial.aeval (fun _ => Polynomial.X) R with h_step_3303
  have h_step_50592 : Polynomial.aeval (X v0 : AuxStruct4 K (auxDef_2553 1 (m + 1))) f = R := by
    have := hom_congr_vars (f₁ := ((Polynomial.aeval (X v0 : AuxStruct4 K (auxDef_2553 1 (m + 1)))).comp
      (MvPolynomial.aeval fun _ => Polynomial.X) : AuxStruct4 K (auxDef_2553 1 (m + 1)) →ₐ[K] AuxStruct4 K (auxDef_2553 1 (m + 1))).toRingHom)
      (f₂ := RingHom.id _) (p₁ := R) (p₂ := R) (by ext; simp) (fun i hi _ => ?_) rfl
    · simpa [h_step_3303] using this
    · have hi' : i.1.2 = 0 := (mem_supported.1 hR) hi
      rw [aux_eq_lem_8244 hi']
      simp [v0]
  by_contra aux_sym_8036
  have hf : f ≠ 0 := fun h => aux_sym_8036 (by rw [← h_step_50592, h, map_zero])
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have hq : (0 : ℝ) < (p : ℝ) ^ m := by positivity
  have h_step_2615 : (f.natDegree : ℝ) ≤ (p : ℝ) ^ m * (B * θ) := by
    have hmem : single v0 f.natDegree ∈ R.support := by
      rw [MvPolynomial.mem_support_iff, ← h_step_50592, poly_coeff_lem_13]
      exact Polynomial.leadingCoeff_ne_zero.2 hf
    have := ((mem_restrictSupport_iff _).1 aux_sym_8921) hmem
    rw [Set.mem_ofPred_eq, eq_of_prime_lem_142, div_le_iff₀ hq] at this
    linarith
  set k : ℕ := ⌊(p : ℝ) ^ m * θ⌋₊ + 1 with h_step_51917
  have hk : (p : ℝ) ^ m * θ < k := by rw [h_step_51917, Nat.cast_add_one]; exact Nat.lt_floor_add_one _
  have hdvd : ∀ i : Fin (B + 1), (Polynomial.X - Polynomial.C ((i : ℕ) : K)) ^ k ∣ f := by
    intro i
    have hi := hind (fun _ => ((i : ℕ) : ℤ)) fun _ => ⟨by positivity, by exact_mod_cast Nat.lt_succ_iff.1 i.2⟩
    rw [submoduleComapDef, Submodule.mem_comap] at hi
    have aux_sym_6778 : aux_sym_79 _ K (wittDef_21 p K fun _ => ((i : ℕ) : ℤ)) R =
        Polynomial.aeval (X v0 : AuxStruct4 K (auxDef_2553 1 (m + 1))) (Polynomial.taylor ((i : ℕ) : K) f) := by
      rw [← h_step_50592, ← Polynomial.aeval_algHom_apply, Polynomial.taylor_apply, Polynomial.aeval_comp]
      refine congrArg (Polynomial.aeval · f) ?_
      have hc : (wittDef_21 p K (fun _ : Fin 1 => ((i : ℕ) : ℤ)) 0).coeff 0 = ((i : ℕ) : K) := by
        rw [wittDef_21]
        exact (map_intCast (WittVector.constantCoeff (p := p) (R := K)) _).trans (by push_cast; rfl)
      rw [aux_sym_79, ev, aeval_X]
      change ((aux_sym_3628.map (C : K →+* AuxStruct4 K (auxDef_2553 1 (m + 1))) (wittDef_21 p K fun _ => ((i : ℕ) : ℤ)) +
        aux_sym_3790 p (auxDef_2553 1 (m + 1)) K : aux_sym_3628 p (Fin 1) (AuxStruct4 K (auxDef_2553 1 (m + 1)))) 0).coeff 0 = _
      rw [Pi.add_apply, WittVector.add_coeff_zero, aux_sym_3628.map, WittVector.map_coeff, hc, Polynomial.aeval_add,
        Polynomial.aeval_X, Polynomial.aeval_C, algebraMap_eq,
        add_comm (C ((i : ℕ) : K))]
      rfl
    rw [AlgHom.toLinearMap_apply, aux_sym_6778] at hi
    have hT : Polynomial.taylor ((i : ℕ) : K) f ≠ 0 := mt (Polynomial.taylor_eq_zero _ _).1 hf
    have h_step_5457 : k ≤ f.rootMultiplicity ((i : ℕ) : K) := by
      rw [Polynomial.rootMultiplicity_eq_natTrailingDegree, ← Polynomial.taylor_apply]
      have hmem : single v0 (Polynomial.taylor ((i : ℕ) : K) f).natTrailingDegree ∈
          (Polynomial.aeval (X v0 : AuxStruct4 K (auxDef_2553 1 (m + 1))) (Polynomial.taylor ((i : ℕ) : K) f)).support := by
        rw [MvPolynomial.mem_support_iff, poly_coeff_lem_13]
        exact mt Polynomial.trailingCoeff_eq_zero.1 hT
      have := ((mem_restrictSupport_iff _).1 hi) hmem
      rw [Set.mem_ofPred_eq, eq_of_prime_lem_142, lt_div_iff₀ hq] at this
      exact Nat.succ_le_of_lt ((Nat.floor_lt (by positivity)).2 (by linarith))
    exact (pow_dvd_pow _ h_step_5457).trans (Polynomial.pow_rootMultiplicity_dvd f _)
  have aux_sym_8200 : ∏ i : Fin (B + 1), (Polynomial.X - Polynomial.C ((i : ℕ) : K)) ^ k ∣ f := by
    refine Fintype.prod_dvd_of_coprime (fun a b hab => ?_) hdvd
    refine IsCoprime.pow (Polynomial.pairwise_coprime_X_sub_C (s := fun i : Fin (B + 1) => ((i : ℕ) : K))
      (fun a b h => ?_) hab)
    have := (CharP.natCast_eq_natCast K p).1 h
    exact Fin.ext (Nat.ModEq.eq_of_lt_of_lt this (by omega) (by omega))
  have hle := Polynomial.natDegree_le_of_dvd aux_sym_8200 hf
  rw [Polynomial.natDegree_prod_of_monic _ _ fun i _ => (Polynomial.monic_X_sub_C _).pow k] at hle
  simp only [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hle
  have hle' : ((B + 1 : ℕ) : ℝ) * k ≤ f.natDegree := by exact_mod_cast hle
  have h_step_5445 : 0 ≤ (p : ℝ) ^ m * θ := by positivity
  push_cast at hle'
  nlinarith

end aux_sym_5167.aux_sym_9444
