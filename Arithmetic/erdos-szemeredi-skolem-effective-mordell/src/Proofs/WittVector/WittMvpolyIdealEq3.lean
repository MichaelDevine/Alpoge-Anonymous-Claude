module
public import Proofs.MvPolynomial.MvpolySubmoduleIdeal30
public import Foundations.WittVector.WittMvpolyPoly2

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs191
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial

theorem witt_eq_of_prime_lem_3 {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R] [CharP R p]
    (w : WittVector p R) (c : ℕ) :
    ∃ z : WittVector p R, (WittVector.verschiebung w) ^ c = (⇑WittVector.verschiebung)^[c] z := by
  induction c with
  | zero => exact ⟨1, by simp⟩
  | succ c ih =>
    obtain ⟨z, hz⟩ := ih
    refine ⟨(⇑WittVector.frobenius)^[1] z * (⇑WittVector.frobenius)^[c] w, ?_⟩
    rw [pow_succ, hz]
    have h1 : WittVector.verschiebung w = (⇑WittVector.verschiebung)^[1] w := rfl
    rw [h1, WittVector.iterate_verschiebung_mul]

theorem aux_lem_11268 : idealPrimeCoeffDef := by
  intro p _ ι _ _ dep i i' e j hj h_step_48618
  set x₀ : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) dep := X (⟨(i, 0), lt_of_le_of_lt (Nat.zero_le j) hj⟩ : aux_sym_384 dep) with hx₀
  set U := aux_sym_3790 p dep (aux_sym_1256.aux_sym_7932 p) i with hU
  set U' := aux_sym_3790 p dep (aux_sym_1256.aux_sym_7932 p) i' with hU'
  set a := WittVector.teichmuller p x₀ with ha
  set b := U - a with hb
  have h_step_23455 : U.coeff 0 = x₀ := by
    simp [hU, aux_sym_3790, WittVector.coeff_mk, lt_of_le_of_lt (Nat.zero_le j) hj, hx₀]
  have aux_sym_989 : ∀ k < 1, b.coeff k = 0 := by
    intro k hk
    obtain rfl : k = 0 := by omega
    have h := WittVector.add_coeff_zero b a
    rw [hb, sub_add_cancel, h_step_23455, ha, WittVector.teichmuller_coeff_zero] at h
    rw [hb]
    linear_combination -h
  have h_step_35645 : b = WittVector.verschiebung (b.shift 1) := WittVector.eq_iterate_verschiebung aux_sym_989
  obtain ⟨z, hz⟩ := witt_eq_of_prime_lem_3 (b.shift 1) (j + 1)
  have h_step_44532 : WittVector.truncate (j + 1) b ^ (j + 1) = 0 := by
    rw [← map_pow, h_step_35645, hz]
    exact (WittVector.mem_ker_truncate (j + 1) _).2 fun k hk =>
      WittVector.iterate_verschiebung_coeff_eq_zero _ hk
  have hmem : WittVector.truncate (j + 1) U ^ e ∈
      Ideal.span {WittVector.truncate (j + 1) a ^ (e - j)} := by
    have hsplit : WittVector.truncate (j + 1) U =
        WittVector.truncate (j + 1) a + WittVector.truncate (j + 1) b := by
      rw [← map_add, hb, add_sub_cancel]
    have hk : e - j + (j + 1) ≤ e + 1 := by omega
    have hb' : WittVector.truncate (j + 1) b ^ (j + 1) ∈
        Ideal.span {WittVector.truncate (j + 1) a ^ (e - j)} := by
      rw [h_step_44532]; exact Ideal.zero_mem _
    rw [hsplit]
    exact Ideal.add_pow_mem_of_pow_mem_of_le _ (Ideal.subset_span rfl) hb' hk
  obtain ⟨Y, hY⟩ := Ideal.mem_span_singleton'.1 hmem
  obtain ⟨Z, aux_sym_5944⟩ := WittVector.truncate_surjective (p := p) (n := j + 1) (R := AuxStruct4 (aux_sym_1256.aux_sym_7932 p) dep) (Y * WittVector.truncate (j + 1) U')
  have key : WittVector.truncate (j + 1) (U ^ e * U') = WittVector.truncate (j + 1) (a ^ (e - j) * Z) := by
    rw [map_mul, map_mul, map_pow, map_pow, ← hY, aux_sym_5944]; ring
  have hc : (U ^ e * U').coeff j = (a ^ (e - j) * Z).coeff j := by
    have h := congrArg (TruncatedWittVector.coeff (⟨j, Nat.lt_succ_self j⟩ : Fin (j + 1))) key
    simpa only [WittVector.coeff_truncate] using h
  rw [hc, ha, ← map_pow, aux_sym_6310.witt_coeff_eq_lem_31]
  refine Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton.2 ⟨1, ?_⟩)
  rw [mul_one, ← pow_mul]

end aux_sym_5167.AuxNs191
