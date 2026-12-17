import Proofs.MvPolynomial.MvpolyMatrixDet56
import Proofs.MvPolynomial.MvpolyMatrixSubmodule19
import Proofs.NumberField.NumberFieldMvpolyPoly38
set_option autoImplicit false

namespace aux_sym_7646.E
open MvPolynomial

attribute [local irreducible] finsetSumDef_19 aux_sym_6299 sumDef_192

theorem aux_lem_32767 : AuxStruct3 → AuxStruct338 → matrixCoeffDef_3 := by
  intro o e
  have aux_sym_1945 : Computable fun σ : ℕ => (σ + 1) * (σ + 1) := ((e.fld_1204 _ _).2 Computable.succ Computable.succ).2.1
  have aux_sym_10311 : Computable fun σ : ℕ => (σ + 1) ^ ((σ + 1) * (σ + 1)) := ((e.fld_1204 _ _).2 Computable.succ aux_sym_1945).2.2.1
  refine ⟨fun σ => (σ + 1) ^ ((σ + 1) * (σ + 1)) * (σ + 1) ^ ((σ + 1) * (σ + 1)) + 1, Computable.succ.comp ((e.fld_1204 _ _).2 aux_sym_10311 aux_sym_10311).2.1, ?_⟩
  intro σ s N n d a b K _ _ F le _ hF H H1
  have d0 := hF.pos
  have H0 := zero_le_one.trans H1
  have aux_sym_5336 : (s + 1) * d ≤ (σ + 1) * (σ + 1) := Nat.mul_le_mul (by omega) (by omega)
  have aux_sym_5555 : (d + 1) ^ ((s + 1) * N) ≤ (σ + 1) ^ ((σ + 1) * (σ + 1)) :=
    (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right σ.succ_pos (Nat.mul_le_mul (by omega) (by omega)))
  have aux_sym_3657 : N ^ ((s + 1) * d) ≤ (σ + 1) ^ ((σ + 1) * (σ + 1)) := (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right σ.succ_pos aux_sym_5336)
  have aux_sym_9236 : (s + 1) * d ≤ (σ + 1) ^ ((σ + 1) * (σ + 1)) := aux_sym_5336.trans (Nat.lt_pow_self (by omega)).le
  have aux_sym_4183 : Fintype.card (finsetSumDef_19 s N d) ≤ (σ + 1) ^ ((σ + 1) * (σ + 1)) := (Fintype.card_coe _).le.trans ((MvpolyMatrixNs18.card s N d).trans aux_sym_5555)
  beta_reduce
  generalize (σ + 1) ^ ((σ + 1) * (σ + 1)) = A at aux_sym_5555 aux_sym_3657 aux_sym_9236 aux_sym_4183
  have c1 : (1 : ℝ) ≤ (A * A + 1 : ℕ) := Nat.one_le_cast.2 (Nat.succ_pos _)
  refine ⟨fun g h1 h2 α => ⟨(o.aux_sym_6299 s N K F).2.2.2.2.2.2.2.2.1 (integralClosure ℤ K).toSubring g (fun α => (h1 α).1) (fun i j => (h2 i j).1) α, fun ι => ?_⟩, fun h => ?_⟩
  · obtain ⟨m1, -, -, -, aux_sym_1112⟩ := (o.aux_sym_6299 s N K F).2.2.2.2.2.1 ℂ ι
    rw [← coeff_map, m1]
    exact (MvpolyMatrixNs18.aux_sym_60 (aux_sym_1112 d hF.aux_sym_3079) H0 (fun α => by rw [coeff_map]; exact (h1 α).2 ι) (fun i j => (h2 i j).2 ι) α).trans
      (NumberFieldMvpolyNs8.up H1 (Nat.cast_le.2 ((Nat.mul_le_mul aux_sym_5555 aux_sym_3657).trans (Nat.le_succ _))) (Nat.succ_le_succ (aux_sym_9236.trans (Nat.le_mul_self A))))
  choose u u0 u1 aux_sym_8753 using fun α : finsetSumDef_19 s N d => (h α.1).1
  have t1 := NumberFieldMvpolyNs8.card_prod_le_lem_6 u1
  refine ⟨∏ α, u α, Finset.prod_pos fun α _ => u0 α, t1.trans ((one_mul _).ge.trans (NumberFieldMvpolyNs8.up H1 c1 (aux_sym_4183.trans ((Nat.le_mul_self A).trans (Nat.le_succ _))))), fun α => ?_⟩
  rw [coeff_C_mul]
  refine ⟨?_, fun ι => ?_⟩
  · by_cases m : α ∈ finsetSumDef_19 s N d
    · obtain ⟨w, hw⟩ := (Finset.dvd_prod_of_mem u (Finset.mem_univ ⟨α, m⟩)).trans (dvd_pow_self _ (Nat.mul_pos s.succ_pos d0).ne')
      have q := (aux_sym_8753 ⟨α, m⟩).nsmul w
      rwa [nsmul_eq_mul, ← mul_assoc, ← Nat.cast_mul, mul_comm w, ← hw, Nat.cast_pow] at q
    · rw [notMem_support_iff.1 fun z => m (hF.aux_sym_3079 z), mul_zero]
      exact isIntegral_zero
  · rw [map_mul, map_pow, map_natCast, norm_mul, norm_pow, Complex.norm_natCast]
    refine (mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) t1 _) ((h α).2 ι) (norm_nonneg _) (by positivity)).trans ?_
    rw [← pow_mul, ← pow_succ]
    exact (one_mul _).ge.trans (NumberFieldMvpolyNs8.up H1 c1 (Nat.succ_le_succ (Nat.mul_le_mul aux_sym_4183 aux_sym_9236)))

end aux_sym_7646.E
