module
public import Proofs.MvPolynomial.MvpolyPolyDet
public import Proofs.WittVector.WittMvpolyFinrankLt

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs191.aux_sym_9507
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial

theorem sum_mem_of_mvpoly_finset_lem_7 {σ R ι : Type} [CommSemiring R] {w : σ → ℝ} {m : ℝ} (s : Finset ι)
    (φ : ι → MvPolynomial σ R) (h : ∀ i ∈ s, (φ i).IsWeightedHomogeneous w m) :
    (∑ i ∈ s, φ i).IsWeightedHomogeneous w m := by
  classical
  intro d hd
  rw [MvPolynomial.coeff_sum] at hd
  obtain ⟨i, hi, aux_sym_8036⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd
  exact h i hi aux_sym_8036

theorem of_mvpoly_lem_38 {σ R : Type} [CommRing R] {w : σ → ℝ} {m : ℝ} {φ ψ : MvPolynomial σ R}
    (hφ : φ.IsWeightedHomogeneous w m) (hψ : ψ.IsWeightedHomogeneous w m) :
    (φ - ψ).IsWeightedHomogeneous w m := by
  intro d hd
  rw [MvPolynomial.coeff_sub] at hd
  by_cases h : φ.coeff d = 0
  · rw [h, zero_sub, neg_ne_zero] at hd
    exact hψ hd
  · exact hφ h

theorem of_mvpoly_lem_312 {σ R : Type} [CommSemiring R] {w : σ → ℝ} {m m' : ℝ}
    {φ : MvPolynomial σ R} (h : φ.IsWeightedHomogeneous w m) (e : m = m') : φ.IsWeightedHomogeneous w m' :=
  e ▸ h

theorem aux_eq_lem_9239 (a b : ℕ) (i : Fin 2) : auxDef_10857 a b i = (aux_sym_5167.AuxNs191.wt a b i : ℝ) := by
  fin_cases i <;> simp [auxDef_10857, aux_sym_5167.AuxNs191.wt]

theorem eq_of_prime_lem_66 (p : ℕ) [Fact p.Prime] (a b : ℕ) (i : Fin 2) :
    auxDef_10857 a b i * aux_sym_3308 p (aux_sym_3836 i 0) = (aux_sym_5167.AuxNs191.wt a b i : ℝ) / p := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have hd : aux_sym_3308 p (aux_sym_3836 i 0) = (p : ℝ) ^ (0 + 1) / (p : ℝ) ^ 2 := rfl
  rw [hd, zero_add, pow_one, aux_eq_lem_9239]
  field_simp <;> ring

theorem eq_of_prime_lem_121 (p : ℕ) [Fact p.Prime] (a b : ℕ) (i : Fin 2) :
    auxDef_10857 a b i * aux_sym_3308 p (aux_sym_3836 i 1) = (aux_sym_5167.AuxNs191.wt a b i : ℝ) := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have hd : aux_sym_3308 p (aux_sym_3836 i 1) = (p : ℝ) ^ 2 / (p : ℝ) ^ 2 := rfl
  rw [hd, div_self (pow_ne_zero 2 hp), mul_one, aux_eq_lem_9239]

theorem finsupp_of_prime_lem (p : ℕ) [Fact p.Prime] (a b : ℕ) (m : Fin 2 →₀ ℕ) :
    Finsupp.weight (fun v : aux_sym_384 aux_decl_560 => auxDef_10857 a b v.1.1 * aux_sym_3308 p v) (m.mapDomain fun i => aux_sym_3836 i 0) =
      (Finsupp.weight (aux_sym_5167.AuxNs191.wt a b) m : ℝ) / p := by
  refine Finsupp.induction_linear m ?_ ?_ ?_
  · simp
  · intro f g hf hg
    rw [Finsupp.mapDomain_add, map_add, map_add, hf, hg, Nat.cast_add, add_div]
  · intro i k
    rw [Finsupp.mapDomain_single, Finsupp.weight_single, Finsupp.weight_single]
    have h : auxDef_10857 a b (aux_sym_3836 i 0).1.1 * aux_sym_3308 p (aux_sym_3836 i 0) = (aux_sym_5167.AuxNs191.wt a b i : ℝ) / p :=
      eq_of_prime_lem_66 p a b i
    simp only [smul_eq_mul, nsmul_eq_mul, Nat.cast_mul]
    rw [h]
    ring

theorem of_prime_lem_35 {p : ℕ} [Fact p.Prime] (a b e : ℕ) {f : aux_sym_7579 p}
    (hf : f.IsWeightedHomogeneous (aux_sym_5167.AuxNs191.wt a b) e) :
    (lo p f).IsWeightedHomogeneous (fun v : aux_sym_384 aux_decl_560 => auxDef_10857 a b v.1.1 * aux_sym_3308 p v) ((e : ℝ) / p) := by
  classical
  rw [f.as_sum, map_sum]
  refine sum_mem_of_mvpoly_finset_lem_7 _ _ fun m hm => ?_
  rw [lo, rename_monomial]
  refine isWeightedHomogeneous_monomial _ _ _ ?_
  rw [finsupp_of_prime_lem, hf (mem_support_iff.1 hm)]

theorem of_prime_lem_110 (p : ℕ) [Fact p.Prime] (a b : ℕ) :
    (aux_sym_9454 p a b).IsWeightedHomogeneous (fun v : aux_sym_384 aux_decl_560 => auxDef_10857 a b v.1.1 * aux_sym_3308 p v) ((a : ℝ) + b) := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have t1 := ((isWeightedHomogeneous_C (fun v : aux_sym_384 aux_decl_560 => auxDef_10857 a b v.1.1 * aux_sym_3308 p v) (b : aux_sym_7328 p)).mul
    ((isWeightedHomogeneous_X (aux_sym_7328 p) (fun v : aux_sym_384 aux_decl_560 => auxDef_10857 a b v.1.1 * aux_sym_3308 p v) (aux_sym_3836 1 0)).pow p)).mul
    (isWeightedHomogeneous_X (aux_sym_7328 p) (fun v : aux_sym_384 aux_decl_560 => auxDef_10857 a b v.1.1 * aux_sym_3308 p v) (aux_sym_3836 0 1))
  have t2 := ((isWeightedHomogeneous_C (fun v : aux_sym_384 aux_decl_560 => auxDef_10857 a b v.1.1 * aux_sym_3308 p v) (a : aux_sym_7328 p)).mul
    ((isWeightedHomogeneous_X (aux_sym_7328 p) (fun v : aux_sym_384 aux_decl_560 => auxDef_10857 a b v.1.1 * aux_sym_3308 p v) (aux_sym_3836 0 0)).pow p)).mul
    (isWeightedHomogeneous_X (aux_sym_7328 p) (fun v : aux_sym_384 aux_decl_560 => auxDef_10857 a b v.1.1 * aux_sym_3308 p v) (aux_sym_3836 1 1))
  have h0 : (aux_sym_5167.AuxNs191.wt a b 0 : ℝ) = a := by simp [aux_sym_5167.AuxNs191.wt]
  have h1 : (aux_sym_5167.AuxNs191.wt a b 1 : ℝ) = b := by simp [aux_sym_5167.AuxNs191.wt]
  have e1 : (0 : ℝ) + p • (auxDef_10857 a b 1 * aux_sym_3308 p (aux_sym_3836 1 0)) + auxDef_10857 a b 0 * aux_sym_3308 p (aux_sym_3836 0 1) = a + b := by
    rw [eq_of_prime_lem_66, eq_of_prime_lem_121, nsmul_eq_mul, h0, h1]
    field_simp <;> ring
  have e2 : (0 : ℝ) + p • (auxDef_10857 a b 0 * aux_sym_3308 p (aux_sym_3836 0 0)) + auxDef_10857 a b 1 * aux_sym_3308 p (aux_sym_3836 1 1) = a + b := by
    rw [eq_of_prime_lem_66, eq_of_prime_lem_121, nsmul_eq_mul, h0, h1]
    field_simp <;> ring
  unfold aux_sym_9454
  exact of_mvpoly_lem_38 (of_mvpoly_lem_312 t1 e1) (of_mvpoly_lem_312 t2 e2)

theorem aux_lem_32317 : primeDef_175 := by
  intro p _ a b E Q hQ
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have hh : (aux_sym_240 p a b Q).IsWeightedHomogeneous (fun v : aux_sym_384 aux_decl_560 => auxDef_10857 a b v.1.1 * aux_sym_3308 p v) ((E : ℝ) / p) := by
    rw [aux_sym_240, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_eq_sum_range]
    refine sum_mem_of_mvpoly_finset_lem_7 _ _ fun j _ => ?_
    by_cases hj : p * (a + b) * j ≤ E
    · have e : ((E - p * (a + b) * j : ℕ) : ℝ) / p + j • ((a : ℝ) + b) = (E : ℝ) / p := by
        rw [Nat.cast_sub hj, nsmul_eq_mul]
        push_cast
        field_simp <;> ring
      rw [← e]
      exact (of_prime_lem_35 a b _ (hQ j).1).mul ((of_prime_lem_110 p a b).pow j)
    · rw [(hQ j).2 (not_le.1 hj), map_zero, zero_mul]
      intro d hd
      exact absurd (by simp) hd
  exact aux_sym_6919.2 fun m hm => (hh (mem_support_iff.1 hm)).le

end aux_sym_5167.AuxNs191.aux_sym_9507
