import Proofs.Matrix.MatrixLinearMapSubringEq
import Proofs.Matrix.MatrixLocalRingSubringMem

namespace AuxNs4304

open AuxNs2092.K AuxNs2092.K.aux_sym_6445 Matrix

variable {g h k j n r s t t' : ℕ} {W : Matrix (Fin h) (Fin h) ℂ} {κ ν ν' : ℂ} {R : Subring ℂ} {x z : V (Fin h)}
  {B B' : V (Fin h) → V (Fin h) → ℝ} {F G : V (Fin h) → ℂ} {v w : V (Fin h) →ₗ[ℝ] V (Fin h)}

theorem AuxNs1135.aux_lem_535 [IsLocalRing R] (hF : AuxNs1135 W R r t B F) (hW : aux_sym_4990 W) (b : AuxNs154 r W κ R) (hr : 2 ≤ r)
    (ht : Even (t + r)) (hB : ∀ a c, B a c = ((r ^ j) ^ 2 : ℕ) * sym a c)
    (hz : AuxNs48 R (complexDef_335 W κ (r ^ 2) z) ν) : F z / ν ^ (r ^ j) ^ 2 ∈ R := by
  have r₀ : r ≠ 0 := by omega
  have r₁ : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.2 r₀
  have r₂ : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.2 r₀
  have n₁ : ((r ^ j : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (pow_ne_zero _ r₀)
  have : NeZero (r ^ 2 * r ^ j) := ⟨by positivity⟩
  obtain ⟨G, hG⟩ : ∃ G : V (Fin h) → ℂ, G = fun x => F (((r ^ j : ℕ) : ℝ)⁻¹ • x) := ⟨_, rfl⟩
  have aux_sym_5811 : aux_sym_8435 W 1 G := by
    obtain ⟨f, f₁, f₂⟩ := hF.aux_lem_16439 hW hB
    refine ⟨fun w => f (((r ^ j : ℕ) : ℂ)⁻¹ • w), by fun_prop, fun x => ?_⟩
    simp only [hG, f₂, complex_eq_lem_304, Prod.smul_fst, complex_eq_lem_32, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      Complex.ofReal_inv, Complex.ofReal_natCast]
    congr 2
    push_cast
    field_simp
  have period : ∀ l, S (((r ^ 2 * r ^ j : ℕ) : ℤ) • l) G = G := fun l => funext fun x => by
    have e : ((r ^ j : ℕ) : ℝ)⁻¹ • aux_sym_5846 (((r ^ 2 * r ^ j : ℕ) : ℤ) • l) = r ^ 2 • aux_sym_5846 l := by
      rw [aux_eq_lem_10001, Int.cast_natCast, Nat.cast_mul, mul_comm, mul_smul, inv_smul_smul₀ n₁, Nat.cast_smul_eq_nsmul]
    have p := hF.period l (((r ^ j : ℕ) : ℝ)⁻¹ • x)
    have e' : B (r ^ 2 • aux_sym_5846 l) (((r ^ j : ℕ) : ℝ)⁻¹ • x) = sym (aux_sym_5846 (((r ^ 2 * r ^ j : ℕ) : ℤ) • l)) x := by
      rw [hB, aux_eq_lem_10001, ← Nat.cast_smul_eq_nsmul ℝ, aux_eq_lem_6377, aux_eq_lem_6377, aux_eq_lem_9227]
      push_cast
      field_simp
    obtain ⟨k, hk⟩ : Even (t + (r ^ 2 * r ^ j) ^ 2) := by
      rw [← pow_add, ← pow_mul]
      simpa [Nat.even_add, Nat.even_pow] using ht
    simp only [S, hG, Pi.smul_apply, smul_eq_mul, aux_sym_79, smul_add, Complex.ofReal_one, one_mul]
    rw [e, ← e', p, ← aux_lem_5761, aux_lem_4512, ← mul_assoc, ← aux_lem_32162, eq_of_complex_lem_13 (t := 0) (k * (l.1 ⬝ᵥ l.2)), aux_eq_lem_5043,
      one_mul]
    have hk' : (t : ℂ) + (r ^ 2 * r ^ j) ^ 2 = k + k := by exact_mod_cast hk
    simp only [Prod.smul_fst, Prod.smul_snd, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    push_cast
    linear_combination (l.1 ⬝ᵥ l.2 : ℤ) * hk'
  have e := congrFun (complex_card_eq_lem_9 (m := r ^ 2 * r ^ j) (F := G)) (r ^ j • z)
  rw [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← inv_mul_eq_iff_eq_mul₀ (by simp [r₀]),
    show G (r ^ j • z) = F z by rw [hG, ← Nat.cast_smul_eq_nsmul ℝ]; exact congrArg F (inv_smul_smul₀ n₁ z)] at e
  have inv : ((r ^ 2 * r ^ j : ℕ) : ℂ)⁻¹ ∈ R := by
    simpa [← inv_pow] using R.mul_mem (R.pow_mem b.1 j) (R.pow_mem b.1 2)
  rw [← e, mul_div_assoc, Finset.sum_div]
  refine R.mul_mem (by simpa [mul_comm, mul_pow] using R.mul_mem (R.pow_mem inv h) (R.pow_mem inv h))
    (R.sum_mem fun c _ => ?_)
  obtain ⟨a, ha⟩ := complex_eq_lem_450 hW aux_sym_5811 period c
  obtain ⟨l, y, hy, one⟩ := b.aux_lem_47 (aux_lem_7882 c)
  have u : IsRat (aux_decl_185 r l) := aux_lem_30127 (aux_lem_4014 l) r₀
  have h₁ : P c G (aux_decl_185 r l) ∈ R := by
    rw [P, Finset.sum_apply]
    refine R.sum_mem fun d _ => R.mul_mem (by simpa using b.aux_mem_lem_353 (aux_lem_7882 c) (aux_lem_4014 _) (-2))
      (R.mul_mem (by simpa using b.2.1 ((up d).1 ⬝ᵥ (up d).2 : ℤ))
        (R.mul_mem (by simpa using b.aux_mem_lem_353 (aux_lem_4014 _) u 1) ?_))
    rw [hG]
    convert hF.value (j + 1) (l + (r : ℤ) • up d) using 2
    rw [aux_decl_185, aux_decl_185, aux_lem_8507, aux_eq_lem_10001, Int.cast_natCast, pow_succ r j, Nat.cast_mul, mul_inv, mul_smul,
      smul_add (r : ℝ)⁻¹, inv_smul_smul₀ r₁]
  convert R.mul_mem (R.mul_mem (R.mul_mem hy (b.aux_mem_lem_353 (aux_lem_7882 c) u (-1))) h₁)
    (b.aux_mem_lem_1825 hW hr hz j (up c)) using 1
  have h₂ : ex ((-1 : ℤ) * sym (aux_sym_283 c) (aux_decl_185 r l)) * ex ((1 : ℝ) * sym (aux_sym_283 c) (aux_decl_185 r l)) = 1 := by
    simp [← aux_lem_32162, aux_eq_lem_5043]
  rw [ha, complexDef_335, show aux_decl_185 (r ^ 2 * r ^ j) (up c) = aux_sym_283 c from (aux_sym_10726 c).symm]
  simp only [Pi.smul_apply, smul_eq_mul]
  generalize aux_sym_79 1 (aux_sym_283 c) (aux_sym_4578 W) (r ^ j • z) = T
  rw [aux_sym_79, add_comm _ (aux_sym_283 c)]
  linear_combination (-a * T / ν ^ (r ^ j) ^ 2) * (one + y * κ * aux_sym_4578 W (aux_sym_283 c + aux_decl_185 r l) * h₂)

end AuxNs4304
