module
public import Proofs.ArtinGalois.ArtinGaloisNs2170SumExistsPred154

@[expose] public section

noncomputable section

open ArtinGaloisNs1868.V IntermediateField
open scoped WithZero

namespace ArtinGaloisNs2170

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [CoreArithmeticNs2252 k F]

variable (p : ℕ) [Fact p.Prime] [CharP F p] {x : F}

omit [IsAlgClosed k] [CoreArithmeticNs2252 k F] [Fact p.Prime] in
private theorem prime_eq_zero_lem_38 (D : Derivation k F F) (c : F) : D (c ^ p) = 0 := by
  rw [Derivation.leibniz_pow, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul]

omit [IsAlgClosed k] [CoreArithmeticNs2252 k F] [Algebra k F] in
private theorem artin_galois_eq_lem_4456 (n : ℕ) : (n : F) ^ p = n := by
  have h := map_natCast (frobenius F p) n
  rwa [frobenius_def] at h

omit [Fact p.Prime] in
private theorem artin_galois_eq_lem_3774 (hx : IsDerivCoeffExistsPred2 k x) (c : F) (n : ℕ) :
    matrixLinearDef_196 k x (c ^ p * x ^ n) = c ^ p * ((n : F) * x ^ (n - 1)) := by
  rw [Derivation.leibniz, prime_eq_zero_lem_38 p (matrixLinearDef_196 k x) c, Derivation.leibniz_pow,
    artin_galois_eq_lem_9070 hx]
  simp [smul_eq_mul, nsmul_eq_mul]

private theorem prime_eq_of_sum_lem (hx : IsDerivCoeffExistsPred2 k x) {h : F} (c : Fin p → F)
    (hc : h = ∑ i : Fin p, c i ^ p * x ^ (i : ℕ)) :
    primeDef_122 p x h = c ⟨p - 1, Nat.sub_lt (Fact.out : p.Prime).pos one_pos⟩ := by
  have hu := artin_galois_prop_of_sum_lem_68 p hx h
  unfold primeDef_122 IsSumExistsPred152
  simp only [hu, ↓reduceDIte]
  rw [hu.unique hu.exists.choose_spec hc]

private theorem artin_galois_eq_zero_lem_370 (hx : IsDerivCoeffExistsPred2 k x) : primeDef_122 p x 0 = 0 := by
  have h := artin_galois_eq_lem_3228 p hx 0 0
  rw [add_zero] at h
  exact (left_eq_add.mp h)

private theorem sum_mem_lem_1034 (hx : IsDerivCoeffExistsPred2 k x) {ι : Type} (s : Finset ι) (f : ι → F) :
    primeDef_122 p x (∑ i ∈ s, f i) = ∑ i ∈ s, primeDef_122 p x (f i) :=
  map_sum (AddMonoidHom.mk' (primeDef_122 p x) (artin_galois_eq_lem_3228 p hx)) f s

private theorem artin_galois_eq_lem_5582 (hx : IsDerivCoeffExistsPred2 k x) (n : ℕ) (h : F) :
    primeDef_122 p x (n * h) = n * primeDef_122 p x h := by
  conv_lhs => rw [← artin_galois_eq_lem_4456 p n]
  exact artin_galois_eq_lem_5132 p hx _ h

private theorem artin_galois_eq_zero_lem_890 (hx : IsDerivCoeffExistsPred2 k x) {m : ℕ} (hm : m < p - 1) :
    primeDef_122 p x (x ^ m) = 0 := by
  have hmp : m < p := by omega
  rw [prime_eq_of_sum_lem p hx (fun i => if (i : ℕ) = m then 1 else 0)]
  · simp only [ite_eq_right_iff, one_ne_zero, imp_false]
    omega
  · rw [Finset.sum_eq_single ⟨m, hmp⟩]
    · simp
    · intro b _ hb
      have : (b : ℕ) ≠ m := fun h => hb (Fin.ext h)
      simp [this, (Fact.out : p.Prime).ne_zero]
    · simp

theorem artin_galois_eq_zero_lem_934 (hx : IsDerivCoeffExistsPred2 k x) (u : F) : primeDef_122 p x (matrixLinearDef_196 k x u) = 0 := by
  obtain ⟨c, hc, -⟩ := artin_galois_prop_of_sum_lem_68 p hx u
  rw [hc, map_sum, sum_mem_lem_1034 p hx]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [artin_galois_eq_lem_3774 p hx, artin_galois_eq_lem_5132 p hx, artin_galois_eq_lem_5582 p hx]
  rcases Nat.eq_zero_or_pos (i : ℕ) with h0 | hpos
  · simp [h0]
  · rw [artin_galois_eq_zero_lem_890 p hx (by omega), mul_zero, mul_zero]

private theorem artin_galois_eq_zero_lem_726 (hx : IsDerivCoeffExistsPred2 k x) (u : F) {i : ℕ} (hi : i < p - 1) :
    primeDef_122 p x (u ^ i * matrixLinearDef_196 k x u) = 0 := by
  have coeff_ne_zero_of_val_lem : ((i + 1 : ℕ) : F) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff F p]
    exact Nat.not_dvd_of_pos_of_lt (Nat.succ_pos i) (by omega)
  have key : ((i + 1 : ℕ) : F) * (u ^ i * matrixLinearDef_196 k x u) = matrixLinearDef_196 k x (u ^ (i + 1)) := by
    rw [Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul, Nat.add_sub_cancel]
  have := congrArg (primeDef_122 p x) key
  rw [artin_galois_eq_lem_5582 p hx, artin_galois_eq_zero_lem_934 p hx] at this
  exact (mul_eq_zero.mp this).resolve_left coeff_ne_zero_of_val_lem

variable (k) in
private def artinGaloisDef_1466 (x f : F) : F := primeDef_122 p x (f ^ (p - 1) * matrixLinearDef_196 k x f)

private theorem artin_galois_eq_lem_5062 (hx : IsDerivCoeffExistsPred2 k x) (f g : F) :
    artinGaloisDef_1466 k p x (f * g) = f * artinGaloisDef_1466 k p x g + g * artinGaloisDef_1466 k p x f := by
  obtain ⟨q, hq⟩ : ∃ q, p = q + 1 :=
    ⟨p - 1, (Nat.sub_add_cancel (Fact.out : p.Prime).pos).symm⟩
  have e : (f * g) ^ (p - 1) * matrixLinearDef_196 k x (f * g) =
      f ^ p * (g ^ (p - 1) * matrixLinearDef_196 k x g) + g ^ p * (f ^ (p - 1) * matrixLinearDef_196 k x f) := by
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, hq, Nat.add_sub_cancel]
    ring
  simp only [artinGaloisDef_1466]
  rw [e, artin_galois_eq_lem_3228 p hx, artin_galois_eq_lem_5132 p hx, artin_galois_eq_lem_5132 p hx]

private theorem artin_galois_eq_lem_9074 (hx : IsDerivCoeffExistsPred2 k x) (u : F) :
    artinGaloisDef_1466 k p x (1 + u) = artinGaloisDef_1466 k p x u := by
  simp only [artinGaloisDef_1466]
  rw [map_add, Derivation.map_one_eq_zero, zero_add, add_comm, add_pow, Finset.sum_mul,
    sum_mem_lem_1034 p hx, Finset.sum_eq_single (p - 1)]
  · simp
  · intro b hb coeff_ne_zero_of_val_lem
    have hb' : b < p - 1 := by
      rw [Finset.mem_range] at hb
      omega
    have e : u ^ b * 1 ^ (p - 1 - b) * ((p - 1).choose b : F) * matrixLinearDef_196 k x u =
        ((p - 1).choose b : F) * (u ^ b * matrixLinearDef_196 k x u) := by ring
    rw [e, artin_galois_eq_lem_5582 p hx, artin_galois_eq_zero_lem_726 p hx u hb', mul_zero]
  · intro h
    exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self _)) h

private theorem artin_galois_eq_lem_4746 (hx : IsDerivCoeffExistsPred2 k x) (f g : F) :
    artinGaloisDef_1466 k p x (f + g) = artinGaloisDef_1466 k p x f + artinGaloisDef_1466 k p x g := by
  by_cases hf : f = 0
  · subst hf
    simp [artinGaloisDef_1466, artin_galois_eq_zero_lem_370 p hx]
  · have e : f + g = f * (1 + g / f) := by field_simp
    have e2 : g = f * (g / f) := by field_simp
    rw [e, artin_galois_eq_lem_5062 p hx, artin_galois_eq_lem_9074            p hx]
    conv_rhs => rw [e2, artin_galois_eq_lem_5062 p hx]
    ring

private def artinGaloisDef_900 (hx : IsDerivCoeffExistsPred2 k x) : Derivation k F F :=
  Derivation.mk'
    { toFun := artinGaloisDef_1466 k p x
      map_add' := artin_galois_eq_lem_4746 p hx
      map_smul' := fun c f => by
        simp only [RingHom.id_apply, Algebra.smul_def]
        rw [artin_galois_eq_lem_5062 p hx]
        simp [artinGaloisDef_1466, Derivation.map_algebraMap, artin_galois_eq_zero_lem_370 p hx] }
    fun f g => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul]
      exact artin_galois_eq_lem_5062 p hx f g

private theorem artin_galois_eq_lem_4752 (hx : IsDerivCoeffExistsPred2 k x) (t : F) :
    primeDef_122 p x (t ^ (p - 1) * matrixLinearDef_196 k x t) = matrixLinearDef_196 k x t := by
  have h := congrArg (fun d : Derivation k F F => d t)
    (artin_galois_eq_lem_10390 hx (artinGaloisDef_900 p hx))
  have h1 : artinGaloisDef_900 p hx x = 1 := by
    change primeDef_122 p x (x ^ (p - 1) * matrixLinearDef_196 k x x) = 1
    rw [artin_galois_eq_lem_9070 hx, mul_one, artin_galois_eq_lem_5412 p hx]
  simp only [h1, one_smul] at h
  exact h

theorem artin_galois_eq_lem_1498 {t : F} (hx : IsDerivCoeffExistsPred2 k x) (ht : IsDerivCoeffExistsPred2 k t) (h : F) :
    primeDef_122 p x (h * matrixLinearDef_196 k x t) = primeDef_122 p t h * matrixLinearDef_196 k x t := by
  obtain ⟨c, hc, -⟩ := artin_galois_prop_of_sum_lem_68 p ht h
  rw [prime_eq_of_sum_lem p ht c hc, hc, Finset.sum_mul, sum_mem_lem_1034 p hx,
    Finset.sum_eq_single ⟨p - 1, Nat.sub_lt (Fact.out : p.Prime).pos one_pos⟩]
  · rw [mul_assoc, artin_galois_eq_lem_5132 p hx, artin_galois_eq_lem_4752 p hx]
  · intro i _ hi
    have hi' : (i : ℕ) < p - 1 := by
      have h1 := i.2
      have h2 : (i : ℕ) ≠ p - 1 := fun e => hi (Fin.ext e)
      omega
    rw [mul_assoc, artin_galois_eq_lem_5132 p hx, artin_galois_eq_zero_lem_726 p hx t hi', mul_zero]
  · simp

theorem artin_galois_eq_lem_8484 (hx : IsDerivCoeffExistsPred2 k x) (h : F) :
    primeDef_122 p x h = 0 ↔ ∃ u : F, h = matrixLinearDef_196 k x u := by
  refine ⟨fun h0 => ?_, fun ⟨u, hu⟩ => hu ▸ artin_galois_eq_zero_lem_934 p hx u⟩
  have hlt : p - 1 < p := Nat.sub_lt (Fact.out : p.Prime).pos one_pos
  obtain ⟨c, hc, -⟩ := artin_galois_prop_of_sum_lem_68 p hx h
  have hc0 : c ⟨p - 1, hlt⟩ = 0 := by rw [← prime_eq_of_sum_lem p hx c hc]; exact h0
  refine ⟨∑ i : Fin p, (c i * (((i : ℕ) + 1 : ℕ) : F)⁻¹) ^ p * x ^ ((i : ℕ) + 1), ?_⟩
  rw [hc, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [artin_galois_eq_lem_3774 p hx, Nat.add_sub_cancel, mul_pow, inv_pow, artin_galois_eq_lem_4456 p]
  by_cases hi : (i : ℕ) = p - 1
  · have : i = ⟨p - 1, hlt⟩ := Fin.ext hi
    rw [this, hc0]
    simp [(Fact.out : p.Prime).ne_zero]
  · have coeff_ne_zero_of_val_lem : (((i : ℕ) + 1 : ℕ) : F) ≠ 0 := by
      rw [Ne, CharP.cast_eq_zero_iff F p]
      exact Nat.not_dvd_of_pos_of_lt (Nat.succ_pos _) (by have := i.2; omega)
    field_simp

end ArtinGaloisNs2170
