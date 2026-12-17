module
public import Proofs.IntermediateField.IntermediateFieldDerivationPoly17

@[expose] public section

noncomputable section

open aux_sym_6463.V IntermediateField
open scoped WithZero

namespace AuxNs4718

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [aux_sym_6047 k F]

variable (p : ℕ) [Fact p.Prime] [CharP F p] {x : F}

omit [IsAlgClosed k] [aux_sym_6047 k F] [Fact p.Prime] in
private theorem aux_eq_zero_lem_1584 (D : Derivation k F F) (c : F) : D (c ^ p) = 0 := by
  rw [Derivation.leibniz_pow, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul]

omit [IsAlgClosed k] [aux_sym_6047 k F] [Algebra k F] in
private theorem aux_eq_lem_7156 (n : ℕ) : (n : F) ^ p = n := by
  have h := map_natCast (frobenius F p) n
  rwa [frobenius_def] at h

omit [Fact p.Prime] in
private theorem aux_eq_lem_6116 (hx : auxDef_12956 k x) (c : F) (n : ℕ) :
    aux_sym_1376 k x (c ^ p * x ^ n) = c ^ p * ((n : F) * x ^ (n - 1)) := by
  rw [Derivation.leibniz, aux_eq_zero_lem_1584 p (aux_sym_1376 k x) c, Derivation.leibniz_pow,
    aux_eq_lem_14274 hx]
  simp [smul_eq_mul, nsmul_eq_mul]

private theorem prime_eq_of_sum_lem (hx : auxDef_12956 k x) {h : F} (c : Fin p → F)
    (hc : h = ∑ i : Fin p, c i ^ p * x ^ (i : ℕ)) :
    primeDef_79 p x h = c ⟨p - 1, Nat.sub_lt (Fact.out : p.Prime).pos one_pos⟩ := by
  have hu := sum_eq_lem_833 p hx h
  unfold primeDef_79 sumDef_230
  simp only [hu, ↓reduceDIte]
  rw [hu.unique hu.exists.choose_spec hc]

private theorem aux_eq_zero_lem_849 (hx : auxDef_12956 k x) : primeDef_79 p x 0 = 0 := by
  have h := aux_eq_lem_5280 p hx 0 0
  rw [add_zero] at h
  exact (left_eq_add.mp h)

private theorem sum_eq_of_finset_lem_86 (hx : auxDef_12956 k x) {ι : Type} (s : Finset ι) (f : ι → F) :
    primeDef_79 p x (∑ i ∈ s, f i) = ∑ i ∈ s, primeDef_79 p x (f i) :=
  map_sum (AddMonoidHom.mk' (primeDef_79 p x) (aux_eq_lem_5280 p hx)) f s

private theorem aux_eq_lem_8907 (hx : auxDef_12956 k x) (n : ℕ) (h : F) :
    primeDef_79 p x (n * h) = n * primeDef_79 p x h := by
  conv_lhs => rw [← aux_eq_lem_7156 p n]
  exact aux_eq_lem_8224 p hx _ h

private theorem aux_eq_zero_lem_1944 (hx : auxDef_12956 k x) {m : ℕ} (hm : m < p - 1) :
    primeDef_79 p x (x ^ m) = 0 := by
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

theorem aux_eq_zero_lem_2027 (hx : auxDef_12956 k x) (u : F) : primeDef_79 p x (aux_sym_1376 k x u) = 0 := by
  obtain ⟨c, hc, -⟩ := sum_eq_lem_833 p hx u
  rw [hc, map_sum, sum_eq_of_finset_lem_86 p hx]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [aux_eq_lem_6116 p hx, aux_eq_lem_8224 p hx, aux_eq_lem_8907 p hx]
  rcases Nat.eq_zero_or_pos (i : ℕ) with h0 | hpos
  · simp [h0]
  · rw [aux_eq_zero_lem_1944 p hx (by omega), mul_zero, mul_zero]

private theorem aux_eq_zero_lem_1627 (hx : auxDef_12956 k x) (u : F) {i : ℕ} (hi : i < p - 1) :
    primeDef_79 p x (u ^ i * aux_sym_1376 k x u) = 0 := by
  have aux_sym_8036 : ((i + 1 : ℕ) : F) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff F p]
    exact Nat.not_dvd_of_pos_of_lt (Nat.succ_pos i) (by omega)
  have key : ((i + 1 : ℕ) : F) * (u ^ i * aux_sym_1376 k x u) = aux_sym_1376 k x (u ^ (i + 1)) := by
    rw [Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul, Nat.add_sub_cancel]
  have := congrArg (primeDef_79 p x) key
  rw [aux_eq_lem_8907 p hx, aux_eq_zero_lem_2027 p hx] at this
  exact (mul_eq_zero.mp this).resolve_left aux_sym_8036

variable (k) in
private def auxDef_12729 (x f : F) : F := primeDef_79 p x (f ^ (p - 1) * aux_sym_1376 k x f)

private theorem aux_eq_lem_8169 (hx : auxDef_12956 k x) (f g : F) :
    auxDef_12729 k p x (f * g) = f * auxDef_12729 k p x g + g * auxDef_12729 k p x f := by
  obtain ⟨q, hq⟩ : ∃ q, p = q + 1 :=
    ⟨p - 1, (Nat.sub_add_cancel (Fact.out : p.Prime).pos).symm⟩
  have e : (f * g) ^ (p - 1) * aux_sym_1376 k x (f * g) =
      f ^ p * (g ^ (p - 1) * aux_sym_1376 k x g) + g ^ p * (f ^ (p - 1) * aux_sym_1376 k x f) := by
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, hq, Nat.add_sub_cancel]
    ring
  simp only [auxDef_12729]
  rw [e, aux_eq_lem_5280 p hx, aux_eq_lem_8224 p hx, aux_eq_lem_8224 p hx]

private theorem aux_eq_lem_14284 (hx : auxDef_12956 k x) (u : F) :
    auxDef_12729 k p x (1 + u) = auxDef_12729 k p x u := by
  simp only [auxDef_12729]
  rw [map_add, Derivation.map_one_eq_zero, zero_add, add_comm, add_pow, Finset.sum_mul,
    sum_eq_of_finset_lem_86 p hx, Finset.sum_eq_single (p - 1)]
  · simp
  · intro b hb aux_sym_8036
    have hb' : b < p - 1 := by
      rw [Finset.mem_range] at hb
      omega
    have e : u ^ b * 1 ^ (p - 1 - b) * ((p - 1).choose b : F) * aux_sym_1376 k x u =
        ((p - 1).choose b : F) * (u ^ b * aux_sym_1376 k x u) := by ring
    rw [e, aux_eq_lem_8907 p hx, aux_eq_zero_lem_1627 p hx u hb', mul_zero]
  · intro h
    exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self _)) h

private theorem aux_eq_lem_7655 (hx : auxDef_12956 k x) (f g : F) :
    auxDef_12729 k p x (f + g) = auxDef_12729 k p x f + auxDef_12729 k p x g := by
  by_cases hf : f = 0
  · subst hf
    simp [auxDef_12729, aux_eq_zero_lem_849 p hx]
  · have e : f + g = f * (1 + g / f) := by field_simp
    have e2 : g = f * (g / f) := by field_simp
    rw [e, aux_eq_lem_8169 p hx, aux_eq_lem_14284            p hx]
    conv_rhs => rw [e2, aux_eq_lem_8169 p hx]
    ring

private def derivationLinearMapRingHomDef_8 (hx : auxDef_12956 k x) : Derivation k F F :=
  Derivation.mk'
    { toFun := auxDef_12729 k p x
      map_add' := aux_eq_lem_7655 p hx
      map_smul' := fun c f => by
        simp only [RingHom.id_apply, Algebra.smul_def]
        rw [aux_eq_lem_8169 p hx]
        simp [auxDef_12729, Derivation.map_algebraMap, aux_eq_zero_lem_849 p hx] }
    fun f g => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul]
      exact aux_eq_lem_8169 p hx f g

private theorem aux_eq_lem_7660 (hx : auxDef_12956 k x) (t : F) :
    primeDef_79 p x (t ^ (p - 1) * aux_sym_1376 k x t) = aux_sym_1376 k x t := by
  have h := congrArg (fun d : Derivation k F F => d t)
    (eq_of_derivation_lem_793 hx (derivationLinearMapRingHomDef_8 p hx))
  have h1 : derivationLinearMapRingHomDef_8 p hx x = 1 := by
    change primeDef_79 p x (x ^ (p - 1) * aux_sym_1376 k x x) = 1
    rw [aux_eq_lem_14274 hx, mul_one, aux_eq_lem_8594 p hx]
  simp only [h1, one_smul] at h
  exact h

theorem aux_eq_lem_2572 {t : F} (hx : auxDef_12956 k x) (ht : auxDef_12956 k t) (h : F) :
    primeDef_79 p x (h * aux_sym_1376 k x t) = primeDef_79 p t h * aux_sym_1376 k x t := by
  obtain ⟨c, hc, -⟩ := sum_eq_lem_833 p ht h
  rw [prime_eq_of_sum_lem p ht c hc, hc, Finset.sum_mul, sum_eq_of_finset_lem_86 p hx,
    Finset.sum_eq_single ⟨p - 1, Nat.sub_lt (Fact.out : p.Prime).pos one_pos⟩]
  · rw [mul_assoc, aux_eq_lem_8224 p hx, aux_eq_lem_7660 p hx]
  · intro i _ hi
    have hi' : (i : ℕ) < p - 1 := by
      have h1 := i.2
      have h2 : (i : ℕ) ≠ p - 1 := fun e => hi (Fin.ext e)
      omega
    rw [mul_assoc, aux_eq_lem_8224 p hx, aux_eq_zero_lem_1627 p hx t hi', mul_zero]
  · simp

theorem aux_iff_lem_1683 (hx : auxDef_12956 k x) (h : F) :
    primeDef_79 p x h = 0 ↔ ∃ u : F, h = aux_sym_1376 k x u := by
  refine ⟨fun h0 => ?_, fun ⟨u, hu⟩ => hu ▸ aux_eq_zero_lem_2027 p hx u⟩
  have hlt : p - 1 < p := Nat.sub_lt (Fact.out : p.Prime).pos one_pos
  obtain ⟨c, hc, -⟩ := sum_eq_lem_833 p hx h
  have hc0 : c ⟨p - 1, hlt⟩ = 0 := by rw [← prime_eq_of_sum_lem p hx c hc]; exact h0
  refine ⟨∑ i : Fin p, (c i * (((i : ℕ) + 1 : ℕ) : F)⁻¹) ^ p * x ^ ((i : ℕ) + 1), ?_⟩
  rw [hc, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [aux_eq_lem_6116 p hx, Nat.add_sub_cancel, mul_pow, inv_pow, aux_eq_lem_7156 p]
  by_cases hi : (i : ℕ) = p - 1
  · have : i = ⟨p - 1, hlt⟩ := Fin.ext hi
    rw [this, hc0]
    simp [(Fact.out : p.Prime).ne_zero]
  · have aux_sym_8036 : (((i : ℕ) + 1 : ℕ) : F) ≠ 0 := by
      rw [Ne, CharP.cast_eq_zero_iff F p]
      exact Nat.not_dvd_of_pos_of_lt (Nat.succ_pos _) (by have := i.2; omega)
    field_simp

end AuxNs4718
