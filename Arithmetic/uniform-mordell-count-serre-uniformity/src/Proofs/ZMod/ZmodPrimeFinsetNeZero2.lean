module
public import Proofs.Matrix.MatrixDetTrace26

@[expose] public section

namespace aux_sym_5167.AuxNs105.aux_sym_66

open Finset

private theorem ne_zero_of_zmod_prime_lem_4 {p : ℕ} [Fact p.Prime] {K : Type} [Field K]
    {ψ : AddChar (ZMod p) K} (hψ : ψ ≠ 1) : (p : K) ≠ 0 := by
  intro hp
  have hchar : ringChar K = p := by
    have hdvd : ringChar K ∣ p := (CharP.cast_eq_zero_iff K (ringChar K) p).mp hp
    rcases (Fact.out : p.Prime).eq_one_or_self_of_dvd _ hdvd with h | h
    · exact absurd h CharP.ringChar_ne_one
    · exact h
  have : CharP K p := ringChar.of_eq hchar
  apply hψ
  ext x
  have aux_sym_5406 : ψ x ^ p = 1 := by
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, ZMod.natCast_self, zero_mul,
      AddChar.map_zero_eq_one]
  have aux_sym_6647 : (ψ x - 1) ^ p = 0 := by rw [sub_pow_char, aux_sym_5406, one_pow, sub_self]
  rw [AddChar.one_apply]
  exact sub_eq_zero.mp ((pow_eq_zero_iff (Fact.out : p.Prime).ne_zero).mp aux_sym_6647)

private theorem zmod_sum_eq_zero_of_prime_lem {p : ℕ} [Fact p.Prime] {K : Type} [Field K]
    {ψ : AddChar (ZMod p) K} (hψ : ψ ≠ 1) (k : ZMod p) :
    ∑ s : ZMod p, ψ (s * k) = if k = 0 then (p : K) else 0 := by
  rw [AddChar.sum_mulShift k (AddChar.IsPrimitive.of_ne_one hψ)]
  split_ifs <;> simp [ZMod.card]

private theorem sum_eq_zero_of_zmod_prime_lem {p : ℕ} [Fact p.Prime] {K : Type} [Field K]
    {ψ : AddChar (ZMod p) K} (hψ : ψ ≠ 1) {ι : Type} (S : Finset ι) (f a b : ι → ZMod p)
    (c : ι → K) (hsum : ∀ s t : ZMod p, ∑ i ∈ S, c i * ψ (f i * s + a i * t ^ 2 + b i * t) = 0)
    (z t : ZMod p) :
    (p : K) * ∑ i ∈ S with f i = z, c i * ψ (a i * t ^ 2 + b i * t) = 0 := by
  classical
  have hshift : ∀ i s, ψ (-z * s) * ψ (f i * s + a i * t ^ 2 + b i * t) =
      ψ (s * (f i - z)) * ψ (a i * t ^ 2 + b i * t) := by
    intro i s
    rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
    congr 1
    ring
  calc (p : K) * ∑ i ∈ S with f i = z, c i * ψ (a i * t ^ 2 + b i * t)
      = ∑ i ∈ S, c i * ψ (a i * t ^ 2 + b i * t) * ∑ s : ZMod p, ψ (s * (f i - z)) := by
        rw [Finset.sum_filter, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [zmod_sum_eq_zero_of_prime_lem hψ]
        simp only [sub_eq_zero]
        split_ifs <;> ring
    _ = ∑ s : ZMod p, ψ (-z * s) * ∑ i ∈ S, c i * ψ (f i * s + a i * t ^ 2 + b i * t) := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun i _ => ?_
        linear_combination (c i) * (hshift i s).symm
    _ = 0 := by simp [hsum]

theorem aux_lem_15432 : auxDef_3186 := by
  intro h_step_55904 p _ K _ ψ ι S f a b c R hψ hR h_step_22672 hcard hsum i hi
  classical
  set T := S.filter fun j => f j = f i
  have h_step_53039 : i ∈ T := Finset.mem_filter.mpr ⟨hi, rfl⟩
  have hinj : Set.InjOn (fun j => (a j, b j)) T := by
    intro j hj k hk hjk
    rw [Finset.mem_coe, Finset.mem_filter] at hj hk
    simp only [Prod.mk.injEq] at hjk
    exact h_step_22672 j hj.1 k hk.1 (hj.2.trans hk.2.symm) hjk.1 hjk.2
  let coeff : ZMod p × ZMod p → K := fun w => ∑ j ∈ T with (a j, b j) = w, c j
  have hcoeff : ∀ j ∈ T, coeff (a j, b j) = c j := by
    intro j hj
    have h_step_13455 : T.filter (fun k => (a k, b k) = (a j, b j)) = {j} := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨hk, hkj⟩
        exact hinj hk hj hkj
      · rintro rfl
        exact ⟨hj, rfl⟩
    simp only [coeff, h_step_13455, Finset.sum_singleton]
  set W := T.image fun j => (a j, b j) with hW
  have h_step_34603 : W.card ≤ R := Finset.card_image_le.trans (hcard (f i))
  have hbound : (W.card + 1) ^ 2 ^ W.card < p :=
    lt_of_le_of_lt ((Nat.pow_le_pow_left (by omega) _).trans
      (Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_right (by norm_num) h_step_34603))) hR
  have h_step_39849 : ∀ t : ZMod p, ∑ w ∈ W, coeff w * ψ (w.1 * t ^ 2 + w.2 * t) = 0 := by
    intro t
    rw [hW, Finset.sum_image hinj]
    rw [Finset.sum_congr rfl fun j hj => by rw [hcoeff j hj]]
    exact (mul_eq_zero.mp (sum_eq_zero_of_zmod_prime_lem hψ S f a b c hsum (f i) t)).resolve_left
      (ne_zero_of_zmod_prime_lem_4 hψ)
  have aux_sym_6647 := h_step_55904 p K ψ W coeff hψ hbound h_step_39849 (a i, b i) (Finset.mem_image_of_mem _ h_step_53039)
  rwa [hcoeff i h_step_53039] at aux_sym_6647

end aux_sym_5167.AuxNs105.aux_sym_66
