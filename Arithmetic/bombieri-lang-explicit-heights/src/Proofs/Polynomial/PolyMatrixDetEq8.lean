module

public import Proofs.Measure.MeasurePolyMatrixEq3
public import Proofs.Polynomial.PolyMatrixDet10
import Proofs.Measure.MeasureIntegrableIntegralLe20

@[expose] public section

open Polynomial
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249
open aux_sym_10020
namespace aux_sym_10033
namespace AuxNs231
variable {K : Type} [Field K] {M : aux_sym_3844.{0} K} {k q : ℕ}

theorem i_inf_eq_lem_16 (D : AuxStruct29 M k) (e : ℕ) :
    D.aux_decl_973 e = ⨅ v, aux_sym_140 (D.g v) (fun j => (D.z v).step (D.R v - j)) e := rfl

theorem aux_lem_21326 (Λ : AuxNs1460 K) : AuxNs867 K Λ.q := by
  refine ⟨Λ.q_pos, fun α β => ?_⟩
  simp only [map_add, map_mul, expand_C, expand_X]
  rcases eq_or_ne α 0 with rfl | h
  · simp [Λ.q_pos.ne']
  · have : C α * X + C β = C α * (X - C (-β / α)) := by
      rw [mul_sub, ← C_mul, mul_div_cancel₀ _ h, C_neg, sub_neg_eq_add]
    rw [this, mul_pow, Λ.poly, ← C_pow, mul_sub, ← C_mul, ← Λ.aux_sym_5963, ← Λ.aux_sym_5963, ← map_mul, mul_div_cancel₀ _ h, map_neg,
      C_neg, sub_neg_eq_add]

theorem of_prime_lem_41 (P i : ℕ) [Fact P.Prime] [CharP K P] : AuxNs867 K (P ^ i) := by
  refine ⟨pow_pos (Fact.out : P.Prime).pos i, fun α β => ?_⟩
  simp only [map_add, map_mul, expand_C, expand_X, add_pow_char_pow, mul_pow, ← C_pow]

theorem nnreal_eq_lem_33 (hq : 0 < q) {z : M.F} {R : ℕ} (hz : AuxNs2652 z R) (j : ℕ) :
    ((q : ℝ≥0) • z).step ((q * R : ℕ) - j) = z.step (R - (j / q : ℕ)) := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hj : (j : ℝ) = q * (j / q : ℕ) + (j % q : ℕ) := by exact_mod_cast (Nat.div_add_mod j q).symm
  have hr : ((j % q : ℕ) : ℝ) < q := by exact_mod_cast Nat.mod_lt j hq
  have hr' : (0 : ℝ) ≤ (j % q : ℕ) := Nat.cast_nonneg _
  rw [aux_sym_6440.aux_sym_10291 (by exact_mod_cast hq.ne'), hz.1]
  have : ⌈(((q * R : ℕ) : ℝ) - j) / ((q : ℝ≥0) : ℝ)⌉ = (R : ℤ) - (j / q : ℕ) := by
    rw [Int.ceil_eq_iff, NNReal.coe_natCast, lt_div_iff₀ hq', div_le_iff₀ hq', Int.cast_sub, Int.cast_natCast,
      Int.cast_natCast, Nat.cast_mul]
    constructor <;> linarith
  rw [this, Int.cast_sub, Int.cast_natCast, Int.cast_natCast]

theorem eq_of_nnreal_lem_445 (hq : AuxNs867 K q) (D D' : AuxStruct29 M k) (hg : ∀ v a, D.g v 0 a = D'.g v 0 a ^ q)
    (hz : ∀ v, D'.z v = (q : ℝ≥0) • D.z v) (hR : ∀ v, D'.R v = q * D.R v) (e : ℕ) :
    D'.aux_decl_973 e = AuxStruct302.pull q D.aux_decl_973 e := by
  have node : ∀ v, aux_sym_140 (D'.g v) (fun j => (D'.z v).step (D'.R v - j)) e =
      AuxStruct302.pull q (aux_sym_140 (D.g v) fun j => (D.z v).step (D.R v - j)) e := fun v => by
    rw [← eq_of_matrix_det_lem_45 hq.1 (D.det v) (D'.det v) (by rw [polyMatrixDef_9, polyMatrixDef_9, hg, hg, hq.2])
      fun i j h => (D.z v).anti (sub_le_sub_left (Nat.cast_le.2 h) _)]
    simp only [hz, hR, nnreal_eq_lem_33 hq.1 (D.int v)]
  have comap : ∀ (n : ℕ) (t : Matrix (Fin n) (Fin e) K) (B : Fin k → M.Sub (Fin n)),
      (⨅ v, B v).aux_sym_254 t = ⨅ v, (B v).aux_sym_254 t := fun n t B =>
    GaloisConnection.u_iInf (l := AuxStruct26.Sub.map t) (u := AuxStruct26.Sub.aux_sym_254 t) fun _ _ => AuxStruct26.Sub.iff_of_matrix_lem_7
  simp only [i_inf_eq_lem_16, node, AuxStruct302.pull, comap]
  exact iInf_comm

theorem aux_lem_5392 (hq : 0 < q) (D D' : AuxStruct29 M k) (hR : D'.aux_sym_5734 = q * D.aux_sym_5734) (a : ℝ) : D'.aux_sym_204 a ≤ q * D.aux_sym_204 (a / q) := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have h₁ : (q : ℤ) * (⌈a / q⌉ - 1) < ⌈a⌉ := by
    have := Int.ceil_lt_add_one (a / q)
    rw [Int.lt_ceil]
    push_cast
    rw [← lt_div_iff₀' hq']
    linarith
  have h₂ : (q : ℤ) * ((D.aux_sym_5734 : ℤ) - ⌈a / q⌉ + 1) ≤ q * D.aux_sym_204 (a / q) :=
    mul_le_mul_of_nonneg_left (Int.self_le_toNat _) (Nat.cast_nonneg q)
  rw [AuxStruct29.aux_sym_204, Int.toNat_le, hR]
  push_cast
  linarith

variable [Infinite K]
theorem nnreal_eq_lem_38 (hq : AuxNs867 K q) (D D' : AuxStruct29 M k) (hg : ∀ v a, D.g v 0 a = D'.g v 0 a ^ q)
    (hz : ∀ v, D'.z v = (q : ℝ≥0) • D.z v) (hR : ∀ v, D'.R v = q * D.R v) {p : K × K} (hp : p ≠ 0) :
    D'.aux_sym_228.aux_sym_347 p = (q : ℝ≥0) • D.aux_sym_228.aux_sym_347 (p.1 ^ q, p.2 ^ q) := by
  have hp' : (p.1 ^ q, p.2 ^ q) ≠ 0 := fun h0 => hp (by
    rw [Prod.ext_iff] at h0 ⊢
    exact ⟨pow_eq_zero_iff hq.1.ne' |>.1 h0.1, pow_eq_zero_iff hq.1.ne' |>.1 h0.2⟩)
  refine aux_sym_6440.aux_eq_lem_2248 (fun a => ?_) ?_
  · rw [aux_sym_6440.aux_sym_10291 (by exact_mod_cast hq.1.ne'), AuxStruct29.aux_eq_lem_9634, AuxStruct29.aux_eq_lem_9634, NNReal.coe_natCast]
    have idx := aux_lem_5392 hq.1 D D' (by simp only [AuxStruct29.aux_sym_5734, hR, Finset.mul_sum]) a
    let 𝔟 : AuxNs4727 M := ⟨AuxStruct302.pull q (D.aux_sym_10797 (D.aux_sym_204 (a / q))), aux_lem_18807 hq (D.aux_lem_8564 _) (D.aux_lem_8564 _).mul⟩
    have le : D'.aux_sym_7152 (D'.aux_sym_204 a) ≤ 𝔟 := by
      refine D'.aux_le_lem_1546 ((eq_of_nnreal_lem_445 hq D D' hg hz hR _).trans_le (aux_le_lem_4154 fun r hr => D.aux_le_lem_2179 ?_))
      exact Nat.le_of_lt_succ (Nat.lt_of_not_le fun h => by have := (aux_iff_lem_1439 hr _ _).1 h; omega)
    exact (AuxNs4727.aux_le_lem_53 le p).trans (iSup_le fun e => aux_le_lem_3863 hq.1 p e fun n =>
      le_iSup (fun n => ((D.aux_sym_7152 (D.aux_sym_204 (a / q))).b n).map (aux_sym_8762 (p.1 ^ q, p.2 ^ q) n)) n)
  · simp only [aux_sym_6440.aux_sym_1080, D.sum_eq_lem_765 hp', D'.sum_eq_lem_765 hp, hz, Finset.mul_sum, le_refl]

theorem nnreal_eq_lem_81 (hq : AuxNs867 K q) (D D' : AuxStruct29 M k) (hg : ∀ v a, D.g v 0 a = D'.g v 0 a ^ q)
    (hz : ∀ v, D'.z v = (q : ℝ≥0) • D.z v) {p : K × K} (hp : p ≠ 0) :
    D'.aux_sym_228.aux_sym_347 p = (q : ℝ≥0) • D.aux_sym_228.aux_sym_347 (p.1 ^ q, p.2 ^ q) := by
  let E : AuxStruct29 M k := ⟨D'.g, D'.det, D'.aux_sym_6434, D'.z, fun v => q * D.R v, fun v => hz v ▸ (D.int v).smul q⟩
  have := sum_eq_lem_482 E D' (Function.Embedding.refl _) 0 (fun v => ⟨1, (one_smul _ _).symm⟩) (fun v => by simp [E])
    (fun w hw => absurd ⟨w, rfl⟩ hw) p 1 one_ne_zero
  rw [← nnreal_eq_lem_38 hq D E hg hz (fun _ => rfl) hp]
  simpa using this

end AuxNs231
end aux_sym_10033
end aux_sym_4249
