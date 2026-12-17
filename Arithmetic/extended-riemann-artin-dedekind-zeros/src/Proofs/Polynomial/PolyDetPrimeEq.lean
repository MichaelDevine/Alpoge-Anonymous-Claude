module
public import Proofs.Measure.MeasurePolyMatrixEq16
public import Proofs.Polynomial.PolyMatrixDet41
import Proofs.Measure.MeasurableMeasureIntegrableLe61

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
  have hn : (-β) ^ Λ.q = -β ^ Λ.q := by
    simpa [Λ.aux_sym_5963, zero_pow Λ.q_pos.ne'] using congrArg (eval 0) (Λ.poly β)
  have h := congrArg (aeval (C α * X)) (Λ.poly (-β))
  rw [map_pow, map_sub, map_sub, map_pow, aeval_X, aeval_C, aeval_C, Λ.aux_sym_5963, hn] at h
  simp only [algebraMap_eq, map_neg, sub_neg_eq_add, mul_pow] at h
  simp only [h, map_add, map_mul, map_pow, expand_C, expand_X]

theorem of_prime_lem_41 (P i : ℕ) [Fact P.Prime] [CharP K P] : AuxNs867 K (P ^ i) := by
  refine ⟨pow_pos (Fact.out : P.Prime).pos i, fun α β => ?_⟩
  rw [add_pow_char_pow, mul_pow, ← C_pow, ← C_pow]
  simp

theorem nnreal_eq_lem_33 (hq : 0 < q) {z : M.F} {R : ℕ} (hz : AuxNs2652 z R) (j : ℕ) :
    ((q : ℝ≥0) • z).step ((q * R : ℕ) - j) = z.step (R - (j / q : ℕ)) := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  rw [aux_sym_6440.aux_sym_10291 (by exact_mod_cast hq.ne'), hz.1, NNReal.coe_natCast]
  congr 1
  have e1 : ((q * R : ℕ) - j : ℝ) / q = (R : ℤ) + -((j : ℝ) / q) := by
    rw [Nat.cast_mul, sub_div, mul_div_cancel_left₀ _ hq'.ne', Int.cast_natCast, sub_eq_add_neg]
  rw [e1, Int.ceil_intCast_add, Int.ceil_neg, Int.floor_div_natCast, Int.floor_natCast,
      ← Int.natCast_div]
  simp only [Int.cast_add, Int.cast_neg, Int.cast_natCast, sub_eq_add_neg]

theorem eq_of_nnreal_lem_445 (hq : AuxNs867 K q) (D D' : AuxStruct29 M k) (hg : ∀ v a, D.g v 0 a = D'.g v 0 a ^ q)
    (hz : ∀ v, D'.z v = (q : ℝ≥0) • D.z v) (hR : ∀ v, D'.R v = q * D.R v) (e : ℕ) :
    D'.aux_decl_973 e = AuxStruct302.pull q D.aux_decl_973 e := by
  calc D'.aux_decl_973 e = ⨅ v, aux_sym_140 (D'.g v) (fun j => (D.z v).step (D.R v - (j / q : ℕ))) e := by
        have hs := fun v j => nnreal_eq_lem_33 (M := M) hq.1 (D.int v) j
        simp only [i_inf_eq_lem_16, hz, hR, hs]
    _ = ⨅ v, AuxStruct302.pull q (aux_sym_140 (D.g v) fun j => (D.z v).step (D.R v - j)) e := iInf_congr fun v =>
        eq_of_matrix_det_lem_45 (g := D.g v) (g' := D'.g v) (A := fun j => (D.z v).step (D.R v - j)) hq.1
            (D.det v) (D'.det v)
          (by rw [polyMatrixDef_9, polyMatrixDef_9, hq.2, hg, hg])
          (fun i j h => (D.z v).anti (by simp only [sub_le_sub_iff_left, Nat.cast_le]; exact h)) e
    _ = AuxStruct302.pull q D.aux_decl_973 e :=
        by simp only [AuxStruct302.pull, AuxStruct29.aux_decl_973, aux_sym_140, aux_sym_3844.i_inf_eq_lem]; exact iInf_comm

theorem aux_lem_5392 (hq : 0 < q) (D D' : AuxStruct29 M k) (hR : D'.aux_sym_5734 = q * D.aux_sym_5734) (a : ℝ) : D'.aux_sym_204 a ≤
    q * D.aux_sym_204 (a / q) := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have h2 : (((q : ℤ) * (⌈a / q⌉ - 1) : ℤ) : ℝ) < (⌈a⌉ : ℤ) := by
    push_cast; exact
        ((lt_div_iff₀' hq').1 (by linarith [Int.ceil_lt_add_one (a / q)])).trans_le (Int.le_ceil a)
  have h3 := mul_le_mul_of_nonneg_left (Int.self_le_toNat ((D.aux_sym_5734 : ℤ) - ⌈a / q⌉ + 1))
      (Int.natCast_nonneg q)
  simp only [AuxStruct29.aux_sym_204, hR, Int.toNat_le, Nat.cast_mul]
  linarith [Int.cast_lt.1 h2]

variable [Infinite K]
theorem nnreal_eq_lem_38 (hq : AuxNs867 K q) (D D' : AuxStruct29 M k)
    (hg : ∀ v a, D.g v 0 a = D'.g v 0 a ^ q)
    (hz : ∀ v, D'.z v = (q : ℝ≥0) • D.z v) (hR : ∀ v, D'.R v = q * D.R v) {p : K × K} (hp : p ≠ 0) :
    D'.aux_sym_228.aux_sym_347 p = (q : ℝ≥0) • D.aux_sym_228.aux_sym_347 (p.1 ^ q, p.2 ^ q) := by
  have h_step_10213 : D'.aux_sym_5734 = q * D.aux_sym_5734 := by simp only [AuxStruct29.aux_sym_5734, hR, ← Finset.mul_sum]
  have hp' : (p.1 ^ q, p.2 ^ q) ≠ 0 := by simpa [Prod.ext_iff, pow_eq_zero_iff hq.1.ne'] using hp
  refine aux_sym_6440.aux_eq_lem_2248 (fun a => ?_) (le_of_eq ?_)
  · rw [aux_sym_6440.aux_sym_10291
      (by exact_mod_cast hq.1.ne'), D.aux_eq_lem_9634, D'.aux_eq_lem_9634, NNReal.coe_natCast]
    have hi := aux_lem_5392 hq.1 D D' h_step_10213 a
    generalize D.aux_sym_204 (a / q) = e0, D'.aux_sym_204 a = e at hi ⊢
    let 𝔟 : AuxNs4727 M := ⟨AuxStruct302.pull q (D.aux_sym_10797 e0), aux_lem_18807 hq (D.aux_lem_8564 e0) (D.aux_lem_8564 e0).mul⟩
    have hle : D'.aux_sym_7152 e ≤ 𝔟 := D'.aux_le_lem_1546 <| by
      rw [eq_of_nnreal_lem_445 hq D D' hg hz hR]
      refine aux_le_lem_4154 fun r hr => D.aux_le_lem_2179 ?_
      exact Nat.lt_succ_iff.1
          ((Nat.div_lt_iff_lt_mul hq.1).2 (by rw [Nat.succ_mul, mul_comm]; omega))
    unfold AuxNs4727.aux_sym_347
    refine iSup_le fun n => (AuxStruct26.Sub.aux_lem_91 _ (AuxNs4727.aux_iff_lem_16.1 hle n)).trans ?_
    exact aux_le_lem_3863 hq.1 p n fun m => le_iSup (fun m => (D.aux_sym_10797 e0 m).map (aux_sym_8762 _ m)) m
  · rw [aux_sym_6440.aux_sym_1080, D.sum_eq_lem_765 hp', D'.sum_eq_lem_765 hp, Finset.mul_sum]
    simp only [hz, aux_sym_6440.aux_sym_1080]

omit [Infinite K] in
private theorem nnreal_lem_64 (hq : 0 < q) {z : M.F} {R : ℕ} (hz : AuxNs2652 z R) :
    AuxNs2652 ((q : ℝ≥0) • z) (q * R) := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hs : ∀ a, ((q : ℝ≥0) • z).step a = z.step ⌈a / q⌉ := fun a => by
    rw [aux_sym_6440.aux_sym_10291 (by exact_mod_cast hq.ne'), NNReal.coe_natCast, hz.1]
  refine ⟨fun a => ?_, ?_, ?_⟩
  · have key : ∀ x : ℝ, ⌈x / q⌉ = -(⌊-x⌋ / q) := fun x => by
      rw [← Int.floor_div_natCast, neg_div, Int.floor_neg, neg_neg]
    rw [hs, hs, key, key, Int.floor_neg, Int.floor_neg, Int.ceil_intCast]
  · have : -((q * R : ℕ) : ℝ) / q = ((-R : ℤ) : ℝ) := by
      rw [Nat.cast_mul, neg_div, mul_div_cancel_left₀ _ hq'.ne']; simp
    rw [hs, this, Int.ceil_intCast]
    exact_mod_cast hz.2.1
  · have aux_sym_1386 : (1 : ℝ) ≤ q := by exact_mod_cast hq
    have : ⌈((q * R : ℕ) + 1 : ℝ)     / q⌉ = ((R + 1 : ℕ) : ℤ) := Int.ceil_eq_iff.2
      ⟨by push_cast; rw [lt_div_iff₀  hq']; nlinarith, by push_cast; rw [div_le_iff₀ hq']; nlinarith⟩
    rw [hs, this]
    exact_mod_cast hz.2.2

theorem nnreal_eq_lem_81 (hq : AuxNs867 K q) (D D' : AuxStruct29 M k) (hg : ∀ v a, D.g v 0 a = D'.g v 0 a ^ q)
    (hz : ∀ v, D'.z v = (q : ℝ≥0) • D.z v) {p : K × K} (hp : p ≠ 0) :
    D'.aux_sym_228.aux_sym_347 p = (q : ℝ≥0) • D.aux_sym_228.aux_sym_347 (p.1 ^ q, p.2 ^ q) := by
  let D'' : AuxStruct29 M k :=
    { D' with R := fun v => q * D.R v, int :=
        fun v => by rw [hz]; exact nnreal_lem_64 hq.1 (D.int v) }
  have h := sum_eq_lem_482 D'' D' (Function.Embedding.refl _) 0 (fun v => ⟨1, (one_smul _ _).symm⟩)
    (fun v => by simp [D'']) (fun w hw => (hw ⟨w, rfl⟩).elim) p 1 one_ne_zero
  simp only [one_smul, Pi.zero_apply, Finset.sum_const_zero, Int.cast_zero, aux_sym_6440.aux_eq_lem_6083] at h
  rw [h]
  exact nnreal_eq_lem_38 hq D D'' hg hz (fun v => rfl) hp

end AuxNs231
end aux_sym_10033
end aux_sym_4249
