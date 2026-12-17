module

public import Proofs.Measure.MeasurePolyMatrixDefs3
public import Proofs.Measure.MeasurePolyMatrix8
public import Proofs.Topology.FilterFinsetISupEq

@[expose] public section

open scoped BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs2227
open aux_sym_10033
variable {K : Type} [Field K] {M : aux_sym_3844.{0} K}

structure AuxNs2904 (G : AuxStruct56 M) (P : ℤ → M.Sub Unit) (u w : M.toAuxStruct26.subalgebraDef_25) : Prop where
  anti : Antitone P
  aux_sym_2126 : ∀ (n : ℕ) j, (P j).linearMapDef_4 (G.aux_sym_262 (auxDef_8940 K (-1) 0 n)) ≤ P (j - n)
  flag : ∀ i, (G.aux_decl_218 i).linearMapDef_4 u = P i
  mul_inv : u * w = 1
  inv_mul : w * u = 1
  up : ∀ a b, b < a → G.π a * u * G.π b = 0
  fld_2974 : ∀ a b, b < a → G.π a * w * G.π b = 0
  diag : ∀ a, G.π a * u * G.π a = G.π a

def aux_decl_691 (G : AuxStruct56 M) (u : M.toAuxStruct26.subalgebraDef_25) (n : ℕ) : M.toAuxStruct26.subalgebraDef_25 :=
  ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, G.aux_sym_262 (auxDef_8940 K (-1) 0 p.1) * u * G.aux_sym_262 (auxDef_8940 K 1 0 p.2)

variable {G : AuxStruct56 M} {P : ℤ → M.Sub Unit} {u w : M.toAuxStruct26.subalgebraDef_25}

theorem aux_eq_lem_5241 (n : ℕ) (a b : ℤ) :
    G.π a * aux_decl_691 G u n * G.π b = ((Ring.choose (b - a) n : ℤ) : K) • (G.π a * u * G.π b) := by
  rw [aux_decl_691, Finset.mul_sum, Finset.sum_mul, sub_eq_neg_add, Ring.add_choose_eq n (Commute.all _ _)]
  simp only [aux_eq_lem_2047, auxDef_8940, Int.cast_sum, Int.cast_mul, Finset.sum_smul, neg_mul, one_mul, add_zero]

namespace AuxNs2904
variable (h : AuxNs2904 G P u w)
include h

theorem aux_eq_zero_lem_386 (n : ℕ) {a b : ℤ} (hab : b - n < a) : G.π a * aux_decl_691 G u n * G.π b = 0 := by
  rw [aux_eq_lem_5241]
  rcases lt_or_ge b a with hb | hb
  · rw [h.up a b hb, smul_zero]
  · obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 hb)
    rw [hm, Ring.choose_natCast, Nat.choose_eq_zero_of_lt (by omega)]
    simp

theorem aux_le_lem_3451 (n : ℕ) (j : ℤ) : (G.aux_decl_218 j).linearMapDef_4 (w * aux_decl_691 G u n) ≤ G.aux_decl_218 (j - n) := by
  have le : (G.aux_decl_218 j).linearMapDef_4 (aux_decl_691 G u n) ≤ P (j - n) := AuxStruct26.Sub.sum_le_of_finset_lem_125 fun p hp => by
    rw [AuxStruct26.Sub.aux_eq_lem_2636, AuxStruct26.Sub.aux_eq_lem_2636]
    refine (AuxStruct26.Sub.aux_le_lem_3456 _ ((AuxStruct26.Sub.aux_le_lem_3456 _ (aux_lem_20672 G _ j)).trans (h.flag j).le)).trans ?_
    exact (h.aux_sym_2126 p.1 j).trans (h.anti
      (by have := Finset.HasAntidiagonal.mem_antidiagonal.1 hp; omega))
  rw [AuxStruct26.Sub.aux_eq_lem_2636]
  refine (AuxStruct26.Sub.aux_le_lem_3456 w le).trans ?_
  rw [← h.flag, ← AuxStruct26.Sub.aux_eq_lem_2636, h.inv_mul, AuxStruct26.Sub.aux_eq_lem_13938]

theorem aux_eq_zero_lem_1590 (n : ℕ) {a b : ℤ} (hab : a ≠ b - n) : G.π a * (w * aux_decl_691 G u n * G.π b) = 0 := by
  rcases lt_or_gt_of_ne hab with hab | hab
  · refine aux_eq_zero_lem_122 G ?_ hab
    rw [aux_eq_lem_10447]
    exact (AuxStruct26.Sub.aux_le_lem_3456 _ (G.aux_le_lem_8385 le_rfl)).trans (h.aux_le_lem_3451 n b)
  · rw [mul_assoc, ← mul_assoc]
    refine aux_eq_zero_lem_811 G fun d => ?_
    rcases lt_or_ge d a with hd | hd
    · rw [h.fld_2974 a d hd, zero_mul]
    · rw [mul_assoc, ← mul_assoc (G.π d), h.aux_eq_zero_lem_386 n (hab.trans_le hd), mul_zero]

theorem aux_lem_10363 (n : ℕ) (a b : ℤ) : G.π a * u * G.π (b - n) * u * G.π b =
    ((Ring.choose (b - a) n : ℤ) : K) • (G.π a * u * G.π b) := by
  have aux_sym_9211 : ∀ c, G.π c * aux_decl_691 G u n * G.π b = G.π c * u * G.π (b - n) * (w * aux_decl_691 G u n * G.π b) := fun c => by
    rw [← aux_eq_lem_2770 G (b - n) fun d hd => by rw [mul_assoc, h.aux_eq_zero_lem_1590 n hd, mul_zero]]
    calc G.π c * aux_decl_691 G u n * G.π b = G.π c * (u * w) * aux_decl_691 G u n * G.π b := by rw [h.mul_inv, mul_one]
      _ = _ := by noncomm_ring
  have lead := aux_sym_9211 (b - n)
  rw [h.diag, aux_eq_lem_5241, sub_sub_cancel, Ring.choose_natCast, Nat.choose_self, Nat.cast_one, Int.cast_one,
    one_smul] at lead
  rw [← aux_eq_lem_5241, aux_sym_9211, mul_assoc _ (G.π (b - n)) (w * _ * _), ← lead]
  noncomm_ring

theorem aux_lem_4866 (α : K) : ∃ f : M.toAuxStruct26.subalgebraDef_25,
    ∀ a b, G.π a * f * G.π b = α ^ (b - a).toNat • (G.π a * u * G.π b) := by
  rcases eq_or_ne α 0 with rfl | hα
  · refine ⟨1, fun a b => ?_⟩
    rcases lt_trichotomy a b with hab | rfl | hab
    · rw [mul_one, G.aux_sym_8686 a b hab.ne, zero_pow (by omega), zero_smul]
    · simp [h.diag, G.idem]
    · rw [mul_one, G.aux_sym_8686 a b hab.ne', h.up a b hab, smul_zero]
  · refine ⟨G.aux_sym_262 (fun i => α ^ (-i)) * u * G.aux_sym_262 fun i => α ^ i, fun a b => ?_⟩
    rw [aux_eq_lem_2047]
    rcases lt_or_ge b a with hb | hb
    · rw [h.up a b hb, smul_zero, smul_zero]
    · rw [← zpow_add₀ hα, ← zpow_natCast, Int.toNat_of_nonneg (sub_nonneg.2 hb), neg_add_eq_sub]

theorem aux_eq_lem_4719 {f : K → M.toAuxStruct26.subalgebraDef_25}
    (hf : ∀ α a b, G.π a * f α * G.π b = α ^ (b - a).toNat • (G.π a * u * G.π b)) (α β : K) :
    f (α + β) = f α * f β := by
  refine aux_eq_lem_14838 G fun a b => ?_
  have term : ∀ c, G.π a * f α * G.π c * (f β * G.π b) =
      (α ^ (c - a).toNat * β ^ (b - c).toNat) • (G.π a * u * G.π c * u * G.π b) := fun c => by
    calc _ = G.π a * f α * G.π c * (G.π c * f β * G.π b) := by
          rw [← mul_assoc, ← mul_assoc, ← mul_assoc, mul_assoc _ (G.π c) (G.π c), G.idem]
      _ = _ := by
          rw [hf, hf, smul_mul_smul_comm, ← mul_assoc, ← mul_assoc, mul_assoc _ (G.π c) (G.π c), G.idem]
  have out : ∀ c, c < a ∨ b < c → G.π a * f α * G.π c * (f β * G.π b) = 0 := fun c hc => by
    rw [term]
    rcases hc with hc | hc
    · rw [h.up a c hc, zero_mul, zero_mul, smul_zero]
    · rw [mul_assoc, mul_assoc, ← mul_assoc (G.π c), h.up c b hc, mul_zero, smul_zero]
  rw [hf, ← mul_assoc, mul_assoc _ (f β)]
  rcases lt_or_ge b a with hb | hb
  · rw [h.up a b hb, smul_zero, aux_eq_zero_lem_811 G fun c => out c (by omega)]
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, b = a + m := ⟨(b - a).toNat, by omega⟩
  rw [aux_sym_684 G ((Finset.range (m + 1)).image fun l : ℕ => a + l) fun c hc => out c ?_,
    Finset.sum_image fun l _ l' _ e => by simpa using e, add_sub_cancel_left, Int.toNat_natCast, add_pow,
    Finset.sum_smul]
  · refine Finset.sum_congr rfl fun l hl => ?_
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le (Finset.mem_range_succ_iff.1 hl)
    have := h.aux_lem_10363 n a (a + (l + n : ℕ))
    rw [show a + (l + n : ℕ) - n = a + l by omega, add_sub_cancel_left, Ring.choose_natCast] at this
    rw [term, this, smul_smul, add_sub_cancel_left, show a + (l + n : ℕ) - (a + l) = n by omega, Int.toNat_natCast,
      Int.toNat_natCast, Nat.add_sub_cancel_left, Int.cast_natCast, Nat.choose_symm_add]
  · by_contra hc'
    exact hc (Finset.mem_image.2 ⟨(c - a).toNat, Finset.mem_range.2 (by omega), by omega⟩)
end AuxNs2904

structure AuxNs6656 (G : AuxStruct56 M) (P : ℤ → M.Sub Unit) (U : ℕ → M.toAuxStruct26.subalgebraDef_25) (u : K → M.toAuxStruct26.subalgebraDef_25) : Prop where
  zero : U 0 = 1
  deg : ∀ i (l : ℕ), G.π i * U l = U l * G.π (i + l)
  low : ∀ α i (l : ℕ), G.π i * u α * G.π (i + l) = α ^ l • (U l * G.π (i + l))
  up : ∀ α i j, j < i → G.π i * u α * G.π j = 0
  add : ∀ α β, u (α + β) = u α * u β
  flag : ∀ i, (G.aux_decl_218 i).linearMapDef_4 (u 1) = P i
  aux_sym_472 : ∀ T, (∀ i, Stab (G.π i) T) → (∀ i, AuxNs55 (P i) (G.aux_sym_117 i) T) → ∀ l, Stab (U l) T

theorem aux_lem_7597 (G : AuxStruct56 M) {P : ℤ → M.Sub Unit} (anti : Antitone P) (c : ∀ i, IsCompl (P i) (G.aux_sym_117 i))
    (k : ∀ (n : ℕ) j, (P j).linearMapDef_4 (G.aux_sym_262 (auxDef_8940 K (-1) 0 n)) ≤ P (j - n)) : ∃ U u, AuxNs6656 G P U u := by
  obtain ⟨G', ge, lt⟩ := aux_lem_25785 G anti c
  obtain ⟨u, hu⟩ := G.aux_lem_233 G'.π
  obtain ⟨w, hw⟩ := G'.aux_lem_233 G.π
  have h : AuxNs2904 G P u w := ⟨anti, k, fun i => (aux_eq_lem_14978 lt hu i).trans (ge i),
    aux_eq_lem_2043 (fun i => (lt i).symm) hw hu, aux_eq_lem_2043 lt hu hw, fun _ _ => aux_eq_zero_lem_1847 lt hu,
    fun _ _ => aux_eq_zero_lem_1025 lt hw, aux_eq_lem_2276 lt hu⟩
  choose f hf using h.aux_lem_4866
  choose U hU using fun l : ℕ => G.aux_lem_233 fun j => G.π (j - l) * u
  refine ⟨U, f, G.aux_eq_lem_1357 fun j => ?_, fun i l => G.aux_eq_lem_1357 fun j => ?_, fun α i l => ?_, fun α i j hij => ?_,
    h.aux_eq_lem_4719 hf, fun i => ?_, fun T hT hP l => G.aux_lem_25929 fun i j => ?_⟩
  · rw [hU, Nat.cast_zero, sub_zero, h.diag, one_mul]
  · rw [mul_assoc, mul_assoc, hU, ← mul_assoc, ← mul_assoc]
    rcases eq_or_ne (i + l) j with rfl | hj
    · rw [G.idem (i + l), hU, add_sub_cancel_right, G.idem]
    · rw [G.aux_sym_8686 _ _ hj, G.aux_sym_8686 i _ (by omega), zero_mul, zero_mul, mul_zero]
  · rw [hf, hU, add_sub_cancel_left, add_sub_cancel_right, Int.toNat_natCast]
  · rw [hf, h.up i j hij, smul_zero]
  · rw [← h.flag, aux_eq_lem_14838 G (f := f 1) (g := u) fun a b => by rw [hf, one_pow, one_smul]]
  · have hT' := (G'.aux_iff_lem_1086 T).2 fun i => by rw [ge, lt]; exact hP i
    rw [mul_assoc, hU, mul_assoc, hu]
    exact (hT i).mul ((hT _).mul ((hT' j).mul (hT j)))

end aux_sym_4249.aux_sym_1256.AuxNs2227
