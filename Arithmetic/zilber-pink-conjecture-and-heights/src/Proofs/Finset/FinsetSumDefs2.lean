module
public import Proofs.Measure.MeasurePolyMatrixDefs8
public import Proofs.Measure.MeasurePolyMatrix16
public import Proofs.Topology.TendstoNhdsFilterEq11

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
  have aux_sym_6589 : Ring.choose (b - a) n = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
      Ring.choose (-a) p.1 * Ring.choose b p.2 := by
    rw [sub_eq_neg_add]; exact Ring.add_choose_eq n (Commute.all _ _)
  simp only [aux_decl_691, Finset.mul_sum, Finset.sum_mul, aux_eq_lem_2047, aux_sym_6589, Int.cast_sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp [auxDef_8940]

namespace AuxNs2904
variable (h : AuxNs2904 G P u w)
include h

theorem aux_eq_zero_lem_386 (n : ℕ) {a b : ℤ} (hab : b - n < a) : G.π a * aux_decl_691 G u n * G.π b = 0 := by
  rw [aux_eq_lem_5241]
  rcases lt_or_ge b a with hba | hba
  · rw [h.up a b hba, smul_zero]
  · lift b - a to ℕ using sub_nonneg.2 hba with m hm
    rw [Ring.choose_natCast, Nat.choose_eq_zero_of_lt (by omega)]
    simp

theorem aux_le_lem_3451 (n : ℕ) (j : ℤ) : (G.aux_decl_218 j).linearMapDef_4 (w * aux_decl_691 G u n) ≤ G.aux_decl_218 (j - n) := by
  rw [AuxStruct26.Sub.aux_eq_lem_2636, ← AuxStruct26.Sub.aux_eq_lem_13938 (G.aux_decl_218 (j - n)), ← h.inv_mul, AuxStruct26.Sub.aux_eq_lem_2636, h.flag]
  refine AuxStruct26.Sub.aux_le_lem_3456 w (AuxStruct26.Sub.sum_le_of_finset_lem_125 fun p hp => ?_)
  calc _ = (((G.aux_decl_218 j).linearMapDef_4 (G.aux_sym_262 (auxDef_8940 K 1 0 p.2))).linearMapDef_4 u).linearMapDef_4 (G.aux_sym_262 (auxDef_8940 K (-1) 0 p.1)) := by
          simp only [AuxStruct26.Sub.aux_eq_lem_2636]
    _ ≤ (P j).linearMapDef_4 (G.aux_sym_262 (auxDef_8940 K (-1) 0 p.1)) :=
          h.flag j ▸ AuxStruct26.Sub.aux_le_lem_3456 _ (AuxStruct26.Sub.aux_le_lem_3456 _ (aux_lem_20672 G _ j))
    _ ≤ P (j - p.1) := h.aux_sym_2126 _ _
    _ ≤ P (j - n) := h.anti (by have := Finset.HasAntidiagonal.mem_antidiagonal.1 hp; omega)

theorem aux_eq_zero_lem_1590 (n : ℕ) {a b : ℤ} (hab : a ≠ b - n) : G.π a * (w * aux_decl_691 G u n * G.π b) = 0 := by
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · refine aux_eq_zero_lem_122 G ?_ hlt
    rw [aux_eq_lem_10447]
    exact (AuxStruct26.Sub.aux_le_lem_3456 _ (G.aux_le_lem_8385 le_rfl)).trans (h.aux_le_lem_3451 n b)
  · rw [mul_assoc w, ← mul_assoc]
    refine aux_eq_zero_lem_811 G fun d => ?_
    rcases lt_or_ge d a with hd | hd
    · rw [h.fld_2974 a d hd, zero_mul]
    · rw [mul_assoc, ← mul_assoc (G.π d), h.aux_eq_zero_lem_386 n (by omega), mul_zero]

private theorem aux_eq_lem_123 {c : ℤ} {X : M.toAuxStruct26.subalgebraDef_25} (hX : ∀ d, c < d → G.π d * X = 0) :
    G.π c * w * X = G.π c * w * G.π c * X :=
  aux_eq_lem_2770 G c fun d hd => by
    rcases lt_or_gt_of_ne hd with hd | hd
    · rw [h.fld_2974 c d hd, zero_mul]
    · rw [mul_assoc, hX d hd, mul_zero]

private theorem aux_eq_lem_13987 (c : ℤ) : G.π c * w * G.π c = G.π c := by
  have e := h.aux_eq_lem_123 (X := u * G.π c) fun d hd => by rw [← mul_assoc, h.up d c hd]
  simp only [mul_assoc] at e
  rw [← mul_assoc (G.π c) u, h.diag, ← mul_assoc w, h.inv_mul, one_mul, G.idem] at e
  rw [mul_assoc, ← e]

theorem aux_lem_10363 (n : ℕ) (a b : ℤ) : G.π a * u * G.π (b - n) * u * G.π b =
    ((Ring.choose (b - a) n : ℤ) : K) • (G.π a * u * G.π b) := by
  have top : G.π (b - n) * (w * aux_decl_691 G u n * G.π b) = G.π (b - n) * u * G.π b := by
    simp only [← mul_assoc]
    rw [mul_assoc (G.π (b - n) * w), h.aux_eq_lem_123 (X := aux_decl_691 G u n * G.π b) fun d hd => by
        rw [← mul_assoc, h.aux_eq_zero_lem_386 n (by omega)],
      h.aux_eq_lem_13987, ← mul_assoc, aux_eq_lem_5241, sub_sub_cancel]
    simp [Ring.choose_natCast]
  calc _ = G.π a * u * G.π (b - n) * (w * aux_decl_691 G u n * G.π b) := by
        simp only [mul_assoc] at top ⊢
        rw [top]
    _ = G.π a * (u * w) * aux_decl_691 G u n * G.π b := by
        rw [← aux_eq_lem_2770 G (b - n) fun d hd => by rw [mul_assoc, h.aux_eq_zero_lem_1590 n hd, mul_zero]]
        simp only [mul_assoc]
    _ = _ := by rw [h.mul_inv, mul_one, aux_eq_lem_5241]

theorem aux_lem_4866 (α : K) : ∃ f : M.toAuxStruct26.subalgebraDef_25,
    ∀ a b, G.π a * f * G.π b = α ^ (b - a).toNat • (G.π a * u * G.π b) := by
  by_cases hα : α = 0
  · refine ⟨1, fun a b => ?_⟩
    rcases lt_trichotomy a b with hab | rfl | hab
    · simp [G.aux_sym_8686 a b hab.ne, hα, show (b - a).toNat ≠ 0 by omega]
    · simp [G.idem, h.diag]
    · simp [G.aux_sym_8686 a b hab.ne', h.up a b hab]
  · refine ⟨G.aux_sym_262 (fun i => α ^ (-i)) * u * G.aux_sym_262 (fun i => α ^ i), fun a b => ?_⟩
    rw [aux_eq_lem_2047]
    rcases lt_or_ge b a with hab | hab
    · rw [h.up a b hab, smul_zero, smul_zero]
    · rw [← zpow_add₀ hα, ← zpow_natCast, Int.toNat_of_nonneg (sub_nonneg.2 hab), neg_add_eq_sub]

theorem aux_eq_lem_4719 {f : K → M.toAuxStruct26.subalgebraDef_25}
    (hf : ∀ α a b, G.π a * f α * G.π b = α ^ (b - a).toNat • (G.π a * u * G.π b)) (α β : K) :
    f (α + β) = f α * f β := by
  have aux_sym_7739 : ∀ a c b, G.π a * f α * G.π c * (f β * G.π b) =
      (α ^ (c - a).toNat * β ^ (b - c).toNat) • (G.π a * u * G.π c * u * G.π b) := fun a c b => by
    have := congrArg₂ (· * ·) (hf α a c) (hf β c b)
    simpa only [smul_mul_smul_comm, mul_assoc, ← mul_assoc (G.π c) (G.π c), G.idem] using this
  have out : ∀ a c b, c < a ∨ b < c → G.π a * f α * G.π c * (f β * G.π b) = 0 := fun a c b hc => by
    rw [aux_sym_7739]
    rcases hc with hc | hc
    · simp [h.up a c hc]
    · simp only [mul_assoc]
      simp [← mul_assoc (G.π c), h.up c b hc]
  refine aux_eq_lem_14838 G fun a b => ?_
  rw [hf, show G.π a * (f α * f β) * G.π b = G.π a * f α * (f β * G.π b) by simp only [mul_assoc]]
  rcases lt_or_ge b a with hab | hab
  · rw [h.up a b hab, smul_zero, eq_comm]
    exact aux_eq_zero_lem_811 G fun c => out a c b (by omega)
  obtain ⟨N, rfl⟩ : ∃ N : ℕ, b = a + N := ⟨(b - a).toNat, by omega⟩
  have hs := aux_sym_684 G (f := G.π a * f α) (g := f β * G.π (a + N))
    ((Finset.range (N + 1)).image fun m : ℕ => a + m) fun c hc => out a c _ <| by
      by_contra hn
      exact hc (Finset.mem_image.2 ⟨(c - a).toNat, Finset.mem_range.2 (by omega), by omega⟩)
  rw [hs, Finset.sum_image (by simp),
    show (a + N - a).toNat = N by omega, add_pow, Finset.sum_smul]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hm : m ≤ N := Finset.mem_range_succ_iff.1 hm
  have hb := h.aux_lem_10363 (N - m) a (a + N)
  rw [show a + (N : ℤ) - ((N - m : ℕ) : ℤ) = a + m by omega] at hb
  rw [aux_sym_7739, hb, smul_smul, show (a + m - a).toNat = m by omega, show (a + N - (a + m)).toNat = N - m by omega,
    add_sub_cancel_left]
  simp [Ring.choose_natCast, Nat.choose_symm hm]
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
  obtain ⟨G', aux_sym_1561, hlt⟩ := aux_lem_25785 G anti c
  obtain ⟨u₀, hu⟩ := G.aux_lem_233 G'.π
  obtain ⟨w₀, hw⟩ := G'.aux_lem_233 G.π
  have h : AuxNs2904 G P u₀ w₀ :=
    { anti, aux_sym_2126 := k
      flag := fun i => (aux_eq_lem_14978 hlt hu i).trans (aux_sym_1561 i)
      mul_inv := aux_eq_lem_2043 (fun i => (hlt i).symm) hw hu
      inv_mul := aux_eq_lem_2043 hlt hu hw
      up := fun _ _ hab => aux_eq_zero_lem_1847 hlt hu hab
      fld_2974 := fun _ _ hab => aux_eq_zero_lem_1025 hlt hw hab
      diag := aux_eq_lem_2276 hlt hu }
  choose U hU using fun l : ℕ => G.aux_lem_233 fun j => G.π (j - l) * u₀
  choose f hf using h.aux_lem_4866
  refine ⟨U, f, G.aux_eq_lem_1357 fun i => by simp [hU, h.diag],
    fun i l => G.aux_eq_lem_1357 fun j => ?_, fun α i l => ?_, fun α i j hij => by rw [hf, h.up i j hij, smul_zero],
    h.aux_eq_lem_4719 hf, fun i => ?_, fun T hT hS l => ?_⟩
  · rw [mul_assoc (G.π i), hU, mul_assoc (U l), G.aux_eq_lem_7251]
    split_ifs with hj
    · rw [← hj, hU, add_sub_cancel_right, ← mul_assoc, ← mul_assoc, G.idem]
    · rw [mul_zero, ← mul_assoc, ← mul_assoc, G.aux_sym_8686 _ _ (by omega), zero_mul, zero_mul]
  · rw [hf, hU, add_sub_cancel_right, add_sub_cancel_left]; simp
  · rw [show f 1 = u₀ from aux_eq_lem_14838 G fun a b => by simp [hf]]
    exact h.flag i
  · have hT' : ∀ i, Stab (G'.π i) T := (G'.aux_iff_lem_1086 T).2 fun i => by rw [aux_sym_1561, hlt]; exact hS i
    refine G.aux_lem_25929 fun a b => ?_
    rw [mul_assoc, hU, mul_assoc _ u₀, hu]
    exact (hT a).mul ((hT _).mul ((hT' b).mul (hT b)))

end aux_sym_4249.aux_sym_1256.AuxNs2227
