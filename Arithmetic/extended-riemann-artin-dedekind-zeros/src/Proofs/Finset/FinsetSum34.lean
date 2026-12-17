module
public import Proofs.Measure.MeasurePolyMatrixDefs8
public import Proofs.Measure.MeasureMatrixSubmoduleLe3

@[expose] public section

open scoped BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs1007
variable {K : Type} [Field K] {M : aux_sym_3844.{0} K}

def AuxNs3274 (P : ℤ → M.Sub Unit) (n : ℕ) (f : M.toAuxStruct26.subalgebraDef_25) : Prop := ∀ j, (P j).linearMapDef_4 f ≤ P (j - n)

namespace AuxNs3274
variable {P : ℤ → M.Sub Unit} {m n : ℕ} {f g : M.toAuxStruct26.subalgebraDef_25}

theorem mono (anti : Antitone P) (h : AuxNs3274 P m f) (hmn : m ≤ n) : AuxNs3274 P n f :=
  fun j => (h j).trans (anti (by omega))

theorem aux_sym_62 : AuxNs3274 P 0 1 := fun j => by rw [(P j).aux_eq_lem_13938, Nat.cast_zero, sub_zero]

theorem aux_sym_256 : AuxNs3274 P n 0 := fun j => (P j).aux_sym_7480.trans_le bot_le

theorem add (hf : AuxNs3274 P n f) (hg : AuxNs3274 P n g) : AuxNs3274 P n (f + g) :=
  fun j => ((P j).aux_le_lem_6401 f g).trans (sup_le (hf j) (hg j))

theorem smul (c : K) (hf : AuxNs3274 P n f) : AuxNs3274 P n (c • f) := fun j => by
  rintro _ ⟨x, hx, rfl⟩
  exact (P (j - n)).1.smul_mem c (hf j ⟨x, hx, rfl⟩)

theorem mul (hf : AuxNs3274 P m f) (hg : AuxNs3274 P n g) : AuxNs3274 P (m + n) (f * g) := fun j => by
  rw [(P j).aux_eq_lem_2636, show j - ((m + n : ℕ) : ℤ) = j - n - m by push_cast; ring]
  exact (AuxStruct26.Sub.aux_le_lem_3456 f (hg j)).trans (hf (j - n))
end AuxNs3274

variable (G : AuxStruct56 M) {P : ℤ → M.Sub Unit}

theorem sum_mem_of_finset_lem_5 {n : ℕ} {J : Type} (s : Finset J) {f : J → ℤ → K} (h : ∀ a ∈ s, AuxNs3274 P n (G.aux_sym_262 (f a))) :
    AuxNs3274 P n (G.aux_sym_262 (∑ a ∈ s, f a)) := by
  have h0 : G.aux_sym_262 0 = 0 := by simpa using G.aux_eq_lem_13710 0 0
  exact Finset.sum_induction f (fun g => AuxNs3274 P n (G.aux_sym_262 g))
    (fun a b ha hb => G.aux_sym_3092 a b ▸ ha.add hb) (h0 ▸ AuxNs3274.aux_sym_256) h

theorem aux_eq_lem_16302 (a b : ℤ) : auxDef_8940 K a b 0 = 1 :=
  funext fun i => by delta auxDef_8940; simp

theorem aux_eq_lem_5444 (n : ℕ) : auxDef_8940 K (-1) 0 (n + 1) = auxDef_8940 K (-1) (-1) n + auxDef_8940 K (-1) (-1) (n + 1) :=
  funext fun i => by
    delta auxDef_8940
    simp only [Pi.add_apply]
    rw [show -1 * i + 0 = -1 * i + -1 + 1 by ring, Ring.choose_succ_succ, Int.cast_add]

theorem finset_sum_mem_lem_62 (n : ℕ) : auxDef_8940 K 1 1 (n + 1) =
    (-1 : K) • ∑ a ∈ Finset.range (n + 1), auxDef_8940 K 1 1 a * auxDef_8940 K (-1) (-1) (n + 1 - a) := funext fun i => by
  have v := Ring.add_choose_eq (R := ℤ) (r := 1 * i + 1) (s := -1 * i + -1) (n + 1) (Commute.all _ _)
  rw [show 1 * i + 1 + (-1 * i + -1) = 0 by ring, Ring.choose_zero_succ,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => Ring.choose (1 * i + 1) a * Ring.choose (-1 * i + -1) b),
    Finset.sum_range_succ, Nat.sub_self, Ring.choose_zero_right, mul_one] at v
  delta auxDef_8940
  simp only [Pi.smul_apply, Finset.sum_apply, Pi.mul_apply, smul_eq_mul]
  rw [eq_neg_of_add_eq_zero_right v.symm]
  push_cast
  ring

theorem aux_lem_18412 (anti : Antitone P) (h : ∀ n, AuxNs3274 P n (G.aux_sym_262 (auxDef_8940 K (-1) (-1) n))) (n : ℕ) :
    AuxNs3274 P n (G.aux_sym_262 (auxDef_8940 K (-1) 0 n)) := by
  cases n with
  | zero => rw [aux_eq_lem_16302, G.aux_eq_lem_3361]; exact AuxNs3274.aux_sym_62
  | succ n => rw [aux_eq_lem_5444, G.aux_sym_3092]; exact ((h n).mono anti n.le_succ).add (h (n + 1))

theorem aux_lem_3028 (h : ∀ n, AuxNs3274 P n (G.aux_sym_262 (auxDef_8940 K (-1) (-1) n))) (n : ℕ) :
    AuxNs3274 P n (G.aux_sym_262 (auxDef_8940 K 1 1 n)) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => rw [aux_eq_lem_16302, G.aux_eq_lem_3361]; exact AuxNs3274.aux_sym_62
    | succ n =>
      rw [finset_sum_mem_lem_62, G.aux_eq_lem_13710]
      refine AuxNs3274.smul _ (sum_mem_of_finset_lem_5 G _ fun a ha => ?_)
      have ha := Finset.mem_range.1 ha
      have := (ih a (by omega)).mul (h (n + 1 - a))
      rwa [Nat.add_sub_cancel' (by omega : a ≤ n + 1), ← G.aux_sym_1490] at this

end aux_sym_4249.aux_sym_1256.AuxNs1007
