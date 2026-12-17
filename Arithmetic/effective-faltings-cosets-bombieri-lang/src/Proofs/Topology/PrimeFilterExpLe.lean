module

public import Proofs.Topology.PrimeFilterCompactLe
public import Proofs.Polynomial.PolyPrimeEventuallyExists
import Proofs.Topology.PrimeTendstoEventually

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace aux_sym_4249.AuxNs65
variable {V P : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]

theorem log_sum_le_of_prime_lem_9 (C : MinimalFlatLiouvilleBundle) {T : (∀ v, X v) → ℚ} (hT : Integral T) (h0 : T ≠ 0) (y : V → AuxNs119) (t : V)
    (A : Finset (X t)) (hA : ∀ x, T x ≠ 0 → x t ∈ A) {h_step_565 j h G : ℝ} (aux_sym_6897 : 0 < h_step_565) (hj : 0 ≤ j)
    (hG : Flat.aux_sym_9435 y ≤ G) (h_step_41509 : 0 < G) (h_step_7003 : AuxNs5263 T y (C.F.val (aux_sym_2072 T y) - h_step_565) (Real.log A.card - j))
    (hh : ∀ a, open Classical in ∑ x with x t = a, |(T x : ℝ)| ≤ Real.exp h)
    (S : Finset ℕ) (hS : ∀ ℓ ∈ S, ℓ.Prime) (z : ℕ → AuxNs453 V) :
    ∑ ℓ ∈ S, Real.log ℓ * (C.F.val (aux_sym_2072 (aux_sym_6806 T (z ℓ).aux_sym_4751) y) - aux_decl_224 C.F.toAuxStruct18 ℓ G (aux_sym_6806 T (z ℓ).aux_sym_4751) y) ≤
      h + j := by
  have _ : Nonempty V := ⟨t⟩
  obtain ⟨w, hw⟩ := AuxNs453.aux_lem_5088 fun ℓ : S => z ℓ
  obtain ⟨ord, h_step_26621, ht⟩ := AuxNs4752.aux_lem_1438 t
  have aux_sym_6598 : AuxNs4752.AuxNs469 (aux_sym_6806 T w.aux_sym_4751) y ord (h + 0) (j + 0)
      {F | C.F.val (aux_sym_2072 (aux_sym_6806 T w.aux_sym_4751) y) - h_step_565 ≤ F.val (aux_sym_2072 (aux_sym_6806 T w.aux_sym_4751) y)} := by
    refine (AuxNs4752.of_exp_log_lem h_step_26621 ht A hA (fun F hF => h_step_7003 F ?_) hh).aux_sym_6806 (AuxNs4752.aux_lem_21753 h_step_26621 w) h0 w.aux_ne_zero_lem_1179
    rw [Set.mem_ofPred_eq, C.F.mul _ _ y h0 w.aux_ne_zero_lem_1179, F.mul _ _ y h0 w.aux_ne_zero_lem_1179, AuxNs4752.aux_eq_lem_11991 F C.F] at hF
    linarith
  rw [add_zero, add_zero] at aux_sym_6598
  refine le_trans (sum_le_sum fun ℓ hℓ => mul_le_mul_of_nonneg_left ?_ (Real.log_natCast_nonneg ℓ))
    (aux_sym_6598.log_sum_le_lem_64 C (hT.aux_sym_6806 w.aux_decl_440) (aux_ne_zero_lem_132 h0 w.aux_ne_zero_lem_1179) aux_sym_6897 hj hG h_step_41509 hS)
  exact AuxNs4752.aux_le_lem_7589 (hS ℓ hℓ) ((C.F.aux_eq_lem_6618 y).trans_le hG) h_step_41509 hw h0 ⟨ℓ, hℓ⟩

theorem aux_sym_939 (C : MinimalFlatLiouvilleBundle) [Nonempty V] {ℓ : ℕ} (hℓ : ℓ.Prime) (y : V → AuxNs119) {G : ℝ} (hG : Flat.aux_sym_9435 y ≤ G)
    (h_step_41509 : 0 < G) : AuxNs5212 C.F.toAuxStruct18 ℓ G y := by
  intro z
  let one : (V → Unit) → ℚ := finset_aux univ
  have aux_sym_3753 : ∀ x, one x = 1 := fun x => by simp [one, finset_aux]
  have h_step_7003 : AuxNs5263 one y (C.F.val (aux_sym_2072 one y) - 1) (Real.log (univ : Finset Unit).card - 0) := fun F _ => by
    simpa using log_card_of_finset_lem (M := Unit) F univ_nonempty y
  have hA := log_sum_le_of_prime_lem_9 C (of_finset_lem_158 _) (ne_zero_of_finset_lem_31 _) y (Classical.arbitrary V) univ (fun _ _ => mem_univ _)
    (h := 0) one_pos le_rfl hG h_step_41509 h_step_7003 (fun a => by simp [finset_aux]) {ℓ} (by simpa) fun _ => z
  have he : AuxNs2333 (aux_sym_6806 one z.aux_sym_4751) z.aux_sym_4751 :=
    AuxNs2333.aux_lem_132 (fun _ => Equiv.punitProd _) fun x => by simp [aux_sym_6806, aux_sym_3753]
  have hd := AuxNs4752.aux_eq_lem_8132 hℓ ((C.F.aux_eq_lem_6618 y).trans_le hG) h_step_41509 he z.aux_ne_zero_lem_1179
  rw [sum_singleton, add_zero, ← AuxNs4752.auxDef_8751, hd, AuxNs4752.auxDef_8751] at hA
  exact sub_nonpos.1 (nonpos_of_mul_nonpos_right hA (Real.log_pos (by exact_mod_cast hℓ.one_lt)))

theorem log_sum_le_of_prime_lem_5 (C : MinimalFlatLiouvilleBundle) {T : (∀ v, X v) → ℚ} (hT : Integral T) (h0 : T ≠ 0) (y : V → AuxNs119) (t : V)
    (A : Finset (X t)) (hA : ∀ x, T x ≠ 0 → x t ∈ A) {h_step_565 j h G : ℝ} (aux_sym_6897 : 0 < h_step_565) (hj : 0 ≤ j)
    (hG : Flat.aux_sym_9435 y ≤ G) (h_step_41509 : 0 < G) (h_step_7003 : AuxNs5263 T y (C.F.val (aux_sym_2072 T y) - h_step_565) (Real.log A.card - j))
    (hh : ∀ a, open Classical in ∑ x with x t = a, |(T x : ℝ)| ≤ Real.exp h)
    (S : Finset ℕ) (hS : ∀ ℓ ∈ S, ℓ.Prime) :
    ∑ ℓ ∈ S, Real.log ℓ * (C.F.val (aux_sym_2072 T y) - auxDef_11726 C.F.toAuxStruct18 ℓ G T y) ≤ h + j := by
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  obtain ⟨ε, hε, hεδ⟩ := exists_pos_mul_lt hδ (∑ ℓ ∈ S, Real.log ℓ)
  have hz (ℓ : ℕ) : ∃ z : AuxNs453 V, aux_decl_224 C.F.toAuxStruct18 ℓ G (aux_sym_6806 T z.aux_sym_4751) y - C.F.val (aux_sym_2072 z.aux_sym_4751 y) <
      auxDef_11726 C.F.toAuxStruct18 ℓ G T y + ε := by
    obtain ⟨_, ⟨z, rfl⟩, hz⟩ := Real.lt_sInf_add_pos
      (s := {r | ∃ z : AuxNs453 V, r = aux_decl_224 C.F.toAuxStruct18 ℓ G (aux_sym_6806 T z.aux_sym_4751) y - C.F.val (aux_sym_2072 z.aux_sym_4751 y)})
      ⟨_, ⟨0, Fin.elim0, Fin.elim0⟩, rfl⟩ hε
    exact ⟨z, hz⟩
  choose z hz using hz
  have hsum : ∑ ℓ ∈ S, Real.log ℓ * (C.F.val (aux_sym_2072 T y) - auxDef_11726 C.F.toAuxStruct18 ℓ G T y) ≤ ∑ ℓ ∈ S, (Real.log ℓ *
      (C.F.val (aux_sym_2072 (aux_sym_6806 T (z ℓ).aux_sym_4751) y) - aux_decl_224 C.F.toAuxStruct18 ℓ G (aux_sym_6806 T (z ℓ).aux_sym_4751) y) + Real.log ℓ * ε) := by
    refine sum_le_sum fun ℓ _ => ?_
    rw [← mul_add, C.F.mul _ _ y h0 (z ℓ).aux_ne_zero_lem_1179]
    exact mul_le_mul_of_nonneg_left (by linarith [hz ℓ]) (Real.log_natCast_nonneg ℓ)
  rw [sum_add_distrib, ← sum_mul] at hsum
  linarith [log_sum_le_of_prime_lem_9 C hT h0 y t A hA aux_sym_6897 hj hG h_step_41509 h_step_7003 hh S hS z]

def _root_.aux_sym_4249.MinimalFlatLiouvilleBundle.auxDef_11981 (C : MinimalFlatLiouvilleBundle) [Nonempty V] {ℓ : ℕ} (hℓ : ℓ.Prime) (y : V → AuxNs119)
    (hy : 0 < Flat.aux_sym_9435 y) : AuxNs2581 V :=
  AuxNs65.auxDef_11981 hℓ (C.F.aux_eq_lem_6618 y).le hy (aux_sym_939 C hℓ y le_rfl hy)

end aux_sym_4249.AuxNs65
