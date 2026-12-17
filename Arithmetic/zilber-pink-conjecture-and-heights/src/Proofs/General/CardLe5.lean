import Proofs.NumberField.NumberFieldPlaceMvpoly24
import Proofs.Prime.PrimeMod4
import Proofs.NumberField.NumberFieldFinrankLt
import Proofs.NumberField.NumberFieldPlaceFinrank5
import Proofs.NumberField.NumberFieldPlaceProd
import Proofs.NumberField.NumberFieldPlaceTrace2
import Proofs.NumberField.NumberFieldPlaceFinrank10
import Proofs.NumberField.NumberFieldPlaceFinrank17
import Proofs.NumberField.NumberFieldPlaceFinrankLe2
import Proofs.NumberField.NumberFieldPlaceMatrix14
import Proofs.WittVector.WittMvpolyMatrixMem
import Proofs.NumberField.NumberFieldPlaceFinrankLe19
import Proofs.General.AuxLeLemmas46
import Proofs.General.CardLe2

noncomputable section
namespace aux_sym_5167.AuxNs108
open aux_sym_5167.V.AuxNs391 aux_sym_5167.aux_sym_10058 aux_sym_5167.aux_sym_10058.aux_sym_5681

namespace AuxNs6019

theorem aux_le_lem_9751 {y c i j : ℕ} (hy : 2 ≤ y) (hc : c ≤ 2 ^ j) (hij : i + j ≤ 100) :
    c * y ^ i ≤ y ^ 100 :=
  calc c * y ^ i ≤ y ^ j * y ^ i := Nat.mul_le_mul_right _ (hc.trans (Nat.pow_le_pow_left hy j))
    _ = y ^ (j + i) := (pow_add y j i).symm
    _ ≤ y ^ 100 := Nat.pow_le_pow_right (by omega) (by omega)

theorem aux_le_lem_5760 {a : ℕ} {G G' : ℕ → ℕ} (hs : AuxNs57 a G G') (b : ℕ) : (b + 2) ^ 100 ≤ G' b := by
  obtain ⟨⟨hmono, h_step_19720⟩, h_step_25556⟩ := hs
  have aux_sym_8526 : id ≤ G := fun x => by
    have h1 : x + 2 ≤ (a + x + 2) ^ (a + 10) ^ 2 :=
      (by omega : x + 2 ≤ a + x + 2).trans (Nat.le_self_pow (by positivity) _)
    have h2 := h_step_19720 x
    unfold aux_sym_6031 at h2
    show x ≤ G x
    omega
  have hfb : (b + 2) ^ 100 ≤ G b := by
    have h2 := h_step_19720 b
    unfold aux_sym_6031 at h2
    have h3 : 100 ≤ (a + 10) ^ 2 := (Nat.pow_le_pow_left (by omega : 10 ≤ a + 10) 2).trans' (by norm_num)
    calc (b + 2) ^ 100 ≤ (a + b + 2) ^ 100 := Nat.pow_le_pow_left (by omega) 100
      _ ≤ (a + b + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega) h3
      _ ≤ G b := h2
  calc (b + 2) ^ 100 ≤ G b := hfb
    _ ≤ G^[8] (G b) := Function.id_le_iterate_of_id_le aux_sym_8526 8 (G b)
    _ = G^[9] b := (Function.iterate_succ_apply G 8 b).symm
    _ ≤ G' b := h_step_25556 b

theorem aux_le_lem_6765 {a : ℕ} {G G' : ℕ → ℕ} (hs : AuxNs57 a G G') (b : ℕ) : 16 * (b + 4) ^ 4 ≤ G' b := by
  have h1 : (b + 4) ^ 4 ≤ (2 * (b + 2)) ^ 4 := Nat.pow_le_pow_left (by omega) 4
  have h2 : 16 * (2 * (b + 2)) ^ 4 = 256 * (b + 2) ^ 4 := by ring
  have h3 : 256 * (b + 2) ^ 4 ≤ (b + 2) ^ 100 := aux_le_lem_9751 (j := 8) (by omega) (by norm_num) (by norm_num)
  have h4 := aux_le_lem_5760 hs b
  have h5 : 16 * (b + 4) ^ 4 ≤ 16 * (2 * (b + 2)) ^ 4 := Nat.mul_le_mul_left 16 h1
  omega

theorem aux_le_lem_10052 {a : ℕ} {G G' : ℕ → ℕ} (hs : AuxNs57 a G G') (b : ℕ) : 100 * (b + 2) ^ 4 ≤ G' b :=
  (aux_le_lem_9751 (j := 7) (by omega) (by norm_num) (by norm_num)).trans (aux_le_lem_5760 hs b)

theorem aux_le_lem_7463 {a : ℕ} {G G' : ℕ → ℕ} (hs : AuxNs57 a G G') (b : ℕ) : 20 * (b + 1) ≤ G' b := by
  have h1 : 32 * (b + 2) ^ 1 ≤ (b + 2) ^ 100 := aux_le_lem_9751 (j := 5) (by omega) (by norm_num) (by norm_num)
  have h2 := aux_le_lem_5760 hs b
  have h3 : 20 * (b + 1) ≤ 32 * (b + 2) ^ 1 := by rw [pow_one]; omega
  omega

end AuxNs6019

open AuxNs6019 AuxNs105.AuxNs6557 AuxNs105.AuxNs6557.AuxNs1483 AuxNs105.AuxNs6557.AuxNs4707 in
theorem aux_lem_7077 : AuxNs6019 := by
  have short := aux_lem_25456 (aux_lem_14939 aux_lem_30585) aux_lem_1296
  have aux_sym_7389 := aux_lem_26972 V.aux_lem_22519
  have merge := aux_lem_4137 (aux_lem_3574 aux_lem_30585) (aux_lem_30755 aux_lem_26868)
    (aux_lem_25739 aux_lem_26868 aux_lem_30585)
  refine ⟨fun a G G' hs => ?_, fun a G G' hs => ?_, fun a G G' hs => ?_⟩
  · intro μ _ _
    refine ⟨20 * ((Fintype.card μ : ℝ) + 1), ?_, short μ⟩
    exact_mod_cast aux_le_lem_7463 hs (Fintype.card μ)
  · intro N n k a' a'' κ E hn
    refine ⟨(E + 1) * (N + 1) * (κ + 1) * (a'' + 1) + a' + k,
      (aux_le_lem_2545 N k a' a'' κ E _ (by omega)).trans (aux_le_lem_6765 hs _),
      fun Γ k' hk' => aux_sym_7389 N n k a' a'' κ E hn Γ k' ?_⟩
    exact (aux_le_lem_68 N k a' a'' κ E Γ _ (by omega)).trans ((aux_le_lem_6765 hs _).trans hk')
  · intro ζ φ _ _ A g C hcard hC
    exact ⟨cardDef_87 ζ φ A C, (aux_le_lem_1246 ζ φ A g C hcard hC).trans (aux_le_lem_10052 hs g),
      merge ζ φ A C⟩

end aux_sym_5167.AuxNs108
