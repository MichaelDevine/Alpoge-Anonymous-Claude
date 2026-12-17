import Proofs.Measure.MeasurableMeasureMatrixLe4
import Proofs.IntermediateField.IntermediateFieldMvpolyMatrix72
import Proofs.Matrix.MatrixTraceFinrankLe
import Proofs.General.AuxLemmas1599
import Proofs.Measure.MeasureMatrixSubmodule15
import Proofs.Measure.MeasureMatrixPrime13
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [aux_sym_4729.aux_sym_10314.Sc]
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_10278.M
open Matrix Filter Topology aux_sym_6671.L aux_sym_6671.E aux_sym_6671.E.AuxNs4262 MeasureTheory RealInnerProductSpace
open W (aux_sym_11009 aux_sym_1372 aux_sym_816 aux_sym_995 AuxNs5263)
open aux_sym_9078.aux_sym_3096.aux_sym_787 (aux_sym_5800)
open H.AuxNs991 (aux_lem_27992)
theorem aux_lem_29260 (aux_sym_6806 : aux_sym_8323) (gp : auxDef_144) (num : AuxNs3008) (aux_sym_10937 : AuxNs2779) (aux_sym_9570 : aux_sym_6529.auxDef_4023) (tr : aux_sym_10769) (aux_sym_4243 : auxDef_8510) (aux_sym_3555 : aux_sym_4729.aux_sym_10314.auxDef_12687) (aux_sym_1247 : aux_sym_9078.AuxNs459) (aux_sym_3463 : auxDef_191)
    (aux_sym_1539 : auxDef_6171) (aux_sym_10069 : AuxNs1020) (aux_sym_5619 : AuxNs3924) : AuxNs5179 := by
  intro D₀ y₀ t₀ cut n
  obtain ⟨s₀, -, aux_sym_6069, aux_sym_3129⟩ := cut.aux_sym_10990
  obtain ⟨r, hr, aux_sym_3166, Z₀, T₀, hz⟩ := prime_norm_le_lem aux_sym_6069
  obtain ⟨aux_sym_10146, aux_sym_10091⟩ := norm_le_of_prime_lem_30 T₀ hz
  obtain ⟨d, aux_sym_5344⟩ := aux_sym_6529.aux_sym_7990.aux_le_lem_6710 num aux_sym_5619 s₀ aux_sym_3129 n
  obtain ⟨c1, -, num⟩ := num n
  obtain ⟨c2, aux_sym_10937⟩ := aux_sym_10937 n
  obtain ⟨aux_sym_10046, aux_sym_10069⟩ := aux_sym_10069 n
  have := Fact.mk gp
  obtain ⟨c, hc⟩ := aux_le_lem_1135 n r d c1 c2 aux_sym_10146 aux_sym_10046
  refine ⟨c, (), trivial, fun D ι X t sp le b _ Z h hh aux_sym_4982 => ?_⟩
  obtain ⟨Z', ν, T, n1, aux_sym_6544, aux_sym_1186, aux_sym_9071⟩ := aux_sym_10091 D ι X b
  replace aux_sym_5344 := aux_sym_5344 D ι X sp le b
  replace aux_sym_10937 := aux_sym_10937 D X le sp b.2.2.2.2.1 3
  obtain ⟨p, m, v1, v2, v3⟩ := aux_sym_10069 D X le sp b.2.2.2.2.1
  have hu := fun α => mem_of_coprime_lem_6 (r := r) (α := α) (by omega) fun α q => aux_sym_9570 D α q sp
  replace hc := hc (X + Z + 2) (by omega)
  generalize aux_sym_816 ι y₀ = y at aux_sym_5344 aux_sym_4982 ⊢
  have hy := aux_sym_5344.1
  have nn : ∀ v, 0 ≤ aux_sym_8639 D y v := fun v => (aux_sym_10142 hy).2.posSemidef.dotProduct_mulVec_nonneg v
  try dsimp only at hc
  generalize hW : (X + Z + 2 + (X + Z + 2) ^ d) ^ c2 = W at hc
  generalize hE : 16 * c1 * W + 2 + 16 * (X + Z + 2) = E at hc
  generalize hY : 2 * ((2 * ((2 * n ^ 4 * (1 + aux_sym_10046) ^ c1 * E + 1) * (1 + aux_sym_10046) ^ c1) + 1) ^ n) ^ n * (X + Z + 2) ^ aux_sym_10046 = Y at hc
  have op : ∀ x ∈ D.X, ∀ x' ∈ D.X, aux_decl_452 D x' x ≤ aux_sym_10046 ^ 2 → ∀ v, 0 ≤ aux_sym_8639 D x' v → aux_sym_8639 D x v ≤ ((1 + aux_sym_10046) ^ c1 : ℕ) ^ 2 * aux_sym_8639 D x' v :=
    fun x a x' b l v p => ((num D le x a x' b).2.2.2.1 v).trans (mul_le_mul_of_nonneg_right (le_trans (by
      have := Real.sqrt_le_iff.2 ⟨Nat.cast_nonneg aux_sym_10046, l⟩
      push_cast; gcongr) (le_self_pow₀ (by exact_mod_cast Nat.one_le_pow _ _ (by omega)) two_ne_zero)) p)
  have aux_sym_4711 : ∀ (Z' : ℕ) x, AuxNs5263 D Z' x → X + Z' + 2 ≤ X + Z + 2 + (X + Z + 2) ^ d → ∀ γ ∈ D.aux_sym_5807 3, γ ≠ 1 →
      1 ≤ W * aux_decl_452 D x (aux_sym_47 γ x) := fun Z' x a l γ m n => (((aux_sym_10937 Z' x a).2 γ m n dvd_rfl).1).trans (mul_le_mul_of_nonneg_right
    (by rw [← hW]; exact_mod_cast Nat.pow_le_pow_left l c2) ((aux_sym_10142 a.1).2.posSemidef.dotProduct_mulVec_nonneg _))
  obtain ⟨α, a1, g, a2, a3, aux_sym_6438⟩ := norm_le_of_prime_finset_lem (aux_decl_585 aux_sym_3555 aux_sym_1247) aux_sym_3463 aux_sym_1539 sp aux_sym_3166 T n1 aux_sym_6544 aux_sym_1186 hu hy ⟨h, hh⟩ (c := aux_sym_10046) (V := (X + Z + 2) ^ aux_sym_10046)
    (R := (1 + aux_sym_10046) ^ c1) (E := E) (W := W) (num D le y hy y hy).2.2.2.2.2.2.1 (by omega) (fun g l => by
      have gy := (aux_decl_416 g).2 y hy
      refine ⟨fun v => ?_, fun v => ?_⟩
      · have := op y hy _ gy (((aux_sym_6806 D y hy).2.2.1 _ gy).2.2.1 ▸ l) (g.1 *ᵥ v)
        rw [aux_eq_lem_10397] at this
        exact this (nn v)
      exact (aux_sym_4730.aux_sym_5800.aux_eq_lem_6306 (aux_decl_416 g).1 y v).ge.trans (op _ gy y hy l v (nn v)))
    (fun x e => e.elim (fun e => e ▸ aux_sym_4711 _ y aux_sym_5344 (by
      have : (X + 2) ^ d ≤ (X + Z + 2) ^ d := by gcongr; omega
      omega)) fun e => e ▸ aux_sym_4711 Z _ aux_sym_4982 (by omega)) v1 v2 (fun s => (v3 s).trans (by push_cast; gcongr; simp))
    (j := Nat.log 2 Y + 1) (lt_of_le_of_lt (by
      rw [← hY]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (pow_le_pow (pow_le_pow (by gcongr) (by omega) le)
        (Nat.one_le_pow _ _ (by omega)) le))) (Nat.lt_pow_succ_log_self one_lt_two Y))
  refine ⟨α, ⟨aux_lem_33483 a1, hu α a1, (of_norm_lem_7 a1 (Nat.succ_ne_zero _) (a3.trans ?_)).imp fun q h => ⟨h.1, h.2.1.trans hc, h.2.2⟩⟩, fun v => ?_⟩
  · have : ((2 ^ aux_sym_10146) ^ 4) ^ (Nat.log 2 Y + 1 + 1) * (X + 2) ^ aux_sym_10146 ≤ (4 * Y) ^ (aux_sym_10146 * 4) * (X + Z + 2) ^ aux_sym_10146 := by
      have := Nat.pow_log_le_self 2 (show Y ≠ 0 by rw [← hY]; positivity)
      rw [← pow_mul 2, pow_right_comm]
      gcongr <;> omega
    rw [Nat.cast_succ]
    exact add_le_add_left ((aux_sym_9071 g _ a2).trans (by exact_mod_cast this)) 1
  have aux_sym_10280 : (16 * Z + 1 : ℝ) ≤ E := by exact_mod_cast (by omega : 16 * Z + 1 ≤ E)
  have aux_sym_8455 : (0 : ℝ) ≤ Z := Nat.cast_nonneg Z
  refine (mul_le_mul_of_nonneg_left (aux_sym_6438 v) aux_sym_8455).trans (mul_assoc _ _ (aux_sym_8639 D y v) ▸ mul_le_of_le_one_left (nn v) ?_)
  rw [div_pow, mul_div_assoc', div_le_one (pow_pos (by linarith) 2)]
  nlinarith
end aux_sym_6671.aux_sym_10278.M
