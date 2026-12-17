import Proofs.LinearMap.LinearMapRingHomAlgHom2

noncomputable section

namespace aux_sym_5167.AuxNs6291.AuxNs253

open Module
open scoped Classical

namespace AuxNs2873

variable {k F : Type} [Field k] [Field F] [Algebra k F] [AuxNs699 k F]

theorem symbol (hL : AuxNs2638) (hC : algHomDef_52) (hA : derivationDef_52) (hO : derivationDef_15) (X : Frame k F) (n : ℤ)
    (z : aux_sym_9762 k F → F) (hz : ∀ P : aux_sym_9762 k F, P.aux_sym_61 (z P) = 1) (Y : aux_sym_10109 k F (aux_sym_9762 k F))
    (hc : ∀ P i q, Y.c P i q = aux_decl_138 X n (z P) P i q) (ht : ∀ P i, Y.t P i = z P ^ i * X.D (z P) ^ n)
    (f : F) : ∃ T : End k F, (∀ q, T q = aux_decl_27 X n (aux_sym_31 X f) q) ∧
      Y.AuxNs323 n T fun P i => P.aux_decl_4 (z P) i (f * X.D (z P)) := by
  obtain ⟨hlift, h_step_20501⟩ := (hA k F X).2.1 f
  obtain ⟨-, hP⟩ := hO k F X 0 (aux_sym_31 X f) hlift
  have hG : ∀ P i g, Y.G P i g ↔ P.aux_decl_218 (i - n * X.K P) g := fun P i g => by
    simp only [aux_sym_10109.G, hc]
    exact aux_iff_lem_1154 hC X n (hz P) i g
  have hα : ∀ P i, P.aux_decl_4 (z P) i (f * X.D (z P)) = aux_decl_138 X (-1) (z P) P i f := fun P i => by
    simp only [aux_decl_138, zpow_neg_one, div_inv_eq_mul]
  have hB := aux_lem_30179 hL hC X z hz (-1) f
  simp only [zpow_neg_one, div_inv_eq_mul, ← h_step_20501] at hB
  set N := 1 + ∑ P ∈ hB.toFinset, (-(P.aux_sym_61 (aux_sym_31 X f (z P)))).toNat with h_step_50861
  have hN : ∀ P : aux_sym_9762 k F, P.aux_decl_218 (1 - N) (aux_sym_31 X f (z P)) := fun P => by
    by_cases h : P.aux_decl_218 0 (aux_sym_31 X f (z P))
    · exact h.imp_right fun h' => le_trans (by omega) h'
    · have h1 : (-(P.aux_sym_61 (aux_sym_31 X f (z P)))).toNat ≤ ∑ P ∈ hB.toFinset, (-(P.aux_sym_61 (aux_sym_31 X f (z P)))).toNat :=
        Finset.single_le_sum (f := fun P => (-(P.aux_sym_61 (aux_sym_31 X f (z P)))).toNat) (fun _ _ => Nat.zero_le _)
          (hB.mem_toFinset.2 h)
      have h2 := Int.self_le_toNat (-(P.aux_sym_61 (aux_sym_31 X f (z P))))
      right
      omega
  let T : End k F :=
    { toFun := aux_decl_27 X n (aux_sym_31 X f)
      map_add' := fun a b => by simp only [aux_decl_27, map_add]; ring
      map_smul' := fun c a => by
        simp only [aux_decl_27, h_step_20501, RingHom.id_apply, Algebra.smul_def]
        simp only [Derivation.leibniz, Derivation.map_algebraMap, smul_eq_mul, mul_zero, add_zero]
        ring }
  refine ⟨T, fun q => rfl, ⟨⟨hB.toFinset, N, fun P i g hg => ?_, fun P h_step_49761 g hg => ?_⟩, fun P j l => ?_, ?_⟩⟩
  · obtain ⟨h2, -⟩ := hP P (z P) (hz P)
    rw [hG] at hg ⊢
    rw [show i - (N : ℤ) - n * X.K P = i - n * X.K P - N by ring]
    exact (h2 N (hN P) _ g hg).2 n
  · obtain ⟨-, h3, -⟩ := hP P (z P) (hz P)
    have aux_sym_1561 : P.aux_decl_218 0 (aux_sym_31 X f (z P)) := by simpa using h_step_49761
    rw [hG, zero_sub] at hg ⊢
    exact (h3 aux_sym_1561 g).2 n hg
  · obtain ⟨-, -, -, h5⟩ := hP P (z P) (hz P)
    simp only [aux_sym_10109.m, hc, ht]
    show aux_decl_138 X n (z P) P j (aux_decl_27 X n (aux_sym_31 X f) _) = _
    rw [h5, h_step_20501]
  · simpa only [hα] using aux_lem_20102 hL hC X z hz (-1) f

end AuxNs2873

theorem aux_lem_12068 : auxDef_5123 := by
  intro hL hC hA hO k F _ _ _ _ X n z hz
  let Y : aux_sym_10109 k F (aux_sym_9762 k F) :=
    { c := fun P i => AuxNs2873.linearMapRingHomDef hC X n (hz P) i
      t := fun P i => z P ^ i * X.D (z P) ^ n
      fin := fun q => AuxNs2873.aux_lem_20102 hL hC X z hz n q
      dual := fun P i j => AuxNs2873.aux_eq_lem_14505 hC X n (hz P) i j }
  have hG : ∀ P i q, Y.G P i q ↔ P.aux_decl_218 (i - n * X.K P) q := fun P i q =>
    AuxNs2873.aux_iff_lem_1154 hC X n (hz P) i q
  refine ⟨Y, fun _ _ _ => rfl, hG, fun Q v => ?_,
    AuxNs2873.symbol hL hC hA hO X n z hz Y (fun _ _ _ => rfl) (fun _ _ => rfl)⟩
  obtain ⟨q, hq⟩ := AuxNs2873.approx hL hC X n z hz Q v
  exact ⟨q, fun y hy => by rw [aux_sym_10109.aux_eq_lem_10422]; exact hq y hy⟩

end aux_sym_5167.AuxNs6291.AuxNs253
