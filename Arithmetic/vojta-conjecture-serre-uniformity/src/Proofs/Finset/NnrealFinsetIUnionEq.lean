import Proofs.General.AuxLemmas597
import Proofs.General.CardLe3
import Proofs.General.AuxLemmas511

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_4249.aux_sym_1256
open aux_sym_5167.E (auxDef_263 AuxNs6477 aux_sym_10349 auxDef_1178)

namespace AuxNs3774

private theorem eq_of_nnreal_lem_44 {A : AuxStruct6} {n : ℕ} (S : AuxNs218 A n) {σ : Type} [Fintype σ]
    [DecidableEq σ] (a : σ × Fin n → ℝ≥0) :
    aux_sym_1573 S (aux_sym_3343 a a) 0 = √2 * aux_sym_1573 S a 0 := by
  unfold aux_sym_1573 aux_decl_973
  rw [← Real.sqrt_mul (by norm_num)]
  congr 1
  simp [Fintype.sum_prod_type, Fintype.sum_sum_type, aux_sym_3343, aux_decl_156]
  ring

end AuxNs3774

theorem aux_lem_17286 : auxDef_7601 := by
  intro aux_sym_4862 transfer aux_sym_10305 aux_sym_5813 aux_sym_2777 A n K hK 𝒜 σ _ _ _ _ Z z w a y e i c aux_sym_5944 hy hc
  obtain ⟨h_step_16083, hrep⟩ := hy
  obtain ⟨-, -, -, -, -, -, -, h_step_1208, h_step_20003, -, -, -, h_step_31943, -⟩ := aux_sym_5167.E.aux_lem_24737
  choose I hI using aux_sym_5944.1
  obtain ⟨V, I', hdisj, hV⟩ := h_step_1208 (Finset.univ.biUnion I) z
  have h_step_36678 : AuxNs6477 (Sum.elim Z V) (Sum.elim z z) 0 := by
    have h := h_step_20003 Z z 0 0 V (fun _ _ => 0) z (fun _ => 0) (Finset.univ.biUnion I) I' hV hdisj
      (fun _ => (dependsOn_const (0 : ℤ)).mono (Set.empty_subset _))
      (fun α => (hI α).mono
        (Finset.coe_subset.2 (Finset.subset_biUnion_of_mem I (Finset.mem_univ α))))
      aux_sym_5944 (fun _ => le_rfl) (by simp [aux_sym_297])
    simpa using h
  have h_step_30044 : ∀ β, Loc (V β) := fun β => h_step_36678.1 (.inr β)
  obtain ⟨g, hoff⟩ := h_step_31943 Z V 0 aux_sym_5944.1 h_step_30044 (by rw [hV.2]; exact aux_sym_5944.2)
  have hQ : c ≤ K.Q ^ 200 := by
    have h_step_14821 : K.Q ^ 60 ≤ K.Q ^ 200 := Nat.pow_le_pow_right (by linarith [hK.fld_374]) (by norm_num)
    omega
  have aux_sym_8186 := aux_sym_2777 K hK
  have h_step_11664 : K.AuxNs1457 c (g • y) := (aux_sym_8186.mv g y h_step_16083.1).2.2.1 c h_step_16083
  have ht := transfer K.S y (g • y) (aux_sym_8186.low c y h_step_16083 hQ) (aux_sym_8186.low c (g • y) h_step_11664 hQ)
  refine ⟨g, V, h_step_36678, ⟨?_, ?_⟩, AuxNs3774.eq_of_nnreal_lem_44 K.S a⟩
  · have h := aux_sym_8186.box c c y (g • y) h_step_16083 h_step_11664 (by omega)
    rwa [show c + c + 1 = 2 * c + 1 by omega] at h
  · refine (aux_sym_4862 K.S).mono ((aux_sym_4862 K.S).and hrep ht.2.2) ?_ ?_
    · push_cast
      nlinarith [hK.aux_le_lem_2325, hK.aux_le_lem_9047]
    · rintro P hP ⟨hR, -, hd, -⟩
      have hR' : K.S.AuxNs4076 P V w a (g • y) e (i * K.π) := by
        simpa using (aux_sym_10305 K.S P Z w a y e (i * K.π) hP hR).carry V id w g 0 aux_sym_5944.1 hoff
          ⟨⟨fun _ _ => rfl, Function.surjective_id⟩, fun _ _ => rfl⟩
      have hb := aux_sym_5813 K.S P Z V w w a a y (g • y) e e (i * K.π) K.S.aux_sym_79 hP aux_sym_5944.1 h_step_30044 hR hR' hd
      exact ⟨hb.1, fun E hE => (hb.2 E hE).trans (by linarith [hK.aux_le_lem_3550])⟩

end aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388
