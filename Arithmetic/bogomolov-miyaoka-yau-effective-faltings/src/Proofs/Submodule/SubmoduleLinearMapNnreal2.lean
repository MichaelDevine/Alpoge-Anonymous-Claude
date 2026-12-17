import Proofs.Valuation.ValuationDerivationPoly2
import Proofs.Valuation.ValuationDerivationSubmoduleMem

namespace aux_sym_5167.AuxNs6291.AuxNs417

open Module TensorProduct
open scoped NNReal Classical

theorem aux_lem_9082 : auxDef_8788 := by
  intro cl hK hD hL k F _ _ _ _ X E i P hi
  obtain ⟨hloc, aux_sym_6199⟩ := hK k F X
  have hz := P.aux_eq_lem_12895 cl.fld_1474
  have h_step_18726 := P.aux_ne_zero_lem_266 cl.fld_1474
  set z := P.aux_sym_350
  obtain ⟨h0, hKP⟩ := X.aux_ne_zero_lem_1183 cl.fld_124 cl.aux_sym_4124 cl.fld_949 cl.fld_1197 P hz
  have aux_sym_1508 := (hD k F X P z hz).2
  set δ := (X.D z)⁻¹ • X.D with hδ
  let V : Submodule k F := (aux_sym_2217 k E).comap (LinearMap.mulLeft k (z ^ (-E P))) ⊓ aux_decl_367 P 0
  have reg : ∀ j, ∀ s ∈ box (aux_decl_367 P 0) V, P.aux_decl_218 0 (aux_sym_7426 δ j s) := fun j s hs =>
    of_submodule_lem_39 (p := fun s => P.aux_decl_218 0 (aux_sym_7426 δ j s))
      (fun u hu q hq => by
        simpa [eq_of_derivation_lem_311] using P.aux_sym_1014 cl.aux_sym_7194 ((hloc _ _ _).1 hu) ((aux_sym_1508 q ((hloc _ _ _).1 hq.2)).1 j))
      (fun s s' h h' => by rw [map_add]; exact cl.aux_sym_3120 k F P 0 _ _ h h') hs
  have aux_sym_10448 : ∀ f, P.aux_decl_218 0 f → ∀ s ∈ box (aux_decl_367 P 0) V, f • s ∈ box (aux_decl_367 P 0) V := fun f hf s hs =>
    mem_of_submodule_lem_49 (fun u hu => (hloc _ _ _).2 (by simpa using P.aux_sym_1014 cl.aux_sym_7194 hf ((hloc _ _ _).1 hu))) hs
  have main : ∀ m ≤ i, ∃ t ∈ box (aux_decl_367 P 0) V ⊓ aux_sym_7754 δ m, aux_sym_7426 δ m t = 1 := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
    intro hm
    obtain ⟨q, hq, aux_sym_2439, ho⟩ : ∃ q ∈ V, q ≠ 0 ∧ P.aux_sym_61 q = m := by
      obtain ⟨f, hf, aux_sym_706, ho⟩ := (aux_sym_6199 (E - .single P (m : ℤ))).2.2.2.2.1 (by rw [aux_lem_22815, finsupp_eq_lem_38]; omega) P
      have h1 : P.aux_sym_61 (z ^ E P * f) = m := by
        rw [cl.aux_sym_7194 k F P _ _ (zpow_ne_zero _ h_step_18726) aux_sym_706, P.aux_eq_lem_11419 cl.aux_sym_7194 h_step_18726, hz]
        simp only [Finsupp.sub_apply, Finsupp.single_eq_same] at ho
        omega
      refine ⟨_, ⟨?_, (hloc _ _ _).2 (Or.inr (by omega))⟩, mul_ne_zero (zpow_ne_zero _ h_step_18726) aux_sym_706, h1⟩
      have := aux_le_lem_9854 cl.aux_sym_3971 (sub_le_self E (Finsupp.single_nonneg.2 (by positivity))) hf
      simpa [zpow_ne_zero _ h_step_18726] using this
    obtain ⟨aux_sym_1323, aux_sym_1492⟩ := aux_sym_1508 q (Or.inr (by omega))
    have aux_sym_4257 := (aux_sym_1492 m).1 (Or.inr ho.ge)
    have aux_sym_9620 : ¬P.aux_decl_218 1 (δ^[m] q) := fun h => by
      have := (aux_sym_1492 (m + 1)).2 fun j hj => (Nat.lt_succ_iff_lt_or_eq.1 hj).elim (aux_sym_4257 j) fun e =>
        e ▸ (P.aux_iff_lem_8 cl (aux_sym_1323 m)).2 h
      rw [P.aux_iff_lem_967 aux_sym_2439] at this
      omega
    have elim : ∀ j ≤ m, ∃ r ∈ box (aux_decl_367 P 0) V ⊓ aux_sym_7754 δ j, ∀ l, P.aux_decl_218 1 (aux_sym_7426 δ l r - δ^[l] q) := by
      intro j
      induction j with
      | zero => exact fun _ => ⟨1 ⊗ₜ q, ⟨mem_of_submodule_lem_48 ((hloc _ _ _).2 (Or.inr (P.aux_lem_603 cl.aux_sym_7194).ge)) hq,
          by simp [aux_lem_30857]⟩, fun l => Or.inl (by simp [eq_of_derivation_lem_311])⟩
      | succ j h_step_37141 =>
        intro hj
        obtain ⟨r, hr, h⟩ := h_step_37141 (by omega)
        obtain ⟨t, ht, aux_sym_799⟩ := ih j (by omega) (by omega)
        have h1 : P.aux_decl_218 1 (aux_sym_7426 δ j r) := by
          simpa using cl.aux_sym_3120 k F P 1 _ _ (h j) ((P.aux_iff_lem_8 cl (aux_sym_1323 j)).1 (aux_sym_4257 j (by omega)))
        refine ⟨r - aux_sym_7426 δ j r • t, ⟨sub_mem hr.1 (aux_sym_10448 _ (reg j r hr.1) t ht.1), ?_⟩, fun l => ?_⟩
        · rw [linear_map_eq_of_derivation_lem_2]
          exact ⟨sub_mem hr.2 (mem_of_derivation_lem_10 _ ht.2), by simp [eq_of_derivation_lem_82, aux_sym_799]⟩
        · rw [map_sub, eq_of_derivation_lem_82, sub_right_comm]
          exact P.aux_sym_3675 cl.aux_sym_7194 cl.aux_sym_3120 (h l) (by simpa using P.aux_sym_1014 cl.aux_sym_7194 h1 (reg l t ht.1))
    obtain ⟨r, hr, h⟩ := elim m le_rfl
    have h1 : ¬P.aux_decl_218 1 (aux_sym_7426 δ m r) := fun h' => aux_sym_9620 (by simpa using P.aux_sym_3675 cl.aux_sym_7194 cl.aux_sym_3120 h' (h m))
    have h2 : aux_sym_7426 δ m r ≠ 0 := fun h' => h1 (Or.inl h')
    have h3 := reg m r hr.1
    rw [P.aux_iff_lem_967 h2] at h1 h3
    exact ⟨(aux_sym_7426 δ m r)⁻¹ • r, ⟨aux_sym_10448 _ (P.aux_lem_32867 cl h2 (by omega)) r hr.1, mem_of_derivation_lem_10 _ hr.2⟩,
      by rw [eq_of_derivation_lem_82, inv_mul_cancel₀ h2]⟩
  obtain ⟨t, ht, aux_sym_799⟩ := main i le_rfl
  obtain ⟨h1, h2⟩ := hL k F δ (X.D z) (z ^ E P * (X.D z)⁻¹ ^ i) (z ^ (-E P)) i t ht.2
  rw [hδ, smul_inv_smul₀ h0] at h1 h2
  refine ⟨_, ⟨aux_mem_lem_1640 (U' := V) (fun u hu => (hloc _ _ _).2 ?_) (fun q hq => hq.1) ht.1, h1⟩, ?_⟩
  · have : P.aux_sym_61 (z ^ E P * (X.D z)⁻¹ ^ i) = E P + i * X.K P := by
      rw [cl.aux_sym_7194 k F P _ _ (zpow_ne_zero _ h_step_18726) (pow_ne_zero _ (inv_ne_zero h0)), P.aux_eq_lem_11419 cl.aux_sym_7194 h_step_18726, hz,
        P.aux_lem_108 cl.aux_sym_7194 (inv_ne_zero h0), P.aux_eq_lem_15486 cl.aux_sym_7194 h0, hKP, mul_one]
    simpa using P.aux_sym_1014 cl.aux_sym_7194 (Or.inr this.ge) ((hloc _ _ _).1 hu)
  · rw [h2, ← hδ, aux_sym_799, zpow_neg, inv_pow]
    have := zpow_ne_zero (E P) h_step_18726
    field_simp

end aux_sym_5167.AuxNs6291.AuxNs417
