module
public import Proofs.WittVector.WittNumberFieldPlace
public import Proofs.WittVector.WittMvpolyPrimeMem

@[expose] public section

namespace aux_sym_5167.V.aux_sym_7037.AuxNs207
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 aux_sym_5167.V.aux_sym_286 aux_sym_5167.V.AuxNs272

variable {G : ℕ → ℕ}

private theorem aux_le_lem_6513 (hG : aux_sym_8606 G) {x b : ℕ} (h : x ≤ (b + 2) ^ 2) : x ≤ G b :=
  h.trans <| (Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 b)

private theorem aux_le_lem_5421 (hG : aux_sym_8606 G) {i j : ℕ} (hij : i ≤ j) (b : ℕ) :
    G^[i] b ≤ G^[j] b :=
  Function.monotone_iterate_of_id_le
    (fun x => show x ≤ G x from aux_le_lem_6513 hG (by nlinarith)) hij b

theorem aux_lem_31754 : AuxNs3755 := by
  intro G G' hL taylor elim γ Φ B _ _ _ s 𝓜 I g hM hC hB n hn
  have hs : s ≤ g := by have := hB.1; omega
  obtain ⟨D', h_step_52658, hD'⟩ := taylor γ Φ B s 𝓜 I g hM hC hB n (2 * (s + 1) * n) hn
  have h_step_16969 : D' ≤ G^[2] (g + n) :=
    h_step_52658.trans (hL.1.1 (aux_le_lem_6513 hL.1 (by nlinarith)))
  refine ⟨D', h_step_16969.trans ((aux_le_lem_5421 hL.1 (by norm_num) _).trans (hL.2 _)), fun k a => ?_⟩
  obtain ⟨e₀, h_step_53554, he₀⟩ := elim s n (a * k) hn
  have h_step_14169 : e₀ ≤ G^[2] (g + n + k + a) :=
    h_step_53554.trans (hL.1.1 (aux_le_lem_6513 hL.1 (by nlinarith)))
  have hsum : a * k + D' ≤ G^[3] (g + n + k + a) := by
    have hak : a * k ≤ G (g + n + k + a) := aux_le_lem_6513 hL.1 (by nlinarith)
    replace hak : a * k ≤ G^[2] (g + n + k + a) :=
      hak.trans (hL.1.1 (aux_le_lem_6513 hL.1 (by nlinarith)))
    have h_step_27686 : D' ≤ G^[2] (g + n + k + a) := h_step_16969.trans ((hL.1.1.iterate 2) (by omega))
    rw [Function.iterate_succ_apply']
    exact aux_le_lem_6513 hL.1 (by nlinarith)
  refine ⟨max e₀ (a * k + D'), ?_, fun p _ hp c hc Q₀ h_step_38679 hk => ?_⟩
  · exact (max_le (h_step_14169.trans (aux_le_lem_5421 hL.1 (by norm_num) _)) hsum).trans
      ((aux_le_lem_5421 hL.1 (by norm_num) _).trans (hL.2 _))
  obtain ⟨m, J, A, h, hh, aux_sym_8921, h_step_36098, h_step_46070⟩ := he₀ p (lt_of_le_of_lt (le_max_left _ _) hp)
    (aux_sym_1256.aux_sym_7932 p) (Q₀ ^ a) (pow_ne_zero a h_step_38679) (aux_mem_lem_748 hk a)
  refine ⟨m, fun i => D p _ (J i) (Q₀ ^ a), A, h, hh, aux_sym_8921.trans (le_max_left _ _), h_step_36098, fun i =>
    ⟨aux_sym_3449 (h_step_46070 i).2 (by exact_mod_cast le_max_left _ _), ?_⟩⟩
  intro κ l E R₀ hR₀ hF
  obtain ⟨R', hR', hF'⟩ := hD' p c hc { κ with N := a * κ.N } (a * l) (a * E) (a * k) (Q₀ ^ a)
    (R₀ ^ a) (aux_mem_lem_748 hR₀ a) (aux_lem_11466 𝓜 κ hF a) (J i) (h_step_46070 i).1
  exact ⟨R', aux_sym_3449 hR' (by exact_mod_cast le_max_right _ _), hF'⟩

end aux_sym_5167.V.aux_sym_7037.AuxNs207
