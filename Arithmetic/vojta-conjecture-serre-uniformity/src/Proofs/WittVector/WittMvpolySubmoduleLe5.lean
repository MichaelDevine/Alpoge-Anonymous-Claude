import Proofs.WittVector.WittMvpolySubmodule29

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs5223.AuxNs42
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial

namespace AuxNs3129

theorem aux_sym_6652 (p : ℕ) {ι : Type} (dep : ι → ℕ) (K : Type) [CommRing K] (ω : ι → ℝ) {γ γ' : ℝ}
    (h : γ ≤ γ') : submoduleDef_45 p dep K ω γ ≤ submoduleDef_45 p dep K ω γ' :=
  restrictSupport_mono (R := K) fun _ ha => le_trans ha h

end AuxNs3129

theorem aux_lem_17051 (h₁ : submoduleAlgHomPrimeDef_2) (h₂ : primeDef_31) (h₃ : AuxNs5944) (h₄ : AuxNs3678)
    (h₅ : primeDef_164) (h₆ : primeDef_48) (h₇ : wittMvpolyPrimeDef_28) : mvpolyPrimeDef_14 := by
  intro p _ ι κ n s k k' z ρ u g τ γ U V m hn hk hm hg H G hG
  set ψ := algHomDef_104 (aux_sym_1256.aux_sym_7932 p) n (Sum.inl : ι → auxDef_3217 ι s) with hψ
  have h_step_3248 : k ≤ k' := by omega
  have hd : (submoduleDef_45 p (fun _ : ι => n) (aux_sym_1256.aux_sym_7932 p) 1 k).map ψ.toLinearMap ≤
      submoduleDef_45 p (fun _ : auxDef_3217 ι s => n) (aux_sym_1256.aux_sym_7932 p) 1 k := by
    have := (h₂ p (aux_sym_1256.aux_sym_7932 p) ι (auxDef_3217 ι s) n Sum.inl 1 1 1 k zero_le_one (fun _ => by simp)).1
    simpa using this
  have hd' : (submoduleDef_45 p (fun _ : ι => n) (aux_sym_1256.aux_sym_7932 p) 1 k).map ψ.toLinearMap ≤
      submoduleDef_45 p (fun _ : auxDef_3217 ι s => n) (aux_sym_1256.aux_sym_7932 p) 1 k' :=
    hd.trans (AuxNs3129.aux_sym_6652 p _ _ _ (by exact_mod_cast h_step_3248))
  have hr : ∀ i, (fun i => eval₂ (WittVector.map C) (aux_sym_3790 p (fun _ : auxDef_3217 ι s => n) (aux_sym_1256.aux_sym_7932 p))
      (mvpolyDef_63 ρ u m i)) (Sum.inl i) = WittVector.map ψ.toRingHom
        (eval₂ (WittVector.map C) (aux_sym_3790 p (fun _ : ι => n) (aux_sym_1256.aux_sym_7932 p)) (ρ i)) := fun i =>
    h₇ p ι (auxDef_3217 ι s) n Sum.inl (ρ i)
  have h0 := h₃ p (aux_sym_1256.aux_sym_7932 p) ι (auxDef_3217 ι s) κ (auxDef_6829 κ s) n k k' Sum.inl Sum.inl
    (fun i => eval₂ (WittVector.map C) (aux_sym_3790 p (fun _ : ι => n) (aux_sym_1256.aux_sym_7932 p)) (ρ i))
    (fun i => eval₂ (WittVector.map C) (aux_sym_3790 p (fun _ : auxDef_3217 ι s => n) (aux_sym_1256.aux_sym_7932 p)) (mvpolyDef_63 ρ u m i))
    h_step_3248 hr
  have aux_sym_5060 := h₁ p (aux_sym_1256.aux_sym_7932 p) ι (auxDef_3217 ι s) κ (auxDef_6829 κ s) Unit n k k' s ψ _ _ τ (auxDef_6204 τ) γ
    (fun j => γ j / 2) (fun j _ => aux_sym_2528 p _ _ (X (u j)) ^ g j)
    (fun j _ => aux_sym_2528 p _ _ (X (auxDef_12958 u s j)) ^ g j) hd' ?_ h0 ?_
  · have hG' : ψ G ∈ wittMvpolySubmoduleDef_24 p n k' (mvpolyDef_63 ρ u m) (auxDef_12958 u s) g (auxDef_6204 τ) (fun j => γ j / 2) s :=
      aux_sym_5060 (Submodule.mem_map_of_mem hG)
    have := H (ψ G) hG'
    rw [hψ, h₅] at this
    exact this
  · intro j _
    refine (Submodule.map_inf_le _).trans (le_inf (inf_le_left.trans hd') (inf_le_right.trans ?_))
    have := (h₂ p (aux_sym_1256.aux_sym_7932 p) ι (auxDef_3217 ι s) n Sum.inl τ (auxDef_6204 τ) (1 / 2) (γ j) (by norm_num)
      (fun l => by simp [auxDef_6204]; ring)).1
    convert this using 2
    ring
  · intro j hj _
    have hU : ψ (aux_sym_2528 p _ _ (X (u j)) ^ g j) = aux_sym_2528 p (fun _ : auxDef_3217 ι s => n) (aux_sym_1256.aux_sym_7932 p)
        (X (Sum.inl (u j))) ^ g j := by
      rw [map_pow, hψ, h₆]
    rw [hU]
    refine (mul_le_mul' le_rfl hd).trans ?_
    have hb : auxDef_12958 u s j = Sum.inr (Sum.inl ⟨j, hj⟩) := by simp [auxDef_12958, hj]
    rw [hb]
    refine h₄ p (auxDef_3217 ι s) (auxDef_6829 κ s) n k k' (g j) _ (Sum.inr ⟨j, hj⟩) (m ⟨j, hj⟩) (Sum.inl (u j))
      (Sum.inr (Sum.inl ⟨j, hj⟩)) (Sum.inr (Sum.inr ⟨j, hj⟩)) hn (hm _) (hg j hj) hk ?_
    simp [mvpolyDef_63]

end aux_sym_5167.aux_sym_10058.AuxNs5223.AuxNs42
