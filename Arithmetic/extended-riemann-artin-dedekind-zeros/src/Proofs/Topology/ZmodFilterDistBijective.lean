module
public import Proofs.Topology.ZmodFilterLog6
public import Proofs.Measure.MeasureLogNnrealLe9
public import Proofs.Measure.MeasureDistSqrt2

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.Base.AuxNs2239

open aux_sym_10207.Base aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.Filter aux_sym_10207.AuxNs77

theorem aux_bijective_lem_11 {σ : Type} {N N₁ : ℕ} (d : σ → ZMod N₁) :
    Function.Bijective fun a : σ → ZMod N => zmodDef_292 (Q := fun _ => N) (q := fun _ => N₁) a d := by
  refine ⟨fun a b hab => ?_, fun b => ⟨fun α => b α - ((d α).val : ZMod N), ?_⟩⟩
  · funext α
    have := congrFun hab α
    simpa [zmodDef_292] using this
  · funext α
    simp [zmodDef_292]

theorem bijective_of_zmod_lem {κ m : ℕ} {𝓔 : Finset (AuxStruct196 κ m → ℤ)} {N N₁ : ℕ} (d : AuxStruct196 κ m → ZMod N₁) :
    Function.Bijective fun x : aux_sym_8954 𝓔 N => zmodFinsetDef_5 x d := by
  refine ⟨fun x y hxy => ?_, fun y => ?_⟩
  · simp only [zmodFinsetDef_5, Prod.mk.injEq] at hxy
    exact Prod.ext hxy.1 ((aux_bijective_lem_11 (N := N) d).1 hxy.2)
  · obtain ⟨b, hb⟩ := (aux_bijective_lem_11 (N := N) d).2 y.2
    exact ⟨(y.1, b), Prod.ext rfl hb⟩

theorem of_nnreal_lem_410 {w : aux_sym_9833.AuxNs1686} {Γ Δ Θ : Type} [Fintype Γ] [Fintype Δ] [Fintype Θ]
    {act : Γ → Δ → Γ} {ξ : AuxStruct302 w Γ} {y : AuxStruct302 w Δ} {δ : ℝ} (h : Le act ξ y δ)
    (hact : ∀ d, Function.Bijective fun a => act a d) (ρ : ℝ≥0) (φ : Γ → Θ)
    (hφ : ∀ a d, φ (act a d) = φ a) : Le act (nnreal_aux ρ φ ξ) y δ := by
  have h1 := aux_lem_398 h (of_nnreal_lem_229 (w := w) hact ρ φ (fun _ : Δ => ()) (fun _ t => t) (fun _ _ _ h => h) hφ)
  have hn : aux_sym_7087 (add ξ (nnreal_aux ρ φ (aux_sym_256 : AuxStruct302 w Γ))) (nnreal_aux ρ φ ξ) 0 := by
    intro X _
    simp [add, nnreal_aux, aux_sym_256, AuxStruct302.auxDef_12680, aux_sym_3680]
  have hn' : aux_sym_7087 (add y (nnreal_aux ρ (fun _ : Δ => ()) (aux_sym_256 : AuxStruct302 w Δ))) y 0 := by
    intro X _
    simp [add, nnreal_aux, aux_sym_256, AuxStruct302.auxDef_12680, aux_eq_zero_lem_579]
  simpa using aux_lem_32163 (aux_lem_9056 h1 hn) hn'

theorem exp_log_le_lem_43 (hH : aux_sym_9833.expNnrealDef_4) : ∃ h_step_15061 : ℕ, ∀ ce : ℕ, h_step_15061 ≤ ce → ∀ aux_sym_8737 cs : ℕ, ∃ C c : ℕ, ∀ (B x : ℝ) (w : aux_sym_9833.AuxNs1686) (sc : AuxStruct286)
    (h η ε Θ : ℝ) (m κ kl aux_sym_2565 N R : ℕ) [NeZero N], ∀ hS : AuxNs3334 ce C c B x sc h η ε Θ m κ kl aux_sym_2565 N R,
    ∀ 𝓔 : Finset (AuxStruct196 κ m → ℤ), finsetDef_284 aux_sym_8737 𝓔 N →
    ∀ (U δ e₁ S Λ e R' D o : ℝ),
      (N : ℝ) * (aux_sym_8737 : ℝ) ^ m * ((κ : ℝ) * m) ^ aux_sym_8737 * (h * sc.T) ^ c ≤ Real.exp (3 * sc.n * Real.log sc.Y) → sc.T ^ (1 / 1000 : ℝ) / 10 ≤ U → U ≤ 9 / 20 * sc.T ^ (1 / 1000 : ℝ) →
      S ≤ sc.T ^ (1 / 1000 : ℝ) → Real.log 𝓔.card + Fintype.card (AuxStruct196 κ m) * Real.log N ≤ S →
      0 ≤ Λ → Λ ≤ sc.T ^ (1 / 100 : ℝ) → 0 ≤ D → D ≤ h * sc.T → 1 ≤ R' → R' ≤ sc.T ^ (1 / 2 : ℝ) →
      0 ≤ δ → 0 ≤ e₁ → 0 ≤ e → 0 ≤ o →
      (∀ (Q : ℕ) [NeZero Q], (∃ k : ℕ, Q = 2 ^ k) → (N : ℝ) * (aux_sym_8737 : ℝ) ^ m * ((κ : ℝ) * m) ^ aux_sym_8737 * (h * sc.T) ^ c ≤ Q → (3 * sc.n * Real.log sc.Y) ≤ Real.log Q → Real.log Q ≤ U →
        ∀ J : ∀ α : AuxStruct196 κ m, w.AuxNs3805 sc Q ((auxDef_12788 η m α.2).aux_sym_3831 h η),
          Le (zmodFinsetDef_27 𝓔 N Q) (AuxStruct302.smul (m : ℝ≥0) (AuxStruct302.aux_decl_151 fun α => (J α).toAuxStruct96.toAuxStruct302)) (aux_sym_2578 (w := w) 𝓔 N (nnrealDef_219 h) R)
            (δ * Real.sqrt (Fintype.card (AuxStruct196 κ m)))) →
      (∀ (N₁ : ℕ) [NeZero N₁], (N₁ : ℝ) * (aux_sym_8737 : ℝ) ^ m * ((κ : ℝ) * m) ^ aux_sym_8737 * sc.T ^ cs ≤ N →
          ((aux_sym_8737 : ℝ) / ε) ^ m * sc.T ^ cs ≤ N₁ →
          ∀ ζ : ∀ α : AuxStruct196 κ m, ZmodDistLogStruct2 w sc N₁ (nnrealFinsetIndicatorDef_8 hS.aux_sym_7090 kl kl aux_sym_2565 α), (∀ α, aux_sym_7357.ZmodNnrealStruct (ζ α)) →
          Le (zmodFinsetDef_5 (𝓔 := 𝓔) (N₁ := N₁)) (aux_sym_2578 (w := w) 𝓔 N (nnrealDef_219 h) R) (AuxStruct302.smul (5 * m : ℝ≥0) (AuxStruct302.aux_decl_151 fun α => (ζ α).toAuxStruct302)) e₁) →
      AuxNs462 (aux_sym_2578 (w := w) 𝓔 N (nnrealDef_219 h) R) S Λ e → AuxNs243 (aux_sym_2578 (w := w) 𝓔 N (nnrealDef_219 h) R) R' D o →
      (∀ (N₁ : ℕ) [NeZero N₁], (N₁ : ℝ) * (aux_sym_8737 : ℝ) ^ m * ((κ : ℝ) * m) ^ aux_sym_8737 * sc.T ^ cs ≤ N →
          ((aux_sym_8737 : ℝ) / ε) ^ m * sc.T ^ cs ≤ N₁ →
          ∀ ζ : ∀ α : AuxStruct196 κ m, ZmodDistLogStruct2 w sc N₁ (nnrealFinsetIndicatorDef_8 hS.aux_sym_7090 kl kl aux_sym_2565 α), (∀ α, aux_sym_7357.ZmodNnrealStruct (ζ α)) →
            Le zmodDef_292 (zmodNnrealFinsetDef_7 (w := w) 𝓔 N (nnrealDef_219 h) R) (AuxStruct302.aux_decl_151 fun α => (ζ α).toAuxStruct302) (e₁ + aux_sym_7357.aux_decl_302 sc 9)) := by
  refine ⟨0, fun ce _ aux_sym_8737 cs => ⟨0, 0, ?_⟩⟩
  intro B x w sc h η ε Θ m κ kl aux_sym_2565 N R _ hS 𝓔 h_step_17764 U δ e₁ S Λ e R' D o
    _ _ _ _ _ _ _ _ _ _ _ _ he₁ _ _ _ aux_sym_10764 _ _ N₁ _ hN hN₁ ζ hζ
  have hm : (1 : ℝ≥0) ≤ (m : ℝ≥0) := by exact_mod_cast hS.m_pos
  have hc1 : (1 : ℝ≥0) ≤ (5 * m : ℝ≥0) := le_trans hm (le_mul_of_one_le_left (by positivity) (by norm_num))
  have hc0 : (5 * m : ℝ≥0) ≠ 0 := (lt_of_lt_of_le one_pos hc1).ne'
  haveI : Nonempty ↥𝓔 := ⟨⟨_, h_step_17764.1.choose_spec⟩⟩
  have hU := aux_sym_10764 N₁ hN hN₁ ζ hζ
  have h2 := of_nnreal_lem_410 hU (fun d => bijective_of_zmod_lem (N := N) d) (5 * m : ℝ≥0) Prod.fst
    (fun _ _ => rfl)
  have h3 := aux_lem_17874 h2 (Equiv.prodComm (AuxStruct196 κ m → ZMod N) ↥𝓔)
  have h4 := aux_lem_14883 (Φ := ↥𝓔) (h_step_36240 := zmodDef_292 (Q := fun _ => N) (q := fun _ => N₁))
    (fun d => aux_bijective_lem_11 d) (fun _ _ => rfl) h3
  have h5 := aux_lem_6993 h4 (5 * m : ℝ≥0)⁻¹
  have hn : aux_sym_7087 (AuxStruct302.smul (5 * m : ℝ≥0)⁻¹ (AuxStruct302.smul (5 * m : ℝ≥0) (AuxStruct302.aux_decl_151 fun α => (ζ α).toAuxStruct302)))
      (AuxStruct302.aux_decl_151 fun α => (ζ α).toAuxStruct302) 0 := by
    intro X _
    show dist ((5 * m : ℝ≥0)⁻¹ • (5 * m : ℝ≥0) • (AuxStruct302.aux_decl_151 fun α => (ζ α).toAuxStruct302).Y X)
      ((AuxStruct302.aux_decl_151 fun α => (ζ α).toAuxStruct302).Y X) ≤ 0
    rw [smul_smul, inv_mul_cancel₀ hc0, one_smul, dist_self]
  have aux_sym_10106 := aux_lem_32163 h5 hn
  refine aux_lem_29511 aux_sym_10106 ?_
  have hT : 0 ≤ sc.T := le_trans (by positivity) hS.aux_sym_4140.1
  have h_step_1806 : 0 ≤ aux_sym_7357.aux_decl_302 sc 9 := Real.rpow_nonneg hT _
  have hinv : (((5 * m : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) ≤ 1 := by exact_mod_cast inv_le_one_of_one_le₀ hc1
  linarith [mul_le_mul_of_nonneg_right hinv he₁]

end aux_sym_10207.Base.AuxNs2239
