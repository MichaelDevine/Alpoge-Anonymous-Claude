module

public import Proofs.Galois.GaloisNumberFieldLog6
public import Proofs.Measure.MeasureGaloisNumberFieldIff3
public import Proofs.NumberField.NumberFieldFinrankLinearMapEq3

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace aux_sym_10207.AuxNs4135

open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

set_option maxHeartbeats 800000 in
theorem aux_decl_459 (E : AuxNs3964 L) {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (aux_sym_7739 : κ → ι) (m q q' : ℕ) [NeZero q] [NeZero q'] (X : κ → aux_sym_1797 → aux_sym_8728 E.w.D q)
    (aux_sym_7894 : ι → aux_sym_1797 → aux_sym_8728 E.w.D q') (aux_sym_6518 : ℕ) (hF : E.cardDef_121 aux_sym_6518 aux_sym_7739 m q q' X aux_sym_7894) :
    AuxNs2909 (fun o => ((fun b => aux_sym_7894 b o), fun k => E.auxDef_5642 aux_sym_7739 X aux_sym_7894 k o)) ∧
    ∀ k : κ, auxDef_10189 (X k) (aux_sym_352 (aux_sym_7894 (aux_sym_7739 k)) (E.auxDef_5642 aux_sym_7739 X aux_sym_7894 k)) ∧
      aux_sym_297 (fun o => E.w.algHomDef_175 1 (X k) o ≠ E.w.algHomDef_175 1 (aux_sym_7894 (aux_sym_7739 k)) o + E.w.algHomDef_175 1 (E.auxDef_5642 aux_sym_7739 X aux_sym_7894 k) o) ≤
        E.sc.τ / 32 ∧
      ∀ r : ℕ, aux_sym_297 (fun o => E.aux_sym_81 r (X k) o ≠ E.aux_sym_81 r (aux_sym_7894 (aux_sym_7739 k)) o + E.aux_sym_81 r (E.auxDef_5642 aux_sym_7739 X aux_sym_7894 k) o) ≤
        E.sc.τ / 32 := by
  obtain ⟨-, -, hU, -, -, -, -, -, -, h_step_49406, -, -⟩ := hF
  have hA : ∀ k o, E.auxDef_5642 aux_sym_7739 X aux_sym_7894 k o =
      X k o + zmodDef_268 (E.w.aux_decl_33 1) q (-aux_sym_1850 (E.w.aux_decl_33 1) (aux_sym_7894 (aux_sym_7739 k) o)) := fun _ _ => rfl
  refine ⟨?_, fun k => ?_⟩
  ·
    let s : (ι → aux_sym_8728 E.w.D q') → κ → aux_sym_8728 E.w.D q :=
      fun aux_sym_7898 k => zmodDef_268 (E.w.aux_decl_33 1) q (-aux_sym_1850 (E.w.aux_decl_33 1) (aux_sym_7898 (aux_sym_7739 k)))
    let e : (κ → aux_sym_8728 E.w.D q) × (ι → aux_sym_8728 E.w.D q') ≃ (ι → aux_sym_8728 E.w.D q') × (κ → aux_sym_8728 E.w.D q) :=
      { toFun := fun p => (p.2, p.1 + s p.2)
        invFun := fun p => (p.2 - s p.1, p.1)
        left_inv := fun p => by simp
        right_inv := fun p => by simp }
    exact aux_sym_1069.aux_lem_17925 hU e
  · have h_step_16059 : AuxNs2909 (aux_sym_352 (X k) (aux_sym_7894 (aux_sym_7739 k))) := by
      have h := aux_sym_1069.aux_lem_17925 hU
        ((Equiv.prodCongr (Equiv.piSplitAt k fun _ => aux_sym_8728 E.w.D q)
          (Equiv.piSplitAt (aux_sym_7739 k) fun _ => aux_sym_8728 E.w.D q')).trans (Equiv.prodProdProdComm _ _ _ _))
      exact aux_sym_1069.aux_sym_9113 h
    have hB : ∀ c : aux_sym_8728 E.w.D q', finsetDef_86 (E.w.aux_decl_33 1) ((fun c => -aux_sym_1850 (E.w.aux_decl_33 1) c) c) ≤ q' := by
      intro c
      have h := aux_lt_lem_1163 (E.w.aux_decl_33 1) c
      have he : finsetDef_86 (E.w.aux_decl_33 1) (-aux_sym_1850 (E.w.aux_decl_33 1) c) = finsetDef_86 (E.w.aux_decl_33 1) (aux_sym_1850 (E.w.aux_decl_33 1) c) := by
        unfold finsetDef_86; simp
      simp only [he]
      omega
    obtain ⟨-, hpr⟩ := aux_sym_10207.AuxNs205.card_le_lem_51 (X k) (aux_sym_7894 (aux_sym_7739 k)) h_step_16059 (fun c => -aux_sym_1850 (E.w.aux_decl_33 1) c) hB
    have aux_sym_398 : aux_sym_297 (fun o => E.w.algHomDef_175 1 (X k) o ≠ E.w.algHomDef_175 1 (aux_sym_7894 (aux_sym_7739 k)) o + E.w.algHomDef_175 1 (E.auxDef_5642 aux_sym_7739 X aux_sym_7894 k) o) =
        aux_sym_297 (fun o => E.w.algHomDef_175 1 (E.w.auxDef_6287 1 (X k) ((fun c => -aux_sym_1850 (E.w.aux_decl_33 1) c) ∘ aux_sym_7894 (aux_sym_7739 k))) o ≠
          E.w.algHomDef_175 1 (X k) o + (fun c => -aux_sym_1850 (E.w.aux_decl_33 1) c) (aux_sym_7894 (aux_sym_7739 k) o)) := by
      refine aux_sym_1069.aux_eq_lem_4678 fun o => ?_
      change _ ≠ _ ↔ E.w.algHomDef_175 1 (E.auxDef_5642 aux_sym_7739 X aux_sym_7894 k) o ≠ _
      constructor <;> intro h h' <;> apply h <;> linear_combination -h'
    have aux_sym_2439 : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
    have aux_sym_7917 : (Fintype.card E.w.D : ℝ) * q' / q ≤ E.sc.τ / 32 := by
      rw [div_le_iff₀ aux_sym_2439]; linarith
    have h_step_9625 := aux_sym_398 ▸ hpr.trans aux_sym_7917
    refine ⟨?_, h_step_9625, fun r => ?_⟩
    · intro ω ω' h
      have h1 : aux_sym_7894 (aux_sym_7739 k) ω = aux_sym_7894 (aux_sym_7739 k) ω' := congrArg Prod.fst h
      have h2 : E.auxDef_5642 aux_sym_7739 X aux_sym_7894 k ω = E.auxDef_5642 aux_sym_7739 X aux_sym_7894 k ω' := congrArg Prod.snd h
      have key : ∀ o, X k o = E.auxDef_5642 aux_sym_7739 X aux_sym_7894 k o - zmodDef_268 (E.w.aux_decl_33 1) q (-aux_sym_1850 (E.w.aux_decl_33 1) (aux_sym_7894 (aux_sym_7739 k) o)) :=
        fun o => by rw [hA, add_sub_cancel_right]
      rw [key ω, key ω', h2, h1]
    · refine le_trans (aux_sym_4249.aux_sym_1256.AuxNs325.aux_le_lem_3747 ?_) h_step_9625
      intro o h h'
      apply h
      show zmodDef_268 (E.w.aux_decl_33 1) (E.P ^ r) (E.w.algHomDef_175 1 (X k) o) =
        zmodDef_268 (E.w.aux_decl_33 1) (E.P ^ r) (E.w.algHomDef_175 1 (aux_sym_7894 (aux_sym_7739 k)) o) +
          zmodDef_268 (E.w.aux_decl_33 1) (E.P ^ r) (E.w.algHomDef_175 1 (E.auxDef_5642 aux_sym_7739 X aux_sym_7894 k) o)
      rw [h', aux_eq_lem_9790]

end aux_sym_10207.AuxNs4135

end
