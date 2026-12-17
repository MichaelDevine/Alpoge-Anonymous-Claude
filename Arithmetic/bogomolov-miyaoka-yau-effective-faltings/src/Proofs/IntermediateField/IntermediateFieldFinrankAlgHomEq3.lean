import Proofs.Derivation.DerivationMatrixDet29
import Proofs.Submodule.SubmoduleLocalRingAlgHomEqZero2
import Proofs.IntermediateField.IntermediateFieldValuationFinrankEqZero

noncomputable section

namespace aux_sym_5167.AuxNs6291.AuxNs3879

open Module Finset IntermediateField
open scoped NNReal Classical

namespace IntermediateFieldFinrankNs3

variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω]

theorem aux_sym_308 (hC : AuxNs2638) (hA : ValuationNormNnrealStruct) (t : Ω) (hb : AuxNs311 L t) :
    AuxNs46 (fun b : aux_sym_3292 L t => min 0 (aux_sym_6360 (b.1 t))) ∧ aux_sym_181 (fun b : aux_sym_3292 L t => min 0 (aux_sym_6360 (b.1 t))) = -1 := by
  have hM := hA.mean L Ω t hb
  obtain ⟨B, hB⟩ : ∃ B : AuxNs345 L t, B.1 = ⊥ := ⟨AuxNs345.aux_decl_417, rfl⟩
  obtain ⟨h_step_30259, π, -, -, h_step_29668, h_step_31231, -⟩ := hM.aux_sym_7738 B
  have aux_sym_9449 : t ∈ B.1 := by
    rw [hB]; exact (⊥ : IntermediateField L⟮t⟯ Ω).algebraMap_mem ⟨t, IntermediateField.mem_adjoin_simple_self L t⟩
  let t₀ : B.1 := ⟨t, aux_sym_9449⟩
  have hnc : ∀ c : L, t₀ ≠ algebraMap L B.1 c := fun c h => hb.trans (by
    rw [show t = algebraMap L Ω c from congrArg Subtype.val h]; exact isAlgebraic_algebraMap c)
  have h_step_22764 : t₀ ≠ 0 := fun h => hnc 0 (by rw [h, map_zero])
  have hfin := hC.fld_2726 L B.1 t₀ h_step_22764
  let S := hfin.toFinset
  have hsupp : (Function.support fun P : aux_sym_9762 L B.1 => ((min 0 (P.aux_sym_61 t₀) : ℤ) : ℝ)).Finite :=
    hfin.subset fun P hP h => hP (by simp [h])
  let ψ : aux_sym_9762 L B.1 →₀ ℝ := Finsupp.ofSupportFinite _ hsupp
  have hψ : ∀ P, ψ P = ((min 0 (P.aux_sym_61 t₀) : ℤ) : ℝ) := fun P => rfl
  have h_step_55675 : (fun b : aux_sym_3292 L t => min 0 (aux_sym_6360 (b.1 t))) = fun b => ψ (π b) * b.aux_sym_303 B := by
    funext b
    have hu := ((hM.aux_sym_4795 B b).1)
    rw [hψ, show aux_sym_6360 (b.1 t) = _ from h_step_29668 b t₀, Int.cast_min, Int.cast_zero, min_mul_of_nonneg _ _ hu.le,
      zero_mul]
  rw [h_step_55675]
  refine ⟨(h_step_31231 ψ).1, ?_⟩
  have hfr : finrank L⟮t⟯ B.1 = 1 := by rw [hB]; exact IntermediateField.finrank_bot
  rw [(h_step_31231 ψ).2, hfr, Nat.cast_one, div_one]
  obtain ⟨-, hpd⟩ := hC.aux_sym_5160 L B.1 t₀ hnc
  have hadj : IntermediateField.adjoin L {t₀} = ⊤ := by
    let f : B.1 →ₐ[L] Ω := { (B.1.val : B.1 →ₐ[L⟮t⟯] Ω).toRingHom with commutes' := fun c => rfl }
    have aux_sym_5060 : (IntermediateField.adjoin L {t₀}).map f = L⟮t⟯ := by
      rw [IntermediateField.adjoin_map, Set.image_singleton]; rfl
    rw [eq_top_iff]
    intro x _
    obtain ⟨y, hy⟩ := IntermediateField.mem_bot.1
      (show (x : Ω) ∈ (⊥ : IntermediateField L⟮t⟯ Ω) by rw [← hB]; exact x.2)
    have hy2 : (y : Ω) ∈ (IntermediateField.adjoin L {t₀}).map f := by rw [aux_sym_5060]; exact y.2
    obtain ⟨z, hz, hzx⟩ := (IntermediateField.mem_map _).1 hy2
    have : z = x := Subtype.ext (hzx.trans hy)
    exact this ▸ hz
  have h_step_33295 : finrank (IntermediateField.adjoin L {t₀}) B.1 = 1 := IntermediateField.finrank_eq_one_iff_eq_top.2 hadj
  have h_step_15704 : (aux_decl_448 L t₀).aux_sym_5160 = 1 := by rw [hpd]; exact_mod_cast h_step_33295
  have hS1 : ψ.support ⊆ S := fun P hP => by
    rw [Set.Finite.mem_toFinset]
    intro h
    rw [Finsupp.mem_support_iff, hψ] at hP
    exact hP (by simp [h])
  have hS2 : (aux_decl_448 L t₀).support ⊆ S := fun P hP => by
    rw [Set.Finite.mem_toFinset]
    rw [Finsupp.mem_support_iff, aux_sym_171 hC.fld_2726 h_step_22764] at hP
    exact hP
  rw [Finsupp.sum_of_support_subset ψ hS1 _ fun _ _ => rfl]
  unfold AuxNs84.aux_sym_5160 at h_step_15704
  rw [Finsupp.sum_of_support_subset _ hS2 _ fun _ _ => by simp] at h_step_15704
  have h3 : ∀ P ∈ S, ψ P = -(((max 0 (-(aux_decl_448 L t₀ P)) : ℤ) : ℝ)) := fun P _ => by
    rw [hψ, aux_sym_171 hC.fld_2726 h_step_22764]
    push_cast
    rcases le_total 0 (P.aux_sym_61 t₀ : ℝ) with h | h
    · rw [min_eq_left h, max_eq_left (by linarith)]; simp
    · rw [min_eq_right h, max_eq_right (by linarith)]; ring
  have key : ∑ P ∈ S, max 0 (-(aux_decl_448 L t₀ P)) = 1 := h_step_15704
  rw [Finset.sum_congr rfl h3, Finset.sum_neg_distrib, ← Int.cast_sum, key, Int.cast_one]

end IntermediateFieldFinrankNs3

theorem aux_lem_19244 : auxDef_4673 := by
  intro hC hA L Ω _ _ _ t hb N
  have hM := hA.mean L Ω t hb
  obtain ⟨h_step_7475, π, -, -, -, h_step_31231, h_step_27302⟩ := hM.aux_sym_7738 N
  have h_step_10498 : t ∈ N.1 := N.1.algebraMap_mem ⟨t, IntermediateField.mem_adjoin_simple_self L t⟩
  have hnc : ∀ c : L, (⟨t, h_step_10498⟩ : N.1) ≠ algebraMap L N.1 c := fun c h => hb.trans (by
    rw [show t = algebraMap L Ω c from congrArg Subtype.val h]; exact isAlgebraic_algebraMap c)
  obtain ⟨D, hD⟩ := hC.aux_sym_4124 L N.1 ⟨t, h_step_10498⟩ hnc
  let X : Frame L N.1 := ⟨⟨t, h_step_10498⟩, D, hD⟩
  let ψ : aux_sym_9762 L N.1 →₀ ℝ := Finsupp.mapRange (fun n : ℤ => (n : ℝ)) Int.cast_zero X.K
  have h_step_53066 : aux_decl_273 N = fun b => ψ (π b) * b.aux_sym_303 N := by
    funext b
    show aux_decl_273 N b = ((X.K (π b) : ℤ) : ℝ) * b.aux_sym_303 N
    rw [h_step_27302 X rfl b]; rfl
  have hs : AuxNs46 (aux_decl_273 N) := by rw [h_step_53066]; exact (h_step_31231 ψ).1
  obtain ⟨hps, aux_sym_6094⟩ := IntermediateFieldFinrankNs3.aux_sym_308 hC hA t hb
  refine ⟨hs, ?_⟩
  have h1 : (fun b : aux_sym_3292 L t => 1 - b.aux_sym_303 N) =
      aux_decl_273 N - (2 : ℝ) • fun b : aux_sym_3292 L t => min 0 (aux_sym_6360 (b.1 t)) := by
    funext b; simp only [aux_decl_273, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  have h2s : AuxNs46 ((2 : ℝ) • fun b : aux_sym_3292 L t => min 0 (aux_sym_6360 (b.1 t))) :=
    AuxNs46.map₂ hM.both (fun x _ => 2 * x) (by simp) hps hps
  unfold AuxNs345.aux_decl_336
  rw [h1, hM.fld_1035.aux_sym_60 hM.both hs h2s, hM.fld_1035.smul 2 _ hps, aux_sym_6094]
  ring

end aux_sym_5167.AuxNs6291.AuxNs3879
