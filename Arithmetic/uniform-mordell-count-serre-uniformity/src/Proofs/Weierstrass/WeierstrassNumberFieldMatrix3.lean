module

public import Proofs.Weierstrass.WeierstrassGaloisIntermediateField15

@[expose] public section

namespace AuxNs3019

open aux_sym_4157 IsDedekindDomain NumberField Real Module WeierstrassCurve
open scoped MatrixGroups

variable {F : Type} [Field F]

private def aux_sym_5229 (W : WeierstrassCurve F) : auxDef_4766 W → Set (AlgebraicClosure F)
  | 0 => ∅
  | .some x y _ => {x, y}

private lemma aux_sym_10067 (W : WeierstrassCurve F) (T : auxDef_4766 W) :
    (aux_sym_5229 W T).Finite := by
  cases T <;> simp [aux_sym_5229]

private lemma iff_of_weierstrass_alg_hom_lem (W : WeierstrassCurve F)
    (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) (T : auxDef_4766 W) :
    aux_sym_5431 W σ T = T ↔ ∀ x ∈ aux_sym_5229 W T, σ x = x := by
  cases T with
  | zero => exact iff_of_true rfl (by simp [aux_sym_5229])
  | some h => simp [aux_sym_5229, aux_sym_5431, Affine.Point.map_some]

private lemma eq_of_matrix_zmod_lem_61 {p : ℕ} (g : GL (Fin 2) (ZMod p))
    (hg : ∀ v, (g : Matrix (Fin 2) (Fin 2) (ZMod p)).mulVec v = v) : g = 1 := by
  ext i j
  simpa [Matrix.mulVec_single_one, Matrix.one_apply, Pi.single_apply, eq_comm]
    using congrFun (hg (Pi.single j 1)) i

theorem aux_lem_17538 : auxDef_8107 := by
  classical
  intro hrep aux_sym_5181 hbasis h_step_20294 h_step_39849 hprime
  obtain ⟨C₁, hC₁⟩ := h_step_39849
  obtain ⟨C₂, hC₂⟩ := hprime
  refine ⟨max C₁ C₂, fun F _ _ W p hΔ hp h3 h_step_34892 ↦ ?_⟩
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨e, he, -⟩ := hbasis F W p hΔ h3
  obtain ⟨r, hr⟩ := hrep F W p e he
  by_cases hG : p ∣ Nat.card r.range
  · rcases h_step_20294 p r.range hG with ⟨v, aux_sym_6589, hfix⟩ | aux_sym_8119
    · have hT : addOrderOf (e v) = p := by
        refine addOrderOf_eq_prime ?_ fun h ↦ aux_sym_6589 (he.1 (h.trans (map_zero e).symm))
        rw [← map_nsmul]
        convert map_zero e
        ext i
        simp
      refine (hC₁ F W p (e v) hΔ hp h3 hT fun σ ↦ ?_).trans (by linarith [le_max_left C₁ C₂])
      obtain ⟨c, hc⟩ := hfix (r σ) (MonoidHom.mem_range.mpr ⟨σ, rfl⟩)
      rw [hr, hc, ← ZMod.natCast_zmod_val c, Nat.cast_smul_eq_nsmul, map_nsmul]
      exact nsmul_mem (AddSubgroup.mem_zmultiples _) _
    · refine absurd ⟨e, he, fun g ↦ ?_⟩ h_step_34892
      obtain ⟨σ, hσ⟩ := MonoidHom.mem_range.mp (aux_sym_8119 g)
      exact ⟨σ, fun v ↦ by rw [hr, hσ]; rfl⟩
  · set S := ⋃ v, aux_sym_5229 W (e v)
    have hS : S.Finite := Set.finite_iUnion fun v ↦ aux_sym_10067 W (e v)
    have h_step_43600 : ∀ σ, r σ = 1 ↔ ∀ x ∈ S, σ x = x := by
      intro σ
      simp only [S, Set.mem_iUnion, forall_exists_index]
      rw [forall_comm]
      simp_rw [← iff_of_weierstrass_alg_hom_lem]
      refine ⟨fun h v ↦ by simp [hr, h], fun h ↦ ?_⟩
      exact eq_of_matrix_zmod_lem_61 _ fun v ↦ he.1 ((hr σ v).symm.trans (h v))
    obtain ⟨L, hfd, h_step_43967, aux_sym_8921, hL⟩ := aux_sym_5181 F _ r S hS h_step_43600
    have hbound := hC₂ F W p L hΔ hp h3 hfd h_step_43967 (aux_sym_8921 ▸ hG) fun σ hσ T hT ↦ by
      obtain ⟨v, rfl⟩ := he.2 T hT
      rw [hL] at hσ
      simp [hr, MonoidHom.mem_ker.mp hσ]
    have hh : 0 ≤ ht (aux_sym_4971 W) := by unfold ht; positivity
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_le
    have hpq : 1 / (p : ℝ) ≤ 2 / (p + 1) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    linarith [mul_le_mul_of_nonneg_right hpq hh, le_max_right C₁ C₂]

end AuxNs3019
