import Proofs.Derivation.DerivationMatrixDet29
import Proofs.Submodule.SubmoduleLocalRingAlgHom

noncomputable section

namespace aux_sym_5167.AuxNs6291.AuxNs3879

open Module Finset
open scoped NNReal Classical

namespace AlgHomNnrealNs

variable {L K : Type} [Field L] [Field K] [Algebra L K] [AuxNs699 L K]

theorem aux_sym_288 (hC : AuxNs2638) : Nonempty (Frame L K) := by
  obtain ⟨x, hx, -⟩ := AuxNs699.aux_sym_1031 (k := L) (F := K)
  obtain ⟨D, hD⟩ := hC.aux_sym_4124 L K x fun c h => hx (h ▸ isAlgebraic_algebraMap c)
  exact ⟨⟨x, D, hD⟩⟩

theorem aux_eq_lem_10639 (h_step_16885 : AuxStruct247) (X : Frame L K) (ψ : K ≃ₐ[L] K) (P : aux_sym_9762 L K) (hP : aux_sym_47 ψ P = P) (n : ℕ) :
    aux_sym_47 (ψ ^ n) P = P ∧ aux_sym_7321 (ψ ^ n) P = aux_sym_7321 ψ P ^ n := by
  obtain ⟨h1, -, hm⟩ := h_step_16885 L K X
  have hfix : ∀ n : ℕ, aux_sym_47 (ψ ^ n) P = P := fun n => by
    rw [((hm ψ ψ).2.2.1 n).1]; exact Function.iterate_fixed hP n
  refine ⟨hfix n, ?_⟩
  induction n with
  | zero => rw [pow_zero, pow_zero]; exact (h1 P).2
  | succ n ih =>
    rw [pow_succ', ((hm ψ (ψ ^ n)).2.2.2.2.2.2 P hP).2.2 (hfix n), ih, pow_succ']

theorem aux_eq_lem_43 (hC : AuxNs2638) (h_step_16885 : AuxStruct247) (X : Frame L K) (ψ : K ≃ₐ[L] K) (P : aux_sym_9762 L K)
    (hfin : IsOfFinOrder ψ) (hP : aux_sym_47 ψ P = P) (hr : aux_sym_7321 ψ P = 1) : ψ = 1 := by
  have := AuxNs699.fld_2218 (k := L) (F := K)
  obtain ⟨-, -, hm⟩ := h_step_16885 L K X
  by_contra aux_sym_8036
  obtain ⟨f, hf⟩ : ∃ f, ψ f ≠ f := not_forall.1 fun h => aux_sym_8036 (AlgEquiv.ext h)
  have h0 : ψ f - f ≠ 0 := sub_ne_zero.2 hf
  have hm0 : 0 < orderOf ψ := hfin.orderOf_pos
  have hsum : ∑ i ∈ range (orderOf ψ), (ψ ^ i) (ψ f - f) = 0 := by
    have h1 : ∀ i, (ψ ^ i) (ψ f - f) = (ψ ^ (i + 1)) f - (ψ ^ i) f := fun i => by
      rw [map_sub, pow_succ, AlgEquiv.mul_apply]
    rw [Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_range_sub (fun i => (ψ ^ i) f),
      pow_orderOf_eq_one, pow_zero, AlgEquiv.one_apply, sub_self]
  have hu : ∀ i, P.aux_decl_218 1 ((ψ ^ i) (ψ f - f) / (ψ f - f) - 1) := by
    intro i
    obtain ⟨hfx, hri⟩ := aux_eq_lem_10639 h_step_16885 X ψ P hP i
    obtain ⟨ho, aux_sym_6589⟩ := ((hm (ψ ^ i) 1).2.2.2.2.2.2 P hfx).1 _ h0
    rw [hri, hr, one_pow, one_zpow] at aux_sym_6589
    have hg : P.aux_decl_218 0 ((ψ ^ i) (ψ f - f) / (ψ f - f)) := Or.inr ho.symm.le
    have h2 := P.aux_sym_1310 hC.aux_sym_7926 hg
    rwa [aux_sym_6589, map_one] at h2
  have aux_sym_1561 := P.sum_mem_of_finset_lem_38 hC.aux_sym_3120 (range (orderOf ψ)) 1 _ fun i _ => hu i
  rw [Finset.sum_sub_distrib, ← Finset.sum_div, hsum, zero_div, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, mul_one, zero_sub] at aux_sym_1561
  have h5 : (-(orderOf ψ : L)) = 0 :=
    P.eq_zero_of_alg_hom_lem_28 hC.fld_124 (by rw [map_neg, map_natCast]; exact aux_sym_1561)
  have aux_sym_10106 : (orderOf ψ : L) = 0 := neg_eq_zero.1 h5
  exact hm0.ne' (by exact_mod_cast aux_sym_10106)

end AlgHomNnrealNs

theorem aux_lem_8262 : auxDef_4986 := by
  intro hC h_step_16885 L K _ _ _ _ φ P hfin hP
  obtain ⟨X⟩ := AlgHomNnrealNs.aux_sym_288 (L := L) (K := K) hC
  refine ⟨?_, fun l hl => ?_⟩
  · rw [← (AlgHomNnrealNs.aux_eq_lem_10639 h_step_16885 X φ P hP _).2, pow_orderOf_eq_one]
    exact ((h_step_16885 L K X).1 P).2
  · rw [← (AlgHomNnrealNs.aux_eq_lem_10639 h_step_16885 X φ P hP l).2] at hl
    exact orderOf_dvd_of_pow_eq_one
      (AlgHomNnrealNs.aux_eq_lem_43 hC h_step_16885 X (φ ^ l) P hfin.pow (AlgHomNnrealNs.aux_eq_lem_10639 h_step_16885 X φ P hP l).1 hl)

end aux_sym_5167.AuxNs6291.AuxNs3879
