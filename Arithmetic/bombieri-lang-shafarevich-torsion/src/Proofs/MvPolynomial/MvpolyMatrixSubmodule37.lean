import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly22
import Proofs.IntermediateField.IntermediateFieldDerivationSubmodule
import Proofs.Submodule.FinrankSubmoduleLt
import Proofs.General.AuxLemmas26

set_option autoImplicit false
noncomputable section
namespace aux_sym_9017.AuxNs5075
open AuxNs5267.aux_sym_2504.J
open AuxNs5267.aux_sym_2504 (aux_sym_2504 aux_sym_211)
open AuxNs5946 (aux_sym_7787)

theorem aux_decl_25 (aux_sym_7649 : aux_sym_9017.auxDef_12162) (aux_sym_9242 : aux_sym_9017.auxDef_14280) (aux_sym_9394 : aux_sym_9017.cardDef_144) : aux_sym_9017.AuxNs5132 := by
  intro W R L σ _ _ _ _ _ z s r G H s0 aux_sym_6904 aux_sym_3413 D aux_sym_4243
  have fr : ∀ {z : σ → L} {D}, AuxStruct153 (k := aux_sym_7787) z D → aux_sym_2504 (k := aux_sym_7787) z D := fun h => ⟨h.dual, h.tb.1, h.fin, h.aux_decl_321⟩
  obtain ⟨M, aux_sym_6060, aux_sym_3479, aux_sym_6281⟩ := aux_sym_218 (fun M : Submodule aux_sym_7787 L => AuxNs5267.aux_sym_9203.aux_sym_8606 W z s G {r} (fun _ => H) M)
    (AuxNs5267.aux_sym_9203.aux_sym_281 AuxNs5267.aux_sym_9203.aux_sym_6199 AuxNs5267.aux_sym_9203.aux_sym_6815 W R L σ z D s G {r} (fun _ => H) (fr aux_sym_4243) s0 aux_sym_6904 fun _ => aux_sym_3413)
  refine ⟨M, aux_sym_6060, aux_sym_3479, fun Ω _ _ _ _ _ U fU h_step_22266 => ?_, fun O aux_sym_8177 a β hβ hy g hg => ?_⟩
  · have h := AuxNs5267.aux_sym_9203.aux_sym_23 W R L σ z D s G {r} (fun _ => H) (fr aux_sym_4243) s0 aux_sym_6904 (fun _ => aux_sym_3413) M Ω U aux_sym_6060 fU aux_sym_3479 h_step_22266
    by_contra hc
    refine aux_sym_6281 (M ⊓ U.restrictScalars aux_sym_7787) (lt_of_le_of_ne inf_le_left fun e => hc fun x hx => ?_) h
    have : x ∈ M ⊓ U.restrictScalars aux_sym_7787 := by rw [e]; exact hx
    exact this.2
  rcases aux_sym_9242 aux_sym_7787 L aux_sym_4243.fg σ z D aux_sym_4243 O aux_sym_8177 with h | ⟨u, i, aux_sym_3308, un⟩
  · have := (((h 1).pow a).mul (h (g / β))).smul (g' := β) (γ' := O.valuation β) (by simp)
    rwa [mul_one, one_pow, one_mul, mul_div_cancel₀ _ hβ] at this
  obtain ⟨⟨D', h_step_34112, -⟩, ch⟩ := aux_sym_7649 aux_sym_7787 L aux_sym_4243.fg σ u aux_sym_3308.1
  obtain ⟨aux_sym_5952, ch⟩ := ch z D aux_sym_4243
  have e1 : aux_sym_7980 D z = 1 := by
    rw [aux_sym_7980, ← Matrix.det_one (n := σ) (R := L)]
    exact congrArg _ (Matrix.ext fun a b => (aux_sym_4243.dual a b).trans Matrix.one_apply.symm)
  have e2 : aux_sym_211 D' z = (aux_sym_7980 D u)⁻¹ := eq_inv_of_mul_eq_one_right ((ch D' h_step_34112 z).symm.trans e1)
  have aux_sym_2072 := fun m g γ => (aux_sym_9394 aux_sym_7787 L aux_sym_4243.fg σ z D aux_sym_4243 O aux_sym_8177).2.1 u i m g γ aux_sym_3308 un
  have aux_sym_9072 := (map_ne_zero O.valuation).2 aux_sym_5952
  have h_step_20860 := (map_ne_zero O.valuation).2 hβ
  have aux_sym_1620 : AuxNs5267.aux_sym_9203.aux_sym_4569 aux_sym_7787 O u i := ⟨aux_sym_8177.2, aux_sym_3308.2.1, fun P hP => by
    have := aux_sym_3308.2.2 (MvPolynomial.rename Subtype.val P) (fun e => hP (MvPolynomial.rename_injective _ Subtype.val_injective (e.trans (map_zero _).symm))) fun m => by
      obtain ⟨j, -, hj⟩ := MvPolynomial.mem_vars_rename _ _ m
      exact j.2 hj
    rwa [MvPolynomial.aeval_rename] at this⟩
  have := AuxNs5267.aux_sym_9203.val aux_sym_7787 AuxNs5267.aux_sym_9203.aux_sym_6199 AuxNs5267.aux_sym_9203.aux_sym_6815 AuxNs5267.aux_sym_2504.aux_sym_646 AuxNs5267.aux_sym_2504.aux_sym_7737 AuxNs5267.aux_sym_2504.aux_sym_2728 W R L σ z D s G {r} (fun _ => H) (fr aux_sym_4243) s0 aux_sym_6904 (fun _ => aux_sym_3413)
    M O u i D' (aux_sym_7980 D u ^ (s * a) * β ^ s) aux_sym_6060 aux_sym_3479 (fr h_step_34112) aux_sym_1620 (mul_ne_zero (pow_ne_zero _ aux_sym_5952) (pow_ne_zero _ hβ)) ?_ g hg
  · rcases this with h | ⟨M', l, p⟩
    · rw [e2] at h
      simp only [map_mul, map_pow, map_inv₀] at h
      have h2 := un.2.2 (g * (aux_sym_7980 D u)⁻¹ * u i / (aux_sym_7980 D u ^ a * β)) (by
        simp only [map_mul, map_pow, map_inv₀, map_div₀]
        exact aux_decl_101 aux_sym_9072 h_step_20860 h)
      simp only [map_mul, map_pow, map_inv₀, map_div₀] at h2
      exact (aux_sym_2072 _ _ _).2 (aux_sym_5719 aux_sym_9072 h_step_20860 ((map_ne_zero O.valuation).2 un.1) h2)
    · exact (aux_sym_6281 M' l p).elim
  · rw [e2]
    simp only [map_mul, map_pow, map_inv₀]
    rcases hy with ⟨γ, l, h⟩ | ⟨h, h'⟩
    · exact .inl fun g hg => aux_decl_395 aux_sym_9072 l ((aux_sym_2072 _ _ _).1 (h g hg))
    · refine .inr ⟨fun g hg => ((aux_sym_2072 _ _ _).1 (h g hg)).trans_eq (mul_comm _ _), fun r' hr η hη => ?_⟩
      rw [Finset.mem_singleton.1 hr]
      exact aux_decl_397 aux_sym_9072 h_step_20860 un.2.1 s0 ((aux_sym_2072 _ _ _).1 (h' η hη))
end aux_sym_9017.AuxNs5075
