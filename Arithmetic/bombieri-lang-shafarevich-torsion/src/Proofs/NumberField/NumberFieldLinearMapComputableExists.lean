import Proofs.IntermediateField.IntermediateFieldNumberFieldMatrix13
import Proofs.NumberField.NumberFieldMatrixComputable2
import Proofs.NumberField.NumberFieldMatrixComputable
import Proofs.Computability.ComputableLe5

namespace AuxNs2426

open CategoryTheory MonObj NumberField Module SchemeGaloisNs AuxNs4304 AuxNs2639

theorem computable_lem_567 [Primcodable aux_sym_335] (add : Computable₂ fun a b : aux_sym_335 => a + b)
    (mul : Computable₂ fun a b : aux_sym_335 => a * b) : (AuxNs2565.AuxNs417 → ∀ b, ∃ L, Computable L ∧ finrankListDef L b) ∧
      (AuxNs2565.computableDef_110 → ∃ L, Computable L ∧ ∀ b, finrankListDef L b) :=
  (aux_lem_21452 ⟨add, mul⟩).imp (fun k h b => (k h b).imp fun _ => And.imp_right aux_lem_31901)
    fun k h => (k h).imp fun _ => And.imp_right fun l b => aux_lem_31901 (l b)

variable {K : aux_decl_563} {A B : AuxNs6036 K} {n : ℕ} {β : Basis (Fin n) ℚ K} {x : AuxNs2861 n}

theorem aux_lem_1395 (f : A.toGrp ≅ B.toGrp) : AuxNs6453 A.auxDef_13534 B.auxDef_13534 :=
  ⟨(Grp.forget _).mapIso f, .mk' (fun P => Additive.ofMul (P.hom ≫ f.hom.hom.hom))
    fun P Q => mul_comp P.hom Q.hom f.hom.hom.hom, fun _ => rfl⟩

theorem AuxNs5676.aux_decl_158 (h : AuxNs5676 (auxDef_281 β) x A) : AuxNs4304.AuxNs5676 (x.aux_decl_158 β) A.auxDef_13534 := by
  refine ⟨fun a ha => ?_, fun Q hQ t ht => ?_, (aux_iff_lem_1882.1 h).imp fun _ => And.imp_right fun k y =>
    (k y).trans (and_congr_right' (List.forall_mem_map.trans (by simp only [List.map_map]; rfl)).symm)⟩
  · obtain ⟨v, -, rfl⟩ := List.mem_map.1 ha
    exact Subtype.prop _
  · obtain ⟨Q, -, rfl⟩ := List.mem_map.1 hQ
    obtain ⟨t, -, rfl⟩ := List.mem_map.1 ht
    exact Subtype.prop _

theorem aux_lem_10515 (h : numberFieldMatrixSumDef_4) {e C} (aux_sym_3533 : AuxNs2565.AuxNs2475 e C) :
    auxDef_4464 fun T δ b => finsetDef_97 T δ e C b := fun K n β T δ b table δ₀ => by
  have := Module.Finite.of_basis β
  have : NumberField K := {}
  have e₁ : (fun v => (β.equivFun.symm v : aux_sym_335)) = auxDef_281 β := funext fun v => by
    rw [auxDef_281, Basis.equivFun_symm_apply]
  have e₂ : auxDef_281 β (β.equivFun δ) = (δ : K) := by rw [← e₁]; simp only [LinearEquiv.symm_apply_apply]
  obtain ⟨sound, complete, once⟩ := h e C aux_sym_3533 K n β T table _ b
    (β.equivFun.map_ne_zero_iff.2 (RingOfIntegers.coe_ne_zero_iff.2 δ₀))
    (e₂ ▸ δ.isIntegral_coe.map K.val.toRingHom.toIntAlgHom)
  rw [e₂] at sound complete
  rw [e₁]
  obtain ⟨p, q⟩ := aux_lem_16486 (fun x hx => (sound x hx).imp fun _ => And.imp_right .aux_lem_33490)
    fun A k => (complete A k).imp fun _ => And.imp_right .aux_lem_33490
  exact ⟨fun x hx => ⟨p x hx, fun A k => ⟨(q A).2 ⟨x, hx, k⟩, fun B f =>
    .aux_lem_33490 (k.aux_decl_158.aux_lem_7345 (aux_lem_1395 f))⟩⟩, fun A good => ((q A).1 good).imp fun x k =>
      ⟨k, fun y l => once y l.1 x k.1 _ _ l.2.aux_decl_158 k.2.aux_decl_158 (aux_lem_1395 (.refl _))⟩⟩

end AuxNs2426
