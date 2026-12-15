import Proofs.ArtinGalois.CoreArithmeticNs1384ArtinGalois944
import Proofs.CoreArithmetic.CoreArithmeticNs1384Matrix560
import Proofs.CoreArithmetic.CoreArithmeticNs1526PolynomialRingsNs640
import Proofs.CoreArithmetic.CoreArithmeticNs2522ComputableExists32

namespace CoreArithmeticNs1384

open CategoryTheory MonObj NumberField Module SchemesCurvesGaloisNs4 CoreArithmeticNs2522 CoreArithmeticNs1526

theorem computable_exists_lem_32 [Primcodable Algebraic2] (add : Computable₂ fun a b : Algebraic2 => a + b)
    (mul : Computable₂ fun a b : Algebraic2 => a * b) : (WittSubspaceNs424.PolynomialRingsNs106 → ∀ b, ∃ L, Computable L ∧ IsArtinGaloisPropPred108 L b) ∧
      (WittSubspaceNs424.IsComputableExistsPred134 → ∃ L, Computable L ∧ ∀ b, IsArtinGaloisPropPred108 L b) :=
  (core_arithmetic_eq_lem_16560 ⟨add, mul⟩).imp (fun k h b => (k h b).imp fun _ => And.imp_right artin_galois_iff_lem_842)
    fun k h => (k h).imp fun _ => And.imp_right fun l b => artin_galois_iff_lem_842 (l b)

variable {K : Ground} {A B : AbelianVariety K} {n : ℕ} {β : Basis (Fin n) ℚ K} {x : ExplicitConstantsForm n}

theorem artin_galois_prop_lem_132 (f : A.toGrp ≅ B.toGrp) : Isomorphic A.abelianHeightsDef_818 B.abelianHeightsDef_818 :=
  ⟨(Grp.forget _).mapIso f, .mk' (fun P => Additive.ofMul (P.hom ≫ f.hom.hom.hom))
    fun P Q => mul_comp P.hom Q.hom f.hom.hom.hom, fun _ => rfl⟩

theorem CoreArithmeticNs3336.core_arithmetic_eq_lem_110 (h : CoreArithmeticNs3336 (coreArithmeticDef_110 β) x A) : CoreArithmeticNs2522.CoreArithmeticNs3336 (x.core_arithmetic_eq_lem_110 β) A.abelianHeightsDef_818 := by
  refine ⟨fun a ha => ?_, fun Q hQ t ht => ?_, (core_arithmetic_iff_lem_938.1 h).imp fun _ => And.imp_right fun k y =>
    (k y).trans (and_congr_right' (List.forall_mem_map.trans (by simp only [List.map_map]; rfl)).symm)⟩
  · obtain ⟨v, -, rfl⟩ := List.mem_map.1 ha
    exact Subtype.prop _
  · obtain ⟨Q, -, rfl⟩ := List.mem_map.1 hQ
    obtain ⟨t, -, rfl⟩ := List.mem_map.1 ht
    exact Subtype.prop _

theorem core_arithmetic_eq_lem_8144 (h : IsMatrixSumExistsPred24) {e C} (matrix_linear_dvd_of_ideal_prime_lem : WittSubspaceNs424.PolynomialRingsNs780 e C) :
    IsCoreArithmeticExistsPred174 fun T δ b => coreArithmeticDef_612 T δ e C b := fun K n β T δ b table δ₀ => by
  have := Module.Finite.of_basis β
  have : NumberField K := {}
  have e₁ : (fun v => (β.equivFun.symm v : Algebraic2)) = coreArithmeticDef_110 β := funext fun v => by
    rw [coreArithmeticDef_110, Basis.equivFun_symm_apply]
  have e₂ : coreArithmeticDef_110 β (β.equivFun δ) = (δ : K) := by rw [← e₁]; simp only [LinearEquiv.symm_apply_apply]
  obtain ⟨sound, complete, once⟩ := h e C matrix_linear_dvd_of_ideal_prime_lem K n β T table _ b
    (β.equivFun.map_ne_zero_iff.2 (RingOfIntegers.coe_ne_zero_iff.2 δ₀))
    (e₂ ▸ δ.isIntegral_coe.map K.val.toRingHom.toIntAlgHom)
  rw [e₂] at sound complete
  rw [e₁]
  obtain ⟨p, q⟩ := artin_galois_iff_lem_408 (fun x hx => (sound x hx).imp fun _ => And.imp_right .artin_galois_prop_lem_3122)
    fun A k => (complete A k).imp fun _ => And.imp_right .artin_galois_prop_lem_3122
  exact ⟨fun x hx => ⟨p x hx, fun A k => ⟨(q A).2 ⟨x, hx, k⟩, fun B f =>
    .artin_galois_prop_lem_3122 (k.core_arithmetic_eq_lem_110.schemes_curves_prop_lem_350 (artin_galois_prop_lem_132 f))⟩⟩, fun A good => ((q A).1 good).imp fun x k =>
      ⟨k, fun y l => once y l.1 x k.1 _ _ l.2.core_arithmetic_eq_lem_110 k.2.core_arithmetic_eq_lem_110 (artin_galois_prop_lem_132 (.refl _))⟩⟩

end CoreArithmeticNs1384
