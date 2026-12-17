import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly109
import Proofs.IntermediateField.IntermediateFieldMvpolyIdeal32
import Proofs.MvPolynomial.MvpolyIdealFinsetEq8

set_option autoImplicit false
namespace AuxNs2186.AuxNs6704.Y
open MvPolynomial Set IntermediateField
open AuxNs5946 (aux_sym_7787)
open AuxNs5378 (U)
open AuxNs2186.W (aux_sym_2532 aux_sym_5701)

theorem aux_sym_4176 (aux_sym_5510 : AuxNs2186.S.mvpolyAlgHomOptionDef_2) (aux_sym_6970 : AuxNs2186.S.mvpolyIdealOptionDef_3) (aux_sym_8575 : AuxNs2186.Y.auxDef_1119) (aux_sym_5325 : AuxNs2186.Y.auxDef_9884) (aux_sym_5331 : AuxNs5378.auxDef_4762) (aux_sym_3597 : AuxNs5378.aux_sym_1728) (sub : aux_sym_9017.auxDef_6731) : AuxNs2186.Y.mvpolyCoeffOptionDef_4 := by
  intro va
  obtain ⟨C, c1, c2⟩ := aux_sym_5325
  refine ⟨aux_sym_2532 7 (100 ^ 4), fun _ => le_rfl, fun s K ι _ _ _ _ _ N T κ c hT L _ _ ξ aux_sym_10007 W le gt => ?_⟩
  have := charZero_of_injective_algebraMap (algebraMap aux_sym_7787 K).injective
  refine aux_sym_27 sub (fun L _ _ ξ aux_sym_10007 top W gt => ?_) ξ aux_sym_10007 W le gt
  let _ : Algebra aux_sym_7787 L := ((algebraMap K L).comp (algebraMap aux_sym_7787 K)).toAlgebra
  have : IsScalarTower aux_sym_7787 K L := .of_algebraMap_eq' rfl
  obtain ⟨d, aux_sym_2809, V, τ, p₀, k, hV, hτ, rfl, H⟩ := aux_sym_216 (κ := κ) aux_sym_5331 aux_sym_3597 hT aux_sym_10007 aux_sym_6970 aux_sym_5510 va c top gt
  have b : aux_sym_5701 7 12 s (aux_sym_2532 7 12 s) := le_rfl
  have aux_sym_3389 : aux_sym_5701 7 (100 ^ 4) s (aux_sym_2532 7 12 s) := b.mono
  have aux_sym_8407 : aux_sym_5701 7 (100 ^ 4) s (C (U 27 (aux_sym_2532 7 12 s))) := (aux_sym_5701.aux_sym_387 (c1 _) (aux_sym_5701.aux_sym_387 (AuxNs2186.AuxNs5879.W.aux_sym_9453 27 _) b)).mono
  have aux_sym_6691 : aux_sym_5701 7 (100 ^ 4) s 2 := aux_sym_5701.mono (j := 1) .aux_sym_373
  obtain ⟨q, m, z, ir⟩ := aux_sym_9462 (S := {p | Sum.elim κ p ∈ {z | AuxNs5378.aux_sym_10453 (U 27 (aux_sym_2532 7 12 s)) (Sum.elim κ p₀) z}}) (p := p₀) fun _ _ => Iff.rfl
  obtain ⟨p, s1, s2, aux_sym_7098⟩ := c2 (U 27 (aux_sym_2532 7 12 s)) K ι _ {z | AuxNs5378.aux_sym_10453 (U 27 (aux_sym_2532 7 12 s)) (Sum.elim κ p₀) z} κ (k.trans (AuxNs5378.aux_le_lem_2112 _ _)) (fun _ _ a b => AuxNs5378.aux_sym_10453.trans b a) q m
  obtain ⟨T', -, t⟩ := AuxNs2186.AuxNs5387.S.aux_sym_187 (k := K) τ (aux_sym_3823 V ξ) hτ
  have e := aux_sym_8575 K L _ V (Fin d) (aux_sym_3823 V ξ) (fun o l => .inl (o, l)) (AuxNs2186.AuxNs5387.S.gen K _ τ) _ (top ▸ fg_adjoin_of_finite (finite_range ξ) : (⊤ : IntermediateField K L).FG) ir
    (fun p' a b => (t p' b).1 fun A r => a A (m.1.2 fun x y => (t x (H x y).1.1).2 (H x y).2 A r)) p₀ ⟨z, (H p₀ fun _ _ => Iff.rfl).1⟩ p ⟨fun A r => s2 r, (H p s1).1⟩ gt
  obtain ⟨a, a1, a2, a3⟩ := fin V aux_sym_2809 (fun l r => (hV l r).trans aux_sym_3389) ξ (fun o l => p (.inl (o, l))) (H p s1).1.1 (Φ := AuxNs2186.Y.aux_sym_8442 (aux_sym_2532 7 (100 ^ 4) s) κ)
    ⟨X none, AuxNs5378.aux_sym_10128 aux_sym_6691 _, aeval_X _ _, 1, (aeval_X _ _).trans_ne one_ne_zero⟩ fun o l => (aux_sym_7098 _).imp fun P r => ⟨r.1.mono aux_sym_8407, r.2⟩
  exact ⟨a, a1, a2, e.trans a3⟩
end AuxNs2186.AuxNs6704.Y
