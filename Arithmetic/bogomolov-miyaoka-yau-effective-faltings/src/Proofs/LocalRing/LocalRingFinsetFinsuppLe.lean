import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace75
import Proofs.LocalRing.LocalRingAlgHomSubringMem

noncomputable section
namespace aux_sym_5167.AuxNs99.AuxNs4949
open aux_sym_6463.V IsLocalRing
open scoped Classical

namespace LocalRingFinsetNs

theorem aux_lem_14609 {K L : Type} [Field K] [IsAlgClosed K] [Field L] [Algebra K L] [aux_sym_6047 K L] {W : ValuationSubring K}
    {f z : L} (aux_sym_8921 : ∀ c : AuxNs4263 W f, c.D.degree = ∑ᶠ V ∈ aux_decl_481 W f, (c.E V).degree) (b : AuxNs364 L W)
    (on : b.1 ∈ aux_decl_481 W f) (only : ∀ b' : AuxNs364 L W, b'.1 ∈ aux_decl_481 W f → b'.aux_decl_367 f = b.aux_decl_367 f → b' = b)
    {D : aux_sym_4569 K L} (hz : z ∈ aux_sym_2217 D) (v1 : b.1.V.valuation z = 1)
    (hD : ∀ P, aux_decl_367 W f (aux_sym_4787 W P) = b.aux_decl_367 f → D P = 0) : b.2.aux_sym_61 (b.1.aux_sym_27 z) ≤ D.degree := by
  have z0 : z ≠ 0 := fun e => by simp [e] at v1
  let c : AuxNs4263 W f :=
    { t := fun O => if O = b.aux_decl_367 f then z⁻¹ else 1
      D := (aux_sym_3308 K z).filter fun P => aux_decl_367 W f (aux_sym_4787 W P) = b.aux_decl_367 f
      E := Pi.single b.1 (Finsupp.single b.2 (b.2.aux_sym_61 (b.1.aux_sym_27 z)))
      unit := fun b' aux_sym_10396 => by
        split_ifs with e
        · rw [only b' aux_sym_10396 e, map_inv₀, v1, inv_one]
        · exact map_one _
      aux_sym_7162 := fun P => by
        rw [Finsupp.filter_apply, aux_eq_lem_1001]
        split_ifs <;> simp [aux_sym_360.aux_sym_61]
      closed := fun b' aux_sym_10396 => by
        split_ifs with e
        · rw [only b' aux_sym_10396 e, Pi.single_eq_same, Finsupp.single_eq_same, b.1.aux_eq_lem_11444 v1]
          simp [aux_sym_360.aux_sym_61]
        · rw [AuxNs5.aux_lem_22769, show b'.2.aux_sym_61 1 = 0 by simp [aux_sym_360.aux_sym_61], neg_zero]
          obtain ⟨V, P⟩ := b
          obtain ⟨V', P'⟩ := b'
          by_cases s : V' = V
          · subst s
            rw [Pi.single_eq_same]
            exact Finsupp.single_eq_of_ne fun e' : P' = P => e (by rw [e'])
          · rw [Pi.single_eq_of_ne s]
            rfl }
  have aux_sym_10316 : ∀ P, c.D P = if aux_decl_367 W f (aux_sym_4787 W P) = b.aux_decl_367 f then P.aux_sym_61 z else 0 := fun P => by
    rw [← aux_eq_lem_1001]; rfl
  have c1 : c.E b.1 = Finsupp.single b.2 (b.2.aux_sym_61 (b.1.aux_sym_27 z)) := by simp only [c, Pi.single_eq_same]
  have c0 : ∀ V ≠ b.1, c.E V = 0 := fun V ne => Pi.single_eq_of_ne ne _
  have deg : c.D.degree = b.2.aux_sym_61 (b.1.aux_sym_27 z) := by
    rw [aux_sym_8921 c, finsum_eq_single _ b.1 fun V ne => by simp [c0 V ne], c1]
    simp [on]
  have le : 0 ≤ D + aux_sym_3308 K z - c.D := fun P => by
    have := (aux_iff_lem_1910 z0).1 hz P
    rw [Finsupp.sub_apply, Finsupp.add_apply, aux_eq_lem_1001, aux_sym_10316, Finsupp.zero_apply]
    split_ifs with e
    · rw [hD P e]
      omega
    · omega
  have nn : 0 ≤ (D + aux_sym_3308 K z - c.D).degree := Finset.sum_nonneg fun P _ => le P
  rw [map_sub, map_add, aux_lem_19154, deg] at nn
  omega

end LocalRingFinsetNs

theorem aux_lem_24283 (h : AuxStruct34) : AuxNs4949.AuxNs20 := fun K L _ _ _ _ _ _ W hW f m Q ν aux_sym_939 i _ _ hz v1 hD =>
  LocalRingFinsetNs.aux_lem_14609 (h.exact K L W hW f m Q ν).2.2.1 _ (ν.fld_797 i) (h.fld_699 K L W hW f m Q ν aux_sym_939 i).2.1 hz v1 hD

end aux_sym_5167.AuxNs99.AuxNs4949
