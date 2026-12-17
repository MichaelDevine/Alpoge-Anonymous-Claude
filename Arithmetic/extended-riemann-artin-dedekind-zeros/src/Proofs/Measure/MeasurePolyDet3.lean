module
public import Proofs.General.AuxModule56

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256
open aux_sym_10020 AuxNs355 aux_sym_10033
section aux_sym_10033
variable {K : Type} [Field K] (M : aux_sym_3844.{0} K)
abbrev AuxNs420 := M.Sub Unit
abbrev aux_sym_6424 := aux_sym_6440 (AuxNs420 M)
variable {M}
theorem aux_ne_lem_99 (N : Finset (OnePoint K)) : Pairwise fun v w : Fin N.card =>
    aux_sym_439 (N.equivFin.symm v).1 0 0 * aux_sym_439 (N.equivFin.symm w).1 0 1 ≠
      aux_sym_439 (N.equivFin.symm v).1 0 1 * aux_sym_439 (N.equivFin.symm w).1 0 0 := by
  intro v w hvw
  have aux_sym_8036 : (N.equivFin.symm v).1 ≠ (N.equivFin.symm w).1 := fun h => hvw (by simpa using h)
  generalize (N.equivFin.symm v).1 = s, (N.equivFin.symm w).1 = t at aux_sym_8036 ⊢
  induction s <;> induction t <;> simp_all [aux_sym_439, eq_comm]
def detFinsetCardDef (N : Finset (OnePoint K)) (z : OnePoint K → aux_sym_6424 M) (R : ℕ) : AuxStruct29 M N.card where
  g v := aux_sym_439 (N.equivFin.symm v).1
  det v := by rw [det_eq_lem_43]; exact one_ne_zero
  aux_sym_6434 := aux_ne_lem_99 N
  z v := aux_decl_664 R (z (N.equivFin.symm v).1)
  R _ := R
  int _ := aux_lem_6400 R _
variable [Infinite K]
def aux_sym_7634 (N : Finset (OnePoint K)) (z : OnePoint K → aux_sym_6424 M) (R : ℕ) (s : OnePoint K) : aux_sym_6424 M :=
  (detFinsetCardDef N z R).aux_sym_228.aux_sym_347 (aux_sym_283 s)
open Classical in
def auxDef_3380 (Λ : AuxNs1460 K) (N : Finset (OnePoint K)) (z : OnePoint K → aux_sym_6424 M) (f : ℕ) : AuxStruct29 M (N.image (Λ.aux_sym_196 f)).card :=
  detFinsetCardDef (N.image (Λ.aux_sym_196 f)) (fun v => Λ.Q f • z (Λ.up f v)) (f * Λ.q ^ f)
def aux_sym_4697 (Λ : AuxNs1460 K) (N : Finset (OnePoint K)) (z : OnePoint K → aux_sym_6424 M) (s : OnePoint K) (f : ℕ) : aux_sym_6424 M :=
  (Λ.Q f)⁻¹ • (auxDef_3380 Λ N z f).aux_sym_228.aux_sym_347 (aux_sym_283 (Λ.aux_sym_196 f s))
variable (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
abbrev aux_sym_196 (e : ℕ) : OnePoint K → OnePoint K := (AuxNs1460.aux_decl_111 K p).aux_sym_196 e
def aux_sym_10283 (N : Finset (OnePoint K)) (z : OnePoint K → aux_sym_6424 M) (s : OnePoint K) : aux_sym_6424 M :=
  haveI : Nonempty (aux_sym_6424 M) := ⟨0⟩
  limUnder atTop (aux_sym_4697 (AuxNs1460.aux_decl_111 K p) N z s)
omit [Infinite K] [CharP K p] [PerfectRing K p] in
theorem alg_hom_zmod_injective_lem [Algebra (ZMod p) K] :
    Function.Injective (OnePoint.map (algebraMap (ZMod p) K)) := fun a b h => by
  induction a <;> induction b <;> simp_all [(algebraMap (ZMod p) K).injective.eq_iff]
def aux_sym_138 [Algebra (ZMod p) K] : OnePoint (ZMod p) ↪ OnePoint K := ⟨OnePoint.map (algebraMap _ _), alg_hom_zmod_injective_lem p⟩

end aux_sym_10033
end aux_sym_4249.aux_sym_1256
