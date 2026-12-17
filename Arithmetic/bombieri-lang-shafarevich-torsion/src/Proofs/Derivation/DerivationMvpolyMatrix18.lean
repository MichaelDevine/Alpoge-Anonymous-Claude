import Proofs.General.AuxDefs6
import Proofs.Derivation.DerivationMvpolyMatrix41

set_option autoImplicit false

noncomputable section

open MvPolynomial
open aux_sym_4033 (matrixDef_154 mvpoly_eval_eq_lem_37)

namespace aux_sym_7646
namespace AuxNs6644
variable {s N : ℕ} {R : Type} [CommRing R]

def aux_sym_10007 (F : aux_sym_6570 s N R) : aux_sym_6570 s N (MvPolynomial (Fin N × Fin N) R) := aux_sym_6299 (matrixDef_154 (X : Fin N × Fin N → MvPolynomial (Fin N × Fin N) R)) (map (C : R →+* MvPolynomial (Fin N × Fin N) R) F)

theorem aux_decl_699 (x : Fin N × Fin N → R) (F : aux_sym_6570 s N R) : map (eval x) (map (C : R →+* MvPolynomial (Fin N × Fin N) R) F) = F := by
  rw [map_map, show (eval x).comp (C : R →+* MvPolynomial (Fin N × Fin N) R) = RingHom.id R from RingHom.ext fun a => eval_C a, map_id]

theorem ev (aux_sym_6682 : derivationMvpolyMatrixDef_5) (x : Fin N × Fin N → R) (F : aux_sym_6570 s N R) : map (eval x) (aux_sym_10007 F) = aux_sym_6299 (matrixDef_154 x) F := by
  have h := ((aux_sym_6682 s N (MvPolynomial (Fin N × Fin N) R) (map (C : R →+* MvPolynomial (Fin N × Fin N) R) F)).2.2.2.2.2.1 R (eval x)).1 (matrixDef_154 (X : Fin N × Fin N → MvPolynomial (Fin N × Fin N) R))
  rw [mvpoly_eval_eq_lem_37, aux_decl_699] at h
  exact h

theorem aux_decl_266 (aux_sym_6682 : derivationMvpolyMatrixDef_5) (F : aux_sym_6570 s N R) (r : Fin N × Fin N) (α : aux_sym_384 s N →₀ ℕ) :
    pderiv r ((aux_sym_10007 F).coeff α) = (∑ l, X (l, r.2) * aux_sym_10007 (pderiv (l, r.1) F)).coeff α := by
  classical
  have h1 := ((aux_sym_6682 s N (MvPolynomial (Fin N × Fin N) R) (aux_sym_10007 F)).2.2.2.2.2.2.2.2.2 R (pderiv r)).1 α
  have h2 := (aux_sym_6682 s N (MvPolynomial (Fin N × Fin N) R) (map (C : R →+* MvPolynomial (Fin N × Fin N) R) F)).2.2.2.2.2.2.2.2.2 R (pderiv r)
  have h3 : derivationCoeffSumDef (pderiv r : Derivation R (MvPolynomial (Fin N × Fin N) R) (MvPolynomial (Fin N × Fin N) R)) (map (C : R →+* MvPolynomial (Fin N × Fin N) R) F) = 0 := by
    refine MvPolynomial.ext _ _ fun β => ?_
    rw [h2.1 β, coeff_map, pderiv_C]
    simp
  have h4 := h2.2.2.1 (matrixDef_154 (X : Fin N × Fin N → MvPolynomial (Fin N × Fin N) R))
  have h5 : aux_sym_6299 (matrixDef_154 (X : Fin N × Fin N → MvPolynomial (Fin N × Fin N) R)) (0 : aux_sym_6570 s N (MvPolynomial (Fin N × Fin N) R)) = 0 := by
    unfold aux_sym_6299
    exact map_zero _
  rw [h3, h5, zero_add] at h4
  rw [← h1]
  unfold aux_sym_10007
  rw [h4]
  refine congrArg (fun G : aux_sym_6570 s N (MvPolynomial (Fin N × Fin N) R) => G.coeff α) (Finset.sum_congr rfl fun l _ => ?_)
  rw [Finset.sum_eq_single r.1, Finset.sum_eq_single r.2]
  · have : pderiv r (matrixDef_154 (X : Fin N × Fin N → MvPolynomial (Fin N × Fin N) R) r.1 r.2) = 1 := pderiv_X_self r
    rw [this, C_1, one_mul, pderiv_map]
  · intro j _ hj
    have : pderiv r (matrixDef_154 (X : Fin N × Fin N → MvPolynomial (Fin N × Fin N) R) r.1 j) = 0 := pderiv_X_of_ne (fun h => hj (congrArg Prod.snd h))
    rw [this, C_0, zero_mul]
  · exact fun h => absurd (Finset.mem_univ _) h
  · intro i _ hi
    refine Finset.sum_eq_zero fun j _ => ?_
    have : pderiv r (matrixDef_154 (X : Fin N × Fin N → MvPolynomial (Fin N × Fin N) R) i j) = 0 := pderiv_X_of_ne (fun h => hi (congrArg Prod.fst h))
    rw [this, C_0, zero_mul]
  · exact fun h => absurd (Finset.mem_univ _) h

theorem aux_sym_10153 (aux_sym_6682 : derivationMvpolyMatrixDef_5) (F : aux_sym_6570 s N R) (I : Fin N × Fin N → aux_sym_384 s N →₀ ℕ) (x : Fin N × Fin N → R) :
    eval x ((matrixDef_154 (X : Fin N × Fin N → MvPolynomial (Fin N × Fin N) R)).det * (aux_decl_537 I (aux_sym_10007 F)).det) = (matrixDef_154 x).det * (aux_decl_537 I (aux_sym_6299 (matrixDef_154 x) F)).det := by
  have h := ((aux_sym_6682 s N (MvPolynomial (Fin N × Fin N) R) (aux_sym_10007 F)).2.2.2.2.2.1 R (eval x)).2.2.1 I
  rw [ev aux_sym_6682] at h
  rw [map_mul, RingHom.map_det, RingHom.map_det, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply, mvpoly_eval_eq_lem_37, h]

theorem aux_sym_211 (aux_sym_6682 : derivationMvpolyMatrixDef_5) (F : aux_sym_6570 s N R) (I : Fin N × Fin N → aux_sym_384 s N →₀ ℕ) (x : Fin N × Fin N → R) (hx : matrixDef_154 x = 1) :
    eval x (Matrix.of fun q r => pderiv r ((aux_sym_10007 F).coeff (I q))).det = (aux_decl_537 I F).det := by
  rw [RingHom.map_det, RingHom.mapMatrix_apply]
  congr 1
  refine Matrix.ext fun q r => ?_
  show eval x (pderiv r ((aux_sym_10007 F).coeff (I q))) = (∑ l, X (l, r.2) * pderiv (l, r.1) F).coeff (I q)
  rw [aux_decl_266 aux_sym_6682, ← coeff_map, map_sum]
  refine congrArg (fun G : aux_sym_6570 s N R => G.coeff (I q)) (Finset.sum_congr rfl fun l _ => ?_)
  rw [map_mul, map_X, ev aux_sym_6682, hx, (aux_sym_6682 s N R (pderiv (l, r.1) F)).1]

end AuxNs6644
open AuxNs6644

theorem aux_lem_10367 : derivationMvpolyMatrixDef_5 → aux_sym_4033.Lift → auxDef_3702 := by
  intro aux_sym_6682 li s N c d k L _ _ _ _ _ O F hO hG
  classical
  obtain ⟨F₀, rfl, -, I, hu⟩ := hG
  let f : k →+* O := (algebraMap k L).codRestrict O hO
  letI : Algebra k O := f.toAlgebra
  haveI : IsAlgClosed (FractionRing O) :=
    IsAlgClosed.of_ringEquiv L (FractionRing O) (FractionRing.algEquiv O L).symm.toRingEquiv
  let x₀ : Fin N × Fin N → O := fun r => (1 : Matrix (Fin N) (Fin N) O) r.1 r.2
  have hx₀ : matrixDef_154 x₀ = 1 := rfl
  obtain ⟨x, hx1, hx2⟩ := li k O (Fin N × Fin N) (fun q => (aux_sym_10007 F₀).coeff (I q))
    ((matrixDef_154 (X : Fin N × Fin N → MvPolynomial (Fin N × Fin N) O)).det * (aux_decl_537 I (aux_sym_10007 F₀)).det) x₀ (by
      rw [map_mul, aux_sym_10153 aux_sym_6682, aux_sym_211 aux_sym_6682 F₀ I x₀ hx₀, hx₀, (aux_sym_6682 s N O F₀).1, Matrix.det_one, one_mul]
      exact hu.mul hu)
  rw [aux_sym_10153 aux_sym_6682] at hx2
  have h1 : IsUnit (matrixDef_154 x).det := isUnit_of_mul_isUnit_left hx2
  have h2 : IsUnit (aux_decl_537 I (aux_sym_6299 (matrixDef_154 x) F₀)).det := isUnit_of_mul_isUnit_right hx2
  let g₀ : GL (Fin N) O := Matrix.GeneralLinearGroup.mk'' (matrixDef_154 x) h1
  let g : GL (Fin N) L := Matrix.GeneralLinearGroup.map O.subtype g₀
  have hg : g.val = (matrixDef_154 x).map O.subtype := rfl
  have hgi : (g⁻¹).val = (g₀⁻¹).val.map O.subtype := rfl
  have hsub : aux_sym_6299 g.val (map O.subtype F₀) = map O.subtype (aux_sym_6299 (matrixDef_154 x) F₀) := by
    rw [hg]
    exact (((aux_sym_6682 s N O F₀).2.2.2.2.2.1 L O.subtype).1 (matrixDef_154 x)).symm
  refine ⟨g, I, fun i j => ⟨?_, ?_⟩, fun q => ?_, ?_⟩
  · rw [hg]
    exact (matrixDef_154 x i j).2
  · rw [hgi]
    exact ((g₀⁻¹).val i j).2
  · obtain ⟨c, hc⟩ := hx1 q
    refine ⟨c, ?_⟩
    rw [hsub, coeff_map, ← ev aux_sym_6682, coeff_map, ← hc]
    rfl
  · rw [hsub, ((aux_sym_6682 s N O (aux_sym_6299 (matrixDef_154 x) F₀)).2.2.2.2.2.1 L O.subtype).2.2.1 I, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact (O.valuation_eq_one_iff _).1 h2

end aux_sym_7646
