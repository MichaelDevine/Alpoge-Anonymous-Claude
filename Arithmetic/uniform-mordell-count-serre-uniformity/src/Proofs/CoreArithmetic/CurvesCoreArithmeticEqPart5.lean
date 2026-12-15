module

public import Proofs.ArtinGalois.CurvesDualArtinGaloisEq
public import Proofs.CoreArithmetic.CurvesCoeff24

@[expose] public section

noncomputable section
namespace Corollaries.Curves
namespace CoreArithmeticNs2262

open Polynomial ArtinGaloisDualNs

variable {k K : Type} [Field k] [Field K] [Algebra k K] {𝓑 : CombinatoricsGraphNs10 k K} {ι : Type} [DecidableEq ι]
  {P : MatrixLinearDefsNs2 𝓑.D (𝓑.WittSubspaceNs16 ⊕ ι)} (Y : ArtinGaloisDefsNs P)
  {A : Type} [CommRing A] [Algebra k A] [Algebra P.L A] [IsScalarTower k P.L A] (φ : K →ₐ[k] A)

theorem core_arithmetic_eq_lem_12142 (f g : MvpolyPolyStruct298 Y) : combinatorics_graph_eq_of_finrank_lem Y (f * g) = artinGaloisDef_750 𝓑 (combinatorics_graph_eq_of_finrank_lem Y f) (combinatorics_graph_eq_of_finrank_lem Y g) :=
  polynomial_rings_exists_lem_54 Y (by rw [← matrix_linear_prop_of_matrix_det_lem_28, artin_galois_eq_lem_5878, artin_galois_eq_lem_5878]; rfl)

theorem sum_prop_lem_2 (f g : MvpolyPolyStruct298 Y) : combinatorics_graph_eq_of_finrank_lem Y (f + g) = combinatorics_graph_eq_of_finrank_lem Y f + combinatorics_graph_eq_of_finrank_lem Y g :=
  polynomial_rings_exists_lem_54 Y (by rw [combinatorics_graph_eq_lem_6112, artin_galois_eq_lem_5878, artin_galois_eq_lem_5878]; rfl)

theorem core_arithmetic_eq_zero_lem_1064 (c : P.L) :
    combinatorics_graph_eq_of_finrank_lem Y (algebraMap P.L (MvpolyPolyStruct298 Y) c) = fun l => if l = 0 then C c else 0 :=
  polynomial_rings_exists_lem_54 Y (by rw [artin_galois_eq_zero_lem_342]; rfl)

def IsMvpolyPolyMemPred6 : MvpolyPolyStruct298 Y →ₐ[P.L] A where
  toFun f := polynomial_rings_mem_lem_2 𝓑 φ (combinatorics_graph_eq_of_finrank_lem Y f)
  map_one' := by
    rw [← map_one (algebraMap P.L (MvpolyPolyStruct298 Y)), core_arithmetic_eq_zero_lem_1064, artin_galois_eq_zero_lem_342, map_one]
  map_mul' f g := by rw [core_arithmetic_eq_lem_12142, matrix_linear_prop_of_matrix_det_lem_28]
  map_zero' := by
    rw [← map_zero (algebraMap P.L (MvpolyPolyStruct298 Y)), core_arithmetic_eq_zero_lem_1064, artin_galois_eq_zero_lem_342, map_zero]
  map_add' f g := by rw [sum_prop_lem_2, combinatorics_graph_eq_lem_6112]
  commutes' c := by rw [core_arithmetic_eq_zero_lem_1064, artin_galois_eq_zero_lem_342]

theorem core_arithmetic_eq_lem_19872 (a : Fin (𝓑.m + 1) → P.L[X]) (h : polynomial_rings_mem_lem_2 𝓑 Y.y a ∈ MvpolyPolyStruct298 Y) :
    IsMvpolyPolyMemPred6 Y φ ⟨_, h⟩ = polynomial_rings_mem_lem_2 𝓑 φ a := by
  change polynomial_rings_mem_lem_2 𝓑 φ (combinatorics_graph_eq_of_finrank_lem Y ⟨_, h⟩) = _
  rw [polynomial_rings_exists_lem_54 Y rfl]

theorem core_arithmetic_eq_lem_4468 (l : Fin (𝓑.m + 1)) : IsMvpolyPolyMemPred6 Y φ ⟨_, artin_galois_mem_lem_270 Y l⟩ = φ (𝓑.ω l) := by
  have h : polynomial_rings_mem_lem_2 𝓑 Y.y (fun j => if j = l then (1 : P.L[X]) else 0) = Y.y (𝓑.ω l) := by
    rw [polynomial_rings_mem_lem_2, Finset.sum_eq_single l (fun b _ hb => by simp [hb]) (by simp)]; simp
  have h' : polynomial_rings_mem_lem_2 𝓑 φ (fun j => if j = l then (1 : P.L[X]) else 0) = φ (𝓑.ω l) := by
    rw [polynomial_rings_mem_lem_2, Finset.sum_eq_single l (fun b _ hb => by simp [hb]) (by simp)]; simp
  rw [← h', ← core_arithmetic_eq_lem_19872 Y φ _ (h ▸ artin_galois_mem_lem_270 Y l)]
  congr 1
  exact Subtype.ext h.symm

theorem core_arithmetic_eq_lem_22678 (q : P.L[X]) : IsMvpolyPolyMemPred6 Y φ ⟨_, artin_galois_mem_of_mvpoly_poly_lem_90 Y q⟩ = aeval (φ 𝓑.t) q := by
  rw [← combinatorics_graph_eq_lem_618 𝓑 φ q, ← core_arithmetic_eq_lem_19872 Y φ _ ((combinatorics_graph_eq_lem_618 𝓑 Y.y q).symm ▸ artin_galois_mem_of_mvpoly_poly_lem_90 Y q)]
  congr 1
  exact Subtype.ext (combinatorics_graph_eq_lem_618 𝓑 Y.y q).symm

theorem core_arithmetic_eq_lem_10660 {A' : Type} [CommRing A'] [Algebra k A'] [Algebra P.L A'] [IsScalarTower k P.L A']
    (ψ : A →ₐ[P.L] A') (φ' : K →ₐ[k] A') (h : ∀ f, ψ (φ f) = φ' f) (f : MvpolyPolyStruct298 Y) :
    ψ (IsMvpolyPolyMemPred6 Y φ f) = IsMvpolyPolyMemPred6 Y φ' f := by
  change ψ (polynomial_rings_mem_lem_2 𝓑 φ _) = polynomial_rings_mem_lem_2 𝓑 φ' _
  simp only [polynomial_rings_mem_lem_2, map_sum, map_mul, h]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← aeval_algHom_apply, h]

def value_2 (p : 𝓑.WittSubspaceNs16 ⊕ ι) : MvpolyPolyStruct298 Y →ₐ[P.L] P.L := IsMvpolyPolyMemPred6 Y (P.x p)

def deriv_sum_eq_of_mvpoly_poly_lem_4 (p : 𝓑.WittSubspaceNs16 ⊕ ι) : MvpolyPolyStruct298 Y →ₐ[P.L] PowerSeries P.L := IsMvpolyPolyMemPred6 Y (CoreArithmeticNs1392.coreArithmeticDef_2206 𝓑.D (P.x p))

theorem core_arithmetic_eq_lem_24408 (p : 𝓑.WittSubspaceNs16 ⊕ ι) (f : MvpolyPolyStruct298 Y) :
    PowerSeries.constantCoeff (deriv_sum_eq_of_mvpoly_poly_lem_4 Y p f) = value_2 Y p f := by
  let ψ : PowerSeries P.L →ₐ[P.L] P.L :=
    { PowerSeries.constantCoeff with commutes' := fun c => by simp }
  exact core_arithmetic_eq_lem_10660 Y (CoreArithmeticNs1392.coreArithmeticDef_2206 𝓑.D (P.x p)) ψ (P.x p)
    (fun g => by
      change PowerSeries.constantCoeff _ = _
      simp [CoreArithmeticNs1392.core_arithmetic_eq_lem_13328, CoreArithmeticNs1392.coeffDef_24]) f

end CoreArithmeticNs2262
end Corollaries.Curves
