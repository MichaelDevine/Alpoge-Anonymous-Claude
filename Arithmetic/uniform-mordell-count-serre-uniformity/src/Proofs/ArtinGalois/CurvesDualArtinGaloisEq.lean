module

public import Proofs.MatrixLinear.CurvesLinIndep78
public import Proofs.ArtinGalois.CurvesPolynomialRingsEq
public import Proofs.ArtinGalois.CurvesDefsMvpolyPoly18

@[expose] public section

noncomputable section
namespace Corollaries.Curves
namespace ArtinGaloisDualNs

open Polynomial IntermediateField Module

section Dual

variable {k K : Type} [Field k] [Field K] [Algebra k K] (𝓑 : CombinatoricsGraphNs10 k K)

theorem artin_galois_eq_lem_7848 (q : k[X]) :
    aeval 𝓑.t q = algebraMap k⟮𝓑.t⟯ K (aeval (AdjoinSimple.gen k 𝓑.t) q) := by
  rw [← aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen]

theorem artin_galois_eq_lem_9148 (l a j : Fin (𝓑.m + 1)) :
    (Algebra.trace k⟮𝓑.t⟯ K (𝓑.ω l * 𝓑.dual a * 𝓑.ω j) : K) = aeval 𝓑.t (𝓑.table l j a) := by
  have h : 𝓑.ω l * 𝓑.dual a * 𝓑.ω j = ∑ b, 𝓑.dual a * (aeval 𝓑.t (𝓑.table l j b) * 𝓑.ω b) := by
    rw [← Finset.mul_sum, ← 𝓑.mul_eq]
    ring
  rw [h, map_sum, IntermediateField.coe_sum]
  simp_rw [WittSubspaceNs276.artin_galois_eq_lem_8554, mul_comm (𝓑.dual a), 𝓑.artin_galois_eq_lem_924]
  rw [Finset.sum_eq_single a (fun b _ hb => by simp [hb]) (by simp)]
  simp

theorem sum_eq_lem_1052 (l a : Fin (𝓑.m + 1)) :
    𝓑.ω l * 𝓑.dual a = ∑ j, aeval 𝓑.t (𝓑.table l j a) * 𝓑.dual j := by
  conv_lhs => rw [← MatrixLinearNs868.sum_eq_lem_614 𝓑 (𝓑.ω l * 𝓑.dual a)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Algebra.smul_def, IntermediateField.algebraMap_apply, artin_galois_eq_lem_9148]

theorem sum_eq_lem_278 (j : Fin (𝓑.m + 1)) :
    (Algebra.trace k⟮𝓑.t⟯ K (𝓑.ω j) : K) = ∑ l, aeval 𝓑.t (𝓑.table l j l) := by
  rw [Algebra.trace_eq_matrix_trace 𝓑.ω, Matrix.trace, IntermediateField.coe_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Matrix.diag_apply, Algebra.leftMulMatrix_eq_repr_mul, mul_comm, 𝓑.mul_eq]
  simp_rw [artin_galois_eq_lem_7848 𝓑, ← Algebra.smul_def]
  rw [Basis.repr_sum_self, IntermediateField.algebraMap_apply]

theorem sum_eq_lem_2130 : ∑ l, 𝓑.ω l * 𝓑.dual l = 1 := by
  rw [← MatrixLinearNs868.sum_eq_lem_614 𝓑 (∑ l, 𝓑.ω l * 𝓑.dual l),
    ← MatrixLinearNs868.sum_eq_lem_614 𝓑 1]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  apply Subtype.ext
  rw [one_mul, sum_eq_lem_278, Finset.sum_mul, map_sum, IntermediateField.coe_sum]
  exact Finset.sum_congr rfl fun l _ => artin_galois_eq_lem_9148 𝓑 l l j

end Dual

section SchemesCurvesNs758

variable {k K : Type} [Field k] [Field K] [Algebra k K] (𝓑 : CombinatoricsGraphNs10 k K) {L A : Type} [Field L] [Algebra k L]
  [CommRing A] [Algebra k A] [Algebra L A] [IsScalarTower k L A] (φ : K →ₐ[k] A)

def polynomial_rings_mem_lem_2 (a : Fin (𝓑.m + 1) → L[X]) : A := ∑ l, aeval (φ 𝓑.t) (a l) * φ (𝓑.ω l)

def artinGaloisDef_750 (a b : Fin (𝓑.m + 1) → L[X]) (c : Fin (𝓑.m + 1)) : L[X] :=
  ∑ l, ∑ l', a l * b l' * (𝓑.table l l' c).map (algebraMap k L)

theorem mvpoly_poly_eq_lem_6 (q : k[X]) : φ (aeval 𝓑.t q) = aeval (φ 𝓑.t) (q.map (algebraMap k L)) := by
  rw [← aeval_algHom_apply, aeval_map_algebraMap]

omit [Algebra k L] [IsScalarTower k L A] in
theorem combinatorics_graph_eq_lem_6112 (a b : Fin (𝓑.m + 1) → L[X]) : polynomial_rings_mem_lem_2 𝓑 φ (a + b) = polynomial_rings_mem_lem_2 𝓑 φ a + polynomial_rings_mem_lem_2 𝓑 φ b := by
  simp [polynomial_rings_mem_lem_2, add_mul, Finset.sum_add_distrib]

omit [Algebra k L] [IsScalarTower k L A] in
theorem artin_galois_eq_lem_10614 (c : L) (a : Fin (𝓑.m + 1) → L[X]) :
    polynomial_rings_mem_lem_2 𝓑 φ (fun l => C c * a l) = algebraMap L A c * polynomial_rings_mem_lem_2 𝓑 φ a := by
  simp [polynomial_rings_mem_lem_2, Finset.mul_sum, mul_assoc]

omit [Algebra k L] [IsScalarTower k L A] in
theorem combinatorics_graph_eq_lem_618 (q : L[X]) :
    polynomial_rings_mem_lem_2 𝓑 φ (fun l => if l = 0 then q else 0) = aeval (φ 𝓑.t) q := by
  rw [polynomial_rings_mem_lem_2, Finset.sum_eq_single 0 (fun b _ hb => by simp [hb]) (by simp)]
  simp [𝓑.prop_fld_1652]

omit [Algebra k L] [IsScalarTower k L A] in
theorem artin_galois_eq_zero_lem_342 (c : L) :
    polynomial_rings_mem_lem_2 𝓑 φ (fun l => if l = 0 then C c else 0) = algebraMap L A c := by
  rw [combinatorics_graph_eq_lem_618, aeval_C]

omit [Algebra k L] [IsScalarTower k L A] in
theorem convex_measure_eq_lem_164 (a b : Fin (𝓑.m + 1) → L[X]) : polynomial_rings_mem_lem_2 𝓑 φ (a - b) = polynomial_rings_mem_lem_2 𝓑 φ a - polynomial_rings_mem_lem_2 𝓑 φ b := by
  rw [eq_sub_iff_add_eq, ← combinatorics_graph_eq_lem_6112, sub_add_cancel]

theorem matrix_linear_prop_of_matrix_det_lem_28 (a b : Fin (𝓑.m + 1) → L[X]) :
    polynomial_rings_mem_lem_2 𝓑 φ a * polynomial_rings_mem_lem_2 𝓑 φ b = polynomial_rings_mem_lem_2 𝓑 φ (artinGaloisDef_750 𝓑 a b) := by
  have h : ∀ l l', φ (𝓑.ω l) * φ (𝓑.ω l') =
      ∑ c, aeval (φ 𝓑.t) ((𝓑.table l l' c).map (algebraMap k L)) * φ (𝓑.ω c) := by
    intro l l'
    rw [← map_mul, 𝓑.mul_eq, map_sum]
    simp [aeval_algHom_apply]
  have hr : polynomial_rings_mem_lem_2 𝓑 φ (artinGaloisDef_750 𝓑 a b) = ∑ l, ∑ l', ∑ c, aeval (φ 𝓑.t) (a l) * aeval (φ 𝓑.t) (b l') *
      aeval (φ 𝓑.t) ((𝓑.table l l' c).map (algebraMap k L)) * φ (𝓑.ω c) := by
    simp only [polynomial_rings_mem_lem_2, artinGaloisDef_750, map_sum, map_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.sum_comm]
  rw [hr, polynomial_rings_mem_lem_2, polynomial_rings_mem_lem_2, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun l' _ => ?_
  rw [show aeval (φ 𝓑.t) (a l) * φ (𝓑.ω l) * (aeval (φ 𝓑.t) (b l') * φ (𝓑.ω l')) =
    aeval (φ 𝓑.t) (a l) * aeval (φ 𝓑.t) (b l') * (φ (𝓑.ω l) * φ (𝓑.ω l')) by ring, h, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  ring

end SchemesCurvesNs758

section SchemesCurvesNs798

variable {k K : Type} [Field k] [Field K] [Algebra k K] {𝓑 : CombinatoricsGraphNs10 k K} {ι : Type} [DecidableEq ι]
  {P : MatrixLinearDefsNs2 𝓑.D (𝓑.WittSubspaceNs16 ⊕ ι)} (Y : ArtinGaloisDefsNs P)

omit [DecidableEq ι] in
theorem lin_indep_eq_lem_76 (𝓑 : CombinatoricsGraphNs10 k K) (N : ℕ) :
    LinearIndependent k (fun q : Fin N × Fin (𝓑.m + 1) => 𝓑.t ^ (q.1 : ℕ) * 𝓑.ω q.2) := by
  have h1 : LinearIndependent k (fun j : Fin N => AdjoinSimple.gen k 𝓑.t ^ (j : ℕ)) :=
    (MatrixLinearNs868.matrix_linear_eq_of_lin_indep_lem_16 𝓑.transcendental).comp _ Fin.val_injective
  have h := linearIndependent_smul h1 𝓑.ω.linearIndependent
  convert h using 1
  funext q
  simp [Algebra.smul_def]

theorem artin_galois_eq_zero_lem_206 {a : Fin (𝓑.m + 1) → P.L[X]} (h : polynomial_rings_mem_lem_2 𝓑 Y.y a = 0) : a = 0 := by
  set N := Finset.univ.sup (fun l => (a l).natDegree) + 1
  have hN : ∀ l, (a l).natDegree < N := fun l => Nat.lt_succ_of_le (Finset.le_sup (f := fun l => (a l).natDegree) (Finset.mem_univ l))
  let g := fun q : Fin N × Fin (𝓑.m + 1) => 𝓑.t ^ (q.1 : ℕ) * 𝓑.ω q.2
  let e : Fin (N * (𝓑.m + 1)) ≃ Fin N × Fin (𝓑.m + 1) := finProdFinEquiv.symm
  have hli := Y.independent _ (g ∘ e) ((lin_indep_eq_lem_76 𝓑 N).comp e e.injective)
  have h_lin_indep_hyp_58 : LinearIndependent P.L (Y.y ∘ g) := by
    have := hli.comp e.symm e.symm.injective
    simpa [Function.comp_def] using this
  have hsum : polynomial_rings_mem_lem_2 𝓑 Y.y a = ∑ q : Fin N × Fin (𝓑.m + 1), (a q.2).coeff q.1 • (Y.y ∘ g) q := by
    rw [Fintype.sum_prod_type, Finset.sum_comm, polynomial_rings_mem_lem_2]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [aeval_eq_sum_range' (hN l), Finset.sum_mul, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [g]
  have hc := Fintype.linearIndependent_iff.1 h_lin_indep_hyp_58 (fun q => (a q.2).coeff q.1) (by rw [← hsum, h])
  funext l
  ext j
  simp only [Pi.zero_apply, coeff_zero]
  by_cases hj : j < N
  · exact hc (⟨j, hj⟩, l)
  · exact coeff_eq_zero_of_natDegree_lt (by have := hN l; omega)

theorem inj_eq_of_lin_indep_lem {a b : Fin (𝓑.m + 1) → P.L[X]} (h : polynomial_rings_mem_lem_2 𝓑 Y.y a = polynomial_rings_mem_lem_2 𝓑 Y.y b) : a = b :=
  sub_eq_zero.1 (artin_galois_eq_zero_lem_206 Y (by rw [convex_measure_eq_lem_164, h, sub_self]))

theorem polynomial_rings_ne_zero_of_mvpoly_poly_lem_90 {q : P.L[X]} (hq : q ≠ 0) : aeval (Y.y 𝓑.t) q ≠ 0 := by
  intro h
  have := congrFun (artin_galois_eq_zero_lem_206 Y (by rw [combinatorics_graph_eq_lem_618]; exact h)) 0
  simp at this
  exact hq this

def MvpolyPolyStruct298 : Subalgebra P.L Y.E where
  carrier := {f | ∃ a, polynomial_rings_mem_lem_2 𝓑 Y.y a = f}
  mul_mem' := by
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨artinGaloisDef_750 𝓑 a b, (matrix_linear_prop_of_matrix_det_lem_28 𝓑 Y.y a b).symm⟩
  add_mem' := by
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨a + b, combinatorics_graph_eq_lem_6112 𝓑 Y.y a b⟩
  algebraMap_mem' c := ⟨_, artin_galois_eq_zero_lem_342 𝓑 Y.y c⟩

theorem artin_galois_eq_lem_10106 {f : Y.E} : f ∈ MvpolyPolyStruct298 Y ↔ ∃ a : Fin (𝓑.m + 1) → P.L[X], polynomial_rings_mem_lem_2 𝓑 Y.y a = f := Iff.rfl

def combinatorics_graph_eq_of_finrank_lem (f : MvpolyPolyStruct298 Y) : Fin (𝓑.m + 1) → P.L[X] := Classical.choose f.2

theorem artin_galois_eq_lem_5878 (f : MvpolyPolyStruct298 Y) : polynomial_rings_mem_lem_2 𝓑 Y.y (combinatorics_graph_eq_of_finrank_lem Y f) = f := Classical.choose_spec f.2

theorem polynomial_rings_exists_lem_54 {f : MvpolyPolyStruct298 Y} {a : Fin (𝓑.m + 1) → P.L[X]} (h : polynomial_rings_mem_lem_2 𝓑 Y.y a = f) : combinatorics_graph_eq_of_finrank_lem Y f = a :=
  inj_eq_of_lin_indep_lem Y ((artin_galois_eq_lem_5878 Y f).trans h.symm)

theorem artin_galois_mem_of_mvpoly_poly_lem_90 (q : P.L[X]) : aeval (Y.y 𝓑.t) q ∈ MvpolyPolyStruct298 Y := ⟨_, combinatorics_graph_eq_lem_618 𝓑 Y.y q⟩

theorem artin_galois_mem_lem_270 (l : Fin (𝓑.m + 1)) : Y.y (𝓑.ω l) ∈ MvpolyPolyStruct298 Y :=
  ⟨fun j => if j = l then 1 else 0, by rw [polynomial_rings_mem_lem_2, Finset.sum_eq_single l (fun b _ hb => by simp [hb]) (by simp)]; simp⟩

end SchemesCurvesNs798

end ArtinGaloisDualNs
end Corollaries.Curves
