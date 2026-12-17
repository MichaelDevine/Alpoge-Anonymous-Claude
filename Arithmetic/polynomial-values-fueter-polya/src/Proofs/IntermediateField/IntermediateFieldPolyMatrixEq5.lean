module

public import Proofs.IntermediateField.IntermediateFieldDerivationKaehler19
public import Proofs.IntermediateField.IntermediateFieldValuationPolyEqZero2
public import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly112

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs6255
namespace IntermediateFieldPolyNs22

open Polynomial IntermediateField Module

section Dual

variable {k K : Type} [Field k] [Field K] [Algebra k K] (𝓑 : AuxNs143 k K)

theorem alg_hom_aeval_eq_of_poly_lem_18 (q : k[X]) :
    aeval 𝓑.t q = algebraMap k⟮𝓑.t⟯ K (aeval (AdjoinSimple.gen k 𝓑.t) q) := by
  rw [← aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen]

theorem trace_aeval_eq_lem_5 (l a j : Fin (𝓑.m + 1)) :
    (Algebra.trace k⟮𝓑.t⟯ K (𝓑.ω l * 𝓑.dual a * 𝓑.ω j) : K) = aeval 𝓑.t (𝓑.table l j a) := by
  have h : 𝓑.ω l * 𝓑.dual a * 𝓑.ω j = ∑ b, 𝓑.dual a * (aeval 𝓑.t (𝓑.table l j b) * 𝓑.ω b) := by
    rw [← Finset.mul_sum, ← 𝓑.mul_eq]
    ring
  rw [h, map_sum, IntermediateField.coe_sum]
  simp_rw [AuxNs1765.trace_aeval_eq_of_poly_lem_2, mul_comm (𝓑.dual a), 𝓑.aux_sym_1202]
  rw [Finset.sum_eq_single a (fun b _ hb => by simp [hb]) (by simp)]
  simp

theorem aeval_sum_eq_lem_5 (l a : Fin (𝓑.m + 1)) :
    𝓑.ω l * 𝓑.dual a = ∑ j, aeval 𝓑.t (𝓑.table l j a) * 𝓑.dual j := by
  conv_lhs => rw [← AuxNs2195.trace_sum_eq_lem_4 𝓑 (𝓑.ω l * 𝓑.dual a)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Algebra.smul_def, IntermediateField.algebraMap_apply, trace_aeval_eq_lem_5]

theorem trace_aeval_eq_lem (j : Fin (𝓑.m + 1)) :
    (Algebra.trace k⟮𝓑.t⟯ K (𝓑.ω j) : K) = ∑ l, aeval 𝓑.t (𝓑.table l j l) := by
  rw [Algebra.trace_eq_matrix_trace 𝓑.ω, Matrix.trace, IntermediateField.coe_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Matrix.diag_apply, Algebra.leftMulMatrix_eq_repr_mul, mul_comm, 𝓑.mul_eq]
  simp_rw [alg_hom_aeval_eq_of_poly_lem_18 𝓑, ← Algebra.smul_def]
  rw [Basis.repr_sum_self, IntermediateField.algebraMap_apply]

theorem sum_eq_lem_751 : ∑ l, 𝓑.ω l * 𝓑.dual l = 1 := by
  rw [← AuxNs2195.trace_sum_eq_lem_4 𝓑 (∑ l, 𝓑.ω l * 𝓑.dual l),
    ← AuxNs2195.trace_sum_eq_lem_4 𝓑 1]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  apply Subtype.ext
  rw [one_mul, trace_aeval_eq_lem, Finset.sum_mul, map_sum, IntermediateField.coe_sum]
  exact Finset.sum_congr rfl fun l _ => trace_aeval_eq_lem_5 𝓑 l l j

end Dual

section AuxNs5297

variable {k K : Type} [Field k] [Field K] [Algebra k K] (𝓑 : AuxNs143 k K) {L A : Type} [Field L] [Algebra k L]
  [CommRing A] [Algebra k A] [Algebra L A] [IsScalarTower k L A] (φ : K →ₐ[k] A)

def aux_sym_113 (a : Fin (𝓑.m + 1) → L[X]) : A := ∑ l, aeval (φ 𝓑.t) (a l) * φ (𝓑.ω l)

def polySumDef_19 (a b : Fin (𝓑.m + 1) → L[X]) (c : Fin (𝓑.m + 1)) : L[X] :=
  ∑ l, ∑ l', a l * b l' * (𝓑.table l l' c).map (algebraMap k L)

theorem aeval_lem (q : k[X]) : φ (aeval 𝓑.t q) = aeval (φ 𝓑.t) (q.map (algebraMap k L)) := by
  rw [← aeval_algHom_apply, aeval_map_algebraMap]

omit [Algebra k L] [IsScalarTower k L A] in
theorem aux_sym_10549 (a b : Fin (𝓑.m + 1) → L[X]) : aux_sym_113 𝓑 φ (a + b) = aux_sym_113 𝓑 φ a + aux_sym_113 𝓑 φ b := by
  simp [aux_sym_113, add_mul, Finset.sum_add_distrib]

omit [Algebra k L] [IsScalarTower k L A] in
theorem alg_hom_eq_of_poly_lem_15 (c : L) (a : Fin (𝓑.m + 1) → L[X]) :
    aux_sym_113 𝓑 φ (fun l => C c * a l) = algebraMap L A c * aux_sym_113 𝓑 φ a := by
  simp [aux_sym_113, Finset.mul_sum, mul_assoc]

omit [Algebra k L] [IsScalarTower k L A] in
theorem aux_lem_3686 (q : L[X]) :
    aux_sym_113 𝓑 φ (fun l => if l = 0 then q else 0) = aeval (φ 𝓑.t) q := by
  rw [aux_sym_113, Finset.sum_eq_single 0 (fun b _ hb => by simp [hb]) (by simp)]
  simp [𝓑.fld_2087]

omit [Algebra k L] [IsScalarTower k L A] in
theorem alg_hom_eq_zero_lem_10 (c : L) :
    aux_sym_113 𝓑 φ (fun l => if l = 0 then C c else 0) = algebraMap L A c := by
  rw [aux_lem_3686, aeval_C]

omit [Algebra k L] [IsScalarTower k L A] in
theorem aux_eq_lem_357 (a b : Fin (𝓑.m + 1) → L[X]) : aux_sym_113 𝓑 φ (a - b) = aux_sym_113 𝓑 φ a - aux_sym_113 𝓑 φ b := by
  rw [eq_sub_iff_add_eq, ← aux_sym_10549, sub_add_cancel]

theorem aux_eq_lem_5460 (a b : Fin (𝓑.m + 1) → L[X]) :
    aux_sym_113 𝓑 φ a * aux_sym_113 𝓑 φ b = aux_sym_113 𝓑 φ (polySumDef_19 𝓑 a b) := by
  have h : ∀ l l', φ (𝓑.ω l) * φ (𝓑.ω l') =
      ∑ c, aeval (φ 𝓑.t) ((𝓑.table l l' c).map (algebraMap k L)) * φ (𝓑.ω c) := by
    intro l l'
    rw [← map_mul, 𝓑.mul_eq, map_sum]
    simp [aeval_algHom_apply]
  have hr : aux_sym_113 𝓑 φ (polySumDef_19 𝓑 a b) = ∑ l, ∑ l', ∑ c, aeval (φ 𝓑.t) (a l) * aeval (φ 𝓑.t) (b l') *
      aeval (φ 𝓑.t) ((𝓑.table l l' c).map (algebraMap k L)) * φ (𝓑.ω c) := by
    simp only [aux_sym_113, polySumDef_19, map_sum, map_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.sum_comm]
  rw [hr, aux_sym_113, aux_sym_113, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun l' _ => ?_
  rw [show aeval (φ 𝓑.t) (a l) * φ (𝓑.ω l) * (aeval (φ 𝓑.t) (b l') * φ (𝓑.ω l')) =
    aeval (φ 𝓑.t) (a l) * aeval (φ 𝓑.t) (b l') * (φ (𝓑.ω l) * φ (𝓑.ω l')) by ring, h, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  ring

end AuxNs5297

section AuxNs5668

variable {k K : Type} [Field k] [Field K] [Algebra k K] {𝓑 : AuxNs143 k K} {ι : Type} [DecidableEq ι]
  {P : AuxNs216 𝓑.D (𝓑.AuxNs73 ⊕ ι)} (Y : AuxNs447 P)

omit [DecidableEq ι] in
theorem lin_indep_lem_59 (𝓑 : AuxNs143 k K) (N : ℕ) :
    LinearIndependent k (fun q : Fin N × Fin (𝓑.m + 1) => 𝓑.t ^ (q.1 : ℕ) * 𝓑.ω q.2) := by
  have h1 : LinearIndependent k (fun j : Fin N => AdjoinSimple.gen k 𝓑.t ^ (j : ℕ)) :=
    (AuxNs2195.lin_indep_lem_21 𝓑.transcendental).comp _ Fin.val_injective
  have h := linearIndependent_smul h1 𝓑.ω.linearIndependent
  convert h using 1
  funext q
  simp [Algebra.smul_def]

theorem eq_zero_of_poly_lem_11 {a : Fin (𝓑.m + 1) → P.L[X]} (h : aux_sym_113 𝓑 Y.y a = 0) : a = 0 := by
  set N := Finset.univ.sup (fun l => (a l).natDegree) + 1
  have hN : ∀ l, (a l).natDegree < N := fun l => Nat.lt_succ_of_le (Finset.le_sup (f := fun l => (a l).natDegree) (Finset.mem_univ l))
  let g := fun q : Fin N × Fin (𝓑.m + 1) => 𝓑.t ^ (q.1 : ℕ) * 𝓑.ω q.2
  let e : Fin (N * (𝓑.m + 1)) ≃ Fin N × Fin (𝓑.m + 1) := finProdFinEquiv.symm
  have hli := Y.independent _ (g ∘ e) ((lin_indep_lem_59 𝓑 N).comp e e.injective)
  have h_step_21558 : LinearIndependent P.L (Y.y ∘ g) := by
    have := hli.comp e.symm e.symm.injective
    simpa [Function.comp_def] using this
  have hsum : aux_sym_113 𝓑 Y.y a = ∑ q : Fin N × Fin (𝓑.m + 1), (a q.2).coeff q.1 • (Y.y ∘ g) q := by
    rw [Fintype.sum_prod_type, Finset.sum_comm, aux_sym_113]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [aeval_eq_sum_range' (hN l), Finset.sum_mul, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [g]
  have hc := Fintype.linearIndependent_iff.1 h_step_21558 (fun q => (a q.2).coeff q.1) (by rw [← hsum, h])
  funext l
  ext j
  simp only [Pi.zero_apply, coeff_zero]
  by_cases hj : j < N
  · exact hc (⟨j, hj⟩, l)
  · exact coeff_eq_zero_of_natDegree_lt (by have := hN l; omega)

theorem aux_lem_15891 {a b : Fin (𝓑.m + 1) → P.L[X]} (h : aux_sym_113 𝓑 Y.y a = aux_sym_113 𝓑 Y.y b) : a = b :=
  sub_eq_zero.1 (eq_zero_of_poly_lem_11 Y (by rw [aux_eq_lem_357, h, sub_self]))

theorem aeval_ne_zero_lem_27 {q : P.L[X]} (hq : q ≠ 0) : aeval (Y.y 𝓑.t) q ≠ 0 := by
  intro h
  have := congrFun (eq_zero_of_poly_lem_11 Y (by rw [aux_lem_3686]; exact h)) 0
  simp at this
  exact hq this

def auxDef_10237 : Subalgebra P.L Y.E where
  carrier := {f | ∃ a, aux_sym_113 𝓑 Y.y a = f}
  mul_mem' := by
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨polySumDef_19 𝓑 a b, (aux_eq_lem_5460 𝓑 Y.y a b).symm⟩
  add_mem' := by
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨a + b, aux_sym_10549 𝓑 Y.y a b⟩
  algebraMap_mem' c := ⟨_, alg_hom_eq_zero_lem_10 𝓑 Y.y c⟩

theorem poly_iff_lem_11 {f : Y.E} : f ∈ auxDef_10237 Y ↔ ∃ a : Fin (𝓑.m + 1) → P.L[X], aux_sym_113 𝓑 Y.y a = f := Iff.rfl

def aux_sym_313 (f : auxDef_10237 Y) : Fin (𝓑.m + 1) → P.L[X] := Classical.choose f.2

theorem aux_eq_lem_9371 (f : auxDef_10237 Y) : aux_sym_113 𝓑 Y.y (aux_sym_313 Y f) = f := Classical.choose_spec f.2

theorem aux_eq_lem_1202 {f : auxDef_10237 Y} {a : Fin (𝓑.m + 1) → P.L[X]} (h : aux_sym_113 𝓑 Y.y a = f) : aux_sym_313 Y f = a :=
  aux_lem_15891 Y ((aux_eq_lem_9371 Y f).trans h.symm)

theorem aux_sym_8037 (q : P.L[X]) : aeval (Y.y 𝓑.t) q ∈ auxDef_10237 Y := ⟨_, aux_lem_3686 𝓑 Y.y q⟩

theorem aux_mem_lem_505 (l : Fin (𝓑.m + 1)) : Y.y (𝓑.ω l) ∈ auxDef_10237 Y :=
  ⟨fun j => if j = l then 1 else 0, by rw [aux_sym_113, Finset.sum_eq_single l (fun b _ hb => by simp [hb]) (by simp)]; simp⟩

end AuxNs5668

end IntermediateFieldPolyNs22
end AuxNs3019.AuxNs6255
