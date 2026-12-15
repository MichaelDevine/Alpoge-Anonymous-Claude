import Proofs.ArtinGalois.LinearRecurrenceNs130CoeffTotDeg

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace Arithmetic2.MilnorWood.LinearRecurrenceNs130
open Genus

variable {ι A : Type} [CommRing A] [Algebra ℂ A] (e : Module.Basis ι ℂ A) (K : Subfield ℂ)

def MatrixLinearNs2140 (y : A) : Prop := ∀ i, e.repr y i ∈ K

def MatrixLinearNs202 (I : Ideal A) : Prop := ∀ y ∈ I, y ∈ Submodule.span ℂ {w | w ∈ I ∧ MatrixLinearNs2140 e K w}

variable {e K}

namespace MatrixLinearNs2140

private theorem mvpoly_poly_eq_lem_20 : MatrixLinearNs2140 e K 0 := fun i => by simp

private theorem add {y z : A} (hy : MatrixLinearNs2140 e K y) (hz : MatrixLinearNs2140 e K z) : MatrixLinearNs2140 e K (y + z) := fun i => by
  rw [map_add, Finsupp.add_apply]
  exact K.add_mem (hy i) (hz i)

private theorem core_arithmetic_prop_lem_12 {y z : A} (hy : MatrixLinearNs2140 e K y) (hz : MatrixLinearNs2140 e K z) : MatrixLinearNs2140 e K (y - z) := fun i => by
  rw [map_sub, Finsupp.sub_apply]
  exact K.sub_mem (hy i) (hz i)

private theorem smul {c : ℂ} {y : A} (hc : c ∈ K) (hy : MatrixLinearNs2140 e K y) : MatrixLinearNs2140 e K (c • y) := fun i => by
  rw [map_smul, Finsupp.smul_apply]
  exact K.mul_mem hc (hy i)

private theorem core_arithmetic_prop_lem_8 {κ : Type} {s : Finset κ} {v : κ → A} (h : ∀ j ∈ s, MatrixLinearNs2140 e K (v j)) :
    MatrixLinearNs2140 e K (∑ j ∈ s, v j) :=
  Finset.sum_induction v (MatrixLinearNs2140 e K) (fun _ _ => add) mvpoly_poly_eq_lem_20 h

private theorem MatrixLinearStruct10 (j : ι) : MatrixLinearNs2140 e K (e j) := fun i => by
  classical
  rw [e.repr_self, Finsupp.single_apply]
  split_ifs
  exacts [K.one_mem, K.zero_mem]

end MatrixLinearNs2140

private theorem sum_eq_lem_1444 (e : Module.Basis ι ℂ A) (y : A) : ∑ i ∈ (e.repr y).support, e.repr y i • e i = y :=
  e.linearCombination_repr y

private theorem MatrixLinearNs2140.mul (hm : ∀ i j, MatrixLinearNs2140 e K (e i * e j)) {y z : A} (hy : MatrixLinearNs2140 e K y)
    (hz : MatrixLinearNs2140 e K z) : MatrixLinearNs2140 e K (y * z) := by
  rw [← sum_eq_lem_1444 e y, ← sum_eq_lem_1444 e z, Finset.sum_mul_sum]
  refine MatrixLinearNs2140.core_arithmetic_prop_lem_8 fun i _ => MatrixLinearNs2140.core_arithmetic_prop_lem_8 fun j _ => ?_
  rw [smul_mul_smul_comm]
  exact MatrixLinearNs2140.smul (K.mul_mem (hy i) (hz j)) (hm i j)

private theorem ideal_submodule_eq_lem_4 : MatrixLinearNs202 e K ⊤ := fun y _ => by
  rw [← sum_eq_lem_1444 e y]
  exact Submodule.sum_mem _ fun i _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨Submodule.mem_top, MatrixLinearNs2140.MatrixLinearStruct10 i⟩)

private theorem matrix_linear_prop_lem_1648 (h₁ : MatrixLinearNs2140 e K 1) (x : A →ₐ[ℂ] ℂ) (hx : ∀ i, x (e i) ∈ K) :
    MatrixLinearNs202 e K (RingHom.ker x) := fun y hy => by
  have h : y = ∑ i ∈ (e.repr y).support, e.repr y i • (e i - x (e i) • (1 : A)) := by
    have h0 : ∑ i ∈ (e.repr y).support, e.repr y i * x (e i) = 0 := by
      have := (RingHom.mem_ker).1 hy
      rw [← sum_eq_lem_1444 e y, map_sum] at this
      simpa only [map_smul, smul_eq_mul] using this
    simp only [smul_sub, smul_smul, Finset.sum_sub_distrib]
    rw [← Finset.sum_smul, h0, zero_smul, sub_zero, sum_eq_lem_1444]
  rw [h]
  refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨?_, ?_⟩)
  · simp [RingHom.mem_ker]
  · exact (MatrixLinearNs2140.MatrixLinearStruct10 i).core_arithmetic_prop_lem_12 (MatrixLinearNs2140.smul (hx i) h₁)

private theorem MatrixLinearNs202.mul (hm : ∀ i j, MatrixLinearNs2140 e K (e i * e j)) {I J : Ideal A}
    (hI : MatrixLinearNs202 e K I) (matrix_eq_zero_lem_168 : MatrixLinearNs202 e K J) : MatrixLinearNs202 e K (I * J) := fun y hy => by
  refine Submodule.mul_induction_on hy (fun a ha b hb => ?_) fun _ _ => Submodule.add_mem _
  have h := Submodule.mul_mem_mul (hI a ha) (matrix_eq_zero_lem_168 b hb)
  rw [Submodule.span_mul_span] at h
  refine Submodule.span_mono ?_ h
  rintro _ ⟨u, hu, v, core_arithmetic_eq_lem_15176, rfl⟩
  exact ⟨Ideal.mul_mem_mul hu.1 core_arithmetic_eq_lem_15176.1, hu.2.mul hm core_arithmetic_eq_lem_15176.2⟩

private theorem MatrixLinearNs202.pow (hm : ∀ i j, MatrixLinearNs2140 e K (e i * e j)) {I : Ideal A}
    (hI : MatrixLinearNs202 e K I) (n : ℕ) : MatrixLinearNs202 e K (I ^ n) := by
  induction n with
  | zero => rw [pow_zero, Ideal.one_eq_top]; exact ideal_submodule_eq_lem_4
  | succ n ih => rw [pow_succ]; exact ih.mul hm hI

theorem matrix_linear_prop_lem_1850 (h₁ : MatrixLinearNs2140 e K 1) (hm : ∀ i j, MatrixLinearNs2140 e K (e i * e j))
    (x x' : A →ₐ[ℂ] ℂ) (hx : ∀ i, x (e i) ∈ K) (hx' : ∀ i, x' (e i) ∈ K) (m n : ℕ) :
    MatrixLinearNs202 e K (RingHom.ker x ^ m * RingHom.ker x' ^ n) :=
  ((matrix_linear_prop_lem_1648 h₁ x hx).pow hm m).mul hm ((matrix_linear_prop_lem_1648 h₁ x' hx').pow hm n)

def IsSumEqPred36 (I : Ideal A) : Subalgebra ℂ A := (⊥ : Subalgebra ℂ (A ⧸ I)).comap (Ideal.Quotient.mkₐ ℂ I)

theorem ideal_submodule_abs_mem_lem_4 {I : Ideal A} {y : A} : y ∈ IsSumEqPred36 I ↔ ∃ β : ℂ, y - algebraMap ℂ A β ∈ I := by
  rw [IsSumEqPred36, Subalgebra.mem_comap, Algebra.mem_bot]
  refine exists_congr fun β => ?_
  rw [← Ideal.Quotient.eq, eq_comm]
  rfl

theorem submodule_abs_mem_of_ideal_lem (h₁ : MatrixLinearNs2140 e K 1) {I : Ideal A} (hI : MatrixLinearNs202 e K I) :
    Submodule.span ℂ {w | w ∈ IsSumEqPred36 I ∧ MatrixLinearNs2140 e K w} = Subalgebra.toSubmodule (IsSumEqPred36 I) := by
  refine le_antisymm (Submodule.span_le.2 fun w hw => hw.1) fun y hy => ?_
  obtain ⟨β, hβ⟩ := ideal_submodule_abs_mem_lem_4.1 hy
  rw [← sub_add_cancel y (algebraMap ℂ A β)]
  refine Submodule.add_mem _ (Submodule.span_mono (fun w hw => ?_) (hI _ hβ)) ?_
  · exact ⟨ideal_submodule_abs_mem_lem_4.2 ⟨0, by simpa using hw.1⟩, hw.2⟩
  · rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(IsSumEqPred36 I).one_mem, h₁⟩)

theorem submodule_eq_of_ideal_lem_4 {I : Ideal A} {δ : ℕ} (hI : Module.rank ℂ (A ⧸ I) = (δ + 1 : ℕ)) :
    Module.rank ℂ (A ⧸ Subalgebra.toSubmodule (IsSumEqPred36 I)) = δ := by
  have : Nontrivial (A ⧸ I) := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    rw [rank_subsingleton'] at hI
    exact absurd hI.symm (by exact_mod_cast δ.succ_ne_zero)
  let N : Submodule ℂ (A ⧸ I) := Subalgebra.toSubmodule ⊥
  let f : A →ₗ[ℂ] (A ⧸ I) ⧸ N := N.mkQ ∘ₗ (Ideal.Quotient.mkₐ ℂ I).toLinearMap
  have hf : Function.Surjective f := N.mkQ_surjective.comp (Ideal.Quotient.mkₐ_surjective ℂ I)
  have det_exists_lem_30 : Subalgebra.toSubmodule (IsSumEqPred36 I) = LinearMap.ker f := by
    rw [LinearMap.ker_comp, Submodule.ker_mkQ]
    rfl
  have hN := N.rank_quotient_add_rank
  rw [hI, Subalgebra.rank_toSubmodule, Subalgebra.rank_bot, Nat.cast_add_one] at hN
  rw [det_exists_lem_30, (f.quotKerEquivOfSurjective hf).rank_eq]
  exact Cardinal.add_one_inj.1 hN

end Arithmetic2.MilnorWood.LinearRecurrenceNs130
