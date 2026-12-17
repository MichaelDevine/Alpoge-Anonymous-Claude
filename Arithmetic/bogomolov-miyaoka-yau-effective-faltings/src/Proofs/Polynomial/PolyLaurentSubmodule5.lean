import Proofs.IntermediateField.IntermediateFieldMvpolyPoly92

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace aux_sym_5167.aux_sym_7962.AuxNs5282
open AuxNs3968

variable {ι A : Type} [CommRing A] [Algebra ℂ A] (e : Module.Basis ι ℂ A) (K : Subfield ℂ)

def AuxNs5205 (y : A) : Prop := ∀ i, e.repr y i ∈ K

def AuxNs633 (I : Ideal A) : Prop := ∀ y ∈ I, y ∈ Submodule.span ℂ {w | w ∈ I ∧ AuxNs5205 e K w}

variable {e K}

namespace AuxNs5205

private theorem aux_sym_256 : AuxNs5205 e K 0 := fun i => by simp

private theorem add {y z : A} (hy : AuxNs5205 e K y) (hz : AuxNs5205 e K z) : AuxNs5205 e K (y + z) := fun i => by
  rw [map_add, Finsupp.add_apply]
  exact K.add_mem (hy i) (hz i)

private theorem aux_sym_60 {y z : A} (hy : AuxNs5205 e K y) (hz : AuxNs5205 e K z) : AuxNs5205 e K (y - z) := fun i => by
  rw [map_sub, Finsupp.sub_apply]
  exact K.sub_mem (hy i) (hz i)

private theorem smul {c : ℂ} {y : A} (hc : c ∈ K) (hy : AuxNs5205 e K y) : AuxNs5205 e K (c • y) := fun i => by
  rw [map_smul, Finsupp.smul_apply]
  exact K.mul_mem hc (hy i)

private theorem aux_sym_39 {κ : Type} {s : Finset κ} {v : κ → A} (h : ∀ j ∈ s, AuxNs5205 e K (v j)) :
    AuxNs5205 e K (∑ j ∈ s, v j) :=
  Finset.sum_induction v (AuxNs5205 e K) (fun _ _ => add) aux_sym_256 h

private theorem aux_decl_210 (j : ι) : AuxNs5205 e K (e j) := fun i => by
  classical
  rw [e.repr_self, Finsupp.single_apply]
  split_ifs
  exacts [K.one_mem, K.zero_mem]

end AuxNs5205

private theorem sum_eq_lem_495 (e : Module.Basis ι ℂ A) (y : A) : ∑ i ∈ (e.repr y).support, e.repr y i • e i = y :=
  e.linearCombination_repr y

private theorem AuxNs5205.mul (hm : ∀ i j, AuxNs5205 e K (e i * e j)) {y z : A} (hy : AuxNs5205 e K y)
    (hz : AuxNs5205 e K z) : AuxNs5205 e K (y * z) := by
  rw [← sum_eq_lem_495 e y, ← sum_eq_lem_495 e z, Finset.sum_mul_sum]
  refine AuxNs5205.aux_sym_39 fun i _ => AuxNs5205.aux_sym_39 fun j _ => ?_
  rw [smul_mul_smul_comm]
  exact AuxNs5205.smul (K.mul_mem (hy i) (hz j)) (hm i j)

private theorem aux_lem_5350 : AuxNs633 e K ⊤ := fun y _ => by
  rw [← sum_eq_lem_495 e y]
  exact Submodule.sum_mem _ fun i _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨Submodule.mem_top, AuxNs5205.aux_decl_210 i⟩)

private theorem ring_hom_of_alg_hom_complex_lem (h₁ : AuxNs5205 e K 1) (x : A →ₐ[ℂ] ℂ) (hx : ∀ i, x (e i) ∈ K) :
    AuxNs633 e K (RingHom.ker x) := fun y hy => by
  have h : y = ∑ i ∈ (e.repr y).support, e.repr y i • (e i - x (e i) • (1 : A)) := by
    have h0 : ∑ i ∈ (e.repr y).support, e.repr y i * x (e i) = 0 := by
      have := (RingHom.mem_ker).1 hy
      rw [← sum_eq_lem_495 e y, map_sum] at this
      simpa only [map_smul, smul_eq_mul] using this
    simp only [smul_sub, smul_smul, Finset.sum_sub_distrib]
    rw [← Finset.sum_smul, h0, zero_smul, sub_zero, sum_eq_lem_495]
  rw [h]
  refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨?_, ?_⟩)
  · simp [RingHom.mem_ker]
  · exact (AuxNs5205.aux_decl_210 i).aux_sym_60 (AuxNs5205.smul (hx i) h₁)

private theorem AuxNs633.mul (hm : ∀ i j, AuxNs5205 e K (e i * e j)) {I J : Ideal A}
    (hI : AuxNs633 e K I) (aux_sym_5952 : AuxNs633 e K J) : AuxNs633 e K (I * J) := fun y hy => by
  refine Submodule.mul_induction_on hy (fun a ha b hb => ?_) fun _ _ => Submodule.add_mem _
  have h := Submodule.mul_mem_mul (hI a ha) (aux_sym_5952 b hb)
  rw [Submodule.span_mul_span] at h
  refine Submodule.span_mono ?_ h
  rintro _ ⟨u, hu, v, aux_sym_6589, rfl⟩
  exact ⟨Ideal.mul_mem_mul hu.1 aux_sym_6589.1, hu.2.mul hm aux_sym_6589.2⟩

private theorem AuxNs633.pow (hm : ∀ i j, AuxNs5205 e K (e i * e j)) {I : Ideal A}
    (hI : AuxNs633 e K I) (n : ℕ) : AuxNs633 e K (I ^ n) := by
  induction n with
  | zero => rw [pow_zero, Ideal.one_eq_top]; exact aux_lem_5350
  | succ n ih => rw [pow_succ]; exact ih.mul hm hI

theorem ring_hom_of_alg_hom_complex_lem_3 (h₁ : AuxNs5205 e K 1) (hm : ∀ i j, AuxNs5205 e K (e i * e j))
    (x x' : A →ₐ[ℂ] ℂ) (hx : ∀ i, x (e i) ∈ K) (hx' : ∀ i, x' (e i) ∈ K) (m n : ℕ) :
    AuxNs633 e K (RingHom.ker x ^ m * RingHom.ker x' ^ n) :=
  ((ring_hom_of_alg_hom_complex_lem h₁ x hx).pow hm m).mul hm ((ring_hom_of_alg_hom_complex_lem h₁ x' hx').pow hm n)

def auxDef_8697 (I : Ideal A) : Subalgebra ℂ A := (⊥ : Subalgebra ℂ (A ⧸ I)).comap (Ideal.Quotient.mkₐ ℂ I)

theorem alg_hom_complex_iff_of_ideal_lem {I : Ideal A} {y : A} : y ∈ auxDef_8697 I ↔ ∃ β : ℂ, y - algebraMap ℂ A β ∈ I := by
  rw [auxDef_8697, Subalgebra.mem_comap, Algebra.mem_bot]
  refine exists_congr fun β => ?_
  rw [← Ideal.Quotient.eq, eq_comm]
  rfl

theorem submodule_subalgebra_eq_of_ideal_lem (h₁ : AuxNs5205 e K 1) {I : Ideal A} (hI : AuxNs633 e K I) :
    Submodule.span ℂ {w | w ∈ auxDef_8697 I ∧ AuxNs5205 e K w} = Subalgebra.toSubmodule (auxDef_8697 I) := by
  refine le_antisymm (Submodule.span_le.2 fun w hw => hw.1) fun y hy => ?_
  obtain ⟨β, hβ⟩ := alg_hom_complex_iff_of_ideal_lem.1 hy
  rw [← sub_add_cancel y (algebraMap ℂ A β)]
  refine Submodule.add_mem _ (Submodule.span_mono (fun w hw => ?_) (hI _ hβ)) ?_
  · exact ⟨alg_hom_complex_iff_of_ideal_lem.2 ⟨0, by simpa using hw.1⟩, hw.2⟩
  · rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(auxDef_8697 I).one_mem, h₁⟩)

theorem subalgebra_complex_eq_of_ideal_lem {I : Ideal A} {δ : ℕ} (hI : Module.rank ℂ (A ⧸ I) = (δ + 1 : ℕ)) :
    Module.rank ℂ (A ⧸ Subalgebra.toSubmodule (auxDef_8697 I)) = δ := by
  have : Nontrivial (A ⧸ I) := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    rw [rank_subsingleton'] at hI
    exact absurd hI.symm (by exact_mod_cast δ.succ_ne_zero)
  let N : Submodule ℂ (A ⧸ I) := Subalgebra.toSubmodule ⊥
  let f : A →ₗ[ℂ] (A ⧸ I) ⧸ N := N.mkQ ∘ₗ (Ideal.Quotient.mkₐ ℂ I).toLinearMap
  have hf : Function.Surjective f := N.mkQ_surjective.comp (Ideal.Quotient.mkₐ_surjective ℂ I)
  have aux_sym_5181 : Subalgebra.toSubmodule (auxDef_8697 I) = LinearMap.ker f := by
    rw [LinearMap.ker_comp, Submodule.ker_mkQ]
    rfl
  have hN := N.rank_quotient_add_rank
  rw [hI, Subalgebra.rank_toSubmodule, Subalgebra.rank_bot, Nat.cast_add_one] at hN
  rw [aux_sym_5181, (f.quotKerEquivOfSurjective hf).rank_eq]
  exact Cardinal.add_one_inj.1 hN

end aux_sym_5167.aux_sym_7962.AuxNs5282
