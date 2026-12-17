module
public import Proofs.WittVector.WittNumberFieldMvpoly27

@[expose] public section

open scoped BigOperators
noncomputable section
namespace aux_sym_5167
namespace WittMvpolyNs21
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial

section gen
variable {p : ℕ} [Fact p.Prime] {K : Type} [CommRing K] {σ : Type} {dep : σ → ℕ}

theorem aux_mem_lem_404 (ω : σ → ℝ) : (1 : AuxStruct4 K dep) ∈ submoduleDef_85 p dep K ω 0 := by
  have h := aux_mem_lem_1686 (zero_mem (submoduleDef_85 p dep K ω 0)) 0
  simpa using h

theorem sum_prod_mem_of_finset_lem_20 {ω : σ → ℝ} {α : Type} (s : Finset α) (g : α → AuxStruct4 K dep) (e : α → ℝ)
    (h : ∀ i ∈ s, g i ∈ submoduleDef_85 p dep K ω (e i)) : ∏ i ∈ s, g i ∈ submoduleDef_85 p dep K ω (∑ i ∈ s, e i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using aux_mem_lem_404 (p := p) (K := K) (dep := dep) ω
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact aux_mem_lem_745 (h i (Finset.mem_insert_self _ _)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem aux_mem_lem_440 (ω : σ → ℝ) (v : aux_sym_384 dep) : (X v : AuxStruct4 K dep) ∈ submoduleDef_85 p dep K ω (ω v.1.1 * aux_sym_3308 p v) := by
  rw [aux_iff_lem_956]
  intro a ha
  have ha' : a ∈ (monomial (Finsupp.single v 1) (1 : K)).support := ha
  rw [Finset.mem_singleton.1 (support_monomial_subset ha'), aux_sym_377, Finsupp.weight_single, one_smul]

theorem aux_mem_lem_1244 (ω : σ → ℝ) (x : K) : (C x : AuxStruct4 K dep) ∈ submoduleDef_85 p dep K ω 0 := by
  rw [aux_iff_lem_956]
  intro a ha
  rw [C_apply] at ha
  rw [Finset.mem_singleton.1 (support_monomial_subset ha), aux_sym_377, map_zero]

variable (p K dep) in
def auxDef_11805 (ω : σ → ℝ) (c : ℝ) : aux_sym_6310.aux_sym_6440 (AuxStruct4 K dep) where
  F γ := (submoduleDef_85 p dep K ω (c * γ)).toAddSubgroup
  one := by
    rw [Submodule.mem_toAddSubgroup]
    simpa using aux_mem_lem_404 (p := p) (K := K) (dep := dep) ω
  mul := by
    intro x y a b ha hb
    rw [Submodule.mem_toAddSubgroup] at ha hb ⊢
    have h := aux_mem_lem_745 ha hb
    rw [Int.cast_add, mul_add]
    exact h

theorem aux_iff_lem_730 {ω : σ → ℝ} {c : ℝ} {γ : ℤ} {x : AuxStruct4 K dep} :
    x ∈ (auxDef_11805 p K dep ω c).F γ ↔ x ∈ submoduleDef_85 p dep K ω (c * γ) := Iff.rfl
end gen

section lin
variable {p : ℕ} [Fact p.Prime] {K : Type} [CommRing K] {ι : Type} {d n : ℕ}

abbrev primeDef_150 (p : ℕ) [Fact p.Prime] (K : Type) [CommRing K] (ι : Type) (d n : ℕ) (ω : ι → ℝ) (l : ι) :
    aux_sym_6310.aux_sym_6440 (AuxStruct4 K (fun _ : ι × Fin d => n)) :=
  auxDef_11805 p K (fun _ : ι × Fin d => n) (fun q => ω q.1) (ω l * ((p : ℝ) / (p : ℝ) ^ n))

omit [Fact p.Prime] in
theorem aux_lem_15331 (ω : ι → ℝ) (l : ι) (j : ℕ) :
    ω l * ((p : ℝ) / (p : ℝ) ^ n) * (((1 * (p : ℤ) ^ j : ℤ)) : ℝ) = ω l * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) := by
  push_cast
  rw [pow_succ]
  ring

theorem aux_lem_25494 (ω : ι → ℝ) (l : ι) (a : Fin d) (m : ℕ) :
    aux_sym_6310.aux_sym_3264 (primeDef_150 p K ι d n ω l) 1 m (aux_sym_3790 p (fun _ : ι × Fin d => n) K (l, a)) := by
  intro j _
  rw [aux_iff_lem_730]
  simp only [aux_sym_3790, WittVector.coeff_mk]
  split_ifs with h
  · have hx := aux_mem_lem_440 (p := p) (K := K) (dep := fun _ : ι × Fin d => n) (fun q : ι × Fin d => ω q.1) (⟨((l, a), j), h⟩ : aux_sym_384 (fun _ : ι × Fin d => n))
    rw [aux_lem_15331]
    exact hx
  · exact zero_mem _

theorem witt_ring_hom_lem_28 (ω : ι → ℝ) (l : ι) (m : ℕ) (c : WittVector p K) :
    aux_sym_6310.aux_sym_3264 (primeDef_150 p K ι d n ω l) 0 m (WittVector.map (C : K →+* AuxStruct4 K (fun _ : ι × Fin d => n)) c) := by
  intro j _
  rw [aux_iff_lem_730, WittVector.map_coeff]
  simpa using aux_mem_lem_1244 (p := p) (dep := fun _ : ι × Fin d => n) (fun q : ι × Fin d => ω q.1) (c.coeff j)

theorem witt_ring_hom_lem_29 (ω : ι → ℝ) (l : ι) (m : ℕ) (c : Fin d → WittVector p K) :
    aux_sym_6310.aux_sym_3264 (primeDef_150 p K ι d n ω l) 1 m
      (∑ a : Fin d, WittVector.map (C : K →+* AuxStruct4 K (fun _ : ι × Fin d => n)) (c a) *
        aux_sym_3790 p (fun _ : ι × Fin d => n) K (l, a)) :=
  aux_sym_6310.aux_sym_3264.aux_sym_39 fun a _ => ((witt_ring_hom_lem_28 ω l m (c a)).mul (aux_lem_25494 ω l a m)).aux_lem_439 (zero_add 1)

theorem witt_ring_hom_mem_lem_3 (ω : ι → ℝ) (c : Fin d → Fin d → WittVector p K) (v : aux_sym_384 (fun _ : ι × Fin d => n)) :
    (∑ a : Fin d, WittVector.map (C : K →+* AuxStruct4 K (fun _ : ι × Fin d => n)) (c v.1.1.2 a) *
        aux_sym_3790 p (fun _ : ι × Fin d => n) K (v.1.1.1, a)).coeff v.1.2 ∈
      submoduleDef_85 p (fun _ : ι × Fin d => n) K (fun q => ω q.1) ((fun q : ι × Fin d => ω q.1) v.1.1 * aux_sym_3308 p v) := by
  have h := witt_ring_hom_lem_29 (n := n) ω v.1.1.1 v.1.2 (c v.1.1.2) v.1.2 le_rfl
  rw [aux_iff_lem_730, aux_lem_15331] at h
  exact h
end lin
end WittMvpolyNs21

open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial WittMvpolyNs21 in
theorem aux_lem_23401 : wittPrimeDef_3 := by
  intro p _ K _ ι d n c ω a
  simp only [wittRingHomAlgHomDef_4, ev, aeval_monomial, map_one, one_mul, Finsupp.prod]
  have e : aux_sym_377 p (fun q : ι × Fin d => ω q.1) a =
      ∑ v ∈ a.support, (a v : ℝ) * ((fun q : ι × Fin d => ω q.1) v.1.1 * aux_sym_3308 p v) := by
    simp only [aux_sym_377, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul]
  rw [e]
  exact sum_prod_mem_of_finset_lem_20 _ _ _ fun v _ => aux_mem_lem_1686 (witt_ring_hom_mem_lem_3 ω c v) (a v)

end aux_sym_5167
