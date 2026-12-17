module
public import Mathlib

@[expose] public section

noncomputable section

open Polynomial
open scoped Polynomial.Bivariate

namespace aux_sym_5167.aux_sym_3096

variable {R S : Type} [CommRing R] [CommRing S]

def AuxNs5820 (n : ℕ) (q : R[X]) : Prop := q.coeff n = 1 ∧ q.natDegree ≤ n

def AuxNs6744 (n : ℕ) (l q : R[X]) : Prop := (l * q).coeff n = 1

def AuxNs2235 {Ω : Type*} {S : Ω → Type} [∀ o, CommRing (S o)] (f : ∀ o, R →+* S o) : Prop :=
  ∀ r, (∀ o, f o r = 0) → r = 0

def coeffDef_19 (q : R[X]) : Set R := Set.range q.coeff

def polyCoeffDef_23 (q : R[X][Y]) : Set R := Set.range fun aux_sym_9412 : ℕ × ℕ => (q.coeff aux_sym_9412.2).coeff aux_sym_9412.1

theorem AuxNs5820.aux_decl_332 {n : ℕ} {q : R[X]} (h : AuxNs5820 n q) : q.Monic := by
  exact monic_of_natDegree_le_of_coeff_eq_one n h.2 h.1

theorem AuxNs5820.poly_eq_lem_2 [Nontrivial R] {n : ℕ} {q : R[X]} (h : AuxNs5820 n q) : q.natDegree = n := by
  exact natDegree_eq_of_le_of_coeff_ne_zero h.2 (by rw [h.1]; exact one_ne_zero)

theorem of_poly_lem_180 {n : ℕ} {q : R[X]} (h : q.Monic) (hn : q.natDegree = n) : AuxNs5820 n q := by
  subst hn
  exact ⟨h.coeff_natDegree, le_rfl⟩

theorem AuxNs5820.map {n : ℕ} {q : R[X]} (h : AuxNs5820 n q) (f : R →+* S) : AuxNs5820 n (q.map f) := by
  exact ⟨by rw [coeff_map, h.1, map_one], natDegree_map_le.trans h.2⟩

theorem AuxNs6744.map {n : ℕ} {l q : R[X]} (h : AuxNs6744 n l q) (f : R →+* S) :
    AuxNs6744 n (l.map f) (q.map f) := by
  unfold AuxNs6744 at h ⊢
  rw [← Polynomial.map_mul, coeff_map, h, map_one]

theorem AuxNs6744.aux_sym_356 [Nontrivial R] {n : ℕ} {l q : R[X]} (h : AuxNs6744 n l q) : q ≠ 0 := by
  rintro rfl
  unfold AuxNs6744 at h
  rw [mul_zero, coeff_zero] at h
  exact zero_ne_one h

theorem of_poly_lem_269 (q : R[X]) : (coeffDef_19 q).Finite := by
  refine (((Set.finite_Iic q.natDegree).image q.coeff).insert 0).subset ?_
  rintro _ ⟨i, rfl⟩
  by_cases hi : i ≤ q.natDegree
  · exact Set.mem_insert_of_mem _ ⟨i, hi, rfl⟩
  · exact Set.mem_insert_iff.2 (Or.inl (coeff_eq_zero_of_natDegree_lt (not_le.1 hi)))

theorem of_poly_lem_76 (q : R[X][Y]) : (polyCoeffDef_23 q).Finite := by
  refine ((Set.finite_Iic q.natDegree).biUnion fun j _ => of_poly_lem_269 (q.coeff j)).subset ?_
  rintro _ ⟨⟨i, j⟩, rfl⟩
  by_cases hj : j ≤ q.natDegree
  · exact Set.mem_biUnion (x := j) hj ⟨i, rfl⟩
  · refine Set.mem_biUnion (x := 0) (Nat.zero_le _) ⟨(q.coeff 0).natDegree + 1, ?_⟩
    simp only
    rw [coeff_eq_zero_of_natDegree_lt (not_le.1 hj), coeff_zero,
      coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_self _)]

theorem eq_of_poly_ring_hom_lem_61 (q : R[X]) (f : R →+* S) : coeffDef_19 (q.map f) = f '' coeffDef_19 q := by
  ext x
  simp [coeffDef_19, coeff_map]

theorem eq_of_poly_ring_hom_lem_2 (q : R[X][Y]) (f : R →+* S) : polyCoeffDef_23 (q.map (mapRingHom f)) = f '' polyCoeffDef_23 q := by
  ext x
  simp [polyCoeffDef_23, coeff_map]

theorem aux_eq_lem_14136 {A : Subring R} {q : R[X]} (h : coeffDef_19 q ⊆ A) :
    ∃ q' : A[X], q'.map A.subtype = q := by
  have hl : q ∈ lifts A.subtype :=
    (lifts_iff_coeff_lifts q).2 fun n => ⟨⟨q.coeff n, h ⟨n, rfl⟩⟩, rfl⟩
  exact (lifts_iff_set_range q).1 hl

theorem poly_eq_of_subring_lem {A : Subring R} {q : R[X][Y]} (h : polyCoeffDef_23 q ⊆ A) :
    ∃ q' : A[X][Y], q'.map (mapRingHom A.subtype) = q := by
  have hl : q ∈ lifts (mapRingHom A.subtype) := by
    refine (lifts_iff_coeff_lifts q).2 fun j => ?_
    obtain ⟨p, hp⟩ := aux_eq_lem_14136 (A := A) (q := q.coeff j) (by
      rintro _ ⟨i, rfl⟩
      exact h ⟨(i, j), rfl⟩)
    exact ⟨p, hp⟩
  exact (lifts_iff_set_range q).1 hl

theorem aux_lem_13280 {s : Set R} (hs : s.Finite) : Algebra.FiniteType ℤ (Subring.closure s) := by
  have hfg : (Algebra.adjoin ℤ s).FG := Subalgebra.fg_def.2 ⟨s, hs, rfl⟩
  exact ((Subalgebra.fg_iff_finiteType _).1 hfg).equiv (Subring.closureEquivAdjoinInt s).symm

namespace AuxNs2235

variable {Ω : Type*} {T : Ω → Type} [∀ o, CommRing (T o)] {f : ∀ o, R →+* T o} (hf : AuxNs2235 f)
include hf

theorem eq {a b : R} (h : ∀ o, f o a = f o b) : a = b := by
  exact sub_eq_zero.1 (hf _ fun o => by rw [map_sub, h o, sub_self])

theorem polynomial : AuxNs2235 fun o => mapRingHom (f o) := by
  intro p hp
  ext n
  rw [coeff_zero]
  refine hf _ fun o => ?_
  have := congrArg (fun r : (T o)[X] => r.coeff n) (hp o)
  simpa [coeff_map] using this

theorem of_subring_lem_16 (A : Subring R) : AuxNs2235 fun o => (f o).comp A.subtype := by
  intro a ha
  exact Subtype.ext (hf _ ha)

theorem poly_le_lem_3 {n : ℕ} {q : R[X]} (h : ∀ o, (q.map (f o)).natDegree ≤ n) : q.natDegree ≤ n := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro N hN
  refine hf _ fun o => ?_
  rw [← coeff_map]
  exact natDegree_le_iff_coeff_eq_zero.1 (h o) N hN

theorem of_poly_lem_288 {n : ℕ} {q : R[X]} (h : ∀ o, AuxNs5820 n (q.map (f o))) : AuxNs5820 n q := by
  refine ⟨hf.eq fun o => ?_, hf.poly_le_lem_3 fun o => (h o).2⟩
  rw [map_one, ← coeff_map]
  exact (h o).1

theorem of_poly_lem_214 {n : ℕ} {l q : R[X]} (h : ∀ o, AuxNs6744 n (l.map (f o)) (q.map (f o))) :
    AuxNs6744 n l q := by
  unfold AuxNs6744 at h ⊢
  refine hf.eq fun o => ?_
  rw [map_one, ← coeff_map, Polynomial.map_mul]
  exact h o

theorem aux_sym_148 {G E : R[X]} (hG : G.Monic) (h : ∀ o, G.map (f o) ∣ E.map (f o)) : G ∣ E := by
  rw [← modByMonic_eq_zero_iff_dvd hG]
  refine hf.polynomial _ fun o => ?_
  rw [coe_mapRingHom, map_modByMonic _ hG]
  exact (modByMonic_eq_zero_iff_dvd (hG.map _)).2 (h o)

end AuxNs2235

end aux_sym_5167.aux_sym_3096
