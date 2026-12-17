import Proofs.WittVector.WittMvpolyRingHomLt4
import Proofs.WittVector.WittMvpolyMatrix90
import Proofs.WittVector.WittMvpolyMatrixEq27
import Proofs.WittVector.WittMvpolyAlgHomLt2
import Proofs.WittVector.WittMvpolySubmodule114

noncomputable section
namespace aux_sym_5167.AuxNs1036
open MvPolynomial aux_sym_4249.AuxNs4096.aux_sym_9450 aux_sym_5167.V aux_sym_5167.V.AuxNs391
open aux_sym_5167.aux_sym_10678.AuxNs243 (AuxNs536)

namespace AuxNs1246

section auxDef_515
variable {p : ℕ} [Fact p.Prime] {m : ℕ} {R ι κ : Type} [CommRing R]

private abbrev auxDef_6942 (R ι κ : Type) [CommRing R] (m : ℕ) : Type :=
  AuxStruct4 (AuxStruct4 (LaurentPolynomial R) fun _ : ι => m + 1) fun _ : κ => m + 1

variable (p m) in
private def auxDef_3140 (R ι : Type) [CommRing R] :
    AuxStruct4 R (fun _ : ι => m + 1) →+* AuxStruct4 (LaurentPolynomial R) fun _ : ι => m + 1 :=
  (auxDef_13730 fun v : aux_sym_384 (fun _ : ι => m + 1) => LaurentPolynomial.T (-1) ^ p ^ v.1.2).comp
    (MvPolynomial.map LaurentPolynomial.C)

variable (p m) in
private def mvpolyRingHomDef_6 [DecidableEq κ] (k : κ) :
    AuxStruct4 (AuxStruct4 R fun _ : ι => m + 1) (fun _ : κ => m + 1) →+* auxDef_6942 R ι κ m :=
  (auxDef_13730 fun v : aux_sym_384 (fun _ : κ => m + 1) =>
    C (LaurentPolynomial.T 1) ^ (if v.1.1 = k then p ^ v.1.2 else 0)).comp
    (MvPolynomial.map (auxDef_3140 p m R ι))

omit [Fact p.Prime] in
private theorem aux_eq_lem_11482 (r : R) :
    auxDef_3140 p m R ι (C r) = C (LaurentPolynomial.C r) := by
  rw [auxDef_3140, RingHom.comp_apply, map_C, auxDef_13730, eval₂Hom_C]

omit [Fact p.Prime] in
private theorem aux_eq_lem_14981 (v : aux_sym_384 fun _ : ι => m + 1) :
    auxDef_3140 p m R ι (X v) = C (LaurentPolynomial.T (-1) ^ p ^ v.1.2) * X v := by
  rw [auxDef_3140, RingHom.comp_apply, map_X, auxDef_13730, eval₂Hom_X']

omit [Fact p.Prime] in
private theorem aux_lem_8090 [DecidableEq κ] (k : κ) (s : AuxStruct4 R fun _ : ι => m + 1) :
    mvpolyRingHomDef_6 p m k (C s : AuxStruct4 (AuxStruct4 R fun _ : ι => m + 1) fun _ : κ => m + 1) =
      C (auxDef_3140 p m R ι s) := by
  rw [mvpolyRingHomDef_6, RingHom.comp_apply, map_C, auxDef_13730, eval₂Hom_C]

omit [Fact p.Prime] in
private theorem aux_eq_lem_2890 [DecidableEq κ] (k : κ) (v : aux_sym_384 fun _ : κ => m + 1) :
    mvpolyRingHomDef_6 p m k (X v : AuxStruct4 (AuxStruct4 R fun _ : ι => m + 1) fun _ : κ => m + 1) =
      C (C (LaurentPolynomial.T 1) ^ (if v.1.1 = k then p ^ v.1.2 else 0)) * X v := by
  rw [mvpolyRingHomDef_6, RingHom.comp_apply, map_X, auxDef_13730, eval₂Hom_X']

omit [Fact p.Prime] in
private theorem coeff_finsupp_eq_lem_2 [DecidableEq κ] (k : κ)
    (g : AuxStruct4 (AuxStruct4 R fun _ : ι => m + 1) fun _ : κ => m + 1) (I : aux_sym_87 fun _ : κ => m + 1)
    (c : aux_sym_87 fun _ : ι => m + 1) :
    ((mvpolyRingHomDef_6 p m k g).coeff I).coeff c = LaurentPolynomial.C ((g.coeff I).coeff c) *
      LaurentPolynomial.T ((aux_sym_8248 p I k : ℤ) -
        (Finsupp.weight (fun v : aux_sym_384 (fun _ : ι => m + 1) => p ^ v.1.2) c : ℕ)) := by
  rw [mvpolyRingHomDef_6, RingHom.comp_apply, coeff_eq_of_mvpoly_lem_68, coeff_map,
    finsupp_prod_eq_lem_5 I (fun v => if v.1.1 = k then p ^ v.1.2 else 0), ← map_pow, coeff_C_mul,
    auxDef_3140, RingHom.comp_apply, coeff_eq_of_mvpoly_lem_68, coeff_map,
    finsupp_prod_eq_lem_5 c (fun v => p ^ v.1.2), LaurentPolynomial.T_pow, LaurentPolynomial.T_pow,
    sub_eq_add_neg, LaurentPolynomial.T_add]
  simp only [aux_sym_8248, mul_one, mul_neg]
  ring

end auxDef_515

section Bounded
variable {R ι κ : Type} [CommRing R] {m : ℕ}

variable (R ι κ m) in
private def aux_decl_408 (D : ℤ) : AddSubgroup (auxDef_6942 R ι κ m) :=
  mvpolyCoeffDef (mvpolyCoeffDef (aux_sym_2817 R D))

private theorem aux_lem_8754 {D E : ℤ} {g h : auxDef_6942 R ι κ m} (hg : g ∈ aux_decl_408 R ι κ m D)
    (hh : h ∈ aux_decl_408 R ι κ m E) : g * h ∈ aux_decl_408 R ι κ m (D + E) :=
  of_mvpoly_lem (fun _ hx _ hy => of_mvpoly_lem (fun _ ha _ hb => aux_mem_lem_2478 ha hb) hx hy) hg hh

private theorem aux_sym_6714 {D E : ℤ} (h : D ≤ E) : aux_decl_408 R ι κ m D ≤ aux_decl_408 R ι κ m E :=
  mvpoly_le_lem_158 (mvpoly_le_lem_158 (aux_le_lem_1686 h))

private theorem aux_mem_lem_678 : (1 : LaurentPolynomial R) ∈ aux_sym_2817 R 0 := by
  simpa using aux_mem_lem_2010 (1 : R)

private theorem aux_mem_lem_1076 {b : LaurentPolynomial R} {D : ℤ} (hb : b ∈ aux_sym_2817 R D) :
    (C (C b) : auxDef_6942 R ι κ m) ∈ aux_decl_408 R ι κ m D :=
  mvpoly_mem_lem (mvpoly_mem_lem hb)

private theorem aux_mem_lem_1278 (v : aux_sym_384 fun _ : κ => m + 1) :
    (X v : auxDef_6942 R ι κ m) ∈ aux_decl_408 R ι κ m 0 :=
  mvpoly_mem_lem_9 (by simpa using mvpoly_mem_lem (σ := aux_sym_384 fun _ : ι => m + 1) aux_mem_lem_678) v

private theorem aux_mem_lem_983 (v : aux_sym_384 fun _ : ι => m + 1) :
    (C (X v) : auxDef_6942 R ι κ m) ∈ aux_decl_408 R ι κ m 0 :=
  mvpoly_mem_lem (mvpoly_mem_lem_9 aux_mem_lem_678 v)

private theorem aux_mem_lem_665 {D : ℤ} {g : auxDef_6942 R ι κ m} (hg : g ∈ aux_decl_408 R ι κ m D)
    (e : ℕ) : g ^ e ∈ aux_decl_408 R ι κ m (e * D) := by
  induction e with
  | zero => simpa using aux_mem_lem_1076 (R := R) (ι := ι) (κ := κ) (m := m) aux_mem_lem_678
  | succ e ih =>
    rw [pow_succ]
    have := aux_lem_8754 ih hg
    rwa [show ((e : ℤ) * D + D) = ((e + 1 : ℕ) : ℤ) * D by push_cast; ring] at this

private theorem sum_prod_mem_of_finset_lem_23 {α : Type} (s : Finset α) (f : α → auxDef_6942 R ι κ m)
    (d : α → ℤ) (h : ∀ i ∈ s, f i ∈ aux_decl_408 R ι κ m (d i)) :
    ∏ i ∈ s, f i ∈ aux_decl_408 R ι κ m (∑ i ∈ s, d i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using aux_mem_lem_1076 (R := R) (ι := ι) (κ := κ) (m := m) aux_mem_lem_678
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact aux_lem_8754 (h i (by simp)) (ih fun j hj => h j (by simp [hj]))

variable (R ι κ m) in
private def subringDef_5 : Subring (auxDef_6942 R ι κ m) where
  carrier := aux_decl_408 R ι κ m 0
  mul_mem' hg hh := by simpa using aux_lem_8754 hg hh
  one_mem' := by simpa using aux_mem_lem_1076 (R := R) (ι := ι) (κ := κ) (m := m) aux_mem_lem_678
  add_mem' := (aux_decl_408 R ι κ m 0).add_mem
  zero_mem' := (aux_decl_408 R ι κ m 0).zero_mem
  neg_mem' := (aux_decl_408 R ι κ m 0).neg_mem

end Bounded

section Points
variable {p : ℕ} [Fact p.Prime] {m : ℕ} {R ι κ : Type} [CommRing R] [Fintype κ] [DecidableEq κ]

variable (m) in
private def auxDef_734 (R ι κ : Type) [CommRing R] : R →+* auxDef_6942 R ι κ m :=
  C.comp (C.comp LaurentPolynomial.C)

variable (p m) in
private def auxDef_3100 (R ι κ : Type) [CommRing R] : aux_sym_3628 p κ (auxDef_6942 R ι κ m) :=
  aux_sym_3790 p (fun _ : κ => m + 1) (AuxStruct4 (LaurentPolynomial R) fun _ : ι => m + 1)

variable (p m) in
private def aux_sym_4097 (R ι κ : Type) [CommRing R] : aux_sym_3628 p ι (auxDef_6942 R ι κ m) :=
  aux_sym_3628.map C (aux_sym_3790 p (fun _ : ι => m + 1) (LaurentPolynomial R))

variable (p m) in
private def wittDef_22 (R ι : Type) [CommRing R] (k : κ) : WittVector p (auxDef_6942 R ι κ m) :=
  WittVector.teichmuller p (C (C (LaurentPolynomial.T 1)) : auxDef_6942 R ι κ m) *
    auxDef_3100 p m R ι κ k

variable (p m) in
private def auxDef_2615 (x : aux_sym_3628 p ι R) (ν : Matrix ι κ (WittVector p R)) (k : κ) :
    aux_sym_3628 p ι (auxDef_6942 R ι κ m) := fun l =>
  WittVector.map (auxDef_734 m R ι κ) (x l) + aux_sym_4097 p m R ι κ l * auxDef_3100 p m R ι κ k +
    ∑ k' ∈ Finset.univ.erase k, WittVector.map (auxDef_734 m R ι κ) (ν l k') *
      auxDef_3100 p m R ι κ k'

omit [Fact p.Prime] [Fintype κ] in
private theorem aux_eq_lem_2686 (k : κ) :
    (mvpolyRingHomDef_6 p m k).comp (C.comp C) = auxDef_734 m R ι κ := by
  refine RingHom.ext fun r => ?_
  simp [aux_lem_8090, aux_eq_lem_11482, auxDef_734]

omit [Fintype κ] in
private theorem witt_eq_lem_29 [CharP (auxDef_6942 R ι κ m) p] (k k' : κ) :
    WittVector.map (mvpolyRingHomDef_6 p m k) (aux_sym_3790 p (fun _ : κ => m + 1) (AuxStruct4 R fun _ : ι => m + 1) k') =
      if k' = k then wittDef_22 p m R ι k else auxDef_3100 p m R ι κ k' := by
  refine WittVector.ext fun j => ?_
  rw [WittVector.map_coeff, coeff_lem_88]
  by_cases hk : k' = k
  · subst hk
    simp only [↓reduceIte, wittDef_22, witt_coeff_eq_lem_36, auxDef_3100, coeff_lem_88]
    by_cases hj : j < m + 1
    · simp only [hj, ↓reduceDIte]
      rw [aux_eq_lem_2890]
      simp [map_pow]
    · simp [hj]
  · simp only [hk, ↓reduceIte, auxDef_3100, coeff_lem_88]
    by_cases hj : j < m + 1
    · simp only [hj, ↓reduceDIte]
      rw [aux_eq_lem_2890]
      simp [hk]
    · simp [hj]

omit [Fintype κ] in
private theorem witt_lem_46 [CharP (auxDef_6942 R ι κ m) p] (k : κ) (l : ι) :
    WittVector.map ((mvpolyRingHomDef_6 p m k).comp C) (aux_sym_3790 p (fun _ : ι => m + 1) R l) =
      WittVector.teichmuller p (C (C (LaurentPolynomial.T (-1))) : auxDef_6942 R ι κ m) *
        aux_sym_4097 p m R ι κ l := by
  refine WittVector.ext fun j => ?_
  rw [WittVector.map_coeff, witt_coeff_eq_lem_36, aux_sym_4097, aux_sym_3628.map, WittVector.map_coeff,
    coeff_lem_88, coeff_lem_88]
  split_ifs with hj
  · rw [RingHom.comp_apply, aux_lem_8090, aux_eq_lem_14981, map_mul, map_pow, map_pow]
    rfl
  · simp

end Points

section Expansion
variable {p : ℕ} [Fact p.Prime] {m : ℕ} {K R ι κ : Type} [Field K] [CommRing R] [Algebra K R]
  [Fintype κ] [DecidableEq κ]

omit [Fact p.Prime] [Fintype κ] in
private theorem alg_hom_lem_104 (k : κ) (r : K) :
    mvpolyRingHomDef_6 p m k (algebraMap K (AuxStruct4 (AuxStruct4 R fun _ : ι => m + 1) fun _ : κ => m + 1) r) =
      algebraMap K (auxDef_6942 R ι κ m) r := by
  simp [aux_lem_8090, aux_eq_lem_11482,
    LaurentPolynomial.algebraMap_apply]

private theorem witt_of_matrix_lem [CharP (auxDef_6942 R ι κ m) p] (Q : AuxNs536 K (m + 1) ι)
    (x : aux_sym_3628 p ι R) (ν : Matrix ι κ (WittVector p R)) (a : ι → ℕ) (k : κ) :
    mvpolyRingHomDef_6 p m k (aux_sym_6637 p m (aux_sym_3628.map C x) (wittMatrixDef_3 p m a k ν) Q) =
      ev K _ (fun l => auxDef_2615 p m x ν k l + (a l : WittVector p _) * wittDef_22 p m R ι k)
        Q := by
  rw [aux_sym_6637, aux_eq_lem_16167 _ (alg_hom_lem_104 k)]
  refine congrArg (fun z => ev K _ z Q) (funext fun l => ?_)
  have hBA : WittVector.teichmuller p (C (C (LaurentPolynomial.T (-1))) : auxDef_6942 R ι κ m) *
      WittVector.teichmuller p (C (C (LaurentPolynomial.T 1)) : auxDef_6942 R ι κ m) = 1 := by
    rw [← map_mul, ← map_mul, ← map_mul, ← LaurentPolynomial.T_add]
    simp
  have h_step_12352 : ∑ k' ∈ Finset.univ.erase k, WittVector.map (mvpolyRingHomDef_6 p m k)
      (WittVector.map C (wittMatrixDef_3 p m a k ν l k') *
        aux_sym_3790 p (fun _ : κ => m + 1) (AuxStruct4 R fun _ : ι => m + 1) k') =
      ∑ k' ∈ Finset.univ.erase k, WittVector.map (auxDef_734 m R ι κ) (ν l k') *
        auxDef_3100 p m R ι κ k' := by
    refine Finset.sum_congr rfl fun k' hk' => ?_
    have aux_sym_8036 := Finset.ne_of_mem_erase hk'
    simp only [wittMatrixDef_3, aux_sym_8036, ↓reduceIte, map_mul, witt_eq_of_ring_hom_lem_13, aux_eq_lem_2686,
      witt_eq_lem_29]
  have hk : WittVector.map (mvpolyRingHomDef_6 p m k) (WittVector.map C (wittMatrixDef_3 p m a k ν l k) *
      aux_sym_3790 p (fun _ : κ => m + 1) (AuxStruct4 R fun _ : ι => m + 1) k) =
      ((a l : WittVector p _) + WittVector.teichmuller p
        (C (C (LaurentPolynomial.T (-1))) : auxDef_6942 R ι κ m) * aux_sym_4097 p m R ι κ l) *
        wittDef_22 p m R ι k := by
    simp only [wittMatrixDef_3, ↓reduceIte, map_mul, map_add, map_natCast, witt_eq_of_ring_hom_lem_13,
      witt_lem_46, witt_eq_lem_29]
  simp only [aux_sym_3628.map]
  rw [map_add, map_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ k), h_step_12352, hk, witt_eq_of_ring_hom_lem_13,
    witt_eq_of_ring_hom_lem_13, RingHom.comp_assoc, aux_eq_lem_2686, auxDef_2615, wittDef_22]
  linear_combination (aux_sym_4097 p m R ι κ l * auxDef_3100 p m R ι κ k) * hBA

end Expansion

section Universal
variable {p : ℕ} [Fact p.Prime] {m : ℕ} {K R ι κ : Type} [Field K] [CommRing R] [Algebra K R]
  [Fintype κ] [DecidableEq κ]

variable (p m K) in
private def wittMatrixRingHomDef_3 (x : aux_sym_3628 p ι R) (ν : Matrix ι κ (WittVector p R)) (k : κ) :
    AuxStruct4 (AuxStruct4 K fun _ : ι => m + 1) (fun _ : Unit => m + 1) →+* auxDef_6942 R ι κ m :=
  eval₂Hom (aeval fun v : aux_sym_384 (fun _ : ι => m + 1) => (auxDef_2615 p m x ν k v.1.1).coeff v.1.2 :
      AuxStruct4 K (fun _ : ι => m + 1) →ₐ[K] auxDef_6942 R ι κ m).toRingHom
    fun v => (wittDef_22 p m R ι k).coeff v.1.2

omit [Fact p.Prime] [Fintype κ] [DecidableEq κ] in
private theorem alg_hom_eq_lem_307 (r : K) :
    algebraMap K (auxDef_6942 R ι κ m) r = C (C (LaurentPolynomial.C (algebraMap K R r))) := by
  simp [LaurentPolynomial.algebraMap_apply]

private theorem alg_hom_eq_of_witt_matrix_lem (x : aux_sym_3628 p ι R) (ν : Matrix ι κ (WittVector p R)) (k : κ)
    (r : K) : wittMatrixRingHomDef_3 p m K x ν k (algebraMap K _ r) = algebraMap K _ r := by
  simp [wittMatrixRingHomDef_3, MvPolynomial.algebraMap_eq]

private theorem witt_matrix_lem [CharP (auxDef_6942 R ι κ m) p] (Q : AuxNs536 K (m + 1) ι)
    (x : aux_sym_3628 p ι R) (ν : Matrix ι κ (WittVector p R)) (a : ι → ℕ) (k : κ) :
    wittMatrixRingHomDef_3 p m K x ν k (aux_sym_6637 p m (aux_sym_3790 p (fun _ : ι => m + 1) K)
        (Matrix.of fun l (_ : Unit) => (a l : WittVector p _)) Q) =
      ev K _ (fun l => WittVector.init (m + 1) (auxDef_2615 p m x ν k l) +
        (a l : WittVector p _) * wittDef_22 p m R ι k) Q := by
  rw [aux_sym_6637, aux_eq_lem_16167 _ (alg_hom_eq_of_witt_matrix_lem x ν k)]
  refine congrArg (fun z => ev K _ z Q) (funext fun l => ?_)
  have h1 : WittVector.map (wittMatrixRingHomDef_3 p m K x ν k)
      (WittVector.map C (aux_sym_3790 p (fun _ : ι => m + 1) K l)) =
      WittVector.init (m + 1) (auxDef_2615 p m x ν k l) := by
    refine WittVector.ext fun j => ?_
    rw [WittVector.map_coeff, WittVector.map_coeff, coeff_lem_88, witt_coeff_lt_lem_5]
    split_ifs with hj
    · simp [wittMatrixRingHomDef_3]
    · simp
  have h2 : ∀ u : Unit, WittVector.map (wittMatrixRingHomDef_3 p m K x ν k)
      (aux_sym_3790 p (fun _ : Unit => m + 1) (AuxStruct4 K fun _ : ι => m + 1) u) = wittDef_22 p m R ι k := by
    intro u
    refine WittVector.ext fun j => ?_
    rw [WittVector.map_coeff, coeff_lem_88]
    split_ifs with hj
    · simp [wittMatrixRingHomDef_3]
    · rw [wittDef_22, witt_coeff_eq_lem_36, auxDef_3100, coeff_lem_88]
      simp [hj]
  simp only [aux_sym_3628.map, Fintype.sum_unique, Matrix.of_apply, map_add, map_mul, map_natCast, h1, h2]

private theorem witt_mem_of_matrix_lem (x : aux_sym_3628 p ι R) (ν : Matrix ι κ (WittVector p R)) (k : κ) (l : ι) :
    auxDef_2615 p m x ν k l ∈ (WittVector.map (p := p) (subringDef_5 R ι κ m).subtype).range := by
  have hc : ∀ w : WittVector p R, WittVector.map (auxDef_734 m R ι κ) w ∈
      (WittVector.map (p := p) (subringDef_5 R ι κ m).subtype).range := fun w =>
    aux_iff_lem_36.2 fun j => by
      rw [WittVector.map_coeff]
      exact aux_mem_lem_1076 (aux_mem_lem_2010 _)
  have hz : aux_sym_4097 p m R ι κ l ∈
      (WittVector.map (p := p) (subringDef_5 R ι κ m).subtype).range :=
    aux_iff_lem_36.2 fun j => by
      rw [aux_sym_4097, aux_sym_3628.map, WittVector.map_coeff, coeff_lem_88]
      split_ifs
      · exact aux_mem_lem_983 _
      · rw [map_zero]
        exact (subringDef_5 R ι κ m).zero_mem
  have hu : ∀ k', auxDef_3100 p m R ι κ k' ∈
      (WittVector.map (p := p) (subringDef_5 R ι κ m).subtype).range := fun k' =>
    aux_iff_lem_36.2 fun j => by
      rw [auxDef_3100, coeff_lem_88]
      split_ifs
      · exact aux_mem_lem_1278 _
      · exact (subringDef_5 R ι κ m).zero_mem
  exact add_mem (add_mem (hc _) (mul_mem hz (hu k))) (sum_mem fun k' _ => mul_mem (hc _) (hu k'))

omit [Fact p.Prime] [Fintype κ] [DecidableEq κ] in
private theorem aeval_mem_lem_21 (g : aux_sym_384 (fun _ : ι => m + 1) → auxDef_6942 R ι κ m)
    (hg : ∀ v, g v ∈ subringDef_5 R ι κ m) (q : AuxStruct4 K fun _ : ι => m + 1) :
    aeval g q ∈ subringDef_5 R ι κ m := by
  induction q using MvPolynomial.induction_on with
  | C r =>
    rw [aeval_C, alg_hom_eq_lem_307]
    exact aux_mem_lem_1076 (aux_mem_lem_2010 _)
  | add f h hf hh =>
    rw [map_add]
    exact add_mem hf hh
  | mul_X f v hf =>
    rw [map_mul, aeval_X]
    exact mul_mem hf (hg v)

omit [Fintype κ] [DecidableEq κ] in
private theorem coeff_mem_lem_46 [CharP (auxDef_6942 R ι κ m) p] (k : κ) (j : ℕ) :
    (wittDef_22 p m R ι k).coeff j ∈ aux_decl_408 R ι κ m ((p ^ j : ℕ) : ℤ) := by
  rw [wittDef_22, witt_coeff_eq_lem_36]
  have h1 := aux_mem_lem_665 (aux_mem_lem_1076 (ι := ι) (κ := κ) (m := m)
    (aux_mem_lem_169 (R := R) 1)) (p ^ j)
  have h2 : (auxDef_3100 p m R ι κ k).coeff j ∈ aux_decl_408 R ι κ m 0 := by
    rw [auxDef_3100, coeff_lem_88]
    split_ifs
    · exact aux_mem_lem_1278 _
    · exact (aux_decl_408 R ι κ m 0).zero_mem
  simpa using aux_lem_8754 h1 h2

omit [Fact p.Prime] in
private theorem sum_eq_lem_87 (γ : aux_sym_87 fun _ : Unit => m + 1) :
    ((aux_sym_8248 p γ () : ℕ) : ℤ) = ∑ v ∈ γ.support, (γ v : ℤ) * ((p ^ v.1.2 : ℕ) : ℤ) := by
  simp [aux_sym_8248, Finsupp.weight_apply, Finsupp.sum]

private theorem mem_of_witt_matrix_lem_2 [CharP (auxDef_6942 R ι κ m) p] (x : aux_sym_3628 p ι R)
    (ν : Matrix ι κ (WittVector p R)) (k : κ) (D : ℕ)
    (P : AuxStruct4 (AuxStruct4 K fun _ : ι => m + 1) fun _ : Unit => m + 1)
    (hP : ∀ γ ∈ P.support, aux_sym_8248 p γ () ≤ D) : wittMatrixRingHomDef_3 p m K x ν k P ∈ aux_decl_408 R ι κ m D := by
  rw [P.as_sum, map_sum]
  refine AddSubgroup.sum_mem _ fun γ hγ => ?_
  rw [wittMatrixRingHomDef_3, coe_eval₂Hom, eval₂_monomial, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  have h1 := aeval_mem_lem_21 (K := K) _
    (fun v => aux_iff_lem_36.1 (witt_mem_of_matrix_lem x ν k v.1.1) v.1.2) (P.coeff γ)
  have h2 := sum_prod_mem_of_finset_lem_23 γ.support
    (fun v => (wittDef_22 p m R ι k).coeff v.1.2 ^ γ v)
    (fun v => (γ v : ℤ) * ((p ^ v.1.2 : ℕ) : ℤ))
    (fun v _ => aux_mem_lem_665 (coeff_mem_lem_46 k v.1.2) (γ v))
  rw [← sum_eq_lem_87] at h2
  have h3 := aux_lem_8754 h1 h2
  rw [zero_add] at h3
  exact aux_sym_6714 (by exact_mod_cast hP γ hγ) h3

end Universal

end AuxNs1246

open AuxNs1246 in
theorem aux_lem_18549 : AuxNs1246 := by
  intro p _ m B T K R ι κ _ _ _ _ _ _ _ Q x ν a k I ha hdir hI c hc
  rcases subsingleton_or_nontrivial R with hR | hR
  · exact absurd (Subsingleton.elim _ _) (mem_support_iff.1 hc)
  have : CharP (auxDef_6942 R ι κ m) p := charP_of_injective_algebraMap' K p
  have hmem : mvpolyRingHomDef_6 p m k (aux_sym_6637 p m (aux_sym_3628.map C x) (wittMatrixDef_3 p m a k ν) Q) ∈
      aux_decl_408 R ι κ m ((T * p ^ m : ℕ) : ℤ) := by
    have e := aux_eq_lem_8218 (K := K) (n := m)
      (z := fun l => auxDef_2615 p m x ν k l + (a l : WittVector p _) * wittDef_22 p m R ι k)
      (z' := fun l => WittVector.init (m + 1) (auxDef_2615 p m x ν k l) +
        (a l : WittVector p _) * wittDef_22 p m R ι k)
      (fun _ _ hj => (witt_coeff_eq_lem_14 hj).symm) Q
    rw [witt_of_matrix_lem, e, ← witt_matrix_lem]
    exact mem_of_witt_matrix_lem_2 x ν k _ _ fun γ hγ => hdir a ha γ hγ
  have h_step_36023 : ∀ n, ((T * p ^ m : ℕ) : ℤ) < n → (((mvpolyRingHomDef_6 p m k
      (aux_sym_6637 p m (aux_sym_3628.map C x) (wittMatrixDef_3 p m a k ν) Q)).coeff I).coeff c).coeff n = 0 :=
    hmem I c
  rw [coeff_finsupp_eq_lem_2] at h_step_36023
  by_contra hle
  have hlt := not_le.1 hle
  have h1 : (((T + 1) * p ^ m : ℕ) : ℤ) ≤ (aux_sym_8248 p I k : ℤ) := by exact_mod_cast hI
  have h2 : ((Finsupp.weight (fun v : aux_sym_384 (fun _ : ι => m + 1) => p ^ v.1.2) c : ℕ) : ℤ) <
      ((p ^ m : ℕ) : ℤ) := by exact_mod_cast hlt
  have h0 := h_step_36023 ((aux_sym_8248 p I k : ℤ) -
    (Finsupp.weight (fun v : aux_sym_384 (fun _ : ι => m + 1) => p ^ v.1.2) c : ℕ))
    (by push_cast at h1 h2 ⊢; linarith)
  rw [← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.coeff_single,
    Finsupp.single_eq_same] at h0
  exact mem_support_iff.1 hc h0

end aux_sym_5167.AuxNs1036

end

namespace aux_sym_5167.AuxNs1036

theorem aux_lem_18824 : auxDef_8837 :=
  aux_lem_6513 aux_lem_9912 aux_lem_18549 aux_lem_21439 aux_lem_21707 aux_lem_18161

end aux_sym_5167.AuxNs1036
