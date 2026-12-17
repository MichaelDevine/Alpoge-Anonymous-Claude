module
public import Proofs.Polynomial.PolyRingHomFinset10
public import Proofs.NumberField.NumberFieldMvpolyPoly53

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_3096
open aux_sym_5167.V.aux_sym_7037 NumberField aux_sym_4157 Polynomial
open scoped Polynomial.Bivariate

section Point
variable {F : Type} [Field F] [NumberField F] {J : ℝ}

def aux_sym_9341 (J : ℝ) (x : F) : ℕ := ⌈ht x / max 1 J⌉₊

omit [NumberField F] in
private theorem aux_lt_lem_1009 (J : ℝ) : (0 : ℝ) < max 1 J := lt_of_lt_of_le one_pos (le_max_left _ _)

omit [NumberField F] in
private theorem log_le_lem_765 (J : ℝ) : Real.log 2 ≤ max 1 J := by
  have h := Real.log_le_sub_one_of_pos (x := 2) (by norm_num)
  linarith [le_max_left 1 J]

theorem aux_iff_lem_1626 {x : F} {n : ℕ} : aux_sym_9341 J x ≤ n ↔ ht x ≤ n * max 1 J := by
  rw [aux_sym_9341, Nat.ceil_le, div_le_iff₀ (aux_lt_lem_1009 J)]

theorem aux_le_lem_4645 (x y : F) : aux_sym_9341 J (x * y) ≤ aux_sym_9341 J x + aux_sym_9341 J y := by
  rw [aux_iff_lem_1626]
  have hx := (aux_iff_lem_1626 (J := J) (x := x)).mp le_rfl
  have hy := (aux_iff_lem_1626 (J := J) (x := y)).mp le_rfl
  push_cast
  linarith [aux_sym_8418 x y]

theorem aux_le_lem_10652 (x y : F) : aux_sym_9341 J (x + y) ≤ aux_sym_9341 J x + aux_sym_9341 J y + 1 := by
  rw [aux_iff_lem_1626]
  have hx := (aux_iff_lem_1626 (J := J) (x := x)).mp le_rfl
  have hy := (aux_iff_lem_1626 (J := J) (x := y)).mp le_rfl
  push_cast
  linarith [aux_le_lem_992 x y, log_le_lem_765 J]

variable (F J) in
def auxDef_6454 : AuxStruct2 F where
  size := aux_sym_9341 J
  size_zero := by simp [aux_sym_9341]
  size_one := by simp [aux_sym_9341]
  aux_sym_8390 x := by simp [aux_sym_9341]
  aux_sym_9371 := aux_le_lem_4645
  aux_sym_7953 := aux_le_lem_10652

theorem aux_iff_lem_399 {x : F} {n : ℕ} : (auxDef_6454 F J).size x ≤ n ↔ ht x ≤ n * max 1 J := aux_iff_lem_1626

@[simp] theorem aux_eq_lem_3499 (x : F) : (auxDef_6454 F J).size x⁻¹ = (auxDef_6454 F J).size x := by
  simp only [auxDef_6454, aux_sym_9341, aux_lem_7544]

theorem aux_le_lem_1397 (x y : F) :
    (auxDef_6454 F J).size (x / y) ≤ (auxDef_6454 F J).size x + (auxDef_6454 F J).size y := by
  rw [div_eq_mul_inv]
  exact ((auxDef_6454 F J).aux_sym_9371 x y⁻¹).trans (by rw [aux_eq_lem_3499])

theorem alg_hom_le_lem_4 (j : ℕ) : (auxDef_6454 F J).size (algebraMap ℚ F (j : ℚ)⁻¹) ≤ j := by
  rw [map_inv₀, map_natCast, aux_eq_lem_3499]
  exact (auxDef_6454 F J).aux_le_lem_1983 j

theorem le_of_log_lem_9 {N n : ℕ} (h : Real.log N ≤ n * max 1 J) : (auxDef_6454 F J).size (N : F) ≤ n := by
  rw [aux_iff_lem_399]
  exact (aux_sym_2843 N).trans h

end Point

variable {Ω : Type*} {F : Ω → Type} [∀ o, Field (F o)] [∀ o, NumberField (F o)] {H : Ω → ℝ}

def auxDef_12737 (x : AuxNs2579 F H) : ℕ := sInf {n : ℕ | ∀ o, ht (x.1 o) ≤ n * max 1 (H o)}

private theorem aux_lem_7618 {x : AuxNs2579 F H} {m n : ℕ} (hmn : m ≤ n)
    (hm : ∀ o, ht (x.1 o) ≤ m * max 1 (H o)) : ∀ o, ht (x.1 o) ≤ n * max 1 (H o) := fun o =>
  (hm o).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hmn) (aux_lt_lem_1009 (H o)).le)

private theorem aux_le_lem_10598 (x : AuxNs2579 F H) :
    {n : ℕ | ∀ o, ht (x.1 o) ≤ n * max 1 (H o)}.Nonempty := by
  obtain ⟨C, hC⟩ := AuxNs2579.aux_iff_lem_47.mp x.2
  exact ⟨⌈C⌉₊, fun o => (hC o).trans (mul_le_mul_of_nonneg_right (Nat.le_ceil C) (aux_lt_lem_1009 (H o)).le)⟩

theorem aux_iff_lem_369 {x : AuxNs2579 F H} {n : ℕ} :
    auxDef_12737 x ≤ n ↔ ∀ o, ht (x.1 o) ≤ n * max 1 (H o) :=
  ⟨fun h => aux_lem_7618 h (Nat.sInf_mem (aux_le_lem_10598 x)), fun h => Nat.sInf_le h⟩

theorem aux_eq_zero_lem_835 : auxDef_12737 (0 : AuxNs2579 F H) = 0 :=
  Nat.le_zero.mp (aux_iff_lem_369.mpr fun o => by simp)

theorem aux_eq_zero_lem_1435 : auxDef_12737 (1 : AuxNs2579 F H) = 0 :=
  Nat.le_zero.mp (aux_iff_lem_369.mpr fun o => by simp)

theorem aux_eq_lem_924 (x : AuxNs2579 F H) : auxDef_12737 (-x) = auxDef_12737 x := by
  refine le_antisymm (aux_iff_lem_369.mpr fun o => ?_) (aux_iff_lem_369.mpr fun o => ?_)
  · simpa using aux_iff_lem_369.mp (le_refl (auxDef_12737 x)) o
  · simpa using aux_iff_lem_369.mp (le_refl (auxDef_12737 (-x))) o

theorem aux_le_lem_6862 (x y : AuxNs2579 F H) : auxDef_12737 (x * y) ≤ auxDef_12737 x + auxDef_12737 y := by
  refine aux_iff_lem_369.mpr fun o => ?_
  have hx := aux_iff_lem_369.mp (le_refl (auxDef_12737 x)) o
  have hy := aux_iff_lem_369.mp (le_refl (auxDef_12737 y)) o
  have h := aux_sym_8418 (x.1 o) (y.1 o)
  show ht (x.1 o * y.1 o) ≤ ((auxDef_12737 x + auxDef_12737 y : ℕ) : ℝ) * max 1 (H o)
  push_cast
  linarith

theorem aux_le_lem_1589 (x y : AuxNs2579 F H) : auxDef_12737 (x + y) ≤ auxDef_12737 x + auxDef_12737 y + 1 := by
  refine aux_iff_lem_369.mpr fun o => ?_
  have hx := aux_iff_lem_369.mp (le_refl (auxDef_12737 x)) o
  have hy := aux_iff_lem_369.mp (le_refl (auxDef_12737 y)) o
  have h := aux_le_lem_992 (x.1 o) (y.1 o)
  have h2 := log_le_lem_765 (H o)
  show ht (x.1 o + y.1 o) ≤ ((auxDef_12737 x + auxDef_12737 y + 1 : ℕ) : ℝ) * max 1 (H o)
  push_cast
  linarith

variable (F H) in
def AuxNs6551 : AuxStruct2 (AuxNs2579 F H) where
  size := auxDef_12737
  size_zero := aux_eq_zero_lem_835
  size_one := aux_eq_zero_lem_1435
  aux_sym_8390 := aux_eq_lem_924
  aux_sym_9371 := aux_le_lem_6862
  aux_sym_7953 := aux_le_lem_1589

namespace AuxNs6551

theorem aux_sym_85 {x : AuxNs2579 F H} {n : ℕ} :
    (AuxNs6551 F H).size x ≤ n ↔ ∀ o, ht (x.1 o) ≤ n * max 1 (H o) := aux_iff_lem_369

theorem aux_iff_lem_2057 {x : AuxNs2579 F H} {n : ℕ} :
    (AuxNs6551 F H).size x ≤ n ↔ ∀ o, (auxDef_6454 (F o) (H o)).size (x.1 o) ≤ n := by
  rw [aux_sym_85]
  exact forall_congr' fun o => aux_iff_lem_399.symm

private theorem poly_le_of_ring_hom_lem {R : Type*} [CommRing R] {S : Ω → Type*} [∀ o, CommRing (S o)]
    (f : ∀ o, R →+* S o) (hf : ∀ r, (∀ o, f o r = 0) → r = 0) {p : R[X]} {d : ℕ}
    (hp : ∀ o, (p.map (f o)).natDegree ≤ d) : p.natDegree ≤ d := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro N hN
  refine hf _ fun o => ?_
  rw [← coeff_map]
  exact coeff_eq_zero_of_natDegree_lt ((hp o).trans_lt hN)

private theorem aux_eq_zero_lem_944 {r : AuxNs2579 F H} (hr : ∀ o, AuxNs2579.aux_sym_42 o r = 0) : r = 0 :=
  Subtype.ext (funext fun o => by simpa using hr o)

private theorem aux_eq_zero_lem_149 {q : (AuxNs2579 F H)[X]}
    (hq : ∀ o, q.map (AuxNs2579.aux_sym_42 o) = 0) : q = 0 := by
  refine Polynomial.ext fun k => ?_
  rw [coeff_zero]
  refine aux_eq_zero_lem_944 (F := F) (H := H) fun o => ?_
  rw [← coeff_map, hq o, coeff_zero]

section Level
variable {G : ℕ → ℕ} (hG : aux_sym_8606 G) {i b : ℕ}
include hG

theorem aux_le_lem_9248 {p : (AuxNs2579 F H)[X]}
    (hp : ∀ o, (auxDef_6454 (F o) (H o)).aux_decl_80.size (p.map (AuxNs2579.aux_sym_42 o)) ≤ G^[i] b) :
    (AuxNs6551 F H).aux_decl_80.size p ≤ G^[i + 2] b := by
  have hp' : ∀ o, (p.map (AuxNs2579.aux_sym_42 o)).natDegree ≤ G^[i] b := fun o =>
    (auxDef_6454 (F o) (H o)).poly_le_lem_3 hG (hp o)
  have aux_sym_8921 : p.natDegree ≤ G^[i] b :=
    poly_le_of_ring_hom_lem (S := F) (fun o => AuxNs2579.aux_sym_42 o) (fun r hr => aux_eq_zero_lem_944 hr) hp'
  refine (AuxNs6551 F H).le_of_poly_coeff_lem_19 hG (hG.up aux_sym_8921 (Nat.le_succ i)) fun k => ?_
  refine aux_iff_lem_2057.mpr fun o => ?_
  have h := (auxDef_6454 (F o) (H o)).aux_le_lem_10105 hG (hp o) k
  rw [coeff_map] at h
  exact h

theorem aux_le_lem_6955 {p : (AuxNs2579 F H)[X][Y]}
    (hp : ∀ o, (auxDef_6454 (F o) (H o)).aux_sym_3472.size (p.map (mapRingHom (AuxNs2579.aux_sym_42 o))) ≤ G^[i] b) :
    (AuxNs6551 F H).aux_sym_3472.size p ≤ G^[i + 4] b := by
  have hp' : ∀ o, (p.map (mapRingHom (AuxNs2579.aux_sym_42 o))).natDegree ≤ G^[i] b := fun o =>
    (auxDef_6454 (F o) (H o)).aux_decl_80.poly_le_lem_3 hG (hp o)
  have aux_sym_8921 : p.natDegree ≤ G^[i] b :=
    poly_le_of_ring_hom_lem (S := fun o => (F o)[X]) (fun o => mapRingHom (AuxNs2579.aux_sym_42 o))
      (fun q hq => aux_eq_zero_lem_149 hq) hp'
  refine (AuxNs6551 F H).aux_decl_80.le_of_poly_coeff_lem_19 hG (i := i + 3) (hG.up aux_sym_8921 (by omega)) fun l => ?_
  refine aux_le_lem_9248 hG (i := i + 1) fun o => ?_
  have h := (auxDef_6454 (F o) (H o)).aux_decl_80.aux_le_lem_10105 hG (hp o) l
  rw [coeff_map] at h
  exact h

theorem aux_lem_4759 (P : ∀ o, (F o)[X][Y]) (hP : ∀ o, (auxDef_6454 (F o) (H o)).aux_sym_3472.size (P o) ≤ G^[i] b) :
    ∃ p : (AuxNs2579 F H)[X][Y], (∀ o, p.map (mapRingHom (AuxNs2579.aux_sym_42 o)) = P o) ∧
      (AuxNs6551 F H).aux_sym_3472.size p ≤ G^[i + 4] b := by
  have hc : ∀ o j, (auxDef_6454 (F o) (H o)).aux_decl_80.size ((P o).coeff j) ≤ G^[i + 1] b :=
    fun o j => (auxDef_6454 (F o) (H o)).aux_decl_80.aux_le_lem_10105 hG (hP o) j
  have hmem : ∀ k j, (fun o => ((P o).coeff j).coeff k) ∈ AuxNs2579 F H := fun k j =>
    AuxNs2579.aux_iff_lem_47.mpr ⟨(G^[i + 2] b : ℕ), fun o =>
      aux_iff_lem_399.mp ((auxDef_6454 (F o) (H o)).aux_le_lem_10105 hG (hc o j) k)⟩
  obtain ⟨Q, -, -, hQ⟩ := AuxNs2579.poly_coeff_le_lem_73 P (G^[i + 1] b)
    (fun o => hG.up ((auxDef_6454 (F o) (H o)).aux_decl_80.poly_le_lem_3 hG (hP o)) (Nat.le_succ i))
    (fun o j => (auxDef_6454 (F o) (H o)).poly_le_lem_3 hG (hc o j)) hmem
  exact ⟨Q, hQ, aux_le_lem_6955 hG fun o => by rw [hQ o]; exact hP o⟩

end Level

end AuxNs6551

end aux_sym_5167.aux_sym_3096
