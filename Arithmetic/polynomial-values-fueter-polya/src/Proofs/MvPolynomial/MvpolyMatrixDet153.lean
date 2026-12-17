module
public import Proofs.MvPolynomial.MvpolyMatrixZmodEq3
public import Proofs.MvPolynomial.MvpolyMatrixZmodNeZero
public import Proofs.MvPolynomial.MvpolyMatrixZmodEq2

@[expose] public section
namespace AuxNs3019

open UpperHalfPlane
open scoped MatrixGroups

private theorem of_zmod_prime_lem_2 (hE : zmodComplexDef_3) (k : Fin 3) (p : ℕ) [Fact p.Prime]
    {v : Fin 2 → ZMod p} (aux_sym_6589 : v ≠ 0) :
    AuxNs3300 p (aux_sym_540 p).toAddSubgroup fun τ => zmodComplexDef_15 k p v τ := by
  obtain ⟨β, hβ, h⟩ := hE k p v aux_sym_6589
  exact ⟨p, β, hβ, h⟩

private theorem zmod_ne_zero_of_prime_lem_4 {p l : ℕ} [Fact p.Prime] (hl : l.Prime) (aux_sym_2101 : l ≠ p) :
    (l : ZMod p) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  intro h
  exact aux_sym_2101 ((Nat.prime_dvd_prime_iff_eq Fact.out hl).1 h).symm

private theorem matrix_zmod_ne_zero_of_prime_lem_3 {p l : ℕ} [Fact p.Prime] (hl : l.Prime) (aux_sym_2101 : l ≠ p)
    {a : Fin 2 → ZMod p} (ha : a ≠ 0) :
    ((aux_sym_9933 l none).map ((↑) : ℤ → ZMod p)).mulVec a ≠ 0 := by
  intro h
  apply ha
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp [aux_sym_9933, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0 h1
  have hl' := zmod_ne_zero_of_prime_lem_4 (p := p) hl aux_sym_2101
  funext i
  fin_cases i
  · simpa [hl'] using h0
  · simpa using h1

private theorem mvpoly_matrix_ne_zero_of_prime_lem_3 (hE : zmodComplexDef_3) (k : Fin 3) (p l : ℕ)
    [Fact p.Prime] (hl : l.Prime) (aux_sym_2101 : l ≠ p) :
    AuxNs826 p (aux_sym_540 p).toAddSubgroup fun τ =>
      MvPolynomial.X none - ∑ a ∈ Finset.univ.filter (fun a : Fin 2 → ZMod p => a ≠ 0),
          MvPolynomial.X (some a) * MvPolynomial.C (zmodComplexDef_15 k p
            (((aux_sym_9933 l none).map ((↑) : ℤ → ZMod p)).mulVec a) (aux_sym_10341 l none τ)) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  refine (mvpoly_lem_126 _).aux_sym_60 (AuxNs826.aux_sym_39 _ fun a ha => ?_)
  have ha : a ≠ 0 := (Finset.mem_filter.1 ha).2
  exact AuxNs826.mul hp (fun x hx y hy => (aux_sym_540 p).mul_mem hx hy)
    (mvpoly_lem_126 _) (mvpoly_complex_lem_10 ((of_zmod_prime_lem_2 hE k p
      (matrix_zmod_ne_zero_of_prime_lem_3 hl aux_sym_2101 ha)).of_complex_lem_832 hl.pos))

private theorem mvpoly_zmod_ne_zero_of_prime_lem (hE : zmodComplexDef_3) (k : Fin 3) (p l : ℕ)
    [Fact p.Prime] (hl : l.Prime) (aux_sym_2101 : l ≠ p) :
    AuxNs826 p (aux_sym_540 p).toAddSubgroup fun τ =>
      MvPolynomial.X none ^ l - ∑ a ∈ Finset.univ.filter (fun a : Fin 2 → ZMod p => a ≠ 0),
          MvPolynomial.X (some a) ^ l * MvPolynomial.C (zmodComplexDef_15 k p ((l : ZMod p) • a) τ) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  refine ((mvpoly_lem_126 _).pow hp l).aux_sym_60 (AuxNs826.aux_sym_39 _ fun a ha => ?_)
  have ha : a ≠ 0 := (Finset.mem_filter.1 ha).2
  exact AuxNs826.mul hp (fun x hx y hy => (aux_sym_540 p).mul_mem hx hy)
    ((mvpoly_lem_126 _).pow hp l)
    (mvpoly_complex_lem_10 (of_zmod_prime_lem_2 hE k p
      (smul_ne_zero (zmod_ne_zero_of_prime_lem_4 hl aux_sym_2101) ha)))

private theorem of_prime_lem_53 (hW : matrixZmodDef_19) (hE : zmodComplexDef_3) (hG : ringHomZmodComplexDef)
    (k : Fin 3) (p l : ℕ) [Fact p.Prime] (hl : l.Prime) (aux_sym_2101 : l ≠ p) :
    AuxNs826 p (subringComplexDef_7 (aux_sym_540 p) l) fun τ => mvpolyMatrixZmodDef_4 k p l τ := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hI : ∀ x ∈ aux_sym_540 p, ∀ y ∈ subringComplexDef_7 (aux_sym_540 p) l,
      x * y ∈ subringComplexDef_7 (aux_sym_540 p) l := fun x hx y hy => mem_of_complex_lem_174 hx hy
  have key := ((mvpoly_matrix_ne_zero_of_prime_lem_2 hE hG k p l hl aux_sym_2101).mul' hp hI
    (mvpoly_zmod_ne_zero_of_prime_lem hE k p l hl aux_sym_2101)).add
    ((mvpoly_matrix_ne_zero_of_prime_lem_3 hE k p l hl aux_sym_2101).mul hp hI
      (mvpoly_matrix_ne_zero_of_prime_lem hW hE hG k p l hl aux_sym_2101))
  convert key using 2 with τ
  simp only [mvpolyMatrixZmodDef_4, Fintype.prod_option, zmodComplexDef_15]
  ring

theorem aux_lem_28535 (hW : matrixZmodDef_19) (hE : zmodComplexDef_3) (hG : ringHomZmodComplexDef) :
    mvpolyMatrixZmodDef := by
  intro k p l _ hl h_step_33788
  have aux_sym_2101 : l ≠ p := by
    rintro rfl
    exact h_step_33788 (dvd_mul_left l 6)
  refine ⟨mvpoly_matrix_of_prime_lem hW k p l hl, fun m g => ?_⟩
  have aux_sym_6395 : (g.1.map ((↑) : ℤ → ZMod p)).det ≠ 0 := by
    rw [show (g.1.map ((↑) : ℤ → ZMod p)).det = 1 from
      (Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod p)) g).2]
    exact one_ne_zero
  have hinj : Function.Injective
      (Option.map ((g.1.map ((↑) : ℤ → ZMod p)).mulVec ·)) :=
    Option.map_injective (Matrix.mulVec_injective_of_det_ne_zero aux_sym_6395)
  have h := (of_prime_lem_53 hW hE hG k p l hl aux_sym_2101).rename hinj m
  obtain ⟨A, β, hβ, aux_sym_4200⟩ := h
  refine ⟨A, β, fun n => hβ n, ?_⟩
  simpa only [mvpoly_matrix_of_prime_lem hW k p l hl] using aux_sym_4200

end AuxNs3019
