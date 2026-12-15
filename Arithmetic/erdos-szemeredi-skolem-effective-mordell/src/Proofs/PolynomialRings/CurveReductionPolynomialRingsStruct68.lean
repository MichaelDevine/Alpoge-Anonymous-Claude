module
public import Proofs.CoreArithmetic.CurveReductionCoeffSumMem

@[expose] public section

noncomputable section

open Polynomial
open scoped Polynomial.Bivariate

namespace Arithmetic2.CurveReduction

abbrev PolynomialRingsStruct68 (ι : Type) : Type 1 := ∀ (R : Type) [CommRing R], (ι → R) → Prop

abbrev PolynomialRingsStruct126 (ι : Type) : Type 1 := ∀ (R : Type) [CommRing R], (ι → R) → R[X][Y]

variable {ι ι' : Type}

def Closed2 (P : PolynomialRingsStruct68 ι) : Prop :=
  ∃ I : Ideal (MvPolynomial ι ℤ), ∀ (R : Type) [CommRing R] (x : ι → R),
    P R x ↔ ∀ q ∈ I, MvPolynomial.aeval x q = 0

def PolynomialRingsNs1922 (E : PolynomialRingsStruct126 ι) : Prop :=
  ∀ (R S : Type) [CommRing R] [CommRing S] (f : R →+* S) (x : ι → R),
    E S (fun l => f (x l)) = (E R x).map (mapRingHom f)

private theorem witt_subspace_eq_of_mvpoly_poly_lem_162 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (x : ι → R)
    (q : MvPolynomial ι ℤ) : f (MvPolynomial.aeval x q) = MvPolynomial.aeval (fun l => f (x l)) q := by
  have := congrArg (fun g : MvPolynomial ι ℤ →ₐ[ℤ] S => g q) (MvPolynomial.comp_aeval x f.toIntAlgHom)
  simpa using this

private theorem polynomial_rings_prop_of_mvpoly_poly_lem_462 {P : PolynomialRingsStruct68 ι} (T : Set (MvPolynomial ι ℤ))
    (hT : ∀ (R : Type) [CommRing R] (x : ι → R), P R x ↔ ∀ q ∈ T, MvPolynomial.aeval x q = 0) : Closed2 P := by
  refine ⟨Ideal.span T, fun R _ x => (hT R x).trans ⟨fun h q hq => ?_, fun h q hq => h q (Ideal.subset_span hq)⟩⟩
  have hle : Ideal.span T ≤ RingHom.ker (MvPolynomial.aeval x) :=
    Ideal.span_le.mpr fun q hq => RingHom.mem_ker.mpr (h q hq)
  exact RingHom.mem_ker.mp (hle hq)

namespace PolynomialRingsNs1922

variable {E E' : PolynomialRingsStruct126 ι}

theorem polynomialRingsDef_42 (l : ι) : PolynomialRingsNs1922 fun _ _ x => C (C (x l)) := by
  intro R S _ _ f x
  simp

theorem natCast (n : ℕ) : PolynomialRingsNs1922 (ι := ι) fun R _ _ => (n : R[X][Y]) := by
  intro R S _ _ f x
  simp

theorem mvpoly_poly_eq_lem : PolynomialRingsNs1922 (ι := ι) fun R _ _ => (1 : R[X][Y]) := by
  intro R S _ _ f x
  simp

theorem polynomial_rings_eq_lem_6188 : PolynomialRingsNs1922 (ι := ι) fun R _ _ => (C X : R[X][Y]) := by
  intro R S _ _ f x
  simp

theorem polynomial_rings_eq_lem_544 : PolynomialRingsNs1922 (ι := ι) fun R _ _ => (Y : R[X][Y]) := by
  intro R S _ _ f x
  simp

theorem add (h : PolynomialRingsNs1922 E) (h' : PolynomialRingsNs1922 E') : PolynomialRingsNs1922 fun R _ x => E R x + E' R x := by
  intro R S _ _ f x
  simp only [h R S f x, h' R S f x, Polynomial.map_add]

theorem core_arithmetic_prop_lem_12 (h : PolynomialRingsNs1922 E) (h' : PolynomialRingsNs1922 E') : PolynomialRingsNs1922 fun R _ x => E R x - E' R x := by
  intro R S _ _ f x
  simp only [h R S f x, h' R S f x, Polynomial.map_sub]

theorem mul (h : PolynomialRingsNs1922 E) (h' : PolynomialRingsNs1922 E') : PolynomialRingsNs1922 fun R _ x => E R x * E' R x := by
  intro R S _ _ f x
  simp only [h R S f x, h' R S f x, Polynomial.map_mul]

theorem pow (h : PolynomialRingsNs1922 E) (n : ℕ) : PolynomialRingsNs1922 fun R _ x => E R x ^ n := by
  intro R S _ _ f x
  simp only [h R S f x, Polynomial.map_pow]

theorem core_arithmetic_prop_lem_8 {α : Type} (s : Finset α) {E : α → PolynomialRingsStruct126 ι} (h : ∀ a ∈ s, PolynomialRingsNs1922 (E a)) :
    PolynomialRingsNs1922 fun R _ x => ∑ a ∈ s, E a R x := by
  intro R S _ _ f x
  rw [Polynomial.map_sum]
  exact Finset.sum_congr rfl fun a ha => h a ha R S f x

theorem sum_prod_mem_of_mvpoly_poly_lem {α : Type} (s : Finset α) {E : α → PolynomialRingsStruct126 ι} (h : ∀ a ∈ s, PolynomialRingsNs1922 (E a)) :
    PolynomialRingsNs1922 fun R _ x => ∏ a ∈ s, E a R x := by
  intro R S _ _ f x
  rw [Polynomial.map_prod]
  exact Finset.prod_congr rfl fun a ha => h a ha R S f x

theorem mvpoly_poly_deriv_mem_lem (h : PolynomialRingsNs1922 E) : PolynomialRingsNs1922 fun R _ x => Polynomial.derivative (E R x) := by
  intro R S _ _ f x
  simp only [h R S f x, Polynomial.derivative_map]

theorem polynomial_rings_eq_lem_2266 (h : PolynomialRingsNs1922 E) : PolynomialRingsNs1922 fun R _ x => Arithmetic2.CurveReduction.polynomial_rings_eq_lem_2266 (E R x) := by
  intro R S _ _ f x
  simp only [h R S f x, core_arithmetic_eq_lem_24852]

theorem polynomial_rings_eq_lem_660 (h : PolynomialRingsNs1922 E) (h' : PolynomialRingsNs1922 E') : PolynomialRingsNs1922 fun R _ x => Arithmetic2.CurveReduction.polynomial_rings_eq_lem_660 (E R x) (E' R x) := by
  intro R S _ _ f x
  simp only [h R S f x, h' R S f x, core_arithmetic_eq_lem_22484]

theorem polynomial_rings_eq_lem_1032 {E'' : PolynomialRingsStruct126 ι} (h : PolynomialRingsNs1922 E) (h' : PolynomialRingsNs1922 E') (h'' : PolynomialRingsNs1922 E'') :
    PolynomialRingsNs1922 fun R _ x => Arithmetic2.CurveReduction.polynomial_rings_eq_lem_1032 (E R x) (E' R x) (E'' R x) := by
  intro R S _ _ f x
  simp only [h R S f x, h' R S f x, h'' R S f x, core_arithmetic_eq_lem_5680]

theorem matrix_linear_prop_of_nat_deg_lem (h : PolynomialRingsNs1922 E) (h' : PolynomialRingsNs1922 E') (hm : ∀ (R : Type) [CommRing R] (x : ι → R), (E' R x).Monic) :
    PolynomialRingsNs1922 fun R _ x => E R x %ₘ E' R x := by
  intro R S _ _ f x
  simp only [h R S f x, h' R S f x, Polynomial.map_modByMonic _ (hm R x)]

theorem polynomial_rings_eq_lem_94 (h : PolynomialRingsNs1922 E) (h' : PolynomialRingsNs1922 E') (hm : ∀ (R : Type) [CommRing R] (x : ι → R), (E' R x).Monic) :
    PolynomialRingsNs1922 fun R _ x => E R x /ₘ E' R x := by
  intro R S _ _ f x
  simp only [h R S f x, h' R S f x, Polynomial.map_divByMonic _ (hm R x)]

private theorem combinatorics_graph_eq_lem_404 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (p : R[X][Y]) :
    Bivariate.swap (p.map (mapRingHom f)) = (Bivariate.swap p).map (mapRingHom f) := by
  induction p using Polynomial.induction_on' with
  | add p p' hp hp' => simp only [Polynomial.map_add, map_add, hp, hp']
  | monomial n q =>
    induction q using Polynomial.induction_on' with
    | add q q' hq hq' => simp only [Polynomial.map_add, map_add, hq, hq']
    | monomial m r => simp [Polynomial.map_monomial, Bivariate.swap_monomial_monomial]

theorem swap (h : PolynomialRingsNs1922 E) : PolynomialRingsNs1922 fun R _ x => Bivariate.swap (E R x) := by
  intro R S _ _ f x
  simp only [h R S f x, combinatorics_graph_eq_lem_404]

theorem poly_coeff_eq_lem_46 (h : PolynomialRingsNs1922 E) (j : ℕ) : PolynomialRingsNs1922 fun R _ x => C ((E R x).coeff j) := by
  intro R S _ _ f x
  simp [h R S f x, Polynomial.coeff_map]

theorem coeff (h : PolynomialRingsNs1922 E) (i j : ℕ) : PolynomialRingsNs1922 fun R _ x => C (C (((E R x).coeff j).coeff i)) := by
  intro R S _ _ f x
  simp [h R S f x, Polynomial.coeff_map]

theorem polynomial_rings_eq_lem_4146 {d : ℕ} (l : CoreArithmeticStruct2 d → ι) : PolynomialRingsNs1922 fun _ _ x => Arithmetic2.CurveReduction.polynomial_rings_eq_lem_4146 fun q => x (l q) := by
  intro R S _ _ f x
  exact core_arithmetic_eq_lem_3072 f _

theorem polynomial_rings_eq_lem_2550 {d : ℕ} (l : CoreArithmeticStruct2 d → ι) :
    PolynomialRingsNs1922 fun _ _ x => Arithmetic2.CurveReduction.polynomial_rings_eq_lem_2550 fun q => x (l q) := by
  intro R S _ _ f x
  exact core_arithmetic_eq_lem_412 f _

theorem polynomial_rings_prop_lem_984 (n : ℕ) (a : Fin (n + 1) × Fin (n - 1)) :
    PolynomialRingsNs1922 (ι := ι) fun R _ _ => Arithmetic2.CurveReduction.polynomial_rings_prop_lem_984 R n a := by
  intro R S _ _ f x
  simp [Arithmetic2.CurveReduction.polynomial_rings_prop_lem_984, Polynomial.map_monomial]

theorem comp (h : PolynomialRingsNs1922 E) (j : ι → ι') : PolynomialRingsNs1922 fun R _ x => E R fun l => x (j l) := by
  intro R S _ _ f x
  exact h R S f fun l => x (j l)

private theorem mvpoly_poly_eq_lem_1764 (h : PolynomialRingsNs1922 E) (R : Type) [CommRing R] (x : ι → R) :
    E R x = (E (MvPolynomial ι ℤ) MvPolynomial.X).map (mapRingHom (MvPolynomial.aeval x).toRingHom) := by
  have hx : (fun l => (MvPolynomial.aeval x).toRingHom (MvPolynomial.X l : MvPolynomial ι ℤ)) = x := funext fun l => by
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_X]
  have := h (MvPolynomial ι ℤ) R (MvPolynomial.aeval x).toRingHom MvPolynomial.X
  rwa [hx] at this

end PolynomialRingsNs1922

namespace Closed2

variable {P Q : PolynomialRingsStruct68 ι} {E E' : PolynomialRingsStruct126 ι}

theorem congr (h : Closed2 P) (hPQ : ∀ (R : Type) [CommRing R] (x : ι → R), P R x ↔ Q R x) : Closed2 Q := by
  obtain ⟨I, hI⟩ := h
  exact ⟨I, fun R _ x => (hPQ R x).symm.trans (hI R x)⟩

theorem polynomial_rings_eq_zero_lem_8 (h : PolynomialRingsNs1922 E) : Closed2 fun R _ x => E R x = 0 := by
  refine polynomial_rings_prop_of_mvpoly_poly_lem_462 (Set.range fun p : ℕ × ℕ => ((E (MvPolynomial ι ℤ) MvPolynomial.X).coeff p.2).coeff p.1)
    fun R _ x => ?_
  rw [h.mvpoly_poly_eq_lem_1764 R x, Set.forall_mem_range]
  constructor
  · intro hE p
    have := congrArg (fun u : R[X][Y] => (u.coeff p.2).coeff p.1) hE
    simpa [Polynomial.coeff_map] using this
  · intro hE
    ext j i
    simpa [Polynomial.coeff_map] using hE (i, j)

theorem eq (h : PolynomialRingsNs1922 E) (h' : PolynomialRingsNs1922 E') : Closed2 fun R _ x => E R x = E' R x :=
  (polynomial_rings_eq_zero_lem_8 (h.core_arithmetic_prop_lem_12 h')).congr fun _ _ _ => sub_eq_zero

theorem mvpoly_poly_supp_eq_lem (q q' : MvPolynomial ι ℤ) :
    Closed2 fun _ _ x => MvPolynomial.aeval x q = MvPolynomial.aeval x q' :=
  polynomial_rings_prop_of_mvpoly_poly_lem_462 {q - q'} fun _ _ x => by simp [sub_eq_zero]

theorem discr_finrank_dvd_lem (h : PolynomialRingsNs1922 E) (h' : PolynomialRingsNs1922 E') (hm : ∀ (R : Type) [CommRing R] (x : ι → R), (E R x).Monic) :
    Closed2 fun R _ x => E R x ∣ E' R x :=
  (polynomial_rings_eq_zero_lem_8 (h'.matrix_linear_prop_of_nat_deg_lem h hm)).congr fun R _ x => Polynomial.modByMonic_eq_zero_iff_dvd (hm R x)

theorem core_arithmetic_eq_lem_264 (h : Closed2 P) (h' : Closed2 Q) : Closed2 fun R _ x => P R x ∧ Q R x := by
  obtain ⟨I, hI⟩ := h
  obtain ⟨J, matrix_eq_zero_lem_168⟩ := h'
  refine polynomial_rings_prop_of_mvpoly_poly_lem_462 ((I : Set (MvPolynomial ι ℤ)) ∪ J) fun R _ x => ?_
  rw [hI R x, matrix_eq_zero_lem_168 R x]
  simp only [Set.mem_union, SetLike.mem_coe]
  exact ⟨fun hx q hq => hq.elim (hx.1 q) (hx.2 q), fun hx => ⟨fun q hq => hx q (.inl hq), fun q hq => hx q (.inr hq)⟩⟩

theorem forall' {α : Sort*} {P : α → PolynomialRingsStruct68 ι} (h : ∀ a, Closed2 (P a)) : Closed2 fun R _ x => ∀ a, P a R x := by
  choose I hI using h
  refine polynomial_rings_prop_of_mvpoly_poly_lem_462 (⋃ a, (I a : Set (MvPolynomial ι ℤ))) fun R _ x => ?_
  simp only [hI _ R x, Set.mem_iUnion, SetLike.mem_coe]
  exact ⟨fun hx q ⟨a, hq⟩ => hx a q hq, fun hx a q hq => hx q ⟨a, hq⟩⟩

theorem comp (h : Closed2 P) (j : ι → ι') : Closed2 fun R _ x => P R fun l => x (j l) := by
  obtain ⟨I, hI⟩ := h
  refine polynomial_rings_prop_of_mvpoly_poly_lem_462 (MvPolynomial.rename j '' (I : Set (MvPolynomial ι ℤ))) fun R _ x => ?_
  rw [hI R, Set.forall_mem_image]
  simp only [MvPolynomial.aeval_rename, SetLike.mem_coe]
  rfl

theorem map (h : Closed2 P) {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) {x : ι → R} (hx : P R x) :
    P S fun l => f (x l) := by
  obtain ⟨I, hI⟩ := h
  refine (hI S _).mpr fun q hq => ?_
  rw [← witt_subspace_eq_of_mvpoly_poly_lem_162, (hI R x).mp hx q hq, map_zero]

theorem core_arithmetic_prop_lem_704 (h : Closed2 P) {R Ω : Type} [CommRing R] {S : Ω → Type} [∀ o, CommRing (S o)]
    (f : ∀ o, R →+* S o) (hf : ∀ r, (∀ o, f o r = 0) → r = 0) {x : ι → R} (hx : ∀ o, P (S o) fun l => f o (x l)) :
    P R x := by
  obtain ⟨I, hI⟩ := h
  refine (hI R x).mpr fun q hq => hf _ fun o => ?_
  rw [witt_subspace_eq_of_mvpoly_poly_lem_162]
  exact (hI (S o) _).mp (hx o) q hq

theorem polynomial_rings_eq_lem_80 {α : Type} [DecidableEq α] {d : ℕ} (l : α → CoreArithmeticStruct2 d → ι) {v : α → PolynomialRingsStruct126 ι}
    (h : ∀ a, PolynomialRingsNs1922 (v a)) : Closed2 fun R _ x => CoreArithmeticNs2890 (fun a q => x (l a q)) fun a => v a R x := by
  refine forall' fun a => forall' fun b => ?_
  have hE : PolynomialRingsNs1922 fun R _ x =>
      ∑ q : CoreArithmeticStruct2 d, C (C (x (l a q))) * C (C (((v b R x).coeff q.1.2.val).coeff q.1.1.val)) :=
    PolynomialRingsNs1922.core_arithmetic_prop_lem_8 _ fun q _ => (PolynomialRingsNs1922.polynomialRingsDef_42 _).mul ((h b).coeff _ _)
  refine (eq hE (PolynomialRingsNs1922.natCast (if a = b then 1 else 0))).congr fun R _ x => ?_
  have hc : (((if a = b then 1 else 0 : ℕ)) : R[X][Y]) = C (C (if a = b then 1 else 0)) := by
    split_ifs <;> simp
  simp only [← map_mul, ← map_sum, hc, C_inj]
  rfl

end Closed2

end Arithmetic2.CurveReduction
