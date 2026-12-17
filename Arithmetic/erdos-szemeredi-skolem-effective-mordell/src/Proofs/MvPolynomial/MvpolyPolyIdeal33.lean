module
public import Proofs.Polynomial.PolyRingHomFinsetEq

@[expose] public section

noncomputable section

open Polynomial
open scoped Polynomial.Bivariate

namespace aux_sym_5167.aux_sym_3096

abbrev auxDef_1684 (ι : Type) : Type 1 := ∀ (R : Type) [CommRing R], (ι → R) → Prop

abbrev polyDef_54 (ι : Type) : Type 1 := ∀ (R : Type) [CommRing R], (ι → R) → R[X][Y]

variable {ι ι' : Type}

def aux_sym_223 (P : auxDef_1684 ι) : Prop :=
  ∃ I : Ideal (MvPolynomial ι ℤ), ∀ (R : Type) [CommRing R] (x : ι → R),
    P R x ↔ ∀ q ∈ I, MvPolynomial.aeval x q = 0

def AuxNs5742 (E : polyDef_54 ι) : Prop :=
  ∀ (R S : Type) [CommRing R] [CommRing S] (f : R →+* S) (x : ι → R),
    E S (fun l => f (x l)) = (E R x).map (mapRingHom f)

private theorem aux_sym_4266 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (x : ι → R)
    (q : MvPolynomial ι ℤ) : f (MvPolynomial.aeval x q) = MvPolynomial.aeval (fun l => f (x l)) q := by
  have := congrArg (fun g : MvPolynomial ι ℤ →ₐ[ℤ] S => g q) (MvPolynomial.comp_aeval x f.toIntAlgHom)
  simpa using this

private theorem of_mvpoly_aeval_lem_17 {P : auxDef_1684 ι} (T : Set (MvPolynomial ι ℤ))
    (hT : ∀ (R : Type) [CommRing R] (x : ι → R), P R x ↔ ∀ q ∈ T, MvPolynomial.aeval x q = 0) : aux_sym_223 P := by
  refine ⟨Ideal.span T, fun R _ x => (hT R x).trans ⟨fun h q hq => ?_, fun h q hq => h q (Ideal.subset_span hq)⟩⟩
  have hle : Ideal.span T ≤ RingHom.ker (MvPolynomial.aeval x) :=
    Ideal.span_le.mpr fun q hq => RingHom.mem_ker.mpr (h q hq)
  exact RingHom.mem_ker.mp (hle hq)

namespace AuxNs5742

variable {E E' : polyDef_54 ι}

theorem aux_sym_353 (l : ι) : AuxNs5742 fun _ _ x => C (C (x l)) := by
  intro R S _ _ f x
  simp

theorem natCast (n : ℕ) : AuxNs5742 (ι := ι) fun R _ _ => (n : R[X][Y]) := by
  intro R S _ _ f x
  simp

theorem aux_sym_62 : AuxNs5742 (ι := ι) fun R _ _ => (1 : R[X][Y]) := by
  intro R S _ _ f x
  simp

theorem poly_lem_141 : AuxNs5742 (ι := ι) fun R _ _ => (C X : R[X][Y]) := by
  intro R S _ _ f x
  simp

theorem poly_lem_15 : AuxNs5742 (ι := ι) fun R _ _ => (Y : R[X][Y]) := by
  intro R S _ _ f x
  simp

theorem add (h : AuxNs5742 E) (h' : AuxNs5742 E') : AuxNs5742 fun R _ x => E R x + E' R x := by
  intro R S _ _ f x
  simp only [h R S f x, h' R S f x, Polynomial.map_add]

theorem aux_sym_60 (h : AuxNs5742 E) (h' : AuxNs5742 E') : AuxNs5742 fun R _ x => E R x - E' R x := by
  intro R S _ _ f x
  simp only [h R S f x, h' R S f x, Polynomial.map_sub]

theorem mul (h : AuxNs5742 E) (h' : AuxNs5742 E') : AuxNs5742 fun R _ x => E R x * E' R x := by
  intro R S _ _ f x
  simp only [h R S f x, h' R S f x, Polynomial.map_mul]

theorem pow (h : AuxNs5742 E) (n : ℕ) : AuxNs5742 fun R _ x => E R x ^ n := by
  intro R S _ _ f x
  simp only [h R S f x, Polynomial.map_pow]

theorem aux_sym_39 {α : Type} (s : Finset α) {E : α → polyDef_54 ι} (h : ∀ a ∈ s, AuxNs5742 (E a)) :
    AuxNs5742 fun R _ x => ∑ a ∈ s, E a R x := by
  intro R S _ _ f x
  rw [Polynomial.map_sum]
  exact Finset.sum_congr rfl fun a ha => h a ha R S f x

theorem aux_decl_100 {α : Type} (s : Finset α) {E : α → polyDef_54 ι} (h : ∀ a ∈ s, AuxNs5742 (E a)) :
    AuxNs5742 fun R _ x => ∏ a ∈ s, E a R x := by
  intro R S _ _ f x
  rw [Polynomial.map_prod]
  exact Finset.prod_congr rfl fun a ha => h a ha R S f x

theorem aux_lem_224 (h : AuxNs5742 E) : AuxNs5742 fun R _ x => Polynomial.derivative (E R x) := by
  intro R S _ _ f x
  simp only [h R S f x, Polynomial.derivative_map]

theorem aux_decl_624 (h : AuxNs5742 E) : AuxNs5742 fun R _ x => aux_sym_5167.aux_sym_3096.aux_decl_624 (E R x) := by
  intro R S _ _ f x
  simp only [h R S f x, eq_of_poly_ring_hom_lem_60]

theorem aux_decl_499 (h : AuxNs5742 E) (h' : AuxNs5742 E') : AuxNs5742 fun R _ x => aux_sym_5167.aux_sym_3096.aux_decl_499 (E R x) (E' R x) := by
  intro R S _ _ f x
  simp only [h R S f x, h' R S f x, eq_of_poly_ring_hom_lem_55]

theorem aux_decl_533 {E'' : polyDef_54 ι} (h : AuxNs5742 E) (h' : AuxNs5742 E') (h'' : AuxNs5742 E'') :
    AuxNs5742 fun R _ x => aux_sym_5167.aux_sym_3096.aux_decl_533 (E R x) (E' R x) (E'' R x) := by
  intro R S _ _ f x
  simp only [h R S f x, h' R S f x, h'' R S f x, of_poly_ring_hom_lem_12]

theorem of_poly_lem_4 (h : AuxNs5742 E) (h' : AuxNs5742 E') (hm : ∀ (R : Type) [CommRing R] (x : ι → R), (E' R x).Monic) :
    AuxNs5742 fun R _ x => E R x %ₘ E' R x := by
  intro R S _ _ f x
  simp only [h R S f x, h' R S f x, Polynomial.map_modByMonic _ (hm R x)]

theorem of_poly_lem_8 (h : AuxNs5742 E) (h' : AuxNs5742 E') (hm : ∀ (R : Type) [CommRing R] (x : ι → R), (E' R x).Monic) :
    AuxNs5742 fun R _ x => E R x /ₘ E' R x := by
  intro R S _ _ f x
  simp only [h R S f x, h' R S f x, Polynomial.map_divByMonic _ (hm R x)]

private theorem eq_of_poly_ring_hom_lem_8 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (p : R[X][Y]) :
    Bivariate.swap (p.map (mapRingHom f)) = (Bivariate.swap p).map (mapRingHom f) := by
  induction p using Polynomial.induction_on' with
  | add p p' hp hp' => simp only [Polynomial.map_add, map_add, hp, hp']
  | monomial n q =>
    induction q using Polynomial.induction_on' with
    | add q q' hq hq' => simp only [Polynomial.map_add, map_add, hq, hq']
    | monomial m r => simp [Polynomial.map_monomial, Bivariate.swap_monomial_monomial]

theorem swap (h : AuxNs5742 E) : AuxNs5742 fun R _ x => Bivariate.swap (E R x) := by
  intro R S _ _ f x
  simp only [h R S f x, eq_of_poly_ring_hom_lem_8]

theorem coeff_lem_58 (h : AuxNs5742 E) (j : ℕ) : AuxNs5742 fun R _ x => C ((E R x).coeff j) := by
  intro R S _ _ f x
  simp [h R S f x, Polynomial.coeff_map]

theorem coeff (h : AuxNs5742 E) (i j : ℕ) : AuxNs5742 fun R _ x => C (C (((E R x).coeff j).coeff i)) := by
  intro R S _ _ f x
  simp [h R S f x, Polynomial.coeff_map]

theorem aux_decl_762 {d : ℕ} (l : auxDef_43 d → ι) : AuxNs5742 fun _ _ x => aux_sym_5167.aux_sym_3096.aux_decl_762 fun q => x (l q) := by
  intro R S _ _ f x
  exact eq_of_ring_hom_lem_62 f _

theorem aux_decl_641 {d : ℕ} (l : auxDef_43 d → ι) :
    AuxNs5742 fun _ _ x => aux_sym_5167.aux_sym_3096.aux_decl_641 fun q => x (l q) := by
  intro R S _ _ f x
  exact eq_of_ring_hom_lem_12 f _

theorem aux_decl_703 (n : ℕ) (a : Fin (n + 1) × Fin (n - 1)) :
    AuxNs5742 (ι := ι) fun R _ _ => aux_sym_5167.aux_sym_3096.aux_decl_703 R n a := by
  intro R S _ _ f x
  simp [aux_sym_5167.aux_sym_3096.aux_decl_703, Polynomial.map_monomial]

theorem comp (h : AuxNs5742 E) (j : ι → ι') : AuxNs5742 fun R _ x => E R fun l => x (j l) := by
  intro R S _ _ f x
  exact h R S f fun l => x (j l)

private theorem mvpoly_aeval_eq_lem_96 (h : AuxNs5742 E) (R : Type) [CommRing R] (x : ι → R) :
    E R x = (E (MvPolynomial ι ℤ) MvPolynomial.X).map (mapRingHom (MvPolynomial.aeval x).toRingHom) := by
  have hx : (fun l => (MvPolynomial.aeval x).toRingHom (MvPolynomial.X l : MvPolynomial ι ℤ)) = x := funext fun l => by
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_X]
  have := h (MvPolynomial ι ℤ) R (MvPolynomial.aeval x).toRingHom MvPolynomial.X
  rwa [hx] at this

end AuxNs5742

namespace aux_sym_223

variable {P Q : auxDef_1684 ι} {E E' : polyDef_54 ι}

theorem congr (h : aux_sym_223 P) (hPQ : ∀ (R : Type) [CommRing R] (x : ι → R), P R x ↔ Q R x) : aux_sym_223 Q := by
  obtain ⟨I, hI⟩ := h
  exact ⟨I, fun R _ x => (hPQ R x).symm.trans (hI R x)⟩

theorem aux_eq_zero_lem_13 (h : AuxNs5742 E) : aux_sym_223 fun R _ x => E R x = 0 := by
  refine of_mvpoly_aeval_lem_17 (Set.range fun p : ℕ × ℕ => ((E (MvPolynomial ι ℤ) MvPolynomial.X).coeff p.2).coeff p.1)
    fun R _ x => ?_
  rw [h.mvpoly_aeval_eq_lem_96 R x, Set.forall_mem_range]
  constructor
  · intro hE p
    have := congrArg (fun u : R[X][Y] => (u.coeff p.2).coeff p.1) hE
    simpa [Polynomial.coeff_map] using this
  · intro hE
    ext j i
    simpa [Polynomial.coeff_map] using hE (i, j)

theorem eq (h : AuxNs5742 E) (h' : AuxNs5742 E') : aux_sym_223 fun R _ x => E R x = E' R x :=
  (aux_eq_zero_lem_13 (h.aux_sym_60 h')).congr fun _ _ _ => sub_eq_zero

theorem aeval_of_mvpoly_lem (q q' : MvPolynomial ι ℤ) :
    aux_sym_223 fun _ _ x => MvPolynomial.aeval x q = MvPolynomial.aeval x q' :=
  of_mvpoly_aeval_lem_17 {q - q'} fun _ _ x => by simp [sub_eq_zero]

theorem aux_sym_148 (h : AuxNs5742 E) (h' : AuxNs5742 E') (hm : ∀ (R : Type) [CommRing R] (x : ι → R), (E R x).Monic) :
    aux_sym_223 fun R _ x => E R x ∣ E' R x :=
  (aux_eq_zero_lem_13 (h'.of_poly_lem_4 h hm)).congr fun R _ x => Polynomial.modByMonic_eq_zero_iff_dvd (hm R x)

theorem aux_decl_400 (h : aux_sym_223 P) (h' : aux_sym_223 Q) : aux_sym_223 fun R _ x => P R x ∧ Q R x := by
  obtain ⟨I, hI⟩ := h
  obtain ⟨J, aux_sym_5952⟩ := h'
  refine of_mvpoly_aeval_lem_17 ((I : Set (MvPolynomial ι ℤ)) ∪ J) fun R _ x => ?_
  rw [hI R x, aux_sym_5952 R x]
  simp only [Set.mem_union, SetLike.mem_coe]
  exact ⟨fun hx q hq => hq.elim (hx.1 q) (hx.2 q), fun hx => ⟨fun q hq => hx q (.inl hq), fun q hq => hx q (.inr hq)⟩⟩

theorem forall' {α : Sort*} {P : α → auxDef_1684 ι} (h : ∀ a, aux_sym_223 (P a)) : aux_sym_223 fun R _ x => ∀ a, P a R x := by
  choose I hI using h
  refine of_mvpoly_aeval_lem_17 (⋃ a, (I a : Set (MvPolynomial ι ℤ))) fun R _ x => ?_
  simp only [hI _ R x, Set.mem_iUnion, SetLike.mem_coe]
  exact ⟨fun hx q ⟨a, hq⟩ => hx a q hq, fun hx a q hq => hx q ⟨a, hq⟩⟩

theorem comp (h : aux_sym_223 P) (j : ι → ι') : aux_sym_223 fun R _ x => P R fun l => x (j l) := by
  obtain ⟨I, hI⟩ := h
  refine of_mvpoly_aeval_lem_17 (MvPolynomial.rename j '' (I : Set (MvPolynomial ι ℤ))) fun R _ x => ?_
  rw [hI R, Set.forall_mem_image]
  simp only [MvPolynomial.aeval_rename, SetLike.mem_coe]
  rfl

theorem map (h : aux_sym_223 P) {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) {x : ι → R} (hx : P R x) :
    P S fun l => f (x l) := by
  obtain ⟨I, hI⟩ := h
  refine (hI S _).mpr fun q hq => ?_
  rw [← aux_sym_4266, (hI R x).mp hx q hq, map_zero]

theorem of_ring_hom_lem_44 (h : aux_sym_223 P) {R Ω : Type} [CommRing R] {S : Ω → Type} [∀ o, CommRing (S o)]
    (f : ∀ o, R →+* S o) (hf : ∀ r, (∀ o, f o r = 0) → r = 0) {x : ι → R} (hx : ∀ o, P (S o) fun l => f o (x l)) :
    P R x := by
  obtain ⟨I, hI⟩ := h
  refine (hI R x).mpr fun q hq => hf _ fun o => ?_
  rw [aux_sym_4266]
  exact (hI (S o) _).mp (hx o) q hq

theorem aux_lem_441 {α : Type} [DecidableEq α] {d : ℕ} (l : α → auxDef_43 d → ι) {v : α → polyDef_54 ι}
    (h : ∀ a, AuxNs5742 (v a)) : aux_sym_223 fun R _ x => AuxNs4957 (fun a q => x (l a q)) fun a => v a R x := by
  refine forall' fun a => forall' fun b => ?_
  have hE : AuxNs5742 fun R _ x =>
      ∑ q : auxDef_43 d, C (C (x (l a q))) * C (C (((v b R x).coeff q.1.2.val).coeff q.1.1.val)) :=
    AuxNs5742.aux_sym_39 _ fun q _ => (AuxNs5742.aux_sym_353 _).mul ((h b).coeff _ _)
  refine (eq hE (AuxNs5742.natCast (if a = b then 1 else 0))).congr fun R _ x => ?_
  have hc : (((if a = b then 1 else 0 : ℕ)) : R[X][Y]) = C (C (if a = b then 1 else 0)) := by
    split_ifs <;> simp
  simp only [← map_mul, ← map_sum, hc, C_inj]
  rfl

end aux_sym_223

end aux_sym_5167.aux_sym_3096
