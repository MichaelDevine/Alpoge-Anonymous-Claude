import Proofs.MvPolynomial.MvpolyPolyMatrix244
import Proofs.MvPolynomial.MvpolyPolyPowerSeries20

set_option autoImplicit false
set_option linter.style.haveILetI false
noncomputable section
namespace aux_sym_6671.AuxNs2111.AuxNs176
open Matrix MvPolynomial AuxNs6498 IsLocalRing
attribute [local instance 10000] Ring.toIntAlgebra
variable {p : ℕ} {D : AuxStruct54} (C : D.AuxNs171) (w : aux_sym_360 p)

abbrev aux_sym_638 (y : aux_sym_3583 D.n ℝ) (i j : Fin (C.r 3)) : ℂ := C.θ 3 y j / C.θ 3 y i
def U (h : MvPolynomial (Fin (C.r 3)) ℤ) (y : aux_sym_3583 D.n ℝ) : Prop := ∃ i, AuxStruct76 w C i y ∧ w.V.valuation (aeval (aux_sym_638 C y i) h) = 1
def aux_sym_3628 (y : aux_sym_3583 D.n ℝ) (v : Fin (C.r 3) → ℂ) : Prop := y ∈ D.X ∧ aux_sym_9078.aux_sym_5591 v (C.θ 3 y)
variable {C w}
theorem aux_decl_686 (z : w.V) : w.V.valuation z = 1 ↔ residue w.V z ≠ 0 :=
  (w.V.valuation_eq_one_iff z).symm.trans (residue_ne_zero_iff_isUnit z).symm
theorem aux_lem_21176 (z : w.V) : w.V.valuation z < 1 ↔ residue w.V z = 0 :=
  (w.V.valuation_lt_one_iff z).symm.trans (residue_eq_zero_iff z).symm
theorem aux_lem_31773 : residue w.V p = 0 := (aux_lem_21176 _).1 w.lt
theorem aeval_iff_of_mvpoly_lem_6 {y : aux_sym_3583 D.n ℝ} {i : Fin (C.r 3)} (c : AuxStruct76 w C i y) {k : ℕ} {h : MvPolynomial (Fin (C.r 3)) ℤ} (hh : h.IsHomogeneous k) :
    U C w h y ↔ w.V.valuation (aeval (aux_sym_638 C y i) h) = 1 := by
  refine ⟨fun ⟨i', c', e⟩ => ?_, fun e => ⟨i, c, e⟩⟩
  have a : aux_sym_638 C y i = fun j => aux_sym_638 C y i i' * aux_sym_638 C y i' j := funext fun j => by
    have := c'.2.1
    simp only [aux_sym_638]; field_simp
  have b : w.V.valuation (aux_sym_638 C y i i') = 1 := (w.V.valuation_eq_one_iff ⟨_, c.2.2.1 i'⟩).1
    (IsUnit.of_mul_eq_one ⟨_, c'.2.2.1 i⟩ (Subtype.ext ((congrFun a i).symm.trans (div_self c.2.1))))
  rw [a, aux_sym_5205 hh, map_mul, map_pow, b, e, one_pow, one_mul]
theorem aux_lem_14386 {y : aux_sym_3583 D.n ℝ} {i : Fin (C.r 3)} (u : U C w (X i) y) : AuxStruct76 w C i y := by
  obtain ⟨i', ⟨hy, n, m, T, hT, t⟩, e⟩ := u
  rw [aeval_X] at e
  have a : ∀ j, w.V.valuation (aux_sym_638 C y i j) = w.V.valuation (aux_sym_638 C y i' j) := fun j => by
    rw [← div_one (w.V.valuation (aux_sym_638 C y i' j)), ← e, ← map_div₀, div_div_div_cancel_right₀ n]
  refine ⟨hy, fun z => ?_, fun j => ?_, T, hT, fun j hj => (a j).trans (t j hj)⟩
  · simp [aux_sym_638, z] at e
  · rw [← w.V.valuation_le_one_iff, a, w.V.valuation_le_one_iff]; exact m j
theorem aux_sym_1377 {y : aux_sym_3583 D.n ℝ} {i : Fin (C.r 3)} (c : AuxStruct76 w C i y) : U C w (X i) y := ⟨i, c, by simp [aux_sym_638, c.2.1]⟩
theorem aux_lem_12438 {y : aux_sym_3583 D.n ℝ} (c : auxDef_8790 w C y) : aux_sym_5458 w C 3 0 y y := c.imp fun _ c => ⟨c, c, fun _ _ _ => by simp⟩
theorem aux_sym_3628.aux_decl_157 {y : aux_sym_3583 D.n ℝ} {i : Fin (C.r 3)} (h : y ∈ D.X) (n : C.θ 3 y i ≠ 0) : aux_sym_3628 C y (aux_sym_638 C y i) :=
  ⟨h, _, n, funext fun _ => (mul_div_cancel₀ _ n).symm⟩
theorem aux_sym_3628.aux_sym_10448 {y : aux_sym_3583 D.n ℝ} {v v'} {c : ℂ} (h : aux_sym_3628 C y v) (e : ∀ j, v j = c * v' j) : aux_sym_3628 C y v' := by
  obtain ⟨h, t, n, q⟩ := h
  have q' : C.θ 3 y = (t * c) • v' := funext fun j => by simp [q, e, mul_assoc]
  exact ⟨h, t * c, fun z => (C.base 3 three_pos dvd_rfl).1.model.ne y h (by rw [q', z, zero_smul]), q'⟩
theorem aux_sym_3628.aux_sym_5807 {y y' : aux_sym_3583 D.n ℝ} {v} (h : aux_sym_3628 C y v) (h' : aux_sym_3628 C y' v) : ∃ γ ∈ D.aux_sym_5807 3, y' = aux_sym_47 γ y := by
  obtain ⟨h, t, n, q⟩ := h
  obtain ⟨h', t', n', q'⟩ := h'
  exact ((C.base 3 three_pos dvd_rfl).1.sep y h y' h').1 ⟨t' / t, div_ne_zero n' n, by rw [q, q', smul_smul, div_mul_cancel₀ _ n]⟩
theorem aux_sym_3628.aux_sym_47 {y : aux_sym_3583 D.n ℝ} {v} (h : aux_sym_3628 C y v) {γ} (g : γ ∈ D.aux_sym_5807 3) : aux_sym_3628 C (aux_sym_47 γ y) v := by
  have m := (C.wf _ _ _ _ ((C.one y h.1 _ fun _ => γ.1).2 ⟨γ, g, rfl, fun _ _ _ _ => by simp⟩)).2.1
  obtain ⟨h, t, n, q⟩ := h
  obtain ⟨t', n', q'⟩ := ((C.base 3 three_pos dvd_rfl).1.sep y h _ m).2 ⟨γ, g, rfl⟩
  exact ⟨m, t' * t, mul_ne_zero n' n, by rw [q', q, smul_smul]⟩
theorem aux_sym_3628.aux_sym_6215 {y y' : aux_sym_3583 D.n ℝ} {v v'} (h : aux_sym_3628 C y v) (h' : aux_sym_3628 C y' v') {τ : ℂ ≃+* ℂ} (z : τ (C.ζ 3) = C.ζ 3)
    (e : ∀ j, τ (v j) = v' j) : ∃ u, C.AuxNs1714 τ y y' u := by
  obtain ⟨a, b⟩ := C.ex 3 τ three_pos dvd_rfl z
  obtain ⟨y₁, u, m, c⟩ := a y h.1
  obtain ⟨-, h₁, t₁⟩ := b y y₁ u m c
  obtain ⟨h, t, n, q⟩ := h
  obtain ⟨γ, g, rfl⟩ := (aux_sym_3628.aux_sym_10448 (C := C) (c := τ t) ⟨h₁, t₁⟩ fun j => by simp [q, e]).aux_sym_5807 h'
  exact ⟨_, C.mul _ _ _ _ _ _ _ m ((C.one y₁ h₁ _ fun _ => γ.1).2 ⟨γ, g, rfl, fun _ _ _ _ => by simp⟩)⟩
theorem aux_sym_3628.aux_decl_448 {y : aux_sym_3583 D.n ℝ} {v} (h : aux_sym_3628 C y v) (i j) : aux_sym_638 C y i j = v j / v i := by
  obtain ⟨-, t, n, q⟩ := h
  simp [aux_sym_638, q, mul_div_mul_left _ _ n]
variable {s : AuxNs38} {K : IntermediateField ℚ ℂ} {N : ℕ}
theorem ne_zero_of_ring_hom_complex_lem_5 {g : DerivationMatrixDetStruct C s K N} {x : g.R →+* ℂ} {y : aux_sym_3583 D.n ℝ} {E} (o : g.aux_sym_7508 x y E) :
    y ∈ D.X ∧ C.θ 3 y g.i ≠ 0 ∧ ∀ j, x (g.f j) = aux_sym_638 C y g.i j := by
  obtain ⟨hy, -, e, -⟩ := g.fr x y E o
  have n : C.θ 3 y g.i ≠ 0 := fun z => (C.base 3 three_pos dvd_rfl).1.model.ne y hy (funext fun j => by
    rw [← e, z, mul_zero]; rfl)
  exact ⟨hy, n, fun j => eq_div_of_mul_eq n (e j)⟩
theorem aux_lem_24538 {g : DerivationMatrixDetStruct C s K N} {x : g.R →+* ℂ} {y : aux_sym_3583 D.n ℝ} {E} (o : g.aux_sym_7508 x y E) : aux_sym_3628 C y fun j => x (g.f j) :=
  (funext (ne_zero_of_ring_hom_complex_lem_5 o).2.2).symm ▸ aux_sym_3628.aux_decl_157 (ne_zero_of_ring_hom_complex_lem_5 o).1 (ne_zero_of_ring_hom_complex_lem_5 o).2.1
theorem aux_sym_2446 {g : DerivationMatrixDetStruct C s K N} {x : g.R →+* w.V} {y : aux_sym_3583 D.n ℝ} {E} (o : g.aux_sym_7508 (w.V.subtype.comp x) y E) : AuxStruct76 w C g.i y := by
  obtain ⟨hy, n, e⟩ := ne_zero_of_ring_hom_complex_lem_5 o
  obtain ⟨T, hT, t⟩ := g.aux_sym_4076
  exact ⟨hy, n, fun j => (congrArg (· ∈ w.V) (e j)).mp (x (g.f j)).2, T, hT, fun j hj =>
    (congrArg w.V.valuation (e j)).symm.trans ((w.V.valuation_eq_one_iff _).1 ((t j hj).map x))⟩
variable [hp : Fact p.Prime]
abbrev aux_sym_8633 (p : ℕ) (R : Type) [CommRing R] : R →+* R ⧸ Ideal.span {(p : R)} := Ideal.Quotient.mk _
omit hp in
theorem aux_lem_436 {R : Type} [CommRing R] {r : R} : aux_sym_8633 p R r = 0 ↔ (p : R) ∣ r :=
  Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton
def aux_sym_7848 (p : ℕ) {R S : Type} [CommRing R] [CommRing S] (x : R →+* S) : R ⧸ Ideal.span {(p : R)} →+* S ⧸ Ideal.span {(p : S)} :=
  Ideal.Quotient.lift _ ((aux_sym_8633 p S).comp x) fun r hr => aux_lem_436.2 (by simpa using map_dvd x (Ideal.mem_span_singleton.1 hr))
theorem val {a : AuxStruct121 w C s 3} {i f} (c : AuxStruct9 a i f) {x y E} (o : a.aux_sym_7508 x y E) (h : MvPolynomial (Fin (C.r 3)) ℤ) :
    (x (aeval f h) : ℂ) = aeval (aux_sym_638 C y i) h :=
  (aeval_eq_of_mvpoly_ring_hom_lem_10 (w.V.subtype.comp x) f h).trans (congrArg (aeval · h) (funext (c x y E o).2))
def aux_sym_9773 (c a : AuxStruct121 w C s 3) (η : a.R →+* c.R) : Prop := ∀ x y E, c.aux_sym_7508 x y E → ∃ E', a.aux_sym_7508 (x.comp η) y E'
def aux_sym_1699 (a : AuxStruct121 w C s 3) (g : DerivationMatrixDetStruct C s K N) (j : g.R →+* a.R) : Prop :=
  ∀ x y E, a.aux_sym_7508 x y E → ∃ E', g.aux_sym_7508 (w.V.subtype.comp (x.comp j)) y E'
theorem aux_sym_1699.aux_sym_1184 {a : AuxStruct121 w C s 3} {g : DerivationMatrixDetStruct C s K N} {j : g.R →+* a.R} (h : aux_sym_1699 a g j) : AuxStruct9 a g.i fun l => j (g.f l) :=
  fun x y E o => (h x y E o).elim fun _ o => ⟨aux_sym_2446 o, (ne_zero_of_ring_hom_complex_lem_5 o).2.2⟩
theorem aux_sym_9773.aux_sym_1184 {c a : AuxStruct121 w C s 3} {η} (h : aux_sym_9773 c a η) {i f} (k : AuxStruct9 a i f) : AuxStruct9 c i fun l => η (f l) :=
  fun x y E o => (h x y E o).elim fun _ o => k _ _ _ o
theorem aux_sym_1588 {a : AuxStruct121 w C s 3} {i f} (c : AuxStruct9 a i f) {x y E} (o : a.aux_sym_7508 x y E) : aux_sym_3628 C y fun j => x (f j) :=
  (funext (c x y E o).2).symm ▸ aux_sym_3628.aux_decl_157 (c x y E o).1.1 (c x y E o).1.2.1
structure AuxNs573 (𝒢 : Set (DerivationMatrixDetStruct C s K N)) (𝔱 : aux_sym_5898 D.n) (𝒜 : Set (AuxStruct121 w C s 3)) : Prop where
  all : ∀ a ∈ 𝒜, ∀ x, ∃ y E, a.aux_sym_7508 x y E
  dom : ∀ a ∈ 𝒜, IsDomain (a.R ⧸ Ideal.span {(p : a.R)})
  aux_sym_1184 : ∀ a ∈ 𝒜, ∃ i f, AuxStruct9 a i f
  eta : ∀ a ∈ 𝒜, ∀ i f, AuxStruct9 a i f → ∃ h : (a.R ⧸ Ideal.span {(p : a.R)})ˣ,
    h.1 ∈ Subring.closure (Set.range fun j => aux_sym_8633 p a.R (f j)) ∧
      (Subring.closure (insert h⁻¹.1 (Set.range fun j => aux_sym_8633 p a.R (f j)))).subtype.Etale
  fin : ∃ 𝓕 ⊆ 𝒜, 𝓕.Finite ∧ ∀ y, auxDef_8790 w C y → ∃ a ∈ 𝓕, ∃ x E, a.aux_sym_7508 x y E
  aux_sym_7911 : ∀ y, auxDef_8790 w C y → ∃ a ∈ 𝒜, ∃ g ∈ 𝒢, ∃ j x E, aux_sym_1699 a g j ∧ a.aux_sym_7508 x y E
  aux_sym_9431 : ∀ k h h', h.IsHomogeneous k → h'.IsHomogeneous k → (∃ y, U C w h y) → (∃ y, U C w h' y) → ∃ y, U C w (h * h') y
  red : ∀ y y' i, AuxStruct76 w C i y → AuxStruct76 w C i y' → (∀ j, w.V.valuation (aux_sym_638 C y i j - aux_sym_638 C y' i j) < 1) → aux_sym_5458 w C 3 0 y y'
  meet : ∀ a ∈ 𝒜, ∀ b ∈ 𝒜, ∀ x x' y E E', a.aux_sym_7508 x y E → b.aux_sym_7508 x' y E' → ∃ c ∈ 𝒜, ∃ η η', aux_sym_9773 c a η ∧ aux_sym_9773 c b η'
  ord : ∃ a ∈ 𝒜, ∃ g ∈ 𝒢, ∃ ι φ δ j, aux_sym_1699 a g ι ∧ Lift a φ ∧ aux_sym_10430 D D (p ^ j) δ ∧ (∀ t ∈ 𝔱, δ *ᵥ t = t) ∧
    ∀ x y E, a.aux_sym_7508 x y E → ∃ γ ∈ D.aux_sym_5807 3, ∃ E', a.aux_sym_7508 (x.comp φ) (aux_sym_79 δ (aux_sym_47 γ y)) E'
  aux_sym_7063 : ∀ a ∈ 𝒜, ∀ x : a.R →+* ResidueField w.V, ∃ x' : a.R →+* w.V, (residue w.V).comp x' = x
variable {𝒢 : Set (DerivationMatrixDetStruct C s K N)} {𝔱 : aux_sym_5898 D.n} {𝒜 : Set (AuxStruct121 w C s 3)} (A : AuxNs573 𝒢 𝔱 𝒜) {a : AuxStruct121 w C s 3} (ha : a ∈ 𝒜)
include A ha
theorem AuxNs573.aux_sym_4091 {r : a.R} (n : ¬ (p : a.R) ∣ r) : ∃ x y E, a.aux_sym_7508 x y E ∧ w.V.valuation (x r) = 1 := by
  haveI := A.dom a ha
  haveI := aux_decl_91 w.V
  haveI : CharP (ResidueField w.V) p := (CharP.charP_iff_prime_eq_zero hp.out).2 (by rw [← map_natCast (residue w.V), aux_lem_31773])
  obtain ⟨f, e, -⟩ := a.aux_sym_4369
  obtain ⟨ψ, h⟩ := aux_sym_283 e (ResidueField w.V) (mt aux_lem_436.1 n)
  obtain ⟨x, hx⟩ := A.aux_sym_7063 a ha (ψ.comp (aux_sym_8633 p a.R))
  obtain ⟨y, E, o⟩ := A.all a ha x
  exact ⟨x, y, E, o, (aux_decl_686 _).2 (DFunLike.congr_fun hx r ▸ h)⟩
variable {i : Fin (C.r 3)} {f : Fin (C.r 3) → a.R} (c : AuxStruct9 a i f)
include c
theorem AuxNs573.aux_sym_62 : aux_sym_8633 p a.R (f i) = 1 := by
  rw [← sub_eq_zero, ← map_one (aux_sym_8633 p a.R), ← map_sub, aux_lem_436]
  by_contra n
  obtain ⟨x, y, E, o, e⟩ := A.aux_sym_4091 ha n
  have : x (f i) = 1 := Subtype.ext (((c x y E o).2 i).trans (div_self (c x y E o).1.2.1))
  simp [this] at e
theorem AuxNs573.aux_sym_60 {h : MvPolynomial (Fin (C.r 3)) ℤ} (n : ¬ ∃ y, U C w h y) : (p : a.R) ∣ aeval f h := by_contra fun m => by
  obtain ⟨x, y, E, o, e⟩ := A.aux_sym_4091 ha m
  exact n ⟨y, i, (c x y E o).1, val c o h ▸ e⟩
theorem AuxNs573.aux_sym_407 {k : ℕ} {h : MvPolynomial (Fin (C.r 3)) ℤ} (hh : h.IsHomogeneous k) : (p : a.R) ∣ aeval f h ↔ ¬ ∃ y, U C w h y := by
  refine ⟨fun d ⟨y₀, u₀⟩ => ?_, A.aux_sym_60 ha c⟩
  obtain ⟨𝓕, aux_sym_6682, aux_sym_4494, aux_sym_3836⟩ := A.fin
  let J := fun (b : AuxStruct121 w C s 3) (h : MvPolynomial (Fin (C.r 3)) ℤ) => ∃ i f, AuxStruct9 b i f ∧ (p : b.R) ∣ aeval f h
  have key : ∀ b ∈ 𝒜, J b h ∨ ∃ k h, IsHomogeneous h k ∧ J b h ∧ ∃ y, U C w h y := fun b hb => by
    refine or_iff_not_imp_right.2 fun n => ?_
    obtain ⟨i', f', c'⟩ := A.aux_sym_1184 b hb
    haveI := A.dom a ha
    haveI := A.dom b hb
    obtain ⟨_, e, -⟩ := a.aux_sym_4369
    obtain ⟨_, e', -⟩ := b.aux_sym_4369
    refine ⟨i', f', c', aux_lem_436.1 ((aeval_eq_of_mvpoly_ring_hom_lem_10 _ _ _).trans (dim e e' (aux_lem_20754 (A.eta a ha i f c)) (A.aux_sym_62 ha c) (fun k P hP z => ?_) hh
      ((aeval_eq_of_mvpoly_ring_hom_lem_10 _ _ _).symm.trans (aux_lem_436.2 d))))⟩
    exact (aeval_eq_of_mvpoly_ring_hom_lem_10 _ _ _).symm.trans (aux_lem_436.2 (A.aux_sym_60 ha c fun u => n ⟨k, P, hP, ⟨i', f', c', aux_lem_436.1 ((aeval_eq_of_mvpoly_ring_hom_lem_10 _ _ _).trans z)⟩, u⟩))
  have : ∃ k h, IsHomogeneous h k ∧ (∀ b ∈ 𝓕, J b h) ∧ ∃ y, U C w h y := by
    clear aux_sym_3836
    induction 𝓕, aux_sym_4494 using Set.Finite.induction_on with
    | empty => exact ⟨k, h, hh, fun _ => False.elim, y₀, u₀⟩
    | @insert b 𝓕 _ _ ih =>
      obtain ⟨k₁, h₁, a₁, b₁, y₁, i₁, c₁, u₁⟩ := ih ((Set.subset_insert _ _).trans aux_sym_6682)
      obtain ⟨k₂, h₂, a₂, b₂, y₂, i₂, c₂, aux_sym_2424⟩ := (key b (aux_sym_6682 (Set.mem_insert _ _))).elim (fun j => ⟨k, h, hh, j, y₀, u₀⟩) id
      have t₁ := a₁.mul (isHomogeneous_X_pow (R := ℤ) i₁ k₂)
      have t₂ := (isHomogeneous_X_pow (R := ℤ) i₂ k₁).mul a₂
      refine ⟨_, _, t₁.mul t₂, fun b' hb' => ?_, A.aux_sym_9431 _ _ _ t₁ t₂ ⟨y₁, i₁, c₁, by simp [aux_sym_638, c₁.2.1, u₁]⟩
        ⟨y₂, i₂, c₂, by simp [aux_sym_638, c₂.2.1, aux_sym_2424]⟩⟩
      rcases hb' with rfl | hb'
      · obtain ⟨i, f, c, d⟩ := b₂
        exact ⟨i, f, c, by simp only [map_mul]; exact (d.mul_left _).mul_left _⟩
      · obtain ⟨i, f, c, d⟩ := b₁ b' hb'
        exact ⟨i, f, c, by simp only [map_mul]; exact (d.mul_right _).mul_right _⟩
  obtain ⟨k, h, hh, j, y, u⟩ := this
  obtain ⟨b, hb, x, E, o⟩ := aux_sym_3836 y (u.imp fun _ => And.left)
  obtain ⟨i, f, c, r, d⟩ := j b hb
  have := (aeval_iff_of_mvpoly_lem_6 (c x y E o).1 hh).1 u
  rw [← val c o, aux_decl_686, d, map_mul, map_natCast, map_mul, aux_lem_31773, zero_mul] at this
  exact this rfl
theorem AuxNs573.aux_sym_35 {x y E} (o : a.aux_sym_7508 x y E) (σ : w.V →+* w.V) (n : ∀ z : w.V, w.V.valuation (z - σ z : ℂ) < 1)
    (e : ∀ j, σ (x (f j)) = x (f j)) : σ.comp x = x := by
  obtain ⟨y', E', o'⟩ := A.all a ha (σ.comp x)
  obtain ⟨γ, g, q⟩ := (aux_sym_1588 c o').aux_sym_5807 (v := fun j => σ (x (f j))) (by simpa only [e] using aux_sym_1588 c o)
  refine ((a.aux_sym_8326 x y E o y).1 (aux_lem_12438 (a.fr x y E o).1)).unique ⟨⟨E' * γ⁻¹.1.map (Int.castRingHom ℂ),
    ((a.fr _ _ _ o').2.2 _ _).2 ⟨γ, g, q, ?_⟩⟩, fun _ => n _⟩ ⟨⟨E, o⟩, fun _ => by simp⟩
  show E' * γ⁻¹.1.map (Int.castRingHom ℂ) * γ.1.map (Int.castRingHom ℂ) = E'
  rw [Matrix.mul_assoc, ← Matrix.map_mul, γ.inv_mul, Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_one]
omit c
theorem AuxNs573.of_ring_hom_lem_32 (k : ℕ) {r : a.R} (h : ∀ x : a.R →+* w.V, (p : w.V) ^ k ∣ x r) : (p : a.R) ^ k ∣ r := by
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨r, rfl⟩ := ih fun x => (pow_dvd_pow _ k.le_succ).trans (h x)
    refine pow_succ (p : a.R) k ▸ mul_dvd_mul_left _ (by_contra fun n => ?_)
    obtain ⟨x, -, -, -, e⟩ := A.aux_sym_4091 ha n
    have := h x
    rw [map_mul, map_pow, map_natCast, pow_succ, mul_dvd_mul_iff_left (pow_ne_zero _ (Nat.cast_ne_zero.2 hp.out.ne_zero))] at this
    obtain ⟨z, q⟩ := this
    rw [aux_decl_686, q, map_mul, aux_lem_31773, zero_mul] at e
    exact e rfl
theorem AuxNs573.aux_sym_4369 {b : AuxStruct121 w C s 3} (hb : b ∈ 𝒜) {η} (h : aux_sym_9773 b a η) : (aux_sym_7848 p η).Etale := by
  obtain ⟨i, f, c⟩ := A.aux_sym_1184 a ha
  refine aux_lem_14480 _ (of_subring_lem_15 (A.eta a ha i f c)) (of_subring_lem_15 (A.eta b hb i _ (h.aux_sym_1184 c))) fun P e => ?_
  obtain ⟨k, Q, hh, t⟩ := hom i P
  rw [← t _ _ (A.aux_sym_62 ha c), ← aeval_eq_of_mvpoly_ring_hom_lem_10] at e ⊢
  exact aux_lem_436.2 ((A.aux_sym_407 ha c hh).2 ((A.aux_sym_407 hb (h.aux_sym_1184 c) hh).1 (aeval_eq_of_mvpoly_ring_hom_lem_10 η f Q ▸ aux_lem_436.1 e)))
theorem AuxNs573.aux_sym_1126 {b : AuxStruct121 w C s 3} (hb : b ∈ 𝒜) : ∃ c ∈ 𝒜, ∃ η η', aux_sym_9773 c a η ∧ aux_sym_9773 c b η' := by
  obtain ⟨i, f, c⟩ := A.aux_sym_1184 a ha
  obtain ⟨i', f', c'⟩ := A.aux_sym_1184 b hb
  haveI := A.dom a ha
  haveI := A.dom b hb
  haveI := aux_decl_91 w.V
  haveI : CharP (ResidueField w.V) p := (CharP.charP_iff_prime_eq_zero hp.out).2 (by rw [← map_natCast (residue w.V), aux_lem_31773])
  let k := AlgebraicClosure (FractionRing (a.R ⧸ Ideal.span {(p : a.R)}))
  obtain ⟨ψ, aux_sym_9412⟩ : ∃ ψ : (a.R ⧸ Ideal.span {(p : a.R)}) →+* k, Function.Injective ψ := ⟨(algebraMap (FractionRing (a.R ⧸ Ideal.span {(p : a.R)})) k).comp
    (algebraMap _ _), fun _ _ h => IsFractionRing.injective (a.R ⧸ Ideal.span {(p : a.R)}) (FractionRing (a.R ⧸ Ideal.span {(p : a.R)}))
      ((algebraMap (FractionRing (a.R ⧸ Ideal.span {(p : a.R)})) k).injective h)⟩
  have key : ∀ n (h : MvPolynomial _ ℤ), h.IsHomogeneous n →
      (aeval (fun j => aux_sym_8633 p b.R (f' j)) h = 0 ↔ aeval (fun j => ψ (aux_sym_8633 p a.R (f j))) h = 0) := fun n h hh => by
    rw [← aeval_eq_of_mvpoly_ring_hom_lem_10, ← aeval_eq_of_mvpoly_ring_hom_lem_10 ψ, ← aeval_eq_of_mvpoly_ring_hom_lem_10, map_eq_zero_iff _ aux_sym_9412, aux_lem_436, aux_lem_436, A.aux_sym_407 ha c hh, A.aux_sym_407 hb c' hh]
  have n : ψ (aux_sym_8633 p a.R (f i')) ≠ 0 := by simpa [A.aux_sym_62 hb c'] using key 1 _ (isHomogeneous_X ℤ i')
  obtain ⟨ψ', e⟩ := ext (aux_lem_20754 (A.eta b hb i' f' c')) (fun j => (ψ (aux_sym_8633 p a.R (f i')))⁻¹ * ψ (aux_sym_8633 p a.R (f j))) fun P => by
    obtain ⟨k, h, hh, t⟩ := hom i' P
    rw [← t _ _ (A.aux_sym_62 hb c'), ← t _ (fun j => (ψ (aux_sym_8633 p a.R (f i')))⁻¹ * ψ (aux_sym_8633 p a.R (f j))) (inv_mul_cancel₀ n), aux_sym_5205 hh,
      key k h hh, mul_eq_zero, or_iff_right (pow_ne_zero _ (inv_ne_zero n))]
  obtain ⟨_, aux_sym_4369, -⟩ := a.aux_sym_4369
  obtain ⟨_, et', -⟩ := b.aux_sym_4369
  obtain ⟨χ, χ', r⟩ := aux_sym_8597 aux_sym_4369 et' ψ ψ' (ResidueField w.V)
  obtain ⟨x, hx⟩ := A.aux_sym_7063 a ha (χ.comp (aux_sym_8633 p a.R))
  obtain ⟨x', hx'⟩ := A.aux_sym_7063 b hb (χ'.comp (aux_sym_8633 p b.R))
  obtain ⟨y, E, o⟩ := A.all a ha x
  obtain ⟨y', E', o'⟩ := A.all b hb x'
  have r' : ∀ l, residue w.V (x (f l)) = residue w.V (x (f i')) * residue w.V (x' (f' l)) := fun l =>
    (DFunLike.congr_fun hx _).trans ((r _ _ _ (by rw [e, mul_inv_cancel_left₀ n])).trans
      (congrArg₂ _ (DFunLike.congr_fun hx _).symm (DFunLike.congr_fun hx' _).symm))
  have n' : residue w.V (x (f i')) ≠ 0 := left_ne_zero_of_mul (r' i ▸ (DFunLike.congr_fun hx (f i)).trans_ne (by
    rw [RingHom.comp_apply, A.aux_sym_62 ha c, map_one]; exact one_ne_zero))
  have ch : AuxStruct76 w C i' y := aux_lem_14386 ⟨i, (c x y E o).1, by rw [← val c o, aeval_X]; exact (aux_decl_686 _).2 n'⟩
  obtain ⟨x'', ⟨⟨E'', h_step_39265⟩, -⟩, -⟩ := (b.aux_sym_8326 x' y' E' o' y).1 (A.red y' y i' (c' x' y' E' o').1 ch fun j => by
    have := (aux_lem_21176 (x' (f' j) - ⟨_, ch.2.2.1 j⟩)).2 (by
      rw [map_sub, sub_eq_zero]
      refine mul_left_cancel₀ n' ?_
      rw [← r', ← map_mul]
      refine congrArg _ (Subtype.ext ?_)
      have := ch.2.1
      rw [MulMemClass.coe_mul, (c x y E o).2, (c x y E o).2]; field_simp)
    rwa [AddSubgroupClass.coe_sub, (c' x' y' E' o').2] at this)
  exact A.meet a ha b hb x x'' y E E'' o h_step_39265
theorem AuxNs573.aux_sym_192 (aux_sym_9957 : aux_sym_4504.auxDef_8135) {b : AuxStruct121 w C s 3} (hb : b ∈ 𝒜) {i f i' f'} (c : AuxStruct9 a i f) (c' : AuxStruct9 b i' f') {W k : Type}
    [CommRing W] [Field k] [IsAlgClosed k] (aux_sym_4323 : IsAdicComplete (Ideal.span {(p : W)}) W) (e : (W ⧸ Ideal.span {(p : W)}) ≃+* k)
    (x : a.R →+* W) (aux_sym_9412 : ∀ r, (p : W) ∣ x r → (p : a.R) ∣ r) :
    ∃ x' : b.R →+* W, (∀ r, (p : W) ∣ x' r → (p : b.R) ∣ r) ∧ ∀ l, x (f l) = x (f i') * x' (f' l) := by
  obtain ⟨d, hd, η, η', v, v'⟩ := A.aux_sym_1126 ha hb
  haveI := A.dom a ha
  haveI := A.dom b hb
  haveI := A.dom d hd
  obtain ⟨ψ, q, h_step_38899⟩ := aux_lem_10768 (A.aux_sym_4369 ha hd v) (e.toRingHom.comp (aux_sym_7848 p x)) (e.injective.comp ((injective_iff_map_eq_zero _).2 fun r h => by
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective r
    exact aux_lem_436.2 (aux_sym_9412 r (aux_lem_436.1 h))))
  have q' : ∀ r, aux_sym_8633 p W (x r) = e.symm (ψ (aux_sym_8633 p d.R (η r))) := fun r => e.eq_symm_apply.2 (DFunLike.congr_fun q (aux_sym_8633 p a.R r)).symm
  obtain ⟨φ, aux_sym_4369, aux_sym_8806⟩ := a.aux_sym_4369
  obtain ⟨ζ, ⟨aux_sym_7014, aux_sym_619⟩, -⟩ := aux_sym_9957 p _ d.R (fun i => η (a.t i)) ⟨d.aux_sym_6746, d.aux_sym_7045⟩ ⟨_, of_ring_hom_lem_235 aux_sym_4369 (A.aux_sym_4369 ha hd v), fun i => congrArg _ (aux_sym_8806 i)⟩
    W _ aux_sym_4323 (Ideal.mem_span_singleton_self _) ((e.symm.toRingHom.comp ψ).comp (aux_sym_8633 p d.R)) (fun i => x (a.t i)) fun i => q' _
  obtain rfl : ζ.comp η = x := (aux_sym_9957 p _ a.R a.t ⟨a.aux_sym_6746, a.aux_sym_7045⟩ a.aux_sym_4369 W _ aux_sym_4323 (Ideal.mem_span_singleton_self _) ((aux_sym_8633 p W).comp x)
    (fun i => x (a.t i)) fun _ => rfl).unique ⟨RingHom.ext fun r => (DFunLike.congr_fun aux_sym_7014 (η r)).trans (q' r).symm, aux_sym_619⟩ ⟨rfl, fun _ => rfl⟩
  refine ⟨ζ.comp η', fun r h => aux_lem_436.1 (injective_of_ring_hom_lem_2 (A.aux_sym_4369 hb hd v') (h_step_38899 (e.symm.injective ?_))), fun l => ?_⟩
  · rw [map_zero, map_zero, map_zero]
    exact (DFunLike.congr_fun aux_sym_7014 (η' r)).symm.trans (aux_lem_436.2 h)
  · refine (congrArg ζ (sub_eq_zero.1 ((aux_sym_158.1 d.aux_sym_7045).1 _ fun n => A.of_ring_hom_lem_32 hd n fun ξ => ?_))).trans (map_mul _ _ _)
    obtain ⟨y, E, o⟩ := A.all d hd ξ
    have := (v'.aux_sym_1184 c' ξ y E o).1.2.1
    rw [sub_zero, map_sub, map_mul, show ξ (η (f l)) = ξ (η (f i')) * ξ (η' (f' l)) from Subtype.ext (by
      rw [MulMemClass.coe_mul, (v.aux_sym_1184 c ξ y E o).2, (v.aux_sym_1184 c ξ y E o).2, (v'.aux_sym_1184 c' ξ y E o).2]; field_simp), sub_self]
    exact dvd_zero _
omit A ha hp in
theorem aux_sym_10342 (y : aux_sym_3583 D.n ℝ) : aux_sym_79 (D := D) (D' := D) 1 y = y := by
  rw [aux_sym_79, Matrix.map_one _ Rat.cast_zero Rat.cast_one, one_mulVec]
omit A ha in
theorem aux_sym_1979 (aux_sym_9957 : aux_sym_4504.auxDef_8135) (e : aux_sym_4504.aux_sym_6649 D C p)
    (aux_sym_7063 : ∀ a ∈ e.𝒜 3, ∀ x : a.R →+* ResidueField e.w.V, ∃ x' : a.R →+* e.w.V, (residue e.w.V).comp x' = x) :
    AuxNs573 e.𝒢 e.𝔱 (e.𝒜 3) := by
  have aux_sym_7136 : ∀ {c a : AuxStruct121 e.w C e.s 3} {η g}, Over c a η g 1 → aux_sym_9773 c a η := fun h x y E o =>
    let ⟨_, E', _, o', _⟩ := h.2.2.2 x y E o; ⟨E', aux_sym_10342 y ▸ o'⟩
  have un : ∀ {h y}, aux_sym_3254 e.w C (map (algebraMap ℤ _) h) y ↔ U C e.w h y := fun {h y} =>
    exists_congr fun i => and_congr_right fun _ => by rw [aeval_map_algebraMap]
  have ws : ∀ {h}, (∃ y, U C e.w h y) → ∃ y ∈ D.aux_sym_179 ⊤ D.y₀, aux_sym_3254 e.w C (map (algebraMap ℤ _) h) y := fun ⟨y, u⟩ =>
    ⟨y, ⟨u.elim fun _ c => c.1.1, (Pi.basisFun ℝ _).sum_repr (y - D.y₀) ▸ sum_mem fun i _ => Submodule.smul_mem _ _
      (Submodule.subset_span ⟨Pi.single i 1, trivial, funext fun j => by simp [aux_sym_8218, Pi.single_apply, apply_ite]⟩)⟩, un.2 u⟩
  have aux_sym_8265 : ∀ y, auxDef_8790 e.w C y → ∃ a ∈ e.𝒜 3, ∃ g ∈ e.𝒢, ∃ j x E, aux_sym_1699 a g j ∧ a.aux_sym_7508 x y E := fun y h => by
    obtain ⟨g, hg, x, E, o, m⟩ := e.aux_sym_7617.2.2.2.aux_sym_5928 p hp.out e.fix.1 e.w y h
    obtain ⟨a, ha, j, x', q, -, -, on⟩ := e.fld_1150.aux_sym_7911 g hg (x.codRestrict e.w.V m) y E o
    exact ⟨a, ha, g, hg, j, x', E, fun x y E o => ⟨E, (on x y E).1 o⟩, (on x' y E).2 (q.symm ▸ o)⟩
  refine ⟨e.fld_1150.all, fun a h => (e.fld_1150.phi _ a h).1, fun a h => (e.fld_1150.fn _ a h).imp fun _ => Exists.imp fun _ => And.left,
    e.fld_1150.eta _, e.fld_1150.fin 1 (Nat.coprime_one_left p), aux_sym_8265, fun k h h' a b c d => ?_,
    fun y y' i a b c => (e.aux_sym_9828.red y y').2 ⟨i, a, b, c⟩, fun a ha b hb x x' y E E' o o' => ?_, ?_, aux_sym_7063⟩
  · obtain ⟨_, α, -, -, -, -, u⟩ := e.aux_sym_9828.dense.1 k _ _ (a.map _) (b.map _) (ws c) (ws d)
    exact ⟨_, un.1 (by rwa [_root_.map_mul])⟩
  · obtain ⟨c, hc, η, η', _, _, _, v, v', -⟩ := e.fld_1150.meet _ a ha b hb x x' y E E' o o'
    exact ⟨c, hc, η, η', aux_sym_7136 v, aux_sym_7136 v'⟩
  obtain ⟨k, h, -, ⟨i, ch, -⟩, -⟩ := e.aux_sym_9828.aux_sym_6874.2
  obtain ⟨a, ha, g, hg, j, x, E, aux_sym_10943, on⟩ := aux_sym_8265 D.y₀ ⟨i, ch⟩
  haveI := (e.fld_1150.phi _ a ha).1
  haveI : CharP (a.R ⧸ Ideal.span {(p : a.R)}) p := (CharP.charP_iff_prime_eq_zero hp.out).2 (by
    rw [← map_natCast (aux_sym_8633 p a.R), aux_lem_436])
  obtain ⟨φ, ⟨q, -⟩, -⟩ := aux_sym_9957 p _ a.R a.t ⟨a.aux_sym_6746, a.aux_sym_7045⟩ a.aux_sym_4369 a.R _ a.aux_sym_7045 (Ideal.mem_span_singleton_self _)
    ((frobenius _ p).comp (Ideal.Quotient.mk _)) (fun i => a.t i ^ p) fun i => by simp [frobenius_def]
  have aux_sym_4565 : Lift a φ := fun f => Ideal.Quotient.eq.1 (by simpa [frobenius_def] using DFunLike.congr_fun q f)
  have h1 : D.Hom D 1 := ⟨fun x => by simp, fun y hy => (congrArg (· ∈ D.X) (aux_sym_10342 y)).mpr hy⟩
  have hk : aux_sym_10430 D D 1 1 := by
    refine ⟨one_pos, h1, 1, h1, mul_one _, mul_one _, fun i j => ⟨?_, ?_⟩⟩ <;> rw [one_apply] <;> split_ifs <;> simp
  obtain ⟨b, hb, η, c, x', φ', v, -, -, l', fl⟩ := e.fld_1150.can _ a ha φ x _ E aux_sym_4565 on
    (e.fld_1150.hs _ a ha φ 1 1 x E aux_sym_4565 (Nat.coprime_one_left p) hk ((aux_sym_10342 _).symm ▸ on))
  obtain ⟨⟨n, hn⟩, t, -⟩ := e.aux_sym_9828.aux_sym_7902
  refine ⟨b, hb, g, hg, η.comp j, φ', e.δ, n, fun x y E o => (aux_sym_7136 v x y E o).elim fun _ => aux_sym_10943 _ _ _, l', hn, t, fun x y E o => ?_⟩
  obtain ⟨γ, hγ, -, _, E', -, o', -⟩ := e.fld_1150.ord b hb φ' l' fl x y E o
  have : aux_sym_79 (D := D) (D' := D) (e.δ * aux_sym_3395 γ.1) y = aux_sym_79 (D := D) (D' := D) e.δ (aux_sym_47 γ y) := by
    rw [aux_sym_79, aux_sym_79, aux_sym_47, mulVec_mulVec]
    congr 1
    ext i j
    simp [mul_apply]
  exact ⟨γ, hγ, E', this ▸ o'⟩

end aux_sym_6671.AuxNs2111.AuxNs176
