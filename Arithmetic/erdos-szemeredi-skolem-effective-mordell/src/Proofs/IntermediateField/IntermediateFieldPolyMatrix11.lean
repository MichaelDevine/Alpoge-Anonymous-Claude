module
public import Proofs.Polynomial.PolyMatrixSubmoduleDefs
public import Proofs.IntermediateField.IntermediateFieldDerivationPolyEq7
public import Proofs.IntermediateField.IntermediateFieldMvpolyPolyInjective2

@[expose] public section

noncomputable section

open aux_sym_6463.V AuxNs4718 Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace aux_sym_5167.aux_sym_3096

universe u

variable {Ω : Type u} {B : Type} [CommRing B] {k K : Ω → Type} [∀ o, Field (k o)] [∀ o, IsAlgClosed (k o)]
  [∀ o, Field (K o)] [∀ o, Algebra (k o) (K o)] [∀ o, aux_sym_6047 (k o) (K o)] {σ : AuxNs38}

namespace AuxNs38

section Defs

variable (σ) (ev : ∀ o, B →+* k o) (ξ υ : ∀ o, K o) (G : σ.Γ → B[X][Y])

def AuxNs6811 (N : σ.aux_sym_4509 → B[X][Y]) : Prop :=
  ∀ o, σ.AuxStruct20 (ξ o) (υ o) (fun c => (G c).map (mapRingHom (ev o))) fun s => (N s).map (mapRingHom (ev o))

abbrev polyDef_112 (o : Ω) (w : ℕ) (u : B[X][Y]) : K o :=
  σ.polyDef_167 (ξ o) (υ o) (fun c => (G c).map (mapRingHom (ev o))) w (u.map (mapRingHom (ev o)))

def polyDef_25 (w : ℕ) (u : B[X][Y]) : Prop :=
  AuxNs5989 (w * σ.auxDef_1669 ^ 2) u ∧ ∀ o, σ.polyDef_112 ev ξ υ G o w u ∈ submoduleDef_147 (k o) (ξ o) w

end Defs

variable [∀ o, CharZero (k o)] {ev : ∀ o, B →+* k o} {ξ υ : ∀ o, K o} {G : σ.Γ → B[X][Y]} {N : σ.aux_sym_4509 → B[X][Y]}

private def polyDef_209 {R : Type} [CommRing R] (G : σ.Γ → R[X][Y]) (N : σ.aux_sym_4509 → R[X][Y]) (c : σ.Γ) (w : ℕ) :
    R[X][Y] :=
  (N (σ.s c 0) ^ (σ.auxDef_1669 + 2) * σ.polyDef_147 G N c ^ σ.auxDef_1669) ^ w

private def polyDef_100 {R : Type} [CommRing R] (G : σ.Γ → R[X][Y]) (N : σ.aux_sym_4509 → R[X][Y]) (c : σ.Γ) (w : ℕ) :
    R[X][Y] :=
  (σ.polyDef_168 G N c * derivative (G σ.aux_decl_918) ^ (σ.auxDef_1669 - 1)) ^ w

private theorem of_poly_ring_hom_lem_29 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (G : σ.Γ → R[X][Y])
    (N : σ.aux_sym_4509 → R[X][Y]) (c : σ.Γ) (w : ℕ) :
    (polyDef_209 G N c w).map (mapRingHom f) =
      polyDef_209 (fun c => (G c).map (mapRingHom f)) (fun s => (N s).map (mapRingHom f)) c w := by
  simp only [polyDef_209, Polynomial.map_pow, Polynomial.map_mul, of_poly_ring_hom_lem_34]

private theorem of_poly_ring_hom_lem_32 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (G : σ.Γ → R[X][Y])
    (N : σ.aux_sym_4509 → R[X][Y]) (c : σ.Γ) (w : ℕ) :
    (polyDef_100 G N c w).map (mapRingHom f) =
      polyDef_100 (fun c => (G c).map (mapRingHom f)) (fun s => (N s).map (mapRingHom f)) c w := by
  simp only [polyDef_100, Polynomial.map_pow, Polynomial.map_mul, of_poly_ring_hom_lem_7, Polynomial.derivative_map]

private theorem iff_of_poly_lem_11 {R : Type} [CommRing R] (G : σ.Γ → R[X][Y]) (N : σ.aux_sym_4509 → R[X][Y])
    (c : σ.Γ) (w : ℕ) (u u' : R[X][Y]) : σ.AuxNs260 G N c w u u' ↔
      G σ.aux_decl_918 ∣ u * polyDef_209 G N c w - σ.auxDef_9070 N c (w * σ.auxDef_1669 ^ 2) u' * polyDef_100 G N c w :=
  Iff.rfl

private def polyMatrixLinearMapDef_2 {R : Type} [CommRing R] (N : σ.aux_sym_4509 → R[X][Y]) (c : σ.Γ) (d : ℕ) (r : R[X][Y]) :
    R[X][Y] →ₗ[R] R[X][Y] where
  toFun q := σ.auxDef_9070 N c d q * r
  map_add' q q' := by
    have := sum_eq_of_poly_finset_lem_3 (S := R[X][Y]) Finset.univ d (fun _ : Fin 2 => (1 : R)) ![q, q']
      (N (σ.s c 0)) (N (σ.s c 1)) (N (σ.s c 2))
    simp only [Fin.sum_univ_two, one_smul, Matrix.cons_val_zero, Matrix.cons_val_one] at this
    simp only [auxDef_9070, this, add_mul]
  map_smul' b q := by
    have := sum_eq_of_poly_finset_lem_3 (S := R[X][Y]) {()} d (fun _ => b) (fun _ => q)
      (N (σ.s c 0)) (N (σ.s c 1)) (N (σ.s c 2))
    simp only [Finset.sum_singleton] at this
    simp only [auxDef_9070, this, RingHom.id_apply, smul_mul_assoc]

private theorem of_poly_ring_hom_lem_37 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (N : σ.aux_sym_4509 → R[X][Y])
    (c : σ.Γ) (d : ℕ) (r q : R[X][Y]) :
    (polyMatrixLinearMapDef_2 N c d r q).map (mapRingHom f) =
      polyMatrixLinearMapDef_2 (fun s => (N s).map (mapRingHom f)) c d (r.map (mapRingHom f)) (q.map (mapRingHom f)) := by
  change (σ.auxDef_9070 N c d q * r).map (mapRingHom f) =
    σ.auxDef_9070 (fun s => (N s).map (mapRingHom f)) c d (q.map (mapRingHom f)) * r.map (mapRingHom f)
  rw [Polynomial.map_mul, of_poly_ring_hom_lem_16]

private theorem eq_of_poly_lem_269 {R : Type} [CommRing R] (N : σ.aux_sym_4509 → R[X][Y]) (c : σ.Γ) (d : ℕ)
    (r q : R[X][Y]) : polyMatrixLinearMapDef_2 N c d r q = σ.auxDef_9070 N c d q * r :=
  rfl

private theorem of_poly_ring_hom_lem_6 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) {G : σ.Γ → R[X][Y]}
    {N : σ.aux_sym_4509 → R[X][Y]} {c : σ.Γ} {w : ℕ} {u u' : R[X][Y]} (hT : σ.AuxNs260 G N c w u u') :
    σ.AuxNs260 (fun c => (G c).map (mapRingHom f)) (fun s => (N s).map (mapRingHom f)) c w
      (u.map (mapRingHom f)) (u'.map (mapRingHom f)) := by
  rw [iff_of_poly_lem_11] at hT ⊢
  have := Polynomial.map_dvd (mapRingHom f) hT
  rwa [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_mul, of_poly_ring_hom_lem_29, of_poly_ring_hom_lem_32, ← of_poly_ring_hom_lem_16] at this

private abbrev auxDef_9549 {J : Type} (w : J → ℕ) (n : ℕ) : Type := Σ j, Bool × auxDef_43 (w j * n ^ 2)

private def auxDef_11515 {R : Type} [CommRing R] {J : Type} {w : J → ℕ} {n : ℕ} (t : auxDef_9549 w n → R) (j : J)
    (b : Bool) : R[X][Y] :=
  aux_decl_762 fun q => t ⟨j, b, q⟩

private def polyOptionDef_2 {R : Type} [CommRing R] (G : σ.Γ → R[X][Y]) (N : σ.aux_sym_4509 → R[X][Y]) {J : Type} [DecidableEq J]
    (w : J → ℕ) (m : J → R[X][Y]) : Option J → auxDef_9549 w σ.auxDef_1669 → R[X][Y]
  | none, ⟨j, false, q⟩ => m j * monomial q.1.2.val (monomial q.1.1.val 1)
  | none, ⟨_, true, _⟩ => 0
  | some j, ⟨j', false, q⟩ =>
    if j' = j then monomial q.1.2.val (monomial q.1.1.val 1) * polyDef_209 G N (σ.base 1) (w j') else 0
  | some j, ⟨j', true, q⟩ => if j' = j then
      -polyMatrixLinearMapDef_2 N (σ.base 1) (w j' * σ.auxDef_1669 ^ 2) (polyDef_100 G N (σ.base 1) (w j'))
        (monomial q.1.2.val (monomial q.1.1.val 1)) else 0

private theorem eq_of_poly_ring_hom_lem_48 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (G : σ.Γ → R[X][Y])
    (N : σ.aux_sym_4509 → R[X][Y]) {J : Type} [DecidableEq J] (w : J → ℕ) (m : J → R[X][Y]) (e : Option J)
    (l : auxDef_9549 w σ.auxDef_1669) :
    (polyOptionDef_2 G N w m e l).map (mapRingHom f) = polyOptionDef_2 (fun c => (G c).map (mapRingHom f))
      (fun s => (N s).map (mapRingHom f)) w (fun j => (m j).map (mapRingHom f)) e l := by
  obtain ⟨j', b, q⟩ := l
  cases e <;> cases b <;> simp only [polyOptionDef_2] <;> (try split_ifs) <;>
    simp [of_poly_ring_hom_lem_29, of_poly_ring_hom_lem_32, of_poly_ring_hom_lem_37, Polynomial.map_mul, Polynomial.map_neg]

private theorem sum_eq_of_poly_lem_2 {R : Type} [CommRing R] (G : σ.Γ → R[X][Y]) (N : σ.aux_sym_4509 → R[X][Y]) {J : Type}
    [Fintype J] [DecidableEq J] (w : J → ℕ) (m : J → R[X][Y]) (t : auxDef_9549 w σ.auxDef_1669 → R) :
    ∑ l, t l • polyOptionDef_2 G N w m none l = ∑ j, m j * auxDef_11515 t j false := by
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_prod_type, Fintype.sum_bool, auxDef_11515, poly_sum_eq_lem, Finset.mul_sum]
  simp [polyOptionDef_2]

private theorem sum_eq_of_poly_lem_5 {R : Type} [CommRing R] (G : σ.Γ → R[X][Y]) (N : σ.aux_sym_4509 → R[X][Y]) {J : Type}
    [Fintype J] [DecidableEq J] (w : J → ℕ) (m : J → R[X][Y]) (t : auxDef_9549 w σ.auxDef_1669 → R) (j : J) :
    ∑ l, t l • polyOptionDef_2 G N w m (some j) l = auxDef_11515 t j false * polyDef_209 G N (σ.base 1) (w j) -
      polyMatrixLinearMapDef_2 N (σ.base 1) (w j * σ.auxDef_1669 ^ 2) (polyDef_100 G N (σ.base 1) (w j)) (auxDef_11515 t j true) := by
  rw [Fintype.sum_sigma, Finset.sum_eq_single j]
  · rw [Fintype.sum_prod_type, Fintype.sum_bool, auxDef_11515, auxDef_11515, poly_sum_eq_lem, poly_sum_eq_lem,
      map_sum, Finset.sum_mul]
    simp [polyOptionDef_2, Finset.sum_neg_distrib]
    abel
  · intro j' _ hj
    rw [Fintype.sum_prod_type, Fintype.sum_bool]
    simp [polyOptionDef_2, hj]
  · simp

private theorem sum_iff_of_poly_lem_2 {R : Type} [CommRing R] (G : σ.Γ → R[X][Y]) (N : σ.aux_sym_4509 → R[X][Y])
    {J : Type} [Fintype J] [DecidableEq J] (w : J → ℕ) (m : J → R[X][Y]) (t : auxDef_9549 w σ.auxDef_1669 → R)
    (j : J) :
    σ.AuxNs260 G N (σ.base 1) (w j) (auxDef_11515 t j false) (auxDef_11515 t j true) ↔
      G σ.aux_decl_918 ∣ ∑ l, t l • polyOptionDef_2 G N w m (some j) l := by
  rw [sum_eq_of_poly_lem_5, iff_of_poly_lem_11, eq_of_poly_lem_269]

section Field

variable {k₀ K₀ : Type} [Field k₀] [Field K₀] [Algebra k₀ K₀] {x y : K₀} {G₀ : σ.Γ → k₀[X][Y]}
  {N₀ : σ.aux_sym_4509 → k₀[X][Y]}

private def auxDef_1441 (Q : aux_sym_360 k₀ K₀) (a : ℤ) : Submodule k₀ K₀ where
  carrier := {f | Q.1 f ≤ WithZero.exp a}
  add_mem' {f g} ha hb := show Q.1 (f + g) ≤ WithZero.exp a from Q.1.map_add_le ha hb
  zero_mem' := by simp
  smul_mem' c f hf := by
    rcases eq_or_ne c 0 with rfl | hc
    · simp
    · simpa [Algebra.smul_def, Q.2.2 c hc] using hf

private theorem exp_iff_lem_2 {Q : aux_sym_360 k₀ K₀} {a : ℤ} {f : K₀} : f ∈ auxDef_1441 Q a ↔ Q.1 f ≤ WithZero.exp a :=
  Iff.rfl

private def linearMapSumDef_6 {J : Type} {w : J → ℕ} {n : ℕ} (e : ∀ j, auxDef_43 (w j * n ^ 2) → K₀) (j₀ : J) :
    (auxDef_9549 w n → k₀) →ₗ[k₀] K₀ :=
  ∑ q, (LinearMap.proj (R := k₀) (φ := fun _ : auxDef_9549 w n => k₀) ⟨j₀, false, q⟩).smulRight (e j₀ q)

private theorem aux_lem_10213 {J : Type} {w : J → ℕ} (j₀ : J) (t : auxDef_9549 w σ.auxDef_1669 → k₀) :
    linearMapSumDef_6 (fun j q => σ.polyDef_167 x y G₀ (w j) (monomial q.1.2.val (monomial q.1.1.val 1))) j₀ t =
      σ.polyDef_167 x y G₀ (w j₀) (auxDef_11515 t j₀ false) := by
  rw [auxDef_11515, poly_sum_eq_lem, polyDef_167, sum_eq_of_poly_finset_lem_5]
  simp [linearMapSumDef_6]

private theorem exp_eq_lem_68 {v : ℤᵐ⁰} {a : ℤ} (h1 : v ≤ WithZero.exp a) (h2 : ¬v ≤ WithZero.exp (a - 1)) :
    v = WithZero.exp a := by
  have aux_sym_6589 : v ≠ 0 := by
    rintro rfl
    exact h2 zero_le
  rw [← WithZero.exp_log aux_sym_6589] at h1 h2 ⊢
  rw [WithZero.exp_le_exp] at h1 h2
  congr 1
  omega

variable [IsAlgClosed k₀] [CharZero k₀] [aux_sym_6047 k₀ K₀]

private theorem AuxStruct20.sum_eq_lem_68 (h : σ.AuxStruct20 x y G₀ N₀) {J : Type} [Fintype J] [DecidableEq J] {w : J → ℕ}
    (hw : ∀ j, 0 < w j) (m : J → k₀[X][Y]) {s : J → K₀} (hs : ∀ j, s j ∈ submoduleDef_147 k₀ x (w j)) :
    ∃ t : auxDef_9549 w σ.auxDef_1669 → k₀, (∀ j, σ.polyDef_167 x y G₀ (w j) (auxDef_11515 t j false) = s j) ∧
      ∀ j, G₀ σ.aux_decl_918 ∣ ∑ l, t l • polyOptionDef_2 G₀ N₀ w m (some j) l := by
  have hp := h.aux_lem_30649
  have hk := aux_lem_7930 k₀ σ.auxDef_1669
  choose q₀ hq₀ e₀ using fun j => hp.poly_eq_lem_171 hk σ.aux_decl_918 (hw j) (hs j)
  choose q₁ hq₁ e₁ using fun j => hp.poly_eq_lem_171 hk (σ.base 1) (hw j) (hs j)
  let t : auxDef_9549 w σ.auxDef_1669 → k₀ := fun l =>
    polyCoeffDef_55 (w l.1 * σ.auxDef_1669 ^ 2) (cond l.2.1 (q₁ l.1) (q₀ l.1)) l.2.2
  have t₀ : ∀ j, auxDef_11515 t j false = q₀ j := fun j => by
    change aux_decl_762 (polyCoeffDef_55 (w j * σ.auxDef_1669 ^ 2) (q₀ j)) = q₀ j
    exact eq_of_poly_coeff_lem_6 (hq₀ j)
  have t₁ : ∀ j, auxDef_11515 t j true = q₁ j := fun j => by
    change aux_decl_762 (polyCoeffDef_55 (w j * σ.auxDef_1669 ^ 2) (q₁ j)) = q₁ j
    exact eq_of_poly_coeff_lem_6 (hq₁ j)
  refine ⟨t, fun j => ?_, fun j => ?_⟩
  · rw [t₀, e₀ j, hp.eq_of_poly_lem_304]
  · rw [← sum_iff_of_poly_lem_2, t₀, t₁, hp.iff_of_poly_lem_16 (σ.base 1) _ (hq₁ j), ← hp.eq_of_poly_lem_304, ← e₀ j,
      e₁ j]

omit [IsAlgClosed k₀] [aux_sym_6047 k₀ K₀] [CharZero k₀] in
private theorem AuxStruct20.sum_lem_181 (h : σ.AuxStruct20 x y G₀ N₀) {J : Type} [Fintype J] [DecidableEq J] {w : J → ℕ}
    (m : J → k₀[X][Y]) {s : J → K₀} (t : auxDef_9549 w σ.auxDef_1669 → k₀)
    (aux_sym_1270 : ∀ j, σ.polyDef_167 x y G₀ (w j) (auxDef_11515 t j false) = s j) (c : k₀[X][Y])
    (hc : aevalAeval x y c = ∑ j, aevalAeval x y (m j) *
      (s j * aevalAeval x y (derivative (G₀ σ.aux_decl_918)) ^ (w j * σ.auxDef_1669))) :
    G₀ σ.aux_decl_918 ∣ c - ∑ l, t l • polyOptionDef_2 G₀ N₀ w m none l := by
  obtain ⟨hp, -, hy⟩ := h.aux_lem_30649.aux_ne_zero_lem_912
  rw [← hp.aux_iff_lem_739, sum_eq_of_poly_lem_2, map_sub, hc, map_sum, sub_eq_zero]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← aux_sym_1270 j, polyDef_167, aux_sym_10157, div_mul_cancel₀ _ (pow_ne_zero _ hy), map_mul]

end Field

omit [∀ o, CharZero (k o)] in
private theorem AuxNs6811.aux_lem_3820 (h : σ.AuxNs6811 ev ξ υ G N) {J : Type} {w : J → ℕ}
    (t : auxDef_9549 w σ.auxDef_1669 → B) (j : J)
    (hT : σ.AuxNs260 G N (σ.base 1) (w j) (auxDef_11515 t j false) (auxDef_11515 t j true)) :
    σ.polyDef_25 ev ξ υ G (w j) (auxDef_11515 t j false) := by
  refine ⟨aux_lem_3817 _, fun o => ?_⟩
  have hp := (h o).aux_lem_30649
  have hT' := of_poly_ring_hom_lem_6 (ev o) hT
  simp only [auxDef_11515, ← eq_of_ring_hom_lem_62] at hT'
  have := hp.mem_of_poly_lem_27 (h o).cover ((hp.iff_of_poly_lem_16 (σ.base 1) _ (aux_lem_3817 _)).1 hT')
  rwa [eq_of_ring_hom_lem_62] at this

omit [∀ o, IsAlgClosed (k o)] [∀ o, aux_sym_6047 (k o) (K o)] [∀ o, CharZero (k o)] in
theorem AuxNs6811.aux_decl_332 (h : σ.AuxNs6811 ev ξ υ G N) (hB : AuxNs52 ev) (c : σ.Γ) :
    (G c).Monic ∧ (G c).coeff σ.auxDef_1669 = 1 ∧ AuxNs5989 σ.auxDef_1669 (G c) ∧ AuxNs5989 (G c).natDegree (G c) := by
  obtain ⟨hm, hc, hn⟩ := hB.aux_decl_332 (fun o => (h o).aux_lem_30649.monic c) fun o => (h o).natDegree_eq c
  refine ⟨hm, hc, hB.aux_sym_7283 fun o => (h o).aux_lem_30649.fld_1937 c, ?_⟩
  rcases subsingleton_or_nontrivial B with hs | hs
  · intro i j hij
    exact absurd (Subsingleton.elim _ _) hij
  · have : σ.auxDef_1669 ≤ (G c).natDegree := le_natDegree_of_ne_zero (by rw [hc]; exact one_ne_zero)
    have e := le_antisymm hn this
    rw [e]
    exact hB.aux_sym_7283 fun o => (h o).aux_lem_30649.fld_1937 c

theorem AuxNs6811.aux_lem_1342 (h : σ.AuxNs6811 ev ξ υ G N) (hB : AuxNs52 ev) (c : σ.Γ) {w : ℕ}
    (hw : 0 < w) {u : B[X][Y]} (hu : σ.polyDef_25 ev ξ υ G w u) :
    ∃ A : auxDef_43 (w * σ.auxDef_1669 ^ 2) → B, σ.AuxNs260 G N c w u (aux_decl_762 A) := by
  let T' o := polyMatrixLinearMapDef_2 (fun s => (N s).map (mapRingHom (ev o))) c (w * σ.auxDef_1669 ^ 2)
    (polyDef_100 (fun c => (G c).map (mapRingHom (ev o))) (fun s => (N s).map (mapRingHom (ev o))) c w)
  have key : ∀ o, ∃ q : (k o)[X][Y], AuxNs5989 (w * σ.auxDef_1669 ^ 2) q ∧
      (G σ.aux_decl_918).map (mapRingHom (ev o)) ∣ (u * polyDef_209 G N c w).map (mapRingHom (ev o)) - T' o q := by
    intro o
    have hp := (h o).aux_lem_30649
    obtain ⟨q, hq, e⟩ := hp.poly_eq_lem_171 (aux_lem_7930 _ _) c hw (hu.2 o)
    refine ⟨q, hq, ?_⟩
    have := (iff_of_poly_lem_11 _ _ c w _ q).1 ((hp.iff_of_poly_lem_16 c _ hq).2 e)
    rwa [Polynomial.map_mul, of_poly_ring_hom_lem_29]
  exact hB.exists_of_poly_linear_map_lem (h.aux_decl_332 hB σ.aux_decl_918).1 (polyMatrixLinearMapDef_2 N c (w * σ.auxDef_1669 ^ 2) (polyDef_100 G N c w))
    T' (fun o q => by rw [of_poly_ring_hom_lem_37, of_poly_ring_hom_lem_32]) key

theorem AuxNs6811.aux_lem_5800 (h : σ.AuxNs6811 ev ξ υ G N) (hB : AuxNs52 ev) {J : Type} [Fintype J]
    {w : J → ℕ} (hw : ∀ j, 0 < w j) (c : B[X][Y]) (m : J → B[X][Y])
    (h_step_2799 : ∀ o, ∃ s : J → K o, (∀ j, s j ∈ submoduleDef_147 (k o) (ξ o) (w j)) ∧
      aevalAeval (ξ o) (υ o) (c.map (mapRingHom (ev o))) =
        ∑ j, aevalAeval (ξ o) (υ o) ((m j).map (mapRingHom (ev o))) * (s j *
          aevalAeval (ξ o) (υ o) (derivative ((G σ.aux_decl_918).map (mapRingHom (ev o)))) ^ (w j * σ.auxDef_1669))) :
    ∃ u : J → B[X][Y], (∀ j, σ.polyDef_25 ev ξ υ G (w j) (u j)) ∧ G σ.aux_decl_918 ∣ c - ∑ j, m j * u j := by
  classical
  have key : ∀ o, ∃ t : auxDef_9549 w σ.auxDef_1669 → k o, ∀ e : Option J,
      (G σ.aux_decl_918).map (mapRingHom (ev o)) ∣ (e.elim c fun _ => 0).map (mapRingHom (ev o)) -
        ∑ l, t l • (polyOptionDef_2 G N w m e l).map (mapRingHom (ev o)) := by
    intro o
    obtain ⟨s, hs, hc⟩ := h_step_2799 o
    obtain ⟨t, aux_sym_1270, aux_sym_6778⟩ := (h o).sum_eq_lem_68 hw (fun j => (m j).map (mapRingHom (ev o))) hs
    refine ⟨t, fun e => ?_⟩
    simp only [eq_of_poly_ring_hom_lem_48]
    cases e with
    | none => exact (h o).sum_lem_181 _ t aux_sym_1270 _ hc
    | some j => simpa only [Option.elim, Polynomial.map_zero, zero_sub, dvd_neg] using aux_sym_6778 j
  obtain ⟨t, ht⟩ := hB.aux_lem_15105 (fun _ => (h.aux_decl_332 hB σ.aux_decl_918).1) (polyOptionDef_2 G N w m) key
  have hT : ∀ j, σ.AuxNs260 G N (σ.base 1) (w j) (auxDef_11515 t j false) (auxDef_11515 t j true) := fun j =>
    (sum_iff_of_poly_lem_2 G N w m t j).2 (by simpa only [Option.elim, zero_sub, dvd_neg] using ht (some j))
  refine ⟨fun j => auxDef_11515 t j false, fun j => h.aux_lem_3820 t j (hT j), ?_⟩
  simpa only [Option.elim, sum_eq_of_poly_lem_2] using ht none

theorem AuxNs6811.poly_sum_mem_of_card_lem (h : σ.AuxNs6811 ev ξ υ G N) (hB : AuxNs52 ev) {J : Type} [Fintype J]
    {w : J → ℕ} (hw : ∀ j, 0 < w j) (m : J → B[X][Y]) (j₀ : J) (c : ℕ) (Z : ∀ o, Set (aux_sym_360 (k o) (K o)))
    (aux_sym_5944 : ∀ o, Finite (Z o) ∧ Nat.card (Z o) ≤ c)
    (h_step_2799 : ∀ o, ∀ Q ∈ Z o, ∃ s : J → K o, (∀ j, s j ∈ submoduleDef_147 (k o) (ξ o) (w j)) ∧
      ∑ j, aevalAeval (ξ o) (υ o) ((m j).map (mapRingHom (ev o))) * (s j *
          aevalAeval (ξ o) (υ o) (derivative ((G σ.aux_decl_918).map (mapRingHom (ev o)))) ^ (w j * σ.auxDef_1669)) = 0 ∧
      AuxNs2323 ((w j₀ : ℤ) • aux_sym_10661 (k o) (ξ o)) (s j₀) Q) :
    ∃ u : J → B[X][Y], (∀ j, σ.polyDef_25 ev ξ υ G (w j) (u j)) ∧ G σ.aux_decl_918 ∣ ∑ j, m j * u j ∧
      ∀ o, ∀ Q ∈ Z o, AuxNs2323 ((w j₀ : ℤ) • aux_sym_10661 (k o) (ξ o)) (σ.polyDef_112 ev ξ υ G o (w j₀) (u j₀)) Q := by
  classical
  have : ∀ o, Finite (Z o) := fun o => (aux_sym_5944 o).1
  let e o : ∀ j, auxDef_43 (w j * σ.auxDef_1669 ^ 2) → K o := fun j q =>
    σ.polyDef_167 (ξ o) (υ o) (fun c => (G c).map (mapRingHom (ev o))) (w j)
      (monomial q.1.2.val (monomial q.1.1.val 1))
  let U : ∀ o, Z o → Submodule (k o) (auxDef_9549 w σ.auxDef_1669 → k o) := fun o Q =>
    (auxDef_1441 Q.1 (((w j₀ : ℤ) • aux_sym_10661 (k o) (ξ o)) Q.1 - 1)).comap (linearMapSumDef_6 (e o) j₀)
  have key : ∀ o (Q : Z o), ∃ t : auxDef_9549 w σ.auxDef_1669 → k o, t ∉ U o Q ∧ ∀ e : Option J,
      (G σ.aux_decl_918).map (mapRingHom (ev o)) ∣ ∑ l, t l • (polyOptionDef_2 G N w m e l).map (mapRingHom (ev o)) := by
    intro o Q
    obtain ⟨s, hs, hc, hex⟩ := h_step_2799 o Q.1 Q.2
    obtain ⟨t, aux_sym_1270, aux_sym_6778⟩ := (h o).sum_eq_lem_68 hw (fun j => (m j).map (mapRingHom (ev o))) hs
    refine ⟨t, ?_, fun e => ?_⟩
    · rw [Submodule.mem_comap, exp_iff_lem_2, aux_lem_10213, aux_sym_1270, hex, WithZero.exp_le_exp]
      omega
    · simp only [eq_of_poly_ring_hom_lem_48]
      cases e with
      | none =>
        have := (h o).sum_lem_181 _ t aux_sym_1270 0 (by rw [map_zero, hc])
        simpa only [zero_sub, dvd_neg] using this
      | some j => exact aux_sym_6778 j
  obtain ⟨t, ht, hU⟩ := hB.sum_exists_of_poly_submodule_lem (fun _ => (h.aux_decl_332 hB σ.aux_decl_918).1) (polyOptionDef_2 G N w m) c
    (fun o => Z o) (fun o => (aux_sym_5944 o).2) U key
  have hT : ∀ j, σ.AuxNs260 G N (σ.base 1) (w j) (auxDef_11515 t j false) (auxDef_11515 t j true) := fun j =>
    (sum_iff_of_poly_lem_2 G N w m t j).2 (ht (some j))
  have hreg : ∀ j, σ.polyDef_25 ev ξ υ G (w j) (auxDef_11515 t j false) := fun j =>
    h.aux_lem_3820 t j (hT j)
  refine ⟨fun j => auxDef_11515 t j false, hreg, by simpa only [sum_eq_of_poly_lem_2] using ht none, fun o Q hQ => ?_⟩
  have hn := hU o ⟨Q, hQ⟩
  rw [Submodule.mem_comap, exp_iff_lem_2, aux_lem_10213] at hn
  simp only [auxDef_11515, eq_of_ring_hom_lem_62] at hn
  exact exp_eq_lem_68 ((exp_iff_lem_10.1 ((hreg j₀).2 o)) Q) hn

end AuxNs38

end aux_sym_5167.aux_sym_3096
