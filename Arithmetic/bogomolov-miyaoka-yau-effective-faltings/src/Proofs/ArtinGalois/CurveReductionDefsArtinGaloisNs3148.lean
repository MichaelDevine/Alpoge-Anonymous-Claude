module
public import Proofs.MatrixLinear.CurveReductionHelpersMatrixLinearHelpers
public import Proofs.ArtinGalois.CurveReductionArtinGaloisEqPart17
public import Proofs.ArtinGalois.CurveReductionMono

@[expose] public section

noncomputable section

open ArtinGaloisNs1868.V ArtinGaloisNs2170 Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace Arithmetic2.CurveReduction

universe u

variable {Ω : Type u} {B : Type} [CommRing B] {k K : Ω → Type} [∀ o, Field (k o)] [∀ o, IsAlgClosed (k o)]
  [∀ o, Field (K o)] [∀ o, Algebra (k o) (K o)] [∀ o, CoreArithmeticNs2252 (k o) (K o)] {σ : WittSubspaceNs8}

namespace WittSubspaceNs8

section Defs

variable (σ) (ev : ∀ o, B →+* k o) (ξ υ : ∀ o, K o) (G : σ.Γ → B[X][Y])

def ArtinGaloisNs3148 (N : σ.CoreArithmeticStepNs2 → B[X][Y]) : Prop :=
  ∀ o, σ.MatrixLinearNs52 (ξ o) (υ o) (fun c => (G c).map (mapRingHom (ev o))) fun s => (N s).map (mapRingHom (ev o))

abbrev artinGaloisDef_856 (o : Ω) (w : ℕ) (u : B[X][Y]) : K o :=
  σ.artinGaloisDef_1272 (ξ o) (υ o) (fun c => (G c).map (mapRingHom (ev o))) w (u.map (mapRingHom (ev o)))

def IsArtinGaloisMemPred4 (w : ℕ) (u : B[X][Y]) : Prop :=
  ArtinGaloisNs2758 (w * σ.coreArithmeticDef_362 ^ 2) u ∧ ∀ o, σ.artinGaloisDef_856 ev ξ υ G o w u ∈ submoduleDef_316 (k o) (ξ o) w

end Defs

variable [∀ o, CharZero (k o)] {ev : ∀ o, B →+* k o} {ξ υ : ∀ o, K o} {G : σ.Γ → B[X][Y]} {N : σ.CoreArithmeticStepNs2 → B[X][Y]}

private def artinGaloisDef_1504 {R : Type} [CommRing R] (G : σ.Γ → R[X][Y]) (N : σ.CoreArithmeticStepNs2 → R[X][Y]) (c : σ.Γ) (w : ℕ) :
    R[X][Y] :=
  (N (σ.s c 0) ^ (σ.coreArithmeticDef_362 + 2) * σ.derivDef_90 G N c ^ σ.coreArithmeticDef_362) ^ w

private def artinGaloisDef_724 {R : Type} [CommRing R] (G : σ.Γ → R[X][Y]) (N : σ.CoreArithmeticStepNs2 → R[X][Y]) (c : σ.Γ) (w : ℕ) :
    R[X][Y] :=
  (σ.coreArithmeticDef_2314 G N c * derivative (G σ.polynomial_rings_eq_lem_6236) ^ (σ.coreArithmeticDef_362 - 1)) ^ w

private theorem artin_galois_eq_lem_7602 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (G : σ.Γ → R[X][Y])
    (N : σ.CoreArithmeticStepNs2 → R[X][Y]) (c : σ.Γ) (w : ℕ) :
    (artinGaloisDef_1504 G N c w).map (mapRingHom f) =
      artinGaloisDef_1504 (fun c => (G c).map (mapRingHom f)) (fun s => (N s).map (mapRingHom f)) c w := by
  simp only [artinGaloisDef_1504, Polynomial.map_pow, Polynomial.map_mul, polynomial_rings_eq_lem_6674]

private theorem artin_galois_eq_lem_8468 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (G : σ.Γ → R[X][Y])
    (N : σ.CoreArithmeticStepNs2 → R[X][Y]) (c : σ.Γ) (w : ℕ) :
    (artinGaloisDef_724 G N c w).map (mapRingHom f) =
      artinGaloisDef_724 (fun c => (G c).map (mapRingHom f)) (fun s => (N s).map (mapRingHom f)) c w := by
  simp only [artinGaloisDef_724, Polynomial.map_pow, Polynomial.map_mul, polynomial_rings_eq_lem_724, Polynomial.derivative_map]

private theorem artin_galois_iff_lem_232 {R : Type} [CommRing R] (G : σ.Γ → R[X][Y]) (N : σ.CoreArithmeticStepNs2 → R[X][Y])
    (c : σ.Γ) (w : ℕ) (u u' : R[X][Y]) : σ.PolynomialRingsNs66 G N c w u u' ↔
      G σ.polynomial_rings_eq_lem_6236 ∣ u * artinGaloisDef_1504 G N c w - σ.coreArithmeticDef_1896 N c (w * σ.coreArithmeticDef_362 ^ 2) u' * artinGaloisDef_724 G N c w :=
  Iff.rfl

private def artinGaloisDef_1434 {R : Type} [CommRing R] (N : σ.CoreArithmeticStepNs2 → R[X][Y]) (c : σ.Γ) (d : ℕ) (r : R[X][Y]) :
    R[X][Y] →ₗ[R] R[X][Y] where
  toFun q := σ.coreArithmeticDef_1896 N c d q * r
  map_add' q q' := by
    have := sum_mem_lem_200 (S := R[X][Y]) Finset.univ d (fun _ : Fin 2 => (1 : R)) ![q, q']
      (N (σ.s c 0)) (N (σ.s c 1)) (N (σ.s c 2))
    simp only [Fin.sum_univ_two, one_smul, Matrix.cons_val_zero, Matrix.cons_val_one] at this
    simp only [coreArithmeticDef_1896, this, add_mul]
  map_smul' b q := by
    have := sum_mem_lem_200 (S := R[X][Y]) {()} d (fun _ => b) (fun _ => q)
      (N (σ.s c 0)) (N (σ.s c 1)) (N (σ.s c 2))
    simp only [Finset.sum_singleton] at this
    simp only [coreArithmeticDef_1896, this, RingHom.id_apply, smul_mul_assoc]

private theorem artin_galois_eq_lem_10038 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (N : σ.CoreArithmeticStepNs2 → R[X][Y])
    (c : σ.Γ) (d : ℕ) (r q : R[X][Y]) :
    (artinGaloisDef_1434 N c d r q).map (mapRingHom f) =
      artinGaloisDef_1434 (fun s => (N s).map (mapRingHom f)) c d (r.map (mapRingHom f)) (q.map (mapRingHom f)) := by
  change (σ.coreArithmeticDef_1896 N c d q * r).map (mapRingHom f) =
    σ.coreArithmeticDef_1896 (fun s => (N s).map (mapRingHom f)) c d (q.map (mapRingHom f)) * r.map (mapRingHom f)
  rw [Polynomial.map_mul, polynomial_rings_eq_lem_2518]

private theorem artin_galois_eq_lem_9366 {R : Type} [CommRing R] (N : σ.CoreArithmeticStepNs2 → R[X][Y]) (c : σ.Γ) (d : ℕ)
    (r q : R[X][Y]) : artinGaloisDef_1434 N c d r q = σ.coreArithmeticDef_1896 N c d q * r :=
  rfl

private theorem artin_galois_eq_lem_726 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) {G : σ.Γ → R[X][Y]}
    {N : σ.CoreArithmeticStepNs2 → R[X][Y]} {c : σ.Γ} {w : ℕ} {u u' : R[X][Y]} (hT : σ.PolynomialRingsNs66 G N c w u u') :
    σ.PolynomialRingsNs66 (fun c => (G c).map (mapRingHom f)) (fun s => (N s).map (mapRingHom f)) c w
      (u.map (mapRingHom f)) (u'.map (mapRingHom f)) := by
  rw [artin_galois_iff_lem_232] at hT ⊢
  have := Polynomial.map_dvd (mapRingHom f) hT
  rwa [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_mul, artin_galois_eq_lem_7602, artin_galois_eq_lem_8468, ← polynomial_rings_eq_lem_2518] at this

private abbrev ArtinGaloisStruct438 {J : Type} (w : J → ℕ) (n : ℕ) : Type := Σ j, Bool × CoreArithmeticStruct2 (w j * n ^ 2)

private def mvpolyPolyAbsDef_68 {R : Type} [CommRing R] {J : Type} {w : J → ℕ} {n : ℕ} (t : ArtinGaloisStruct438 w n → R) (j : J)
    (b : Bool) : R[X][Y] :=
  polynomial_rings_eq_lem_4146 fun q => t ⟨j, b, q⟩

private def absDef_258 {R : Type} [CommRing R] (G : σ.Γ → R[X][Y]) (N : σ.CoreArithmeticStepNs2 → R[X][Y]) {J : Type} [DecidableEq J]
    (w : J → ℕ) (m : J → R[X][Y]) : Option J → ArtinGaloisStruct438 w σ.coreArithmeticDef_362 → R[X][Y]
  | none, ⟨j, false, q⟩ => m j * monomial q.1.2.val (monomial q.1.1.val 1)
  | none, ⟨_, true, _⟩ => 0
  | some j, ⟨j', false, q⟩ =>
    if j' = j then monomial q.1.2.val (monomial q.1.1.val 1) * artinGaloisDef_1504 G N (σ.base 1) (w j') else 0
  | some j, ⟨j', true, q⟩ => if j' = j then
      -artinGaloisDef_1434 N (σ.base 1) (w j' * σ.coreArithmeticDef_362 ^ 2) (artinGaloisDef_724 G N (σ.base 1) (w j'))
        (monomial q.1.2.val (monomial q.1.1.val 1)) else 0

private theorem artin_galois_eq_lem_8420 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (G : σ.Γ → R[X][Y])
    (N : σ.CoreArithmeticStepNs2 → R[X][Y]) {J : Type} [DecidableEq J] (w : J → ℕ) (m : J → R[X][Y]) (e : Option J)
    (l : ArtinGaloisStruct438 w σ.coreArithmeticDef_362) :
    (absDef_258 G N w m e l).map (mapRingHom f) = absDef_258 (fun c => (G c).map (mapRingHom f))
      (fun s => (N s).map (mapRingHom f)) w (fun j => (m j).map (mapRingHom f)) e l := by
  obtain ⟨j', b, q⟩ := l
  cases e <;> cases b <;> simp only [absDef_258] <;> (try split_ifs) <;>
    simp [artin_galois_eq_lem_7602, artin_galois_eq_lem_8468, artin_galois_eq_lem_10038, Polynomial.map_mul, Polynomial.map_neg]

private theorem sum_eq_lem_872 {R : Type} [CommRing R] (G : σ.Γ → R[X][Y]) (N : σ.CoreArithmeticStepNs2 → R[X][Y]) {J : Type}
    [Fintype J] [DecidableEq J] (w : J → ℕ) (m : J → R[X][Y]) (t : ArtinGaloisStruct438 w σ.coreArithmeticDef_362 → R) :
    ∑ l, t l • absDef_258 G N w m none l = ∑ j, m j * mvpolyPolyAbsDef_68 t j false := by
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_prod_type, Fintype.sum_bool, mvpolyPolyAbsDef_68, core_arithmetic_prop_of_sum_lem_10, Finset.mul_sum]
  simp [absDef_258]

private theorem sum_eq_lem_2560 {R : Type} [CommRing R] (G : σ.Γ → R[X][Y]) (N : σ.CoreArithmeticStepNs2 → R[X][Y]) {J : Type}
    [Fintype J] [DecidableEq J] (w : J → ℕ) (m : J → R[X][Y]) (t : ArtinGaloisStruct438 w σ.coreArithmeticDef_362 → R) (j : J) :
    ∑ l, t l • absDef_258 G N w m (some j) l = mvpolyPolyAbsDef_68 t j false * artinGaloisDef_1504 G N (σ.base 1) (w j) -
      artinGaloisDef_1434 N (σ.base 1) (w j * σ.coreArithmeticDef_362 ^ 2) (artinGaloisDef_724 G N (σ.base 1) (w j)) (mvpolyPolyAbsDef_68 t j true) := by
  rw [Fintype.sum_sigma, Finset.sum_eq_single j]
  · rw [Fintype.sum_prod_type, Fintype.sum_bool, mvpolyPolyAbsDef_68, mvpolyPolyAbsDef_68, core_arithmetic_prop_of_sum_lem_10, core_arithmetic_prop_of_sum_lem_10,
      map_sum, Finset.sum_mul]
    simp [absDef_258, Finset.sum_neg_distrib]
    abel
  · intro j' _ hj
    rw [Fintype.sum_prod_type, Fintype.sum_bool]
    simp [absDef_258, hj]
  · simp

private theorem sum_iff_lem_28 {R : Type} [CommRing R] (G : σ.Γ → R[X][Y]) (N : σ.CoreArithmeticStepNs2 → R[X][Y])
    {J : Type} [Fintype J] [DecidableEq J] (w : J → ℕ) (m : J → R[X][Y]) (t : ArtinGaloisStruct438 w σ.coreArithmeticDef_362 → R)
    (j : J) :
    σ.PolynomialRingsNs66 G N (σ.base 1) (w j) (mvpolyPolyAbsDef_68 t j false) (mvpolyPolyAbsDef_68 t j true) ↔
      G σ.polynomial_rings_eq_lem_6236 ∣ ∑ l, t l • absDef_258 G N w m (some j) l := by
  rw [sum_eq_lem_2560, artin_galois_iff_lem_232, artin_galois_eq_lem_9366]

section Field

variable {k₀ K₀ : Type} [Field k₀] [Field K₀] [Algebra k₀ K₀] {x y : K₀} {G₀ : σ.Γ → k₀[X][Y]}
  {N₀ : σ.CoreArithmeticStepNs2 → k₀[X][Y]}

private def primeDef_20 (Q : CoreArithmeticNs226 k₀ K₀) (a : ℤ) : Submodule k₀ K₀ where
  carrier := {f | Q.1 f ≤ WithZero.exp a}
  add_mem' {f g} ha hb := show Q.1 (f + g) ≤ WithZero.exp a from Q.1.map_add_le ha hb
  zero_mem' := by simp
  smul_mem' c f hf := by
    rcases eq_or_ne c 0 with rfl | hc
    · simp
    · simpa [Algebra.smul_def, Q.2.2 c hc] using hf

private theorem artin_galois_iff_lem_46 {Q : CoreArithmeticNs226 k₀ K₀} {a : ℤ} {f : K₀} : f ∈ primeDef_20 Q a ↔ Q.1 f ≤ WithZero.exp a :=
  Iff.rfl

private def artinGaloisDef_794 {J : Type} {w : J → ℕ} {n : ℕ} (e : ∀ j, CoreArithmeticStruct2 (w j * n ^ 2) → K₀) (j₀ : J) :
    (ArtinGaloisStruct438 w n → k₀) →ₗ[k₀] K₀ :=
  ∑ q, (LinearMap.proj (R := k₀) (φ := fun _ : ArtinGaloisStruct438 w n => k₀) ⟨j₀, false, q⟩).smulRight (e j₀ q)

private theorem artin_galois_eq_lem_3128 {J : Type} {w : J → ℕ} (j₀ : J) (t : ArtinGaloisStruct438 w σ.coreArithmeticDef_362 → k₀) :
    artinGaloisDef_794 (fun j q => σ.artinGaloisDef_1272 x y G₀ (w j) (monomial q.1.2.val (monomial q.1.1.val 1))) j₀ t =
      σ.artinGaloisDef_1272 x y G₀ (w j₀) (mvpolyPolyAbsDef_68 t j₀ false) := by
  rw [mvpolyPolyAbsDef_68, core_arithmetic_prop_of_sum_lem_10, artinGaloisDef_1272, sum_mem_lem_470]
  simp [artinGaloisDef_794]

private theorem artin_galois_eq_lem_6440 {v : ℤᵐ⁰} {a : ℤ} (h1 : v ≤ WithZero.exp a) (h2 : ¬v ≤ WithZero.exp (a - 1)) :
    v = WithZero.exp a := by
  have core_arithmetic_eq_lem_15176 : v ≠ 0 := by
    rintro rfl
    exact h2 zero_le
  rw [← WithZero.exp_log core_arithmetic_eq_lem_15176] at h1 h2 ⊢
  rw [WithZero.exp_le_exp] at h1 h2
  congr 1
  omega

variable [IsAlgClosed k₀] [CharZero k₀] [CoreArithmeticNs2252 k₀ K₀]

private theorem MatrixLinearNs52.sum_dvd_lem_4 (h : σ.MatrixLinearNs52 x y G₀ N₀) {J : Type} [Fintype J] [DecidableEq J] {w : J → ℕ}
    (hw : ∀ j, 0 < w j) (m : J → k₀[X][Y]) {s : J → K₀} (hs : ∀ j, s j ∈ submoduleDef_316 k₀ x (w j)) :
    ∃ t : ArtinGaloisStruct438 w σ.coreArithmeticDef_362 → k₀, (∀ j, σ.artinGaloisDef_1272 x y G₀ (w j) (mvpolyPolyAbsDef_68 t j false) = s j) ∧
      ∀ j, G₀ σ.polynomial_rings_eq_lem_6236 ∣ ∑ l, t l • absDef_258 G₀ N₀ w m (some j) l := by
  have hp := h.nat_deg_eq_lem_198
  have hk := submodule_card_sum_exists_lem k₀ σ.coreArithmeticDef_362
  choose q₀ hq₀ e₀ using fun j => hp.artin_galois_eq_lem_8896 hk σ.polynomial_rings_eq_lem_6236 (hw j) (hs j)
  choose q₁ hq₁ e₁ using fun j => hp.artin_galois_eq_lem_8896 hk (σ.base 1) (hw j) (hs j)
  let t : ArtinGaloisStruct438 w σ.coreArithmeticDef_362 → k₀ := fun l =>
    coeffDef_94 (w l.1 * σ.coreArithmeticDef_362 ^ 2) (cond l.2.1 (q₁ l.1) (q₀ l.1)) l.2.2
  have t₀ : ∀ j, mvpolyPolyAbsDef_68 t j false = q₀ j := fun j => by
    change polynomial_rings_eq_lem_4146 (coeffDef_94 (w j * σ.coreArithmeticDef_362 ^ 2) (q₀ j)) = q₀ j
    exact core_arithmetic_eq_of_coeff_lem_8 (hq₀ j)
  have t₁ : ∀ j, mvpolyPolyAbsDef_68 t j true = q₁ j := fun j => by
    change polynomial_rings_eq_lem_4146 (coeffDef_94 (w j * σ.coreArithmeticDef_362 ^ 2) (q₁ j)) = q₁ j
    exact core_arithmetic_eq_of_coeff_lem_8 (hq₁ j)
  refine ⟨t, fun j => ?_, fun j => ?_⟩
  · rw [t₀, e₀ j, hp.artin_galois_eq_lem_10304]
  · rw [← sum_iff_lem_28, t₀, t₁, hp.artin_galois_iff_lem_452 (σ.base 1) _ (hq₁ j), ← hp.artin_galois_eq_lem_10304, ← e₀ j,
      e₁ j]

omit [IsAlgClosed k₀] [CoreArithmeticNs2252 k₀ K₀] [CharZero k₀] in
private theorem MatrixLinearNs52.sum_dvd_of_deriv_lem (h : σ.MatrixLinearNs52 x y G₀ N₀) {J : Type} [Fintype J] [DecidableEq J] {w : J → ℕ}
    (m : J → k₀[X][Y]) {s : J → K₀} (t : ArtinGaloisStruct438 w σ.coreArithmeticDef_362 → k₀)
    (primeSpectrumIdealPrimeDef : ∀ j, σ.artinGaloisDef_1272 x y G₀ (w j) (mvpolyPolyAbsDef_68 t j false) = s j) (c : k₀[X][Y])
    (hc : aevalAeval x y c = ∑ j, aevalAeval x y (m j) *
      (s j * aevalAeval x y (derivative (G₀ σ.polynomial_rings_eq_lem_6236)) ^ (w j * σ.coreArithmeticDef_362))) :
    G₀ σ.polynomial_rings_eq_lem_6236 ∣ c - ∑ l, t l • absDef_258 G₀ N₀ w m none l := by
  obtain ⟨hp, -, hy⟩ := h.nat_deg_eq_lem_198.deriv_ne_zero_lem_48
  rw [← hp.polynomial_rings_iff_lem_186, sum_eq_lem_872, map_sub, hc, map_sum, sub_eq_zero]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← primeSpectrumIdealPrimeDef j, artinGaloisDef_1272, derivDef_126, div_mul_cancel₀ _ (pow_ne_zero _ hy), map_mul]

end Field

omit [∀ o, CharZero (k o)] in
private theorem ArtinGaloisNs3148.artin_galois_prop_lem_354 (h : σ.ArtinGaloisNs3148 ev ξ υ G N) {J : Type} {w : J → ℕ}
    (t : ArtinGaloisStruct438 w σ.coreArithmeticDef_362 → B) (j : J)
    (hT : σ.PolynomialRingsNs66 G N (σ.base 1) (w j) (mvpolyPolyAbsDef_68 t j false) (mvpolyPolyAbsDef_68 t j true)) :
    σ.IsArtinGaloisMemPred4 ev ξ υ G (w j) (mvpolyPolyAbsDef_68 t j false) := by
  refine ⟨core_arithmetic_eq_lem_2872 _, fun o => ?_⟩
  have hp := (h o).nat_deg_eq_lem_198
  have hT' := artin_galois_eq_lem_726 (ev o) hT
  simp only [mvpolyPolyAbsDef_68, ← core_arithmetic_eq_lem_3072] at hT'
  have := hp.artin_galois_mem_lem_1286 (h o).cover ((hp.artin_galois_iff_lem_452 (σ.base 1) _ (core_arithmetic_eq_lem_2872 _)).1 hT')
  rwa [core_arithmetic_eq_lem_3072] at this

omit [∀ o, IsAlgClosed (k o)] [∀ o, CoreArithmeticNs2252 (k o) (K o)] [∀ o, CharZero (k o)] in
theorem ArtinGaloisNs3148.coeff_le_lem_2 (h : σ.ArtinGaloisNs3148 ev ξ υ G N) (hB : MatrixLinearHelpersNs ev) (c : σ.Γ) :
    (G c).Monic ∧ (G c).coeff σ.coreArithmeticDef_362 = 1 ∧ ArtinGaloisNs2758 σ.coreArithmeticDef_362 (G c) ∧ ArtinGaloisNs2758 (G c).natDegree (G c) := by
  obtain ⟨hm, hc, hn⟩ := hB.coeff_le_lem_2 (fun o => (h o).nat_deg_eq_lem_198.monic c) fun o => (h o).natDegree_eq c
  refine ⟨hm, hc, hB.coeff_nat_deg_le_lem_88 fun o => (h o).nat_deg_eq_lem_198.nat_deg_fld_2 c, ?_⟩
  rcases subsingleton_or_nontrivial B with hs | hs
  · intro i j hij
    exact absurd (Subsingleton.elim _ _) hij
  · have : σ.coreArithmeticDef_362 ≤ (G c).natDegree := le_natDegree_of_ne_zero (by rw [hc]; exact one_ne_zero)
    have e := le_antisymm hn this
    rw [e]
    exact hB.coeff_nat_deg_le_lem_88 fun o => (h o).nat_deg_eq_lem_198.nat_deg_fld_2 c

theorem ArtinGaloisNs3148.polynomial_rings_exists_lem_30 (h : σ.ArtinGaloisNs3148 ev ξ υ G N) (hB : MatrixLinearHelpersNs ev) (c : σ.Γ) {w : ℕ}
    (hw : 0 < w) {u : B[X][Y]} (hu : σ.IsArtinGaloisMemPred4 ev ξ υ G w u) :
    ∃ A : CoreArithmeticStruct2 (w * σ.coreArithmeticDef_362 ^ 2) → B, σ.PolynomialRingsNs66 G N c w u (polynomial_rings_eq_lem_4146 A) := by
  let T' o := artinGaloisDef_1434 (fun s => (N s).map (mapRingHom (ev o))) c (w * σ.coreArithmeticDef_362 ^ 2)
    (artinGaloisDef_724 (fun c => (G c).map (mapRingHom (ev o))) (fun s => (N s).map (mapRingHom (ev o))) c w)
  have key : ∀ o, ∃ q : (k o)[X][Y], ArtinGaloisNs2758 (w * σ.coreArithmeticDef_362 ^ 2) q ∧
      (G σ.polynomial_rings_eq_lem_6236).map (mapRingHom (ev o)) ∣ (u * artinGaloisDef_1504 G N c w).map (mapRingHom (ev o)) - T' o q := by
    intro o
    have hp := (h o).nat_deg_eq_lem_198
    obtain ⟨q, hq, e⟩ := hp.artin_galois_eq_lem_8896 (submodule_card_sum_exists_lem _ _) c hw (hu.2 o)
    refine ⟨q, hq, ?_⟩
    have := (artin_galois_iff_lem_232 _ _ c w _ q).1 ((hp.artin_galois_iff_lem_452 c _ hq).2 e)
    rwa [Polynomial.map_mul, artin_galois_eq_lem_7602]
  exact hB.matrix_linear_dvd_lem (h.coeff_le_lem_2 hB σ.polynomial_rings_eq_lem_6236).1 (artinGaloisDef_1434 N c (w * σ.coreArithmeticDef_362 ^ 2) (artinGaloisDef_724 G N c w))
    T' (fun o q => by rw [artin_galois_eq_lem_10038, artin_galois_eq_lem_8468]) key

theorem ArtinGaloisNs3148.witt_subspace_prop_of_mvpoly_poly_lem_60 (h : σ.ArtinGaloisNs3148 ev ξ υ G N) (hB : MatrixLinearHelpersNs ev) {J : Type} [Fintype J]
    {w : J → ℕ} (hw : ∀ j, 0 < w j) (c : B[X][Y]) (m : J → B[X][Y])
    (h_exists_hyp_20 : ∀ o, ∃ s : J → K o, (∀ j, s j ∈ submoduleDef_316 (k o) (ξ o) (w j)) ∧
      aevalAeval (ξ o) (υ o) (c.map (mapRingHom (ev o))) =
        ∑ j, aevalAeval (ξ o) (υ o) ((m j).map (mapRingHom (ev o))) * (s j *
          aevalAeval (ξ o) (υ o) (derivative ((G σ.polynomial_rings_eq_lem_6236).map (mapRingHom (ev o)))) ^ (w j * σ.coreArithmeticDef_362))) :
    ∃ u : J → B[X][Y], (∀ j, σ.IsArtinGaloisMemPred4 ev ξ υ G (w j) (u j)) ∧ G σ.polynomial_rings_eq_lem_6236 ∣ c - ∑ j, m j * u j := by
  classical
  have key : ∀ o, ∃ t : ArtinGaloisStruct438 w σ.coreArithmeticDef_362 → k o, ∀ e : Option J,
      (G σ.polynomial_rings_eq_lem_6236).map (mapRingHom (ev o)) ∣ (e.elim c fun _ => 0).map (mapRingHom (ev o)) -
        ∑ l, t l • (absDef_258 G N w m e l).map (mapRingHom (ev o)) := by
    intro o
    obtain ⟨s, hs, hc⟩ := h_exists_hyp_20 o
    obtain ⟨t, primeSpectrumIdealPrimeDef, matrix_linear_mem_lem_1702⟩ := (h o).sum_dvd_lem_4 hw (fun j => (m j).map (mapRingHom (ev o))) hs
    refine ⟨t, fun e => ?_⟩
    simp only [artin_galois_eq_lem_8420]
    cases e with
    | none => exact (h o).sum_dvd_of_deriv_lem _ t primeSpectrumIdealPrimeDef _ hc
    | some j => simpa only [Option.elim, Polynomial.map_zero, zero_sub, dvd_neg] using matrix_linear_mem_lem_1702 j
  obtain ⟨t, ht⟩ := hB.mvpoly_poly_ne_zero_of_finrank_lem_2 (fun _ => (h.coeff_le_lem_2 hB σ.polynomial_rings_eq_lem_6236).1) (absDef_258 G N w m) key
  have hT : ∀ j, σ.PolynomialRingsNs66 G N (σ.base 1) (w j) (mvpolyPolyAbsDef_68 t j false) (mvpolyPolyAbsDef_68 t j true) := fun j =>
    (sum_iff_lem_28 G N w m t j).2 (by simpa only [Option.elim, zero_sub, dvd_neg] using ht (some j))
  refine ⟨fun j => mvpolyPolyAbsDef_68 t j false, fun j => h.artin_galois_prop_lem_354 t j (hT j), ?_⟩
  simpa only [Option.elim, sum_eq_lem_872] using ht none

theorem ArtinGaloisNs3148.artin_galois_prop_of_deriv_card_lem (h : σ.ArtinGaloisNs3148 ev ξ υ G N) (hB : MatrixLinearHelpersNs ev) {J : Type} [Fintype J]
    {w : J → ℕ} (hw : ∀ j, 0 < w j) (m : J → B[X][Y]) (j₀ : J) (c : ℕ) (Z : ∀ o, Set (CoreArithmeticNs226 (k o) (K o)))
    (IsConvexMeasureExistsPred82 : ∀ o, Finite (Z o) ∧ Nat.card (Z o) ≤ c)
    (h_exists_hyp_20 : ∀ o, ∀ Q ∈ Z o, ∃ s : J → K o, (∀ j, s j ∈ submoduleDef_316 (k o) (ξ o) (w j)) ∧
      ∑ j, aevalAeval (ξ o) (υ o) ((m j).map (mapRingHom (ev o))) * (s j *
          aevalAeval (ξ o) (υ o) (derivative ((G σ.polynomial_rings_eq_lem_6236).map (mapRingHom (ev o)))) ^ (w j * σ.coreArithmeticDef_362)) = 0 ∧
      ArtinGaloisNs998 ((w j₀ : ℤ) • submoduleSuppDef (k o) (ξ o)) (s j₀) Q) :
    ∃ u : J → B[X][Y], (∀ j, σ.IsArtinGaloisMemPred4 ev ξ υ G (w j) (u j)) ∧ G σ.polynomial_rings_eq_lem_6236 ∣ ∑ j, m j * u j ∧
      ∀ o, ∀ Q ∈ Z o, ArtinGaloisNs998 ((w j₀ : ℤ) • submoduleSuppDef (k o) (ξ o)) (σ.artinGaloisDef_856 ev ξ υ G o (w j₀) (u j₀)) Q := by
  classical
  have : ∀ o, Finite (Z o) := fun o => (IsConvexMeasureExistsPred82 o).1
  let e o : ∀ j, CoreArithmeticStruct2 (w j * σ.coreArithmeticDef_362 ^ 2) → K o := fun j q =>
    σ.artinGaloisDef_1272 (ξ o) (υ o) (fun c => (G c).map (mapRingHom (ev o))) (w j)
      (monomial q.1.2.val (monomial q.1.1.val 1))
  let U : ∀ o, Z o → Submodule (k o) (ArtinGaloisStruct438 w σ.coreArithmeticDef_362 → k o) := fun o Q =>
    (primeDef_20 Q.1 (((w j₀ : ℤ) • submoduleSuppDef (k o) (ξ o)) Q.1 - 1)).comap (artinGaloisDef_794 (e o) j₀)
  have key : ∀ o (Q : Z o), ∃ t : ArtinGaloisStruct438 w σ.coreArithmeticDef_362 → k o, t ∉ U o Q ∧ ∀ e : Option J,
      (G σ.polynomial_rings_eq_lem_6236).map (mapRingHom (ev o)) ∣ ∑ l, t l • (absDef_258 G N w m e l).map (mapRingHom (ev o)) := by
    intro o Q
    obtain ⟨s, hs, hc, hex⟩ := h_exists_hyp_20 o Q.1 Q.2
    obtain ⟨t, primeSpectrumIdealPrimeDef, matrix_linear_mem_lem_1702⟩ := (h o).sum_dvd_lem_4 hw (fun j => (m j).map (mapRingHom (ev o))) hs
    refine ⟨t, ?_, fun e => ?_⟩
    · rw [Submodule.mem_comap, artin_galois_iff_lem_46, artin_galois_eq_lem_3128, primeSpectrumIdealPrimeDef, hex, WithZero.exp_le_exp]
      omega
    · simp only [artin_galois_eq_lem_8420]
      cases e with
      | none =>
        have := (h o).sum_dvd_of_deriv_lem _ t primeSpectrumIdealPrimeDef 0 (by rw [map_zero, hc])
        simpa only [zero_sub, dvd_neg] using this
      | some j => exact matrix_linear_mem_lem_1702 j
  obtain ⟨t, ht, hU⟩ := hB.sum_dvd_of_submodule_card_lem (fun _ => (h.coeff_le_lem_2 hB σ.polynomial_rings_eq_lem_6236).1) (absDef_258 G N w m) c
    (fun o => Z o) (fun o => (IsConvexMeasureExistsPred82 o).2) U key
  have hT : ∀ j, σ.PolynomialRingsNs66 G N (σ.base 1) (w j) (mvpolyPolyAbsDef_68 t j false) (mvpolyPolyAbsDef_68 t j true) := fun j =>
    (sum_iff_lem_28 G N w m t j).2 (ht (some j))
  have hreg : ∀ j, σ.IsArtinGaloisMemPred4 ev ξ υ G (w j) (mvpolyPolyAbsDef_68 t j false) := fun j =>
    h.artin_galois_prop_lem_354 t j (hT j)
  refine ⟨fun j => mvpolyPolyAbsDef_68 t j false, hreg, by simpa only [sum_eq_lem_872] using ht none, fun o Q hQ => ?_⟩
  have hn := hU o ⟨Q, hQ⟩
  rw [Submodule.mem_comap, artin_galois_iff_lem_46, artin_galois_eq_lem_3128] at hn
  simp only [mvpolyPolyAbsDef_68, core_arithmetic_eq_lem_3072] at hn
  exact artin_galois_eq_lem_6440 ((artin_galois_iff_lem_392.1 ((hreg j₀).2 o)) Q) hn

end WittSubspaceNs8

end Arithmetic2.CurveReduction
