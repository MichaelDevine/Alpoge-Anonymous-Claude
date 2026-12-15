import Proofs.SchemesCurves.CoreArithmeticNs50ConvexMeasure20
import Proofs.PolynomialRings.PolynomialRingsNs510MatrixLinearNs66

noncomputable section
namespace Arithmetic2.CoreArithmeticNs50.PolynomialRingsNs510
open ArtinGaloisNs1868.V Polynomial SmoothCurve
open scoped Polynomial.Bivariate

variable {K L : Type} [Field K] [Field L] [Algebra K L] {m : ℕ} {R : Subring K}

def CoreArithmeticNs2238 (C O : Subring L) : Prop := C ≤ O ∧ ∀ x ∈ O, ∃ s ∈ C, IsMatrixLinearNeZeroPred60 O s ∧ s * x ∈ C

theorem CoreArithmeticNs2238.mono {C C' O : Subring L} (h : CoreArithmeticNs2238 C O) (le : C ≤ C') (le' : C' ≤ O) : CoreArithmeticNs2238 C' O :=
  ⟨le', fun x hx => let ⟨s, a, b, c⟩ := h.2 x hx; ⟨s, le a, b, le c⟩⟩

theorem schemes_curves_eq_lem_16 {O : Subring L} {x y : L} (h : IsMatrixLinearNeZeroPred60 O x) (h' : IsMatrixLinearNeZeroPred60 O y) : IsMatrixLinearNeZeroPred60 O (x * y) :=
  ⟨mul_ne_zero h.1 h'.1, mul_mem h.2.1 h'.2.1, mul_inv x y ▸ mul_mem h.2.2 h'.2.2⟩

theorem val_ne_zero_lem_50 {O : Subring L} {x : L} (h : IsMatrixLinearNeZeroPred60 O x) : IsMatrixLinearNeZeroPred60 O x⁻¹ :=
  ⟨inv_ne_zero h.1, h.2.2, (inv_inv x).symm ▸ h.2.1⟩

theorem schemes_curves_mem_lem_240 {O O' : Subring L} {x : L} (h : IsMatrixLinearNeZeroPred60 O x) (le : O ≤ O') : IsMatrixLinearNeZeroPred60 O' x :=
  ⟨h.1, le h.2.1, le h.2.2⟩

def polynomialRingsDef_20 (c : ComplexAnalyticNs64 K L m) : ComplexAnalyticNs64 K L 0 := ⟨c.φ, c.z, c.G, c.h, none⟩

theorem core_arithmetic_prop_lem_3592 {Q : Fin m → CoreArithmeticNs226 K L} {c : ComplexAnalyticNs64 K L m} (g : c.CoreArithmeticNs3170 R Q) {R' : Subring K} (le : R ≤ R') :
    (polynomialRingsDef_20 c).CoreArithmeticNs3170 R' Fin.elim0 :=
  ⟨g.tr, g.monic, g.degree, g.root, g.top, fun i j => ⟨le (g.coeff i j).1, le (g.coeff i j).2⟩, g.ne,
    let ⟨p, a, b⟩ := g.nodal; ⟨p, a, schemes_curves_mem_lem_240 b (matrix_linear_eq_lem_1564 le subset_rfl)⟩, fun j => j.elim0, fun j => j.elim0⟩

theorem matrix_linear_eq_lem_192 {t : Set L} {O : Subring L} (h : CoreArithmeticNs2238 (gen R t) O) {x y z : L} (le : gen R {x, y, z} ≤ O) :
    ∃ s ∈ gen R t, IsMatrixLinearNeZeroPred60 O s ∧ ∀ C, gen R t ≤ C → s⁻¹ ∈ C → gen R {x, y, z} ≤ C := by
  obtain ⟨a, a₁, a₂, a₃⟩ := h.2 x (le (witt_subspace_mem_lem_370 (by simp)))
  obtain ⟨b, b₁, b₂, b₃⟩ := h.2 y (le (witt_subspace_mem_lem_370 (by simp)))
  obtain ⟨c, c₁, c₂, c₃⟩ := h.2 z (le (witt_subspace_mem_lem_370 (by simp)))
  refine ⟨a * b * c, mul_mem (mul_mem a₁ b₁) c₁, schemes_curves_eq_lem_16 (schemes_curves_eq_lem_16 a₂ b₂) c₂, fun C hC hs =>
    ideal_eventually_lem.2 ⟨(ideal_eventually_lem.1 hC).1, ?_⟩⟩
  have := a₂.1
  have := b₂.1
  have := c₂.1
  rintro _ (rfl | rfl | rfl)
  · convert mul_mem hs (hC (mul_mem (mul_mem a₃ b₁) c₁)) using 1
    rw [SetLike.mem_coe]; congr! 1; field_simp
  · convert mul_mem hs (hC (mul_mem (mul_mem a₁ b₃) c₁)) using 1
    rw [SetLike.mem_coe]; congr! 1; field_simp
  · convert mul_mem hs (hC (mul_mem (mul_mem a₁ b₁) c₃)) using 1
    rw [SetLike.mem_coe]; congr! 1; field_simp

theorem polynomial_rings_mem_of_val_lem_8 {C : Subring L} {a x x' y p p' G G' : L} (ne : p' ≠ 0) (ha : a ∈ C) (k : a * y = x')
    (cr : x * p' = y * p) (v : IsMatrixLinearNeZeroPred60 C (x / G)) (v' : IsMatrixLinearNeZeroPred60 C (x' / G')) : p / G / (p' / G') ∈ C := by
  subst k
  convert mul_mem (mul_mem v.2.1 ha) v'.2.2 using 1
  obtain ⟨n₁, n₂⟩ := div_ne_zero_iff.1 v.1
  obtain ⟨n₃, n₄⟩ := div_ne_zero_iff.1 v'.1
  obtain ⟨h_le_hyp_5288, h_le_hyp_4538⟩ := mul_ne_zero_iff.1 n₃
  field_simp
  linear_combination -cr

theorem core_arithmetic_exists_lem_1036 {A B B' : Type} [CommRing A] [CommRing B] [CommRing B'] [Algebra A B] [Algebra A B'] (f : B' ≃+* B)
    (hf : ∀ a, f (algebraMap A B' a) = algebraMap A B a) {δ : Derivation A B B} {δ' : Derivation A B' B'}
    (h₁ : IsDualising δ) (h₁' : IsDualising δ') (h₂' : IsNodal δ') : ∃ a, ∀ x, f (δ' x) = a * δ (f x) := by
  obtain ⟨δ'', h_step_hyp_15278, -, k⟩ := convex_measure_le_lem_14 (RingEquiv.refl A) f hf h₁' h₂'
  obtain ⟨a, rfl⟩ := (AbelianHeightsStateNs.core_arithmetic_eq_lem_2052.val_fld_5958 A B).2 δ δ'' h₁ h_step_hyp_15278
  exact ⟨a, fun x => (k x).symm⟩

theorem core_arithmetic_eq_lem_22998 {s : Set L} {δ : Derivation R (gen R s) (gen R s)} (h₁ : IsDualising δ) (d : Derivation K L L)
    (x y : gen R s) : (δ x).1 * d y.1 = (δ y).1 * d x.1 :=
  polynomial_rings_eq_lem_1872 h₁ d (gen R s).subtype (fun a => d.map_algebraMap a.1) x y

theorem polynomial_rings_prop_lem_1754 {C C' : Subring L} (e : C = C') : ∃ f : C ≃+* C', ∀ x, (f x).1 = x.1 := by
  subst e
  exact ⟨.refl _, fun _ => rfl⟩

theorem mvpolyPolyDef_6 {s t : Set L} (e : gen R t = gen R s) {δ : Derivation R (gen R s) (gen R s)}
    {δ' : Derivation R (gen R t) (gen R t)} (h₁ : IsDualising δ) (h₁' : IsDualising δ') (h₂' : IsNodal δ')
    (d : Derivation K L L) (x : gen R s) (x' : gen R t) :
    ∃ a ∈ gen R s, ∃ y, a * y = (δ' x').1 ∧ (δ x).1 * d x'.1 = y * d x.1 := by
  obtain ⟨f, hf⟩ := polynomial_rings_prop_lem_1754 e
  obtain ⟨a, ha⟩ := core_arithmetic_exists_lem_1036 f (fun a => Subtype.ext ((hf _).trans
    ((core_arithmetic_eq_lem_18912 a).trans (core_arithmetic_eq_lem_18912 a).symm))) h₁ h₁' h₂'
  refine ⟨a, a.2, δ (f x'), ?_, ?_⟩
  · rw [← hf (δ' x'), ha, Subring.coe_mul]
  · rw [← hf x']
    exact core_arithmetic_eq_lem_22998 h₁ d x (f x')

variable [IsAlgClosed K] [CharZero K] [CoreArithmeticNs2252 K L]

theorem submoduleSubmoduleDef (free : IsDerivCoeffDegIffPred) {c : ComplexAnalyticNs64 K L 0} (g : c.CoreArithmeticNs3170 R Fin.elim0) {s : L} (hs : s ∈ c.ring R) (ne : s ≠ 0) :
    ∃ c' : ComplexAnalyticNs64 K L 0, c'.CoreArithmeticNs3170 R Fin.elim0 ∧ c'.φ = c.φ ∧ c'.val (derivative c'.G) = c.val (derivative c.G) ∧
      ∀ C, c'.ring R ≤ C ↔ c.ring R ≤ C ∧ s⁻¹ ∈ C := by
  obtain ⟨-, -, h₁, h₂, -⟩ := free K L 0 _ R c g
  obtain ⟨n, hn⟩ := (h₂ s).1 hs
  obtain ⟨p, -, hp, e⟩ := (h₁ _).1 hn
  let c' : ComplexAnalyticNs64 K L 0 := { c with h := c.h * p }
  have v : c'.val c'.h = c.val c.h * (c.val c.h ^ n * s) := by rw [← e]; exact map_mul (aevalAeval c.φ c.z) _ _
  have h0 := g.ne
  have key : ∀ C, c'.ring R ≤ C ↔ c.ring R ≤ C ∧ s⁻¹ ∈ C := fun C => by
    refine ⟨fun le => ?_, fun ⟨le, hi⟩ => ideal_eventually_lem.2 ⟨(ideal_eventually_lem.1 le).1, ?_⟩⟩
    · have le' : gen R {c.φ, c.z} ≤ C := (matrix_linear_eq_lem_1564 le_rfl (by rintro _ (rfl | rfl) <;> simp [c'])).trans le
      have a : (c.val c.h * (c.val c.h ^ n * s))⁻¹ ∈ C := v ▸ le (witt_subspace_mem_lem_370 (by simp))
      have b : c.val c.h ∈ C :=
        le' (SchemesCurvesNs288.artin_galois_mem_lem_720 (witt_subspace_mem_lem_370 (by simp)) (witt_subspace_mem_lem_370 (by simp)) fun i j => (g.coeff i j).2)
      refine ⟨ideal_eventually_lem.2 ⟨(ideal_eventually_lem.1 le).1, ?_⟩, ?_⟩
      · rintro _ (rfl | rfl | rfl)
        · exact le' (witt_subspace_mem_lem_370 (by simp))
        · exact le' (witt_subspace_mem_lem_370 (by simp))
        · convert mul_mem a (le' hn) using 1
          rw [SetLike.mem_coe]; congr! 1; field_simp
      · convert mul_mem a (pow_mem b (n + 1)) using 1
        field_simp
        ring
    · rintro _ (rfl | rfl | rfl)
      · exact le (witt_subspace_mem_lem_370 (by simp [c']))
      · exact le (witt_subspace_mem_lem_370 (by simp [c']))
      · have a : (c.val c.h)⁻¹ ∈ C := le (witt_subspace_mem_lem_370 (by simp))
        rw [v, mul_inv, mul_inv, ← inv_pow]
        exact mul_mem a (mul_mem (pow_mem a n) hi)
  refine ⟨c', ⟨g.tr, g.monic, g.degree, g.root, g.top, fun i j => ⟨(g.coeff i j).1, ?_⟩, by rw [v]; simp [h0, ne],
    let ⟨p, a, b⟩ := g.nodal; ⟨p, a, schemes_curves_mem_lem_240 b ((key _).1 le_rfl).1⟩, fun j => j.elim0, fun j => j.elim0⟩,
    rfl, rfl, key⟩
  simp only [c', coeff_mul, finsetSum_coeff]
  exact sum_mem fun _ _ => sum_mem fun _ _ => mul_mem (g.coeff _ _).2 (hp _ _)

theorem statement_type_bridge (ring : IsAbsExistsPred186) {c c' : ComplexAnalyticNs64 K L 0} (g : c.CoreArithmeticNs3170 R Fin.elim0) (g' : c'.CoreArithmeticNs3170 R Fin.elim0)
    (e : c'.ring R = c.ring R) (d : Derivation K L L) (ne : d c'.φ ≠ 0) :
    d c.φ / c.val (derivative c.G) / (d c'.φ / c'.val (derivative c'.G)) ∈ c.ring R := by
  obtain ⟨⟨δ, h₁, -, u⟩, -⟩ := ring K L 0 _ R c g
  obtain ⟨⟨δ', h₁', h₂', u'⟩, -⟩ := ring K L 0 _ R c' g'
  obtain ⟨a, ha, y, k, cr⟩ := mvpolyPolyDef_6 e h₁ h₁' h₂' d ⟨c.φ, witt_subspace_mem_lem_370 (.inl rfl)⟩ ⟨c'.φ, witt_subspace_mem_lem_370 (.inl rfl)⟩
  exact polynomial_rings_mem_of_val_lem_8 ne ha k cr (u _ rfl) (schemes_curves_mem_lem_240 (u' _ rfl) e.le)

theorem abelian_heights_eq_lem_24 (free : IsDerivCoeffDegIffPred) (ring : IsAbsExistsPred186) {Q : Fin m → CoreArithmeticNs226 K L} {c c' : ComplexAnalyticNs64 K L m} {R' : Subring K}
    (g : c.CoreArithmeticNs3170 R Q) (g' : c'.CoreArithmeticNs3170 R' Q) {O : Subring L} (l : CoreArithmeticNs2238 (c.ring R) O) (l' : CoreArithmeticNs2238 (c'.ring R') O)
    (d : Derivation K L L) (ne : d c'.φ ≠ 0) :
    d c.φ / c.val (derivative c.G) / (d c'.φ / c'.val (derivative c'.G)) ∈ O := by
  let S := O.comap (algebraMap K L)
  have le : R ≤ S := (ideal_eventually_lem.1 l.1).1
  have le' : R' ≤ S := (ideal_eventually_lem.1 l'.1).1
  have p : CoreArithmeticNs2238 ((polynomialRingsDef_20 c).ring S) O := l.mono (matrix_linear_eq_lem_1564 le subset_rfl) (ideal_eventually_lem.2 ⟨fun _ a => a, (ideal_eventually_lem.1 l.1).2⟩)
  have p' : CoreArithmeticNs2238 ((polynomialRingsDef_20 c').ring S) O :=
    l'.mono (matrix_linear_eq_lem_1564 le' subset_rfl) (ideal_eventually_lem.2 ⟨fun _ a => a, (ideal_eventually_lem.1 l'.1).2⟩)
  obtain ⟨s, s₁, s₂, s₃⟩ := matrix_linear_eq_lem_192 p p'.1
  obtain ⟨c₁, g₁, a₁, b₁, k₁⟩ := submoduleSubmoduleDef free (core_arithmetic_prop_lem_3592 g le) s₁ s₂.1
  have o₁ := (k₁ O).2 ⟨p.1, s₂.2.2⟩
  have i₁ := s₃ _ ((k₁ _).1 le_rfl).1 ((k₁ _).1 le_rfl).2
  obtain ⟨t, t₁, t₂, t₃⟩ := matrix_linear_eq_lem_192 p' o₁
  obtain ⟨c₂, g₂, a₂, b₂, k₂⟩ := submoduleSubmoduleDef free g₁ (i₁ t₁) t₂.1
  obtain ⟨c₃, g₃, a₃, b₃, k₃⟩ := submoduleSubmoduleDef free (core_arithmetic_prop_lem_3592 g' le') t₁ t₂.1
  have e₂ := (k₂ _).1 le_rfl
  have e₃ := (k₃ _).1 le_rfl
  have := statement_type_bridge ring g₂ g₃ (le_antisymm ((k₃ _).2 ⟨i₁.trans e₂.1, e₂.2⟩) ((k₂ _).2 ⟨t₃ _ e₃.1 e₃.2, e₃.2⟩)) d
    (a₃ ▸ ne)
  rw [a₃, b₃, a₂, b₂, a₁, b₁] at this
  exact (k₂ O).2 ⟨o₁, t₂.2.2⟩ this

end Arithmetic2.CoreArithmeticNs50.PolynomialRingsNs510
