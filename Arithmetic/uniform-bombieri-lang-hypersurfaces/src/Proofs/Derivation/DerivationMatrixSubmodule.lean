module
public import Proofs.Measure.MeasureDerivationMatrixEq
public import Proofs.Matrix.MatrixSubalgebraComplexEq

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open Matrix Complex

variable {g : ℕ}

open aux_sym_5167.AuxStruct51 aux_sym_5167.AuxNs256

section Lift

variable {M : ℕ}

def derivationComplexDef_2 (t : optionDef_95 g) : Derivation ℂ (auxDef_9557 g) (auxDef_9557 g) :=
  (derivation_alg_hom_eq_of_localization_lem_2 (nonZeroDivisors (auxDef_10433 g)) (derivationComplexDef_5 t)).choose

@[simp]
theorem alg_hom_lem_172 (t : optionDef_95 g) (F : auxDef_10433 g) :
    derivationComplexDef_2 t (algebraMap (auxDef_10433 g) (auxDef_9557 g) F) =
      algebraMap (auxDef_10433 g) (auxDef_9557 g) (derivationComplexDef_5 t F) :=
  (derivation_alg_hom_eq_of_localization_lem_2 (nonZeroDivisors (auxDef_10433 g)) (derivationComplexDef_5 t)).choose_spec F

theorem alg_hom_eq_lem_15 (F : aux_sym_765 g) :
    algHomComplexDef_19 g F = algebraMap (auxDef_10433 g) (auxDef_9557 g) (algHomComplexDef_21 g F) := rfl

theorem aux_eq_zero_lem_702 (j : Fin g) (F : aux_sym_765 g) : derivationComplexDef_9 j (algHomComplexDef_19 g F) = 0 := by
  rw [alg_hom_eq_lem_15, alg_hom_lem_183, aux_eq_zero_lem_545, map_zero]

theorem aux_lem_19818 (t : optionDef_95 g) (F : aux_sym_765 g) :
    derivationComplexDef_2 t (algHomComplexDef_19 g F) =
      algHomComplexDef_19 g (AuxNs6910.derivation_aux_2 (aux_sym_1936 g) (Pi.single t 1) F) := by
  rw [alg_hom_eq_lem_15, alg_hom_lem_172, aux_lem_16343]
  rfl

def auxDef_9442 (g : ℕ) : auxDef_9557 g := algHomComplexDef_19 g (auxDef_13853 g)

def algHomComplexDef_5 (g : ℕ) : auxDef_9557 g := algebraMap ℂ (auxDef_9557 g) (2 * Real.pi * I)

def multisetDef_5 (s : Multiset (Fin g)) (M : ℕ) (e : aux_sym_10374 g M) : auxDef_9557 g :=
  algHomComplexDef_19 g (multisetDef_2 s M e)

theorem aux_eq_lem_5000 (e : aux_sym_10374 g M) :
    algHomComplexDef_19 g (aux_sym_3115 M e) = auxDef_9442 g * multisetDef_5 0 M e := by
  rw [aux_sym_3115, map_mul]
  rfl

theorem aux_ne_zero_lem_107 : auxDef_9442 g ≠ 0 := by
  refine (map_ne_zero_iff (algHomComplexDef_19 g) aux_injective_lem_72).2 fun h => ?_
  obtain ⟨t, ht⟩ := complex_nonempty_lem (g := g)
  obtain ⟨x, -, hx⟩ := eq_of_matrix_complex_lem_290 (τ := matrixComplexSumDef_14 t) ht 1
  have h1 : AuxNs6910.aux_sym_42 x (auxDef_13853 g) = 1 := hx
  rw [h, map_zero] at h1
  exact zero_ne_one h1

def multisetDef_4 (s : Multiset (Fin g)) (M : ℕ) (e : aux_sym_10374 g M) : auxDef_10433 g :=
  auxDef_2393 g * complexMultisetDef s M 1 e

def algHomMultisetDef (s : Multiset (Fin g)) (M : ℕ) (e : aux_sym_10374 g M) : auxDef_9557 g :=
  algebraMap (auxDef_10433 g) (auxDef_9557 g) (multisetDef_4 s M e)

theorem aux_eq_lem_6515 (e : aux_sym_10374 g M) : algHomDef_256 M e = algHomMultisetDef 0 M e := rfl

theorem aux_ne_zero_lem_761 (e : aux_sym_10374 g M) : algHomMultisetDef 0 M e ≠ 0 :=
  aux_ne_zero_lem_680 M e

theorem eq_of_multiset_lem_11 (j : Fin g) (s : Multiset (Fin g)) (e : aux_sym_10374 g M) :
    derivationComplexDef_9 j (algHomMultisetDef s M e) = algHomMultisetDef (j ::ₘ s) M e := by
  rw [algHomMultisetDef, alg_hom_lem_183, multisetDef_4, Derivation.leibniz, aux_eq_zero_lem_1531,
    eq_of_multiset_lem_8, smul_zero, add_zero, smul_eq_mul]
  rfl

theorem eq_zero_of_multiset_lem (s : Multiset (Fin g)) (e : aux_sym_10374 g M) :
    derivationComplexDef_2 none (algHomMultisetDef s M e) = 0 := by
  rw [algHomMultisetDef, alg_hom_lem_172, multisetDef_4, Derivation.leibniz, aux_eq_zero_lem_1291,
    eq_zero_of_multiset_lem_2, smul_zero, smul_zero, add_zero, map_zero]

theorem eq_of_multiset_lem_5 (p : auxDef_8359 g) (s : Multiset (Fin g)) (e : aux_sym_10374 g M) :
    derivationComplexDef_2 (some p) (algHomMultisetDef s M e) = algHomComplexDef_5 g * algHomMultisetDef (p.1.1 ::ₘ p.1.2 ::ₘ s) M e := by
  have h : derivationComplexDef_5 (some p) (multisetDef_4 s M e) =
      algebraMap ℂ (auxDef_10433 g) (2 * Real.pi * I) * multisetDef_4 (p.1.1 ::ₘ p.1.2 ::ₘ s) M e := by
    rw [multisetDef_4, multisetDef_4, Derivation.leibniz, aux_eq_zero_lem_1291,
      complex_of_multiset_lem_4, smul_zero, add_zero, smul_eq_mul, Algebra.smul_def]
    ring
  rw [algHomMultisetDef, alg_hom_lem_172, h, map_mul, ← IsScalarTower.algebraMap_apply]
  rfl

private theorem eq_of_complex_lem_561 {ι : Type} [Fintype ι] {U : TopologicalSpace.Opens (ι → ℂ)} {F G : AuxNs6910 U}
    (h : ∀ x, AuxNs6910.aux_sym_42 x F = AuxNs6910.aux_sym_42 x G) : F = G :=
  Subtype.ext (funext h)

private theorem complex_eq_of_multiset_lem_2 (s : Multiset (Fin g)) (e : aux_sym_10374 g M) (x : complexDef_120 g) :
    AuxNs6910.aux_sym_42 x (multisetDef_4 s M e) = x.1 (.inr none) *
      matrixComplexMultisetDef_6 s M (matrixDef_67 fun t => x.1 (.inl t)) ((1 : ℂ) • fun j => x.1 (.inr (some j))) e := rfl

private theorem of_multiset_lem (s : Multiset (Fin g)) (e : aux_sym_10374 g M) (x : complexDef_120 g) :
    AuxNs6910.aux_sym_42 x (algHomComplexDef_21 g (multisetDef_2 s M e)) =
      matrixComplexMultisetDef_6 s M (matrixDef_67 fun t => x.1 (.inl t)) 0 e := by
  rw [← eq_of_multiset_lem_4]
  show matrixComplexMultisetDef_6 s M _ ((0 : ℂ) • fun j => x.1 (.inr (some j))) e = _
  rw [zero_smul]

private theorem eq_of_multiset_lem (s : Multiset (Fin g)) (e : aux_sym_10374 g M) (x : aux_sym_1936 g) :
    AuxNs6910.aux_sym_42 x (multisetDef_2 s M e) = matrixComplexMultisetDef_6 s M (matrixDef_67 x.1) 0 e := rfl

abbrev auxDef_4739 (g M : ℕ) := aux_sym_10374 g M × aux_sym_10374 g M × aux_sym_10374 g M × aux_sym_10374 g M

def auxDef_4093 (j k : Fin g) (a b : aux_sym_10374 g M) : auxDef_9557 g :=
  algHomMultisetDef {j, k} M a * algHomMultisetDef 0 M b + algHomMultisetDef 0 M a * algHomMultisetDef {j, k} M b -
    algHomMultisetDef {j} M a * algHomMultisetDef {k} M b - algHomMultisetDef {k} M a * algHomMultisetDef {j} M b

theorem alg_hom_complex_mem_lem (hM : 0 < M) (h2 : 2 ∣ M) {a b c d : aux_sym_10374 g M}
    (h : auxDef_13923 a b c d) :
    ∃ l : auxDef_4739 g M → ℂ, (∀ x, l x ∈ subalgebraComplexExpDef M) ∧
      (2 : auxDef_9557 g) ^ g * multisetDef_5 0 M c * multisetDef_5 0 M d * (algHomMultisetDef 0 M a * algHomMultisetDef 0 M b) =
        ∑ x, algebraMap ℂ (auxDef_9557 g) (l x) * algHomMultisetDef 0 M x.1 * algHomMultisetDef 0 M x.2.1 *
          (multisetDef_5 0 M x.2.2.1 * multisetDef_5 0 M x.2.2.2) ∧
      ∀ j k : Fin g, (2 : auxDef_9557 g) ^ g * multisetDef_5 0 M c * multisetDef_5 0 M d * auxDef_4093 j k a b =
        ∑ x, algebraMap ℂ (auxDef_9557 g) (l x) * algHomMultisetDef 0 M x.1 * algHomMultisetDef 0 M x.2.1 *
          (multisetDef_5 {j, k} M x.2.2.1 * multisetDef_5 0 M x.2.2.2 + multisetDef_5 0 M x.2.2.1 * multisetDef_5 {j, k} M x.2.2.2 +
            multisetDef_5 {j} M x.2.2.1 * multisetDef_5 {k} M x.2.2.2 + multisetDef_5 {k} M x.2.2.1 * multisetDef_5 {j} M x.2.2.2) := by
  obtain ⟨l, hl, H⟩ := matrix_complex_mem_lem_3 hM h2 h
  refine ⟨l, hl, ?_, fun j k => ?_⟩
  · have key : (2 : auxDef_10433 g) ^ g * algHomComplexDef_21 g (multisetDef_2 0 M c) * algHomComplexDef_21 g (multisetDef_2 0 M d) *
        (multisetDef_4 0 M a * multisetDef_4 0 M b) =
        ∑ x, algebraMap ℂ (auxDef_10433 g) (l x) * multisetDef_4 0 M x.1 * multisetDef_4 0 M x.2.1 *
          (algHomComplexDef_21 g (multisetDef_2 0 M x.2.2.1) * algHomComplexDef_21 g (multisetDef_2 0 M x.2.2.2)) := by
      refine eq_of_complex_lem_561 fun x => ?_
      have hx : AuxNs1421 (matrixDef_67 fun t => x.1 (.inl t)) := x.2
      have H0 := congrArg (x.1 (.inr none) ^ 2 * ·)
        (H _ hx ((1 : ℂ) • fun j => x.1 (.inr (some j)))).1
      simp only [Finset.mul_sum] at H0
      simp only [map_mul, map_sum, map_pow, map_ofNat, AlgHom.commutes, Algebra.algebraMap_self_apply, complex_eq_of_multiset_lem_2,
        of_multiset_lem]
      convert H0 using 1
      · ring
      · exact Finset.sum_congr rfl fun _ _ => by ring
    have := congrArg (algebraMap (auxDef_10433 g) (auxDef_9557 g)) key
    simp only [map_mul, map_sum, map_pow, map_ofNat, ← IsScalarTower.algebraMap_apply] at this
    exact this
  · have key : (2 : auxDef_10433 g) ^ g * algHomComplexDef_21 g (multisetDef_2 0 M c) * algHomComplexDef_21 g (multisetDef_2 0 M d) *
        (multisetDef_4 {j, k} M a * multisetDef_4 0 M b + multisetDef_4 0 M a * multisetDef_4 {j, k} M b -
          multisetDef_4 {j} M a * multisetDef_4 {k} M b - multisetDef_4 {k} M a * multisetDef_4 {j} M b) =
        ∑ x, algebraMap ℂ (auxDef_10433 g) (l x) * multisetDef_4 0 M x.1 * multisetDef_4 0 M x.2.1 *
          (algHomComplexDef_21 g (multisetDef_2 {j, k} M x.2.2.1) * algHomComplexDef_21 g (multisetDef_2 0 M x.2.2.2) +
            algHomComplexDef_21 g (multisetDef_2 0 M x.2.2.1) * algHomComplexDef_21 g (multisetDef_2 {j, k} M x.2.2.2) +
            algHomComplexDef_21 g (multisetDef_2 {j} M x.2.2.1) * algHomComplexDef_21 g (multisetDef_2 {k} M x.2.2.2) +
            algHomComplexDef_21 g (multisetDef_2 {k} M x.2.2.1) * algHomComplexDef_21 g (multisetDef_2 {j} M x.2.2.2)) := by
      refine eq_of_complex_lem_561 fun x => ?_
      have hx : AuxNs1421 (matrixDef_67 fun t => x.1 (.inl t)) := x.2
      have H2 := congrArg (x.1 (.inr none) ^ 2 * ·)
        ((H _ hx ((1 : ℂ) • fun j => x.1 (.inr (some j)))).2 j k)
      simp only [Finset.mul_sum] at H2
      simp only [map_mul, map_sum, map_pow, map_ofNat, map_add, map_sub, AlgHom.commutes, Algebra.algebraMap_self_apply,
        complex_eq_of_multiset_lem_2, of_multiset_lem]
      convert H2 using 1
      · ring
      · exact Finset.sum_congr rfl fun _ _ => by ring
    have := congrArg (algebraMap (auxDef_10433 g) (auxDef_9557 g)) key
    simp only [map_mul, map_sum, map_pow, map_ofNat, map_add, map_sub, ← IsScalarTower.algebraMap_apply] at this
    exact this

theorem alg_hom_complex_eq_zero_lem_3 (hM : 0 < M) (h2 : 2 ∣ M) {a b c d : aux_sym_10374 g M}
    (h : auxDef_13923 a b c d) :
    ∃ l : auxDef_4739 g M → ℂ, (∀ x, l x ∈ subalgebraComplexExpDef M) ∧
      ∑ x, algebraMap ℂ (auxDef_9557 g) (l x) * multisetDef_5 0 M x.1 * multisetDef_5 0 M x.2.1 * multisetDef_5 0 M x.2.2.1 *
        multisetDef_5 0 M x.2.2.2 = 0 ∧
      ∀ j k : Fin g, (2 : auxDef_9557 g) ^ g * multisetDef_5 0 M c * multisetDef_5 0 M d *
          (multisetDef_5 {j} M a * multisetDef_5 {k} M b + multisetDef_5 {k} M a * multisetDef_5 {j} M b) =
        ∑ x, algebraMap ℂ (auxDef_9557 g) (l x) * multisetDef_5 0 M x.1 * multisetDef_5 0 M x.2.1 * multisetDef_5 0 M x.2.2.1 *
          multisetDef_5 {j, k} M x.2.2.2 := by
  obtain ⟨l, hl, H⟩ := matrix_complex_eq_zero_lem hM h2 h
  refine ⟨l, hl, ?_, fun j k => ?_⟩
  · have key : ∑ x, algebraMap ℂ (aux_sym_765 g) (l x) * multisetDef_2 0 M x.1 * multisetDef_2 0 M x.2.1 *
        multisetDef_2 0 M x.2.2.1 * multisetDef_2 0 M x.2.2.2 = 0 := by
      refine eq_of_complex_lem_561 fun x => ?_
      simp only [map_mul, map_sum, map_zero, AlgHom.commutes, Algebra.algebraMap_self_apply, eq_of_multiset_lem]
      exact (H _ x.2).1
    have := congrArg (algHomComplexDef_19 g) key
    simp only [map_mul, map_sum, map_zero, AlgHom.commutes] at this
    exact this
  · have key : (2 : aux_sym_765 g) ^ g * multisetDef_2 0 M c * multisetDef_2 0 M d *
        (multisetDef_2 {j} M a * multisetDef_2 {k} M b + multisetDef_2 {k} M a * multisetDef_2 {j} M b) =
        ∑ x, algebraMap ℂ (aux_sym_765 g) (l x) * multisetDef_2 0 M x.1 * multisetDef_2 0 M x.2.1 *
          multisetDef_2 0 M x.2.2.1 * multisetDef_2 {j, k} M x.2.2.2 := by
      refine eq_of_complex_lem_561 fun x => ?_
      simp only [map_mul, map_sum, map_add, map_pow, map_ofNat, AlgHom.commutes, Algebra.algebraMap_self_apply,
        eq_of_multiset_lem]
      exact (H _ x.2).2 j k
    have := congrArg (algHomComplexDef_19 g) key
    simp only [map_mul, map_sum, map_add, map_pow, map_ofNat, AlgHom.commutes] at this
    exact this

def auxDef_1063 (M : ℕ) (e : aux_sym_10374 g M) (t : optionDef_95 g) : auxDef_9557 g :=
  algHomComplexDef_19 g (AuxNs6910.derivation_aux_2 (aux_sym_1936 g) (Pi.single t 1) (aux_sym_3115 M e))

@[simp]
theorem aux_eq_lem_1584 (e : aux_sym_10374 g M) : auxDef_1063 M e none = multisetDef_5 0 M e := by
  rw [auxDef_1063, aux_sym_3115, Derivation.leibniz, aux_eq_lem_4599, eq_zero_of_multiset_lem_3, ite_eq_left rfl,
    smul_zero, zero_add, smul_eq_mul, mul_one]
  rfl

@[simp]
theorem aux_eq_lem_10171 (e : aux_sym_10374 g M) (p : auxDef_8359 g) :
    auxDef_1063 M e (some p) = algHomComplexDef_5 g * auxDef_9442 g * multisetDef_5 {p.1.1, p.1.2} M e := by
  rw [auxDef_1063, aux_sym_3115, Derivation.leibniz, aux_eq_lem_4599, complex_of_multiset_lem,
    ite_eq_right (Option.some_ne_none p), smul_zero, add_zero, smul_eq_mul, map_mul, map_smul, Algebra.smul_def]
  simp only [algHomComplexDef_5, auxDef_9442, multisetDef_5]
  rw [show (p.1.1 ::ₘ p.1.2 ::ₘ 0 : Multiset (Fin g)) = {p.1.1, p.1.2} from rfl]
  ring

def auxDef_13852 (M : ℕ) (a b : aux_sym_10374 g M) (t : optionDef_95 g) : auxDef_9557 g :=
  t.elim (2 * algHomMultisetDef 0 M a * algHomMultisetDef 0 M b) fun p =>
    algHomComplexDef_5 g * auxDef_9442 g * auxDef_4093 p.1.1 p.1.2 a b

def auxDef_9028 (M : ℕ) (a b : aux_sym_10374 g M) (t : optionDef_95 g) : auxDef_9557 g :=
  t.elim 0 fun p => algHomComplexDef_5 g * auxDef_9442 g *
    (multisetDef_5 {p.1.1} M a * multisetDef_5 {p.1.2} M b + multisetDef_5 {p.1.2} M a * multisetDef_5 {p.1.1} M b)

variable {B : Type} [CommRing B] [Algebra B (auxDef_9557 g)]

variable (B M) in
def submoduleDef_109 : Submodule B (optionDef_95 g → auxDef_9557 g) := Submodule.span B (Set.range (auxDef_1063 M))

variable (B M) in
def submoduleDef_42 : Submodule B (optionDef_95 g → auxDef_9557 g) :=
  Submodule.span B {v | ∃ a b : aux_sym_10374 g M, ∃ w ∈ submoduleDef_109 M B,
    v = (algHomMultisetDef 0 M a * algHomMultisetDef 0 M b) • w}

theorem aux_lem_30936 {r e a b : aux_sym_10374 g M} (ha : auxDef_4810 a r) (hb : auxDef_4810 b e) :
    auxDef_13923 r e a b := by
  intro j
  obtain ⟨h1, h2⟩ := ha j
  obtain ⟨h3, h4⟩ := hb j
  constructor <;> rw [Nat.even_iff] <;> omega

theorem AuxNs4417.mem_of_submodule_lem_125 {c : ℕ} {V : Type} [AddCommGroup V] [Module B V]
    (T : AuxNs4417 g M c B) {N : Submodule B V} {v : V} (r e : aux_sym_10374 g M)
    (h : ∀ a b, auxDef_4810 a r → auxDef_4810 b e → (2 ^ g * T.null a * T.null b) • v ∈ N) : v ∈ N := by
  have key : ∀ (s : aux_sym_10374 g M) (w : V), (∀ a, auxDef_4810 a s → T.null a • w ∈ N) → w ∈ N := by
    intro s w hw
    have hle : Ideal.span (T.null '' {a | auxDef_4810 a s}) ≤ N.comap (LinearMap.toSpanSingleton B V w) := by
      rw [Ideal.span_le]
      rintro _ ⟨a, ha, rfl⟩
      simpa using hw a ha
    rw [T.ideal_fld_2 s, top_le_iff] at hle
    have h1 : (1 : B) ∈ N.comap (LinearMap.toSpanSingleton B V w) := hle ▸ Submodule.mem_top
    simpa using h1
  have h2 : (2 ^ g : B) • v ∈ N := key r _ fun a ha => key e _ fun b hb => by
    rw [smul_smul, smul_smul]
    convert h a b ha hb using 2
    ring
  obtain ⟨u, hu⟩ := T.aux_sym_2710.pow g
  have h3 := N.smul_mem (↑u⁻¹ : B) h2
  rwa [← hu, smul_smul, Units.inv_mul, one_smul] at h3

theorem AuxNs4417.alg_hom_eq_lem_210 {c : ℕ} (T : AuxNs4417 g M c B) (a : aux_sym_10374 g M) :
    algebraMap B (auxDef_9557 g) (T.null a) = auxDef_9442 g * multisetDef_5 0 M a := by
  rw [T.alg_hom_fld_14, aux_eq_lem_5000]

theorem AuxNs4417.aux_mem_lem_915 {c : ℕ} (hM : 0 < M) (h2 : 2 ∣ M) (T : AuxNs4417 g M c B)
    (r e : aux_sym_10374 g M) : auxDef_9442 g • auxDef_9028 M r e ∈ submoduleDef_109 M B := by
  refine T.mem_of_submodule_lem_125 r e fun a b ha hb => ?_
  obtain ⟨l, hl, H0, H2⟩ := alg_hom_complex_eq_zero_lem_3 hM h2 (aux_lem_30936 ha hb)
  choose β hβ using fun x => T.alg_hom_eq_lem_324 hM (hl x)
  have heq : (2 ^ g * T.null a * T.null b) • (auxDef_9442 g • auxDef_9028 M r e) =
      ∑ x, (β x * T.null x.1 * T.null x.2.1 * T.null x.2.2.1) • auxDef_1063 M x.2.2.2 := by
    funext t
    simp only [Finset.sum_apply, Pi.smul_apply]
    simp only [Algebra.smul_def, Algebra.algebraMap_self_apply, map_mul, map_pow, map_ofNat, T.alg_hom_eq_lem_210, hβ]
    cases t with
    | none =>
      have := congrArg (auxDef_9442 g ^ 3 * ·) H0
      simp only [Finset.mul_sum, mul_zero] at this
      simp only [auxDef_9028, Option.elim_none, mul_zero, aux_eq_lem_1584]
      refine (Eq.trans (Finset.sum_congr rfl fun x _ => ?_) this).symm
      ring
    | some p =>
      have := congrArg (auxDef_9442 g ^ 4 * algHomComplexDef_5 g * ·) (H2 p.1.1 p.1.2)
      simp only [Finset.mul_sum] at this
      simp only [auxDef_9028, Option.elim_some, aux_eq_lem_10171]
      convert this using 1
      · ring
      · exact Finset.sum_congr rfl fun x _ => by ring
  rw [heq]
  exact Submodule.sum_mem _ fun x _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)

theorem AuxNs4417.aux_mem_lem_2142 {c : ℕ} (hM : 0 < M) (h2 : 2 ∣ M) (T : AuxNs4417 g M c B)
    (a b : aux_sym_10374 g M) : (auxDef_9442 g)⁻¹ • auxDef_13852 M a b ∈ submoduleDef_42 M B := by
  refine T.mem_of_submodule_lem_125 a b fun c₁ c₂ hc₁ hc₂ => ?_
  obtain ⟨l, hl, H0, H2⟩ := alg_hom_complex_mem_lem hM h2 (aux_lem_30936 hc₁ hc₂)
  choose β hβ using fun x => T.alg_hom_eq_lem_324 hM (hl x)
  have hκ := aux_ne_zero_lem_107 (g := g)
  have heq : (2 ^ g * T.null c₁ * T.null c₂) • ((auxDef_9442 g)⁻¹ • auxDef_13852 M a b) =
      ∑ x, β x • ((algHomMultisetDef 0 M x.1 * algHomMultisetDef 0 M x.2.1) • (T.null x.2.2.1 • auxDef_1063 M x.2.2.2 +
        T.null x.2.2.2 • auxDef_1063 M x.2.2.1 + auxDef_9442 g • auxDef_9028 M x.2.2.1 x.2.2.2)) := by
    funext t
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.add_apply]
    simp only [Algebra.smul_def, Algebra.algebraMap_self_apply, map_mul, map_pow, map_ofNat, T.alg_hom_eq_lem_210, hβ]
    cases t with
    | none =>
      have := congrArg (2 * auxDef_9442 g * ·) H0
      simp only [Finset.mul_sum] at this
      simp only [auxDef_13852, auxDef_9028, Option.elim_none, mul_zero, add_zero, aux_eq_lem_1584]
      convert this using 1
      · field_simp
      · exact Finset.sum_congr rfl fun x _ => by ring
    | some p =>
      have := congrArg (auxDef_9442 g ^ 2 * algHomComplexDef_5 g * ·) (H2 p.1.1 p.1.2)
      simp only [Finset.mul_sum] at this
      simp only [auxDef_13852, auxDef_9028, Option.elim_some, aux_eq_lem_10171]
      convert this using 1
      · field_simp
      · exact Finset.sum_congr rfl fun x _ => by ring
  rw [heq]
  refine Submodule.sum_mem _ fun x _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨x.1, x.2.1, _, ?_, rfl⟩)
  exact add_mem (add_mem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩))
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩))) (T.aux_mem_lem_915 hM h2 _ _)

end Lift

end aux_sym_5167.aux_sym_6953
