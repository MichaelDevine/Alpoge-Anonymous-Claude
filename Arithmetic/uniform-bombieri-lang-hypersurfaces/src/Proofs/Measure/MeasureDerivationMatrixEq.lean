module
public import Proofs.Derivation.DerivationMatrixIdeal
public import Proofs.Matrix.MatrixSubalgebraComplex
public import Proofs.MvPolynomial.MvpolySubmoduleIdealMem3

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open Matrix Complex

variable {g : ℕ}

open aux_sym_5167.AuxStruct51 aux_sym_5167.AuxNs256

private theorem alg_hom_eq_lem_401 (F : aux_sym_765 g) :
    algHomComplexDef_19 g F = algebraMap (auxDef_10433 g) (auxDef_9557 g) (algHomComplexDef_21 g F) := rfl

theorem eq_zero_of_localization_lem_2 (j : Fin g) (x : FractionRing (aux_sym_765 g)) :
    derivationComplexDef_9 j (localizationRingHomDef_4 g x) = 0 := by
  have hb : ∀ F : aux_sym_765 g,
      derivationComplexDef_9 j (localizationRingHomDef_4 g (algebraMap (aux_sym_765 g) (FractionRing (aux_sym_765 g)) F)) = 0 := by
    intro F
    rw [localizationRingHomDef_4, IsFractionRing.lift_algebraMap]
    change derivationComplexDef_9 j (algHomComplexDef_19 g F) = 0
    rw [alg_hom_eq_lem_401, alg_hom_lem_183, aux_eq_zero_lem_545, map_zero]
  obtain ⟨p, q, -, rfl⟩ := IsFractionRing.div_surjective (A := aux_sym_765 g) x
  rw [map_div₀, Derivation.leibniz_div, hb, hb]
  simp

private theorem aux_eq_lem_8380 {M : ℕ} (hM : 0 < M) : auxDef_11426 M ^ (8 * M) = exp (2 * Real.pi * I / M) := by
  have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  rw [auxDef_11426, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  field_simp

theorem AuxNs4417.alg_hom_eq_lem_324 {M c : ℕ} {B : Type} [CommRing B] [Algebra B (auxDef_9557 g)] (hM : 0 < M)
    (T : AuxNs4417 g M c B) {x : ℂ} (hx : x ∈ subalgebraComplexExpDef M) :
    ∃ b : B, algebraMap B (auxDef_9557 g) b = algebraMap ℂ (auxDef_9557 g) x := by
  rw [subalgebraComplexExpDef] at hx
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    rw [Set.mem_singleton_iff] at hx
    subst hx
    exact ⟨T.root ^ (8 * M), by rw [map_pow, T.alg_hom_complex_fld, ← map_pow, aux_eq_lem_8380 hM]⟩
  | algebraMap n => exact ⟨n, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨⟨b, hb⟩, b', hb'⟩ := And.intro hx hy
    exact ⟨b + b', by rw [(algebraMap B (auxDef_9557 g)).map_add, (algebraMap ℂ (auxDef_9557 g)).map_add, hb, hb']⟩
  | mul x y _ _ hx hy =>
    obtain ⟨⟨b, hb⟩, b', hb'⟩ := And.intro hx hy
    exact ⟨b * b', by rw [(algebraMap B (auxDef_9557 g)).map_mul, (algebraMap ℂ (auxDef_9557 g)).map_mul, hb, hb']⟩

private abbrev aux_sym_5642 (g M : ℕ) :=
  aux_sym_10374 g M × aux_sym_10374 g M × aux_sym_10374 g M × aux_sym_10374 g M

private theorem mem_of_submodule_ideal_lem {B V : Type} [CommRing B] [AddCommGroup V] [Module B V] {S : Submodule B V}
    {v : V} {s : Set B} (hs : Ideal.span s = ⊤) (h : ∀ β ∈ s, β • v ∈ S) : v ∈ S := by
  have hle : Ideal.span s ≤ S.comap (LinearMap.toSpanSingleton B V v) :=
    Ideal.span_le.2 fun β hβ => by simpa using h β hβ
  rw [hs] at hle
  simpa using hle (Submodule.mem_top : (1 : B) ∈ ⊤)

private theorem aux_exists_lem_21 {M : ℕ} (hM : 0 < M) (h2 : 2 ∣ M) (a b c : aux_sym_10374 g M) :
    ∃ s : aux_sym_10374 g M, ∀ d, auxDef_4810 d s → auxDef_13923 a b c d := by
  have hM2 : 2 ≤ M := Nat.le_of_dvd hM h2
  refine ⟨(fun j => ⟨((a.1 j : ℕ) + b.1 j + c.1 j) % 2, by omega⟩,
    fun j => ⟨((a.2 j : ℕ) + b.2 j + c.2 j) % 2, by omega⟩), fun d hd j => ?_⟩
  have h1 : (d.1 j : ℕ) % 2 = ((a.1 j : ℕ) + b.1 j + c.1 j) % 2 % 2 := (hd j).1
  have h_step_48525 : (d.2 j : ℕ) % 2 = ((a.2 j : ℕ) + b.2 j + c.2 j) % 2 % 2 := (hd j).2
  constructor <;> rw [Nat.even_iff] <;> omega

private theorem AuxNs4417.mem_of_submodule_lem_112 {M c₀ : ℕ} {B V : Type} [CommRing B] [Algebra B (auxDef_9557 g)]
    [AddCommGroup V] [Module B V] (hM : 0 < M) (h2 : 2 ∣ M) (T : AuxNs4417 g M c₀ B) {S : Submodule B V}
    {v : V} (a b : aux_sym_10374 g M) (n : ℕ)
    (h : ∀ c d, auxDef_13923 a b c d → ((2 : B) ^ n * T.null c * T.null d) • v ∈ S) : v ∈ S := by
  refine mem_of_submodule_ideal_lem (T.ideal_fld_2 a) ?_
  rintro _ ⟨c, -, rfl⟩
  obtain ⟨s, hs⟩ := aux_exists_lem_21 hM h2 a b c
  refine mem_of_submodule_ideal_lem (T.ideal_fld_2 s) ?_
  rintro _ ⟨d, hd, rfl⟩
  rw [smul_smul, ← Submodule.smul_mem_iff_of_isUnit S (T.aux_sym_2710.pow n), smul_smul]
  convert h c d (hs d hd) using 2
  ring

private theorem AuxNs4417.alg_hom_lem_183 {M c : ℕ} {B : Type} [CommRing B]
    [Algebra B (auxDef_9557 g)] (T : AuxNs4417 g M c B) (j : Fin g) (b : B) :
    derivationComplexDef_9 j (algebraMap B (auxDef_9557 g) b) = 0 := by
  obtain ⟨x, hx⟩ := RingHom.mem_range.1 (T.mem_range b)
  rw [← hx, eq_zero_of_localization_lem_2]

private def AuxNs4417.derivation_aux_2 {M c : ℕ} {B : Type} [CommRing B] [Algebra B (auxDef_9557 g)]
    (T : AuxNs4417 g M c B) (j : Fin g) : Derivation B (auxDef_9557 g) (auxDef_9557 g) :=
  Derivation.mk'
    { toFun := derivationComplexDef_9 j
      map_add' := (derivationComplexDef_9 j).map_add
      map_smul' := fun b f => by
        simp only [RingHom.id_apply, Algebra.smul_def, Derivation.leibniz, T.alg_hom_lem_183,
          mul_zero, add_zero, Algebra.algebraMap_self_apply] }
    fun f f' => (derivationComplexDef_9 j).leibniz f f'

private theorem AuxNs4417.aux_eq_lem_3718 {M c : ℕ} {B : Type} [CommRing B] [Algebra B (auxDef_9557 g)]
    (T : AuxNs4417 g M c B) (j : Fin g) (f : auxDef_9557 g) : T.derivation_aux_2 j f = derivationComplexDef_9 j f := rfl

private theorem alg_hom_lem_76 (M : ℕ) (j : Fin g) (a : aux_sym_10374 g M) :
    derivationComplexDef_9 j (algebraMap (auxDef_10433 g) (auxDef_9557 g) (auxDef_6720 M a)) =
      algebraMap (auxDef_10433 g) (auxDef_9557 g) (auxDef_2393 g * complexMultisetDef {j} M 1 a) := by
  rw [alg_hom_lem_183, auxDef_6720, Derivation.leibniz,
    aux_eq_zero_lem_1531, eq_of_multiset_lem_8, smul_zero, add_zero, smul_eq_mul, Multiset.cons_zero]

private def algHomDef_109 (M : ℕ) (b : aux_sym_10374 g M) : auxDef_9557 g :=
  algebraMap (auxDef_10433 g) (auxDef_9557 g) (auxDef_2393 g ^ 4 * complexMultisetDef 0 M 2 b)

private theorem aux_eq_lem_5727 {f f' : auxDef_10433 g} (h : ∀ x, AuxNs6910.aux_sym_42 x f = AuxNs6910.aux_sym_42 x f') :
    f = f' := Subtype.ext (funext h)

private theorem of_complex_multiset_lem (x : complexDef_120 g) (s : Multiset (Fin g)) (M : ℕ) (r : ℂ)
    (c : aux_sym_10374 g M) : AuxNs6910.aux_sym_42 x (complexMultisetDef s M r c) =
      matrixComplexMultisetDef_6 s M (matrixDef_67 fun t => x.1 (.inl t)) (r • fun j => x.1 (.inr (some j))) c := rfl

private theorem aux_eq_lem_14716 (x : complexDef_120 g) : AuxNs6910.aux_sym_42 x (auxDef_2393 g) = x.1 (.inr none) := rfl

private theorem aux_eq_lem_873 (x : complexDef_120 g) :
    AuxNs6910.aux_sym_42 x (algHomComplexDef_21 g (auxDef_13853 g)) = x.1 (.inl none) := rfl

private theorem of_multiset_lem (x : complexDef_120 g) (s : Multiset (Fin g)) (M : ℕ)
    (c : aux_sym_10374 g M) : AuxNs6910.aux_sym_42 x (algHomComplexDef_21 g (multisetDef_2 s M c)) =
      matrixComplexMultisetDef_6 s M (matrixDef_67 fun t => x.1 (.inl t)) 0 c := rfl

private theorem alg_hom_complex_of_matrix_lem_2 {M : ℕ} {a b c d : aux_sym_10374 g M} (l : aux_sym_5642 g M → ℂ)
    (hl : ∀ τ : Matrix (Fin g) (Fin g) ℂ, AuxNs1421 τ → ∀ (z : Fin g → ℂ) (j : Fin g),
      (2 : ℂ) ^ g * matrixComplexMultisetDef_6 0 M τ 0 c * matrixComplexMultisetDef_6 0 M τ 0 d *
          (matrixComplexMultisetDef_6 0 M τ z b * matrixComplexMultisetDef_6 {j} M τ z a - matrixComplexMultisetDef_6 0 M τ z a * matrixComplexMultisetDef_6 {j} M τ z b) =
        ∑ x : aux_sym_5642 g M, l x * matrixComplexMultisetDef_6 0 M τ z x.1 * matrixComplexMultisetDef_6 0 M τ z x.2.1 *
          matrixComplexMultisetDef_6 0 M τ 0 x.2.2.1 * matrixComplexMultisetDef_6 {j} M τ 0 x.2.2.2) (j : Fin g) :
    (2 : auxDef_9557 g) ^ g * algHomComplexDef_19 g (aux_sym_3115 M c) * algHomComplexDef_19 g (aux_sym_3115 M d) *
        (algHomDef_256 M b * derivationComplexDef_9 j (algHomDef_256 M a) -
          algHomDef_256 M a * derivationComplexDef_9 j (algHomDef_256 M b)) =
      ∑ x : aux_sym_5642 g M, algebraMap ℂ (auxDef_9557 g) (l x) * algHomDef_256 M x.1 * algHomDef_256 M x.2.1 *
        algHomComplexDef_19 g (aux_sym_3115 M x.2.2.1) * auxDef_640 M x.2.2.2 j := by
  have hA :
      (2 : auxDef_10433 g) ^ g * algHomComplexDef_21 g (aux_sym_3115 M c) * algHomComplexDef_21 g (aux_sym_3115 M d) *
          (auxDef_6720 M b * (auxDef_2393 g * complexMultisetDef {j} M 1 a) -
            auxDef_6720 M a * (auxDef_2393 g * complexMultisetDef {j} M 1 b)) =
        ∑ x : aux_sym_5642 g M, algebraMap ℂ (auxDef_10433 g) (l x) * auxDef_6720 M x.1 * auxDef_6720 M x.2.1 *
          algHomComplexDef_21 g (aux_sym_3115 M x.2.2.1) * algHomComplexDef_21 g (auxDef_13853 g * multisetDef_2 {j} M x.2.2.2) := by
    refine aux_eq_lem_5727 fun x => ?_
    have h := congrArg (fun t => x.1 (.inr none) ^ 2 * x.1 (.inl none) ^ 2 * t)
      (hl _ x.2 (fun j => x.1 (.inr (some j))) j)
    simp only [Finset.mul_sum] at h
    simp only [map_mul, map_sub, map_sum, map_pow, map_ofNat, AlgHom.commutes, Algebra.algebraMap_self_apply,
      auxDef_6720, aux_sym_3115, of_complex_multiset_lem, aux_eq_lem_14716, aux_eq_lem_873,
      of_multiset_lem, one_smul]
    convert h using 1
    · ring
    · exact Finset.sum_congr rfl fun _ _ => by ring
  have h := congrArg (algebraMap (auxDef_10433 g) (auxDef_9557 g)) hA
  simp only [map_mul, map_sub, map_sum, map_pow, map_ofNat,
    ← IsScalarTower.algebraMap_apply ℂ (auxDef_10433 g) (auxDef_9557 g)] at h
  simp only [algHomDef_256, alg_hom_lem_76, auxDef_640, alg_hom_eq_lem_401, map_mul]
  linear_combination h

private theorem alg_hom_complex_of_matrix_lem_4 {M : ℕ} {e b c d : aux_sym_10374 g M} (l : aux_sym_5642 g M → ℂ)
    (hl : ∀ τ : Matrix (Fin g) (Fin g) ℂ, AuxNs1421 τ → ∀ (z : Fin g → ℂ) (j : Fin g),
      (2 : ℂ) ^ (g + 1) * matrixComplexMultisetDef_6 {j} M τ 0 e * matrixComplexMultisetDef_6 0 M τ ((2 : ℂ) • z) b *
          matrixComplexMultisetDef_6 0 M τ 0 c * matrixComplexMultisetDef_6 0 M τ 0 d =
        ∑ x : aux_sym_5642 g M, l x * matrixComplexMultisetDef_6 0 M τ z x.1 * matrixComplexMultisetDef_6 0 M τ z x.2.1 *
          (matrixComplexMultisetDef_6 0 M τ z x.2.2.2 * matrixComplexMultisetDef_6 {j} M τ z x.2.2.1 -
            matrixComplexMultisetDef_6 0 M τ z x.2.2.1 * matrixComplexMultisetDef_6 {j} M τ z x.2.2.2)) (j : Fin g) :
    (2 : auxDef_9557 g) ^ (g + 1) * auxDef_640 M e j * algHomDef_109 M b * algHomComplexDef_19 g (aux_sym_3115 M c) *
        algHomComplexDef_19 g (aux_sym_3115 M d) =
      algHomComplexDef_19 g (auxDef_13853 g) ^ 3 * ∑ x : aux_sym_5642 g M, algebraMap ℂ (auxDef_9557 g) (l x) *
        algHomDef_256 M x.1 * algHomDef_256 M x.2.1 *
        (algHomDef_256 M x.2.2.2 * derivationComplexDef_9 j (algHomDef_256 M x.2.2.1) -
          algHomDef_256 M x.2.2.1 * derivationComplexDef_9 j (algHomDef_256 M x.2.2.2)) := by
  have hA :
      (2 : auxDef_10433 g) ^ (g + 1) * algHomComplexDef_21 g (auxDef_13853 g * multisetDef_2 {j} M e) *
          (auxDef_2393 g ^ 4 * complexMultisetDef 0 M 2 b) * algHomComplexDef_21 g (aux_sym_3115 M c) *
          algHomComplexDef_21 g (aux_sym_3115 M d) =
        algHomComplexDef_21 g (auxDef_13853 g) ^ 3 * ∑ x : aux_sym_5642 g M, algebraMap ℂ (auxDef_10433 g) (l x) *
          auxDef_6720 M x.1 * auxDef_6720 M x.2.1 *
          (auxDef_6720 M x.2.2.2 * (auxDef_2393 g * complexMultisetDef {j} M 1 x.2.2.1) -
            auxDef_6720 M x.2.2.1 * (auxDef_2393 g * complexMultisetDef {j} M 1 x.2.2.2)) := by
    refine aux_eq_lem_5727 fun x => ?_
    have h := congrArg (fun t => x.1 (.inl none) ^ 3 * x.1 (.inr none) ^ 4 * t)
      (hl _ x.2 (fun j => x.1 (.inr (some j))) j)
    simp only [Finset.mul_sum] at h
    simp only [map_mul, map_sub, map_sum, map_pow, map_ofNat, AlgHom.commutes, Algebra.algebraMap_self_apply,
      auxDef_6720, aux_sym_3115, of_complex_multiset_lem, aux_eq_lem_14716, aux_eq_lem_873,
      of_multiset_lem, one_smul, Finset.mul_sum]
    convert h using 1
    · ring
    · exact Finset.sum_congr rfl fun _ _ => by ring
  have h := congrArg (algebraMap (auxDef_10433 g) (auxDef_9557 g)) hA
  simp only [map_mul, map_sub, map_sum, map_pow, map_ofNat,
    ← IsScalarTower.algebraMap_apply ℂ (auxDef_10433 g) (auxDef_9557 g)] at h
  simp only [algHomDef_256, alg_hom_lem_76, auxDef_640, algHomDef_109, alg_hom_eq_lem_401,
    map_mul, map_pow]
  linear_combination h

private theorem alg_hom_complex_of_matrix_lem {M : ℕ} {c : aux_sym_10374 g M} (l : aux_sym_5642 g M → ℂ)
    (hl : ∀ τ : Matrix (Fin g) (Fin g) ℂ, AuxNs1421 τ → ∀ z : Fin g → ℂ,
      (2 : ℂ) ^ g * matrixComplexMultisetDef_6 0 M τ z c ^ 4 =
        ∑ x : aux_sym_5642 g M, l x * matrixComplexMultisetDef_6 0 M τ ((2 : ℂ) • z) x.1 * matrixComplexMultisetDef_6 0 M τ 0 x.2.1 *
          matrixComplexMultisetDef_6 0 M τ 0 x.2.2.1 * matrixComplexMultisetDef_6 0 M τ 0 x.2.2.2) :
    algHomComplexDef_19 g (auxDef_13853 g) ^ 3 * ((2 : auxDef_9557 g) ^ g * algHomDef_256 M c ^ 4) =
      ∑ x : aux_sym_5642 g M, algebraMap ℂ (auxDef_9557 g) (l x) * algHomDef_109 M x.1 * algHomComplexDef_19 g (aux_sym_3115 M x.2.1) *
        algHomComplexDef_19 g (aux_sym_3115 M x.2.2.1) * algHomComplexDef_19 g (aux_sym_3115 M x.2.2.2) := by
  have hA :
      algHomComplexDef_21 g (auxDef_13853 g) ^ 3 * ((2 : auxDef_10433 g) ^ g * auxDef_6720 M c ^ 4) =
        ∑ x : aux_sym_5642 g M, algebraMap ℂ (auxDef_10433 g) (l x) * (auxDef_2393 g ^ 4 * complexMultisetDef 0 M 2 x.1) *
          algHomComplexDef_21 g (aux_sym_3115 M x.2.1) * algHomComplexDef_21 g (aux_sym_3115 M x.2.2.1) *
          algHomComplexDef_21 g (aux_sym_3115 M x.2.2.2) := by
    refine aux_eq_lem_5727 fun x => ?_
    have h := congrArg (fun t => x.1 (.inl none) ^ 3 * x.1 (.inr none) ^ 4 * t)
      (hl _ x.2 (fun j => x.1 (.inr (some j))))
    simp only [Finset.mul_sum] at h
    simp only [map_mul, map_sum, map_pow, map_ofNat, AlgHom.commutes, Algebra.algebraMap_self_apply,
      auxDef_6720, aux_sym_3115, of_complex_multiset_lem, aux_eq_lem_14716, aux_eq_lem_873,
      of_multiset_lem, one_smul]
    convert h using 1
    · ring
    · exact Finset.sum_congr rfl fun _ _ => by ring
  have h := congrArg (algebraMap (auxDef_10433 g) (auxDef_9557 g)) hA
  simp only [map_mul, map_sum, map_pow, map_ofNat,
    ← IsScalarTower.algebraMap_apply ℂ (auxDef_10433 g) (auxDef_9557 g)] at h
  simp only [algHomDef_256, algHomDef_109, alg_hom_eq_lem_401, map_mul, map_pow]
  linear_combination h

private theorem aux_ne_zero_lem_894 : algHomComplexDef_19 g (auxDef_13853 g) ≠ 0 := fun h => by
  obtain ⟨t, ht⟩ := complex_nonempty_lem (g := g)
  exact one_ne_zero (congrArg (fun f : aux_sym_765 g => f.1 ⟨fun o => o.elim 1 t, ht⟩)
    (aux_injective_lem_72 (h.trans (algHomComplexDef_19 g).map_zero.symm)) : (1 : ℂ) = 0)

private theorem AuxNs4417.submodule_eq_lem_19 {M c : ℕ} {B : Type} [CommRing B] [Algebra B (auxDef_9557 g)] (hM : 0 < M)
    (h2 : 2 ∣ M) (T : AuxNs4417 g M c B) (a b : aux_sym_10374 g M) :
    (fun j : Fin g => algHomDef_256 M b * T.derivation_aux_2 j (algHomDef_256 M a) -
      algHomDef_256 M a * T.derivation_aux_2 j (algHomDef_256 M b)) ∈
        Submodule.span B {v : Fin g → auxDef_9557 g | ∃ w ∈ aux_sym_2433 B (algHomDef_256 (g := g) M) 2, ∃ e,
          v = w • auxDef_640 M e} := by
  refine T.mem_of_submodule_lem_112 hM h2 a b g fun c₁ d hcd => ?_
  obtain ⟨l, hl, hrel⟩ := matrix_complex_mem_lem hM h2 hcd
  choose β hβ using fun x => T.alg_hom_eq_lem_324 hM (hl x)
  have key : ((2 : B) ^ g * T.null c₁ * T.null d) • (fun j => algHomDef_256 M b *
      T.derivation_aux_2 j (algHomDef_256 M a) - algHomDef_256 M a * T.derivation_aux_2 j (algHomDef_256 M b)) =
      ∑ x : aux_sym_5642 g M, (β x * T.null x.2.2.1) •
        ((algHomDef_256 M x.1 * algHomDef_256 M x.2.1) • auxDef_640 M x.2.2.2) := by
    funext j
    simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
    simp only [Algebra.smul_def, map_mul (algebraMap B _), map_pow (algebraMap B _), map_ofNat (algebraMap B _),
      T.alg_hom_fld_14, hβ, AuxNs4417.aux_eq_lem_3718]
    exact (alg_hom_complex_of_matrix_lem_2 l hrel j).trans (Finset.sum_congr rfl fun x _ => by ring)
  rw [key]
  exact Submodule.sum_mem _ fun x _ => Submodule.smul_mem _ _ (Submodule.subset_span
    ⟨_, aux_mem_lem_2305 (aux_mem_lem_1474 _ x.1) (aux_mem_lem_1474 _ x.2.1), x.2.2.2, rfl⟩)

private theorem AuxNs4417.submodule_eq_lem_61 {M c : ℕ} {B : Type} [CommRing B] [Algebra B (auxDef_9557 g)]
    (hM : 0 < M) (h2 : 2 ∣ M) (T : AuxNs4417 g M c B) (b e : aux_sym_10374 g M) :
    (algHomDef_109 M b / algHomComplexDef_19 g (auxDef_13853 g) ^ 3) • auxDef_640 M e ∈
      Submodule.span B {v : Fin g → auxDef_9557 g | ∃ w ∈ aux_sym_2433 B (algHomDef_256 (g := g) M) 2, ∃ a b,
        v = w • fun j : Fin g =>
        algHomDef_256 M b * T.derivation_aux_2 j (algHomDef_256 M a) -
          algHomDef_256 M a * T.derivation_aux_2 j (algHomDef_256 M b)} := by
  refine T.mem_of_submodule_lem_112 hM h2 e b (g + 1) fun c₁ d hcd => ?_
  obtain ⟨l, hl, hrel⟩ := matrix_complex_mem_lem_5 hM h2 hcd
  choose β hβ using fun x => T.alg_hom_eq_lem_324 hM (hl x)
  have hκ := pow_ne_zero 3 (aux_ne_zero_lem_894 (g := g))
  have key : ((2 : B) ^ (g + 1) * T.null c₁ * T.null d) •
      ((algHomDef_109 M b / algHomComplexDef_19 g (auxDef_13853 g) ^ 3) • auxDef_640 M e) =
      ∑ x : aux_sym_5642 g M, β x • ((algHomDef_256 M x.1 * algHomDef_256 M x.2.1) • fun j =>
        algHomDef_256 M x.2.2.2 * T.derivation_aux_2 j (algHomDef_256 M x.2.2.1) -
          algHomDef_256 M x.2.2.1 * T.derivation_aux_2 j (algHomDef_256 M x.2.2.2)) := by
    funext j
    simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
    simp only [Algebra.smul_def, map_mul (algebraMap B _), map_pow (algebraMap B _), map_ofNat (algebraMap B _),
      T.alg_hom_fld_14, hβ, AuxNs4417.aux_eq_lem_3718]
    calc _ = (2 : auxDef_9557 g) ^ (g + 1) * auxDef_640 M e j * algHomDef_109 M b *
          algHomComplexDef_19 g (aux_sym_3115 M c₁) * algHomComplexDef_19 g (aux_sym_3115 M d) / algHomComplexDef_19 g (auxDef_13853 g) ^ 3 := by
          ring
      _ = algHomComplexDef_19 g (auxDef_13853 g) ^ 3 * (∑ x : aux_sym_5642 g M, algebraMap ℂ (auxDef_9557 g) (l x) *
          algHomDef_256 M x.1 * algHomDef_256 M x.2.1 *
          (algHomDef_256 M x.2.2.2 * derivationComplexDef_9 j (algHomDef_256 M x.2.2.1) -
            algHomDef_256 M x.2.2.1 * derivationComplexDef_9 j (algHomDef_256 M x.2.2.2))) /
            algHomComplexDef_19 g (auxDef_13853 g) ^ 3 := by rw [alg_hom_complex_of_matrix_lem_4 l hrel j]
      _ = _ := by
          rw [mul_div_cancel_left₀ _ hκ]
          exact Finset.sum_congr rfl fun x _ => by ring
  rw [key]
  exact Submodule.sum_mem _ fun x _ => Submodule.smul_mem _ _ (Submodule.subset_span
    ⟨_, aux_mem_lem_2305 (aux_mem_lem_1474 _ x.1) (aux_mem_lem_1474 _ x.2.1), x.2.2.1, x.2.2.2, rfl⟩)

private theorem AuxNs4417.submodule_eq_lem_5 {M c : ℕ} {B : Type} [CommRing B] [Algebra B (auxDef_9557 g)]
    (hM : 0 < M) (h2 : 2 ∣ M) (T : AuxNs4417 g M c B) (c₁ e : aux_sym_10374 g M) :
    algHomDef_256 M c₁ ^ 4 • auxDef_640 M e ∈
      Submodule.span B {v : Fin g → auxDef_9557 g | ∃ w ∈ aux_sym_2433 B (algHomDef_256 (g := g) M) 2, ∃ a b,
        v = w • fun j : Fin g =>
        algHomDef_256 M b * T.derivation_aux_2 j (algHomDef_256 M a) -
          algHomDef_256 M a * T.derivation_aux_2 j (algHomDef_256 M b)} := by
  obtain ⟨l, hl, hrel⟩ := sum_lem_256 hM h2 c₁
  choose β hβ using fun x => T.alg_hom_eq_lem_324 hM (hl x)
  have hκ := pow_ne_zero 3 (aux_ne_zero_lem_894 (g := g))
  rw [← Submodule.smul_mem_iff_of_isUnit _ (T.aux_sym_2710.pow g)]
  have key : (2 : B) ^ g • (algHomDef_256 M c₁ ^ 4 • auxDef_640 M e) =
      ∑ x : aux_sym_5642 g M, (β x * T.null x.2.1 * T.null x.2.2.1 * T.null x.2.2.2) •
        ((algHomDef_109 M x.1 / algHomComplexDef_19 g (auxDef_13853 g) ^ 3) • auxDef_640 M e) := by
    funext j
    simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
    simp only [Algebra.smul_def, map_mul (algebraMap B _), map_pow (algebraMap B _), map_ofNat (algebraMap B _),
      T.alg_hom_fld_14, hβ]
    calc _ = algHomComplexDef_19 g (auxDef_13853 g) ^ 3 * ((2 : auxDef_9557 g) ^ g * algHomDef_256 M c₁ ^ 4) /
          algHomComplexDef_19 g (auxDef_13853 g) ^ 3 * auxDef_640 M e j := by
          rw [mul_div_cancel_left₀ _ hκ]
          ring
      _ = _ := by
          rw [alg_hom_complex_of_matrix_lem l hrel, Finset.sum_div, Finset.sum_mul]
          exact Finset.sum_congr rfl fun x _ => by ring
  rw [key]
  exact Submodule.sum_mem _ fun x _ => Submodule.smul_mem _ _ (T.submodule_eq_lem_61 hM h2 x.1 e)

private theorem AuxNs4417.det_alg_hom_lem {M c : ℕ} {B : Type} [CommRing B] [Algebra B (auxDef_9557 g)]
    (T : AuxNs4417 g M c B) (E : Fin g → aux_sym_10374 g M) :
    algebraMap B (auxDef_9557 g) (T.minor E) =
      auxDef_5615 g c * (Matrix.of fun i j => auxDef_640 M (E i) j).det := by
  have hm : (Matrix.of fun i j => auxDef_640 M (E i) j) =
      (algHomComplexDef_19 g).mapMatrix (auxDef_13853 g • Matrix.of fun i j => multisetDef_2 {j} M (E i)) := by
    ext i j
    rfl
  rw [T.alg_hom_fld_9, auxDef_5615, matrixDetDef_33, hm, ← AlgHom.map_det, det_smul, Fintype.card_fin, mul_assoc,
    ← map_mul]
  congr 2
  ring

theorem AuxNs4417.measure_deriv_eq_lem {M c : ℕ} {B : Type} [CommRing B] [Algebra B (auxDef_9557 g)] (hM : 0 < M) (h2 : 2 ∣ M)
    (T : AuxNs4417 g M c B) : ∃ P : AuxNs1344 B (aux_sym_10374 g M) g (algHomDef_256 M),
      (∀ j f, P.deriv j f = derivationComplexDef_9 j f) ∧ P.fld_1612 = auxDef_640 M ∧
        P.volume = auxDef_5615 g c ∧ P.minor = T.minor :=
  ⟨{ deriv := T.derivation_aux_2
     fld_1612 := auxDef_640 M
     volume := auxDef_5615 g c
     minor := T.minor
     alg_hom_fld_9 := T.det_alg_hom_lem
     aux_sym_2128 := T.aux_sym_2128
     wronskian := T.submodule_eq_lem_19 hM h2
     gradient := T.submodule_eq_lem_5 hM h2 }, fun _ _ => rfl, rfl, rfl, rfl⟩

end aux_sym_5167.aux_sym_6953
