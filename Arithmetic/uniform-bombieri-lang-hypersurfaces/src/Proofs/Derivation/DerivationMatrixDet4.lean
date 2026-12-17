module
public import Proofs.Convex.ConvexMatrixComplex2
public import Proofs.Convex.ConvexDerivationMatrix

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open Matrix Complex

variable {g : ℕ}

open scoped ContDiff
open aux_sym_5167.AuxStruct51 TopologicalSpace

abbrev optionDef_95 (g : ℕ) := Option (auxDef_8359 g)

def matrixDef_67 (x : optionDef_95 g → ℂ) : Matrix (Fin g) (Fin g) ℂ := matrixComplexSumDef_14 fun p => x (some p)

def aux_sym_1936 (g : ℕ) : Opens (optionDef_95 g → ℂ) :=
  ⟨{x | AuxNs1421 (matrixDef_67 x)},
    complex_lem_298.preimage (f := fun (x : optionDef_95 g → ℂ) p => x (some p)) (by fun_prop)⟩

abbrev aux_sym_765 (g : ℕ) := AuxNs6910 (aux_sym_1936 g)

instance : IsDomain (aux_sym_765 g) := by
  refine AuxNs6910.aux_lem_594 (fun x hx y hy a b ha hb hab => convex_complex_lem hx hy ha hb hab) ?_
  obtain ⟨t, ht⟩ := complex_nonempty_lem (g := g)
  exact ⟨fun o => o.elim 0 t, ht⟩

theorem eq_of_matrix_complex_lem_290 {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : AuxNs1421 τ) (κ : ℂ) :
    ∃ x : aux_sym_1936 g, matrixDef_67 x.1 = τ ∧ x.1 none = κ := by
  obtain ⟨t, ht⟩ := eq_of_matrix_complex_lem_227 hτ.1
  have hx : AuxNs1421 (matrixDef_67 fun o => o.elim κ t) := by
    change AuxNs1421 (matrixComplexSumDef_14 t)
    rw [ht]
    exact hτ
  exact ⟨⟨fun o => o.elim κ t, hx⟩, ht, rfl⟩

theorem complex_of_multiset_lem_5 (s : Multiset (Fin g)) (M : ℕ) (c : aux_sym_10374 g M) :
    ContDiffOn ℂ ∞ (fun x : optionDef_95 g → ℂ => matrixComplexMultisetDef_6 s M (matrixDef_67 x) 0 c) (aux_sym_1936 g) := by
  have hf : ContDiff ℂ ∞ (fun x : optionDef_95 g → ℂ =>
      ((fun p => x (some p)), fun j => (0 : Fin g → ℂ) j + ((c.2 j : ℕ) : ℂ) / M)) := by
    fun_prop
  have hm : Set.MapsTo (fun x : optionDef_95 g → ℂ =>
      ((fun p => x (some p)), fun j => (0 : Fin g → ℂ) j + ((c.2 j : ℕ) : ℂ) / M)) (aux_sym_1936 g)
      {x | AuxNs1421 (matrixComplexSumDef_14 x.1)} := fun x hx => hx
  have h := (complex_of_multiset_lem_2 s fun j => ((c.1 j : ℕ) : ℝ) / M).comp hf.contDiffOn hm
  refine h.congr fun x _ => ?_
  simp only [Function.comp_apply, matrixComplexMultisetDef_6, matrixDef_67]

def auxDef_13853 (g : ℕ) : aux_sym_765 g := AuxNs6910.complexDef_222 (fun x => x none) (by fun_prop)

def multisetDef_2 (s : Multiset (Fin g)) (M : ℕ) (c : aux_sym_10374 g M) : aux_sym_765 g :=
  AuxNs6910.complexDef_222 _ (complex_of_multiset_lem_5 s M c)

def aux_sym_3115 (M : ℕ) (c : aux_sym_10374 g M) : aux_sym_765 g := auxDef_13853 g * multisetDef_2 0 M c

def matrixDetComplexDef_47 (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (E : Fin g → aux_sym_10374 g M) : ℂ :=
  (Matrix.of fun i j => matrixComplexMultisetDef_6 {j} M τ 0 (E i)).det

def matrixDetDef_33 (M : ℕ) (E : Fin g → aux_sym_10374 g M) : aux_sym_765 g :=
  auxDef_13853 g ^ (g + 2) * (Matrix.of fun i j => multisetDef_2 {j} M (E i)).det

def cardDef_99 (F : optionDef_95 g → aux_sym_765 g) : aux_sym_765 g :=
  ((2 * Real.pi * I) ^ Fintype.card (auxDef_8359 g))⁻¹ • (auxDef_13853 g ^ (2 * g + 3) * AuxNs6910.aux_sym_343 F)

def auxDef_10476 (M : ℕ) (f : Frame g M) : aux_sym_765 g := cardDef_99 fun s => aux_sym_3115 M (f s)

def AuxNs6355 (d : ℕ) (F : aux_sym_765 g) : Prop :=
  ∃ f : Matrix (Fin g) (Fin g) ℂ → ℂ, ∀ x : aux_sym_1936 g, F.1 x = x.1 none ^ d * f (matrixDef_67 x.1)

private theorem det_eq_lem_35 {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n (aux_sym_765 g)) (x : aux_sym_1936 g) :
    A.det.1 x = (A.map fun F => F.1 x).det :=
  RingHom.map_det (AuxNs6910.aux_sym_42 x).toRingHom A

private theorem card_eq_lem_173 (g : ℕ) : Fintype.card (auxDef_8359 g) = g * (g + 1) / 2 := by
  rw [← Fintype.card_congr (Sym2.sortEquiv (α := Fin g)), Sym2.card, Fintype.card_fin, Nat.choose_two_right,
    Nat.add_sub_cancel, mul_comm]

private theorem eq_of_complex_lem_150 (x : optionDef_95 g → ℂ) (t : ℂ) (p : auxDef_8359 g) :
    matrixDef_67 (x + t • Pi.single (some p) 1) = matrixDef_67 x + t • matrixComplexDef_129 p := by
  simp only [matrixDef_67, matrixComplexSumDef_14, Pi.add_apply, Pi.smul_apply, add_smul, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single p]
  · simp
  · intro q _ hq
    simp [hq]
  · simp

theorem aux_eq_lem_710 (M : ℕ) (c : aux_sym_10374 g M) (x : aux_sym_1936 g) :
    (aux_sym_3115 M c).1 x = x.1 none * matrixComplexDef_138 M (matrixDef_67 x.1) c := by
  rw [matrixComplexDef_138, eq_of_matrix_complex_lem_196]
  rfl

theorem aux_eq_lem_9482 (M : ℕ) (E : Fin g → aux_sym_10374 g M) (x : aux_sym_1936 g) :
    (matrixDetDef_33 M E).1 x = x.1 none ^ (g + 2) * matrixDetComplexDef_47 M (matrixDef_67 x.1) E := by
  have aux_sym_6589 : ∀ F : aux_sym_765 g, F.1 x = AuxNs6910.aux_sym_42 x F := fun _ => rfl
  rw [aux_sym_6589, matrixDetDef_33, map_mul, map_pow, AlgHom.map_det]
  rfl

theorem eq_zero_of_multiset_lem_3 (s : Multiset (Fin g)) (M : ℕ) (c : aux_sym_10374 g M) :
    AuxNs6910.derivation_aux_2 (aux_sym_1936 g) (Pi.single none 1) (multisetDef_2 s M c) = 0 := by
  refine Subtype.ext (funext fun x => ?_)
  refine AuxNs6910.eq_of_complex_deriv_lem_18 _ _
    (F := fun y => matrixComplexMultisetDef_6 s M (matrixDef_67 y) 0 c) (fun _ => rfl) x ?_
  have h : (fun t : ℂ => matrixComplexMultisetDef_6 s M (matrixDef_67 (x.1 + t • Pi.single none 1)) 0 c) =
      fun _ => matrixComplexMultisetDef_6 s M (matrixDef_67 x.1) 0 c := by
    funext t
    simp [matrixDef_67]
  exact h ▸ hasDerivAt_const _ _

theorem complex_of_multiset_lem (s : Multiset (Fin g)) (M : ℕ) (c : aux_sym_10374 g M) (p : auxDef_8359 g) :
    AuxNs6910.derivation_aux_2 (aux_sym_1936 g) (Pi.single (some p) 1) (multisetDef_2 s M c) =
      (2 * Real.pi * I : ℂ) • multisetDef_2 (p.1.1 ::ₘ p.1.2 ::ₘ s) M c := by
  refine Subtype.ext (funext fun x => ?_)
  refine AuxNs6910.eq_of_complex_deriv_lem_18 _ _
    (F := fun y => matrixComplexMultisetDef_6 s M (matrixDef_67 y) 0 c) (fun _ => rfl) x ?_
  have hx : AuxNs1421 (matrixDef_67 x.1) := x.2
  have h := complex_deriv_of_matrix_lem_22 s hx (fun j => ((c.1 j : ℕ) : ℝ) / M)
    (fun j => (0 : Fin g → ℂ) j + ((c.2 j : ℕ) : ℂ) / M) p
  simp only [eq_of_complex_lem_150]
  exact h

theorem aux_eq_lem_4599 (t : optionDef_95 g) :
    AuxNs6910.derivation_aux_2 (aux_sym_1936 g) (Pi.single t 1) (auxDef_13853 g) = if t = none then 1 else 0 := by
  refine Subtype.ext (funext fun x => ?_)
  refine AuxNs6910.eq_of_complex_deriv_lem_18 _ _ (F := fun y => y none) (fun _ => rfl) x ?_
  have h := ((hasDerivAt_id (0 : ℂ)).mul_const ((Pi.single t 1 : optionDef_95 g → ℂ) none)).const_add (x.1 none)
  rw [one_mul] at h
  show HasDerivAt (fun s : ℂ => x.1 none + id s * (Pi.single t 1 : optionDef_95 g → ℂ) none) _ 0
  convert h using 1
  split_ifs with ht
  · subst ht
    rw [Pi.single_eq_same]
    rfl
  · rw [Pi.single_apply, ite_eq_right (Ne.symm ht)]
    rfl

private theorem aux_lem_32528 (M : ℕ) (c : aux_sym_10374 g M) (t : optionDef_95 g) (x : aux_sym_1936 g) :
    (AuxNs6910.derivation_aux_2 (aux_sym_1936 g) (Pi.single t 1) (aux_sym_3115 M c)).1 x =
      (t.elim 1 fun _ => x.1 none * (2 * Real.pi * I)) *
        t.elim (matrixComplexDef_138 M (matrixDef_67 x.1) c) fun p => matrixComplexDerivDef_16 M (matrixDef_67 x.1) c p := by
  have hx : AuxNs1421 (matrixDef_67 x.1) := x.2
  rw [aux_sym_3115, Derivation.leibniz, aux_eq_lem_4599]
  cases t with
  | none =>
    rw [eq_zero_of_multiset_lem_3, ite_eq_left rfl, smul_zero, zero_add, smul_eq_mul, mul_one]
    show _ = 1 * matrixComplexDef_138 M (matrixDef_67 x.1) c
    rw [one_mul, matrixComplexDef_138, eq_of_matrix_complex_lem_196]
    rfl
  | some p =>
    rw [complex_of_multiset_lem, ite_eq_right (Option.some_ne_none p), smul_zero, add_zero]
    show _ = x.1 none * (2 * Real.pi * I) * matrixComplexDerivDef_16 M (matrixDef_67 x.1) c p
    rw [eq_of_matrix_complex_lem_10 M hx c p]
    show x.1 none * ((2 * Real.pi * I) * matrixComplexMultisetDef_6 (p.1.1 ::ₘ p.1.2 ::ₘ 0) M (matrixDef_67 x.1) 0 c) = _
    exact (mul_assoc _ _ _).symm

theorem aux_eq_lem_10688 (M : ℕ) (f : Frame g M) (x : aux_sym_1936 g) :
    (auxDef_10476 M f).1 x = x.1 none ^ auxDef_4242 g * auxDef_8630 M (matrixDef_67 x.1) f := by
  have aux_sym_5952 : (AuxNs6910.aux_sym_343 fun s => aux_sym_3115 M (f s)).1 x =
      (x.1 none * (2 * Real.pi * I)) ^ Fintype.card (auxDef_8359 g) * auxDef_8630 M (matrixDef_67 x.1) f := by
    rw [AuxNs6910.aux_sym_343, det_eq_lem_35]
    have hA : (Matrix.of fun s t : optionDef_95 g =>
        AuxNs6910.derivation_aux_2 (aux_sym_1936 g) (Pi.single t 1) (aux_sym_3115 M (f s))).map (fun F => F.1 x) =
        Matrix.of fun s t => (fun t : optionDef_95 g => t.elim 1 fun _ => x.1 none * (2 * Real.pi * I)) t *
          (Matrix.of fun s t : optionDef_95 g => t.elim (matrixComplexDef_138 M (matrixDef_67 x.1) (f s))
            fun p => matrixComplexDerivDef_16 M (matrixDef_67 x.1) (f s) p) s t := by
      ext s t
      rw [Matrix.map_apply, Matrix.of_apply, aux_lem_32528]
      rfl
    rw [hA, Matrix.det_mul_row, Fintype.prod_option]
    simp only [Option.elim_none, Option.elim_some, one_mul, Finset.prod_const, Finset.card_univ]
    rfl
  have aux_sym_6589 : ∀ F : aux_sym_765 g, F.1 x = AuxNs6910.aux_sym_42 x F := fun _ => rfl
  have hκ : AuxNs6910.aux_sym_42 x (auxDef_13853 g) = x.1 none := rfl
  have hn : auxDef_4242 g = Fintype.card (auxDef_8359 g) + (2 * g + 3) := by
    rw [card_eq_lem_173, auxDef_4242]
    ring
  have h2 : (2 * (Real.pi : ℂ) * I) ^ Fintype.card (auxDef_8359 g) ≠ 0 :=
    pow_ne_zero _ Complex.two_pi_I_ne_zero
  rw [aux_sym_6589, auxDef_10476, cardDef_99, map_smul, map_mul, map_pow, hκ, ← aux_sym_6589, aux_sym_5952, hn, smul_eq_mul, mul_pow,
    pow_add]
  field_simp
  ring

end aux_sym_5167.aux_sym_6953
