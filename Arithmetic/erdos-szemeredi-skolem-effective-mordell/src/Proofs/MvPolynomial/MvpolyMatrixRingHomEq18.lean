module
public import Proofs.NumberField.NumberFieldMvpolyMatrix23
public import Proofs.Derivation.DerivationMatrixSubmodule
public import Proofs.Matrix.MatrixComplexDerivEq

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953.AuxNs6656.AuxNs1337

open MvPolynomial aux_sym_5167.aux_sym_6953 aux_sym_5167.AuxStruct51 Matrix Complex

variable {g M : ℕ}

theorem aeval_eq_of_mvpoly_ring_hom_lem_19 {σ A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (x : σ → A)
    (P : MvPolynomial σ ℤ) : φ (aeval x P) = aeval (φ ∘ x) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

theorem aeval_eq_of_mvpoly_lem_130 {σ A : Type} [CommRing A] {w : σ → ℕ} {d : ℕ}
    {P : MvPolynomial σ ℤ} (hP : P.IsWeightedHomogeneous w d) (κ : A) (x : σ → A) :
    aeval (fun l => κ ^ w l * x l) P = κ ^ d * aeval x P := by
  rw [aeval_def, aeval_def, eval₂_eq, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hw : ∑ i ∈ m.support, w i * m i = d := by
    rw [← hP (mem_support_iff.1 hm), Finsupp.weight_apply, Finsupp.sum]
    exact Finset.sum_congr rfl fun i _ => by rw [smul_eq_mul, mul_comm]
  simp only [mul_pow, Finset.prod_mul_distrib, ← pow_mul]
  rw [Finset.prod_pow_eq_pow_sum, hw]
  ring

private theorem eq_of_complex_lem_561 {ι : Type} [Fintype ι] {U : TopologicalSpace.Opens (ι → ℂ)} {F G : AuxNs6910 U}
    (h : ∀ x, AuxNs6910.aux_sym_42 x F = AuxNs6910.aux_sym_42 x G) : F = G :=
  Subtype.ext (funext h)

def mvpolyAlgHomComplexDef_12 (R : aux_sym_10374 g M → auxDef_3815 g M → auxDef_3815 g M → aux_sym_10374 g M →
    MvPolynomial (Option (aux_sym_10374 g M)) ℤ) (a : aux_sym_10374 g M) (e e' : auxDef_3815 g M)
    (c : aux_sym_10374 g M) : auxDef_9557 g :=
  aeval (fun o : Option (aux_sym_10374 g M) => o.elim (algebraMap ℂ (auxDef_9557 g) (auxDef_11426 M)) (multisetDef_5 0 M))
    (R a e e' c)

theorem sum_eq_zero_of_mvpoly_option_lem {s : ℕ} {R : aux_sym_10374 g M → auxDef_3815 g M → auxDef_3815 g M →
    aux_sym_10374 g M → MvPolynomial (Option (aux_sym_10374 g M)) ℤ} (hR : mvpolyOptionAevalDef_10 s R)
    (a : aux_sym_10374 g M) (e e' : auxDef_3815 g M) :
    ∑ c, mvpolyAlgHomComplexDef_12 R a e e' c * multisetDef_5 0 M c = 0 ∧
      ∀ j k, (2 : auxDef_9557 g) ^ g * multisetDef_5 0 M a ^ 2 *
        (multisetDef_5 {j} M e.1 * multisetDef_5 {k} M e'.1 + multisetDef_5 {k} M e.1 * multisetDef_5 {j} M e'.1) =
          ∑ c, mvpolyAlgHomComplexDef_12 R a e e' c * multisetDef_5 {j, k} M c := by
  let h_step_12203 : aux_sym_10374 g M → aux_sym_765 g := fun c =>
    aeval (fun o : Option (aux_sym_10374 g M) => o.elim (algebraMap ℂ (aux_sym_765 g) (auxDef_11426 M)) (multisetDef_2 0 M))
      (R a e e' c)
  have hρ : ∀ c, mvpolyAlgHomComplexDef_12 R a e e' c = algHomComplexDef_19 g (h_step_12203 c) := by
    intro c
    rw [mvpolyAlgHomComplexDef_12, show algHomComplexDef_19 g (h_step_12203 c) = (algHomComplexDef_19 g).toRingHom (h_step_12203 c) from rfl]
    dsimp only [h_step_12203]
    erw [aeval_eq_of_mvpoly_ring_hom_lem_19]
    congr 2
    funext o
    cases o with
    | none => exact ((algHomComplexDef_19 g).commutes _).symm
    | some b => rfl
  have aux_sym_1515 : ∀ (x : aux_sym_1936 g) c, AuxNs6910.aux_sym_42 x (h_step_12203 c) =
      aeval (fun o : Option (aux_sym_10374 g M) => o.elim (auxDef_11426 M) (matrixComplexDef_138 M (matrixDef_67 x.1)))
        (R a e e' c) := by
    intro x c
    rw [show AuxNs6910.aux_sym_42 x (h_step_12203 c) = (AuxNs6910.aux_sym_42 x).toRingHom (h_step_12203 c) from rfl]
    dsimp only [h_step_12203]
    erw [aeval_eq_of_mvpoly_ring_hom_lem_19]
    congr 2
    funext o
    cases o with
    | none => exact (AuxNs6910.aux_sym_42 x).commutes _
    | some b =>
      show matrixComplexMultisetDef_6 0 M (matrixDef_67 x.1) 0 b = matrixComplexDef_138 M (matrixDef_67 x.1) b
      rw [matrixComplexDef_138, eq_of_matrix_complex_lem_196]
  have h_step_30039 : ∀ (x : aux_sym_1936 g) (s' : Multiset (Fin g)) (b : aux_sym_10374 g M),
      AuxNs6910.aux_sym_42 x (multisetDef_2 s' M b) = matrixComplexMultisetDef_6 s' M (matrixDef_67 x.1) 0 b := fun _ _ _ => rfl
  obtain ⟨-, H⟩ := hR a e e'
  constructor
  · have key : ∑ c, h_step_12203 c * multisetDef_2 0 M c = 0 := by
      refine eq_of_complex_lem_561 fun x => ?_
      simp only [map_sum, map_mul, map_zero, aux_sym_1515, h_step_30039]
      have h := (H _ x.2).1
      simp only [matrixComplexDef_138, eq_of_matrix_complex_lem_196] at h ⊢
      exact h
    have := congrArg (algHomComplexDef_19 g) key
    simp only [map_sum, map_mul, map_zero] at this
    simp only [hρ]
    exact this
  · intro j k
    have key : (2 : aux_sym_765 g) ^ g * multisetDef_2 0 M a ^ 2 *
        (multisetDef_2 {j} M e.1 * multisetDef_2 {k} M e'.1 + multisetDef_2 {k} M e.1 * multisetDef_2 {j} M e'.1) =
          ∑ c, h_step_12203 c * multisetDef_2 {j, k} M c := by
      refine eq_of_complex_lem_561 fun x => ?_
      simp only [map_sum, map_mul, map_add, map_pow, map_ofNat, aux_sym_1515, h_step_30039]
      have h := (H _ x.2).2 j k
      simp only [matrixComplexDef_138, eq_of_matrix_complex_lem_196, matrixComplexDef] at h ⊢
      exact h
    have := congrArg (algHomComplexDef_19 g) key
    simp only [map_sum, map_mul, map_add, map_pow, map_ofNat] at this
    simp only [hρ]
    exact this

theorem alg_hom_complex_of_mvpoly_lem_8 {s : ℕ} {R : aux_sym_10374 g M → auxDef_3815 g M →
    auxDef_3815 g M → aux_sym_10374 g M → MvPolynomial (Option (aux_sym_10374 g M)) ℤ}
    (hR : mvpolyOptionAevalDef_10 s R) (a : aux_sym_10374 g M) (e e' : auxDef_3815 g M) :
    ((2 : auxDef_9557 g) ^ g * algHomComplexDef_19 g (aux_sym_3115 M a) ^ 2) • (auxDef_9442 g • auxDef_9028 M e.1 e'.1) =
      ∑ c, aeval (fun o : Option (aux_sym_10374 g M) => o.elim (algebraMap ℂ (auxDef_9557 g) (auxDef_11426 M))
        fun b => algHomComplexDef_19 g (aux_sym_3115 M b)) (R a e e' c) • auxDef_1063 M c := by
  obtain ⟨H0, H2⟩ := sum_eq_zero_of_mvpoly_option_lem hR a e e'
  have hhom : ∀ c, aeval (fun o : Option (aux_sym_10374 g M) => o.elim (algebraMap ℂ (auxDef_9557 g) (auxDef_11426 M))
      fun b => algHomComplexDef_19 g (aux_sym_3115 M b)) (R a e e' c) = auxDef_9442 g ^ 3 * mvpolyAlgHomComplexDef_12 R a e e' c := by
    intro c
    rw [mvpolyAlgHomComplexDef_12, ← aeval_eq_of_mvpoly_lem_130 ((hR a e e').1 c).2]
    congr 2
    funext o
    cases o with
    | none => simp
    | some b => simp [aux_eq_lem_5000]
  simp only [hhom]
  simp only [aux_eq_lem_5000]
  funext t
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  cases t with
  | none =>
    simp only [auxDef_9028, Option.elim_none, mul_zero, aux_eq_lem_1584]
    have h' : ∑ c, auxDef_9442 g ^ 3 * mvpolyAlgHomComplexDef_12 R a e e' c * multisetDef_5 0 M c = 0 := by
      rw [← mul_zero (auxDef_9442 g ^ 3), ← H0, Finset.mul_sum]
      exact Finset.sum_congr rfl fun c _ => by ring
    simp only [h', mul_zero]
  | some p =>
    simp only [auxDef_9028, Option.elim_some, aux_eq_lem_10171]
    have := congrArg (auxDef_9442 g ^ 4 * algHomComplexDef_5 g * ·) (H2 p.1.1 p.1.2)
    simp only [Finset.mul_sum] at this
    convert this using 1
    · ring
    · exact Finset.sum_congr rfl fun c _ => by ring

end aux_sym_5167.aux_sym_6953.AuxNs6656.AuxNs1337
