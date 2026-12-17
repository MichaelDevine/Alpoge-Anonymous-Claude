module
public import Proofs.MvPolynomial.MvpolyAlgHomSubalgebra
import Proofs.Derivation.DerivationMvpolyMatrixEq35

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_6953.AuxNs5683
open MvPolynomial aux_sym_5167.V.aux_sym_7037 aux_sym_5167.AuxNs2876 aux_sym_5167.AuxNs256 Fintype
open scoped Nat

variable {g M : ℕ}

private theorem eq_zero_of_option_lem_7 (o : Option (Fin g)) (G : aux_sym_765 g) :
    AuxStruct51.AuxNs6910.derivation_aux_2 (complexDef_120 g) (Pi.single (.inr o) 1) (algHomComplexDef_21 g G) = 0 := by
  refine Subtype.ext (funext fun x => ?_)
  refine AuxStruct51.AuxNs6910.eq_of_complex_deriv_lem_18 _ _
    (F := fun y => AuxStruct51.AuxNs6910.aux_sym_383 G fun s => y (.inl s))
    (fun y => (AuxStruct51.AuxNs6910.aux_eq_lem_12587 G ⟨fun s => y.1 (.inl s), y.2⟩).symm) x ?_
  have h : (fun t : ℂ => AuxStruct51.AuxNs6910.aux_sym_383 G fun s =>
      (x.1 + t • (Pi.single (.inr o) 1 : optionDef_54 g → ℂ)) (.inl s)) =
      fun _ => AuxStruct51.AuxNs6910.aux_sym_383 G fun s => x.1 (.inl s) := by
    funext t
    congr 1
    funext s
    simp
  rw [h]
  exact hasDerivAt_const _ _

private theorem aux_lem_7284 (c : aux_sym_10374 g M) :
    AuxStruct51.AuxNs6910.derivation_aux_2 (complexDef_120 g) (Pi.single (.inr none) 1) (auxDef_6720 M c) =
      complexMultisetDef 0 M 1 c := by
  refine Subtype.ext (funext fun x => ?_)
  refine AuxStruct51.AuxNs6910.eq_of_complex_deriv_lem_18 _ _
    (F := fun y => y (.inr none) *
      matrixComplexMultisetDef_6 0 M (matrixDef_67 fun t => y (.inl t)) ((1 : ℂ) • fun i => y (.inr (some i))) c)
    (fun _ => rfl) x ?_
  have h : (fun t : ℂ => (x.1 + t • (Pi.single (.inr none) 1 : optionDef_54 g → ℂ)) (.inr none) *
      matrixComplexMultisetDef_6 0 M (matrixDef_67 fun s => (x.1 + t • (Pi.single (.inr none) 1 : optionDef_54 g → ℂ)) (.inl s))
        ((1 : ℂ) • fun i => (x.1 + t • (Pi.single (.inr none) 1 : optionDef_54 g → ℂ)) (.inr (some i))) c) =
      fun t => (x.1 (.inr none) + t) * (complexMultisetDef 0 M 1 c).1 x := by
    funext t
    simp
    exact Or.inl (by show _ = matrixComplexMultisetDef_6 0 M _ ((1 : ℂ) • _) c; rw [one_smul])
  rw [h]
  simpa using ((hasDerivAt_id (0 : ℂ)).const_add (x.1 (.inr none))).mul_const ((complexMultisetDef 0 M 1 c).1 x)

private theorem complex_lem_181 (j : Fin g) (c : aux_sym_10374 g M) :
    AuxStruct51.AuxNs6910.derivation_aux_2 (complexDef_120 g) (Pi.single (.inr (some j)) 1) (auxDef_6720 M c) =
      (2 * Real.pi * Complex.I : ℂ) • (auxDef_2393 g * complexMultisetDef {j} M 1 c) := by
  have h : aux_sym_7453 j (auxDef_6720 M c) = auxDef_2393 g * complexMultisetDef {j} M 1 c := by
    rw [auxDef_6720, Derivation.leibniz, eq_of_multiset_lem_8, aux_eq_zero_lem_1531, smul_zero,
      add_zero, smul_eq_mul, Multiset.cons_zero]
  rw [← h, aux_sym_7453, Derivation.smul_apply, smul_smul, mul_inv_cancel₀ Complex.two_pi_I_ne_zero, one_smul]

private theorem aux_eq_lem_7632 : algHomComplexDef_10 g (auxDef_2393 g) = auxDef_13853 g :=
  Subtype.ext (funext fun _ => rfl)

private theorem eq_of_multiset_lem_7 (s : Multiset (Fin g)) (c : aux_sym_10374 g M) :
    algHomComplexDef_10 g (complexMultisetDef s M 1 c) = multisetDef_2 s M c := by
  refine Subtype.ext (funext fun x => ?_)
  show matrixComplexMultisetDef_6 s M (matrixDef_67 fun t => x.1 t) ((1 : ℂ) • fun _ => (0 : ℂ)) c = matrixComplexMultisetDef_6 s M (matrixDef_67 x.1) 0 c
  rw [one_smul]
  rfl

private def aux_sym_5276 (hM : 0 < M) : aux_sym_10374 g M := (fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩)

private theorem eq_of_multiset_lem_9 (hM : 0 < M) (s : Multiset (Fin g)) (x : aux_sym_1936 g) :
    (multisetDef_2 s M (aux_sym_5276 (g := g) hM)).1 x = matrixComplexMultisetDef_5 s (matrixDef_67 x.1) 0 0 := by
  show matrixComplexMultisetDef_5 s _ (fun j => (((⟨0, hM⟩ : Fin M) : ℕ) : ℝ) / M)
    (fun j => (0 : Fin g → ℂ) j + (((⟨0, hM⟩ : Fin M) : ℕ) : ℂ) / M) = _
  congr 1 <;> funext j <;> simp

private theorem aux_eq_zero_lem_1175 (hM : 0 < M) (j : Fin g) :
    multisetDef_2 {j} M (aux_sym_5276 (g := g) hM) = 0 := by
  refine Subtype.ext (funext fun x => ?_)
  rw [eq_of_multiset_lem_9]
  have h := card_eq_of_matrix_complex_lem_2 {j} (matrixDef_67 x.1) 0 0
  rw [neg_zero, neg_zero, Multiset.card_singleton, pow_one, neg_one_mul] at h
  show _ = (0 : ℂ)
  linear_combination h / 2

private theorem matrix_complex_lem_41 : AuxNs1421 (Complex.I • (1 : Matrix (Fin g) (Fin g) ℂ)) := by
  refine ⟨Matrix.isSymm_one.smul Complex.I, ?_⟩
  have h : (Complex.I • (1 : Matrix (Fin g) (Fin g) ℂ)).map Complex.im = 1 := by
    ext i j
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  rw [h]
  exact Matrix.PosDef.one

private theorem matrix_complex_lem_2 (u : Fin g → ℝ) :
    aux_sym_8395 (Complex.I • (1 : Matrix (Fin g) (Fin g) ℂ)) 0 u =
      ((Real.exp (-Real.pi * ∑ j, u j ^ 2) : ℝ) : ℂ) := by
  rw [aux_sym_8395, Complex.ofReal_exp]
  congr 1
  have aux_sym_6589 : Matrix.mulVec (Complex.I • (1 : Matrix (Fin g) (Fin g) ℂ)) (fun j => (u j : ℂ)) = fun j => Complex.I * u j := by
    rw [Matrix.smul_mulVec, Matrix.one_mulVec]
    rfl
  rw [aux_sym_6589]
  simp only [dotProduct, Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero]
  push_cast
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  linear_combination (Real.pi * (u j : ℂ) ^ 2) * Complex.I_sq

private theorem matrix_complex_ne_zero_lem_4 :
    matrixComplexMultisetDef_5 0 (Complex.I • (1 : Matrix (Fin g) (Fin g) ℂ)) 0 0 ≠ 0 := by
  set r : (Fin g → ℤ) → ℝ := fun n => Real.exp (-Real.pi * ∑ j, ((n j : ℝ) + (0 : Fin g → ℝ) j) ^ 2) with hr
  have h_step_12338 : ∀ n : Fin g → ℤ, auxDef_3497 0 (fun j => (n j : ℝ) + (0 : Fin g → ℝ) j) *
      aux_sym_8395 (Complex.I • (1 : Matrix (Fin g) (Fin g) ℂ)) 0 (fun j => (n j : ℝ) + (0 : Fin g → ℝ) j) =
      ((r n : ℝ) : ℂ) := fun n => by
    rw [matrix_complex_lem_2]
    simp [auxDef_3497, hr]
  have hs : Summable r := (norm_of_matrix_complex_lem_3 0 matrix_complex_lem_41 0 0).congr fun n => by
    rw [h_step_12338, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  have hpos : 0 < ∑' n, r n := hs.tsum_pos (fun n => (Real.exp_pos _).le) 0 (Real.exp_pos _)
  rw [matrixComplexMultisetDef_5]
  simp_rw [h_step_12338]
  rw [← Complex.ofReal_tsum]
  exact_mod_cast hpos.ne'

private theorem aux_ne_zero_lem_360 (hM : 0 < M) :
    multisetDef_2 0 M (aux_sym_5276 (g := g) hM) ≠ 0 := by
  obtain ⟨x, hx, -⟩ := eq_of_matrix_complex_lem_290 (matrix_complex_lem_41 (g := g)) 1
  intro h0
  have h := congrArg (fun F : aux_sym_765 g => F.1 x) h0
  rw [eq_of_multiset_lem_9, hx] at h
  exact matrix_complex_ne_zero_lem_4 h

private theorem det_eq_of_matrix_option_lem_3 {n R : Type} [Fintype n] [DecidableEq n] [CommRing R]
    (A : Matrix (Option n) (Option n) R) (h : ∀ j, A none (some j) = 0) :
    A.det = A none none * (A.submatrix some some).det := by
  rw [← Matrix.det_reindex_self (Equiv.optionEquivSumPUnit.{0, 0} n) A]
  have hA : Matrix.reindex (Equiv.optionEquivSumPUnit.{0, 0} n) (Equiv.optionEquivSumPUnit.{0, 0} n) A =
      Matrix.fromBlocks (A.submatrix some some) (Matrix.of fun i (_ : PUnit.{1}) => A (some i) none) 0
        (Matrix.of fun (_ _ : PUnit.{1}) => A none none) := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;>
      simp [Equiv.optionEquivSumPUnit_symm_inl, Equiv.optionEquivSumPUnit_symm_inr, h]
  rw [hA, Matrix.det_fromBlocks_zero₂₁, Matrix.det_unique (Matrix.of fun (_ _ : PUnit.{1}) => A none none)]
  simp only [Matrix.of_apply]
  ring

private def optionDef_12 (hM : 0 < M) (E : Fin g → aux_sym_10374 g M) (o : Option (Fin g)) :
    aux_sym_10374 g M :=
  o.elim (aux_sym_5276 hM) E

private def auxDef_13332 (hM : 0 < M) (f : Frame g M) (E : Fin g → aux_sym_10374 g M) :
    optionDef_54 g → auxDef_10433 g :=
  Sum.elim (fun s => algHomComplexDef_21 g (aux_sym_3115 M (f s))) fun o => auxDef_6720 M (optionDef_12 hM E o)

private theorem aux_ne_zero_lem_867 (hM : 0 < M) {f : Frame g M} (hf : auxDef_10476 M f ≠ 0)
    {E : Fin g → aux_sym_10374 g M} (hE : matrixDetDef_33 M E ≠ 0) :
    AuxStruct51.AuxNs6910.aux_sym_343 (auxDef_13332 hM f E) ≠ 0 := by
  classical
  set J := Matrix.of fun s t : optionDef_54 g =>
    AuxStruct51.AuxNs6910.derivation_aux_2 (complexDef_120 g) (Pi.single t 1) (auxDef_13332 hM f E s) with aux_sym_5952
  have h12 : J.toBlocks₁₂ = 0 := by
    ext s o
    simp [J, Matrix.toBlocks₁₂, auxDef_13332, eq_zero_of_option_lem_7]
  have h_step_11541 : J.toBlocks₁₁ = (algHomComplexDef_21 g).mapMatrix (Matrix.of fun s t : optionDef_95 g =>
      AuxStruct51.AuxNs6910.derivation_aux_2 (aux_sym_1936 g) (Pi.single t 1) (aux_sym_3115 M (f s))) := by
    exact Matrix.ext fun s t => aux_lem_16343 t _
  have aux_sym_6395 : AuxStruct51.AuxNs6910.aux_sym_343 (auxDef_13332 hM f E) =
      algHomComplexDef_21 g (AuxStruct51.AuxNs6910.aux_sym_343 fun s => aux_sym_3115 M (f s)) * J.toBlocks₂₂.det := by
    show J.det = _
    conv_lhs => rw [← Matrix.fromBlocks_toBlocks J]
    rw [h12, Matrix.det_fromBlocks_zero₁₂, h_step_11541, ← AlgHom.map_det]
    rfl
  have hbase : AuxStruct51.AuxNs6910.aux_sym_343 (fun s => aux_sym_3115 M (f s)) ≠ 0 := fun h1 => hf (by
    simp [auxDef_10476, cardDef_99, h1])
  obtain ⟨hκ, hG⟩ : auxDef_13853 g ^ (g + 2) ≠ 0 ∧
      (Matrix.of fun i j => multisetDef_2 {j} M (E i)).det ≠ 0 := by
    rw [matrixDetDef_33] at hE
    exact ⟨left_ne_zero_of_mul hE, right_ne_zero_of_mul hE⟩
  have hN : (algHomComplexDef_10 g).mapMatrix J.toBlocks₂₂ = Matrix.of fun o o' : Option (Fin g) =>
      o'.elim (multisetDef_2 0 M (optionDef_12 hM E o)) fun j =>
        (2 * Real.pi * Complex.I : ℂ) • (auxDef_13853 g * multisetDef_2 {j} M (optionDef_12 hM E o)) := by
    ext o o'
    rcases o' with _ | j
    · simp [J, Matrix.toBlocks₂₂, auxDef_13332, aux_lem_7284, eq_of_multiset_lem_7]
    · simp [J, Matrix.toBlocks₂₂, auxDef_13332, complex_lem_181, eq_of_multiset_lem_7,
        aux_eq_lem_7632]
  have h_step_31360 : algHomComplexDef_10 g J.toBlocks₂₂.det ≠ 0 := by
    rw [AlgHom.map_det, hN, det_eq_of_matrix_option_lem_3 _ fun j => by
      simp [optionDef_12, aux_eq_zero_lem_1175]]
    have hsub : (Matrix.of fun o o' : Option (Fin g) =>
        o'.elim (multisetDef_2 0 M (optionDef_12 hM E o)) fun j =>
          (2 * Real.pi * Complex.I : ℂ) • (auxDef_13853 g * multisetDef_2 {j} M (optionDef_12 hM E o))).submatrix
          some some = (algebraMap ℂ (aux_sym_765 g) (2 * Real.pi * Complex.I) * auxDef_13853 g) •
        Matrix.of fun i j => multisetDef_2 {j} M (E i) := by
      ext i j
      simp [optionDef_12, Algebra.smul_def, mul_assoc]
    rw [hsub, Matrix.det_smul]
    refine mul_ne_zero (aux_ne_zero_lem_360 hM) (mul_ne_zero (pow_ne_zero _ ?_) hG)
    refine mul_ne_zero ?_ (fun h => hκ (by rw [h, zero_pow (by omega)]))
    exact (map_ne_zero_iff _ (algebraMap ℂ (aux_sym_765 g)).injective).2 Complex.two_pi_I_ne_zero
  rw [aux_sym_6395]
  refine mul_ne_zero ((map_ne_zero_iff _ aux_injective_lem_58).2 hbase) fun h => h_step_31360 ?_
  rw [h, map_zero]

private theorem complex_lem_327 : IsPreconnected (complexDef_120 g : Set (optionDef_54 g → ℂ)) :=
  (show Convex ℝ (complexDef_120 g : Set (optionDef_54 g → ℂ)) from
    fun _ hx _ hy _ _ ha hb hab => convex_complex_lem hx hy ha hb hab).isPreconnected

theorem aux_exists_lem_443 (hM : 0 < M) {f : Frame g M} (hf : auxDef_10476 M f ≠ 0)
    {E : Fin g → aux_sym_10374 g M} (hE : matrixDetDef_33 M E ≠ 0) : ∃ c : Fin (g + 1) → aux_sym_10374 g M,
    AlgebraicIndependent ℚ
      (Sum.elim (fun i => localizationRingHomDef_4 g (algHomDef_40 M (f i))) fun j => algHomDef_256 M (c j)) := by
  classical
  refine ⟨fun k => optionDef_12 hM E (finSuccEquiv g k), ?_⟩
  have hC : AlgebraicIndependent ℂ (auxDef_13332 hM f E) :=
    AuxStruct51.AuxNs6910.complex_lem_362 complex_lem_327
      (aux_ne_zero_lem_867 hM hf hE)
  have hF := (hC.map' (f := IsScalarTower.toAlgHom ℂ (auxDef_10433 g) (auxDef_9557 g))
    (IsFractionRing.injective _ _)).restrictScalars (R := ℚ) (algebraMap ℚ ℂ).injective
  have hc := hF.comp (Sum.map id (finSuccEquiv g))
    (Sum.map_injective.2 ⟨Function.injective_id, (finSuccEquiv g).injective⟩)
  convert hc using 1
  funext i
  rcases i with i | k
  · exact IsFractionRing.lift_algebraMap (g := (algHomComplexDef_19 g).toRingHom) aux_injective_lem_72 _
  · rfl

end aux_sym_5167.aux_sym_6953.AuxNs5683
