import Proofs.ComplexAnalytic.TorusFourierNs22ComplexAnalyticEq
import Proofs.AbelianHeights.WittSubspaceNs1178AbelianHeightsMvpolyPart3

section

open ExplicitBounds.TorusFourierNs22
namespace CoreArithmeticNs2522

open Matrix

variable {g h q : ℕ} {I : Type} [Fintype I] [DecidableEq I] (ε : Fin h ≃ Fin g × I) {Ω : I →
    Matrix (Fin g) (Fin g) ℂ}

def matrixMatrixDef_74 (Ω : I → Matrix (Fin g) (Fin g) ℂ) : Matrix (Fin h) (Fin h) ℂ :=
  (blockDiagonal Ω).submatrix ε ε

def IsMvpolyPolyCoeffLePred {R : Type} (i : I) (a : (Fin h → R) × (Fin h → R)) : (Fin g → R) × (Fin g → R) :=
  (fun k => a.1 (ε.symm (k, i)), fun k => a.2 (ε.symm (k, i)))

omit [DecidableEq I] in
private theorem sum_eq_lem_488 {R : Type} [CommRing R] (x y : Fin h → R) :
    x ⬝ᵥ y = ∑ i, (fun k => x (ε.symm (k, i))) ⬝ᵥ fun k => y (ε.symm (k, i)) := by
  simp only [dotProduct]
  rw [← ε.symm.sum_comp, Fintype.sum_prod_type_right]

private theorem matrix_linear_eq_of_matrix_lem_932 {R : Type} [CommRing R] (M : I → Matrix (Fin g) (Fin g) R)
    (x : Fin h →
    R) (i : I) :
    (fun k => ((blockDiagonal M).submatrix ε ε *ᵥ x) (ε.symm (k, i))) = M i *ᵥ fun k =>
      x (ε.symm (k, i)) := by
  funext k
  simp only [mulVec, dotProduct]
  rw [← ε.symm.sum_comp, Fintype.sum_prod_type]
  simp [blockDiagonal_apply]

omit [Fintype I] [DecidableEq I] in
private theorem matrix_linear_iff_lem_82 {R : Type} (x : I → (Fin g → R) × (Fin g → R)) :
    ∃ a, ∀ i, IsMvpolyPolyCoeffLePred ε i a = x i :=
  ⟨(fun j => (x (ε j).2).1 (ε j).1, fun j => (x (ε j).2).2 (ε j).1), fun i => by simp [IsMvpolyPolyCoeffLePred]⟩

omit [Fintype I] [DecidableEq I] in
private theorem matrix_linear_iff_lem_178 (a : WittSubspaceStruct296 (Fin h)) :
    a ∈ submoduleMatrixPrimeDef (Fin h) ↔ ∀ i, IsMvpolyPolyCoeffLePred ε i a ∈ submoduleMatrixPrimeDef (Fin g) := by
  simp only [submoduleMatrixPrimeDef, IsMvpolyPolyCoeffLePred, AddSubgroup.mem_prod, AddSubgroup.mem_pi, Set.mem_univ,
    forall_const]
  exact ⟨fun H i => ⟨fun k => H.1 _, fun k => H.2 _⟩, fun H =>
    ⟨fun j => by simpa using (H (ε j).2).1 (ε j).1, fun j => by simpa using (H (ε j).2).2 (ε j).1⟩⟩

theorem matrix_linear_eq_lem_10476 (h_step_hyp_61992 : ∀ i, ComplexAnalyticNs12 (Ω i)) :
    ComplexAnalyticNs12 (matrixMatrixDef_74 ε Ω) := by
  have hs : (matrixMatrixDef_74 ε Ω).IsSymm := by
    refine IsSymm.submatrix ?_ ε
    rw [IsSymm, blockDiagonal_transpose]
    exact congrArg _ (funext fun i => (h_step_hyp_61992 i).1)
  refine ⟨hs, PosDef.of_dotProduct_mulVec_pos (IsHermitian.ext fun j k => by
    simp [hs.apply j k]) fun x hx => ?_⟩
  have e : (matrixMatrixDef_74 ε Ω).map Complex.im = (blockDiagonal fun i =>
    (Ω i).map Complex.im).submatrix ε ε := by
    rw [matrixMatrixDef_74, ← submatrix_map, blockDiagonal_map _ _ Complex.zero_im]
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hx
  rw [e, sum_eq_lem_488 ε]
  simp only [matrix_linear_eq_of_matrix_lem_932]
  refine Finset.sum_pos' (fun i _ => (h_step_hyp_61992 i).2.posSemidef.dotProduct_mulVec_nonneg fun k =>
    x (ε.symm (k, i)))
    ⟨(ε j).2, Finset.mem_univ _, (h_step_hyp_61992 _).2.dotProduct_mulVec_pos (x := fun k =>
      x (ε.symm (k, (ε j).2))) fun h0 => hj ?_⟩
  simpa using congrFun h0 (ε j).1

omit [DecidableEq I] in
theorem sum_eq_lem_2208 (a b : WittSubspaceStruct296 (Fin h)) :
    wittSubspaceDef_194 a b = ∑ i, wittSubspaceDef_194 (IsMvpolyPolyCoeffLePred ε i a) (IsMvpolyPolyCoeffLePred ε i b) := by
  simp only [wittSubspaceDef_194, sum_eq_lem_488 ε a.1, sum_eq_lem_488 ε a.2,
    Finset.sum_sub_distrib, IsMvpolyPolyCoeffLePred]

omit [DecidableEq I] in
private theorem sum_eq_lem_68 (a b : MatrixStruct42 (Fin h)) :
    wittSubspaceDef_82 a b = ∑ i, wittSubspaceDef_82 (IsMvpolyPolyCoeffLePred ε i a) (IsMvpolyPolyCoeffLePred ε i b) := by
  simp only [wittSubspaceDef_82, sum_eq_lem_488 ε a.1, sum_eq_lem_488 ε a.2,
    Finset.sum_sub_distrib, IsMvpolyPolyCoeffLePred]

omit [DecidableEq I] in
private theorem sum_prod_exists_lem_8 (t : I → ℂ) : wittSubspaceDef_304 (∑ i, t i) = ∏ i, wittSubspaceDef_304 (t i) := by
  simp only [wittSubspaceDef_304, Finset.mul_sum, Complex.exp_sum]

omit [Fintype I] [DecidableEq I] in
theorem matrix_linear_eq_lem_11920 :
    ∃ Q : WittSubspaceStruct296 (Fin h) ⧸ submoduleMatrixPrimeDef (Fin h) ≃+ (I →
    WittSubspaceStruct296 (Fin g) ⧸ submoduleMatrixPrimeDef (Fin g)),
    ∀ (a : WittSubspaceStruct296 (Fin h)) i, Q a i = (IsMvpolyPolyCoeffLePred ε i a : WittSubspaceStruct296 (Fin g)) := by
  let φ : WittSubspaceStruct296 (Fin h) →+ (I → WittSubspaceStruct296 (Fin g) ⧸ submoduleMatrixPrimeDef (Fin g)) :=
    AddMonoidHom.mk' (fun a i => (IsMvpolyPolyCoeffLePred ε i a : WittSubspaceStruct296 (Fin g))) fun a b => rfl
  have hφ : Function.Surjective φ := fun y => by
    obtain ⟨a, ha⟩ := matrix_linear_iff_lem_82 ε fun i => (y i).out
    exact ⟨a, funext fun i => (congrArg _ (ha i)).trans (y i).out_eq⟩
  have hk : submoduleMatrixPrimeDef (Fin h) = φ.ker := AddSubgroup.ext fun a => by
    rw [matrix_linear_iff_lem_178 ε, AddMonoidHom.mem_ker, funext_iff]
    exact forall_congr' fun i => (QuotientAddGroup.eq_zero_iff _).symm
  exact ⟨QuotientAddGroup.liftEquiv _ hφ hk, fun a i => rfl⟩

theorem finrank_prod_eq_lem_10 {F : I → MatrixStruct42 (Fin g) → ℂ} (hF : ∀ i,
    MatrixLinearNs1424 (Ω i) (submoduleMatrixPrimeDef _) q (F i)) :
    MatrixLinearNs1424 (matrixMatrixDef_74 ε Ω) (submoduleMatrixPrimeDef _) q fun x => ∏ i, F i (IsMvpolyPolyCoeffLePred ε i x) := by
  choose f hf e using fun i => (hF i).1
  have hp (a : MatrixStruct42 (Fin h)) (i : I) :
      (fun k => matrixDef_640 (matrixMatrixDef_74 ε Ω) a (ε.symm (k, i))) = matrixDef_640 (Ω i)
        (IsMvpolyPolyCoeffLePred ε i a) :=
    congrArg (· + matrixDef_856 (IsMvpolyPolyCoeffLePred ε i a).2) (matrix_linear_eq_of_matrix_lem_932 ε Ω
      (matrixDef_856 a.1) i)
  refine ⟨⟨fun z => ∏ i, f i fun k => z (ε.symm (k, i)), ?_, fun a => ?_⟩, fun l hl =>
    funext fun a => ?_⟩
  · have hd (i : I) : Differentiable ℂ fun z : Fin h → ℂ => f i fun k => z (ε.symm (k, i)) := by
      have := hf i
      fun_prop
    exact fun z => (HasFDerivAt.finsetProd fun i _ => (hd i z).hasFDerivAt).differentiableAt
  · simp only [e, hp, sum_eq_lem_488 ε (matrixDef_856 a.1), Finset.mul_sum, sum_prod_exists_lem_8,
      Finset.prod_mul_distrib]
    rfl
  · simp only [complex_analytic_prop_lem_48, sum_eq_lem_68 ε, Complex.ofReal_sum, Finset.mul_sum,
      sum_prod_exists_lem_8, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => congrFun ((hF i).2 _ ((matrix_linear_iff_lem_178 ε l).1 hl i))
      (IsMvpolyPolyCoeffLePred ε i a)

omit [DecidableEq I] in
theorem prod_ne_zero_lem_32 {F : I → MatrixStruct42 (Fin g) → ℂ} (hF : ∀ i, F i ≠ 0) :
    (fun x : MatrixStruct42 (Fin h) => ∏ i, F i (IsMvpolyPolyCoeffLePred ε i x)) ≠ 0 := by
  choose x hx using fun i => Function.ne_iff.1 (hF i)
  obtain ⟨a, ha⟩ := matrix_linear_iff_lem_82 ε x
  exact Function.ne_iff.2 ⟨a, Finset.prod_ne_zero_iff.2 fun i _ => by rw [ha]; exact hx i⟩

end CoreArithmeticNs2522

end

section

open ExplicitBounds.SchemesCurvesGaloisNs
namespace CoreArithmeticNs2522

def SchemesCurvesNs338 (g d t : ℕ) : Prop :=
  ∀ (K : schemesCurvesDef_174) [NumberField K] (A : SchemesCurvesStruct128 K), Module.finrank ℚ K ≤ d →
  schemesCurvesDef_674 A ≤ g → {P : SchemesCurvesGaloisNs2 A (RingHom.id K) | IsOfFinAddOrder P}.encard ≤ t ∧
    {P : SchemesCurvesStruct194 A | IsOfFinAddOrder P ∧ ∀ s : primeDef_36 K, s • P = P}.encard ≤ t

end CoreArithmeticNs2522

end

section

open ExplicitBounds.SchemesCurvesGaloisNs ExplicitBounds.LinearRecurrenceNatNs ExplicitBounds.TorusFourierNs22
namespace CoreArithmeticNs2522

open CategoryTheory AlgebraicGeometry

variable {g k c : ℕ} {Γ : Subgroup (RingAut ℂ)}

private theorem ncard_le_lem_108 (X : PolynomialRingsNs1366 g k Γ) (c₀ : c ≠ 0)
    {S T : Set (WittSubspaceStruct296 (Fin g) ⧸ X.lattice)}
    (h : ∀ y ∈ S, c • y ∈ T) : S.encard ≤ T.encard * ((c * k) ^ g * (c * k) ^ g : ℕ) := by
  have n₀ : (0 : ℤ) < (c * k : ℕ) := Nat.cast_pos.2 (mul_ne_zero c₀ X.ne_zero).bot_lt
  have wittPrimeDef_2 : ∀ y : WittSubspaceStruct296 (Fin g) ⧸ X.lattice, c • y = 0 → ∃ b : CoreArithmeticStruct10 (Fin g) (c * k),
    y = (k • wittSubspaceDef_624 b : WittSubspaceStruct296 (Fin g)) := by
    intro y hy
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    obtain ⟨l, hl⟩ :=
      complex_analytic_eq_lem_902.1 (X.le ((QuotientAddGroup.eq_zero_iff (c • a)).1 hy))
    let r (z : ℤ) : Fin (c * k) :=
      ⟨(z % (c * k : ℕ)).toNat, (Int.toNat_lt (Int.emod_nonneg _ n₀.ne')).2
      (Int.emod_lt_of_pos _ n₀)⟩
    have hr : ∀ (x : ℚ) (z : ℤ), c • x = z →
        x - k • ((r z : ℕ) / (c * k : ℕ) : ℚ) = k • ((z / (c * k : ℕ) : ℤ) : ℚ) := fun x z e => by
      have e₁ : ((r z : ℕ) : ℚ) = z - (c * k : ℕ) * (z / (c * k : ℕ) : ℤ) := by
        rw [← Int.cast_natCast, Int.toNat_of_nonneg (Int.emod_nonneg _ n₀.ne'), Int.emod_def]
        push_cast
        rfl
      have c₁ : (c : ℚ) ≠ 0 := Nat.cast_ne_zero.2 c₀
      have k₁ : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.2 X.ne_zero
      rw [e₁, ← e, nsmul_eq_mul, nsmul_eq_mul, nsmul_eq_mul, Nat.cast_mul (α := ℚ)]
      field_simp
      ring
    refine ⟨(fun i => r (l.1 i), fun i => r (l.2 i)), QuotientAddGroup.eq_iff_sub_mem.2 ?_⟩
    convert X.exponent _ (complex_analytic_eq_lem_902.2 ⟨(fun i => l.1 i / (c * k : ℕ),
      fun i => l.2 i / (c * k : ℕ)), rfl⟩) using 1
    exact Prod.ext (funext fun i => hr _ _ (congrFun (congrArg Prod.fst hl) i))
      (funext fun i => hr _ _ (congrFun (congrArg Prod.snd hl) i))
  let f (x : (WittSubspaceStruct296 (Fin g) ⧸ X.lattice) × CoreArithmeticStruct10 (Fin g) (c * k)) :
    WittSubspaceStruct296 (Fin g) ⧸ X.lattice :=
    Function.invFun (c • ·) x.1 + (k • wittSubspaceDef_624 x.2 : WittSubspaceStruct296 (Fin g))
  refine (Set.encard_le_encard (t := f '' T ×ˢ Set.univ) fun y hy =>
    ?_).trans ((Set.encard_image_le _ _).trans_eq ?_)
  · obtain ⟨b, hb⟩ := wittPrimeDef_2 (y - Function.invFun (c • ·) (c • y)) (by
      rw [smul_sub, show c • Function.invFun (c • ·) (c • y) = c • y from Function.invFun_eq ⟨y,
        rfl⟩, sub_self])
    exact ⟨(c • y, b), ⟨h y hy, trivial⟩, (sub_eq_iff_eq_add'.1 hb).symm⟩
  · simp [Set.encard_prod]

def core_arithmetic_prop_lem_28 (c B : ℕ → ℕ) (G : ℕ) (x : ℕ × ℕ) : ℕ × ℕ :=
  (x.1 * x.1 * c (G + x.1),
    x.2 * (B (G + x.1) + (c (G + x.1) * x.1) ^ G * (c (G + x.1) * x.1) ^ G + 1))

private theorem computable_abs_le_lem (c B : ℕ → ℕ) (G j : ℕ) (x : ℕ × ℕ) :
    x.2 ≤ ((core_arithmetic_prop_lem_28 c B G)^[j] x).2 := by
  induction j generalizing x with
  | zero => rfl
  | succ j ih => exact (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans (ih (core_arithmetic_prop_lem_28 c B G x))

private theorem computable_eq_lem_730 {c B : ℕ → ℕ} (hc : Computable c) (hB : Computable B) :
    Computable fun G => ((core_arithmetic_prop_lem_28 c B G)^[G + 1] (1, 1)).2 :=
  have k : Computable fun x : ℕ × ℕ × ℕ => x.2.1 := LinearRecurrenceNatNs4.computable_eq_lem_1032 .snd
  have a : Computable fun x : ℕ × ℕ × ℕ => c (x.1 + x.2.1) :=
    hc.comp (LinearRecurrenceNatNs4.computable_eq_lem_1048 .fst k)
  have b : Computable fun x : ℕ × ℕ × ℕ => B (x.1 + x.2.1) :=
    hB.comp (LinearRecurrenceNatNs4.computable_eq_lem_1048 .fst k)
  have p : Computable fun x : ℕ × ℕ × ℕ => (c (x.1 + x.2.1) * x.2.1) ^ x.1 :=
    LinearRecurrenceNatNs4.computable_eq_lem_512 (LinearRecurrenceNatNs4.computable_eq_lem_1212 a k) .fst
  LinearRecurrenceNatNs4.computable_eq_lem_90 (LinearRecurrenceNatNs4.computable_eq_lem_1300 (h := core_arithmetic_prop_lem_28 c B)
    ((LinearRecurrenceNatNs4.computable_eq_lem_1212 (LinearRecurrenceNatNs4.computable_eq_lem_1212 k k) a).pair
      (LinearRecurrenceNatNs4.computable_eq_lem_1212 (LinearRecurrenceNatNs4.computable_eq_lem_90 .snd)
      (LinearRecurrenceNatNs4.computable_eq_lem_1048 (LinearRecurrenceNatNs4.computable_eq_lem_1048 b
      (LinearRecurrenceNatNs4.computable_eq_lem_1212 p p)) (.const 1)))) .succ (.const _))

theorem ncard_le_lem_38 (restrict : IsNcardAbsExistsPred18) {c B : ℕ → ℕ} (c₀ : ∀ t, c t ≠ 0)
    (h : ∀ t g k (X : PolynomialRingsNs1366 g k ⊤), g + k ≤ t → X.finrank_abs_zmod_ne_zero_lem.encard ≤ B t ∨
      ∃ p, X.MatrixStruct114 p (c t) ∧ ∀ y ∈ X.finrank_abs_zmod_ne_zero_lem, ∃ a, c t • y = (p a : WittSubspaceStruct296 (Fin g)))
    (G j a : ℕ) (X : PolynomialRingsNs1366 g k ⊤) (hG : g ≤ G) (hj : g < j) :
    a * X.finrank_abs_zmod_ne_zero_lem.encard ≤ ((core_arithmetic_prop_lem_28 c B G)^[j] (k, a)).2 := by
  induction j generalizing g k a with
  | zero => omega
  | succ j ih =>
    rcases h (G + k) g k X (by omega) with b | ⟨p, hp, inside⟩
    · refine (mul_le_mul_right b _).trans ?_
      rw [← Nat.cast_mul, Nat.cast_le]
      exact (Nat.mul_le_mul_left _ (le_add_right le_self_add)).trans (computable_abs_le_lem c B G j
        (core_arithmetic_prop_lem_28 c B G (k, a)))
    obtain ⟨g', lt, Y, hY⟩ := restrict g k _ _ X p (c₀ _) hp
    refine le_trans ?_ (ih (core_arithmetic_prop_lem_28 c B G (k, a)).2 Y (by omega) (by omega))
    refine (mul_le_mul_right ((ncard_le_lem_108 X (c₀ (G + k)) (T := {y ∈ X.finrank_abs_zmod_ne_zero_lem | ∃ a,
      y = (p a : WittSubspaceStruct296 (Fin g))})
      fun y hy => ⟨fun σ => by
        rw [map_nsmul, hy σ], inside y hy⟩).trans (mul_le_mul_left hY _)) _).trans ?_
    rw [mul_comm Y.finrank_abs_zmod_ne_zero_lem.encard, ← mul_assoc, ← Nat.cast_mul]
    refine mul_le_mul_left (Nat.cast_le.2 (Nat.mul_le_mul_left _ (le_add_right (le_add_left ?_)))) _
    have := (mul_ne_zero (c₀ (G + k)) X.ne_zero).bot_lt
    gcongr

theorem ncard_abs_le_lem_16 {K : schemesCurvesDef_174} (A : SchemesCurvesStruct128 K) :
    {P : SchemesCurvesGaloisNs2 A (RingHom.id K) | IsOfFinAddOrder P}.encard ≤
    {P : SchemesCurvesStruct194 A | IsOfFinAddOrder P ∧ ∀ s : primeDef_36 K, s • P = P}.encard := by
  refine Set.encard_le_encard_of_injOn (f := SchemesCurvesGaloisNs2.schemesCurvesDef_528 A (algebraMap K ArtinGaloisStruct462) rfl)
    (fun P hP => ⟨AddMonoidHom.isOfFinAddOrder _ hP, fun s =>
      SchemesCurvesGaloisNs2.ext ?_⟩) fun P _ Q _ e => SchemesCurvesGaloisNs2.ext ?_
  · change schemesCurvesDef_142 (s.1 : ArtinGaloisStruct462 →+* ArtinGaloisStruct462) ≫ schemesCurvesDef_142 (algebraMap K ArtinGaloisStruct462) ≫ P.schemesCurvesDef =
      schemesCurvesDef_142 (algebraMap K ArtinGaloisStruct462) ≫ P.schemesCurvesDef
    rw [← Category.assoc, schemesCurvesDef_142, schemesCurvesDef_142, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
      schemes_curves_eq_lem_46]
  · have : Flat (schemesCurvesDef_142 (algebraMap K ArtinGaloisStruct462)) :=
      Flat.SpecMap_iff.2 (RingHom.flat_algebraMap_iff.2 inferInstance)
    have : Surjective (schemesCurvesDef_142 (algebraMap K ArtinGaloisStruct462)) := ⟨Function.surjective_to_subsingleton _⟩
    have := Flat.epi_of_flat_of_surjective (schemesCurvesDef_142 (algebraMap K ArtinGaloisStruct462))
    exact (cancel_epi (schemesCurvesDef_142 (algebraMap K ArtinGaloisStruct462))).1 (congrArg SchemesCurvesGaloisNs2.schemesCurvesDef e)

theorem computable_prop_of_ncard_lem (start : IsFinrankComputableNcardExistsPred) (induced : IsNcardExistsPred26) (zero : IsPrimeSuppAbsExistsPred)
    (restrict : IsNcardAbsExistsPred18) {r B : ℕ → ℕ} (dense : ∀ t, r t ≠ 0 ∧ Even (r t) ∧
      ∀ g k (X : PolynomialRingsNs1366 g k ⊤), g + k ≤ t → X.ArtinGaloisNs3030 (r t) → X.finrank_abs_zmod_ne_zero_lem.encard ≤ B t) :
    ∃ t : ℕ → ℕ → ℕ, (Computable r ∧ Computable B → Computable₂ t) ∧ ∀ g d,
      SchemesCurvesNs338 g d (t g d) := by
  obtain ⟨D, hD, start⟩ := start
  obtain ⟨H, hH, zero⟩ := zero
  obtain ⟨T, hT, bound⟩ : ∃ T : ℕ → ℕ, (Computable r ∧ Computable B → Computable T) ∧
      ∀ G g (X : PolynomialRingsNs1366 g 1 ⊤), g ≤ G → X.finrank_abs_zmod_ne_zero_lem.encard ≤ T G := by
    refine ⟨_, fun hc => computable_eq_lem_730 (c := fun t => (H (t + r t)).factorial)
      (LinearRecurrenceNatNs4.computable_eq_lem_1208 (hH.comp (LinearRecurrenceNatNs4.computable_eq_lem_1048 .id hc.1)))
        hc.2, fun G g X hg => ?_⟩
    refine le_trans (by
      simp) (ncard_le_lem_38 restrict (fun _ => Nat.factorial_ne_zero _) (fun t g k X ht => ?_)
      G (G + 1) 1 X hg (by omega))
    exact (em _).imp ((dense t).2.2 g k X ht) (zero g k _ _ _ X (by
      omega) (dense t).1 (dense t).2.1)
  refine ⟨fun g d => T (8 * g * D (g + d)), fun hc => (hT hc).comp
    (LinearRecurrenceNatNs4.computable_eq_lem_1212 (LinearRecurrenceNatNs4.computable_eq_lem_1212 (.const 8) .fst)
      (hD.comp (LinearRecurrenceNatNs4.computable_eq_lem_1048 .fst .snd))), fun g d K _ A hK hA => ?_⟩
  obtain ⟨Γ, X, i₀, i₁, hX⟩ := start (g + d) K A (add_le_add hA hK)
  obtain ⟨Y, hY⟩ := induced _ Γ X i₀
  have k := hX.trans (hY.trans (bound (8 * g * D (g + d)) _ Y (by gcongr)))
  exact ⟨(ncard_abs_le_lem_16 A).trans k, k⟩

end CoreArithmeticNs2522

end
