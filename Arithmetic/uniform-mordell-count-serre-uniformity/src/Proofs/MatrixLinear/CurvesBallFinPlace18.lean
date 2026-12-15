module
public import Proofs.CoreArithmetic.CurvesCombinatoricsGraphValues

@[expose] public section

noncomputable section
namespace Corollaries.Curves
open NumberField Module Polynomial Arithmetic2.V Arithmetic2.V.EffectiveForm AbcStatement

section Ball
variable {F : Type} [Field F]

private def finPlaceDef_18 (w : AbsoluteValue F ℝ) (hw : IsNonarchimedean w) : Subring F where
  carrier := {x | w x ≤ 1}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, map_mul] at *
    nlinarith [w.nonneg a, w.nonneg b]
  one_mem' := by simp
  add_mem' {a b} ha hb := (hw a b).trans (max_le ha hb)
  zero_mem' := by simp
  neg_mem' {a} ha := by simpa using ha

private theorem matrix_linear_eq_lem_2330 (w : AbsoluteValue F ℝ) (hw : IsNonarchimedean w) {L n : ℕ}
    (hL : w (L.factorial : F) = 1) (hn : n ≤ L) : w (n.factorial : F) = 1 := by
  obtain ⟨c, hc⟩ := Nat.factorial_dvd_factorial hn
  have h1 : w (n.factorial : F) ≤ 1 := IsNonarchimedean.apply_natCast_le_one (by simp) (by simp) hw
  have h2 : w (c : F) ≤ 1 := IsNonarchimedean.apply_natCast_le_one (by simp) (by simp) hw
  rw [hc, Nat.cast_mul, map_mul] at hL
  nlinarith [w.nonneg (n.factorial : F), w.nonneg (c : F)]

end Ball

section SchemesCurvesNs112
variable {A : Type} [CommRing A]

private theorem det_mem_of_matrix_lem_12 {n : Type} [Fintype n] [DecidableEq n] (S : Subring A)
    (M : Matrix n n A) (h : ∀ i j, M i j ∈ S) : M.det ∈ S := by
  rw [Matrix.det_apply']
  exact S.sum_mem fun σ _ => S.mul_mem (intCast_mem S _) (S.prod_mem fun i _ => h _ _)

private theorem matrix_linear_mem_of_matrix_lem_50 {n : Type} [Fintype n] [DecidableEq n] (S : Subring A)
    (M : Matrix n n A) (h : ∀ i j, M i j ∈ S) (i j : n) : M.adjugate i j ∈ S := by
  rw [Matrix.adjugate_apply]
  refine det_mem_of_matrix_lem_12 S _ fun a b => ?_
  rw [Matrix.updateRow_apply]
  split_ifs
  · rw [Pi.single_apply]
    split_ifs
    · exact S.one_mem
    · exact S.zero_mem
  · exact h _ _

private theorem matrix_linear_mem_lem_2746 {k : Type} [CommRing k] [Algebra k A] (δ : Derivation k A A)
    (s : Set A) (hs : ∀ a ∈ s, δ a ∈ Subring.closure s) :
    ∀ a ∈ Subring.closure s, δ a ∈ Subring.closure s := by
  intro a ha
  induction ha using Subring.closure_induction with
  | mem x hx => exact hs x hx
  | zero => simp
  | one => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | neg x _ hx => rw [map_neg]; exact neg_mem hx
  | mul x y hx' hy' hx hy =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (mul_mem hx' hy) (mul_mem hy' hx)

private def IsMvpolyPolyCoeffIffPred2 {σ : Type} (S : Subring A) : Subring (MvPolynomial σ A) :=
  (MvPolynomial.map S.subtype).range

private theorem coeff_iff_of_mvpoly_poly_lem_14 {σ : Type} (S : Subring A) (p : MvPolynomial σ A) :
    p ∈ IsMvpolyPolyCoeffIffPred2 S ↔ ∀ β, p.coeff β ∈ S := by
  classical
  unfold IsMvpolyPolyCoeffIffPred2
  rw [RingHom.mem_range, ← Set.mem_range, MvPolynomial.mem_range_map_iff_coeffs_subset]
  constructor
  · intro h β
    by_cases hβ : p.coeff β = 0
    · rw [hβ]; exact S.zero_mem
    · obtain ⟨c, hc⟩ := h (MvPolynomial.coeff_mem_coeffs β hβ)
      rw [← hc]; exact c.2
  · intro h c hc
    obtain ⟨β, -, rfl⟩ := MvPolynomial.mem_coeffs_iff.1 (Finset.mem_coe.1 hc)
    exact ⟨⟨_, h β⟩, rfl⟩

private theorem mvpoly_poly_mem_lem_220 {σ : Type} (S : Subring A) (β : σ →₀ ℕ) {c : A}
    (hc : c ∈ S) : MvPolynomial.monomial β c ∈ IsMvpolyPolyCoeffIffPred2 (σ := σ) S :=
  (coeff_iff_of_mvpoly_poly_lem_14 S _).2 fun γ => by
    classical
    rw [MvPolynomial.coeff_monomial]
    split_ifs
    · exact hc
    · exact S.zero_mem

end SchemesCurvesNs112

section Point
variable {F L : Type} [Field F] [Field L]

private theorem polynomial_rings_eq_zero_lem_318 (z : CoreArithmeticNs62 L F) : z.val 0 = 0 := by
  unfold CoreArithmeticNs62.val
  split_ifs with h
  · exact map_zero z.φ
  · exact absurd z.A.zero_mem h

private theorem mvpoly_poly_coeff_eq_lem_128 (z : CoreArithmeticNs62 L F) (a : z.A) : z.val (a : L) = z.φ a := by
  unfold CoreArithmeticNs62.val
  split_ifs with h
  · rfl
  · exact absurd a.2 h

private theorem coeff_eq_of_mvpoly_poly_lem_60 {σ : Type} (z : CoreArithmeticNs62 L F) (p : MvPolynomial σ L)
    (γ : σ →₀ ℕ) :
    (absZmodDef_42 z p).coeff γ = z.val (p.coeff γ) := by
  classical
  rw [absZmodDef_42, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [MvPolynomial.notMem_support_iff.1 h, polynomial_rings_eq_zero_lem_318]

private theorem val_eq_lem_310 (z : CoreArithmeticNs62 L F) {a b : L} (ha : a ∈ z.A) (hb : b ∈ z.A) :
    z.val (a - b) = z.val a - z.val b := by
  have := mvpoly_poly_coeff_eq_lem_128 z (⟨a, ha⟩ - ⟨b, hb⟩)
  rw [map_sub, ← mvpoly_poly_coeff_eq_lem_128 z ⟨a, ha⟩, ← mvpoly_poly_coeff_eq_lem_128 z ⟨b, hb⟩] at this
  exact this

private theorem matrix_linear_eq_lem_7742 (z : CoreArithmeticNs62 L F) (n : ℕ) : z.val (n : L) = n := by
  have := mvpoly_poly_coeff_eq_lem_128 z (n : z.A)
  rw [map_natCast] at this
  simpa using this

private theorem matrix_linear_mem_lem_2398 (z : CoreArithmeticNs62 L F) (hinv : ∀ a ∈ z.A, z.val a ≠ 0 → a⁻¹ ∈ z.A) {a : L}
    (ha : a ∈ z.A) (h0 : z.val a ≠ 0) : a⁻¹ ∈ z.A ∧ z.val a⁻¹ = (z.val a)⁻¹ := by
  have hi := hinv a ha h0
  refine ⟨hi, ?_⟩
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact h0 (polynomial_rings_eq_zero_lem_318 z)
  have hm : z.φ (⟨a⁻¹, hi⟩ * ⟨a, ha⟩) = 1 := by
    rw [← map_one z.φ]
    congr 1
    exact Subtype.ext (inv_mul_cancel₀ ha0)
  rw [map_mul, ← mvpoly_poly_coeff_eq_lem_128 z ⟨a⁻¹, hi⟩, ← mvpoly_poly_coeff_eq_lem_128 z ⟨a, ha⟩] at hm
  exact eq_inv_of_mul_eq_one_left hm

private theorem det_mem_of_matrix_lem_14 {n : Type} [Fintype n] [DecidableEq n] (z : CoreArithmeticNs62 L F)
    (M : Matrix n n L) (hM : ∀ i j, M i j ∈ z.A) :
    M.det ∈ z.A ∧ z.val M.det = (M.map z.val).det := by
  let M₀ : Matrix n n z.A := Matrix.of fun i j => ⟨M i j, hM i j⟩
  have h_step_hyp_8892 : M = M₀.map z.A.subtype := by ext i j; rfl
  have hd : M.det = z.A.subtype M₀.det := by
    rw [h_step_hyp_8892, RingHom.map_det]; rfl
  refine ⟨hd ▸ (M₀.det).2, ?_⟩
  rw [hd]
  change z.val ((M₀.det : z.A) : L) = _
  rw [mvpoly_poly_coeff_eq_lem_128, RingHom.map_det]
  congr 1
  ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply]
  exact (mvpoly_poly_coeff_eq_lem_128 z (M₀ i j)).symm

private def matrixLinearDef_274 (z : CoreArithmeticNs62 L F) (w : AbsoluteValue F ℝ) (hw : IsNonarchimedean w) :
    Subring L :=
  ((finPlaceDef_18 w hw).comap z.φ).map z.A.subtype

private theorem matrix_linear_mem_lem_496 (z : CoreArithmeticNs62 L F) {w : AbsoluteValue F ℝ} (hw : IsNonarchimedean w)
    {a : L} (ha : a ∈ z.A) (h : w (z.val a) ≤ 1) : a ∈ matrixLinearDef_274 z w hw :=
  ⟨⟨a, ha⟩, by
    change w (z.φ ⟨a, ha⟩) ≤ 1
    rw [← mvpoly_poly_coeff_eq_lem_128]; exact h, rfl⟩

private theorem matrix_linear_le_lem_608 (z : CoreArithmeticNs62 L F) {w : AbsoluteValue F ℝ}
    (hw : IsNonarchimedean w) {a : L} (ha : a ∈ matrixLinearDef_274 z w hw) : w (z.val a) ≤ 1 := by
  obtain ⟨b, hb, rfl⟩ := ha
  change w (z.val (b : L)) ≤ 1
  rw [mvpoly_poly_coeff_eq_lem_128]
  exact hb

end Point

section Flow
variable {F K : Type} [Field F] [Field K] [Algebra F K] {𝓑 : CombinatoricsGraphNs10 F K}

private def IsAbsExistsPred322 (P : MatrixLinearDefsNs2 𝓑.D (𝓑.WittSubspaceNs16 ⊕ Empty)) : Set P.L :=
  {a | ∃ j b, ∃ k : ℕ, a = P.x (.inl j) (𝓑.D^[k] (𝓑.s b))} ∪ {a | ∃ j, a = P.x (.inl j) 𝓑.t}

private def IsMatrixDetCardExistsPred2 (P : MatrixLinearDefsNs2 𝓑.D (𝓑.WittSubspaceNs16 ⊕ Empty)) (L : ℕ) : Set P.L :=
  IsAbsExistsPred322 P ∪ {a | ∃ j, ∃ e ≤ Fintype.card 𝓑.WittSubspaceNs16, a = ((e : P.L) - P.x (.inl j) 𝓑.t)⁻¹} ∪
    {((Matrix.of fun j b => suppCoeffDef P (.inl j) b).det)⁻¹} ∪
      {a | ∃ n ≤ L, a = ((n.factorial : ℕ) : P.L)⁻¹}

private theorem matrix_linear_eq_lem_5426 (P : MatrixLinearDefsNs2 𝓑.D (𝓑.WittSubspaceNs16 ⊕ Empty)) (i j : 𝓑.WittSubspaceNs16) (f : K) :
    P.pd (.inl i) (P.x (.inl j) f) = if i = j then P.x (.inl i) (𝓑.D f) else 0 := by
  rw [P.prop_fld_2364]
  simp only [Sum.inl.injEq]

private theorem matrix_linear_mem_lem_234 (P : MatrixLinearDefsNs2 𝓑.D (𝓑.WittSubspaceNs16 ⊕ Empty)) (i : 𝓑.WittSubspaceNs16) :
    ∀ a ∈ Subring.closure (IsAbsExistsPred322 P), P.pd (.inl i) a ∈ Subring.closure (IsAbsExistsPred322 P) := by
  refine matrix_linear_mem_lem_2746 _ _ fun a ha => ?_
  rcases ha with ⟨j, b, k, rfl⟩ | ⟨j, rfl⟩
  · rw [matrix_linear_eq_lem_5426]
    split_ifs
    · rw [← Function.iterate_succ_apply' 𝓑.D]
      exact Subring.subset_closure (Or.inl ⟨i, b, k + 1, rfl⟩)
    · exact zero_mem _
  · rw [matrix_linear_eq_lem_5426]
    split_ifs
    · rw [𝓑.prop_fld_716, map_one]
      exact one_mem _
    · exact zero_mem _

private theorem matrix_det_mem_lem_22 (P : MatrixLinearDefsNs2 𝓑.D (𝓑.WittSubspaceNs16 ⊕ Empty)) :
    (Matrix.of fun j b => suppCoeffDef P (.inl j) b).det ∈ Subring.closure (IsAbsExistsPred322 P) :=
  det_mem_of_matrix_lem_12 _ _ fun j b => Subring.subset_closure (Or.inl ⟨j, b, 0, rfl⟩)

private theorem matrix_linear_mem_lem_1338 (P : MatrixLinearDefsNs2 𝓑.D (𝓑.WittSubspaceNs16 ⊕ Empty)) (L : ℕ) (i : 𝓑.WittSubspaceNs16) :
    ∀ a ∈ Subring.closure (IsMatrixDetCardExistsPred2 P L),
      P.pd (.inl i) a ∈ Subring.closure (IsMatrixDetCardExistsPred2 P L) := by
  have hsub : Subring.closure (IsAbsExistsPred322 P) ≤ Subring.closure (IsMatrixDetCardExistsPred2 P L) :=
    Subring.closure_mono fun a ha => Or.inl (Or.inl (Or.inl ha))
  refine matrix_linear_mem_lem_2746 _ _ fun a ha => ?_
  rcases ha with ((ha | ⟨j, e, he, rfl⟩) | rfl) | ⟨n, -, rfl⟩
  · exact hsub (matrix_linear_mem_lem_234 P i a (Subring.subset_closure ha))
  · have hu : ((e : P.L) - P.x (.inl j) 𝓑.t)⁻¹ ∈ Subring.closure (IsMatrixDetCardExistsPred2 P L) :=
      Subring.subset_closure (Or.inl (Or.inl (Or.inr ⟨j, e, he, rfl⟩)))
    have hx : P.pd (.inl i) (P.x (.inl j) 𝓑.t) ∈ Subring.closure (IsMatrixDetCardExistsPred2 P L) :=
      hsub (matrix_linear_mem_lem_234 P i _ (Subring.subset_closure (Or.inr ⟨j, rfl⟩)))
    rw [Derivation.leibniz_inv, map_sub, Derivation.map_natCast, zero_sub, smul_eq_mul]
    exact mul_mem (neg_mem (pow_mem hu 2)) (neg_mem hx)
  · have hu : ((Matrix.of fun j b => suppCoeffDef P (.inl j) b).det)⁻¹ ∈ Subring.closure (IsMatrixDetCardExistsPred2 P L) :=
      Subring.subset_closure (Or.inl (Or.inr rfl))
    rw [Derivation.leibniz_inv, smul_eq_mul]
    exact mul_mem (neg_mem (pow_mem hu 2)) (hsub (matrix_linear_mem_lem_234 P i _ (matrix_det_mem_lem_22 P)))
  · rw [Derivation.leibniz_inv, Derivation.map_natCast, smul_zero]
    exact zero_mem _

end Flow

section Main
variable {F K : Type} [Field F] [Field K] [Algebra F K] {𝓑 : CombinatoricsGraphNs10 F K}

private theorem matrix_linear_mem_lem_1344 (P : MatrixLinearDefsNs2 𝓑.D (𝓑.WittSubspaceNs16 ⊕ Empty)) (L : ℕ) (a : 𝓑.WittSubspaceNs16) {r : P.L}
    (hr : r ∈ Subring.closure (IsMatrixDetCardExistsPred2 P L)) : cont_has_deriv_mem_of_compact_lem P a r ∈ Subring.closure (IsMatrixDetCardExistsPred2 P L) := by
  have hsub : Subring.closure (IsAbsExistsPred322 P) ≤ Subring.closure (IsMatrixDetCardExistsPred2 P L) :=
    Subring.closure_mono fun a ha => Or.inl (Or.inl (Or.inl ha))
  unfold cont_has_deriv_mem_of_compact_lem
  have happ : ∀ (s : Finset 𝓑.WittSubspaceNs16) (f : 𝓑.WittSubspaceNs16 → Derivation F P.L P.L),
      (∑ j ∈ s, f j) r = ∑ j ∈ s, f j r := fun s f => by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert x s hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, Derivation.add_apply, ih]
  rw [happ]
  refine Subring.sum_mem _ fun j _ => ?_
  rw [Derivation.smul_apply, smul_eq_mul, Matrix.inv_def, Matrix.smul_apply, smul_eq_mul,
    Ring.inverse_eq_inv']
  refine mul_mem (mul_mem (Subring.subset_closure (Or.inl (Or.inr rfl))) (hsub ?_))
    (matrix_linear_mem_lem_1338 P L j r hr)
  have core_arithmetic_eq_lem_15176 : ∀ j b, (Matrix.of fun j b => suppCoeffDef P (.inl j) b) j b ∈ Subring.closure (IsAbsExistsPred322 P) :=
    fun j b => Subring.subset_closure (show P.x (.inl j) (𝓑.D^[0] (𝓑.s b)) ∈ IsAbsExistsPred322 P from
      Or.inl ⟨j, b, 0, rfl⟩)
  exact matrix_linear_mem_of_matrix_lem_50 _ _ core_arithmetic_eq_lem_15176 _ _

private theorem matrix_linear_mem_of_mvpoly_poly_lem_192 (P : MatrixLinearDefsNs2 𝓑.D (𝓑.WittSubspaceNs16 ⊕ Empty)) (L : ℕ)
    {p : MvPolynomial 𝓑.WittSubspaceNs16 P.L} (hp : p ∈ IsMvpolyPolyCoeffIffPred2 (Subring.closure (IsMatrixDetCardExistsPred2 P L))) :
    mvpolyPolySuppDef_22 P p ∈ IsMvpolyPolyCoeffIffPred2 (Subring.closure (IsMatrixDetCardExistsPred2 P L)) := by
  unfold mvpolyPolySuppDef_22
  refine Subring.sum_mem _ fun a _ => mul_mem ?_ (Subring.sum_mem _ fun β _ => ?_)
  · exact mvpoly_poly_mem_lem_220 _ _ (one_mem _)
  · exact mvpoly_poly_mem_lem_220 _ _ (matrix_linear_mem_lem_1344 P L a ((coeff_iff_of_mvpoly_poly_lem_14 _ _).1 hp β))

private theorem witt_subspace_mem_of_supp_lem (P : MatrixLinearDefsNs2 𝓑.D (𝓑.WittSubspaceNs16 ⊕ Empty)) (L : ℕ) {f : P.L}
    (hf : f ∈ Subring.closure (IsMatrixDetCardExistsPred2 P L)) {m : ℕ} (hm : m ≤ L) :
    absDef_358 P f m ∈ IsMvpolyPolyCoeffIffPred2 (Subring.closure (IsMatrixDetCardExistsPred2 P L)) := by
  unfold absDef_358
  rw [MvPolynomial.smul_eq_C_mul]
  refine mul_mem ?_ ?_
  · rw [MvPolynomial.C_apply]
    exact mvpoly_poly_mem_lem_220 _ _ (Subring.subset_closure (Or.inr ⟨m, hm, rfl⟩))
  · induction m with
    | zero =>
      rw [Function.iterate_zero_apply, MvPolynomial.C_apply]
      exact mvpoly_poly_mem_lem_220 _ _ hf
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact matrix_linear_mem_of_mvpoly_poly_lem_192 P L (ih (by omega))

private theorem matrix_linear_mem_lem_842 (P : MatrixLinearDefsNs2 𝓑.D (𝓑.WittSubspaceNs16 ⊕ Empty)) (L : ℕ) (e : ℕ) :
    deriv_eq_lem_12 P e / deriv_eq_lem_12 P 0 ∈ Subring.closure (IsMatrixDetCardExistsPred2 P L) := by
  have hx : ∀ j, P.x (.inl j) 𝓑.t ∈ Subring.closure (IsMatrixDetCardExistsPred2 P L) := fun j =>
    Subring.subset_closure (Or.inl (Or.inl (Or.inl (Or.inr ⟨j, rfl⟩))))
  unfold deriv_eq_lem_12
  rw [div_eq_mul_inv, ← Finset.prod_inv_distrib]
  refine mul_mem (Subring.prod_mem _ fun j _ => sub_mem (natCast_mem _ _) (hx j))
    (Subring.prod_mem _ fun j _ => Subring.subset_closure ?_)
  exact Or.inl (Or.inl (Or.inr ⟨j, 0, Nat.zero_le _, rfl⟩))

private theorem coeff_mem_lem_90 (P : MatrixLinearDefsNs2 𝓑.D (𝓑.WittSubspaceNs16 ⊕ Empty)) (L e : ℕ) {D : ℕ}
    (hD : 4 * D ≤ L) (β : 𝓑.WittSubspaceNs16 →₀ ℕ) :
    (mvpolyPolyDef_744 P e D).coeff β ∈ Subring.closure (IsMatrixDetCardExistsPred2 P L) := by
  refine (coeff_iff_of_mvpoly_poly_lem_14 _ _).1 ?_ β
  unfold mvpolyPolyDef_744 matrixDetDef_28
  refine det_mem_of_matrix_lem_12 _ _ fun i j => ?_
  simp only [Matrix.of_apply]
  exact witt_subspace_mem_of_supp_lem P L (matrix_linear_mem_lem_842 P L e) (by have := i.isLt; have := j.isLt; omega)

end Main

private theorem matrix_linear_mem_lem_1374 {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]
    {𝓑 : CombinatoricsGraphNs10 F K} {y : K} {H : ℝ} {O : points_2 F K} (hO : WittSubspaceSystemNs 𝓑 y H O) (b : 𝓑.WittSubspaceNs16)
    (k : ℕ) : 𝓑.D^[k] (𝓑.s b) ∈ O.1 := by
  induction k with
  | zero =>
    have ht := (hO.2.2 𝓑.t (Or.inl rfl)).1
    have hd := (hO.2.2 (𝓑.dual b.1) (Or.inr (Or.inr (Or.inr ⟨b.1, rfl⟩)))).1
    rw [Function.iterate_zero_apply]
    exact mul_mem (pow_mem ht _) hd
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact hO.1 _ ih

theorem matrix_linear_mem_lem_590 : CardStruct144 := by
  intro F K _ _ _ _ 𝓑 y H q P z w L hPl hN hE hw hL diff_deriv_eq_lem_12 hvt hinv diff_det_eq_of_matrix_lem_6 e he D β hD
  have hmem : ∀ j f, f ∈ (q j).1 →
      P.x (.inl j) f ∈ z.A ∧ z.val (P.x (.inl j) f) = value_2 (q j) f :=
    fun j f hf => hE.mem (.inl j) f hf
  have htm : ∀ j, 𝓑.t ∈ (q j).1 := fun j => ((hPl j).2.2 𝓑.t (Or.inl rfl)).1
  have polynomial_rings_eq_of_mvpoly_poly_lem_560 : ∀ j b, 𝓑.s b ∈ (q j).1 := fun j b => matrix_linear_mem_lem_1374 (hPl j) b 0
  have hgen : IsMatrixDetCardExistsPred2 P L ⊆ matrixLinearDef_274 z w hw := by
    rintro a ((((⟨j, b, k, rfl⟩ | ⟨j, rfl⟩) | ⟨j, c, hc, rfl⟩) | rfl) | ⟨n, hn, rfl⟩)
    · obtain ⟨h1, h2⟩ := hmem j _ (matrix_linear_mem_lem_1374 (hPl j) b k)
      exact matrix_linear_mem_lem_496 z hw h1 (h2 ▸ diff_deriv_eq_lem_12 j b k)
    · obtain ⟨h1, h2⟩ := hmem j _ (htm j)
      exact matrix_linear_mem_lem_496 z hw h1 (h2 ▸ hvt j)
    · obtain ⟨h1, h2⟩ := hmem j _ (htm j)
      have hs : (c : P.L) - P.x (.inl j) 𝓑.t ∈ z.A := sub_mem (natCast_mem _ _) h1
      have core_arithmetic_eq_lem_15176 : z.val ((c : P.L) - P.x (.inl j) 𝓑.t) = (c : F) - value_2 (q j) 𝓑.t := by
        rw [val_eq_lem_310 z (natCast_mem _ _) h1, matrix_linear_eq_lem_7742, h2]
      have h0 : z.val ((c : P.L) - P.x (.inl j) 𝓑.t) ≠ 0 := by
        rw [core_arithmetic_eq_lem_15176]
        exact sub_ne_zero.2 (hN.2.1 j c hc).symm
      obtain ⟨h3, h4⟩ := matrix_linear_mem_lem_2398 z hE.inv hs h0
      exact matrix_linear_mem_lem_496 z hw h3 (by rw [h4, core_arithmetic_eq_lem_15176]; exact hinv j c hc)
    · have h_step_hyp_1538 : ∀ j b, (Matrix.of fun j b => suppCoeffDef P (.inl j) b) j b ∈ z.A :=
        fun j b => (hmem j _ (polynomial_rings_eq_of_mvpoly_poly_lem_560 j b)).1
      obtain ⟨core_arithmetic_eq_lem_3242, has_deriv_eq_lem_62⟩ := det_mem_of_matrix_lem_14 z _ h_step_hyp_1538
      have mvpoly_poly_coeff_eq_lem_106 : (Matrix.of fun j b => suppCoeffDef P (.inl j) b).map z.val =
          Matrix.of fun j b => value_2 (q j) (𝓑.s b) := by
        ext j b
        simp only [Matrix.map_apply, Matrix.of_apply, suppCoeffDef]
        exact (hmem j _ (polynomial_rings_eq_of_mvpoly_poly_lem_560 j b)).2
      rw [mvpoly_poly_coeff_eq_lem_106] at has_deriv_eq_lem_62
      have h0 : z.val (Matrix.of fun j b => suppCoeffDef P (.inl j) b).det ≠ 0 := by
        rw [has_deriv_eq_lem_62]; exact hN.2.2
      obtain ⟨h3, h4⟩ := matrix_linear_mem_lem_2398 z hE.inv core_arithmetic_eq_lem_3242 h0
      exact matrix_linear_mem_lem_496 z hw h3 (by rw [h4, has_deriv_eq_lem_62]; exact diff_det_eq_of_matrix_lem_6)
    · have h1 : ((n.factorial : ℕ) : P.L) ∈ z.A := natCast_mem _ _
      have h0 : z.val ((n.factorial : ℕ) : P.L) ≠ 0 := by
        rw [matrix_linear_eq_lem_7742]
        exact Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n)
      obtain ⟨h3, h4⟩ := matrix_linear_mem_lem_2398 z hE.inv h1 h0
      refine matrix_linear_mem_lem_496 z hw h3 ?_
      rw [h4, matrix_linear_eq_lem_7742, map_inv₀, matrix_linear_eq_lem_2330 w hw hL hn, inv_one]
  rw [coeff_eq_of_mvpoly_poly_lem_60]
  exact matrix_linear_le_lem_608 z hw
    ((Subring.closure_le.2 hgen) (coeff_mem_lem_90 P L e hD β))

end Corollaries.Curves
