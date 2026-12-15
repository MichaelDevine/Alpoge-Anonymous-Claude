import Mathlib
import Proofs.CoreArithmetic.MatrixLinearNs2344DerivLt4

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace MatrixLinearNs610.K.MatrixLinearNs2344

open Metric Set Module CoreArithmeticNs1292 CombinatoricsGraphNs926 MatrixLinearNs2240 CoreArithmeticNs2598 MatrixLinearNs2726

theorem card_abs_exists_lem_2 {X I : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {C : CoreArithmeticNs812 X} {b : ℕ → ℕ} (hC : Smooth2 C) (h : IsFinrankLePred52 C b) (g : I → X → ℝ) (hg : ∀ i, MatrixLinearNs2040 C 2 (g i))
    (h0 : ∀ i, ∀ x ∈ C.U, g i x ≠ 0) (T : Finset I) :
    Smooth2 ⟨C.U, C.G ∪ {f | ∃ i ∈ T, f = fun x => (g i x)⁻¹}⟩ ∧
      IsFinrankLePred52 ⟨C.U, C.G ∪ {f | ∃ i ∈ T, f = fun x => (g i x)⁻¹}⟩ (fun M => b (M + 5 * T.card)) := by
  classical
  have hS : ∀ T : Finset I, Smooth2 ⟨C.U, C.G ∪ {f | ∃ i ∈ T, f = fun x => (g i x)⁻¹}⟩ := fun T =>
    ⟨hC.1, by
      rintro f (hf | ⟨i, -, rfl⟩)
      · exact hC.2 f hf
      · exact (matrix_linear_prop_lem_970 hC (hg i)).inv (h0 i)⟩
  refine ⟨hS T, ?_⟩
  induction T using Finset.induction_on with
  | empty => exact combinatorics_graph_eq_lem_1938 (C := C) rfl (by rintro f (hf | ⟨i, hi, -⟩); exacts [hf, by simp at hi]) h
  | insert a T ha ih =>
    have := combinatorics_graph_eq_lem_118 (hS T) (core_arithmetic_prop_lem_2896 (C := C) (C' := ⟨C.U, C.G ∪ {f | ∃ i ∈ T, f = fun x => (g i x)⁻¹}⟩)
      (fun _ hx => hx) (fun _ hf => Or.inl hf) (hg a)) ih
    refine core_arithmetic_eq_lem_11472 (b := fun M => b (M + 2 + 3 + 5 * T.card))
      (fun M => le_of_eq (by rw [Finset.card_insert_of_notMem ha]; congr 1; ring)) (combinatorics_graph_eq_lem_1938 ?_ ?_ this)
    · ext x
      exact ⟨fun hx => ⟨hx, h0 a x hx⟩, fun hx => hx.1⟩
    · rintro f (hf | ⟨i, hi, rfl⟩)
      · exact Or.inr (Or.inl hf)
      · rcases Finset.mem_insert.1 hi with rfl | hi
        · exact Or.inl rfl
        · exact Or.inr (Or.inr ⟨i, hi, rfl⟩)

variable {ι : Type}

def absDef_460 (L : List (CoreArithmeticNs2252 ι)) : CoreArithmeticNs812 (ι → ℝ) := ⟨univ, range (fun (i : ι) (x : ι → ℝ) => x i) ∪ {f | f ∈ L}⟩

theorem submodule_le_lem_240 (L : List (CoreArithmeticNs2252 ι)) : (1 : CoreArithmeticNs2252 ι) ∈ W L := Submodule.subset_span (Or.inl (Or.inl rfl))

theorem submodule_abs_mem_lem_28 (L : List (CoreArithmeticNs2252 ι)) {d e : ℕ} (h : d ≤ e) {f : CoreArithmeticNs2252 ι} (hf : f ∈ W L ^ d) : f ∈ W L ^ e := by
  induction e, h using Nat.le_induction with
  | base => exact hf
  | succ e _ ih => rw [pow_succ, ← mul_one f]; exact Submodule.mul_mem_mul ih (submodule_le_lem_240 L)

theorem submodule_abs_mem_lem_2 {L : List (CoreArithmeticNs2252 ι)} {d : ℕ} {f : CoreArithmeticNs2252 ι} (h : MatrixLinearNs2040 (absDef_460 L) d f) : f ∈ W L ^ d := by
  induction h with
  | const c => rw [pow_zero]; exact Submodule.mem_one.2 ⟨c, rfl⟩
  | gen hg =>
    rw [pow_one]
    exact Submodule.subset_span (hg.elim (fun h => Or.inl (Or.inr h)) Or.inr)
  | add _ _ h1 h2 => exact Submodule.add_mem _ h1 h2
  | mul _ _ h1 h2 => rw [pow_add]; exact Submodule.mul_mem_mul h1 h2
  | mono hle _ h1 => exact submodule_abs_mem_lem_28 L hle h1
  | congr he _ h1 => rwa [funext fun x => he x (mem_univ x)]

theorem matrix_linear_mem_lem_756 {L : List (CoreArithmeticNs2252 ι)} (d : ℕ) : ∀ f ∈ W L ^ d, MatrixLinearNs2040 (absDef_460 L) d f := by
  have h1 : ∀ f ∈ W L, MatrixLinearNs2040 (absDef_460 L) 1 f := by
    intro f hf
    induction hf using Submodule.span_induction with
    | mem f hf =>
      rcases hf with (rfl | hf) | hf
      exacts [.mono (by omega) (.const 1), .gen (Or.inl hf), .gen (Or.inr hf)]
    | zero => exact .mono (by omega) (.const 0)
    | add _ _ _ _ a b => exact .add a b
    | smul c _ _ a => exact matrix_linear_eq_lem_13268 a c
  induction d with
  | zero =>
    intro f hf
    rw [pow_zero] at hf
    obtain ⟨c, rfl⟩ := Submodule.mem_one.1 hf
    exact .const c
  | succ d ih =>
    intro f hf
    rw [pow_succ] at hf
    exact Submodule.mul_induction_on hf (fun m hm n hn => .mul (ih m hm) (h1 n hn)) fun _ _ a b => .add a b

theorem matrix_linear_mem_lem_2244 {ν : Type} (e₁ e₂ : ν → ι) (x : ι → ℝ) (n : ν) : mvpolyPolyDef_626 e₁ e₂ x n ∈ PolynomialRingsNs360.MatrixLinearNs4 :=
  lt_trans (by norm_num) (abs_lt_lem_52 _ _).2

def IsMatrixLinearIffPred94 {ν : Type} (e₁ e₂ : ν → ι) (L : List (CoreArithmeticNs2252 ι)) : Prop :=
  ∀ φ, φ ∈ L ↔ ∃ n, ∃ h ∈ MatrixLinearNs1452, φ = fun x => h (mvpolyPolyDef_626 e₁ e₂ x n)

theorem matrix_linear_eq_lem_3708 {ν : Type} {e₁ e₂ : ν → ι} {L : List (CoreArithmeticNs2252 ι)} (hL : IsMatrixLinearIffPred94 e₁ e₂ L) (n : ν) {d : ℕ} {f : ℂ → ℝ}
    (h : MatrixLinearNs2040 MatrixLinearNs96 d f) : MatrixLinearNs2040 (absDef_460 L) d (fun x => f (mvpolyPolyDef_626 e₁ e₂ x n)) :=
  combinatorics_graph_eq_lem_1116 (C := MatrixLinearNs96) (D := absDef_460 L) (fun x => mvpolyPolyDef_626 e₁ e₂ x n) (fun x _ => matrix_linear_mem_lem_2244 e₁ e₂ x n)
    (fun g hg => Or.inr ((hL _).2 ⟨n, g, hg, rfl⟩)) h

variable [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem matrix_linear_eq_lem_7548 {ν : Type} (e₁ e₂ : ν → ι) (n : ν) (k : ℕ) : ContDiff ℝ k (fun x => mvpolyPolyDef_626 e₁ e₂ x n) :=
  (core_arithmetic_eq_lem_14024 k).comp (f := fun x : ι → ℝ => (x (e₁ n), x (e₂ n))) (by fun_prop)

omit [DecidableEq ι] in
theorem matrix_linear_le_lem_2338 (ideal_zmod_eventually_lem : ConvexMeasureNs1902) {ν : Type} {e₁ e₂ : ν → ι} {L : List (CoreArithmeticNs2252 ι)} (hL : IsMatrixLinearIffPred94 e₁ e₂ L) {φ : CoreArithmeticNs2252 ι}
    (hφ : φ ∈ L) (k : ℕ) : ContDiff ℝ k φ := by
  obtain ⟨n, h, hh, rfl⟩ := (hL φ).1 hφ
  exact (core_arithmetic_eq_lem_7078 ideal_zmod_eventually_lem hh k).comp_contDiff (matrix_linear_eq_lem_7548 e₁ e₂ n k) fun x => matrix_linear_mem_lem_2244 e₁ e₂ x n

theorem core_arithmetic_eq_lem_22208 (ideal_zmod_eventually_lem : ConvexMeasureNs1902) {ν : Type} {e₁ e₂ : ν → ι} {L : List (CoreArithmeticNs2252 ι)} (hL : IsMatrixLinearIffPred94 e₁ e₂ L) {S : ℕ}
    (hS : 16 ≤ S) : IsMatrixLinearMemPred44 S L := by
  intro φ hφ
  refine ⟨matrix_linear_le_lem_2338 ideal_zmod_eventually_lem hL hφ, fun j => ?_⟩
  obtain ⟨n, h, hh, rfl⟩ := (hL φ).1 hφ
  have witt_subspace_eq_lem_336 : MatrixLinearNs2040 MatrixLinearNs96 2 (fun z => 1 + (-1) * (z.re * z.re)) :=
    core_arithmetic_eq_lem_8774 (.mono (by omega) (.const 1)) (.mul pre pre) _
  refine submodule_abs_mem_lem_28 L (d := 8) (by omega) (submodule_abs_mem_lem_2 (.congr (fun x _ => ?_) (matrix_linear_eq_lem_3708 hL n (.add
    (matrix_linear_eq_lem_13268 (.mul (.mul (.mul witt_subspace_eq_lem_336 witt_subspace_eq_lem_336) core_arithmetic_eq_lem_24310) (deriv_eq_lem_700 ideal_zmod_eventually_lem hh 1)) ((Pi.single j 1 : ι → ℝ) (e₁ n)))
    (matrix_linear_eq_lem_13268 (.mono (by omega) (.mul (.mul (.mul core_arithmetic_eq_lem_16666 core_arithmetic_eq_lem_16666) deriv_mem_lem_36) (deriv_eq_lem_700 ideal_zmod_eventually_lem hh Complex.I)))
      ((Pi.single j 1 : ι → ℝ) (e₂ n)))))))
  have d1 := Complex.ofRealCLM.hasFDerivAt.comp x ((has_deriv_lt_lem_4 (x (e₁ n))).2.2.comp_hasFDerivAt x
    (hasFDerivAt_apply (𝕜 := ℝ) (e₁ n) x))
  have d2 := Complex.ofRealCLM.hasFDerivAt.comp x ((has_deriv_lt_lem (x (e₂ n))).2.2.comp_hasFDerivAt x
    (hasFDerivAt_apply (𝕜 := ℝ) (e₂ n) x))
  have d3 : HasFDerivAt (fun x => mvpolyPolyDef_626 e₁ e₂ x n) _ x := d1.add ((d2.const_add (3 / 4)).mul_const Complex.I)
  have core_arithmetic_le_lem_3474 := ((((core_arithmetic_eq_lem_7078 ideal_zmod_eventually_lem hh 1).differentiableOn (by simp)).differentiableAt
    (complex_analytic_eq_lem_792.mem_nhds (matrix_linear_mem_lem_2244 e₁ e₂ x n))).hasFDerivAt.comp x d3).fderiv
  show fderiv ℝ (h ∘ fun x => mvpolyPolyDef_626 e₁ e₂ x n) x _ = _
  rw [core_arithmetic_le_lem_3474]
  have lin : ∀ (l : ℂ →L[ℝ] ℝ) (a b : ℝ), l ((a : ℂ) + Complex.I * b) = a * l 1 + b * l Complex.I := by
    intro l a b
    rw [show (a : ℂ) + Complex.I * b = a • (1 : ℂ) + b • Complex.I by simp [mul_comm], map_add,
      map_smul, map_smul]; rfl
  refine (lin _ (_ * (Pi.single j 1 : ι → ℝ) (e₁ n)) (_ * (Pi.single j 1 : ι → ℝ) (e₂ n))).trans ?_
  have r1 : (mvpolyPolyDef_626 e₁ e₂ x n).re = sqrtDef_2 (x (e₁ n)) := core_arithmetic_eq_lem_1948 _ _
  have r2 : (mvpolyPolyDef_626 e₁ e₂ x n).im - 3 / 4 = sqrtDef_16 (x (e₂ n)) := by rw [mvpolyPolyDef_626, abs_lt_lem_518]; ring
  simp only [log_height_finrank_eq_lem, artinGaloisDef_18, r1, r2]
  ring

theorem inj_card_abs_le_lem (k x : ℕ) : MatrixLinearNs2726.absDef_436 k x = MatrixLinearNs610.absDef_436 k x := by
  induction k with
  | zero => rfl
  | succ k ih => rw [MatrixLinearNs610.artin_galois_eq_lem_8892, ← ih]; rfl

theorem card_le_of_mvpoly_poly_lem_20 (ideal_zmod_eventually_lem : ConvexMeasureNs1902) (matrix_eq_zero_lem_168 : IsCoreArithmeticEqPred2262) {ν : Type} [Fintype ν] {e₁ e₂ : ν → ι} {L : List (CoreArithmeticNs2252 ι)}
    (he : Function.Injective (Sum.elim e₁ e₂)) (hL : IsMatrixLinearIffPred94 e₁ e₂ L) {S : ℕ} (hS : 16 ≤ S)
    (hι : Fintype.card ι ≤ S) : MatrixLinearNs2450 (absDef_460 L) S (MatrixLinearNs610.absDef_436 8 S) := by
  classical
  obtain ⟨N, ⟨e⟩⟩ := Finite.exists_equiv_fin ν
  let κ := {i // ¬ i ∈ range (Sum.elim e₁ e₂)}
  have hc : Fintype.card ι = N * 2 + Fintype.card κ := by
    have a1 := Fintype.card_subtype_compl (fun i => i ∈ range (Sum.elim e₁ e₂))
    have a2 := Set.card_range_of_injective he
    have a3 := Fintype.card_subtype_le (fun i => i ∈ range (Sum.elim e₁ e₂))
    rw [Fintype.card_sum, Fintype.card_congr e, Fintype.card_fin] at a2
    have polynomial_rings_le_lem_1128 : Fintype.card {i // i ∈ range (Sum.elim e₁ e₂)} = N + N := by convert a2
    have polynomial_rings_le_lem_1056 : Fintype.card κ = Fintype.card ι - (N + N) := by rw [← polynomial_rings_le_lem_1128]; convert a1
    omega
  have hfr : finrank ℝ (Fin N → ℂ) = N * 2 := by rw [Module.finrank_pi_fintype]; simp
  have hgen : ∀ m, ∀ f ∈ coreArithmeticDef_1042, (fun z : Fin N → ℂ => (f (z m)).re) ∈ (IsAbsExistsPred250 N).G ∧
      (fun z : Fin N → ℂ => (f (z m)).im) ∈ (IsAbsExistsPred250 N).G := fun m f hf =>
    ⟨⟨m, f, core_arithmetic_iff_lem_440.1 hf, Or.inl rfl⟩, ⟨m, f, core_arithmetic_iff_lem_440.1 hf, Or.inr rfl⟩⟩
  have h_step_hyp_21432 : Smooth2 (IsAbsExistsPred250 N) := by
    refine ⟨?_, ?_⟩
    · show IsOpen {z : Fin N → ℂ | ∀ i, |(z i).re| < 1 ∧ 3 / 4 < (z i).im}
      rw [Set.ofPred_forall]
      exact isOpen_iInter_of_finite fun i =>
        (isOpen_lt (f := fun z : Fin N → ℂ => |(z i).re|) (by fun_prop) continuous_const).inter
          (isOpen_lt (g := fun z : Fin N → ℂ => (z i).im) continuous_const (by fun_prop))
    · rintro h ⟨i, f, hf, hh⟩
      have : ContDiffOn ℝ 1 (fun z : Fin N → ℂ => f (z i)) (IsAbsExistsPred250 N).U :=
        (diff_on_diff_eq_lem_16 ideal_zmod_eventually_lem (core_arithmetic_iff_lem_440.2 hf) 1).comp (contDiff_apply ℝ ℂ i).contDiffOn
          fun z hz => lt_trans (by norm_num) (hz i).2
      rcases hh with rfl | rfl
      · exact Complex.reCLM.contDiff.comp_contDiffOn this
      · exact Complex.imCLM.contDiff.comp_contDiffOn this
  have IsCardProdExistsPred12 : ∀ m, MatrixLinearNs2040 (IsAbsExistsPred250 N) 1 (fun z => (z m).re) := fun m => .gen (hgen m id (core_arithmetic_iff_lem_440.2 (Or.inl rfl))).1
  have matrix_eq_lem_2552 : ∀ m, MatrixLinearNs2040 (IsAbsExistsPred250 N) 1 (fun z => (z m).im - 3 / 4) := fun m =>
    .congr (fun z _ => sub_eq_add_neg _ _) (.add (.gen (hgen m id (core_arithmetic_iff_lem_440.2 (Or.inl rfl))).2)
      (.mono (by omega) (.const (-(3 / 4)))))
  have c1 : MatrixLinearNs2040 (IsAbsExistsPred250 N) 2 (fun _ => (1 : ℝ)) := .mono (by omega) (.const 1)
  let g : Fin N × Fin 4 → (Fin N → ℂ) → ℝ := fun i z =>
    ![1 - (z i.1).re * (z i.1).re, (z i.1).im - 3 / 4, 1 + (z i.1).re * (z i.1).re,
      1 + ((z i.1).im - 3 / 4) * ((z i.1).im - 3 / 4)] i.2
  obtain ⟨hS2, hK2⟩ := card_abs_exists_lem_2 h_step_hyp_21432 (matrix_eq_zero_lem_168 N) g (by
      rintro ⟨m, k⟩
      fin_cases k
      · exact .congr (fun z _ => by simp [g, sub_eq_add_neg]) (core_arithmetic_eq_lem_8774 c1 (.mul (IsCardProdExistsPred12 m) (IsCardProdExistsPred12 m)) (-1))
      · exact .mono (by omega) (matrix_eq_lem_2552 m)
      · exact .add c1 (.mul (IsCardProdExistsPred12 m) (IsCardProdExistsPred12 m))
      · exact .add c1 (.mul (matrix_eq_lem_2552 m) (matrix_eq_lem_2552 m)))
    (by
      rintro ⟨m, k⟩ z hz
      have a1 := (sq_lt_one_iff_abs_lt_one _).2 (hz m).1
      have a2 := (hz m).2
      fin_cases k
      · show 1 - (z m).re * (z m).re ≠ 0; nlinarith
      · show (z m).im - 3 / 4 ≠ 0; linarith
      · show 1 + (z m).re * (z m).re ≠ 0; nlinarith [mul_self_nonneg (z m).re]
      · show 1 + ((z m).im - 3 / 4) * ((z m).im - 3 / 4) ≠ 0; nlinarith) Finset.univ
  set ArtinGaloisNs674 : CoreArithmeticNs812 (Fin N → ℂ) := ⟨(IsAbsExistsPred250 N).U, (IsAbsExistsPred250 N).G ∪ {f | ∃ i ∈ Finset.univ, f = fun x => (g i x)⁻¹}⟩
  have core_arithmetic_eq_lem_20322 : ∀ {d f}, MatrixLinearNs2040 (IsAbsExistsPred250 N) d f → MatrixLinearNs2040 ArtinGaloisNs674 d f := fun h =>
    core_arithmetic_prop_lem_2896 (C := IsAbsExistsPred250 N) (C' := ArtinGaloisNs674) (fun _ hx => hx) (fun _ hf => Or.inl hf) h
  have gi : ∀ i, MatrixLinearNs2040 ArtinGaloisNs674 1 (fun z => (g i z)⁻¹) := fun i => .gen (Or.inr ⟨i, Finset.mem_univ _, rfl⟩)
  let φ : (ι → ℝ) → (Fin N → ℂ) × (κ → ℝ) := fun x => (fun m => mvpolyPolyDef_626 e₁ e₂ x (e.symm m), fun i => x i.1)
  have hm : ∀ x, φ x ∈ (ArtinGaloisNs674.ext (κ → ℝ)).U := fun x => ⟨fun m => abs_lt_lem_52 _ _, mem_univ _⟩
  have hz : ∀ x n, (φ x).1 (e n) = mvpolyPolyDef_626 e₁ e₂ x n := fun x n => by simp [φ]
  have matrix_linear_eq_lem_10524 : ∀ i, ∃ f, MatrixLinearNs2040 (ArtinGaloisNs674.ext (κ → ℝ)) 2 f ∧ ∀ x, x i = f (φ x) := by
    intro i
    by_cases hi : i ∈ range (Sum.elim e₁ e₂)
    · obtain ⟨n | n, rfl⟩ := hi
      · refine ⟨_, combinatorics_graph_eq_lem_1230 (.mul (core_arithmetic_eq_lem_20322 (IsCardProdExistsPred12 (e n))) (gi (e n, 0))), fun x => ?_⟩
        show x (e₁ n) = ((φ x).1 (e n)).re * (1 - ((φ x).1 (e n)).re * ((φ x).1 (e n)).re)⁻¹
        rw [hz, mvpolyPolyDef_626, core_arithmetic_eq_lem_1948]; exact (has_deriv_lt_lem_4 _).2.1
      · refine ⟨_, combinatorics_graph_eq_lem_1230 (.mono (by omega) (core_arithmetic_eq_lem_8774 (core_arithmetic_eq_lem_20322 (matrix_eq_lem_2552 (e n))) (gi (e n, 1)) (-1))), fun x => ?_⟩
        show x (e₂ n) = ((φ x).1 (e n)).im - 3 / 4 + (-1) * (((φ x).1 (e n)).im - 3 / 4)⁻¹
        rw [hz, mvpolyPolyDef_626, abs_lt_lem_518, add_sub_cancel_left]; exact (has_deriv_lt_lem _).2.1
    · exact ⟨_, .mono (by omega) (.gen (Or.inr ⟨.proj ⟨i, hi⟩, rfl⟩)), fun _ => rfl⟩
  choose f hf hfx using matrix_linear_eq_lem_10524
  have h_diff_hyp_44 : Differentiable ℝ φ :=
    (differentiable_pi.2 fun m => (matrix_linear_eq_lem_7548 e₁ e₂ _ 1).differentiable (by simp)).prodMk (by fun_prop)
  intro V _ _ _ F hF Z IsConvexMeasureExistsPred82
  refine (combinatorics_graph_prop_of_diff_deriv_lem (C := ArtinGaloisNs674.ext (κ → ℝ)) (D := absDef_460 L) φ 2 S _ (abs_eq_lem_1166 hS2) isOpen_univ
    (fun x _ => hm x) (fun x _ y _ h => funext fun i => by rw [hfx i x, hfx i y, h])
    (fun x _ => ⟨h_diff_hyp_44 x, ?_⟩) ?_ (hK2 (2 * S) (κ → ℝ) (by rw [hfr, finrank_fintype_fun_eq_card]; omega))
    V F hF Z IsConvexMeasureExistsPred82).trans ?_
  · have hinj : Function.Injective (fderiv ℝ φ x) := by
      rw [injective_iff_map_eq_zero]
      intro ζ hζ
      funext i
      have := (hasFDerivAt_apply (𝕜 := ℝ) i x).unique
        (((diff_prop_lem_30 (abs_eq_lem_1166 hS2) (hf i) (hm x)).hasFDerivAt.comp x
          (h_diff_hyp_44 x).hasFDerivAt).congr_of_eventuallyEq (Filter.Eventually.of_forall (hfx i)))
      have h2 := DFunLike.congr_fun this ζ
      rwa [ContinuousLinearMap.comp_apply, hζ, map_zero] at h2
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (fderiv ℝ φ x).toLinearMap) (by
        rw [finrank_prod, hfr, finrank_fintype_fun_eq_card, finrank_fintype_fun_eq_card, hc])).1 hinj⟩
  · rintro g (⟨i, rfl⟩ | hg)
    · exact ⟨f i, hf i, fun x _ => hfx i x⟩
    · obtain ⟨n, h, hh, rfl⟩ := (hL g).1 hg
      refine ⟨fun p => h (p.1 (e n)), combinatorics_graph_eq_lem_1230 (f := fun z : Fin N → ℂ => h (z (e n))) (.mono one_le_two ?_),
        fun x _ => by simp only [hz]⟩
      rcases core_arithmetic_iff_lem_54.1 hh with rfl | rfl | ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
      exacts [gi (e n, 2), gi (e n, 3), core_arithmetic_eq_lem_20322 (.gen (hgen _ q hq).1), core_arithmetic_eq_lem_20322 (.gen (hgen _ q hq).2)]
  · show MatrixLinearNs610.absDef_436 6 _ ≤ _
    rw [show MatrixLinearNs610.absDef_436 8 S = MatrixLinearNs610.absDef_436 6 (MatrixLinearNs610.absDef_436 1 (MatrixLinearNs610.absDef_436 1 S)) by rw [abs_le_lem_1250, abs_le_lem_1250]]
    have hB : ContainsSpecialLinear (MatrixLinearNs610.absDef_436 1 S) := by
      show 2 ^ 16 ≤ 2 ^ S
      exact Nat.pow_le_pow_right (by norm_num) hS
    refine abs_le_lem_1406 6 (up (k := 0) (c := 2) hB (by norm_num) ?_)
    have a1 : S ≤ MatrixLinearNs610.absDef_436 1 S := core_arithmetic_le_lem_5336 1 S
    have a2 : 65536 ≤ MatrixLinearNs610.absDef_436 1 S := hB
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, witt_subspace_eq_zero_lem_90]
    nlinarith

end MatrixLinearNs610.K.MatrixLinearNs2344

namespace MatrixLinearNs610.K

open Set CoreArithmeticNs1292 MatrixLinearNs2240 MatrixLinearNs2344 MatrixLinearNs2726

theorem inj_card_exists_lem_4 (ideal_zmod_eventually_lem : ConvexMeasureNs1902) (matrix_eq_zero_lem_168 : IsCoreArithmeticEqPred2262) : IsMatrixLinearEqPred602 := by
  refine ⟨⟨⟨fun {ι} _ _ S L => 16 ≤ S ∧ Fintype.card ι ≤ S ∧ ∃ (ν : Type) (_ : Fintype ν) (e₁ e₂ : ν → ι),
    Function.Injective (Sum.elim e₁ e₂) ∧ IsMatrixLinearIffPred94 e₁ e₂ L, by norm_num, ?_⟩, ?_⟩, (core_arithmetic_eq_lem_14024 0).continuous,
    fun p q h => ?_, abs_lt_lem_448⟩
  · rintro ι _ _ S L ⟨h1, h2, ν, h_step_hyp_9640, e₁, e₂, he, hL⟩
    refine ⟨h1, h2, core_arithmetic_eq_lem_22208 ideal_zmod_eventually_lem hL h1, fun S' h => ⟨by omega, by omega, ν, h_step_hyp_9640, e₁, e₂, he, hL⟩,
      ⟨by omega, by simp only [Fintype.card_option, Fintype.card_sum]; omega, ν ⊕ ν, inferInstance,
        some ∘ Sum.map e₁ e₁, some ∘ Sum.map e₂ e₂, ?_, fun φ => ?_⟩, fun H P hH hP => ?_⟩
    · have a1 : ∀ a b, e₁ a = e₁ b → a = b := fun a b h => Sum.inl.inj (@he (.inl a) (.inl b) h)
      have a2 : ∀ a b, e₂ a = e₂ b → a = b := fun a b h => Sum.inr.inj (@he (.inr a) (.inr b) h)
      have a3 : ∀ a b, e₁ a ≠ e₂ b := fun a b h => Sum.inl_ne_inr (@he (.inl a) (.inr b) h)
      rintro ((a | a) | (a | a)) ((b | b) | (b | b)) h <;> simp at h ⊢ <;>
        first | exact a1 _ _ h | exact a2 _ _ h | exact a3 _ _ h | exact a3 _ _ h.symm
    · rw [List.mem_append, List.mem_map, List.mem_map]
      constructor
      · rintro (⟨ψ, hψ, rfl⟩ | ⟨ψ, hψ, rfl⟩) <;> obtain ⟨n, h, hh, rfl⟩ := (hL ψ).1 hψ
        exacts [⟨.inl n, h, hh, rfl⟩, ⟨.inr n, h, hh, rfl⟩]
      · rintro ⟨n | n, h, hh, rfl⟩
        exacts [Or.inl ⟨_, (hL _).2 ⟨n, h, hh, rfl⟩, rfl⟩, Or.inr ⟨_, (hL _).2 ⟨n, h, hh, rfl⟩, rfl⟩]
    · rw [inj_card_abs_le_lem]
      have hS : Smooth2 (absDef_460 L) := ⟨isOpen_univ, by
        rintro g (⟨i, rfl⟩ | hg)
        exacts [(contDiff_apply ℝ ℝ i).contDiffOn, (matrix_linear_le_lem_2338 ideal_zmod_eventually_lem hL hg 1).contDiffOn]⟩
      refine card_le_of_mvpoly_poly_lem_20 ideal_zmod_eventually_lem matrix_eq_zero_lem_168 he hL h1 h2 (ι → ℝ) (fun x i => H i x) (fun l => .congr (fun x _ => ?_)
        (sum_mem_lem_332 Finset.univ fun i => matrix_linear_eq_lem_13268 (matrix_linear_mem_lem_756 S _ (hH i)) (l (Pi.single i 1)))) P
        fun p hp => ⟨mem_univ _, funext (hP p hp).1, ?_⟩
      · show l (fun i => H i x) = _
        rw [pi_eq_sum_univ' (fun i => H i x), map_sum]
        exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul, mul_comm]
      · have hinj : Function.Injective (fderiv ℝ (fun x i => H i x) p) := by
          rw [fderiv_pi fun i => diff_prop_lem_30 hS (matrix_linear_mem_lem_756 S _ (hH i)) (mem_univ p), injective_iff_map_eq_zero]
          exact fun ζ hζ => (hP p hp).2 ζ fun i => congrFun hζ i
        exact ⟨hinj, (LinearMap.injective_iff_surjective
          (f := (fderiv ℝ (fun x i => H i x) p).toLinearMap)).1 hinj⟩
  · intro ι ν _ _ h_step_hyp_9640 e₁ e₂ S he h1 h2
    have hL : IsMatrixLinearIffPred94 e₁ e₂ ((Finset.univ : Finset ν).toList.flatMap fun n =>
        MatrixLinearNs1452.map fun h x => h (mvpolyPolyDef_626 e₁ e₂ x n)) := fun φ => by
      simp only [List.mem_flatMap, List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and, eq_comm]
    refine ⟨_, ⟨h1, h2, ν, h_step_hyp_9640, e₁, e₂, he, hL⟩, fun n => ?_⟩
    obtain ⟨a1, a2⟩ := (matrix_linear_iff_lem_216 _ _).1 (core_arithmetic_eq_lem_1792 (core_arithmetic_iff_lem_440.2 (Or.inl rfl)))
    obtain ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := (matrix_linear_iff_lem_216 _ _).1 (core_arithmetic_eq_lem_18604 ideal_zmod_eventually_lem)
    have c1 := submodule_abs_mem_lem_2 (matrix_linear_eq_lem_3708 hL n a1)
    have c2 := submodule_abs_mem_lem_2 (matrix_linear_eq_lem_3708 hL n a2)
    rw [pow_one] at c1 c2
    exact ⟨c1, c2, submodule_abs_mem_lem_2 (matrix_linear_eq_lem_3708 hL n mvpoly_poly_eq_lem_1986), submodule_abs_mem_lem_2 (matrix_linear_eq_lem_3708 hL n polynomial_rings_eq_lem_4406)⟩
  · have a1 : sqrtDef_2 p.1 = sqrtDef_2 q.1 := by rw [← core_arithmetic_eq_lem_1948 p.1 p.2, ← core_arithmetic_eq_lem_1948 q.1 q.2]; exact congrArg _ h
    have a2 : sqrtDef_16 p.2 = sqrtDef_16 q.2 := by
      have := congrArg Complex.im h
      simp only [abs_lt_lem_518] at this
      linarith
    exact Prod.ext ((has_deriv_lt_lem_4 p.1).2.1.trans    (by rw [a1]; exact (has_deriv_lt_lem_4 q.1).2.1.symm))
      ((has_deriv_lt_lem p.2).2.1.trans (by rw          [a2]; exact (has_deriv_lt_lem q.2).2.1.symm))

end MatrixLinearNs610.K
