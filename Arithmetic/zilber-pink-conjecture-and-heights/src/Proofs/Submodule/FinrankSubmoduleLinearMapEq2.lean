import Mathlib
import Proofs.Calculus.ComplexDerivFilterLt

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AuxNs1566.K.AuxNs5645

open Metric Set Module AuxNs2291 FinrankLinearMapNs2 MatrixDetNs42 AuxNs4438 AuxNs6402

theorem card_eq_of_norm_finset_lem {X I : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {C : AuxStruct76 X} {b : ℕ → ℕ} (hC : auxDef_101 C) (h : aux_sym_8569 C b) (g : I → X → ℝ) (hg : ∀ i, aux_sym_7951 C 2 (g i))
    (h0 : ∀ i, ∀ x ∈ C.U, g i x ≠ 0) (T : Finset I) :
    auxDef_101 ⟨C.U, C.G ∪ {f | ∃ i ∈ T, f = fun x => (g i x)⁻¹}⟩ ∧
      aux_sym_8569 ⟨C.U, C.G ∪ {f | ∃ i ∈ T, f = fun x => (g i x)⁻¹}⟩ (fun M => b (M + 5 * T.card)) := by
  classical
  have hS : ∀ T : Finset I, auxDef_101 ⟨C.U, C.G ∪ {f | ∃ i ∈ T, f = fun x => (g i x)⁻¹}⟩ := fun T =>
    ⟨hC.1, by
      rintro f (hf | ⟨i, -, rfl⟩)
      · exact hC.2 f hf
      · exact (aux_lem_13544 hC (hg i)).inv (h0 i)⟩
  refine ⟨hS T, ?_⟩
  induction T using Finset.induction_on with
  | empty => exact aux_lem_10729 (C := C) rfl (by rintro f (hf | ⟨i, hi, -⟩); exacts [hf, by simp at hi]) h
  | insert a T ha ih =>
    have := aux_lem_927 (hS T) (aux_sym_8257 (C := C) (C' := ⟨C.U, C.G ∪ {f | ∃ i ∈ T, f = fun x => (g i x)⁻¹}⟩)
      (fun _ hx => hx) (fun _ hf => Or.inl hf) (hg a)) ih
    refine aux_lem_14836 (b := fun M => b (M + 2 + 3 + 5 * T.card))
      (fun M => le_of_eq (by rw [Finset.card_insert_of_notMem ha]; congr 1; ring)) (aux_lem_10729 ?_ ?_ this)
    · ext x
      exact ⟨fun hx => ⟨hx, h0 a x hx⟩, fun hx => hx.1⟩
    · rintro f (hf | ⟨i, hi, rfl⟩)
      · exact Or.inr (Or.inl hf)
      · rcases Finset.mem_insert.1 hi with rfl | hi
        · exact Or.inl rfl
        · exact Or.inr (Or.inr ⟨i, hi, rfl⟩)

variable {ι : Type}

def aux_sym_8582 (L : List (aux_sym_6047 ι)) : AuxStruct76 (ι → ℝ) := ⟨univ, range (fun (i : ι) (x : ι → ℝ) => x i) ∪ {f | f ∈ L}⟩

theorem mem_of_list_lem_64 (L : List (aux_sym_6047 ι)) : (1 : aux_sym_6047 ι) ∈ W L := Submodule.subset_span (Or.inl (Or.inl rfl))

theorem aux_lem_19003 (L : List (aux_sym_6047 ι)) {d e : ℕ} (h : d ≤ e) {f : aux_sym_6047 ι} (hf : f ∈ W L ^ d) : f ∈ W L ^ e := by
  induction e, h using Nat.le_induction with
  | base => exact hf
  | succ e _ ih => rw [pow_succ, ← mul_one f]; exact Submodule.mul_mem_mul ih (mem_of_list_lem_64 L)

theorem mem_of_list_lem_10 {L : List (aux_sym_6047 ι)} {d : ℕ} {f : aux_sym_6047 ι} (h : aux_sym_7951 (aux_sym_8582 L) d f) : f ∈ W L ^ d := by
  induction h with
  | const c => rw [pow_zero]; exact Submodule.mem_one.2 ⟨c, rfl⟩
  | gen hg =>
    rw [pow_one]
    exact Submodule.subset_span (hg.elim (fun h => Or.inl (Or.inr h)) Or.inr)
  | add _ _ h1 h2 => exact Submodule.add_mem _ h1 h2
  | mul _ _ h1 h2 => rw [pow_add]; exact Submodule.mul_mem_mul h1 h2
  | mono hle _ h1 => exact aux_lem_19003 L hle h1
  | congr he _ h1 => rwa [funext fun x => he x (mem_univ x)]

theorem mem_of_list_lem_23 {L : List (aux_sym_6047 ι)} (d : ℕ) : ∀ f ∈ W L ^ d, aux_sym_7951 (aux_sym_8582 L) d f := by
  have h1 : ∀ f ∈ W L, aux_sym_7951 (aux_sym_8582 L) 1 f := by
    intro f hf
    induction hf using Submodule.span_induction with
    | mem f hf =>
      rcases hf with (rfl | hf) | hf
      exacts [.mono (by omega) (.const 1), .gen (Or.inl hf), .gen (Or.inr hf)]
    | zero => exact .mono (by omega) (.const 0)
    | add _ _ _ _ a b => exact .add a b
    | smul c _ _ a => exact aux_lem_31517 a c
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

theorem aux_mem_lem_2222 {ν : Type} (e₁ e₂ : ν → ι) (x : ι → ℝ) (n : ν) : aux_sym_4636 e₁ e₂ x n ∈ aux_sym_1422.AuxNs14 :=
  lt_trans (by norm_num) (aux_sym_1188 _ _).2

def auxDef_11428 {ν : Type} (e₁ e₂ : ν → ι) (L : List (aux_sym_6047 ι)) : Prop :=
  ∀ φ, φ ∈ L ↔ ∃ n, ∃ h ∈ aux_sym_5566, φ = fun x => h (aux_sym_4636 e₁ e₂ x n)

theorem aux_lem_8821 {ν : Type} {e₁ e₂ : ν → ι} {L : List (aux_sym_6047 ι)} (hL : auxDef_11428 e₁ e₂ L) (n : ν) {d : ℕ} {f : ℂ → ℝ}
    (h : aux_sym_7951 AuxNs280 d f) : aux_sym_7951 (aux_sym_8582 L) d (fun x => f (aux_sym_4636 e₁ e₂ x n)) :=
  aux_lem_6654 (C := AuxNs280) (D := aux_sym_8582 L) (fun x => aux_sym_4636 e₁ e₂ x n) (fun x _ => aux_mem_lem_2222 e₁ e₂ x n)
    (fun g hg => Or.inr ((hL _).2 ⟨n, g, hg, rfl⟩)) h

variable [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem aux_lem_17687 {ν : Type} (e₁ e₂ : ν → ι) (n : ν) (k : ℕ) : ContDiff ℝ k (fun x => aux_sym_4636 e₁ e₂ x n) :=
  (aux_lem_18140 k).comp (f := fun x : ι → ℝ => (x (e₁ n), x (e₂ n))) (by fun_prop)

omit [DecidableEq ι] in
theorem aux_sym_10448 (aux_sym_3336 : aux_sym_9461) {ν : Type} {e₁ e₂ : ν → ι} {L : List (aux_sym_6047 ι)} (hL : auxDef_11428 e₁ e₂ L) {φ : aux_sym_6047 ι}
    (hφ : φ ∈ L) (k : ℕ) : ContDiff ℝ k φ := by
  obtain ⟨n, h, hh, rfl⟩ := (hL φ).1 hφ
  exact (of_complex_lem_243 aux_sym_3336 hh k).comp_contDiff (aux_lem_17687 e₁ e₂ n k) fun x => aux_mem_lem_2222 e₁ e₂ x n

theorem aux_sym_9531 (aux_sym_3336 : aux_sym_9461) {ν : Type} {e₁ e₂ : ν → ι} {L : List (aux_sym_6047 ι)} (hL : auxDef_11428 e₁ e₂ L) {S : ℕ}
    (hS : 16 ≤ S) : listDef_44 S L := by
  intro φ hφ
  refine ⟨aux_sym_10448 aux_sym_3336 hL hφ, fun j => ?_⟩
  obtain ⟨n, h, hh, rfl⟩ := (hL φ).1 hφ
  have aux_sym_1323 : aux_sym_7951 AuxNs280 2 (fun z => 1 + (-1) * (z.re * z.re)) :=
    aux_lem_11402 (.mono (by omega) (.const 1)) (.mul pre pre) _
  refine aux_lem_19003 L (d := 8) (by omega) (mem_of_list_lem_10 (.congr (fun x _ => ?_) (aux_lem_8821 hL n (.add
    (aux_lem_31517 (.mul (.mul (.mul aux_sym_1323 aux_sym_1323) aux_lem_31441) (deriv_of_complex_lem_36 aux_sym_3336 hh 1)) ((Pi.single j 1 : ι → ℝ) (e₁ n)))
    (aux_lem_31517 (.mono (by omega) (.mul (.mul (.mul aux_lem_21604 aux_lem_21604) aux_sym_7581) (deriv_of_complex_lem_36 aux_sym_3336 hh Complex.I)))
      ((Pi.single j 1 : ι → ℝ) (e₂ n)))))))
  have d1 := Complex.ofRealCLM.hasFDerivAt.comp x ((deriv_lt_lem_3 (x (e₁ n))).2.2.comp_hasFDerivAt x
    (hasFDerivAt_apply (𝕜 := ℝ) (e₁ n) x))
  have d2 := Complex.ofRealCLM.hasFDerivAt.comp x ((deriv_lt_lem (x (e₂ n))).2.2.comp_hasFDerivAt x
    (hasFDerivAt_apply (𝕜 := ℝ) (e₂ n) x))
  have d3 : HasFDerivAt (fun x => aux_sym_4636 e₁ e₂ x n) _ x := d1.add ((d2.const_add (3 / 4)).mul_const Complex.I)
  have aux_sym_5663 := ((((of_complex_lem_243 aux_sym_3336 hh 1).differentiableOn (by simp)).differentiableAt
    (aux_lem_25555.mem_nhds (aux_mem_lem_2222 e₁ e₂ x n))).hasFDerivAt.comp x d3).fderiv
  show fderiv ℝ (h ∘ fun x => aux_sym_4636 e₁ e₂ x n) x _ = _
  rw [aux_sym_5663]
  have lin : ∀ (l : ℂ →L[ℝ] ℝ) (a b : ℝ), l ((a : ℂ) + Complex.I * b) = a * l 1 + b * l Complex.I := by
    intro l a b
    rw [show (a : ℂ) + Complex.I * b = a • (1 : ℂ) + b • Complex.I by simp [mul_comm], map_add,
      map_smul, map_smul]; rfl
  refine (lin _ (_ * (Pi.single j 1 : ι → ℝ) (e₁ n)) (_ * (Pi.single j 1 : ι → ℝ) (e₂ n))).trans ?_
  have r1 : (aux_sym_4636 e₁ e₂ x n).re = aux_sym_1703 (x (e₁ n)) := aux_eq_lem_1387 _ _
  have r2 : (aux_sym_4636 e₁ e₂ x n).im - 3 / 4 = aux_sym_10145 (x (e₂ n)) := by rw [aux_sym_4636, aux_eq_lem_15357]; ring
  simp only [aux_decl_69, aux_decl_116, r1, r2]
  ring

theorem aux_eq_lem_5002 (k x : ℕ) : AuxNs6402.aux_sym_8248 k x = AuxNs1566.aux_sym_8248 k x := by
  induction k with
  | zero => rfl
  | succ k ih => rw [AuxNs1566.aux_eq_lem_13993, ← ih]; rfl

theorem aux_sym_4293 (aux_sym_3336 : aux_sym_9461) (aux_sym_5952 : auxDef_10674) {ν : Type} [Fintype ν] {e₁ e₂ : ν → ι} {L : List (aux_sym_6047 ι)}
    (he : Function.Injective (Sum.elim e₁ e₂)) (hL : auxDef_11428 e₁ e₂ L) {S : ℕ} (hS : 16 ≤ S)
    (hι : Fintype.card ι ≤ S) : AuxNs5826 (aux_sym_8582 L) S (AuxNs1566.aux_sym_8248 8 S) := by
  classical
  obtain ⟨N, ⟨e⟩⟩ := Finite.exists_equiv_fin ν
  let κ := {i // ¬ i ∈ range (Sum.elim e₁ e₂)}
  have hc : Fintype.card ι = N * 2 + Fintype.card κ := by
    have a1 := Fintype.card_subtype_compl (fun i => i ∈ range (Sum.elim e₁ e₂))
    have a2 := Set.card_range_of_injective he
    have a3 := Fintype.card_subtype_le (fun i => i ∈ range (Sum.elim e₁ e₂))
    rw [Fintype.card_sum, Fintype.card_congr e, Fintype.card_fin] at a2
    have aux_sym_6438 : Fintype.card {i // i ∈ range (Sum.elim e₁ e₂)} = N + N := by convert a2
    have aux_sym_6135 : Fintype.card κ = Fintype.card ι - (N + N) := by rw [← aux_sym_6438]; convert a1
    omega
  have hfr : finrank ℝ (Fin N → ℂ) = N * 2 := by rw [Module.finrank_pi_fintype]; simp
  have hgen : ∀ m, ∀ f ∈ aux_sym_3875, (fun z : Fin N → ℂ => (f (z m)).re) ∈ (complex_aux_3 N).G ∧
      (fun z : Fin N → ℂ => (f (z m)).im) ∈ (complex_aux_3 N).G := fun m f hf =>
    ⟨⟨m, f, aux_sym_4308.1 hf, Or.inl rfl⟩, ⟨m, f, aux_sym_4308.1 hf, Or.inr rfl⟩⟩
  have h_step_18954 : auxDef_101 (complex_aux_3 N) := by
    refine ⟨?_, ?_⟩
    · show IsOpen {z : Fin N → ℂ | ∀ i, |(z i).re| < 1 ∧ 3 / 4 < (z i).im}
      rw [Set.ofPred_forall]
      exact isOpen_iInter_of_finite fun i =>
        (isOpen_lt (f := fun z : Fin N → ℂ => |(z i).re|) (by fun_prop) continuous_const).inter
          (isOpen_lt (g := fun z : Fin N → ℂ => (z i).im) continuous_const (by fun_prop))
    · rintro h ⟨i, f, hf, hh⟩
      have : ContDiffOn ℝ 1 (fun z : Fin N → ℂ => f (z i)) (complex_aux_3 N).U :=
        (of_complex_lem_253 aux_sym_3336 (aux_sym_4308.2 hf) 1).comp (contDiff_apply ℝ ℂ i).contDiffOn
          fun z hz => lt_trans (by norm_num) (hz i).2
      rcases hh with rfl | rfl
      · exact Complex.reCLM.contDiff.comp_contDiffOn this
      · exact Complex.imCLM.contDiff.comp_contDiffOn this
  have aux_sym_10170 : ∀ m, aux_sym_7951 (complex_aux_3 N) 1 (fun z => (z m).re) := fun m => .gen (hgen m id (aux_sym_4308.2 (Or.inl rfl))).1
  have aux_sym_9285 : ∀ m, aux_sym_7951 (complex_aux_3 N) 1 (fun z => (z m).im - 3 / 4) := fun m =>
    .congr (fun z _ => sub_eq_add_neg _ _) (.add (.gen (hgen m id (aux_sym_4308.2 (Or.inl rfl))).2)
      (.mono (by omega) (.const (-(3 / 4)))))
  have c1 : aux_sym_7951 (complex_aux_3 N) 2 (fun _ => (1 : ℝ)) := .mono (by omega) (.const 1)
  let g : Fin N × Fin 4 → (Fin N → ℂ) → ℝ := fun i z =>
    ![1 - (z i.1).re * (z i.1).re, (z i.1).im - 3 / 4, 1 + (z i.1).re * (z i.1).re,
      1 + ((z i.1).im - 3 / 4) * ((z i.1).im - 3 / 4)] i.2
  obtain ⟨hS2, hK2⟩ := card_eq_of_norm_finset_lem h_step_18954 (aux_sym_5952 N) g (by
      rintro ⟨m, k⟩
      fin_cases k
      · exact .congr (fun z _ => by simp [g, sub_eq_add_neg]) (aux_lem_11402 c1 (.mul (aux_sym_10170 m) (aux_sym_10170 m)) (-1))
      · exact .mono (by omega) (aux_sym_9285 m)
      · exact .add c1 (.mul (aux_sym_10170 m) (aux_sym_10170 m))
      · exact .add c1 (.mul (aux_sym_9285 m) (aux_sym_9285 m)))
    (by
      rintro ⟨m, k⟩ z hz
      have a1 := (sq_lt_one_iff_abs_lt_one _).2 (hz m).1
      have a2 := (hz m).2
      fin_cases k
      · show 1 - (z m).re * (z m).re ≠ 0; nlinarith
      · show (z m).im - 3 / 4 ≠ 0; linarith
      · show 1 + (z m).re * (z m).re ≠ 0; nlinarith [mul_self_nonneg (z m).re]
      · show 1 + ((z m).im - 3 / 4) * ((z m).im - 3 / 4) ≠ 0; nlinarith) Finset.univ
  set aux_sym_2246 : AuxStruct76 (Fin N → ℂ) := ⟨(complex_aux_3 N).U, (complex_aux_3 N).G ∪ {f | ∃ i ∈ Finset.univ, f = fun x => (g i x)⁻¹}⟩
  have aux_sym_8753 : ∀ {d f}, aux_sym_7951 (complex_aux_3 N) d f → aux_sym_7951 aux_sym_2246 d f := fun h =>
    aux_sym_8257 (C := complex_aux_3 N) (C' := aux_sym_2246) (fun _ hx => hx) (fun _ hf => Or.inl hf) h
  have gi : ∀ i, aux_sym_7951 aux_sym_2246 1 (fun z => (g i z)⁻¹) := fun i => .gen (Or.inr ⟨i, Finset.mem_univ _, rfl⟩)
  let φ : (ι → ℝ) → (Fin N → ℂ) × (κ → ℝ) := fun x => (fun m => aux_sym_4636 e₁ e₂ x (e.symm m), fun i => x i.1)
  have hm : ∀ x, φ x ∈ (aux_sym_2246.ext (κ → ℝ)).U := fun x => ⟨fun m => aux_sym_1188 _ _, mem_univ _⟩
  have hz : ∀ x n, (φ x).1 (e n) = aux_sym_4636 e₁ e₂ x n := fun x n => by simp [φ]
  have aux_sym_8282 : ∀ i, ∃ f, aux_sym_7951 (aux_sym_2246.ext (κ → ℝ)) 2 f ∧ ∀ x, x i = f (φ x) := by
    intro i
    by_cases hi : i ∈ range (Sum.elim e₁ e₂)
    · obtain ⟨n | n, rfl⟩ := hi
      · refine ⟨_, aux_sym_2556 (.mul (aux_sym_8753 (aux_sym_10170 (e n))) (gi (e n, 0))), fun x => ?_⟩
        show x (e₁ n) = ((φ x).1 (e n)).re * (1 - ((φ x).1 (e n)).re * ((φ x).1 (e n)).re)⁻¹
        rw [hz, aux_sym_4636, aux_eq_lem_1387]; exact (deriv_lt_lem_3 _).2.1
      · refine ⟨_, aux_sym_2556 (.mono (by omega) (aux_lem_11402 (aux_sym_8753 (aux_sym_9285 (e n))) (gi (e n, 1)) (-1))), fun x => ?_⟩
        show x (e₂ n) = ((φ x).1 (e n)).im - 3 / 4 + (-1) * (((φ x).1 (e n)).im - 3 / 4)⁻¹
        rw [hz, aux_sym_4636, aux_eq_lem_15357, add_sub_cancel_left]; exact (deriv_lt_lem _).2.1
    · exact ⟨_, .mono (by omega) (.gen (Or.inr ⟨.proj ⟨i, hi⟩, rfl⟩)), fun _ => rfl⟩
  choose f hf hfx using aux_sym_8282
  have h_step_20666 : Differentiable ℝ φ :=
    (differentiable_pi.2 fun m => (aux_lem_17687 e₁ e₂ _ 1).differentiable (by simp)).prodMk (by fun_prop)
  intro V _ _ _ F hF Z aux_sym_5944
  refine (of_deriv_lem_4 (C := aux_sym_2246.ext (κ → ℝ)) (D := aux_sym_8582 L) φ 2 S _ (aux_lem_25043 hS2) isOpen_univ
    (fun x _ => hm x) (fun x _ y _ h => funext fun i => by rw [hfx i x, hfx i y, h])
    (fun x _ => ⟨h_step_20666 x, ?_⟩) ?_ (hK2 (2 * S) (κ → ℝ) (by rw [hfr, finrank_fintype_fun_eq_card]; omega))
    V F hF Z aux_sym_5944).trans ?_
  · have hinj : Function.Injective (fderiv ℝ φ x) := by
      rw [injective_iff_map_eq_zero]
      intro ζ hζ
      funext i
      have := (hasFDerivAt_apply (𝕜 := ℝ) i x).unique
        (((deriv_lem_23 (aux_lem_25043 hS2) (hf i) (hm x)).hasFDerivAt.comp x
          (h_step_20666 x).hasFDerivAt).congr_of_eventuallyEq (Filter.Eventually.of_forall (hfx i)))
      have h2 := DFunLike.congr_fun this ζ
      rwa [ContinuousLinearMap.comp_apply, hζ, map_zero] at h2
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (fderiv ℝ φ x).toLinearMap) (by
        rw [finrank_prod, hfr, finrank_fintype_fun_eq_card, finrank_fintype_fun_eq_card, hc])).1 hinj⟩
  · rintro g (⟨i, rfl⟩ | hg)
    · exact ⟨f i, hf i, fun x _ => hfx i x⟩
    · obtain ⟨n, h, hh, rfl⟩ := (hL g).1 hg
      refine ⟨fun p => h (p.1 (e n)), aux_sym_2556 (f := fun z : Fin N → ℂ => h (z (e n))) (.mono one_le_two ?_),
        fun x _ => by simp only [hz]⟩
      rcases aux_sym_674.1 hh with rfl | rfl | ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
      exacts [gi (e n, 2), gi (e n, 3), aux_sym_8753 (.gen (hgen _ q hq).1), aux_sym_8753 (.gen (hgen _ q hq).2)]
  · show AuxNs1566.aux_sym_8248 6 _ ≤ _
    rw [show AuxNs1566.aux_sym_8248 8 S = AuxNs1566.aux_sym_8248 6 (AuxNs1566.aux_sym_8248 1 (AuxNs1566.aux_sym_8248 1 S)) by rw [aux_eq_lem_8616, aux_eq_lem_8616]]
    have hB : aux_sym_6058 (AuxNs1566.aux_sym_8248 1 S) := by
      show 2 ^ 16 ≤ 2 ^ S
      exact Nat.pow_le_pow_right (by norm_num) hS
    refine aux_lem_19385 6 (up (k := 0) (c := 2) hB (by norm_num) ?_)
    have a1 : S ≤ AuxNs1566.aux_sym_8248 1 S := aux_le_lem_8309 1 S
    have a2 : 65536 ≤ AuxNs1566.aux_sym_8248 1 S := hB
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, aux_lem_9788]
    nlinarith

end AuxNs1566.K.AuxNs5645

namespace AuxNs1566.K

open Set AuxNs2291 MatrixDetNs42 AuxNs5645 AuxNs6402

theorem aux_lem_23872 (aux_sym_3336 : aux_sym_9461) (aux_sym_5952 : auxDef_10674) : aux_sym_3765 := by
  refine ⟨⟨⟨fun {ι} _ _ S L => 16 ≤ S ∧ Fintype.card ι ≤ S ∧ ∃ (ν : Type) (_ : Fintype ν) (e₁ e₂ : ν → ι),
    Function.Injective (Sum.elim e₁ e₂) ∧ auxDef_11428 e₁ e₂ L, by norm_num, ?_⟩, ?_⟩, (aux_lem_18140 0).continuous,
    fun p q h => ?_, aux_lt_lem_1096⟩
  · rintro ι _ _ S L ⟨h1, h2, ν, h_step_8475, e₁, e₂, he, hL⟩
    refine ⟨h1, h2, aux_sym_9531 aux_sym_3336 hL h1, fun S' h => ⟨by omega, by omega, ν, h_step_8475, e₁, e₂, he, hL⟩,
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
    · rw [aux_eq_lem_5002]
      have hS : auxDef_101 (aux_sym_8582 L) := ⟨isOpen_univ, by
        rintro g (⟨i, rfl⟩ | hg)
        exacts [(contDiff_apply ℝ ℝ i).contDiffOn, (aux_sym_10448 aux_sym_3336 hL hg 1).contDiffOn]⟩
      refine aux_sym_4293 aux_sym_3336 aux_sym_5952 he hL h1 h2 (ι → ℝ) (fun x i => H i x) (fun l => .congr (fun x _ => ?_)
        (sum_lem_34 Finset.univ fun i => aux_lem_31517 (mem_of_list_lem_23 S _ (hH i)) (l (Pi.single i 1)))) P
        fun p hp => ⟨mem_univ _, funext (hP p hp).1, ?_⟩
      · show l (fun i => H i x) = _
        rw [pi_eq_sum_univ' (fun i => H i x), map_sum]
        exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul, mul_comm]
      · have hinj : Function.Injective (fderiv ℝ (fun x i => H i x) p) := by
          rw [fderiv_pi fun i => deriv_lem_23 hS (mem_of_list_lem_23 S _ (hH i)) (mem_univ p), injective_iff_map_eq_zero]
          exact fun ζ hζ => (hP p hp).2 ζ fun i => congrFun hζ i
        exact ⟨hinj, (LinearMap.injective_iff_surjective
          (f := (fderiv ℝ (fun x i => H i x) p).toLinearMap)).1 hinj⟩
  · intro ι ν _ _ h_step_8475 e₁ e₂ S he h1 h2
    have hL : auxDef_11428 e₁ e₂ ((Finset.univ : Finset ν).toList.flatMap fun n =>
        aux_sym_5566.map fun h x => h (aux_sym_4636 e₁ e₂ x n)) := fun φ => by
      simp only [List.mem_flatMap, List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and, eq_comm]
    refine ⟨_, ⟨h1, h2, ν, h_step_8475, e₁, e₂, he, hL⟩, fun n => ?_⟩
    obtain ⟨a1, a2⟩ := (iff_of_complex_lem_19 _ _).1 (of_complex_lem_61 (aux_sym_4308.2 (Or.inl rfl)))
    obtain ⟨aux_sym_8407, aux_sym_6691⟩ := (iff_of_complex_lem_19 _ _).1 (aux_lem_24140 aux_sym_3336)
    have c1 := mem_of_list_lem_10 (aux_lem_8821 hL n a1)
    have c2 := mem_of_list_lem_10 (aux_lem_8821 hL n a2)
    rw [pow_one] at c1 c2
    exact ⟨c1, c2, mem_of_list_lem_10 (aux_lem_8821 hL n aux_sym_8407), mem_of_list_lem_10 (aux_lem_8821 hL n aux_sym_6691)⟩
  · have a1 : aux_sym_1703 p.1 = aux_sym_1703 q.1 := by rw [← aux_eq_lem_1387 p.1 p.2, ← aux_eq_lem_1387 q.1 q.2]; exact congrArg _ h
    have a2 : aux_sym_10145 p.2 = aux_sym_10145 q.2 := by
      have := congrArg Complex.im h
      simp only [aux_eq_lem_15357] at this
      linarith
    exact Prod.ext ((deriv_lt_lem_3 p.1).2.1.trans    (by rw [a1]; exact (deriv_lt_lem_3 q.1).2.1.symm))
      ((deriv_lt_lem p.2).2.1.trans (by rw          [a2]; exact (deriv_lt_lem q.2).2.1.symm))

end AuxNs1566.K
