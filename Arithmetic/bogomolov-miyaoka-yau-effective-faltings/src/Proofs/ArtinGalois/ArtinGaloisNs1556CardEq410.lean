import Proofs.ArtinGalois.ArtinGaloisNs1556Pull

noncomputable section

namespace Arithmetic2.EffectiveForm.ArtinGaloisNs1556

open Module CoreArithmeticNs3662 IntermediateField DynamicalSetting Parshin Parshin.Data2 Parshin.CoreArithmeticNs48
open scoped Classical

variable {Γ : ComplexAnalyticNs64} {C : ∀ π, Γ.X π → ArtinGaloisNs1732} {X : ∀ π x, Frame ℂ (C π x).K} {s : Γ.P → ℕ}
  {b : ∀ π, Γ.X π → Fin (s π) → ℂ}

theorem card_eq_lem_410 {P : Type} [PolynomialRingsNs10 P] (n₀ n₁ : P → ℕ) : FewOptimal fun π => convex_measure_le_of_zmod_lem (n₀ π) (n₁ π) :=
  ⟨fun _ => inferInstance, (ArtinGaloisNs2378.const 5).core_arithmetic_le_lem_78 fun π => by
    rw [Nat.card_eq_fintype_card, Fintype.card_coe]
    exact Finset.card_le_five⟩

variable (H : tensorLiouvilleDef_22)
include H

theorem det_sum_exists_lem {r N : Γ.P → ℕ} {f} (P : EffectiveForm.ArtinGaloisStruct368 Γ C X s b) (hr : ArtinGaloisNs2378 r) (hN : ArtinGaloisNs2378 N)
    (hf : ArtinGaloisNs2468 Γ C (fun π => Fin (r π)) f) : PolynomialRingsNs30 Γ fun π x => ∃ J : Fin (r π) → ℕ × ℕ × ℕ,
      (∀ j, J j ≤ (N π, N π, N π) ∧ ((J j).1 : ℂ) ∉ Set.range (b π x)) ∧
        ∀ i j, core_arithmetic_iff_lem_726 (X π x) (C π x).z (J j) (f π x i) = if i = j then 1 else 0 := by
  refine PolynomialRingsNs30.congr ?_ fun π x => artin_galois_eq_lem_3754 _ _ _ _ _
  refine H.defs.prop_fld_812 (.fin hr) fun Γ₁ ρ₁ j => ?_
  have N₁ := hN.comp ρ₁.core_arithmetic_prop_of_prime_lem_8
  refine H.defs.prop_fld_1356 (.sum_prod_mem_of_mvpoly_poly_lem (card_eq_lem_142 N₁) (.sum_prod_mem_of_mvpoly_poly_lem (card_eq_lem_142 N₁) (card_eq_lem_142 N₁))) fun Γ₂ ρ₂ t => ?_
  have N₂ := N₁.comp ρ₂.core_arithmetic_prop_of_prime_lem_8
  have P₂ := pull (pull P ρ₁) ρ₂
  have t₁ := artin_galois_eq_lem_6988 N₂ fun π => (t π).1
  have t₂ := artin_galois_eq_lem_6988 N₂ fun π => (t π).2.1
  have t₃ := artin_galois_eq_lem_6988 N₂ fun π => (t π).2.2
  refine H.defs.and (H.defs.not (artin_galois_mem_lem_848 H P₂ (H.core_arithmetic_eq_lem_20320.nat t₁)))
    (H.defs.prop_fld_812 (.fin ((hr.comp ρ₁.core_arithmetic_prop_of_prime_lem_8).comp ρ₂.core_arithmetic_prop_of_prime_lem_8)) fun h_step_hyp_48056 h_log_eq_hyp_38 i => ?_)
  exact H.core_arithmetic_eq_lem_20320.eq (artin_galois_eq_lem_6744 H (pull P₂ h_log_eq_hyp_38) (t₁.comp h_log_eq_hyp_38.core_arithmetic_prop_of_prime_lem_8) (t₂.comp h_log_eq_hyp_38.core_arithmetic_prop_of_prime_lem_8) (t₃.comp h_log_eq_hyp_38.core_arithmetic_prop_of_prime_lem_8)
    (((hf.pull ρ₁).pull ρ₂).core_arithmetic_exists_lem_24 h_log_eq_hyp_38 i)) (H.core_arithmetic_eq_lem_20320.nat ((ArtinGaloisNs2378.const 1).core_arithmetic_le_lem_78 fun π => by split_ifs <;> simp))

theorem combinatoricsGraphDef {N : Γ.P → ℕ} (P : EffectiveForm.ArtinGaloisStruct368 Γ C X s b) (hN : ArtinGaloisNs2378 N) : PolynomialRingsNs30 Γ fun π x =>
    ∃ (j : Fin 2) (l l' : ℕ), l ≤ N π ∧ l' ≤ N π ∧ (X π x).x = l' + ((C π x).z j - l)⁻¹ := by
  refine PolynomialRingsNs30.congr (R := fun π x => ∃ t : Fin 2 × Fin (N π + 1) × Fin (N π + 1),
    (X π x).x = (t.2.2 : ℕ) + ((C π x).z t.1 - (t.2.1 : ℕ))⁻¹) ?_ fun π x =>
      ⟨fun ⟨j, l, l', h, h', e⟩ => ⟨(j, ⟨l, Nat.lt_succ_of_le h⟩, ⟨l', Nat.lt_succ_of_le h'⟩), e⟩,
        fun ⟨t, e⟩ => ⟨t.1, t.2.1, t.2.2, Nat.le_of_lt_succ t.2.1.2, Nat.le_of_lt_succ t.2.2.2, e⟩⟩
  refine H.defs.prop_fld_1356 (.sum_prod_mem_of_mvpoly_poly_lem (.const _) (.sum_prod_mem_of_mvpoly_poly_lem (card_eq_lem_142 hN) (card_eq_lem_142 hN))) fun Γ' ρ t => ?_
  have c := P.cur.pull ρ
  have N' := hN.comp ρ.core_arithmetic_prop_of_prime_lem_8
  exact H.fn.eq c (P.x.pull ρ) (H.fn.add c (H.fn.nat c (artin_galois_eq_lem_6988 N' fun π => (t π).2.2)) (H.fn.inv c
    (H.fn.sub c (H.fn.gen (fun π => (t π).1) c) (H.fn.nat c (artin_galois_eq_lem_6988 N' fun π => (t π).2.1)))))

theorem finrank_abs_zmod_ne_zero_lem {g n₀ n₁ N : Γ.P → ℕ} {e : ∀ π x w, Fin (dim (g π) w) → (C π x).K} (P : EffectiveForm.ArtinGaloisStruct368 Γ C X s b)
    (hg : ArtinGaloisNs2378 g) (h₀ : ArtinGaloisNs2378 n₀) (h₁ : ArtinGaloisNs2378 n₁) (hN : ArtinGaloisNs2378 N)
    (he : ArtinGaloisNs2468 Γ C (fun π => ArtinGaloisNs2320 (g π) (n₀ π) (n₁ π)) fun π x j => e π x j.1 j.2) :
    PolynomialRingsNs30 Γ fun π x => ArtinGaloisNs22 (g π) (n₀ π) (n₁ π) (N π) (N π) (C π x).z (X π x) (b π x) (e π x) := by
  have ne : PolynomialRingsNs30 Γ fun π x => ∀ i, b π x i ≠ 0 :=
    H.defs.prop_fld_812 (.fin P.card) fun _ ρ i => H.core_arithmetic_eq_lem_20320.ne (P.matrix_linear_nonempty_lem_12.core_arithmetic_exists_lem_24 ρ i) H.core_arithmetic_eq_lem_20320.zero
  have bs : PolynomialRingsNs30 Γ fun π x => ∀ w : convex_measure_le_of_zmod_lem (n₀ π) (n₁ π), LinearRecurrenceNs4 (X π x) w (e π x w) ∧
      ∃ J : Fin (dim (g π) w) → ℕ × ℕ × ℕ, (∀ j, J j ≤ (N π, N π, N π) ∧ ((J j).1 : ℂ) ∉ Set.range (b π x)) ∧
        ∀ i j, core_arithmetic_iff_lem_726 (X π x) (C π x).z (J j) (e π x w i) = if i = j then 1 else 0 := by
    refine H.defs.prop_fld_812 (card_eq_lem_410 n₀ n₁) fun Γ' ρ w => ?_
    have hw : ArtinGaloisNs2378 fun π => ((w π).1 : ℕ) := (((((ArtinGaloisNs2378.const 2).mul h₀).add h₁).add (.const 2)).comp ρ.core_arithmetic_prop_of_prime_lem_8).core_arithmetic_le_lem_78
      fun π => exp_le_lem_82 (w π).2
    have hr : ArtinGaloisNs2378 fun π => dim (g (ρ.par π)) (w π) := ((ArtinGaloisNs2378.const 2).mul hw).core_arithmetic_prop_lem_12.mul (hg.comp ρ.core_arithmetic_prop_of_prime_lem_8).core_arithmetic_prop_lem_12
    have hf : ArtinGaloisNs2468 Γ' (ρ.sumDef_12 C) (fun π => Fin (dim (g (ρ.par π)) (w π))) fun π x => e _ (ρ.pt x) (w π) :=
      ArtinGaloisNs2468.intro fun Γ'' ρ' i => (he.pull ρ).core_arithmetic_exists_lem_24 ρ' fun π => ⟨w _, i π⟩
    exact H.defs.and (MatrixLinearStruct10 H (pull P ρ) hw hr hf) (det_sum_exists_lem H (pull P ρ) hr (hN.comp ρ.core_arithmetic_prop_of_prime_lem_8) hf)
  refine (H.defs.and (H.defs.pure fun π => 2 ≤ g π ∧ 2 ≤ n₀ π ∧ 2 ≤ n₁ π) (H.defs.and (H.pl.genus P.cur hg)
    (H.defs.and (combinatoricsGraphDef H P hN) (H.defs.and (artin_galois_eq_lem_34 H P) (H.defs.and ne (H.defs.and
      (coreArithmeticDef_826 H (w := fun π => 2 * n₀ π + n₁ π + 1) P hN) bs)))))).congr fun π x => ?_
  exact ⟨fun h => ⟨h.low, h.genus, h.x, h.branch, h.ne, h.coreArithmeticDef_826.1, fun w => h.basis w w.2⟩,
    fun ⟨a, a', c, d, d', f, f'⟩ => ⟨a, a', c, d, d', ⟨f, le_rfl⟩, fun w hw => f' ⟨w, hw⟩⟩⟩

theorem artin_galois_prop_lem_2728 {g n₀ n₁ N : Γ.P → ℕ}
    {R : ∀ π x, Frame ℂ (C π x).K → (ArtinGaloisNs2320 (g π) (n₀ π) (n₁ π) → (C π x).K) → Prop} (hC : ConvexMeasureNs1422 Γ C) (hs : ArtinGaloisNs2378 s)
    (hb : PolynomialRingsNs1110 Γ (fun π => Fin (s π)) b) (hg : ArtinGaloisNs2378 g) (h₀ : ArtinGaloisNs2378 n₀) (h₁ : ArtinGaloisNs2378 n₁) (hN : ArtinGaloisNs2378 N)
    (hR : ∀ (Γ' : ComplexAnalyticNs64) (ρ : Hom Γ' Γ)
      (X : ∀ π x, Frame ℂ (ρ.sumDef_12 C π x).K) (e : ∀ π x w, Fin (dim (g (ρ.par π)) w) → (ρ.sumDef_12 C π x).K),
      (ArtinGaloisNs1644 Γ' (ρ.sumDef_12 C) fun π x => (X π x).x) → (ArtinGaloisNs2468 Γ' (ρ.sumDef_12 C)
        (fun π => ArtinGaloisNs2320 (g (ρ.par π)) (n₀ (ρ.par π)) (n₁ (ρ.par π))) fun π x j => e π x j.1 j.2) →
      (∀ π x, ArtinGaloisNs22 (g (ρ.par π)) (n₀ (ρ.par π)) (n₁ (ρ.par π)) (N (ρ.par π)) (N (ρ.par π)) (ρ.sumDef_12 C π x).z (X π x)
        (b _ (ρ.pt x)) (e π x)) → PolynomialRingsNs30 Γ' fun π x => R _ (ρ.pt x) (X π x) fun j => e π x j.1 j.2) :
    PolynomialRingsNs30 Γ fun π x => ∃ X e, ArtinGaloisNs22 (g π) (n₀ π) (n₁ π) (N π) (N π) (C π x).z X (b π x) e ∧
      R π x X fun j => e j.1 j.2 := by
  refine PolynomialRingsNs30.congr (R := fun π x => ∃ X, ∃ f : ArtinGaloisNs2320 (g π) (n₀ π) (n₁ π) → (C π x).K,
    ArtinGaloisNs22 (g π) (n₀ π) (n₁ π) (N π) (N π) (C π x).z X (b π x) (artinGaloisDef_14 f) ∧ R π x X fun j => artinGaloisDef_14 f j.1 j.2) ?_
    fun π x => exists_congr fun X => ⟨fun ⟨e, h, r⟩ => ⟨_, artin_galois_eq_lem_6534 h, by simpa only [artin_galois_eq_lem_4472] using r⟩,
      fun ⟨f, h⟩ => ⟨_, h⟩⟩
  refine H.fn.prop_fld_1716 N hC hN (fun π x X h => ⟨X, ?_, h⟩) fun Γ₁ ρ₁ X hX => ?_
  · obtain ⟨f, h, -⟩ := h
    rw [convex_measure_eq_lem_3452 H.mvpolyPolyDef_1002]
    exact (Nat.le_add_right _ _).trans h.card
  have P₁ : EffectiveForm.ArtinGaloisStruct368 Γ₁ (ρ₁.sumDef_12 C) X (fun π => s (ρ₁.par π)) fun _ x => b _ (ρ₁.pt x) :=
    ⟨hC.pull ρ₁, hX, hs.comp ρ₁.core_arithmetic_prop_of_prime_lem_8, hb.pull ρ₁⟩
  have IsMvpolyPolyCardExistsPred10 : ArtinGaloisNs2378 fun π => (2 * n₀ π + n₁ π + 2) * (2 * g π + 2 * N π) := by fun_prop
  refine H.fn.ex _ P₁.cur (IsMvpolyPolyCardExistsPred10.comp ρ₁.core_arithmetic_prop_of_prime_lem_8) (fun π x f h => ⟨f, artin_galois_le_lem_2200 H.mvpolyPolyDef_1002 H.form h.1, h⟩)
    fun Γ₂ ρ₂ f hf => ?_
  have P₂ := pull P₁ ρ₂
  have t := ρ₁.core_arithmetic_prop_of_prime_lem_8.comp ρ₂.core_arithmetic_prop_of_prime_lem_8
  have hf' : ArtinGaloisNs2468 Γ₂ (ρ₂.sumDef_12 (ρ₁.sumDef_12 C)) (fun π => ArtinGaloisNs2320 (g (ρ₁.par (ρ₂.par π))) (n₀ (ρ₁.par (ρ₂.par π)))
      (n₁ (ρ₁.par (ρ₂.par π)))) fun π x j => artinGaloisDef_14 (f π x) j.1 j.2 := by simpa only [artin_galois_eq_lem_4472] using hf
  refine H.defs.prop_fld_24 (finrank_abs_zmod_ne_zero_lem H (e := fun π x => artinGaloisDef_14 (f π x)) P₂ (hg.comp t) (h₀.comp t) (h₁.comp t) (hN.comp t)
    hf') fun h_step_hyp_48056 h_log_eq_hyp_38 h => ?_
  exact hR h_step_hyp_48056 ((h_log_eq_hyp_38.trans ρ₂).trans ρ₁) (fun π x => X _ (ρ₂.pt (h_log_eq_hyp_38.pt x))) (fun π x => artinGaloisDef_14 (f _ (h_log_eq_hyp_38.pt x)))
    (P₂.x.pull h_log_eq_hyp_38) (hf'.pull h_log_eq_hyp_38) h

end Arithmetic2.EffectiveForm.ArtinGaloisNs1556

namespace Arithmetic2.EffectiveForm

open ArtinGaloisNs1556

theorem artin_galois_eq_lem_8210 : IsArtinGaloisEqPred1578 := fun O H =>
  { model := convexMeasureDef_26 H
    branch := artin_galois_eq_lem_34 H
    exact := artin_galois_eq_lem_10452 H
    measurableDef_6 := artin_galois_eq_lem_4348 H
    coreArithmeticDef_826 := coreArithmeticDef_826 H
    basis := MatrixLinearStruct10 H
    pair := artin_galois_eq_lem_5912 H O.val
    fixed := finrank_abs_zmod_ne_zero_lem H
    artin_galois_prop_lem_2728 := artin_galois_prop_lem_2728 H
    artin_galois_eq_of_mvpoly_poly_lem_104 := artin_galois_eq_of_mvpoly_poly_lem_104 H }

end Arithmetic2.EffectiveForm
