import Proofs.CoreArithmetic.SmoothCurveCoreArithmeticStruct160

noncomputable section

namespace Arithmetic2.SmoothCurve

open MilnorWood

open Module IntermediateField
open scoped LaurentSeries

theorem artin_galois_eq_lem_5608 {k : Type} [Field k] {μ : kˣ} {Φ : k⸨X⸩ ≃ₐ[k] k⸨X⸩}
    (h : Genus.IsCoeffEqZeroPred6 μ Φ) (y : k⸨X⸩) : (Φ y).order = y.order := by
  rcases eq_or_ne y 0 with rfl | hy
  · simp
  obtain ⟨h1, h2⟩ := h y.order y fun m hm => HahnSeries.coeff_eq_zero_of_lt_order hm
  exact (HahnSeries.order_le_of_coeff_ne_zero (h2 ▸ mul_ne_zero (Units.ne_zero _)
    (HahnSeries.coeff_order_eq_zero.not.2 hy))).antisymm (not_lt.1 fun hlt =>
      (map_ne_zero Φ).2 hy (HahnSeries.coeff_order_eq_zero.1 (h1 _ hlt)))

theorem artin_galois_eq_lem_7960 {k K : Type} [Field k] [Field K] [Algebra k K] (j : K →ₐ[k] k⸨X⸩) (a : k)
    (f : K) : j (a • f) = a • j f := by
  rw [Algebra.smul_def, map_mul, j.commutes, Genus.polynomial_rings_eq_lem_646]

theorem coeff_ne_zero_lem_4 {k K : Type} [Field k] [Field K] [Algebra k K] (x : K) : k⟮x⁻¹⟯ = k⟮x⟯ :=
  le_antisymm (adjoin_simple_le_iff.2 (inv_mem (mem_adjoin_simple_self k x)))
    (adjoin_simple_le_iff.2 (by simpa using inv_mem (mem_adjoin_simple_self k x⁻¹)))

theorem coeff_eq_lem_448 {k : Type} [Field k] {x : k⸨X⸩} (hx : x ≠ 0) :
    x⁻¹.order = -x.order ∧ x.coeff x.order * x⁻¹.coeff x⁻¹.order = 1 := by
  have h0 : x⁻¹ ≠ 0 := inv_ne_zero hx
  have e := HahnSeries.order_mul hx h0
  rw [mul_inv_cancel₀ hx, HahnSeries.order_one] at e
  refine ⟨by omega, ?_⟩
  have := HahnSeries.coeff_mul_order_add_order x x⁻¹
  rw [mul_inv_cancel₀ hx, ← e, HahnSeries.leadingCoeff_eq, HahnSeries.leadingCoeff_eq] at this
  simpa using this.symm

theorem finrank_ncard_exists_of_submodule_inj_lem {k V : Type} [Field k] [AddCommGroup V] [Module k V] (ι : V →+ k⸨X⸩)
    (hι : Function.Injective ι) (hs : ∀ (a : k) v, ι (a • v) = a • ι v) (W : Submodule k V)
    (h : {n : ℤ | ∃ v ∈ W, v ≠ 0 ∧ (ι v).order = n}.Finite) :
    FiniteDimensional k W ∧ finrank k W = {n : ℤ | ∃ v ∈ W, v ≠ 0 ∧ (ι v).order = n}.ncard := by
  generalize hn : {n : ℤ | ∃ v ∈ W, v ≠ 0 ∧ (ι v).order = n}.ncard = n
  induction n generalizing W with
  | zero =>
    obtain rfl : W = ⊥ := (Submodule.eq_bot_iff _).2 fun v core_arithmetic_eq_lem_15176 => by_contra fun h0 =>
      ((Set.ncard_eq_zero h).1 hn).subset ⟨v, core_arithmetic_eq_lem_15176, h0, rfl⟩
    exact ⟨inferInstance, finrank_bot k V⟩
  | succ n ih =>
    obtain ⟨_, ⟨w, hw, hw0, rfl⟩, artin_galois_exists_of_submodule_matrix_lem⟩ :=
      Set.exists_min_image _ id h (Set.nonempty_of_ncard_ne_zero (by omega))
    have ne : ∀ v ≠ 0, ι v ≠ 0 := fun v core_arithmetic_eq_lem_15176 h0 => core_arithmetic_eq_lem_15176 (hι (h0.trans ι.map_zero.symm))
    let l : V →ₗ[k] k :=
      { toFun := fun v => (ι v).coeff (ι w).order, map_add' := by simp, map_smul' := by simp [hs] }
    have hl : l w ≠ 0 := HahnSeries.coeff_order_eq_zero.not.2 (ne w hw0)
    have hS : {n : ℤ | ∃ v ∈ W ⊓ LinearMap.ker l, v ≠ 0 ∧ (ι v).order = n} =
        {n : ℤ | ∃ v ∈ W, v ≠ 0 ∧ (ι v).order = n} \ {(ι w).order} := by
      ext m
      constructor
      · rintro ⟨v, ⟨core_arithmetic_eq_lem_15176, hv'⟩, h0, rfl⟩
        exact ⟨⟨v, core_arithmetic_eq_lem_15176, h0, rfl⟩, fun e => ne v h0 (HahnSeries.coeff_order_eq_zero.1 (e ▸ hv'))⟩
      · rintro ⟨⟨v, core_arithmetic_eq_lem_15176, h0, rfl⟩, e⟩
        exact ⟨v, ⟨core_arithmetic_eq_lem_15176, HahnSeries.coeff_eq_zero_of_lt_order
          (lt_of_le_of_ne (artin_galois_exists_of_submodule_matrix_lem _ ⟨v, core_arithmetic_eq_lem_15176, h0, rfl⟩) (Ne.symm e))⟩, h0, rfl⟩
    obtain ⟨_, hf⟩ := ih (W ⊓ LinearMap.ker l) (hS ▸ h.sdiff) (by
      rw [hS, Set.ncard_sdiff_singleton_of_mem (by exact ⟨w, hw, hw0, rfl⟩), hn]; rfl)
    have hW : W = W ⊓ LinearMap.ker l ⊔ k ∙ w := by
      refine le_antisymm (fun v core_arithmetic_eq_lem_15176 => Submodule.mem_sup.2 ⟨v - (l v / l w) • w,
        Submodule.mem_inf.2 ⟨W.sub_mem core_arithmetic_eq_lem_15176 (W.smul_mem _ hw), ?_⟩, _,
        Submodule.smul_mem _ (l v / l w) (Submodule.mem_span_singleton_self w), by simp⟩)
        (sup_le inf_le_left ((Submodule.span_singleton_le_iff_mem _ _).2 hw))
      simp [hl]
    have key := Submodule.finrank_sup_add_finrank_inf_eq (W ⊓ LinearMap.ker l) (k ∙ w)
    rw [((Submodule.disjoint_span_singleton' hw0).2 fun e => hl (Submodule.mem_inf.1 e).2).eq_bot,
      finrank_bot, finrank_span_singleton hw0, hf, ← hW] at key
    exact ⟨hW ▸ inferInstance, key⟩

def submoduleDef_268 {k K : Type} [Field k] [Field K] [Algebra k K] (j : K →ₐ[k] k⸨X⸩) (d : ℕ) :
    Submodule k K where
  carrier := {f | MilnorWood.Field.IsArtinGaloisExistsPred56 j f ∧ ∀ n < -(d : ℤ), (j f).coeff n = 0}
  add_mem' := fun ha hb => ⟨fun P hP hz => add_mem (ha.1 P hP hz) (hb.1 P hP hz), fun n hn => by
    rw [map_add, HahnSeries.coeff_add, ha.2 n hn, hb.2 n hn, add_zero]⟩
  zero_mem' := ⟨fun P _ _ => zero_mem P, fun n _ => by rw [map_zero, HahnSeries.coeff_zero]⟩
  smul_mem' := fun a f hf => ⟨fun P hP hz => Algebra.smul_def a f ▸ mul_mem (hP a) (hf.1 P hP hz),
    fun n hn => by rw [artin_galois_eq_lem_7960, HahnSeries.coeff_smul, hf.2 n hn, smul_zero]⟩

theorem finrank_exists_lem_62 {k K : Type} [Field k] [Field K] [Algebra k K] {g : ℕ}
    (c : Genus.PolynomialRingsNs50.ConvexMeasureNs20) (j : K →ₐ[k] k⸨X⸩)
    (hP : ∀ y, y ∈ regularOff j ↔ ∃ f, MilnorWood.Field.IsArtinGaloisExistsPred56 j f ∧ j f = y)
    (hg : WittSubspaceWeightsNs4.CoreArithmeticEchelonNs g (regularOff j)) {d : ℕ} (hd : 2 * g ≤ d) :
    FiniteDimensional k (submoduleDef_268 j d) ∧ finrank k (submoduleDef_268 j d) + g = d + 1 ∧
      ∃ f ∈ submoduleDef_268 j d, Genus.CoreArithmeticEchelonNs2 d (j f) := by
  obtain ⟨C, hC, -, hr⟩ := (c.core_arithmetic_eq_lem_24118.val_fld_5536 k g _).1 hg.1 hg.2
  have hm : ∀ i ≥ 2 * g, C.f i ∈ regularOff j ∧ Genus.CoreArithmeticEchelonNs2 i (C.f i) :=
    fun i hi => ⟨hr ▸ Algebra.subset_adjoin ⟨i, rfl⟩, (c.core_arithmetic_eq_lem_24118.val_fld_5560 k g C hC).2.1 i hi⟩
  set G := {n : ℕ | ∀ f ∈ regularOff j, f.order ≠ -n}
  have hG : G ⊆ Set.Iic d := fun i hi => Set.mem_Iic.2 <| not_lt.1 fun hl => by
    obtain ⟨h1, h2, h3⟩ := hm i (hd.trans hl.le)
    have h0 : (C.f i).coeff (-i) ≠ 0 := h2 ▸ one_ne_zero
    exact hi _ h1 (le_antisymm (HahnSeries.order_le_of_coeff_ne_zero h0)
      ((HahnSeries.le_order_iff_forall (HahnSeries.ne_zero_of_coeff_ne_zero h0)).2 h3))
  have ho : {n : ℤ | ∃ v ∈ submoduleDef_268 j d, v ≠ 0 ∧ (j v).order = n} =
      (fun i : ℕ => -(i : ℤ)) '' (Set.Iic d \ G) := by
    ext n
    constructor
    · rintro ⟨v, core_arithmetic_eq_lem_15176, h0, rfl⟩
      have h1 := hg.1 _ ((hP _).2 ⟨v, core_arithmetic_eq_lem_15176.1, rfl⟩)
      have h2 := (HahnSeries.le_order_iff_forall ((map_ne_zero j).2 h0)).2 core_arithmetic_eq_lem_15176.2
      exact ⟨(-(j v).order).toNat, ⟨Set.mem_Iic.2 (by omega),
        fun H => H _ ((hP _).2 ⟨v, core_arithmetic_eq_lem_15176.1, rfl⟩) (by omega)⟩, by simp only; omega⟩
    · rintro ⟨i, ⟨hi, H⟩, rfl⟩
      obtain ⟨y, hy, h0, hn⟩ : ∃ y ∈ regularOff j, y ≠ 0 ∧ y.order = -i := by
        rcases i.eq_zero_or_pos with rfl | hi
        · exact ⟨1, one_mem _, one_ne_zero, by simp⟩
        by_contra! H'
        refine H fun y hy e => H' y hy ?_ e
        rintro rfl
        simp only [HahnSeries.order_zero] at e
        omega
      obtain ⟨f, hf, rfl⟩ := (hP y).1 hy
      have := Set.mem_Iic.1 hi
      exact ⟨f, ⟨hf, fun n h => HahnSeries.coeff_eq_zero_of_lt_order (by omega)⟩,
        (map_ne_zero j).1 h0, hn⟩
  obtain ⟨h1, h2⟩ := finrank_ncard_exists_of_submodule_inj_lem (j : K →+ k⸨X⸩) j.injective (artin_galois_eq_lem_7960 j)
    (submoduleDef_268 j d) (ho ▸ ((Set.finite_Iic d).subset Set.sdiff_subset).image _)
  refine ⟨h1, ?_, ?_⟩
  · have h3 : G.ncard = g := by rw [Set.ncard_def, hg.2]; rfl
    rw [h2.trans (congrArg _ ho),
      Set.ncard_image_of_injective _ fun a b h => by simpa using h, ← h3,
      Set.ncard_sdiff_add_ncard_of_subset hG (Set.finite_Iic d), Set.ncard_Iic_nat]
  · obtain ⟨f, hf, e⟩ := (hP _).1 (hm d hd).1
    exact ⟨f, ⟨hf, e ▸ (hm d hd).2.2⟩, e ▸ (hm d hd).2⟩

theorem artin_galois_eq_lem_3526 : IsMatrixLinearEqPred668 := by
  intro matrixMatrixDef_114 sd F K _ _ _ _ g w O j hO hg ht V φ hk
  obtain ⟨κ, L, _, _, _, ρ, hV, hon, hc, h_ideal_mem_hyp_64, hnc, IsPolyCoeffNatDegLePred6⟩ := hk
  let red : ∀ ψ : V, ρ ψ ∉ (algebraMap κ L).range → finrank κ⟮ρ ψ⟯ L = finrank F⟮ψ.1⟯ K →
      MilnorWood.Field.MatrixLinearNs112 F K g := fun ψ h1 h2 =>
    { w := w, O := O.toSubring, V := V, κ := κ, L := L, ρ := ρ, φ := ψ,
      mem := fun a => ⟨hO a, hV a⟩, combinatorics_graph_eq_lem_462 := hon, constants := hc, genus := ⟨hg, h_ideal_mem_hyp_64⟩,
      regular := ⟨h1, h2⟩ }
  have mvpoly_poly_ideal_ne_zero_lem_14 := matrixMatrixDef_114.regular F K g (red φ hnc IsPolyCoeffNatDegLePred6)
  have hz : ∀ f : V, ρ f = 0 ↔ V.valuation f.1 < 1 := mvpoly_poly_ideal_ne_zero_lem_14.2.1
  have zmodDef_48 : ∀ f : K, ∃ a : F, V.valuation f = V.valuation (algebraMap F K a) := mvpoly_poly_ideal_ne_zero_lem_14.2.2.1
  have h_step_hyp_39134 : ∀ a : F, algebraMap F K a ∈ V ↔ a ∈ O := fun a => (hV a).trans (hO a).symm
  have : Finite κ := mvpoly_poly_ideal_ne_zero_lem_14.1
  have h_ne_zero_hyp_34 : ρ φ ≠ 0 := fun h => hnc ⟨0, by rw [h, map_zero]⟩
  have h_step_hyp_6570 : V.valuation φ.1 = 1 :=
    le_antisymm ((V.valuation_le_one_iff _).2 φ.2) (not_lt.1 fun h => h_ne_zero_hyp_34 ((hz φ).2 h))
  have h_eventually_hyp_206 : φ.1 ≠ 0 := fun h => by simp [h] at h_step_hyp_6570
  have hinv : φ.1⁻¹ ∈ V := (V.valuation_le_one_iff _).1 (by rw [map_inv₀, h_step_hyp_6570, inv_one])
  let φ' : V := ⟨φ.1⁻¹, hinv⟩
  have h_le_hyp_10960 : ρ φ' = (ρ φ)⁻¹ := eq_inv_of_mul_eq_one_right (by
    rw [← map_mul, ← map_one ρ]; congr 1; exact Subtype.ext (mul_inv_cancel₀ h_eventually_hyp_206))
  have h_step_hyp_14948 : ρ φ' ∉ (algebraMap κ L).range := fun ⟨c, e⟩ =>
    hnc ⟨c⁻¹, by rw [map_inv₀, e, h_le_hyp_10960, inv_inv]⟩
  have h_finrank_le_hyp_42 : finrank κ⟮ρ φ'⟯ L = finrank F⟮φ'.1⟯ K := by
    rw [h_le_hyp_10960]
    show finrank κ⟮(ρ φ)⁻¹⟯ L = finrank F⟮φ.1⁻¹⟯ K
    rw [coeff_ne_zero_lem_4, coeff_ne_zero_lem_4]
    exact IsPolyCoeffNatDegLePred6
  obtain ⟨ψ, h1, h2, hfin⟩ : ∃ (ψ : V) (h1 : ρ ψ ∉ (algebraMap κ L).range)
      (h2 : finrank κ⟮ρ ψ⟯ L = finrank F⟮ψ.1⟯ K), (red ψ h1 h2).IsArtinGaloisPropPred j := by
    by_cases hA : 0 ≤ (j φ.1).order ∧ (j φ.1).coeff 0 ∈ O
    · exact ⟨φ, hnc, IsPolyCoeffNatDegLePred6, ht, hA.1, hA.2⟩
    refine ⟨φ', h_step_hyp_14948, h_finrank_le_hyp_42, ht, ?_⟩
    have hx : j φ.1 ≠ 0 := (map_ne_zero j).2 h_eventually_hyp_206
    obtain ⟨e1, e2⟩ := coeff_eq_lem_448 hx
    have hj' : j φ'.1 = (j φ.1)⁻¹ := map_inv₀ j _
    show 0 ≤ (j φ'.1).order ∧ (j φ'.1).coeff 0 ∈ O
    rw [hj']
    by_cases hneg : (j φ.1).order < 0
    · have hp : 0 < (j φ.1)⁻¹.order := by omega
      exact ⟨hp.le, by rw [HahnSeries.coeff_eq_zero_of_lt_order hp]; exact O.zero_mem⟩
    · have h0 : 0 ≤ (j φ.1).order := not_lt.1 hneg
      have hc0 : (j φ.1).coeff 0 ∉ O := fun h => hA ⟨h0, h⟩
      have coeff_ne_zero_of_val_lem : (j φ.1).coeff 0 ≠ 0 := fun h => hc0 (h ▸ O.zero_mem)
      have ho : (j φ.1).order = 0 := le_antisymm (HahnSeries.order_le_of_coeff_ne_zero coeff_ne_zero_of_val_lem) h0
      rw [ho, neg_zero] at e1
      rw [ho, e1] at e2
      refine ⟨e1.ge, ?_⟩
      rw [eq_inv_of_mul_eq_one_right e2]
      exact (O.mem_or_inv_mem _).resolve_left hc0
  obtain ⟨μ, Φ, τ, j', hΦ, hτ, hj', h_exp_le_hyp_114⟩ : ∃ (μ : Fˣ) (Φ : F⸨X⸩ ≃ₐ[F] F⸨X⸩) (τ : O.toSubring →+* κ)
      (j' : L →ₐ[κ] κ⸨X⸩), Genus.IsCoeffEqZeroPred6 μ Φ ∧ Function.Surjective τ ∧ (∃ t, (j' t).order = 1) ∧
      ∀ f : V, MilnorWood.Field.IsArtinGaloisExistsPred56 j f.1 → MilnorWood.Field.IsArtinGaloisExistsPred56 j' (ρ f) ∧
        ∃ y : (O.toSubring)⸨X⸩, y.map O.toSubring.subtype = Φ (j f.1) ∧ y.map τ = j' (ρ f) :=
    matrixMatrixDef_114.expansion F K g (red ψ h1 h2) j hfin
  have : IsLocalRing O.toSubring := inferInstanceAs (IsLocalRing O)
  have det_exists_lem_30 : ∀ b : O.toSubring, τ b ≠ 0 → (b : F)⁻¹ ∈ O := fun b hb => by
    have hu : IsUnit b := by
      by_contra h
      exact hb (((IsLocalRing.ker_eq_maximalIdeal τ hτ).symm ▸
        (IsLocalRing.mem_maximalIdeal b).2 h : b ∈ RingHom.ker τ))
    obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := hu.exists_right_inv
    have e : (b : F) * v = 1 := by exact_mod_cast congrArg Subtype.val core_arithmetic_eq_lem_15176
    rw [← eq_inv_of_mul_eq_one_right e]
    exact v.2
  have matrix_linear_eq_lem_10524 : ∀ (f : K) (a : F) n, (Φ (j (a • f))).coeff n = a * (Φ (j f)).coeff n := fun f a n => by
    rw [artin_galois_eq_lem_7960, Genus.core_arithmetic_eq_lem_21502, Genus.polynomial_rings_eq_lem_646,
      Genus.matrix_linear_le_lem_1900, HahnSeries.coeff_single_zero_mul]
  have h_step_hyp_40776 : ∀ (f : V) (y : (O.toSubring)⸨X⸩), y.map O.toSubring.subtype = Φ (j f.1) →
      ∀ n, (y.coeff n : F) = (Φ (j f.1)).coeff n := fun f y hy n => by
    rw [← hy, HahnSeries.map_coeff]
    rfl
  refine ⟨μ, Φ, hΦ, fun f hf => ⟨fun h_cont_hyp_40 n => ?_, fun hc1 => ?_⟩, fun n hn => ?_⟩
  · obtain ⟨-, y, hy, -⟩ := h_exp_le_hyp_114 ⟨f, h_cont_hyp_40⟩ hf
    rw [← h_step_hyp_40776 _ y hy n]
    exact (hO _).1 (y.coeff n).2
  · by_contra h_cont_hyp_40
    have core_arithmetic_eq_zero_lem_46 : f ≠ 0 := fun h => h_cont_hyp_40 (h ▸ V.zero_mem)
    obtain ⟨a, ha⟩ := zmodDef_48 f
    have ha0 : a ≠ 0 := by
      rintro rfl
      rw [map_zero, map_zero, map_eq_zero] at ha
      exact core_arithmetic_eq_zero_lem_46 ha
    have h_mem_hyp_1278 : a ∉ O := fun h => h_cont_hyp_40 ((V.valuation_le_one_iff f).1
      (ha.trans_le ((V.valuation_le_one_iff _).2 ((h_step_hyp_39134 a).2 h))))
    have hb : a⁻¹ ∈ O := (O.mem_or_inv_mem a).resolve_left h_mem_hyp_1278
    have h_step_hyp_26740 : V.valuation (a⁻¹ • f) = 1 := by
      rw [Algebra.smul_def, map_mul, ha, map_inv₀, map_inv₀, inv_mul_cancel₀]
      exact (map_ne_zero _).2 ((map_ne_zero _).2 ha0)
    have h_le_hyp_3440 : a⁻¹ • f ∈ V := (V.valuation_le_one_iff _).1 h_step_hyp_26740.le
    have h_step_hyp_27656 : MilnorWood.Field.IsArtinGaloisExistsPred56 j (a⁻¹ • f) := fun P hP hz' => by
      rw [Algebra.smul_def]
      exact mul_mem (hP _) (hf P hP hz')
    obtain ⟨-, y, hy, hy'⟩ := h_exp_le_hyp_114 ⟨_, h_le_hyp_3440⟩ h_step_hyp_27656
    have h_step_hyp_2296 : τ ⟨a⁻¹, hb⟩ = 0 := by
      by_contra H
      exact h_mem_hyp_1278 (by simpa using det_exists_lem_30 _ H)
    have witt_subspace_eq_zero_lem_174 : j' (ρ ⟨_, h_le_hyp_3440⟩) = 0 := by
      rw [← hy']
      ext n
      have e2 : y.coeff n = ⟨a⁻¹, hb⟩ * ⟨_, (hO _).2 (hc1 n)⟩ := Subtype.ext (by
        rw [h_step_hyp_40776 _ y hy n]
        exact matrix_linear_eq_lem_10524 f a⁻¹ n)
      rw [HahnSeries.map_coeff, e2, map_mul, h_step_hyp_2296, zero_mul]
      rfl
    exact ((hz ⟨_, h_le_hyp_3440⟩).1 ((map_eq_zero j').1 witt_subspace_eq_zero_lem_174)).ne h_step_hyp_26740
  · have c := matrixMatrixDef_114.cells
    have hPK := (matrixMatrixDef_114.prime_abs_eq_lem F K g j hg ht).1
    have hPL := (matrixMatrixDef_114.prime_abs_eq_lem κ L g j' h_ideal_mem_hyp_64 hj').1
    obtain ⟨hfK, eK, -⟩ := finrank_exists_lem_62 c j hPK (matrixMatrixDef_114.card_le_of_prime_lem_16 F K g j hg ht).1 hn
    obtain ⟨_, eL, z, h_mem_hyp_3538, hm⟩ :=
      finrank_exists_lem_62 c j' hPL (matrixMatrixDef_114.card_le_of_prime_lem_16 κ L g j' h_ideal_mem_hyp_64 hj').1 hn
    obtain ⟨W, hW, hdim⟩ : ∃ W : Submodule κ L,
        (W : Set L) = ρ '' {f : V | f.1 ∈ submoduleDef_268 j n} ∧
          finrank κ W = finrank F (submoduleDef_268 j n) :=
      matrixMatrixDef_114.val_fld_3368 F K g (red ψ h1 h2) _ hfK
    have low : ∀ {f : V} {y : (O.toSubring)⸨X⸩}, f.1 ∈ submoduleDef_268 j n →
        y.map O.toSubring.subtype = Φ (j f.1) → ∀ m < -(n : ℤ), y.coeff m = 0 :=
      fun hf hy m hm => Subtype.ext ((h_step_hyp_40776 _ _ hy m).trans ((hΦ _ _ hf.2).1 m hm))
    have key : W = submoduleDef_268 j' n := by
      refine Submodule.eq_of_le_of_finrank_eq (fun x hx => ?_) (by omega)
      obtain ⟨f, hf, rfl⟩ := hW.le hx
      obtain ⟨h, y, hy, hy'⟩ := h_exp_le_hyp_114 f hf.1
      exact ⟨h, fun m hm => by rw [← hy', HahnSeries.map_coeff, low hf hy m hm, map_zero]⟩
    obtain ⟨f, hf, rfl⟩ := hW.le (key.ge h_mem_hyp_3538)
    obtain ⟨-, y, hy, hy'⟩ := h_exp_le_hyp_114 f hf.1
    have hτ1 : τ (y.coeff (-(n : ℤ))) = 1 := by rw [← HahnSeries.map_coeff, hy', hm.1]
    have hb := det_exists_lem_30 _ (by rw [hτ1]; exact one_ne_zero)
    have polynomial_rings_eq_lem_496 : (y.coeff (-(n : ℤ)) : F) ≠ 0 := fun h => by
      have e : y.coeff (-(n : ℤ)) = 0 := Subtype.ext h
      rw [e, map_zero] at hτ1
      exact zero_ne_one hτ1
    set b : F := (y.coeff (-(n : ℤ)) : F)⁻¹
    have h_cont_hyp_40 : b • f.1 ∈ V := by
      rw [Algebra.smul_def]
      exact mul_mem ((h_step_hyp_39134 b).2 hb) f.2
    have hoff : MilnorWood.Field.IsArtinGaloisExistsPred56 j (b • f.1) := fun P hP hz' => by
      rw [Algebra.smul_def]
      exact mul_mem (hP _) (hf.1 P hP hz')
    let f₂ : V := ⟨b • f.1, h_cont_hyp_40⟩
    have norm_le_lem_26 : ∀ m, (Φ (j f₂.1)).coeff m = b * (y.coeff m : F) := fun m => by
      show (Φ (j (b • f.1))).coeff m = _
      rw [matrix_linear_eq_lem_10524, h_step_hyp_40776 _ y hy m]
    have h_lt_hyp_1750 : ∀ m < -(n : ℤ), (Φ (j f₂.1)).coeff m = 0 := fun m hm => by
      rw [norm_le_lem_26, low hf hy m hm]
      simp
    have h_eq_hyp_8274 : (Φ (j f₂.1)).coeff (-(n : ℤ)) = 1 := by
      rw [norm_le_lem_26]
      exact inv_mul_cancel₀ polynomial_rings_eq_lem_496
    have hne2 : (Φ (j f₂.1)).coeff (-(n : ℤ)) ≠ 0 := h_eq_hyp_8274 ▸ one_ne_zero
    have h_eq_hyp_3662 : (Φ (j f₂.1)).order = -(n : ℤ) := le_antisymm
      (HahnSeries.order_le_of_coeff_ne_zero hne2)
      ((HahnSeries.le_order_iff_forall (HahnSeries.ne_zero_of_coeff_ne_zero hne2)).2 h_lt_hyp_1750)
    refine ⟨f₂, hoff, h_eq_hyp_3662, by rw [HahnSeries.leadingCoeff_eq, h_eq_hyp_3662, h_eq_hyp_8274], fun core_arithmetic_le_lem_1142 => ?_⟩
    obtain ⟨h_step_hyp_20590, y₂, hy₂, h_le_hyp_9840⟩ := h_exp_le_hyp_114 f₂ hoff
    have h_step_hyp_45390 : ∀ m, (y₂.coeff m : F) = (Φ (j f₂.1)).coeff m := h_step_hyp_40776 _ _ hy₂
    have hc3 : ∀ m, (j' (ρ f₂)).coeff m = τ (y₂.coeff m) := fun m => by
      rw [← h_le_hyp_9840, HahnSeries.map_coeff]
    have h_lt_hyp_1846 : ∀ m < -(n : ℤ), (j' (ρ f₂)).coeff m = 0 := fun m hm => by
      rw [hc3, show y₂.coeff m = 0 from Subtype.ext ((h_step_hyp_45390 m).trans (h_lt_hyp_1750 m hm)), map_zero]
    have h_coeff_eq_hyp_54 : (j' (ρ f₂)).coeff (-(n : ℤ)) = 1 := by
      rw [hc3, show y₂.coeff (-(n : ℤ)) = 1 from Subtype.ext ((h_step_hyp_45390 _).trans h_eq_hyp_8274), map_one]
    have h_coeff_ne_zero_hyp_16 : (j' (ρ f₂)).coeff (-(n : ℤ)) ≠ 0 := h_coeff_eq_hyp_54 ▸ one_ne_zero
    have h_eq_hyp_9640 : (j' (ρ f₂)).order = -(n : ℤ) := le_antisymm
      (HahnSeries.order_le_of_coeff_ne_zero h_coeff_ne_zero_hyp_16)
      ((HahnSeries.le_order_iff_forall (HahnSeries.ne_zero_of_coeff_ne_zero h_coeff_ne_zero_hyp_16)).2 h_lt_hyp_1846)
    have h_step_hyp_59702 : (j f₂.1).order = -(n : ℤ) := (artin_galois_eq_lem_5608 hΦ _).symm.trans h_eq_hyp_3662
    obtain ⟨matrix_linear_mem_lem_1702, h_finrank_le_hyp_120, -⟩ := sd κ L g j' h_ideal_mem_hyp_64 hj' (ρ f₂) n h_step_hyp_20590 h_eq_hyp_9640 core_arithmetic_le_lem_1142
    obtain ⟨-, h_det_mem_hyp, -⟩ := sd F K g j hg ht f₂.1 n hoff h_step_hyp_59702 core_arithmetic_le_lem_1142
    exact ⟨⟨κ, L, inferInstance, inferInstance, inferInstance, ρ, hV, hon, hc, h_ideal_mem_hyp_64,
      fun ⟨c', e⟩ => matrix_linear_mem_lem_1702 (e ▸ isAlgebraic_algebraMap c'), h_finrank_le_hyp_120.trans h_det_mem_hyp.symm⟩, hoff,
      by rw [h_step_hyp_59702]; omega⟩

end Arithmetic2.SmoothCurve
