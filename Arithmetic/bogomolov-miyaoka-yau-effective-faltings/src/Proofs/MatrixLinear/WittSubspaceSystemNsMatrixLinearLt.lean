import Proofs.ArtinGalois.ArtinGaloisNs2CoreArithmeticPred12
import Proofs.ArtinGalois.ArtinGaloisNs2Le4

noncomputable section

namespace Arithmetic2.Parshin.ArtinGaloisNs2.WittSubspaceSystemNs

open Module CoreArithmeticNs3662
open scoped NNReal Classical Matrix

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] {ρ r : ℕ} {t : Ω}

theorem matrix_linear_lt_lem_356 (e e' : Fin ρ → Ω) : up F (e + e') = up F e + up F e' := by
  ext <;> simp [up]

theorem matrix_lt_lem_112 (c : Ω) (e : Fin ρ → Ω) : up F (c • e) = algebraMap Ω F c • up F e := by
  ext <;> simp [up, Algebra.smul_def]

theorem tensor_liouville_eq_lem_944 : up F (0 : Fin ρ → Ω) = 0 := by
  ext <;> simp [up]

def prods_2 (d : Finset (MatrixLinearBaseNs Ω F ρ)) : Finset F := (d ×ˢ d).image fun p => p.1.g.2 * p.2.s

def sum_mem_of_val_lem (E : Ext Ω F ρ r) (d : Finset (MatrixLinearBaseNs Ω F ρ)) : Finset (F × F) :=
  (d ×ˢ d).image fun p => p.1.s • matrixDef_2 E.a E.X.D p.2.φ

theorem abs_exists_lem_512 (E : Ext Ω F ρ r) (d : Finset (MatrixLinearBaseNs Ω F ρ)) :
    (sum_mem_of_val_lem E d : Set (F × F)) = {ω | ∃ i' ∈ d, ∃ i'' ∈ d, ω = i'.s • matrixDef_2 E.a E.X.D i''.φ} := by
  ext ω
  simp only [sum_mem_of_val_lem, Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_product, Prod.exists,
    Set.mem_ofPred_eq]
  constructor
  · rintro ⟨a, b, ⟨ha, hb⟩, rfl⟩
    exact ⟨a, ha, b, hb, rfl⟩
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨a, b, ⟨ha, hb⟩, rfl⟩

omit [Field Ω] [Algebra Ω F] in
theorem val_eq_lem_232 (V : ValuationSubring F) {d : Finset (MatrixLinearBaseNs Ω F ρ)} (hd : d.Nonempty) :
    (prods_2 d).sup V.valuation = sumDef_8 d V * mvpoly_poly_ideal_mem_lem_34 d V := by
  obtain ⟨i, hi, hi'⟩ := d.exists_mem_eq_sup hd fun i => V.valuation i.g.2
  obtain ⟨j, hj, hj'⟩ := d.exists_mem_eq_sup hd fun i => V.valuation i.s
  have e1 : sumDef_8 d V = V.valuation i.g.2 := hi'
  have e2 : mvpoly_poly_ideal_mem_lem_34 d V = V.valuation j.s := hj'
  rw [prods_2, Finset.sup_image, e1, e2]
  refine le_antisymm (Finset.sup_le fun p hp => ?_) ?_
  · rw [Finset.mem_product] at hp
    simp only [Function.comp_apply, map_mul]
    exact mul_le_mul' (hi' ▸ Finset.le_sup (f := fun i => V.valuation i.g.2) hp.1)
      (hj' ▸ Finset.le_sup (f := fun i => V.valuation i.s) hp.2)
  · rw [← map_mul]
    exact Finset.le_sup (f := V.valuation ∘ fun p : MatrixLinearBaseNs Ω F ρ × MatrixLinearBaseNs Ω F ρ => p.1.g.2 * p.2.s) (b := (i, j))
      (Finset.mem_product.2 ⟨hi, hj⟩)

theorem artin_galois_mem_lem_1134 {V : ValuationSubring F} {U : Submodule V (IsMultiplicativeSpectrumPoint F ρ)} {u : F} (hu : u ≠ 0)
    (hU : ∀ j, u • up F (Pi.single j (1 : Ω)) ∈ U) (v : Fin ρ → F) (core_arithmetic_eq_lem_15176 : ∀ j, v j / u ∈ V) :
    ((v, 0) : IsMultiplicativeSpectrumPoint F ρ) ∈ U := by
  have e : ((v, 0) : IsMultiplicativeSpectrumPoint F ρ) = ∑ j, (v j / u) • (u • up F (Pi.single j (1 : Ω))) := by
    refine Prod.ext (funext fun l => ?_) ?_
    · rw [Prod.fst_sum, Finset.sum_apply]
      simp [up, Pi.single_apply]
      field_simp
    · rw [Prod.snd_sum]
      simp [up]
  rw [e]
  exact U.sum_mem fun j _ => matrix_linear_mem_lem_2108 (core_arithmetic_eq_lem_15176 j) (hU j)

theorem schemes_curves_iff_lem_34 {b₀ : Valuation Ω ℝ≥0} {d : Finset (MatrixLinearBaseNs Ω F ρ)} {V : ValuationSubring F}
    (hV : ∀ a, algebraMap Ω F a ∈ V)
    (hadm : (∃ i ∈ d, i.c ≠ 0) ∧ Submodule.span Ω (sum_eq_lem_1098 d : Set (Fin ρ → Ω)) = ⊤)
    {U : Submodule V (IsMultiplicativeSpectrumPoint F ρ)} (u : F) (hU : ∀ e ∈ core_arithmetic_mem_lem_4 b₀ d, u • up F e ∈ U) (e : Fin ρ → Ω) :
    u • up F e ∈ U := by
  obtain ⟨⟨i₀, hi₀, hc₀⟩, mvpoly_poly_submodule_exists_lem_6⟩ := hadm
  obtain ⟨m, hm, hmax⟩ :=
    (d.filter fun i => i.c ≠ 0).exists_max_image (fun i => b₀ i.c) ⟨i₀, by simp [hi₀, hc₀]⟩
  rw [Finset.mem_filter] at hm
  have hm0 : b₀ m.c ≠ 0 := (Valuation.ne_zero_iff b₀).2 hm.2
  have hb : ∀ v ∈ sum_eq_lem_1098 d, m.c⁻¹ • v ∈ core_arithmetic_mem_lem_4 b₀ d := by
    intro v core_arithmetic_eq_lem_15176 i hi
    by_cases hci : i.c = 0
    · simp [hci]
    · have hle : b₀ (i.c * m.c⁻¹) ≤ 1 := by
        rw [← div_eq_mul_inv, map_div₀, div_le_one₀ (pos_iff_ne_zero.2 hm0)]
        exact hmax i (by simp [hi, hci])
      rw [smul_smul]
      exact Submodule.smul_mem _ (⟨_, hle⟩ : b₀.integer) (Submodule.subset_span core_arithmetic_eq_lem_15176)
  have he : e ∈ Submodule.span Ω (sum_eq_lem_1098 d : Set (Fin ρ → Ω)) := mvpoly_poly_submodule_exists_lem_6 ▸ Submodule.mem_top
  induction he using Submodule.span_induction with
  | mem v core_arithmetic_eq_lem_15176 =>
    have e1 : u • up F v = algebraMap Ω F m.c • (u • up F (m.c⁻¹ • v)) := by
      rw [matrix_lt_lem_112, smul_comm u, smul_smul, ← map_mul, mul_inv_cancel₀ hm.2, map_one, one_smul]
    rw [e1]
    exact matrix_linear_mem_lem_2108 (hV _) (hU _ (hb v core_arithmetic_eq_lem_15176))
  | zero => rw [tensor_liouville_eq_lem_944, smul_zero]; exact U.zero_mem
  | add x y _ _ hx hy => rw [matrix_linear_lt_lem_356, smul_add]; exact U.add_mem hx hy
  | smul c x _ hx => rw [matrix_lt_lem_112, smul_comm]; exact matrix_linear_mem_lem_2108 (hV c) hx


theorem matrix_linear_mem_lem_2302 (mvpolyPolySumDef_62 : ArtinGaloisStruct332 L t) (hs : CoreArithmeticNs12.CoreArithmeticNs48) {W : Type} [AddCommGroup W] [Module F W]
    (G : Finset W) (w : W) (h : ∀ V : ValuationSubring F, (∀ a, algebraMap Ω F a ∈ V) → w ∈ polynomial_rings_ne_zero_of_matrix_abs_lem G V) :
    WittSubspaceNs266 fun b : ArtinGaloisDefsNs6 L t => ∀ V : ValuationSubring F, MatrixLinearNs622 b.1 V → w ∈ polynomial_rings_ne_zero_of_matrix_abs_lem G V := by
  obtain ⟨A, hA⟩ := hs Ω F W G w h
  refine matrix_linear_eq_lem_9138 (artin_galois_ne_zero_lem_380 mvpolyPolySumDef_62 A) fun b hb V hV => ?_
  simpa using hA V 1 V.one_mem fun a ha => by simpa using hV a (hb a ha).1

theorem matrix_linear_mem_of_submodule_lem_88 {b₀ : Valuation Ω ℝ≥0} {E : Ext Ω F ρ r} {d : Finset (MatrixLinearBaseNs Ω F ρ)} {V : ValuationSubring F}
    (hV : ∀ a, algebraMap Ω F a ∈ V)
    (hadm : (∃ i ∈ d, i.c ≠ 0) ∧ Submodule.span Ω (sum_eq_lem_1098 d : Set (Fin ρ → Ω)) = ⊤) (hf : ConvexMeasureNs1206 t E b₀ d V)
    {i : MatrixLinearBaseNs Ω F ρ} (hi : i ∈ d) (j : Fin ρ) : i.s • up F (Pi.single j (1 : Ω)) ∈ polynomial_rings_ne_zero_of_matrix_abs_lem (subsetLogPrice d) V := by
  obtain ⟨u, x, σ, hu, -, -, hvu, -, ⟨p, -, -, w, h_mem_hyp_2074⟩, -⟩ := hf
  have hmem : u • up F (Pi.single j (1 : Ω)) ∈ Submodule.span V (subsetLogPrice d : Set (IsMultiplicativeSpectrumPoint F ρ)) := by
    rw [h_mem_hyp_2074]
    exact schemes_curves_iff_lem_34 hV hadm u (fun e he => Submodule.subset_span (.inl ⟨e, he, rfl⟩)) _
  have hc : i.s / u ∈ V := (val_le_lem_4 V hu).1 (hvu ▸ Finset.le_sup (f := fun i => V.valuation i.s) hi)
  have e : i.s • up F (Pi.single j (1 : Ω)) = (i.s / u) • (u • up F (Pi.single j (1 : Ω))) := by
    rw [smul_smul, div_mul_cancel₀ _ hu]
  rw [e]
  exact matrix_linear_mem_lem_2108 hc hmem

theorem matrix_linear_mem_of_val_lem_8 {b₀ : Valuation Ω ℝ≥0} {E : Ext Ω F ρ r} {d : Finset (MatrixLinearBaseNs Ω F ρ)} {V : ValuationSubring F}
    (hV : ∀ a, algebraMap Ω F a ∈ V) (hd : d.Nonempty) (hf : ConvexMeasureNs1206 t E b₀ d V)
    (hc : sumDef_8 d V ^ 3 * absDef_436 t E V = mvpoly_poly_ideal_mem_lem_34 d V ^ 3 * E.l.sup V.valuation) {k k' : MatrixLinearBaseNs Ω F ρ} (hk : k ∈ d)
    (hk' : k' ∈ d) (j : Fin ρ) : k'.g.2 * k.g.1 j - k.g.2 * k'.g.1 j ∈ polynomial_rings_ne_zero_of_matrix_abs_lem (prods_2 d) V := by
  obtain ⟨u, x, σ, hu, hx, hσ, hvu, hxV, ⟨p, -, -, w, h_mem_hyp_2074⟩, h_step_hyp_36490⟩ := hf
  have h_step_hyp_57022 : absDef_436 t E V ≠ 0 := by
    simp only [absDef_436]
    exact pow_ne_zero _ (ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_left _ _)))
  have hx0 : V.valuation x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
  have h_step_hyp_21166 : V.valuation σ = V.valuation x * sumDef_8 d V := by
    refine MatrixLinearNs1896.artin_galois_iff_lem_14 (n := 3) (by norm_num) (mul_right_cancel₀ h_step_hyp_57022 ?_)
    rw [h_step_hyp_36490, mul_pow, mul_assoc, hc, map_mul, mul_pow, hvu, mul_assoc]
  have key : ∀ h ∈ Submodule.span V ((fun e => u • up F e) '' core_arithmetic_mem_lem_4 b₀ d ∪ {(u / x) • up F p, (w, σ)}),
      V.valuation h.2 ≤ V.valuation σ ∧ ∀ j, V.valuation (h.1 j - h.2 / σ * w j) ≤ V.valuation (u / x) := by
    have h_step_hyp_61118 : u / x ≠ 0 := div_ne_zero hu hx
    intro h hh
    induction hh using Submodule.span_induction with
    | mem h hh =>
      rcases hh with ⟨e, -, rfl⟩ | hh
      · refine ⟨by simp [up], fun j => (val_le_lem_4 V h_step_hyp_61118).2 ?_⟩
        have : ((u • up F e).1 j - (u • up F e).2 / σ * w j) / (u / x) = x * algebraMap Ω F (e j) := by
          simp [up]
          field_simp
        rw [this]
        exact V.mul_mem _ _ hxV (hV _)
      · rcases hh with rfl | rfl
        · refine ⟨by simp [up], fun j => (val_le_lem_4 V h_step_hyp_61118).2 ?_⟩
          have : (((u / x) • up F p).1 j - ((u / x) • up F p).2 / σ * w j) / (u / x) = algebraMap Ω F (p j) := by
            simp [up]
            field_simp
          rw [this]
          exact hV _
        · exact ⟨le_rfl, fun j => by simp [div_self hσ]⟩
    | zero => simp
    | add h h' _ _ ih ih' =>
      refine ⟨(V.valuation.map_add _ _).trans (max_le ih.1 ih'.1), fun j => ?_⟩
      have e : (h + h').1 j - (h + h').2 / σ * w j = (h.1 j - h.2 / σ * w j) + (h'.1 j - h'.2 / σ * w j) := by
        simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]
        ring
      rw [e]
      exact (V.valuation.map_add _ _).trans (max_le (ih.2 j) (ih'.2 j))
    | smul c h _ ih =>
      have hc1 : V.valuation (c : F) ≤ 1 := V.valuation_le_one c
      refine ⟨?_, fun j => ?_⟩
      · change V.valuation ((c : F) * h.2) ≤ _
        rw [map_mul]
        exact mul_le_of_le_one_of_le hc1 ih.1
      · have e : (c • h).1 j - (c • h).2 / σ * w j = (c : F) * (h.1 j - h.2 / σ * w j) := by
          change (c : F) * h.1 j - (c : F) * h.2 / σ * w j = _
          ring
        rw [e, map_mul]
        exact mul_le_of_le_one_of_le hc1 (ih.2 j)
  have artin_galois_eq_lem_8704 : ∀ k ∈ d, k.g ∈ Submodule.span V ((fun e => u • up F e) '' core_arithmetic_mem_lem_4 b₀ d ∪ {(u / x) • up F p, (w, σ)}) :=
    fun k hk => h_mem_hyp_2074 ▸ Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hk))
  obtain ⟨h1, h2⟩ := key _ (artin_galois_eq_lem_8704 k hk)
  obtain ⟨h_eq_hyp_8490, h2'⟩ := key _ (artin_galois_eq_lem_8704 k' hk')
  refine (val_iff_lem_346 V (prods_2 d) _).2 ?_
  have e : k'.g.2 * k.g.1 j - k.g.2 * k'.g.1 j =
      k'.g.2 * (k.g.1 j - k.g.2 / σ * w j) - k.g.2 * (k'.g.1 j - k'.g.2 / σ * w j) := by
    ring
  have hb : V.valuation σ * V.valuation (u / x) = sumDef_8 d V * mvpoly_poly_ideal_mem_lem_34 d V := by
    rw [h_step_hyp_21166, map_div₀, hvu, mul_assoc, mul_comm (V.valuation x), mul_assoc, div_mul_cancel₀ _ hx0]
  rw [val_eq_lem_232 V hd, e, ← hb]
  refine (V.valuation.map_sub _ _).trans (max_le ?_ ?_) <;> rw [map_mul]
  · exact mul_le_mul' h_eq_hyp_8490 (h2 j)
  · exact mul_le_mul' h1 (h2' j)

theorem matrix_linear_prop_of_val_abs_lem {b : Valuation Ω ℝ≥0} {E : Ext Ω F ρ r} {d : Finset (MatrixLinearBaseNs Ω F ρ)} {V : ValuationSubring F}
    (hV : MatrixLinearNs622 b V) (hd : d.Nonempty) (hball : core_arithmetic_mem_lem_4 b d = {v | ∀ j, b (v j) ≤ 1}) (artin_galois_eq_lem_9628 : mvpoly_poly_ideal_mem_lem_34 d V ≠ 0)
    (hsg : sumDef_8 d V ≠ 0) (hc : sumDef_8 d V ^ 3 * absDef_436 t E V = mvpoly_poly_ideal_mem_lem_34 d V ^ 3 * E.l.sup V.valuation)
    (ha : ∀ i ∈ d, ∀ j, i.s • up F (Pi.single j (1 : Ω)) ∈ polynomial_rings_ne_zero_of_matrix_abs_lem (subsetLogPrice d) V)
    (hm : ∀ k ∈ d, ∀ k' ∈ d, ∀ j, k'.g.2 * k.g.1 j - k.g.2 * k'.g.1 j ∈ polynomial_rings_ne_zero_of_matrix_abs_lem (prods_2 d) V) : ConvexMeasureNs1206 t E b d V := by
  obtain ⟨m, h_finrank_le_hyp_74, h_eq_hyp_9392⟩ := d.exists_mem_eq_sup hd fun i => V.valuation i.s
  obtain ⟨m', h_finrank_le_hyp_122, ideal_iff_lem_88⟩ := d.exists_mem_eq_sup hd fun i => V.valuation i.g.2
  have hvu : mvpoly_poly_ideal_mem_lem_34 d V = V.valuation m.s := h_eq_hyp_9392
  have h_step_hyp_11082 : sumDef_8 d V = V.valuation m'.g.2 := ideal_iff_lem_88
  have hu : m.s ≠ 0 := fun h => artin_galois_eq_lem_9628 (by rw [hvu, h, map_zero])
  have hσ : m'.g.2 ≠ 0 := fun h => hsg (by rw [h_step_hyp_11082, h, map_zero])
  obtain ⟨i₀, hi₀⟩ := hd
  have h_prod_hyp_2 : ∀ j, Pi.single j (1 : Ω) ∈ core_arithmetic_mem_lem_4 b d := by
    intro j
    rw [hball]
    intro l
    rw [Pi.single_apply]
    split_ifs <;> simp
  refine ⟨m.s, 1, m'.g.2, hu, one_ne_zero, hσ, hvu.symm, V.one_mem,
    ⟨(0 : Fin ρ → Ω), by rw [hball]; simp,
      ⟨(0 : Ω), i₀.e, Finset.mem_image_of_mem _ hi₀, (zero_smul Ω i₀.e).symm⟩, m'.g.1, ?_⟩, ?_⟩
  · set R := Submodule.span V
      ((fun e => m.s • up F e) '' core_arithmetic_mem_lem_4 b d ∪ {(m.s / 1) • up F (0 : Fin ρ → Ω), (m'.g.1, m'.g.2)})
    have hU : Submodule.span V (subsetLogPrice d : Set (IsMultiplicativeSpectrumPoint F ρ)) = polynomial_rings_ne_zero_of_matrix_abs_lem (subsetLogPrice d) V := rfl
    refine le_antisymm (Submodule.span_le.2 fun g hg => ?_) (Submodule.span_le.2 fun g hg => ?_)
    · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hg)
      have hR1 : ∀ j, m.s • up F (Pi.single j (1 : Ω)) ∈ R :=
        fun j => Submodule.subset_span (.inl ⟨_, h_prod_hyp_2 j, rfl⟩)
      have h_le_hyp_668 : ((m'.g.1, m'.g.2) : IsMultiplicativeSpectrumPoint F ρ) ∈ R := Submodule.subset_span (.inr (by simp))
      have core_arithmetic_eq_lem_1694 : k.g.2 / m'.g.2 ∈ V := (val_le_lem_4 V hσ).1 (h_step_hyp_11082 ▸ Finset.le_sup (f := fun i => V.valuation i.g.2) hk)
      have e : k.g = (k.g.2 / m'.g.2) • ((m'.g.1, m'.g.2) : IsMultiplicativeSpectrumPoint F ρ) +
          ((fun j => k.g.1 j - k.g.2 / m'.g.2 * m'.g.1 j, 0) : IsMultiplicativeSpectrumPoint F ρ) := by
        refine Prod.ext (funext fun j => ?_) ?_
        · simp
        · simp [div_mul_cancel₀ _ hσ]
      rw [e]
      refine R.add_mem (matrix_linear_mem_lem_2108 core_arithmetic_eq_lem_1694 h_le_hyp_668) (artin_galois_mem_lem_1134 hu hR1 _ fun j => ?_)
      have artin_galois_exists_of_submodule_matrix_lem := (val_iff_lem_346 V (prods_2 d) _).1 (hm k hk m' h_finrank_le_hyp_122 j)
      rw [val_eq_lem_232 V ⟨i₀, hi₀⟩, hvu, h_step_hyp_11082, ← map_mul] at artin_galois_exists_of_submodule_matrix_lem
      have e2 : (k.g.1 j - k.g.2 / m'.g.2 * m'.g.1 j) / m.s =
          (m'.g.2 * k.g.1 j - k.g.2 * m'.g.1 j) / (m'.g.2 * m.s) := by
        field_simp
      rw [e2]
      exact (val_le_lem_4 V (mul_ne_zero hσ hu)).1 artin_galois_exists_of_submodule_matrix_lem
    · rw [hU]
      rcases hg with ⟨e, he, rfl⟩ | hg
      · have e1 : m.s • up F e = ((fun j => m.s * algebraMap Ω F (e j), 0) : IsMultiplicativeSpectrumPoint F ρ) := by
          ext <;> simp [up]
        show m.s • up F e ∈ polynomial_rings_ne_zero_of_matrix_abs_lem (subsetLogPrice d) V
        rw [e1]
        refine artin_galois_mem_lem_1134 hu (ha m h_finrank_le_hyp_74) _ fun j => ?_
        rw [mul_div_cancel_left₀ _ hu]
        rw [hball] at he
        exact hV _ (he j)
      · rcases hg with rfl | rfl
        · rw [tensor_liouville_eq_lem_944, smul_zero]
          exact Submodule.zero_mem _
        · exact Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_image_of_mem _ h_finrank_le_hyp_122))
  · rw [one_mul, ← hvu, ← h_step_hyp_11082]
    exact hc

end Arithmetic2.Parshin.ArtinGaloisNs2.WittSubspaceSystemNs

namespace Arithmetic2.Parshin.ArtinGaloisNs2

open Module CoreArithmeticNs3662 WittSubspaceSystemNs
open scoped NNReal Classical Matrix

theorem matrix_linear_eq_lem_1484 : IsWittSubspaceEqPred1080 := by
  intro k abs_exists_lem_148 _ h_le_hyp_15198 L Ω F _ _ _ _ _ _ t hB hg ρ r E η ξ hE b₀ n d hF
  have mvpolyPolySumDef_62 : ArtinGaloisStruct332 L t := k.artin_galois_eq_lem_4804 hB
  have hd : d.Nonempty := let ⟨i, hi, _⟩ := hF.adm.base.1; ⟨i, hi⟩
  have h_step_hyp_32850 := h_le_hyp_15198 L Ω F t hB hg ρ r E η ξ hE n d hF.adm
  obtain ⟨b₁, hb₁⟩ := artin_galois_exists_lem_386 k hB h_step_hyp_32850
  have full : ∀ V : ValuationSubring F, (∀ a, algebraMap Ω F a ∈ V) → ∀ b : Valuation Ω ℝ≥0, MatrixLinearNs622 b V :=
    fun V hV _ a _ => hV a
  have hA : ∀ p ∈ d ×ˢ (Finset.univ : Finset (Fin ρ)), WittSubspaceNs266 fun b : ArtinGaloisDefsNs6 L t => ∀ V : ValuationSubring F,
      MatrixLinearNs622 b.1 V → p.1.s • up F (Pi.single p.2 (1 : Ω)) ∈ polynomial_rings_ne_zero_of_matrix_abs_lem (subsetLogPrice d) V := fun p hp =>
    matrix_linear_mem_lem_2302 mvpolyPolySumDef_62 abs_exists_lem_148.MatrixLinearNs2798 _ _ fun V hV =>
      matrix_linear_mem_of_submodule_lem_88 hV hF.adm.base (hF.coreArithmeticDef_826 V (full V hV _)) (Finset.mem_product.1 hp).1 p.2
  have hM : ∀ p ∈ d ×ˢ d ×ˢ (Finset.univ : Finset (Fin ρ)), WittSubspaceNs266 fun b : ArtinGaloisDefsNs6 L t =>
      ∀ V : ValuationSubring F, MatrixLinearNs622 b.1 V → p.2.1.g.2 * p.1.g.1 p.2.2 - p.1.g.2 * p.2.1.g.1 p.2.2 ∈
        polynomial_rings_ne_zero_of_matrix_abs_lem (prods_2 d) V := fun p hp =>
    matrix_linear_mem_lem_2302 mvpolyPolySumDef_62 abs_exists_lem_148.MatrixLinearNs2798 _ _ fun V hV => by
      obtain ⟨h1, h2⟩ := Finset.mem_product.1 hp
      obtain ⟨h2, -⟩ := Finset.mem_product.1 h2
      exact matrix_linear_mem_of_val_lem_8 hV hd (hF.coreArithmeticDef_826 V (full V hV _)) (hb₁.2.2.2.2 V (full V hV _)).2.2 h1 h2 p.2.2
  have hL : ∀ i ∈ d, WittSubspaceNs266 fun b : ArtinGaloisDefsNs6 L t => ∀ V : ValuationSubring F, MatrixLinearNs622 b.1 V →
      rho E.κ i.g ∈ polynomial_rings_ne_zero_of_matrix_abs_lem (sum_mem_of_val_lem E d) V := fun i hi =>
    matrix_linear_mem_lem_2302 mvpolyPolySumDef_62 abs_exists_lem_148.MatrixLinearNs2798 _ _ fun V hV => by
      change _ ∈ Submodule.span V _
      rw [abs_exists_lem_512]
      exact hF.log V (full V hV _) i hi
  refine matrix_linear_eq_lem_9138 (mvpolyPolySumDef_62.both _ _ h_step_hyp_32850 (mvpolyPolySumDef_62.both _ _ (matrix_linear_mem_lem_1184 mvpolyPolySumDef_62 _ hA)
    (mvpolyPolySumDef_62.both _ _ (matrix_linear_mem_lem_1184 mvpolyPolySumDef_62 _ hM) (matrix_linear_mem_lem_1184 mvpolyPolySumDef_62 _ hL)))) ?_
  rintro b ⟨⟨hball, -, hκ, -, hs⟩, ha, hm, hl⟩
  refine ⟨hF.adm, fun V hV => ?_, fun V hV i hi => ?_, ⟨0, fun v core_arithmetic_eq_lem_15176 => by simpa using hκ v core_arithmetic_eq_lem_15176⟩⟩
  · obtain ⟨artin_galois_eq_lem_9628, hsg, hc⟩ := hs V hV
    exact matrix_linear_prop_of_val_abs_lem hV hd hball artin_galois_eq_lem_9628 hsg hc
      (fun i hi j => ha (i, j) (Finset.mem_product.2 ⟨hi, Finset.mem_univ _⟩) V hV)
      (fun k hk k' hk' j =>
        hm (k, k', j) (Finset.mem_product.2 ⟨hk, Finset.mem_product.2 ⟨hk', Finset.mem_univ _⟩⟩) V hV)
  · have := hl i hi V hV
    change _ ∈ Submodule.span V _ at this
    rwa [abs_exists_lem_512] at this

end Arithmetic2.Parshin.ArtinGaloisNs2

