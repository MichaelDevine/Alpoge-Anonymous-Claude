import Proofs.NumberField.NumberFieldPlaceLaurent8

noncomputable section

open NumberField MeasureTheory Metric
open scoped LaurentSeries

namespace aux_sym_5167.aux_sym_7962.AuxNs3697.AuxNs157
open AuxNs3968 (AuxNs2916 AuxNs381)
open AuxNs5246 (AuxNs923 aux_decl_732 AuxNs1905 AuxNs1991 laurentComplexDistDef auxDef_5085)

variable {E : Type} [Field E]

private def aux_sym_1286 (σ : E →+* ℂ) : E⸨X⸩ →+* ℂ⸨X⸩ where
  toFun f := f.map σ
  map_one' := by
    ext n
    simp only [HahnSeries.map_coeff, HahnSeries.coeff_one]
    split_ifs <;> simp
  map_mul' f f' := by
    ext n
    exact congrArg (fun x : ℂ⸨X⸩ => x.coeff n) (HahnSeries.map_mul (x := f) (y := f') σ.toNonUnitalRingHom)
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp

private lemma coeff_eq_lem_146 (σ : E →+* ℂ) (f : E⸨X⸩) (n : ℤ) : (aux_sym_1286 σ f).coeff n = σ (f.coeff n) := rfl

private lemma injective_of_ring_hom_complex_lem_5 (σ : E →+* ℂ) : Function.Injective (aux_sym_1286 σ) := by
  intro f f' h
  ext n
  exact σ.injective (by simpa [coeff_eq_lem_146] using congrArg (fun x : ℂ⸨X⸩ => x.coeff n) h)

private lemma laurent_alg_hom_eq_of_ring_hom_lem_5 (σ : E →+* ℂ) (e : E) :
    aux_sym_1286 σ (algebraMap E E⸨X⸩ e) = algebraMap ℂ ℂ⸨X⸩ (σ e) := by
  rw [LaurentSeries.algebraMap_apply, LaurentSeries.algebraMap_apply]
  ext n
  by_cases h : n = 0 <;> simp [h, HahnSeries.C_apply, coeff_eq_lem_146]

private lemma laurent_alg_hom_eq_lem_22 {F : Type} [Field F] [Algebra F E] (c : F) :
    algebraMap F E⸨X⸩ c = algebraMap E E⸨X⸩ (algebraMap F E c) := by
  rw [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply, HahnSeries.ofPowerSeries_C,
    LaurentSeries.algebraMap_apply]

private lemma laurent_complex_eq_of_ring_hom_lem (σ : E →+* ℂ) (f : E⸨X⸩) :
    LaurentSeries.derivative ℂ (aux_sym_1286 σ f) = aux_sym_1286 σ (LaurentSeries.derivative E f) := by
  ext n
  simp [LaurentSeries.derivative_apply, coeff_eq_lem_146]

private lemma of_laurent_ring_hom_lem_4 (σ : E →+* ℂ) {k : ℕ} {y : E⸨X⸩} (hy : AuxNs2916 k y) : AuxNs2916 k (aux_sym_1286 σ y) :=
  ⟨by simp [coeff_eq_lem_146, hy.1], fun n hn => by simp [coeff_eq_lem_146, hy.2 n hn]⟩

private lemma mem_of_laurent_ring_hom_lem_3 (σ : E →+* ℂ) (B : Subalgebra ℂ ℂ⸨X⸩) {S : Set E⸨X⸩}
    (hS : ∀ x ∈ S, aux_sym_1286 σ x ∈ B) {f : E⸨X⸩} (hf : f ∈ Algebra.adjoin E S) : aux_sym_1286 σ f ∈ B := by
  induction hf using Algebra.adjoin_induction with
  | mem x hx => exact hS x hx
  | algebraMap e => rw [laurent_alg_hom_eq_of_ring_hom_lem_5]; exact B.algebraMap_mem _
  | add x x' _ _ hx hx' => rw [map_add]; exact B.add_mem hx hx'
  | mul x x' _ _ hx hx' => rw [map_mul]; exact B.mul_mem hx hx'

private lemma mem_of_laurent_ring_hom_lem_2 (σ : E →+* ℂ) (B : Subalgebra ℂ ℂ⸨X⸩)
    (h_step_56138 : ∀ f, AuxNs381 {a | ‖a‖ ≤ 1} f → f ∈ B)
    (h_step_18518 : ∀ f, IsIntegral B f → (∃ c ∈ B, c ≠ 0 ∧ c * f ∈ B) → f ∈ B)
    {R : Subalgebra E E⸨X⸩} {k : ℕ} {y z : E⸨X⸩} (hp : aux_decl_732 R {a | ‖σ a‖ ≤ 1} k y z) {f : E⸨X⸩}
    (hf : f ∈ R) : aux_sym_1286 σ f ∈ B := by
  obtain ⟨-, -, -, -, h_step_4077, h_step_52143, hint⟩ := hp
  have hy : aux_sym_1286 σ y ∈ B := h_step_56138 _ fun n => h_step_4077 n
  have hz : aux_sym_1286 σ z ∈ B := h_step_56138 _ fun n => h_step_52143 n
  have h_step_17361 : ∀ x ∈ Algebra.adjoin E {y}, aux_sym_1286 σ x ∈ B := fun x hx =>
    mem_of_laurent_ring_hom_lem_3 σ B (fun x' hx' => by rw [Set.mem_singleton_iff.mp hx']; exact hy) hx
  have h_step_35759 : ∀ x ∈ Algebra.adjoin E {y, z}, aux_sym_1286 σ x ∈ B := fun x hx =>
    mem_of_laurent_ring_hom_lem_3 σ B (by rintro _ (rfl | rfl); exacts [hy, hz]) hx
  obtain ⟨hfi, c, hc, hc0, hcf⟩ := hint f hf
  refine h_step_18518 _ ?_ ⟨aux_sym_1286 σ c, h_step_17361 c hc,
    fun h0 => hc0 (injective_of_ring_hom_complex_lem_5 σ (h0.trans (map_zero _).symm)), by rw [← map_mul]; exact h_step_35759 _ hcf⟩
  exact IsIntegral.map_of_comp_eq
    (RingHom.codRestrict ((aux_sym_1286 σ).comp (Algebra.adjoin E {y}).val.toRingHom) B (fun x => h_step_17361 x.1 x.2))
    (aux_sym_1286 σ) (by ext x; rfl) hfi

private lemma eq_of_laurent_ring_hom_lem_11 (σ : E →+* ℂ) (B : Subalgebra ℂ ℂ⸨X⸩) (e e' : B →ₐ[ℂ] ℂ) {S : Set E⸨X⸩}
    (hmem : ∀ f ∈ Algebra.adjoin E S, aux_sym_1286 σ f ∈ B)
    (hS : ∀ (x : E⸨X⸩) (hx : x ∈ S), e ⟨aux_sym_1286 σ x, hmem x (Algebra.subset_adjoin hx)⟩ =
      e' ⟨aux_sym_1286 σ x, hmem x (Algebra.subset_adjoin hx)⟩)
    {f : E⸨X⸩} (hf : f ∈ Algebra.adjoin E S) : e ⟨aux_sym_1286 σ f, hmem f hf⟩ = e' ⟨aux_sym_1286 σ f, hmem f hf⟩ := by
  induction hf using Algebra.adjoin_induction with
  | mem x hx => exact hS x hx
  | algebraMap r =>
    have hr : (⟨aux_sym_1286 σ (algebraMap E E⸨X⸩ r), hmem _ (Subalgebra.algebraMap_mem _ r)⟩ : B) =
        algebraMap ℂ B (σ r) := Subtype.ext (laurent_alg_hom_eq_of_ring_hom_lem_5 σ r)
    rw [hr, AlgHom.commutes, AlgHom.commutes]
  | add x x' hx hx' ihx h_step_17818 =>
    have hsum : (⟨aux_sym_1286 σ (x + x'), hmem _ (add_mem hx hx')⟩ : B) =
        ⟨aux_sym_1286 σ x, hmem x hx⟩ + ⟨aux_sym_1286 σ x', hmem x' hx'⟩ := Subtype.ext (map_add _ _ _)
    rw [hsum, map_add, map_add, ihx, h_step_17818]
  | mul x x' hx hx' ihx h_step_17818 =>
    have aux_sym_8200 : (⟨aux_sym_1286 σ (x * x'), hmem _ (mul_mem hx hx')⟩ : B) =
        ⟨aux_sym_1286 σ x, hmem x hx⟩ * ⟨aux_sym_1286 σ x', hmem x' hx'⟩ := Subtype.ext (map_mul _ _ _)
    rw [aux_sym_8200, map_mul, map_mul, ihx, h_step_17818]

private lemma mem_of_laurent_submodule_lem {F : Type} [Field F] [Algebra F E] {A : Subalgebra F F⸨X⸩} (σ : E →+* ℂ)
    (B : Subalgebra ℂ ℂ⸨X⸩) (hderiv : ∀ f ∈ B, LaurentSeries.derivative ℂ f ∈ B) (ι : A →ₐ[F] E⸨X⸩)
    (hR : ∀ f ∈ Algebra.adjoin E (Set.range ι), aux_sym_1286 σ f ∈ B) (Ψ : F⸨X⸩ →+* E⸨X⸩) (J : E⸨X⸩)
    (hΨ : ∀ a : A, Ψ a.1 = ι a)
    (hchain : ∀ f, LaurentSeries.derivative E (Ψ f) = Ψ (LaurentSeries.derivative F f) * J) (m : ℕ) {x : E⸨X⸩}
    (hx : x ∈ Submodule.span (Algebra.adjoin E (Set.range ι))
      (Set.range fun a : Fin m → A => ∏ i, Ψ (LaurentSeries.derivative F (a i).1))) :
    aux_sym_1286 σ (x * J ^ m) ∈ B := by
  have hι : ∀ a : A, aux_sym_1286 σ (ι a) ∈ B := fun a => hR _ (Algebra.subset_adjoin ⟨a, rfl⟩)
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, rfl⟩ := hx
    have aux_sym_5952 : J ^ m = ∏ _i : Fin m, J := by simp
    rw [aux_sym_5952, ← Finset.prod_mul_distrib, map_prod]
    refine prod_mem fun i _ => ?_
    rw [← hchain, hΨ, ← laurent_complex_eq_of_ring_hom_lem]
    exact hderiv _ (hι _)
  | zero => simp
  | add x x' _ _ hx hx' =>
    rw [add_mul, map_add]
    exact B.add_mem hx hx'
  | smul r x _ hx =>
    rw [Subalgebra.smul_def, smul_eq_mul, mul_assoc, map_mul]
    exact B.mul_mem (hR r r.2) hx

private lemma laurent_coeff_eq_zero_of_power_series_lem (p : PowerSeries ℂ) {n : ℤ} (hn : n < 0) :
    (HahnSeries.ofPowerSeries ℤ ℂ p).coeff n = 0 := by
  have := PowerSeries.coeff_coe (f := p) n
  rw [ite_eq_left hn] at this
  exact this

private lemma power_series_laurent_eq_lem_13 (p : PowerSeries ℂ) :
    (HahnSeries.ofPowerSeries ℤ ℂ p).coeff 0 = PowerSeries.constantCoeff p := by
  have := LaurentSeries.coeff_coe_powerSeries p 0
  simpa using this

private lemma power_series_laurent_eq_lem_12 (x : ℂ⸨X⸩) (hx : ∀ n < 0, x.coeff n = 0) :
    HahnSeries.ofPowerSeries ℤ ℂ (PowerSeries.mk fun k => x.coeff k) = x := by
  ext n
  have := PowerSeries.coeff_coe (f := PowerSeries.mk fun k : ℕ => x.coeff k) n
  refine this.trans ?_
  split_ifs with hn
  · exact (hx n hn).symm
  · rw [PowerSeries.coeff_mk, Int.natAbs_of_nonneg (not_lt.mp hn)]

private lemma laurent_complex_eq_lem (k : ℕ) (f : ℂ⸨X⸩) (n : ℤ) :
    (HahnSeries.single (1 : ℤ) (1 : ℂ) ^ k * f).coeff n = f.coeff (n - k) := by
  rw [HahnSeries.single_pow, HahnSeries.coeff_single_mul, one_pow, one_mul, nsmul_one]

private lemma laurent_alg_hom_lem_7 (r : ℂ) (n : ℤ) : (algebraMap ℂ ℂ⸨X⸩ r).coeff n = if n = 0 then r else 0 := by
  rw [LaurentSeries.algebraMap_apply, HahnSeries.C_apply, HahnSeries.coeff_single]
  by_cases hn : n = 0 <;> simp [hn]

private lemma complex_coeff_lem_2 (s : ℂ) :
    HasSum (fun n : ℤ => (HahnSeries.single (1 : ℤ) (1 : ℂ)).coeff n * s ^ n) s := by
  have h : (fun n : ℤ => (HahnSeries.single (1 : ℤ) (1 : ℂ)).coeff n * s ^ n) = fun n => if n = 1 then s else 0 := by
    ext n
    rw [HahnSeries.coeff_single]
    split_ifs with hn <;> simp [hn]
  rw [h]
  exact hasSum_ite_eq 1 s

private lemma norm_le_of_complex_lem_35 {c : ℤ → ℂ} {s w : ℂ} (hneg : ∀ n < 0, c n = 0) (h0 : c 0 = 1)
    (hle : ∀ n, ‖c n‖ ≤ 1) (hs : ‖s‖ < 1 / 50) (hw : HasSum (fun n => c n * s ^ n) w) : 48 / 49 ≤ ‖w‖ := by
  set r := ‖s‖ with hr
  have hr0 : 0 ≤ r := norm_nonneg _
  have hr1 : r < 1 := by linarith
  have hg : HasSum (fun n : ℤ => if 0 < n then r ^ n else 0) (r * (1 - r)⁻¹) := by
    have h_step_39632 := (hasSum_geometric_of_lt_one hr0 hr1).mul_left r
    have hinj : Function.Injective (fun k : ℕ => (k : ℤ) + 1) := fun a b h => by simpa using h
    rw [← hinj.hasSum_iff]
    · convert h_step_39632 using 1
      ext k
      simp only [Function.comp_apply]
      rw [ite_eq_left (by omega), ← Nat.cast_succ, zpow_natCast, pow_succ, mul_comm]
    · intro n hn
      rw [ite_eq_right]
      intro hpos
      exact hn ⟨(n - 1).toNat, by simp only; omega⟩
  have hdiff : HasSum (fun n => c n * s ^ n - if n = 0 then 1 else 0) (w - 1) := hw.sub (hasSum_ite_eq 0 1)
  have hbound := hdiff.norm_le_of_bounded hg fun n => by
    rcases lt_trichotomy n 0 with hn | rfl | hn
    · rw [hneg n hn, ite_eq_right hn.ne, ite_eq_right (not_lt.mpr hn.le)]
      simp
    · simp [h0]
    · rw [ite_eq_right hn.ne', sub_zero, ite_eq_left hn, norm_mul, norm_zpow]
      exact mul_le_of_le_one_left (zpow_nonneg hr0 _) (hle n)
  have hq : r * (1 - r)⁻¹ ≤ 1 / 49 := by
    rw [← div_eq_mul_inv, div_le_iff₀ (by linarith)]
    linarith
  have h1 := norm_sub_norm_le (1 : ℂ) w
  rw [norm_sub_rev] at h1
  norm_num at h1
  linarith

private lemma norm_le_of_complex_ennreal_lem {c : ℂ} {m : ℕ} (hm : 0 < m)
    (h : ‖c‖ₑ ^ (2 / m : ℝ) * ENNReal.ofReal ((1 / 50 : ℝ) ^ 2) ≤ 1) : ‖c‖ ≤ 50 ^ m := by
  by_contra hle
  have hlt := not_le.mp hle
  have hpos : (0 : ℝ) < 2 / m := by positivity
  have aux_sym_3668 : (m : ℝ) * (2 / m) = 2 := by field_simp
  have key : (2500 : ℝ) < ‖c‖ ^ (2 / m : ℝ) := by
    have hlt' := Real.rpow_lt_rpow (by positivity) hlt hpos
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), aux_sym_3668] at hlt'
    norm_num at hlt'
    exact hlt'
  rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hpos.le,
    ← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_le_one] at h
  norm_num at h
  linarith

theorem aux_lem_28358 : auxDef_10740 := by
  intro pull convergent aux_sym_1484 aux_sym_5298 clear F E _ _ _ g n m A aux_sym_8060 σ ι μ η hg hm h_step_26686 hdisc aux_sym_10215 h_step_42243
  have aux_sym_6589 : ∀ x, (InfinitePlace.mk σ).1 x = ‖σ x‖ := fun x => InfinitePlace.apply σ x
  obtain ⟨h_step_18584, y, c, N, h_step_14162, h_step_4077, hc, h_step_45022⟩ := clear F E g n m A aux_sym_8060 (InfinitePlace.mk σ).1 ι μ η hdisc aux_sym_10215
  obtain ⟨Ψ, J, y₀, z₀, hΨ, hchain, aux_sym_1515, h_step_16059⟩ := pull F E g A (InfinitePlace.mk σ).1 ι μ hg h_step_26686 h_step_18584
  obtain ⟨B, ev, h_step_56138, h_step_18518, hB⟩ := convergent
  obtain ⟨φ, a, b, hb, hrel, h_step_42243⟩ := h_step_42243
  have h_step_35505 : aux_decl_732 (Algebra.adjoin E (Set.range ι)) {x | ‖σ x‖ ≤ 1} (2 * g) y₀ z₀ := by
    have h_step_10179 : {x | (InfinitePlace.mk σ).1 x ≤ 1} = {x | ‖σ x‖ ≤ 1} := by
      ext x
      exact Iff.of_eq (congrArg (· ≤ (1 : ℝ)) (aux_sym_6589 x))
    exact h_step_10179 ▸ h_step_16059
  have hR : ∀ f ∈ Algebra.adjoin E (Set.range ι), aux_sym_1286 σ f ∈ B :=
    fun f hf => mem_of_laurent_ring_hom_lem_2 σ B h_step_56138 h_step_18518 h_step_35505 hf
  have hι : ∀ x : A, aux_sym_1286 σ (ι x) ∈ B := fun x => hR _ (Algebra.subset_adjoin ⟨x, rfl⟩)
  have hderiv : ∀ f ∈ B, LaurentSeries.derivative ℂ f ∈ B := by
    intro f hf
    obtain ⟨f', hf', -⟩ := (hB ⟨f, hf⟩).2.1
    exact hf' ▸ f'.2
  let χ : ℂ → A →+* ℂ := fun s =>
    (ev s : B →+* ℂ).comp (RingHom.codRestrict ((aux_sym_1286 σ).comp (ι : A →+* E⸨X⸩)) B hι)
  have hχ : ∀ s x, χ s x = ev s ⟨aux_sym_1286 σ (ι x), hι x⟩ := fun _ _ => rfl
  have h_step_22249 : ∀ s, (χ s).comp (algebraMap F A) = σ.comp (algebraMap F E) := by
    intro s
    ext c
    have : (⟨aux_sym_1286 σ (ι (algebraMap F A c)), hι _⟩ : B) = algebraMap ℂ B (σ (algebraMap F E c)) := by
      apply Subtype.ext
      change aux_sym_1286 σ (ι (algebraMap F A c)) = algebraMap ℂ ℂ⸨X⸩ (σ (algebraMap F E c))
      rw [AlgHom.commutes, laurent_alg_hom_eq_lem_22, laurent_alg_hom_eq_of_ring_hom_lem_5]
    show ev s ⟨aux_sym_1286 σ (ι (algebraMap F A c)), hι _⟩ = σ (algebraMap F E c)
    rw [this, AlgHom.commutes]
    rfl
  set U : Set ℂ := ball (0 : ℂ) (1 / 50) \ {0} with hU
  have hUopen : IsOpen U := isOpen_ball.sdiff isClosed_singleton
  have h_step_25699 : U ⊆ ball (0 : ℂ) 1 \ {0} :=
    Set.sdiff_subset_sdiff_left (ball_subset_ball (by norm_num))
  have hinj : ∀ s ∈ U, ∀ s' ∈ U, χ s = χ s' → s = s' := by
    intro s hs s' hs' hss
    have h_step_43093 : ∀ f (hf : f ∈ Algebra.adjoin E (Set.range ι)),
        ev s ⟨aux_sym_1286 σ f, hR f hf⟩ = ev s' ⟨aux_sym_1286 σ f, hR f hf⟩ := by
      intro f hf
      refine eq_of_laurent_ring_hom_lem_11 σ B (ev s) (ev s') hR ?_ hf
      rintro _ ⟨x, rfl⟩
      exact (hχ s x).symm.trans ((congrArg (fun χ' : A →+* ℂ => χ' x) hss).trans (hχ s' x))
    refine aux_sym_1484 (2 * g) (aux_sym_1286 σ y₀) (aux_sym_1286 σ z₀) s s' (ev s ⟨_, hR y₀ h_step_35505.1⟩)
      (ev s ⟨_, hR z₀ h_step_35505.2.1⟩) (of_laurent_ring_hom_lem_4 σ h_step_35505.2.2.1) (of_laurent_ring_hom_lem_4 σ h_step_35505.2.2.2.1)
      (fun n => h_step_35505.2.2.2.2.1 n) (fun n => h_step_35505.2.2.2.2.2.1 n) ?_
    intro t ht
    rcases ht with rfl | rfl
    · exact ⟨hs, (hB ⟨_, hR y₀ h_step_35505.1⟩).1 t (h_step_25699 hs), (hB ⟨_, hR z₀ h_step_35505.2.1⟩).1 t (h_step_25699 hs)⟩
    · refine ⟨hs', ?_, ?_⟩
      · rw [h_step_43093 y₀ h_step_35505.1]
        exact (hB ⟨_, hR y₀ h_step_35505.1⟩).1 t (h_step_25699 hs')
      · rw [h_step_43093 z₀ h_step_35505.2.1]
        exact (hB ⟨_, hR z₀ h_step_35505.2.1⟩).1 t (h_step_25699 hs')
  obtain ⟨φ', h_step_49539, h_step_51034⟩ := (hB ⟨aux_sym_1286 σ (ι φ), hι φ⟩).2.1
  set ϕ : ℂ → ℂ := fun s => χ s φ with hϕ
  have h_step_54508 : ∀ s ∈ ball (0 : ℂ) 1 \ {0}, deriv ϕ s = ev s φ' := fun s hs => (h_step_51034 s hs).deriv
  set Hc : ℂ⸨X⸩ := aux_sym_1286 σ (Ψ η * J ^ m) with h_step_3871
  obtain ⟨h_step_37544, h_step_8519⟩ := aux_sym_1515 m η aux_sym_10215.1
  have h_step_9290 : ∀ k < 0, Hc.coeff k = 0 := fun k hk => by
    rw [h_step_3871, coeff_eq_lem_146, h_step_37544 k hk, map_zero]
  have h_step_37044 : aux_sym_1286 σ (ι b) * Hc = aux_sym_1286 σ (ι a) * (φ' : ℂ⸨X⸩) ^ m := by
    have aux_sym_8200 : Ψ b.1 * (Ψ η * J ^ m) = Ψ a.1 * (Ψ (LaurentSeries.derivative F φ.1) * J) ^ m := by
      rw [← mul_assoc, ← map_mul, hrel, map_mul, map_pow, mul_pow, mul_assoc]
    rw [h_step_3871, h_step_49539, ← hΨ a, ← hΨ b, laurent_complex_eq_of_ring_hom_lem, ← hΨ φ, hchain, ← map_pow, ← map_mul, ← map_mul, aux_sym_8200]
  set aux_sym_2741 : ℂ⸨X⸩ := HahnSeries.single (1 : ℤ) (1 : ℂ) with hXs
  have hX : aux_sym_2741 ∈ B := h_step_56138 _ fun k => by
    show ‖aux_sym_2741.coeff k‖ ≤ 1
    rw [hXs, HahnSeries.coeff_single]
    split_ifs <;> simp
  have h_step_33460 : ∀ k, ‖σ (y.coeff k)‖ ≤ 1 := fun k => by
    have := h_step_4077 k
    simp only [Set.mem_ofPred_eq, aux_sym_6589] at this
    exact this
  have hy : aux_sym_1286 σ y ∈ B := h_step_56138 _ fun k => h_step_33460 k
  let aux_sym_7894 : B := ⟨aux_sym_2741, hX⟩
  let aux_sym_5393 : B := ⟨aux_sym_1286 σ y, hy⟩
  set K := 2 * g * n * N with hK
  let aux_sym_4014 : B := aux_sym_7894 ^ K * (∏ i, (aux_sym_5393 - algebraMap ℂ B (σ (c i)))) ^ N
  let S : Fin n → ℂ⸨X⸩ := fun i => aux_sym_2741 ^ (2 * g) * (aux_sym_1286 σ y - algebraMap ℂ ℂ⸨X⸩ (σ (c i)))
  have hg0 : ((2 * g : ℕ) : ℤ) ≠ 0 := by omega
  have h_step_28755 : ∀ i, ∀ k < 0, (S i).coeff k = 0 := by
    intro i k hk
    simp only [S]
    rw [laurent_complex_eq_lem, HahnSeries.coeff_sub, laurent_alg_hom_lem_7, ite_eq_right (by omega), coeff_eq_lem_146,
      h_step_14162.2 _ (by omega), map_zero, sub_zero]
  have hS0 : ∀ i, (S i).coeff 0 = 1 := by
    intro i
    simp only [S]
    rw [laurent_complex_eq_lem, HahnSeries.coeff_sub, laurent_alg_hom_lem_7, ite_eq_right (by omega), coeff_eq_lem_146, zero_sub,
      h_step_14162.1, map_one, sub_zero]
  let p : Fin n → PowerSeries ℂ := fun i => PowerSeries.mk fun k => (S i).coeff k
  have hp : ∀ i, HahnSeries.ofPowerSeries ℤ ℂ (p i) = S i := fun i => power_series_laurent_eq_lem_12 _ (h_step_28755 i)
  have hp0 : ∀ i, PowerSeries.constantCoeff (p i) = 1 := fun i => by
    rw [← power_series_laurent_eq_lem_13, hp, hS0]
  let h_step_46027 : PowerSeries ℂ := PowerSeries.mk fun k => Hc.coeff k
  have h_step_27425 : HahnSeries.ofPowerSeries ℤ ℂ h_step_46027 = Hc := power_series_laurent_eq_lem_12 _ h_step_9290
  have hQ : (aux_sym_4014 : ℂ⸨X⸩) = HahnSeries.ofPowerSeries ℤ ℂ ((∏ i, p i) ^ N) := by
    rw [map_pow, map_prod]
    simp only [hp, S, aux_sym_4014, aux_sym_7894, aux_sym_5393]
    push_cast
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_pow, ← pow_mul,
      ← pow_mul, hK, mul_assoc (2 * g) n N]
  have h_step_17208 : (aux_sym_4014 : ℂ⸨X⸩).coeff 0 = 1 := by
    rw [hQ, power_series_laurent_eq_lem_13, map_pow, map_prod]
    simp [hp0]
  have h_step_14715 : aux_sym_1286 σ ((∏ i, (y - algebraMap E E⸨X⸩ (c i))) ^ N * Ψ η * J ^ m) ∈ B :=
    mem_of_laurent_submodule_lem σ B hderiv ι hR Ψ J hΨ hchain m (h_step_45022 Ψ hΨ)
  let h_step_33042 : B := aux_sym_7894 ^ K * ⟨_, h_step_14715⟩
  have h_step_26224 : (h_step_33042 : ℂ⸨X⸩) = (aux_sym_4014 : ℂ⸨X⸩) * Hc := by
    simp only [h_step_33042, aux_sym_4014, aux_sym_7894, aux_sym_5393, h_step_3871]
    push_cast
    simp only [map_mul, map_pow, map_prod, map_sub, laurent_alg_hom_eq_of_ring_hom_lem_5]
    ring
  have h_step_49313 : (h_step_33042 : ℂ⸨X⸩) = HahnSeries.ofPowerSeries ℤ ℂ ((∏ i, p i) ^ N * h_step_46027) := by
    rw [h_step_26224, hQ, map_mul, h_step_27425]
  have h_step_54088 : (h_step_33042 : ℂ⸨X⸩).coeff 0 = σ (μ ^ m * algebraMap F E (η.coeff 0)) := by
    rw [h_step_49313, power_series_laurent_eq_lem_13, map_mul, ← power_series_laurent_eq_lem_13, ← power_series_laurent_eq_lem_13, ← hQ,
      h_step_17208, h_step_27425, one_mul, h_step_3871, coeff_eq_lem_146, h_step_8519]
  have h_step_36918 : ∀ s ∈ U, ev s aux_sym_7894 = s := fun s hs => ((hB aux_sym_7894).1 s (h_step_25699 hs)).unique (complex_coeff_lem_2 s)
  have h_step_48834 : ∀ s ∈ U, 1 < ‖ev s aux_sym_5393‖ := by
    intro s hs
    have hsr : ‖s‖ < 1 / 50 := mem_ball_zero_iff.mp hs.1
    have hXY : ((aux_sym_7894 ^ (2 * g) * aux_sym_5393 : B) : ℂ⸨X⸩) = aux_sym_2741 ^ (2 * g) * aux_sym_1286 σ y := rfl
    have hw := norm_le_of_complex_lem_35 (c := fun k => ((aux_sym_7894 ^ (2 * g) * aux_sym_5393 : B) : ℂ⸨X⸩).coeff k) (s := s)
      (fun k hk => by
        simp only [hXY]
        rw [laurent_complex_eq_lem, coeff_eq_lem_146, h_step_14162.2 _ (by omega), map_zero])
      (by simp only [hXY]; rw [laurent_complex_eq_lem, coeff_eq_lem_146, zero_sub, h_step_14162.1, map_one])
      (fun k => by simp only [hXY]; rw [laurent_complex_eq_lem, coeff_eq_lem_146]; exact h_step_33460 _)
      hsr ((hB (aux_sym_7894 ^ (2 * g) * aux_sym_5393)).1 s (h_step_25699 hs))
    rw [map_mul, map_pow, h_step_36918 s hs, norm_mul, norm_pow] at hw
    have aux_sym_5406 : ‖s‖ ^ (2 * g) ≤ ‖s‖ := pow_le_of_le_one (norm_nonneg _) (by linarith) (by omega)
    by_contra ht
    rw [not_lt] at ht
    have := mul_le_mul_of_nonneg_left ht (pow_nonneg (norm_nonneg s) (2 * g))
    linarith
  have h_step_23074 : ∀ s ∈ U, ev s aux_sym_4014 ≠ 0 := by
    intro s hs
    simp only [aux_sym_4014, map_mul, map_pow, map_prod, map_sub, AlgHom.commutes, h_step_36918 s hs]
    refine mul_ne_zero (pow_ne_zero _ hs.2) (pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr fun i _ => ?_))
    refine sub_ne_zero.mpr fun h => ?_
    have h1 := h_step_48834 s hs
    have h2 : ‖σ (c i)‖ ≤ 1 := by rw [← aux_sym_6589]; exact hc i
    rw [h] at h1
    simp only [Algebra.algebraMap_self, RingHom.id_apply] at h1
    linarith
  have hf₁ := (hB h_step_33042).2.2.2 (fun k hk => by rw [h_step_49313]; exact laurent_coeff_eq_zero_of_power_series_lem _ hk)
  have hf₂ := (hB aux_sym_4014).2.2.2 (fun k hk => by rw [hQ]; exact laurent_coeff_eq_zero_of_power_series_lem _ hk)
  let f₁ : ℂ → ℂ := Function.update (ev · h_step_33042) 0 ((h_step_33042 : ℂ⸨X⸩).coeff 0)
  let f₂ : ℂ → ℂ := Function.update (ev · aux_sym_4014) 0 ((aux_sym_4014 : ℂ⸨X⸩).coeff 0)
  have h_step_39984 : ∀ s ∈ ball (0 : ℂ) (1 / 50), f₂ s ≠ 0 := by
    intro s hs
    by_cases h0 : s = 0
    · subst h0
      simp only [f₂, Function.update_self, h_step_17208]
      exact one_ne_zero
    · simp only [f₂, Function.update_of_ne h0]
      exact h_step_23074 s ⟨hs, h0⟩
  let h : ℂ → ℂ := fun s => f₁ s / f₂ s
  have hsub : ball (0 : ℂ) (1 / 50) ⊆ ball 0 1 := ball_subset_ball (by norm_num)
  have h_step_42160 : DifferentiableOn ℂ h (ball (0 : ℂ) (1 / 50)) := (hf₁.mono hsub).div (hf₂.mono hsub) h_step_39984
  have h_step_12549 : (⟨aux_sym_1286 σ (ι b), hι b⟩ : B) ≠ 0 := by
    intro h0
    have h1 : ι b = 0 := injective_of_ring_hom_complex_lem_5 σ ((congrArg Subtype.val h0).trans (map_zero _).symm)
    have h2 := (h_step_18584.2.1 b).2
    rw [h1, HahnSeries.leadingCoeff_zero] at h2
    have h3 : μ ^ (b : F⸨X⸩).order = 0 ∨ b = 0 := by simpa using h2.symm
    exact hb (h3.resolve_left (zpow_ne_zero _ h_step_18584.1))
  have aux_sym_5944 := (hB ⟨aux_sym_1286 σ (ι b), hι b⟩).2.2.1 h_step_12549
  have h_step_11144 : (⟨aux_sym_1286 σ (ι b), hι b⟩ : B) * h_step_33042 = ⟨aux_sym_1286 σ (ι a), hι a⟩ * aux_sym_4014 * φ' ^ m := by
    apply Subtype.ext
    change aux_sym_1286 σ (ι b) * (h_step_33042 : ℂ⸨X⸩) = aux_sym_1286 σ (ι a) * (aux_sym_4014 : ℂ⸨X⸩) * (φ' : ℂ⸨X⸩) ^ m
    rw [h_step_26224, mul_left_comm, h_step_37044]
    ring
  let G : ℂ → ENNReal := fun s => ‖χ s a / χ s b‖ₑ ^ (2 / m : ℝ)
  have aux_sym_2202 : ∀ s ∈ U, s ∉ {s | s ∈ ball (0 : ℂ) 1 \ {0} ∧ ev s ⟨aux_sym_1286 σ (ι b), hι b⟩ = 0} →
      ‖h s‖ₑ ^ (2 / m : ℝ) = G s * ‖deriv ϕ s‖ₑ ^ 2 := by
    intro s hs h_step_48637
    have aux_sym_989 : ev s ⟨aux_sym_1286 σ (ι b), hι b⟩ ≠ 0 := fun h0 => h_step_48637 ⟨h_step_25699 hs, h0⟩
    have hQs := h_step_23074 s hs
    have h_step_46689 := congrArg (ev s) h_step_11144
    simp only [map_mul, map_pow] at h_step_46689
    have hHs : h s = ev s ⟨aux_sym_1286 σ (ι a), hι a⟩ / ev s ⟨aux_sym_1286 σ (ι b), hι b⟩ * (ev s φ') ^ m := by
      simp only [h, f₁, f₂, Function.update_of_ne (show s ≠ 0 from hs.2)]
      rw [div_mul_eq_mul_div, div_eq_div_iff hQs aux_sym_989]
      linear_combination h_step_46689
    have aux_sym_3668 : (m : ℝ) * (2 / m) = 2 := by field_simp
    simp only [G, hHs, h_step_54508 s (h_step_25699 hs)]
    rw [enorm_mul, ENNReal.mul_rpow_of_nonneg _ _ (by positivity), enorm_pow, ← ENNReal.rpow_natCast,
      ← ENNReal.rpow_mul, aux_sym_3668, ENNReal.rpow_two]
    rfl
  have h_step_15565 : DifferentiableOn ℂ ϕ U :=
    fun s hs => (h_step_51034 s (h_step_25699 hs)).differentiableAt.differentiableWithinAt
  have h_step_36864 : AEMeasurable G (volume.restrict U) := by
    have hcont : ∀ x : A, ContinuousOn (fun s => χ s x) U := fun x s hs =>
      ((hB ⟨_, hι x⟩).2.1.choose_spec.2 s (h_step_25699 hs)).continuousAt.continuousWithinAt
    exact (((hcont a).aemeasurable hUopen.measurableSet).div
      ((hcont b).aemeasurable hUopen.measurableSet)).enorm.pow_const _
  have hsum : ∀ T, ∑' s : {s // s ∈ U ∧ ϕ s = T}, G s ≤
      ∑' x : {x : A →+* ℂ // x.comp (algebraMap F A) = σ.comp (algebraMap F E) ∧ x φ = T},
        ‖x.1 a / x.1 b‖ₑ ^ (2 / m : ℝ) := by
    intro T
    have h_step_21209 : Function.Injective (fun s : {s // s ∈ U ∧ ϕ s = T} =>
        (⟨χ s.1, h_step_22249 s.1, s.2.2⟩ :
          {x : A →+* ℂ // x.comp (algebraMap F A) = σ.comp (algebraMap F E) ∧ x φ = T})) :=
      fun s s' hss => Subtype.ext (hinj s.1 s.2.1 s'.1 s'.2.1 (congrArg Subtype.val hss))
    exact ENNReal.tsum_comp_le_tsum_of_injective h_step_21209 (fun x => ‖x.1 a / x.1 b‖ₑ ^ (2 / m : ℝ))
  have aux_sym_8118 : ∫⁻ s in U, G s * ‖deriv ϕ s‖ₑ ^ 2 ≤ 1 :=
    (aux_sym_5298.2 ϕ G U hUopen h_step_15565 h_step_36864).trans ((lintegral_mono hsum).trans h_step_42243)
  have h_step_47938 := aux_sym_5298.1 h (1 / 50) (2 / m) (by norm_num) (by positivity) h_step_42160
  have hae : U =ᵐ[volume] ball (0 : ℂ) (1 / 50) := sdiff_null_ae_eq_self (measure_singleton 0)
  have hball : ∫⁻ s in ball (0 : ℂ) (1 / 50), ‖h s‖ₑ ^ (2 / m : ℝ) = ∫⁻ s in U, G s * ‖deriv ϕ s‖ₑ ^ 2 := by
    rw [← setLIntegral_congr hae]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_mem hUopen.measurableSet, ae_restrict_of_ae (aux_sym_5944.ae_notMem volume)] with s hs h_step_48637
    exact aux_sym_2202 s hs h_step_48637
  have h0 : h 0 = σ (μ ^ m * algebraMap F E (η.coeff 0)) := by
    simp only [h, f₁, f₂, Function.update_self, h_step_17208, h_step_54088, div_one]
  rw [hball, h0] at h_step_47938
  exact norm_le_of_complex_ennreal_lem hm (h_step_47938.trans aux_sym_8118)

end aux_sym_5167.aux_sym_7962.AuxNs3697.AuxNs157
