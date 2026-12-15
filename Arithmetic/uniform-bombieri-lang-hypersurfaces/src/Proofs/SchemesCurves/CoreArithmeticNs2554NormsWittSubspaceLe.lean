module
public import Proofs.ArtinGalois.CoreArithmeticNs2554MvpolyPolyEq
public import Proofs.SchemesCurves.SchemesCurvesNs816SchemesCurves1270
public import Proofs.SchemesCurves.CompleteVarietiesSchemesCurvesEqPart3
public import Proofs.SchemesCurves.CompleteVarietiesSchemesCurvesIdeal
public import Proofs.CoreArithmetic.CoreArithmeticNs504CoreArithmeticExists
public import Mathlib.RingTheory.Valuation.LocalSubring
public import Mathlib.RingTheory.Ideal.Colon

@[expose] public section

noncomputable section

namespace Arithmetic2.CompleteVarieties.CoreArithmeticNs2554
open AlgebraicGeometry NumberField Finset Arithmetic2.V.SchemeSetting SchemesCurvesPointsNs

namespace SchemesCurvesNormsNs

section Norms
variable (hL : WittSubspaceNs188) {F : Type} [Field F] [NumberField F] (w : Place F)
include hL

theorem witt_subspace_le_lem_860 {N M : ℕ+} (h : N ∣ M) : w.bound N ≤ w.bound M := by
  obtain ⟨c, rfl⟩ := h
  obtain ⟨h1, h2, -⟩ := (hL F).2.1 w N c
  obtain ⟨h3, -⟩ := (hL F).2.1 w c c
  rw [h2]
  exact le_mul_of_one_le_right (zero_le_one.trans h1) h3

theorem card_abs_sum_le_lem_14 (N : ℕ+) (n : ℕ) : w.bound 2 ^ n * w.bound N = w.bound (2 ^ n * N) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', mul_assoc, ih, ← ((hL F).2.1 w 2 _).2.1, pow_succ', mul_assoc]

theorem coeff_deg_norm_le_lem {ι : Type} (S : Finset ι) (x : ι → F) {M : ℝ} (hM : 0 ≤ M)
    (hx : ∀ i ∈ S, w.norm (x i) ≤ M) : w.norm (∑ i ∈ S, x i) ≤ w.bound 2 ^ S.card * M := by
  classical
  have hb := ((hL F).2.1 w 2 2).1
  induction S using Finset.induction_on with
  | empty => simpa using ((hL F).1 w 0 0).2.2.2.1.2 rfl ▸ hM
  | insert a S ha ih =>
    rw [sum_insert ha, card_insert_of_notMem ha]
    calc w.norm (x a + ∑ i ∈ S, x i)
        ≤ w.bound 2 * max (w.norm (x a)) (w.norm (∑ i ∈ S, x i)) := ((hL F).1 w _ _).2.2.2.2
      _ ≤ w.bound 2 * (w.bound 2 ^ S.card * M) :=
          mul_le_mul_of_nonneg_left (max_le ((hx a (mem_insert_self a S)).trans
            (le_mul_of_one_le_left hM (one_le_pow₀ hb)))
            (ih fun i hi => hx i (mem_insert_of_mem hi))) (zero_le_one.trans hb)
      _ = w.bound 2 ^ (S.card + 1) * M := by ring

end Norms

theorem log_abs_le_lem_152 {a b B : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hB : 1 ≤ B) (hab : a ≤ B * b)
    (hba : b ≤ B * a) : |-Real.log a + Real.log b| ≤ Real.log B := by
  have hB0 : 0 < B := zero_lt_one.trans_le hB
  rcases ha.eq_or_lt with rfl | ha'
  · have : b = 0 := le_antisymm (by simpa using hba) hb
    simp [this, Real.log_nonneg hB]
  have hb' : 0 < b := by
    by_contra h
    have : b = 0 := le_antisymm (not_lt.1 h) hb
    rw [this, mul_zero] at hab
    exact absurd hab (not_le.2 ha')
  rw [abs_le]
  constructor
  · have := Real.log_le_log ha' hab
    rw [Real.log_mul hB0.ne' hb'.ne'] at this
    linarith
  · have := Real.log_le_log hb' hba
    rw [Real.log_mul hB0.ne' ha'.ne'] at this
    linarith

section WittSubspaceNs1084
variable {k : Type} [Field k] {V : SchemesCurvesPointsNs k}

theorem polynomial_rings_prop_lem_262 {U : V.X.affineOpens} {s : ℕ} {t : Fin s → V.K} (ht : MvpolyPolyIdealStruct80 U t)
    (j : Fin s) {x : V.X} (hx : x ∈ U.1) : PolynomialRingsNs314 x (t j) :=
  (ht (t j)).2 (Algebra.subset_adjoin ⟨j, rfl⟩) x hx

theorem schemes_curves_prop_of_ideal_lem_44 {Y : V.X.IdealSheafData} {x : V.X} {f : V.K}
    (hf : f ∈ IsAbsExistsPred368 Y x) : PolynomialRingsNs314 x f := by
  obtain ⟨U, hx, a, -, rfl⟩ := hf
  exact ⟨_, rfl⟩

theorem schemes_curves_mem_of_ideal_lem_58 {Y : V.X.IdealSheafData} {U : V.X.affineOpens} {n : ℕ}
    {h : Fin n → V.K} (hh : IsSumIffPred4 Y U h) {x : V.X} (hx : x ∈ U.1) (l : Fin n) :
    h l ∈ IsAbsExistsPred368 Y x := by
  classical
  refine (hh x hx (h l)).2 ⟨Pi.single l 1, fun i => ?_, by simp [Pi.single_apply]⟩
  by_cases hi : i = l
  · rw [hi, Pi.single_eq_same]
    exact (localRing x).one_mem
  · rw [Pi.single_eq_of_ne hi]
    exact (localRing x).zero_mem

theorem schemes_curves_exists_lem_210 (hC : SchemesCurvesNs816) (hU : SchemesCurvesNs266) {U U' : V.X.affineOpens}
    {s s' : ℕ} {t : Fin s → V.K} {t' : Fin s' → V.K} (ht : MvpolyPolyIdealStruct80 U t)
    (ht' : MvpolyPolyIdealStruct80 U' t') (coeff_ne_zero_of_val_lem : ∃ x, x ∈ U.1) (hne' : ∃ x, x ∈ U'.1)
    (O : ValuationSubring V.K)
    (hO : (Algebra.adjoin k (Set.range (Sum.elim t t'))).toSubring ≤ O.toSubring) :
    ∃ x ∈ U.1, x ∈ U'.1 ∧ ∀ g, PolynomialRingsNs314 x g → g ∈ O := by
  have hsub : ∀ {r : ℕ} (u : Fin r → V.K), Set.range u ⊆ Set.range (Sum.elim t t') →
      ∀ f ∈ Algebra.adjoin k (Set.range u), f ∈ O :=
    fun u hu f hf => hO (Algebra.adjoin_mono hu hf)
  obtain ⟨x, hx, hdx⟩ := hC k V U O coeff_ne_zero_of_val_lem fun f hf =>
    hsub t (by rintro _ ⟨j, rfl⟩; exact ⟨Sum.inl j, rfl⟩) f ((ht f).1 hf)
  obtain ⟨y, hy, hdy⟩ := hC k V U' O hne' fun f hf =>
    hsub t' (by rintro _ ⟨j, rfl⟩; exact ⟨Sum.inr j, rfl⟩) f ((ht' f).1 hf)
  obtain rfl := hU k V O x y hdx hdy
  exact ⟨x, hx, hy, fun g ⟨a, ha⟩ => ha ▸ hdx.1 a⟩

theorem prod_mem_lem_262 {x : V.X} {ι : Type} (S : Finset ι) (b : ι → V.K)
    (hb : ∀ i ∈ S, IsUnitAt x (b i)) : IsUnitAt x (∏ i ∈ S, b i) := by
  refine Finset.prod_induction b (IsUnitAt x) (fun _ _ h h' => h.mul h') ?_ hb
  have h1 : PolynomialRingsNs314 x 1 := (localRing x).one_mem
  exact ⟨one_ne_zero, h1, by simpa using h1⟩

theorem sum_eq_of_matrix_det_lem_6 (hC : SchemesCurvesNs816) (hU : SchemesCurvesNs266) (hS : SchemesCurvesNs190)
    {Y : V.X.IdealSheafData} {U U' : V.X.affineOpens} {s s' n n' : ℕ} {t : Fin s → V.K}
    {t' : Fin s' → V.K} {h : Fin n → V.K} {h' : Fin n' → V.K} (ht : MvpolyPolyIdealStruct80 U t)
    (ht' : MvpolyPolyIdealStruct80 U' t') (coeff_ne_zero_of_val_lem : ∃ x, x ∈ U.1) (hne' : ∃ x, x ∈ U'.1)
    (hh : IsSumIffPred4 Y U h) (hh' : IsSumIffPred4 Y U' h') (j : Fin n') :
    ∃ a : Fin n → V.K, (∀ l, a l ∈ Algebra.adjoin k (Set.range (Sum.elim t t'))) ∧
      h' j = ∑ l, a l * h l := by
  classical
  let R : Subring V.K := (Algebra.adjoin k (Set.range (Sum.elim t t'))).toSubring
  let N : Submodule R V.K := Submodule.span R (Set.range h)
  suffices hmem : h' j ∈ N by
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun R).1 hmem
    exact ⟨fun l => c l, fun l => (c l).2, by rw [← hc]; rfl⟩
  by_contra hnot
  have htop : N.colon {h' j} ≠ ⊤ := fun htop =>
    hnot (by simpa using Submodule.mem_colon_singleton.1 (htop ▸ Submodule.mem_top : (1 : R) ∈ _))
  obtain ⟨B, h_le_hyp_8554, hCB⟩ := Ideal.image_subset_nonunits_valuationSubring _ htop
  obtain ⟨x, hx, hx', hxB⟩ := schemes_curves_exists_lem_210 hC hU ht ht' coeff_ne_zero_of_val_lem hne' B h_le_hyp_8554
  obtain ⟨c, hc, hfc⟩ := (hh x hx (h' j)).1 (schemes_curves_mem_of_ideal_lem_58 hh' hx' j)
  choose a b hab hb hba using fun l => hS k V U x (c l) hx (hc l)
  have hR : ∀ f, (∀ y ∈ U.1, PolynomialRingsNs314 y f) → f ∈ R := fun f hf =>
    Algebra.adjoin_mono (by rintro _ ⟨i, rfl⟩; exact ⟨Sum.inl i, rfl⟩) ((ht f).1 hf)
  have hβ : IsUnitAt x (∏ l, b l) := prod_mem_lem_262 _ _ fun l _ => hb l
  have h_prod_mem_hyp_30 : (∏ l, b l) ∈ R := R.prod_mem fun l _ => hR _ fun y hy => (hab l y hy).2
  have h_mem_hyp_2916 : (⟨_, h_prod_mem_hyp_30⟩ : R) ∈ N.colon {h' j} := by
    refine Submodule.mem_colon_singleton.2 ?_
    have : (∏ l, b l) * h' j = ∑ l, ((∏ m ∈ univ.erase l, b m) * a l) * h l := by
      rw [hfc, mul_sum]
      refine sum_congr rfl fun l _ => ?_
      rw [← hba l, ← prod_erase_mul _ _ (mem_univ l)]
      ring
    change (∏ l, b l) * h' j ∈ N
    rw [this]
    refine N.sum_mem fun l _ => ?_
    have h_step_hyp_40776 : (∏ m ∈ univ.erase l, b m) * a l ∈ R :=
      R.mul_mem (R.prod_mem fun m _ => hR _ fun y hy => (hab m y hy).2) (hR _ fun y hy => (hab l y hy).1)
    exact N.smul_mem (⟨_, h_step_hyp_40776⟩ : R) (Submodule.subset_span ⟨l, rfl⟩)
  have hnon := hCB ⟨_, h_mem_hyp_2916, rfl⟩
  rcases (ValuationSubring.mem_nonunits_iff_or B).1 hnon with h0 | hinv
  · exact hβ.1 h0
  · exact hinv (hxB _ hβ.2.2)

end WittSubspaceNs1084

section Values
variable {k : Type} [Field k] {V : SchemesCurvesPointsNs k} {F : Type} [Field F] [Algebra k F]

theorem sum_eq_lem_2572 (P : V.CoreArithmeticNs62 F) {ι : Type} (S : Finset ι) {u : ι → V.K}
    (hu : ∀ i, PolynomialRingsNs314 P.pt (u i)) : P.value_2 (∑ i ∈ S, u i) = ∑ i ∈ S, P.value_2 (u i) := by
  classical
  induction S using Finset.induction_on with
  | empty => rw [sum_empty, sum_empty, ← map_zero (algebraMap k V.K), CoreArithmeticNs62.polynomial_rings_eq_zero_lem_12, map_zero]
  | insert a S ha ih =>
    rw [sum_insert ha, sum_insert ha,
      P.schemes_curves_eq_lem_556 (hu a) ((localRing P.pt).sum_mem fun i _ => hu i), ih]

end Values

theorem IdealStruct48 (hL : WittSubspaceNs188) (h_le_hyp_15198 : PolynomialRingsStruct262) (hC : SchemesCurvesNs816)
    (hU : SchemesCurvesNs266) (hS : SchemesCurvesNs190) {k : Type} [Field k] [NumberField k] {V : SchemesCurvesPointsNs k}
    {Y : V.X.IdealSheafData} {U U' : V.X.affineOpens} {s s' n n' : ℕ} {t : Fin s → V.K}
    {t' : Fin s' → V.K} {h : Fin n → V.K} {h' : Fin n' → V.K} (ht : MvpolyPolyIdealStruct80 U t)
    (ht' : MvpolyPolyIdealStruct80 U' t') (coeff_ne_zero_of_val_lem : ∃ x, x ∈ U.1) (hne' : ∃ x, x ∈ U'.1)
    (hh : IsSumIffPred4 Y U h) (hh' : IsSumIffPred4 Y U' h') (N : ℕ+) :
    ∃ M : ℕ+, ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.CoreArithmeticNs62 F) (w : Place F),
      P.pt ∈ U.1 → P.pt ∈ U'.1 → (∀ j, w.norm (P.value_2 (t j)) ≤ w.bound N) →
        (∀ j, w.norm (P.value_2 (t' j)) ≤ w.bound N) →
          (⨆ j, w.norm (P.value_2 (h' j))) ≤ w.bound M * ⨆ l, w.norm (P.value_2 (h l)) := by
  choose a ha hsum using sum_eq_of_matrix_det_lem_6 hC hU hS ht ht' coeff_ne_zero_of_val_lem hne' hh hh'
  choose cont_eq_lem_28 h_step_hyp_62530 using fun j l => h_le_hyp_15198 k V _ (Sum.elim t t') (a j l) (ha j l) N
  refine ⟨2 ^ n * ∏ j, ∏ l, cont_eq_lem_28 j l, fun F _ _ _ P w hP hP' hb hb' => ?_⟩
  have h_step_hyp_28838 := (hL F).1 w
  have hreg : ∀ i, PolynomialRingsNs314 P.pt (Sum.elim t t' i) := by
    rintro (i | i)
    · exact polynomial_rings_prop_lem_262 ht i hP
    · exact polynomial_rings_prop_lem_262 ht' i hP'
  have supp_coeff_le_of_mvpoly_poly_lem_80 : ∀ i, w.norm (P.value_2 (Sum.elim t t' i)) ≤ w.bound N := by
    rintro (i | i)
    · exact hb i
    · exact hb' i
  have h_step_hyp_23282 : ∀ l, PolynomialRingsNs314 P.pt (h l) := fun l =>
    schemes_curves_prop_of_ideal_lem_44 (schemes_curves_mem_of_ideal_lem_58 hh hP l)
  set S := ⨆ l, w.norm (P.value_2 (h l))
  have hS0 : 0 ≤ S := Real.iSup_nonneg fun l => (h_step_hyp_28838 _ 0).2.2.1
  have hle : ∀ l, w.norm (P.value_2 (h l)) ≤ S := fun l =>
    le_ciSup (Set.finite_range fun l => w.norm (P.value_2 (h l))).bddAbove l
  have hM1 := ((hL F).2.1 w (∏ j, ∏ l, cont_eq_lem_28 j l) 1).1
  refine Real.iSup_le (fun j => ?_) (mul_nonneg (zero_le_one.trans ((hL F).2.1 w _ 1).1) hS0)
  rw [hsum j, sum_eq_lem_2572 P _ fun l => (localRing P.pt).mul_mem (h_step_hyp_62530 j l F P w hreg supp_coeff_le_of_mvpoly_poly_lem_80).1 (h_step_hyp_23282 l),
    ← card_abs_sum_le_lem_14 hL, mul_assoc]
  have := coeff_deg_norm_le_lem hL w univ (fun l => P.value_2 (a j l * h l))
    (mul_nonneg (zero_le_one.trans hM1) hS0) fun l _ => by
      rw [P.core_arithmetic_ne_zero_lem_250 (h_step_hyp_62530 j l F P w hreg supp_coeff_le_of_mvpoly_poly_lem_80).1 (h_step_hyp_23282 l), (h_step_hyp_28838 _ _).1]
      refine mul_le_mul ((h_step_hyp_62530 j l F P w hreg supp_coeff_le_of_mvpoly_poly_lem_80).2.trans (witt_subspace_le_lem_860 hL w ?_)) (hle l)
        (h_step_hyp_28838 _ 0).2.2.1 (zero_le_one.trans hM1)
      exact (dvd_prod_of_mem (fun l => cont_eq_lem_28 j l) (mem_univ l)).trans
        (dvd_prod_of_mem (fun j => ∏ l, cont_eq_lem_28 j l) (mem_univ j))
  simpa using this

end SchemesCurvesNormsNs

open SchemesCurvesNormsNs in
theorem schemes_curves_eq_lem_478 : SchemesCurvesNormsNs := by
  intro hL h_le_hyp_8720 h_le_hyp_15198 h_step_hyp_20206 k _ _ V Y
  obtain ⟨q, s, 𝒜, coeff_ne_zero_of_val_lem, -⟩ := h_le_hyp_8720 k V Empty Empty.elim
  choose n₀ g hg₀ hgen using fun i => (h_step_hyp_20206 k V Y).2 (𝒜.U i)
  clear hg₀
  let H : Fin (q + 1) → Fin (∑ i, n₀ i) → V.K := fun i l => g i l
  have hH : ∀ i, IsSumIffPred4 Y (𝒜.U i) (H i) := fun i =>
    hgen i _ (single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i))
  have h_step_hyp_7160 := fun (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.CoreArithmeticNs62 F) (w : Place F) =>
    CoreArithmeticNs504.core_arithmetic_exists_lem_534 𝒜 P (𝒜.covers P.pt) w
  refine ⟨fun F _ _ _ P w => -Real.log (⨆ l, w.norm (P.value_2 (H (h_step_hyp_7160 F P w).choose l))),
    fun x => ?_⟩
  obtain ⟨i₀, hx⟩ := 𝒜.covers x
  refine ⟨𝒜.U i₀, _, H i₀, s, 𝒜.t i₀, hx, hH i₀, 𝒜.mvpolyPolyDef_1202 i₀, fun N => ?_⟩
  choose M hM using fun i => IdealStruct48 hL h_le_hyp_15198 schemes_curves_eq_lem_2388 schemes_curves_eq_lem_926
    schemes_curves_eq_lem_132 (𝒜.mvpolyPolyDef_1202 i₀) (𝒜.mvpolyPolyDef_1202 i) (coeff_ne_zero_of_val_lem i₀) (coeff_ne_zero_of_val_lem i) (hH i₀) (hH i) N
  choose M' hM' using fun i => IdealStruct48 hL h_le_hyp_15198 schemes_curves_eq_lem_2388 schemes_curves_eq_lem_926
    schemes_curves_eq_lem_132 (𝒜.mvpolyPolyDef_1202 i) (𝒜.mvpolyPolyDef_1202 i₀) (coeff_ne_zero_of_val_lem i) (coeff_ne_zero_of_val_lem i₀) (hH i) (hH i₀) N
  refine ⟨∏ i, M i * M' i, fun F _ _ _ P w hP _ supp_coeff_le_of_mvpoly_poly_lem_80 => ?_⟩
  obtain ⟨hc, h_step_hyp_58684⟩ := (h_step_hyp_7160 F P w).choose_spec
  set c := (h_step_hyp_7160 F P w).choose
  have h_step_hyp_37402 : ∀ j, w.norm (P.value_2 (𝒜.t c j)) ≤ w.bound N :=
    h_step_hyp_58684 i₀ hP _ ((hL F).2.1 w N 1).1 supp_coeff_le_of_mvpoly_poly_lem_80
  have h_step_hyp_28838 := (hL F).1 w
  have hdvd : ∀ {m : ℕ+}, m ∣ M c * M' c → w.bound m ≤ w.bound (∏ i, M i * M' i) := fun hm =>
    witt_subspace_le_lem_860 hL w (hm.trans (dvd_prod_of_mem (fun i => M i * M' i) (mem_univ c)))
  have h₁ := hM c F P w hP hc supp_coeff_le_of_mvpoly_poly_lem_80 h_step_hyp_37402
  have h₂ := hM' c F P w hc hP h_step_hyp_37402 supp_coeff_le_of_mvpoly_poly_lem_80
  refine log_abs_le_lem_152 (Real.iSup_nonneg fun l => (h_step_hyp_28838 _ 0).2.2.1)
    (Real.iSup_nonneg fun l => (h_step_hyp_28838 _ 0).2.2.1) ((hL F).2.1 w _ 1).1 ?_ ?_
  · exact h₁.trans (mul_le_mul_of_nonneg_right (hdvd (dvd_mul_right _ _))
      (Real.iSup_nonneg fun l => (h_step_hyp_28838 _ 0).2.2.1))
  · exact h₂.trans (mul_le_mul_of_nonneg_right (hdvd (dvd_mul_left _ _))
      (Real.iSup_nonneg fun l => (h_step_hyp_28838 _ 0).2.2.1))

end Arithmetic2.CompleteVarieties.CoreArithmeticNs2554
