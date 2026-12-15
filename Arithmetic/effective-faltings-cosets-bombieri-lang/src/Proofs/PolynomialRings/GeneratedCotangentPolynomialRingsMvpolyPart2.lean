module
public import Proofs.PolynomialRings.GeneratedCotangentMvpolyPoly884
public import Proofs.ArtinGalois.GeneratedCotangentPolynomialRings1220
public import Proofs.PolynomialRings.GeneratedCotangentPolynomialRingsEqPart2
public import Proofs.ArtinGalois.GeneratedCotangentIntegralArtinGaloisCard
public import Proofs.MatrixLinear.GeneratedCotangentMatrixDetNe
import Proofs.MatrixLinear.CoreArithmeticNs62PolynomialRingsEq
import Proofs.ArtinGalois.GeneratedCotangentArtinGaloisEq
import Proofs.CoreArithmetic.PolynomialRingsNs10CoreArithmeticEq

@[expose] public section

noncomputable section
namespace Corollaries.GeneratedCotangent
open NumberField Height Module MvPolynomial

namespace EffectiveForm
open Arithmetic2.V.EffectiveForm ArtinGaloisNs278

variable {r : ℕ} {B : Finset (Fin (r + 1))}

open Classical in
theorem polynomial_rings_prop_of_mvpoly_poly_lem_950 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (h_eq_hyp_9320 : PolynomialRingsNs10.CoreArithmeticNs134 G) {g : ℕ} {k : Type}
    [Field k] [NumberField k] {θ : k} {ι : Type} [Fintype ι] {ρ : ι → MvPolynomial (Fin (r + 1)) k}
    {deg : ι → ℕ} (hρ : ∀ i, (ρ i).IsHomogeneous (deg i)) (ω : ArtinGaloisHelpersNs4 ρ)
    (h_step_hyp_17138 : PolynomialRingsNs1504 g θ ρ ω) {qs : MvPolynomial (Option (Fin (r + 1))) ℤ} {e : ℕ}
    (hs : (specialise θ qs).IsHomogeneous e) {F : Type} [Field F] [Algebra k F]
    {z : Fin (r + 1) → F} (log_height_finrank_log_le_lem_8 : aeval z (specialise θ qs) ≠ 0) {o : Fin (r + 1)}
    (hB : ∀ b, b ∈ B ↔ z b ≠ 0)
    {μ : MvPolynomial Unit ℤ} {m₀ : ℕ} (hm₀ : G g ≤ m₀) (CoreArithmeticNs2082 : PolynomialRingsRelationsNs G θ ρ μ qs e z o B m₀)
    (witt_subspace_prop_of_mvpoly_poly_lem_138 : Field.IsPolynomialRingsExistsPred480 G) :
    ∃ (N : ℕ) (𝒢 : Finset CoreArithmeticNs2082.Z.K) (S : Finset k) (R : ℕ), 0 < N ∧ N ≤ G^[8] CoreArithmeticNs2082.m ∧
      R ≤ G^[11] CoreArithmeticNs2082.m ∧ S.card ≤ G^[11] CoreArithmeticNs2082.m ∧
      (∀ c ∈ S, ∃ p : MvPolynomial Unit ℤ,
        p ≠ 0 ∧ Bounded2 (G^[11] CoreArithmeticNs2082.m) p ∧ aeval (fun _ => c) p = 0) ∧
      Field.FewOptimal (G^[11] CoreArithmeticNs2082.m) (fun t : CoreArithmeticNs2082.T => CoreArithmeticNs2082.w t) 𝒢 ∧
      ∀ φ : Arithmetic2.V.CoreArithmeticNs62 CoreArithmeticNs2082.Z.K F, CoreArithmeticNs2082.Z.ArtinGaloisNs2558 𝒢 z φ →
      (∀ i, CoreArithmeticNs2082.w i ∈ φ.A ∧ φ.val (CoreArithmeticNs2082.w i) = mvpolyPolyDef_98 θ qs e z o i) →
        (fun I => φ.val (CoreArithmeticNs2082.Z.mvpolyPolyMvpolyDef (mvpolyPolyDef_884 CoreArithmeticNs2082.Z ω) I)) ≠ 0 ∧
        ∀ (v : AbsoluteValue F ℝ) (b : Fin (r + 1)), (∀ b', v (z b') ≤ v (z b)) →
          (e : ℝ) * Real.log (⨆ l, v (z l / z o)) +
              N * Real.log (⨆ I, v (φ.val (CoreArithmeticNs2082.Z.mvpolyPolyMvpolyDef (mvpolyPolyDef_884 CoreArithmeticNs2082.Z ω) I))) -
              Real.log (v (aeval (fun l => z l / z o) (specialise θ qs))) ≤
            N * Real.log (mvpolyPolyDef_396 CoreArithmeticNs2082.Z ω (aeval CoreArithmeticNs2082.Z.ξ (specialise θ qs)) e φ v b) +
              Real.log ((if IsNonarchimedean v then 1 else (R : ℝ)) *
                max 1 (⨆ c : S, v (algebraMap k F c))) := by
  have hgm : g < CoreArithmeticNs2082.m := (hG.core_arithmetic_le_lem_36 g).trans_le (hm₀.trans CoreArithmeticNs2082.artin_galois_le_lem_1488)
  have hr : r + 1 ≤ CoreArithmeticNs2082.m := h_step_hyp_17138.artin_galois_le_lem_3206.trans hgm.le
  have h_le_hyp_10964 : ω.g ≤ CoreArithmeticNs2082.m := h_step_hyp_17138.artin_galois_exists_lem_86.trans hgm.le
  have hθ := h_step_hyp_17138.artin_galois_eq_lem_5068
  have hc := h_step_hyp_17138.artin_galois_exists_lem_762
  have hg : g ≤ G CoreArithmeticNs2082.m := hgm.le.trans (hG.core_arithmetic_le_lem_36 _).le
  set t := aeval CoreArithmeticNs2082.Z.ξ (specialise θ qs) with ht
  set W := mvpolyPolyDef_884 CoreArithmeticNs2082.Z ω with hW
  set N := G^[6] CoreArithmeticNs2082.m with hN
  obtain ⟨I₀, hI₀⟩ : ∃ I, CoreArithmeticNs2082.Z.mvpolyPolyMvpolyDef W I ≠ 0 :=
    matrix_det_ne_zero_of_lin_indep_lem_8 W (matrix_linear_mem_lem_1874 k r ι ρ deg hρ ω CoreArithmeticNs2082.Z CoreArithmeticNs2082.eqns).2.1
  have h_step_hyp_22058 : ∀ (b : Fin (r + 1)) I, CoreArithmeticNs2082.Z.mvpolyPolyMvpolyDef W I ∈ CoreArithmeticNs2082.Z.coreArithmeticDef_1128 W t e b := fun b I =>
    Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ I))
  let quot : B → CoreArithmeticNs2082.Z.K → (Fin CoreArithmeticNs2082.Z.n → Fin ω.g) → CoreArithmeticNs2082.Z.K := fun b f₀ I =>
    (CoreArithmeticNs2082.Z.mvpolyPolyMvpolyDef W I / f₀) ^ N / CoreArithmeticNs2082.w (PolynomialRingsNs1086.mvpolyPolyDef_38 b)
  have hquot : ∀ (b : B) (f₀ : CoreArithmeticNs2082.Z.coreArithmeticDef_1128 W t e b) (I : Fin CoreArithmeticNs2082.Z.n → Fin ω.g),
      ∃ S : Finset CoreArithmeticNs2082.Z.K, f₀.1 ≠ 0 →
      Field.FewOptimal (G^[8] CoreArithmeticNs2082.m) CoreArithmeticNs2082.artinGaloisDef_576.y S ∧ (∀ a ∈ S, a ∈ gen CoreArithmeticNs2082.artinGaloisDef_594) ∧
      ∀ (F' : Type) [Field F'] (p : Arithmetic2.V.CoreArithmeticNs62 CoreArithmeticNs2082.Z.K F'), (∀ a ∈ S, a ∈ p.A) →
        (∀ i, CoreArithmeticNs2082.artinGaloisDef_950 ω b f₀.1 i ∈ p.A) → quot b f₀.1 I ∈ p.A →
        ∀ (w : AbsoluteValue F' ℝ) (μ' : ℝ), 1 ≤ μ' → (∀ a ∈ S, w (p.val a) ≤ μ') →
        (∀ i, w (p.val (CoreArithmeticNs2082.artinGaloisDef_950 ω b f₀.1 i)) ≤ 1) →
        w (p.val (quot b f₀.1 I)) ≤ G^[8] CoreArithmeticNs2082.m * μ' ∧
          (IsNonarchimedean w → w (p.val (quot b f₀.1 I)) ≤ μ') := by
    intro b f₀ I
    by_cases h0 : f₀.1 = 0
    · exact ⟨∅, fun h => absurd h0 h⟩
    · have h_step_hyp_31818 : G^[5] CoreArithmeticNs2082.m ≤ G^[7] CoreArithmeticNs2082.m := hG.core_arithmetic_le_lem_2330 (by norm_num) le_rfl
      obtain ⟨S, hS⟩ := witt_subspace_prop_of_mvpoly_poly_lem_138 CoreArithmeticNs2082.artinGaloisDef_576 (G^[7] CoreArithmeticNs2082.m) Unit _ CoreArithmeticNs2082.artinGaloisDef_594 (CoreArithmeticNs2082.artinGaloisDef_950 ω b f₀.1)
        (quot b f₀.1 I) (artin_galois_prop_lem_956 h_step_hyp_31818 (CoreArithmeticNs2082.artin_galois_prop_lem_2904 hG hr))
        (artin_galois_prop_lem_956 h_step_hyp_31818 (CoreArithmeticNs2082.artin_galois_prop_lem_366 hG h_eq_hyp_9320 hr hg h_le_hyp_10964 hc hs log_height_finrank_log_le_lem_8 hB b f₀.2 h0).1)
        (CoreArithmeticNs2082.polynomial_rings_prop_lem_244 hG h_eq_hyp_9320 hr hg hc hs log_height_finrank_log_le_lem_8 hB b f₀.2 h0 I)
        (CoreArithmeticNs2082.artin_galois_prop_lem_2580 hG h_eq_hyp_9320 hr hθ hρ hg h_le_hyp_10964 hc hs log_height_finrank_log_le_lem_8 hB b f₀.2 h0 I)
      exact ⟨S, fun _ => hS⟩
  choose IsValIffPred12 h_step_hyp_688 using hquot
  have analyticMatrixDef : ∀ a : CoreArithmeticNs2082.Z.K, ∃ c : k, a ∈ gen CoreArithmeticNs2082.artinGaloisDef_594 → algebraMap k CoreArithmeticNs2082.Z.K c = a :=
    fun a => by
      by_cases ha : a ∈ gen CoreArithmeticNs2082.artinGaloisDef_594
      · obtain ⟨c, hc⟩ := CoreArithmeticNs2082.matrix_linear_eq_lem_11204 ha
        exact ⟨c, fun _ => hc⟩
      · exact ⟨0, fun h => absurd h ha⟩
  choose pull analyticMatrixDef using analyticMatrixDef
  let nonzero : ∀ b : B, Finset (CoreArithmeticNs2082.Z.coreArithmeticDef_1128 W t e b) := fun b =>
    Finset.univ.filter fun f₀ => f₀.1 ≠ 0
  let S : Finset k := Finset.univ.biUnion fun b : B => (nonzero b).biUnion fun f₀ =>
    Finset.univ.biUnion fun I => (IsValIffPred12 b f₀ I).image pull
  let 𝒢 : Finset CoreArithmeticNs2082.Z.K := insert (CoreArithmeticNs2082.Z.mvpolyPolyMvpolyDef W I₀)⁻¹ (Finset.univ.biUnion fun b : B =>
    CoreArithmeticNs2082.Z.coreArithmeticDef_1128 W t e b ∪ (nonzero b).biUnion fun f₀ =>
      (CoreArithmeticNs2082.Z.coreArithmeticDef_1128 W t e b).image (· / f₀.1) ∪ Finset.univ.image fun I => quot b f₀.1 I)
  have h_mem_hyp_2426 : (CoreArithmeticNs2082.Z.mvpolyPolyMvpolyDef W I₀)⁻¹ ∈ 𝒢 := Finset.mem_insert_self _ _
  have h_step_hyp_38988 : ∀ (b : B) {f}, f ∈ CoreArithmeticNs2082.Z.coreArithmeticDef_1128 W t e b → f ∈ 𝒢 := fun b f hf =>
    Finset.mem_insert_of_mem
      (Finset.mem_biUnion.mpr ⟨b, Finset.mem_univ _, Finset.mem_union_left _ hf⟩)
  have h_step_hyp_45022 : ∀ (b : B) (f₀ : CoreArithmeticNs2082.Z.coreArithmeticDef_1128 W t e b) {f}, f₀.1 ≠ 0 →
      f ∈ CoreArithmeticNs2082.Z.coreArithmeticDef_1128 W t e b → f / f₀.1 ∈ 𝒢 :=
    fun b f₀ f h0 hf => Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨b, Finset.mem_univ _,
      Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨f₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩,
          Finset.mem_union_left _ (Finset.mem_image_of_mem _ hf)⟩)⟩)
  have h_step_hyp_59460 : ∀ (b : B) (f₀ : CoreArithmeticNs2082.Z.coreArithmeticDef_1128 W t e b) (I), f₀.1 ≠ 0 → quot b f₀.1 I ∈ 𝒢 :=
    fun b f₀ I h0 => Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨b, Finset.mem_univ _,
      Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨f₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩,
          Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ I))⟩)⟩)
  have hI : Fintype.card (Fin CoreArithmeticNs2082.Z.n → Fin ω.g) ≤ G CoreArithmeticNs2082.m := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    exact hG.artin_galois_le_of_nat_deg_lem (i := 0) h_le_hyp_10964 ((Nat.le_succ_of_le CoreArithmeticNs2082.inj_le_lem_42).trans hr)
  have h_step_hyp_59950 : ∀ b : B, (nonzero b).card ≤ G^[3] CoreArithmeticNs2082.m := fun b =>
    (Finset.card_filter_le _ _).trans (by
      rw [Finset.card_univ, Fintype.card_coe]
      exact CoreArithmeticNs2082.card_le_lem_764 hG hr h_le_hyp_10964 t b)
  have val_fld_3706 : (Finset.univ : Finset B).card ≤ CoreArithmeticNs2082.m := by
    rw [Finset.card_univ, Fintype.card_coe]
    exact (Finset.card_le_univ B).trans (by simpa using hr)
  refine ⟨N, 𝒢, S, G^[8] CoreArithmeticNs2082.m, lt_of_lt_of_le (by omega) (hG.core_arithmetic_le_lem_262 6 _),
    hG.core_arithmetic_le_lem_2330 (by norm_num) le_rfl, hG.core_arithmetic_le_lem_2330 (by norm_num) le_rfl, ?_, ?_, ?_, ?_⟩
  · have h_mem_hyp_3580 : ∀ b f₀ I, f₀ ∈ nonzero b → (IsValIffPred12 b f₀ I).card ≤ G^[8] CoreArithmeticNs2082.m :=
      fun b f₀ I h => (h_step_hyp_688 b f₀ I (Finset.mem_filter.mp h).2).1.1
    have h_eq_hyp_32 : G CoreArithmeticNs2082.m * G^[8] CoreArithmeticNs2082.m ≤ G^[9] CoreArithmeticNs2082.m :=
      hG.tensor_liouville_le_lem_8 (hG.core_arithmetic_le_lem_2330 (i := 1) (by norm_num) le_rfl) le_rfl
    have h_step_hyp_48100 : G^[3] CoreArithmeticNs2082.m * (G CoreArithmeticNs2082.m * G^[8] CoreArithmeticNs2082.m) ≤ G^[10] CoreArithmeticNs2082.m :=
      hG.tensor_liouville_le_lem_8 (hG.core_arithmetic_le_lem_2330 (by norm_num) le_rfl) h_eq_hyp_32
    have h_step_hyp_13094 : CoreArithmeticNs2082.m * (G^[3] CoreArithmeticNs2082.m * (G CoreArithmeticNs2082.m * G^[8] CoreArithmeticNs2082.m)) ≤ G^[11] CoreArithmeticNs2082.m :=
      hG.tensor_liouville_le_lem_8 (hG.core_arithmetic_le_lem_262 10 _) h_step_hyp_48100
    refine (Finset.card_biUnion_le_card_mul _ _ _ fun b _ => ?_).trans
      ((Nat.mul_le_mul val_fld_3706 le_rfl).trans h_step_hyp_13094)
    refine (Finset.card_biUnion_le_card_mul _ _ _ fun f₀ hf₀ => ?_).trans
      (Nat.mul_le_mul (h_step_hyp_59950 b) le_rfl)
    refine (Finset.card_biUnion_le_card_mul _ _ _ fun I _ =>
      Finset.card_image_le.trans (h_mem_hyp_3580 b f₀ I hf₀)).trans (Nat.mul_le_mul ?_ le_rfl)
    simpa using hI
  · intro c hc'
    simp only [S, nonzero, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_filter] at hc'
    obtain ⟨b, f₀, hf₀, I, a, ha, rfl⟩ := hc'
    obtain ⟨h_lt_hyp_1852, hgen, -⟩ := h_step_hyp_688 b f₀ I hf₀
    have hac := analyticMatrixDef a (hgen a ha)
    have halg : IsAlgebraic ℚ a :=
      hac ▸ (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) (pull a)).algebraMap
    obtain ⟨p, hp0, hpb, hpa⟩ := mvpoly_poly_ne_zero_lem_40 CoreArithmeticNs2082.indep (h_lt_hyp_1852.2 a ha) halg
    refine ⟨p, hp0, Bounded2.mono (hG.core_arithmetic_le_lem_2330 (by norm_num) le_rfl) hpb,
      (algebraMap k CoreArithmeticNs2082.Z.K).injective ?_⟩
    rw [map_zero, ← hpa]
    conv_rhs => rw [← hac]
    rw [← MvPolynomial.aeval_algebraMap_apply]
    rfl
  · have hsize := fun (b : B) {f} (hf : f ∈ CoreArithmeticNs2082.Z.coreArithmeticDef_1128 W t e b) =>
      CoreArithmeticNs2082.polynomial_rings_prop_lem_670 hG h_eq_hyp_9320 hr hg hc hs log_height_finrank_log_le_lem_8 hB b hf
    have h_step_hyp_27294 : 1 ≤ G^[4] CoreArithmeticNs2082.m := le_trans (by omega) (hr.trans (hG.core_arithmetic_le_lem_262 4 _))
    refine ⟨?_, fun y hy => ?_⟩
    · have h4 : G^[3] CoreArithmeticNs2082.m + G CoreArithmeticNs2082.m ≤ G^[4] CoreArithmeticNs2082.m :=
        hG.log_le_lem_14 le_rfl (hG.core_arithmetic_le_lem_2330 (i := 1) (by norm_num) le_rfl)
      have h5 : G^[3] CoreArithmeticNs2082.m * G^[4] CoreArithmeticNs2082.m ≤ G^[5] CoreArithmeticNs2082.m :=
        hG.tensor_liouville_le_lem_8 (hG.core_arithmetic_le_lem_2330 (by norm_num) le_rfl) le_rfl
      have core_arithmetic_eq_lem_23628 : G^[3] CoreArithmeticNs2082.m + G^[3] CoreArithmeticNs2082.m * G^[4] CoreArithmeticNs2082.m ≤ G^[6] CoreArithmeticNs2082.m :=
        hG.log_le_lem_14 (hG.core_arithmetic_le_lem_2330 (by norm_num) le_rfl) h5
      have h7 : CoreArithmeticNs2082.m * G^[6] CoreArithmeticNs2082.m ≤ G^[7] CoreArithmeticNs2082.m := hG.tensor_liouville_le_lem_8 (hG.core_arithmetic_le_lem_262 6 _) le_rfl
      have h_dvd_hyp_98 : G^[7] CoreArithmeticNs2082.m + 1 ≤ G^[11] CoreArithmeticNs2082.m :=
        (Nat.add_le_add_right (hG.core_arithmetic_le_lem_2330 (i := 7) (j := 10) (by norm_num) le_rfl) 1).trans
          ((hG.core_arithmetic_le_lem_36 _).trans_le (by rw [← Function.iterate_succ_apply' G 10 CoreArithmeticNs2082.m]))
      refine (Finset.card_insert_le _ _).trans (le_trans (Nat.add_le_add_right ?_ 1) h_dvd_hyp_98)
      refine (Finset.card_biUnion_le_card_mul _ _ _ fun b _ => ?_).trans
        ((Nat.mul_le_mul val_fld_3706 le_rfl).trans h7)
      refine (Finset.card_union_le _ _).trans
        (le_trans (Nat.add_le_add (CoreArithmeticNs2082.card_le_lem_764 hG hr h_le_hyp_10964 t b) ?_) core_arithmetic_eq_lem_23628)
      refine (Finset.card_biUnion_le_card_mul _ _ _ fun f₀ _ => ?_).trans
        (Nat.mul_le_mul (h_step_hyp_59950 b) le_rfl)
      refine (Finset.card_union_le _ _).trans (le_trans (Nat.add_le_add
        (Finset.card_image_le.trans (CoreArithmeticNs2082.card_le_lem_764 hG hr h_le_hyp_10964 t b))
        (Finset.card_image_le.trans ?_)) h4)
      simpa using hI
    · simp only [𝒢, nonzero, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_union,
        Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter] at hy
      rcases hy with rfl | ⟨b, hy | ⟨f₀, core_arithmetic_eq_zero_lem_46, ⟨f, hf, rfl⟩ | ⟨I, rfl⟩⟩⟩
      · have h := hsize ⟨o, (hB o).mpr CoreArithmeticNs2082.polynomial_rings_ne_zero_lem_62⟩ (h_step_hyp_22058 o I₀)
        exact AlgOfSize.mono (hG.core_arithmetic_le_lem_2330 (i := 5) (by norm_num) le_rfl)
          (h_eq_hyp_9320.core_arithmetic_eq_lem_13166.core_arithmetic_eq_lem_90 h)
      · exact AlgOfSize.mono (hG.core_arithmetic_le_lem_2330 (by norm_num) le_rfl) (hsize b hy)
      · exact AlgOfSize.mono (hG.core_arithmetic_le_lem_2330 (i := 5) (by norm_num) le_rfl)
          (artin_galois_prop_lem_2760 h_eq_hyp_9320 _ h_step_hyp_27294 (hsize b hf) (hsize b f₀.2) core_arithmetic_eq_zero_lem_46)
      · exact AlgOfSize.mono (hG.core_arithmetic_le_lem_2330 (by norm_num) le_rfl)
          (CoreArithmeticNs2082.polynomial_rings_prop_lem_244 hG h_eq_hyp_9320 hr hg hc hs log_height_finrank_log_le_lem_8 hB b f₀.2 core_arithmetic_eq_zero_lem_46 I)
  · intro φ h_le_hyp_8720 h_step_hyp_42620
    have h_eq_hyp_9740 := PolynomialRingsNs116.ArtinGaloisNs2558.abs_ne_zero_lem _ h_le_hyp_8720
      (h_step_hyp_38988 ⟨o, (hB o).mpr CoreArithmeticNs2082.polynomial_rings_ne_zero_lem_62⟩ (h_step_hyp_22058 o I₀)) h_mem_hyp_2426 hI₀
    refine ⟨fun h => h_eq_hyp_9740.1 (congrFun h I₀), fun v b hb => ?_⟩
    have h_lt_hyp_1286 : 0 < v (z o) := v.pos CoreArithmeticNs2082.polynomial_rings_ne_zero_lem_62
    have hzb : z b ≠ 0 := fun h => by
      have h1 := hb o
      rw [h, map_zero] at h1
      exact absurd h1 (not_le.mpr h_lt_hyp_1286)
    let core_arithmetic_le_lem_3520 : B := ⟨b, (hB b).mpr hzb⟩
    obtain ⟨f₀, hf₀, hmax⟩ :=
      Finset.exists_max_image (CoreArithmeticNs2082.Z.coreArithmeticDef_1128 W t e b) (fun f => v (φ.val f)) ⟨_, h_step_hyp_22058 b I₀⟩
    obtain ⟨I₁, -, h_step_hyp_41578⟩ := Finset.exists_max_image Finset.univ
      (fun I => v (φ.val (CoreArithmeticNs2082.Z.mvpolyPolyMvpolyDef W I))) ⟨I₀, Finset.mem_univ _⟩
    have h_eq_hyp_6838 : 0 < v (φ.val (CoreArithmeticNs2082.Z.mvpolyPolyMvpolyDef W I₀)) := v.pos h_eq_hyp_9740.1
    have hY : 0 < v (φ.val f₀) := h_eq_hyp_6838.trans_le (hmax _ (h_step_hyp_22058 b I₀))
    have hX : 0 < v (φ.val (CoreArithmeticNs2082.Z.mvpolyPolyMvpolyDef W I₁)) := h_eq_hyp_6838.trans_le (h_step_hyp_41578 _ (Finset.mem_univ _))
    have core_arithmetic_eq_zero_lem_46 : f₀ ≠ 0 := fun h => by
      rw [h, Arithmetic2.V.CoreArithmeticNs62.artin_galois_eq_zero_lem_6, map_zero] at hY
      exact lt_irrefl _ hY
    obtain ⟨-, hgen, hbound⟩ := h_step_hyp_688 core_arithmetic_le_lem_3520 ⟨f₀, hf₀⟩ I₁ core_arithmetic_eq_zero_lem_46
    have hSA : ∀ a ∈ IsValIffPred12 core_arithmetic_le_lem_3520 ⟨f₀, hf₀⟩ I₁, a ∈ φ.A ∧ φ.val a = algebraMap k F (pull a) :=
      fun a ha => by
        have h := h_le_hyp_8720.2.2.2 (pull a)
        rw [analyticMatrixDef a (hgen a ha)] at h
        exact h
    have h_mem_hyp_3954 : ∀ a ∈ IsValIffPred12 core_arithmetic_le_lem_3520 ⟨f₀, hf₀⟩ I₁, pull a ∈ S := fun a ha =>
      Finset.mem_biUnion.mpr ⟨core_arithmetic_le_lem_3520, Finset.mem_univ _, Finset.mem_biUnion.mpr ⟨⟨f₀, hf₀⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, core_arithmetic_eq_zero_lem_46⟩,
        Finset.mem_biUnion.mpr ⟨I₁, Finset.mem_univ _, Finset.mem_image_of_mem _ ha⟩⟩⟩
    have hζ : ∀ l, v (z l / z o) ≤ v (z b / z o) := fun l => by
      rw [map_div₀, map_div₀]
      exact div_le_div_of_nonneg_right (hb l) h_lt_hyp_1286.le
    have prop_fld_972 : 0 < v (z b / z o) := v.pos (div_ne_zero hzb CoreArithmeticNs2082.polynomial_rings_ne_zero_lem_62)
    have supp_coeff_le_of_mvpoly_poly_lem_80 := hbound F φ (fun a ha => (hSA a ha).1) (fun i => ?_)
      (h_le_hyp_8720.2.1 _ (h_step_hyp_59460 core_arithmetic_le_lem_3520 ⟨f₀, hf₀⟩ I₁ core_arithmetic_eq_zero_lem_46)) v (max 1 (⨆ c : S, v (algebraMap k F c)))
      (le_max_left _ _) (fun a ha => ?_) (fun i => ?_)
    rotate_left
    · rcases i with l | ⟨f, hf⟩
      · exact (h_step_hyp_42620 _).1
      · exact h_le_hyp_8720.2.1 _ (h_step_hyp_45022 core_arithmetic_le_lem_3520 ⟨f₀, hf₀⟩ core_arithmetic_eq_zero_lem_46 hf)
    · rw [(hSA a ha).2]
      exact le_max_of_le_right (le_ciSup (f := fun c : S => v (algebraMap k F c))
        (Finite.bddAbove_range _) (⟨pull a, h_mem_hyp_3954 a ha⟩ : S))
    · rcases i with l | ⟨f, hf⟩
      · change v (φ.val (CoreArithmeticNs2082.w (PolynomialRingsNs1086.coreArithmeticDef_68 l core_arithmetic_le_lem_3520))) ≤ 1
        rw [(h_step_hyp_42620 _).2]
        change v ((z l / z o) / (z b / z o)) ≤ 1
        rw [map_div₀]
        exact div_le_one_of_le₀ (hζ l) prop_fld_972.le
      · change v (φ.val (f / f₀)) ≤ 1
        have h1 : φ.val (f / f₀ * f₀) = φ.val (f / f₀) * φ.val f₀ :=
          φ.artin_galois_mem_lem_24 (h_le_hyp_8720.2.1 _ (h_step_hyp_45022 core_arithmetic_le_lem_3520 ⟨f₀, hf₀⟩ core_arithmetic_eq_zero_lem_46 hf)) (h_le_hyp_8720.2.1 _ (h_step_hyp_38988 core_arithmetic_le_lem_3520 hf₀))
        rw [div_mul_cancel₀ _ core_arithmetic_eq_zero_lem_46] at h1
        have h2 : v (φ.val f) ≤ v (φ.val f₀) := hmax f hf
        rw [h1, map_mul] at h2
        exact (mul_le_iff_le_one_left hY).mp h2
    have h_step_hyp_11342 : ⨆ l, v (z l / z o) = v (z b / z o) :=
      le_antisymm (ciSup_le hζ)
        (le_ciSup (f := fun l => v (z l / z o)) (Finite.bddAbove_range _) b)
    have : Nonempty (Fin CoreArithmeticNs2082.Z.n → Fin ω.g) := ⟨I₀⟩
    have h_step_hyp_60954 : ⨆ I, v (φ.val (CoreArithmeticNs2082.Z.mvpolyPolyMvpolyDef W I)) = v (φ.val (CoreArithmeticNs2082.Z.mvpolyPolyMvpolyDef W I₁)) :=
      le_antisymm (ciSup_le fun I => h_step_hyp_41578 I (Finset.mem_univ _))
        (le_ciSup (f := fun I => v (φ.val (CoreArithmeticNs2082.Z.mvpolyPolyMvpolyDef W I))) (Finite.bddAbove_range _) I₁)
    have h_eq_hyp_1620 : mvpolyPolyDef_396 CoreArithmeticNs2082.Z ω t e φ v b = v (φ.val f₀) := by
      have : Nonempty (CoreArithmeticNs2082.Z.coreArithmeticDef_1128 W t e b) := ⟨⟨f₀, hf₀⟩⟩
      exact le_antisymm (ciSup_le fun f => hmax f f.2)
        (le_ciSup (f := fun f : CoreArithmeticNs2082.Z.coreArithmeticDef_1128 W t e b => v (φ.val f)) (Finite.bddAbove_range _)
          ⟨f₀, hf₀⟩)
    have hs0 := CoreArithmeticNs2082.polynomial_rings_ne_zero_lem_282 hs log_height_finrank_log_le_lem_8 hB core_arithmetic_le_lem_3520
    have hσ : 0 < v (aeval (fun l => z l / z o) (specialise θ qs)) :=
      v.pos (CoreArithmeticNs2082.polynomial_rings_ne_zero_lem_154 hs log_height_finrank_log_le_lem_8)
    have hxK : quot core_arithmetic_le_lem_3520 f₀ I₁ * CoreArithmeticNs2082.w (PolynomialRingsNs1086.mvpolyPolyDef_38 core_arithmetic_le_lem_3520) * f₀ ^ N = CoreArithmeticNs2082.Z.mvpolyPolyMvpolyDef W I₁ ^ N := by
      simp only [quot]
      field_simp
      rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero _ core_arithmetic_eq_zero_lem_46)]
    have h_step_hyp_62116 := h_le_hyp_8720.2.1 _ (h_step_hyp_59460 core_arithmetic_le_lem_3520 ⟨f₀, hf₀⟩ I₁ core_arithmetic_eq_zero_lem_46)
    have h_eq_hyp_2364 := h_le_hyp_8720.2.1 _ (h_step_hyp_38988 core_arithmetic_le_lem_3520 hf₀)
    have h_ne_zero_hyp_884 := h_le_hyp_8720.2.1 _ (h_step_hyp_38988 core_arithmetic_le_lem_3520 (h_step_hyp_22058 b I₁))
    have artin_galois_eq_lem_4258 := h_step_hyp_42620 (PolynomialRingsNs1086.mvpolyPolyDef_38 core_arithmetic_le_lem_3520)
    have h_sum_hyp_188 : φ.val (quot core_arithmetic_le_lem_3520 f₀ I₁) * φ.val (CoreArithmeticNs2082.w (PolynomialRingsNs1086.mvpolyPolyDef_38 core_arithmetic_le_lem_3520)) * φ.val f₀ ^ N =
        φ.val (CoreArithmeticNs2082.Z.mvpolyPolyMvpolyDef W I₁) ^ N := by
      rw [← φ.artin_galois_eq_zero_lem_8 h_eq_hyp_2364, ← φ.artin_galois_mem_lem_24 h_step_hyp_62116 artin_galois_eq_lem_4258.1,
        ← φ.artin_galois_mem_lem_24 (φ.A.mul_mem h_step_hyp_62116 artin_galois_eq_lem_4258.1) (pow_mem h_eq_hyp_2364 N), hxK, φ.artin_galois_eq_zero_lem_8 h_ne_zero_hyp_884]
    have h_ne_zero_hyp_48 : mvpolyPolyDef_98 (B := B) θ qs e z o (PolynomialRingsNs1086.mvpolyPolyDef_38 core_arithmetic_le_lem_3520) =
        aeval (fun l => z l / z o) (specialise θ qs) / (z b / z o) ^ e := rfl
    rw [artin_galois_eq_lem_4258.2, h_ne_zero_hyp_48] at h_sum_hyp_188
    have hrel := congrArg v h_sum_hyp_188
    simp only [map_mul] at hrel
    rw [map_div₀ v (aeval (fun l => z l / z o) (specialise θ qs)) ((z b / z o) ^ e)] at hrel
    simp only [map_pow] at hrel
    have hQ : v (φ.val (quot core_arithmetic_le_lem_3520 f₀ I₁)) ≤ (if IsNonarchimedean v then 1 else (G^[8] CoreArithmeticNs2082.m : ℝ)) *
        max 1 (⨆ c : S, v (algebraMap k F c)) := by
      split_ifs with hna
      · rw [one_mul]
        exact supp_coeff_le_of_mvpoly_poly_lem_80.2 hna
      · exact supp_coeff_le_of_mvpoly_poly_lem_80.1
    rw [h_step_hyp_11342, h_step_hyp_60954, h_eq_hyp_1620]
    exact log_le_lem_930 hX hY hσ prop_fld_972 hrel hQ

end EffectiveForm

end Corollaries.GeneratedCotangent
