module
public import Proofs.PolynomialRings.MatrixLinearNs1844PolynomialRingsEqPart2
public import Proofs.MatrixLinear.MatrixLinearNs1844MatrixLinearEq
public import Proofs.PolynomialRings.MatrixLinearNs1844PolynomialRingsEq
public import Proofs.PolynomialRings.MatrixLinearNs1844ArtinGalois3028
public import Proofs.CombinatoricsGraph.MatrixLinearNs1844NatDegEq
public import Proofs.PolynomialRings.PolynomialRingsNs1982PolynomialRingsEq
public import Proofs.MatrixLinear.MatrixLinearNs708ConvexMeasureEq
public import Proofs.ArtinGalois.TensorLiouvilleNs90Conj
public import Proofs.ArtinGalois.TensorLiouvilleNs90ArtinGaloisNe
public import Proofs.PolynomialRings.MatrixLinearNs708PolynomialRingsLe
public import Proofs.ArtinGalois.ArtinGaloisNs2158ArtinGalois2002
public import Proofs.PolynomialRings.LogCotangentPolynomialRingsEqPart7
public import Proofs.ArtinGalois.LogCotangentPolynomialRingsEq

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.MatrixLinearNs1844
open MvPolynomial Arithmetic2.V.EffectiveForm


private theorem core_arithmetic_prop_lem_1010 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : AlgOfSize g y x) : AlgOfSize g' y x := by
  obtain ⟨H, h_ne_zero_hyp_280, h_step_hyp_60686, h_step_hyp_45232⟩ := hx
  exact ⟨H, h_ne_zero_hyp_280, h_step_hyp_60686.mono h, h_step_hyp_45232⟩

private theorem polynomial_rings_eq_of_mvpoly_poly_lem_142 {τ A B F : Type} [CommRing A] [CommRing B] [FunLike F A B] [RingHomClass F A B]
    (f : F) (v : τ → A) (p : MvPolynomial τ ℤ) : f (aeval v p) = aeval (fun i => f (v i)) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

private theorem matrix_linear_eq_of_mvpoly_poly_lem_188 {B κ κ' : Type} [CommRing B] (f : κ → κ') (v : κ' → B)
    (R : Polynomial (MvPolynomial κ ℤ)) (z : B) :
    (R.map (rename f).toRingHom).eval₂ (aeval v).toRingHom z = R.eval₂ (aeval (v ∘ f)).toRingHom z := by
  rw [Polynomial.eval₂_map]
  congr 1
  exact RingHom.ext fun p => by simp [aeval_rename]

private theorem matrix_linear_eq_lem_11232 {E : Type} [Field E] (τ : E ≃+* E) {z : E} (h : τ z = z) (c : ℕ) :
    (τ ^ c) z = z := by
  rw [TensorLiouvilleNs90.abs_iff_lem_130]
  exact Function.iterate_fixed h c

private theorem artin_galois_eq_lem_8794 {E Ω n : Type} [Field E] [Field Ω] [Algebra E Ω] (A : Subalgebra E Ω)
    (φ : A →ₐ[E] E) (η : n → Ω) (hη : ∀ l, η l ∈ A) : PolynomialRingsNs808 E η fun l => φ ⟨η l, hη l⟩ := by
  intro p hp
  have h1 : aeval (fun l => (⟨η l, hη l⟩ : A)) p = 0 := by
    apply Subtype.val_injective
    rw [← A.val_apply, ← MatrixLinearNs2620.artin_galois_eq_of_mvpoly_poly_lem_32, ZeroMemClass.coe_zero]
    exact hp
  rw [MatrixLinearNs2620.artin_galois_eq_of_mvpoly_poly_lem_32 φ (fun l => (⟨η l, hη l⟩ : A)) p, h1, map_zero]

private theorem card_exists_lem_108 {Ω τ P : Type} [Field Ω] [CharZero Ω] [Fintype τ] [Finite P]
    (y : τ → Ω) (z : P → Ω) (hz : ∀ j, IsAlgebraic (Algebra.adjoin ℚ (Set.range y)) (z j)) :
    ∃ t : Finset P, t.card ≤ Fintype.card τ ∧
      ∀ x : Ω, IsAlgebraic (gen z) x → IsAlgebraic (gen fun s : t => z s) x := by
  classical
  have := Fintype.ofFinite P
  obtain ⟨t, -, hind, val_fld_1804, -⟩ := ArtinGaloisNs2158.MatrixDetLinIndepStruct2 (E := ℚ) (Empty.elim : Empty → Ω) z Finset.univ
    (Empty.elim : Empty → Ω) algebraicIndependent_empty_type algebraicIndependent_empty_type fun c => c.elim
  have he : Set.range (Empty.elim : Empty → Ω) = ∅ := Set.range_eq_empty _
  have hrange : Set.range (Sum.elim (Empty.elim : Empty → Ω) fun s : t => z s) = Set.range fun s : t => z s := by
    rw [Set.Sum.elim_range, he, Set.empty_union]
  have hgen : Set.range (Empty.elim : Empty → Ω) ∪ z '' ↑(Finset.univ : Finset P) = Set.range z := by
    rw [he, Set.empty_union, Finset.coe_univ, Set.image_univ]
  have h_inj_hyp_40 : AlgebraicIndependent ℚ fun s : t => z s := hind.comp Sum.inr Sum.inr_injective
  refine ⟨t, ?_, fun x hx => ?_⟩
  ·
    let M := AlgebraicIndependent.matroid ℚ Ω
    have hI : M.Indep (Set.range fun s : t => z s) := AlgebraicIndependent.matroid_indep_iff.2 h_inj_hyp_40.to_subtype_range
    have hsub : (Set.range fun s : t => z s) ⊆ M.closure (Set.range y) := by
      rintro _ ⟨c, rfl⟩
      rw [AlgebraicIndependent.matroid_closure_eq]
      exact (Subalgebra.mem_algebraicClosure _ _).2 (hz c)
    have h1 := hI.encard_le_eRk_of_subset hsub
    rw [Matroid.eRk_closure_eq] at h1
    have h2 := h1.trans (M.eRk_le_encard _)
    rw [h_inj_hyp_40.injective.encard_range] at h2
    have h3 : (Set.range y).encard ≤ ENat.card τ := by
      rw [← Set.image_univ, ← Set.encard_univ]
      exact Set.encard_image_le _ _
    have h4 := h2.trans h3
    simp only [ENat.card_eq_coe_fintype_card, Fintype.card_coe] at h4
    exact_mod_cast h4
  · have h := val_fld_1804 x (by rw [hgen]; exact hx)
    rwa [hrange] at h


theorem matrix_linear_prop_of_mvpoly_poly_lem_376 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (hT : PolynomialRingsNs54 G) (h_step_hyp_9386 : SubmoduleMatrixCardStruct2 G) (S : MatrixLinearNs708)
    {Ω₁ : Type} [Field Ω₁] [CharZero Ω₁] [Algebra S.k Ω₁] [Algebra S.E Ω₁]
    [IsScalarTower S.k S.E Ω₁] {ι κ : Type} [Fintype ι] (W : ι → Ω₁) (T' : Finset ι) (artinGaloisDef_1172 : ι → S.E)
    (m : ℕ) (hind : AlgebraicIndependent ℚ fun t : T' => W t) (hsize : ∀ i, AlgOfSize m (fun t : T' => W t) (W i))
    (hspec : PolynomialRingsNs808 S.E W artinGaloisDef_1172)
    (h_eq_hyp_1274 : ∀ h : MvPolynomial ι ℤ, Bounded2 (G^[50] m) h → aeval W h ≠ 0 → aeval artinGaloisDef_1172 h ≠ 0)
    (hcard : Fintype.card ι ≤ m) (hr : S.r + 1 ≤ m) (σ : S.E ≃ₐ[S.k] S.E) (s : Ω₁ ≃+* Ω₁) (a b : κ → ι)
    (hab : ∀ j, artinGaloisDef_1172 (b j) = σ (artinGaloisDef_1172 (a j))) (hs : ∀ j, s (W (a j)) = W (b j)) {N : Type} [Fintype N]
    [DecidableEq N] (A : Matrix N N ℚ) (hA : IsUnit A) (V : Submodule Ω₁ (N → Ω₁))
    (hV : ∀ v ∈ V, ∃ u ∈ V, (fun i => s (v i)) = (A.map (algebraMap ℚ Ω₁)).mulVec u) {q : ℕ}
    (e : Fin q → N → Ω₁) (h_step_hyp_18852 : Fin q → N) (h_mem_hyp_2844 : ∀ t, e t ∈ V)
    (h_step_hyp_48218 : ∀ t t', e t (h_step_hyp_18852 t') = if t = t' then 1 else 0) (h_mem_hyp_2074 : ∀ v ∈ V, v = ∑ t, v (h_step_hyp_18852 t) • e t)
    (hquot : ∀ t i, ∃ A B : MvPolynomial κ ℤ, Bounded2 (G^[20] m) A ∧ Bounded2 (G^[20] m) B ∧
      aeval (W ∘ a) B ≠ 0 ∧ aeval (W ∘ a) B * e t i = aeval (W ∘ a) A)
    (h_step_hyp_25454 : Fin (S.r + 1) → ι) (h_step_hyp_48092 : S.G.CoreArithmeticNs62 Ω₁) (h_step_hyp_62366 : h_step_hyp_48092.ConvexMeasureNs74 fun l => W (h_step_hyp_25454 l)) {o : Fin (S.r + 1)}
    (h_eq_hyp_66 : Fin (S.r + 1) → Ω₁) (Q₀ : S.G.CoreArithmeticNs62 Ω₁) (h_step_hyp_43780 : Q₀.ConvexMeasureNs74 h_eq_hyp_66) (h_step_hyp_28886 : S.ω.IsAbelianHeightsEqZeroPred8 o h_eq_hyp_66)
    (H : AddSubgroup (S.G.CoreArithmeticNs62 S.E)) (h_eq_hyp_8360 : S.abelianHeightsDef_224 (h_step_hyp_48092 - Q₀) = H) (T₀ : Finset (Fin (S.r + 1)))
    (h_lin_indep_hyp_28 : AlgebraicIndependent ℚ fun t : T₀ => W (h_step_hyp_25454 t)) {g : ℕ} (hgm : g ≤ m)
    (h_step_hyp_17850 : ∀ l, AlgOfSize g (fun t : T₀ => W (h_step_hyp_25454 t)) (h_eq_hyp_66 l))
    (h_step_hyp_22154 : ∀ l, IsAlgebraic (gen fun convexMeasureDef_126 : Fin q × N => e convexMeasureDef_126.1 convexMeasureDef_126.2) (h_eq_hyp_66 l)) (x : S.G.CoreArithmeticNs62 S.E)
    (hx : x.ConvexMeasureNs74 fun l => artinGaloisDef_1172 (h_step_hyp_25454 l)) :
    ∃ (abs_ne_zero_lem_62 : S.G.CoreArithmeticNs62 S.E) (M : ℕ), x - abs_ne_zero_lem_62 ∈ H ∧ M ≠ 0 ∧
      M ∣ (G (Fintype.card N)).factorial * (G^[30] m).factorial ∧ (S.arithmeticAction σ ^ M) abs_ne_zero_lem_62 = abs_ne_zero_lem_62 := by
  classical
  have : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  have : IsAlgClosed S.E := IsAlgClosure.isAlgClosed S.k
  have h_step_hyp_56674 : PolynomialRingsNs10.WittSubspaceNs60 G := hT.1.2.1
  set y : T' → Ω₁ := fun t => W t
  let h_eq_hyp_3282 := A
  choose A B h_log_hyp_526 h_step_hyp_18248 hB0 hAB using hquot
  set Z : Fin q × N → Ω₁ := fun convexMeasureDef_126 => e convexMeasureDef_126.1 convexMeasureDef_126.2
  have h_step_hyp_50014 : ∀ convexMeasureDef_126, AlgOfSize (G^[21] m) y (Z convexMeasureDef_126) := by
    intro convexMeasureDef_126
    have h := MatrixLinearNs708.artin_galois_prop_lem_2760 h_step_hyp_56674 hind (W ∘ a) (fun j => core_arithmetic_prop_lem_1010 (hG.core_arithmetic_le_lem_262 20 m) (hsize (a j)))
      (h_log_hyp_526 convexMeasureDef_126.1 convexMeasureDef_126.2) (h_step_hyp_18248 convexMeasureDef_126.1 convexMeasureDef_126.2) (hB0 convexMeasureDef_126.1 convexMeasureDef_126.2)
    have he : Z convexMeasureDef_126 = aeval (W ∘ a) (A convexMeasureDef_126.1 convexMeasureDef_126.2) / aeval (W ∘ a) (B convexMeasureDef_126.1 convexMeasureDef_126.2) :=
      eq_div_of_mul_eq (hB0 convexMeasureDef_126.1 convexMeasureDef_126.2) (by rw [mul_comm]; exact hAB convexMeasureDef_126.1 convexMeasureDef_126.2)
    rw [Function.iterate_succ_apply', he]
    exact h
  have h_card_le_hyp_270 : Fintype.card T' ≤ m := by
    rw [Fintype.card_coe]
    exact (Finset.card_le_univ T').trans hcard
  have h_card_le_hyp_28 : Fintype.card T₀ ≤ m := by
    rw [Fintype.card_coe]
    exact (Finset.card_le_univ T₀).trans (by rw [Fintype.card_fin]; exact hr)
  have h_step_hyp_14508 : ∀ l, AlgOfSize (G^[21] m) y (h_eq_hyp_66 l) := by
    intro l
    have h := polynomial_rings_prop_lem_1180 hG hT y hind (fun t : T₀ => W (h_step_hyp_25454 t)) h_lin_indep_hyp_28 (m := 2 * m) (by omega)
      (fun t => core_arithmetic_prop_lem_1010 (by omega) (hsize (h_step_hyp_25454 t))) (h_eq_hyp_66 l) (h_step_hyp_17850 l)
    refine core_arithmetic_prop_lem_1010 ?_ h
    have h2 : 2 * m ≤ G^[1] m := by
      have h1 : m + m ≤ G^[1] m := hG.log_le_lem_14 (i := 0) (b := m) le_rfl le_rfl
      omega
    exact (hG.core_arithmetic_le_lem_6198 4 h2).trans (hG.core_arithmetic_le_lem_2330 (by norm_num) le_rfl)
  obtain ⟨t, htcard, val_fld_1804⟩ := card_exists_lem_108 y Z fun convexMeasureDef_126 =>
    PolynomialRingsNs788.artin_galois_prop_lem_1890 (E := ℚ) hind (h_step_hyp_50014 convexMeasureDef_126)
  have h_step_hyp_8892 : Fintype.card t + Fintype.card T' + 1 ≤ G^[21] m := by
    have h1 : m + 1 ≤ G^[1] m := hG.core_arithmetic_le_lem_36 m
    have h2 : m + 1 + (m + 1) ≤ G^[2] m := hG.log_le_lem_14 h1 h1
    have h3 : G^[2] m ≤ G^[21] m := hG.core_arithmetic_le_lem_2330 (by norm_num) le_rfl
    rw [Fintype.card_coe]
    omega
  choose R hR1 h_deg_hyp_20 hRb h_mem_hyp_4250 h_step_hyp_27190 using fun l => mvpoly_poly_eq_zero_of_card_lem hT (κ := t) y hind (G^[21] m) h_step_hyp_8892
    (fun s : t => Z s) (fun s => h_step_hyp_50014 s) (h_eq_hyp_66 l) (h_step_hyp_14508 l) (val_fld_1804 (h_eq_hyp_66 l) (h_step_hyp_22154 l))
  have h_le_hyp_11880 : ∀ p : MvPolynomial κ ℤ, aeval (artinGaloisDef_1172 ∘ b) p = σ (aeval (artinGaloisDef_1172 ∘ a) p) := fun p => by
    rw [polynomial_rings_eq_of_mvpoly_poly_lem_142 σ]
    exact congrArg (fun v => aeval v p) (funext hab)
  have hWs : ∀ p : MvPolynomial κ ℤ, aeval (W ∘ b) p = s (aeval (W ∘ a) p) := fun p => by
    rw [polynomial_rings_eq_of_mvpoly_poly_lem_142 s]
    exact congrArg (fun v => aeval v p) (funext fun j => (hs j).symm)
  have h_step_hyp_42998 : ∀ t i, aeval (artinGaloisDef_1172 ∘ a) (B t i) ≠ 0 := fun t i => by
    rw [← aeval_rename]
    exact h_eq_hyp_1274 _ (((h_step_hyp_18248 t i).rename a).mono (hG.core_arithmetic_le_lem_2330 (by norm_num) le_rfl))
      (by rw [aeval_rename]; exact hB0 t i)
  let a' : (Fin q × N) ⊕ (Fin q × N) → MvPolynomial ι ℤ :=
    Sum.elim (fun convexMeasureDef_126 => rename a (A convexMeasureDef_126.1 convexMeasureDef_126.2)) fun convexMeasureDef_126 => rename b (A convexMeasureDef_126.1 convexMeasureDef_126.2)
  let b' : (Fin q × N) ⊕ (Fin q × N) → MvPolynomial ι ℤ :=
    Sum.elim (fun convexMeasureDef_126 => rename a (B convexMeasureDef_126.1 convexMeasureDef_126.2)) fun convexMeasureDef_126 => rename b (B convexMeasureDef_126.1 convexMeasureDef_126.2)
  let w : (Fin q × N) ⊕ (Fin q × N) → Ω₁ := Sum.elim Z fun convexMeasureDef_126 => s (Z convexMeasureDef_126)
  have hb : ∀ j, aeval artinGaloisDef_1172 (b' j) ≠ 0 := by
    rintro (convexMeasureDef_126 | convexMeasureDef_126)
    · change aeval artinGaloisDef_1172 (rename a _) ≠ 0
      rw [aeval_rename]
      exact h_step_hyp_42998 _ _
    · change aeval artinGaloisDef_1172 (rename b _) ≠ 0
      rw [aeval_rename, h_le_hyp_11880]
      exact (map_ne_zero σ).2 (h_step_hyp_42998 _ _)
  have hw : ∀ j, aeval W (b' j) * w j = aeval W (a' j) := by
    rintro (convexMeasureDef_126 | convexMeasureDef_126)
    · change aeval W (rename a _) * e convexMeasureDef_126.1 convexMeasureDef_126.2 = aeval W (rename a _)
      rw [aeval_rename, aeval_rename]
      exact hAB _ _
    · change aeval W (rename b _) * s (e convexMeasureDef_126.1 convexMeasureDef_126.2) = aeval W (rename b _)
      rw [aeval_rename, aeval_rename, hWs, hWs, ← map_mul, hAB]
  let f : t → (Fin q × N) ⊕ (Fin q × N) := fun s => Sum.inl (s : Fin q × N)
  have hf : Function.Injective f := fun s s' h => Subtype.ext (Sum.inl_injective h)
  let R' : Fin (S.r + 1) → Polynomial (MvPolynomial ((Fin q × N) ⊕ (Fin q × N)) ℤ) :=
    fun l => (R l).map (rename f).toRingHom
  have h_step_hyp_6728 : ∀ l, (R' l).leadingCoeff = rename f (R l).leadingCoeff := fun l =>
    Polynomial.leadingCoeff_map_of_injective (rename_injective f hf) _
  have hMb : G (G^[20] m + G (G^[21] m) + Fintype.card t) ≤ G^[50] m := by
    have h_step_hyp_51572 : G (G^[21] m) = G^[22] m := (Function.iterate_succ_apply' G 21 m).symm
    have h_le_hyp_11598 : G^[20] m ≤ G^[22] m := hG.core_arithmetic_le_lem_2330 (by norm_num) le_rfl
    have hc : Fintype.card t ≤ G^[23] m := by
      rw [Fintype.card_coe]
      exact htcard.trans (h_card_le_hyp_270.trans (hG.core_arithmetic_le_lem_262 23 m))
    have h1 : G^[20] m + G (G^[21] m) ≤ G^[23] m := by
      rw [h_step_hyp_51572]
      exact hG.log_le_lem_14 h_le_hyp_11598 le_rfl
    have h2 : G^[20] m + G (G^[21] m) + Fintype.card t ≤ G^[24] m := hG.log_le_lem_14 h1 hc
    exact (hG.abelian_heights_le_lem_2 h2).trans (hG.core_arithmetic_le_lem_2330 (by norm_num) le_rfl)
  have h_ne_zero_hyp_1492 : ∀ l, aeval (fun s : t => aeval artinGaloisDef_1172 (rename a (A (s : Fin q × N).1 (s : Fin q × N).2)) /
      aeval artinGaloisDef_1172 (rename a (B (s : Fin q × N).1 (s : Fin q × N).2))) (R l).leadingCoeff ≠ 0 := fun l =>
    PolynomialRingsNs1982.polynomial_rings_prop_of_mvpoly_poly_lem_796 hG hMb W artinGaloisDef_1172 h_eq_hyp_1274 _ _
      (fun s => ⟨(h_log_hyp_526 _ _).rename a, (h_step_hyp_18248 _ _).rename a⟩) (fun s : t => Z s)
      (fun s => by rw [aeval_rename]; exact hB0 _ _)
      (fun s => by rw [aeval_rename, aeval_rename]; exact hAB _ _) _ (hRb l _) (h_step_hyp_27190 l)
  have hlead : ∀ l, aeval (fun j => aeval artinGaloisDef_1172 (a' j) / aeval artinGaloisDef_1172 (b' j)) (R' l).leadingCoeff ≠ 0 := fun l => by
    rw [h_step_hyp_6728, aeval_rename]
    exact h_ne_zero_hyp_1492 l
  have hR' : ∀ l, (R' l).eval₂ (aeval w).toRingHom (h_eq_hyp_66 l) = 0 := fun l => by
    rw [matrix_linear_eq_of_mvpoly_poly_lem_188]
    exact h_mem_hyp_4250 l
  obtain ⟨A', φ, h_step_hyp_45492, h_step_hyp_3576, h_step_hyp_22602, h_mem_hyp_2224, hφw, h_mem_hyp_384⟩ :=
    PolynomialRingsNs1982.coeff_eq_of_witt_lem_94 (E := S.E) W artinGaloisDef_1172 hspec a' b' w hb hw h_eq_hyp_66 R' hR' hlead
  have h_step_hyp_56746 : ∀ z : S.E, ∃ j : ℕ, j ≠ 0 ∧ (σ.toRingEquiv ^ j) z = z := fun z => by
    obtain ⟨j, hj, h_step_hyp_16642⟩ := TensorLiouvilleNs90.artin_galois_ne_zero_lem_62 σ z
    exact ⟨j, hj, by rw [TensorLiouvilleNs90.abs_iff_lem_130]; exact h_step_hyp_16642⟩
  have zmodDef_48 : ∀ convexMeasureDef_126, φ ⟨Z convexMeasureDef_126, h_step_hyp_3576 (Sum.inl convexMeasureDef_126)⟩ =
      aeval (artinGaloisDef_1172 ∘ a) (A convexMeasureDef_126.1 convexMeasureDef_126.2) / aeval (artinGaloisDef_1172 ∘ a) (B convexMeasureDef_126.1 convexMeasureDef_126.2) := fun convexMeasureDef_126 => by
    rw [← aeval_rename, ← aeval_rename]
    exact hφw (Sum.inl convexMeasureDef_126)
  have h_step_hyp_12892 : ∀ convexMeasureDef_126, φ ⟨s (Z convexMeasureDef_126), h_step_hyp_3576 (Sum.inr convexMeasureDef_126)⟩ = σ (φ ⟨Z convexMeasureDef_126, h_step_hyp_3576 (Sum.inl convexMeasureDef_126)⟩) := fun convexMeasureDef_126 => by
    rw [zmodDef_48, map_div₀, ← h_le_hyp_11880, ← h_le_hyp_11880, ← aeval_rename, ← aeval_rename]
    exact hφw (Sum.inr convexMeasureDef_126)
  have hfix : ∀ convexMeasureDef_126, (σ.toRingEquiv ^ (G (Fintype.card N)).factorial) (φ ⟨Z convexMeasureDef_126, h_step_hyp_3576 (Sum.inl convexMeasureDef_126)⟩) =
      φ ⟨Z convexMeasureDef_126, h_step_hyp_3576 (Sum.inl convexMeasureDef_126)⟩ := fun convexMeasureDef_126 => by
    exact matrix_linear_prop_of_submodule_matrix_lem_24 h_step_hyp_9386 σ.toRingEquiv h_step_hyp_56746 s h_eq_hyp_3282 hA V hV (A'.restrictScalars ℚ) (φ.restrictScalars ℚ) e h_step_hyp_18852
      h_mem_hyp_2844 h_step_hyp_48218 h_mem_hyp_2074 (fun t i => h_step_hyp_3576 (Sum.inl (t, i))) (fun t i => h_step_hyp_3576 (Sum.inr (t, i))) (fun t i => h_step_hyp_12892 (t, i))
      convexMeasureDef_126.1 convexMeasureDef_126.2
  set J := (G (Fintype.card N)).factorial
  set F := (G^[30] m).factorial with hF
  let c : t → S.E := fun s => φ ⟨Z s, h_step_hyp_3576 (Sum.inl s)⟩
  have h_step_hyp_46370 : ∀ l, (σ.toRingEquiv ^ (J * F)) (φ ⟨h_eq_hyp_66 l, h_step_hyp_22602 l⟩) = φ ⟨h_eq_hyp_66 l, h_step_hyp_22602 l⟩ := by
    intro l
    set PolynomialRingsNs756 := (R l).map (aeval c).toRingHom with h_step_hyp_27298
    have hlc : (aeval c) (R l).leadingCoeff ≠ 0 := by
      have hc : c = fun s : t => aeval artinGaloisDef_1172 (rename a (A (s : Fin q × N).1 (s : Fin q × N).2)) /
          aeval artinGaloisDef_1172 (rename a (B (s : Fin q × N).1 (s : Fin q × N).2)) := funext fun s => hφw (Sum.inl s)
      rw [hc]
      exact h_ne_zero_hyp_1492 l
    have h_ne_zero_hyp_1278 : PolynomialRingsNs756 ≠ 0 := fun h => hlc (by
      have h' : PolynomialRingsNs756.coeff (R l).natDegree = (aeval c) (R l).leadingCoeff := Polynomial.coeff_map _ _
      rw [← h', h, Polynomial.coeff_zero])
    have witt_subspace_prop_of_mvpoly_poly_lem_138 : PolynomialRingsNs756.IsRoot (φ ⟨h_eq_hyp_66 l, h_step_hyp_22602 l⟩) := by
      have h := h_mem_hyp_384 l
      rw [matrix_linear_eq_of_mvpoly_poly_lem_188] at h
      rw [Polynomial.IsRoot, h_step_hyp_27298, Polynomial.eval_map]
      exact h
    have h_step_hyp_40776 : ∀ k, (σ.toRingEquiv ^ J) (PolynomialRingsNs756.coeff k) = PolynomialRingsNs756.coeff k := fun k => by
      rw [h_step_hyp_27298, Polynomial.coeff_map]
      change (σ.toRingEquiv ^ J) (aeval c _) = aeval c _
      rw [polynomial_rings_eq_of_mvpoly_poly_lem_142]
      exact congrArg (fun v => aeval v ((R l).coeff k)) (funext fun s => hfix s)
    have h := nat_deg_eq_of_poly_coeff_lem (σ.toRingEquiv ^ J) PolynomialRingsNs756 h_ne_zero_hyp_1278 h_step_hyp_40776 witt_subspace_prop_of_mvpoly_poly_lem_138
    have hd : PolynomialRingsNs756.natDegree ≤ G^[30] m := by
      refine Polynomial.natDegree_map_le.trans ((h_deg_hyp_20 l).trans ?_)
      exact (hG.abelian_heights_le_lem_2 (le_refl (G^[21] m))).trans (hG.core_arithmetic_le_lem_2330 (by norm_num) le_rfl)
    obtain ⟨c', hc'⟩ := Nat.factorial_dvd_factorial hd
    rw [pow_mul, hF, hc', pow_mul]
    exact matrix_linear_eq_lem_11232 _ h c'
  let ξ : Fin (S.r + 1) → S.E := fun l => φ ⟨h_eq_hyp_66 l, h_step_hyp_22602 l⟩
  have hξ : S.ω.IsAbelianHeightsEqZeroPred8 o ξ := polynomial_rings_prop_lem_318 S h_step_hyp_28886 (artin_galois_eq_lem_8794 A' φ h_eq_hyp_66 h_step_hyp_22602)
  obtain ⟨abs_ne_zero_lem_62, h_step_hyp_26710⟩ : ∃ P : S.G.CoreArithmeticNs62 S.E, P.ConvexMeasureNs74 ξ := PolynomialRingsNs1216.CoreArithmeticNs62.polynomial_rings_prop_lem_754 (ω := S.ω) S.homogeneous hξ.2.2
    ⟨o, hξ.1, by rw [hξ.2.1]; exact one_ne_zero⟩
  have hact : (S.arithmeticAction σ ^ (J * F)) abs_ne_zero_lem_62 = abs_ne_zero_lem_62 := by
    rw [bij_abs_eq_lem]
    have h := artin_galois_eq_lem_6828 S (σ ^ (J * F)) h_step_hyp_26710
    have h_eq_hyp_7686 : (fun l => (σ ^ (J * F)) (ξ l)) = ξ := funext fun l => by
      have h' := h_step_hyp_46370 l
      rw [TensorLiouvilleNs90.abs_iff_lem_130] at h'
      rw [AlgEquiv.coe_pow]
      exact h'
    rw [h_eq_hyp_7686] at h
    exact PolynomialRingsNs1216.CoreArithmeticNs62.ConvexMeasureNs74.ext h h_step_hyp_26710
  obtain ⟨CoreArithmeticNs2996, h_le_hyp_9586, -⟩ := MatrixLinearNs708.convex_measure_eq_of_measurable_lem_46 S (K := Ω₁) (L := S.E) A'.val Subtype.val_injective φ
  have h1 : (h_step_hyp_48092, x) ∈ CoreArithmeticNs2996 := by
    refine (h_le_hyp_9586 _ _).2 ⟨fun l => ⟨W (h_step_hyp_25454 l), h_step_hyp_45492 (h_step_hyp_25454 l)⟩, h_step_hyp_62366, ?_⟩
    have hXs : (fun l => φ ⟨W (h_step_hyp_25454 l), h_step_hyp_45492 (h_step_hyp_25454 l)⟩) = fun l => artinGaloisDef_1172 (h_step_hyp_25454 l) := funext fun l => h_mem_hyp_2224 _
    rw [hXs]
    exact hx
  have h2 : (Q₀, abs_ne_zero_lem_62) ∈ CoreArithmeticNs2996 := (h_le_hyp_9586 _ _).2 ⟨fun l => ⟨h_eq_hyp_66 l, h_step_hyp_22602 l⟩, h_step_hyp_43780, h_step_hyp_26710⟩
  have h3 : (h_step_hyp_48092 - Q₀, x - abs_ne_zero_lem_62) ∈ CoreArithmeticNs2996 := CoreArithmeticNs2996.sub_mem h1 h2
  obtain ⟨z, matrix_linear_eq_lem_13028, hz2⟩ := (h_le_hyp_9586 _ _).1 h3
  have mvpoly_poly_submodule_exists_lem_6 := PolynomialRingsNs1216.CoreArithmeticNs62.artin_galois_prop_of_inj_lem_4 (E := S.E) A'.val Subtype.val_injective φ z matrix_linear_eq_lem_13028 hz2
  have hmem : x - abs_ne_zero_lem_62 ∈ H := by
    rw [← SetLike.mem_coe, ← h_eq_hyp_8360]
    exact mvpoly_poly_submodule_exists_lem_6
  exact ⟨abs_ne_zero_lem_62, J * F, hmem, Nat.mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _), dvd_rfl, hact⟩


end Corollaries.LogCotangent.MatrixLinearNs1844
