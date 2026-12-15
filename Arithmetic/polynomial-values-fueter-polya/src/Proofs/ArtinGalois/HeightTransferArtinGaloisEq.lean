module
public import Proofs.WittSubspace.WittSubspaceSizeNsSizeArtinGalois3028
public import Proofs.CoreArithmetic.EffectiveFormWittSubspaceLe
public import Proofs.ArtinGalois.ArtinGaloisFieldNsFieldMatrixLinear1460

@[expose] public section

noncomputable section
namespace Arithmetic2.V.MatrixLinearNs768.HeightTransfer
open AbcStatement Arithmetic2.V.EffectiveForm Arithmetic2.V.CoreArithmeticNs144 Arithmetic2.V.CoreArithmeticNs144.CoreArithmeticNs148 Arithmetic2.V.MatrixLinearNs1664 MatrixLinearNs2526 WittSubspaceSizeNs.Frames2
open Arithmetic2.V.MatrixLinearNs1664.ArtinGaloisNs1686.Local2 (primeDef_14 prime_le_lem_14 prime_ne_zero_lem_26)
open Arithmetic2.V.MatrixLinearNs1664.ArtinGaloisNs1686.ArtinGaloisFieldNs (sum_eq_lem_1534 artin_galois_prop_lem_1794)

theorem artin_galois_eq_lem_6864 : IsPolynomialRingsEqPred1544 := by
  intro dual ext lift matrix_linear_mem_of_val_lem_10 G G' hL hS hC hE hV X g b J ξ D t hR h_mem_hyp_1090 h_supp_mem_hyp_54 hξ ht ht' w
  classical
  obtain ⟨hAdd, h_step_hyp_56674, -, -, -, -, -, h_step_hyp_12012, -⟩ := hS
  have hG : CoreArithmeticNs3170 G := hL.1
  obtain ⟨log_height_finrank_log_le_lem_8, -, -, hgen⟩ := hR
  let E₀ : ArtinGaloisNs758 := { K := X.K, τ := Fin X.m ⊕ Fin X.s, y := X.y, indep := log_height_finrank_log_le_lem_8.indep }
  have hcard := log_height_finrank_log_le_lem_8.card_le
  have hyg : Fintype.card (Fin X.m ⊕ Fin X.s) ≤ g := by omega
  have hsg : X.s ≤ g := by omega
  have h_mem_hyp_2296 : IsTranscendenceBasis X.κ ξ :=
    (artin_galois_prop_lem_1794 X.κ h_mem_hyp_1090).isTranscendenceBasis_of_trdeg_le_of_finite
      (by rw [← X.basis.cardinalMk_eq_trdeg])
  have hbs : b ≤ X.s := by
    have h := ht.cardinalMk_le_trdeg
    rw [← X.basis.cardinalMk_eq_trdeg] at h
    simpa using h
  have core_arithmetic_le_of_exp_norm_lem : ∀ k, G (G^[k] g) = G^[k + 1] g := fun k => (Function.iterate_succ_apply' G k g).symm
  have h_step_hyp_24042 : ∀ {k k' : ℕ}, k ≤ k' → G^[k] g ≤ G^[k'] g := fun h => hG.core_arithmetic_le_lem_2330 h le_rfl
  have hmono : ∀ {k k' : ℕ} {x : X.K}, k ≤ k' → AlgOfSize (G^[k] g) X.y x → AlgOfSize (G^[k'] g) X.y x :=
    fun h hx => artin_galois_prop_lem_3028 (h_step_hyp_24042 h) hx
  have h_step_hyp_17798 : ∀ {k : ℕ} {x : X.K}, k ≤ 99 → AlgOfSize (G^[k] g) X.y x → x ∈ X.z.A :=
    fun hk hx => hgen _ (artin_galois_prop_lem_3028 (hL.le le_rfl hk) hx)
  have witt_subspace_eq_zero_lem_174 : ∀ {k : ℕ}, 1 ≤ k → AlgOfSize (G^[k] g) X.y 0 := fun hk =>
    matrix_linear_le_lem_1434 ((show 1 ≤ G^[1] g from (hG.witt_subspace_le_lem_236 g).trans' (by omega)).trans (h_step_hyp_24042 hk))
  have hinv : ∀ {k : ℕ} {x : X.K}, AlgOfSize (G^[k] g) X.y x → AlgOfSize (G^[k + 1] g) X.y x⁻¹ := by
    intro k x hx
    have h := (hAdd E₀ _ x x hx hx).2.2.2.1
    rwa [core_arithmetic_le_of_exp_norm_lem] at h
  have hmul : ∀ {k : ℕ} {x x' : X.K}, AlgOfSize (G^[k] g) X.y x → AlgOfSize (G^[k] g) X.y x' →
      AlgOfSize (G^[k + 1] g) X.y (x * x') := by
    intro k x x' hx hx'
    have h := (hAdd E₀ _ x x' hx hx').2.1
    rwa [core_arithmetic_le_of_exp_norm_lem] at h
  have log_height_le_lem_26 : ∀ {k : ℕ} {x x' : X.K}, AlgOfSize (G^[k] g) X.y x → AlgOfSize (G^[k] g) X.y x' →
      AlgOfSize (G^[k + 2] g) X.y (x / x') := by
    intro k x x' hx hx'
    rw [div_eq_mul_inv]
    exact hmul (hmono (Nat.le_succ k) hx) (hinv hx')
  have h_step_hyp_13630 : ∀ j i, AlgOfSize (G^[1] g) X.y (D j (X.y i)) := by
    intro j i
    cases i with
    | inl k =>
      have hc : X.c (X.j k) ∈ X.κ := by
        rw [log_height_finrank_log_le_lem_8.base]
        exact IntermediateField.subset_adjoin _ _ ⟨_, rfl⟩
      change AlgOfSize _ _ (D j (X.c (X.j k)))
      rw [h_mem_hyp_1090.1 j _ hc]
      exact witt_subspace_eq_zero_lem_174 le_rfl
    | inr i => exact hmono (Nat.zero_le 1) (h_supp_mem_hyp_54.2.2 j i)
  have h_coeff_ne_zero_hyp_14 : ∀ {k : ℕ} {x : X.K} (j : Fin X.s), 1 ≤ k → AlgOfSize (G^[k] g) X.y x →
      AlgOfSize (G^[k + 1] g) X.y (D j x) := by
    intro k x j hk hx
    have h := h_step_hyp_12012 E₀ (G^[k] g) (D j) x ⟨hyg.trans (hG.core_arithmetic_le_lem_262 k g), hyg.trans (hG.core_arithmetic_le_lem_262 k g),
      fun i => hmono hk (h_step_hyp_13630 j i)⟩ hx
    rwa [core_arithmetic_le_of_exp_norm_lem] at h
  have h_step_hyp_5298 : ∀ (u : Fin b → X.K) (B : Fin b → Fin X.s), (∀ k, AlgOfSize (G^[1] g) X.y (u k)) →
      AlgOfSize (G^[5] g) X.y (abelianHeightsDef_608 (D ∘ B) u) := by
    intro u B hu
    have h_step_hyp_1538 : ∀ a i, AlgOfSize (G^[4] g) X.y ((D ∘ B) a (u i) / u i) := fun a i =>
      log_height_le_lem_26 (h_coeff_ne_zero_hyp_14 (B a) le_rfl (hu i)) (hmono (by norm_num) (hu i))
    have h := (h_step_hyp_56674 E₀ (G^[4] g) (Fin b)).2 (Matrix.of fun a i => (D ∘ B) a (u i) / u i)
      (by rw [Fintype.card_fin]; exact hbs.trans (hsg.trans (hG.core_arithmetic_le_lem_262 4 g))) fun a i => h_step_hyp_1538 a i
    rwa [core_arithmetic_le_of_exp_norm_lem] at h
  obtain ⟨h_le_hyp_2076, h_step_hyp_39692⟩ := hC E₀ (G^[1] g) (hyg.trans (hG.core_arithmetic_le_lem_262 1 g))
  have h_finite_hyp_166 : {f : X.K | f ∈ artinGaloisDef_1028 X.κ t ∧ f ≠ 0 ∧ AlgOfSize (G^[1] g) X.y f}.Finite :=
    h_le_hyp_2076.subset fun f hf => hf.2.2
  let h_step_hyp_35514 : Finset X.K := h_finite_hyp_166.toFinset
  have h_iff_hyp_72 : ∀ f, f ∈ h_step_hyp_35514 ↔ f ∈ artinGaloisDef_1028 X.κ t ∧ f ≠ 0 ∧ AlgOfSize (G^[1] g) X.y f := fun f =>
    h_finite_hyp_166.mem_toFinset
  have h_card_le_hyp_282 : Fintype.card h_step_hyp_35514 ≤ G^[2] g := by
    rw [Fintype.card_coe, ← Set.ncard_eq_toFinset_card _ h_finite_hyp_166, ← core_arithmetic_le_of_exp_norm_lem]
    exact (Set.ncard_le_ncard (fun f hf => hf.2.2) h_le_hyp_2076).trans h_step_hyp_39692
  have matrix_linear_exists_lem_1318 : ∀ k, t k ≠ 0 := ht.ne_zero
  obtain ⟨B₀, hB₀⟩ : ∃ B₀ : Fin b → Fin X.s, abelianHeightsDef_608 (D ∘ B₀) t ≠ 0 := by
    obtain ⟨ComplexAnalyticNs18, h_step_hyp_57570, hBs⟩ :=
      exists_isTranscendenceBasis_superset (R := X.κ) (s := Set.range t) ht.to_subtype_range
    obtain ⟨h_step_hyp_12312, h_step_hyp_54178⟩ := dual X.K X.κ ComplexAnalyticNs18 Subtype.val hBs
    have h_step_hyp_24056 : ∀ k l, h_step_hyp_12312 ⟨t k, h_step_hyp_57570 ⟨k, rfl⟩⟩ (t l) = if k = l then 1 else 0 := by
      intro k l
      have h := h_step_hyp_54178.2 ⟨t k, h_step_hyp_57570 ⟨k, rfl⟩⟩ ⟨t l, h_step_hyp_57570 ⟨l, rfl⟩⟩
      by_cases artin_galois_exists_lem_838 : k = l
      · subst artin_galois_exists_lem_838
        simpa using h
      · have coeff_ne_zero_of_val_lem : (⟨t k, h_step_hyp_57570 ⟨k, rfl⟩⟩ : ComplexAnalyticNs18) ≠ ⟨t l, h_step_hyp_57570 ⟨l, rfl⟩⟩ :=
          fun e => artin_galois_exists_lem_838 (ht.injective (congrArg Subtype.val e))
        simpa [artin_galois_exists_lem_838, coeff_ne_zero_of_val_lem] using h
    have h := sum_prod_eq_of_matrix_det_lem X.κ ext h_mem_hyp_2296 h_mem_hyp_1090 (L := X.K) (fun k => h_step_hyp_12312 ⟨t k, h_step_hyp_57570 ⟨k, rfl⟩⟩)
      (fun k => h_step_hyp_54178.1 _) t
    have hdiag : (Matrix.of fun a i => h_step_hyp_12312 ⟨t a, h_step_hyp_57570 ⟨a, rfl⟩⟩ (t i) / algebraMap X.K X.K (t i)) =
        Matrix.diagonal fun i => (t i)⁻¹ := by
      ext a i
      rw [Matrix.of_apply, h_step_hyp_24056, Matrix.diagonal_apply, Algebra.algebraMap_self, RingHom.id_apply]
      split_ifs with hai <;> simp [hai]
    rw [hdiag, Matrix.det_diagonal] at h
    obtain ⟨B, -, hB⟩ := Finset.exists_ne_zero_of_sum_ne_zero
      (h ▸ Finset.prod_ne_zero_iff.2 fun i _ => inv_ne_zero (matrix_linear_exists_lem_1318 i))
    exact ⟨B, fun h0 => hB (by rw [h0, map_zero, mul_zero])⟩
  have h_mem_hyp_462 : ∀ k, t k ∈ h_step_hyp_35514 := fun k => (h_iff_hyp_72 _).2 ⟨(le_sup_right : _ ≤ artinGaloisDef_1028 X.κ t)
    (IntermediateField.subset_adjoin ℚ _ ⟨k, rfl⟩), matrix_linear_exists_lem_1318 k, hmono (Nat.zero_le 1) (ht' k)⟩
  have h_step_hyp_13952 : ∀ u : Fin b → X.K, (∀ k, u k ∈ h_step_hyp_35514) →
      abelianHeightsDef_608 (D ∘ B₀) u ∈ X.z.A ∧ (abelianHeightsDef_608 (D ∘ B₀) u)⁻¹ ∈ X.z.A := fun u hu =>
    have h := h_step_hyp_5298 u B₀ fun k => ((h_iff_hyp_72 _).1 (hu k)).2.2
    ⟨h_step_hyp_17798 (by norm_num) h, h_step_hyp_17798 (by norm_num) (hinv h)⟩
  let artinGaloisDef_1574 : (Fin b → h_step_hyp_35514) → ℚ := fun σ => X.z.val (abelianHeightsDef_608 (D ∘ B₀) fun k => (σ k : X.K))
  have hj : artinGaloisDef_1574 ≠ 0 := by
    intro h
    exact polynomial_rings_ne_zero_lem_4 X.z (h_step_hyp_13952 t h_mem_hyp_462).1 (h_step_hyp_13952 t h_mem_hyp_462).2 hB₀ (congrFun h fun k => ⟨t k, h_mem_hyp_462 k⟩)
  obtain ⟨σ, h_le_hyp_11494, hσ⟩ := matrix_linear_mem_of_val_lem_10 ℚ h_step_hyp_35514 (primeDef_14 w) b (fun f => X.z.val (f : X.K)) artinGaloisDef_1574 hj
  let h_step_hyp_50132 : Fin b → X.K := fun k => (σ k : X.K)
  have h_mem_hyp_3484 : ∀ k, h_step_hyp_50132 k ∈ h_step_hyp_35514 := fun k => (σ k).2
  have h_le_hyp_8702 : ∀ k, h_step_hyp_50132 k ≠ 0 := fun k => ((h_iff_hyp_72 _).1 (h_mem_hyp_3484 k)).2.1
  have h_det_eq_hyp_6 : ∀ a (f : h_step_hyp_35514), (fun k => (Function.update σ a f k : X.K)) = Function.update h_step_hyp_50132 a (f : X.K) := by
    intro a f
    funext k
    by_cases hk : k = a
    · subst hk
      simp [h_step_hyp_50132]
    · simp [h_step_hyp_50132, Function.update_of_ne hk]
  have h_step_hyp_60584 : ∀ a (f : h_step_hyp_35514) k, Function.update h_step_hyp_50132 a (f : X.K) k ∈ h_step_hyp_35514 := by
    intro a f k
    rw [← h_det_eq_hyp_6]
    exact (Function.update σ a f k).2
  have h_step_hyp_9300 : abelianHeightsDef_608 (D ∘ B₀) h_step_hyp_50132 ≠ 0 := fun h => h_le_hyp_11494 (by
    change X.z.val (abelianHeightsDef_608 (D ∘ B₀) h_step_hyp_50132) = 0
    rw [h, artin_galois_eq_zero_lem_6])
  let r : Fin b → h_step_hyp_35514 → X.K := fun a f => abelianHeightsDef_608 (D ∘ B₀) (Function.update h_step_hyp_50132 a (f : X.K)) / abelianHeightsDef_608 (D ∘ B₀) h_step_hyp_50132
  have h_step_hyp_58900 : ∀ a f, AlgOfSize (G^[7] g) X.y (r a f) := fun a f =>
    log_height_le_lem_26 (h_step_hyp_5298 _ B₀ fun k => ((h_iff_hyp_72 _).1 (h_step_hyp_60584 a f k)).2.2) (h_step_hyp_5298 h_step_hyp_50132 B₀ fun k => ((h_iff_hyp_72 _).1 (h_mem_hyp_3484 k)).2.2)
  have h_step_hyp_51020 : ∀ a f, primeDef_14 w (X.z.val (r a f)) =
      primeDef_14 w (artinGaloisDef_1574 (Function.update σ a f)) / primeDef_14 w (artinGaloisDef_1574 σ) := by
    intro a f
    rw [polynomial_rings_mem_lem_6 X.z (h_step_hyp_13952 _ (h_step_hyp_60584 a f)).1 (h_step_hyp_13952 h_step_hyp_50132 h_mem_hyp_3484).1 (h_step_hyp_13952 h_step_hyp_50132 h_mem_hyp_3484).2, map_div₀]
    simp only [artinGaloisDef_1574, h_det_eq_hyp_6]
    rfl
  have h_lt_hyp_1454 : 0 < primeDef_14 w (artinGaloisDef_1574 σ) := (primeDef_14 w).pos h_le_hyp_11494
  have h_card_le_hyp_374 : ∀ a f, primeDef_14 w (X.z.val (r a f)) ≤ 1 := fun a f => by
    rw [h_step_hyp_51020, div_le_one h_lt_hyp_1454]
    exact (hσ a f).1
  have h_step_hyp_37146 : ∀ a (f : h_step_hyp_35514), primeDef_14 w (X.z.val (f : X.K)) = 1 → primeDef_14 w (X.z.val (h_step_hyp_50132 a)) ≠ 1 →
      primeDef_14 w (X.z.val (r a f)) < 1 := fun a f h1 h2 => by
    rw [h_step_hyp_51020, div_lt_one h_lt_hyp_1454]
    exact (hσ a f).2 h1 h2
  let MatrixLinearNs298 : Matrix (Fin b) (Fin b) X.K := Matrix.of fun c i => D (B₀ c) (h_step_hyp_50132 i) / h_step_hyp_50132 i
  let IsSchemesCurvesEqPred226 : Fin b → Derivation ℚ X.K X.K := fun a => ∑ c, MatrixLinearNs298⁻¹ a c • D (B₀ c)
  have h_ne_zero_hyp_1494 : ∀ a y, IsSchemesCurvesEqPred226 a y / y = abelianHeightsDef_608 (D ∘ B₀) (Function.update h_step_hyp_50132 a y) / abelianHeightsDef_608 (D ∘ B₀) h_step_hyp_50132 := by
    intro a y
    have h1 : IsSchemesCurvesEqPred226 a y / y = Matrix.mulVec MatrixLinearNs298⁻¹ (fun c => D (B₀ c) y / y) a := by
      simp only [IsSchemesCurvesEqPred226, sum_eq_lem_1534, Finset.sum_div, Matrix.mulVec, dotProduct, mul_div_assoc]
    rw [h1, Matrix.inv_def, Matrix.smul_mulVec, ← Matrix.cramer_eq_adjugate_mulVec, Pi.smul_apply,
      smul_eq_mul, Matrix.cramer_apply, Ring.inverse_eq_inv', inv_mul_eq_div]
    simp only [abelianHeightsDef_608]
    congr 2
    ext c i
    by_cases hi : i = a
    · subst hi
      simp [MatrixLinearNs298]
    · simp [hi, MatrixLinearNs298]
  have h_mem_hyp_164 : ∀ a, ∀ x ∈ X.κ, IsSchemesCurvesEqPred226 a x = 0 := by
    intro a x hx
    simp only [IsSchemesCurvesEqPred226, sum_eq_lem_1534]
    exact Finset.sum_eq_zero fun c _ => by rw [h_mem_hyp_1090.1 _ x hx, mul_zero]
  have h_step_hyp_12746 : ∀ a i, IsSchemesCurvesEqPred226 a (h_step_hyp_50132 i) = if a = i then h_step_hyp_50132 i else 0 := by
    intro a i
    have h := h_ne_zero_hyp_1494 a (h_step_hyp_50132 i)
    by_cases hai : a = i
    · subst hai
      rw [Function.update_eq_self, div_self h_step_hyp_9300] at h
      rw [ite_eq_left rfl]
      exact (div_eq_one_iff_eq (h_le_hyp_8702 a)).1 h
    · have hz : abelianHeightsDef_608 (D ∘ B₀) (Function.update h_step_hyp_50132 a (h_step_hyp_50132 i)) = 0 := by
        simp only [abelianHeightsDef_608]
        exact Matrix.det_zero_of_column_eq hai fun k => by simp [Function.update_apply]
      rw [hz, zero_div, div_eq_zero_iff] at h
      rw [ite_eq_right hai]
      exact h.resolve_right (h_le_hyp_8702 i)
  choose AbelianHeightsNs490 h_eq_hyp_8532 using fun a => lift X.K (IsSchemesCurvesEqPred226 a)
  let M := AlgebraicClosure X.K
  let c' : X.γ ⊕ Fin b → M := fun o => algebraMap X.K M (Sum.elim X.c t o)
  have h_step_hyp_41428 : gen c' = (artinGaloisDef_1028 X.κ t).map (IsScalarTower.toAlgHom ℚ X.K M) := by
    rw [artinGaloisDef_1028, log_height_finrank_log_le_lem_8.base, ← IntermediateField.adjoin_union, ← Set.Sum.elim_range,
      IntermediateField.adjoin_map, ← Set.range_comp]
    rfl
  have h_mem_hyp_3782 : ∀ y ∈ artinGaloisDef_1028 X.κ t, algebraMap X.K M y ∈ gen c' := fun y hy => by
    rw [h_step_hyp_41428]
    exact (IntermediateField.mem_map _).2 ⟨y, hy, rfl⟩
  have h_exists_hyp_294 : ∀ f ∈ gen c', ∃ f' ∈ artinGaloisDef_1028 X.κ t, algebraMap X.K M f' = f := fun f hf => by
    rw [h_step_hyp_41428] at hf
    exact (IntermediateField.mem_map _).1 hf
  let MatrixLinearNs1362 : ArtinGaloisNs758 :=
    { K := M, τ := Fin X.m ⊕ Fin X.s, y := algebraMap X.K M ∘ X.y,
      indep := log_height_finrank_log_le_lem_8.indep.map' (f := IsScalarTower.toAlgHom ℚ X.K M) (algebraMap X.K M).injective }
  have : IsAlgClosed MatrixLinearNs1362.K := inferInstanceAs (IsAlgClosed (AlgebraicClosure X.K))
  have h_step_hyp_20006 : ∀ {k : ℕ} {x : X.K}, AlgOfSize k MatrixLinearNs1362.y (algebraMap X.K M x) ↔ AlgOfSize k X.y x :=
    matrix_linear_iff_of_inj_lem_10 (algebraMap X.K M) (algebraMap X.K M).injective
  have matrix_linear_le_lem_2438 : MatrixLinearNs1362.ConvexMeasureNs1988 g c' := ⟨hyg, by rw [Fintype.card_sum, Fintype.card_fin]; omega, fun o => h_step_hyp_20006.2 (by
    cases o with
    | inl k => exact log_height_finrank_log_le_lem_8.size.1 k
    | inr k => exact ht' k)⟩
  have h_norm_lt_hyp_26 : ∀ O : ValuationSubring M, (∀ q : ℚ, (q : M) ∈ O) → ∀ S : Fin b → Prop,
      (∀ a (f : h_step_hyp_35514), O.valuation (algebraMap X.K M (r a f)) ≤ 1 ∧
        (S a → O.valuation (algebraMap X.K M f) = 1 → O.valuation (algebraMap X.K M (r a f)) < 1)) →
      (∃ B : Fin b → Fin X.s, 1 ≤ O.valuation (algebraMap X.K M (abelianHeightsDef_608 (D ∘ B) h_step_hyp_50132))) ∧
        ∀ a₀, S a₀ → (∀ j, O.valuation (algebraMap X.K M (ξ j)) = 1) →
          ∃ B : Fin b → Fin X.s, 1 < O.valuation (algebraMap X.K M (abelianHeightsDef_608 (D ∘ B) h_step_hyp_50132)) := by
    intro O hQ S hr
    have hbound : ∀ a, IsPolynomialRingsPropPred6 MatrixLinearNs1362 O (S a) (AbelianHeightsNs490 a) (gen c') (G g) := by
      intro a f hf matrix_eq_lem_1888
      obtain ⟨f', hf', rfl⟩ := h_exists_hyp_294 f hf
      by_cases h0 : f' = 0
      · subst h0
        refine ⟨?_, fun _ h => ?_⟩
        · rw [map_zero, div_zero, map_zero]
          exact zero_le
        · rw [map_zero, map_zero] at h
          exact absurd h zero_ne_one
      · have h_mem_hyp_698 : f' ∈ h_step_hyp_35514 := (h_iff_hyp_72 f').2 ⟨hf', h0, h_step_hyp_20006.1 matrix_eq_lem_1888⟩
        have heq : AbelianHeightsNs490 a (algebraMap X.K M f') / algebraMap X.K M f' = algebraMap X.K M (r a ⟨f', h_mem_hyp_698⟩) := by
          rw [h_eq_hyp_8532, ← map_div₀, h_ne_zero_hyp_1494]
        refine ⟨?_, fun hs hu => ?_⟩
        · rw [heq]
          exact (hr a ⟨f', h_mem_hyp_698⟩).1
        · rw [heq]
          exact (hr a ⟨f', h_mem_hyp_698⟩).2 hs hu
    choose D'' h_step_hyp_48690 supp_coeff_le_of_mvpoly_poly_lem_80 using fun a => hE MatrixLinearNs1362 O g (X.γ ⊕ Fin b) c' hQ matrix_linear_le_lem_2438 (S a) (AbelianHeightsNs490 a) (hbound a)
    refine det_exists_lem_36 X.κ ext h_mem_hyp_2296 h_mem_hyp_1090 O h_step_hyp_50132 h_le_hyp_8702 S D'' (fun a x hx => ?_) (fun a i => ?_) fun a j => ?_
    · rw [h_step_hyp_48690 a _ (h_mem_hyp_3782 x ((le_sup_left : X.κ ≤ artinGaloisDef_1028 X.κ t) hx)), h_eq_hyp_8532, h_mem_hyp_164 a x hx, map_zero]
    · rw [h_step_hyp_48690 a _ (h_mem_hyp_3782 _ ((h_iff_hyp_72 _).1 (h_mem_hyp_3484 i)).1), h_eq_hyp_8532, h_step_hyp_12746]
      split_ifs <;> simp
    · exact supp_coeff_le_of_mvpoly_poly_lem_80 a _ (Set.mem_univ _) (h_step_hyp_20006.2 (hξ j))
  have h_step_hyp_2806 : ∀ {α : Type} [Fintype α] (a : α → X.K), Fintype.card α ≤ G^[7] g →
      (∀ i, AlgOfSize (G^[7] g) X.y (a i)) → E₀.ConvexMeasureNs1988 (G^[7] g) a := fun _ hc hs =>
    ⟨hyg.trans (hG.core_arithmetic_le_lem_262 7 g), hc, hs⟩
  have h_card_hyp_100 : Fintype.card (Fin b × h_step_hyp_35514) ≤ G^[3] g := by
    rw [Fintype.card_prod, Fintype.card_fin]
    exact hG.tensor_liouville_le_lem_8 (hbs.trans (hsg.trans (hG.core_arithmetic_le_lem_262 2 g))) h_card_le_hyp_282
  have h_step_hyp_8424 : Fintype.card (Fin b → Fin X.s) ≤ G^[1] g := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    exact hG.artin_galois_le_of_nat_deg_lem (i := 0) hsg (hbs.trans hsg)
  have h_step_hyp_24004 : ∀ B : Fin b → Fin X.s, AlgOfSize (G^[7] g) X.y (abelianHeightsDef_608 (D ∘ B) h_step_hyp_50132) := fun B =>
    hmono (by norm_num) (h_step_hyp_5298 h_step_hyp_50132 B fun k => ((h_iff_hyp_72 _).1 (h_mem_hyp_3484 k)).2.2)
  have h_step_hyp_21576 : IsWittSubspaceMemPred14 (G (G^[7] g)) E₀.y X.z := fun f hf => h_step_hyp_17798 (k := 8) (by norm_num) (by rwa [core_arithmetic_le_of_exp_norm_lem] at hf)
  obtain ⟨N, h_abs_le_hyp_192, h_le_hyp_1950, B₁, hB₁⟩ := hV E₀ (G^[7] g) (Fin b × h_step_hyp_35514) (Fin b → Fin X.s) (fun p => r p.1 p.2)
    (fun B => abelianHeightsDef_608 (D ∘ B) h_step_hyp_50132) (h_step_hyp_2806 _ (h_card_hyp_100.trans (h_step_hyp_24042 (by norm_num))) fun p => h_step_hyp_58900 p.1 p.2)
    (h_step_hyp_2806 _ (h_step_hyp_8424.trans (h_step_hyp_24042 (by norm_num))) h_step_hyp_24004)
    (fun O hQ hO => (h_norm_lt_hyp_26 O hQ (fun _ => False) fun a f =>
      ⟨(O.valuation_le_one_iff _).2 (hO (a, f)), fun h => h.elim⟩).1)
    ℚ X.z (primeDef_14 w) h_step_hyp_21576 fun p => h_card_le_hyp_374 p.1 p.2
  simp only [prime_le_lem_14] at hB₁
  have h_le_hyp_11490 : (1 : ℝ) ≤ G' g := by
    have h := (hG.artin_galois_le_lem_3310 99 g).trans (hL.2 g)
    exact_mod_cast (show 1 ≤ G' g by omega)
  have h_le_hyp_13536 : 1 ≤ (G' g : ℝ) * padicNormAbsPrimeDef w (X.z.val (abelianHeightsDef_608 (D ∘ B₁) h_step_hyp_50132)) := by
    have polynomial_rings_eq_lem_5442 : matrixLinearDef_886 (primeDef_14 w) (G (G^[7] g) : ℝ) ≤ G (G^[7] g) ∧ 0 ≤ matrixLinearDef_886 (primeDef_14 w) (G (G^[7] g) : ℝ) := by
      have h1 : (1 : ℝ) ≤ G (G^[7] g) := by
        have := hG.witt_subspace_le_lem_236 (G^[7] g)
        exact_mod_cast (show 1 ≤ G (G^[7] g) by omega)
      unfold matrixLinearDef_886
      split_ifs <;> constructor <;> linarith
    have mvpoly_poly_tot_deg_le_lem_206 : (N : ℝ) * matrixLinearDef_886 (primeDef_14 w) (G (G^[7] g) : ℝ) ≤ G' g := by
      have h := hG.tensor_liouville_le_lem_8 (i := 8) (core_arithmetic_le_of_exp_norm_lem 7 ▸ h_abs_le_hyp_192) (le_refl (G^[8] g))
      have h' : ((N * G^[8] g : ℕ) : ℝ) ≤ G' g := by exact_mod_cast hL.le h (by norm_num)
      push_cast at h'
      have h_dvd_hyp_98 : (G (G^[7] g) : ℝ) = G^[8] g := by rw [core_arithmetic_le_of_exp_norm_lem]
      calc (N : ℝ) * matrixLinearDef_886 (primeDef_14 w) (G (G^[7] g) : ℝ) ≤ N * G (G^[7] g) :=
            mul_le_mul_of_nonneg_left polynomial_rings_eq_lem_5442.1 (Nat.cast_nonneg N)
        _ = N * G^[8] g := by rw [h_dvd_hyp_98]
        _ ≤ G' g := h'
    have h1 := witt_subspace_le_of_prime_lem_10 h_le_hyp_1950 w
    have hj0 := prime_ne_zero_lem_26 w (X.z.val (abelianHeightsDef_608 (D ∘ B₁) h_step_hyp_50132))
    calc (1 : ℝ) ≤ N * padicNormAbsPrimeDef w N := h1
      _ ≤ N * (matrixLinearDef_886 (primeDef_14 w) (G (G^[7] g) : ℝ) * padicNormAbsPrimeDef w (X.z.val (abelianHeightsDef_608 (D ∘ B₁) h_step_hyp_50132))) :=
        mul_le_mul_of_nonneg_left hB₁ (Nat.cast_nonneg N)
      _ = N * matrixLinearDef_886 (primeDef_14 w) (G (G^[7] g) : ℝ) * padicNormAbsPrimeDef w (X.z.val (abelianHeightsDef_608 (D ∘ B₁) h_step_hyp_50132)) := by ring
      _ ≤ G' g * padicNormAbsPrimeDef w (X.z.val (abelianHeightsDef_608 (D ∘ B₁) h_step_hyp_50132)) := mul_le_mul_of_nonneg_right mvpoly_poly_tot_deg_le_lem_206 hj0
  have h_step_hyp_62900 : ∀ q : Nat.Primes, w = some q → G' g < q → 1 ≤ padicNormAbsPrimeDef w (X.z.val (abelianHeightsDef_608 (D ∘ B₁) h_step_hyp_50132)) := by
    intro q hw hq
    subst hw
    have h_dvd_hyp_224 : N < q := lt_of_le_of_lt (by rw [core_arithmetic_le_of_exp_norm_lem] at h_abs_le_hyp_192; exact hL.le h_abs_le_hyp_192 (by norm_num)) hq
    rw [show matrixLinearDef_886 (primeDef_14 (some q)) (G (G^[7] g) : ℝ) = 1 by simp [matrixLinearDef_886, witt_subspace_eq_of_prime_lem_124 q], one_mul,
      witt_subspace_eq_of_prime_lem_132 h_le_hyp_1950 h_dvd_hyp_224] at hB₁
    exact hB₁
  have hstrict : ∀ q : Nat.Primes, w = some q → G' g < q → (∀ i, padicNormAbsPrimeDef w (X.z.val (ξ i)) = 1) →
      (∀ B : Fin b → Fin X.s, padicNormAbsPrimeDef w (X.z.val (abelianHeightsDef_608 (D ∘ B) h_step_hyp_50132)) ≤ 1) →
      ∀ a₀, padicNormAbsPrimeDef w (X.z.val (h_step_hyp_50132 a₀)) ≠ 1 → False := by
    intro q hw hq h_step_hyp_60898 h_val_hyp_280 a₀ ha₀
    have h_mem_hyp_3902 : ∀ j, ξ j ∈ X.z.A ∧ (ξ j)⁻¹ ∈ X.z.A := fun j =>
      ⟨h_step_hyp_17798 (k := 0) (by norm_num) (hξ j), h_step_hyp_17798 (k := 1) (by norm_num) (hinv (k := 0) (hξ j))⟩
    have h_step_hyp_56750 : ∀ f : h_step_hyp_35514, (f : X.K) ∈ X.z.A ∧ (f : X.K)⁻¹ ∈ X.z.A := fun f =>
      have h := ((h_iff_hyp_72 _).1 f.2).2.2
      ⟨h_step_hyp_17798 (by norm_num) h, h_step_hyp_17798 (k := 2) (by norm_num) (hinv h)⟩
    let a₂ : (Fin b × h_step_hyp_35514) ⊕ ((Fin X.s ⊕ Fin X.s) ⊕ (Fin b → Fin X.s)) → X.K :=
      Sum.elim (fun p => r p.1 p.2) (Sum.elim (Sum.elim ξ fun j => (ξ j)⁻¹) fun B => abelianHeightsDef_608 (D ∘ B) h_step_hyp_50132)
    let b₂ : (Fin b × h_step_hyp_35514) ⊕ h_step_hyp_35514 → X.K :=
      Sum.elim (fun p => if padicNormAbsPrimeDef w (X.z.val (h_step_hyp_50132 p.1)) ≠ 1 ∧ padicNormAbsPrimeDef w (X.z.val (p.2 : X.K)) = 1 then r p.1 p.2 else 0)
        fun f => if padicNormAbsPrimeDef w (X.z.val (f : X.K)) < 1 then (f : X.K)
          else if 1 < padicNormAbsPrimeDef w (X.z.val (f : X.K)) then (f : X.K)⁻¹ else 0
    have h_step_hyp_61688 : Fintype.card ((Fin b × h_step_hyp_35514) ⊕ ((Fin X.s ⊕ Fin X.s) ⊕ (Fin b → Fin X.s))) ≤ G^[7] g := by
      rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_sum, Fintype.card_fin]
      have h_le_hyp_13608 : X.s ≤ G^[3] g := hsg.trans (hG.core_arithmetic_le_lem_262 3 g)
      exact (hG.log_le_lem_14 (h_card_hyp_100.trans (h_step_hyp_24042 (by norm_num))) (hG.log_le_lem_14 (hG.log_le_lem_14 h_le_hyp_13608 h_le_hyp_13608)
        (h_step_hyp_8424.trans (h_step_hyp_24042 (by norm_num))))).trans (h_step_hyp_24042 (by norm_num))
    have h_eq_hyp_5226 : Fintype.card ((Fin b × h_step_hyp_35514) ⊕ h_step_hyp_35514) ≤ G^[7] g := by
      rw [Fintype.card_sum]
      exact (hG.log_le_lem_14 h_card_hyp_100 (h_card_le_hyp_282.trans (h_step_hyp_24042 (by norm_num)))).trans (h_step_hyp_24042 (by norm_num))
    have hsA : ∀ i, AlgOfSize (G^[7] g) X.y (a₂ i) := by
      rintro ((⟨a, f⟩) | ((j | j) | B))
      · exact h_step_hyp_58900 a f
      · exact hmono (k := 0) (by norm_num) (hξ j)
      · exact hmono (by norm_num) (hinv (k := 0) (hξ j))
      · exact h_step_hyp_24004 B
    have hsB : ∀ i, AlgOfSize (G^[7] g) X.y (b₂ i) := by
      rintro (⟨a, f⟩ | f)
      · change AlgOfSize _ _ (ite _ _ _)
        split_ifs
        · exact h_step_hyp_58900 a f
        · exact witt_subspace_eq_zero_lem_174 (by norm_num)
      · have h := ((h_iff_hyp_72 _).1 f.2).2.2
        change AlgOfSize _ _ (ite _ _ _)
        split_ifs
        · exact hmono (by norm_num) h
        · exact hmono (by norm_num) (hinv h)
        · exact witt_subspace_eq_zero_lem_174 (by norm_num)
    have h_step_hyp_60888 : ∀ i, primeDef_14 w (X.z.val (a₂ i)) ≤ 1 := by
      rintro ((⟨a, f⟩) | ((j | j) | B))
      · exact h_card_le_hyp_374 a f
      · exact (h_step_hyp_60898 j).le
      · change padicNormAbsPrimeDef w (X.z.val (ξ j)⁻¹) ≤ 1
        rw [abs_ne_zero_lem X.z (h_mem_hyp_3902 j).1 (h_mem_hyp_3902 j).2, ← prime_le_lem_14, map_inv₀, prime_le_lem_14, h_step_hyp_60898 j, inv_one]
      · exact h_val_hyp_280 B
    have zmodDef_48 : ∀ O : ValuationSubring (AlgebraicClosure E₀.K), (∀ q : ℚ, (q : AlgebraicClosure E₀.K) ∈ O) →
        (∀ i, algebraMap E₀.K _ (a₂ i) ∈ O) → ∃ k, 1 ≤ O.valuation (algebraMap E₀.K _ (b₂ k)) := by
      intro O hQ hO
      by_contra hno
      push Not at hno
      have hunit : ∀ f : h_step_hyp_35514, O.valuation (algebraMap X.K M f) = 1 → padicNormAbsPrimeDef w (X.z.val (f : X.K)) = 1 := by
        intro f hf
        by_contra coeff_ne_zero_of_val_lem
        have h := hno (Sum.inr f)
        rcases lt_or_gt_of_ne coeff_ne_zero_of_val_lem with hlt | hgt
        · simp only [b₂, Sum.elim_inr, hlt, ↓reduceIte] at h
          rw [hf] at h
          exact lt_irrefl _ h
        · simp only [b₂, Sum.elim_inr, not_lt.2 hgt.le, hgt, ↓reduceIte, map_inv₀] at h
          rw [hf, inv_one] at h
          exact lt_irrefl _ h
      have h_mem_hyp_2202 : ∀ j, O.valuation (algebraMap X.K M (ξ j)) = 1 := by
        intro j
        have h1 := (O.valuation_le_one_iff _).2 (hO (Sum.inr (Sum.inl (Sum.inl j))))
        have h2 := (O.valuation_le_one_iff _).2 (hO (Sum.inr (Sum.inl (Sum.inr j))))
        change O.valuation (algebraMap X.K M (ξ j)⁻¹) ≤ 1 at h2
        have hx0 : algebraMap X.K M (ξ j) ≠ 0 := (map_ne_zero _).2 (h_mem_hyp_2296.1.ne_zero j)
        have hm : O.valuation (algebraMap X.K M (ξ j)) * O.valuation (algebraMap X.K M (ξ j)⁻¹) = 1 := by
          rw [← map_mul, ← map_mul, mul_inv_cancel₀ (h_mem_hyp_2296.1.ne_zero j), map_one, map_one]
        refine le_antisymm h1 (not_lt.1 fun hlt => ?_)
        have h3 := (mul_le_of_le_one_right' h2).trans_lt hlt
        rw [hm] at h3
        exact lt_irrefl _ h3
      obtain ⟨B, hB⟩ := (h_norm_lt_hyp_26 O hQ (fun a => padicNormAbsPrimeDef w (X.z.val (h_step_hyp_50132 a)) ≠ 1) fun a f =>
        ⟨(O.valuation_le_one_iff _).2 (hO (Sum.inl (a, f))), fun hs hu => by
          have h := hno (Sum.inl (a, f))
          simpa [b₂, hs, hunit f hu] using h⟩).2 a₀ ha₀ h_mem_hyp_2202
      exact not_le.2 hB ((O.valuation_le_one_iff _).2 (hO (Sum.inr (Sum.inr B))))
    obtain ⟨N₂, h_le_hyp_15194, h_step_hyp_50802, k, hk⟩ := hV E₀ (G^[7] g) _ _ a₂ b₂ (h_step_hyp_2806 _ h_step_hyp_61688 hsA) (h_step_hyp_2806 _ h_eq_hyp_5226 hsB) zmodDef_48
      ℚ X.z (primeDef_14 w) h_step_hyp_21576 h_step_hyp_60888
    subst hw
    have h_dvd_hyp_224 : N₂ < q := lt_of_le_of_lt (by rw [core_arithmetic_le_of_exp_norm_lem] at h_le_hyp_15194; exact hL.le h_le_hyp_15194 (by norm_num)) hq
    rw [show matrixLinearDef_886 (primeDef_14 (some q)) (G (G^[7] g) : ℝ) = 1 by simp [matrixLinearDef_886, witt_subspace_eq_of_prime_lem_124 q], one_mul,
      prime_le_lem_14, witt_subspace_eq_of_prime_lem_132 h_step_hyp_50802 h_dvd_hyp_224, prime_le_lem_14] at hk
    have h_step_hyp_47216 : padicNormAbsPrimeDef (some q) (X.z.val (b₂ k)) < 1 := by
      rcases k with ⟨a, f⟩ | f
      · change padicNormAbsPrimeDef _ (X.z.val (ite _ _ _)) < 1
        split_ifs with hc
        · exact h_step_hyp_37146 a f hc.2 hc.1
        · rw [artin_galois_eq_zero_lem_6]
          simp [padicNormAbsPrimeDef]
      · change padicNormAbsPrimeDef _ (X.z.val (ite _ _ _)) < 1
        split_ifs with h1 h2
        · exact h1
        · rw [abs_ne_zero_lem X.z (h_step_hyp_56750 f).1 (h_step_hyp_56750 f).2, ← prime_le_lem_14, map_inv₀, prime_le_lem_14]
          exact inv_lt_one_of_one_lt₀ h2
        · rw [artin_galois_eq_zero_lem_6]
          simp [padicNormAbsPrimeDef]
    exact not_le.2 h_step_hyp_47216 hk
  have h_mem_hyp_3770 : ∀ k, h_step_hyp_50132 k ∈ artinGaloisDef_1028 X.κ t ∧ AlgOfSize (G' g) X.y (h_step_hyp_50132 k) := fun k =>
    ⟨((h_iff_hyp_72 _).1 (h_mem_hyp_3484 k)).1, artin_galois_prop_lem_3028 (hL.le le_rfl (by norm_num)) ((h_iff_hyp_72 _).1 (h_mem_hyp_3484 k)).2.2⟩
  by_cases h_mem_hyp_3830 : ∃ q : Nat.Primes, w = some q ∧ G' g < q ∧ (∀ i, padicNormAbsPrimeDef w (X.z.val (ξ i)) = 1) ∧
      ∃ B : Fin b → Fin X.s, 1 < padicNormAbsPrimeDef w (X.z.val (abelianHeightsDef_608 (D ∘ B) h_step_hyp_50132))
  · obtain ⟨q, hw, hq, h_step_hyp_60898, B, hB⟩ := h_mem_hyp_3830
    exact ⟨h_step_hyp_50132, B, h_mem_hyp_3770, by nlinarith, fun _ _ _ => ⟨hB.le, fun _ => Or.inl hB⟩⟩
  · refine ⟨h_step_hyp_50132, B₁, h_mem_hyp_3770, h_le_hyp_13536, fun q hw hq => ⟨h_step_hyp_62900 q hw hq, fun h_step_hyp_60898 => Or.inr ?_⟩⟩
    by_contra hnot
    push Not at hnot
    obtain ⟨a₀, ha₀⟩ := hnot
    exact hstrict q hw hq h_step_hyp_60898 (fun B => not_lt.1 fun h => h_mem_hyp_3830 ⟨q, hw, hq, h_step_hyp_60898, B, h⟩) a₀ ha₀

end Arithmetic2.V.MatrixLinearNs768.HeightTransfer
