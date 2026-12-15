module
public import Proofs.PolynomialRings.AbelianHeightsStateNsPolyMem28
public import Proofs.ArtinGalois.AbelianHeightsStateNsHelpersCardLePred44
public import Proofs.WittSubspace.AbelianHeightsStateNsSumLe1244
public import Proofs.PolynomialRings.ArtinGaloisNs2802CardLePred110
public import Proofs.CombinatoricsGraph.EffectiveFormMvpolyPolySuppPart2
public import Proofs.CoreArithmetic.EffectiveFormWittSubspaceLe
public import Proofs.CombinatoricsGraph.PolynomialRingsNs496CombinatoricsGraphProd

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.WittSubspaceNs874.AbelianHeightsStateNs
open NumberField Height Module MvPolynomial Arithmetic2.V.EffectiveForm Arithmetic2.V.WittSubspaceNs1084.CoreArithmeticNs190

variable {g r p : ℕ} {γ K : Type} [Fintype γ] [DecidableEq γ] [Field K] [CharZero K] (X : AbelianHeightsStateNs r p γ K)

theorem artin_galois_ne_zero_lem_532 (hX : X.MatrixLinearNs104 g) (a : X.U ⊕ X.T) : X.combinatorics_graph_eq_of_finrank_lem (X.index a) = X.v a := by
  have core_arithmetic_eq_lem_15176 : X.v a ≠ 0 := hX.indep.ne_zero a
  rcases a with j | t
  · have hv' : X.W (.inl j) ≠ 0 := core_arithmetic_eq_lem_15176
    simp [combinatorics_graph_eq_of_finrank_lem, index, ArtinGaloisNs2802.cardDef_42, ArtinGaloisNs2802.artinGaloisDef_62, v, hv']
  · have hv' : X.W (.inr t) ≠ 0 := core_arithmetic_eq_lem_15176
    simp [combinatorics_graph_eq_of_finrank_lem, index, ArtinGaloisNs2802.cardDef_42, ArtinGaloisNs2802.artinGaloisDef_62, v, hv']

private theorem witt_subspace_prop_lem_302 {τ C : Type} [CommRing C] {e e' : ℕ} {u : τ → C} {t : C} (he : e ≤ e')
    (ht : AlgOfSize e u t) : AlgOfSize e' u t := by
  obtain ⟨H, h_ne_zero_hyp_280, h_step_hyp_60686, h_eq_hyp_7448⟩ := ht
  exact ⟨H, h_ne_zero_hyp_280, (Arithmetic2.V.EffectiveForm.combinatorics_graph_eq_lem_6106 _ τ e e' H H).1 he h_step_hyp_60686, h_eq_hyp_7448⟩

private theorem abelian_heights_prop_lem_178 {σ C : Type} [CommRing C] {e e' : ℕ} {t : σ → C} (he : e ≤ e')
    (ht : Exceptional e t) : Exceptional e' t := by
  obtain ⟨H, h_ne_zero_hyp_280, h_step_hyp_60686, h_eq_hyp_7448⟩ := ht
  exact ⟨H, h_ne_zero_hyp_280, (Arithmetic2.V.EffectiveForm.combinatorics_graph_eq_lem_6106 _ σ e e' H H).1 he h_step_hyp_60686, h_eq_hyp_7448⟩

private theorem artin_galois_prop_lem_1126 {τ C : Type} [CommRing C] {e e' : ℕ} {w : τ → C} {t : C} (he : e ≤ e')
    (ht : QuotOfSize e w t) : QuotOfSize e' w t := by
  obtain ⟨a, b, ha, hb, polynomial_rings_eq_lem_496, hab⟩ := ht
  exact ⟨a, b, (Arithmetic2.V.EffectiveForm.combinatorics_graph_eq_lem_6106 _ τ e e' a a).1 he ha, (Arithmetic2.V.EffectiveForm.combinatorics_graph_eq_lem_6106 _ τ e e' b b).1 he hb, polynomial_rings_eq_lem_496, hab⟩

private theorem abelian_heights_prop_lem_648 {P : AbcStatement.Pair} {T : Fin P.n → Fin (P.M + 1)} {e e' : ℕ} (he : e ≤ e')
    (h : IsWittSubspaceLePred70 e P T) : IsWittSubspaceLePred70 e' P T :=
  ⟨h.1.trans he, h.2.1, fun b => witt_subspace_prop_lem_302 he (h.2.2.1 b),
    fun j => (Arithmetic2.V.EffectiveForm.combinatorics_graph_eq_lem_6106 _ ℤ e e' (P.g j) (P.g j)).1 he (h.2.2.2 j)⟩

private theorem witt_subspace_prop_lem_852 {τ τ' C : Type} [CommRing C] {e : ℕ} (y : τ → C) (σ : τ' ≃ τ) {t : C}
    (ht : AlgOfSize e (y ∘ σ) t) : AlgOfSize e y t := by
  obtain ⟨H, h_ne_zero_hyp_280, h_step_hyp_60686, h_eq_hyp_7448⟩ := ht
  refine ⟨rename (Option.map σ) H, fun h0 => h_ne_zero_hyp_280 ?_, (Arithmetic2.V.EffectiveForm.combinatorics_graph_eq_lem_6106 _ (Option τ) e e H H).2.2.2.2.2.2.2.2.2.1 h_step_hyp_60686 _, ?_⟩
  · exact rename_injective _ (Option.map_injective σ.injective) (h0.trans (map_zero _).symm)
  · have he : ((fun o : Option τ => o.elim t y) ∘ Option.map σ) = fun o => o.elim t (y ∘ σ) := by
      funext o
      rcases o with _ | i <;> rfl
    rw [aeval_rename, he, h_eq_hyp_7448]

private theorem log_height_le_lem_52 {F : Type} [Field F] [NumberField F] {ι ι' : Type} [Finite ι] [Finite ι']
    (x : ι → F) (y : ι' → F) (σ : ι → ι') (h : ∀ i, x i ≠ 0 → x i = y (σ i)) : logHeight x ≤ logHeight y := by
  rw [logHeight_eq_logHeight_restrict_support x]
  have hx : (fun i : Function.support x => x i.val) = y ∘ (σ ∘ Subtype.val) := funext fun i => h i.1 i.2
  rw [hx]
  exact logHeight_comp_le _ _

private theorem witt_subspace_le_lem_306 {Y Φ x₀ A t a₁ S₁ S₂ d Hc tensorLiouvilleDef_40 L : ℝ} (hA : 0 ≤ A) (ht : 0 ≤ t) (h_step_hyp_47216 : A * t * a₁ ≤ 1 / 2)
    (h_mem_hyp_2608 : 0 ≤ Y) (hY : Y ≤ A * (d + Hc + t * Φ)) (hΦ : Φ ≤ a₁ * Y + S₁ * L + S₂ * d + S₂ * Hc + tensorLiouvilleDef_40)
    (hx : x₀ ≤ Y) : x₀ ≤ 2 * A * (d + Hc + t * (S₁ * L + S₂ * d + S₂ * Hc + tensorLiouvilleDef_40)) := by
  have e1 := mul_le_mul_of_nonneg_left hΦ (mul_nonneg hA ht)
  have e2 : A * (d + Hc + t * Φ) = A * (d + Hc) + A * t * Φ := by ring
  have matrix_linear_eq_lem_9940 : A * t * (a₁ * Y + S₁ * L + S₂ * d + S₂ * Hc + tensorLiouvilleDef_40) =
      A * t * a₁ * Y + A * t * (S₁ * L + S₂ * d + S₂ * Hc + tensorLiouvilleDef_40) := by ring
  have key : A * t * a₁ * Y ≤ 1 / 2 * Y := mul_le_mul_of_nonneg_right h_step_hyp_47216 h_mem_hyp_2608
  have matrix_linear_eq_lem_662 : 2 * A * (d + Hc + t * (S₁ * L + S₂ * d + S₂ * Hc + tensorLiouvilleDef_40)) =
      2 * (A * (d + Hc) + A * t * (S₁ * L + S₂ * d + S₂ * Hc + tensorLiouvilleDef_40)) := by ring
  rw [matrix_linear_eq_lem_662]
  linarith


private theorem constants_2 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (g d t : ℕ) (ht : t ≤ g) :
    2 * G (G^[40] g) + 2 * G (G^[40] g) * t * (g + 3) ^ 3 ≤ G^[60] g ∧
      2 * G (G^[40] g) * d + 2 * G (G^[40] g) * t * G (G^[3] (G^[40] g) + d) +
        2 * G (G^[40] g) * t * (g + 3) ^ 3 * d ≤ G^[60] (g + d) := by
  obtain ⟨-, -, -, hmono, h_step_hyp_16020, h_eq_hyp_6070, -⟩ := Arithmetic2.V.EffectiveForm.core_arithmetic_eq_lem_4820 G hG
  have matrix_linear_le_lem_250 := fun i b x y (hx : x ≤ G^[i] b) (hy : y ≤ G^[i] b) => (h_step_hyp_16020 i b x y hx hy).1
  have hmul := fun i b x y (hx : x ≤ G^[i] b) (hy : y ≤ G^[i] b) => (h_step_hyp_16020 i b x y hx hy).2.1
  have deriv_coeff_nat_deg_le_lem_6 := fun i b x y (hx : x ≤ G^[i] b) (hy : y ≤ G^[i] b) => (h_step_hyp_16020 i b x y hx hy).2.2.1
  have h_ne_zero_hyp_1812 := fun i b x y (hx : x ≤ G^[i] b) (hy : y ≤ G^[i] b) => (h_step_hyp_16020 i b x y hx hy).2.2.2.2.2
  have up : ∀ {x b : ℕ} (i j : ℕ), i ≤ j → x ≤ G^[i] b → x ≤ G^[j] b := fun i j hij hx =>
    hx.trans (hmono i j _ _ hij le_rfl)
  have hA : G (G^[40] g) = G^[41] g := (Function.iterate_succ_apply' G 40 g).symm
  have h3 : G^[3] (G^[40] g) = G^[43] g := (Function.iterate_add_apply G 3 40 g).symm
  rw [hA, h3]
  have small : ∀ (b : ℕ) (k : ℕ), k ≤ 3 → k ≤ G^[41] b := fun b k hk =>
    le_trans (by omega : k ≤ 10 ^ 9) ((h_eq_hyp_6070 b).trans (hmono 3 41 b b (by norm_num) le_rfl))
  constructor
  · have hb : g ≤ G^[41] g := hmono 0 41 g g (by norm_num) le_rfl
    have h_step_hyp_25644 : 2 * G^[41] g ≤ G^[42] g := hmul 41 g _ _ (small g 2 (by norm_num)) le_rfl
    have hg3 : g + 3 ≤ G^[42] g := matrix_linear_le_lem_250 41 g _ _ hb (small g 3 le_rfl)
    have h_le_hyp_12780 : (g + 3) ^ 3 ≤ G^[43] g := deriv_coeff_nat_deg_le_lem_6 42 g _ _ hg3 (up 41 42 (by norm_num) (small g 3 le_rfl))
    have h_step_hyp_11182 : 2 * G^[41] g * t ≤ G^[44] g :=
      hmul 43 g _ _ (up 42 43 (by norm_num) h_step_hyp_25644) (up 41 43 (by norm_num) (ht.trans hb))
    have h4 : 2 * G^[41] g * t * (g + 3) ^ 3 ≤ G^[45] g := hmul 44 g _ _ h_step_hyp_11182 (up 43 44 (by norm_num) h_le_hyp_12780)
    have h5 : 2 * G^[41] g + 2 * G^[41] g * t * (g + 3) ^ 3 ≤ G^[46] g :=
      matrix_linear_le_lem_250 45 g _ _ (up 42 45 (by norm_num) h_step_hyp_25644) h4
    exact up 46 60 (by norm_num) h5
  · set b := g + d
    have hgb : g ≤ b := Nat.le_add_right g d
    have hdb : d ≤ b := Nat.le_add_left d g
    have hb : b ≤ G^[41] b := hmono 0 41 b b (by norm_num) le_rfl
    have h_log_hyp_526 : G^[41] g ≤ G^[41] b := hmono 41 41 g b le_rfl hgb
    have h_step_hyp_25644 : 2 * G^[41] g ≤ G^[42] b := hmul 41 b _ _ (small b 2 (by norm_num)) h_log_hyp_526
    have h_step_hyp_1798 : 2 * G^[41] g * d ≤ G^[43] b := hmul 42 b _ _ h_step_hyp_25644 (up 41 42 (by norm_num) (hdb.trans hb))
    have h_step_hyp_11182 : 2 * G^[41] g * t ≤ G^[43] b := hmul 42 b _ _ h_step_hyp_25644 (up 41 42 (by norm_num) ((ht.trans hgb).trans hb))
    have h_eq_hyp_9418 : G^[43] g + d ≤ G^[44] b :=
      matrix_linear_le_lem_250 43 b _ _ (hmono 43 43 g b le_rfl hgb) (up 41 43 (by norm_num) (hdb.trans hb))
    have h_step_hyp_10106 : G (G^[43] g + d) ≤ G^[45] b := h_ne_zero_hyp_1812 44 b _ _ h_eq_hyp_9418 h_eq_hyp_9418
    have val_fld_6406 : 2 * G^[41] g * t * G (G^[43] g + d) ≤ G^[46] b := hmul 45 b _ _ (up 43 45 (by norm_num) h_step_hyp_11182) h_step_hyp_10106
    have hg3 : g + 3 ≤ G^[42] b := matrix_linear_le_lem_250 41 b _ _ (hgb.trans hb) (small b 3 le_rfl)
    have h_le_hyp_12780 : (g + 3) ^ 3 ≤ G^[43] b := deriv_coeff_nat_deg_le_lem_6 42 b _ _ hg3 (up 41 42 (by norm_num) (small b 3 le_rfl))
    have val_fld_6008 : 2 * G^[41] g * t * (g + 3) ^ 3 ≤ G^[44] b := hmul 43 b _ _ h_step_hyp_11182 h_le_hyp_12780
    have val_fld_5644 : 2 * G^[41] g * t * (g + 3) ^ 3 * d ≤ G^[45] b :=
      hmul 44 b _ _ val_fld_6008 (up 41 44 (by norm_num) (hdb.trans hb))
    have h_step_hyp_24836 : 2 * G^[41] g * d + 2 * G^[41] g * t * G (G^[43] g + d) ≤ G^[47] b :=
      matrix_linear_le_lem_250 46 b _ _ (up 43 46 (by norm_num) h_step_hyp_1798) val_fld_6406
    have hS : 2 * G^[41] g * d + 2 * G^[41] g * t * G (G^[43] g + d) + 2 * G^[41] g * t * (g + 3) ^ 3 * d ≤
        G^[48] b := matrix_linear_le_lem_250 47 b _ _ h_step_hyp_24836 (up 45 47 (by norm_num) val_fld_5644)
    exact up 48 60 (by norm_num) hS

private theorem witt_subspace_le_lem_790 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (g n c : ℕ) (hn : n ≤ g) (hc : c ≤ g) :
    G (G^[2] (G (G^[3] (G^[40] g)))) + G^[3] (G (G^[3] (G^[40] g)) + n) + c * 1 ≤ G^[60] g := by
  obtain ⟨-, -, -, hmono, h_step_hyp_16020, -⟩ := Arithmetic2.V.EffectiveForm.core_arithmetic_eq_lem_4820 G hG
  have h_eq_hyp_9418 : G^[3] (G^[40] g) = G^[43] g := (Function.iterate_add_apply G 3 40 g).symm
  have h_le_hyp_5664 : G (G^[43] g) = G^[44] g := (Function.iterate_succ_apply' G 43 g).symm
  have prop_fld_20 : G^[2] (G^[44] g) = G^[46] g := (Function.iterate_add_apply G 2 44 g).symm
  have h_step_hyp_13460 : G (G^[46] g) = G^[47] g := (Function.iterate_succ_apply' G 46 g).symm
  rw [h_eq_hyp_9418, h_le_hyp_5664, prop_fld_20, h_step_hyp_13460]
  have hn' : G^[44] g + n ≤ G^[45] g :=
    (h_step_hyp_16020 44 g _ _ le_rfl (hn.trans (hmono 0 44 g g (by norm_num) le_rfl))).1
  have h_le_hyp_4810 : G^[3] (G^[45] g) = G^[48] g := (Function.iterate_add_apply G 3 45 g).symm
  have val_fld_6406 : G^[3] (G^[44] g + n) ≤ G^[48] g := h_le_hyp_4810 ▸ hmono 3 3 _ _ le_rfl hn'
  have val_fld_5822 : G^[47] g ≤ G^[48] g := hmono 47 48 g g (by norm_num) le_rfl
  have h_step_hyp_14216 : G^[47] g + G^[3] (G^[44] g + n) ≤ G^[49] g := (h_step_hyp_16020 48 g _ _ val_fld_5822 val_fld_6406).1
  have val_fld_5644 : c * 1 ≤ G^[49] g := by rw [mul_one]; exact hc.trans (hmono 0 49 g g (by norm_num) le_rfl)
  exact ((h_step_hyp_16020 49 g _ _ h_step_hyp_14216 val_fld_5644).1).trans (hmono 50 60 g g (by norm_num) le_rfl)

set_option maxHeartbeats 800000 in
theorem fin_place_log_height_le_of_mvpoly_poly_lem {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (hT : PolynomialRingsNs54 G) (hX : X.MatrixLinearNs104 g) :
    ∃ h : MvPolynomial (γ ⊕ Fin (r + 1)) ℤ, Bounded2 (G^[60] g) h ∧ aeval X.W h ≠ 0 ∧
      ∀ (F : Type) [Field F] [NumberField F] (c : γ → F) (x : Fin (r + 1) → F), Specialises X.W (Sum.elim c x) →
        aeval (Sum.elim c x) h ≠ 0 → ∀ V : Finset (FinitePlace F), (∀ u ∉ V, IsFinPlacePropPred2 X.Λ u x) →
          logHeight x ≤ G^[60] g * (∑ u ∈ V, Real.log (Ideal.absNorm u.maximalIdeal.asIdeal) +
            ∑ j, logHeight₁ (c j)) + G^[60] (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) := by
  classical
  obtain ⟨hL, -, h_step_hyp_48220, -, -, -, -, h_step_hyp_10084, h_mem_hyp_2840⟩ := hT
  obtain ⟨-, -, -, hmono, h_step_hyp_16020, -⟩ := Arithmetic2.V.EffectiveForm.core_arithmetic_eq_lem_4820 G hG
  obtain ⟨deriv_sum_eq_of_coeff_lem, diff_deriv_eq_lem_12⟩ := X.sum_eq_lem_2288 hX
  set e := Fintype.equivFin (X.U ⊕ X.T) with he
  set P := X.mvpoly_poly_eq_lem_28 hX deriv_sum_eq_of_coeff_lem with hP
  set IsPrimeLePred116 := X.polynomialRingsDef_90 hX deriv_sum_eq_of_coeff_lem with h_step_hyp_51326
  set m := IsCardLePred44 G g with hm
  set g₁ := G^[3] m with hg₁
  have h_le_hyp_4232 : m ≤ g₁ := hmono 0 3 m m (by norm_num) le_rfl
  have hPx : ∀ i, P.x (IsPrimeLePred116 i) = X.v (e.symm i) := fun i => X.artin_galois_ne_zero_lem_532 hX _
  let B := {β : X.ArtinGaloisStruct198 // Arithmetic2.V.abelianHeightsDef_608 (fun a => deriv_sum_eq_of_coeff_lem a) (X.matrixDef_10 β.1 β.2.1 β.2.2) ≠ 0}
  let u : B → Fin P.n → P.K := fun β => X.IsWittSubspaceNePred2 hX deriv_sum_eq_of_coeff_lem β.1.1 β.1.2.1 β.1.2.2
  have h_step_hyp_24332 : Fintype.card B ≤ g₁ :=
    (Fintype.card_subtype_le _).trans ((X.card_le_lem_140 hG hL hX diff_deriv_eq_lem_12).trans h_le_hyp_4232)
  obtain ⟨h_step_hyp_5130, h_step_hyp_43570, hframes⟩ := h_mem_hyp_2840 g₁ P IsPrimeLePred116 B u (abelian_heights_prop_lem_648 h_le_hyp_4232 (X.artin_galois_eq_lem_8160 hG hL hX diff_deriv_eq_lem_12))
    (X.matrixSumDef_8 hX diff_deriv_eq_lem_12) h_step_hyp_24332 (fun β i => artin_galois_prop_lem_1126 h_le_hyp_4232 (X.artin_galois_prop_lem_1056 hG hL hX diff_deriv_eq_lem_12 _ _ _ i))
    (fun β => by simp only [u, P]; rw [X.polynomial_rings_eq_lem_4198]; exact β.2)
  have h_step_hyp_63330 : X.submoduleDef_2 hX deriv_sum_eq_of_coeff_lem 0 = 1 := rfl
  have h_step_hyp_34196 : ∀ i : Fin P.n, X.submoduleDef_2 hX deriv_sum_eq_of_coeff_lem i.succ =
      Sum.elim (fun j : X.U => X.W (.inl j)) (fun s : X.T => X.f (some s) / X.f none) (e.symm i) := fun i => rfl
  have hind : AlgebraicIndependent ℚ fun i : Fin P.n => X.submoduleDef_2 hX deriv_sum_eq_of_coeff_lem i.succ / X.submoduleDef_2 hX deriv_sum_eq_of_coeff_lem 0 := by
    have h := (X.polynomial_rings_eq_lem_2888 hX).comp e.symm e.symm.injective
    have h_eq_hyp_9734 : (fun i : Fin P.n => X.submoduleDef_2 hX deriv_sum_eq_of_coeff_lem i.succ / X.submoduleDef_2 hX deriv_sum_eq_of_coeff_lem 0) =
        Sum.elim (fun j : X.U => X.W (.inl j)) (fun s : X.T => X.f (some s) / X.f none) ∘ e.symm := by
      funext i
      rw [h_step_hyp_63330, div_one, h_step_hyp_34196]
      rfl
    rw [h_eq_hyp_9734]
    exact h
  obtain ⟨mvpolyPolyIdealDef_138, qs, hps, h_step_hyp_7254⟩ := h_step_hyp_10084 m P IsPrimeLePred116 (X.submoduleDef_2 hX deriv_sum_eq_of_coeff_lem) (X.artin_galois_eq_lem_8160 hG hL hX diff_deriv_eq_lem_12) hind
    (X.artin_galois_prop_lem_1136 hG hL hX diff_deriv_eq_lem_12)
  obtain ⟨Q, hQb, h_step_hyp_29542, h_step_hyp_49654⟩ := ArtinGaloisNs2802.mvpoly_poly_card_ne_zero_lem_16 hG (G g₁) (Fin P.n)
  let ι : Fin P.n → γ ⊕ Fin (r + 1) := fun i => Sum.map Subtype.val Subtype.val (e.symm i)
  have h_eq_hyp_6166 : X.W ∘ ι = X.v ∘ e.symm := by
    funext i
    show X.W (Sum.map Subtype.val Subtype.val (e.symm i)) = X.v (e.symm i)
    generalize e.symm i = a
    rcases a with j | t <;> rfl
  let E : ArtinGaloisNs758 := ⟨K, X.U ⊕ X.T, X.v, hX.indep⟩
  set g₂ := G^[2] (G g₁) with hg₂
  have hgm : g ≤ m := hmono 0 40 g g (by norm_num) le_rfl
  have h_le_hyp_8934 : g₁ ≤ G g₁ := hmono 0 1 g₁ g₁ (by norm_num) le_rfl
  have h_le_hyp_10748 : G g₁ ≤ g₂ := hmono 0 2 (G g₁) (G g₁) (by norm_num) le_rfl
  have h_le_hyp_8822 : g ≤ g₂ := hgm.trans (h_le_hyp_4232.trans (h_le_hyp_8934.trans h_le_hyp_10748))
  have h_step_hyp_11468 : Fintype.card (γ ⊕ Fin (r + 1)) ≤ g := by
    have := hX.card_le; simp only [Fintype.card_sum, Fintype.card_fin]; omega
  have h_card_hyp_64 : Fintype.card (X.U ⊕ X.T) ≤ g := by
    have h1 : X.U.card ≤ Fintype.card γ := Finset.card_le_univ _
    have h2 : X.T.card ≤ r + 1 := (Finset.card_le_univ _).trans (by simp)
    have := hX.card_le
    simp only [Fintype.card_sum, Fintype.card_coe]; omega
  have sumDef_588 : E.ConvexMeasureNs1988 g₂ X.W :=
    ⟨h_card_hyp_64.trans h_le_hyp_8822, h_step_hyp_11468.trans h_le_hyp_8822, fun l => witt_subspace_prop_lem_302 h_le_hyp_8822 (hX.size l)⟩
  have h_lt_hyp_1852 : Field.FewOptimal g₂ E.y (X.matrixDef_224 deriv_sum_eq_of_coeff_lem ∪ h_step_hyp_5130) := by
    obtain ⟨h_step_hyp_11398, h_step_hyp_58064⟩ := X.artin_galois_le_lem_2134 hG hL hX diff_deriv_eq_lem_12
    refine ⟨(Finset.card_union_le _ _).trans ?_, fun f hf => ?_⟩
    · have h1 : m + G g₁ ≤ G^[0 + 1] (G g₁) :=
        (h_step_hyp_16020 0 (G g₁) _ _ (h_le_hyp_4232.trans h_le_hyp_8934) le_rfl).1
      exact (Nat.add_le_add h_step_hyp_11398 h_step_hyp_43570.1).trans (h1.trans (hmono 1 2 _ _ (by norm_num) le_rfl))
    · rcases Finset.mem_union.1 hf with hf | hf
      · exact witt_subspace_prop_lem_302 ((h_le_hyp_4232.trans h_le_hyp_8934).trans h_le_hyp_10748) (h_step_hyp_58064 f hf)
      · have h1 := h_step_hyp_43570.2 f hf
        have hx : P.x ∘ IsPrimeLePred116 = X.v ∘ e.symm := funext hPx
        rw [hx] at h1
        exact witt_subspace_prop_lem_302 h_le_hyp_10748 (witt_subspace_prop_lem_852 X.v e.symm h1)
  obtain ⟨h₀, h_step_hyp_40078, h_step_hyp_46478, matrix_linear_exists_lem_288⟩ := h_step_hyp_48220 E g₂ (γ ⊕ Fin (r + 1)) X.W (X.matrixDef_224 deriv_sum_eq_of_coeff_lem ∪ h_step_hyp_5130) sumDef_588 hX.sum_prod_eq_lem_94 h_lt_hyp_1852
  let N : MvPolynomial (γ ⊕ Fin (r + 1)) ℤ := ∏ i ∈ Finset.univ.filter (fun i => X.W i ≠ 0), MvPolynomial.X i
  refine ⟨h₀ * rename ι Q * N, ?_, ?_, ?_⟩
  · have h_eq_hyp_6570 := (Arithmetic2.V.EffectiveForm.combinatorics_graph_eq_lem_6106 _ (γ ⊕ Fin (r + 1)) _ 0 Q Q).2.2.2.2.2.2.2.2.2.1 hQb ι
    have h_le_hyp_4398 := ((Arithmetic2.V.EffectiveForm.combinatorics_graph_eq_lem_6106 (γ ⊕ Fin (r + 1)) (γ ⊕ Fin (r + 1)) 1 0 N N).2.2.2.2.2.2.2.2.2.2.2.2.1
      (Finset.univ.filter fun i => X.W i ≠ 0) (fun i => MvPolynomial.X i)
      fun i _ => (Arithmetic2.V.EffectiveForm.combinatorics_graph_eq_lem_6106 (γ ⊕ Fin (r + 1)) ℤ 1 0 N N).2.2.1 i).2
    have h1 := (Arithmetic2.V.EffectiveForm.combinatorics_graph_eq_lem_6106 (γ ⊕ Fin (r + 1)) ℤ _ _ h₀ (rename ι Q)).2.2.2.2.2.2.1 h_step_hyp_40078 h_eq_hyp_6570
    have h2 := (Arithmetic2.V.EffectiveForm.combinatorics_graph_eq_lem_6106 (γ ⊕ Fin (r + 1)) ℤ _ _ (h₀ * rename ι Q) N).2.2.2.2.2.2.1 h1 h_le_hyp_4398
    refine (Arithmetic2.V.EffectiveForm.combinatorics_graph_eq_lem_6106 (γ ⊕ Fin (r + 1)) ℤ _ _ _ N).1 ?_ h2
    have hc : (Finset.univ.filter fun i => X.W i ≠ 0).card ≤ g :=
      (Finset.card_le_univ _).trans h_step_hyp_11468
    have hn : Fintype.card (Fin P.n) ≤ g := by rw [Fintype.card_fin]; exact h_card_hyp_64
    exact witt_subspace_le_lem_790 hG g _ _ hn hc
  · rw [map_mul, map_mul]
    refine mul_ne_zero (mul_ne_zero h_step_hyp_46478 ?_) ?_
    · rw [aeval_rename, h_eq_hyp_6166]
      exact h_step_hyp_49654 _ (hX.indep.comp e.symm e.symm.injective)
    · rw [map_prod]
      exact Finset.prod_ne_zero_iff.2 fun i hi => by simpa using (Finset.mem_filter.1 hi).2
  intro F _ _ c x hspec hh V hV
  rw [map_mul, map_mul] at hh
  have hh₀ : aeval (Sum.elim c x) h₀ ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hh)
  have hQ : aeval (Sum.elim c x) (rename ι Q) ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hh)
  have hN : aeval (Sum.elim c x) N ≠ 0 := right_ne_zero_of_mul hh
  have hnz : ∀ i, X.W i ≠ 0 → Sum.elim c x i ≠ 0 := fun i hi => by
    rw [map_prod] at hN
    simpa using Finset.prod_ne_zero_iff.1 hN i (by simp [hi])
  obtain ⟨z, h_step_hyp_56860, h_le_hyp_14420⟩ := matrix_linear_exists_lem_288 F (Sum.elim c x) hspec hh₀
  have hA : ∀ i, X.W i ∈ z.A := fun i => (h_le_hyp_14420 i).1
  have zmodDef_48 : ∀ i, z.val (X.W i) = Sum.elim c x i := fun i => (h_le_hyp_14420 i).2
  have h_step_hyp_10226 : ∀ f ∈ X.matrixDef_224 deriv_sum_eq_of_coeff_lem, f ∈ z.A := fun f hf => h_step_hyp_56860 f (Finset.mem_union_left _ hf)
  have h_submodule_hyp_62 : ∀ i, (X.W i)⁻¹ ∈ z.A := fun i => h_step_hyp_10226 _ (by simp [matrixDef_224])
  have h_mem_hyp_3576 : ∀ β : X.ArtinGaloisStruct198, Arithmetic2.V.abelianHeightsDef_608 (fun a => deriv_sum_eq_of_coeff_lem a) (X.matrixDef_10 β.1 β.2.1 β.2.2) ∈ z.A :=
    fun β => h_step_hyp_10226 _ (by simp only [matrixDef_224, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]; tauto)
  have hfA : ∀ s, X.f s ∈ z.A := fun s => h_step_hyp_10226 _ (by simp [matrixDef_224])
  have h_mem_hyp_3448 : (X.f none)⁻¹ ∈ z.A := h_step_hyp_10226 _ (by simp [matrixDef_224])
  set fs : Option X.T → F := fun s => z.val (X.f s) with h_step_hyp_23298
  set artinGaloisDef_1574 : X.ArtinGaloisStruct198 → F := fun β => z.val (Arithmetic2.V.abelianHeightsDef_608 (fun a => deriv_sum_eq_of_coeff_lem a) (X.matrixDef_10 β.1 β.2.1 β.2.2))
    with h_step_hyp_48818
  have hxo : x X.o = 1 := by rw [← X.polynomial_rings_mem_lem_140 z hA h_submodule_hyp_62 zmodDef_48, hX.prop_fld_226, tensor_liouville_eq_zero_lem_2]
  have h_eq_hyp_742 : ∀ l, x l ≠ 0 → X.polynomialRingsDef_44 l ≠ 0 := fun l hl h => hl (by rw [← X.polynomial_rings_mem_lem_140 z hA h_submodule_hyp_62 zmodDef_48, h, artin_galois_eq_zero_lem_6])
  have hΛ : ∀ b, x b ≠ 0 → ∀ l ∈ X.Λ b, x l ≠ 0 := fun b hb l hl => by
    simpa using hnz (.inr l) ((hX.artin_galois_eq_lem_7100 b (h_eq_hyp_742 b hb)).1 l hl)
  have hc : ∀ j : X.U, c j ≠ 0 := fun j => by simpa using hnz (.inl j) (hX.indep.ne_zero (.inl j))
  have matrix_eq_lem_1888 : fs none ≠ 0 := (abs_ne_zero_lem z (hfA none) h_mem_hyp_3448 hX.val_fld_6020).2
  obtain ⟨a, logFinPlaceDef, h_ne_hyp_46, h_step_hyp_15650, h_step_hyp_14294⟩ := X.witt_subspace_prop_of_card_sum_lem hX.card_le hX.bounded c x hxo hΛ hc fs matrix_eq_lem_1888 artinGaloisDef_1574
    (fun b hb ε s => X.prod_eq_of_sum_lem_32 z hA h_submodule_hyp_62 zmodDef_48 hX diff_deriv_eq_lem_12 h_mem_hyp_3576 b hb ε s) V hV
  have hxA : ∀ i, P.x i ∈ z.A := fun i => by
    induction i using Fin.cases with
    | zero => exact one_mem _
    | succ k =>
      show ArtinGaloisNs2802.artinGaloisDef_62 X.W _ ∈ z.A
      unfold ArtinGaloisNs2802.artinGaloisDef_62
      split_ifs
      · exact one_mem _
      · exact hA _
  have h_eq_hyp_3418 : (fun i => z.val (P.x (IsPrimeLePred116 i))) = fun i => Sum.elim c x (ι i) := by
    funext i
    rw [hPx i, ← zmodDef_48]
    congr 1
    exact (congrFun h_eq_hyp_6166 i).symm
  have h_not_hyp_74 : ¬ Exceptional (G g₁) (fun i => z.val (P.x (IsPrimeLePred116 i))) := by
    rw [h_eq_hyp_3418]
    exact h_step_hyp_29542 _ (by rwa [aeval_rename] at hQ)
  have hframe := ((hframes F z fun f hf => h_step_hyp_56860 f (Finset.mem_union_right _ hf)).resolve_left h_not_hyp_74)
  let a' : InfinitePlace F → B := fun v => ⟨a v, fun h0 => h_ne_hyp_46 v (by simp only [artinGaloisDef_1574, h0, artin_galois_eq_zero_lem_6])⟩
  let b' : FinitePlace F → B := fun w => ⟨logFinPlaceDef w, fun h0 => h_step_hyp_15650 w (by simp only [artinGaloisDef_1574, h0, artin_galois_eq_zero_lem_6])⟩
  have h_step_hyp_41832 : Arithmetic2.V.infPlaceFinPlaceDef_4 (fun β => z.val (P.matrixDetDef_90 (u β))) (fun β i => z.val (u β i)) a' b' =
      Arithmetic2.V.infPlaceFinPlaceDef_4 artinGaloisDef_1574 (fun β => X.artinGaloisDef_1526 c x β.1 β.2.1 β.2.2) a logFinPlaceDef := by
    have hj : ∀ β : B, z.val (P.matrixDetDef_90 (u β)) = artinGaloisDef_1574 β.1 := fun β => by
      simp only [u, P, artinGaloisDef_1574]
      rw [X.polynomial_rings_eq_lem_4198]
    have hex : ∀ (w : FinitePlace F) (β : B), (∃ i, w (z.val (u β i)) ≠ 1) ↔
        ∃ a, w (X.artinGaloisDef_1526 c x β.1.1 β.1.2.1 β.1.2.2 a) ≠ 1 := fun w β => by
      have hu : ∀ i, z.val (u β i) = X.artinGaloisDef_1526 c x β.1.1 β.1.2.1 β.1.2.2 (e.symm i) := fun i =>
        X.polynomial_rings_eq_lem_6396 z hA h_submodule_hyp_62 zmodDef_48 _ _ _ _
      simp only [hu]
      constructor
      · rintro ⟨i, hi⟩
        exact ⟨e.symm i, hi⟩
      · rintro ⟨a, ha⟩
        exact ⟨e a, by rw [Equiv.symm_apply_apply]; exact ha⟩
    unfold Arithmetic2.V.infPlaceFinPlaceDef_4
    congr 1
    · exact Finset.sum_congr rfl fun v _ => by beta_reduce; rw [hj]
    · refine finsum_congr fun w => ?_
      beta_reduce
      rw [hj]
      by_cases hw : ∃ i, w (z.val (u (b' w) i)) ≠ 1
      · rw [if_pos hw, if_pos ((hex w (b' w)).1 hw)]
      · rw [if_neg hw, if_neg fun h => hw ((hex w (b' w)).2 h)]
  have h1 : Arithmetic2.V.infPlaceFinPlaceDef_4 artinGaloisDef_1574 (fun β => X.artinGaloisDef_1526 c x β.1 β.2.1 β.2.2) a logFinPlaceDef ≤
      1 / ((g₁ : ℝ) + 1) * logHeight (fun i => z.val (P.x i)) +
        G (g₁ + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) :=
    h_step_hyp_41832.symm.trans_le (hframe a' b')
  have h_step_hyp_714 : Specialises P.x (fun i => z.val (P.x i)) := fun f hf => by
    exact (mvpoly_poly_mem_lem_304 z P.x hxA f).2.symm.trans ((congrArg z.val hf).trans (artin_galois_eq_zero_lem_6 z))
  have h_not_hyp_30 : ¬ Exceptional (G m) ((fun i => z.val (P.x i)) ∘ IsPrimeLePred116) := fun hex =>
    h_not_hyp_74 (abelian_heights_prop_lem_178 (hG.1 h_le_hyp_4232) hex)
  have h2 := (h_step_hyp_7254 F (fun i => z.val (P.x i)) h_step_hyp_714).resolve_left h_not_hyp_30
  have h_mem_hyp_1214 : ∀ i, X.submoduleDef_2 hX deriv_sum_eq_of_coeff_lem i ∈ z.A := fun i => by
    induction i using Fin.cases with
    | zero => exact one_mem _
    | succ k =>
      rw [h_step_hyp_34196]
      generalize e.symm k = a
      rcases a with j | t
      · exact hA _
      · show X.f (some t) / X.f none ∈ z.A
        rw [div_eq_mul_inv]
        exact mul_mem (hfA _) h_mem_hyp_3448
  have hqs : qs ∈ z.A := by
    have h : qs = aeval P.x (mvpolyPolyIdealDef_138 0) := (mul_one qs).symm.trans (hps 0).2
    rw [h]
    exact (mvpoly_poly_mem_lem_304 z P.x hxA _).1
  have h_eq_hyp_8600 : (fun i => aeval (fun i => z.val (P.x i)) (mvpolyPolyIdealDef_138 i)) = z.val qs • fun i => z.val (X.submoduleDef_2 hX deriv_sum_eq_of_coeff_lem i) := by
    funext i
    rw [Pi.smul_apply, smul_eq_mul, ← artin_galois_mem_lem_24 z hqs (h_mem_hyp_1214 i)]
    exact (mvpoly_poly_mem_lem_304 z P.x hxA _).2.symm.trans (congrArg z.val (hps i).2.symm)
  have h_log_height_hyp_74 : logHeight (fun i => aeval (fun i => z.val (P.x i)) (mvpolyPolyIdealDef_138 i)) ≤
      logHeight fun i => z.val (X.submoduleDef_2 hX deriv_sum_eq_of_coeff_lem i) := by
    rw [h_eq_hyp_8600]
    by_cases polynomial_rings_eq_lem_1442 : z.val qs = 0
    · rw [polynomial_rings_eq_lem_1442, zero_smul, logHeight_zero]
      exact logHeight_nonneg _
    · rw [logHeight_smul_eq_logHeight _ polynomial_rings_eq_lem_1442]
  have hk : ∀ k : Fin P.n, logHeight₁ (z.val (X.submoduleDef_2 hX deriv_sum_eq_of_coeff_lem k.succ)) =
      Sum.elim (fun j : X.U => logHeight₁ (c j)) (fun t : X.T => logHeight₁ (fs (some t) / fs none)) (e.symm k) := by
    intro k
    rw [h_step_hyp_34196]
    generalize e.symm k = a
    rcases a with j | t
    · exact congrArg logHeight₁ (zmodDef_48 (.inl j))
    · show logHeight₁ (z.val (X.f (some t) / X.f none)) = logHeight₁ (fs (some t) / fs none)
      rw [div_eq_mul_inv, artin_galois_mem_lem_24 z (hfA _) h_mem_hyp_3448, (abs_ne_zero_lem z (hfA none) h_mem_hyp_3448 hX.val_fld_6020).1, ← div_eq_mul_inv]
  have hsum : logHeight (fun i => z.val (X.submoduleDef_2 hX deriv_sum_eq_of_coeff_lem i)) ≤
      ∑ j, logHeight₁ (c j) + (X.T.card : ℝ) * logHeight fs := by
    refine (Arithmetic2.V.PolynomialRingsNs496.log_height_sum_le_lem_16 _).trans ?_
    have mvpoly_poly_supp_mem_lem_114 : ∑ k : Fin P.n, Sum.elim (fun j : X.U => logHeight₁ (c j))
        (fun t : X.T => logHeight₁ (fs (some t) / fs none)) (e.symm k) =
        ∑ a : X.U ⊕ X.T, Sum.elim (fun j : X.U => logHeight₁ (c j))
          (fun t : X.T => logHeight₁ (fs (some t) / fs none)) a := e.symm.sum_comp _
    rw [Fin.sum_univ_succ, Finset.sum_congr rfl fun k _ => hk k, mvpoly_poly_supp_mem_lem_114, Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr]
    have h0 : logHeight₁ (z.val (X.submoduleDef_2 hX deriv_sum_eq_of_coeff_lem 0)) = 0 :=
      (congrArg logHeight₁ (tensor_liouville_eq_zero_lem_2 z)).trans logHeight₁_one
    rw [h0, zero_add]
    gcongr
    · rw [Finset.sum_coe_sort X.U fun j => logHeight₁ (c j)]
      exact Finset.sum_le_univ_sum_of_nonneg fun j => zero_le_logHeight₁ _
    · have hle : ∀ t : X.T, logHeight₁ (fs (some t) / fs none) ≤ logHeight fs := fun t => by
        rw [logHeight₁_div_eq_logHeight]
        have norm_le_lem_26 : (![fs (some t), fs none] : Fin 2 → F) = fs ∘ ![some t, none] := by
          funext i
          fin_cases i <;> rfl
        rw [norm_le_lem_26]
        exact logHeight_comp_le _ _
      refine (Finset.sum_le_sum fun t _ => hle t).trans ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
  have hxy : logHeight x ≤ logHeight fun i => z.val (P.x i) := by
    refine log_height_le_lem_52 x _ (fun l => (Fintype.equivFin (γ ⊕ Fin (r + 1)) (.inr l)).succ) fun l hl => ?_
    have hW : X.W (.inr l) ≠ 0 := h_eq_hyp_742 l hl
    show x l = z.val (X.combinatorics_graph_eq_of_finrank_lem ((Fintype.equivFin (γ ⊕ Fin (r + 1))) (Sum.inr l)).succ)
    simp only [combinatorics_graph_eq_of_finrank_lem, ArtinGaloisNs2802.cardDef_42, Fin.cons_succ, Equiv.symm_apply_apply,
      ArtinGaloisNs2802.artinGaloisDef_62, if_neg hW]
    rw [zmodDef_48]
    rfl
  set d : ℝ := (finrank ℚ F : ℝ) with hd
  set L : ℝ := 1 + Real.log |(discr F : ℝ)| with h_log_abs_hyp_20
  set Hc : ℝ := ∑ j, logHeight₁ (c j) with h_ne_zero_hyp_124
  set tensorLiouvilleDef_40 : ℝ := ∑ u ∈ V, Real.log (Ideal.absNorm u.maximalIdeal.asIdeal) with hVs
  set Y : ℝ := logHeight fun i => z.val (P.x i) with h_step_hyp_54166
  set Φ : ℝ := logHeight fs with h_step_hyp_9482
  set A : ℝ := (G m : ℝ) with h_step_hyp_60346
  set t : ℝ := (X.T.card : ℝ) with h_step_hyp_45322
  set S₁ : ℝ := (G (g₁ + finrank ℚ F) : ℝ) with hS₁
  set S₂ : ℝ := ((g : ℝ) + 3) ^ 3 with hS₂
  have core_arithmetic_exists_lem_828 : 0 ≤ d := Nat.cast_nonneg _
  have val_fld_5668 : 1 ≤ L := by
    have h1 : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero F)
    linarith [Real.log_nonneg h1]
  have h_le_hyp_8412 : 0 ≤ Hc := Finset.sum_nonneg fun j _ => zero_le_logHeight₁ _
  have h_le_hyp_5032 : 0 ≤ tensorLiouvilleDef_40 := Finset.sum_nonneg fun u _ => Real.log_natCast_nonneg _
  have h_ne_zero_hyp_1368 : 0 ≤ A := Nat.cast_nonneg _
  have matrix_linear_exists_lem_1318 : 0 ≤ t := Nat.cast_nonneg _
  have h_le_hyp_6050 : 1 ≤ S₂ := one_le_pow₀ (by linarith [(Nat.cast_nonneg g : (0 : ℝ) ≤ g)])
  have hY : Y ≤ A * (d + Hc + t * Φ) := by
    have h3 := h_log_height_hyp_74.trans hsum
    calc Y ≤ A * (d + logHeight (fun i => aeval (fun i => z.val (P.x i)) (mvpolyPolyIdealDef_138 i))) := h2
      _ ≤ A * (d + (Hc + t * Φ)) := by gcongr
      _ = A * (d + Hc + t * Φ) := by ring
  have hΦ : Φ ≤ 1 / ((g₁ : ℝ) + 1) * Y + S₁ * L + S₂ * d + S₂ * Hc + tensorLiouvilleDef_40 := by
    have hsq : ((g : ℝ) + 3) ^ 2 * Hc ≤ S₂ * Hc :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith [(Nat.cast_nonneg g : (0 : ℝ) ≤ g)])
        (by norm_num)) h_le_hyp_8412
    linarith [h_step_hyp_14294, h1]
  have h_step_hyp_8726 : X.T.card ≤ G m := by
    have h1 : X.T.card ≤ r + 1 := (Finset.card_le_univ _).trans (by simp)
    have h2' : r + 1 ≤ g := by have := hX.card_le; omega
    have h3 : g ≤ m := hmono 0 40 g g (by norm_num) le_rfl
    have h4 : m ≤ G m := hmono 0 1 m m (by norm_num) le_rfl
    omega
  have log_height_abs_le_lem : 2 * G m * X.T.card ≤ g₁ := by
    have h_measurable_hyp_90 : G m ≤ G^[1] m := le_rfl
    have h_le_hyp_4158 := (h_step_hyp_16020 1 m _ _ h_measurable_hyp_90 h_measurable_hyp_90).1
    have h_step_hyp_13280 : G m ≤ G^[2] m := hmono 1 2 m m (by norm_num) le_rfl
    have h3 := (h_step_hyp_16020 2 m _ _ h_le_hyp_4158 h_step_hyp_13280).2.1
    calc 2 * G m * X.T.card ≤ (G m + G m) * G m := by rw [two_mul]; exact Nat.mul_le_mul_left _ h_step_hyp_8726
      _ ≤ G^[2 + 1] m := h3
  have h_step_hyp_47216 : A * t * (1 / ((g₁ : ℝ) + 1)) ≤ 1 / 2 := by
    have hc : (2 : ℝ) * A * t ≤ (g₁ : ℝ) + 1 := by
      have : ((2 * G m * X.T.card : ℕ) : ℝ) ≤ g₁ := by exact_mod_cast log_height_abs_le_lem
      push_cast at this
      linarith
    rw [mul_one_div, div_le_iff₀ (by positivity)]
    linarith
  have hab := witt_subspace_le_lem_306 h_ne_zero_hyp_1368 matrix_linear_exists_lem_1318 h_step_hyp_47216 (logHeight_nonneg _) hY hΦ hxy
  obtain ⟨val_fld_5610, val_fld_1540⟩ := constants_2 hG g (finrank ℚ F) X.T.card (by
    have h1 : X.T.card ≤ r + 1 := (Finset.card_le_univ _).trans (by simp)
    have := hX.card_le; omega)
  have h_le_hyp_4306 : 2 * A + 2 * A * t * S₂ ≤ (G^[60] g : ℝ) := by
    have := (Nat.cast_le (α := ℝ)).2 val_fld_5610
    push_cast at this
    simpa [h_step_hyp_60346, h_step_hyp_45322, hS₂, hm, IsCardLePred44] using this
  have h_le_hyp_10172 : 2 * A * d + 2 * A * t * S₁ + 2 * A * t * S₂ * d ≤ (G^[60] (g + finrank ℚ F) : ℝ) := by
    have := (Nat.cast_le (α := ℝ)).2 val_fld_1540
    push_cast at this
    simpa [h_step_hyp_60346, h_step_hyp_45322, hS₂, hS₁, hd, hm, hg₁, IsCardLePred44] using this
  have e1 : 2 * A * (d + Hc + t * (S₁ * L + S₂ * d + S₂ * Hc + tensorLiouvilleDef_40)) =
      (2 * A + 2 * A * t * S₂) * Hc + 2 * A * t * tensorLiouvilleDef_40 + (2 * A * d + 2 * A * t * S₂ * d) + 2 * A * t * S₁ * L := by
    ring
  have linear_recurrence_eq_lem_486 : 2 * A * t * tensorLiouvilleDef_40 ≤ (2 * A + 2 * A * t * S₂) * tensorLiouvilleDef_40 := by
    have h_step_hyp_11182 : 0 ≤ 2 * A * t := mul_nonneg (mul_nonneg (by norm_num) h_ne_zero_hyp_1368) matrix_linear_exists_lem_1318
    have hle : 2 * A * t * 1 ≤ 2 * A * t * S₂ := mul_le_mul_of_nonneg_left h_le_hyp_6050 h_step_hyp_11182
    have : 2 * A * t ≤ 2 * A + 2 * A * t * S₂ := by linarith
    exact mul_le_mul_of_nonneg_right this h_le_hyp_5032
  have linear_recurrence_eq_lem_500 : 2 * A * d + 2 * A * t * S₂ * d ≤ (2 * A * d + 2 * A * t * S₂ * d) * L :=
    le_mul_of_one_le_right (add_nonneg (mul_nonneg (mul_nonneg (by norm_num) h_ne_zero_hyp_1368) core_arithmetic_exists_lem_828)
      (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) h_ne_zero_hyp_1368) matrix_linear_exists_lem_1318) (by linarith)) core_arithmetic_exists_lem_828)) val_fld_5668
  have linear_recurrence_eq_lem_320 : (2 * A + 2 * A * t * S₂) * (tensorLiouvilleDef_40 + Hc) ≤ (G^[60] g : ℝ) * (tensorLiouvilleDef_40 + Hc) :=
    mul_le_mul_of_nonneg_right h_le_hyp_4306 (add_nonneg h_le_hyp_5032 h_le_hyp_8412)
  have linear_recurrence_eq_lem_844 : (2 * A * d + 2 * A * t * S₁ + 2 * A * t * S₂ * d) * L ≤ (G^[60] (g + finrank ℚ F) : ℝ) * L :=
    mul_le_mul_of_nonneg_right h_le_hyp_10172 (by linarith)
  calc logHeight x ≤ 2 * A * (d + Hc + t * (S₁ * L + S₂ * d + S₂ * Hc + tensorLiouvilleDef_40)) := hab
    _ ≤ (G^[60] g : ℝ) * (tensorLiouvilleDef_40 + Hc) + (G^[60] (g + finrank ℚ F) : ℝ) * L := by
      have e2 : (2 * A + 2 * A * t * S₂) * (tensorLiouvilleDef_40 + Hc) = (2 * A + 2 * A * t * S₂) * Hc + (2 * A + 2 * A * t * S₂) * tensorLiouvilleDef_40 := by
        ring
      have matrix_linear_eq_lem_9940 : (2 * A * d + 2 * A * t * S₁ + 2 * A * t * S₂ * d) * L =
          (2 * A * d + 2 * A * t * S₂ * d) * L + 2 * A * t * S₁ * L := by
        ring
      rw [e1]
      linarith [linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320, linear_recurrence_eq_lem_844, e2, matrix_linear_eq_lem_9940]

end Corollaries.LogCotangent.WittSubspaceNs874.AbelianHeightsStateNs
