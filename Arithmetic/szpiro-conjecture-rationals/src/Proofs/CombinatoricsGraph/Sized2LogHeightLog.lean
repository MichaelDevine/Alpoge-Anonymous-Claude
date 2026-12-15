module
public import Proofs.ArtinGalois.LocMvpolyPolyPrime
public import Proofs.CombinatoricsGraph.LocCoreArithmeticNs3732
public import Proofs.CombinatoricsGraph.ConvexMeasureNs2232EvalArtinGaloisEq
public import Proofs.AbelianHeights.LocMvpolyPolySupp

@[expose] public section

open scoped BigOperators
noncomputable section
namespace Arithmetic2.WittSubspaceWeightNs10.Loc.Sized2
open Polynomial NumberField IsDedekindDomain Arithmetic2.WittSubspaceWeightNs10.Core ConvexMeasureNs2232

def IsLogHeightLogExpExistsPred {γ ι : Type} (m a : (MvPolynomial (γ ⊕ ι) ℤ)[X]) (k e : ℕ) : Prop :=
  ∀ (J : ℝ) (c : γ → ℤ) (t : ι → ℚ), 1 ≤ J → (∀ g, artinGaloisDef (c g) ≤ J) → (∀ l, Height.logHeight₁ (t l) ≤ k * J) →
    ∃ V : ℕ, 0 < V ∧ Real.log V ≤ e * J ∧ ∀ (L : Type) [Field L] [NumberField L] (x : L),
      zmodDef_250 c (fun l => (t l : L)) x m = 0 → IsIntegral ℤ (V * zmodDef_250 c (fun l => (t l : L)) x a) ∧
        house (V * zmodDef_250 c (fun l => (t l : L)) x a) ≤ Real.exp (e * J)

def IsMvpolyPolyCardLePred6 (G : ℕ) : ℕ := IsLogHeightExpCardLePred G G G G G (2 ^ G) (2 ^ G)

theorem combinatorics_graph_prop_of_mvpoly_poly_lem_168 {γ ι : Type} [Fintype γ] [Fintype ι] {m a : (MvPolynomial (γ ⊕ ι) ℤ)[X]} {k G : ℕ} (hm : m.Monic)
    (h₁ : WittSubspaceNs38.PolynomialRingsNs1488 G m) (h₂ : WittSubspaceNs38.PolynomialRingsNs1488 G a) (hk : k ≤ G) (hι : Fintype.card ι ≤ G) :
    IsLogHeightLogExpExistsPred m a k (IsMvpolyPolyCardLePred6 G) := by
  intro J c t matrix_eq_zero_lem_168 hc ht
  obtain ⟨V, h0, hl, h⟩ := log_card_le_of_mvpoly_poly_lem_2 γ ι m a k G (2 ^ G) (2 ^ G) hm (fun i => (h₁.2 i).1) (fun i => (h₂.2 i).1)
    (fun i => (h₁.2 i).2) (fun i => (h₂.2 i).2) J c t matrix_eq_zero_lem_168 hc ht
  have le : (IsLogHeightExpCardLePred (Fintype.card ι) k G m.natDegree a.natDegree (2 ^ G) (2 ^ G) : ℝ) * J ≤ IsMvpolyPolyCardLePred6 G * J := by
    refine mul_le_mul_of_nonneg_right (Nat.cast_le.2 ?_) (zero_le_one.trans matrix_eq_zero_lem_168)
    have := h₁.1
    have := h₂.1
    unfold IsMvpolyPolyCardLePred6 IsLogHeightExpCardLePred
    gcongr
  exact ⟨V, h0, hl.trans le, fun L _ _ x hx => ⟨(h L x hx).1, (h L x hx).2.trans (Real.exp_le_exp.2 le)⟩⟩

theorem combinatorics_graph_prop_lem_302 (hNB : FinrankLogExpStruct) (h_step_hyp_840 : PadicValStruct) {γ σ ν η ζ φ : Type} [Fintype η] [Fintype ζ]
    (𝒜 : WittSubspaceNs1056 γ (σ ⊕ ν) η ζ φ) (δ k : ℕ) (g : φ) {zmodDef_180 coreArithmeticDef_430 eB E e : ℕ} {zmodDef_270 : η → ℕ} {coreArithmeticDef_1016 eZ : ζ → ℕ}
    (hX : IsLogHeightLogExpExistsPred 𝒜.W X k zmodDef_180) (hD : IsLogHeightLogExpExistsPred 𝒜.W (C 𝒜.D) k coreArithmeticDef_430) (hB : IsLogHeightLogExpExistsPred 𝒜.W (𝒜.be g) k eB)
    (hY : ∀ j, IsLogHeightLogExpExistsPred 𝒜.W (𝒜.y g j) k (zmodDef_270 j)) (hR : ∀ i, IsLogHeightLogExpExistsPred (𝒜.witt_subspace_eq_lem_2366 g i) X k (coreArithmeticDef_1016 i))
    (IsConvexMeasureExistsPred82 : ∀ i, IsLogHeightLogExpExistsPred (𝒜.witt_subspace_eq_lem_2366 g i) (𝒜.submoduleDef_176 g i) k (eZ i)) (hE : E = zmodDef_180 + coreArithmeticDef_430 + eB + ∑ j, zmodDef_270 j + ∑ i, coreArithmeticDef_1016 i + ∑ i, eZ i)
    (he : E + (3 + δ ^ 2 + Fintype.card ζ * δ ^ 2) * δ * (E + 1) ≤ e) : IsGaloisLogCardExistsPred 𝒜 δ k g e := by
  classical
  intro J c t L _ _ _ ϑ matrix_linear_exists_lem_288
  obtain ⟨matrix_eq_zero_lem_168, hc, ht⟩ := matrix_linear_exists_lem_288.size
  obtain ⟨h_step_hyp_29146, hWs, h_step_hyp_21860, val_fld_2606⟩ := matrix_linear_exists_lem_288.field
  obtain ⟨h_step_hyp_908, hD0, hsep⟩ := matrix_linear_exists_lem_288.conjecture_proved_entry
  have hfin : Module.finrank ℚ L ≤ δ := by rw [← IsGalois.card_aut_eq_finrank ℚ L]; exact h_step_hyp_29146
  have h_lt_hyp_1466 : (0 : ℝ) ≤ J := by linarith
  obtain ⟨VX, h_step_hyp_62930, h_step_hyp_30460, h_le_hyp_10942⟩ := hX J c t matrix_eq_zero_lem_168 hc ht
  obtain ⟨matrix_linear_prop_of_sum_lem_66, h_discr_ne_zero_hyp, h_step_hyp_46346, h_step_hyp_26468⟩ := hD J c t matrix_eq_zero_lem_168 hc ht
  obtain ⟨convexMeasureDef_164, h_step_hyp_3544, h_step_hyp_35084, h_step_hyp_14024⟩ := hB J c t matrix_eq_zero_lem_168 hc ht
  choose h_step_hyp_31716 h_step_hyp_32738 h_step_hyp_39208 h_le_hyp_1582 using fun j => hY j J c t matrix_eq_zero_lem_168 hc ht
  choose h_eq_hyp_4914 h_step_hyp_56338 h_step_hyp_42258 h_step_hyp_47260 using fun i => hR i J c t matrix_eq_zero_lem_168 hc ht
  choose h_step_hyp_37640 h_step_hyp_28056 h_step_hyp_42974 h_step_hyp_43244 using fun i => IsConvexMeasureExistsPred82 i J c t matrix_eq_zero_lem_168 hc ht
  have h_finrank_le_hyp_120 : mvpolyPolyDef_454 c (WittSubspaceNs1056.IsConvexMeasureExistsPred2 t L) 𝒜.D = ((mvpolyPolyDef_454 c t 𝒜.D : ℚ) : L) := witt_subspace_eq_of_mvpoly_poly_lem_412 c t 𝒜.D
  have h_eq_hyp_350 : ((mvpolyPolyDef_454 c t 𝒜.D : ℚ) : L) ≠ 0 := Rat.cast_ne_zero.2 hD0
  have iX : ∀ y : L, zmodDef_250 c (WittSubspaceNs1056.IsConvexMeasureExistsPred2 t L) y 𝒜.W = 0 →
      IsIntegral ℤ ((VX : L) * y) ∧ house ((VX : L) * y) ≤ Real.exp (zmodDef_180 * J) := by
    intro y hy
    have h := h_le_hyp_10942 L y hy
    rwa [show zmodDef_250 c (fun l => (t l : L)) y (X : (MvPolynomial (γ ⊕ (σ ⊕ ν)) ℤ)[X]) = y from eval₂_X _ _] at h
  have iR : ∀ i (y : L), zmodDef_250 c (WittSubspaceNs1056.IsConvexMeasureExistsPred2 t L) y (𝒜.witt_subspace_eq_lem_2366 g i) = 0 →
      IsIntegral ℤ ((h_eq_hyp_4914 i : L) * y) ∧ house ((h_eq_hyp_4914 i : L) * y) ≤ Real.exp (coreArithmeticDef_1016 i * J) := by
    intro i y hy
    have h := h_step_hyp_47260 i L y hy
    rwa [show zmodDef_250 c (fun l => (t l : L)) y (X : (MvPolynomial (γ ⊕ (σ ⊕ ν)) ℤ)[X]) = y from eval₂_X _ _] at h
  have tensorLiouvilleDef_188 : IsIntegral ℤ ((matrix_linear_prop_of_sum_lem_66 : L) * ((mvpolyPolyDef_454 c t 𝒜.D : ℚ) : L)) ∧
      house ((matrix_linear_prop_of_sum_lem_66 : L) * ((mvpolyPolyDef_454 c t 𝒜.D : ℚ) : L)) ≤ Real.exp (coreArithmeticDef_430 * J) := by
    have h := h_step_hyp_26468 L ϑ val_fld_2606
    rwa [show zmodDef_250 c (fun l => (t l : L)) ϑ (C 𝒜.D) = ((mvpolyPolyDef_454 c t 𝒜.D : ℚ) : L) from
      (eval₂_C _ _).trans (witt_subspace_eq_of_mvpoly_poly_lem_412 c t 𝒜.D)] at h
  obtain ⟨ArtinGaloisNs444, h_step_hyp_48220⟩ : ∃ P : L[X], P = 𝒜.W.map (mvpolyPolyDef_454 c (WittSubspaceNs1056.IsConvexMeasureExistsPred2 t L)) := ⟨_, rfl⟩
  obtain ⟨PolynomialRingsRingNs, h_eq_hyp_5400⟩ : ∃ P : ζ → L[X], P = fun i => (𝒜.witt_subspace_eq_lem_2366 g i).map (mvpolyPolyDef_454 c (WittSubspaceNs1056.IsConvexMeasureExistsPred2 t L)) := ⟨_, rfl⟩
  have h_step_hyp_24494 : ArtinGaloisNs444.Monic := by rw [h_step_hyp_48220]; exact 𝒜.monic.1.map _
  have h_step_hyp_6960 : ∀ i, (PolynomialRingsRingNs i).Monic := fun i => by rw [h_eq_hyp_5400]; exact (𝒜.monic.2 g i).map _
  have h_step_hyp_35648 : ArtinGaloisNs444.Splits := by rw [h_step_hyp_48220]; exact hWs
  have h_step_hyp_36738 : ∀ i, (PolynomialRingsRingNs i).Splits := fun i => by rw [h_eq_hyp_5400]; exact h_step_hyp_21860 g i
  have h_iff_hyp_54 : ∀ y, y ∈ ArtinGaloisNs444.roots ↔ zmodDef_250 c (WittSubspaceNs1056.IsConvexMeasureExistsPred2 t L) y 𝒜.W = 0 := by
    intro y; rw [mem_roots h_step_hyp_24494.ne_zero, IsRoot.def, h_step_hyp_48220, eval_map]; rfl
  have h_mem_hyp_1104 : ∀ i y, y ∈ (PolynomialRingsRingNs i).roots ↔ zmodDef_250 c (WittSubspaceNs1056.IsConvexMeasureExistsPred2 t L) y (𝒜.witt_subspace_eq_lem_2366 g i) = 0 := by
    intro i y; rw [mem_roots (h_step_hyp_6960 i).ne_zero, IsRoot.def, h_eq_hyp_5400, eval_map]; rfl
  have h_step_hyp_19540 : IsUnit (mvpolyPolyDef_454 c (WittSubspaceNs1056.IsConvexMeasureExistsPred2 t L) 𝒜.D) := by rw [h_finrank_le_hyp_120]; exact isUnit_iff_ne_zero.2 h_eq_hyp_350
  have h_step_hyp_23776 : ArtinGaloisNs444.roots.Nodup := by
    refine combinatorics_graph_prop_of_deriv_lem h_step_hyp_24494.ne_zero fun y hy => ?_
    have hy' : zmodDef_250 c (WittSubspaceNs1056.IsConvexMeasureExistsPred2 t L) y 𝒜.W = 0 := (h_iff_hyp_54 y).1 ((mem_roots h_step_hyp_24494.ne_zero).2 hy)
    rw [h_step_hyp_48220, derivative_map, eval_map]
    exact ((h_step_hyp_908 L (WittSubspaceNs1056.IsConvexMeasureExistsPred2 t L) y h_step_hyp_19540 hy').1).ne_zero
  have h_step_hyp_27796 : ∀ i, (PolynomialRingsRingNs i).roots.Nodup := by
    intro i
    refine nodup_roots ?_
    have h := Polynomial.Separable.map (f := algebraMap ℚ L) (hsep g i)
    rw [combinatorics_graph_eq_of_mvpoly_poly_lem_54] at h
    rw [h_eq_hyp_5400]; exact h
  obtain ⟨A, hA⟩ : ∃ s : Finset L, s = ArtinGaloisNs444.roots.toFinset := ⟨_, rfl⟩
  obtain ⟨artinGaloisDef_162, h_step_hyp_53932⟩ : ∃ s : ζ → Finset L, s = fun i => (PolynomialRingsRingNs i).roots.toFinset := ⟨_, rfl⟩
  have h_iff_hyp_24 : ∀ y, y ∈ A ↔ zmodDef_250 c (WittSubspaceNs1056.IsConvexMeasureExistsPred2 t L) y 𝒜.W = 0 := by
    intro y; simp only [hA, Multiset.mem_toFinset, h_iff_hyp_54]
  have h_step_hyp_30336 : ∀ i y, y ∈ artinGaloisDef_162 i ↔ zmodDef_250 c (WittSubspaceNs1056.IsConvexMeasureExistsPred2 t L) y (𝒜.witt_subspace_eq_lem_2366 g i) = 0 := by
    intro i y; simp only [h_step_hyp_53932, Multiset.mem_toFinset, h_mem_hyp_1104]
  have h_card_lt_hyp_8 : Fintype.card A ≤ δ := by
    rw [Fintype.card_coe, hA]
    refine (card_nat_deg_val_le_lem ArtinGaloisNs444).trans ?_
    rw [h_step_hyp_48220]; exact natDegree_map_le.trans matrix_linear_exists_lem_288.deg.1
  have h_card_hyp_162 : ∀ i, Fintype.card (artinGaloisDef_162 i) ≤ δ := by
    intro i
    rw [Fintype.card_coe, h_step_hyp_53932]
    refine (card_nat_deg_val_le_lem (PolynomialRingsRingNs i)).trans ?_
    rw [h_eq_hyp_5400]; exact natDegree_map_le.trans (matrix_linear_exists_lem_288.deg.2 g i)
  have h_le_hyp_11588 : ∀ i (a : A), zmodDef_250 c (WittSubspaceNs1056.IsConvexMeasureExistsPred2 t L) (a : L) (𝒜.mvpolyPolyDef_720 g i) ∈ artinGaloisDef_162 i := fun i a =>
    (h_step_hyp_30336 i _).2 ((h_step_hyp_908 L (WittSubspaceNs1056.IsConvexMeasureExistsPred2 t L) a h_step_hyp_19540 ((h_iff_hyp_24 a).1 a.2)).2 g i)
  obtain ⟨S, h_step_hyp_24688, h_step_hyp_23688⟩ : ∃ S : (artinGaloisDef_318 𝒜 g c t).ConvexMeasureNs1308 (algebraMap ℚ L) A (fun i => artinGaloisDef_162 i),
      (∀ a, S.Θ a = a) ∧ (∀ i σ', S.ρ i σ' = σ') := by
    refine ⟨⟨(fun a => (a : L)), (fun i σ' => (σ' : L)), (fun i a => ⟨_, h_le_hyp_11588 i a⟩),
      ⟨Subtype.val_injective, fun i => Subtype.val_injective⟩, ⟨?_, fun i => ?_⟩,
      (fun i a => artin_galois_eq_of_mvpoly_poly_lem_292 c t (𝒜.mvpolyPolyDef_720 g i) (a : L))⟩, fun _ => rfl, fun _ _ => rfl⟩
    · exact ((combinatorics_graph_eq_of_mvpoly_poly_lem_54 c t 𝒜.W).trans h_step_hyp_48220.symm).trans (by subst hA; exact combinatorics_graph_prop_of_prod_lem h_step_hyp_24494 h_step_hyp_35648 h_step_hyp_23776)
    · exact ((combinatorics_graph_eq_of_mvpoly_poly_lem_54 c t (𝒜.witt_subspace_eq_lem_2366 g i)).trans (congrFun h_eq_hyp_5400 i).symm).trans
        (by subst h_step_hyp_53932; exact combinatorics_graph_prop_of_prod_lem (h_step_hyp_6960 i) (h_step_hyp_36738 i) (h_step_hyp_27796 i))
  obtain ⟨H, hH⟩ : ∃ H : ℝ, H = ((E : ℝ) + 1) * J := ⟨_, rfl⟩
  have h_ne_zero_hyp_280 : 0 ≤ H := by rw [hH]; exact mul_nonneg (by positivity) h_lt_hyp_1466
  have hK0 : 0 ≤ (δ : ℝ) * H := mul_nonneg (Nat.cast_nonneg _) h_ne_zero_hyp_280
  have h_le_hyp_12090 : ∀ a : ℕ, a ≤ E → (a : ℝ) * J ≤ E * J := fun a ha =>
    mul_le_mul_of_nonneg_right (by exact_mod_cast ha) h_lt_hyp_1466
  have h_step_hyp_53318 : ∀ a : ℕ, a ≤ E → Real.exp (a * J) + Real.exp (a * J) ≤ Real.exp H := by
    intro a ha
    have h2 : (2 : ℝ) ≤ Real.exp J := by linarith [Real.add_one_le_exp J]
    have h3 : Real.exp (a * J) * Real.exp J ≤ Real.exp H := by
      rw [← Real.exp_add, Real.exp_le_exp, hH]; linarith [h_le_hyp_12090 a ha]
    nlinarith [Real.exp_pos (a * J)]
  have h_step_hyp_32858 : ∀ a : ℕ, a ≤ E → Real.exp (a * J) ≤ Real.exp H := fun a ha =>
    le_trans (by linarith [Real.exp_pos (a * J)]) (h_step_hyp_53318 a ha)
  have hYE : ∀ j, zmodDef_270 j + coreArithmeticDef_430 ≤ E := fun j => by
    have h : zmodDef_270 j ≤ ∑ j, zmodDef_270 j := Finset.single_le_sum (fun j _ => Nat.zero_le _) (Finset.mem_univ j)
    omega
  have hRE : ∀ i, coreArithmeticDef_1016 i ≤ E := fun i => by
    have h : coreArithmeticDef_1016 i ≤ ∑ i, coreArithmeticDef_1016 i := Finset.single_le_sum (fun i _ => Nat.zero_le _) (Finset.mem_univ i)
    omega
  have h_step_hyp_29334 : ∀ i, eZ i + coreArithmeticDef_430 ≤ E := fun i => by
    have h : eZ i ≤ ∑ i, eZ i := Finset.single_le_sum (fun i _ => Nat.zero_le _) (Finset.mem_univ i)
    omega
  have h_mem_hyp_2742 : ∀ p : A × A, ∃ N : ℕ, 0 < N ∧ Real.log N ≤ δ * H ∧ (p.1 ≠ p.2 →
      IsIntegral ℤ ((N : L) / ((VX : L) * ((p.1 : L) - p.2))) ∧
      ∀ τ : L →+* ℂ, Real.exp (-(δ * H)) ≤ ‖τ ((VX : L) * ((p.1 : L) - p.2))‖) := by
    intro p
    by_cases hp : p.1 = p.2
    · exact ⟨1, one_pos, by rw [Nat.cast_one, Real.log_one]; exact hK0, fun h => absurd hp h⟩
    · have h1 := iX p.1 ((h_iff_hyp_24 _).1 p.1.2)
      have h2 := iX p.2 ((h_iff_hyp_24 _).1 p.2.2)
      have hint : IsIntegral ℤ ((VX : L) * ((p.1 : L) - p.2)) := by rw [mul_sub]; exact h1.1.sub h2.1
      have coeff_ne_zero_of_val_lem : (VX : L) * ((p.1 : L) - p.2) ≠ 0 :=
        mul_ne_zero (Nat.cast_ne_zero.2 h_step_hyp_62930.ne') (sub_ne_zero.2 fun h => hp (Subtype.ext h))
      have h_le_hyp_1424 : house ((VX : L) * ((p.1 : L) - p.2)) ≤ Real.exp H := by
        refine witt_subspace_le_of_inf_place_lem_12 (Real.exp_pos _).le fun φ => ?_
        rw [mul_sub, map_sub]
        refine (norm_sub_le _ _).trans ((add_le_add ((finrank_norm_le_lem_2 _ φ).trans h1.2)
          ((finrank_norm_le_lem_2 _ φ).trans h2.2)).trans (h_step_hyp_53318 zmodDef_180 (by omega)))
      obtain ⟨N, val_fld_4070, h_eq_hyp_2344, h_step_hyp_28792, h_lt_hyp_1890⟩ := hNB L δ _ H hfin hint coeff_ne_zero_of_val_lem h_ne_zero_hyp_280 h_le_hyp_1424
      exact ⟨N, val_fld_4070, h_eq_hyp_2344, fun _ => ⟨h_step_hyp_28792, h_lt_hyp_1890⟩⟩
  choose CombinatoricsGraphGenNs h_ideal_norm_ideal_ne_zero_hyp_4 h_step_hyp_18362 h_mem_hyp_2742 using h_mem_hyp_2742
  have h_le_hyp_11796 : ∀ i (p : artinGaloisDef_162 i × artinGaloisDef_162 i), ∃ N : ℕ, 0 < N ∧ Real.log N ≤ δ * H ∧ (p.1 ≠ p.2 →
      IsIntegral ℤ ((N : L) / ((h_eq_hyp_4914 i : L) * ((p.1 : L) - p.2))) ∧
      ∀ τ : L →+* ℂ, Real.exp (-(δ * H)) ≤ ‖τ ((h_eq_hyp_4914 i : L) * ((p.1 : L) - p.2))‖) := by
    intro i p
    by_cases hp : p.1 = p.2
    · exact ⟨1, one_pos, by rw [Nat.cast_one, Real.log_one]; exact hK0, fun h => absurd hp h⟩
    · have h1 := iR i p.1 ((h_step_hyp_30336 i _).1 p.1.2)
      have h2 := iR i p.2 ((h_step_hyp_30336 i _).1 p.2.2)
      have hint : IsIntegral ℤ ((h_eq_hyp_4914 i : L) * ((p.1 : L) - p.2)) := by rw [mul_sub]; exact h1.1.sub h2.1
      have coeff_ne_zero_of_val_lem : (h_eq_hyp_4914 i : L) * ((p.1 : L) - p.2) ≠ 0 :=
        mul_ne_zero (Nat.cast_ne_zero.2 (h_step_hyp_56338 i).ne') (sub_ne_zero.2 fun h => hp (Subtype.ext h))
      have h_le_hyp_1424 : house ((h_eq_hyp_4914 i : L) * ((p.1 : L) - p.2)) ≤ Real.exp H := by
        refine witt_subspace_le_of_inf_place_lem_12 (Real.exp_pos _).le fun φ => ?_
        rw [mul_sub, map_sub]
        refine (norm_sub_le _ _).trans ((add_le_add ((finrank_norm_le_lem_2 _ φ).trans h1.2)
          ((finrank_norm_le_lem_2 _ φ).trans h2.2)).trans (h_step_hyp_53318 (coreArithmeticDef_1016 i) (hRE i)))
      obtain ⟨N, val_fld_4070, h_eq_hyp_2344, h_step_hyp_28792, h_lt_hyp_1890⟩ := hNB L δ _ H hfin hint coeff_ne_zero_of_val_lem h_ne_zero_hyp_280 h_le_hyp_1424
      exact ⟨N, val_fld_4070, h_eq_hyp_2344, fun _ => ⟨h_step_hyp_28792, h_lt_hyp_1890⟩⟩
  choose IsSqrtPrimeLePred h_le_hyp_7440 h_step_hyp_43892 h_le_hyp_11796 using h_le_hyp_11796
  obtain ⟨WittSubspaceNs386, h_step_hyp_26634, h_step_hyp_29528, h_step_hyp_8262, h_step_hyp_26918⟩ := hNB L δ _ H hfin tensorLiouvilleDef_188.1
    (mul_ne_zero (Nat.cast_ne_zero.2 h_discr_ne_zero_hyp.ne') h_eq_hyp_350) h_ne_zero_hyp_280 (tensorLiouvilleDef_188.2.trans (h_step_hyp_32858 coreArithmeticDef_430 (by omega)))
  have abs_mem_lem_250 := h_step_hyp_14024 L ϑ val_fld_2606
  have h_step_hyp_57340 : zmodDef_250 c (WittSubspaceNs1056.IsConvexMeasureExistsPred2 t L) ϑ (𝒜.be g) ≠ 0 := fun h => matrix_linear_exists_lem_288.ne g (by
    show zmodDef_250 c (WittSubspaceNs1056.IsConvexMeasureExistsPred2 t L) ϑ (𝒜.be g) / mvpolyPolyDef_454 c (WittSubspaceNs1056.IsConvexMeasureExistsPred2 t L) 𝒜.D = 0
    rw [h, zero_div])
  have h_exp_le_hyp_6 : (matrix_linear_prop_of_sum_lem_66 : ℝ) ≤ Real.exp (coreArithmeticDef_430 * J) := fin_place_padic_norm_exp_le_lem h_discr_ne_zero_hyp h_step_hyp_46346
  have h_exp_le_hyp_54 : (convexMeasureDef_164 : ℝ) ≤ Real.exp (eB * J) := fin_place_padic_norm_exp_le_lem h_step_hyp_3544 h_step_hyp_35084
  have h_step_hyp_42306 : ∀ φ : L →+* ℂ, ‖φ ((matrix_linear_prop_of_sum_lem_66 : L) * ((convexMeasureDef_164 : L) * zmodDef_250 c (WittSubspaceNs1056.IsConvexMeasureExistsPred2 t L) ϑ (𝒜.be g)))‖ ≤
      Real.exp ((coreArithmeticDef_430 + eB : ℕ) * J) := by
    intro φ
    rw [norm_le_lem_1212, Nat.cast_add, add_mul, Real.exp_add]
    exact mul_le_mul h_exp_le_hyp_6 ((finrank_norm_le_lem_2 _ φ).trans abs_mem_lem_250.2) (norm_nonneg _) (Real.exp_pos _).le
  obtain ⟨ConvexMeasureNs918, h_le_hyp_9516, h_step_hyp_58916, h_step_hyp_4528, h_step_hyp_33708⟩ := hNB L δ _ H hfin ((isIntegral_natCast matrix_linear_prop_of_sum_lem_66 : IsIntegral ℤ (matrix_linear_prop_of_sum_lem_66 : L)).mul abs_mem_lem_250.1)
    (mul_ne_zero (Nat.cast_ne_zero.2 h_discr_ne_zero_hyp.ne') (mul_ne_zero (Nat.cast_ne_zero.2 h_step_hyp_3544.ne') h_step_hyp_57340)) h_ne_zero_hyp_280
    (witt_subspace_le_of_inf_place_lem_12 (Real.exp_pos _).le fun φ => (h_step_hyp_42306 φ).trans (h_step_hyp_32858 _ (by omega)))
  obtain ⟨V, hV⟩ : ∃ V : ℕ, V = VX * matrix_linear_prop_of_sum_lem_66 * convexMeasureDef_164 * (∏ j, h_step_hyp_31716 j) * (∏ i, h_eq_hyp_4914 i) * (∏ i, h_step_hyp_37640 i) *
      (WittSubspaceNs386 * ConvexMeasureNs918 * (∏ p, CombinatoricsGraphGenNs p) * ∏ i, ∏ p, IsSqrtPrimeLePred i p) := ⟨_, rfl⟩
  have polynomial_rings_eq_lem_6492 : 0 < ∏ j, h_step_hyp_31716 j := Finset.prod_pos fun j _ => h_step_hyp_32738 j
  have core_arithmetic_exists_lem_564 : 0 < ∏ i, h_eq_hyp_4914 i := Finset.prod_pos fun i _ => h_step_hyp_56338 i
  have h_step_hyp_54236 : 0 < ∏ i, h_step_hyp_37640 i := Finset.prod_pos fun i _ => h_step_hyp_28056 i
  have polynomial_rings_eq_lem_1446 : 0 < ∏ p, CombinatoricsGraphGenNs p := Finset.prod_pos fun p _ => h_ideal_norm_ideal_ne_zero_hyp_4 p
  have h_prod_lt_hyp_2 : ∀ i, 0 < ∏ p, IsSqrtPrimeLePred i p := fun i => Finset.prod_pos fun p _ => h_le_hyp_7440 i p
  have h_prod_lt_hyp_6 : 0 < ∏ i, ∏ p, IsSqrtPrimeLePred i p := Finset.prod_pos fun i _ => h_prod_lt_hyp_2 i
  have p1 : 0 < VX * matrix_linear_prop_of_sum_lem_66 := Nat.mul_pos h_step_hyp_62930 h_discr_ne_zero_hyp
  have p2 : 0 < VX * matrix_linear_prop_of_sum_lem_66 * convexMeasureDef_164 := Nat.mul_pos p1 h_step_hyp_3544
  have core_arithmetic_ne_zero_lem_70 : 0 < VX * matrix_linear_prop_of_sum_lem_66 * convexMeasureDef_164 * (∏ j, h_step_hyp_31716 j) := Nat.mul_pos p2 polynomial_rings_eq_lem_6492
  have matrix_linear_le_lem_512 : 0 < VX * matrix_linear_prop_of_sum_lem_66 * convexMeasureDef_164 * (∏ j, h_step_hyp_31716 j) * (∏ i, h_eq_hyp_4914 i) := Nat.mul_pos core_arithmetic_ne_zero_lem_70 core_arithmetic_exists_lem_564
  have core_arithmetic_iff_lem_736 : 0 < VX * matrix_linear_prop_of_sum_lem_66 * convexMeasureDef_164 * (∏ j, h_step_hyp_31716 j) * (∏ i, h_eq_hyp_4914 i) * (∏ i, h_step_hyp_37640 i) := Nat.mul_pos matrix_linear_le_lem_512 h_step_hyp_54236
  have witt_subspace_eq_lem_336 : 0 < WittSubspaceNs386 * ConvexMeasureNs918 := Nat.mul_pos h_step_hyp_26634 h_le_hyp_9516
  have core_arithmetic_exists_lem_182 : 0 < WittSubspaceNs386 * ConvexMeasureNs918 * (∏ p, CombinatoricsGraphGenNs p) := Nat.mul_pos witt_subspace_eq_lem_336 polynomial_rings_eq_lem_1446
  have matrix_linear_ne_zero_lem_334 : 0 < WittSubspaceNs386 * ConvexMeasureNs918 * (∏ p, CombinatoricsGraphGenNs p) * ∏ i, ∏ p, IsSqrtPrimeLePred i p := Nat.mul_pos core_arithmetic_exists_lem_182 h_prod_lt_hyp_6
  have hV0 : 0 < V := by rw [hV]; exact Nat.mul_pos core_arithmetic_iff_lem_736 matrix_linear_ne_zero_lem_334
  have dX : VX ∣ V := ⟨matrix_linear_prop_of_sum_lem_66 * convexMeasureDef_164 * (∏ j, h_step_hyp_31716 j) * (∏ i, h_eq_hyp_4914 i) * (∏ i, h_step_hyp_37640 i) *
      (WittSubspaceNs386 * ConvexMeasureNs918 * (∏ p, CombinatoricsGraphGenNs p) * ∏ i, ∏ p, IsSqrtPrimeLePred i p), by rw [hV]; ring⟩
  have h_le_hyp_2858 : convexMeasureDef_164 * WittSubspaceNs386 ∣ V := ⟨VX * matrix_linear_prop_of_sum_lem_66 * (∏ j, h_step_hyp_31716 j) * (∏ i, h_eq_hyp_4914 i) * (∏ i, h_step_hyp_37640 i) *
      (ConvexMeasureNs918 * (∏ p, CombinatoricsGraphGenNs p) * ∏ i, ∏ p, IsSqrtPrimeLePred i p), by rw [hV]; ring⟩
  have h_dvd_hyp_188 : ConvexMeasureNs918 ∣ V := ⟨VX * matrix_linear_prop_of_sum_lem_66 * convexMeasureDef_164 * (∏ j, h_step_hyp_31716 j) * (∏ i, h_eq_hyp_4914 i) * (∏ i, h_step_hyp_37640 i) *
      (WittSubspaceNs386 * (∏ p, CombinatoricsGraphGenNs p) * ∏ i, ∏ p, IsSqrtPrimeLePred i p), by rw [hV]; ring⟩
  have detDef_12 : ∀ j, h_step_hyp_31716 j * WittSubspaceNs386 ∣ V := fun j => by
    obtain ⟨m, hm⟩ : h_step_hyp_31716 j ∣ ∏ j, h_step_hyp_31716 j := Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
    exact ⟨VX * matrix_linear_prop_of_sum_lem_66 * convexMeasureDef_164 * m * (∏ i, h_eq_hyp_4914 i) * (∏ i, h_step_hyp_37640 i) * (ConvexMeasureNs918 * (∏ p, CombinatoricsGraphGenNs p) * ∏ i, ∏ p, IsSqrtPrimeLePred i p),
      by rw [hV, hm]; ring⟩
  have derivDef_48 : ∀ i, h_eq_hyp_4914 i ∣ V := fun i => by
    obtain ⟨m, hm⟩ : h_eq_hyp_4914 i ∣ ∏ i, h_eq_hyp_4914 i := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    exact ⟨VX * matrix_linear_prop_of_sum_lem_66 * convexMeasureDef_164 * (∏ j, h_step_hyp_31716 j) * m * (∏ i, h_step_hyp_37640 i) * (WittSubspaceNs386 * ConvexMeasureNs918 * (∏ p, CombinatoricsGraphGenNs p) * ∏ i, ∏ p, IsSqrtPrimeLePred i p),
      by rw [hV, hm]; ring⟩
  have derivDef_74 : ∀ i, h_step_hyp_37640 i * WittSubspaceNs386 ∣ V := fun i => by
    obtain ⟨m, hm⟩ : h_step_hyp_37640 i ∣ ∏ i, h_step_hyp_37640 i := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    exact ⟨VX * matrix_linear_prop_of_sum_lem_66 * convexMeasureDef_164 * (∏ j, h_step_hyp_31716 j) * (∏ i, h_eq_hyp_4914 i) * m * (ConvexMeasureNs918 * (∏ p, CombinatoricsGraphGenNs p) * ∏ i, ∏ p, IsSqrtPrimeLePred i p),
      by rw [hV, hm]; ring⟩
  have h_dvd_hyp_254 : ∀ p, CombinatoricsGraphGenNs p ∣ V := fun p => by
    obtain ⟨m, hm⟩ : CombinatoricsGraphGenNs p ∣ ∏ p, CombinatoricsGraphGenNs p := Finset.dvd_prod_of_mem _ (Finset.mem_univ p)
    exact ⟨VX * matrix_linear_prop_of_sum_lem_66 * convexMeasureDef_164 * (∏ j, h_step_hyp_31716 j) * (∏ i, h_eq_hyp_4914 i) * (∏ i, h_step_hyp_37640 i) * (WittSubspaceNs386 * ConvexMeasureNs918 * m * ∏ i, ∏ p, IsSqrtPrimeLePred i p),
      by rw [hV, hm]; ring⟩
  have h_dvd_hyp_106 : ∀ i p, IsSqrtPrimeLePred i p ∣ V := fun i p => by
    obtain ⟨m₁, hm₁⟩ : (∏ p, IsSqrtPrimeLePred i p) ∣ ∏ i, ∏ p, IsSqrtPrimeLePred i p := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    obtain ⟨m₂, hm₂⟩ : IsSqrtPrimeLePred i p ∣ ∏ p, IsSqrtPrimeLePred i p := Finset.dvd_prod_of_mem _ (Finset.mem_univ p)
    exact ⟨VX * matrix_linear_prop_of_sum_lem_66 * convexMeasureDef_164 * (∏ j, h_step_hyp_31716 j) * (∏ i, h_eq_hyp_4914 i) * (∏ i, h_step_hyp_37640 i) * (WittSubspaceNs386 * ConvexMeasureNs918 * (∏ p, CombinatoricsGraphGenNs p) * (m₂ * m₁)),
      by rw [hV, hm₁, hm₂]; ring⟩
  have hsq : ∀ s : Finset L, Fintype.card s ≤ δ → ∑ _p : s × s, (δ : ℝ) * H ≤ δ ^ 2 * (δ * H) := by
    intro s hs
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ hK0
    rw [sq]; exact_mod_cast Nat.mul_le_mul hs hs
  have val_fld_2436 : ∑ i, ∑ _p : artinGaloisDef_162 i × artinGaloisDef_162 i, (δ : ℝ) * H ≤ Fintype.card ζ * δ ^ 2 * (δ * H) := by
    calc ∑ i, ∑ _p : artinGaloisDef_162 i × artinGaloisDef_162 i, (δ : ℝ) * H ≤ ∑ _i : ζ, (δ : ℝ) ^ 2 * (δ * H) :=
          Finset.sum_le_sum fun i _ => hsq (artinGaloisDef_162 i) (h_card_hyp_162 i)
      _ = Fintype.card ζ * δ ^ 2 * (δ * H) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have h_step_hyp_59776 : (E : ℝ) * J = zmodDef_180 * J + coreArithmeticDef_430 * J + eB * J + ∑ j, (zmodDef_270 j : ℝ) * J + ∑ i, (coreArithmeticDef_1016 i : ℝ) * J +
      ∑ i, (eZ i : ℝ) * J := by
    rw [hE, ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul]; push_cast; ring
  have h_log_hyp_274 : Real.log V ≤ E * J + (2 + δ ^ 2 + Fintype.card ζ * δ ^ 2) * (δ * H) := by
    have l1 := log_le_lem_500 matrix_linear_le_lem_512 h_step_hyp_54236 (log_le_lem_500 core_arithmetic_ne_zero_lem_70 core_arithmetic_exists_lem_564 (log_le_lem_500 p2 polynomial_rings_eq_lem_6492 (log_le_lem_500 p1 h_step_hyp_3544
      (log_le_lem_500 h_step_hyp_62930 h_discr_ne_zero_hyp h_step_hyp_30460 h_step_hyp_46346) h_step_hyp_35084) (log_sum_prod_le_lem Finset.univ h_step_hyp_32738 h_step_hyp_39208))
      (log_sum_prod_le_lem Finset.univ h_step_hyp_56338 h_step_hyp_42258)) (log_sum_prod_le_lem Finset.univ h_step_hyp_28056 h_step_hyp_42974)
    have sqrtNormIntegralDef := log_le_lem_500 core_arithmetic_exists_lem_182 h_prod_lt_hyp_6 (log_le_lem_500 witt_subspace_eq_lem_336 polynomial_rings_eq_lem_1446 (log_le_lem_500 h_step_hyp_26634 h_le_hyp_9516 h_step_hyp_29528 h_step_hyp_58916)
      (log_sum_prod_le_lem Finset.univ h_ideal_norm_ideal_ne_zero_hyp_4 h_step_hyp_18362))
      (log_sum_prod_le_lem Finset.univ h_prod_lt_hyp_2 fun i => log_sum_prod_le_lem Finset.univ (h_le_hyp_7440 i) (h_step_hyp_43892 i))
    have l := log_le_lem_500 core_arithmetic_iff_lem_736 matrix_linear_ne_zero_lem_334 l1 sqrtNormIntegralDef
    rw [← hV] at l
    have hA2 := hsq A h_card_lt_hyp_8
    linarith
  have h_step_hyp_2564 : E * J + (3 + δ ^ 2 + Fintype.card ζ * δ ^ 2) * (δ * H) ≤ (e : ℝ) * J := by
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (Nat.cast_le.2 he) h_lt_hyp_1466)
    rw [hH]; push_cast; ring
  have h_step_hyp_40776 : (1 : ℝ) ≤ 3 + δ ^ 2 + Fintype.card ζ * δ ^ 2 := by
    have h1 : (0 : ℝ) ≤ Fintype.card ζ * δ ^ 2 := by positivity
    nlinarith [sq_nonneg (δ : ℝ)]
  have h_eq_hyp_1326 : ∀ a : ℕ, a ≤ E → (a : ℝ) * J + δ * H ≤ e * J := by
    intro a ha
    have := mul_le_mul_of_nonneg_right h_step_hyp_40776 hK0
    linarith [h_le_hyp_12090 a ha]
  have h_sum_hyp_112 : ∀ τ : L →+* ℂ, Real.exp (-(δ * H + coreArithmeticDef_430 * J)) ≤ ‖τ ((mvpolyPolyDef_454 c t 𝒜.D : ℚ) : L)‖ :=
    fun τ => exp_norm_le_lem_132 h_exp_le_hyp_6 τ (h_step_hyp_26918 τ)
  refine ⟨A, fun i => artinGaloisDef_162 i, inferInstance, fun i => inferInstance, fun i => inferInstance, S,
    ⟨ϑ, (h_iff_hyp_24 ϑ).2 val_fld_2606⟩, V, h_step_hyp_24688 _, h_card_lt_hyp_8, h_card_hyp_162, hV0, ?_, ?_, ?_⟩
  · linarith [h_log_hyp_274]
  · intro w q hw
    dsimp only [artinGaloisDef_318, Bounded2]
    simp only [h_step_hyp_24688, h_step_hyp_23688, combinatorics_graph_eq_of_mvpoly_poly_lem_78]
    refine ⟨⟨fun a => ?_, fun a a' h_le_hyp_15296 => ?_⟩, fun i => ⟨fun σ' => ?_, fun σ' σ'' hσ => ?_⟩,
      fun a => ⟨?_, fun j => ?_⟩, fun i σ' => ?_, ?_⟩
    · exact h_step_hyp_840 L w q V _ hw hV0 (combinatorics_graph_prop_lem_176 dX (iX a ((h_iff_hyp_24 _).1 a.2)).1)
    · exact (artin_galois_le_lem_788 hw (h_ideal_norm_ideal_ne_zero_hyp_4 (a, a')) hV0 (h_dvd_hyp_254 (a, a'))
        (mul_ne_zero (Nat.cast_ne_zero.2 h_step_hyp_62930.ne') (sub_ne_zero.2 fun h => h_le_hyp_15296 (Subtype.ext h)))
        (h_mem_hyp_2742 (a, a') h_le_hyp_15296).1).trans (val_le_lem_228 (isIntegral_natCast VX : IsIntegral ℤ (VX : L)) _)
    · exact h_step_hyp_840 L w q V _ hw hV0 (combinatorics_graph_prop_lem_176 (derivDef_48 i) (iR i σ' ((h_step_hyp_30336 i _).1 σ'.2)).1)
    · exact (artin_galois_le_lem_788 hw (h_le_hyp_7440 i (σ', σ'')) hV0 (h_dvd_hyp_106 i (σ', σ''))
        (mul_ne_zero (Nat.cast_ne_zero.2 (h_step_hyp_56338 i).ne') (sub_ne_zero.2 fun h => hσ (Subtype.ext h)))
        (h_le_hyp_11796 i (σ', σ'') hσ).1).trans
        (val_le_lem_228 (isIntegral_natCast (h_eq_hyp_4914 i) : IsIntegral ℤ (h_eq_hyp_4914 i : L)) _)
    · exact h_step_hyp_840 L w q V _ hw hV0 (combinatorics_graph_prop_lem_176 h_le_hyp_2858
        (combinatorics_graph_prop_lem_692 h_discr_ne_zero_hyp h_eq_hyp_350 (h_step_hyp_14024 L a ((h_iff_hyp_24 _).1 a.2)).1 h_step_hyp_8262))
    · exact h_step_hyp_840 L w q V _ hw hV0 (combinatorics_graph_prop_lem_176 (detDef_12 j)
        (combinatorics_graph_prop_lem_692 h_discr_ne_zero_hyp h_eq_hyp_350 (h_le_hyp_1582 j L a ((h_iff_hyp_24 _).1 a.2)).1 h_step_hyp_8262))
    · exact h_step_hyp_840 L w q V _ hw hV0 (combinatorics_graph_prop_lem_176 (derivDef_74 i)
        (combinatorics_graph_prop_lem_692 h_discr_ne_zero_hyp h_eq_hyp_350 (h_step_hyp_43244 i L σ' ((h_step_hyp_30336 i _).1 σ'.2)).1 h_step_hyp_8262))
    · have h := artin_galois_le_lem_788 hw h_le_hyp_9516 hV0 h_dvd_hyp_188
        (mul_ne_zero (Nat.cast_ne_zero.2 h_discr_ne_zero_hyp.ne') (mul_ne_zero (Nat.cast_ne_zero.2 h_step_hyp_3544.ne') h_step_hyp_57340)) h_step_hyp_4528
      have e1 : (matrix_linear_prop_of_sum_lem_66 : L) * ((convexMeasureDef_164 : L) * zmodDef_250 c (WittSubspaceNs1056.IsConvexMeasureExistsPred2 t L) ϑ (𝒜.be g)) =
          ((convexMeasureDef_164 : L) * ((matrix_linear_prop_of_sum_lem_66 : L) * ((mvpolyPolyDef_454 c t 𝒜.D : ℚ) : L))) *
            (zmodDef_250 c (WittSubspaceNs1056.IsConvexMeasureExistsPred2 t L) ϑ (𝒜.be g) / ((mvpolyPolyDef_454 c t 𝒜.D : ℚ) : L)) := by
        rw [mul_div_assoc', eq_div_iff h_eq_hyp_350]; ring
      rw [e1] at h
      exact h.trans (val_le_lem_228 ((isIntegral_natCast convexMeasureDef_164 : IsIntegral ℤ (convexMeasureDef_164 : L)).mul tensorLiouvilleDef_188.1) _)
  · intro τ
    dsimp only [artinGaloisDef_318]
    simp only [h_step_hyp_24688, h_step_hyp_23688, combinatorics_graph_eq_of_mvpoly_poly_lem_78]
    refine ⟨fun a => ⟨?_, ?_, fun j => ?_, fun a' ha' => ?_⟩, fun i σ' => ⟨?_, ?_, fun σ'' hσ => ?_⟩, ?_⟩
    · exact (norm_le_lem_232 h_step_hyp_62930 (iX a ((h_iff_hyp_24 _).1 a.2)).2 τ).trans
        (Real.exp_le_exp.2 ((le_add_of_nonneg_right hK0).trans (h_eq_hyp_1326 zmodDef_180 (by omega))))
    · rw [map_div₀, norm_div]
      refine (exp_le_lem_400 (norm_le_lem_232 h_step_hyp_3544 (h_step_hyp_14024 L a ((h_iff_hyp_24 _).1 a.2)).2 τ) (h_sum_hyp_112 τ)).trans
        (Real.exp_le_exp.2 ?_)
      have := h_eq_hyp_1326 (eB + coreArithmeticDef_430) (by omega); push_cast at this; linarith
    · rw [map_div₀, norm_div]
      refine (exp_le_lem_400 (norm_le_lem_232 (h_step_hyp_32738 j) (h_le_hyp_1582 j L a ((h_iff_hyp_24 _).1 a.2)).2 τ)
        (h_sum_hyp_112 τ)).trans (Real.exp_le_exp.2 ?_)
      have := h_eq_hyp_1326 (zmodDef_270 j + coreArithmeticDef_430) (hYE j); push_cast at this; linarith
    · have coeff_ne_zero_of_val_lem : a ≠ a' := fun h => ha' h.symm
      refine le_trans (Real.exp_le_exp.2 ?_)
        (exp_norm_le_lem_132 (fin_place_padic_norm_exp_le_lem h_step_hyp_62930 h_step_hyp_30460) τ ((h_mem_hyp_2742 (a, a') coeff_ne_zero_of_val_lem).2 τ))
      have := h_eq_hyp_1326 zmodDef_180 (by omega); linarith
    · exact (norm_le_lem_232 (h_step_hyp_56338 i) (iR i σ' ((h_step_hyp_30336 i _).1 σ'.2)).2 τ).trans
        (Real.exp_le_exp.2 ((le_add_of_nonneg_right hK0).trans (h_eq_hyp_1326 (coreArithmeticDef_1016 i) (hRE i))))
    · rw [map_div₀, norm_div]
      refine (exp_le_lem_400 (norm_le_lem_232 (h_step_hyp_28056 i) (h_step_hyp_43244 i L σ' ((h_step_hyp_30336 i _).1 σ'.2)).2 τ)
        (h_sum_hyp_112 τ)).trans (Real.exp_le_exp.2 ?_)
      have := h_eq_hyp_1326 (eZ i + coreArithmeticDef_430) (h_step_hyp_29334 i); push_cast at this; linarith
    · have coeff_ne_zero_of_val_lem : σ' ≠ σ'' := fun h => hσ h.symm
      refine le_trans (Real.exp_le_exp.2 ?_)
        (exp_norm_le_lem_132 (fin_place_padic_norm_exp_le_lem (h_step_hyp_56338 i) (h_step_hyp_42258 i)) τ ((h_le_hyp_11796 i (σ', σ'') coeff_ne_zero_of_val_lem).2 τ))
      have := h_eq_hyp_1326 (coreArithmeticDef_1016 i) (hRE i); linarith
    · have hden : (convexMeasureDef_164 : L) * ((matrix_linear_prop_of_sum_lem_66 : L) * ((mvpolyPolyDef_454 c t 𝒜.D : ℚ) : L)) ≠ 0 :=
        mul_ne_zero (Nat.cast_ne_zero.2 h_step_hyp_3544.ne') (mul_ne_zero (Nat.cast_ne_zero.2 h_discr_ne_zero_hyp.ne') h_eq_hyp_350)
      have abs_sum_le_lem_246 : 0 < ‖τ ((convexMeasureDef_164 : L) * ((matrix_linear_prop_of_sum_lem_66 : L) * ((mvpolyPolyDef_454 c t 𝒜.D : ℚ) : L)))‖ :=
        norm_pos_iff.2 ((map_ne_zero τ).2 hden)
      have core_arithmetic_eq_lem_15176 : ‖τ ((convexMeasureDef_164 : L) * ((matrix_linear_prop_of_sum_lem_66 : L) * ((mvpolyPolyDef_454 c t 𝒜.D : ℚ) : L)))‖ ≤ Real.exp ((eB + coreArithmeticDef_430 : ℕ) * J) := by
        rw [norm_le_lem_1212, Nat.cast_add, add_mul, Real.exp_add]
        exact mul_le_mul h_exp_le_hyp_54 ((finrank_norm_le_lem_2 _ τ).trans tensorLiouvilleDef_188.2) (norm_nonneg _) (Real.exp_pos _).le
      have e2 : zmodDef_250 c (WittSubspaceNs1056.IsConvexMeasureExistsPred2 t L) ϑ (𝒜.be g) / ((mvpolyPolyDef_454 c t 𝒜.D : ℚ) : L) =
          (matrix_linear_prop_of_sum_lem_66 : L) * ((convexMeasureDef_164 : L) * zmodDef_250 c (WittSubspaceNs1056.IsConvexMeasureExistsPred2 t L) ϑ (𝒜.be g)) /
            ((convexMeasureDef_164 : L) * ((matrix_linear_prop_of_sum_lem_66 : L) * ((mvpolyPolyDef_454 c t 𝒜.D : ℚ) : L))) := by
        rw [div_eq_div_iff h_eq_hyp_350 hden]; ring
      show Real.exp (-(e * J)) ≤ ‖τ (zmodDef_250 c (WittSubspaceNs1056.IsConvexMeasureExistsPred2 t L) ϑ (𝒜.be g) / ((mvpolyPolyDef_454 c t 𝒜.D : ℚ) : L))‖
      rw [e2, map_div₀, norm_div]
      refine le_trans (Real.exp_le_exp.2 ?_) (exp_le_lem_452 (h_step_hyp_33708 τ) abs_sum_le_lem_246 core_arithmetic_eq_lem_15176)
      have := h_eq_hyp_1326 (eB + coreArithmeticDef_430) (by omega); push_cast at this ⊢; linarith

def combinatoricsGraphDef_416 (G : ℕ) : ℕ :=
  (3 + 3 * G) * IsMvpolyPolyCardLePred6 (G + 1) + (3 + G ^ 2 + G * G ^ 2) * G * ((3 + 3 * G) * IsMvpolyPolyCardLePred6 (G + 1) + 1)

theorem mvpoly_poly_eq_lem_2382 (hNB : FinrankLogExpStruct) (h_step_hyp_840 : PadicValStruct) : IsCardLePred106 combinatoricsGraphDef_416 := by
  rintro γ σ ν η ζ φ _ _ _ _ _ 𝒜 δ k G g ⟨derivDef_20, combinatoricsGraphDef_180, h_step_hyp_15164, h_eq_hyp_7280, -, h_step_hyp_41420, h_step_hyp_37080⟩ hG
  have up : ∀ {q : (MvPolynomial (γ ⊕ (σ ⊕ ν)) ℤ)[X]}, WittSubspaceNs38.PolynomialRingsNs1488 G q → WittSubspaceNs38.PolynomialRingsNs1488 (G + 1) q := fun h =>
    ⟨h.1.trans G.le_succ, fun i => (mvpolyPolyDef_126 _).mono (h.2 i) G.le_succ⟩
  have mvpoly_poly_eq_lem_126 : WittSubspaceNs38.PolynomialRingsNs1488 (G + 1) (X : (MvPolynomial (γ ⊕ (σ ⊕ ν)) ℤ)[X]) :=
    ⟨natDegree_X_le.trans (by omega), fun i => (mvpolyPolyDef_126 _).mono ((mvpolyPolyDef_126 _).coeff_nat_deg_eq_lem_54.2 i) (by omega)⟩
  have coreArithmeticDef_2754 : WittSubspaceNs38.PolynomialRingsNs1488 G (C 𝒜.D) := ⟨by simp, fun i => by
    rw [coeff_C]
    split_ifs
    exacts [derivDef_20, (mvpolyPolyDef_126 _).mvpoly_poly_eq_lem_20 G]⟩
  have val : ∀ {m a : (MvPolynomial (γ ⊕ (σ ⊕ ν)) ℤ)[X]}, m.Monic → WittSubspaceNs38.PolynomialRingsNs1488 G m → WittSubspaceNs38.PolynomialRingsNs1488 (G + 1) a →
      IsLogHeightLogExpExistsPred m a k (IsMvpolyPolyCardLePred6 (G + 1)) := fun hm h₁ h₂ =>
    combinatorics_graph_prop_of_mvpoly_poly_lem_168 hm (up h₁) h₂ (by omega) (by rw [Fintype.card_sum]; omega)
  refine combinatorics_graph_prop_lem_302 hNB h_step_hyp_840 𝒜 δ k g (val 𝒜.monic.1 combinatoricsGraphDef_180 mvpoly_poly_eq_lem_126) (val 𝒜.monic.1 combinatoricsGraphDef_180 (up coreArithmeticDef_2754)) (val 𝒜.monic.1 combinatoricsGraphDef_180 (up (h_step_hyp_15164 g)))
    (fun j => val 𝒜.monic.1 combinatoricsGraphDef_180 (up (h_eq_hyp_7280 g j))) (fun i => val (𝒜.monic.2 g i) (h_step_hyp_41420 g i) mvpoly_poly_eq_lem_126)
    (fun i => val (𝒜.monic.2 g i) (h_step_hyp_41420 g i) (up (h_step_hyp_37080 g i))) rfl ?_
  have h₁ : δ ≤ G := by omega
  have h₂ : Fintype.card ζ ≤ G := by omega
  have h₃ := Nat.mul_le_mul_right (IsMvpolyPolyCardLePred6 (G + 1)) h₂
  have h₄ := Nat.mul_le_mul_right (IsMvpolyPolyCardLePred6 (G + 1)) (by omega : Fintype.card η ≤ G)
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, combinatoricsGraphDef_416]
  gcongr <;> linarith

end Arithmetic2.WittSubspaceWeightNs10.Loc.Sized2
