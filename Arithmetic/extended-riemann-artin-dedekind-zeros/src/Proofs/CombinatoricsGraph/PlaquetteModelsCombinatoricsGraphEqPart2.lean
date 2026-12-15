module
public import Proofs.CoreArithmetic.PlaquetteModelsCoreArithmetic1988Part2
import Proofs.CombinatoricsGraph.PlaquetteModelsExpSumLe

@[expose] public section

namespace PlacedTensorLiouville.PlaquetteModels
open Finset CombinatoricsGraphNs1028 Classical
open TensorSpectrum (BitHypercube)
open W (F)
open Comp (LinearRecurrenceNs152 matrixDef_726 normDef_18 abs_le_lem_134 sum_lt_lem_102 inj_eq_lem_192 inj_sum_eq_lem_4)
open Fintype (card)
set_option linter.unusedSectionVars false
noncomputable section
attribute [local instance] Val.witt_subspace_exists_lem_2

namespace CoreArithmeticNs3426
variable {𝓛 : CoreArithmeticNs1872} {MatrixLinearNs1324 coreArithmeticDef_830 CombinatoricsGraphNs618 ι : Type} [Fintype coreArithmeticDef_830] [Fintype CombinatoricsGraphNs618]

lemma combinatorics_graph_eq_lem_1536 {coreArithmeticDef_770 CoreArithmeticNs428 PolynomialRingsNs1906 : Type} [Fintype coreArithmeticDef_770] {l : ℕ} {E : (CoreArithmeticNs428 ⊕ PolynomialRingsNs1906 × BitHypercube l → F) → ConvexMeasureNs1494} {artin_galois_le_lem_820 : coreArithmeticDef_770 → CoreArithmeticNs428 → F}
    {tg : coreArithmeticDef_770 → PolynomialRingsNs1906 → Option (MatrixLinearNs1324 ⊕ coreArithmeticDef_830 × Bool)} {v : (MatrixLinearNs1324 → ArtinGaloisJoinNs l) → ConvexMeasureNs1494} (h : IsCoreArithmeticPropPred32 E artin_galois_le_lem_820 tg v) (τ : Equiv.Perm coreArithmeticDef_770) :
    IsCoreArithmeticPropPred32 E (fun j => artin_galois_le_lem_820 (τ j)) (fun j => tg (τ j)) v := by
  obtain ⟨h1, h2, h3⟩ := h
  have hu : ∀ P : coreArithmeticDef_770 × PolynomialRingsNs1906 → Prop, (∃! s : coreArithmeticDef_770 × PolynomialRingsNs1906, P (τ s.1, s.2)) ↔ ∃! s, P s := fun P =>
    Equiv.existsUnique_congr (τ.prodCongr (Equiv.refl PolynomialRingsNs1906)) fun _ => Iff.rfl
  have hn : ∀ t, (∀ j s, tg (τ j) s ≠ some t) ↔ ∀ j s, tg j s ≠ some t := fun t =>
    (τ.surjective.forall (p := fun j => ∀ s, tg j s ≠ some t)).symm
  refine ⟨fun o => (hu _).2 (h1 o), fun t => ?_, fun x => ?_⟩
  · rcases h2 t with h | h
    · exact .inl fun b => (hu _).2 (h b)
    · exact .inr fun b => (hn _).2 (h b)
  · rw [h3 x]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [hn]
    congr 1
    exact (Equiv.prod_comp τ _).symm

variable {ν : MatrixLinearNs1324 ≃ ArtinGaloisNs846 𝓛} {mvpolyPolyDef_574 : Option coreArithmeticDef_830 ↪ (Option CombinatoricsGraphNs618 → F)} {ArtinGaloisNs636 : (ι → F) → Prop}
  {artin_galois_le_lem_820 : (ι → F) → 𝓛.coreArithmeticDef_770 → 𝓛.CoreArithmeticNs428 → F} {tg : (ι → F) → 𝓛.coreArithmeticDef_770 → 𝓛.PolynomialRingsNs1906 → Option (MatrixLinearNs1324 ⊕ coreArithmeticDef_830 × Bool)}
  {E : (𝓛.coreArithmeticDef_382 → F) → ConvexMeasureNs1494} {v : (ι → F) → (MatrixLinearNs1324 → ArtinGaloisJoinNs (𝓛.l + 1)) → ConvexMeasureNs1494} {s N q σ : ℕ}

lemma sum_le_lem_1108 (hF : CoreArithmeticNs2252 s fun x => coreArithmeticDef_614 (coreArithmeticDef_2254 ν) mvpolyPolyDef_574 (artin_galois_le_lem_820 x) (tg x)) (h1 : CombinatoricsGraphNs838 𝓛 N) (h2 : 2 * (N * q) ≤ 2 ^ σ)
    (h3 : card CombinatoricsGraphNs618 + σ + 2 * 𝓛.T + 10 ^ 5 ≤ q) : ∃ τ : (ι → F) → Equiv.Perm 𝓛.coreArithmeticDef_770,
    CoreArithmeticNs2252 (s + N * q ^ 50) (fun x => coreArithmeticDef_614 (coreArithmeticDef_2254 ν) mvpolyPolyDef_574 (fun j => artin_galois_le_lem_820 x (τ x j)) fun j => tg x (τ x j)) ∧
    ∀ x c, (𝓛.H + 1) * ∑ a : BitHypercube 𝓛.T × 𝓛.IsMatrixLinearExistsPred280, wt (fun s => IsCoreArithmeticExistsPred134 ν ((tg x (τ x (a.1, c, a.2)) s).bind Sum.getLeft?)) ≤
      ∑ p, wt (fun s => IsCoreArithmeticExistsPred134 ν ((tg x (τ x p) s).bind Sum.getLeft?)) + (𝓛.H + 1) * card 𝓛.PolynomialRingsNs1906 := by
  have h_le_hyp_872 : 10 ^ 5 ≤ q := by omega
  have h_step_hyp_7440 : σ ≤ q := by omega
  have hR : card 𝓛.coreArithmeticDef_770 * card (𝓛.CoreArithmeticNs428 ⊕ 𝓛.PolynomialRingsNs1906 × ((Bool ⊕ 𝓛.WittSubspaceNs754) ⊕ Option CombinatoricsGraphNs618 ⊕ Unit)) ≤ N * q := h1.core_arithmetic_le_lem_6086 (by omega)
  let ac : 𝓛.PolynomialRingsNs1906 ↪ 𝓛.CoreArithmeticNs428 ⊕ 𝓛.PolynomialRingsNs1906 × ((Bool ⊕ 𝓛.WittSubspaceNs754) ⊕ Option CombinatoricsGraphNs618 ⊕ Unit) :=
    ⟨fun s => .inr (s, .inl (.inl false)), fun a b h => by simpa using h⟩
  let matrix_linear_eq_lem_2540 : (BitHypercube 𝓛.T × 𝓛.IsMatrixLinearExistsPred280) × Fin (𝓛.H + 1) ≃ 𝓛.coreArithmeticDef_770 :=
    (Equiv.prodAssoc _ _ _).trans ((Equiv.refl _).prodCongr (Equiv.prodComm _ _))
  obtain ⟨σ', hb, hn⟩ := CoreArithmeticNs2252.sum_le_lem_524 (q := q ^ 2) matrix_linear_eq_lem_2540 ac hR h2 (by nlinarith)
  refine ⟨fun x => σ' (coreArithmeticDef_614 (coreArithmeticDef_2254 ν) mvpolyPolyDef_574 (artin_galois_le_lem_820 x) (tg x)), (hF.comp hn).le ?_ fun x => rfl, fun x c => ?_⟩
  · rw [Fintype.card_prod]
    have e : N * q * (q ^ 2) ^ 20 = N * q ^ 41 := by ring
    have h_le_hyp_14956 : q ^ 1 ≤ q ^ 41 := pow_le_pow_right₀ (by omega) (by norm_num)
    have h_eq_hyp_2622 : q ^ 1 ≤ q ^ 9 := pow_le_pow_right₀ (by omega) (by norm_num)
    rw [pow_one] at h_le_hyp_14956 h_eq_hyp_2622
    have a1 : N * q ≤ N * q ^ 41 := Nat.mul_le_mul_left _ h_le_hyp_14956
    have a2 : N * q ^ 41 * 2 ≤ N * q ^ 50 :=
      calc N * q ^ 41 * 2 ≤ N * q ^ 41 * q ^ 9 := Nat.mul_le_mul_left _ (by omega)
        _ = N * q ^ 50 := by ring
    omega
  · have := hb (coreArithmeticDef_614 (coreArithmeticDef_2254 ν) mvpolyPolyDef_574 (artin_galois_le_lem_820 x) (tg x)) c
    rw [Fintype.card_fin] at this
    rw [Equiv.sum_comp (σ' (coreArithmeticDef_614 (coreArithmeticDef_2254 ν) mvpolyPolyDef_574 (artin_galois_le_lem_820 x) (tg x)))
      (fun p => wt fun s => IsCoreArithmeticExistsPred134 ν ((tg x p s).bind Sum.getLeft?))]
    exact this

theorem combinatorics_graph_prop_of_abs_lem_10 (c0 : mvpolyPolyDef_574 none = 0) (c1 : ∀ t, mvpolyPolyDef_574 (some t) none = 1)
    (hF : CoreArithmeticNs2252 s fun x => coreArithmeticDef_614 (coreArithmeticDef_2254 ν) mvpolyPolyDef_574 (artin_galois_le_lem_820 x) (tg x)) (hw : ∀ x, ArtinGaloisNs636 x → IsCoreArithmeticPropPred32 E (artin_galois_le_lem_820 x) (tg x) (v x))
    (hc : ∀ x, ArtinGaloisNs636 x → #{p : 𝓛.coreArithmeticDef_770 × 𝓛.PolynomialRingsNs1906 | ∃ t, tg x p.1 p.2 = some (.inr t)} ≤ 𝓛.ArtinGaloisNs2632 * 2 ^ 𝓛.T)
    (h1 : CombinatoricsGraphNs838 𝓛 N) (h2 : 2 * (N * q) ≤ 2 ^ σ) (h3 : card CombinatoricsGraphNs618 + σ + 𝓛.b + 4 * 𝓛.T + 10 ^ 5 ≤ q)
    (h4 : card 𝓛.PolynomialRingsNs1906 ≤ 2 ^ 𝓛.T) : ∃ sum_exists_of_abs_lem : (ι → F) → WittSubspaceNs422 𝓛,
    (∀ x, ArtinGaloisNs636 x → (sum_exists_of_abs_lem x).ConvexMeasureSitesNs2 ∧ ∀ w, (sum_exists_of_abs_lem x).val E w = v x fun o => w (ν o)) ∧
    CoreArithmeticNs2528 ArtinGaloisNs636 (s + N * q ^ 50 + N * q ^ 100) fun x (y : BitHypercube 𝓛.T × Option _) => y.2.elim 1 ((sum_exists_of_abs_lem x).coreArithmeticDef_102 y.1) := by
  obtain ⟨τ, h_eq_hyp_682, h_step_hyp_48842⟩ := sum_le_lem_1108 hF h1 h2 (by omega)
  have hw' : ∀ x, ArtinGaloisNs636 x → IsCoreArithmeticPropPred32 E (fun j => artin_galois_le_lem_820 x (τ x j)) (fun j => tg x (τ x j)) (v x) :=
    fun x hx => combinatorics_graph_eq_lem_1536 (hw x hx) (τ x)
  have hc' : ∀ x, ArtinGaloisNs636 x → #{p : 𝓛.coreArithmeticDef_770 × 𝓛.PolynomialRingsNs1906 | ∃ t, tg x (τ x p.1) p.2 = some (.inr t)} ≤ 𝓛.ArtinGaloisNs2632 * 2 ^ 𝓛.T :=
    fun x hx => (Finset.card_equiv ((τ x).prodCongr (Equiv.refl _)) (by simp)).trans_le (hc x hx)
  have h2' : 3 * N ≤ 2 ^ σ := by nlinarith
  refine ⟨fun x => coreArithmeticDef_2476 ν (coreArithmeticDef_1758 fun j => tg x (τ x j)) (fun j => artin_galois_le_lem_820 x (τ x j)) fun j => tg x (τ x j),
    fun x hx => ?_, control hw' c0 c1 h_eq_hyp_682 hc' h1 h2' h3⟩
  have ho := core_arithmetic_prop_of_abs_lem_16 (hw' x hx) (hc' x hx)
  exact ⟨core_arithmetic_prop_of_sum_lem_66 ho (hw' x hx) h4 (h_step_hyp_48842 x), core_arithmetic_iff_lem_734 ho (hw' x hx)⟩

def combinatoricsGraphDef_204 (𝓛 : CoreArithmeticNs1872) : 𝓛.CoreArithmeticNs226 × BitHypercube 𝓛.T' ≃ ArtinGaloisNs846 𝓛 where
  toFun o := (𝓛.ε (o.2, o.1.1), o.1.2)
  invFun w := (((𝓛.ε.symm w.1).2, w.2), (𝓛.ε.symm w.1).1)
  left_inv o := by simp
  right_inv w := by simp

def IsCombinatoricsGraphIffPred16 (𝓛 : CoreArithmeticNs1872) : (BitHypercube 𝓛.T → 𝓛.CoreArithmeticNs226 → F) ≃ (Unit → 𝓛.CoreArithmeticNs226 × BitHypercube 𝓛.T' → ArtinGaloisJoinNs (𝓛.l + 1)) where
  toFun y _ o := 𝓛.coreArithmeticDef_1086 y (combinatoricsGraphDef_204 𝓛 o)
  invFun w g q := w () (q, (𝓛.ε.symm g).1) (𝓛.ε.symm g).2
  left_inv y := by funext g q; simp [CoreArithmeticNs1872.coreArithmeticDef_1086, combinatoricsGraphDef_204]
  right_inv w := by funext _ o j; simp [CoreArithmeticNs1872.coreArithmeticDef_1086, combinatoricsGraphDef_204]

lemma combinatorics_graph_prop_of_sum_lem_40 {P : CoreArithmeticStruct58} {k : ℕ} {R : Type} [Fintype R] {convexMeasureDef_462 : R → Option (ℕ × Bool)}
    {f : (BitHypercube 𝓛.T → 𝓛.CoreArithmeticNs226 → F) → ConvexMeasureNs1494} {V : (R → F) → (𝓛.CoreArithmeticNs226 × BitHypercube 𝓛.T' → ArtinGaloisJoinNs (𝓛.l + 1)) → ConvexMeasureNs1494}
    (h : CoreArithmeticLawsNs P k (fun w : 𝓛.CoreArithmeticNs226 × BitHypercube 𝓛.T' → ArtinGaloisJoinNs (𝓛.l + 1) =>
      f fun g q => w (q, (𝓛.ε.symm g).1) (𝓛.ε.symm g).2) convexMeasureDef_462 V) (hQ : 1 ≤ P.Q) (e : R ↪ BitHypercube 𝓛.T × Fin 𝓛.k₀)
    (L : (BitHypercube 𝓛.T → 𝓛.CoreArithmeticNs226 → F) → ConvexMeasureNs1494) (h1 : ∀ y, WittSubspaceNs1200 0 P.i₀ (L y)) (h2 : ∑ y, norm_integral_eq_of_measurable_lem P.MatrixLinearNs718.D (L y) ≤ 2 ^ P.c) :
    TensorLiouvilleNs68 (2 * k / 2 ^ P.MatrixLinearNs718.s) (abs_le_lem_984 P.MatrixLinearNs718.H P.i₀ (∑ y, L y * f y)) (abs_le_lem_984 P.MatrixLinearNs718.H (P.i₀ + k) (∑ y, L y *
      ∑ κ : BitHypercube 𝓛.T × Fin 𝓛.k₀ → F, propIndicator ((∀ p, (¬ ∃ r, e r = p) → κ p = 0) ∧ CoreArithmeticNs214.CoreArithmeticNs3170 P.σ convexMeasureDef_462 fun r => κ (e r)) *
        V (fun r => κ (e r)) fun o => 𝓛.coreArithmeticDef_1086 y (combinatoricsGraphDef_204 𝓛 o))) := by
  set W := IsCombinatoricsGraphIffPred16 𝓛
  have H := h.2 Unit (by simpa using hQ) (fun x => L (W.symm x)) (fun x => h1 _)
    (by rw [W.symm.sum_comp (fun y => norm_integral_eq_of_measurable_lem P.MatrixLinearNs718.D (L y))]; exact h2)
  have e1 : ∑ y, L y * f y = ∑ x : Unit → 𝓛.CoreArithmeticNs226 × BitHypercube 𝓛.T' → ArtinGaloisJoinNs (𝓛.l + 1), L (W.symm x) *
      ∏ q, f (fun g q' => x q (q', (𝓛.ε.symm g).1) (𝓛.ε.symm g).2) := by
    rw [← W.sum_comp]
    refine sum_congr rfl fun y _ => ?_
    rw [W.symm_apply_apply, Fintype.prod_unique]
    exact congrArg (L y * f ·) (W.symm_apply_apply y).symm
  have e2 : ∀ y, (∑ κ : BitHypercube 𝓛.T × Fin 𝓛.k₀ → F, propIndicator ((∀ p, (¬ ∃ r, e r = p) → κ p = 0) ∧
      CoreArithmeticNs214.CoreArithmeticNs3170 P.σ convexMeasureDef_462 fun r => κ (e r)) * V (fun r => κ (e r)) fun o => 𝓛.coreArithmeticDef_1086 y (combinatoricsGraphDef_204 𝓛 o)) =
      ∑ κ : Unit → R → F, propIndicator (∀ j, ∑ q, card_le_of_mvpoly_poly_lem_20 convexMeasureDef_462 (κ q) j ≤ P.σ) * ∏ q, V (κ q) (W y q) := by
    intro y
    rw [← (Equiv.funUnique Unit (R → F)).symm.sum_comp]
    simp only [← tensor_liouville_eq_zero_lem_10, mul_assoc]
    rw [sum_exists_of_inj_lem_2 (0 : F) e e.injective (fun κ => propIndicator (CoreArithmeticNs214.CoreArithmeticNs3170 P.σ convexMeasureDef_462 κ) * V κ fun o => 𝓛.coreArithmeticDef_1086 y (combinatoricsGraphDef_204 𝓛 o))]
    refine sum_congr rfl fun κ _ => ?_
    simp [CoreArithmeticNs214.CoreArithmeticNs3170]
    exact .inl rfl
  have matrix_linear_eq_lem_9940 : (∑ y, L y * ∑ κ : BitHypercube 𝓛.T × Fin 𝓛.k₀ → F, propIndicator ((∀ p, (¬ ∃ r, e r = p) → κ p = 0) ∧
      CoreArithmeticNs214.CoreArithmeticNs3170 P.σ convexMeasureDef_462 fun r => κ (e r)) * V (fun r => κ (e r)) fun o => 𝓛.coreArithmeticDef_1086 y (combinatoricsGraphDef_204 𝓛 o)) =
      ∑ x, L (W.symm x) * ∑ κ : Unit → R → F, propIndicator (∀ j, ∑ q, card_le_of_mvpoly_poly_lem_20 convexMeasureDef_462 (κ q) j ≤ P.σ) * ∏ q, V (κ q) (x q) := by
    rw [← W.sum_comp]
    refine sum_congr rfl fun y _ => ?_
    rw [W.symm_apply_apply, e2]
  rw [e1, matrix_linear_eq_lem_9940]
  exact H

lemma combinatorics_graph_le_lem_16 {k u A : ℕ} (hA : 𝓛.k₀ + k + 𝓛.ArtinGaloisNs2632 + 𝓛.matrix_linear_prop_lem_860 +
    (𝓛.H + 1) * (𝓛.π + card 𝓛.IsMatrixLinearExistsPred280 * (u + card 𝓛.CoreArithmeticNs428 + card 𝓛.PolynomialRingsNs1906) + 1) = A) :
    𝓛.k₀ + k + 1 ≤ A ∧ CombinatoricsGraphNs838 𝓛 (A * 2 ^ 𝓛.T) ∧ card 𝓛.coreArithmeticDef_770 * u ≤ A * 2 ^ 𝓛.T := by
  have hW : card 𝓛.coreArithmeticDef_770 = 2 ^ 𝓛.T * ((𝓛.H + 1) * card 𝓛.IsMatrixLinearExistsPred280) := by simp [CoreArithmeticNs1872.coreArithmeticDef_770, Fintype.card_prod]
  subst hA
  refine ⟨?_, ?_, ?_⟩
  · have : 1 ≤ (𝓛.H + 1) * (𝓛.π + card 𝓛.IsMatrixLinearExistsPred280 * (u + card 𝓛.CoreArithmeticNs428 + card 𝓛.PolynomialRingsNs1906) + 1) := Nat.one_le_iff_ne_zero.2 (by positivity)
    omega
  · unfold CombinatoricsGraphNs838
    rw [hW]
    have e : (𝓛.k₀ + k + 𝓛.ArtinGaloisNs2632 + 𝓛.matrix_linear_prop_lem_860 + (𝓛.H + 1) * (𝓛.π + card 𝓛.IsMatrixLinearExistsPred280 * (u + card 𝓛.CoreArithmeticNs428 + card 𝓛.PolynomialRingsNs1906) + 1)) * 2 ^ 𝓛.T =
        2 ^ 𝓛.T * ((𝓛.H + 1) * card 𝓛.IsMatrixLinearExistsPred280) * (card 𝓛.CoreArithmeticNs428 + card 𝓛.PolynomialRingsNs1906) + 2 ^ 𝓛.T * ((𝓛.H + 1) * 𝓛.π + 𝓛.ArtinGaloisNs2632 + 𝓛.matrix_linear_prop_lem_860 + 1) +
          2 ^ 𝓛.T * (𝓛.k₀ + k + (𝓛.H + 1) * card 𝓛.IsMatrixLinearExistsPred280 * u + 𝓛.H) := by ring
    omega
  · rw [hW]
    have e : (𝓛.k₀ + k + 𝓛.ArtinGaloisNs2632 + 𝓛.matrix_linear_prop_lem_860 + (𝓛.H + 1) * (𝓛.π + card 𝓛.IsMatrixLinearExistsPred280 * (u + card 𝓛.CoreArithmeticNs428 + card 𝓛.PolynomialRingsNs1906) + 1)) * 2 ^ 𝓛.T =
        2 ^ 𝓛.T * ((𝓛.H + 1) * card 𝓛.IsMatrixLinearExistsPred280) * u + 2 ^ 𝓛.T * (𝓛.k₀ + k + 𝓛.ArtinGaloisNs2632 + 𝓛.matrix_linear_prop_lem_860 +
          (𝓛.H + 1) * (𝓛.π + card 𝓛.IsMatrixLinearExistsPred280 * (card 𝓛.CoreArithmeticNs428 + card 𝓛.PolynomialRingsNs1906) + 1)) := by ring
    omega

lemma combinatorics_graph_le_lem_886 {A T q k₀ k : ℕ} (hA : k₀ + k + 1 ≤ A) (hq : 1 ≤ q) (h : A * q ^ 1030 ≤ 2 ^ T) :
    2 * (A * 2 ^ T * q) ≤ 2 ^ (2 * T + 1) ∧ A * 2 ^ T ≤ 2 ^ (2 * T) ∧ q ≤ 2 ^ (2 * T + 1) ∧
      k₀ * 2 ^ T + k + 1 ≤ A * 2 ^ T := by
  have hA1 : 1 ≤ A := by omega
  have polynomial_rings_eq_lem_774 : 0 < q ^ 1030 := by positivity
  have h_step_hyp_62604 : q ^ 1 ≤ q ^ 1030 := pow_le_pow_right₀ hq (by norm_num)
  rw [pow_one] at h_step_hyp_62604
  have h_le_hyp_1160 : A * q ≤ 2 ^ T := le_trans (Nat.mul_le_mul_left _ h_step_hyp_62604) h
  have hA2 : A ≤ 2 ^ T := le_trans (Nat.le_mul_of_pos_right _ (by omega)) h_le_hyp_1160
  have norm_le_lem_540 : q ≤ 2 ^ T := le_trans (Nat.le_mul_of_pos_left _ (by omega)) h_le_hyp_1160
  have hT : 1 ≤ 2 ^ T := Nat.one_le_two_pow
  have e1 : 2 ^ (2 * T + 1) = 2 * (2 ^ T * 2 ^ T) := by ring
  have e2 : 2 ^ (2 * T) = 2 ^ T * 2 ^ T := by ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [e1, mul_comm A, mul_assoc]; gcongr
  · rw [e2]; gcongr
  · rw [e1]; nlinarith
  · nlinarith

lemma combinatorics_graph_le_lem_1784 {N q a b : ℕ} (hN : 1 ≤ N) (hq : 1000 ≤ q) (ha : a ≤ 150 * (N * q)) (hb : b ≤ 5 * (N * q)) :
    1 + (a + (10 * (N * q ^ 1020 + N * q ^ 50 + N * q ^ 100) + 10 * b)) ≤ N * q ^ 1030 := by
  have polynomial_rings_eq_lem_774 : 1 ≤ q := by omega
  have p1 : q ^ 1 ≤ q ^ 1020 := pow_le_pow_right₀ polynomial_rings_eq_lem_774 (by norm_num)
  rw [pow_one] at p1
  have h_le_hyp_5054 : q ^ 50 ≤ q ^ 1020 := pow_le_pow_right₀ polynomial_rings_eq_lem_774 (by norm_num)
  have h_le_hyp_6044 : q ^ 100 ≤ q ^ 1020 := pow_le_pow_right₀ polynomial_rings_eq_lem_774 (by norm_num)
  have h_le_hyp_1564 : q ^ 1 ≤ q ^ 10 := pow_le_pow_right₀ polynomial_rings_eq_lem_774 (by norm_num)
  rw [pow_one] at h_le_hyp_1564
  have h_eq_hyp_1038 : 1000 ≤ q ^ 10 := le_trans hq h_le_hyp_1564
  have e : N * q ^ 1030 = N * q ^ 1020 * q ^ 10 := by ring
  have m1 : N * q ≤ N * q ^ 1020 := Nat.mul_le_mul_left _ p1
  have h_le_hyp_5860 : N * q ^ 50 ≤ N * q ^ 1020 := Nat.mul_le_mul_left _ h_le_hyp_5054
  have h_le_hyp_2790 : N * q ^ 100 ≤ N * q ^ 1020 := Nat.mul_le_mul_left _ h_le_hyp_6044
  have m0 : 1 ≤ N * q ^ 1020 := Nat.one_le_iff_ne_zero.2 (by positivity)
  have val_fld_5118 : N * q ^ 1020 * 1000 ≤ N * q ^ 1020 * q ^ 10 := Nat.mul_le_mul_left _ h_eq_hyp_1038
  omega

end CoreArithmeticNs3426
end
end PlacedTensorLiouville.PlaquetteModels
