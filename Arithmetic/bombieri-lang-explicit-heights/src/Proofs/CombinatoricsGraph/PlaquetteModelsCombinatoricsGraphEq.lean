module

public import Proofs.CoreArithmetic.PlaquetteModelsCoreArithmetic1988
import Proofs.CombinatoricsGraph.PlaquetteModelsInjSumLe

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
  have u : ∀ z, (∃! s : coreArithmeticDef_770 × PolynomialRingsNs1906, tg s.1 s.2 = z) → ∃! s : coreArithmeticDef_770 × PolynomialRingsNs1906, tg (τ s.1) s.2 = z := fun z =>
    ((τ.prodCongr (Equiv.refl PolynomialRingsNs1906)).existsUnique_congr fun _ => Iff.rfl).2
  have n : ∀ t, (∀ b j s, tg (τ j) s ≠ some (.inr (t, b))) ↔ ∀ b j s, tg j s ≠ some (.inr (t, b)) := fun t =>
    forall_congr' fun b => (τ.surjective.forall (p := fun j => ∀ s, tg j s ≠ some (.inr (t, b)))).symm
  refine ⟨fun o => u _ (h.1 o), fun t => (h.2.1 t).imp (fun a b => u _ (a b)) (n t).2, fun x => ?_⟩
  rw [h.2.2]
  refine sum_congr rfl fun y _ => ?_
  simp only [n]
  exact congrArg _ (Equiv.prod_comp τ fun j => E (Sum.elim (artin_galois_le_lem_820 j) fun p =>
    (tg j p.1).elim 0 (Sum.elim x fun t => y t.1) p.2)).symm

lemma abs_exists_lem_66 {coreArithmeticDef_770 PolynomialRingsNs1906 : Type} [Fintype coreArithmeticDef_770] [Fintype PolynomialRingsNs1906] (tg : coreArithmeticDef_770 → PolynomialRingsNs1906 → Option (MatrixLinearNs1324 ⊕ coreArithmeticDef_830 × Bool))
    (τ : Equiv.Perm coreArithmeticDef_770) : #{s : coreArithmeticDef_770 × PolynomialRingsNs1906 | ∃ t, tg (τ s.1) s.2 = some (.inr t)} =
      #{s : coreArithmeticDef_770 × PolynomialRingsNs1906 | ∃ t, tg s.1 s.2 = some (.inr t)} :=
  card_equiv (τ.prodCongr (Equiv.refl PolynomialRingsNs1906)) fun s => by simp

variable {ν : MatrixLinearNs1324 ≃ ArtinGaloisNs846 𝓛} {mvpolyPolyDef_574 : Option coreArithmeticDef_830 ↪ (Option CombinatoricsGraphNs618 → F)} {ArtinGaloisNs636 : (ι → F) → Prop}
  {artin_galois_le_lem_820 : (ι → F) → 𝓛.coreArithmeticDef_770 → 𝓛.CoreArithmeticNs428 → F} {tg : (ι → F) → 𝓛.coreArithmeticDef_770 → 𝓛.PolynomialRingsNs1906 → Option (MatrixLinearNs1324 ⊕ coreArithmeticDef_830 × Bool)}
  {E : (𝓛.coreArithmeticDef_382 → F) → ConvexMeasureNs1494} {v : (ι → F) → (MatrixLinearNs1324 → ArtinGaloisJoinNs (𝓛.l + 1)) → ConvexMeasureNs1494} {s N q σ : ℕ}

lemma sum_le_lem_1108 (hF : CoreArithmeticNs2252 s fun x => coreArithmeticDef_614 (coreArithmeticDef_2254 ν) mvpolyPolyDef_574 (artin_galois_le_lem_820 x) (tg x)) (h1 : CombinatoricsGraphNs838 𝓛 N) (h2 : 2 * (N * q) ≤ 2 ^ σ)
    (h3 : card CombinatoricsGraphNs618 + σ + 2 * 𝓛.T + 10 ^ 5 ≤ q) : ∃ τ : (ι → F) → Equiv.Perm 𝓛.coreArithmeticDef_770,
    CoreArithmeticNs2252 (s + N * q ^ 50) (fun x => coreArithmeticDef_614 (coreArithmeticDef_2254 ν) mvpolyPolyDef_574 (fun j => artin_galois_le_lem_820 x (τ x j)) fun j => tg x (τ x j)) ∧
    ∀ x c, (𝓛.H + 1) * ∑ a : BitHypercube 𝓛.T × 𝓛.IsMatrixLinearExistsPred280, wt (fun s => IsCoreArithmeticExistsPred134 ν ((tg x (τ x (a.1, c, a.2)) s).bind Sum.getLeft?)) ≤
      ∑ p, wt (fun s => IsCoreArithmeticExistsPred134 ν ((tg x (τ x p) s).bind Sum.getLeft?)) + (𝓛.H + 1) * card 𝓛.PolynomialRingsNs1906 := by
  have hr := h1.core_arithmetic_le_lem_6086 (CombinatoricsGraphNs618 := CombinatoricsGraphNs618) (q := q) (by omega)
  obtain ⟨τ, t1, t2⟩ := CoreArithmeticNs2252.sum_le_lem_524 (q := q ^ 2)
    ((Equiv.prodAssoc (BitHypercube 𝓛.T) 𝓛.IsMatrixLinearExistsPred280 (Fin (𝓛.H + 1))).trans ((Equiv.refl _).prodCongr (.prodComm ..)))
    (CoreArithmeticNs286 := 𝓛.CoreArithmeticNs428 ⊕ 𝓛.PolynomialRingsNs1906 × ((Bool ⊕ 𝓛.WittSubspaceNs754) ⊕ Option CombinatoricsGraphNs618 ⊕ Unit))
    ⟨fun s => .inr (s, .inl (.inl false)), fun _ _ h => by simpa using h⟩ hr h2 (by nlinarith)
  refine ⟨fun x => τ (coreArithmeticDef_614 (coreArithmeticDef_2254 ν) mvpolyPolyDef_574 (artin_galois_le_lem_820 x) (tg x)), (hF.comp t2).le ?_ fun x => rfl, fun x c => ?_⟩
  · have : Fact (2 ≤ q) := ⟨by omega⟩
    have : N * q + N * q * (q ^ 2) ^ 20 ≤ N * q ^ 50 := by
      have : N * q ≤ N * q ^ 1 := by simp
      rw [← pow_mul]; nb
    rw [Fintype.card_prod]; omega
  · have := t1 (coreArithmeticDef_614 (coreArithmeticDef_2254 ν) mvpolyPolyDef_574 (artin_galois_le_lem_820 x) (tg x)) c
    rw [Fintype.card_fin] at this
    rw [Equiv.sum_comp (τ _) fun p => wt fun s => IsCoreArithmeticExistsPred134 ν ((tg x p s).bind Sum.getLeft?)]
    exact this

theorem combinatorics_graph_prop_of_abs_lem_10 (c0 : mvpolyPolyDef_574 none = 0) (c1 : ∀ t, mvpolyPolyDef_574 (some t) none = 1)
    (hF : CoreArithmeticNs2252 s fun x => coreArithmeticDef_614 (coreArithmeticDef_2254 ν) mvpolyPolyDef_574 (artin_galois_le_lem_820 x) (tg x)) (hw : ∀ x, ArtinGaloisNs636 x → IsCoreArithmeticPropPred32 E (artin_galois_le_lem_820 x) (tg x) (v x))
    (hc : ∀ x, ArtinGaloisNs636 x → #{p : 𝓛.coreArithmeticDef_770 × 𝓛.PolynomialRingsNs1906 | ∃ t, tg x p.1 p.2 = some (.inr t)} ≤ 𝓛.ArtinGaloisNs2632 * 2 ^ 𝓛.T)
    (h1 : CombinatoricsGraphNs838 𝓛 N) (h2 : 2 * (N * q) ≤ 2 ^ σ) (h3 : card CombinatoricsGraphNs618 + σ + 𝓛.b + 4 * 𝓛.T + 10 ^ 5 ≤ q)
    (h4 : card 𝓛.PolynomialRingsNs1906 ≤ 2 ^ 𝓛.T) : ∃ sum_exists_of_abs_lem : (ι → F) → WittSubspaceNs422 𝓛,
    (∀ x, ArtinGaloisNs636 x → (sum_exists_of_abs_lem x).ConvexMeasureSitesNs2 ∧ ∀ w, (sum_exists_of_abs_lem x).val E w = v x fun o => w (ν o)) ∧
    CoreArithmeticNs2528 ArtinGaloisNs636 (s + N * q ^ 50 + N * q ^ 100) fun x (y : BitHypercube 𝓛.T × Option _) => y.2.elim 1 ((sum_exists_of_abs_lem x).coreArithmeticDef_102 y.1) := by
  obtain ⟨τ, t1, t2⟩ := sum_le_lem_1108 hF h1 h2 (by omega)
  have hw' := fun x hx => combinatorics_graph_eq_lem_1536 (hw x hx) (τ x)
  have hc' := fun x hx => (abs_exists_lem_66 (tg x) (τ x)).trans_le (hc x hx)
  have ho := fun x hx => core_arithmetic_prop_of_abs_lem_16 (hw' x hx) (hc' x hx)
  exact ⟨_, fun x hx => ⟨core_arithmetic_prop_of_sum_lem_66 (ho x hx) (hw' x hx) h4 (t2 x), core_arithmetic_iff_lem_734 (ho x hx) (hw' x hx)⟩,
    control hw' c0 c1 t1 hc' h1 (le_trans (by nlinarith) h2) h3⟩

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
  have H := h.2 Unit (by simpa) (fun w => L ((IsCombinatoricsGraphIffPred16 𝓛).symm w)) (fun _ => h1 _)
    (by rwa [(IsCombinatoricsGraphIffPred16 𝓛).symm.sum_comp fun y => norm_integral_eq_of_measurable_lem P.MatrixLinearNs718.D (L y)])
  rw [← (IsCombinatoricsGraphIffPred16 𝓛).sum_comp, ← (IsCombinatoricsGraphIffPred16 𝓛).sum_comp] at H
  simp only [Equiv.symm_apply_apply, Fintype.prod_unique, Fintype.sum_unique] at H
  convert H using 4 with y _ y
  · exact congrArg f ((IsCombinatoricsGraphIffPred16 𝓛).left_inv y).symm
  simp only [← tensor_liouville_eq_zero_lem_10, mul_assoc]
  rw [sum_exists_of_inj_lem_2 0 e e.injective fun κ => propIndicator (CoreArithmeticNs214.CoreArithmeticNs3170 P.σ convexMeasureDef_462 κ) * V κ fun o => 𝓛.coreArithmeticDef_1086 y (combinatoricsGraphDef_204 𝓛 o)]
  exact (Fintype.sum_equiv (Equiv.funUnique Unit _) _ _ fun _ => rfl).symm

lemma combinatorics_graph_le_lem_16 {k u A : ℕ} (hA : 𝓛.k₀ + k + 𝓛.ArtinGaloisNs2632 + 𝓛.matrix_linear_prop_lem_860 +
    (𝓛.H + 1) * (𝓛.π + card 𝓛.IsMatrixLinearExistsPred280 * (u + card 𝓛.CoreArithmeticNs428 + card 𝓛.PolynomialRingsNs1906) + 1) = A) :
    𝓛.k₀ + k + 1 ≤ A ∧ CombinatoricsGraphNs838 𝓛 (A * 2 ^ 𝓛.T) ∧ card 𝓛.coreArithmeticDef_770 * u ≤ A * 2 ^ 𝓛.T := by
  have coreArithmeticDef_1054 : card 𝓛.coreArithmeticDef_770 = 2 ^ 𝓛.T * ((𝓛.H + 1) * card 𝓛.IsMatrixLinearExistsPred280) := by simp
  have e : A = 𝓛.k₀ + k + 𝓛.ArtinGaloisNs2632 + 𝓛.matrix_linear_prop_lem_860 + (𝓛.H + 1) * 𝓛.π + (𝓛.H + 1) * card 𝓛.IsMatrixLinearExistsPred280 * u +
      (𝓛.H + 1) * card 𝓛.IsMatrixLinearExistsPred280 * (card 𝓛.CoreArithmeticNs428 + card 𝓛.PolynomialRingsNs1906) + (𝓛.H + 1) := by rw [← hA]; ring
  refine ⟨by omega, ?_, ?_⟩
  · rw [CombinatoricsGraphNs838, coreArithmeticDef_1054, mul_assoc, ← mul_add, mul_comm]
    exact Nat.mul_le_mul_right _ (by omega)
  · rw [coreArithmeticDef_1054, mul_assoc, mul_comm]
    exact Nat.mul_le_mul_right _ (by omega)

lemma combinatorics_graph_le_lem_886 {A T q k₀ k : ℕ} (hA : k₀ + k + 1 ≤ A) (hq : 1 ≤ q) (h : A * q ^ 1030 ≤ 2 ^ T) :
    2 * (A * 2 ^ T * q) ≤ 2 ^ (2 * T + 1) ∧ A * 2 ^ T ≤ 2 ^ (2 * T) ∧ q ≤ 2 ^ (2 * T + 1) ∧
      k₀ * 2 ^ T + k + 1 ≤ A * 2 ^ T := by
  have h_le_hyp_10526 : A * q ≤ 2 ^ T := (Nat.mul_le_mul_left A (Nat.le_self_pow (by omega) q)).trans h
  have hA2 : A ≤ 2 ^ T := (Nat.le_mul_of_pos_right _ hq).trans h_le_hyp_10526
  have norm_le_lem_540 : q ≤ 2 ^ T := (Nat.le_mul_of_pos_left _ (by omega)).trans h_le_hyp_10526
  have e2 : 2 ^ (2 * T) = 2 ^ T * 2 ^ T := by rw [two_mul, pow_add]
  clear h
  refine ⟨?_, by rw [e2]; gcongr, norm_le_lem_540.trans (core_arithmetic_eq_lem_192 (by omega)), ?_⟩
  · rw [pow_succ, e2, mul_right_comm A, mul_comm 2]; gcongr
  · have h1 := Nat.mul_le_mul_right (2 ^ T) hA
    have h2 := Nat.le_mul_of_pos_right (k + 1) (Nat.two_pow_pos T)
    rw [add_assoc, add_mul] at h1
    omega

lemma combinatorics_graph_le_lem_1784 {N q a b : ℕ} (hN : 1 ≤ N) (hq : 1000 ≤ q) (ha : a ≤ 150 * (N * q)) (hb : b ≤ 5 * (N * q)) :
    1 + (a + (10 * (N * q ^ 1020 + N * q ^ 50 + N * q ^ 100) + 10 * b)) ≤ N * q ^ 1030 := by
  have p : ∀ i j, i ≤ j → N * q ^ i ≤ N * q ^ j := fun i j h =>
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) h)
  have h0 := p 0 1020 (by omega)
  have h1 := p 1 1020 (by omega)
  have h2 := p 50 1020 (by omega)
  have h3 := p 100 1020 (by omega)
  have h4 := p (1020 + 1) 1030 (by omega)
  have h5 := Nat.mul_le_mul_left (N * q ^ 1020) hq
  rw [pow_succ, ← mul_assoc] at h4
  rw [pow_zero] at h0
  rw [pow_one] at h1
  omega

end CoreArithmeticNs3426
end
end PlacedTensorLiouville.PlaquetteModels
