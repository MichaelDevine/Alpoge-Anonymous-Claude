module
public import Proofs.WittSubspace.WittSubspaceHelpersNsSectionWitt24

@[expose] public section

noncomputable section
namespace Arithmetic2.V.WittSubspaceNs66
open MvPolynomial WittJetPolynomials PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 Arithmetic2.WittSubspaceWeightNs10.IsValidWittAuxiliaryPolynomial Arithmetic2.WittSubspaceWeightNs10.WittSubspaceWeightsNs4 Arithmetic2.V.EffectiveForm
open Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs42 (MatrixLinearNs166 wittMvpolyPolyDef_6)
open Arithmetic2.WittSubspaceWeightNs10.Core (PolynomialRingsNs1582)
open Fintype (card)
open Arithmetic2.V.WittSubspaceNs66.WittSubspaceHelpersNs

section Section
variable {p : ℕ} [Fact p.Prime] {m : ℕ}

def wittSubspaceDef_376 {ι : Type} {r' r : ℕ} {K : Type} [Field K] (c : K) (a : ℕ) (b : Fin r → ℕ)
    (R₀ : CoreArithmeticNs16 K fun _ : (Option ι ⊕ ι) ⊕ Option ι × (Fin r' ⊕ Fin r) => m + 1) :
    CoreArithmeticNs16 K fun _ : ArtinGaloisNs64 ι r' r => m + 1 :=
  C c * X ⟨(.inr none, 0), Nat.succ_pos m⟩ ^ a *
    (∏ j, X ⟨(.inr (some j), 0), Nat.succ_pos m⟩ ^ b j) *
    rename (fun v => ⟨(.inl v.1.1, v.1.2), v.2⟩) R₀

private lemma matrix_linear_mem_lem_1114 {ι : Type} {K : Type} [Field K] (v : ConvexMeasureNs106 fun _ : ι => m + 1)
    (core_arithmetic_eq_lem_15176 : v.1.2 = 0) (a : ℕ) :
    (X v : CoreArithmeticNs16 K fun _ : ι => m + 1) ^ a ∈ IsSubmoduleAbsLePred p _ K 1 ((a : ℝ) / (p : ℝ) ^ m) := by
  rw [supp_iff_lem_50]
  intro s hs
  rw [X_pow_eq_monomial] at hs
  have hs' := support_monomial_subset hs
  rw [Finset.mem_singleton] at hs'
  subst hs'
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have hp : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  change (Finsupp.weight fun w : ConvexMeasureNs106 (fun _ : ι => m + 1) => (1 : ι → ℝ) w.1.1 * val_iff_lem_160 p w)
    (Finsupp.single v a) ≤ _
  erw [Finsupp.weight_apply, Finsupp.sum_single_index (by simp)]
  simp only [val_iff_lem_160, core_arithmetic_eq_lem_15176, Pi.one_apply, one_mul, zero_add, pow_one, nsmul_eq_mul]
  exact le_of_eq (by field_simp; ring)

private lemma sum_prod_mem_lem_184 {ι κ : Type} {K : Type} [Field K] (v : κ → ConvexMeasureNs106 fun _ : ι => m + 1)
    (core_arithmetic_eq_lem_15176 : ∀ j, (v j).1.2 = 0) (b : κ → ℕ) (s : Finset κ) :
    (∏ j ∈ s, (X (v j) : CoreArithmeticNs16 K fun _ : ι => m + 1) ^ b j) ∈
      IsSubmoduleAbsLePred p _ K 1 (((∑ j ∈ s, b j : ℕ) : ℝ) / (p : ℝ) ^ m) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [supp_iff_lem_50]
    intro a ha
    simp only [Finset.prod_empty] at ha
    rw [show (1 : CoreArithmeticNs16 K fun _ : ι => m + 1) = monomial 0 1 from rfl] at ha
    have := support_monomial_subset ha
    rw [Finset.mem_singleton] at this
    subst this
    simp [deg_ne_lem]
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    have := witt_subspace_mem_lem_190 (matrix_linear_mem_lem_1114 (p := p) (K := K) (v j) (core_arithmetic_eq_lem_15176 j) (b j)) ih
    have key : ((b j + ∑ i ∈ s, b i : ℕ) : ℝ) / (p : ℝ) ^ m =
        (b j : ℝ) / (p : ℝ) ^ m + ((∑ i ∈ s, b i : ℕ) : ℝ) / (p : ℝ) ^ m := by
      push_cast
      ring
    rw [key]
    exact this

private lemma witt_subspace_mem_of_inj_lem {ι ζ : Type} {K : Type} [Field K] (g : ι → ζ) (hg : Function.Injective g)
    {γ : ℝ} {R : CoreArithmeticNs16 K fun _ : ι => m + 1} (hR : R ∈ IsSubmoduleAbsLePred p _ K 1 γ) :
    (rename (fun v : ConvexMeasureNs106 (fun _ : ι => m + 1) => (⟨(g v.1.1, v.1.2), v.2⟩ :
      ConvexMeasureNs106 fun _ : ζ => m + 1)) R : CoreArithmeticNs16 K fun _ : ζ => m + 1) ∈ IsSubmoduleAbsLePred p (fun _ : ζ => m + 1) K 1 γ := by
  classical
  have hR' := supp_iff_lem_50.1 hR
  refine supp_iff_lem_50.2 ?_
  have hinj : Function.Injective (fun v : ConvexMeasureNs106 (fun _ : ι => m + 1) => (⟨(g v.1.1, v.1.2), v.2⟩ :
      ConvexMeasureNs106 fun _ : ζ => m + 1)) := by
    rintro ⟨⟨a, i⟩, ha⟩ ⟨⟨b, j⟩, hb⟩ h
    simp only [Subtype.mk.injEq, Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    subst h2
    rw [hg h1]
  intro a ha
  obtain ⟨a', ha', rfl⟩ := Finset.mem_image.1 ((support_rename_of_injective hinj).le ha)
  refine le_of_eq_of_le ?_ (hR' a' ha')
  simp only [deg_ne_lem]
  erw [Finsupp.weight_apply, Finsupp.weight_apply,
    Finsupp.sum_mapDomain_index (fun _ => by simp) (fun _ _ _ => by ring)]
  rfl

private lemma witt_subspace_prop_lem_814 {ι : Type} {r' r : ℕ} {K : Type} [Field K] (c : K) (a : ℕ)
    (b : Fin r → ℕ) (R₀ : CoreArithmeticNs16 K fun _ : (Option ι ⊕ ι) ⊕ Option ι × (Fin r' ⊕ Fin r) => m + 1)
    {γ : ℝ} (hR : R₀ ∈ IsSubmoduleAbsLePred p _ K 1 γ) :
    wittSubspaceDef_376 (m := m) c a b R₀ ∈ IsSubmoduleAbsLePred p _ K 1 (γ + ((a + ∑ j, b j : ℕ) : ℝ) / (p : ℝ) ^ m) := by
  have hC : (C c : CoreArithmeticNs16 K fun _ : ArtinGaloisNs64 ι r' r => m + 1) ∈ IsSubmoduleAbsLePred p _ K 1 0 := by
    rw [supp_iff_lem_50]
    intro s hs
    rw [C_apply] at hs
    have := support_monomial_subset hs
    rw [Finset.mem_singleton] at this
    subst this
    simp [deg_ne_lem]
  have h1 := witt_subspace_mem_lem_190 (witt_subspace_mem_lem_190 (witt_subspace_mem_lem_190 hC (matrix_linear_mem_lem_1114 (p := p) (K := K)
    (⟨(.inr none, 0), Nat.succ_pos m⟩ : ConvexMeasureNs106 fun _ : ArtinGaloisNs64 ι r' r => m + 1) rfl a))
    (sum_prod_mem_lem_184 (p := p) (K := K) (fun j => (⟨(.inr (some j), 0), Nat.succ_pos m⟩ :
      ConvexMeasureNs106 fun _ : ArtinGaloisNs64 ι r' r => m + 1)) (fun _ => rfl) b Finset.univ))
    (witt_subspace_mem_of_inj_lem (p := p) (K := K) Sum.inl Sum.inl_injective hR)
  have key : γ + ((a + ∑ j, b j : ℕ) : ℝ) / (p : ℝ) ^ m =
      0 + (a : ℝ) / (p : ℝ) ^ m + ((∑ j, b j : ℕ) : ℝ) / (p : ℝ) ^ m + γ := by
    push_cast
    ring
  rw [key]
  exact h1

omit [Fact p.Prime] in
private lemma witt_subspace_prop_lem_826 {ι : Type} {r' r : ℕ} {K S : Type} [Field K] [CommRing S] [Algebra K S]
    (c : K) (a : ℕ) (b : Fin r → ℕ)
    (R₀ : CoreArithmeticNs16 K fun _ : (Option ι ⊕ ι) ⊕ Option ι × (Fin r' ⊕ Fin r) => m + 1)
    (z : ArtinGaloisNs1088 p (ArtinGaloisNs64 ι r' r) S) :
    ev K _ z (wittSubspaceDef_376 (m := m) c a b R₀) = algebraMap K S c * (z (.inr none)).coeff 0 ^ a *
      (∏ j, (z (.inr (some j))).coeff 0 ^ b j) * ev K _ (fun v => z (.inl v)) R₀ := by
  unfold wittSubspaceDef_376
  rw [map_mul, map_mul, map_mul, map_pow, map_prod]
  congr 1
  · congr 1
    · congr 1
      · exact (ev K _ z).commutes c
      · congr 1
        exact PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.ideal_eq_lem_354 z _
    · refine Finset.prod_congr rfl fun j _ => ?_
      rw [map_pow]
      congr 1
      exact PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.ideal_eq_lem_354 z _
  · exact aeval_rename _ _ _

private lemma matrix_linear_le_lem_1172 {ι : Type} {K : Type} [Field K] {dep : ι → ℕ} {ω : ι → ℝ} {γ γ' : ℝ}
    {R : CoreArithmeticNs16 K dep} (h : R ∈ IsSubmoduleAbsLePred p dep K ω γ) (hγ : γ ≤ γ') : R ∈ IsSubmoduleAbsLePred p dep K ω γ' := by
  rw [supp_iff_lem_50] at h ⊢
  exact fun a ha => (h a ha).trans hγ

private lemma witt_subspace_eq_lem_1528 {F : Type} [Field F] {zmodDef_386 b U E h_step_hyp_35564 n1 polynomial_rings_not_lem_24 convexMeasureDef_106 X PolynomialRingsNs244 BinaryPolynomial MatrixLinearNs1854 ComplexAnalyticNs166 MatrixLinearNs898 : F}
    (hR : U * (MatrixLinearNs898 * zmodDef_386) = X * ComplexAnalyticNs166) (hMp : MatrixLinearNs898 * MatrixLinearNs1854 = E * polynomial_rings_not_lem_24) (h_det_hyp_20 : E * h_step_hyp_35564 = 1)
    (h12 : n1 * polynomial_rings_not_lem_24 = convexMeasureDef_106) (hP : PolynomialRingsNs244 * BinaryPolynomial = MatrixLinearNs1854) (hβ : b * convexMeasureDef_106 * U = X * BinaryPolynomial)
    (coeff_ne_zero_of_val_lem : U * E * polynomial_rings_not_lem_24 * BinaryPolynomial ≠ 0) : zmodDef_386 = b * (h_step_hyp_35564 * n1 * PolynomialRingsNs244 * ComplexAnalyticNs166) := by
  apply mul_left_cancel₀ coeff_ne_zero_of_val_lem
  linear_combination (-(U * BinaryPolynomial * zmodDef_386)) * hMp + (BinaryPolynomial * MatrixLinearNs1854) * hR -
    (U * polynomial_rings_not_lem_24 * n1 * PolynomialRingsNs244 * BinaryPolynomial * b * ComplexAnalyticNs166) * h_det_hyp_20 - (U * b * ComplexAnalyticNs166 * PolynomialRingsNs244 * BinaryPolynomial) * h12 -
    (U * b * ComplexAnalyticNs166 * convexMeasureDef_106) * hP - (MatrixLinearNs1854 * ComplexAnalyticNs166) * hβ

end Section

private lemma sum_eq_lem_728 {ι F : Type} [Fintype ι] [Field F] (X E P : F) (f g : ι → F) :
    ∑ i, X * f i * (E * g i / P) = X * E / P * ∑ i, f i * g i := by
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem witt_subspace_eq_lem_172 : IsWittSubspaceEqPred456 := by
  intro hInv hNO h_eq_hyp_688 h_step_hyp_31332 p _ m K Ω σ κ _ _ _ _ _ _ _ r' r D W l' ρ Q x A ν hQ hρ h_step_hyp_5298 hx polynomial_rings_eq_lem_5442 hν
    h_mem_hyp_2074 θ
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap K Ω).injective p
  obtain ⟨h_ne_zero_hyp_604, h_step_hyp_63450, h_le_hyp_10380, h_step_hyp_55370⟩ := hQ
  have hpos : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  obtain ⟨w, hw, hP⟩ := witt_subspace_exists_lem_122 x Q h_ne_zero_hyp_604
  have hT := witt_subspace_prop_of_witt_coeff_lem_2 hInv Q x A ν w hx hw polynomial_rings_eq_lem_5442 h_mem_hyp_2074 hP
  set T := matrix_linear_prop_of_mvpoly_poly_lem_16 p m (wittDef_24 x ν) (poly_tot_deg_mem_of_mvpoly_lem p m w (shift p m x Q)) with h_step_hyp_60652
  obtain ⟨I, hI, h_step_hyp_41578⟩ := T.support.exists_max_image
    (fun I => toLex (fun i => absDef_436 p I (finSumFinEquiv.symm i)))
    (Finset.nonempty_iff_ne_empty.2 (mt MvPolynomial.support_eq_empty.1 hT))
  have hbound : ∀ (U : Finset (Fin r' ⊕ Fin r)) (V : Finset (σ ⊕ Fin r)),
      (∀ l k, k ∈ U → wittDef_24 x ν l k ≠ 0 → l ∈ V) →
      ∑ k ∈ U, absDef_436 p I k ≤ ∑ _l ∈ V, (D + 1) * p ^ m := by
    intro U V hUV
    obtain ⟨b, hb, hle⟩ := supp_sum_exists_lem _ _ U V hUV I hI
    have hb' : b ∈ (shift p m x Q).support := by
      rw [MvPolynomial.mem_support_iff] at hb ⊢
      unfold poly_tot_deg_mem_of_mvpoly_lem at hb
      rw [coeff_weightedHomogeneousComponent] at hb
      split_ifs at hb with h
      · exact hb
      · exact absurd rfl hb
    obtain ⟨c, hc, hcle⟩ := supp_exists_lem_24 x Q b hb'
    exact hle.trans (Finset.sum_le_sum fun l _ => (hcle l).trans (h_step_hyp_63450 c hc l))
  have hper : ∀ k : Fin r, absDef_436 p I (.inr k) ≤ (D + 1) * p ^ m := by
    intro k
    have := hbound {.inr k} {.inr k} (by
      intro l k' hk' coeff_ne_zero_of_val_lem
      simp only [Finset.mem_singleton] at hk' ⊢
      subst hk'
      by_contra hl
      exact coeff_ne_zero_of_val_lem (by simp [wittDef_24, hl]))
    simpa using this
  have h_le_hyp_7034 : ∑ i, absDef_436 p I i ≤ θ * p ^ m := by
    have := hbound Finset.univ Finset.univ (by simp)
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at this
    calc _ ≤ _ := this
      _ = θ * p ^ m := by simp only [θ]; ring
  have htan : ∀ i a, ∑ l, (wittMvpolyPolyDef_6 p K x (pderiv l (ρ i))).coeff 0 *
      ((x l).coeff 0 * (ν (l, a)).coeff 0) = 0 := by
    intro i a
    rw [← hν i a]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [WittVector.mul_coeff_zero]
    ring
  have h_eq_hyp_1742 := hNO p m (l' + (r - 1) * (D + 1)) K Ω σ (Fin r) (Fin r') ρ Q x
    (fun l a => (x l).coeff 0 * (ν (l, a)).coeff 0) (fun k => (x (.inr k)).coeff 0) w h_le_hyp_10380
    (fun i j _ => by rw [hρ i]) h_step_hyp_5298 htan hw I hI
  have polynomial_rings_le_of_mvpoly_poly_lem_152 : ∀ j : Fin r, l' * p ^ m ≤ absDef_436 p I (.inr j) := by
    intro j
    have hsplit := Finset.add_sum_erase Finset.univ (fun k => absDef_436 p I (.inr k))
      (Finset.mem_univ j)
    have h_prod_mem_hyp_4 : ∑ k ∈ Finset.univ.erase j, absDef_436 p I (.inr k) ≤ (r - 1) * ((D + 1) * p ^ m) := by
      calc _ ≤ ∑ _k ∈ Finset.univ.erase j, (D + 1) * p ^ m := Finset.sum_le_sum fun k _ => hper k
        _ = _ := by simp [Finset.card_erase_of_mem]
    have h1 : (l' + (r - 1) * (D + 1)) * p ^ m = l' * p ^ m + (r - 1) * ((D + 1) * p ^ m) := by
      ring
    omega
  have h_le_hyp_14380 : deg_ne_lem p 1 I ≤ θ := by
    rw [WittSubspaceHelpersNs.sum_eq_lem_1924, div_le_iff₀ hpos]
    exact_mod_cast h_le_hyp_7034
  refine ⟨wittSubspaceDef_1052 (p := p) (m := m) K σ r' r w Q I, witt_subspace_prop_of_supp_lem_2 D w Q h_step_hyp_63450 I, ?_, ?_⟩
  · rw [witt_subspace_prop_of_witt_lem_74]
    exact MvPolynomial.mem_support_iff.1 hI
  intro e ε N e₀ h_step_hyp_18132 he₀
  obtain ⟨R₀, hR₀, h_step_hyp_56572⟩ := h_step_hyp_31332 p m K (σ ⊕ Fin r) (Fin r' ⊕ Fin r) Q D
    (5 * W + D + 3 * ∑ l, (e l).natAbs) θ e ε N I (h_step_hyp_55370 e ε N h_step_hyp_18132) h_le_hyp_14380
  refine ⟨wittSubspaceDef_376 (m := m) ((e₀ : K)⁻¹ ^ (∑ i, absDef_436 p I i)) (θ * p ^ m - ∑ a, absDef_436 p I (.inl a))
    (fun j => absDef_436 p I (.inr j) - l' * p ^ m) R₀, ?_, ?_⟩
  · refine matrix_linear_le_lem_1172 (witt_subspace_prop_lem_814 _ _ _ R₀ hR₀) ?_
    have hab : θ * p ^ m - ∑ a, absDef_436 p I (.inl a) + ∑ j, (absDef_436 p I (.inr j) - l' * p ^ m) ≤
        2 * θ * p ^ m := by
      have h1 : ∑ j, (absDef_436 p I (.inr j) - l' * p ^ m) ≤ ∑ j, absDef_436 p I (.inr j) :=
        Finset.sum_le_sum fun j _ => Nat.sub_le _ _
      have h2 : ∑ j : Fin r, absDef_436 p I (.inr j) ≤ ∑ i, absDef_436 p I i := by
        rw [Fintype.sum_sum_type]
        exact Nat.le_add_left _ _
      have h3 := Nat.sub_le (θ * p ^ m) (∑ a, absDef_436 p I (.inl a))
      have h4 : 2 * θ * p ^ m = θ * p ^ m + θ * p ^ m := by ring
      omega
    have log_height_le_lem_26 : (((θ * p ^ m - ∑ a, absDef_436 p I (.inl a) +
        ∑ j, (absDef_436 p I (.inr j) - l' * p ^ m) : ℕ) : ℝ)) / (p : ℝ) ^ m ≤ 2 * θ := by
      rw [div_le_iff₀ hpos]
      exact_mod_cast (hab.trans_eq (by ring))
    push_cast at log_height_le_lem_26 ⊢
    linarith
  intro Ω' _ _ _ _ u' t u β y π x' hu hπ ht hxu hy combinatoricsGraphDef_90 hβ
  have : CharP Ω' p := charP_of_injective_algebraMap (algebraMap K Ω').injective p
  have hx' : ∀ l, (x' l).coeff 0 ≠ 0 := fun l => by
    simp only [x', ArtinGaloisNs1088.map, WittVector.map_coeff]
    exact (map_ne_zero _).2 (hx l)
  have h_coeff_eq_hyp_48 : shift p m x' Q = (shift p m x Q).map (algebraMap Ω Ω') := by
    have h := witt_subspace_eq_of_coeff_lem_6 (m := m) (IsScalarTower.toAlgHom K Ω Ω') x Q
    rw [IsScalarTower.coe_toAlgHom] at h
    exact h.symm
  have hw' : WittSubspaceWeightNs2 p m w (shift p m x' Q) := h_coeff_eq_hyp_48 ▸ core_arithmetic_eq_of_matrix_lem_280 _ hw
  have hwI := supp_mem_lem_70 (p := p) (m := m) (wittDef_24 x ν) w _ I hI
  have hR := h_step_hyp_56572 Ω' x' u' t u y w hx' hu ht hxu hy hw' hwI
  have hE : ((e₀ : Ω')) ≠ 0 := by
    rw [Ne, CharP.intCast_eq_zero_iff Ω' p]
    exact he₀
  obtain ⟨hA1, hA2⟩ := combinatoricsGraphDef_90
  choose convexMeasureDef_440 h_eq_hyp_356 using hA1
  choose norm_exists_lem_166 h_step_hyp_11240 val_lt_lem_128 h_step_hyp_30192 h_eq_hyp_9806 h_step_hyp_24840 using hA2
  set E : Ω' := (e₀ : Ω') with h_step_hyp_46612
  set π₀ : Option (Fin r) → Ω' := fun o => (π o).coeff 0 with hπ₀
  let M : Fin r' ⊕ Fin r → Fin r' ⊕ Fin r → Ω' := fun b a =>
    Sum.elim (fun b' => Sum.elim (fun a' => if b' = a' then E * π₀ none else 0)
        (fun j => E * h_step_hyp_11240 j b' / π₀ (some j)) a)
      (fun i => Sum.elim (fun _ => 0) (fun j => E * val_lt_lem_128 j i / π₀ (some j)) a) b
  let MatrixLinearNs540 : κ → Fin r' ⊕ Fin r → Ω' := fun k a =>
    Sum.elim (fun a' => E * convexMeasureDef_440 a' k) (fun j => E * norm_exists_lem_166 j k / π₀ (some j)) a
  have hcol : (fun l a => (x' l).coeff 0 * ((y (some l, a)).coeff 0 +
      e l * (y (none, a)).coeff 0 / u.coeff 0)) = fun l a =>
      (∑ b, algebraMap Ω Ω' (wittDef_24 x ν l b) * M b a) +
        ∑ k, algebraMap Ω Ω' ((x l).coeff 0 * A l k) * MatrixLinearNs540 k a := by
    funext l a
    have h_coeff_eq_hyp_44 : (x' l).coeff 0 = algebraMap Ω Ω' ((x l).coeff 0) := by
      simp [x', ArtinGaloisNs1088.map, WittVector.map_coeff]
    rcases a with a | j
    · have h := h_eq_hyp_356 a l
      simp only at h
      have hY : (y (some l, .inl a)).coeff 0 + ↑(e l) * (y (none, .inl a)).coeff 0 / u.coeff 0 =
          E * (π₀ none * algebraMap Ω Ω' ((ν (l, a)).coeff 0) +
            ∑ k, algebraMap Ω Ω' (A l k) * convexMeasureDef_440 a k) := by
        rw [← h]
        field_simp
      rw [h_coeff_eq_hyp_44, hY]
      simp only [Fintype.sum_sum_type, wittDef_24, M, MatrixLinearNs540, Sum.elim_inl, Sum.elim_inr, mul_zero,
        Finset.sum_const_zero, add_zero, mul_ite, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
        map_mul]
      simp only [mul_add, Finset.mul_sum]
      congr 1
      · ring
      · exact Finset.sum_congr rfl fun k _ => by ring
    · have h := h_step_hyp_24840 j l
      simp only at h
      have h_step_hyp_38302 : π₀ (some j) ≠ 0 := hπ (some j)
      have hY : (y (some l, .inr j)).coeff 0 + ↑(e l) * (y (none, .inr j)).coeff 0 / u.coeff 0 =
          E * (∑ k, algebraMap Ω Ω' (A l k) * norm_exists_lem_166 j k +
            ∑ a, algebraMap Ω Ω' ((ν (l, a)).coeff 0) * h_step_hyp_11240 j a +
            Sum.elim (fun _ => 0) (val_lt_lem_128 j) l) / π₀ (some j) := by
        rw [← h]
        field_simp
      rw [h_coeff_eq_hyp_44, hY]
      rcases l with s | i0
      · simp [Fintype.sum_sum_type, wittDef_24, M, MatrixLinearNs540]
        simp only [sum_eq_lem_728]
        ring
      · simp [Fintype.sum_sum_type, wittDef_24, M, MatrixLinearNs540]
        simp only [apply_ite (algebraMap Ω Ω'), map_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
          Finset.mem_univ, ite_true, sum_eq_lem_728]
        ring
  have matrixLinearDef_1242 : matrix_linear_prop_of_mvpoly_poly_lem_16 p m (fun l a => (x' l).coeff 0 * ((y (some l, a)).coeff 0 +
      e l * (y (none, a)).coeff 0 / u.coeff 0)) (poly_tot_deg_mem_of_mvpoly_lem p m w (shift p m x' Q)) =
      matrix_linear_prop_of_mvpoly_poly_lem_16 p m M (T.map (algebraMap Ω Ω')) := by
    rw [hcol, h_coeff_eq_hyp_48, ← witt_subspace_eq_lem_3470,
      hInv p m K Ω (σ ⊕ Fin r) κ (Fin r' ⊕ Fin r) Q x (fun l k => (x l).coeff 0 * A l k) w hw polynomial_rings_eq_lem_5442
        Ω' _ MatrixLinearNs540, h_step_hyp_60652, polynomial_rings_eq_lem_446, sum_eq_of_prime_lem_2]
  have hM : ∀ i j, finSumFinEquiv j < finSumFinEquiv i → M i j = 0 := by
    rintro (i | i) (j | j) h <;>
      simp only [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, Fin.lt_def,
        Fin.val_castAdd, Fin.val_natAdd] at h
    · have hij : i ≠ j := fun hij => by subst hij; exact lt_irrefl _ h
      simp [M, hij]
    · exact absurd h (by have := i.isLt; omega)
    · simp [M]
    · simp [M, h_eq_hyp_9806 j i (by rw [Fin.lt_def]; omega)]
  have h_eq_hyp_6180 := coeff_prod_eq_of_supp_lem_2 h_eq_hyp_688 (T.map (algebraMap Ω Ω')) I M
    (fun I' h => h_step_hyp_41578 I' (MvPolynomial.support_map_subset _ _ h)) hM
  rw [matrixLinearDef_1242, h_eq_hyp_6180, MvPolynomial.coeff_map] at hR
  have h_ne_zero_hyp_1696 := congrArg (fun z : WittVector p Ω' => z.coeff 0 ^ p ^ m) hβ
  simp only [← WittVector.constantCoeff_apply, map_mul, map_pow, map_prod] at h_ne_zero_hyp_1696
  rw [witt_subspace_prop_of_witt_lem_74, witt_subspace_prop_lem_826]
  simp only [WittVector.constantCoeff_apply, mul_pow, ← pow_mul] at h_ne_zero_hyp_1696
  have nat_deg_lt_fld_2 : ∀ o, π₀ o ≠ 0 := hπ
  have h_sum_hyp_34 : ∑ a, absDef_436 p I (.inl a) ≤ θ * p ^ m := by
    refine le_trans ?_ h_le_hyp_7034
    rw [Fintype.sum_sum_type]
    exact Nat.le_add_right _ _
  have hMp : (∏ i, M i i ^ absDef_436 p I i) * ∏ j, π₀ (some j) ^ absDef_436 p I (.inr j) =
      E ^ (∑ i, absDef_436 p I i) * π₀ none ^ (∑ a, absDef_436 p I (.inl a)) := by
    rw [Fintype.prod_sum_type, Fintype.sum_sum_type, mul_assoc, ← Finset.prod_mul_distrib]
    have h1 : ∀ a : Fin r', M (.inl a) (.inl a) = E * π₀ none := fun a => by simp [M]
    have h2 : ∀ j : Fin r, M (.inr j) (.inr j) ^ absDef_436 p I (.inr j) * π₀ (some j) ^ absDef_436 p I (.inr j) =
        E ^ absDef_436 p I (.inr j) := fun j => by
      rw [← mul_pow]
      congr 1
      simp only [M, Sum.elim_inr, h_step_hyp_30192, mul_one]
      field_simp [nat_deg_lt_fld_2 (some j)]
    simp only [h1, h2, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    ring
  refine witt_subspace_eq_lem_1528 hR hMp (E := E ^ (∑ i, absDef_436 p I i)) ?_ (n1 := π₀ none ^ (θ * p ^ m -
    ∑ a, absDef_436 p I (.inl a))) (h12 := by rw [← pow_add, Nat.sub_add_cancel h_sum_hyp_34]) ?_ h_ne_zero_hyp_1696 ?_
  · rw [map_pow, map_inv₀, map_intCast, ← mul_pow, mul_inv_cancel₀ hE, one_pow]
  · rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    change (π (some j)).coeff 0 ^ (absDef_436 p I (.inr j) - l' * p ^ m) *
      (π (some j)).coeff 0 ^ (l' * p ^ m) =
      (π (some j)).coeff 0 ^ absDef_436 p I (.inr j)
    rw [← pow_add, Nat.sub_add_cancel (polynomial_rings_le_of_mvpoly_poly_lem_152 j)]
  · refine mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hu) (pow_ne_zero _ hE))
      (pow_ne_zero _ (nat_deg_lt_fld_2 none))) (pow_ne_zero _ ?_)
    exact Finset.prod_ne_zero_iff.2 fun j _ => nat_deg_lt_fld_2 (some j)


end Arithmetic2.V.WittSubspaceNs66
