module
public import Proofs.ArtinGalois.CurvesArtinGaloisKernel
public import Proofs.WittSubspace.WittSubspaceNs952LogEq50

@[expose] public section

noncomputable section
namespace Corollaries.Curves
open NumberField Module Polynomial IntermediateField Arithmetic2.V Arithmetic2.V.EffectiveForm AbcStatement Corollaries.CoreArithmeticNs1128 Finset
open Corollaries.Curves.WittSubspaceNs952

def wittSubspaceDef_190 (abelianHeightsDef_240 I : ℕ) : ℝ := 100 * (1 + I * 2 ^ I) * (abelianHeightsDef_240 + 1)

set_option maxHeartbeats 4000000 in
open Classical Arithmetic2.AbelianHeightsRootsNs.Frame.Local2 Arithmetic2.CoreArithmeticNs3454.CoreArithmeticNs2000 in
theorem witt_subspace_prop_lem_850 (hpf : InfPlaceFinPlaceLogStruct4) (h_le_hyp_9768 : FinPlaceFinrankLogStruct4) (h_eq_hyp_4880 : CoreArithmeticNs336)
    (h_step_hyp_49996 : CoreArithmeticNs3978) (h_step_hyp_9862 : CoreArithmeticNs2608) (IrredStruct2 : SumStruct96) (h_step_hyp_34686 : InfPlaceFinPlaceStruct4)
    {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {𝓑 : CombinatoricsGraphNs10 F K} {M : Type} [Fintype M]
    [DecidableEq M] (P : MatrixLinearDefsNs2 𝓑.D (𝓑.WittSubspaceNs16 ⊕ M)) (j : 𝓑.WittSubspaceNs16 ↪ M) (o : M) (a₀ a₁ : 𝓑.WittSubspaceNs16) (k : ℕ)
    (ho : o ∉ Set.range j) (z : CoreArithmeticNs62 P.L F) (S Sc h_step_hyp_44804 : Finset F) (Ξ h_step_hyp_16826 h_step_hyp_6744 : M → Finset P.L) (h_step_hyp_22786 h_step_hyp_29174 : Finset K)
    (c : 𝓑.WittSubspaceNs16 → F) (h : M → P.L) (m : 𝓑.WittSubspaceNs16 → ℕ) (e : 𝓑.WittSubspaceNs16 → 𝓑.WittSubspaceNs16 → ℕ) (r N : ℕ) (E Hc : ℝ)
    (hconst : ∀ c : F, algebraMap F P.L c ∈ z.A ∧ z.val (algebraMap F P.L c) = c)
    (hc : ∀ i, ∀ u ∈ h_step_hyp_6744 i, u ∈ Ξ i ∧ u ∈ h_step_hyp_16826 i)
    (core_arithmetic_eq_lem_15176 : ∀ i, ∀ f ∈ h_step_hyp_22786, P.x (.inr i) f ∈ Ξ i ∧ P.x (.inr i) f ∈ h_step_hyp_16826 i)
    (h0 : ∀ i, ∀ f ∈ h_step_hyp_29174, P.x (.inr i) f ∈ Ξ i)
    (hdiff : ∀ i l, l ≠ i → P.x (.inr i) 𝓑.t - P.x (.inr l) 𝓑.t ∈ Ξ i ∪ h_step_hyp_16826 i)
    (log_height_finrank_le_lem_62 : ∀ i ∉ insert o (Set.range j), artin_galois_eq_lem_56 P j o a₀ a₁ i ∈ Ξ i)
    (sumDef_588 : ∀ i, ∀ u ∈ Ξ i ∪ h_step_hyp_16826 i, z.val u ≠ 0 ∧ z.val (P.pd (.inr i) u) ≠ 0)
    (abelianHeightsDef_556 : ∀ i a, suppCoeffDef P (.inr i) a ∈ z.A ∧ P.x (.inr i) (𝓑.D (𝓑.s a)) ∈ z.A)
    (hdc : ∀ a b, matrixDef_28 P j a b ∈ z.A)
    (h_step_hyp_42908 : ∀ a, ∀ i ∉ Set.range j, z.val (combinatoricsGraphDef_376 P j a i) ≠ 0)
    (hh : ∀ i, z.val (h i) ≠ 0)
    (polynomial_rings_eq_lem_5442 : ∀ i ∉ insert o (Set.range j), z.val (MatrixLinearNs108 P j o a₀ a₁ i) ≠ 0)
    (h_card_ne_zero_hyp : ∀ a, c a ≠ 0 ∧ 0 < m a ∧ ∀ b, e a b ≤ 2 ^ Fintype.card 𝓑.WittSubspaceNs16 * m a) (hr : 0 < r) (hN : 0 < N)
    (hinv : ∀ a ∈ z.A, z.val a ≠ 0 → a⁻¹ ∈ z.A) (h_le_hyp_12420 : (N : F) ∈ S)
    (h_nonempty_hyp : h_step_hyp_22786.Nonempty) (h_subset_hyp_98 : Sc ⊆ S) (h_le_hyp_6244 : ∀ s ∈ Sc ∪ h_step_hyp_44804, ht s ≤ Hc) (h_ne_zero_hyp_124 : 0 ≤ Hc)
    (hcov : ∀ i (w : FinitePlace F), (∀ s ∈ S, w s = 1) → ∃ u ∈ h_step_hyp_22786, w (z.val (P.x (.inr i) u)) = 1 ∧
      ∀ a b, w (z.val (suppCoeffDef P (.inr i) a)) ≤ w (z.val (P.x (.inr i) (𝓑.D u))) ∧
        w (z.val (suppCoeffDef P (.inr i) a) * z.val (P.x (.inr i) (𝓑.D (𝓑.s b))) -
          z.val (P.x (.inr i) (𝓑.D (𝓑.s a))) * z.val (suppCoeffDef P (.inr i) b)) ≤
            w (z.val (P.x (.inr i) (𝓑.D u))) ^ 3)
    (h_step_hyp_49282 : ∀ (w : AbsoluteValue F ℝ) (μ : M → ℝ), (IsNonarchimedean w ∨ ∀ n : ℕ, (n : ℝ) ≤ w n) →
      (∀ i, 0 < μ i) →
      (∀ ν : ℝ, 1 ≤ ν → (∀ s ∈ Sc, w s ≤ ν) → (∀ s ∈ h_step_hyp_44804, w s ≤ ν) → (∀ i, ∀ u ∈ h_step_hyp_6744 i, w (z.val (P.pd (.inr i) u / u)) ≤ μ i) →
        (∀ i, w (z.val (h i)) ≤
          max 1 (w (N : F)) * max 1 (w (N : F)⁻¹) * μ i ^ r * ν ^ ((r : ℝ) / (k + 1))) ∧
        ((∀ i l, l ≠ i → w (z.val (P.x (.inr i) 𝓑.t - P.x (.inr l) 𝓑.t))⁻¹ ≤ μ i) → ∀ a i,
          w (c a * z.val (combinatoricsGraphDef_376 P j a i) ^ m a) ≤ max 1 (w (N : F)) * max 1 (w (N : F)⁻¹) *
            ((∏ b, μ (j b) ^ e a b) * μ i ^ m a * ν ^ ((m a : ℝ) / (k + 1))))) ∧
      (IsNonarchimedean w → (∀ s ∈ Sc, w s ≤ 1) → w (N : F) = 1 →
        (∀ i a, w (z.val (suppCoeffDef P (.inr i) a)) ≤ μ i) →
        (∀ i, w (z.val (h i)) ≤ μ i ^ r) ∧ ∀ a b, w (c a * z.val (matrixDef_28 P j a b) ^ m a) ≤
          ∏ b', μ (j b') ^ e a b'))
    (hE : 0 ≤ E)
    (hsF : ConvexMeasurePermNs (P.pd ∘ Sum.inr) z (S.map ⟨algebraMap F P.L, (algebraMap F P.L).injective⟩) Ξ E)
    (hsB : ConvexMeasurePermNs (P.pd ∘ Sum.inr) z (S.map ⟨algebraMap F P.L, (algebraMap F P.L).injective⟩) h_step_hyp_16826 E) :
    (∀ i, ConvexMeasurePermNs (fun _ : Unit => P.pd (.inr i)) z (S.map ⟨algebraMap F P.L, (algebraMap F P.L).injective⟩)
      (fun _ => h_step_hyp_29174.map ⟨P.x (.inr i), (P.x (.inr i)).injective⟩)
        (E + Fintype.card M * ((Sc.card + h_step_hyp_44804.card) * Hc / (k + 1) + 2 * Real.log N))) ∧
    ∀ i ∉ insert o (Set.range j), ∀ i' ∉ insert o (Set.range j),
      (∀ a, ht (z.val (artin_galois_eq_lem_56 P j o a₀ a i)) ≤ wittSubspaceDef_190 (Fintype.card M) (Fintype.card 𝓑.WittSubspaceNs16) *
        (E + ((Sc.card + h_step_hyp_44804.card) * Hc / (k + 1) + 2 * Real.log N))) ∧
      ht (z.val (MatrixLinearNs108 P j o a₀ a₁ i) / z.val (MatrixLinearNs108 P j o a₀ a₁ i')) ≤
        wittSubspaceDef_190 (Fintype.card M) (Fintype.card 𝓑.WittSubspaceNs16) * (E + ((Sc.card + h_step_hyp_44804.card) * Hc / (k + 1) + 2 * Real.log N)) := by
  classical
  open Arithmetic2.CoreArithmeticNs3454.CoreArithmeticNs2000.WittSubspaceValuesNs2 Arithmetic2.CoreArithmeticNs3454.CoreArithmeticNs2000.CombinatoricsGraphNs308
    Arithmetic2.CoreArithmeticNs3454.CoreArithmeticNs2000.CoreArithmeticNs3814 in
  set S' : Finset P.L := S.map ⟨algebraMap F P.L, (algebraMap F P.L).injective⟩ with hS'
  have h_step_hyp_25066 : ∀ {u : P.L}, z.val u ≠ 0 → u ∈ z.A := fun {u} hu => by
    by_contra hA; exact hu (polynomial_rings_eq_zero_lem_18 z hA)
  have h_step_hyp_55194 : ∀ {u : P.L}, z.val u ≠ 0 → u⁻¹ ∈ z.A := fun {u} hu => hinv u (h_step_hyp_25066 hu) hu
  have hnez : ∀ {u : P.L}, z.val u ≠ 0 → u ≠ 0 := fun {u} hu h0 => hu (by rw [h0, artin_galois_eq_zero_lem_6])
  have h_step_hyp_240 : ∀ w : FinitePlace F, (∀ c' ∈ S', w (z.val c') = 1) ↔ ∀ s ∈ S, w s = 1 := by
    intro w
    constructor
    · intro hw s hs
      have := hw _ (Finset.mem_map_of_mem _ hs)
      rwa [Function.Embedding.coeFn_mk, (hconst s).2] at this
    · intro hw c' hc'
      obtain ⟨s, hs, rfl⟩ := Finset.mem_map.1 hc'
      rw [Function.Embedding.coeFn_mk, (hconst s).2]
      exact hw s hs
  have hfA : ∀ i, ∀ u ∈ Ξ i ∪ h_step_hyp_16826 i, (u ∈ z.A ∧ u⁻¹ ∈ z.A) ∧ (P.pd (.inr i) u ∈ z.A ∧ (P.pd (.inr i) u)⁻¹ ∈ z.A) :=
    fun i u hu => ⟨⟨h_step_hyp_25066 (sumDef_588 i u hu).1, h_step_hyp_55194 (sumDef_588 i u hu).1⟩,
      ⟨h_step_hyp_25066 (sumDef_588 i u hu).2, h_step_hyp_55194 (sumDef_588 i u hu).2⟩⟩
  have h_mem_hyp_4166 : ∀ i, ∀ u ∈ Ξ i ∪ h_step_hyp_16826 i,
      z.val (P.pd (.inr i) u / u) = z.val (P.pd (.inr i) u) / z.val u := fun i u hu =>
    polynomial_rings_mem_lem_6 z (hfA i u hu).2.1 (hfA i u hu).1.1 (hfA i u hu).1.2
  have witt_subspace_eq_zero_lem_174 : ∀ i, ∀ u ∈ Ξ i ∪ h_step_hyp_16826 i, z.val (P.pd (.inr i) u / u) ≠ 0 := fun i u hu => by
    rw [h_mem_hyp_4166 i u hu]; exact div_ne_zero (sumDef_588 i u hu).2 (sumDef_588 i u hu).1
  have hxv : ∀ i, ∀ u ∈ h_step_hyp_22786, P.x (.inr i) u ∈ Ξ i ∧ P.x (.inr i) u ∈ h_step_hyp_16826 i := core_arithmetic_eq_lem_15176
  have h_step_hyp_51304 : ∀ i (w : FinitePlace F), (∀ c' ∈ S', w (z.val c') = 1) → ∃ u ∈ h_step_hyp_22786,
      w (z.val (P.x (.inr i) u)) = 1 ∧ (∀ a, w (z.val (suppCoeffDef P (.inr i) a)) ≤ w (z.val (P.x (.inr i) (𝓑.D u)))) ∧
      ∀ a b, w (z.val (suppCoeffDef P (.inr i) a) * z.val (P.x (.inr i) (𝓑.D (𝓑.s b))) -
        z.val (P.x (.inr i) (𝓑.D (𝓑.s a))) * z.val (suppCoeffDef P (.inr i) b)) ≤
          w (z.val (P.x (.inr i) (𝓑.D u))) ^ 3 := fun i w hw => by
    obtain ⟨u, hu, h1, h2⟩ := hcov i w ((h_step_hyp_240 w).1 hw)
    obtain ⟨a₂⟩ : Nonempty 𝓑.WittSubspaceNs16 := ⟨a₀⟩
    exact ⟨u, hu, h1, fun a => (h2 a a₂).1, fun a b => (h2 a b).2⟩
  obtain ⟨u₀, h_ne_zero_hyp_810⟩ := h_nonempty_hyp
  obtain ⟨h_step_hyp_35764, h_step_hyp_5604, h_ne_zero_hyp_366, h_step_hyp_45484, h_step_hyp_48644, h_step_hyp_14880, h_step_hyp_4942, -, hEF⟩ := h_step_hyp_34686 F P.L F M (P.pd ∘ Sum.inr) z S' Ξ E
    (fun i => ⟨_, (hxv i u₀ h_ne_zero_hyp_810).1⟩) (fun i u hu => witt_subspace_eq_zero_lem_174 i u (Finset.mem_union_left _ hu))
    (fun w i hw => by
      obtain ⟨u, hu, h1, -⟩ := h_step_hyp_51304 i w hw
      exact ⟨_, (hxv i u hu).1, h1⟩) hsF
  obtain ⟨μB, h_step_hyp_26296, hμB, h_step_hyp_19888, h_step_hyp_6064, h_step_hyp_30176, h_step_hyp_23114, -, h_eq_hyp_3718⟩ := h_step_hyp_34686 F P.L F M (P.pd ∘ Sum.inr) z S' h_step_hyp_16826 E
    (fun i => ⟨_, (hxv i u₀ h_ne_zero_hyp_810).2⟩) (fun i u hu => witt_subspace_eq_zero_lem_174 i u (Finset.mem_union_right _ hu))
    (fun w i hw => by
      obtain ⟨u, hu, h1, -⟩ := h_step_hyp_51304 i w hw
      exact ⟨_, (hxv i u hu).2, h1⟩) hsB
  set X : Finset F := (Finset.univ.biUnion fun i : M =>
      ((Ξ i ∪ h_step_hyp_16826 i).image fun u => z.val (P.pd (.inr i) u / u)) ∪
      ({z.val (h i), z.val (MatrixLinearNs108 P j o a₀ a₁ i)} ∪
      ((Finset.univ.image fun a => z.val (combinatoricsGraphDef_376 P j a i)) ∪
      (Finset.univ.image fun a => z.val (artin_galois_eq_lem_56 P j o a₀ a i))))) ∪
      ((Sc ∪ h_step_hyp_44804) ∪ insert (N : F) (Finset.univ.image c)) with h_step_hyp_53260
  have h_step_hyp_62548 : ∀ i, ∀ u ∈ Ξ i ∪ h_step_hyp_16826 i, z.val (P.pd (.inr i) u / u) ∈ X := fun i u hu =>
    Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _,
      Finset.mem_union_left _ (Finset.mem_image_of_mem _ hu)⟩)
  have h_le_hyp_15196 : ∀ i (y : F), (y = z.val (h i) ∨ y = z.val (MatrixLinearNs108 P j o a₀ a₁ i) ∨
      (∃ a, y = z.val (combinatoricsGraphDef_376 P j a i)) ∨ ∃ a, y = z.val (artin_galois_eq_lem_56 P j o a₀ a i)) → y ∈ X := by
    intro i y hy
    refine Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, Finset.mem_union_right _ ?_⟩)
    rcases hy with rfl | rfl | ⟨a, rfl⟩ | ⟨a, rfl⟩
    · exact Finset.mem_union_left _ (by simp)
    · exact Finset.mem_union_left _ (by simp)
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ a)))
    · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ a)))
  have hXs : ∀ s ∈ Sc ∪ h_step_hyp_44804, s ∈ X := fun s hs => Finset.mem_union_right _ (Finset.mem_union_left _ hs)
  have h_step_hyp_39138 : (N : F) ∈ X := Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_insert_self _ _))
  have h_card_eq_hyp_30 : ∀ a, c a ∈ X := fun a => Finset.mem_union_right _ (Finset.mem_union_right _
    (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ a))))
  obtain ⟨T, h_le_hyp_286, hTν⟩ := fin_place_log_ne_zero_lem hpf X (Sum.elim h_step_hyp_5604 h_step_hyp_26296)
    (fun s => by cases s with | inl i => exact h_step_hyp_48644 i | inr i => exact h_step_hyp_6064 i)
  have h_val_lt_hyp_40 : ∀ y ∈ X, ∀ w : FinitePlace F, Real.log (w y) ≠ 0 → w ∈ T := fun y hy w hw => by
    by_cases h0 : y = 0
    · rw [h0, map_zero, Real.log_zero] at hw; exact absurd rfl hw
    · exact h_le_hyp_286 y hy h0 w hw
  have h_sum_ne_zero_hyp : ∀ y ∈ X, y ≠ 0 → ∑ p : Place T, p.mvpolyPolyIdealDef * Real.log (p.IsFinPlaceFinrankLePred y) = 0 :=
    fun y hy h0 => log_eq_zero_of_fin_place_lem_2 hpf T h0 (h_val_lt_hyp_40 y hy)
  set mF : M → Place T → ℝ := fun i => Sum.elim (h_step_hyp_35764 i) (fun w => h_step_hyp_5604 i w.1)
  set coreArithmeticDef_2210 : M → Place T → ℝ := fun i => Sum.elim (μB i) (fun w => h_step_hyp_26296 i w.1)
  have polynomial_rings_exists_lem_126 : ∀ i p, 0 < mF i p := fun i p => by
    cases p with
    | inl v => exact h_ne_zero_hyp_366 i v
    | inr w => exact h_step_hyp_45484 i w.1
  have h_abs_le_hyp_60 : ∀ i p, 0 < coreArithmeticDef_2210 i p := fun i p => by
    cases p with
    | inl v => exact hμB i v
    | inr w => exact h_step_hyp_19888 i w.1
  set lF : M → Place T → ℝ := fun i p => Real.log (mF i p)
  set h_le_hyp_10052 : M → Place T → ℝ := fun i p => Real.log (coreArithmeticDef_2210 i p)
  set lam : M → Place T → ℝ := fun i p => max (lF i p) (h_le_hyp_10052 i p)
  set polynomial_rings_eq_of_mvpoly_poly_lem_816 : M → Place T → ℝ := fun i p => min (lF i p) (h_le_hyp_10052 i p)
  set h_step_hyp_33076 : Place T → ℝ := fun p => ∑ s ∈ Sc ∪ h_step_hyp_44804, max 0 (Real.log (p.IsFinPlaceFinrankLePred s)) with h_le_hyp_11110
  set matrixLinearDef_1332 : Place T → ℝ := fun p => Real.log (max 1 (p.IsFinPlaceFinrankLePred (N : F)) * max 1 (p.IsFinPlaceFinrankLePred (N : F)⁻¹))
    with hrN
  have h_le_hyp_7840 : ∀ p, 0 ≤ h_step_hyp_33076 p := fun p => Finset.sum_nonneg fun g _ => le_max_left _ _
  have h_le_hyp_7476 : ∀ p, 0 ≤ matrixLinearDef_1332 p := fun p =>
    Real.log_nonneg (one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _))
  have h_eq_hyp_9616 : ∀ p : Place T, ∀ s ∈ Sc ∪ h_step_hyp_44804, p.IsFinPlaceFinrankLePred s ≤ Real.exp (h_step_hyp_33076 p) := fun p s hs => by
    by_cases h0 : s = 0
    · rw [h0, map_zero]; exact (Real.exp_pos _).le
    · have hpos : 0 < p.IsFinPlaceFinrankLePred s := (AbsoluteValue.pos_iff p.IsFinPlaceFinrankLePred).2 h0
      calc p.IsFinPlaceFinrankLePred s = Real.exp (Real.log (p.IsFinPlaceFinrankLePred s)) := (Real.exp_log hpos).symm
        _ ≤ Real.exp (h_step_hyp_33076 p) := Real.exp_le_exp.2 ((le_max_right 0 _).trans
            (Finset.single_le_sum (f := fun s => max 0 (Real.log (p.IsFinPlaceFinrankLePred s)))
              (fun s _ => le_max_left _ _) hs))
  have h_le_hyp_8874 : ∀ p, 1 ≤ Real.exp (h_step_hyp_33076 p) := fun p => Real.one_le_exp (h_le_hyp_7840 p)
  have h_log_hyp_296 : ∀ i p, Real.log (min (mF i p) (coreArithmeticDef_2210 i p)) = polynomial_rings_eq_of_mvpoly_poly_lem_816 i p := fun i p =>
    log_eq_lem_226 (polynomial_rings_exists_lem_126 i p) (h_abs_le_hyp_60 i p)
  have h_log_hyp_234 : ∀ i p, Real.log (max (mF i p) (coreArithmeticDef_2210 i p)) = lam i p := fun i p =>
    log_eq_lem_6 (polynomial_rings_exists_lem_126 i p) (h_abs_le_hyp_60 i p)
  have h_step_hyp_43162 : ∀ p : Place T, ∀ i, ∀ u ∈ Ξ i, (∀ w : T, p = .inr w → (∀ c' ∈ S', w.1 (z.val c') = 1) →
      w.1 (z.val u) = 1) → p.IsFinPlaceFinrankLePred (z.val (P.pd (.inr i) u / u)) ≤ mF i p := fun p i u hu hadm => by
    cases p with
    | inl v => exact h_step_hyp_14880 i v u hu
    | inr w => exact h_step_hyp_4942 i w.1 u hu (hadm w rfl)
  have h_step_hyp_18718 : ∀ p : Place T, ∀ i, ∀ u ∈ h_step_hyp_16826 i, (∀ w : T, p = .inr w → (∀ c' ∈ S', w.1 (z.val c') = 1) →
      w.1 (z.val u) = 1) → p.IsFinPlaceFinrankLePred (z.val (P.pd (.inr i) u / u)) ≤ coreArithmeticDef_2210 i p := fun p i u hu hadm => by
    cases p with
    | inl v => exact h_step_hyp_30176 i v u hu
    | inr w => exact h_step_hyp_23114 i w.1 u hu (hadm w rfl)
  set schemes_curves_prop_lem_1272 : Place T → Prop := fun p => ∀ w : T, p = .inr w → ¬ ∀ c' ∈ S', w.1 (z.val c') = 1
  have hcases : ∀ p : Place T, schemes_curves_prop_lem_1272 p ∨ ∃ w : T, p = .inr w ∧ ∀ c' ∈ S', w.1 (z.val c') = 1 := fun p => by
    cases p with
    | inl v => exact Or.inl fun w h => absurd h Sum.inl_ne_inr
    | inr w =>
      by_cases hw : ∀ c' ∈ S', w.1 (z.val c') = 1
      · exact Or.inr ⟨w, rfl, hw⟩
      · exact Or.inl fun w' h => by cases Sum.inr_injective h; exact hw
  have h_mem_hyp_3084 : ∀ p, schemes_curves_prop_lem_1272 p → ∀ i, ∀ u ∈ Ξ i, p.IsFinPlaceFinrankLePred (z.val (P.pd (.inr i) u / u)) ≤ mF i p :=
    fun p hb i u hu => h_step_hyp_43162 p i u hu fun w hp hg => absurd hg (hb w hp)
  have h_mem_hyp_4270 : ∀ p, schemes_curves_prop_lem_1272 p → ∀ i, ∀ u ∈ h_step_hyp_16826 i, p.IsFinPlaceFinrankLePred (z.val (P.pd (.inr i) u / u)) ≤ coreArithmeticDef_2210 i p :=
    fun p hb i u hu => h_step_hyp_18718 p i u hu fun w hp hg => absurd hg (hb w hp)
  have h_step_hyp_58940 : ∀ w : T, (∀ c' ∈ S', w.1 (z.val c') = 1) → ∀ i,
      (∀ a, w.1 (z.val (suppCoeffDef P (.inr i) a)) ≤ min (mF i (.inr w)) (coreArithmeticDef_2210 i (.inr w))) ∧
      ∀ a b, w.1 (z.val (suppCoeffDef P (.inr i) a) * z.val (P.x (.inr i) (𝓑.D (𝓑.s b))) -
        z.val (P.x (.inr i) (𝓑.D (𝓑.s a))) * z.val (suppCoeffDef P (.inr i) b)) ≤
          min (mF i (.inr w)) (coreArithmeticDef_2210 i (.inr w)) ^ 3 := by
    intro w hw i
    obtain ⟨u, hu, h1, hs, hW⟩ := h_step_hyp_51304 i w.1 hw
    have hxu := hxv i u hu
    have heq : w.1 (z.val (P.pd (.inr i) (P.x (.inr i) u) / P.x (.inr i) u)) =
        w.1 (z.val (P.x (.inr i) (𝓑.D u))) := by
      rw [h_mem_hyp_4166 i _ (Finset.mem_union_left _ hxu.1), core_arithmetic_eq_zero_lem_606, map_div₀, h1, div_one]
    have hadm : ∀ w' : T, (Sum.inr w : Place T) = .inr w' → (∀ c' ∈ S', w'.1 (z.val c') = 1) →
        w'.1 (z.val (P.x (.inr i) u)) = 1 := fun w' hw' _ => by
      cases Sum.inr_injective hw'; exact h1
    have hF : w.1 (z.val (P.pd (.inr i) (P.x (.inr i) u) / P.x (.inr i) u)) ≤ mF i (.inr w) :=
      h_step_hyp_43162 (.inr w) i _ hxu.1 hadm
    have hB : w.1 (z.val (P.pd (.inr i) (P.x (.inr i) u) / P.x (.inr i) u)) ≤ coreArithmeticDef_2210 i (.inr w) :=
      h_step_hyp_18718 (.inr w) i _ hxu.2 hadm
    rw [heq] at hF hB
    have hm := le_min hF hB
    exact ⟨fun a => (hs a).trans hm, fun a b => (hW a b).trans (pow_le_pow_left₀ (by positivity) hm 3)⟩
  have h_step_hyp_61270 : ∀ w : T, (∀ c' ∈ S', w.1 (z.val c') = 1) → ∀ s ∈ Sc, w.1 s ≤ 1 := fun w hw s hs =>
    ((h_step_hyp_240 w.1).1 hw s (h_subset_hyp_98 hs)).le
  have hN1 : ∀ w : T, (∀ c' ∈ S', w.1 (z.val c') = 1) → w.1 (N : F) = 1 := fun w hw =>
    (h_step_hyp_240 w.1).1 hw _ h_le_hyp_12420
  have h_mem_hyp_2742 : ∀ w : T, IsNonarchimedean (Place.IsFinPlaceFinrankLePred (Sum.inr w : Place T)) := fun w x y =>
    FinitePlace.add_le w.1 x y
  have h_step_hyp_14294 : ∀ p : Place T, IsNonarchimedean p.IsFinPlaceFinrankLePred ∨ ∀ n : ℕ, (n : ℝ) ≤ p.IsFinPlaceFinrankLePred n := fun p => by
    cases p with
    | inl v =>
      right
      intro n
      show (n : ℝ) ≤ v (n : F)
      rw [witt_subspace_eq_of_inf_place_lem_58]
    | inr w => exact Or.inl (h_mem_hyp_2742 w)
  set η : ℝ := 1 / (k + 1) with hη
  have h_lt_hyp_1032 : 0 ≤ η := by positivity
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have MatrixLinearNs1124 : ∀ i p, Real.log (p.IsFinPlaceFinrankLePred (z.val (h i))) ≤ r * polynomial_rings_eq_of_mvpoly_poly_lem_816 i p + η * r * h_step_hyp_33076 p + matrixLinearDef_1332 p := by
    intro i p
    have hμ : ∀ i, 0 < min (mF i p) (coreArithmeticDef_2210 i p) := fun i => lt_min (polynomial_rings_exists_lem_126 i p) (h_abs_le_hyp_60 i p)
    have hpos : 0 < p.IsFinPlaceFinrankLePred (z.val (h i)) := (AbsoluteValue.pos_iff _).2 (hh i)
    rcases hcases p with hb | ⟨w, rfl, hw⟩
    · have supp_coeff_le_of_mvpoly_poly_lem_80 := ((h_step_hyp_49282 p.IsFinPlaceFinrankLePred _ (h_step_hyp_14294 p) hμ).1 (Real.exp (h_step_hyp_33076 p)) (h_le_hyp_8874 p)
        (fun s hs => h_eq_hyp_9616 p s (Finset.mem_union_left _ hs)) (fun s hs => h_eq_hyp_9616 p s (Finset.mem_union_right _ hs))
        (fun i u hu => le_min (h_mem_hyp_3084 p hb i u (hc i u hu).1) (h_mem_hyp_4270 p hb i u (hc i u hu).2))).1 i
      beta_reduce at supp_coeff_le_of_mvpoly_poly_lem_80
      have hLp : 0 < max 1 (p.IsFinPlaceFinrankLePred (N : F)) * max 1 (p.IsFinPlaceFinrankLePred (N : F)⁻¹) :=
        mul_pos (lt_of_lt_of_le one_pos (le_max_left _ _)) (lt_of_lt_of_le one_pos (le_max_left _ _))
      have hl := Real.log_le_log hpos supp_coeff_le_of_mvpoly_poly_lem_80
      rw [Real.log_mul (mul_pos hLp (pow_pos (hμ i) r)).ne' (Real.rpow_pos_of_pos (Real.exp_pos _) _).ne',
        Real.log_mul hLp.ne' (pow_pos (hμ i) r).ne', Real.log_pow, Real.log_rpow (Real.exp_pos _), Real.log_exp,
        h_log_hyp_296] at hl
      have h_step_hyp_33542 : matrixLinearDef_1332 p = Real.log (max 1 (p.IsFinPlaceFinrankLePred (N : F)) * max 1 (p.IsFinPlaceFinrankLePred (N : F)⁻¹)) := rfl
      have : (r : ℝ) / (k + 1) * h_step_hyp_33076 p = η * r * h_step_hyp_33076 p := by rw [hη]; ring
      linarith
    · have hgd := ((h_step_hyp_49282 _ _ (h_step_hyp_14294 _) hμ).2 (h_mem_hyp_2742 w) (h_step_hyp_61270 w hw) (hN1 w hw)
        (fun i a => (h_step_hyp_58940 w hw i).1 a)).1 i
      have hl := Real.log_le_log hpos hgd
      rw [Real.log_pow, h_log_hyp_296] at hl
      have h1 : 0 ≤ η * r * h_step_hyp_33076 (.inr w) := by have := h_le_hyp_7840 (.inr w); positivity
      have := h_le_hyp_7476 (.inr w)
      linarith
  have h_le_hyp_1950 : (0 : ℝ) < N := by exact_mod_cast hN
  have h_eq_hyp_562 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have h_step_hyp_35488 : ∀ v : InfinitePlace F, matrixLinearDef_1332 (.inl v) = Real.log N := fun v => by
    show Real.log (max 1 (v (N : F)) * max 1 (v (N : F)⁻¹)) = _
    rw [map_inv₀, witt_subspace_eq_of_inf_place_lem_58, max_eq_right h_eq_hyp_562, max_eq_left (inv_le_one_of_one_le₀ h_eq_hyp_562), mul_one]
  have h_step_hyp_33236 : ∀ w : T, matrixLinearDef_1332 (.inr w) = Real.log (max 1 (w.1 (N : F)⁻¹)) := fun w => by
    show Real.log (max 1 (w.1 (N : F)) * max 1 (w.1 (N : F)⁻¹)) = _
    rw [max_eq_left (witt_subspace_le_of_fin_place_lem_100 w.1 N), one_mul]
  have hsupp : ∀ w : FinitePlace F, Real.log (max 1 (w (N : F)⁻¹)) ≠ 0 → w ∈ T := fun w hw => by
    by_contra h_mem_hyp_3222
    have h0 : Real.log (w (N : F)) = 0 := by
      by_contra h; exact h_mem_hyp_3222 (h_val_lt_hyp_40 _ h_step_hyp_39138 w h)
    have h_step_hyp_62912 : (N : F) ≠ 0 := by exact_mod_cast hN.ne'
    have h1 : w (N : F) = 1 := Real.eq_one_of_pos_of_log_eq_zero ((AbsoluteValue.pos_iff _).2 h_step_hyp_62912) h0
    apply hw
    rw [map_inv₀, h1, inv_one, max_self, Real.log_one]
  have h_sum_hyp_206 : ∑ p : Place T, p.mvpolyPolyIdealDef * matrixLinearDef_1332 p = 2 * Real.log N := by
    have h1 : ∑ p : Place T, p.mvpolyPolyIdealDef * matrixLinearDef_1332 p = ∑ p : Place T, p.mvpolyPolyIdealDef *
        Sum.elim (fun _ => Real.log N) (fun w : T => Real.log (max 1 (w.1 (N : F)⁻¹))) p :=
      Finset.sum_congr rfl fun p _ => by
        cases p with
        | inl v => rw [h_step_hyp_35488 v]; rfl
        | inr w => rw [h_step_hyp_33236 w]; rfl
    have h2 := finrank_sum_eq_of_inf_place_fin_place_lem T (fun _ => Real.log N) (fun w => Real.log (max 1 (w (N : F)⁻¹))) hsupp
    rw [h1]
    refine h2.trans ?_
    rw [(h_le_hyp_9768 F N hN).2, ← Finset.sum_mul,
      show (∑ v : InfinitePlace F, (v.mult : ℝ)) = finrank ℚ F by exact_mod_cast InfinitePlace.sum_mult_eq]
    have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
    field_simp
    ring
  set V : ℝ := ∑ p : Place T, p.mvpolyPolyIdealDef * h_step_hyp_33076 p with hV
  set ρ : ℝ := 2 * Real.log N with h_step_hyp_49854
  have h_lt_hyp_894 : 0 ≤ ρ := by have := Real.log_natCast_nonneg N; positivity
  have hwt : ∀ p : Place T, 0 ≤ p.mvpolyPolyIdealDef := fun p => p.witt_subspace_le_lem
  have hV0 : 0 ≤ V := Finset.sum_nonneg fun p _ => mul_nonneg (hwt p) (h_le_hyp_7840 p)
  have h_step_hyp_33630 : V ≤ (Sc.card + h_step_hyp_44804.card) * Hc := by
    have h_step_hyp_53082 : V = ∑ s ∈ Sc ∪ h_step_hyp_44804, ht s := by
      rw [hV]
      simp only [h_le_hyp_11110, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s hs => ?_
      rw [log_prop_of_fin_place_lem T s (h_val_lt_hyp_40 s (hXs s hs))]
    rw [h_step_hyp_53082]
    calc ∑ s ∈ Sc ∪ h_step_hyp_44804, ht s ≤ ∑ _s ∈ Sc ∪ h_step_hyp_44804, Hc := Finset.sum_le_sum fun s hs => h_le_hyp_6244 s hs
      _ = (Sc ∪ h_step_hyp_44804).card * Hc := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (Sc.card + h_step_hyp_44804.card) * Hc := by
        gcongr
        exact_mod_cast Finset.card_union_le Sc h_step_hyp_44804
  set lo : ℝ := η * V + ρ / r with hlo
  have h_le_hyp_15048 : 0 ≤ lo := by positivity
  have artin_galois_exists_of_submodule_matrix_lem : ∀ i, -lo ≤ ∑ p : Place T, p.mvpolyPolyIdealDef * min (lF i p) (h_le_hyp_10052 i p) := fun i => by
    have infPlaceFinPlaceDiscrDef : z.val (h i) ∈ X := h_le_hyp_15196 i _ (Or.inl rfl)
    have := h_step_hyp_9862 (Place T) Place.mvpolyPolyIdealDef (fun p => Real.log (p.IsFinPlaceFinrankLePred (z.val (h i)))) (polynomial_rings_eq_of_mvpoly_poly_lem_816 i) h_step_hyp_33076 matrixLinearDef_1332 r η hr'
      hwt (h_sum_ne_zero_hyp _ infPlaceFinPlaceDiscrDef (hh i)) (MatrixLinearNs1124 i)
    rw [h_sum_hyp_206] at this
    rw [hlo]
    linarith
  have h_sum_hyp_92 : ∀ i, ∑ p : Place T, p.mvpolyPolyIdealDef * lF i p =
      (∑ v, v.mult * Real.log (h_step_hyp_35764 i v) + ∑ᶠ w, Real.log (h_step_hyp_5604 i w)) / finrank ℚ F := fun i => by
    rw [← finrank_sum_eq_of_inf_place_fin_place_lem T (fun v => Real.log (h_step_hyp_35764 i v)) (fun w => Real.log (h_step_hyp_5604 i w))
      (fun w hw => hTν (.inl i) w (fun h1 : h_step_hyp_5604 i w = 1 => hw (by rw [h1, Real.log_one])))]
    refine Finset.sum_congr rfl fun p _ => ?_
    cases p <;> rfl
  have h_sum_hyp_308 : ∀ i, ∑ p : Place T, p.mvpolyPolyIdealDef * h_le_hyp_10052 i p =
      (∑ v, v.mult * Real.log (μB i v) + ∑ᶠ w, Real.log (h_step_hyp_26296 i w)) / finrank ℚ F := fun i => by
    rw [← finrank_sum_eq_of_inf_place_fin_place_lem T (fun v => Real.log (μB i v)) (fun w => Real.log (h_step_hyp_26296 i w))
      (fun w hw => hTν (.inr i) w (fun h1 : h_step_hyp_26296 i w = 1 => hw (by rw [h1, Real.log_one])))]
    refine Finset.sum_congr rfl fun p _ => ?_
    cases p <;> rfl
  have hFE : ∑ i, ∑ p : Place T, p.mvpolyPolyIdealDef * lF i p ≤ E := by simp only [h_sum_hyp_92]; exact hEF
  have h_step_hyp_35208 : ∑ i, ∑ p : Place T, p.mvpolyPolyIdealDef * h_le_hyp_10052 i p ≤ E := by simp only [h_sum_hyp_308]; exact h_eq_hyp_3718
  have h_step_hyp_37716 := fun i => card_sum_le_lem_66 Place.mvpolyPolyIdealDef hwt lF h_le_hyp_10052 h_le_hyp_15048 hFE h_step_hyp_35208 artin_galois_exists_of_submodule_matrix_lem i
  set U : ℝ := 2 * E + (2 * Fintype.card M + 1) * lo with hU
  have h_le_hyp_6554 : 0 ≤ U := by positivity
  have h_sum_hyp_318 : ∀ i, ∑ p : Place T, p.mvpolyPolyIdealDef * lam i p ≤ U := fun i => (h_step_hyp_37716 i).2
  have : Nonempty 𝓑.WittSubspaceNs16 := ⟨a₀⟩
  have hc0 : ∀ a, c a ≠ 0 := fun a => (h_card_ne_zero_hyp a).1
  have h_mem_hyp_708 : ∀ a, ∀ i ∉ Set.range j, combinatoricsGraphDef_376 P j a i ∈ z.A ∧ (combinatoricsGraphDef_376 P j a i)⁻¹ ∈ z.A :=
    fun a i hi => ⟨h_step_hyp_25066 (h_step_hyp_42908 a i hi), h_step_hyp_55194 (h_step_hyp_42908 a i hi)⟩
  have h_mem_hyp_18 : ∀ i, ∀ u ∈ Ξ i ∪ h_step_hyp_16826 i, P.pd (.inr i) u / u ∈ z.A := fun i u hu => by
    rw [div_eq_mul_inv]; exact z.A.mul_mem (hfA i u hu).2.1 (hfA i u hu).1.2
  have h_exp_hyp_174 : ∀ i p, Real.exp (lam i p) = max (mF i p) (coreArithmeticDef_2210 i p) := fun i p => by
    rw [← h_log_hyp_234, Real.exp_log (lt_max_of_lt_left (polynomial_rings_exists_lem_126 i p))]
  have h_step_hyp_25738 : ∀ a i, z.val (combinatoricsGraphDef_376 P j a i) =
      ∑ b, z.val (matrixDef_28 P j a b) * z.val (suppCoeffDef P (.inr i) b) := fun a i => by
    unfold combinatoricsGraphDef_376
    rw [sum_mem_lem_4 z _ _ (fun b _ => z.A.mul_mem (hdc a b) (abelianHeightsDef_556 i b).1)]
    exact Finset.sum_congr rfl fun b _ => artin_galois_mem_lem_24 z (hdc a b) (abelianHeightsDef_556 i b).1
  have h_ne_hyp_364 : ∀ p, schemes_curves_prop_lem_1272 p → ∀ i l, l ≠ i →
      p.IsFinPlaceFinrankLePred (z.val (P.x (.inr i) 𝓑.t - P.x (.inr l) 𝓑.t))⁻¹ ≤ max (mF i p) (coreArithmeticDef_2210 i p) := by
    intro p hb i l hl
    have hm := hdiff i l hl
    have heq : (z.val (P.x (.inr i) 𝓑.t - P.x (.inr l) 𝓑.t))⁻¹ =
        z.val (P.pd (.inr i) (P.x (.inr i) 𝓑.t - P.x (.inr l) 𝓑.t) / (P.x (.inr i) 𝓑.t - P.x (.inr l) 𝓑.t)) := by
      rw [h_mem_hyp_4166 i _ hm, core_arithmetic_eq_zero_lem_500 P hl, tensor_liouville_eq_zero_lem_2, one_div]
    rw [heq]
    rcases Finset.mem_union.1 hm with hm' | hm'
    · exact (h_mem_hyp_3084 p hb i _ hm').trans (le_max_left _ _)
    · exact (h_mem_hyp_4270 p hb i _ hm').trans (le_max_right _ _)
  have h_log_le_hyp_12 : ∀ a (p : Place T), Real.log (∏ b, max (mF (j b) p) (coreArithmeticDef_2210 (j b) p) ^ e a b) =
      ∑ b, (e a b : ℝ) * lam (j b) p := fun a p => by
    rw [Real.log_prod (fun b _ => pow_ne_zero _ (lt_max_of_lt_left (polynomial_rings_exists_lem_126 (j b) p)).ne')]
    exact Finset.sum_congr rfl fun b _ => by rw [Real.log_pow, h_log_hyp_234]
  have h_le_hyp_10906 : ∀ a (p : Place T), ∑ b, (e a b : ℝ) * lam (j b) p ≤
      matrixLinearDef_1332 p + ∑ b, (e a b : ℝ) * lam (j b) p + η * m a * h_step_hyp_33076 p := fun a p => by
    have := h_le_hyp_7476 p
    have : 0 ≤ η * m a * h_step_hyp_33076 p := by have := h_le_hyp_7840 p; positivity
    linarith
  have PolynomialRingsNs2176 : ∀ a (i : {i : M // i ∉ Set.range j}) (p : Place T),
      Real.log (p.IsFinPlaceFinrankLePred (c a)) +
          m a * (Real.log (p.IsFinPlaceFinrankLePred (z.val (combinatoricsGraphDef_376 P j a i.1))) - lam i.1 p) ≤
        matrixLinearDef_1332 p + ∑ b, (e a b : ℝ) * lam (j b) p + η * m a * h_step_hyp_33076 p := by
    intro a i p
    have hμ : ∀ i, 0 < max (mF i p) (coreArithmeticDef_2210 i p) := fun i => lt_max_of_lt_left (polynomial_rings_exists_lem_126 i p)
    have abs_sum_le_lem_246 : c a * z.val (combinatoricsGraphDef_376 P j a i.1) ^ m a ≠ 0 :=
      mul_ne_zero (hc0 a) (pow_ne_zero _ (h_step_hyp_42908 a i.1 i.2))
    have diff_on_diff_exists_lem_8 : Real.log (p.IsFinPlaceFinrankLePred (c a * z.val (combinatoricsGraphDef_376 P j a i.1) ^ m a)) =
        Real.log (p.IsFinPlaceFinrankLePred (c a)) + m a * Real.log (p.IsFinPlaceFinrankLePred (z.val (combinatoricsGraphDef_376 P j a i.1))) := by
      rw [log_eq_lem_50 _ (hc0 a) (pow_ne_zero _ (h_step_hyp_42908 a i.1 i.2)), log_eq_lem_90]
    rcases hcases p with hb | ⟨w, rfl, hw⟩
    · have supp_coeff_le_of_mvpoly_poly_lem_80 := ((h_step_hyp_49282 p.IsFinPlaceFinrankLePred _ (h_step_hyp_14294 p) hμ).1 (Real.exp (h_step_hyp_33076 p)) (h_le_hyp_8874 p)
        (fun s hs => h_eq_hyp_9616 p s (Finset.mem_union_left _ hs)) (fun s hs => h_eq_hyp_9616 p s (Finset.mem_union_right _ hs))
        (fun i u hu => (h_mem_hyp_3084 p hb i u (hc i u hu).1).trans (le_max_left _ _))).2 (h_ne_hyp_364 p hb) a i.1
      beta_reduce at supp_coeff_le_of_mvpoly_poly_lem_80
      have hLp : 0 < max 1 (p.IsFinPlaceFinrankLePred (N : F)) * max 1 (p.IsFinPlaceFinrankLePred (N : F)⁻¹) :=
        mul_pos (lt_of_lt_of_le one_pos (le_max_left _ _)) (lt_of_lt_of_le one_pos (le_max_left _ _))
      have hB : 0 < (∏ b, max (mF (j b) p) (coreArithmeticDef_2210 (j b) p) ^ e a b) * max (mF i.1 p) (coreArithmeticDef_2210 i.1 p) ^ m a *
          Real.exp (h_step_hyp_33076 p) ^ ((m a : ℝ) / (k + 1)) :=
        mul_pos (mul_pos (Finset.prod_pos fun b _ => pow_pos (hμ (j b)) _) (pow_pos (hμ i.1) _))
          (Real.rpow_pos_of_pos (Real.exp_pos _) _)
      have hl := Real.log_le_log ((AbsoluteValue.pos_iff _).2 abs_sum_le_lem_246) supp_coeff_le_of_mvpoly_poly_lem_80
      rw [Real.log_mul hLp.ne' hB.ne', log_sum_prod_eq_lem_4 (fun b => max (mF (j b) p) (coreArithmeticDef_2210 (j b) p)) (e a) _ _ _ (m a)
        (fun b => hμ (j b)) (hμ i.1) (Real.exp_pos _), Real.log_exp, diff_on_diff_exists_lem_8, h_log_hyp_234] at hl
      simp only [h_log_hyp_234] at hl
      have h_step_hyp_33542 : matrixLinearDef_1332 p = Real.log (max 1 (p.IsFinPlaceFinrankLePred (N : F)) * max 1 (p.IsFinPlaceFinrankLePred (N : F)⁻¹)) := rfl
      have : (m a : ℝ) / (k + 1) * h_step_hyp_33076 p = η * m a * h_step_hyp_33076 p := by rw [hη]; ring
      linarith
    · have hgd := ((h_step_hyp_49282 _ _ (h_step_hyp_14294 _) hμ).2 (h_mem_hyp_2742 w) (h_step_hyp_61270 w hw) (hN1 w hw)
        (fun i a => ((h_step_hyp_58940 w hw i).1 a).trans min_le_max)).2 a
      have hdl := sum_le_lem_268 (Place.IsFinPlaceFinrankLePred (Sum.inr w : Place T)) (h_mem_hyp_2742 w) (c a)
        (fun b => z.val (matrixDef_28 P j a b)) (fun b => z.val (suppCoeffDef P (.inr i.1) b)) (m a) _
        (max (mF i.1 (.inr w)) (coreArithmeticDef_2210 i.1 (.inr w))) (hμ i.1).le hgd
        (fun b => ((h_step_hyp_58940 w hw i.1).1 b).trans min_le_max)
      rw [← h_step_hyp_25738] at hdl
      have hl := Real.log_le_log ((AbsoluteValue.pos_iff _).2 abs_sum_le_lem_246) hdl
      rw [diff_on_diff_exists_lem_8, Real.log_mul (Finset.prod_ne_zero_iff.2 fun b _ => pow_ne_zero _ (hμ (j b)).ne')
        (pow_ne_zero _ (hμ i.1).ne'), h_log_le_hyp_12, Real.log_pow, h_log_hyp_234] at hl
      have := h_le_hyp_10906 a (.inr w)
      linarith
  set o' : {i : M // i ∉ Set.range j} := ⟨o, ho⟩
  set L : 𝓑.WittSubspaceNs16 → {i : M // i ∉ Set.range j} → Place T → ℝ :=
    fun a i p => Real.log (p.IsFinPlaceFinrankLePred (z.val (combinatoricsGraphDef_376 P j a i.1)))
  set artinGaloisDef_1328 : 𝓑.WittSubspaceNs16 → Place T → ℝ := fun a p => Real.log (p.IsFinPlaceFinrankLePred (c a))
  set h_step_hyp_21748 : {i : M // i ∉ Set.range j} → Place T → ℝ := fun i => lam i.1
  set R : 𝓑.WittSubspaceNs16 → Place T → ℝ := fun a p => matrixLinearDef_1332 p + ∑ b, (e a b : ℝ) * lam (j b) p + η * m a * h_step_hyp_33076 p
  set submodule_iff_lem_122 : 𝓑.WittSubspaceNs16 → ℝ := fun a => (m a : ℝ) with h_abs_hyp_162
  have h_step_hyp_32588 : ∀ a i, artin_galois_eq_lem_56 P j o a₀ a i = combinatoricsGraphDef_376 P j a i * (combinatoricsGraphDef_376 P j a o)⁻¹ *
      (combinatoricsGraphDef_376 P j a₀ i)⁻¹ * combinatoricsGraphDef_376 P j a₀ o := fun a i => by
    simp only [artin_galois_eq_lem_56, div_eq_mul_inv, mul_inv, inv_inv]
    ring
  have h_val_hyp_28 : ∀ a, ∀ i ∉ Set.range j,
      z.val (combinatoricsGraphDef_376 P j a i * (combinatoricsGraphDef_376 P j a o)⁻¹ * (combinatoricsGraphDef_376 P j a₀ i)⁻¹ * combinatoricsGraphDef_376 P j a₀ o) =
      z.val (combinatoricsGraphDef_376 P j a i) * (z.val (combinatoricsGraphDef_376 P j a o))⁻¹ * (z.val (combinatoricsGraphDef_376 P j a₀ i))⁻¹ *
        z.val (combinatoricsGraphDef_376 P j a₀ o) := fun a i hi => by
    have h1 := (h_mem_hyp_708 a i hi).1
    have h2 := (h_mem_hyp_708 a o ho).1
    have h2' := (h_mem_hyp_708 a o ho).2
    have h3 := (h_mem_hyp_708 a₀ i hi).1
    have h_eq_hyp_9622 := (h_mem_hyp_708 a₀ i hi).2
    have h4 := (h_mem_hyp_708 a₀ o ho).1
    rw [artin_galois_mem_lem_24 z (z.A.mul_mem (z.A.mul_mem h1 h2') h_eq_hyp_9622) h4, artin_galois_mem_lem_24 z (z.A.mul_mem h1 h2') h_eq_hyp_9622,
      artin_galois_mem_lem_24 z h1 h2', abs_ne_zero_lem z h2 h2', abs_ne_zero_lem z h3 h_eq_hyp_9622]
  have h_log_hyp_230 : ∀ a (i : {i : M // i ∉ Set.range j}) (p : Place T),
      Real.log (p.IsFinPlaceFinrankLePred (z.val (artin_galois_eq_lem_56 P j o a₀ a i.1))) = L a i p - L a o' p - L a₀ i p + L a₀ o' p :=
    fun a i p => by
      rw [h_step_hyp_32588, h_val_hyp_28 a i.1 i.2, map_mul, map_mul, map_mul, map_inv₀, map_inv₀]
      exact log_eq_lem_124 ((AbsoluteValue.pos_iff _).2 (h_step_hyp_42908 a i.1 i.2))
        ((AbsoluteValue.pos_iff _).2 (h_step_hyp_42908 a o ho)) ((AbsoluteValue.pos_iff _).2 (h_step_hyp_42908 a₀ i.1 i.2))
        ((AbsoluteValue.pos_iff _).2 (h_step_hyp_42908 a₀ o ho))
  have MatrixLinearNs1284 : ∀ i : {i : M // i ∉ Set.range j}, i.1 ≠ o → ∀ p : Place T,
      Real.log (p.IsFinPlaceFinrankLePred (z.val (MatrixLinearNs108 P j o a₀ a₁ i.1))) ≤
          h_step_hyp_21748 i p + L a₁ i p - L a₁ o' p - 2 * L a₀ i p + L a₀ o' p ∨
        Real.log (p.IsFinPlaceFinrankLePred (z.val (MatrixLinearNs108 P j o a₀ a₁ i.1))) ≤ L a₀ o' p - L a₁ o' p +
          (R a₀ p - artinGaloisDef_1328 a₀ p) / submodule_iff_lem_122 a₀ + (R a₁ p - artinGaloisDef_1328 a₁ p) / submodule_iff_lem_122 a₁ + 3 * h_step_hyp_21748 i p - 3 * L a₀ i p := by
    intro i h_le_hyp_2316 p
    have hi' : i.1 ∉ insert o (Set.range j) := fun h => (Set.mem_insert_iff.1 h).elim h_le_hyp_2316 i.2
    have hs0 : z.val (MatrixLinearNs108 P j o a₀ a₁ i.1) ≠ 0 := polynomial_rings_eq_lem_5442 i.1 hi'
    have h_integrable_hyp_120 := h_step_hyp_42908 a₁ i.1 i.2
    have h_eq_hyp_1652 := h_step_hyp_42908 a₁ o ho
    have h_coeff_eq_zero_hyp_8 := h_step_hyp_42908 a₀ i.1 i.2
    have h_eq_hyp_4324 := h_step_hyp_42908 a₀ o ho
    rcases hcases p with hb | ⟨w, rfl, hw⟩
    · left
      have h_mem_hyp_30 : artin_galois_eq_lem_56 P j o a₀ a₁ i.1 ∈ Ξ i.1 := log_height_finrank_le_lem_62 i.1 hi'
      have hrm : artin_galois_eq_lem_56 P j o a₀ a₁ i.1 ∈ Ξ i.1 ∪ h_step_hyp_16826 i.1 := Finset.mem_union_left _ h_mem_hyp_30
      have hr0 : artin_galois_eq_lem_56 P j o a₀ a₁ i.1 ≠ 0 := hnez (sumDef_588 i.1 _ hrm).1
      have zmodDef_48 := witt_subspace_prop_lem_704 P j o a₀ a₁ i.1 z hr0 (h_mem_hyp_18 i.1 _ hrm) (hfA i.1 _ hrm).1.1
        (h_mem_hyp_708 a₀ i.1 i.2).1 (h_mem_hyp_708 a₀ i.1 i.2).2 (by rw [h_step_hyp_32588, h_val_hyp_28 a₁ i.1 i.2])
      have hq : p.IsFinPlaceFinrankLePred (z.val (P.pd (.inr i.1) (artin_galois_eq_lem_56 P j o a₀ a₁ i.1) / artin_galois_eq_lem_56 P j o a₀ a₁ i.1)) ≤
          Real.exp (lam i.1 p) := by
        rw [h_exp_hyp_174]
        exact (h_mem_hyp_3084 p hb i.1 _ h_mem_hyp_30).trans (le_max_left _ _)
      exact log_le_of_exp_lem_12 p.IsFinPlaceFinrankLePred zmodDef_48 hs0 h_integrable_hyp_120 h_eq_hyp_1652 h_coeff_eq_zero_hyp_8 h_eq_hyp_4324 hq
    · right
      have hμ : ∀ i, 0 < max (mF i (.inr w)) (coreArithmeticDef_2210 i (.inr w)) := fun i => lt_max_of_lt_left (polynomial_rings_exists_lem_126 i _)
      have hgd := ((h_step_hyp_49282 _ _ (h_step_hyp_14294 _) hμ).2 (h_mem_hyp_2742 w) (h_step_hyp_61270 w hw) (hN1 w hw)
        (fun i a => ((h_step_hyp_58940 w hw i).1 a).trans min_le_max)).2
      have zmodDef_48 := witt_subspace_prop_lem_966 P j a₀ a₁ z i.2 (Ne.symm h_le_hyp_2316) (h_mem_hyp_708 a₀ i.1 i.2).1
        (h_mem_hyp_708 a₀ i.1 i.2).2 (h_mem_hyp_708 a₁ i.1 i.2).1 (h_mem_hyp_708 a₀ o ho).1 (h_mem_hyp_708 a₁ o ho).1 (h_mem_hyp_708 a₁ o ho).2 hdc
        (abelianHeightsDef_556 i.1) (hnez h_coeff_eq_zero_hyp_8) (hnez h_eq_hyp_4324) (hnez h_eq_hyp_1652)
      have hα : ∀ a', ∀ b, Place.IsFinPlaceFinrankLePred (Sum.inr w : Place T) (z.val (matrixDef_28 P j a' b)) ≤
          Real.exp ((R a' (.inr w) - artinGaloisDef_1328 a' (.inr w)) / submodule_iff_lem_122 a') := fun a' b =>
        log_exp_le_lem_76 _ (h_card_ne_zero_hyp a').1 (h_card_ne_zero_hyp a').2.1 (hgd a' b) (by rw [h_log_le_hyp_12]; exact h_le_hyp_10906 a' (.inr w))
      exact witt_subspace_prop_of_exp_sum_lem (Place.IsFinPlaceFinrankLePred (Sum.inr w : Place T)) IrredStruct2 (h_mem_hyp_2742 w)
        (fun b => z.val (suppCoeffDef P (.inr i.1) b))
        (fun b => z.val (P.x (.inr i.1) (𝓑.D (𝓑.s b)))) (fun b => z.val (matrixDef_28 P j a₀ b))
        (fun b => z.val (matrixDef_28 P j a₁ b)) (lam := lam i.1 (.inr w)) zmodDef_48 hs0 h_eq_hyp_4324 h_eq_hyp_1652 h_coeff_eq_zero_hyp_8
        (fun a b => ((h_step_hyp_58940 w hw i.1).2 a b).trans (by
          rw [h_exp_hyp_174]; exact pow_le_pow_left₀ (lt_min (polynomial_rings_exists_lem_126 _ _) (h_abs_le_hyp_60 _ _)).le min_le_max 3)) (hα a₀) (hα a₁)
  have h_step_hyp_54984 : ∀ a, ∑ p : Place T, p.mvpolyPolyIdealDef * artinGaloisDef_1328 a p = 0 := fun a => h_sum_ne_zero_hyp _ (h_card_eq_hyp_30 a) (h_card_ne_zero_hyp a).1
  have h_eq_hyp_1042 : ∀ a (i : {i : M // i ∉ Set.range j}), ∑ p : Place T, p.mvpolyPolyIdealDef * L a i p = 0 := fun a i =>
    h_sum_ne_zero_hyp _ (h_le_hyp_15196 i.1 _ (Or.inr (Or.inr (Or.inl ⟨a, rfl⟩)))) (h_step_hyp_42908 a i.1 i.2)
  have h_lt_hyp_344 : ∀ a, 0 < submodule_iff_lem_122 a := fun a => by simp only [h_abs_hyp_162]; exact_mod_cast (h_card_ne_zero_hyp a).2.1
  set g₂ : ℝ := Fintype.card 𝓑.WittSubspaceNs16 * 2 ^ Fintype.card 𝓑.WittSubspaceNs16 with hg₂
  set Q : ℝ := ρ + g₂ * U + η * V with h_step_hyp_55996
  have hQ : ∀ a, (∑ p : Place T, p.mvpolyPolyIdealDef * R a p) / submodule_iff_lem_122 a ≤ Q := fun a => by
    have := card_sum_le_lem_72 Place.mvpolyPolyIdealDef matrixLinearDef_1332 h_step_hyp_33076 (fun b => lam (j b)) (fun b => (e a b : ℝ)) (m a) η ρ U V
      h_sum_hyp_206 h_lt_hyp_894 (by exact_mod_cast (h_card_ne_zero_hyp a).2.1) h_lt_hyp_1032 (fun b => ⟨by positivity, by exact_mod_cast (h_card_ne_zero_hyp a).2.2 b⟩)
      h_le_hyp_6554 (fun b => h_sum_hyp_318 (j b)) le_rfl
    calc _ ≤ _ := this
      _ = Q := by rw [h_step_hyp_55996, hg₂]
  have hUI : ∀ i : {i : M // i ∉ Set.range j}, ∑ p : Place T, p.mvpolyPolyIdealDef * h_step_hyp_21748 i p ≤ U := fun i => h_sum_hyp_318 i.1
  set h_eq_hyp_7516 : ℝ := (Sc.card + h_step_hyp_44804.card) * Hc / (k + 1) + 2 * Real.log N with h_le_hyp_4022
  have h_mem_hyp_1964 : η * V ≤ (Sc.card + h_step_hyp_44804.card) * Hc / (k + 1) := by
    rw [hη, one_div_mul_eq_div]
    exact div_le_div_of_nonneg_right h_step_hyp_33630 (by positivity)
  have h_log_ne_zero_hyp : 0 ≤ Real.log N := Real.log_natCast_nonneg N
  have hρr : ρ / r ≤ ρ := div_le_self h_lt_hyp_894 (by exact_mod_cast hr)
  have h_le_hyp_3270 : lo ≤ h_eq_hyp_7516 := by rw [hlo, h_le_hyp_4022]; linarith
  have h_step_hyp_37446 : ρ ≤ h_eq_hyp_7516 := by
    rw [h_le_hyp_4022]; have : 0 ≤ (Sc.card + h_step_hyp_44804.card) * Hc / (k + 1) := by positivity
    linarith
  have h_le_hyp_4766 : η * V ≤ h_eq_hyp_7516 := by rw [h_le_hyp_4022]; linarith
  have h_le_hyp_13980 : 0 ≤ η * V := mul_nonneg h_lt_hyp_1032 hV0
  have h_le_hyp_7034 := witt_subspace_le_lem_702 (abelianHeightsDef_240 := Fintype.card M) (g₂ := g₂) (E := E) (h_eq_hyp_7516 := h_eq_hyp_7516) (lo := lo) (ρ := ρ)
    (h_step_hyp_37248 := η * V) (U := U) (Q := Q) (Nat.cast_nonneg _) (by positivity) hE h_le_hyp_15048 h_le_hyp_3270 h_lt_hyp_894 h_step_hyp_37446 h_le_hyp_13980 h_le_hyp_4766 rfl rfl
  have hκ : 100 * (1 + g₂) * (Fintype.card M + 1) = wittSubspaceDef_190 (Fintype.card M) (Fintype.card 𝓑.WittSubspaceNs16) := by
    rw [hg₂, wittSubspaceDef_190]
  rw [hκ] at h_le_hyp_7034
  refine ⟨fun i => ?_, fun i hi i' hi' => ⟨fun a => ?_, ?_⟩⟩
  ·
    intro a b ha' hb' hadm
    have h_step_hyp_10012 : ∀ w, b () w ∈ Ξ i := fun w => by
      obtain ⟨u, hu, h_eq_hyp_68⟩ := Finset.mem_map.1 (hb' () w)
      rw [← h_eq_hyp_68]
      exact h0 i u hu
    have h_step_hyp_59042 : ∀ v, a () v ∈ Ξ i := fun v => by
      obtain ⟨u, hu, h_eq_hyp_68⟩ := Finset.mem_map.1 (ha' () v)
      rw [← h_eq_hyp_68]
      exact h0 i u hu
    have key : infPlaceFinPlaceFinrankDef (fun v => z.val (P.pd (.inr i) (a () v) / a () v))
        (fun w => z.val (P.pd (.inr i) (b () w) / b () w)) ≤ ∑ p : Place T, p.mvpolyPolyIdealDef * lF i p := by
      unfold infPlaceFinPlaceFinrankDef
      rw [← finrank_sum_eq_of_inf_place_fin_place_lem T (fun v => Real.log (v (z.val (P.pd (.inr i) (a () v) / a () v))))
        (fun w => Real.log (w (z.val (P.pd (.inr i) (b () w) / b () w))))
        (fun w hw => h_val_lt_hyp_40 _ (h_step_hyp_62548 i _ (Finset.mem_union_left _ (h_step_hyp_10012 w))) w hw)]
      refine Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left ?_ (hwt p)
      cases p with
      | inl v =>
        exact Real.log_le_log ((AbsoluteValue.pos_iff _).2 (witt_subspace_eq_zero_lem_174 i _ (Finset.mem_union_left _ (h_step_hyp_59042 v))))
          (h_step_hyp_14880 i v _ (h_step_hyp_59042 v))
      | inr w =>
        exact Real.log_le_log ((AbsoluteValue.pos_iff _).2 (witt_subspace_eq_zero_lem_174 i _ (Finset.mem_union_left _ (h_step_hyp_10012 w.1))))
          (h_step_hyp_4942 i w.1 _ (h_step_hyp_10012 w.1) (fun hg => hadm w.1 hg ()))
    have h1 := (h_step_hyp_37716 i).1
    refine (le_of_eq (Fintype.sum_unique _)).trans (key.trans ?_)
    have := mul_le_mul_of_nonneg_left h_le_hyp_3270 (Nat.cast_nonneg (Fintype.card M) : (0 : ℝ) ≤ Fintype.card M)
    linarith
  ·
    have h_mem_hyp_3908 : i ∉ Set.range j := fun h => hi (Set.mem_insert_of_mem _ h)
    rw [log_prop_of_fin_place_lem T _ (h_val_lt_hyp_40 _ (h_le_hyp_15196 i _ (Or.inr (Or.inr (Or.inr ⟨a, rfl⟩)))))]
    have hr := core_arithmetic_le_lem_4308 Place.mvpolyPolyIdealDef h_eq_hyp_4880 hwt L h_step_hyp_21748 artinGaloisDef_1328 R submodule_iff_lem_122 Q U h_lt_hyp_344 h_step_hyp_54984 h_eq_hyp_1042 PolynomialRingsNs2176 hQ hUI a a₀ ⟨i, h_mem_hyp_3908⟩ o'
    have heq : ∑ p : Place T, p.mvpolyPolyIdealDef * max 0 (Real.log (p.IsFinPlaceFinrankLePred (z.val (artin_galois_eq_lem_56 P j o a₀ a i)))) =
        ∑ p : Place T, p.mvpolyPolyIdealDef * max 0 (L a ⟨i, h_mem_hyp_3908⟩ p - L a o' p - L a₀ ⟨i, h_mem_hyp_3908⟩ p + L a₀ o' p) :=
      Finset.sum_congr rfl fun p _ => by rw [h_log_hyp_230 a ⟨i, h_mem_hyp_3908⟩ p]
    linarith [h_le_hyp_7034.1]
  ·
    have h_mem_hyp_3908 : i ∉ Set.range j := fun h => hi (Set.mem_insert_of_mem _ h)
    have h_step_hyp_63076 : i' ∉ Set.range j := fun h => hi' (Set.mem_insert_of_mem _ h)
    have h_le_hyp_2316 : i ≠ o := fun h => hi (h ▸ Set.mem_insert _ _)
    have h_ne_hyp_112 : i' ≠ o := fun h => hi' (h ▸ Set.mem_insert _ _)
    have hs0 := polynomial_rings_eq_lem_5442 i hi
    have h_ne_zero_hyp_1960 := polynomial_rings_eq_lem_5442 i' hi'
    have h_step_hyp_31378 : z.val (MatrixLinearNs108 P j o a₀ a₁ i) ∈ X := h_le_hyp_15196 i _ (Or.inr (Or.inl rfl))
    have h_step_hyp_68 : z.val (MatrixLinearNs108 P j o a₀ a₁ i') ∈ X := h_le_hyp_15196 i' _ (Or.inr (Or.inl rfl))
    rw [log_prop_of_fin_place_lem T _ (fun w hw => ?_)]
    · have h_eq_hyp_8230 := artin_galois_le_lem_590 Place.mvpolyPolyIdealDef h_step_hyp_49996 hwt L h_step_hyp_21748 artinGaloisDef_1328 R submodule_iff_lem_122 Q U a₀ a₁ o' ⟨i, h_mem_hyp_3908⟩ ⟨i', h_step_hyp_63076⟩
        (fun p => Real.log (p.IsFinPlaceFinrankLePred (z.val (MatrixLinearNs108 P j o a₀ a₁ i))))
        (fun p => Real.log (p.IsFinPlaceFinrankLePred (z.val (MatrixLinearNs108 P j o a₀ a₁ i')))) h_lt_hyp_344 h_step_hyp_54984 h_eq_hyp_1042 PolynomialRingsNs2176 hQ hUI
        (h_sum_ne_zero_hyp _ h_step_hyp_31378 hs0) (h_sum_ne_zero_hyp _ h_step_hyp_68 h_ne_zero_hyp_1960) (MatrixLinearNs1284 ⟨i, h_mem_hyp_3908⟩ h_le_hyp_2316) (MatrixLinearNs1284 ⟨i', h_step_hyp_63076⟩ h_ne_hyp_112)
      have heq : ∑ p : Place T, p.mvpolyPolyIdealDef * max 0 (Real.log (p.IsFinPlaceFinrankLePred
            (z.val (MatrixLinearNs108 P j o a₀ a₁ i) / z.val (MatrixLinearNs108 P j o a₀ a₁ i')))) =
          ∑ p : Place T, p.mvpolyPolyIdealDef * max 0 (Real.log (p.IsFinPlaceFinrankLePred (z.val (MatrixLinearNs108 P j o a₀ a₁ i))) -
            Real.log (p.IsFinPlaceFinrankLePred (z.val (MatrixLinearNs108 P j o a₀ a₁ i')))) :=
        Finset.sum_congr rfl fun p _ => by
          rw [map_div₀, Real.log_div ((AbsoluteValue.pos_iff _).2 hs0).ne' ((AbsoluteValue.pos_iff _).2 h_ne_zero_hyp_1960).ne']
      linarith [h_le_hyp_7034.2]
    · have hw1 : w (z.val (MatrixLinearNs108 P j o a₀ a₁ i)) ≠ 0 := ((AbsoluteValue.pos_iff w.1).2 hs0).ne'
      have core_arithmetic_exists_lem_718 : w (z.val (MatrixLinearNs108 P j o a₀ a₁ i')) ≠ 0 := ((AbsoluteValue.pos_iff w.1).2 h_ne_zero_hyp_1960).ne'
      rw [map_div₀, Real.log_div hw1 core_arithmetic_exists_lem_718] at hw
      by_cases h1 : Real.log (w (z.val (MatrixLinearNs108 P j o a₀ a₁ i))) = 0
      · exact h_val_lt_hyp_40 _ h_step_hyp_68 w fun h2 => hw (by rw [h1, h2, sub_zero])
      · exact h_val_lt_hyp_40 _ h_step_hyp_31378 w h1

end Corollaries.Curves
