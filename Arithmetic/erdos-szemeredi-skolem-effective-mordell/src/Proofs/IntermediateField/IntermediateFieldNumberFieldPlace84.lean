module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation58
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlaceEq36

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs6255
open NumberField Module Polynomial IntermediateField aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_4157 AuxNs3019.aux_sym_2892 Finset
open AuxNs3019.AuxNs6255.IntermediateFieldNumberFieldNs38

def auxDef_2054 (aux_sym_2850 I : ℕ) : ℝ := 100 * (1 + I * 2 ^ I) * (aux_sym_2850 + 1)

set_option maxHeartbeats 4000000 in
open Classical aux_sym_5167.AuxNs4620.Frame.aux_sym_141 aux_sym_5167.aux_sym_9420.aux_sym_5258 in
theorem alg_hom_log_le_of_number_field_lem (hpf : numberFieldPlaceLogDef_8) (h_step_34820 : numberFieldPlaceFinrankDef_17) (h_step_28292 : AuxNs655)
    (h_step_44231 : AuxNs6843) (h_step_8672 : AuxNs4453) (aux_sym_7520 : sumDef_142) (h_step_30567 : numberFieldPlaceDerivationDef)
    {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {𝓑 : AuxNs143 F K} {M : Type} [Fintype M]
    [DecidableEq M] (P : AuxNs216 𝓑.D (𝓑.AuxNs73 ⊕ M)) (j : 𝓑.AuxNs73 ↪ M) (o : M) (a₀ a₁ : 𝓑.AuxNs73) (k : ℕ)
    (ho : o ∉ Set.range j) (z : AuxStruct13 P.L F) (S Sc h_step_39549 : Finset F) (Ξ h_step_14826 h_step_5891 : M → Finset P.L) (h_step_20159 h_step_25781 : Finset K)
    (c : 𝓑.AuxNs73 → F) (h : M → P.L) (m : 𝓑.AuxNs73 → ℕ) (e : 𝓑.AuxNs73 → 𝓑.AuxNs73 → ℕ) (r N : ℕ) (E Hc : ℝ)
    (hconst : ∀ c : F, algebraMap F P.L c ∈ z.A ∧ z.val (algebraMap F P.L c) = c)
    (hc : ∀ i, ∀ u ∈ h_step_5891 i, u ∈ Ξ i ∧ u ∈ h_step_14826 i)
    (aux_sym_6589 : ∀ i, ∀ f ∈ h_step_20159, P.x (.inr i) f ∈ Ξ i ∧ P.x (.inr i) f ∈ h_step_14826 i)
    (h0 : ∀ i, ∀ f ∈ h_step_25781, P.x (.inr i) f ∈ Ξ i)
    (hdiff : ∀ i l, l ≠ i → P.x (.inr i) 𝓑.t - P.x (.inr l) 𝓑.t ∈ Ξ i ∪ h_step_14826 i)
    (aux_sym_8683 : ∀ i ∉ insert o (Set.range j), aux_sym_177 P j o a₀ a₁ i ∈ Ξ i)
    (aux_sym_9871 : ∀ i, ∀ u ∈ Ξ i ∪ h_step_14826 i, z.val u ≠ 0 ∧ z.val (P.pd (.inr i) u) ≠ 0)
    (aux_sym_7047 : ∀ i a, aux_sym_317 P (.inr i) a ∈ z.A ∧ P.x (.inr i) (𝓑.D (𝓑.s a)) ∈ z.A)
    (hdc : ∀ a b, matrixDef_7 P j a b ∈ z.A)
    (h_step_37899 : ∀ a, ∀ i ∉ Set.range j, z.val (aux_sym_5765 P j a i) ≠ 0)
    (hh : ∀ i, z.val (h i) ≠ 0)
    (aux_sym_8119 : ∀ i ∉ insert o (Set.range j), z.val (AuxNs336 P j o a₀ a₁ i) ≠ 0)
    (h_step_6859 : ∀ a, c a ≠ 0 ∧ 0 < m a ∧ ∀ b, e a b ≤ 2 ^ Fintype.card 𝓑.AuxNs73 * m a) (hr : 0 < r) (hN : 0 < N)
    (hinv : ∀ a ∈ z.A, z.val a ≠ 0 → a⁻¹ ∈ z.A) (h_step_44574 : (N : F) ∈ S)
    (h_step_149 : h_step_20159.Nonempty) (h_step_17078 : Sc ⊆ S) (h_step_22481 : ∀ s ∈ Sc ∪ h_step_39549, ht s ≤ Hc) (h_step_3871 : 0 ≤ Hc)
    (hcov : ∀ i (w : FinitePlace F), (∀ s ∈ S, w s = 1) → ∃ u ∈ h_step_20159, w (z.val (P.x (.inr i) u)) = 1 ∧
      ∀ a b, w (z.val (aux_sym_317 P (.inr i) a)) ≤ w (z.val (P.x (.inr i) (𝓑.D u))) ∧
        w (z.val (aux_sym_317 P (.inr i) a) * z.val (P.x (.inr i) (𝓑.D (𝓑.s b))) -
          z.val (P.x (.inr i) (𝓑.D (𝓑.s a))) * z.val (aux_sym_317 P (.inr i) b)) ≤
            w (z.val (P.x (.inr i) (𝓑.D u))) ^ 3)
    (h_step_43605 : ∀ (w : AbsoluteValue F ℝ) (μ : M → ℝ), (IsNonarchimedean w ∨ ∀ n : ℕ, (n : ℝ) ≤ w n) →
      (∀ i, 0 < μ i) →
      (∀ ν : ℝ, 1 ≤ ν → (∀ s ∈ Sc, w s ≤ ν) → (∀ s ∈ h_step_39549, w s ≤ ν) → (∀ i, ∀ u ∈ h_step_5891 i, w (z.val (P.pd (.inr i) u / u)) ≤ μ i) →
        (∀ i, w (z.val (h i)) ≤
          max 1 (w (N : F)) * max 1 (w (N : F)⁻¹) * μ i ^ r * ν ^ ((r : ℝ) / (k + 1))) ∧
        ((∀ i l, l ≠ i → w (z.val (P.x (.inr i) 𝓑.t - P.x (.inr l) 𝓑.t))⁻¹ ≤ μ i) → ∀ a i,
          w (c a * z.val (aux_sym_5765 P j a i) ^ m a) ≤ max 1 (w (N : F)) * max 1 (w (N : F)⁻¹) *
            ((∏ b, μ (j b) ^ e a b) * μ i ^ m a * ν ^ ((m a : ℝ) / (k + 1))))) ∧
      (IsNonarchimedean w → (∀ s ∈ Sc, w s ≤ 1) → w (N : F) = 1 →
        (∀ i a, w (z.val (aux_sym_317 P (.inr i) a)) ≤ μ i) →
        (∀ i, w (z.val (h i)) ≤ μ i ^ r) ∧ ∀ a b, w (c a * z.val (matrixDef_7 P j a b) ^ m a) ≤
          ∏ b', μ (j b') ^ e a b'))
    (hE : 0 ≤ E)
    (hsF : aux_sym_270 (P.pd ∘ Sum.inr) z (S.map ⟨algebraMap F P.L, (algebraMap F P.L).injective⟩) Ξ E)
    (hsB : aux_sym_270 (P.pd ∘ Sum.inr) z (S.map ⟨algebraMap F P.L, (algebraMap F P.L).injective⟩) h_step_14826 E) :
    (∀ i, aux_sym_270 (fun _ : Unit => P.pd (.inr i)) z (S.map ⟨algebraMap F P.L, (algebraMap F P.L).injective⟩)
      (fun _ => h_step_25781.map ⟨P.x (.inr i), (P.x (.inr i)).injective⟩)
        (E + Fintype.card M * ((Sc.card + h_step_39549.card) * Hc / (k + 1) + 2 * Real.log N))) ∧
    ∀ i ∉ insert o (Set.range j), ∀ i' ∉ insert o (Set.range j),
      (∀ a, ht (z.val (aux_sym_177 P j o a₀ a i)) ≤ auxDef_2054 (Fintype.card M) (Fintype.card 𝓑.AuxNs73) *
        (E + ((Sc.card + h_step_39549.card) * Hc / (k + 1) + 2 * Real.log N))) ∧
      ht (z.val (AuxNs336 P j o a₀ a₁ i) / z.val (AuxNs336 P j o a₀ a₁ i')) ≤
        auxDef_2054 (Fintype.card M) (Fintype.card 𝓑.AuxNs73) * (E + ((Sc.card + h_step_39549.card) * Hc / (k + 1) + 2 * Real.log N)) := by
  classical
  open aux_sym_5167.aux_sym_9420.aux_sym_5258.NumberFieldPlaceNs13 aux_sym_5167.aux_sym_9420.aux_sym_5258.FinsetCardNs5
    aux_sym_5167.aux_sym_9420.aux_sym_5258.DerivationMatrixNs7 in
  set S' : Finset P.L := S.map ⟨algebraMap F P.L, (algebraMap F P.L).injective⟩ with hS'
  have h_step_22192 : ∀ {u : P.L}, z.val u ≠ 0 → u ∈ z.A := fun {u} hu => by
    by_contra hA; exact hu (aux_eq_zero_lem_42 z hA)
  have h_step_48866 : ∀ {u : P.L}, z.val u ≠ 0 → u⁻¹ ∈ z.A := fun {u} hu => hinv u (h_step_22192 hu) hu
  have hnez : ∀ {u : P.L}, z.val u ≠ 0 → u ≠ 0 := fun {u} hu h0 => hu (by rw [h0, aux_sym_290])
  have h_step_188 : ∀ w : FinitePlace F, (∀ c' ∈ S', w (z.val c') = 1) ↔ ∀ s ∈ S, w s = 1 := by
    intro w
    constructor
    · intro hw s hs
      have := hw _ (Finset.mem_map_of_mem _ hs)
      rwa [Function.Embedding.coeFn_mk, (hconst s).2] at this
    · intro hw c' hc'
      obtain ⟨s, hs, rfl⟩ := Finset.mem_map.1 hc'
      rw [Function.Embedding.coeFn_mk, (hconst s).2]
      exact hw s hs
  have hfA : ∀ i, ∀ u ∈ Ξ i ∪ h_step_14826 i, (u ∈ z.A ∧ u⁻¹ ∈ z.A) ∧ (P.pd (.inr i) u ∈ z.A ∧ (P.pd (.inr i) u)⁻¹ ∈ z.A) :=
    fun i u hu => ⟨⟨h_step_22192 (aux_sym_9871 i u hu).1, h_step_48866 (aux_sym_9871 i u hu).1⟩,
      ⟨h_step_22192 (aux_sym_9871 i u hu).2, h_step_48866 (aux_sym_9871 i u hu).2⟩⟩
  have h_step_53659 : ∀ i, ∀ u ∈ Ξ i ∪ h_step_14826 i,
      z.val (P.pd (.inr i) u / u) = z.val (P.pd (.inr i) u) / z.val u := fun i u hu =>
    aux_lem_517 z (hfA i u hu).2.1 (hfA i u hu).1.1 (hfA i u hu).1.2
  have aux_sym_6647 : ∀ i, ∀ u ∈ Ξ i ∪ h_step_14826 i, z.val (P.pd (.inr i) u / u) ≠ 0 := fun i u hu => by
    rw [h_step_53659 i u hu]; exact div_ne_zero (aux_sym_9871 i u hu).2 (aux_sym_9871 i u hu).1
  have hxv : ∀ i, ∀ u ∈ h_step_20159, P.x (.inr i) u ∈ Ξ i ∧ P.x (.inr i) u ∈ h_step_14826 i := aux_sym_6589
  have h_step_45428 : ∀ i (w : FinitePlace F), (∀ c' ∈ S', w (z.val c') = 1) → ∃ u ∈ h_step_20159,
      w (z.val (P.x (.inr i) u)) = 1 ∧ (∀ a, w (z.val (aux_sym_317 P (.inr i) a)) ≤ w (z.val (P.x (.inr i) (𝓑.D u)))) ∧
      ∀ a b, w (z.val (aux_sym_317 P (.inr i) a) * z.val (P.x (.inr i) (𝓑.D (𝓑.s b))) -
        z.val (P.x (.inr i) (𝓑.D (𝓑.s a))) * z.val (aux_sym_317 P (.inr i) b)) ≤
          w (z.val (P.x (.inr i) (𝓑.D u))) ^ 3 := fun i w hw => by
    obtain ⟨u, hu, h1, h2⟩ := hcov i w ((h_step_188 w).1 hw)
    obtain ⟨a₂⟩ : Nonempty 𝓑.AuxNs73 := ⟨a₀⟩
    exact ⟨u, hu, h1, fun a => (h2 a a₂).1, fun a b => (h2 a b).2⟩
  obtain ⟨u₀, h_step_22970⟩ := h_step_149
  obtain ⟨h_step_31545, h_step_4907, h_step_10784, h_step_40144, h_step_43047, h_step_13131, h_step_4353, -, hEF⟩ := h_step_30567 F P.L F M (P.pd ∘ Sum.inr) z S' Ξ E
    (fun i => ⟨_, (hxv i u₀ h_step_22970).1⟩) (fun i u hu => aux_sym_6647 i u (Finset.mem_union_left _ hu))
    (fun w i hw => by
      obtain ⟨u, hu, h1, -⟩ := h_step_45428 i w hw
      exact ⟨_, (hxv i u hu).1, h1⟩) hsF
  obtain ⟨μB, h_step_23237, hμB, h_step_17592, h_step_5296, h_step_26640, h_step_20466, -, h_step_21099⟩ := h_step_30567 F P.L F M (P.pd ∘ Sum.inr) z S' h_step_14826 E
    (fun i => ⟨_, (hxv i u₀ h_step_22970).2⟩) (fun i u hu => aux_sym_6647 i u (Finset.mem_union_right _ hu))
    (fun w i hw => by
      obtain ⟨u, hu, h1, -⟩ := h_step_45428 i w hw
      exact ⟨_, (hxv i u hu).2, h1⟩) hsB
  set X : Finset F := (Finset.univ.biUnion fun i : M =>
      ((Ξ i ∪ h_step_14826 i).image fun u => z.val (P.pd (.inr i) u / u)) ∪
      ({z.val (h i), z.val (AuxNs336 P j o a₀ a₁ i)} ∪
      ((Finset.univ.image fun a => z.val (aux_sym_5765 P j a i)) ∪
      (Finset.univ.image fun a => z.val (aux_sym_177 P j o a₀ a i))))) ∪
      ((Sc ∪ h_step_39549) ∪ insert (N : F) (Finset.univ.image c)) with h_step_47152
  have h_step_55377 : ∀ i, ∀ u ∈ Ξ i ∪ h_step_14826 i, z.val (P.pd (.inr i) u / u) ∈ X := fun i u hu =>
    Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _,
      Finset.mem_union_left _ (Finset.mem_image_of_mem _ hu)⟩)
  have h_step_55233 : ∀ i (y : F), (y = z.val (h i) ∨ y = z.val (AuxNs336 P j o a₀ a₁ i) ∨
      (∃ a, y = z.val (aux_sym_5765 P j a i)) ∨ ∃ a, y = z.val (aux_sym_177 P j o a₀ a i)) → y ∈ X := by
    intro i y hy
    refine Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, Finset.mem_union_right _ ?_⟩)
    rcases hy with rfl | rfl | ⟨a, rfl⟩ | ⟨a, rfl⟩
    · exact Finset.mem_union_left _ (by simp)
    · exact Finset.mem_union_left _ (by simp)
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ a)))
    · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ a)))
  have hXs : ∀ s ∈ Sc ∪ h_step_39549, s ∈ X := fun s hs => Finset.mem_union_right _ (Finset.mem_union_left _ hs)
  have h_step_34582 : (N : F) ∈ X := Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_insert_self _ _))
  have h_step_18364 : ∀ a, c a ∈ X := fun a => Finset.mem_union_right _ (Finset.mem_union_right _
    (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ a))))
  obtain ⟨T, h_step_1003, hTν⟩ := place_log_ne_zero_of_number_field_lem hpf X (Sum.elim h_step_4907 h_step_23237)
    (fun s => by cases s with | inl i => exact h_step_43047 i | inr i => exact h_step_5296 i)
  have h_step_52567 : ∀ y ∈ X, ∀ w : FinitePlace F, Real.log (w y) ≠ 0 → w ∈ T := fun y hy w hw => by
    by_cases h0 : y = 0
    · rw [h0, map_zero, Real.log_zero] at hw; exact absurd rfl hw
    · exact h_step_1003 y hy h0 w hw
  have h_step_40831 : ∀ y ∈ X, y ≠ 0 → ∑ p : aux_sym_9762 T, p.aux_sym_257 * Real.log (p.placeFinsetDef y) = 0 :=
    fun y hy h0 => log_sum_eq_zero_of_place_lem hpf T h0 (h_step_52567 y hy)
  set mF : M → aux_sym_9762 T → ℝ := fun i => Sum.elim (h_step_31545 i) (fun w => h_step_4907 i w.1)
  set aux_sym_8287 : M → aux_sym_9762 T → ℝ := fun i => Sum.elim (μB i) (fun w => h_step_23237 i w.1)
  have aux_sym_1617 : ∀ i p, 0 < mF i p := fun i p => by
    cases p with
    | inl v => exact h_step_10784 i v
    | inr w => exact h_step_40144 i w.1
  have h_step_9677 : ∀ i p, 0 < aux_sym_8287 i p := fun i p => by
    cases p with
    | inl v => exact hμB i v
    | inr w => exact h_step_17592 i w.1
  set lF : M → aux_sym_9762 T → ℝ := fun i p => Real.log (mF i p)
  set h_step_35810 : M → aux_sym_9762 T → ℝ := fun i p => Real.log (aux_sym_8287 i p)
  set lam : M → aux_sym_9762 T → ℝ := fun i p => max (lF i p) (h_step_35810 i p)
  set mvpoly_poly_eq_zero_lem_16 : M → aux_sym_9762 T → ℝ := fun i p => min (lF i p) (h_step_35810 i p)
  set h_step_29147 : aux_sym_9762 T → ℝ := fun p => ∑ s ∈ Sc ∪ h_step_39549, max 0 (Real.log (p.placeFinsetDef s)) with h_step_39763
  set aux_sym_9056 : aux_sym_9762 T → ℝ := fun p => Real.log (max 1 (p.placeFinsetDef (N : F)) * max 1 (p.placeFinsetDef (N : F)⁻¹))
    with hrN
  have h_step_28036 : ∀ p, 0 ≤ h_step_29147 p := fun p => Finset.sum_nonneg fun g _ => le_max_left _ _
  have h_step_26725 : ∀ p, 0 ≤ aux_sym_9056 p := fun p =>
    Real.log_nonneg (one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _))
  have h_step_54919 : ∀ p : aux_sym_9762 T, ∀ s ∈ Sc ∪ h_step_39549, p.placeFinsetDef s ≤ Real.exp (h_step_29147 p) := fun p s hs => by
    by_cases h0 : s = 0
    · rw [h0, map_zero]; exact (Real.exp_pos _).le
    · have hpos : 0 < p.placeFinsetDef s := (AbsoluteValue.pos_iff p.placeFinsetDef).2 h0
      calc p.placeFinsetDef s = Real.exp (Real.log (p.placeFinsetDef s)) := (Real.exp_log hpos).symm
        _ ≤ Real.exp (h_step_29147 p) := Real.exp_le_exp.2 ((le_max_right 0 _).trans
            (Finset.single_le_sum (f := fun s => max 0 (Real.log (p.placeFinsetDef s)))
              (fun s _ => le_max_left _ _) hs))
  have h_step_31800 : ∀ p, 1 ≤ Real.exp (h_step_29147 p) := fun p => Real.one_le_exp (h_step_28036 p)
  have h_step_30096 : ∀ i p, Real.log (min (mF i p) (aux_sym_8287 i p)) = mvpoly_poly_eq_zero_lem_16 i p := fun i p =>
    log_eq_lem_101 (aux_sym_1617 i p) (h_step_9677 i p)
  have h_step_24661 : ∀ i p, Real.log (max (mF i p) (aux_sym_8287 i p)) = lam i p := fun i p =>
    log_eq_lem_3 (aux_sym_1617 i p) (h_step_9677 i p)
  have h_step_38108 : ∀ p : aux_sym_9762 T, ∀ i, ∀ u ∈ Ξ i, (∀ w : T, p = .inr w → (∀ c' ∈ S', w.1 (z.val c') = 1) →
      w.1 (z.val u) = 1) → p.placeFinsetDef (z.val (P.pd (.inr i) u / u)) ≤ mF i p := fun p i u hu hadm => by
    cases p with
    | inl v => exact h_step_13131 i v u hu
    | inr w => exact h_step_4353 i w.1 u hu (hadm w rfl)
  have h_step_16540 : ∀ p : aux_sym_9762 T, ∀ i, ∀ u ∈ h_step_14826 i, (∀ w : T, p = .inr w → (∀ c' ∈ S', w.1 (z.val c') = 1) →
      w.1 (z.val u) = 1) → p.placeFinsetDef (z.val (P.pd (.inr i) u / u)) ≤ aux_sym_8287 i p := fun p i u hu hadm => by
    cases p with
    | inl v => exact h_step_26640 i v u hu
    | inr w => exact h_step_20466 i w.1 u hu (hadm w rfl)
  set aux_sym_8494 : aux_sym_9762 T → Prop := fun p => ∀ w : T, p = .inr w → ¬ ∀ c' ∈ S', w.1 (z.val c') = 1
  have hcases : ∀ p : aux_sym_9762 T, aux_sym_8494 p ∨ ∃ w : T, p = .inr w ∧ ∀ c' ∈ S', w.1 (z.val c') = 1 := fun p => by
    cases p with
    | inl v => exact Or.inl fun w h => absurd h Sum.inl_ne_inr
    | inr w =>
      by_cases hw : ∀ c' ∈ S', w.1 (z.val c') = 1
      · exact Or.inr ⟨w, rfl, hw⟩
      · exact Or.inl fun w' h => by cases Sum.inr_injective h; exact hw
  have h_step_39860 : ∀ p, aux_sym_8494 p → ∀ i, ∀ u ∈ Ξ i, p.placeFinsetDef (z.val (P.pd (.inr i) u / u)) ≤ mF i p :=
    fun p hb i u hu => h_step_38108 p i u hu fun w hp hg => absurd hg (hb w hp)
  have h_step_54967 : ∀ p, aux_sym_8494 p → ∀ i, ∀ u ∈ h_step_14826 i, p.placeFinsetDef (z.val (P.pd (.inr i) u / u)) ≤ aux_sym_8287 i p :=
    fun p hb i u hu => h_step_16540 p i u hu fun w hp hg => absurd hg (hb w hp)
  have h_step_52168 : ∀ w : T, (∀ c' ∈ S', w.1 (z.val c') = 1) → ∀ i,
      (∀ a, w.1 (z.val (aux_sym_317 P (.inr i) a)) ≤ min (mF i (.inr w)) (aux_sym_8287 i (.inr w))) ∧
      ∀ a b, w.1 (z.val (aux_sym_317 P (.inr i) a) * z.val (P.x (.inr i) (𝓑.D (𝓑.s b))) -
        z.val (P.x (.inr i) (𝓑.D (𝓑.s a))) * z.val (aux_sym_317 P (.inr i) b)) ≤
          min (mF i (.inr w)) (aux_sym_8287 i (.inr w)) ^ 3 := by
    intro w hw i
    obtain ⟨u, hu, h1, hs, hW⟩ := h_step_45428 i w.1 hw
    have hxu := hxv i u hu
    have heq : w.1 (z.val (P.pd (.inr i) (P.x (.inr i) u) / P.x (.inr i) u)) =
        w.1 (z.val (P.x (.inr i) (𝓑.D u))) := by
      rw [h_step_53659 i _ (Finset.mem_union_left _ hxu.1), aux_eq_lem_9527, map_div₀, h1, div_one]
    have hadm : ∀ w' : T, (Sum.inr w : aux_sym_9762 T) = .inr w' → (∀ c' ∈ S', w'.1 (z.val c') = 1) →
        w'.1 (z.val (P.x (.inr i) u)) = 1 := fun w' hw' _ => by
      cases Sum.inr_injective hw'; exact h1
    have hF : w.1 (z.val (P.pd (.inr i) (P.x (.inr i) u) / P.x (.inr i) u)) ≤ mF i (.inr w) :=
      h_step_38108 (.inr w) i _ hxu.1 hadm
    have hB : w.1 (z.val (P.pd (.inr i) (P.x (.inr i) u) / P.x (.inr i) u)) ≤ aux_sym_8287 i (.inr w) :=
      h_step_16540 (.inr w) i _ hxu.2 hadm
    rw [heq] at hF hB
    have hm := le_min hF hB
    exact ⟨fun a => (hs a).trans hm, fun a b => (hW a b).trans (pow_le_pow_left₀ (by positivity) hm 3)⟩
  have h_step_54214 : ∀ w : T, (∀ c' ∈ S', w.1 (z.val c') = 1) → ∀ s ∈ Sc, w.1 s ≤ 1 := fun w hw s hs =>
    ((h_step_188 w.1).1 hw s (h_step_17078 hs)).le
  have hN1 : ∀ w : T, (∀ c' ∈ S', w.1 (z.val c') = 1) → w.1 (N : F) = 1 := fun w hw =>
    (h_step_188 w.1).1 hw _ h_step_44574
  have h_step_35558 : ∀ w : T, IsNonarchimedean (aux_sym_9762.placeFinsetDef (Sum.inr w : aux_sym_9762 T)) := fun w x y =>
    FinitePlace.add_le w.1 x y
  have h_step_12597 : ∀ p : aux_sym_9762 T, IsNonarchimedean p.placeFinsetDef ∨ ∀ n : ℕ, (n : ℝ) ≤ p.placeFinsetDef n := fun p => by
    cases p with
    | inl v =>
      right
      intro n
      show (n : ℝ) ≤ v (n : F)
      rw [eq_of_place_lem_95]
    | inr w => exact Or.inl (h_step_35558 w)
  set η : ℝ := 1 / (k + 1) with hη
  have h_step_25833 : 0 ≤ η := by positivity
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have aux_sym_4354 : ∀ i p, Real.log (p.placeFinsetDef (z.val (h i))) ≤ r * mvpoly_poly_eq_zero_lem_16 i p + η * r * h_step_29147 p + aux_sym_9056 p := by
    intro i p
    have hμ : ∀ i, 0 < min (mF i p) (aux_sym_8287 i p) := fun i => lt_min (aux_sym_1617 i p) (h_step_9677 i p)
    have hpos : 0 < p.placeFinsetDef (z.val (h i)) := (AbsoluteValue.pos_iff _).2 (hh i)
    rcases hcases p with hb | ⟨w, rfl, hw⟩
    · have aux_sym_7917 := ((h_step_43605 p.placeFinsetDef _ (h_step_12597 p) hμ).1 (Real.exp (h_step_29147 p)) (h_step_31800 p)
        (fun s hs => h_step_54919 p s (Finset.mem_union_left _ hs)) (fun s hs => h_step_54919 p s (Finset.mem_union_right _ hs))
        (fun i u hu => le_min (h_step_39860 p hb i u (hc i u hu).1) (h_step_54967 p hb i u (hc i u hu).2))).1 i
      beta_reduce at aux_sym_7917
      have hLp : 0 < max 1 (p.placeFinsetDef (N : F)) * max 1 (p.placeFinsetDef (N : F)⁻¹) :=
        mul_pos (lt_of_lt_of_le one_pos (le_max_left _ _)) (lt_of_lt_of_le one_pos (le_max_left _ _))
      have hl := Real.log_le_log hpos aux_sym_7917
      rw [Real.log_mul (mul_pos hLp (pow_pos (hμ i) r)).ne' (Real.rpow_pos_of_pos (Real.exp_pos _) _).ne',
        Real.log_mul hLp.ne' (pow_pos (hμ i) r).ne', Real.log_pow, Real.log_rpow (Real.exp_pos _), Real.log_exp,
        h_step_30096] at hl
      have h_step_29531 : aux_sym_9056 p = Real.log (max 1 (p.placeFinsetDef (N : F)) * max 1 (p.placeFinsetDef (N : F)⁻¹)) := rfl
      have : (r : ℝ) / (k + 1) * h_step_29147 p = η * r * h_step_29147 p := by rw [hη]; ring
      linarith
    · have hgd := ((h_step_43605 _ _ (h_step_12597 _) hμ).2 (h_step_35558 w) (h_step_54214 w hw) (hN1 w hw)
        (fun i a => (h_step_52168 w hw i).1 a)).1 i
      have hl := Real.log_le_log hpos hgd
      rw [Real.log_pow, h_step_30096] at hl
      have h1 : 0 ≤ η * r * h_step_29147 (.inr w) := by have := h_step_28036 (.inr w); positivity
      have := h_step_26725 (.inr w)
      linarith
  have h_step_7190 : (0 : ℝ) < N := by exact_mod_cast hN
  have h_step_3412 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have h_step_31283 : ∀ v : InfinitePlace F, aux_sym_9056 (.inl v) = Real.log N := fun v => by
    show Real.log (max 1 (v (N : F)) * max 1 (v (N : F)⁻¹)) = _
    rw [map_inv₀, eq_of_place_lem_95, max_eq_right h_step_3412, max_eq_left (inv_le_one_of_one_le₀ h_step_3412), mul_one]
  have h_step_29286 : ∀ w : T, aux_sym_9056 (.inr w) = Real.log (max 1 (w.1 (N : F)⁻¹)) := fun w => by
    show Real.log (max 1 (w.1 (N : F)) * max 1 (w.1 (N : F)⁻¹)) = _
    rw [max_eq_left (le_of_number_field_place_lem_28 w.1 N), one_mul]
  have hsupp : ∀ w : FinitePlace F, Real.log (max 1 (w (N : F)⁻¹)) ≠ 0 → w ∈ T := fun w hw => by
    by_contra h_step_41654
    have h0 : Real.log (w (N : F)) = 0 := by
      by_contra h; exact h_step_41654 (h_step_52567 _ h_step_34582 w h)
    have h_step_55697 : (N : F) ≠ 0 := by exact_mod_cast hN.ne'
    have h1 : w (N : F) = 1 := Real.eq_one_of_pos_of_log_eq_zero ((AbsoluteValue.pos_iff _).2 h_step_55697) h0
    apply hw
    rw [map_inv₀, h1, inv_one, max_self, Real.log_one]
  have h_step_33920 : ∑ p : aux_sym_9762 T, p.aux_sym_257 * aux_sym_9056 p = 2 * Real.log N := by
    have h1 : ∑ p : aux_sym_9762 T, p.aux_sym_257 * aux_sym_9056 p = ∑ p : aux_sym_9762 T, p.aux_sym_257 *
        Sum.elim (fun _ => Real.log N) (fun w : T => Real.log (max 1 (w.1 (N : F)⁻¹))) p :=
      Finset.sum_congr rfl fun p _ => by
        cases p with
        | inl v => rw [h_step_31283 v]; rfl
        | inr w => rw [h_step_29286 w]; rfl
    have h2 := finrank_sum_of_place_lem_2 T (fun _ => Real.log N) (fun w => Real.log (max 1 (w (N : F)⁻¹))) hsupp
    rw [h1]
    refine h2.trans ?_
    rw [(h_step_34820 F N hN).2, ← Finset.sum_mul,
      show (∑ v : InfinitePlace F, (v.mult : ℝ)) = finrank ℚ F by exact_mod_cast InfinitePlace.sum_mult_eq]
    have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
    field_simp
    ring
  set V : ℝ := ∑ p : aux_sym_9762 T, p.aux_sym_257 * h_step_29147 p with hV
  set ρ : ℝ := 2 * Real.log N with h_step_44124
  have h_step_22640 : 0 ≤ ρ := by have := Real.log_natCast_nonneg N; positivity
  have hwt : ∀ p : aux_sym_9762 T, 0 ≤ p.aux_sym_257 := fun p => p.aux_le_lem_70
  have hV0 : 0 ≤ V := Finset.sum_nonneg fun p _ => mul_nonneg (hwt p) (h_step_28036 p)
  have h_step_29619 : V ≤ (Sc.card + h_step_39549.card) * Hc := by
    have h_step_46993 : V = ∑ s ∈ Sc ∪ h_step_39549, ht s := by
      rw [hV]
      simp only [h_step_39763, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s hs => ?_
      rw [log_sum_eq_of_place_lem T s (h_step_52567 s (hXs s hs))]
    rw [h_step_46993]
    calc ∑ s ∈ Sc ∪ h_step_39549, ht s ≤ ∑ _s ∈ Sc ∪ h_step_39549, Hc := Finset.sum_le_sum fun s hs => h_step_22481 s hs
      _ = (Sc ∪ h_step_39549).card * Hc := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (Sc.card + h_step_39549.card) * Hc := by
        gcongr
        exact_mod_cast Finset.card_union_le Sc h_step_39549
  set lo : ℝ := η * V + ρ / r with hlo
  have h_step_54627 : 0 ≤ lo := by positivity
  have aux_sym_2099 : ∀ i, -lo ≤ ∑ p : aux_sym_9762 T, p.aux_sym_257 * min (lF i p) (h_step_35810 i p) := fun i => by
    have aux_sym_8602 : z.val (h i) ∈ X := h_step_55233 i _ (Or.inl rfl)
    have := h_step_8672 (aux_sym_9762 T) aux_sym_9762.aux_sym_257 (fun p => Real.log (p.placeFinsetDef (z.val (h i)))) (mvpoly_poly_eq_zero_lem_16 i) h_step_29147 aux_sym_9056 r η hr'
      hwt (h_step_40831 _ aux_sym_8602 (hh i)) (aux_sym_4354 i)
    rw [h_step_33920] at this
    rw [hlo]
    linarith
  have h_step_18287 : ∀ i, ∑ p : aux_sym_9762 T, p.aux_sym_257 * lF i p =
      (∑ v, v.mult * Real.log (h_step_31545 i v) + ∑ᶠ w, Real.log (h_step_4907 i w)) / finrank ℚ F := fun i => by
    rw [← finrank_sum_of_place_lem_2 T (fun v => Real.log (h_step_31545 i v)) (fun w => Real.log (h_step_4907 i w))
      (fun w hw => hTν (.inl i) w (fun h1 : h_step_4907 i w = 1 => hw (by rw [h1, Real.log_one])))]
    refine Finset.sum_congr rfl fun p _ => ?_
    cases p <;> rfl
  have h_step_47976 : ∀ i, ∑ p : aux_sym_9762 T, p.aux_sym_257 * h_step_35810 i p =
      (∑ v, v.mult * Real.log (μB i v) + ∑ᶠ w, Real.log (h_step_23237 i w)) / finrank ℚ F := fun i => by
    rw [← finrank_sum_of_place_lem_2 T (fun v => Real.log (μB i v)) (fun w => Real.log (h_step_23237 i w))
      (fun w hw => hTν (.inr i) w (fun h1 : h_step_23237 i w = 1 => hw (by rw [h1, Real.log_one])))]
    refine Finset.sum_congr rfl fun p _ => ?_
    cases p <;> rfl
  have hFE : ∑ i, ∑ p : aux_sym_9762 T, p.aux_sym_257 * lF i p ≤ E := by simp only [h_step_18287]; exact hEF
  have h_step_31046 : ∑ i, ∑ p : aux_sym_9762 T, p.aux_sym_257 * h_step_35810 i p ≤ E := by simp only [h_step_47976]; exact h_step_21099
  have h_step_33306 := fun i => card_sum_le_lem_34 aux_sym_9762.aux_sym_257 hwt lF h_step_35810 h_step_54627 hFE h_step_31046 aux_sym_2099 i
  set U : ℝ := 2 * E + (2 * Fintype.card M + 1) * lo with hU
  have h_step_23455 : 0 ≤ U := by positivity
  have h_step_49093 : ∀ i, ∑ p : aux_sym_9762 T, p.aux_sym_257 * lam i p ≤ U := fun i => (h_step_33306 i).2
  have : Nonempty 𝓑.AuxNs73 := ⟨a₀⟩
  have hc0 : ∀ a, c a ≠ 0 := fun a => (h_step_6859 a).1
  have h_step_8616 : ∀ a, ∀ i ∉ Set.range j, aux_sym_5765 P j a i ∈ z.A ∧ (aux_sym_5765 P j a i)⁻¹ ∈ z.A :=
    fun a i hi => ⟨h_step_22192 (h_step_37899 a i hi), h_step_48866 (h_step_37899 a i hi)⟩
  have h_step_290 : ∀ i, ∀ u ∈ Ξ i ∪ h_step_14826 i, P.pd (.inr i) u / u ∈ z.A := fun i u hu => by
    rw [div_eq_mul_inv]; exact z.A.mul_mem (hfA i u hu).2.1 (hfA i u hu).1.2
  have h_step_52637 : ∀ i p, Real.exp (lam i p) = max (mF i p) (aux_sym_8287 i p) := fun i p => by
    rw [← h_step_24661, Real.exp_log (lt_max_of_lt_left (aux_sym_1617 i p))]
  have h_step_22752 : ∀ a i, z.val (aux_sym_5765 P j a i) =
      ∑ b, z.val (matrixDef_7 P j a b) * z.val (aux_sym_317 P (.inr i) b) := fun a i => by
    unfold aux_sym_5765
    rw [sum_lem_4 z _ _ (fun b _ => z.A.mul_mem (hdc a b) (aux_sym_7047 i b).1)]
    exact Finset.sum_congr rfl fun b _ => aux_lem_585 z (hdc a b) (aux_sym_7047 i b).1
  have h_step_44516 : ∀ p, aux_sym_8494 p → ∀ i l, l ≠ i →
      p.placeFinsetDef (z.val (P.x (.inr i) 𝓑.t - P.x (.inr l) 𝓑.t))⁻¹ ≤ max (mF i p) (aux_sym_8287 i p) := by
    intro p hb i l hl
    have hm := hdiff i l hl
    have heq : (z.val (P.x (.inr i) 𝓑.t - P.x (.inr l) 𝓑.t))⁻¹ =
        z.val (P.pd (.inr i) (P.x (.inr i) 𝓑.t - P.x (.inr l) 𝓑.t) / (P.x (.inr i) 𝓑.t - P.x (.inr l) 𝓑.t)) := by
      rw [h_step_53659 i _ hm, aux_eq_lem_7738 P hl, aux_lem_319, one_div]
    rw [heq]
    rcases Finset.mem_union.1 hm with hm' | hm'
    · exact (h_step_39860 p hb i _ hm').trans (le_max_left _ _)
    · exact (h_step_54967 p hb i _ hm').trans (le_max_right _ _)
  have h_step_660 : ∀ a (p : aux_sym_9762 T), Real.log (∏ b, max (mF (j b) p) (aux_sym_8287 (j b) p) ^ e a b) =
      ∑ b, (e a b : ℝ) * lam (j b) p := fun a p => by
    rw [Real.log_prod (fun b _ => pow_ne_zero _ (lt_max_of_lt_left (aux_sym_1617 (j b) p)).ne')]
    exact Finset.sum_congr rfl fun b _ => by rw [Real.log_pow, h_step_24661]
  have h_step_38997 : ∀ a (p : aux_sym_9762 T), ∑ b, (e a b : ℝ) * lam (j b) p ≤
      aux_sym_9056 p + ∑ b, (e a b : ℝ) * lam (j b) p + η * m a * h_step_29147 p := fun a p => by
    have := h_step_26725 p
    have : 0 ≤ η * m a * h_step_29147 p := by have := h_step_28036 p; positivity
    linarith
  have aux_sym_10335 : ∀ a (i : {i : M // i ∉ Set.range j}) (p : aux_sym_9762 T),
      Real.log (p.placeFinsetDef (c a)) +
          m a * (Real.log (p.placeFinsetDef (z.val (aux_sym_5765 P j a i.1))) - lam i.1 p) ≤
        aux_sym_9056 p + ∑ b, (e a b : ℝ) * lam (j b) p + η * m a * h_step_29147 p := by
    intro a i p
    have hμ : ∀ i, 0 < max (mF i p) (aux_sym_8287 i p) := fun i => lt_max_of_lt_left (aux_sym_1617 i p)
    have aux_sym_10642 : c a * z.val (aux_sym_5765 P j a i.1) ^ m a ≠ 0 :=
      mul_ne_zero (hc0 a) (pow_ne_zero _ (h_step_37899 a i.1 i.2))
    have aux_sym_5417 : Real.log (p.placeFinsetDef (c a * z.val (aux_sym_5765 P j a i.1) ^ m a)) =
        Real.log (p.placeFinsetDef (c a)) + m a * Real.log (p.placeFinsetDef (z.val (aux_sym_5765 P j a i.1))) := by
      rw [log_eq_lem_28 _ (hc0 a) (pow_ne_zero _ (h_step_37899 a i.1 i.2)), log_eq_lem_44]
    rcases hcases p with hb | ⟨w, rfl, hw⟩
    · have aux_sym_7917 := ((h_step_43605 p.placeFinsetDef _ (h_step_12597 p) hμ).1 (Real.exp (h_step_29147 p)) (h_step_31800 p)
        (fun s hs => h_step_54919 p s (Finset.mem_union_left _ hs)) (fun s hs => h_step_54919 p s (Finset.mem_union_right _ hs))
        (fun i u hu => (h_step_39860 p hb i u (hc i u hu).1).trans (le_max_left _ _))).2 (h_step_44516 p hb) a i.1
      beta_reduce at aux_sym_7917
      have hLp : 0 < max 1 (p.placeFinsetDef (N : F)) * max 1 (p.placeFinsetDef (N : F)⁻¹) :=
        mul_pos (lt_of_lt_of_le one_pos (le_max_left _ _)) (lt_of_lt_of_le one_pos (le_max_left _ _))
      have hB : 0 < (∏ b, max (mF (j b) p) (aux_sym_8287 (j b) p) ^ e a b) * max (mF i.1 p) (aux_sym_8287 i.1 p) ^ m a *
          Real.exp (h_step_29147 p) ^ ((m a : ℝ) / (k + 1)) :=
        mul_pos (mul_pos (Finset.prod_pos fun b _ => pow_pos (hμ (j b)) _) (pow_pos (hμ i.1) _))
          (Real.rpow_pos_of_pos (Real.exp_pos _) _)
      have hl := Real.log_le_log ((AbsoluteValue.pos_iff _).2 aux_sym_10642) aux_sym_7917
      rw [Real.log_mul hLp.ne' hB.ne', log_sum_lem_9 (fun b => max (mF (j b) p) (aux_sym_8287 (j b) p)) (e a) _ _ _ (m a)
        (fun b => hμ (j b)) (hμ i.1) (Real.exp_pos _), Real.log_exp, aux_sym_5417, h_step_24661] at hl
      simp only [h_step_24661] at hl
      have h_step_29531 : aux_sym_9056 p = Real.log (max 1 (p.placeFinsetDef (N : F)) * max 1 (p.placeFinsetDef (N : F)⁻¹)) := rfl
      have : (m a : ℝ) / (k + 1) * h_step_29147 p = η * m a * h_step_29147 p := by rw [hη]; ring
      linarith
    · have hgd := ((h_step_43605 _ _ (h_step_12597 _) hμ).2 (h_step_35558 w) (h_step_54214 w hw) (hN1 w hw)
        (fun i a => ((h_step_52168 w hw i).1 a).trans min_le_max)).2 a
      have hdl := sum_le_lem_75 (aux_sym_9762.placeFinsetDef (Sum.inr w : aux_sym_9762 T)) (h_step_35558 w) (c a)
        (fun b => z.val (matrixDef_7 P j a b)) (fun b => z.val (aux_sym_317 P (.inr i.1) b)) (m a) _
        (max (mF i.1 (.inr w)) (aux_sym_8287 i.1 (.inr w))) (hμ i.1).le hgd
        (fun b => ((h_step_52168 w hw i.1).1 b).trans min_le_max)
      rw [← h_step_22752] at hdl
      have hl := Real.log_le_log ((AbsoluteValue.pos_iff _).2 aux_sym_10642) hdl
      rw [aux_sym_5417, Real.log_mul (Finset.prod_ne_zero_iff.2 fun b _ => pow_ne_zero _ (hμ (j b)).ne')
        (pow_ne_zero _ (hμ i.1).ne'), h_step_660, Real.log_pow, h_step_24661] at hl
      have := h_step_38997 a (.inr w)
      linarith
  set o' : {i : M // i ∉ Set.range j} := ⟨o, ho⟩
  set L : 𝓑.AuxNs73 → {i : M // i ∉ Set.range j} → aux_sym_9762 T → ℝ :=
    fun a i p => Real.log (p.placeFinsetDef (z.val (aux_sym_5765 P j a i.1)))
  set aux_sym_9065 : 𝓑.AuxNs73 → aux_sym_9762 T → ℝ := fun a p => Real.log (p.placeFinsetDef (c a))
  set h_step_19246 : {i : M // i ∉ Set.range j} → aux_sym_9762 T → ℝ := fun i => lam i.1
  set R : 𝓑.AuxNs73 → aux_sym_9762 T → ℝ := fun a p => aux_sym_9056 p + ∑ b, (e a b : ℝ) * lam (j b) p + η * m a * h_step_29147 p
  set aux_sym_6506 : 𝓑.AuxNs73 → ℝ := fun a => (m a : ℝ) with h_step_53201
  have h_step_28719 : ∀ a i, aux_sym_177 P j o a₀ a i = aux_sym_5765 P j a i * (aux_sym_5765 P j a o)⁻¹ *
      (aux_sym_5765 P j a₀ i)⁻¹ * aux_sym_5765 P j a₀ o := fun a i => by
    simp only [aux_sym_177, div_eq_mul_inv, mul_inv, inv_inv]
    ring
  have h_step_4784 : ∀ a, ∀ i ∉ Set.range j,
      z.val (aux_sym_5765 P j a i * (aux_sym_5765 P j a o)⁻¹ * (aux_sym_5765 P j a₀ i)⁻¹ * aux_sym_5765 P j a₀ o) =
      z.val (aux_sym_5765 P j a i) * (z.val (aux_sym_5765 P j a o))⁻¹ * (z.val (aux_sym_5765 P j a₀ i))⁻¹ *
        z.val (aux_sym_5765 P j a₀ o) := fun a i hi => by
    have h1 := (h_step_8616 a i hi).1
    have h2 := (h_step_8616 a o ho).1
    have h2' := (h_step_8616 a o ho).2
    have h3 := (h_step_8616 a₀ i hi).1
    have h_step_54981 := (h_step_8616 a₀ i hi).2
    have h4 := (h_step_8616 a₀ o ho).1
    rw [aux_lem_585 z (z.A.mul_mem (z.A.mul_mem h1 h2') h_step_54981) h4, aux_lem_585 z (z.A.mul_mem h1 h2') h_step_54981,
      aux_lem_585 z h1 h2', aux_sym_63 z h2 h2', aux_sym_63 z h3 h_step_54981]
  have h_step_23593 : ∀ a (i : {i : M // i ∉ Set.range j}) (p : aux_sym_9762 T),
      Real.log (p.placeFinsetDef (z.val (aux_sym_177 P j o a₀ a i.1))) = L a i p - L a o' p - L a₀ i p + L a₀ o' p :=
    fun a i p => by
      rw [h_step_28719, h_step_4784 a i.1 i.2, map_mul, map_mul, map_mul, map_inv₀, map_inv₀]
      exact log_eq_lem_55 ((AbsoluteValue.pos_iff _).2 (h_step_37899 a i.1 i.2))
        ((AbsoluteValue.pos_iff _).2 (h_step_37899 a o ho)) ((AbsoluteValue.pos_iff _).2 (h_step_37899 a₀ i.1 i.2))
        ((AbsoluteValue.pos_iff _).2 (h_step_37899 a₀ o ho))
  have aux_sym_4995 : ∀ i : {i : M // i ∉ Set.range j}, i.1 ≠ o → ∀ p : aux_sym_9762 T,
      Real.log (p.placeFinsetDef (z.val (AuxNs336 P j o a₀ a₁ i.1))) ≤
          h_step_19246 i p + L a₁ i p - L a₁ o' p - 2 * L a₀ i p + L a₀ o' p ∨
        Real.log (p.placeFinsetDef (z.val (AuxNs336 P j o a₀ a₁ i.1))) ≤ L a₀ o' p - L a₁ o' p +
          (R a₀ p - aux_sym_9065 a₀ p) / aux_sym_6506 a₀ + (R a₁ p - aux_sym_9065 a₁ p) / aux_sym_6506 a₁ + 3 * h_step_19246 i p - 3 * L a₀ i p := by
    intro i h_step_8510 p
    have hi' : i.1 ∉ insert o (Set.range j) := fun h => (Set.mem_insert_iff.1 h).elim h_step_8510 i.2
    have hs0 : z.val (AuxNs336 P j o a₀ a₁ i.1) ≠ 0 := aux_sym_8119 i.1 hi'
    have h_step_36359 := h_step_37899 a₁ i.1 i.2
    have h_step_9548 := h_step_37899 a₁ o ho
    have h_step_45449 := h_step_37899 a₀ i.1 i.2
    have h_step_24527 := h_step_37899 a₀ o ho
    rcases hcases p with hb | ⟨w, rfl, hw⟩
    · left
      have h_step_361 : aux_sym_177 P j o a₀ a₁ i.1 ∈ Ξ i.1 := aux_sym_8683 i.1 hi'
      have hrm : aux_sym_177 P j o a₀ a₁ i.1 ∈ Ξ i.1 ∪ h_step_14826 i.1 := Finset.mem_union_left _ h_step_361
      have hr0 : aux_sym_177 P j o a₀ a₁ i.1 ≠ 0 := hnez (aux_sym_9871 i.1 _ hrm).1
      have aux_sym_1515 := aux_lem_24006 P j o a₀ a₁ i.1 z hr0 (h_step_290 i.1 _ hrm) (hfA i.1 _ hrm).1.1
        (h_step_8616 a₀ i.1 i.2).1 (h_step_8616 a₀ i.1 i.2).2 (by rw [h_step_28719, h_step_4784 a₁ i.1 i.2])
      have hq : p.placeFinsetDef (z.val (P.pd (.inr i.1) (aux_sym_177 P j o a₀ a₁ i.1) / aux_sym_177 P j o a₀ a₁ i.1)) ≤
          Real.exp (lam i.1 p) := by
        rw [h_step_52637]
        exact (h_step_39860 p hb i.1 _ h_step_361).trans (le_max_left _ _)
      exact log_le_of_exp_lem_8 p.placeFinsetDef aux_sym_1515 hs0 h_step_36359 h_step_9548 h_step_45449 h_step_24527 hq
    · right
      have hμ : ∀ i, 0 < max (mF i (.inr w)) (aux_sym_8287 i (.inr w)) := fun i => lt_max_of_lt_left (aux_sym_1617 i _)
      have hgd := ((h_step_43605 _ _ (h_step_12597 _) hμ).2 (h_step_35558 w) (h_step_54214 w hw) (hN1 w hw)
        (fun i a => ((h_step_52168 w hw i).1 a).trans min_le_max)).2
      have aux_sym_1515 := sum_eq_lem_891 P j a₀ a₁ z i.2 (Ne.symm h_step_8510) (h_step_8616 a₀ i.1 i.2).1
        (h_step_8616 a₀ i.1 i.2).2 (h_step_8616 a₁ i.1 i.2).1 (h_step_8616 a₀ o ho).1 (h_step_8616 a₁ o ho).1 (h_step_8616 a₁ o ho).2 hdc
        (aux_sym_7047 i.1) (hnez h_step_45449) (hnez h_step_24527) (hnez h_step_9548)
      have hα : ∀ a', ∀ b, aux_sym_9762.placeFinsetDef (Sum.inr w : aux_sym_9762 T) (z.val (matrixDef_7 P j a' b)) ≤
          Real.exp ((R a' (.inr w) - aux_sym_9065 a' (.inr w)) / aux_sym_6506 a') := fun a' b =>
        exp_log_le_lem_56 _ (h_step_6859 a').1 (h_step_6859 a').2.1 (hgd a' b) (by rw [h_step_660]; exact h_step_38997 a' (.inr w))
      exact log_le_of_exp_sum_lem (aux_sym_9762.placeFinsetDef (Sum.inr w : aux_sym_9762 T)) aux_sym_7520 (h_step_35558 w)
        (fun b => z.val (aux_sym_317 P (.inr i.1) b))
        (fun b => z.val (P.x (.inr i.1) (𝓑.D (𝓑.s b)))) (fun b => z.val (matrixDef_7 P j a₀ b))
        (fun b => z.val (matrixDef_7 P j a₁ b)) (lam := lam i.1 (.inr w)) aux_sym_1515 hs0 h_step_24527 h_step_9548 h_step_45449
        (fun a b => ((h_step_52168 w hw i.1).2 a b).trans (by
          rw [h_step_52637]; exact pow_le_pow_left₀ (lt_min (aux_sym_1617 _ _) (h_step_9677 _ _)).le min_le_max 3)) (hα a₀) (hα a₁)
  have h_step_48676 : ∀ a, ∑ p : aux_sym_9762 T, p.aux_sym_257 * aux_sym_9065 a p = 0 := fun a => h_step_40831 _ (h_step_18364 a) (h_step_6859 a).1
  have h_step_6095 : ∀ a (i : {i : M // i ∉ Set.range j}), ∑ p : aux_sym_9762 T, p.aux_sym_257 * L a i p = 0 := fun a i =>
    h_step_40831 _ (h_step_55233 i.1 _ (Or.inr (Or.inr (Or.inl ⟨a, rfl⟩)))) (h_step_37899 a i.1 i.2)
  have h_step_8699 : ∀ a, 0 < aux_sym_6506 a := fun a => by simp only [h_step_53201]; exact_mod_cast (h_step_6859 a).2.1
  set g₂ : ℝ := Fintype.card 𝓑.AuxNs73 * 2 ^ Fintype.card 𝓑.AuxNs73 with hg₂
  set Q : ℝ := ρ + g₂ * U + η * V with h_step_49587
  have hQ : ∀ a, (∑ p : aux_sym_9762 T, p.aux_sym_257 * R a p) / aux_sym_6506 a ≤ Q := fun a => by
    have := card_sum_le_lem_37 aux_sym_9762.aux_sym_257 aux_sym_9056 h_step_29147 (fun b => lam (j b)) (fun b => (e a b : ℝ)) (m a) η ρ U V
      h_step_33920 h_step_22640 (by exact_mod_cast (h_step_6859 a).2.1) h_step_25833 (fun b => ⟨by positivity, by exact_mod_cast (h_step_6859 a).2.2 b⟩)
      h_step_23455 (fun b => h_step_49093 (j b)) le_rfl
    calc _ ≤ _ := this
      _ = Q := by rw [h_step_49587, hg₂]
  have hUI : ∀ i : {i : M // i ∉ Set.range j}, ∑ p : aux_sym_9762 T, p.aux_sym_257 * h_step_19246 i p ≤ U := fun i => h_step_49093 i.1
  set h_step_43083 : ℝ := (Sc.card + h_step_39549.card) * Hc / (k + 1) + 2 * Real.log N with h_step_14704
  have h_step_24977 : η * V ≤ (Sc.card + h_step_39549.card) * Hc / (k + 1) := by
    rw [hη, one_div_mul_eq_div]
    exact div_le_div_of_nonneg_right h_step_29619 (by positivity)
  have h_step_8977 : 0 ≤ Real.log N := Real.log_natCast_nonneg N
  have hρr : ρ / r ≤ ρ := div_le_self h_step_22640 (by exact_mod_cast hr)
  have h_step_11947 : lo ≤ h_step_43083 := by rw [hlo, h_step_14704]; linarith
  have h_step_33061 : ρ ≤ h_step_43083 := by
    rw [h_step_14704]; have : 0 ≤ (Sc.card + h_step_39549.card) * Hc / (k + 1) := by positivity
    linarith
  have h_step_17239 : η * V ≤ h_step_43083 := by rw [h_step_14704]; linarith
  have h_step_50576 : 0 ≤ η * V := mul_nonneg h_step_25833 hV0
  have h_step_25190 := aux_le_lem_5606 (aux_sym_2850 := Fintype.card M) (g₂ := g₂) (E := E) (h_step_43083 := h_step_43083) (lo := lo) (ρ := ρ)
    (h_step_32886 := η * V) (U := U) (Q := Q) (Nat.cast_nonneg _) (by positivity) hE h_step_54627 h_step_11947 h_step_22640 h_step_33061 h_step_50576 h_step_17239 rfl rfl
  have hκ : 100 * (1 + g₂) * (Fintype.card M + 1) = auxDef_2054 (Fintype.card M) (Fintype.card 𝓑.AuxNs73) := by
    rw [hg₂, auxDef_2054]
  rw [hκ] at h_step_25190
  refine ⟨fun i => ?_, fun i hi i' hi' => ⟨fun a => ?_, ?_⟩⟩
  ·
    intro a b ha' hb' hadm
    have h_step_8802 : ∀ w, b () w ∈ Ξ i := fun w => by
      obtain ⟨u, hu, h_step_568⟩ := Finset.mem_map.1 (hb' () w)
      rw [← h_step_568]
      exact h0 i u hu
    have h_step_52258 : ∀ v, a () v ∈ Ξ i := fun v => by
      obtain ⟨u, hu, h_step_568⟩ := Finset.mem_map.1 (ha' () v)
      rw [← h_step_568]
      exact h0 i u hu
    have key : aux_decl_767 (fun v => z.val (P.pd (.inr i) (a () v) / a () v))
        (fun w => z.val (P.pd (.inr i) (b () w) / b () w)) ≤ ∑ p : aux_sym_9762 T, p.aux_sym_257 * lF i p := by
      unfold aux_decl_767
      rw [← finrank_sum_of_place_lem_2 T (fun v => Real.log (v (z.val (P.pd (.inr i) (a () v) / a () v))))
        (fun w => Real.log (w (z.val (P.pd (.inr i) (b () w) / b () w))))
        (fun w hw => h_step_52567 _ (h_step_55377 i _ (Finset.mem_union_left _ (h_step_8802 w))) w hw)]
      refine Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left ?_ (hwt p)
      cases p with
      | inl v =>
        exact Real.log_le_log ((AbsoluteValue.pos_iff _).2 (aux_sym_6647 i _ (Finset.mem_union_left _ (h_step_52258 v))))
          (h_step_13131 i v _ (h_step_52258 v))
      | inr w =>
        exact Real.log_le_log ((AbsoluteValue.pos_iff _).2 (aux_sym_6647 i _ (Finset.mem_union_left _ (h_step_8802 w.1))))
          (h_step_4353 i w.1 _ (h_step_8802 w.1) (fun hg => hadm w.1 hg ()))
    have h1 := (h_step_33306 i).1
    refine (le_of_eq (Fintype.sum_unique _)).trans (key.trans ?_)
    have := mul_le_mul_of_nonneg_left h_step_11947 (Nat.cast_nonneg (Fintype.card M) : (0 : ℝ) ≤ Fintype.card M)
    linarith
  ·
    have h_step_50391 : i ∉ Set.range j := fun h => hi (Set.mem_insert_of_mem _ h)
    rw [log_sum_eq_of_place_lem T _ (h_step_52567 _ (h_step_55233 i _ (Or.inr (Or.inr (Or.inr ⟨a, rfl⟩)))))]
    have hr := aux_le_lem_6667 aux_sym_9762.aux_sym_257 h_step_28292 hwt L h_step_19246 aux_sym_9065 R aux_sym_6506 Q U h_step_8699 h_step_48676 h_step_6095 aux_sym_10335 hQ hUI a a₀ ⟨i, h_step_50391⟩ o'
    have heq : ∑ p : aux_sym_9762 T, p.aux_sym_257 * max 0 (Real.log (p.placeFinsetDef (z.val (aux_sym_177 P j o a₀ a i)))) =
        ∑ p : aux_sym_9762 T, p.aux_sym_257 * max 0 (L a ⟨i, h_step_50391⟩ p - L a o' p - L a₀ ⟨i, h_step_50391⟩ p + L a₀ o' p) :=
      Finset.sum_congr rfl fun p _ => by rw [h_step_23593 a ⟨i, h_step_50391⟩ p]
    linarith [h_step_25190.1]
  ·
    have h_step_50391 : i ∉ Set.range j := fun h => hi (Set.mem_insert_of_mem _ h)
    have h_step_55846 : i' ∉ Set.range j := fun h => hi' (Set.mem_insert_of_mem _ h)
    have h_step_8510 : i ≠ o := fun h => hi (h ▸ Set.mem_insert _ _)
    have h_step_13594 : i' ≠ o := fun h => hi' (h ▸ Set.mem_insert _ _)
    have hs0 := aux_sym_8119 i hi
    have h_step_52723 := aux_sym_8119 i' hi'
    have h_step_27678 : z.val (AuxNs336 P j o a₀ a₁ i) ∈ X := h_step_55233 i _ (Or.inr (Or.inl rfl))
    have h_step_53 : z.val (AuxNs336 P j o a₀ a₁ i') ∈ X := h_step_55233 i' _ (Or.inr (Or.inl rfl))
    rw [log_sum_eq_of_place_lem T _ (fun w hw => ?_)]
    · have h_step_47171 := aux_sym_2127 aux_sym_9762.aux_sym_257 h_step_44231 hwt L h_step_19246 aux_sym_9065 R aux_sym_6506 Q U a₀ a₁ o' ⟨i, h_step_50391⟩ ⟨i', h_step_55846⟩
        (fun p => Real.log (p.placeFinsetDef (z.val (AuxNs336 P j o a₀ a₁ i))))
        (fun p => Real.log (p.placeFinsetDef (z.val (AuxNs336 P j o a₀ a₁ i')))) h_step_8699 h_step_48676 h_step_6095 aux_sym_10335 hQ hUI
        (h_step_40831 _ h_step_27678 hs0) (h_step_40831 _ h_step_53 h_step_52723) (aux_sym_4995 ⟨i, h_step_50391⟩ h_step_8510) (aux_sym_4995 ⟨i', h_step_55846⟩ h_step_13594)
      have heq : ∑ p : aux_sym_9762 T, p.aux_sym_257 * max 0 (Real.log (p.placeFinsetDef
            (z.val (AuxNs336 P j o a₀ a₁ i) / z.val (AuxNs336 P j o a₀ a₁ i')))) =
          ∑ p : aux_sym_9762 T, p.aux_sym_257 * max 0 (Real.log (p.placeFinsetDef (z.val (AuxNs336 P j o a₀ a₁ i))) -
            Real.log (p.placeFinsetDef (z.val (AuxNs336 P j o a₀ a₁ i')))) :=
        Finset.sum_congr rfl fun p _ => by
          rw [map_div₀, Real.log_div ((AbsoluteValue.pos_iff _).2 hs0).ne' ((AbsoluteValue.pos_iff _).2 h_step_52723).ne']
      linarith [h_step_25190.2]
    · have hw1 : w (z.val (AuxNs336 P j o a₀ a₁ i)) ≠ 0 := ((AbsoluteValue.pos_iff w.1).2 hs0).ne'
      have aux_sym_5848 : w (z.val (AuxNs336 P j o a₀ a₁ i')) ≠ 0 := ((AbsoluteValue.pos_iff w.1).2 h_step_52723).ne'
      rw [map_div₀, Real.log_div hw1 aux_sym_5848] at hw
      by_cases h1 : Real.log (w (z.val (AuxNs336 P j o a₀ a₁ i))) = 0
      · exact h_step_52567 _ h_step_53 w fun h2 => hw (by rw [h1, h2, sub_zero])
      · exact h_step_52567 _ h_step_27678 w h1

end AuxNs3019.AuxNs6255
