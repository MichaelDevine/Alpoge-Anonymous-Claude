import Proofs.WittSubspace.FixedDegreeSystemSubmodulePrime6Part2
import Proofs.AbelianHeights.PolynomialRingsSubstitutSubstitutionPolynomialRingsE
import Proofs.WittSubspace.WittSubspaceNs60FrobeniusWittSubspaceMem

noncomputable section
namespace Arithmetic2.FixedDegree
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial NumberField Module Arithmetic2.V Arithmetic2.V.WittSubspaceNs66
  Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs42 WittSubspaceNs70
open Arithmetic2.AllDegreesForm Arithmetic2.AllDegreesForm.WittSubspaceNs612
open Arithmetic2.V.WittSubspaceNs60 (specialize CoreArithmeticNs3336 WittSubspaceNs64 WittSubspaceStruct6)
open Arithmetic2.V.EffectiveForm (Bounded2 IsSumLePred28)
open AbcStatement (ht)
open Fintype (card)

private theorem log_height_le_lem_50 {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private theorem witt_subspace_le_lem_106 {F : Type} [Field F] [NumberField F] (x : 𝓞 F) : logNorm x ≤
    logHeightFinrankDef_2 x := by
  have h := ((Arithmetic2.V.WittSubspaceNs60.finrank_lt_lem_84 F).2 x 0).2.2.2.2.2.2.1
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  unfold logNorm
  rw [div_le_iff₀ hd]
  linarith

private theorem witt_subspace_eq_of_mvpoly_poly_lem_32 {γ ι φ μ S : Type} [CommRing S] (c : Option γ → S)
    (x : Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2) → S) (j : μ)
    (P : MvPolynomial (Option γ ⊕ WittSubspaceNs64 ι φ) ℤ) :
    abelianHeightsDef_36 c x (rename (mvpolyPolyDerivDef_2 j) P) = abelianHeightsDef_36 c
        (Sum.elim (fun o => x (.inl o)) fun v => x (.inr (j, v))) P := by
  simp only [abelianHeightsDef_36, coe_eval₂Hom, eval₂_rename]
  congr 1
  funext v
  rcases v with o | o | v <;> rfl

theorem witt_subspace_prop_of_mvpoly_poly_lem_212 (IsLogPrimeEqPred : WittSubspaceStruct50) (denominator : WittSubspaceNs136)
    (witt_subspace_eq_of_mvpoly_poly_lem_350 : EffectiveForm.CombinatoricsGraphNs518)
    {ArtinGaloisNs1534 MatrixLinearNs1836 MatrixLinearNs556 : ℕ → ℕ} (input : IsMvpolyPolyLePred40 ArtinGaloisNs1534) (formula : IsMvpolyPolyLePred46 MatrixLinearNs1836)
    (merge : ExplicitInequalities.InfPlaceFinPlaceStruct8 MatrixLinearNs556)
    {γ ι ζ φ μ κ : Type} [Fintype γ] [Fintype ι] [Fintype ζ] [Fintype φ] [Fintype μ] [DecidableEq μ]
        [Fintype κ]
    [Nonempty μ] (𝒜 : WittSubspaceSystemNs γ ι ζ φ μ κ) (n k len h_step_hyp_1028 g₀ contDef_50 derivDef_122 B B' H : ℕ) (P : ℝ) (lin_indep_exists_lem : ℕ → μ)
    (den cof : μ → MvPolynomial (Option γ ⊕ WittSubspaceNs64 ι φ) ℤ)
    (num : μ → WittSubspaceStruct6 ζ φ → MvPolynomial (Option γ ⊕ WittSubspaceNs64 ι φ) ℤ)
    (ρ' : κ → MvPolynomial (Option γ ⊕ Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2)) ℤ) (hn : 0 < n)
    (hchain : ∀ (p : ℕ) [Fact p.Prime], k < p → ∀ c, 𝒜.WittPrimeStruct2 p n k len lin_indep_exists_lem c)
    (hpres : ∀ j, CoreArithmeticNs3336 (𝒜.SchemesCurvesNs32 j) (n * k) 0 (den j) (cof j) (num j))
    (h_le_hyp_10960 : ∀ (R : Type) [CommRing R] (c' : Option γ → R)
        (x : Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2) → R) (c : γ → R)
      (t : ι → R), (∀ a, c' (some a) = c' none * c a) →
          (∀ l, x (.inl (some l)) = x (.inl none) * t l) →
      ∀ i, abelianHeightsDef_36 c' x (ρ' i) = (c' none * x (.inl none)) ^ h_step_hyp_1028 * abelianHeightsDef_36 c t (𝒜.ρ i))
    (h_exists_hyp_126 : n + k + card φ + card μ ≤ h_step_hyp_1028) (h_step_hyp_29412 : 𝒜.PolynomialRingsNs10 h_step_hyp_1028)
    (h_step_hyp_12304 : ∀ j, Bounded2 h_step_hyp_1028 (den j) ∧ Bounded2 h_step_hyp_1028 (cof j) ∧ ∀ l, Bounded2 h_step_hyp_1028 (num j l))
    (h_step_hyp_31806 : ArtinGaloisNs1534 h_step_hyp_1028 ≤ contDef_50)
    (hyL : n + len + card (Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2)) + card
        (μ × WittSubspaceStruct6 ζ φ) + card κ ≤ derivDef_122)
    (hyg : derivDef_122 ≤ contDef_50) (hden : Bounded2 contDef_50 (∏ j, rename (mvpolyPolyDerivDef_2 j) (den j)))
    (hnum : ∀ l : μ × WittSubspaceStruct6 ζ φ, Bounded2 contDef_50
      (rename (mvpolyPolyDerivDef_2 l.1) (num l.1 l.2) * ∏ j ∈ Finset.univ.erase l.1, rename (mvpolyPolyDerivDef_2 j) (den j)))
    (h_step_hyp_53074 : ∀ i, Bounded2 contDef_50 (ρ' i)) (hB : MatrixLinearNs1836 derivDef_122 = B) (hB1 : 1 ≤ B)
    (hg₀ : card ζ + card φ + n * k ≤ g₀) (hH : H ≤ g₀) (hN : 4 * MatrixLinearNs556 g₀ + 4 ≤ contDef_50)
    (h_lt_hyp_880 : k < contDef_50) (h_le_hyp_1166 : card γ + 2 ≤ contDef_50) (h_step_hyp_16722 : card ι * k + 2 ≤ contDef_50) (hBB' : B ≤ B')
    (hP : 3 * ((contDef_50 : ℝ) + 2) ^ B ≤ P)
    (h_le_hyp_3772 : ∀ (F : Type) [Field F] [NumberField F] (J : ℝ) (c : γ → F) (t : ι → F), 1 ≤ J →
      (∀ a, ht (c a) ≤ J) → (∀ l, ht (t l) ≤ k * J) → abelianHeightsDef_36 c t 𝒜.D ≠ 0 →
      (∀ j f i, ht (abelianHeightsDef_36 c t (𝒜.z j f i) / abelianHeightsDef_36 c t 𝒜.D) ≤ H * J) ∧
        ∀ j f, ht (abelianHeightsDef_36 c t (𝒜.β j f) / abelianHeightsDef_36 c t 𝒜.D) ≤ H * J) :
    ∀ (F : Type) [Field F] [NumberField F] (J : ℝ) (c : γ → F) (t : ι → F)
        (a : μ → InfinitePlace F → φ)
      (b : μ → FinitePlace F → φ), P * (RelativeForm.height_2 c + mvpolyPolyIdealDef_30 B' F) ≤ J →
          (∀ l, ht (t l) ≤ k * J) →
      abelianHeightsDef_36 c t 𝒜.D ≠ 0 → (∀ j f, abelianHeightsDef_36 c t (𝒜.β j f) ≠ 0) → (∀ i, abelianHeightsDef_36 c t (𝒜.ρ i) = 0) →
      (∀ j (w : InfinitePlace F) i, w (abelianHeightsDef_36 c t (𝒜.z j (a j w) i) / abelianHeightsDef_36 c t 𝒜.D) ≤ 1) →
      (∀ j (w : FinitePlace F) i, w (abelianHeightsDef_36 c t (𝒜.z j (b j w) i) / abelianHeightsDef_36 c t 𝒜.D) ≤ 1) →
      ¬ ∀ i < len, finrank ℚ F * J ≤
        infPlaceFinPlaceDef_2 (fun f => abelianHeightsDef_36 c t (𝒜.β (lin_indep_exists_lem i) f) / abelianHeightsDef_36 c t 𝒜.D) (a (lin_indep_exists_lem i))
            (b (lin_indep_exists_lem i)) := by
  classical
  subst hB
  obtain ⟨N, h_dvd_hyp_186, h_le_hyp_4790⟩ := merge ζ φ (n * k) g₀ (H : ℝ) hg₀ (by exact_mod_cast hH)
  intro F _ _ J c t a b matrix_eq_zero_lem_168 h_ne_hyp_304 hD hβ hρ hinf hfin horder
  have house := Arithmetic2.V.WittSubspaceNs60.finrank_lt_lem_84
  have h_step_hyp_46088 : ∀ x : 𝓞 F, 0 ≤ logHeightFinrankDef_2 x := fun x => ((house F).2 x 0).2.2.2.1
  have inj := IsFractionRing.injective (𝓞 F) F
  have coeff_ne_zero_of_val_lem : ∀ {u : 𝓞 F}, u ≠ 0 → algebraMap (𝓞 F) F u ≠ 0 :=
    fun hu h => hu (inj (by rw [h, map_zero]))
  have core_arithmetic_exists_lem_828 : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hs1 : 1 ≤ mvpolyPolyIdealDef_30 B' F := ((IsLogPrimeEqPred F).2 B').1
  have hfE : finrankLogDef_14 F ≤ mvpolyPolyIdealDef_30 B' F := by
    rw [← (IsLogPrimeEqPred F).1]; exact ((IsLogPrimeEqPred F).2 1).2.2 _ (hB1.trans hBB')
  have h_le_hyp_8306 : 1 ≤ finrankLogDef_14 F := by rw [← (IsLogPrimeEqPred F).1]; exact ((IsLogPrimeEqPred F).2 1).1
  have hsB : mvpolyPolyIdealDef_30 (MatrixLinearNs1836 derivDef_122) F ≤ mvpolyPolyIdealDef_30 B' F := ((IsLogPrimeEqPred F).2 _).2.2 _ hBB'
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = ((contDef_50 : ℝ) + 2) ^ MatrixLinearNs1836 derivDef_122 := ⟨_, rfl⟩
  have h_le_hyp_8996 : (0 : ℝ) ≤ contDef_50 := Nat.cast_nonneg contDef_50
  have h_le_hyp_2732 : (contDef_50 : ℝ) + 2 ≤ Q := by
    rw [hQ]; exact le_self_pow₀ (by linarith) (by omega)
  have h_ne_zero_hyp_604 : 0 < Q := by linarith
  have hN' : 4 * (N : ℝ) + 4 ≤ contDef_50 := by
    have : 4 * N + 4 ≤ contDef_50 := by omega
    exact_mod_cast this
  have h_step_hyp_1454 : 0 ≤ ∑ x, ht (c x) := Finset.sum_nonneg fun x _ => log_height_le_lem_50 _
  have h_step_hyp_17194 : RelativeForm.height_2 c = 1 + ∑ x, ht (c x) := rfl
  have hPQ : 3 * Q * (RelativeForm.height_2 c + mvpolyPolyIdealDef_30 B' F) ≤ J :=
    le_trans (mul_le_mul_of_nonneg_right (hQ ▸ hP) (by linarith)) matrix_eq_zero_lem_168
  have hQs : 2 * mvpolyPolyIdealDef_30 B' F ≤ Q * mvpolyPolyIdealDef_30 B' F :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have h_step_hyp_16638 : 2 * RelativeForm.height_2 c ≤ Q * RelativeForm.height_2 c :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have hJ1 : 1 ≤ J := by linarith
  have h_lt_hyp_1466 : 0 < J := by linarith
  have h_le_hyp_12784 : finrankLogDef_14 F ≤ J := by linarith
  have h_step_hyp_46174 : Q * (∑ x, ht (c x) + 2 * finrankLogDef_14 F) ≤ J := by
    have h1 : Q * ∑ x, ht (c x) ≤ Q * RelativeForm.height_2 c :=
      mul_le_mul_of_nonneg_left (by linarith) h_ne_zero_hyp_604.le
    have h2 : Q * finrankLogDef_14 F ≤ Q * mvpolyPolyIdealDef_30 B' F := mul_le_mul_of_nonneg_left hfE h_ne_zero_hyp_604.le
    linarith
  have h_step_hyp_21488 : Q * mvpolyPolyIdealDef_30 (MatrixLinearNs1836 derivDef_122) F ≤ J := by
    have h1 : Q * mvpolyPolyIdealDef_30 (MatrixLinearNs1836 derivDef_122) F ≤ Q * mvpolyPolyIdealDef_30 B' F := mul_le_mul_of_nonneg_left hsB h_ne_zero_hyp_604.le
    linarith
  have log_height_le_lem_26 : ∀ x : ℝ, Q * x ≤ J → x ≤ 1 / Q * J := fun x h => by
    rw [one_div_mul_eq_div, le_div_iff₀' h_ne_zero_hyp_604]; exact h
  have h_norm_le_hyp_98 : ∑ x, ht (c x) + 2 * finrankLogDef_14 F ≤ 1 / Q * J := log_height_le_lem_26 _ h_step_hyp_46174
  have h_step_hyp_17692 : ∀ x, ht (c x) ≤ J := fun x => by
    have h1 : ht (c x) ≤ ∑ x, ht (c x) :=
      Finset.single_le_sum (fun y _ => log_height_le_lem_50 (c y)) (Finset.mem_univ x)
    linarith
  have hcg : ∑ x, ht (c x) + 2 * finrankLogDef_14 F ≤ contDef_50 * J := by
    have h1 : 1 / Q * J ≤ J := by
      rw [one_div_mul_eq_div, div_le_iff₀ h_ne_zero_hyp_604]
      have := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ Q by linarith) h_lt_hyp_1466.le
      linarith
    have h2 : 1 * J ≤ contDef_50 * J := mul_le_mul_of_nonneg_right (by linarith) h_lt_hyp_1466.le
    linarith
  have h12 : 12 * (N * finrankLogDef_14 F) ≤ J := by
    have h1 : 4 * (N : ℝ) * finrankLogDef_14 F ≤ Q * finrankLogDef_14 F :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have h2 : Q * finrankLogDef_14 F ≤ Q * mvpolyPolyIdealDef_30 B' F := mul_le_mul_of_nonneg_left hfE h_ne_zero_hyp_604.le
    linarith
  have h_le_hyp_5224 : (N : ℝ) * J ≤ contDef_50 * J := mul_le_mul_of_nonneg_right (by linarith) h_lt_hyp_1466.le
  have h_step_hyp_36114 : 1 / (contDef_50 : ℝ) * J ≤ J / 4 := by
    rw [one_div_mul_eq_div, div_le_div_iff₀ (by linarith) (by norm_num)]
    exact mul_le_mul_of_nonneg_left (by linarith) h_lt_hyp_1466.le
  obtain ⟨polynomial_rings_eq_of_matrix_lem_166, absDef_186, h_step_hyp_56928, h_step_hyp_51818, hyc⟩ := denominator F γ Finset.univ c
  obtain ⟨mt, convex_measure_eq_lem_4552, h_step_hyp_4570, h_step_hyp_57718, polynomial_rings_le_lem_1006⟩ := denominator F ι Finset.univ t
  have h_step_hyp_23630 : ∑ l ∈ Finset.univ, ht (t l) + 2 * finrankLogDef_14 F ≤ contDef_50 * J := by
    have hSt : ∑ l ∈ Finset.univ, ht (t l) ≤ card ι * (k * J) :=
      calc ∑ l ∈ Finset.univ, ht (t l) ≤ ∑ _l : ι, (k : ℝ) * J := Finset.sum_le_sum fun l _ => h_ne_hyp_304 l
        _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have h_le_hyp_7170 : (card ι : ℝ) * k + 2 ≤ contDef_50 := by exact_mod_cast h_step_hyp_16722
    have h1 := mul_le_mul_of_nonneg_right h_le_hyp_7170 h_lt_hyp_1466.le
    linarith
  obtain ⟨hz, h_step_hyp_57952⟩ := h_le_hyp_3772 F J c t hJ1 h_step_hyp_17692 h_ne_hyp_304 hD
  have hm := fun j : μ => h_le_hyp_4790 F J (fun f i => abelianHeightsDef_36 c t (𝒜.z j f i) / abelianHeightsDef_36 c t 𝒜.D)
    (fun f => abelianHeightsDef_36 c t (𝒜.β j f) / abelianHeightsDef_36 c t 𝒜.D) (a j) (b j) h_le_hyp_12784 (hz j)
    (fun f => ⟨div_ne_zero (hβ j f) hD, h_step_hyp_57952 j f⟩) (hfin j) (hinf j)
  choose nn ww polynomialRingsDef_766 gg MatrixLinearNs192 CoreArithmeticNs3660 h_step_hyp_2450 h_step_hyp_51358 h_step_hyp_4746 h_le_hyp_3750 using hm
  have h_lt_hyp_468 : ∀ j, 0 ≤ h_step_hyp_51358 j ∧ 0 ≤ h_step_hyp_4746 j := fun j => by
    obtain ⟨h_step_hyp_41738, hyg, -, -, -, -, -, -, -, hS0, -, -⟩ := h_le_hyp_3750 j
    obtain ⟨linear_recurrence_eq_lem_96, -, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero hS0
    exact ⟨(h_step_hyp_46088 _).trans (h_step_hyp_41738 linear_recurrence_eq_lem_96 true).2.1, (h_step_hyp_46088 _).trans (hyg linear_recurrence_eq_lem_96).1⟩
  let cs : Option γ → 𝓞 F := fun o => o.elim polynomial_rings_eq_of_matrix_lem_166 absDef_186
  let submoduleDef_176 : (Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2)) ⊕ μ × WittSubspaceStruct6 ζ φ → 𝓞 F := Sum.elim
    (Sum.elim (fun o => o.elim mt convex_measure_eq_lem_4552)
      (fun q => Sum.elim
        (fun r => if r.2 = 2 then polynomialRingsDef_766 q.1 r.1 else if r.2 =
            3 then gg q.1 r.1 else nn q.1 r.1 (decide (r.2 = 1)))
        (fun r => if r = 0 then MatrixLinearNs192 q.1 else CoreArithmeticNs3660 q.1) q.2))
    (fun l => l.2.elim (h_step_hyp_2450 l.1) fun r => ww l.1 r.1 r.2.1 r.2.2)
  let τ : (Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2)) ⊕ μ × WittSubspaceStruct6 ζ φ → ℝ := Sum.elim
    (Sum.elim (fun _ => (contDef_50 : ℝ))
      (fun q => Sum.elim
        (fun r => if r.2 = 2 then h_step_hyp_4746 q.1 / J else if r.2 = 3 then (contDef_50 : ℝ) else h_step_hyp_51358 q.1 / J)
        (fun r => if r = 0 then (contDef_50 : ℝ) else logHeightFinrankDef_2 (CoreArithmeticNs3660 q.1) / J) q.2))
    (fun l => l.2.elim (contDef_50 : ℝ) fun _ => h_step_hyp_51358 l.1 / J)
  let xj : μ → WittSubspaceNs64 ι φ → 𝓞 F := fun j =>
    Sum.elim (fun o => submoduleDef_176 (.inl (.inl o))) fun v => submoduleDef_176 (.inl (.inr (j, v)))
  have h_eq_hyp_322 : ∀ j P, abelianHeightsDef_36 cs (submoduleDef_176 ∘ Sum.inl) (rename (mvpolyPolyDerivDef_2 j) P) = abelianHeightsDef_36 cs (xj j) P :=
    fun j P => witt_subspace_eq_of_mvpoly_poly_lem_32 cs _ j P
  have sumDef_588 : ∀ j, abelianHeightsDef_36 cs (xj j) (den j) ≠ 0 ∧
      ∀ o, abelianHeightsDef_36 cs (xj j) (den j) * submoduleDef_176 (.inr (j, o)) = abelianHeightsDef_36 cs (xj j) (num j o) := by
    intro j
    obtain ⟨h_step_hyp_41738, hyg, h_norm_lt_hyp_24, h_step_hyp_62558, h_le_hyp_6554, h_le_hyp_5316, prop_fld_1538, h_step_hyp_33772, h_step_hyp_31348, hS0, coreArithmeticDef_2274, hnorm⟩ := h_le_hyp_3750 j
    have hxd : ∀ f s, xj j (WittSubspaceNs64.mvpolyPolyDerivDef_4 f s) = nn j f s := by intro f s; cases s <;> rfl
    have hx2 : ∀ f, xj j (.inr (.inl (f, 2))) = polynomialRingsDef_766 j f := fun f => rfl
    have hx3 : ∀ f, xj j (.inr (.inl (f, 3))) = gg j f := fun f => rfl
    have hP := (hpres j F (fun o => algebraMap (𝓞 F) F (cs o))
        (fun v => algebraMap (𝓞 F) F (xj j v))).2 c t 0
      (fun g => (hyc g (Finset.mem_univ _)).1) (fun l => (polynomial_rings_le_lem_1006 l (Finset.mem_univ _)).1)
      (by simp [mvpolyPolyDef_1352, WittSubspaceSystemNs.SchemesCurvesNs32])
    simp only [WittSubspaceSystemNs.SchemesCurvesNs32, mvpolyPolyDef_1352, Polynomial.eval₂_C] at hP
    obtain ⟨h_step_hyp_15726, -, h_step_hyp_18180⟩ := hP
    have h_step_hyp_20798 := fun r s => Arithmetic2.V.WittSubspaceNs60.WittSubspaceWeightNs6.sum_prod_eq_lem_186 (n * k)
      (fun v => algebraMap (𝓞 F) F (xj j v)) (abelianHeightsDef_36 c t 𝒜.D) (fun f => abelianHeightsDef_36 c t (𝒜.β j f)) hD
          (hβ j) r s
    have hS : ∑ f, algebraMap (𝓞 F) F (xj j (.inr (.inl (f, 2)))) *
        algebraMap (𝓞 F) F (xj j (WittSubspaceNs64.mvpolyPolyDerivDef_4 f true)) ^ (n * k) /
          (abelianHeightsDef_36 c t (𝒜.β j f) / abelianHeightsDef_36 c t 𝒜.D) =
        ∑ f, (polynomialRingsDef_766 j f : F) * nn j f true ^ (n * k) / (abelianHeightsDef_36 c t (𝒜.β j f) / abelianHeightsDef_36 c t 𝒜.D) := by
      simp only [hx2, hxd]
      try rfl
    have val_fld_3972 : ∑ f, algebraMap (𝓞 F) F (xj j (.inr (.inl (f, 3)))) *
        algebraMap (𝓞 F) F (xj j (WittSubspaceNs64.mvpolyPolyDerivDef_4 f false)) ^ (n * k) /
          (abelianHeightsDef_36 c t (𝒜.β j f) / abelianHeightsDef_36 c t 𝒜.D) =
        ∑ f, (gg j f : F) * nn j f false ^ (n * k) / (abelianHeightsDef_36 c t (𝒜.β j f) / abelianHeightsDef_36 c t 𝒜.D) := by
      simp only [hx3, hxd]
      try rfl
    have mvpoly_poly_tot_deg_le_lem_206 : ∏ f, abelianHeightsDef_36 c t (𝒜.β j f) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun f _ => hβ j f
    have hunit : IsUnit (abelianHeightsDef_36 (fun o => algebraMap (𝓞 F) F (cs o))
        (fun v => algebraMap (𝓞 F) F (xj j v)) (den j)) := by
      refine h_step_hyp_15726.mpr ⟨?_, ?_, isUnit_iff_ne_zero.mpr hD, fun f =>
          isUnit_iff_ne_zero.mpr (hβ j f),
        ?_, ?_, ?_⟩
      · exact isUnit_iff_ne_zero.mpr (coeff_ne_zero_of_val_lem h_step_hyp_56928)
      · exact isUnit_iff_ne_zero.mpr (coeff_ne_zero_of_val_lem h_step_hyp_4570)
      · intro f s
        rw [hxd]
        exact isUnit_iff_ne_zero.mpr (coeff_ne_zero_of_val_lem (h_step_hyp_41738 f s).1)
      · intro r
        fin_cases r
        · exact isUnit_iff_ne_zero.mpr (coeff_ne_zero_of_val_lem h_le_hyp_6554)
        · exact isUnit_iff_ne_zero.mpr (coeff_ne_zero_of_val_lem prop_fld_1538)
      · rw [h_step_hyp_20798, hS]
        exact isUnit_iff_ne_zero.mpr (mul_ne_zero mvpoly_poly_tot_deg_le_lem_206 hS0)
    have hden : algebraMap (𝓞 F) F (abelianHeightsDef_36 cs (xj j) (den j)) =
        abelianHeightsDef_36 (fun o => algebraMap (𝓞 F) F (cs o)) (fun v => algebraMap (𝓞 F) F (xj j v))
            (den j) :=
      Arithmetic2.V.WittSubspaceNs60.WittSubspaceWeightNs6.abelian_heights_eq_of_mvpoly_poly_lem_82 _ _ _
    have hrel := (h_step_hyp_18180 hunit (fun l => algebraMap (𝓞 F) F (submoduleDef_176 (.inr (j, l))))).mpr
        ⟨fun f s i => by
        change abelianHeightsDef_36 c t 𝒜.D * algebraMap (𝓞 F) F (ww j f s i) = _
        have hw : algebraMap (𝓞 F) F (ww j f s i) = algebraMap (𝓞 F) F (nn j f s) *
            (abelianHeightsDef_36 c t (𝒜.z j f i) / abelianHeightsDef_36 c t 𝒜.D) := ((h_step_hyp_41738 f s).2.2 i).1
        rw [hxd, hw]
        field_simp, by
        rw [h_step_hyp_20798, h_step_hyp_20798, hS, val_fld_3972]
        change algebraMap (𝓞 F) F (CoreArithmeticNs3660 j) * _ =
          algebraMap (𝓞 F) F (MatrixLinearNs192 j) * (_ + algebraMap (𝓞 F) F (h_step_hyp_2450 j) * _)
        linear_combination (∏ f, abelianHeightsDef_36 c t (𝒜.β j f)) * coreArithmeticDef_2274⟩
    refine ⟨fun h0 => hunit.ne_zero (by rw [← hden, h0, map_zero]), fun o => inj ?_⟩
    rw [map_mul, hden, Arithmetic2.V.WittSubspaceNs60.WittSubspaceWeightNs6.abelian_heights_eq_of_mvpoly_poly_lem_82]
    exact hrel o
  have matrix_linear_exists_lem_288 : MvpolyPolyStruct200 (∏ j, rename (mvpolyPolyDerivDef_2 j) (den j))
      (fun l : μ × WittSubspaceStruct6 ζ φ => rename (mvpolyPolyDerivDef_2 l.1) (num l.1 l.2) * ∏ j ∈ Finset.univ.erase l.1,
        rename (mvpolyPolyDerivDef_2 j) (den j)) contDef_50 (MatrixLinearNs1836 derivDef_122) (1 / ((contDef_50 : ℝ) + 2) ^ MatrixLinearNs1836 derivDef_122) J cs submoduleDef_176 τ polynomial_rings_eq_of_matrix_lem_166 := by
    rw [← hQ]
    refine ⟨log_height_le_lem_26 _ h_step_hyp_21488, ?_, ?_, ?_, ?_, ⟨h_step_hyp_56928, (witt_subspace_le_lem_106 polynomial_rings_eq_of_matrix_lem_166).trans (h_step_hyp_51818.trans hcg)⟩⟩
    · intro o
      cases o with
      | none => exact h_step_hyp_51818.trans h_norm_le_hyp_98
      | some g => exact (hyc g (Finset.mem_univ _)).2.trans h_norm_le_hyp_98
    · rintro ((o | ⟨j, ⟨f, r⟩ | r⟩) | ⟨j, o⟩)
      · cases o with
        | none => exact ⟨h_step_hyp_57718.trans h_step_hyp_23630, le_rfl⟩
        | some l => exact ⟨(polynomial_rings_le_lem_1006 l (Finset.mem_univ _)).2.trans h_step_hyp_23630, le_rfl⟩
      · obtain ⟨h_step_hyp_41738, hyg, h_norm_lt_hyp_24, h_step_hyp_62558, -⟩ := h_le_hyp_3750 j
        fin_cases r
        · refine ⟨?_, ?_⟩
          · change logHeightFinrankDef_2 (nn j f false) ≤ h_step_hyp_51358 j / J * J
            rw [div_mul_cancel₀ _ h_lt_hyp_1466.ne']; exact (h_step_hyp_41738 f false).2.1
          · change h_step_hyp_51358 j / J ≤ contDef_50
            rw [div_le_iff₀ h_lt_hyp_1466]; exact h_norm_lt_hyp_24.trans h_le_hyp_5224
        · refine ⟨?_, ?_⟩
          · change logHeightFinrankDef_2 (nn j f true) ≤ h_step_hyp_51358 j / J * J
            rw [div_mul_cancel₀ _ h_lt_hyp_1466.ne']; exact (h_step_hyp_41738 f true).2.1
          · change h_step_hyp_51358 j / J ≤ contDef_50
            rw [div_le_iff₀ h_lt_hyp_1466]; exact h_norm_lt_hyp_24.trans h_le_hyp_5224
        · refine ⟨?_, ?_⟩
          · change logHeightFinrankDef_2 (polynomialRingsDef_766 j f) ≤ h_step_hyp_4746 j / J * J
            rw [div_mul_cancel₀ _ h_lt_hyp_1466.ne']; exact (hyg f).1
          · change h_step_hyp_4746 j / J ≤ contDef_50
            rw [div_le_iff₀ h_lt_hyp_1466]; exact h_step_hyp_62558.trans h_le_hyp_5224
        · refine ⟨?_, le_rfl⟩
          change logHeightFinrankDef_2 (gg j f) ≤ contDef_50 * J
          exact (hyg f).2.trans h_le_hyp_5224
      · obtain ⟨-, -, -, -, -, h_le_hyp_5316, -, h_step_hyp_33772, -⟩ := h_le_hyp_3750 j
        fin_cases r
        · refine ⟨?_, le_rfl⟩
          change logHeightFinrankDef_2 (MatrixLinearNs192 j) ≤ contDef_50 * J
          exact h_le_hyp_5316.trans h_le_hyp_5224
        · refine ⟨?_, ?_⟩
          · change logHeightFinrankDef_2 (CoreArithmeticNs3660 j) ≤ logHeightFinrankDef_2 (CoreArithmeticNs3660 j) / J * J
            rw [div_mul_cancel₀ _ h_lt_hyp_1466.ne']
          · change logHeightFinrankDef_2 (CoreArithmeticNs3660 j) / J ≤ contDef_50
            rw [div_le_iff₀ h_lt_hyp_1466]
            exact (h_step_hyp_33772.trans (mul_le_mul_of_nonneg_left h_le_hyp_12784 (Nat.cast_nonneg N))).trans h_le_hyp_5224
      · obtain ⟨h_step_hyp_41738, -, h_norm_lt_hyp_24, -, -, -, -, -, h_step_hyp_31348, -⟩ := h_le_hyp_3750 j
        cases o with
        | none =>
          refine ⟨?_, le_rfl⟩
          change logHeightFinrankDef_2 (h_step_hyp_2450 j) ≤ contDef_50 * J
          exact h_step_hyp_31348.trans h_le_hyp_5224
        | some q =>
          obtain ⟨f, s, i⟩ := q
          refine ⟨?_, ?_⟩
          · change logHeightFinrankDef_2 (ww j f s i) ≤ h_step_hyp_51358 j / J * J
            rw [div_mul_cancel₀ _ h_lt_hyp_1466.ne']; exact ((h_step_hyp_41738 f s).2.2 i).2
          · change h_step_hyp_51358 j / J ≤ contDef_50
            rw [div_le_iff₀ h_lt_hyp_1466]; exact h_norm_lt_hyp_24.trans h_le_hyp_5224
    · rw [map_prod]
      exact Finset.prod_ne_zero_iff.mpr fun j _ => by rw [h_eq_hyp_322]; exact (sumDef_588 j).1
    · rintro ⟨j, o⟩
      change abelianHeightsDef_36 cs (submoduleDef_176 ∘ Sum.inl) (∏ j, rename (mvpolyPolyDerivDef_2 j) (den j)) * submoduleDef_176 (.inr (j, o)) =
        abelianHeightsDef_36 cs (submoduleDef_176 ∘ Sum.inl) (rename (mvpolyPolyDerivDef_2 j) (num j o) * ∏ j' ∈ Finset.univ.erase j,
          rename (mvpolyPolyDerivDef_2 j') (den j'))
      rw [map_prod, map_mul, map_prod,
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
      simp only [h_eq_hyp_322]
      rw [mul_right_comm, (sumDef_588 j).2 o]
  have h_step_hyp_12212 : ∀ i, abelianHeightsDef_36 cs (submoduleDef_176 ∘ Sum.inl) (ρ' i) = 0 := by
    intro i
    apply inj
    have h := h_le_hyp_10960 F (fun g => algebraMap (𝓞 F) F (cs g))
        (fun l => algebraMap (𝓞 F) F ((submoduleDef_176 ∘ Sum.inl) l)) c t
      (fun g => (hyc g (Finset.mem_univ _)).1) (fun l => (polynomial_rings_le_lem_1006 l (Finset.mem_univ _)).1) i
    rw [Arithmetic2.V.WittSubspaceNs60.WittSubspaceWeightNs6.abelian_heights_eq_of_mvpoly_poly_lem_82, h, hρ i, mul_zero, map_zero]
  have hγ : ∀ i < len, 0 ≤ logHeightFinrankDef_2 (CoreArithmeticNs3660 (lin_indep_exists_lem i)) / J + h_step_hyp_4746 (lin_indep_exists_lem i) / J + ((n * k : ℕ) : ℝ) *
      (h_step_hyp_51358 (lin_indep_exists_lem i) / J) ∧
      (logHeightFinrankDef_2 (CoreArithmeticNs3660 (lin_indep_exists_lem i)) / J + h_step_hyp_4746 (lin_indep_exists_lem i) / J + ((n * k : ℕ) : ℝ) * (h_step_hyp_51358 (lin_indep_exists_lem i) / J) + 1 / contDef_50) * J ≤
        logNorm (submoduleDef_176 (.inl (.inr (lin_indep_exists_lem i, .inr 0)))) := by
    intro i hi
    obtain ⟨-, -, -, -, -, -, -, h_step_hyp_33772, -, -, -, hnorm⟩ := h_le_hyp_3750 (lin_indep_exists_lem i)
    refine ⟨add_nonneg (add_nonneg (div_nonneg (h_step_hyp_46088 _) h_lt_hyp_1466.le) (div_nonneg (h_lt_hyp_468 _).2 h_lt_hyp_1466.le))
      (mul_nonneg (Nat.cast_nonneg _) (div_nonneg (h_lt_hyp_468 _).1 h_lt_hyp_1466.le)), ?_⟩
    change _ ≤ logNorm (MatrixLinearNs192 (lin_indep_exists_lem i))
    have matrix_linear_eq_lem_1488 : J ≤ infPlaceFinPlaceDef_2 (fun f => abelianHeightsDef_36 c t (𝒜.β (lin_indep_exists_lem i) f) / abelianHeightsDef_36 c t 𝒜.D) (a (lin_indep_exists_lem i))
        (b (lin_indep_exists_lem i)) /
        finrank ℚ F := by
      rw [le_div_iff₀ core_arithmetic_exists_lem_828]; linarith only [horder i hi]
    have expand : (logHeightFinrankDef_2 (CoreArithmeticNs3660 (lin_indep_exists_lem i)) / J + h_step_hyp_4746 (lin_indep_exists_lem i) / J + ((n * k : ℕ) : ℝ) *
        (h_step_hyp_51358 (lin_indep_exists_lem i) / J) + 1 / contDef_50) * J =
        logHeightFinrankDef_2 (CoreArithmeticNs3660 (lin_indep_exists_lem i)) + h_step_hyp_4746 (lin_indep_exists_lem i) + ((n * k : ℕ) : ℝ) * h_step_hyp_51358 (lin_indep_exists_lem i) + 1 / contDef_50 * J := by
      rw [add_mul, add_mul, add_mul, div_mul_cancel₀ _ h_lt_hyp_1466.ne', div_mul_cancel₀ _ h_lt_hyp_1466.ne',
          mul_assoc,
        div_mul_cancel₀ _ h_lt_hyp_1466.ne']
    refine expand.trans_le ?_
    have h1 : h_step_hyp_4746 (lin_indep_exists_lem i) + ((n * k : ℕ) : ℝ) * h_step_hyp_51358 (lin_indep_exists_lem i) + J - N * finrankLogDef_14 F ≤
        logNorm (MatrixLinearNs192 (lin_indep_exists_lem i)) := by
      linarith only [hnorm, matrix_linear_eq_lem_1488]
    linarith only [h1, h_step_hyp_33772, h12, h_step_hyp_36114, h_lt_hyp_1466]
  refine formula (Option γ) (Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2)) (μ × WittSubspaceStruct6 ζ φ) κ _ _ ρ'
    (fun a => .inr (lin_indep_exists_lem a, .inr 0)) n len derivDef_122 contDef_50 hn hyL hyg hden hnum h_step_hyp_53074 F J
    (fun a => logHeightFinrankDef_2 (CoreArithmeticNs3660 (lin_indep_exists_lem a)) / J + h_step_hyp_4746 (lin_indep_exists_lem a) / J + ((n * k : ℕ) : ℝ) * (h_step_hyp_51358 (lin_indep_exists_lem a) / J)) cs submoduleDef_176
        τ polynomial_rings_eq_of_matrix_lem_166 matrix_linear_exists_lem_288
    h_step_hyp_12212 hγ ?_
  intro p _ s hp hsN
  have hu : s polynomial_rings_eq_of_matrix_lem_166 * ↑hsN.unit⁻¹ = 1 := hsN.mul_val_inv
  have h_step_hyp_42952 : ∀ g, (s ∘ cs) (some g) = (s ∘ cs) none * (↑hsN.unit⁻¹ * s (absDef_186 g)) := fun g => by
    change s (absDef_186 g) = s polynomial_rings_eq_of_matrix_lem_166 * (↑hsN.unit⁻¹ * s (absDef_186 g))
    rw [← mul_assoc, hu, one_mul]
  exact input γ ι ζ φ μ κ 𝒜 n k len h_step_hyp_1028 lin_indep_exists_lem den cof num ρ' hn hpres h_exists_hyp_126 h_step_hyp_29412 h_step_hyp_12304 h_le_hyp_10960 p
      (s ∘ cs) _ h_step_hyp_42952
    (hchain p (h_lt_hyp_880.trans hp) _) τ (fun j => h_step_hyp_51358 j / J) (fun j => h_step_hyp_4746 j / J)
    (fun j => ⟨div_nonneg (h_lt_hyp_468 j).1 h_lt_hyp_1466.le, fun f =>
        ⟨le_of_eq rfl, le_of_eq rfl, fun i => le_of_eq rfl⟩⟩)
    contDef_50 h_step_hyp_31806

end Arithmetic2.FixedDegree
