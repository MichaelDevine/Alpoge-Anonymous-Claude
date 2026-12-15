module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618MatrixLinear1008
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisNePart5
public import Proofs.CoreArithmetic.FieldZmodEq1158
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ExpLe78
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart37
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGalois108

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open scoped NNReal BigOperators NumberField
noncomputable section
namespace AnalyticZeroFree.Field.CoreArithmeticNs3528
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree.Field.Quantitative

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable (w : AnalyticZeroFree.Field.Quantitative.CombinatoricsGraphNs232 L) {sc : CoreArithmeticNs3364} (G : CoreArithmeticNs3528 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) w.artinGaloisDef_1328) {G₀ e₀ ε₀ : ℝ}
  (a : ℕ → (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0)

def IsArtinGaloisEqPred2220 (MatrixLinearNs1444 : ∀ r k (τ' : L ≃ₐ[ℚ] L), w.ArtinGaloisNs814 sc.ω τ' (G.M k) sc.n (a r τ') G₀ G₀ e₀ sc.τ ε₀) : w.W.M.F :=
  core_arithmetic_prop_lem_1546 Finset.univ fun τ' => (MatrixLinearNs1444 G.n 0 τ').Y fun o => zmodDef_370 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (G.M 0) (G.matrix_linear_mem_of_mvpoly_poly_lem_134 0 o)

def IsArtinGaloisLtPred64 (MatrixLinearNs1444 : ∀ r k (τ' : L ≃ₐ[ℚ] L), w.ArtinGaloisNs814 sc.ω τ' (G.M k) sc.n (a r τ') G₀ G₀ e₀ sc.τ ε₀) : w.W.M.F :=
  core_arithmetic_prop_lem_1546 ((Finset.range G.n \ {0}) ×ˢ Finset.univ) fun h_step_hyp_13470 =>
    (MatrixLinearNs1444 (G.n - h_step_hyp_13470.1) h_step_hyp_13470.1 h_step_hyp_13470.2).Y fun o => zmodDef_370 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (G.M h_step_hyp_13470.1) (G.matrix_linear_mem_of_mvpoly_poly_lem_134 h_step_hyp_13470.1 o)

theorem artin_galois_le_lem_3746 {g : CoreArithmeticNs2422} {p₀ : CoreArithmeticNs226 L} {τ₀ τ₁ : L ≃ₐ[ℚ] L} {ϑ : ℝ} (C : Chain2 g sc.n G.n τ₀ τ₁ ϑ) {c : ℕ}
    (hF : G.MatrixLinearNs364 w c sc g p₀ τ₀ τ₁ G₀ e₀ ε₀) (core_arithmetic_le_lem_1142 : 0 < G.n)
    (MatrixLinearNs1444 : ∀ r k (τ' : L ≃ₐ[ℚ] L), w.ArtinGaloisNs814 sc.ω τ' (G.M k) sc.n (C.S r τ').convex_measure_eq_lem_2594 G₀ G₀ e₀ sc.τ ε₀) :
    dist (G.coreArithmeticDef_534 w (fun r τ' => (C.S r τ').convex_measure_eq_lem_2594) MatrixLinearNs1444)
      (G.IsArtinGaloisEqPred2220 w (fun r τ' => (C.S r τ').convex_measure_eq_lem_2594) MatrixLinearNs1444 ⊞₂ G.IsArtinGaloisLtPred64 w (fun r τ' => (C.S r τ').convex_measure_eq_lem_2594) MatrixLinearNs1444) ≤
      20 * sc.e := by
  classical
  have hω : w.ArtinGaloisNs846 sc.ω := hF.exp_eventually_lem_18.2.2.1.2.1
  have core_arithmetic_eq_lem_3242 : (1 : ℝ) ≤ (Fintype.card w.D : ℝ) := by exact_mod_cast w.card_le_lem_8
  have core_arithmetic_exists_lem_828 : (0 : ℝ) ≤ (Fintype.card w.D : ℝ) := by linarith
  have prop_fld_2202 : (1 : ℝ) ≤ w.artinGaloisDef_1328 := core_arithmetic_eq_lem_3242.trans w.finrank_card_le_lem_22
  have hc : w.artinGaloisDef_1328 ≤ sc.T := by
    have h_step_hyp_48100 : w.artinGaloisDef_1328 ^ 10 ≤ sc.T := hF.exp_eventually_lem_18.2.2.2
    have : w.artinGaloisDef_1328 ≤ w.artinGaloisDef_1328 ^ 10 := le_self_pow₀ prop_fld_2202 (by norm_num)
    linarith
  have h_step_hyp_49662 : Fintype.card (L ≃ₐ[ℚ] L) = Fintype.card w.D := by
    rw [w.finrank_card_le_lem_2, ← Nat.card_eq_fintype_card]
    exact IsGalois.card_aut_eq_finrank ℚ L
  have h_step_hyp_39660 : sc.T + 1 ≤ Real.exp sc.T := by linarith [Real.add_one_le_exp sc.T]
  let MvpolyPolyStruct30 : ∀ k, towerBound → convexMeasureDef_696 w.D (G.M k) := fun k o => zmodDef_370 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (G.M k) (G.matrix_linear_mem_of_mvpoly_poly_lem_134 k o)
  have h_le_hyp_776 : ∀ k, k ≤ G.n → MatrixLinearNs1134 (MvpolyPolyStruct30 k) := fun k hk => G.core_arithmetic_le_lem_5482 hk
  have hε₀ : 0 ≤ ε₀ := le_trans (Finset.sum_nonneg fun P _ => sc.ω.nonneg P)
    ((MatrixLinearNs1444 (G.n - 0) 0 1).names (MvpolyPolyStruct30 0) (h_le_hyp_776 0 (Nat.zero_le _)))
  let a : Fin G.n × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0 := fun i => (C.S (G.n - i.1) i.2).convex_measure_eq_lem_2594
  let V : Fin G.n → towerBound → 𝓞 L := fun α => G.matrix_linear_mem_of_mvpoly_poly_lem_134 α
  let e : ℕ × (L ≃ₐ[ℚ] L) → Fin G.n × (L ≃ₐ[ℚ] L) :=
    fun h_step_hyp_13470 => (if h : h_step_hyp_13470.1 < G.n then ⟨h_step_hyp_13470.1, h⟩ else ⟨0, core_arithmetic_le_lem_1142⟩, h_step_hyp_13470.2)
  have he : ∀ (k : ℕ) (hk : k < G.n) (τ' : L ≃ₐ[ℚ] L), e (k, τ') = (⟨k, hk⟩, τ') := by
    intro k hk τ'
    simp only [e, dif_pos hk]
  let J : ∀ i : ℕ × (L ≃ₐ[ℚ] L), w.ArtinGaloisNs814 sc.ω (e i).2 (G.M i.1) sc.n (a (e i)) G₀ G₀ e₀ sc.τ ε₀ :=
    fun i => MatrixLinearNs1444 (G.n - ((e i).1 : ℕ)) i.1 i.2
  have ha : ∀ α, ConvexMeasureNs1910 sc.n (a α) := fun α => C.artin_galois_prop_lem_108 _ _
  have hN1 : 1 ≤ (G.n + 1) * Fintype.card w.D := Nat.one_le_iff_ne_zero.2
    (Nat.mul_ne_zero (Nat.succ_ne_zero _) w.card_lt_lem.ne')
  have h_mvpoly_poly_ne_zero_hyp_4 := hF.card_le
  have h1 : (((G.n + 1) * Fintype.card w.D : ℕ) : ℝ) * ε₀ + sc.e / 2 ≤ 1 / 10 := by
    push_cast; linarith [hF.share]
  have h3 : (((G.n + 1) * Fintype.card w.D : ℕ) : ℝ) ≤ Real.exp sc.T := by
    push_cast; linarith [h_mvpoly_poly_ne_zero_hyp_4, h_step_hyp_39660, core_arithmetic_exists_lem_828]
  have hJ2 : ∀ (k : ℕ) (hk : k < G.n) (τ' : L ≃ₐ[ℚ] L),
      (J (k, τ')).Y (MvpolyPolyStruct30 k) = (MatrixLinearNs1444 (G.n - k) k τ').Y (MvpolyPolyStruct30 k) := by
    intro k hk τ'
    show (MatrixLinearNs1444 (G.n - ((e (k, τ')).1 : ℕ)) k τ').Y (MvpolyPolyStruct30 k) = _
    rw [he k hk τ']
  have h2 : 60 * (((G.n + 1) * Fintype.card w.D : ℕ) : ℝ) * e₀ ≤ sc.e := by
    push_cast; linarith [hF.card_le_fld_24]
  have h4 : 50 * w.artinGaloisDef_1328 * (((G.n + 1) * Fintype.card w.D : ℕ) : ℝ) ^ 2 * sc.T * G₀ ≤ sc.G := by
    push_cast; linarith [hF.card_le_fld_4]
  have poly_eq_of_mvpoly_lem_166 : w.ArtinGaloisNs2986 sc a V (G.coreArithmeticDef_534 w (fun r τ' => (C.S r τ').convex_measure_eq_lem_2594) MatrixLinearNs1444) := by
    let s : Finset (ℕ × (L ≃ₐ[ℚ] L)) := Finset.range G.n ×ˢ Finset.univ
    have hmem : ∀ i ∈ s, i.1 < G.n := fun i hi => Finset.mem_range.1 (Finset.mem_product.1 hi).1
    have matrix_linear_exists_lem_288 : (core_arithmetic_prop_lem_1546 s fun i => (J i).Y (MvpolyPolyStruct30 i.1)) = G.coreArithmeticDef_534 w (fun r τ' => (C.S r τ').convex_measure_eq_lem_2594) MatrixLinearNs1444 := by
      refine convex_measure_eq_lem_5068 fun i hi => ?_
      obtain ⟨k, τ'⟩ := i
      exact hJ2 k (hmem _ hi) τ'
    have hinj : ∀ i ∈ s, ∀ j ∈ s, e i = e j → i = j := by
      rintro ⟨k, τ'⟩ hi ⟨l, τ''⟩ hj hij
      rw [he k (hmem _ hi), he l (hmem _ hj)] at hij
      simp only [Prod.mk.injEq, Fin.mk.injEq] at hij
      rw [hij.1, hij.2]
    have ha0 : ∀ α, (∀ i ∈ s, e i ≠ α) → a α = 0 := by
      rintro ⟨k, τ'⟩ hα
      refine absurd ?_ (hα ((k : ℕ), τ') (Finset.mem_product.2 ⟨Finset.mem_range.2 k.2, Finset.mem_univ _⟩))
      rw [he k k.2]
    have hcard : s.card ≤ (G.n + 1) * Fintype.card w.D := by
      rw [Finset.card_product, Finset.card_range, Finset.card_univ, h_step_hyp_49662]
      exact Nat.mul_le_mul_right _ (Nat.le_succ _)
    have hZ' : ∀ i ∈ s, MatrixLinearNs1134 (MvpolyPolyStruct30 i.1) := fun i hi => h_le_hyp_776 i.1 (hmem i hi).le
    have hV' : ∀ i ∈ s, V (e i).1 = w.artinGaloisDef_1058 1 (MvpolyPolyStruct30 i.1) := by
      rintro ⟨k, τ'⟩ hi
      rw [he k (hmem _ hi)]
      exact (G.core_arithmetic_le_lem_558 (hmem _ hi).le).symm
    have key := w.artin_galois_prop_of_card_lem_80 (sc := sc) (q := fun i => G.M i.1) s hcard hN1 e hinj a ha0 ha J
      hω hε₀ (fun i => MvpolyPolyStruct30 i.1) hZ' V hV' hF.val_fld_4774 h1 h2 hF.prop_fld_4 hF.log_le_fld_8 h3 h4
    rw [matrix_linear_exists_lem_288] at key
    exact key
  have mvpoly_poly_eq_lem_1896 : w.ArtinGaloisNs2986 sc a V
      (G.IsArtinGaloisEqPred2220 w (fun r τ' => (C.S r τ').convex_measure_eq_lem_2594) MatrixLinearNs1444 ⊞₂ G.IsArtinGaloisLtPred64 w (fun r τ' => (C.S r τ').convex_measure_eq_lem_2594) MatrixLinearNs1444) := by
    let s₂ : Finset (ℕ × (L ≃ₐ[ℚ] L)) := (Finset.range G.n \ {0}) ×ˢ Finset.univ
    have h_mem_hyp_668 : ∀ i ∈ s₂, i.1 < G.n ∧ i.1 ≠ 0 := by
      intro i hi
      have h := (Finset.mem_product.1 hi).1
      rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_singleton] at h
      exact h
    let e₁ : (L ≃ₐ[ℚ] L) → Fin G.n × (L ≃ₐ[ℚ] L) := fun τ' => (⟨0, core_arithmetic_le_lem_1142⟩, τ')
    let J₁ : ∀ τ' : L ≃ₐ[ℚ] L, w.ArtinGaloisNs814 sc.ω (e₁ τ').2 (G.M 0) sc.n (a (e₁ τ')) G₀ G₀ e₀ sc.τ ε₀ :=
      fun τ' => MatrixLinearNs1444 G.n 0 τ'
    have h_step_hyp_9746 : (core_arithmetic_prop_lem_1546 s₂ fun i => (J i).Y (MvpolyPolyStruct30 i.1)) = G.IsArtinGaloisLtPred64 w (fun r τ' => (C.S r τ').convex_measure_eq_lem_2594) MatrixLinearNs1444 := by
      refine convex_measure_eq_lem_5068 fun i hi => ?_
      obtain ⟨k, τ'⟩ := i
      exact hJ2 k (h_mem_hyp_668 _ hi).1 τ'
    have h_eq_hyp_1756 : (core_arithmetic_prop_lem_1546 Finset.univ fun τ' => (J₁ τ').Y (MvpolyPolyStruct30 0)) = G.IsArtinGaloisEqPred2220 w (fun r τ' => (C.S r τ').convex_measure_eq_lem_2594) MatrixLinearNs1444 :=
      rfl
    have he₁ : ∀ i ∈ (Finset.univ : Finset (L ≃ₐ[ℚ] L)), ∀ j ∈ (Finset.univ : Finset (L ≃ₐ[ℚ] L)),
        e₁ i = e₁ j → i = j := by
      intro i _ j _ hij
      simp only [e₁, Prod.mk.injEq] at hij
      exact hij.2
    have he₂ : ∀ i ∈ s₂, ∀ j ∈ s₂, e i = e j → i = j := by
      rintro ⟨k, τ'⟩ hi ⟨l, τ''⟩ hj hij
      rw [he k (h_mem_hyp_668 _ hi).1, he l (h_mem_hyp_668 _ hj).1] at hij
      simp only [Prod.mk.injEq, Fin.mk.injEq] at hij
      rw [hij.1, hij.2]
    have h_mem_hyp_3316 : ∀ i ∈ (Finset.univ : Finset (L ≃ₐ[ℚ] L)), ∀ j ∈ s₂, e₁ i ≠ e j := by
      rintro τ' _ ⟨k, τ''⟩ hj hij
      rw [he k (h_mem_hyp_668 _ hj).1] at hij
      simp only [e₁, Prod.mk.injEq, Fin.mk.injEq] at hij
      exact (h_mem_hyp_668 _ hj).2 hij.1.symm
    have ha0 : ∀ α, (∀ i ∈ (Finset.univ : Finset (L ≃ₐ[ℚ] L)), e₁ i ≠ α) → (∀ j ∈ s₂, e j ≠ α) → a α = 0 := by
      rintro ⟨k, τ'⟩ h₁ h₂
      by_cases hk : (k : ℕ) = 0
      · refine absurd ?_ (h₁ τ' (Finset.mem_univ _))
        simp only [e₁, Prod.mk.injEq, and_true]
        exact Fin.ext hk.symm
      · refine absurd ?_ (h₂ ((k : ℕ), τ') (Finset.mem_product.2 ⟨?_, Finset.mem_univ _⟩))
        · rw [he k k.2]
        · rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_singleton]
          exact ⟨k.2, hk⟩
    have hcard : (Finset.univ : Finset (L ≃ₐ[ℚ] L)).card + s₂.card ≤ (G.n + 1) * Fintype.card w.D := by
      have det_eq_lem_132 : s₂.card ≤ G.n * Fintype.card w.D := by
        rw [Finset.card_product, Finset.card_univ, h_step_hyp_49662]
        refine Nat.mul_le_mul_right _ ?_
        exact (Finset.card_le_card Finset.sdiff_subset).trans (Finset.card_range _).le
      rw [Finset.card_univ, h_step_hyp_49662]
      nlinarith
    have hV₁ : ∀ i ∈ (Finset.univ : Finset (L ≃ₐ[ℚ] L)), V (e₁ i).1 = w.artinGaloisDef_1058 1 (MvpolyPolyStruct30 0) :=
      fun _ _ => (G.core_arithmetic_le_lem_558 (Nat.zero_le _)).symm
    have hV₂ : ∀ i ∈ s₂, V (e i).1 = w.artinGaloisDef_1058 1 (MvpolyPolyStruct30 i.1) := by
      rintro ⟨k, τ'⟩ hi
      rw [he k (h_mem_hyp_668 _ hi).1]
      exact (G.core_arithmetic_le_lem_558 (h_mem_hyp_668 _ hi).1.le).symm
    have h2' : 3600 * (((G.n + 1) * Fintype.card w.D : ℕ) : ℝ) * e₀ ≤ sc.e := by
      push_cast; linarith [hF.card_le_fld_16]
    have h_eq_hyp_1048 : (50 * w.artinGaloisDef_1328 * ((((G.n + 1) * Fintype.card w.D : ℕ) : ℝ) + 2) ^ 2 * sc.T) ^ 2 * G₀ ≤ sc.G := by
      push_cast; linarith [hF.card_le_fld_6]
    have key := AnalyticZeroFree.Field.Quantitative.ArtinGaloisNs1934.artin_galois_prop_of_card_lem_78 w (sc := sc) (q₁ := fun _ => G.M 0)
      (q₂ := fun i => G.M i.1) Finset.univ s₂ hcard hN1 e₁ e he₁ he₂ h_mem_hyp_3316 a ha0 ha J₁ J hω hε₀
      (fun _ => MvpolyPolyStruct30 0) (fun _ _ => h_le_hyp_776 0 (Nat.zero_le _)) (fun i => MvpolyPolyStruct30 i.1)
      (fun i hi => h_le_hyp_776 i.1 (h_mem_hyp_668 i hi).1.le) V hV₁ hV₂ hF.val_fld_4774 h1 h2' hF.prop_fld_4 hF.log_le_fld_8 h3 h_eq_hyp_1048
    rw [h_eq_hyp_1756, h_step_hyp_9746] at key
    exact key
  refine AnalyticZeroFree.Field.Quantitative.CombinatoricsGraphNs232.ArtinGaloisNs2986.integral_le_lem w poly_eq_of_mvpoly_lem_166 mvpoly_poly_eq_lem_1896 hω hc (fun α => ?_)
    (AnalyticZeroFree.Field.CoreArithmeticNs3528.ArtinGaloisNs2808.zmod_eq_lem_200 w G hF core_arithmetic_le_lem_1142)
  have h0 : card_abs_prod_le_lem (fun o => V α o ≠ V α o) = 0 := by
    exact PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs72.abs_eq_zero_lem_78 fun o h => h rfl
  rw [h0]
  linarith [sc.core_arithmetic_lt_lem_244]

end AnalyticZeroFree.Field.CoreArithmeticNs3528
