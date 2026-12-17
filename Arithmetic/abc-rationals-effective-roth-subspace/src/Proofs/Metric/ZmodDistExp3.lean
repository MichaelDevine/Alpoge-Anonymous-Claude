import Proofs.Metric.ZmodDistCard
import Proofs.Measure.MeasureZmodPrime53
import Proofs.Finset.FinsetCardSum55

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_4781.AuxNs6801

open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020

def nnrealDef_163 : Prop :=
  ∀ {A : aux_sym_279} {d : AuxNs273 A} {n : ℕ} (S : AuxNs2854 d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → auxDef_3536) (a : σ × Fin n → ℝ≥0) (y : A.M.F) (e p m : ℝ),
    AuxNs4748 S Z a y e p m → AuxNs4748 S Z a y.aux_sym_2728 e p m

theorem aux_lem_25637 : nnrealDef_163 := by
  intro A d n S σ _ _ Z a y e p m h
  obtain ⟨B, hB, hq⟩ := aux_lem_33062 S Z _ y e p m h
  refine ⟨B, hB, fun P hP h_step_55255 E hE => ?_⟩
  have hc : (S.aux_sym_5969 P E a).aux_sym_2728 = S.aux_sym_5969 P E a := by
    simp [aux_sym_6440.aux_sym_2728, (S.fld_76 P hP).mean E a hE.1]
  simpa only [hc] using hq P hP h_step_55255 E hE

def nnrealDef_207 : Prop :=
  ∀ {A : aux_sym_279} {d : AuxNs273 A} {n : ℕ} (S : AuxNs2854 d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      {τ : Type} [Fintype τ] [DecidableEq τ] (i : τ ↪ σ) (Z : σ → auxDef_3536) (a : σ × Fin n → ℝ≥0)
      (y : A.M.F) (e p m : ℝ),
    AuxNs4748 S (Z ∘ i) (fun x => a (i x.1, x.2)) y e p m →
        (∀ x, x.1 ∉ Set.range i → a x = 0) → AuxNs4748 S Z a y e p m

theorem aux_lem_7008 : nnrealDef_207 := by
  intro A d n S σ _ _ τ _ _ i Z a y e p m ⟨B, hB, hq⟩ ha
  refine ⟨B, hB, fun P hP h_step_55255 E hE => ?_⟩
  dsimp only
  rw [(S.fld_76 P hP).sub E i a hE.1 ha]
  exact hq P hP h_step_55255 (E ∘ i) (aux_lem_13092 _ Z E p hE i)

def nnrealDef_199 : Prop :=
  ∀ {A : aux_sym_279} {d : AuxNs273 A} {n : ℕ} (S : AuxNs2854 d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → auxDef_3536) (a : σ × Fin n → ℝ≥0) (y : A.M.F) (e p m : ℝ) (ξ : ℝ≥0),
    AuxNs4748 S Z a y e p m → AuxNs4748 S Z (ξ • a) (ξ • y) (ξ * e) p m

theorem aux_lem_28586 : nnrealDef_199 := by
  intro A d n S σ _ _ Z a y e p m ξ ⟨B, hB, hq⟩
  refine ⟨B, hB, fun P hP h_step_55255 E hE => ?_⟩
  dsimp only
  rw [aux_sym_279.eq_of_nnreal_lem_449, (S.fld_76 P hP).smul E ξ a hE.1, aux_sym_10020.dist_eq_of_nnreal_lem]
  exact mul_le_mul_of_nonneg_left (hq P hP h_step_55255 E hE) ξ.coe_nonneg

def nnrealSumDef_4 : Prop :=
  ∀ {A : aux_sym_279} {d : AuxNs273 A} {n : ℕ} (S : AuxNs2854 d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → auxDef_3536) (a : σ × Fin n → ℝ≥0) (y : A.M.F) (e p m : ℝ),
    AuxNs4748 S Z a y e p m →
        AuxNs1308 S Z (fun P E => S.fld_1627 P E a) y (e + S.aux_sym_2535 * ∑ x, (a x : ℝ)) p m

theorem aux_lem_31293 : nnrealSumDef_4 := by
  intro A d n S σ _ _ Z a y e p m ⟨B, hB, hq⟩
  refine ⟨B, hB, fun P hP h_step_55255 E hE => ?_⟩
  calc dist (A.auxDef_6224 P y) (S.fld_1627 P E a)
      ≤ dist (A.auxDef_6224 P y) (S.aux_sym_5969 P E a) + dist (S.aux_sym_5969 P E a) (S.fld_1627 P E a) := dist_triangle
          _ _ _
    _ ≤ e + S.aux_sym_2535 * ∑ x, (a x : ℝ) := add_le_add (hq P hP h_step_55255 E hE)
        ((dist_comm _ _).le.trans (S.fld_2160 P hP E a hE.1))

def expNnrealDef_2 : Prop :=
  ∀ {A : aux_sym_279} {d : AuxNs273 A} {n : ℕ} (S : AuxNs2854 d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → auxDef_3536) (a : σ × Fin n → ℝ≥0) (y : A.M.F) (e p m : ℝ) (α γ : σ) (β χ : ℤ) (T :
          ℝ),
    α ≠ γ → β ≠ 0 → |(β : ℝ)| ≤ Real.exp T →
        (∀ l, aux_sym_5807 (fun j => a (α, j)) l ≤ aux_sym_5807 (fun j => a (γ, j)) l) →
    (AuxNs4748 S Z a y e p m → AuxNs4748 S (auxDef_9074 Z α γ β χ) a y e p (m + 2 *
        T)) ∧
      (AuxNs4748 S (auxDef_9074 Z α γ β χ) a y e p m → AuxNs4748 S Z a y e p (m + 2 *
          T))

theorem aux_lem_30380 : expNnrealDef_2 := by
  intro A d n S σ _ _ Z a y e p m α γ β χ T aux_sym_8036 hβ hT h_step_21305
  have hunit := aux_lem_5664 S β T hβ (by simpa [Int.cast_abs] using hT)
  refine ⟨fun h => aux_lem_28398 S _ _ _ _ (aux_lem_5786 S _ _ _ _ h hunit) le_rfl ?_,
    fun h => aux_lem_28398 S _ _ _ _ (aux_lem_5786 S _ _ _ _ h hunit) le_rfl ?_⟩
  · rintro P hP ⟨h, -, hu⟩ E' h_step_42058
    obtain ⟨E, hE, rfl⟩ := aux_lem_31649 _ Z E' p α γ β χ aux_sym_8036 hu h_step_42058
    dsimp only
    rw [(S.fld_76 P hP).aux_sym_4519 E a α γ _ _ aux_sym_8036 hu hE.1 h_step_21305]
    exact h E hE
  · rintro P hP ⟨h, -, hu⟩ E hE
    dsimp only
    rw [← (S.fld_76 P hP).aux_sym_4519 E a α γ _ _ aux_sym_8036 hu hE.1 h_step_21305]
    exact h _ (aux_lem_21758 _ Z E p α γ β χ hE aux_sym_8036 hu)

def expNnrealProdDef_2 : Prop :=
  ∀ {A : aux_sym_279} {d : AuxNs273 A} {n : ℕ} (S : AuxNs2854 d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → auxDef_3536) (a : σ × Fin n → ℝ≥0) (y : A.M.F) (e p m : ℝ) (β : σ → ℤ) (T : ℝ),
    AuxNs4748 S Z a y e p m → ∏ α, β α ≠ 0 → |((∏ α, β α : ℤ) : ℝ)| ≤ Real.exp T →
    AuxNs4748 S (fun α ω => β α * Z α ω) a y e p (m + 2 * T)

theorem aux_lem_7737 : expNnrealProdDef_2 := by
  intro A d n S σ _ _ Z a y e p m β T h hβ hT
  have hunit := aux_lem_5664 S (∏ α, β α) T hβ (by simpa [Int.cast_abs] using hT)
  refine aux_lem_28398 S _ _ _ _ (aux_lem_5786 S _ _ _ _ h hunit) le_rfl ?_
  rintro P hP ⟨h, -, hu⟩ E' h_step_42058
  have hu' (α : σ) : IsUnit ((β α : ℤ) : ZMod ((P : ℕ) ^ n)) :=
    isUnit_of_dvd_unit (map_dvd (Int.castRingHom _) (Finset.dvd_prod_of_mem β
      (Finset.mem_univ α))) hu
  let u (α : σ) : (ZMod ((P : ℕ) ^ n))ˣ := (hu' α).unit
  let Φ : (σ → ZMod ((P : ℕ) ^ n)) →+ (σ → ZMod ((P : ℕ) ^ n)) :=
    { toFun := fun v α => ((u α)⁻¹ : (ZMod ((P : ℕ) ^ n))ˣ) * v α
      map_zero' := funext fun _ => mul_zero _
      map_add' := fun v w => by funext α; simp [mul_add] }
  have hE := aux_lem_6226 _ (fun α ω => β α * Z α ω) E' p Z Φ h_step_42058
    (fun w => ⟨fun α => u α * w α, funext fun α => (u α).inv_mul_cancel_left (w α)⟩)
    (fun ω => funext fun α => by
      simp only [Φ, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Int.cast_mul]
      rw [← (hu' α).unit_spec]
      exact (u α).inv_mul_cancel_left _)
  have h_step_12015 : (fun α ω => (u α : ZMod ((P : ℕ) ^ n)) * Φ (fun α' => E' α' ω) α) = E' :=
    funext fun α => funext fun ω => (u α).mul_inv_cancel_left (E' α ω)
  dsimp only
  rw [← h_step_12015, S.fld_2802 P hP _ a u hE.1]
  exact h _ hE

end aux_sym_4781.AuxNs6801
