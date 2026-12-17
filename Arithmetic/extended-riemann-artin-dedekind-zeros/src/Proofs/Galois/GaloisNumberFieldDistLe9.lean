module

public import Proofs.Galois.GaloisNumberFieldDist10
public import Proofs.Integration.IntegralGaloisNumberFieldEq2
public import Proofs.Measure.MeasureIntegralGalois5
public import Proofs.Measure.MeasureIntegrableGalois2
public import Proofs.Galois.GaloisNumberFieldDist15

@[expose] public section

noncomputable section

namespace aux_sym_10207.AuxNs1824

open aux_sym_4249 aux_sym_4249.aux_sym_10020 aux_sym_4249.aux_sym_1256 aux_sym_9833.Field aux_sym_10207.AuxNs1824.aux_sym_223
open scoped NNReal NumberField

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : AuxStruct6 L} {p : aux_sym_360 L} {ι : Type}
  {ℓ : ι → h.W.M.F × h.W.M.F} {A : ℝ≥0} {ρ o : ℝ}

namespace AuxStruct10

theorem aux_sym_314 (U : AuxStruct10 h p ℓ A ρ o) (hρ : 1 ≤ ρ) {γ : ℝ}
    (hγ : 2 * ρ * ((ρ + U.θ + U.r) ^ 2 / (2 * U.t) + 4 * U.ε +
      5 * U.r * √(U.r' + 1) * (U.e + 2 * U.κ) ^ (1 / 4 : ℝ) + U.κ +
      (U.r + 2 * (ρ + U.θ)) * √(2 * (U.e + U.κ)) + 10 * U.θ * (ρ + U.θ + 1)) ≤ γ) :
    ∀ y u : h.W.M.F, (y, u) ∈ aux_decl_482 h.toExt ℓ o → ∀ z w : h.W.M.F, aux_sym_270 h.toExt ρ z →
      aux_sym_270 h.toExt ρ w → AuxNs2807 h.toExt {y} {z, w} → ∀ o' : ℝ, 0 ≤ o' → aux_sym_7723 h.toExt ρ o' w →
        aux_sym_6129 (U.s.auxDef_274.aux_sym_27 (y ⊞₂ z)) (U.s.auxDef_274.aux_sym_27 w) ≤ aux_sym_6129 (U.s.auxDef_274.aux_sym_27 z) (U.s.auxDef_274.aux_sym_27 w) + γ + 3 * ρ * o' := by
  intro y u h_step_241 z w hz hw hap o' ho' h_step_47391
  have h_step_5789 := h_step_241
  obtain ⟨h_step_2737, -, i, g, h_step_39269, -⟩ := h_step_5789
  have hy0 : y.aux_sym_181 = 0 := h_step_2737
  have hyg : dist y (g • (ℓ i).1) ≤ o := h_step_39269
  have hθ : 0 < U.θ := U.fld_2680
  have hmM : aux_sym_127 (h.W.M.Sub Unit) = 1 := U.s.auxDef_274.aux_sym_195.aux_sym_1852
  have hΛ : U.s.aux_sym_283 ∈ (AuxNs281.auxDef_6411 (h.aux_sym_7739 p)).aux_sym_427 (finsetDef_49 h.toExt U.r') U.s.aux_sym_283 2 := by
    simp [AuxNs6320.aux_sym_427]
  have he : 0 ≤ U.e := by
    have := U.aux_sym_940.aux_sym_2026 _ hΛ _ (U.mem i).1
    simpa only [AuxNs6320.aux_sym_5421, sub_self] using this
  have hε : 0 ≤ U.ε := (abs_nonneg _).trans (U.aux_sym_940.fld_1146 _ hΛ _ (U.mem i).2.2.2)
  have hr : 0 ≤ U.r := (aux_sym_6881 _).trans (U.aux_sym_5172.1 _ (U.mem i).1).2
  have hκ := U.fld_2906
  have ht : (0 : ℝ) < U.t := by exact_mod_cast U.aux_sym_2130
  have hpos : 0 < ρ + U.θ := by linarith
  have aux_sym_8036 : ρ + U.θ ≠ 0 := hpos.ne'
  set B : ℝ := (ρ + U.θ + U.r) ^ 2 / (2 * U.t) + 4 * U.ε +
      5 * U.r * √(U.r' + 1) * (U.e + 2 * U.κ) ^ (1 / 4 : ℝ) + U.κ +
      (U.r + 2 * (ρ + U.θ)) * √(2 * (U.e + U.κ)) with hB
  have hB0 : 0 ≤ B := by
    have t1 : 0 ≤ (ρ + U.θ + U.r) ^ 2 / (2 * U.t) := by positivity
    have aux_sym_9222 : 0 ≤ 5 * U.r * √(U.r' + 1) * (U.e + 2 * U.κ) ^ (1 / 4 : ℝ) :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hr) (Real.sqrt_nonneg _))
        (Real.rpow_nonneg (by linarith) _)
    have aux_sym_9739 : 0 ≤ (U.r + 2 * (ρ + U.θ)) * √(2 * (U.e + U.κ)) :=
      mul_nonneg (by linarith) (Real.sqrt_nonneg _)
    rw [hB]; linarith
  have h_step_256 : 0 ≤ 9 * U.θ * (ρ + U.θ + 1) := mul_nonneg (mul_nonneg (by norm_num) hθ.le) (by linarith)
  set c : ℝ := B + 9 * U.θ * (ρ + U.θ + 1) with hc
  have hc0 : 0 ≤ c := by rw [hc]; linarith
  try rw [← hB] at hγ
  clear_value c B
  have hny : aux_sym_2804 y ≤ ρ + U.θ := by
    have h1 : aux_sym_2804 y ≤ dist y (g • (ℓ i).1) + aux_sym_2804 (g • (ℓ i).1) := by unfold aux_sym_2804; exact dist_triangle _ _ _
    have h2 : aux_sym_2804 (g • (ℓ i).1) = aux_sym_2804 (ℓ i).1 := aux_sym_10207.AuxNs2966.GaloisNumberFieldNs12.aux_lem_32242 (h := h.toExt) g _
    have h3 : aux_sym_2804 (ℓ i).1 ≤ dist (ℓ i).1 (U.aux_sym_3989 i).1 + aux_sym_2804 (U.aux_sym_3989 i).1 := by
      unfold aux_sym_2804; exact dist_triangle _ _ _
    have h4 := (U.aux_sym_3679 i).1
    have h5 := (U.norm_le i).1
    rw [dist_comm] at h4
    linarith
  set t : ℝ≥0 := ⟨ρ / (ρ + U.θ), div_nonneg (by linarith) hpos.le⟩ with h_step_40009
  set s : ℝ≥0 := ⟨U.θ / (ρ + U.θ), div_nonneg hθ.le hpos.le⟩ with h_step_2211
  have aux_sym_1270 : t + s = 1 := by
    apply NNReal.eq
    show ρ / (ρ + U.θ) + U.θ / (ρ + U.θ) = (1 : ℝ)
    rw [← add_div, div_self aux_sym_8036]
  set y' : h.W.M.F := t • y with hy'
  have h_step_17688 : y' ⊞₂ s • y = y := by rw [hy', aux_sym_2792, aux_sym_1270, one_smul]
  have hdy : dist y y' ≤ U.θ := by
    have e := dist_eq_lem_127 y' (s • y)
    rw [h_step_17688, aux_eq_lem_14871] at e
    rw [dist_comm, e]
    show U.θ / (ρ + U.θ) * aux_sym_2804 y ≤ U.θ
    calc U.θ / (ρ + U.θ) * aux_sym_2804 y ≤ U.θ / (ρ + U.θ) * (ρ + U.θ) :=
          mul_le_mul_of_nonneg_left hny (div_nonneg hθ.le hpos.le)
      _ = U.θ := by field_simp
  have h_step_9298 : aux_sym_2804 y' ≤ ρ := by
    rw [hy', aux_eq_lem_14871]
    show ρ / (ρ + U.θ) * aux_sym_2804 y ≤ ρ
    calc ρ / (ρ + U.θ) * aux_sym_2804 y ≤ ρ / (ρ + U.θ) * (ρ + U.θ) :=
          mul_le_mul_of_nonneg_left hny (div_nonneg (by linarith) hpos.le)
      _ = ρ := by field_simp
  set A' : ℝ≥0 := ρ.toNNReal with hA'
  have hA : (A' : ℝ) = ρ := Real.coe_toNNReal _ (by linarith)
  set aux_sym_9191 : h.W.M.F := w.aux_decl_133 A' with h_step_503
  have hwb : aux_sym_6440.AuxNs381 aux_sym_9191 ρ := by have := aux_sym_6440.of_nnreal_lem_371 w A'; rwa [hA] at this
  obtain ⟨z', h_step_21565, h_step_50059⟩ := h_step_47391
  have h_step_54001 : dist w aux_sym_9191 ≤ o' := (dist_le_of_nnreal_lem_63 A' w z' (by rwa [hA])).trans h_step_50059
  have h_step_17048 : aux_sym_2804 aux_sym_9191 ≤ ρ := hwb.aux_sym_9458 (by linarith) hmM.le
  have h_step_47938 : (y ⊞₂ z).aux_sym_181 = z.aux_sym_181 := by rw [aux_sym_6440.aux_eq_lem_2289, hy0, hz.1, zero_add]
  have h_step_43161 := AuxNs5048.aux_sym_8705 U.s.auxDef_274 (x := y ⊞₂ z) (z := z) (w := aux_sym_9191) (by linarith) hwb h_step_47938 hc0
    (fun a => by
      have e : aux_sym_9191.step a = if a ≤ -(A' : ℝ) then ⊤ else if a ≤ (A' : ℝ) then w.step a else ⊥ := rfl
      rw [e]
      split_ifs
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (AuxNs5048.aux_sym_302 U hρ (le_of_eq (by rw [hc, hB])) y u h_step_241 z w hz hap a))
      · exact Or.inr (Or.inl rfl))
  have h_step_42512 : ∀ x, aux_sym_2804 (U.s.auxDef_274.aux_sym_27 x) = aux_sym_2804 x := fun x => (U.s.auxDef_274.res.aux_eq_lem_3563 x).2
  have h_step_8326 : ∀ x x', dist (U.s.auxDef_274.aux_sym_27 x) (U.s.auxDef_274.aux_sym_27 x') ≤ dist x x' :=
    fun x x' => U.s.auxDef_274.res.dist_le_lem_162 x x'
  have aux_sym_1538 : dist (U.s.auxDef_274.aux_sym_27 (y ⊞₂ z)) (U.s.auxDef_274.aux_sym_27 (y' ⊞₂ z)) ≤ U.θ := by
    refine (h_step_8326 _ _).trans ((dist_lem_19 _ _ _ _).trans ?_)
    rw [dist_self, add_zero]; exact hdy
  have h_step_9116 : dist (U.s.auxDef_274.aux_sym_27 w) (U.s.auxDef_274.aux_sym_27 aux_sym_9191) ≤ o' := (h_step_8326 _ _).trans h_step_54001
  have h_step_25579 : aux_sym_2804 (y' ⊞₂ z) ≤ 2 * ρ := by
    have hb : aux_sym_2804 (y' ⊞₂ z) ≤ aux_sym_2804 y' + aux_sym_2804 z := by
      have := dist_lem_19 y' z 0 0
      rwa [aux_sym_4274] at this
    linarith [hz.2]
  have l1 := aux_sym_9833.dist_le_lem_5 (U.s.auxDef_274.aux_sym_27 (y ⊞₂ z)) (U.s.auxDef_274.aux_sym_27 (y' ⊞₂ z)) (U.s.auxDef_274.aux_sym_27 w)
  have aux_sym_1247 := aux_sym_9833.dist_le_lem_5 (U.s.auxDef_274.aux_sym_27 w) (U.s.auxDef_274.aux_sym_27 aux_sym_9191) (U.s.auxDef_274.aux_sym_27 (y' ⊞₂ z))
  have aux_sym_2187 := aux_sym_9833.dist_le_lem_5 (U.s.auxDef_274.aux_sym_27 (y' ⊞₂ z)) (U.s.auxDef_274.aux_sym_27 (y ⊞₂ z)) (U.s.auxDef_274.aux_sym_27 aux_sym_9191)
  have aux_sym_10256 := aux_sym_9833.dist_le_lem_5 (U.s.auxDef_274.aux_sym_27 aux_sym_9191) (U.s.auxDef_274.aux_sym_27 w) (U.s.auxDef_274.aux_sym_27 z)
  rw [h_step_42512] at l1 aux_sym_1247 aux_sym_2187 aux_sym_10256
  rw [aux_sym_876 (U.s.auxDef_274.aux_sym_27 w) (U.s.auxDef_274.aux_sym_27 (y' ⊞₂ z)),
    aux_sym_876 (U.s.auxDef_274.aux_sym_27 aux_sym_9191) (U.s.auxDef_274.aux_sym_27 (y' ⊞₂ z))] at aux_sym_1247
  rw [aux_sym_876 (U.s.auxDef_274.aux_sym_27 aux_sym_9191) (U.s.auxDef_274.aux_sym_27 z), aux_sym_876 (U.s.auxDef_274.aux_sym_27 w) (U.s.auxDef_274.aux_sym_27 z)] at aux_sym_10256
  have p1 : dist (U.s.auxDef_274.aux_sym_27 (y ⊞₂ z)) (U.s.auxDef_274.aux_sym_27 (y' ⊞₂ z)) * aux_sym_2804 w ≤ U.θ * ρ :=
    mul_le_mul aux_sym_1538 hw.2 (aux_sym_6881 _) hθ.le
  have p2 : dist (U.s.auxDef_274.aux_sym_27 w) (U.s.auxDef_274.aux_sym_27 aux_sym_9191) * aux_sym_2804 (y' ⊞₂ z) ≤ o' * (2 * ρ) :=
    mul_le_mul h_step_9116 h_step_25579 (aux_sym_6881 _) ho'
  have aux_sym_838 : dist (U.s.auxDef_274.aux_sym_27 (y' ⊞₂ z)) (U.s.auxDef_274.aux_sym_27 (y ⊞₂ z)) * aux_sym_2804 aux_sym_9191 ≤ U.θ * ρ := by
    rw [dist_comm]; exact mul_le_mul aux_sym_1538 h_step_17048 (aux_sym_6881 _) hθ.le
  have aux_sym_7726 : dist (U.s.auxDef_274.aux_sym_27 aux_sym_9191) (U.s.auxDef_274.aux_sym_27 w) * aux_sym_2804 z ≤ o' * ρ := by
    rw [dist_comm]; exact mul_le_mul h_step_9116 hz.2 (aux_sym_6881 _) ho'
  have h_step_170 : U.θ * ρ ≤ ρ * U.θ * (ρ + U.θ + 1) := by nlinarith
  have hγ' : 2 * ρ * c + 2 * (U.θ * ρ) ≤ γ := by
    have : 2 * ρ * c = 2 * ρ * (B + 10 * U.θ * (ρ + U.θ + 1)) - 2 * (ρ * U.θ * (ρ + U.θ + 1)) := by
      rw [hc]; ring
    linarith only [this, hγ, h_step_170]
  linarith only [l1, aux_sym_1247, aux_sym_2187, aux_sym_10256, p1, p2, aux_sym_838, aux_sym_7726, h_step_43161, hγ']

end AuxStruct10

end aux_sym_10207.AuxNs1824
