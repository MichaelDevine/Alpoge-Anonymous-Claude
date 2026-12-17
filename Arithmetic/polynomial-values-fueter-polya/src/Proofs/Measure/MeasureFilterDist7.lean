module

public import Proofs.Measure.MeasureFilterDistLe6
public import Proofs.Measure.MeasureFilterDistEq5

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs4126
open aux_sym_10020

variable {K : Type} [Field K] [Infinite K]

section Sums
variable {M : aux_sym_3844.{0} K} {hM : M.aux_sym_127 = 1} {L : AuxNs2646 M hM} {u : ℕ → aux_sym_6440 L.S} {R D : ℝ}

theorem aux_lem_21286 {S : Type*} [aux_sym_7861 S] : aux_sym_740 (0 : aux_sym_6440 S) 0 :=
  ⟨aux_sym_6440.aux_eq_lem_12571 neg_zero.le, fun _ ha => aux_sym_6440.aux_eq_lem_3421 ha⟩

theorem aux_eq_zero_lem_1138 (L : AuxNs2646 M hM) (s : K) : L.aux_sym_7362 s 0 = 0 := by simpa using L.eq_of_nnreal_lem_328 s 0 0

theorem aux_eq_zero_lem_1213 (L : AuxNs2646 M hM) : L.integralEnnrealNnrealDef 0 = 0 := by simpa using L.eq_of_nnreal_lem_61 0 0

theorem aux_le_lem_1126 (hR : 0 ≤ R) (hu : ∀ l, aux_sym_740 (u l) R ∧ L.integralEnnrealNnrealDef (u l) ≠ ∞ ∧ (L.integralEnnrealNnrealDef (u l)).toReal ≤ D) (k : ℕ) :
    aux_sym_740 (aux_sym_5842 u k) (k * R) ∧ L.integralEnnrealNnrealDef (aux_sym_5842 u k) ≠ ∞ ∧ (L.integralEnnrealNnrealDef (aux_sym_5842 u k)).toReal ≤ k * D := by
  induction k with
  | zero => simpa [aux_sym_5842, aux_eq_zero_lem_1213] using aux_lem_21286
  | succ k ih =>
    have h_step_53081 : 0 ≤ k * R := by positivity
    have dg := aux_le_lem_10511 (R := k * R + R) (ih.1.mono (by linarith)) ((hu k).1.mono (by linarith)) ih.2.1
      (hu k).2.1
    rw [aux_sym_5842, Nat.cast_succ, add_one_mul, add_one_mul]
    exact ⟨ih.1.box (hu k).1, dg.1, dg.2.trans (add_le_add ih.2.2 (hu k).2.2)⟩

variable {ι : Type} [Fintype ι] [Nonempty ι] {ν : ι → K} {π ε : ℝ}

theorem dist_le_lem_19 (hν : AuxNs96 ν π) (hπ : 0 ≤ π) (hR : 0 ≤ R)
    (hu : ∀ l, aux_sym_740 (u l) R ∧ L.integralEnnrealNnrealDef (u l) ≠ ∞ ∧ (L.integralEnnrealNnrealDef (u l)).toReal ≤ D) {N : ℕ} (hε₀ : 0 ≤ ε)
    (hε : 4 * π * N ^ 2 * R * D ≤ ε ^ 2) {k : ℕ} (hk : k ≤ N) :
    auxDef_5545 (fun i => dist (L.aux_sym_7362 (ν i) (aux_sym_5842 u k)) (aux_sym_5842 (fun l => L.aux_sym_7362 (ν i) (u l)) k)) ≤ k * ε := by
  induction k with
  | zero => simp [aux_sym_5842, aux_eq_zero_lem_1138, auxDef_5545]
  | succ k ih =>
    have h_step_47642 : (k : ℝ) + 1 ≤ N := by exact_mod_cast hk
    have hD : 0 ≤ D := ENNReal.toReal_nonneg.trans (hu 0).2.2
    obtain ⟨range, fin, dg⟩ := aux_le_lem_1126 hR hu k
    have step := dist_le_lem_308 (R := N * R) (ε := ε) hν (by positivity) (range.mono (by gcongr; linarith))
      ((hu k).1.mono (le_mul_of_one_le_left hR (by linarith [k.cast_nonneg (α := ℝ)]))) fin (hu k).2.1 hε₀ <| by
        have : (L.integralEnnrealNnrealDef (aux_sym_5842 u k)).toReal + (L.integralEnnrealNnrealDef (u k)).toReal ≤ N * D := by nlinarith [(hu k).2.2]
        calc _ ≤ 2 * (π * (2 * (N * R) * (N * D))) := by gcongr
          _ = 4 * π * N ^ 2 * R * D := by ring
          _ ≤ ε ^ 2 := hε
    refine ((aux_le_lem_7732 (fun _ => dist_nonneg) fun i => ?_).trans (aux_le_lem_3154 _ _)).trans
      ((add_le_add step (ih (by omega))).trans_eq (by push_cast; ring))
    refine (dist_triangle _ (L.aux_sym_7362 (ν i) (aux_sym_5842 u k) ⊞₂ L.aux_sym_7362 (ν i) (u k)) _).trans (add_le_add le_rfl ?_)
    simpa [aux_sym_5842] using dist_lem_19 (L.aux_sym_7362 (ν i) (aux_sym_5842 u k)) (L.aux_sym_7362 (ν i) (u k))
      (aux_sym_5842 (fun l => L.aux_sym_7362 (ν i) (u l)) k) (L.aux_sym_7362 (ν i) (u k))

theorem dist_le_lem_352 (hν : AuxNs96 ν π) (hπ : 0 ≤ π) (hR : 0 ≤ R)
    (hu : ∀ l, aux_sym_740 (u l) R ∧ L.integralEnnrealNnrealDef (u l) ≠ ∞ ∧ (L.integralEnnrealNnrealDef (u l)).toReal ≤ D) {N : ℕ} (hN : 0 < N) (hε₀ : 0 ≤ ε)
    (hε : 4 * π * N ^ 2 * R * D ≤ ε ^ 2) : L.integralEnnrealNnrealDef (aux_sym_1581 u N) ≠ ∞ ∧ (L.integralEnnrealNnrealDef (aux_sym_1581 u N)).toReal ≤ D ∧
    auxDef_5545 (fun i => dist (L.aux_sym_7362 (ν i) (aux_sym_1581 u N)) (aux_sym_1581 (fun l => L.aux_sym_7362 (ν i) (u l)) N)) ≤ ε := by
  obtain ⟨-, fin, dg⟩ := aux_le_lem_1126 hR hu N
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  simp only [aux_sym_1581, L.eq_of_nnreal_lem_61, L.eq_of_nnreal_lem_328, aux_sym_10020.dist_eq_of_nnreal_lem, ENNReal.toReal_mul, ENNReal.coe_toReal, NNReal.coe_inv,
    NNReal.coe_natCast]
  refine ⟨ENNReal.mul_ne_top ENNReal.coe_ne_top fin, (inv_mul_le_iff₀ hN').2 dg, ?_⟩
  rw [aux_eq_lem_12743 (by positivity), inv_mul_le_iff₀ hN']
  exact dist_le_lem_19 hν hπ hR hu hε₀ hε le_rfl
end Sums

variable {W : AuxStruct53 K}

theorem aux_lem_23046 (L : AuxNs2646 W.M W.mass) (g : auxDef_4947) : ∃ Ψ : aux_sym_6440 L.S → aux_sym_6440 L.S,
    (∀ ζ s, L.aux_sym_7362 s (Ψ ζ) = g • L.aux_sym_7362 s ζ) ∧ (∀ ζ, L.integralEnnrealNnrealDef (Ψ ζ) ≤ L.integralEnnrealNnrealDef ζ) ∧ (∀ ζ R, aux_sym_740 ζ R → aux_sym_740 (Ψ ζ) R) ∧
    ∀ {ι : Type} [Fintype ι] [Nonempty ι] (ν : ι → K) (ϑ : ℝ) (z : ι → W.M.F) (ζ ζ' : aux_sym_6440 L.S), 0 ≤ ϑ →
      L.AuxNs83 ν ϑ z ζ → L.AuxNs83 ν ϑ (fun i => g • z i) ζ' → ζ' = Ψ ζ := by
  obtain ⟨Ψ, -, h⟩ := L.aux_le_lem_6265 (W.act.hom g) (W.act.hom g⁻¹) (W.fld_1840 g) (W.fld_1840 g⁻¹) fun A => by
    rw [← W.act.mul, inv_mul_cancel, W.act.one]
  exact ⟨Ψ, h⟩

variable [W.IsDense] {Γ Δ : Type} {E : aux_sym_1797 → Γ} {Z : aux_sym_1797 → Δ}

omit [Infinite K] in
theorem dist_le_lem_195 {aux_sym_9454 : ℕ → aux_sym_1797 → Γ} {g : ℕ → auxDef_4947} (h : AuxStruct139 Z aux_sym_9454 g) (hi : Indep (aux_sym_9454 0) Z) {x z : W.M.F}
    (hN : AuxNs3846 x) (hx : aux_sym_34 (aux_sym_9454 0) x) (hz : aux_sym_34 Z z) {N : ℕ} (hN₀ : 0 < N) :
    dist (aux_sym_1581 (fun l => g l • (x ⊞₂ z)) N) z ^ 2 ≤ aux_sym_2804 (x ⊞₂ z) ^ 2 / N := by
  have fix : aux_sym_34 (aux_sym_352 Z (aux_sym_9454 0)) (x ⊞₂ z) :=
    aux_sym_459 (hx.mono fun _ _ e => congrArg Prod.snd e) (hz.mono fun _ _ e => congrArg Prod.fst e)
  have mean := (tendsto_nhds_le_lem_16 h fix).1 N hN₀
  rwa [aux_eq_lem_2134 hi (fun _ _ e => e) hN hx hz, aux_eq_lem_10327 hz] at mean

theorem aux_sym_277 [Fintype Γ] (L : AuxNs2646 W.M W.mass) {ι : Type} [Fintype ι] [Nonempty ι] {ν : ι → K}
    {ϑ π R A τ κ ε : ℝ} {x aux_sym_10735 z : ι → W.M.F} {ξ : aux_sym_6440 L.S} (hν : AuxNs96 ν π) (hπ : 0 ≤ π) (aux_sym_4395 : 0 ≤ ϑ) (hR : 0 ≤ R)
    (hE : AuxNs2909 E) (hi : Indep E Z) (hx : ∀ i, AuxNs3846 (x i) ∧ aux_sym_34 E (x i) ∧ dist (aux_sym_10735 i) (x i) ≤ τ) (hz : ∀ i, aux_sym_34 Z (z i))
    (hA : ∀ i, aux_sym_2804 (aux_sym_10735 i ⊞₂ z i) ≤ A) (h : L.AuxNs83 ν ϑ (fun i => aux_sym_10735 i ⊞₂ z i) ξ) (hξ : aux_sym_740 ξ R) {N : ℕ}
    (hN : 0 < N) (h_step_30784 : 0 ≤ κ) (hκ : (A + τ) ^ 2 / N ≤ κ ^ 2) (hε₀ : 0 ≤ ε)
    (hε : 4 * π * N ^ 2 * R * (L.integralEnnrealNnrealDef ξ).toReal ≤ ε ^ 2) : ∃ ζ, L.integralEnnrealNnrealDef ζ ≠ ∞ ∧
      L.aux_decl_845 ν ϑ z ζ ≤ L.aux_decl_845 ν ϑ (fun i => aux_sym_10735 i ⊞₂ z i) ξ + A * (τ + κ + ε) + (τ + κ + ε) ^ 2 / 2 := by
  obtain ⟨aux_sym_9454, g, rfl, h_step_27214⟩ := aux_lem_412 hE hi
  choose Ψ ev dg range _ using fun l => aux_lem_23046 L (g l)
  obtain ⟨fin, h_step_23462, fib⟩ := dist_le_lem_352 (u := fun l => Ψ l ξ) hν hπ hR (fun l => ⟨range l ξ R hξ,
    ne_top_of_le_ne_top h.1 (dg l ξ), ENNReal.toReal_mono h.1 (dg l ξ)⟩) hN hε₀ hε
  have hτ : 0 ≤ τ := dist_nonneg.trans (hx (Classical.arbitrary ι)).2.2
  have h_step_25637 : ∀ i, dist (x i ⊞₂ z i) (aux_sym_10735 i ⊞₂ z i) ≤ τ := fun i =>
    (dist_lem_19 _ _ _ _).trans (by simpa [dist_comm] using (hx i).2.2)
  refine ⟨_, fin, ?_⟩
  have aux_sym_9805 : aux_sym_10411 L ν z (aux_sym_1581 (fun l => Ψ l ξ) N) ≤ aux_sym_10411 L ν (fun i => aux_sym_10735 i ⊞₂ z i) ξ + (τ + κ + ε) := by
    refine (aux_le_lem_10492 (add_nonneg hτ h_step_30784) (fun _ => dist_nonneg) fun i => ?_).trans
      (add_le_add_right (add_le_add_right fib _) _)
    have long : aux_sym_2804 (x i ⊞₂ z i) ≤ A + τ := by linarith [dist_le_lem_343 (x i ⊞₂ z i) (aux_sym_10735 i ⊞₂ z i), h_step_25637 i, hA i]
    have aux_sym_4169 : dist (aux_sym_1581 (fun l => g l • (x i ⊞₂ z i)) N) (z i) ≤ κ := by
      refine (abs_le_of_sq_le_sq' ((dist_le_lem_195 h_step_27214 hi (hx i).1 (hx i).2.1 (hz i) hN).trans (le_trans ?_ hκ)) h_step_30784).2
      gcongr
      exact aux_sym_6881 _
    have aux_sym_1287 : dist (aux_sym_1581 (fun l => g l • (x i ⊞₂ z i)) N) (aux_sym_1581 (fun l => L.aux_sym_7362 (ν i) (Ψ l ξ)) N) ≤
        τ + dist (aux_sym_10735 i ⊞₂ z i) (L.aux_sym_7362 (ν i) ξ) := dist_le_lem_69 _ _ _ (by positivity) fun l _ => by
      rw [ev, _root_.dist_smul]
      linarith [dist_triangle (x i ⊞₂ z i) (aux_sym_10735 i ⊞₂ z i) (L.aux_sym_7362 (ν i) ξ), h_step_25637 i]
    beta_reduce
    linarith [dist_triangle4_left (aux_sym_1581 (fun l => g l • (x i ⊞₂ z i)) N) (aux_sym_1581 (fun l => L.aux_sym_7362 (ν i) (Ψ l ξ)) N) (z i)
      (L.aux_sym_7362 (ν i) (aux_sym_1581 (fun l => Ψ l ξ) N)), dist_comm (L.aux_sym_7362 (ν i) (aux_sym_1581 (fun l => Ψ l ξ) N))
      (aux_sym_1581 (fun l => L.aux_sym_7362 (ν i) (Ψ l ξ)) N)]
  have sq := pow_le_pow_left₀ (aux_le_lem_6035 _) aux_sym_9805 2
  have cross := mul_le_mul_of_nonneg_right (aux_le_lem_67 h aux_sym_4395 hA).1 (show 0 ≤ τ + κ + ε by positivity)
  have h_step_20068 := mul_le_mul_of_nonneg_left h_step_23462 aux_sym_4395
  rw [aux_eq_lem_2675, aux_eq_lem_2675]
  linarith

end aux_sym_4249.aux_sym_1256.AuxNs4126
