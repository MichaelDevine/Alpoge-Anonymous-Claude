module

public import Proofs.Measure.MeasureFilterDistLe23
public import Proofs.Measure.MeasureFilterDistEq10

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
  ⟨by simp [aux_sym_6440.aux_sym_8603], fun _ ha => by simp [aux_sym_6440.aux_sym_8603, not_le.2 ha]⟩

theorem aux_eq_zero_lem_1138 (L : AuxNs2646 M hM) (s : K) : L.aux_sym_7362 s 0 = 0 := by
  simpa only [zero_smul'] using L.eq_of_nnreal_lem_328 s 0 0

theorem aux_eq_zero_lem_1213 (L : AuxNs2646 M hM) : L.integralEnnrealNnrealDef 0 = 0 := by
  simpa only [zero_smul', ENNReal.coe_zero, zero_mul] using L.eq_of_nnreal_lem_61 0 0

theorem aux_le_lem_1126 (hR : 0 ≤ R)
    (hu : ∀ l, aux_sym_740 (u l) R ∧ L.integralEnnrealNnrealDef (u l) ≠ ∞ ∧ (L.integralEnnrealNnrealDef (u l)).toReal ≤ D) (k : ℕ) :
    aux_sym_740 (aux_sym_5842 u k) (k * R) ∧ L.integralEnnrealNnrealDef (aux_sym_5842 u k) ≠ ∞ ∧
      (L.integralEnnrealNnrealDef (aux_sym_5842 u k)).toReal ≤ k * D := by
  induction k with
  | zero => simpa [aux_sym_5842, aux_eq_zero_lem_1213] using aux_lem_21286
  | succ k ih =>
    obtain ⟨r, f, d⟩ := hu k
    have le : (k : ℝ) * R ≤ (k + 1 : ℕ) * R := by gcongr; simp
    have sum := aux_le_lem_10511 (ih.1.mono le)
      (r.mono (show R ≤ (k + 1 : ℕ) * R by push_cast; nlinarith)) ih.2.1 f
    simp only [aux_sym_5842]
    refine ⟨by simpa [add_mul] using ih.1.box r, sum.1, ?_⟩
    push_cast; linarith [sum.2, ih.2.2]

variable {ι : Type} [Fintype ι] [Nonempty ι] {ν : ι → K} {π ε : ℝ}

theorem dist_le_lem_19 (hν : AuxNs96 ν π) (hπ : 0 ≤ π) (hR : 0 ≤ R)
    (hu : ∀ l, aux_sym_740 (u l) R ∧ L.integralEnnrealNnrealDef (u l) ≠ ∞ ∧ (L.integralEnnrealNnrealDef (u l)).toReal ≤ D) {N : ℕ} (hε₀ : 0 ≤ ε)
    (hε : 4 * π * N ^ 2 * R * D ≤ ε ^ 2) {k : ℕ} (hk : k ≤ N) :
    auxDef_5545 (fun i => dist (L.aux_sym_7362 (ν i) (aux_sym_5842 u k)) (aux_sym_5842 (fun l => L.aux_sym_7362 (ν i) (u l)) k)) ≤
      k * ε := by
  induction k with
  | zero => simp [aux_sym_5842, aux_eq_zero_lem_1138, aux_eq_lem_5747]
  | succ k ih =>
    obtain ⟨r, f, d⟩ := hu k
    obtain ⟨r', f', d'⟩ := aux_le_lem_1126 hR hu k
    have hN : (k + 1 : ℝ) ≤ N := by exact_mod_cast hk
    have hD : 0 ≤ D := ENNReal.toReal_nonneg.trans d
    have s : (L.integralEnnrealNnrealDef (aux_sym_5842 u k)).toReal + (L.integralEnnrealNnrealDef (u k)).toReal ≤ N * D := by nlinarith
    have one := dist_le_lem_308 (R := N * R) hν (by positivity) (r'.mono (by nlinarith))
      (r.mono (by nlinarith)) f' f hε₀ <| by
        nlinarith [mul_le_mul_of_nonneg_left s (by positivity : (0 : ℝ) ≤ 4 * π * N * R)]
    refine (aux_le_lem_10492 le_rfl (fun _ => dist_nonneg) fun i => ?_).trans
      ((add_le_add (ih (by omega)) (add_le_add le_rfl one)).trans (by push_cast; linarith))
    have := dist_lem_19 (L.aux_sym_7362 (ν i) (aux_sym_5842 u k)) (L.aux_sym_7362 (ν i) (u k))
      (aux_sym_5842 (fun l => L.aux_sym_7362 (ν i) (u l)) k) (L.aux_sym_7362 (ν i) (u k))
    rw [dist_self, add_zero] at this
    simp only [aux_sym_5842]
    linarith [dist_triangle (L.aux_sym_7362 (ν i) (aux_sym_5842 u k ⊞₂ u k))
      (L.aux_sym_7362 (ν i) (aux_sym_5842 u k) ⊞₂ L.aux_sym_7362 (ν i) (u k))
      (aux_sym_5842 (fun l => L.aux_sym_7362 (ν i) (u l)) k ⊞₂ L.aux_sym_7362 (ν i) (u k))]

theorem dist_le_lem_352 (hν : AuxNs96 ν π) (hπ : 0 ≤ π) (hR : 0 ≤ R)
    (hu : ∀ l, aux_sym_740 (u l) R ∧ L.integralEnnrealNnrealDef (u l) ≠ ∞ ∧ (L.integralEnnrealNnrealDef (u l)).toReal ≤ D) {N : ℕ} (hN : 0 < N)
    (hε₀ : 0 ≤ ε) (hε : 4 * π * N ^ 2 * R * D ≤ ε ^ 2) :
    L.integralEnnrealNnrealDef (aux_sym_1581 u N) ≠ ∞ ∧ (L.integralEnnrealNnrealDef (aux_sym_1581 u N)).toReal ≤ D ∧
    auxDef_5545 (fun i => dist (L.aux_sym_7362 (ν i) (aux_sym_1581 u N)) (aux_sym_1581 (fun l => L.aux_sym_7362 (ν i) (u l)) N)) ≤ ε := by
  obtain ⟨-, f, d⟩ := aux_le_lem_1126 hR hu N
  have aux_sym_5985 := dist_le_lem_19 hν hπ hR hu hε₀ hε le_rfl
  have pos : (0 : ℝ) < N := by exact_mod_cast hN
  simp only [aux_sym_1581, AuxNs2646.eq_of_nnreal_lem_328, AuxNs2646.eq_of_nnreal_lem_61, aux_sym_9889, aux_eq_lem_12743 (NNReal.coe_nonneg _)]
  refine ⟨ENNReal.mul_ne_top ENNReal.coe_ne_top f, ?_, ?_⟩
  · rwa [ENNReal.toReal_mul, ENNReal.coe_toReal, NNReal.coe_inv, NNReal.coe_natCast,
      inv_mul_le_iff₀ pos]
  · rwa [NNReal.coe_inv, NNReal.coe_natCast, inv_mul_le_iff₀ pos]

end Sums

variable {W : AuxStruct53 K}

theorem aux_lem_23046 (L : AuxNs2646 W.M W.mass) (g : auxDef_4947) : ∃ Ψ : aux_sym_6440 L.S → aux_sym_6440 L.S,
    (∀ ζ s, L.aux_sym_7362 s (Ψ ζ) = g • L.aux_sym_7362 s ζ) ∧ (∀ ζ, L.integralEnnrealNnrealDef (Ψ ζ) ≤ L.integralEnnrealNnrealDef ζ) ∧
    (∀ ζ R, aux_sym_740 ζ R → aux_sym_740 (Ψ ζ) R) ∧
    ∀ {ι : Type} [Fintype ι] [Nonempty ι] (ν : ι → K) (ϑ : ℝ) (z : ι → W.M.F) (ζ ζ' : aux_sym_6440 L.S),
      0 ≤ ϑ → L.AuxNs83 ν ϑ z ζ → L.AuxNs83 ν ϑ (fun i => g • z i) ζ' → ζ' = Ψ ζ := by
  obtain ⟨Ψ, -, ev, dg, range, min⟩ := L.aux_le_lem_6265 (W.act.hom g) (W.act.hom g⁻¹) (W.fld_1840 g)
    (W.fld_1840 g⁻¹) fun A => by rw [← W.act.mul, inv_mul_cancel, W.act.one]
  exact ⟨Ψ, ev, dg, range, min⟩

variable [W.IsDense] {Γ Δ : Type} {E : aux_sym_1797 → Γ} {Z : aux_sym_1797 → Δ}

omit [Infinite K] in
theorem dist_le_lem_195 {aux_sym_9454 : ℕ → aux_sym_1797 → Γ} {g : ℕ → auxDef_4947} (h : AuxStruct139 Z aux_sym_9454 g) (hi : Indep (aux_sym_9454 0) Z)
    {x z : W.M.F} (hN : AuxNs3846 x) (hx : aux_sym_34 (aux_sym_9454 0) x) (hz : aux_sym_34 Z z) {N : ℕ} (hN₀ : 0 < N) :
    dist (aux_sym_1581 (fun l => g l • (x ⊞₂ z)) N) z ^ 2 ≤ aux_sym_2804 (x ⊞₂ z) ^ 2 / N := by
  have fix : aux_sym_34 (aux_sym_352 Z (aux_sym_9454 0)) (x ⊞₂ z) := aux_sym_459 (hx.mono fun _ _ e => congrArg Prod.snd e)
      (hz.mono fun _ _ e => congrArg Prod.fst e)
  have aux_sym_3679 := (tendsto_nhds_le_lem_16 h fix).1 N hN₀
  rwa [aux_eq_lem_2134 hi (fun _ _ e => e) hN hx hz, aux_eq_lem_10327 hz] at aux_sym_3679

theorem aux_sym_277 [Fintype Γ] (L : AuxNs2646 W.M W.mass) {ι : Type} [Fintype ι] [Nonempty ι] {ν : ι → K}
    {ϑ π R A τ κ ε : ℝ} {x aux_sym_10735 z : ι → W.M.F} {ξ : aux_sym_6440 L.S} (hν : AuxNs96 ν π) (hπ : 0 ≤ π)
    (aux_sym_4395 : 0 ≤ ϑ) (hR : 0 ≤ R) (hE : AuxNs2909 E) (hi : Indep E Z)
    (hx : ∀ i, AuxNs3846 (x i) ∧ aux_sym_34 E (x i) ∧ dist (aux_sym_10735 i) (x i) ≤ τ) (hz : ∀ i, aux_sym_34 Z (z i))
    (hA : ∀ i, aux_sym_2804 (aux_sym_10735 i ⊞₂ z i) ≤ A) (h : L.AuxNs83 ν ϑ (fun i => aux_sym_10735 i ⊞₂ z i) ξ) (hξ : aux_sym_740 ξ R)
    {N : ℕ} (hN : 0 < N) (h_step_30784 : 0 ≤ κ) (hκ : (A + τ) ^ 2 / N ≤ κ ^ 2) (hε₀ : 0 ≤ ε)
    (hε : 4 * π * N ^ 2 * R * (L.integralEnnrealNnrealDef ξ).toReal ≤ ε ^ 2) : ∃ ζ, L.integralEnnrealNnrealDef ζ ≠ ∞ ∧
      L.aux_decl_845 ν ϑ z ζ ≤ L.aux_decl_845 ν ϑ (fun i => aux_sym_10735 i ⊞₂ z i) ξ + A * (τ + κ + ε) + (τ + κ + ε) ^ 2 / 2 := by
  obtain ⟨aux_sym_9454, g, rfl, h_step_27214⟩ := aux_lem_412 hE hi
  choose Ψ ev dg range _ using fun l => aux_lem_23046 L (g l)
  have hτ : 0 ≤ τ := dist_nonneg.trans (hx (Classical.arbitrary ι)).2.2
  obtain ⟨fin, deg, fib⟩ := dist_le_lem_352 (u := fun l => Ψ l ξ) hν hπ hR (fun l => ⟨range l ξ R hξ,
    ne_top_of_le_ne_top h.1 (dg l ξ), ENNReal.toReal_mono h.1 (dg l ξ)⟩) hN hε₀ hε
  simp only [ev, dist_comm (L.aux_sym_7362 _ _)] at fib
  refine ⟨_, fin, ?_⟩
  have aux_sym_10411 : aux_sym_10411 L ν z (aux_sym_1581 (fun l => Ψ l ξ) N) ≤
      aux_sym_10411 L ν (fun i => aux_sym_10735 i ⊞₂ z i) ξ + (τ + κ + ε) := by
    refine (aux_le_lem_10492 (by positivity) (fun _ => dist_nonneg) fun i => ?_).trans
      (add_le_add le_rfl (add_le_add le_rfl fib))
    obtain ⟨n, f, d⟩ := hx i
    have move : dist (x i ⊞₂ z i) (aux_sym_10735 i ⊞₂ z i) ≤ τ := by
      simpa [dist_comm] using (dist_lem_19 (x i) (z i) (aux_sym_10735 i) (z i)).trans
          (by simpa [dist_comm] using d)
    have aux_sym_5050 := dist_le_lem_195 h_step_27214 hi n f (hz i) hN
    have aux_sym_9458 : aux_sym_2804 (x i ⊞₂ z i) ≤ A + τ := by
      linarith [dist_le_lem_343 (x i ⊞₂ z i) (aux_sym_10735 i ⊞₂ z i), hA i]
    have first : dist (aux_sym_1581 (fun l => g l • (x i ⊞₂ z i)) N) (z i) ≤ κ := (abs_le_of_sq_le_sq'
      (aux_sym_5050.trans <| (div_le_div_of_nonneg_right (pow_le_pow_left₀ (aux_sym_6881 _) aux_sym_9458 2)
        (Nat.cast_nonneg N)).trans hκ) h_step_30784).2
    have second := dist_le_lem_69 (fun l => g l • (x i ⊞₂ z i)) (fun l => g l • L.aux_sym_7362 (ν i) ξ) N
      (δ := τ + dist (aux_sym_10735 i ⊞₂ z i) (L.aux_sym_7362 (ν i) ξ)) (by positivity) fun l _ => by
        rw [_root_.dist_smul]; linarith [dist_triangle (x i ⊞₂ z i) (aux_sym_10735 i ⊞₂ z i) (L.aux_sym_7362 (ν i) ξ)]
    rw [dist_comm] at first
    linarith [dist_triangle4 (z i) (aux_sym_1581 (fun l => g l • (x i ⊞₂ z i)) N)
      (aux_sym_1581 (fun l => g l • L.aux_sym_7362 (ν i) ξ) N) (L.aux_sym_7362 (ν i) (aux_sym_1581 (fun l => Ψ l ξ) N))]
  have G := (aux_le_lem_67 h aux_sym_4395 hA).1
  rw [aux_eq_lem_2675, aux_eq_lem_2675]
  nlinarith [pow_le_pow_left₀ (aux_le_lem_6035 _) aux_sym_10411 2, mul_le_mul_of_nonneg_left deg aux_sym_4395,
    mul_le_mul_of_nonneg_right G (by positivity : 0 ≤ τ + κ + ε)]
end aux_sym_4249.aux_sym_1256.AuxNs4126
