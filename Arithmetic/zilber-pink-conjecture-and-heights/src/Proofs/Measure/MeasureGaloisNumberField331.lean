module
public import Proofs.Measure.MeasureGaloisNumberField271
public import Proofs.Galois.GaloisNumberFieldDistLe37
public import Proofs.Galois.GaloisNumberFieldDistLe43
public import Proofs.Measure.MeasureGaloisNumberField322
public import Proofs.Galois.GaloisNumberFieldFinrankLe15
public import Proofs.Galois.GaloisNumberFieldNnreal16
public import Proofs.Measure.MeasureLinIndepZmodEq3
public import Proofs.Measure.MeasureFilterDistExists3
public import Proofs.Measure.MeasurableMeasureEnnreal3

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace aux_sym_9833.Field.AuxNs305
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : AuxNs1686 L} {c c₁ k : ℕ} {κ : Type} [Fintype κ]
  [DecidableEq κ] {aux_sym_3147 : κ → ℕ} [∀ α, NeZero (aux_sym_3147 α)] {aux_sym_9753 : ℕ} [NeZero aux_sym_9753]

namespace aux_sym_7425
variable (D : aux_sym_7425 w c c₁ k κ aux_sym_3147 aux_sym_9753) {X : κ × Fin D.N → aux_sym_1797 → aux_sym_8728 w.D aux_sym_9753}

open Classical in
theorem of_dist_exp_lem (hX : AuxNs2909 fun o i => X i o) {aux_sym_10926 aux_sym_2552 ŷ aux_sym_4990 : w.W.M.F} {aux_sym_2771 : Type} [Fintype aux_sym_2771] {Z : aux_sym_1797 → aux_sym_2771}
    {R B B₁ B₂ δ κ' ρ E E₀ U₁ U₂ : ℝ}
    (hyA : w.IsRat aux_sym_10926 R B) (h_step_17361 : w.IsRat aux_sym_2552 R B) (h_step_43301 : w.aux_sym_7532 (D.ν X) aux_sym_10926 ≤ U₁) (h_step_6070 : w.aux_sym_7532 (D.ν X) aux_sym_2552 ≤ U₂)
    (h_step_8017 : dist aux_sym_10926 (w.nnrealFinsetDef (fun i : κ × Fin D.N => D.aux_sym_4873 i.1) (fun i o => zmodDef_18 (aux_sym_3147 i.1) (X i o))) ≤ E)
    (h_step_33835 : dist aux_sym_2552 (w.nnrealFinsetDef (fun i : κ × Fin D.N => D.JB i.1) X) ≤ E)
    (hΦ₁ : w.aux_sym_49 (aux_sym_9505 w.W fun o i => auxDef_9061 (aux_sym_3147 i.1) (D.v' i.1) (X i o)) R B₁ δ)
    (hΦ₂ : w.aux_sym_49 (aux_sym_9505 w.W fun o i => zmodDef_25 w.m0 (D.M i.1) D.v₁ (aux_sym_3147 i.1) (X i o)) R B₁ δ)
    (aux_sym_5944 : AuxNs2909 fun o => ((fun i => X i o), Z o))
    (h_step_27631 : AuxNs3846 ŷ ∧ ŷ.aux_sym_181 = 0 ∧ aux_sym_34 (fun o i => X i o) ŷ) (h_step_35869 : dist (D.auxDef_3640 X) ŷ ≤ E₀)
    (hS : AuxNs3846 aux_sym_4990 ∧ aux_sym_4990.aux_sym_181 = 0 ∧ aux_sym_34 Z aux_sym_4990)
    (h_step_49188 : ∃ S₁ : w.W.M.F, w.IsRat S₁ (22 * R + 56) (2 * B + 2 * B₁ + 100 * w.aux_sym_9065 * R * Real.log (100 * R / δ)) ∧
      auxDef_10762 S₁ ∧ dist S₁ aux_sym_4990 ≤ κ')
    (hFa : ∃ f : w.W.M.F, w.IsRat f (22 * R + 56) B₂ ∧ auxDef_10762 f ∧ dist f (ρ.toNNReal • D.aux_sym_3981 X) ≤ κ')
    (hcap : ∀ p ∈ D.Ps, (w.aux_sym_195 p).b (ŷ ⊞₂ aux_sym_4990) ((D.ν X).n p) ≤
      ∑ i : κ × Fin D.N, (D.s i.1 p * (Real.log (p.1.P : ℕ) + Real.log (Nat.card (D.aux_sym_1782 i.1)) + 3 * D.g.η) +
        200 * D.sc.n * Real.log (D.g.β * D.aux_sym_5316.T) * (D.g.β * Real.exp (D.iA i.1 * D.g.η)) / (p.1.P : ℕ)) +
      D.g.β / D.aux_sym_5316.T)
    (hip : aux_sym_6129 (ŷ ⊞₂ aux_sym_4990) (D.aux_sym_3981 X) ≤ ∑ i : κ × Fin D.N, Real.log (Nat.card (D.aux_sym_1782 i.1)) +
      Fintype.card κ * D.N / D.aux_sym_5316.T)
    (h_step_14260 : aux_sym_2804 (ŷ ⊞₂ aux_sym_4990) ^ 2 ≤ D.aux_sym_5316.T ^ 9)
    (hR : 1 ≤ R) (hB : 0 ≤ B) (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hκ : 0 < κ')
    (h_step_9480 : κ' ≤ 1) (hρ : 0 < ρ) (hE : 0 ≤ E) (h_step_8988 : 0 ≤ E₀) :
    let R' := 22 * R + 56
    let B' := 2 * B + 2 * B₁ + 100 * w.aux_sym_9065 * R * Real.log (100 * R / δ)
    let aux_sym_8248 := w.distSumDef (D.ν X)
    0 ≤ U₁ + U₂ + 2 * B₁ + B₂ + 100 * w.aux_sym_9065 * R * Real.log (100 * R / δ) + 30 * δ * aux_sym_8248 +
      ∑ p ∈ D.Ps, w.logCardDef_9 p * (∑ i : κ × Fin D.N, (D.s i.1 p * (Real.log (p.1.P : ℕ) + 3 * D.g.η) +
        200 * D.sc.n * Real.log (D.g.β * D.aux_sym_5316.T) * (D.g.β * Real.exp (D.iA i.1 * D.g.η)) / (p.1.P : ℕ)) +
        D.g.β / D.aux_sym_5316.T) +
      ∑ p ∈ D.P₂, w.logCardDef_9 p * (D.a₂ * (Fintype.card κ * D.N / D.aux_sym_5316.T + D.aux_sym_5316.T ^ 9 / (2 * ρ))) +
      100 * w.aux_sym_9065 ^ 3 * R' * Real.log (100 * w.aux_sym_9065 * R' * (B' + B₂ + 3) / κ') ^ 2 +
      10 * w.aux_sym_9065 * (2 * E + 30 * δ + E₀ + κ') * aux_sym_8248 := by
  dsimp only
  have h_step_9377 : Loc (fun o (i : κ × Fin D.N) => X i o) := hX.1
  have aux_sym_1113 : Indep (fun o (i : κ × Fin D.N) => X i o) Z := AuxNs2909.aux_lem_150 aux_sym_5944
  have h_step_24599 : (aux_sym_9505 w.W fun o (i : κ × Fin D.N) => auxDef_9061 (aux_sym_3147 i.1) (D.v' i.1) (X i o)).aux_sym_181 = 0 :=
    (w.W.aux_eq_zero_lem_665 (aux_lem_15041 (h_step_9377.comp fun x (i : κ × Fin D.N) => auxDef_9061 (aux_sym_3147 i.1) (D.v' i.1) (x i)))).1
  have h_step_29269 : (aux_sym_9505 w.W fun o (i : κ × Fin D.N) => zmodDef_25 w.m0 (D.M i.1) D.v₁ (aux_sym_3147 i.1) (X i o)).aux_sym_181 = 0 :=
    (w.W.aux_eq_zero_lem_665 (aux_lem_15041 (h_step_9377.comp fun x (i : κ × Fin D.N) => zmodDef_25 w.m0 (D.M i.1) D.v₁ (aux_sym_3147 i.1) (x i)))).1
  obtain ⟨y, hyR, h_step_33282, hyU⟩ := AuxNs3481.aux_decl_418 w (D.ν X) hyA h_step_17361 h_step_43301 h_step_6070 h_step_8017 h_step_33835 h_step_24599 h_step_29269 hΦ₁ hΦ₂ hR hδ hδ1
  have h_step_50982 : dist y ŷ ≤ 2 * E + 30 * δ + E₀ := by
    have h1 : dist y (D.auxDef_3640 X) ≤ 2 * E + 30 * δ := h_step_33282
    linarith [dist_triangle y (D.auxDef_3640 X) ŷ]
  have aux_sym_10160 : 0 ≤ w.aux_sym_9065 := by linarith [w.fld_2853.hundred]
  have aux_sym_5417 : 0 ≤ Real.log (100 * R / δ) :=
    Real.log_nonneg (by rw [le_div_iff₀ hδ]; nlinarith)
  have hB' : 0 ≤ 2 * B + 2 * B₁ + 100 * w.aux_sym_9065 * R * Real.log (100 * R / δ) := by
    have : 0 ≤ 100 * w.aux_sym_9065 * R * Real.log (100 * R / δ) := by
      have := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 100) aux_sym_10160) (by linarith : (0:ℝ) ≤ R)) aux_sym_5417
      exact this
    linarith
  have hwt : ∀ p : aux_sym_360 L, 0 ≤ w.logCardDef_9 p := fun p =>
    div_nonneg (Real.log_nonneg (by exact_mod_cast p.1.P.prop.one_lt.le)) (Nat.cast_nonneg _)
  have ha₂ : 0 ≤ D.a₂ :=
    le_trans (div_nonneg D.g.fld_2271.le (by linarith [D.sc.aux_sym_5686])) D.fld_720
  have hsupp : (D.ν X).supp = D.Ps ∪ D.P₂ := eq_of_finset_lem_71 _ _
  have hn : ∀ p ∈ (D.ν X).supp, (D.ν X).n p = (w.aux_sym_195 p).aux_sym_344 (D.auxDef_9225 X p) := fun p hp =>
    eq_of_finset_lem_337 _ (hsupp ▸ hp)
  have hP₂ : ∀ p ∈ D.P₂, D.auxDef_9225 X p = D.a₂.toNNReal • D.aux_sym_3981 X := fun p hp => by
    have hp' : p ∉ D.Ps := Finset.disjoint_right.mp D.aux_lem_27319 hp
    simp only [aux_sym_7425.auxDef_9225, if_neg hp']
  obtain ⟨hF0, h_step_45346, h_step_5656⟩ := D.aux_eq_zero_lem_1458 hX
  have hyf : auxDef_10762 y := Ext.AuxNs1526.aux_sym_6757 hyR.fin
  have key := AuxNs3481.log_sum_le_of_dist_lem w.toAuxStruct6 w.fld_2853 h_step_9377 aux_sym_1113.2.1 aux_sym_1113 (D.ν X) D.aux_lem_27319 hsupp (D.auxDef_9225 X) hn
    (fun p _ => ⟨D.aux_lem_16954 hX p, D.aux_lem_25215 hX p, D.aux_lem_13887 hX p⟩) hP₂ hF0 h_step_45346 h_step_5656 le_rfl hyR hyf h_step_50982
    h_step_27631.1 h_step_27631.2.1 h_step_27631.2.2 hyU hS.1 hS.2.1 hS.2.2 h_step_49188 hFa (by linarith) hB' hB₂ (by linarith) hκ h_step_9480
    (Real.toNNReal_pos.mpr hρ)
  rw [Real.coe_toNNReal _ ha₂, Real.coe_toNNReal _ hρ.le] at key
  have h1 : ∑ p ∈ D.Ps, w.logCardDef_9 p * (w.aux_sym_195 p).b (ŷ ⊞₂ aux_sym_4990) ((D.ν X).n p) ≤
      ∑ p ∈ D.Ps, w.logCardDef_9 p * (∑ i : κ × Fin D.N, (D.s i.1 p * (Real.log (p.1.P : ℕ) +
        Real.log (Nat.card (D.aux_sym_1782 i.1)) + 3 * D.g.η) + 200 * D.sc.n * Real.log (D.g.β * D.aux_sym_5316.T) *
        (D.g.β * Real.exp (D.iA i.1 * D.g.η)) / (p.1.P : ℕ)) + D.g.β / D.aux_sym_5316.T) :=
    Finset.sum_le_sum fun p hp => mul_le_mul_of_nonneg_left (hcap p hp) (hwt p)
  have h2 : ∑ p ∈ D.P₂, w.logCardDef_9 p * (D.a₂ * (aux_sym_6129 (ŷ ⊞₂ aux_sym_4990) (D.aux_sym_3981 X) + aux_sym_2804 (ŷ ⊞₂ aux_sym_4990) ^ 2 / (2 * ρ))) ≤
      ∑ p ∈ D.P₂, w.logCardDef_9 p * (D.a₂ * ((∑ i : κ × Fin D.N, Real.log (Nat.card (D.aux_sym_1782 i.1)) +
        Fintype.card κ * D.N / D.aux_sym_5316.T) + D.aux_sym_5316.T ^ 9 / (2 * ρ))) := by
    refine Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ ha₂) (hwt p)
    have := div_le_div_of_nonneg_right h_step_14260 (by positivity : (0:ℝ) ≤ 2 * ρ)
    linarith
  have h3 := D.log_card_le_lem_32 hX
  have h4 : ∑ p ∈ D.Ps ∪ D.P₂, w.logCardDef_9 p * ∑ i : κ × Fin D.N, D.aux_sym_4639 i.1 p * Real.log (Nat.card (D.aux_sym_1782 i.1)) =
      ∑ p ∈ D.Ps, w.logCardDef_9 p * ∑ i : κ × Fin D.N, D.s i.1 p * Real.log (Nat.card (D.aux_sym_1782 i.1)) +
      ∑ p ∈ D.P₂, w.logCardDef_9 p * (D.a₂ * ∑ i : κ × Fin D.N, Real.log (Nat.card (D.aux_sym_1782 i.1))) := by
    rw [Finset.sum_union D.aux_lem_27319]
    congr 1
    · refine Finset.sum_congr rfl fun p hp => ?_
      simp only [aux_sym_7425.aux_sym_4639, if_pos hp]
    · refine Finset.sum_congr rfl fun p hp => ?_
      have hp' : p ∉ D.Ps := Finset.disjoint_right.mp D.aux_lem_27319 hp
      simp only [aux_sym_7425.aux_sym_4639, if_neg hp', if_pos hp, Finset.mul_sum]
  have h5 : ∑ p ∈ D.Ps, w.logCardDef_9 p * (∑ i : κ × Fin D.N, (D.s i.1 p * (Real.log (p.1.P : ℕ) +
        Real.log (Nat.card (D.aux_sym_1782 i.1)) + 3 * D.g.η) + 200 * D.sc.n * Real.log (D.g.β * D.aux_sym_5316.T) *
        (D.g.β * Real.exp (D.iA i.1 * D.g.η)) / (p.1.P : ℕ)) + D.g.β / D.aux_sym_5316.T) =
      ∑ p ∈ D.Ps, w.logCardDef_9 p * (∑ i : κ × Fin D.N, (D.s i.1 p * (Real.log (p.1.P : ℕ) + 3 * D.g.η) +
        200 * D.sc.n * Real.log (D.g.β * D.aux_sym_5316.T) * (D.g.β * Real.exp (D.iA i.1 * D.g.η)) / (p.1.P : ℕ)) +
        D.g.β / D.aux_sym_5316.T) +
      ∑ p ∈ D.Ps, w.logCardDef_9 p * ∑ i : κ × Fin D.N, D.s i.1 p * Real.log (Nat.card (D.aux_sym_1782 i.1)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← mul_add]
    congr 1
    rw [add_right_comm, ← Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring
  have aux_sym_10106 : ∑ p ∈ D.P₂, w.logCardDef_9 p * (D.a₂ * ((∑ i : κ × Fin D.N, Real.log (Nat.card (D.aux_sym_1782 i.1)) +
        Fintype.card κ * D.N / D.aux_sym_5316.T) + D.aux_sym_5316.T ^ 9 / (2 * ρ))) =
      ∑ p ∈ D.P₂, w.logCardDef_9 p * (D.a₂ * (Fintype.card κ * D.N / D.aux_sym_5316.T + D.aux_sym_5316.T ^ 9 / (2 * ρ))) +
      ∑ p ∈ D.P₂, w.logCardDef_9 p * (D.a₂ * ∑ i : κ × Fin D.N, Real.log (Nat.card (D.aux_sym_1782 i.1))) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p _ => by ring
  linarith [key, h1, h2, h3, h4, h5, aux_sym_10106]

end aux_sym_7425
end aux_sym_9833.Field.AuxNs305
