module

public import Proofs.Measure.MeasurableMeasureMvpolyLe2
import Proofs.Measure.MeasurableMeasureFinset
import Proofs.Matrix.MatrixEnnrealEqZero

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.AuxNs4096.AuxNs5507
open aux_sym_3844 AuxStruct26

variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

theorem AuxNs2746.aux_le_lem_5037 (S : AuxNs2746 dep) (t : aux_sym_9450.aux_sym_384 dep → ℕ) {a : aux_sym_9450.aux_sym_87 dep} (h : ∀ β, a β ≤ S.p ^ β.1.2 * S.aux_sym_9563) :
    aux_sym_6360 (S.aux_decl_164 t) - aux_sym_6360 (S.aux_decl_164 t ⊓ S.aux_decl_255) ≤ aux_sym_6360 (S.aux_decl_164 (t + a)) := by
  have rank := aux_eq_lem_3533 (S.h.μ (MvPolynomial.monomial a 1)) (S.aux_decl_164 t)
  have image := aux_le_lem_1915 ((S.mvpoly_lem_24 a).aux_decl_164 t)
  have kernel := aux_le_lem_1915 (inf_le_inf_left (S.aux_decl_164 t) (S.mvpoly_le_lem_74 h))
  linarith

namespace AuxNs5547
variable (S : AuxNs2746 dep)

private theorem aux_le_lem_6521 {t t' : aux_sym_9450.aux_sym_384 dep → ℕ} (ht : t ∈ aux_decl_89 (aux_sym_5647 S) (2 * S.P.Δ) S.P.Δ)
    (ht' : t' ∈ aux_decl_89 (aux_sym_5647 S) (3 * S.P.Δ) S.P.Δ) : aux_sym_6360 (S.aux_decl_164 t) - aux_sym_6360 (S.aux_decl_164 t ⊓ S.aux_decl_255) ≤ aux_sym_6360 (S.aux_decl_164 t') := by
  rw [aux_iff_lem_15 (aux_le_lem_7990 S)] at ht ht'
  have pos : ∀ β, 0 < aux_sym_5647 S β := fun β => one_pos.trans_le (aux_le_lem_7990 S β)
  have le : t ≤ t' := fun β => Nat.cast_le.1 ((div_le_div_iff_of_pos_right (pos β)).1
    (by linarith [(ht β).2, (ht' β).1]))
  have shift := S.aux_le_lem_5037 t (a := Finsupp.equivFunOnFinite.symm (t' - t)) fun β => by
    have h₁ : (t' β : ℝ) ≤ S.aux_sym_9563 * aux_sym_5647 S β := (div_le_iff₀ (pos β)).1
      (by linarith [(ht' β).2, aux_le_lem_4334 S, S.aux_le_lem_3918, show S.P.N ≤ S.aux_sym_9563 from Nat.le_ceil _])
    have h₂ : t' β ≤ S.p ^ β.1.2 * S.aux_sym_9563 := by
      rw [mul_comm]
      exact_mod_cast h₁
    exact (Nat.sub_le _ _).trans h₂
  rwa [Finsupp.coe_equivFunOnFinite_symm, add_tsub_cancel_of_le le] at shift

private theorem sum_eq_lem_242 (a : ℝ) :
    ∑ t ∈ aux_decl_89 (aux_sym_5647 S) a S.P.Δ, aux_sym_6360 (S.aux_decl_164 t) = aux_sym_6360 (S.m.a.G.aux_sym_60 (auxDef_1928 S a)) := by
  simpa only [top_inf_eq] using (sum_eq_lem_394 (S := S) (a := a) (Z := ⊤) fun _ => le_top).symm

private theorem card_sum_le_lem_76 : ∑ t ∈ aux_decl_89 (aux_sym_5647 S) (2 * S.P.Δ) S.P.Δ, aux_sym_6360 (S.aux_decl_164 t ⊓ S.aux_decl_255) ≤
    5 * Fintype.card (aux_sym_9450.aux_sym_384 dep) * S.P.ε ^ 2 * (S.P.r * S.P.Δ ^ Fintype.card (aux_sym_9450.aux_sym_384 dep)) := by
  simp only [inf_comm _ S.aux_decl_255]
  rw [← sum_eq_lem_394 S.aux_lem_20659]
  refine le_trans (aux_le_lem_1915 (inf_le_inf_left _ (S.m.a.G.aux_le_lem_365 ?_))) S.kernel
  intro d hd _ β
  linarith [(aux_le_lem_9879 hd β).2, aux_le_lem_4334 S, S.aux_le_lem_3918, show S.P.N ≤ S.aux_sym_9563 from Nat.le_ceil _]

private theorem aux_lem_451 {a : ℝ} (ha : 0 ≤ a) : (aux_decl_89 (aux_sym_5647 S) a S.P.Δ).card ≤
    (1 + 2 * Fintype.card (aux_sym_9450.aux_sym_384 dep) * S.P.ε) * S.P.Δ ^ Fintype.card (aux_sym_9450.aux_sym_384 dep) * S.prodDef_64 := by
  refine (card_le_lem_418 (aux_le_lem_7990 S) ha (by linarith [S.aux_le_lem_3918])).trans ?_
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (aux_le_lem_33 (by linarith [S.aux_le_lem_3918]) zero_le_one S.ok.ε_pos.le
    (by linarith [S.ok.aux_sym_7269]) (by linarith [aux_le_lem_85 S, card_le_lem_135 S, S.ok.ε_pos])) S.aux_lt_lem_1261.le

private theorem aux_le_lem_3610 {a : ℝ} (ha : 0 ≤ a) :
    (1 - Fintype.card (aux_sym_9450.aux_sym_384 dep) * S.P.ε) * S.P.Δ ^ Fintype.card (aux_sym_9450.aux_sym_384 dep) * S.prodDef_64 ≤
      (aux_decl_89 (aux_sym_5647 S) a S.P.Δ).card := by
  refine le_trans ?_ (card_prod_le_lem_3 (aux_le_lem_7990 S) ha (by linarith [S.aux_le_lem_3918]))
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (aux_le_lem_7047 _ (by linarith [S.aux_le_lem_3918]) (by linarith [aux_sym_4997 S])
    (by linarith [S.ok.aux_sym_7269])) S.aux_lt_lem_1261.le

private theorem le_of_card_lem_30 {η : ℝ} (hη : η = (13 * Fintype.card (aux_sym_9450.aux_sym_384 dep) + 1) * S.P.ε) :
    ∃ t ∈ aux_decl_89 (aux_sym_5647 S) (2 * S.P.Δ) S.P.Δ, |aux_sym_6360 (S.aux_decl_164 t) - S.P.r / S.prodDef_64| ≤ 5 * η * (S.P.r / S.prodDef_64) ∧
      aux_sym_6360 (S.aux_decl_164 t ⊓ S.aux_decl_255) ≤ 5 * η * (S.P.r / S.prodDef_64) := by
  have hΔ := S.aux_le_lem_3918
  have hN := aux_le_lem_4334 S
  have hb := aux_le_lem_85 S
  have hb₀ := card_le_lem_135 S
  have hε := S.ok.ε_pos
  have hV : 0 < S.P.Δ ^ Fintype.card (aux_sym_9450.aux_sym_384 dep) * S.prodDef_64 := mul_pos (pow_pos (by linarith) _) S.aux_lt_lem_1261
  have total : S.P.Δ ^ Fintype.card (aux_sym_9450.aux_sym_384 dep) * S.prodDef_64 * (S.P.r / S.prodDef_64) =
      S.P.r * S.P.Δ ^ Fintype.card (aux_sym_9450.aux_sym_384 dep) := by field_simp [S.aux_lt_lem_1261.ne']
  have up : 1 + 2 * Fintype.card (aux_sym_9450.aux_sym_384 dep) * S.P.ε ≤ 1 + η := by linarith
  have down : 1 - η ≤ 1 - Fintype.card (aux_sym_9450.aux_sym_384 dep) * S.P.ε := by linarith
  have many : ∀ a, 0 ≤ a → (1 - η) * (S.P.Δ ^ Fintype.card (aux_sym_9450.aux_sym_384 dep) * S.prodDef_64) ≤ (aux_decl_89 (aux_sym_5647 S) a S.P.Δ).card :=
    fun a ha => by linarith [aux_le_lem_3610 S ha, mul_le_mul_of_nonneg_right down hV.le]
  refine aux_sym_3478 (T₂ := aux_decl_89 (aux_sym_5647 S) (3 * S.P.Δ) S.P.Δ) (m := fun t => aux_sym_6360 (S.aux_decl_164 t))
    (k := fun t => aux_sym_6360 (S.aux_decl_164 t ⊓ S.aux_decl_255)) hV (div_pos S.ok.r_pos S.aux_lt_lem_1261) (by linarith) (by linarith) hε
    (by linarith) (fun _ => aux_le_lem_9167 _) ?_ ?_ (many _ (by linarith)) ?_ ?_ ?_ fun _ ht _ ht' => aux_le_lem_6521 S ht ht'
  · exact Finset.card_pos.1 (Nat.cast_pos.1 ((mul_pos (by linarith) hV).trans_le (many _ (by linarith))))
  · linarith [aux_lem_451 S (a := 2 * S.P.Δ) (by linarith), mul_le_mul_of_nonneg_right up hV.le]
  · rw [total, sum_eq_lem_242, hη]
    exact card_le_lem_346 le_rfl (by linarith)
  · rw [total, sum_eq_lem_242, hη]
    exact card_le_lem_151 (by linarith) (by linarith)
  · rw [total]
    refine (card_sum_le_lem_76 S).trans (mul_le_mul_of_nonneg_right ?_ (mul_nonneg S.ok.r_pos.le (pow_nonneg (by linarith) _)))
    rw [pow_two, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith) hε.le
end AuxNs5547

theorem aux_lem_7490 (dep : ι → ℕ) : AuxNs6098 dep fun S C => ∃ t, S.AuxStruct27 t C := by
  refine ⟨5 * (13 * Fintype.card (aux_sym_9450.aux_sym_384 dep) + 1), 1, by positivity, one_pos, fun S _ => ?_⟩
  obtain ⟨t, ht, mass, ker⟩ := AuxNs5547.le_of_card_lem_30 S rfl
  rw [AuxNs5547.aux_iff_lem_15 (AuxNs5547.aux_le_lem_7990 S)] at ht
  have back : S.prodDef_64 * (S.P.r / S.prodDef_64) = S.P.r := mul_div_cancel₀ _ S.aux_lt_lem_1261.ne'
  have bound : S.prodDef_64 * (5 * ((13 * Fintype.card (aux_sym_9450.aux_sym_384 dep) + 1) * S.P.ε) * (S.P.r / S.prodDef_64)) =
      5 * (13 * Fintype.card (aux_sym_9450.aux_sym_384 dep) + 1) * S.P.ε * S.P.r := by
    rw [mul_left_comm, back]
    ring
  refine ⟨t, fun β => (ht β).1, fun β => by linarith [(ht β).2], ?_, ?_⟩
  · rw [← bound, ← back, ← mul_sub, abs_mul, abs_of_pos S.aux_lt_lem_1261, back]
    exact mul_le_mul_of_nonneg_left mass S.aux_lt_lem_1261.le
  · exact (mul_le_mul_of_nonneg_left ker S.aux_lt_lem_1261.le).trans_eq bound

end aux_sym_4249.AuxNs4096.AuxNs5507
