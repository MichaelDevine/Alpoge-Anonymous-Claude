module

public import Proofs.CoreArithmetic.CoreArithmeticNs3410MatrixLinearNs100Part2

@[expose] public section

open Finset
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs3410

open Algebra

variable {M L : Type*} [AddCommMonoid M] [Fintype L] {w : L → ℝ} {B : AddSubmonoid (M × ℝ)}

theorem combinatorics_graph_eq_of_sum_lem_48 (hw : ∀ ℓ, 0 < w ℓ) {t : L → ℝ} {r : ℝ} (hle : ∀ ℓ, t ℓ ≤ r)
    (IsSumExistsPred28 : (∑ ℓ, w ℓ) * r ≤ ∑ ℓ, w ℓ * t ℓ) (ℓ : L) : t ℓ = r := by
  refine (hle ℓ).antisymm (not_lt.1 fun h => (not_lt.2 IsSumExistsPred28) ?_)
  rw [sum_mul]
  exact sum_lt_sum (fun i _ => mul_le_mul_of_nonneg_left (hle i) (hw i).le)
    ⟨ℓ, mem_univ _, mul_lt_mul_of_pos_left h (hw ℓ)⟩

theorem sum_le_lem_966 (hw : ∀ ℓ, 0 < w ℓ) (q : L → M → ℝ)
    (hsub : ∀ ℓ a b, q ℓ (a + b) ≤ q ℓ a + q ℓ b)
    (h_le_hyp_15274 : ∀ ℓ a, 2 * q ℓ a ≤ q ℓ (a + a)) (polynomial_rings_le_of_mvpoly_poly_lem_152 : ∀ ℓ b, ∃ r, ∀ u, q ℓ u + r ≤ q ℓ (b + u))
    (hB : ∀ x ∈ B, x.2 ≤ ∑ ℓ, w ℓ * q ℓ x.1) :
    ∃ Δ : L → M →+ ℝ, (∀ ℓ a b c, MatrixLinearNs100 (q ℓ) a b c → Δ ℓ a ≤ Δ ℓ b + c) ∧
      ∀ x ∈ B, x.2 ≤ ∑ ℓ, w ℓ * Δ ℓ x.1 := by
  classical
  choose p hp hrel hqp using fun ℓ => core_arithmetic_le_lem_2054 (hsub ℓ) (h_le_hyp_15274 ℓ) (polynomial_rings_le_of_mvpoly_poly_lem_152 ℓ)
  have hp0 : ∀ ℓ, p ℓ 0 = 0 := fun ℓ =>
    (by simpa using hrel ℓ 0 0 0 (MatrixLinearNs100.core_arithmetic_eq_lem_114 _ 0) : p ℓ 0 ≤ 0).antisymm (hp ℓ).combinatorics_graph_le_lem_2100
  obtain ⟨f, hfP, hfB⟩ := combinatorics_graph_le_lem_2462 (p := fun ξ : L → GrothendieckAddGroup M =>
      ∑ ℓ, w ℓ * p ℓ (ξ ℓ))
    (fun ξ η => by
      rw [← sum_add_distrib]
      exact sum_le_sum fun ℓ _ => by
        rw [← mul_add]; exact mul_le_mul_of_nonneg_left (hp ℓ _ _) (hw ℓ).le)
    (by simp [hp0])
    ((AddMonoidHom.pi fun _ => GrothendieckAddGroup.of.comp (AddMonoidHom.fst M ℝ)).comp
      B.subtype) ((AddMonoidHom.snd M ℝ).comp B.subtype) fun s => by
      rw [← map_multiset_sum, ← map_multiset_sum]
      exact (hB _ s.sum.2).trans
        (sum_le_sum fun ℓ _ => mul_le_mul_of_nonneg_left (hqp ℓ _) (hw ℓ).le)
  have hf1 : ∀ ℓ ξ, (w ℓ)⁻¹ * f (Pi.single ℓ ξ) ≤ p ℓ ξ := fun ℓ ξ => by
    rw [inv_mul_le_iff₀ (hw ℓ)]
    refine (hfP _).trans_eq ?_
    rw [sum_eq_single ℓ (fun b _ hb => by simp [Pi.single_eq_of_ne hb, hp0]) (by simp),
      Pi.single_eq_same]
  refine ⟨fun ℓ => (AddMonoidHom.mulLeft (w ℓ)⁻¹).comp
    ((f.comp (AddMonoidHom.single _ ℓ)).comp GrothendieckAddGroup.of),
    fun ℓ a b c h => ?_, fun x hx => (hfB ⟨x, hx⟩).trans_eq ?_⟩
  · have := (hf1 ℓ _).trans (hrel ℓ a b c h)
    rw [Pi.single_sub, map_sub, mul_sub] at this
    exact sub_le_iff_le_add'.1 this
  · exact (congrArg f (univ_sum_single fun _ : L => GrothendieckAddGroup.of x.1).symm).trans
      ((map_sum f _ _).trans (sum_congr rfl fun ℓ _ => (mul_inv_cancel_left₀ (hw ℓ).ne' _).symm))

def combinatoricsGraphDef_202 (w : L → ℝ) (B : AddSubmonoid (M × ℝ)) (q : L → M → ℝ)
    (hsub : ∀ ℓ a b, q ℓ (a + b) ≤ q ℓ a + q ℓ b) (h0 : ∀ ℓ, q ℓ 0 = 0) : AddSubmonoid (M × ℝ) where
  carrier := {x | (x.1, (∑ ℓ, w ℓ) * x.2) ∈ B ∧ ∀ ℓ, q ℓ x.1 ≤ x.2}
  zero_mem' := ⟨by rw [Prod.snd_zero, mul_zero]; exact B.zero_mem, fun ℓ => (h0 ℓ).le⟩
  add_mem' := fun {x y} hx hy => ⟨by rw [Prod.snd_add, mul_add]; exact B.add_mem hx.1 hy.1,
    fun ℓ => (hsub ℓ _ _).trans (add_le_add (hx.2 ℓ) (hy.2 ℓ))⟩

theorem sum_le_lem_858 (hw : ∀ ℓ, 0 < w ℓ) {q : L → M → ℝ} (hsub : ∀ ℓ a b, q ℓ (a + b) ≤ q ℓ a + q ℓ b)
    {X : AddSubmonoid (M × ℝ)} (hX : ∀ x ∈ X, (x.1, (∑ ℓ, w ℓ) * x.2) ∈ B ∧ ∀ ℓ, q ℓ x.1 ≤ x.2)
    (hB : ∀ x ∈ B, x.2 ≤ ∑ ℓ, w ℓ * q ℓ x.1) : ∀ x ∈ B, x.2 ≤ ∑ ℓ, w ℓ * artin_galois_exists_of_submodule_lem X (q ℓ) x.1 := by
  classical
  intro x hx
  have : Nonempty X := ⟨0⟩
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have h1 : 0 < ∑ ℓ, w ℓ + 1 := by linarith [sum_nonneg fun ℓ (_ : ℓ ∈ univ) => (hw ℓ).le]
  have h2 := div_mul_cancel₀ ε h1.ne'
  have h3 := div_pos hε h1
  choose d hd using fun ℓ => exists_lt_of_ciInf_lt (lt_add_of_pos_right (artin_galois_exists_of_submodule_lem X (q ℓ) x.1) h3)
  obtain ⟨D, hD⟩ : ∃ D, D = ∑ ℓ, (d ℓ : M × ℝ) := ⟨_, rfl⟩
  have hq : ∀ ℓ, q ℓ (x.1 + D.1) ≤ q ℓ (x.1 + (d ℓ).1.1) - (d ℓ).1.2 + D.2 := fun ℓ => by
    have := (hX _ (X.sum_mem fun val_fld_2370 (_ : val_fld_2370 ∈ univ.erase ℓ) => (d val_fld_2370).2)).2 ℓ
    have := hsub ℓ (x.1 + (d ℓ).1.1) (∑ val_fld_2370 ∈ univ.erase ℓ, (d val_fld_2370 : M × ℝ)).1
    rw [hD, ← add_sum_erase _ _ (mem_univ ℓ), Prod.fst_add, Prod.snd_add, ← add_assoc]
    linarith
  have hz := hB _ (B.add_mem hx (hX D (hD ▸ X.sum_mem fun ℓ _ => (d ℓ).2)).1)
  simp only [Prod.fst_add, Prod.snd_add] at hz
  have : ∑ ℓ, w ℓ * q ℓ (x.1 + D.1) ≤
      ∑ ℓ, w ℓ * artin_galois_exists_of_submodule_lem X (q ℓ) x.1 + (ε / (∑ ℓ, w ℓ + 1) + D.2) * ∑ ℓ, w ℓ := by
    rw [mul_sum, ← sum_add_distrib]
    exact sum_le_sum fun ℓ _ => by nlinarith [hq ℓ, hd ℓ, hw ℓ]
  linarith

theorem sum_le_lem_94 (hw : ∀ ℓ, 0 < w ℓ) (q : L → M → ℝ)
    (hsub : ∀ ℓ a b, q ℓ (a + b) ≤ q ℓ a + q ℓ b)
    (h_le_hyp_15274 : ∀ ℓ a, q ℓ (a + a) = 2 * q ℓ a)
    (polynomial_rings_le_of_mvpoly_poly_lem_152 : ∀ a, ∃ d r, (d, (∑ ℓ, w ℓ) * r) ∈ B ∧ (∀ ℓ, q ℓ d ≤ r) ∧ ∀ ℓ, MatrixLinearNs100 (q ℓ) d a 0)
    (hB : ∀ x ∈ B, x.2 ≤ ∑ ℓ, w ℓ * q ℓ x.1) :
    ∃ Δ : L → M →+ ℝ, (∀ ℓ a b c, MatrixLinearNs100 (q ℓ) a b c → Δ ℓ a ≤ Δ ℓ b + c) ∧
      ∀ x ∈ B, x.2 ≤ ∑ ℓ, w ℓ * Δ ℓ x.1 := by
  have h0 : ∀ ℓ, q ℓ 0 = 0 := fun ℓ => by have := h_le_hyp_15274 ℓ 0; rw [add_zero] at this; linarith
  let X := combinatoricsGraphDef_202 w B q hsub h0
  have hmem : ∀ x, x ∈ X ↔ (x.1, (∑ ℓ, w ℓ) * x.2) ∈ B ∧ ∀ ℓ, q ℓ x.1 ≤ x.2 :=
    fun _ => Iff.rfl
  have hb : ∀ ℓ a, BddBelow (Set.range fun y : X => q ℓ (a + y.1.1) - y.1.2) := fun ℓ a => by
    obtain ⟨d, r, h_step_hyp_38314, h_diff_hyp_96, hrel⟩ := polynomial_rings_le_of_mvpoly_poly_lem_152 a
    refine ⟨r, ?_⟩
    rintro _ ⟨y, rfl⟩
    have h := (hmem _).1 (X.add_mem ((hmem (d, r)).2 ⟨h_step_hyp_38314, h_diff_hyp_96⟩) y.2)
    have := combinatorics_graph_eq_of_sum_lem_48 hw (t := fun ℓ => q ℓ _) h.2 (hB _ h.1) ℓ
    simp only [Prod.fst_add, Prod.snd_add] at this
    beta_reduce
    linarith [hrel ℓ y.1.1]
  obtain ⟨Δ, hΔ, h_step_hyp_16510⟩ := sum_le_lem_966 hw (fun ℓ => artin_galois_exists_of_submodule_lem X (q ℓ))
    (fun ℓ => core_arithmetic_le_lem_1200 (hb ℓ) (hsub ℓ))
    (fun ℓ => core_arithmetic_le_lem_4926 (hb ℓ) (hsub ℓ) (fun a => (h_le_hyp_15274 ℓ a).ge)
      fun x hx => ((hmem x).1 hx).2 ℓ) (fun ℓ b => by
        obtain ⟨d, r, h_step_hyp_38314, h_diff_hyp_96, hrel⟩ := polynomial_rings_le_of_mvpoly_poly_lem_152 b
        exact ⟨r, fun u => (core_arithmetic_le_lem_3162 (hb ℓ) ((hmem (d, r)).2 ⟨h_step_hyp_38314, h_diff_hyp_96⟩) u).trans
          ((MatrixLinearNs100.artin_galois_exists_of_submodule_lem (hb ℓ) (hrel ℓ) u).trans_eq (add_zero _))⟩)
    (sum_le_lem_858 hw hsub (fun x hx => (hmem x).1 hx) hB)
  exact ⟨Δ, fun ℓ a b c h => hΔ ℓ a b c (MatrixLinearNs100.artin_galois_exists_of_submodule_lem (hb ℓ) h), h_step_hyp_16510⟩

end PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs3410
