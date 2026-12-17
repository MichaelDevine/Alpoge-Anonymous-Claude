import Proofs.Matrix.MatrixSubmoduleLinearMap26
import Proofs.MvPolynomial.MvpolyMatrixSubmodule7
import Proofs.MvPolynomial.MvpolyMatrixComplex6

namespace AuxNs4304

open AuxNs2092.K

section
open AuxNs2092.K.aux_sym_6445 Matrix

variable {g M q : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {F : V (Fin g) → ℂ}

private theorem AuxNs6166.aux_lem_407 (h : AuxNs6166 M Ω q F) : AuxNs6166 M Ω q fun a => F (-a) := by
  obtain ⟨f, f₁, f₂⟩ := h.aux_sym_5811
  refine ⟨⟨fun z => f (-z), f₁.comp differentiable_id.neg, fun a => ?_⟩, fun l => funext fun a => ?_⟩
  · simp only [f₂, aux_eq_lem_3862, Prod.fst_neg, aux_eq_lem_16229, neg_dotProduct, dotProduct_neg, neg_neg]
  · rw [← congrFun (h.period (-l)) _, show (M : ℝ) • aux_sym_5846 (-l) = -((M : ℝ) • aux_sym_5846 l) by ext <;> simp [aux_sym_5846]]
    simp only [aux_sym_79, neg_add, aux_eq_lem_16444, aux_eq_lem_2536 _ (-a), ← aux_eq_lem_2536]

private theorem AuxNs6166.aux_eq_zero_lem_272 (h_step_54887 : aux_sym_4990 Ω) (hM : Even M) (M₀ : M ≠ 0) (h : AuxNs6166 M Ω q F) (q₀ : q ≠ 0)
    {a : V (Fin g)} (zero : ∀ n : ℕ, F (n • a) = 0) (n : ℤ) : F (n • a) = 0 := by
  obtain ⟨n, rfl | rfl⟩ := n.eq_nat_or_neg
  · simpa using zero n
  let J := ((q + q + (q + q)) * M ^ 2) ^ g
  obtain ⟨b, hb⟩ := Function.ne_iff.1 (aux_ne_zero_lem_1156 h_step_54887 hM M₀ ((J + n) • -a - J • a))
  have k := (h.aux_lem_2801 h_step_54887 (mul_one q ▸ (aux_lem_24613 h_step_54887 hM b).pow q) (J • a)).aux_eq_zero_lem_2131 h_step_54887 hM M₀
    (by omega) (a := -a) (fun i hi => by
      rw [smul_neg, neg_add_eq_sub, ← sub_nsmul a hi.le |>.trans (sub_eq_add_neg _ _).symm, zero, zero_mul]) (J + n)
  have e : (J + n) • -a + J • a = -(n : ℤ) • a := by
    rw [add_smul, neg_smul, natCast_zsmul, smul_neg, smul_neg]
    abel
  exact e ▸ (mul_eq_zero.1 k).resolve_right (pow_ne_zero q hb)

private theorem aux_ne_zero_lem_917 (h_step_54887 : aux_sym_4990 Ω) (hM : Even M) (M₀ : M ≠ 0) (q₀ : q ≠ 0) {H : AddSubgroup (V (Fin g))}
    (cut : ∀ y, (∀ F x, AuxNs6166 M Ω q F → (∀ h ∈ H, F (x + h) = 0) → F (x + y) = 0) → y ∈ H) :
    ∃ (p : _) (δ : ℕ), AuxNs5517 Ω p ∧ δ ≠ 0 ∧ (∀ x, p x ∈ H) ∧
      ∀ x ∈ H, ∃ l, δ • (x - p x) = (M : ℝ) • aux_sym_5846 l := by
  have q₁ : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.2 q₀
  have N₀ := mul_ne_zero q₀ M₀
  let H' := H.comap (DistribSMul.toAddMonoidHom _ ((q : ℝ)⁻¹ * 2⁻¹))
  have mem (a) : (2 * q : ℝ) • a ∈ H' ↔ a ∈ H := by
    change ((q : ℝ)⁻¹ * 2⁻¹) • (2 * q : ℝ) • a ∈ H ↔ _
    rw [← _root_.mul_inv_rev, inv_smul_smul₀ (mul_ne_zero two_ne_zero q₁)]
  obtain ⟨p, hp, range, index⟩ := aux_lem_4143 g (2 * (q * M)) Ω H' {G | AuxNs6166 _ Ω 1 G ∧ ∀ x ∈ H', G x = 0}
    h_step_54887 (even_two_mul _) (mul_ne_zero two_ne_zero N₀) (fun _ => And.left) fun y => ⟨fun hy G hG => hG.2 y hy,
      fun hy => cut _ fun F x hF z => by
        obtain ⟨u, u₀, hu⟩ := (AuxNs6166.aux_sym_226 (r := q) (sq q ▸ hF.pow q) q₀).aux_lem_28127 h_step_54887 (hM.mul_left q) N₀
          ((q : ℝ) • x) y
        simp only [smul_add, inv_smul_smul₀ q₁, smul_smul (q : ℝ)⁻¹ 2⁻¹, Pi.pow_apply] at hu
        exact pow_eq_zero_iff q₀ |>.1 (eq_zero_of_ne_zero_of_mul_right_eq_zero u₀
          (hy _ ⟨hu, fun a ha => mul_eq_zero_of_left ((pow_eq_zero_iff q₀).2 (z _ ha)) _⟩))⟩
  refine ⟨p, _, hp, (auxDef_1742 g (2 * (q * M)) ^ 2).factorial_ne_zero, fun x => ?_, fun x hx => ?_⟩
  · rw [← mem, ← map_smul]
    exact range _
  · refine (index _ ((mem x).2 hx)).imp fun l hl => smul_right_injective _ (mul_ne_zero two_ne_zero q₁) ?_
    rw [map_smul, ← smul_sub, smul_comm, Nat.cast_mul, Nat.cast_mul, ← mul_assoc _ (q : ℝ),
      mul_smul _ (M : ℝ)] at hl
    exact hl

end

private def auxDef_4145 {C : Type} [AddCommGroup C] (Z : Set C) (b : C) : AddSubgroup C where
  carrier := {y | ∀ c, (∀ n : ℤ, c + n • b ∈ Z) → c + y ∈ Z ∧ c - y ∈ Z}
  zero_mem' c h := by simpa using h 0
  neg_mem' {y} hy c h := by simpa [sub_eq_add_neg] using (hy c h).symm
  add_mem' {y y'} hy hy' c h := by
    have k (n : ℤ) := hy (c + n • b) fun m => by simpa only [add_assoc, ← add_smul] using h (n + m)
    rw [← add_assoc, ← sub_sub]
    exact ⟨(hy' _ fun n => add_right_comm c _ y ▸ (k n).1).1, (hy' _ fun n => add_sub_right_comm c _ y ▸ (k n).2).2⟩

theorem linear_map_iff_of_matrix_complex_lem {g M q : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} (h_step_54887 : aux_sym_4990 Ω) (hM : Even M) (M₀ : M ≠ 0)
    {S : Set (V (Fin g) → ℂ)} (hS : ∀ F ∈ S, AuxNs6166 M Ω q F) (q₀ : q ≠ 0) (ne : ∃ F ∈ S, F ≠ 0) {a : V (Fin g)}
    (zero : ∀ F ∈ S, ∀ n : ℕ, F (n • a) = 0) {C : Type} [AddCommGroup C] {j : V (Fin g) →+ C}
    (aux_sym_1139 : Function.Surjective j) (period : ∀ l, j ((M : ℝ) • aux_sym_5846 l) = 0) {Z : Set C}
    (aux_sym_5944 : ∀ x, j x ∈ Z ↔ ∀ F ∈ S, F x = 0) : ∃ (p : _) (δ : ℕ), AuxNs5517 Ω p ∧ p ≠ LinearMap.id ∧ δ ≠ 0 ∧
      (∀ l, ∃ l', δ • p (aux_sym_5846 l) = aux_sym_5846 l') ∧ (∃ x, δ • j a = j (p x)) ∧
      ∀ u : C ≃+ C, u (j a) = j a → (∀ y, u y ∈ Z ↔ y ∈ Z) → ∀ x, ∃ x', u (j (p x)) = j (p x') := by
  obtain ⟨p, δ, hp, δ₀, range, index⟩ := aux_ne_zero_lem_917 h_step_54887 hM M₀ q₀ (H := (auxDef_4145 Z (j a)).comap j)
    fun y hy c hc => by
      obtain ⟨x, rfl⟩ := aux_sym_1139 c
      rw [← map_add, ← map_sub, aux_sym_5944, aux_sym_5944]
      refine ⟨fun F hF => hy F x (hS F hF) fun h hh => (aux_sym_5944 _).1 (map_add j x h ▸ (hh _ hc).1) F hF, fun F hF => ?_⟩
      have k := hy _ (-x) (hS F hF).aux_lem_407 fun h hh => by
        rw [neg_add, neg_neg, ← sub_eq_add_neg]
        exact (aux_sym_5944 _).1 (map_sub j x h ▸ (hh _ hc).2) F hF
      rwa [neg_add, neg_neg, ← sub_eq_add_neg] at k
  have h_step_15897 {y} (hy : j y ∈ auxDef_4145 Z (j a)) : δ • j y = j (p (δ • y)) := by
    obtain ⟨l, hl⟩ := index y hy
    rw [← sub_eq_zero, map_nsmul, map_nsmul, ← smul_sub, ← map_sub, ← map_nsmul, hl, period]
  refine ⟨p, δ, hp, ?_, δ₀, fun l => ?_, ⟨_, h_step_15897 fun c h => ?_⟩, fun u aux_sym_692 h_step_17011 x => ?_⟩
  · rintro rfl
    obtain ⟨F, hF, F₀⟩ := ne
    refine F₀ (funext fun x => (aux_sym_5944 x).1 ?_ F hF)
    refine zero_add (j x) ▸ (range x 0 fun n => ?_).1
    rw [zero_add, ← map_zsmul, aux_sym_5944]
    exact fun G hG => (hS G hG).aux_eq_zero_lem_272 h_step_54887 hM M₀ q₀ (zero G hG) n
  · obtain ⟨l', hl⟩ := index ((M : ℝ) • aux_sym_5846 l) (by rw [AddSubgroup.mem_comap, period]; exact zero_mem _)
    rw [map_smul, ← smul_sub, smul_comm] at hl
    refine ⟨(δ : ℤ) • l + (-1 : ℤ) • l', ?_⟩
    rw [aux_sym_6445.aux_lem_8507, aux_sym_6445.aux_eq_lem_10001, aux_sym_6445.aux_eq_lem_10001, ← smul_right_injective _ (Nat.cast_ne_zero.2 M₀) hl]
    simp [smul_sub, Nat.cast_smul_eq_nsmul]
  · simpa [sub_eq_add_neg] using And.intro (h 1) (h (-1))
  · obtain ⟨y, hy⟩ := aux_sym_1139 (u (j (p ((δ : ℝ)⁻¹ • x))))
    refine ⟨δ • y, .trans ?_ (h_step_15897 fun c h => ?_)⟩
    · rw [hy, ← map_nsmul, ← map_nsmul, ← map_nsmul, ← Nat.cast_smul_eq_nsmul ℝ,
        smul_inv_smul₀ (Nat.cast_ne_zero.2 δ₀)]
    · obtain ⟨c, rfl⟩ := u.surjective c
      rw [hy, ← map_add, ← map_sub, h_step_17011, h_step_17011]
      exact range _ c fun n => (h_step_17011 _).1 (by rw [map_add, map_zsmul, aux_sym_692]; exact h n)

end AuxNs4304
