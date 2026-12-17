import Proofs.IntermediateField.IntermediateFieldMatrixDetLe9
import Proofs.Matrix.MatrixLinearMapRingHomMem2

set_option autoImplicit false
set_option linter.all false
set_option maxSynthPendingDepth 3
noncomputable section
namespace aux_sym_6671.aux_sym_3000.aux_sym_2295
open Matrix aux_sym_6671.L aux_sym_6671.aux_sym_4702 aux_sym_6671.aux_sym_4702.aux_sym_6157
open aux_sym_6671.aux_sym_3000.Q (aux_lem_24486)
open aux_sym_6671.LT.A (B)
open aux_sym_6671.aux_sym_2902 (aux_sym_9930 aux_sym_3395 aux_eq_lem_11509 aux_sym_8701)
open aux_sym_6671.AuxNs6498 (finrankDef_2 aux_decl_38)
open aux_sym_6671.Top.AuxNs5526 (linear_map_eq_of_matrix_lem_2)
variable {Φ : ℕ → ℕ} {S : aux_sym_10109}
theorem aux_lem_24215 (aux_sym_2 : aux_sym_4729.M.aux_sym_6966 Φ) {D : AuxStruct54} {R : ℕ} (s : aux_sym_4729.aux_sym_2788 D R) :
    ∃ E, aux_sym_9224 D E ∧ (∀ x, auxDef_8242 D x ↔ E *ᵥ x = x) ∧ aux_sym_4729.M.aux_sym_10112 (Φ R) fun _ v => ∀ i j, E i j ∈ v.V := by
  obtain ⟨e, aux_sym_1889⟩ := aux_sym_2962.AuxNs4467.ex D
  obtain ⟨sq, aux_sym_10896, -⟩ := aux_sym_2962.AuxNs4467.aux_sym_8116 D e aux_sym_1889
  let r := Complex.ofRealHom.mapMatrix (m := Fin D.n)
  have aux_sym_4538 : ∀ y, r e *ᵥ aux_sym_135 y = aux_sym_135 (e *ᵥ y) := fun y => (eq_of_matrix_lem_759 e y).symm
  replace aux_sym_10896 : ∀ x, r e * ad D.L ℂ x = ad D.L ℂ (r e *ᵥ x) ∧ ad D.L ℂ x * r e = ad D.L ℂ (r e *ᵥ x) := aux_sym_10896
  refine ⟨1 - r e, ⟨by rw [sub_mul, one_mul, mul_sub, mul_one, ← map_mul, sq, sub_self, sub_zero], fun x => by
    rw [sub_mul, mul_sub, sub_mulVec, aux_sym_6328, (aux_sym_10896 x).1, (aux_sym_10896 x).2, one_mul, mul_one, one_mulVec]; exact ⟨rfl, rfl⟩⟩, fun x => ?_,
    aux_sym_4729.M.of_prime_lem_76 (aux_sym_4729.M.aux_lem_13018 fun i => aux_sym_4729.M.aux_lem_13018 fun j => aux_sym_4729.M.aux_mem_lem_838 ((aux_sym_2 D R e s aux_sym_1889).1 i j)) fun p v _ h i j =>
      sub_mem (complex_mem_of_subring_lem_3 v.V.toSubring i j) (h i j)⟩
  rw [sub_mulVec, one_mulVec, sub_eq_self]
  refine ⟨fun h => aux_eq_zero_lem_300 D.mem (Matrix.ext_of_mulVec_single fun i => ?_), fun h y t => by
    rw [AuxStruct54.aux_sym_905, ← aux_sym_1889.1 y t, ← aux_sym_4538, ← (aux_sym_10896 _).2, ← mulVec_mulVec, h, mulVec_zero]⟩
  rw [← (aux_sym_10896 x).2, ← mulVec_mulVec, show (Pi.single i 1 : aux_sym_3583 D.n ℂ) = aux_sym_135 (Pi.single i 1) from
    funext fun s => by by_cases q : s = i <;> simp [aux_sym_135, q], aux_sym_4538, zero_mulVec]
  exact Submodule.span_le (p := LinearMap.ker (((B D.L x).restrictScalars ℝ) ∘ₗ (Algebra.linearMap ℝ ℂ).compLeft (Fin D.n))).2
    (fun y t => (aux_eq_lem_10312 _ _).trans (neg_eq_zero.2 (h y t))) (aux_sym_1889.2 _).1
theorem aux_lem_13140 (g : aux_sym_4729.AuxStruct114 Φ) (pc : aux_sym_2902.aux_sym_5976) (aux_sym_10256 : F.aux_sym_3740) (aux_sym_1771 : aux_sym_2902.aux_sym_9258) (aux_sym_1168 : aux_sym_10087) (aux_sym_3939 : aux_sym_4729.M.AuxNs3461 Φ) (aux_sym_3081 : aux_sym_4729.M.AuxNs3633 Φ S) (aux_sym_2 : aux_sym_4729.M.aux_sym_6966 Φ)
    (aux_sym_10007 : aux_sym_4729.M.aux_sym_8992 Φ) (sub : aux_sym_4729.M.auxDef_4967 Φ) (rc : aux_sym_4729.M.auxDef_8432 Φ S) (aux_sym_6427 : aux_sym_4729.M.auxDef_14125 Φ S) : aux_sym_4729.M.auxDef_3463 (aux_sym_4729.aux_sym_8270 Φ) S := by
  rintro D C c 𝔱 R - aux_sym_8675
  have ch := g.aux_sym_78 aux_sym_8675.1.1
  have nR : D.n ≤ R := aux_sym_8675.1.2.1.1
  have b := aux_sym_8675.2.1
  obtain ⟨d, d1, d0, G⟩ := aux_sym_10007 D c 𝔱 R aux_sym_8675
  obtain ⟨E, ce, kl, aux_sym_5086⟩ := aux_lem_24215 aux_sym_2 aux_sym_8675.1
  choose D₁ h_step_7904 φ z l s _ using fun U : {U // finrankDef_2 c 𝔱 U} => sub D c 𝔱 R aux_sym_8675 U U.2
  have mk := aux_sym_4729.M.aux_lem_13018 fun U => aux_sym_4729.M.of_prime_lem_76 (aux_sym_3939.aux_decl_371 (Φ (Φ R))) (fun p v _ h σ t =>
    (aux_sym_3081 (D₁ U) _ 3 (Φ R) (s U).1 aux_sym_4729.M.aux_sym_862 (aux_sym_1168 _ _ _ (l U).one.1.1).1 (s U).2.2.1 σ (h σ t)).2.1) le_rfl
  have r := fun U => rc _ _ _ _ (l U).one.1 rfl (s U)
  have o : aux_sym_10576 D.L (1 : aux_sym_5046 D.n ℚ) ∧ ∀ a, aux_sym_8701 D c a → aux_decl_38 1 *ᵥ LT.A.aux_decl_38 a = LT.A.aux_decl_38 a := ⟨fun x => by simp, fun a _ => by rw [aux_eq_lem_8533, one_mulVec]⟩
  have a := aux_sym_4729.M.aux_lem_22987 (aux_sym_4729.M.aux_lem_22987 mk aux_sym_5086) (aux_sym_4729.M.aux_lem_22987 (aux_sym_4729.M.coprime_lem_3 d0) (aux_sym_4729.M.coprime_lem_3 three_pos))
  refine ⟨⟨aux_sym_4729.M.of_prime_lem_76 (aux_sym_4729.M.aux_lem_22987 (aux_sym_4729.M.aux_lem_22987 a (aux_sym_4729.M.aux_lem_24926 (aux_sym_4729.M.aux_mem_lem_972 g (Φ R) D.n d0))) (aux_sym_4729.M.aux_lem_13018 fun U => (r U).1))
      (fun p v hp ⟨⟨⟨⟨mk, aux_sym_5086⟩, dp, _⟩, al⟩, h⟩ M aux_sym_2996 σ u F m => aux_sym_4870 hp b G dp m ce kl aux_sym_5086 o.1 o.2 (mul_pos aux_sym_2996.1 d0) fun U t => ?_) (by omega),
    aux_sym_4729.M.of_prime_lem_42 (aux_sym_4729.M.aux_lem_18178 (aux_sym_4729.M.aux_lem_18178 (aux_sym_4729.M.aux_lem_25320 fun U => (r U).2) (aux_sym_4729.M.aux_lem_12906 (Φ (Φ R)))) (aux_sym_4729.M.aux_lem_27277 a))
      (fun p v hp ⟨⟨h, sp⟩, ⟨mk, aux_sym_5086⟩, dp, aux_sym_838⟩ M j aux_sym_3979 => ?_) (by omega)⟩,
    aux_sym_4729.M.of_prime_lem_42 (aux_sym_4729.M.aux_lem_18178 (aux_sym_4729.M.aux_lem_25320 fun U => aux_sym_6427 _ _ _ _ (l U).one.1 rfl (s U)) (aux_sym_4729.M.aux_lem_27277 a))
      (fun p v hp ⟨h, ⟨mk, _⟩, dp, _⟩ σ u π F m e => aux_sym_1403 hp b G dp m ?_ fun U t => ?_) (by omega)⟩
  · obtain ⟨u₁, m₁⟩ := mk ⟨U, t⟩ σ (.inl F)
    exact ⟨_, _, _, _, 1, _, l ⟨U, t⟩, by simp, aux_lem_1928 (l _) aux_sym_10256 aux_sym_1771 pc m₁ m (by simpa using ⟨aux_sym_2996.1, d0⟩), h _ _ (aux_sym_7446 hp (by
      simpa using LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.1 (linear_map_eq_of_matrix_lem_2 (l ⟨U, t⟩).aux_sym_4565.2.1))) (aux_lem_24486 aux_sym_2996 al)) σ u₁ F m₁⟩
  · have M0 := mul_pos (Nat.pos_of_ne_zero (n := M) (by rintro rfl; exact hp.one_lt.ne' (by simpa using aux_sym_3979))) d0
    have aux_sym_3759 := mul_pos M0 (pow_pos hp.pos j)
    refine ⟨fun σ u F m => aux_sym_4870 hp b G dp m ce kl aux_sym_5086 o.1 o.2 M0 fun U t => ?_, fun δ ty σ u F m =>
      aux_sym_4870 hp b G dp m ce kl aux_sym_5086 ty.1.choose_spec.2.1.1 (fun _ => aux_lem_2095 hp aux_sym_838 b ty) M0 fun U t => ?_⟩
    · obtain ⟨u₁, m₁⟩ := mk ⟨U, t⟩ σ (.inl F)
      exact ⟨_, _, _, _, 1, _, l ⟨U, t⟩, by simp, aux_lem_1928 (l _) aux_sym_10256 aux_sym_1771 pc m₁ m aux_sym_3759, (h ⟨U, t⟩ _ j (aux_sym_3979.mul_left dp)).1 σ u₁ F m₁⟩
    · obtain ⟨u₁, m₁⟩ := mk ⟨U, t⟩ σ (.inr ⟨sp, F⟩)
      obtain ⟨δ₁, t₁, e⟩ := aux_sym_81 (l ⟨U, t⟩) ty
      exact ⟨_, _, _, _, δ₁, _, l ⟨U, t⟩, e, aux_lem_1928 (l _) aux_sym_10256 aux_sym_1771 pc m₁ m aux_sym_3759, (h ⟨U, t⟩ _ j (aux_sym_3979.mul_left dp)).2 δ₁ t₁ σ u₁ F m₁⟩
  · have : π ≠ 0 := by
      rintro rfl
      exact hp.ne_zero (by simpa [Nat.sub_ne_zero_of_lt hp.one_lt] using e)
    rw [div_mul_div_cancel₀ this, div_self ((map_ne_zero σ).2 this)]
  · obtain ⟨u₁, m₁⟩ := mk ⟨U, t⟩ σ (.inl F)
    exact ⟨_, _, _, _, _, l ⟨U, t⟩, aux_lem_1928 (l _) aux_sym_10256 aux_sym_1771 pc m₁ m hp.pos, h _ σ u₁ π F m₁ e⟩

end aux_sym_6671.aux_sym_3000.aux_sym_2295
