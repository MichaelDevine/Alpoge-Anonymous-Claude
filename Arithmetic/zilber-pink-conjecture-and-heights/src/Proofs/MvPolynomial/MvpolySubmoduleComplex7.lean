import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly164
import Proofs.MvPolynomial.MvpolyPolyMatrix168
import Proofs.Scheme.SchemeSubmoduleFinset2
import Proofs.Matrix.MatrixTraceSubmodule20

set_option autoImplicit false
noncomputable section
namespace aux_sym_2832.aux_sym_5475
open aux_sym_9078 aux_sym_9078.aux_sym_5475
theorem _root_.AuxNs5269.aux_decl_61 {aux_sym_6518 : ℕ} (r : AuxNs5479) (e : Ext) (go : auxDef_13305 aux_sym_6518) : auxDef_4621 aux_sym_6518 :=
  have aux_sym_2683 : mvpolyIdealComplexDef_47 := r.aux_sym_2683
  have aux_sym_8470 : auxDef_63 := r.aux_sym_8470 e.aux_sym_9446 e.fld_704
  have aux_sym_1198 : convexComplexDef := r.aux_sym_1198
  have aux_sym_8203 : complexDerivOptionDef := r.aux_sym_8203 e.hL2 e.fld_164 e.fld_558 e.aux_sym_8447 e.fld_1691 e.fld_2553 e.aux_sym_9596 e.aux_sym_7773 aux_sym_1198 aux_sym_2683 aux_sym_8470
  have aux_sym_2663 : auxDef_692 := r.aux_sym_2663
  have aux_sym_4320 : mvpolySubgroupComplexDef_21 := r.aux_sym_4320 e.fld_2553 e.fld_1353
  have aux_sym_796 : auxDef_4220 := r.aux_sym_796 e.fld_2787
  have aux_sym_6172 : mvpolySubgroupComplexDef_11 := r.aux_sym_6172 e.fld_2553 e.fld_2787 aux_sym_4320 aux_sym_796
  have aux_sym_8486 : complexDerivDef_11 := r.aux_sym_8486 e.fld_844 e.aux_sym_9013 e.aux_sym_10307 e.fld_2248 e.aux_sym_2568 e.aux_sym_4641 e.aux_sym_9959 aux_sym_2663 aux_sym_6172
  have aux_sym_6820 : complexOptionDef_9 := r.aux_sym_6820
  have aux_sym_8222 : auxDef_9550 := r.aux_sym_8222 e.aux_sym_2373 e.aux_sym_10307 e.aux_sym_4641
  have aux_sym_1007 : normDef_12 := r.aux_sym_1007 e.fld_1932 e.hJ2 e.fld_2553
  have aux_sym_2942 : complexNormDef_22 := r.aux_sym_2942 e.hJ1 e.hJ2 e.aux_sym_9446 e.fld_696
  have aux_sym_4455 : auxDef_10099 := r.aux_sym_4455 e.fld_558 aux_sym_2942
  have aux_sym_609 : subalgebraComplexDerivDef_3 := r.aux_sym_609 e.fld_704 aux_sym_1198 aux_sym_8470 aux_sym_1007 aux_sym_4455 aux_sym_8486
  have aux_sym_8273 : auxDef_802 := r.aux_sym_8273 e.aux_sym_5275 e.aux_sym_4777 e.aux_sym_682 e.aux_sym_7013
  have aux_sym_6324 : aux_sym_6474 := r.aux_sym_6324 e.hL2 e.fld_164 e.fld_558 e.fld_2553 e.fld_2855 e.fld_704 e.aux_sym_9596 aux_sym_8470 aux_sym_8273
  have h_step_5972 : detComplexDerivDef_10 := aux_lem_6087 e.fld_2553 e.fld_2855 e.aux_sym_6804
  have aux_sym_10100 : complexDef_612 := r.aux_sym_10100 e.aux_sym_6804 aux_sym_6820
  aux_lem_16584 go e.fld_704 e.aux_sym_9596 e.aux_sym_721 aux_sym_8470 aux_sym_8203 aux_sym_609 aux_sym_8273 aux_sym_6324 h_step_5972 aux_sym_10100 aux_sym_8222
end aux_sym_2832.aux_sym_5475
namespace AuxNs5269
open MvPolynomial AuxNs893 Filter
open aux_sym_9078.aux_sym_3096 (aux_sym_4958)
variable {k : ℕ}
theorem aux_lem_28519 (l : aux_sym_2832.aux_sym_3875) (h : ∀ g, AuxNs873 k g (aux_sym_2832.aux_sym_7288.numberFieldFinrankDef_75 g)) : numberFieldFinrankDef_112 k := fun g => AuxNs873.mono (h g) fun _ _ h r => (h r).imp fun _ h T k _ y p =>
  (h T k y p).elim fun N u => ⟨_, N, (aux_sym_2832.aux_sym_7288.aux_le_lem_5655 l aux_sym_2832.aux_sym_7288.aux_lem_21913 p.1).1, le_rfl, u⟩
theorem aux_lem_3049 (h : auxDef_4151) (hk : 8 ≤ k) : auxDef_3423 k := fun g M l r => by
  obtain ⟨c, -, h⟩ := h g M (l.mono hk le_rfl) r (aux_sym_3620.E 95 M + (g + r)) ⟨Nat.le_add_right _ _, Nat.le_add_left _ _⟩
  refine ⟨c, fun A a => ⟨_, fun 𝔲 T T' k _ y y' s p p' => by
    simpa only [and_true, true_and] using h A a (_ + ⌈A⌉₊) (Nat.le_add_right _ _)
      ((Nat.le_ceil A).trans (Nat.cast_le.2 (Nat.le_add_left _ _))) 𝔲 T T' k y y' s p p'⟩⟩
theorem eventually_filter_of_mvpoly_lem {σ : Type} (f : MvPolynomial σ ℤ) : ∀ᶠ b in atTop, aux_sym_4958 f b (2 ^ b) := by
  have up : ∀ {P : ℕ → Prop}, (∀ᶠ b in atTop, P (b + 1)) → ∀ᶠ b in atTop, P b := fun h => by
    rwa [← map_add_atTop_eq_nat 1, eventually_map]
  induction f using MvPolynomial.induction_on with
  | C a =>
    filter_upwards [eventually_ge_atTop a.natAbs] with b hb t ρ h _
    have : |(a : ℝ)| ≤ 2 ^ b := by
      rw [← Int.cast_abs, ← Nat.cast_natAbs]; exact_mod_cast hb.trans Nat.lt_two_pow_self.le
    simpa using this.trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ h))
  | add p q hp hq =>
    refine up ?_
    filter_upwards [hp, hq] with b hp hq t ρ h u
    have : 0 ≤ (2 : ℝ) ^ b * ρ ^ b := by positivity
    rw [map_add, pow_succ, pow_succ]
    nlinarith [norm_add_le (aeval t p) (aeval t q), hp t ρ h u, hq t ρ h u]
  | mul_X p i hp =>
    refine up ?_
    filter_upwards [hp] with b hp t ρ h u
    have : 0 ≤ (2 : ℝ) ^ b * ρ ^ b := by positivity
    rw [map_mul, aeval_X, norm_mul, pow_succ, pow_succ]
    nlinarith [mul_le_mul (hp t ρ h u) (u i) (norm_nonneg _) this]
theorem eventually_filter_lem_17 {g r M : ℕ} {𝔲 : aux_sym_2832.Sub r} (D : aux_sym_2832.AuxNs462 g r M 𝔲) : ∀ᶠ R in atTop, AuxNs2627 D R := by
  obtain ⟨N, h⟩ := aux_sym_2832.aux_sym_6390.exists_of_matrix_submodule_lem_2 𝔲
  filter_upwards [eventually_ge_atTop (aux_sym_3620.E 95 M), eventually_ge_atTop (g + r), eventually_ge_atTop D.n,
    eventually_all.2 fun i => eventually_ge_atTop (D.α i).degree, eventually_ge_atTop N] with R a b c d e
  exact ⟨⟨a, b⟩, c, d, h.trans (Submodule.span_mono fun _ ⟨a, B, b, c⟩ => ⟨a, B, fun i j => (b i j).trans (Nat.cast_le.2 e), c⟩)⟩
theorem aux_sym_6233 (h : auxDef_2190) (hk : 7 ≤ k) : numberFieldMvpolyFinrankDef_86 k := fun g M l r 𝔲 D μ _ 𝒢 hG => by
  let e := Fintype.equivFin μ
  obtain ⟨R, aux_sym_8806, le, aux_sym_6886⟩ := ((eventually_filter_lem_17 D).and ((eventually_ge_atTop (Fintype.card μ)).and
    ((eventually_all_finset 𝒢).2 fun F _ => eventually_filter_of_mvpoly_lem (rename (Sum.map e id) F)))).exists
  refine ⟨aux_sym_3620.E 30 R, fun k k₁ _ _ a V hV T hT y t a1 a2 a3 aux_sym_6438 aux_sym_6135 aux_sym_1912 => ?_⟩
  have aux_sym_10544 : V = AuxNs473 (aux_sym_2832.aux_sym_10858 g r) D.θ (rename (Sum.map e id) '' 𝒢) fun i => (a (e.symm i) : ℂ) := by
    refine hV.trans (Set.ext fun p => and_congr_right fun _ => ?_)
    have : Sum.elim (fun i => (a (e.symm i) : ℂ)) (D.θ p) ∘ Sum.map e id = Sum.elim (fun i => (a i : ℂ)) (D.θ p) :=
      funext fun i => by cases i <;> simp
    exact (Set.forall_mem_image.trans (forall₂_congr fun F _ => by rw [aeval_rename, this])).symm
  have aux_sym_8600 : aux_sym_2832.aux_sym_7288.ht (a ∘ e.symm) = aux_sym_2832.aux_sym_7288.ht a := congrArg (· / _) (e.symm.sum_comp fun i => Height.logHeight₁ (a i))
  refine aux_sym_8600 ▸ h g M (l.mono hk le_rfl) r 𝔲 D R aux_sym_8806 _ le _ ?_ k k₁ (a ∘ e.symm) T (aux_sym_10544 ▸ hT) y t a1 a2 a3 aux_sym_6438 (aux_sym_10544 ▸ aux_sym_6135) aux_sym_1912
  rintro _ ⟨F, u, rfl⟩
  refine ⟨aux_sym_6886 F u, (hG F u).imp fun n w d hd => ?_⟩
  obtain ⟨v, rfl, aux_sym_6589⟩ := coeff_rename_ne_zero _ _ _ hd
  rw [← w aux_sym_6589, Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum_mapDomain_index (by simp) (by simp [add_mul])]
  exact Finsupp.sum_congr fun i _ => by cases i <;> rfl
end AuxNs5269
