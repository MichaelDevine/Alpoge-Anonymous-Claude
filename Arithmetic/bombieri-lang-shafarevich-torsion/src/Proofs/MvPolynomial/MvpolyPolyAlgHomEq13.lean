import Proofs.MvPolynomial.MvpolyAlgHomComplex8
import Proofs.IntermediateField.IntermediateFieldMvpolyPolyLe4
import Proofs.MvPolynomial.MvpolyPolyAlgHomEq4

open MvPolynomial aux_sym_5167 aux_sym_5167.AuxNs5459

namespace aux_sym_7646
namespace AuxNs5845

theorem aux_sym_822 {p : ℕ} (S : Polynomial (MvPolynomial (Fin p) ℂ)) : aux_sym_4501 S = S := Polynomial.ext fun i => (Polynomial.coeff_map _ i).trans (map_id _)

theorem aux_sym_10741 {p m : ℕ} (Z : aux_sym_280 p) (S : Fin m → Polynomial (MvPolynomial (Fin p) ℂ)) :
    ∃ (B : ℝ) (c : ℕ), ∀ q ∈ Z.aux_sym_8060, ∀ i, ‖(S i).eval₂ (eval q.1) q.2‖ ≤ B * (1 + aux_sym_1914 q.1) ^ c := by
  have r : ∀ q : Z.aux_sym_8060, 1 ≤ (fun q : Z.aux_sym_8060 => 1 + aux_sym_1914 q.1.1) q := fun q => le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have g : ∀ i, AuxNs5979.AuxStruct114 (fun q : Z.aux_sym_8060 => 1 + aux_sym_1914 q.1.1) fun q => ‖(S i).eval₂ (eval q.1.1) q.1.2‖ := fun i =>
    AuxNs5979.norm_eval_of_mvpoly_lem (ξ := fun q : Z.aux_sym_8060 => q.1.1) (t := fun q : Z.aux_sym_8060 => q.1.2) r (fun q => norm_le_of_complex_lem_86 q.1.1) Z.monic (fun q => q.2.1) (S i)
  obtain ⟨B, c, -, aux_sym_8744⟩ := AuxNs5979.AuxStruct114.aux_sym_39 (f := fun i (q : Z.aux_sym_8060) => ‖(S i).eval₂ (eval q.1.1) q.1.2‖) r Finset.univ g
  refine ⟨B, c, fun q hq i => le_trans ?_ (aux_sym_8744 ⟨q, hq⟩)⟩
  exact Finset.single_le_sum (f := fun i => ‖(S i).eval₂ (eval q.1) q.2‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ i)

theorem aux_decl_135 (z : aux_decl_844) : derivationSubalgebraComplexDef fun E _ _ p _ A τ _ _ y => ∀ g₀ : E, ∃ (t : E) (Z : aux_sym_280 p) (R : Subalgebra ℂ E) (_ : A ≤ R) (ev : AuxStruct22 p × ℂ → R →ₐ[ℂ] ℂ),
    auxDef_7241 (fun i => (τ i : E)) t Z.eqn = 0 ∧ g₀ ∈ R ∧ (∀ i, ∃ S, auxDef_7241 (k := ℂ) (fun i => (τ i : E)) t S = aeval (fun i => (τ i : E)) Z.aux_sym_8326 * y i) ∧
      (∀ S, ∃ hS : auxDef_7241 (fun i => (τ i : E)) t S ∈ R, ∀ q ∈ Z.aux_sym_8060, ev q ⟨_, hS⟩ = aux_sym_636 S q) ∧
      ∀ U σ, Z.auxDef_2664 U σ → ∀ a, AnalyticOnNhd ℂ (fun w => ev (w, σ w) a) U := by
  intro E _ _ p m A τ δ₀ δ y aux_sym_8407 aux_sym_6691 aux_sym_5404 g₀
  have := aux_sym_6691.aux_sym_4111
  obtain ⟨x, x0, x1, aux_sym_9368⟩ := AuxNs5979.aux_decl_200 (π := aeval fun i => (y i : E)) (aux_sym_53 aux_sym_6691.gen)
  have du : ∀ i j, δ i (τ j) = if i = j then 1 else 0 := fun i j => Subtype.ext (by
    rw [aux_sym_5404, aux_sym_8407.dual]
    split_ifs <;> simp)
  obtain ⟨t, Δ, Z, R, h, ev, ⟨hd, ⟨Q, hQ, -, aux_sym_3308⟩, -⟩, hu, aux_sym_398, sh⟩ := z.aux_sym_1781 ℂ E (Option (Fin m)) p A τ δ (fun i => (τ i : E))
    (fun o => o.elim g₀ fun i => (y i : E)) ⟨⟨m, x, x0, x1, aux_sym_9368⟩⟩ (Subalgebra.fg_def.2 ⟨_, Set.finite_range _, aux_sym_6691.gen.symm⟩) aux_sym_8407.basis du (fun i => ⟨δ₀ i, aux_sym_5404 i⟩) aux_sym_8407.basis
  have hd' : Δ = Z.aux_sym_8326 := (hd.trans (map_id Δ)).symm
  have hQ' : Q = Z.eqn := (hQ.trans (aux_sym_822 Q)).symm
  subst hd' hQ'
  simp only [aux_sym_822] at aux_sym_398
  exact ⟨t, Z, R, h, ev, (aux_sym_3308 Z.eqn).2 dvd_rfl, (hu none).1, fun i => (hu (some i)).2, aux_sym_398, fun U σ s => (sh U σ s).1⟩
end AuxNs5845
open AuxNs5845

theorem aux_lem_1690 : aux_decl_844 → auxDef_419 := by
  intro z E _ _ p m A τ δ₀ δ y aux_sym_8407 aux_sym_6691 aux_sym_5404 g₀ aux_sym_6713
  have := aux_sym_6691.aux_sym_4111
  obtain ⟨t, Z, R, h, ev, d1, d2, d3, aux_sym_5663, aux_sym_6133⟩ := aux_decl_135 z E p m A τ δ₀ δ y aux_sym_8407 aux_sym_6691 aux_sym_5404 (g₀ : E)⁻¹
  choose S hS using d3
  have h_step_1397 : aeval (fun i => (τ i : E)) Z.aux_sym_8326 ≠ 0 := (map_ne_zero_iff _ aux_sym_8407.basis.1).2 Z.aux_sym_2307
  obtain ⟨e, he, aux_sym_5336, ⟨g₁, g1, aux_sym_5555⟩, aux_sym_3657⟩ := aux_sym_216 (τ := τ) (y := y) (t := t) (Δ := Z.aux_sym_8326) (P := Z.eqn) (W := Z.aux_sym_8060) aux_sym_6691.gen (fun _ => Iff.rfl) h_step_1397 d1 h ev aux_sym_5663 S hS aux_sym_6713 d2
  obtain ⟨B, c, aux_sym_8744⟩ := aux_sym_10741 Z S
  refine ⟨Z, e, g₁, B, c, g1, fun q hq => ⟨(aux_sym_5336 q hq).1, fun i => ?_⟩, fun U σ s => ⟨s.1, fun a => ?_, fun w hw => (aux_sym_5336 (w, σ w) (s.2.2 w hw)).2.1⟩, aux_sym_5555, aux_sym_3657⟩
  · rw [← norm_mul, (aux_sym_5336 q hq).2.2 i]
    exact aux_sym_8744 q hq i
  · simp only [he]
    exact aux_sym_6133 U σ s (Subalgebra.inclusion h a)

end aux_sym_7646
