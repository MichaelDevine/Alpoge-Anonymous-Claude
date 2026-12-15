module

public import Proofs.WittSubspace.EffectiveFormMvpolyPolyPred106

@[expose] public section

noncomputable section
namespace Arithmetic2.CurveReduction.EffectiveForm
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial NumberField Module AbcStatement Arithmetic2.V.EffectiveForm
open Arithmetic2.WittSubspaceNs70 (discrLogAbsDef_6)
open Fintype (card)

private theorem discr_abs_le_lem_18 (F : Type) [Field F] [NumberField F] : 1 ≤ discrLogAbsDef_6 F := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  simpa [discrLogAbsDef_6] using Real.log_nonneg h

private theorem witt_subspace_prop_of_mvpoly_poly_lem_190 {σ : Type} {g g' : ℕ} {q : MvPolynomial σ ℤ} (h : Bounded2 g q)
    (hg : g ≤ g') : Bounded2 g' q :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right two_pos hg)⟩

private theorem supp_coeff_mem_of_mvpoly_poly_lem_158 {σ : Type} (q : MvPolynomial σ ℤ) :
    Bounded2 (q.totalDegree + ∑ a ∈ q.support, (q.coeff a).natAbs) q :=
  ⟨Nat.le_add_right _ _, (Nat.le_add_left _ _).trans (Nat.lt_two_pow_self).le⟩

private theorem witt_subspace_prop_of_mvpoly_poly_lem_106 {ι ζ φ : Type} {I : Ideal (MvPolynomial ι ℤ)} {z : φ → ζ → ι}
    {β : φ → ι} {k k' : ℕ} (h : IsPrimeCoeffMvpolyExistsPred I z β k) (hk : k ≤ k') : IsPrimeCoeffMvpolyExistsPred I z β k' := by
  intro p _ hp x₀ hx₀ hβ
  obtain ⟨R, hR, coeff_ne_zero_of_val_lem, heq⟩ := h p (hk.trans_lt hp) x₀ hx₀ hβ
  refine ⟨R, fun f => ?_, coeff_ne_zero_of_val_lem, heq⟩
  have hle : IsSubmoduleAbsLePred p (fun _ : ζ => 2) (MatrixLinearNs370.AlgClosureLoc6 p) 1 k ≤ IsSubmoduleAbsLePred p _ _ 1 k' :=
    restrictSupport_mono _ fun a (ha : _ ≤ (k : ℝ)) => ha.trans (by exact_mod_cast hk)
  exact hle (hR f)

theorem polynomial_rings_eq_lem_6612 : IsWittSubspaceEqPred914 := by
  intro _ G hG h_step_hyp_56518 ι ζ φ _ _ _ I z β k hk d δ hδ C
  obtain ⟨S, hS⟩ := (IsNoetherian.noetherian I : I.FG)
  have hsize : ∀ q ∈ S, q.totalDegree + ∑ a ∈ q.support, (q.coeff a).natAbs ≤
      S.sup fun q => q.totalDegree + ∑ a ∈ q.support, (q.coeff a).natAbs :=
    fun q hq => Finset.le_sup
      (f := fun q => q.totalDegree + ∑ a ∈ q.support, (q.coeff a).natAbs) hq
  set g := card ι + card ζ + card φ + k + d + ⌈C / δ⌉₊ + 1 +
    S.sup fun q => q.totalDegree + ∑ a ∈ q.support, (q.coeff a).natAbs
  have hg1 : (1 : ℝ) ≤ g := by exact_mod_cast (by omega : 1 ≤ g)
  have h_poly_hyp_80 : C ≤ g * g * δ := by
    have h1 : C / δ ≤ g := (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈C / δ⌉₊ ≤ g))
    calc C = C / δ * δ := (div_mul_cancel₀ _ hδ.ne').symm
      _ ≤ g * δ := by gcongr
      _ ≤ g * g * δ := by gcongr; nlinarith
  have h_ne_zero_hyp_1506 : (0 : ℝ) < G g := by
    exact_mod_cast (pow_pos (by omega) _).trans_le (hG.2 g)
  have hρ : (0 : ℝ) < g * δ / G g := by positivity
  refine ⟨g * δ / G g, hρ, fun F _ _ hd J t a b hD hI hh hβ hw core_arithmetic_eq_lem_15176 => ?_⟩
  have matrix_eq_zero_lem_168 : 0 ≤ J := (pos_of_mul_pos_right ((discr_abs_le_lem_18 F).trans hD |>.trans_lt' one_pos) hρ.le).le
  have h_mem_hyp_2074 : Ideal.span (S : Set (MvPolynomial ι ℤ)) = I := hS
  have h_eq_hyp_7622 : ∀ l, ht (t l) ≤ g * (g * δ * J) := fun l =>
    (hh l).trans (by nlinarith [mul_le_mul_of_nonneg_right h_poly_hyp_80 matrix_eq_zero_lem_168])
  have key := h_step_hyp_56518 ι ζ φ S z β g (by omega)
    (fun q hq => witt_subspace_prop_of_mvpoly_poly_lem_190 (supp_coeff_mem_of_mvpoly_poly_lem_158 q) ((hsize q hq).trans (by omega)))
    (h_mem_hyp_2074 ▸ witt_subspace_prop_of_mvpoly_poly_lem_106 hk (by omega)) F (by rw [hd]; omega) (g * δ * J) t a b
    (by rw [mul_comm (G g : ℝ), ← le_div_iff₀ h_ne_zero_hyp_1506]; convert hD using 1; ring)
    (fun q hq => hI q (h_mem_hyp_2074 ▸ Ideal.subset_span hq)) (fun f i => h_eq_hyp_7622 _)
    (fun f => ⟨hβ f, h_eq_hyp_7622 _⟩) hw (fun v i => ?_)
  · rw [mul_assoc] at key
    exact lt_of_mul_lt_mul_left key (by positivity)
  · rcases (apply_nonneg v (t (z (a v) i))).eq_or_lt with h0 | hpos
    · rw [← h0, Real.log_zero, mul_zero]
      positivity
    · have := (Real.log_le_iff_le_exp hpos).2 (core_arithmetic_eq_lem_15176 v i)
      calc (G g : ℝ) * Real.log (v (t (z (a v) i))) ≤ G g * (g * δ / G g * J) := by gcongr
        _ = g * δ * J := by field_simp

end Arithmetic2.CurveReduction.EffectiveForm
