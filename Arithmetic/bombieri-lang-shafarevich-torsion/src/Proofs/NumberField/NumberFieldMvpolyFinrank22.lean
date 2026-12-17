import Proofs.MvPolynomial.MvpolyMatrixDet56
import Proofs.Galois.GaloisNumberFieldMvpolyEq

set_option autoImplicit false
noncomputable section
namespace aux_sym_7646.E
open MvPolynomial NumberField Module
open aux_sym_4033 (AuxNs211 AuxNs32)
open aux_sym_4033.aux_sym_7037 (aux_sym_2926)

theorem aux_lem_7478 : AuxStruct3 → AuxStruct338 → computableDef_113 → matrixCoeffDef_3 → finrankCoeffDef_5 → finrankCoeffDef_4 → numberFieldFinrankDef_21 → finrankComputableCoeffDef_2 := by
  rintro o e cm ⟨h_step_51571, aux_sym_9236, h4⟩ ⟨G₂, aux_sym_5555, h2⟩ ⟨G₃, aux_sym_3657, h3⟩ ⟨G₁, aux_sym_5336, h1⟩
  have aux_sym_9404 := o.aux_sym_6299
  obtain ⟨g₁, aux_sym_4183, aux_sym_1403, le⟩ := cm G₁ aux_sym_5336
  have ad : ∀ {f g : ℕ → ℕ}, Computable f → Computable g → Computable fun σ => f σ + g σ := fun a b => ((e.fld_1204 _ _).2 a b).1
  have aux_sym_1691 : Computable fun σ => h_step_51571 σ + g₁ σ + G₃ σ + G₂ σ + σ + 2 := ad (ad (ad (ad (ad aux_sym_9236 aux_sym_4183) aux_sym_3657) aux_sym_5555) Computable.id) (Computable.const 2)
  refine ⟨G₁, aux_sym_5336, _, ((e.fld_1204 _ _).2 aux_sym_1691 aux_sym_1691).2.1, ?_⟩
  intro σ s N n d a b K _ _ F hσ ha hF hb M H hM H1 hG ge
  have a1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have a2 : (1 : ℝ) ≤ |(discr K : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero K)
  have hX := one_le_mul_of_one_le_of_one_le a1 a2
  have hH := one_le_mul_of_one_le_of_one_le hX H1
  have aux_sym_1247 : |(discr K : ℝ)| ≤ (M : ℝ) * |(discr K : ℝ)| * H :=
    (le_mul_of_one_le_left (abs_nonneg _) a1).trans (le_mul_of_one_le_right (zero_le_one.trans hX) H1)
  obtain ⟨g, hg⟩ := h2 σ s N n d a b K F hσ ha hF M H hM H1 hG ge
  have r1 : 1 ≤ finrank ℚ K := finrank_pos
  generalize (M : ℝ) * |(discr K : ℝ)| * H = X at aux_sym_1247 hH hg ⊢
  have B := fun c c' k => e.aux_sym_9467 c c' _ (finrank ℚ K) k X X r1 hH
  have aux_sym_8407 : ∀ c, 1 ≤ aux_sym_2926 c (finrank ℚ K) X := fun c => hH.trans (B c 0 0).1
  have aux_sym_3389 : ∀ c, 0 ≤ aux_sym_2926 c (finrank ℚ K) X := fun c => zero_le_one.trans (aux_sym_8407 c)
  have aux_sym_2756 : ∀ c c', c ≤ c' → aux_sym_2926 c (finrank ℚ K) X ≤ aux_sym_2926 c' (finrank ℚ K) X := fun c c' l => (B c c' 0).2.2.1 l le_rfl le_rfl
  have aux_sym_10091 := fun c c' => ((B c c' 1).2.2.2.2.2.2.1 (one_mul _).ge).1
  obtain ⟨D, aux_sym_1531, aux_sym_10601, io⟩ := h3 σ s N n d a b K F hσ ha hF hb M g _ (aux_sym_8407 _) hG hg
  obtain ⟨γ, t, t0, t1, h_step_12857, hγ⟩ := h1 N N le_rfl K M D g aux_sym_1531 io
  refine ⟨g * γ, t, t0, t1, h_step_12857, fun α => ?_⟩
  have hF' := (((o.fld_484 s N n d a b K F).1 hF).1 g).1
  replace aux_sym_10601 := aux_sym_10601.trans (aux_sym_10091 _ _)
  have D1 : (1 : ℝ) ≤ D := by exact_mod_cast aux_sym_1531
  have aux_sym_2187 := (mul_le_mul aux_sym_10601 (aux_sym_1247.trans (B 0 0 0).1) (abs_nonneg _) (aux_sym_3389 _)).trans (B _ 0 0).2.2.2.1
  have aux_sym_3490 := ((e.aux_sym_9467 (G₁ N) (g₁ σ) _ _ 0 _ _ r1 (one_le_mul_of_one_le_of_one_le D1 a2)).2.2.1 ((le N).trans (aux_sym_1403 (by omega))) le_rfl aux_sym_2187).trans (aux_sym_10091 _ _)
  have q := (h4 σ s N n d a b K _ hσ ha hF' _ (aux_sym_8407 _)).1 ((D : K) • γ.val) (fun α => GaloisNumberFieldNs19.mono (hg α) (aux_sym_2756 _ _ (by omega))) (fun i j => GaloisNumberFieldNs19.mono (hγ i j) aux_sym_3490) α
  replace q := GaloisNumberFieldNs19.mono q ((mul_le_mul (B 0 0 _).2.1 (B _ 0 _).2.2.2.2.1 (pow_nonneg (aux_sym_3389 _) _) (aux_sym_3389 _)).trans (B _ _ 0).2.2.2.1)
  rw [((aux_sym_9404 s N K _).2.2.2.1 d hF'.aux_sym_3079).2.1, (aux_sym_9404 s N K F).2.1, coeff_C_mul, ← Nat.cast_pow, ← Units.val_mul] at q
  have n1 : (s + 1) * d ≤ (σ + 1) * σ := Nat.mul_le_mul (by omega) (by omega)
  have aux_sym_6544 : ∀ A, 2 * A + 4 + (σ + 1) * σ ≤ (A + σ + 2) * (A + σ + 2) := fun A => by nlinarith [Nat.zero_le (A * A), Nat.zero_le (A * σ)]
  have aux_sym_1186 := aux_sym_6544 (h_step_51571 σ + g₁ σ + G₃ σ + G₂ σ)
  refine ⟨⟨_, pow_pos aux_sym_1531 _, ?_, q.1⟩, fun ι => le_trans ?_ ((q.2 ι).trans (aux_sym_2756 _ _ (le_trans (by omega) aux_sym_1186)))⟩
  · rw [Nat.cast_pow]
    exact (pow_le_pow_left₀ D.cast_nonneg aux_sym_10601 _).trans ((B _ 0 _).2.2.2.2.1.trans (aux_sym_2756 _ _ (le_trans (by omega) aux_sym_1186)))
  · rw [map_mul, norm_mul, map_natCast, Complex.norm_natCast]
    exact le_mul_of_one_le_left (norm_nonneg _) (Nat.one_le_cast.2 (pow_pos aux_sym_1531 _))

end aux_sym_7646.E
