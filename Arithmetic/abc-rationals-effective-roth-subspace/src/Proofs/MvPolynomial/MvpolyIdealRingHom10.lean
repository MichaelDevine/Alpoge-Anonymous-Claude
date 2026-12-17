import Proofs.MvPolynomial.MvpolyDetLinearMap3

open MvPolynomial Finsupp
noncomputable section
namespace aux_sym_5167.aux_sym_9444
open aux_sym_4249.AuxNs4096.aux_sym_9450

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r n : ℕ}

variable (p K) in
private def mvpolyIdealRingHomDef_34 (q : Ideal (AuxStruct4 K (auxDef_2553 r n))) :
    AuxStruct4 K (auxDef_2553 r n) →+* MvPolynomial (aux_sym_384 (auxDef_2553 r n)) (AuxStruct4 K (auxDef_2553 r n) ⧸ q) :=
  (MvPolynomial.map (Ideal.Quotient.mk q)).comp (aux_sym_1175 p (auxDef_2553 r n) K).toRingHom

private theorem iff_of_ideal_lem_27 (q : Ideal (AuxStruct4 K (auxDef_2553 r n))) (F : AuxStruct4 K (auxDef_2553 r n)) (I : aux_sym_87 (auxDef_2553 r n)) :
    I ∈ (mvpolyIdealRingHomDef_34 p K q F).support ↔ D p K I F ∉ q := by
  rw [MvPolynomial.mem_support_iff, Ne, ← Ideal.Quotient.eq_zero_iff_mem]
  exact Iff.rfl

variable (p K) in
private def idealDef_10 (q : Ideal (AuxStruct4 K (auxDef_2553 r n))) (F : AuxStruct4 K (auxDef_2553 r n)) : Prop :=
  ∃ I ∈ (mvpolyIdealRingHomDef_34 p K q F).support, ∃ a ∈ F.support, aux_sym_377 p 1 I ≤ aux_sym_377 p 1 a / p

theorem aux_lem_26009 : auxDef_6645 := by
  intro ext p _ K _ r n q R θ hq hR aux_sym_8921 hind
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  set w : aux_sym_384 (auxDef_2553 r n) → ℝ := fun v => (1 : Fin r → ℝ) v.1.1 * aux_sym_3308 p v
  have hw : ∀ a : aux_sym_87 (auxDef_2553 r n), aux_sym_377 p 1 a = weight w a := fun _ => rfl
  by_contra hcon
  push Not at hcon
  have key : ∀ x : AuxStruct4 K (auxDef_2553 r n), x ≠ 0 → x ∣ R → idealDef_10 p K q x := by
    intro x
    refine UniqueFactorizationMonoid.induction_on_prime x (fun h => absurd rfl h) ?_ ?_
    · intro x hx _ _
      obtain ⟨c, hc, rfl⟩ := (MvPolynomial.isUnit_iff_eq_C_of_isReduced).1 hx
      have h_step_4739 : C c ∉ q := fun h => hq.ne_top (Ideal.eq_top_of_isUnit_mem q h (hc.map C))
      refine ⟨0, (iff_of_ideal_lem_27 q _ 0).2 ?_, 0, ?_, by simp [aux_sym_377]⟩
      · have hcop : aux_sym_1175 p (auxDef_2553 r n) K (C c) = C (C c) := by
          rw [← algebraMap_eq, AlgHom.commutes, MvPolynomial.algebraMap_apply, algebraMap_eq]
        change (aux_sym_1175 p (auxDef_2553 r n) K (C c)).coeff 0 ∉ q
        rwa [hcop, coeff_zero_C]
      · rw [MvPolynomial.mem_support_iff, coeff_zero_C]
        exact hc.ne_zero
    · intro a f ha hf ih aux_sym_8343 aux_sym_2075
      obtain ⟨I₂, hI₂, a₂, ha₂, hle₂⟩ := ih ha ((dvd_mul_left a f).trans aux_sym_2075)
      obtain ⟨a₁, ha₁, h_step_21078⟩ := hcon f hf.irreducible ((dvd_mul_right f a).trans aux_sym_2075)
      unfold idealPrimeDef_5 at h_step_21078
      push Not at h_step_21078
      obtain ⟨I₁, hle₁, hI₁⟩ := h_step_21078
      rw [← iff_of_ideal_lem_27] at hI₁
      obtain ⟨c, hc, hcle⟩ := (ext _ _ w _ _ I₁ hI₁ I₂ hI₂).1
      obtain ⟨c', hc', h_step_42225⟩ := (ext _ _ w _ _ a₁ ha₁ a₂ ha₂).2
      refine ⟨c, by rwa [map_mul], c', hc', ?_⟩
      rw [hw, hw] at hle₁ hle₂ ⊢
      have h : (weight w a₁ + weight w a₂) / (p : ℝ) ≤ weight w c' / p := by gcongr
      rw [add_div] at h
      linarith
  obtain ⟨I, hI, a, ha, hle⟩ := key R hR dvd_rfl
  have hda : aux_sym_377 p 1 a ≤ p * θ := ((mem_restrictSupport_iff K).1 aux_sym_8921) ha
  have hθ : aux_sym_377 p 1 I ≤ θ := by
    calc aux_sym_377 p 1 I ≤ aux_sym_377 p 1 a / p := hle
      _ ≤ p * θ / p := by gcongr
      _ = θ := by field_simp
  exact (iff_of_ideal_lem_27 q R I).1 hI (hind I hθ)

end aux_sym_5167.aux_sym_9444
