module
public import Proofs.Convex.ConvexMvpolyPoly2
public import Proofs.Matrix.MatrixComplexNorm21
public import Proofs.MvPolynomial.MvpolyComplexNormLe
public import Proofs.Finset.FinsetMod11

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open Matrix Complex

variable {g : ℕ}

open aux_sym_5167.AuxStruct51

private theorem mvpoly_complex_lem_11 {M : ℕ} (N : AuxNs5899 g M) (x : aux_sym_1936 g)
    (q : MvPolynomial (optionDef_95 g) ℂ) :
    (MvPolynomial.aeval (fun i => ∑ b, (N.coeff i b : ℂ) • aux_sym_3115 (g := g) M b) q).1 x =
      MvPolynomial.eval (fun i => (N.aux_sym_198 i).1 x) q := by
  have h := congrArg (fun φ : MvPolynomial (optionDef_95 g) ℂ →ₐ[ℂ] ℂ => φ q)
    (MvPolynomial.comp_aeval (R := ℂ) (fun i => ∑ b, (N.coeff i b : ℂ) • aux_sym_3115 (g := g) M b)
      (AuxNs6910.aux_sym_42 x))
  simp only [AlgHom.comp_apply] at h
  change AuxNs6910.aux_sym_42 x _ = _
  rw [h, MvPolynomial.aeval_eq_eval₂Hom]
  rfl

theorem AuxNs5899.norm_le_lem_179 {M : ℕ} (N : AuxNs5899 g M) : ∃ C : ℝ,
    ∀ x : aux_sym_1936 g, ‖fun a => (aux_sym_3115 M a).1 x‖ ≤ C * ‖fun i => (N.aux_sym_198 i).1 x‖ := by
  have hC : ∀ a, ∃ C : ℝ, ∀ x : aux_sym_1936 g, ‖(aux_sym_3115 M a).1 x‖ ≤ C * ‖fun i => (N.aux_sym_198 i).1 x‖ := by
    intro a
    obtain ⟨m, Q, -, hQ, heq⟩ := N.integral a
    obtain ⟨C, hC⟩ := mvpoly_complex_eq_zero_lem_18 m Q hQ
    refine ⟨C, fun x => hC _ _ ?_⟩
    have h := congrArg (AuxNs6910.aux_sym_42 x) heq
    simp only [map_add, map_sum, map_mul, map_pow, map_zero] at h
    simpa only [AuxNs6910.aux_sym_42, AlgHom.comp_apply, Subalgebra.coe_val, Pi.evalAlgHom_apply,
      ← mvpoly_complex_lem_11 N x] using h
  choose C hC using hC
  refine ⟨∑ a, max (C a) 0, fun x => ?_⟩
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun a => (hC a x).trans ?_
  gcongr
  exact (le_max_left _ _).trans (Finset.single_le_sum (f := fun a => max (C a) 0)
    (fun b _ => le_max_right _ _) (Finset.mem_univ a))

private def AuxNs3725 {M : ℕ} (N : AuxNs5899 g M) (F : aux_sym_765 g) : Prop :=
  ∃ (C : ℝ) (D : ℕ), 0 ≤ C ∧ ∀ x : aux_sym_1936 g, ‖F.1 x‖ ≤ C * (1 + ‖fun i => (N.aux_sym_198 i).1 x‖) ^ D

private theorem norm_le_lem_34 {ι : Type*} [Fintype ι] (w : ι → ℂ) : 1 ≤ 1 + ‖w‖ :=
  le_add_of_nonneg_right (norm_nonneg w)

private theorem norm_le_lem_22 {M : ℕ} {N : AuxNs5899 g M} {F : aux_sym_765 g} {C : ℝ} {D E : ℕ}
    (hC : 0 ≤ C) (hDE : D ≤ E) (h : ∀ x : aux_sym_1936 g, ‖F.1 x‖ ≤ C * (1 + ‖fun i => (N.aux_sym_198 i).1 x‖) ^ D)
    (x : aux_sym_1936 g) : ‖F.1 x‖ ≤ C * (1 + ‖fun i => (N.aux_sym_198 i).1 x‖) ^ E :=
  (h x).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (norm_le_lem_34 _) hDE) hC)

private theorem AuxNs3725.add {M : ℕ} {N : AuxNs5899 g M} {F G : aux_sym_765 g}
    (hF : AuxNs3725 N F) (hG : AuxNs3725 N G) : AuxNs3725 N (F + G) := by
  obtain ⟨C, D, hC, hF⟩ := hF
  obtain ⟨C', D', hC', hG⟩ := hG
  refine ⟨C + C', max D D', add_nonneg hC hC', fun x => ?_⟩
  calc ‖(F + G).1 x‖ ≤ ‖F.1 x‖ + ‖G.1 x‖ := norm_add_le _ _
    _ ≤ C * (1 + ‖fun i => (N.aux_sym_198 i).1 x‖) ^ max D D' + C' * (1 + ‖fun i => (N.aux_sym_198 i).1 x‖) ^ max D D' :=
      add_le_add (norm_le_lem_22 hC (le_max_left _ _) hF x) (norm_le_lem_22 hC' (le_max_right _ _) hG x)
    _ = _ := by ring

private theorem AuxNs3725.mul {M : ℕ} {N : AuxNs5899 g M} {F G : aux_sym_765 g}
    (hF : AuxNs3725 N F) (hG : AuxNs3725 N G) : AuxNs3725 N (F * G) := by
  obtain ⟨C, D, hC, hF⟩ := hF
  obtain ⟨C', D', hC', hG⟩ := hG
  refine ⟨C * C', D + D', mul_nonneg hC hC', fun x => ?_⟩
  calc ‖(F * G).1 x‖ = ‖F.1 x‖ * ‖G.1 x‖ := norm_mul _ _
    _ ≤ (C * (1 + ‖fun i => (N.aux_sym_198 i).1 x‖) ^ D) * (C' * (1 + ‖fun i => (N.aux_sym_198 i).1 x‖) ^ D') :=
      mul_le_mul (hF x) (hG x) (norm_nonneg _) (by positivity)
    _ = _ := by ring

private theorem alg_hom_complex_lem_20 {M : ℕ} (N : AuxNs5899 g M) (r : ℂ) :
    AuxNs3725 N (algebraMap ℂ (aux_sym_765 g) r) :=
  ⟨‖r‖, 0, norm_nonneg r, fun x => by simp⟩

private theorem sum_mem_of_finset_lem_78 {M : ℕ} {N : AuxNs5899 g M} (s : Finset ℕ) (G : ℕ → aux_sym_765 g)
    (hG : ∀ d ∈ s, AuxNs3725 N (G d)) : AuxNs3725 N (∑ d ∈ s, G d) := by
  induction s using Finset.induction_on with
  | empty => simpa using alg_hom_complex_lem_20 N 0
  | insert d s hd ih =>
    rw [Finset.sum_insert hd]
    exact (hG d (Finset.mem_insert_self d s)).add (ih fun e he => hG e (Finset.mem_insert_of_mem he))

theorem AuxNs5899.norm_le_lem_227 {M : ℕ} {c : ℝ} (hL : AuxNs805 g c M) :
    ∀ (N : AuxNs5899 g M) (F : aux_sym_765 g), F ∈ subalgebraComplexDef_4 g M → ∃ (C : ℝ) (D : ℕ),
      ∀ x : aux_sym_1936 g, ‖F.1 x‖ ≤ C * (1 + ‖fun i => (N.aux_sym_198 i).1 x‖) ^ D := by
  intro N F hF
  obtain ⟨C₁, hC₁⟩ := N.norm_le_lem_179
  have aux_sym_4336 : ∀ (d : ℕ) (G : aux_sym_765 g), G ∈ aux_sym_7552 g M → AuxNs6355 d G → AuxNs3725 N G := by
    intro d G hG h_step_43943
    obtain ⟨K, hK⟩ := norm_le_lem_166 hL d G hG h_step_43943
    refine ⟨max K 0 * max C₁ 0 ^ d, d, by positivity, fun x => ?_⟩
    have hθ : ‖fun a => (aux_sym_3115 M a).1 x‖ ≤ max C₁ 0 * (1 + ‖fun i => (N.aux_sym_198 i).1 x‖) :=
      (hC₁ x).trans (mul_le_mul (le_max_left _ _) (le_add_of_nonneg_left zero_le_one) (norm_nonneg _)
        (le_max_right _ _))
    calc ‖G.1 x‖ ≤ K * ‖fun a => (aux_sym_3115 M a).1 x‖ ^ d := hK x
      _ ≤ max K 0 * ‖fun a => (aux_sym_3115 M a).1 x‖ ^ d := by gcongr; exact le_max_left _ _
      _ ≤ max K 0 * (max C₁ 0 * (1 + ‖fun i => (N.aux_sym_198 i).1 x‖)) ^ d := by gcongr
      _ = _ := by rw [mul_pow, mul_assoc]
  have hP : AuxNs3725 N F := by
    refine Algebra.adjoin_induction (p := fun F _ => AuxNs3725 N F) (fun G hG => ?_)
      (alg_hom_complex_lem_20 N) (fun _ _ _ _ hF hG => hF.add hG) (fun _ _ _ _ hF hG => hF.mul hG) hF
    obtain ⟨D, G', hG', rfl⟩ := aux_lem_2139 g M G hG
    exact sum_mem_of_finset_lem_78 _ _ fun d _ => aux_sym_4336 d (G' d) (hG' d).1 (hG' d).2
  obtain ⟨C, D, -, hCD⟩ := hP
  exact ⟨C, D, hCD⟩

theorem AuxNs5899.norm_le_lem_9 (h : auxDef_358) (g : ℕ) : ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → 0 < M →
    4 ∣ M → ∀ (N : AuxNs5899 g M) (F : aux_sym_765 g), F ∈ subalgebraComplexDef_4 g M → ∃ (C : ℝ) (D : ℕ),
      ∀ x : aux_sym_1936 g, ‖F.1 x‖ ≤ C * (1 + ‖fun i => (N.aux_sym_198 i).1 x‖) ^ D := by
  obtain ⟨c, M₀, h_step_7816⟩ := aux_le_lem_2818 h g
  exact ⟨M₀, fun M h_step_24407 hM h4 N F hF => N.norm_le_lem_227 (h_step_7816 M h_step_24407 hM h4) F hF⟩

end aux_sym_5167.aux_sym_6953
