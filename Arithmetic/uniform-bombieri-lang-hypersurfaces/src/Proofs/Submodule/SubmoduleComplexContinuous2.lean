import Proofs.Derivation.DerivationSubalgebraComplex

noncomputable section

open Metric Set Topology
open scoped NNReal

namespace aux_sym_5167.AuxNs228

open aux_sym_7962 aux_sym_7962.Cone aux_sym_7962.aux_sym_279
open AuxNs5459 (AuxStruct22)

theorem aux_lem_19057 {X : Type} [TopologicalSpace X] {n : ℕ} (U : aux_sym_2191 X n) : U.AuxNs151 id 1 := by
  refine ⟨fun x _ => ?_, fun x _ => by simp⟩
  have : Subsingleton (id ⁻¹' {x} : Set X) := ⟨fun a b => Subtype.ext (a.2.trans b.2.symm)⟩
  refine ⟨inferInstance, univ, mem_univ x, isOpen_univ, isOpen_univ, ?_, ?_⟩
  · exact
    { toFun := fun e => (⟨e.1, mem_univ _⟩, ⟨x, rfl⟩)
      invFun := fun z => ⟨z.1.1, mem_univ _⟩
      left_inv := fun _ => rfl
      right_inv := fun z => Prod.ext rfl (Subsingleton.elim _ _)
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  · intro _
    rfl

variable {X : Type} [TopologicalSpace X] {n N : ℕ} {U : aux_sym_2191 X n}

theorem aux_sym_385 (bound : complexContinuousDistDef_4) {T : AuxNs444 X n} {κ Λ : X → ℝ} {a : Fin n → ℕ} (hU : U.auxDef_10289)
    (hT : T.AuxNs6217 U) (hΛ : ContinuousOn Λ U.Ω) (principal : T.aux_sym_72 Λ)
    (hκ : T.AuxNs202 κ fun ζ => T.J (T.ι ζ) / AuxNs225 a ζ) {f : X → ℂ} (hf : f ∈ U.aux_decl_76 Λ) :
    ∃ C ≥ (0 : ℝ), ∀ ζ ∈ T.aux_sym_94, ζ ∈ ball T.c T.r → ‖f (T.ι ζ)‖ ^ 2 ≤ C * Real.exp ((κ + Λ) (T.ι ζ)) := by
  obtain ⟨C, C₀, hC⟩ := bound n X U T Λ hU hT hΛ principal
  obtain ⟨E, hE⟩ := hκ
  have hr := hT.2.1
  obtain ⟨M, hM⟩ : ∃ M : ℝ≥0, U.aux_sym_127 (fun x => ‖f x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-Λ x))) ≤ M :=
    ⟨_, (ENNReal.coe_toNNReal hf.2.2.ne).ge⟩
  refine ⟨C * M * Real.exp E * ((‖T.c‖ + T.r + 1) ^ n) ^ 2 / (T.r ^ 2) ^ n, by positivity, fun ζ hζ aux_sym_3679 => ?_⟩
  have h_step_50978 : aux_decl_80 ζ (fun _ => T.r) = ball ζ T.r := by
    ext ξ
    rw [mem_ball, dist_pi_lt_iff hr]
    simp only [aux_decl_80, mem_setOf_eq, dist_eq_norm]
  have key := hC X id 1 f M ζ (fun _ => T.r) T.ι (aux_lem_19057 U) hf.1 hM (fun _ => hr) hζ
    (h_step_50978.trans_subset (ball_subset_ball' (by linarith [mem_ball.1 aux_sym_3679])))
    ⟨.inter (by rw [h_step_50978]; exact isOpen_ball) hT.2.2.1, hT.2.2.2.1.mono inter_subset_right,
      fun ξ h => hT.2.2.2.2 ξ h.2⟩ fun _ _ => rfl
  obtain ⟨ne, close⟩ := hE ζ hζ
  have w₀ : AuxNs225 a ζ ≠ 0 := (div_ne_zero_iff.1 ne).2
  have one : 1 ≤ ‖T.c‖ + T.r + 1 := by linarith [norm_nonneg T.c]
  have hw : ‖AuxNs225 a ζ‖ ≤ (‖T.c‖ + T.r + 1) ^ n := by
    have : ∀ i, ‖ζ i‖ ≤ ‖T.c‖ + T.r + 1 := fun i =>
      (norm_le_pi_norm ζ i).trans (by linarith [norm_sub_norm_le ζ T.c, mem_ball_iff_norm.1 aux_sym_3679])
    rw [AuxNs225, norm_prod]
    refine (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => this i).trans ?_
    rw [Finset.prod_const]
    exact pow_le_pow_right₀ one ((Finset.card_le_univ _).trans (by simp))
  have aux_sym_5952 : ‖T.J (T.ι ζ)‖ ^ 2 ≤ Real.exp (κ (T.ι ζ)) * Real.exp E * ((‖T.c‖ + T.r + 1) ^ n) ^ 2 := by
    have h := (Real.log_le_iff_le_exp (pow_pos (norm_pos_iff.2 ne) 2)).1
      (show _ ≤ κ (T.ι ζ) + E by linarith [(abs_le.1 close).1])
    rw [norm_div, div_pow, div_le_iff₀ (by positivity), Real.exp_add] at h
    exact h.trans (by gcongr)
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at key
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), Pi.add_apply, Real.exp_add]
  exact key.trans ((mul_le_mul_of_nonneg_left aux_sym_5952 (by positivity)).trans_eq (by ring))

theorem subset_of_continuous_lem (h : AuxStruct184) {T : Fin N → AuxNs444 X n} {κ Λ : X → ℝ} {a : Fin N → Fin n → ℕ} (hU : U.auxDef_10289)
    (aux_sym_5928 : AuxNs295 U T) (hκ : ContinuousOn κ U.Ω) (hΛ : ContinuousOn Λ U.Ω)
    (hT : ∀ γ, (T γ).aux_sym_72 Λ ∧ (T γ).AuxNs202 κ fun ζ => (T γ).J ((T γ).ι ζ) / AuxNs225 (a γ) ζ) :
    U.aux_decl_76 Λ ⊆ U.aux_decl_379 (κ + Λ) := by
  intro f hf
  choose C C₀ hC using fun γ => aux_sym_385 h.aux_sym_8886 hU (aux_sym_5928.1 γ) hΛ (hT γ).1 (hT γ).2 hf
  refine ⟨hf.1, hf.2.1, ∑ γ, C γ, fun z hz => ?_⟩
  have hfc : ContinuousOn f U.Ω := (h.aux_sym_8186.aux_sym_8886 n _ U hU.1).2.2.2.2.2.1 f hf.1
  have aux_sym_8786 : ContinuousOn (fun z => (∑ γ, C γ) * Real.exp ((κ + Λ) z)) U.Ω := continuousOn_const.mul (hκ.add hΛ).rexp
  have dense := (h.common n N X U (fun γ => (T γ).V) (fun γ => (T γ).J) hU fun γ => (aux_sym_5928.1 γ).1).2.2 _ id _
    (aux_lem_19057 U)
  refine ContinuousWithinAt.closure_le (dense hz) (((hfc.norm.pow 2) z hz).mono fun _ h => h.1)
    ((aux_sym_8786 z hz).mono fun _ h => h.1) fun x hx => ?_
  obtain ⟨γ, aux_sym_3679, e⟩ := aux_sym_5928.2 x hx.1 hx.2
  have := hC γ _ ⟨ball_subset_ball (by linarith [(aux_sym_5928.1 γ).2.1]) aux_sym_3679, (aux_sym_5928.1 γ).1.1.2.1 x (hx.2 γ)⟩ aux_sym_3679
  rw [e] at this
  exact this.trans (mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun γ _ => C₀ γ) (Finset.mem_univ γ))
    (Real.exp_pos _).le)

theorem aux_lem_18248 (h : AuxStruct184) (principal : complexContinuousDef_4) (aux_sym_2006 : prodDef_58) :
    subalgebraComplexDef_7 fun A P a U c => ∀ M j r, ContinuousOn (target A P a U c M j 0 r) U.Ω ∧
      U.aux_decl_76 (target A P a U c M j 0 r) ⊆ U.aux_decl_379 (target A P a U c (M + 1) j 0 r) := by
  intro k K _ _ _ _ n c P A a l R U aux_sym_1480 glue aux_sym_10069 lead aux_sym_1605 unit real hm M j r
  obtain ⟨free, aux_sym_7269, N, b, T, aux_sym_6518, ψ, σ, a₀, -, atlas, -, -, -, -, hκ, hT⟩ :=
    aux_sym_2006 k K n c P A a l R U aux_sym_1480 glue aux_sym_10069 lead aux_sym_1605 unit real hm
  obtain ⟨-, -, -, -, -, -, hα, -, aux_sym_939⟩ := h.aux_sym_8186.aux_sym_11016 n (aux_sym_7939 R) U real.aux_sym_645.1
  have cont : ∀ {B}, U.AuxNs670 B → ContinuousOn B U.Ω := fun hB => (aux_sym_939 _ (Submodule.subset_span hB)).1
  have h_step_23984 : ContinuousOn (aux_decl_386 A U c (auxDef_8304 A a)) U.Ω :=
    ((cont hκ).sub ((cont hα).const_smul (c : ℝ))).congr fun x _ => by simp
  have eq : target A P a U c M j 0 r = 0 + ((M : ℤ) : ℝ) • aux_decl_386 A U c (auxDef_8304 A a) + ((-j : ℤ) : ℝ) • P.aux_decl_202 0 +
      ((j : ℤ) : ℝ) • P.aux_decl_202 1 + ((r : ℤ) : ℝ) • P.aux_sym_7269 := by
    funext x
    simp only [target, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    push_cast
    ring
  have succ : target A P a U c (M + 1) j 0 r = aux_decl_386 A U c (auxDef_8304 A a) + target A P a U c M j 0 r := by
    funext x
    simp only [target, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    push_cast
    ring
  have aux_sym_6077 : ContinuousOn (target A P a U c M j 0 r) U.Ω := by
    rw [eq]
    exact (((continuousOn_const.add (h_step_23984.const_smul _)).add ((cont (free 0)).const_smul _)).add
      ((cont (free 1)).const_smul _)).add ((cont aux_sym_7269).const_smul _)
  have add := fun γ φ φ' e => ((principal n _ U φ φ').2.1 (T γ) e).2
  refine ⟨aux_sym_6077, ?_⟩
  rw [succ]
  refine subset_of_continuous_lem h real.aux_sym_645 atlas.covers h_step_23984 aux_sym_6077 fun γ => ⟨?_, (hT γ).2.1⟩
  rw [eq]
  exact add γ _ _ _ (add γ _ _ _ (add γ _ _ _ (add γ _ _ _ ((principal n _ U 0 0).2.1 (T γ) 0).1 (hT γ).2.2.2.2.1)
    ((hT γ).2.2.2.2.2.2 0)) ((hT γ).2.2.2.2.2.2 1)) (hT γ).2.2.2.2.2.1

end aux_sym_5167.AuxNs228
