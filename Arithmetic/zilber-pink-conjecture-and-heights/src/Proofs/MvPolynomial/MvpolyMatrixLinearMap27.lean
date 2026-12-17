import Proofs.Matrix.MatrixDetSubmodule51

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace AuxNs1671.aux_sym_2591
open Matrix Complex aux_sym_6671 aux_sym_6671.L AuxNs1671.S AuxNs1671.aux_sym_1764
open aux_sym_9078 (aux_sym_6975 AuxNs196 aux_sym_3628 aux_sym_2941 aux_sym_5808 aux_sym_822 AuxNs382 aux_sym_9036 aux_sym_1179)
open aux_sym_9078.aux_sym_5475 (aux_sym_1184 sym)
open aux_sym_2832 (aux_sym_241 aux_sym_6869 auxDef_11792 auxDef_13014 auxDef_11251 aux_sym_267 aux_sym_358 aux_sym_4028 aux_sym_9323 aux_sym_10858 aux_sym_8656 AuxNs4330 aux_sym_7858)
variable {n : ℕ} {D : aux_sym_2482 n} {μ₀ : aux_sym_3583 n ℂ} {χ χ' : aux_sym_3583 n ℚ} {φ φ' : aux_sym_3583 n ℂ → ℂ}
abbrev aux_decl_53 (D : aux_sym_2482 n) (μ₀ : aux_sym_3583 n ℂ) (a : {a // auxDef_4889 D μ₀ a}) : ℝ := ∑ i, ∑ j, |a.1 i j|
structure AuxStruct77 (D : aux_sym_2482 n) (μ₀ : aux_sym_3583 n ℂ) (χ : aux_sym_3583 n ℚ) (φ : aux_sym_3583 n ℂ → ℂ) : Prop where
  ho : ∃ f : aux_sym_2504 D μ₀ → ℂ, ∀ μ F, AuxNs564 D μ₀ μ F → AnalyticAt ℂ f F ∧ f F = φ μ
  aux_sym_10449 : ∀ μ ∈ aux_sym_94 D μ₀, (fun a => φ (aux_sym_267 a.1⁻¹ *ᵥ μ)) ∈ aux_sym_5800 (aux_decl_53 D μ₀)
  aux_sym_9982 : ∀ s ∈ G D ℂ 2, ∀ μ ∈ aux_sym_94 D μ₀, φ ((1 + ad D.L ℂ (-s)) *ᵥ μ) = aux_sym_2832.aux_sym_2758 (aux_decl_221 ℂ χ ⬝ᵥ s) * φ μ
theorem complex_eq_lem_158 (s : aux_sym_3583 n ℂ) : aux_sym_2832.aux_sym_2758 (aux_decl_221 ℂ 0 ⬝ᵥ s) = 1 := by simp [aux_sym_2832.aux_sym_2758, aux_decl_221, dotProduct]
theorem AuxStruct77.c (c : ℂ) : AuxStruct77 D μ₀ 0 fun _ => c :=
  ⟨⟨fun _ => c, fun _ _ _ => ⟨analyticAt_const, rfl⟩⟩, fun _ _ => (aux_sym_5800 _).algebraMap_mem c, fun _ _ _ _ => by rw [complex_eq_lem_158, one_mul]⟩
theorem AuxStruct77.mul (h : AuxStruct77 D μ₀ χ φ) (h' : AuxStruct77 D μ₀ χ' φ') : AuxStruct77 D μ₀ (χ + χ') fun μ => φ μ * φ' μ :=
  ⟨h.ho.elim fun f p => h'.ho.elim fun f' q => ⟨f * f', fun μ F m => ⟨(p μ F m).1.mul (q μ F m).1,
    congrArg₂ (· * ·) (p μ F m).2 (q μ F m).2⟩⟩,
    fun μ m => mul_mem (h.aux_sym_10449 μ m) (h'.aux_sym_10449 μ m), fun s a μ m => by
      rw [h.aux_sym_9982 s a μ m, h'.aux_sym_9982 s a μ m, show aux_decl_221 ℂ (χ + χ') = aux_decl_221 ℂ χ + aux_decl_221 ℂ χ' from funext fun _ => Rat.cast_add _ _, add_dotProduct,
        aux_sym_2832.aux_sym_2758, aux_sym_2832.aux_sym_2758, aux_sym_2832.aux_sym_2758, mul_add, Complex.exp_add, mul_mul_mul_comm]⟩
theorem AuxStruct77.aux_sym_39 {ι : Type} (t : Finset ι) {φ : ι → aux_sym_3583 n ℂ → ℂ} (h : ∀ i ∈ t, AuxStruct77 D μ₀ χ (φ i)) : AuxStruct77 D μ₀ χ fun μ => ∑ i ∈ t, φ i μ :=
  Finset.sum_fn t φ ▸ Finset.sum_induction φ (AuxStruct77 D μ₀ χ) (fun _ _ h h' => ⟨h.ho.elim fun f p => h'.ho.elim fun f' q =>
    ⟨f + f', fun μ F m => ⟨(p μ F m).1.add (q μ F m).1, congrArg₂ (· + ·) (p μ F m).2 (q μ F m).2⟩⟩, fun μ m => add_mem (h.aux_sym_10449 μ m) (h'.aux_sym_10449 μ m),
      fun s a μ m => by rw [Pi.add_apply, h.aux_sym_9982 s a μ m, h'.aux_sym_9982 s a μ m, Pi.add_apply, mul_add]⟩)
    ⟨(AuxStruct77.c 0).ho, (AuxStruct77.c 0).aux_sym_10449, fun _ _ _ _ => (mul_zero _).symm⟩ h
theorem AuxStruct77.aux_sym_176 {ι : Type} {χ : ι → aux_sym_3583 n ℚ} {φ : ι → aux_sym_3583 n ℂ → ℂ} (h : ∀ i, AuxStruct77 D μ₀ (χ i) (φ i)) (β : ι → ℕ) (t : Finset ι) :
    AuxStruct77 D μ₀ (∑ i ∈ t, β i • χ i) fun μ => ∏ i ∈ t, φ i μ ^ β i := by
  induction t using Finset.cons_induction with
  | empty => exact .c 1
  | cons i t _ ih =>
    simp only [Finset.sum_cons, Finset.prod_cons]
    refine .mul ?_ ih
    induction β i with
    | zero => simpa using AuxStruct77.c 1
    | succ k aux_sym_10199 => simpa only [pow_succ, succ_nsmul] using aux_sym_10199.mul (h i)
variable (aux_sym_1524 : auxDef_11238) (h₀ : μ₀ ∈ aux_sym_8060 D)
include aux_sym_1524 h₀
theorem aux_mem_lem_1275 (a : {a // auxDef_4889 D μ₀ a}) {μ} (m : μ ∈ aux_sym_94 D μ₀) : aux_sym_267 a.1⁻¹ *ᵥ μ ∈ aux_sym_94 D μ₀ :=
  ((aux_sym_1524 n D μ₀ h₀).1 _ _ a.2 a.2).2.2.2.2.le ⟨μ, m, rfl⟩
theorem AuxStruct77.aux_lem_87 (h : AuxStruct77 D μ₀ χ φ) : ∃ f, MatrixDetComplexStruct D μ₀ 0 χ f ∧ ∀ μ F, AuxNs564 D μ₀ μ F → f F = φ μ := by
  obtain ⟨f, p⟩ := h.ho
  refine ⟨f, ⟨fun F ⟨μ, m⟩ => (p μ F m).1.analyticWithinAt, fun μ F m u d => ?_, fun s a μ F m => ?_, fun μ F m => ?_⟩, fun μ F m => (p μ F m).2⟩
  · rw [pow_zero, mul_one, (p μ F m).2]
    refine (p μ (of F * u :) ⟨m.1, ?_, (rank_mul_eq_left_of_isUnit_det u (of F) d.isUnit).trans m.2.2⟩).2
    change _ * (of F * u) = -(of F * u)
    rw [← Matrix.mul_assoc, m.2.1, Matrix.neg_mul]
  · rw [(p μ F m).2, ← h.aux_sym_9982 s a μ m.1]
    exact (p _ _ (aux_sym_53 (aux_sym_3668 a) m (((aux_sym_1524 n D μ₀ h₀).2.1 μ m.1).1 _ ((G D ℂ 2).neg_mem a)))).2
  · obtain ⟨C, N, b⟩ := h.aux_sym_10449 μ m.1
    refine ⟨C, N, fun a ha => (congrArg _ (p _ _ (aux_sym_53 (aux_sym_2239 ha) m (aux_mem_lem_1275 aux_sym_1524 h₀ ⟨a, ha⟩ m.1))).2).trans_le ((b ⟨a, ha⟩).trans_eq ?_)⟩
    rw [abs_of_nonneg (by positivity)]
theorem aux_lem_15537 {μ} (m : μ ∈ aux_sym_94 D μ₀) : aux_sym_9292 (aux_sym_5800 (aux_decl_53 D μ₀)) fun a => aux_sym_267 a.1⁻¹ *ᵥ μ := by
  obtain ⟨C, N, b⟩ := ((aux_sym_1524 n D μ₀ h₀).2.1 μ m).2.2
  have k : aux_sym_9930 (aux_sym_5800 (aux_decl_53 D μ₀)) fun a => aux_sym_267 a.1 := fun i j => ⟨1, 1, fun a => (norm_real _).trans_le (by
    rw [one_mul, pow_one, Real.norm_eq_abs]; linarith [aux_le_lem_7593 (fun i j => abs_nonneg (a.1 i j)) i j, le_abs_self (aux_decl_53 D μ₀ a)])⟩
  have p := ((aux_decl_444 1).add (aux_sym_8261 fun i => k.aux_sym_9299.aux_sym_8406 (.const μ) toLin'.toLinearMap (LinearMap.proj i))).aux_sym_9569 C N
  exact (aux_sym_9930.aux_sym_9299 (F := fun a : {a // auxDef_4889 D μ₀ a} => aux_sym_267 a.1⁻¹) fun i j => p.le fun a => (norm_real _).trans_le
    ((le_add_of_nonneg_left (abs_nonneg _)).trans (b a.1 a.2 i j))).aux_sym_8406 (.const μ) toLin'.toLinearMap
omit aux_sym_1524 h₀ in
theorem aux_sym_5811 {κ : Type} [Fintype κ] {p : aux_sym_3583 n ℂ → κ → ℂ} (h : ∀ k, (fun z => p z.1 k) ∈
    aux_sym_138 {z : aux_sym_3583 n ℂ × aux_sym_2504 D μ₀ | AuxNs564 D μ₀ z.1 z.2} fun z (p : _ × _) => z.2 p.1 p.2) {ψ : (κ → ℂ) → ℂ}
    (a : ∀ μ ∈ aux_sym_94 D μ₀, AnalyticAt ℂ ψ (p μ) ∧ ψ (p μ) = φ μ) : ∃ f : aux_sym_2504 D μ₀ → ℂ, ∀ μ F, AuxNs564 D μ₀ μ F → AnalyticAt ℂ f F ∧ f F = φ μ := by
  obtain ⟨ω, q⟩ := complex_analytic_eq_lem_2 h
  exact ⟨fun F => ψ (ω fun p => F p.1 p.2), fun μ F m => ⟨(a μ m.1).1.comp_of_eq' ((q (μ, F) m).1.comp_of_eq'
    ((ContinuousLinearMap.pi fun p : _ × _ => (ContinuousLinearMap.proj p.2).comp (ContinuousLinearMap.proj (R := ℂ)
      (φ := fun _ => aux_sym_3583 (aux_sym_3558 D μ₀) ℂ) p.1)).analyticAt F) rfl) (q (μ, F) m).2, (congrArg ψ (q (μ, F) m).2).trans (a μ m.1).2⟩⟩
variable {g r : ℕ} {B : AuxNs6218 g} {𝔲 : aux_sym_2832.Sub r} (e : AuxNs79 D μ₀ r B 𝔲) (a : AuxStruct182) (x : AuxStruct44)
def aux_sym_204 (v : aux_sym_3583 r ℚ) (i : Fin n) : ℚ := -(v ⬝ᵥ aux_sym_6682 (e.ρ (Pi.single i 1)) *ᵥ v) / 2
omit aux_sym_1524 h₀ in
theorem aux_eq_lem_3233 {R : Type} [Field R] [CharZero R] (v : aux_sym_3583 r ℚ) (s : aux_sym_3583 n R) :
    aux_decl_221 R (aux_sym_204 e v) ⬝ᵥ s = -(aux_decl_221 R v ⬝ᵥ aux_sym_6682 (aux_sym_8154 e R s) *ᵥ aux_decl_221 R v) / 2 := by
  rw [show aux_sym_6682 (aux_sym_8154 e R s) = ∑ i, s i • aux_sym_3042 R (aux_sym_6682 (e.ρ (Pi.single i 1))) by
    ext; simp [aux_sym_6682, aux_sym_8154, aux_sym_3042, Fintype.linearCombination_apply, Matrix.sum_apply], sum_mulVec, dotProduct_sum, ← Finset.sum_neg_distrib,
    Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_mulVec, dotProduct_smul, aux_sym_4256]
  simp only [aux_decl_221, aux_sym_204, dotProduct, smul_eq_mul]
  push_cast; ring
include a x
theorem aux_lem_14992 (M : ℕ) (k) : AuxStruct77 D μ₀ (aux_sym_204 e (aux_sym_2832.aux_sym_317 k.1)) fun μ => aux_sym_2832.co M (e.σ μ).1 k := by
  obtain ⟨-, -, 𝓗, h1, -, -, h2, -⟩ := a.aux_sym_4537 g r
  have aux_sym_1403 := (h1 _).1 (h2 M k)
  have c := fun μ m => aux_sym_43 (aux_sym_283 e (μ := μ) m).1.1
  refine ⟨aux_sym_5811 (p := fun μ => aux_sym_1184 (e.σ μ).1) (fun p => (aux_lem_14639 e a.G.f.fld_267 a.l.aux_sym_1008 a.l.aux_sym_8447 aux_sym_1524 h₀ x.ch x.aut).1 _ _) fun μ m =>
    ⟨aux_sym_1403.1 _ ((c μ m).symm ▸ (aux_sym_283 e m).1 :), by rw [c μ m]⟩, fun μ m => ?_, fun s h μ m => ?_⟩
  · have := aux_sym_6938 a.l.aux_sym_1008 a.l.fld_558 a.l.aux_sym_8447 (fun b => (aux_sym_283 e (aux_mem_lem_1275 aux_sym_1524 h₀ b m)).1) (by
      simp only [fun b => (aux_sym_283 e (aux_mem_lem_1275 aux_sym_1524 h₀ b m)).2.2.2]
      exact aux_sym_4537 ((aux_lem_15537 aux_sym_1524 h₀ m).aux_sym_378 ((2 * I) • aux_sym_8154 e ℂ)))
      (fun b => aux_lem_32327 e a.G.f.fld_267 a.l.aux_sym_1008 a.l.aux_sym_8447 ((aux_sym_1524 n D μ₀ h₀).1 _ _ b.2 b.2).2 m) aux_sym_1403
    simpa only [fun b => c _ (aux_mem_lem_1275 aux_sym_1524 h₀ b m)] using this
  · have h' := (G D ℂ 2).neg_mem h
    obtain ⟨-, p1, p2, aux_sym_838⟩ := shift e a.G.f.fld_267 a.l.aux_sym_1008 a.l.aux_sym_8447 aux_sym_1524 h₀ m h'
    rw [(((a.b.hB1 g r).1 _ (aux_sym_283 e (((aux_sym_1524 n D μ₀ h₀).2.1 μ m).1 _ h')).1).2.2.2 M k).1, (((a.b.hB1 g r).1 _ (aux_sym_283 e m).1).2.2.2 M k).1,
      p1, p2, aux_sym_838, aux_eq_lem_3233, map_neg, show ∀ X : AuxNs196 (g + r) ℂ, aux_sym_6682 (-X) = -aux_sym_6682 X from fun _ => rfl, add_mulVec, neg_mulVec, dotProduct_add,
      dotProduct_neg, add_div, aux_sym_9078.ex, mul_add, Complex.exp_add, ← mul_assoc, mul_comm]
    rfl
theorem aux_lem_18085 {θ} (h : θ ∈ B.D.aux_sym_4913) : AuxStruct77 D μ₀ 0 fun μ => θ (e.σ μ).2 := by
  obtain ⟨ψ, p, q⟩ := ((x.aux_lem_9062 B.D).2.1 θ h.1).2.1
  obtain ⟨C, N, b⟩ := h.2
  refine ⟨aux_sym_5811 (fun k => (aux_lem_14639 e a.G.f.fld_267 a.l.aux_sym_1008 a.l.aux_sym_8447 aux_sym_1524 h₀ x.ch x.aut).2 (LinearMap.proj k)) fun μ m =>
    ⟨p _ ⟨_, (aux_sym_283 e m).2.1, rfl⟩, (q _ (aux_sym_283 e m).2.1).symm⟩, fun μ m => ?_, fun s h μ m => ?_⟩
  · refine (((aux_decl_444 1).add (aux_sym_8261 fun i => (aux_lem_15537 aux_sym_1524 h₀ m).aux_sym_378 (I • (aux_sym_3042 ℂ e.α).mulVecLin) (LinearMap.proj i))).aux_sym_9569 C N).le fun t =>
      (b _ (aux_sym_283 e (aux_mem_lem_1275 aux_sym_1524 h₀ t m)).2.1).trans_eq ?_
    congr 3
    exact Eq.trans (by simp [Pi.norm_def, aux_sym_135]) (congrArg _ (aux_sym_283 e (aux_mem_lem_1275 aux_sym_1524 h₀ t m)).2.2.1)
  · rw [(shift e a.G.f.fld_267 a.l.aux_sym_1008 a.l.aux_sym_8447 aux_sym_1524 h₀ m ((G D ℂ 2).neg_mem h)).1, complex_eq_lem_158, one_mul]
theorem aux_eq_lem_7402 (M : ℕ) (k) : ∃ χ f, MatrixDetComplexStruct D μ₀ 0 χ f ∧ ∀ μ F, AuxNs564 D μ₀ μ F → f F = aux_sym_2832.co M (e.σ μ).1 k :=
  ⟨_, (aux_lem_14992 aux_sym_1524 h₀ e a x M k).aux_lem_87 aux_sym_1524 h₀⟩
theorem aux_eq_lem_5831 {θ} (h : θ ∈ B.D.aux_sym_4913) : ∃ f, MatrixDetComplexStruct D μ₀ 0 0 f ∧ ∀ μ F, AuxNs564 D μ₀ μ F → f F = θ (e.σ μ).2 :=
  (aux_lem_18085 aux_sym_1524 h₀ e a x h).aux_lem_87 aux_sym_1524 h₀
omit h₀ in
theorem aux_sym_1796 : auxDef_8021 := fun g => ⟨1, one_pos, fun M _ _ r 𝔲 𝒟 _ B κ _ θ 𝒯 b n D μ₀ e Γ h₀ _ W ⟨T, s, h_step_35953⟩ => ⟨T, fun F m => by
  classical
  obtain ⟨k, P, hP, -, rfl⟩ := s m
  obtain ⟨χ, G, t⟩ : ∃ χ : Fin 𝒟.n × κ → aux_sym_3583 n ℚ, (∀ i, AuxStruct77 D μ₀ (χ i) fun μ => AuxNs6218.aux_sym_2838 𝒟.θ θ (e.σ μ) i) ∧
      ∀ y ∈ D.u, ∀ i j, χ i ⬝ᵥ y = χ j ⬝ᵥ y := by
    refine ⟨_, fun i => (AuxStruct77.aux_sym_176 (aux_lem_14992 aux_sym_1524 h₀ e a x M) (𝒟.α i.1) _).mul (aux_lem_18085 aux_sym_1524 h₀ e a x (b.aux_sym_5811 i.2)), fun y m i j => ?_⟩
    obtain ⟨S, hS, q⟩ := ((a.l.aux_sym_1008 g r).2.2.1 𝔲 _).1 ((e.aux_sym_4960.2 _).2 ⟨y, m, rfl⟩)
    have := fun v => aux_eq_lem_3233 e v y
    simp only [aux_eq_lem_7805, aux_eq_lem_14408, q, aux_eq_lem_11288] at this
    simp only [add_zero, sum_dotProduct, smul_dotProduct, this]
    simp only [nsmul_eq_mul, ← mul_div_assoc, mul_neg, ← Finset.sum_div, Finset.sum_neg_distrib]
    exact congrArg (-· / 2) ((𝒟.hom _ _).2 S hS)
  let ι := fun β : Fin 𝒟.n × κ →₀ ℕ => 0 + ∑ i ∈ β.support, β i • χ i
  choose f p q using fun c => (AuxStruct77.aux_sym_39 (χ := c) (P.support.filter (ι · = c))
    (φ := fun β μ => P.coeff β * ∏ i ∈ β.support, AuxNs6218.aux_sym_2838 𝒟.θ θ (e.σ μ) i ^ β i) fun β m => by
      rw [← (Finset.mem_filter.1 m).2]; exact (AuxStruct77.c _).mul (AuxStruct77.aux_sym_176 G β β.support)).aux_lem_87 aux_sym_1524 h₀
  refine ⟨0, P.support.image ι, f, fun c m => ⟨p c, fun c' m' y u => ?_⟩, fun μ F h => ?_⟩
  · obtain ⟨τ, z⟩ : ∃ τ, ∀ i, χ i ⬝ᵥ y = τ := (isEmpty_or_nonempty _).elim (fun _ => ⟨0, isEmptyElim⟩) fun ⟨j⟩ => ⟨_, fun i => t y u i j⟩
    suffices ∀ c ∈ P.support.image ι, c ⬝ᵥ y = k • τ from (this c m).trans (this c' m').symm
    refine Finset.forall_mem_image.2 fun β m => ?_
    simp only [ι, zero_add, sum_dotProduct, smul_dotProduct, z, ← Finset.sum_smul, ← hP.degree_eq_sum_deg_support m]
  · simp only [fun c => q c μ F h]
    rw [Finset.sum_fiberwise_of_maps_to fun β m => Finset.mem_image_of_mem ι m, MvPolynomial.eval_eq], h_step_35953⟩⟩
end AuxNs1671.aux_sym_2591
