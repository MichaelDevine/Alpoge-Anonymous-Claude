import Proofs.Matrix.MatrixDetLinearMap19
set_option autoImplicit false
noncomputable section
namespace aux_sym_2832.aux_sym_7288.aux_sym_7279
open Matrix Complex aux_sym_9078 Filter Topology Metric
open aux_sym_9078.aux_sym_5475 (complexDef_360 sym aux_sym_7103 auxDef_2809 aux_sym_10930 aux_sym_2041 auxDef_13176)
open aux_sym_9078.aux_sym_6091 (aux_sym_5701 aux_sym_10005 AuxNs1675 AuxStruct17 AuxStruct302 AuxNs457 Eqv auxDef_6215)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open aux_sym_9078.aux_sym_6091.G

theorem aux_lem_21089 {𝔥 : Lie g} {x : AuxNs196 g ℚ} (h : ∀ A ∈ 𝔥, A * x = x * A) {Y : AuxNs196 g ℝ} (hY : Y ∈ aux_sym_4713 𝔥) :
    Y * aux_sym_4062 x = aux_sym_4062 x * Y :=
  sub_eq_zero.1 (mem_of_matrix_submodule_lem_21 (U := 𝔥.toSubmodule) (LinearMap.mulRight ℝ (aux_sym_4062 x) - LinearMap.mulLeft ℝ (aux_sym_4062 x)) ⊥
    (fun A hA => sub_eq_zero.2 ((aux_eq_lem_15563 A x).symm.trans ((congrArg aux_sym_4062 (h A hA)).trans (aux_eq_lem_15563 x A)))) Y hY)

theorem of_matrix_lem_56 {m n : Type} {q N : ℕ} {z : Matrix m n ℤ} (hq : 0 < q) (h : ∀ i j, |z i j| ≤ N) {X : ℝ} (hX : (N : ℝ) ≤ X) :
    aux_sym_5701 (X ^ 1) (aux_decl_38 (aux_sym_8277 q z)) := fun i j => by
  have e : aux_decl_38 (aux_sym_8277 q z) i j = (z i j : ℂ) / q := by simp [aux_decl_38, aux_sym_8277, div_eq_inv_mul]
  rw [e, norm_div, Complex.norm_intCast, Complex.norm_natCast, pow_one]
  refine (div_le_self (abs_nonneg _) (by exact_mod_cast hq)).trans (le_trans ?_ hX)
  exact_mod_cast h i j

theorem aux_decl_363 (l1 : AuxNs382) (aux_sym_1247 : AuxNs459) (aux_sym_1112 : auxDef_12460) (aux_sym_9946 : auxDef_13014) (adm : complexDef_560) (aux_sym_4293 : AuxNs539) (aux_sym_3923 : submoduleDef_124) : aux_sym_2246 := by
  intro g r
  obtain ⟨e₁, h₁⟩ := aux_sym_3923 g r
  obtain ⟨e₂, h₂⟩ := aux_sym_4293 (aux_sym_6975 g) (Fin r)
  obtain ⟨e₃, h₃⟩ := aux_sym_4293 (Fin r) (Fin r)
  obtain ⟨e₄, h₄⟩ := aux_le_lem_373 (Fintype.card (aux_sym_6975 g) + Fintype.card (Fin r)) 0
  refine ⟨(1 + e₁ + 2 * e₂ + 2 * e₃ + e₄) * 21, ?_⟩
  rintro B ε N q v₀ s₀ 𝔥 U L 𝔮 T₀ γ hB hN ⟨hq, h_step_23624, hs₀, aux_sym_6589, hs, ht, hj, -, sU, aux_sym_829⟩ h0 hγ ⟨⟨hT₁, -, aux_sym_6023, -⟩, aux_sym_7754⟩ hA hcomm hε aux_sym_4595
  obtain ⟨P, p1, p2, aux_sym_838⟩ := h₁ 𝔥 U _ B hB hA aux_sym_6023 ht.2.2.1
  have up : ∀ k ≤ 1 + e₁ + 2 * e₂ + 2 * e₃ + e₄, B ^ k ≤ B ^ (1 + e₁ + 2 * e₂ + 2 * e₃ + e₄) :=
    fun k hk => pow_le_pow_right₀ (by linarith) hk
  have aux_sym_6544 : ∀ e : ℕ, ((N : ℝ) + 2) ^ e ≤ B ^ (2 * e) := fun e => by
    rw [pow_mul]; exact pow_le_pow_left₀ (by positivity) (by nlinarith) e
  have x1 := up 1 (by omega)
  have aux_sym_9368 := up e₁ (by omega)
  have aux_sym_9616 := (aux_sym_6544 e₂).trans (up _ (by omega))
  have aux_sym_647 := (aux_sym_6544 e₃).trans (up _ (by omega))
  have aux_sym_3929 := (h₄ B hB).trans (up _ (by omega))
  rw [pow_mul] at aux_sym_4595
  rw [pow_one] at x1
  rw [pow_zero, mul_one] at aux_sym_3929
  generalize B ^ (1 + e₁ + 2 * e₂ + 2 * e₃ + e₄) = X at x1 aux_sym_9368 aux_sym_9616 aux_sym_647 aux_sym_3929 aux_sym_4595
  have hX : 2 ≤ X := hB.trans x1
  have hg : (Fintype.card (aux_sym_6975 g) : ℝ) ≤ X := le_trans (le_add_of_nonneg_right (by positivity)) aux_sym_3929
  have hr : (Fintype.card (Fin r) : ℝ) ≤ X := le_trans (le_add_of_nonneg_left (by positivity)) aux_sym_3929
  have hg' : (g : ℝ) ≤ X := le_trans (by simp) hg
  have hqX : (q : ℝ) ≤ X := le_trans (by exact_mod_cast h_step_23624) (hN.trans x1)
  have small : ∀ k ≤ 20, ¬ 1 ≤ X ^ k * ε := fun k hk h => by
    have a1 := mul_le_mul_of_nonneg_right ((aux_le_lem_8938 hX k).trans
      (pow_le_pow_right₀ (by linarith) (show k + 1 ≤ 21 by omega))) hε
    linarith
  have hc : (aux_sym_8277 q s₀).IsSymm := (hs₀.map _).smul _
  have ad := adm g r _ _ 𝔥 U L 𝔮 hc ht hj
  have hfb := fun T (hT : aux_sym_6115 B T) => of_complex_card_lem_3 hX hg hr (P := fun j k => aux_decl_38 (P j k)) (T := T)
    (fun j k a b => by
      have : ‖aux_decl_38 (P j k) a b‖ = ‖P j k a b‖ := by simp [aux_decl_38, ← Rat.norm_cast_real]
      rw [this, pow_one]
      exact ((aux_sym_838 j k).1 a b).trans aux_sym_9368)
    (of_matrix_lem_56 hq aux_sym_6589 (hN.trans x1)) (of_matrix_lem_56 hq hs (hN.trans x1)) (aux_lem_804 hT.2.1 (by rwa [pow_one]))
  have hem := of_complex_lem_435 (fun j k => aux_decl_38 (P j k)) (aux_decl_38 (aux_sym_8277 q v₀)) (aux_decl_38 (aux_sym_8277 q s₀))
  have hI : AuxStruct101 ((q : ℚ) • aux_sym_8277 q v₀) := by
    rw [aux_sym_8277, smul_inv_smul₀ (Nat.cast_ne_zero.2 hq.ne')]
    exact AuxStruct101.map v₀
  generalize aux_sym_8277 q v₀ = b₀ at ad hfb hem hI
  generalize aux_sym_8277 q s₀ = c₀ at ad hfb hem
  have ge := fun T (hT : T ∈ aux_sym_10858 g r) (h : aux_sym_9078.aux_sym_7570 𝔥 (aux_sym_358 T)) =>
    aux_sym_3431 l1 aux_sym_9946 hT P (fun j k => aux_lem_21089 (aux_sym_838 j k).2 h.2.2) (aux_decl_38 b₀) (aux_decl_38 c₀)
  have aux_sym_6480 : ∀ x, matrixLinearMapRingHomDef_16 (fun j k => aux_decl_38 (P j k)) (aux_decl_38 x) = aux_decl_38 (AuxNs283 P x) := fun x => (aux_eq_lem_10686 (Rat.castHom ℂ) P x).symm
  have fix : ∀ y ∈ aux_sym_9204 ℂ U, matrixLinearMapRingHomDef_16 (fun j k => aux_decl_38 (P j k)) y = y := fun y hy => sub_eq_zero.1
    (mem_of_matrix_submodule_lem_21 (matrixLinearMapRingHomDef_16 (fun j k => aux_decl_38 (P j k)) - LinearMap.id) ⊥
      (fun x hx => sub_eq_zero.2 ((aux_sym_6480 x).trans (congrArg aux_decl_38 (p2 x hx)))) y hy)
  have aux_sym_10976 : ∀ y, matrixLinearMapRingHomDef_16 (fun j k => aux_decl_38 (P j k)) y ∈ aux_sym_9204 ℂ U := fun y =>
    mem_of_matrix_submodule_lem_21 _ _ (fun x _ => (aux_sym_6480 x).symm ▸ aux_sym_8489 ℂ (p1 x)) y (matrix_submodule_mem_lem_2 y)
  have aux_sym_3836 : ∀ v : aux_sym_2832.aux_sym_8656 g r ℝ, aux_sym_267 (v - aux_sym_4062 b₀) = aux_sym_267 v - aux_decl_38 b₀ := fun v => by rw [eq_of_matrix_lem_208, eq_of_matrix_lem_310]
  have cS : ∀ (c : AuxNs4330 r ℚ) (b : aux_sym_2832.aux_sym_8656 g r ℚ) (v : aux_sym_2832.aux_sym_8656 g r ℝ),
      aux_sym_267 (aux_sym_4062 c + (2 : ℝ)⁻¹ • aux_sym_6869 (aux_sym_4062 b) v) = aux_decl_38 c + (2 : ℂ)⁻¹ • matrixLinearMapDef_5 ℂ (aux_decl_38 b) (aux_sym_267 v) := fun c b v => by
    rw [aux_lem_14232, aux_eq_lem_7952, eq_of_matrix_lem_310, ← eq_of_matrix_lem_310 b, show aux_sym_267 (aux_sym_6869 (aux_sym_4062 b) v) = aux_sym_6869 (aux_sym_267 (aux_sym_4062 b)) (aux_sym_267 v) from aux_eq_lem_7659 ofRealHom _ _]
    push_cast
    rfl
  have aux_sym_4959 : ∀ T, aux_sym_2832.aux_sym_7570 𝔮 T → aux_sym_5369 (fun j k => aux_decl_38 (P j k)) (aux_decl_38 b₀) T = 0 ∧
      aux_sym_4354 (fun j k => aux_decl_38 (P j k)) (aux_decl_38 b₀) (aux_decl_38 c₀) T ∈ aux_sym_9204 ℂ L := fun T hT => by
    obtain ⟨a1, a2, a3⟩ := (ad T hT.1).1 hT
    have aux_sym_6438 := complex_mem_of_matrix_submodule_lem_2 a2
    rw [aux_sym_3836] at aux_sym_6438
    rw [cS] at a3
    obtain ⟨g1, g2⟩ := ge T hT.1 a1
    obtain ⟨f, hf⟩ := g2 (fix _ aux_sym_6438)
    exact ⟨by rw [g1, fix _ aux_sym_6438, sub_self, Matrix.mul_zero],
      hf ▸ sub_mem a3 (Submodule.smul_mem _ _ (mem_of_submodule_lem_29 ht.2.2.2 aux_sym_6438 (aux_sym_10976 f)))⟩
  obtain ⟨hPQ, γ₀, b, c, h_step_41139, eγ⟩ := (aux_sym_1112 g r).2.2.1 γ hγ
  have aux_sym_2720 := ((aux_sym_1247 g).2.1 γ₀).1
  have hcs : ((2 : ℚ)⁻¹ • c.map (Int.cast : ℤ → ℚ)).IsSymm := by
    obtain ⟨γ', -, b', c', hc', e⟩ := (((aux_sym_1112 g r).1 ℚ).1 _).1 hPQ
    rw [eγ] at e
    obtain ⟨-, e1, -, e2⟩ := fromBlocks_inj.1 ((reindex _ _).injective e)
    have aux_sym_7858 := (fromBlocks_inj.1 e2).2.1
    rw [(fromCols_inj e1).2, sub_left_inj] at aux_sym_7858
    rwa [aux_sym_7858]
  have hb := AuxStruct101.map b
  have h_step_51065 := AuxStruct101.map c
  have h_step_50173 : AuxStruct101 (aux_sym_345 γ₀.1) := AuxStruct101.map γ₀.1
  rw [← h_step_41139] at hcomm
  generalize b.map (Int.cast : ℤ → ℚ) = b₁ at eγ hb
  generalize c.map (Int.cast : ℤ → ℚ) = c₁ at eγ h_step_51065 hcs
  generalize aux_sym_345 γ₀.1 = γ₁ at eγ aux_sym_2720 h_step_50173 hcomm
  obtain ⟨z0, aux_sym_9445, -⟩ := (aux_sym_9946 g r).1 T₀ h0.1
  have e1 := ((aux_sym_9946 g r).2.1 (aux_sym_358 T₀) h0.1.2 (aux_sym_4028 T₀) _ aux_sym_9445).2.2.2.2 γ₁ aux_sym_2720 b₁ _ hcs
  rw [z0, ← eγ, ← (aux_sym_1247 (g + r)).1] at e1
  have hsy : (aux_sym_9323 T₀ + aux_sym_267 (aux_sym_4062 ((2 : ℚ)⁻¹ • c₁) + (2 : ℝ)⁻¹ • aux_sym_6869 (aux_sym_4062 b₁) (toR γ₁ * aux_sym_4028 T₀))).IsSymm := by
    refine aux_sym_9445.add (IsSymm.map ((hcs.map _).add (IsSymm.smul ?_ _)) _)
    simp only [Matrix.IsSymm, aux_sym_6869, transpose_sub, transpose_mul, transpose_transpose, J_transpose, Matrix.neg_mul,
      Matrix.mul_neg, Matrix.mul_assoc]
    abel
  obtain ⟨-, -, ev, aux_sym_4847, -⟩ := (aux_sym_9946 g r).2.1 _ (((aux_sym_1247 g).2.2.2 γ₁ aux_sym_2720).2 (aux_sym_358 T₀) h0.1.2).1 (toR γ₁ * aux_sym_4028 T₀ + aux_sym_4062 b₁) _ hsy
  rw [← e1] at ev aux_sym_4847
  generalize aux_sym_47 γ.1 T₀ = T₁ at ev aux_sym_4847 hT₁ aux_sym_6023 aux_sym_7754 hA
  obtain ⟨-, a2, a3⟩ := (ad T₀ h0.1).1 h0
  have hu : aux_sym_4062 γ₁ * (aux_sym_4028 T₀ - aux_sym_4062 b₀) ∈ aux_sym_9204 ℝ U := by
    refine mem_of_matrix_submodule_lem_21 ⟨⟨fun y => aux_sym_4062 γ₁ * y, Matrix.mul_add _⟩, fun a y => Matrix.mul_smul _ a y⟩ _ (fun x hx => ?_) _ a2
    have : γ₁ * x = AuxNs283 P (γ₁ * x) := by
      conv_lhs => rw [← p2 x hx]
      simp only [AuxNs283, Matrix.mul_sum, ← Matrix.mul_assoc, hcomm _ (aux_sym_838 _ _).2]
    change aux_sym_4062 γ₁ * aux_sym_4062 x ∈ _
    rw [← aux_eq_lem_15563, this]
    exact aux_sym_8489 ℝ (p1 _)
  have hv1 : aux_sym_4028 T₁ - aux_sym_4062 b₀ = aux_sym_4062 γ₁ * (aux_sym_4028 T₀ - aux_sym_4062 b₀) + aux_sym_4062 (γ₁ * b₀ + b₁ - b₀) := by
    rw [ev, eq_of_matrix_lem_375, eq_of_matrix_lem_295, aux_eq_lem_15563, Matrix.mul_sub]
    change aux_sym_4062 γ₁ * aux_sym_4028 T₀ + _ - _ = _
    abel
  obtain ⟨g1, g2⟩ := ge T₁ hT₁ hA
  have hb' : γ₁ * b₀ + b₁ - b₀ ∈ U := by
    by_contra hn
    obtain ⟨l, h_step_47956, h_step_32988, h_step_8740⟩ := (h₂ N).2 U _ sU hn
    have d := norm_le_of_matrix_lem_8 l _ q hq (by
      rw [smul_sub, smul_add, ← Matrix.mul_smul]; exact ((h_step_50173.mul hI).add (hb.smul q)).aux_sym_60 hI) h_step_32988
    generalize γ₁ * b₀ + b₁ - b₀ = b' at hv1 d
    rw [← aux_sym_3836, hv1, aux_lem_14232, map_add, fix _ (complex_mem_of_matrix_submodule_lem_2 hu), eq_of_matrix_lem_310, aux_sym_6480, add_sub_add_left_eq_sub, ← aux_eq_lem_10887, ← eq_of_matrix_lem_310] at g1
    have s1 := aux_lem_29216 aux_sym_9946 (τ := aux_sym_358 T₁) hT₁.2 (aux_sym_4062 (b' - AuxNs283 P b')) hX hg' (by positivity) (aux_lem_804 aux_sym_6023 x1) (η := X ^ 10 * ε) fun i j =>
      g1 ▸ aux_sym_7754 _ _ (hem.1 i j) (fun T hT => (hfb T hT).1 i j) fun T hT => by rw [(aux_sym_4959 T hT).1]; rfl
    have s2 := norm_le_of_matrix_complex_lem_11 hX (by positivity) hg hr (aux_lem_804 h_step_47956 aux_sym_9616) s1
    rw [eq_of_matrix_lem_310, aux_eq_lem_10887, map_sub, eq_of_matrix_lem_102 l (AuxNs283 P b'), h_step_8740 _ (p1 _), Rat.cast_zero, sub_zero] at s2
    exact small 17 (by norm_num) (d.trans ((mul_le_mul hqX s2 (norm_nonneg _) (by linarith)).trans (le_of_eq (by ring))))
  have aux_sym_3543 : aux_sym_4028 T₁ - aux_sym_4062 b₀ ∈ aux_sym_9204 ℝ U := hv1 ▸ add_mem hu (aux_sym_8489 ℝ hb')
  refine (ad T₁ hT₁).2 ⟨hA, aux_sym_3543, ?_⟩
  have aux_sym_6438 := complex_mem_of_matrix_submodule_lem_2 aux_sym_3543
  have aux_sym_6135 := mem_of_submodule_lem_29 ht.2.2.2 (p := aux_decl_38 (γ₁ * b₀ + b₁ - b₀)) (aux_sym_8489 ℂ hb') (complex_mem_of_matrix_submodule_lem_2 hu)
  rw [aux_sym_3836] at aux_sym_6438
  obtain ⟨f, hf⟩ := g2 (fix _ aux_sym_6438)
  rw [cS] at a3 aux_sym_4847 ⊢
  have aux_sym_5952 : (aux_decl_38 γ₁)ᵀ * J (Fin g) ℂ * aux_decl_38 γ₁ = J (Fin g) ℂ := by
    have := congrArg aux_decl_38 (SymplecticGroup.mem_iff'.1 aux_sym_2720)
    rwa [aux_eq_lem_12289, aux_eq_lem_12289, show aux_decl_38 (J (Fin g) ℚ) = J (Fin g) ℂ from aux_sym_6333 (Rat.castHom ℂ)] at this
  have aux_sym_5581 : ∀ p p' : aux_sym_2832.aux_sym_8656 g r ℚ, aux_decl_38 (matrixLinearMapDef_5 ℚ p p') = matrixLinearMapDef_5 ℂ (aux_decl_38 p) (aux_decl_38 p') := aux_eq_lem_7659 (Rat.castHom ℂ)
  have key : aux_sym_9323 T₁ - (aux_decl_38 c₀ + (2 : ℂ)⁻¹ • matrixLinearMapDef_5 ℂ (aux_decl_38 b₀) (aux_sym_267 (aux_sym_4028 T₁))) =
      aux_sym_9323 T₀ - (aux_decl_38 c₀ + (2 : ℂ)⁻¹ • matrixLinearMapDef_5 ℂ (aux_decl_38 b₀) (aux_sym_267 (aux_sym_4028 T₀))) +
      (2 : ℂ)⁻¹ • matrixLinearMapDef_5 ℂ (aux_decl_38 (γ₁ * b₀ + b₁ - b₀)) (aux_sym_267 (aux_sym_4062 γ₁ * (aux_sym_4028 T₀ - aux_sym_4062 b₀))) +
      aux_decl_38 ((2 : ℚ)⁻¹ • (c₁ + matrixLinearMapDef_5 ℚ b₁ (γ₁ * b₀) - matrixLinearMapDef_5 ℚ b₀ (γ₁ * b₀ + b₁))) := by
    rw [aux_sym_4847, ev, show toR γ₁ = aux_sym_4062 γ₁ from rfl]
    simp only [aux_lem_14232, aux_lem_7235, eq_of_matrix_lem_208, eq_of_matrix_lem_310, eq_of_matrix_lem_469, aux_eq_lem_10887, aux_eq_lem_12289, aux_eq_lem_5473, aux_sym_5581, Matrix.mul_sub, map_add, map_sub,
      LinearMap.add_apply, LinearMap.sub_apply, aux_eq_lem_4350 aux_sym_5952, aux_eq_zero_lem_964, Rat.cast_inv, Rat.cast_ofNat]
    module
  have aux_sym_1912 := add_mem a3 (Submodule.smul_mem _ (2 : ℂ)⁻¹ aux_sym_6135)
  rw [key] at hf ⊢
  refine add_mem aux_sym_1912 (aux_sym_8489 ℂ ?_)
  by_contra hn
  obtain ⟨l, h_step_47956, h_step_32988, h_step_8740⟩ := (h₃ N).2 L _ aux_sym_829 hn
  have d := norm_le_of_matrix_lem_8 l _ (2 * (q * q)) (by positivity) (by
    have := (((h_step_51065.smul q).smul q).add ((aux_lem_1966 hb (h_step_50173.mul hI)).smul q)).aux_sym_60 (aux_lem_1966 hI ((h_step_50173.mul hI).add (hb.smul q)))
    convert this using 1
    simp only [Matrix.mul_smul, map_add, map_smul, LinearMap.smul_apply]
    push_cast
    module) h_step_32988
  have s2 := aux_sym_7754 _ (X ^ 3 * X ^ 14) (hem.2.aux_sym_297 l)
    (fun T hT => norm_le_of_matrix_complex_lem_11 hX (by positivity) hr hr (aux_lem_804 h_step_47956 aux_sym_647) (hfb T hT).2) fun T hT => complex_eq_zero_of_matrix_submodule_lem h_step_8740 _ (aux_sym_4959 T hT).2
  rw [hf, map_sub, map_add, complex_eq_zero_of_matrix_submodule_lem h_step_8740 _ aux_sym_1912, complex_eq_zero_of_matrix_submodule_lem h_step_8740 _ (Submodule.smul_mem _ _ (mem_of_submodule_lem_29 ht.2.2.2 aux_sym_6438 (aux_sym_10976 f))),
    zero_add, sub_zero] at s2
  refine small 20 le_rfl (d.trans ((mul_le_mul (b := X * (X * X)) ?_ s2 (norm_nonneg _) (by positivity)).trans
    (le_of_eq (by ring))))
  push_cast
  gcongr

end aux_sym_2832.aux_sym_7288.aux_sym_7279
