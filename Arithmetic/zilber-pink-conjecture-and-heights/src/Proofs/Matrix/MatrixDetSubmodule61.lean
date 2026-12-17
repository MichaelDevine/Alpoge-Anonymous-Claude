import Proofs.Matrix.MatrixTraceFinrank4
import Proofs.MvPolynomial.MvpolyPolyMatrix76
import Proofs.Matrix.MatrixComplexDeriv22
import Proofs.MvPolynomial.MvpolyMatrixSubmoduleDefs
set_option autoImplicit false
noncomputable section
section
namespace aux_sym_2832.aux_sym_7288.aux_sym_7279
open Matrix Complex aux_sym_9078 Filter Topology Metric
open aux_sym_9078.aux_sym_5475 (complexDef_360 sym aux_sym_7103 auxDef_2809 aux_sym_10930 aux_sym_2041 auxDef_13176)
open aux_sym_9078.aux_sym_6091 (aux_sym_5701 aux_sym_10005 AuxNs1675 AuxStruct17 AuxStruct302 AuxNs457 Eqv auxDef_6215)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open aux_sym_9078.aux_sym_6091.G
theorem aux_lem_32050 (aux_sym_4350 : aux_sym_5475.aux_sym_2033) (aux_sym_3490 : aux_sym_1764) (aux_sym_10256 : aux_sym_3740) (aux_sym_9088 : AuxNs5361) (aux_sym_4651 : aux_sym_7320.auxDef_6398) (aux_sym_9222 : aux_sym_6091.auxDef_11482) (aux_sym_10434 : aux_sym_6091.complexDerivDef_12)
    (aux_sym_5145 : aux_sym_6091.submonoidDef_8) : auxDef_12000 := by
  intro g r R₀ hF₀
  obtain ⟨κ, k₁, hκ⟩ := aux_sym_4651 g 1 one_pos R₀ hF₀.aux_sym_7269 hF₀.aux_sym_73 (by
    rw [inv_one]; exact Nat.one_le_cast.2 (le_trans (by norm_num) hF₀.aux_sym_7269))
  obtain ⟨C, k₂, hC, hT⟩ := aux_sym_9222 g R₀ hF₀.aux_sym_7269 hF₀.aux_sym_73
  obtain ⟨cF, k₃, hF⟩ := aux_sym_10434 g R₀ hF₀.aux_sym_7269 hF₀.aux_sym_73
  obtain ⟨c₂, k₄, h₂⟩ := aux_sym_5145 g R₀ hF₀.aux_sym_7269 hF₀.aux_sym_73
  obtain ⟨e, h_step_22847, he⟩ := aux_sym_3620.aux_le_lem_373 C (2 * κ + 4)
  refine ⟨(e + 1) * (2 * cF + 1 + c₂), (by
    have aux_sym_3389 := fun j => aux_sym_3620.Le.aux_decl_256 (j := j) (aux_sym_3620.up (k := 13) k₁)
    have aux_sym_8407 := fun j => aux_sym_3620.AuxNs1116.aux_decl_256 (j := j) (zero_le_one.trans hC) (aux_sym_3620.aux_le_lem_10282 (k := 13) k₂)
    have aux_sym_6691 := fun j => aux_sym_3620.Le.aux_decl_256 (j := j) (aux_sym_3620.up (k := 13) k₃)
    have aux_sym_5404 := fun j => aux_sym_3620.Le.aux_decl_256 (j := j) (aux_sym_3620.up (k := 13) k₄)
    refine aux_sym_3620.up (aux_sym_3620.aux_sym_302 (k := 13) hF₀.aux_sym_7269 ?_)
    rw [h_step_22847]
    repeat' first
      | with_reducible exact aux_sym_3389 _
      | with_reducible exact aux_sym_8407 _
      | with_reducible exact aux_sym_6691 _
      | with_reducible exact aux_sym_5404 _
      | with_reducible apply aux_sym_3620.Le.add
      | with_reducible apply aux_sym_3620.Le.mul
      | with_reducible apply aux_sym_3620.Le.pow
      | with_reducible apply aux_sym_3620.Le.aux_lem_357
      | with_reducible apply aux_sym_3620.Le.max
      | with_reducible apply aux_sym_3620.AuxNs1116.aux_sym_145
      | with_reducible apply aux_sym_3620.AuxNs1116.aux_decl_221
      | with_reducible apply aux_sym_3620.AuxNs1116.add
      | with_reducible apply aux_sym_3620.AuxNs1116.mul
      | with_reducible apply aux_sym_3620.AuxNs1116.pow
      | with_reducible apply aux_sym_3620.AuxNs1116.max
      | (apply aux_sym_3620.Le.aux_lem_283; decide)
      | (apply aux_sym_3620.AuxNs1116.aux_lem_283; norm_num; done)), ?_⟩
  clear k₁ k₂ k₃ k₄ h_step_22847 hF₀
  intro Γ _ ρ π 𝒯 A B ε N 𝔥 𝔮 T₀ F hA hB hN hS aux_sym_2720 hq h0 hm hb hact aux_sym_7754 hε aux_sym_4595
  have aux_sym_9307 : ∀ τ, aux_sym_9078.aux_sym_7570 𝔥 τ → aux_sym_9078.aux_sym_5787 𝔥 τ := fun τ h => ((aux_sym_9088 g τ).2.1 𝔥 h).1
  have a0 := hq _ h0
  obtain ⟨N', hD, hN'⟩ := (hκ 𝔥 _ (aux_sym_9307 _ a0)).2 N (by positivity) fun x hx => Submodule.span_mono (by
    rintro y ⟨h1, z, h2, h3⟩
    exact ⟨h1, z, h3.symm, fun i j => by exact_mod_cast h2 i j⟩) (aux_sym_2720 hx)
  obtain ⟨v, aux_sym_6589⟩ := ((aux_sym_10256 g 𝔥 _ (aux_sym_9307 _ a0)).2.2.2.1 N').1 hD
  have x1 : B ≤ B ^ (e + 1) := le_self_pow₀ (by linarith) (Nat.succ_ne_zero _)
  have aux_sym_5404 : aux_sym_5701 (B ^ (e + 1)) v := by
    refine aux_lem_804 ((hT 𝔥 _ N' v (aux_sym_9307 _ a0) aux_sym_6589).2.2.1 B (by linarith) hb.2.2.1)
      (le_trans ?_ ((he B hB).trans (pow_le_pow_right₀ (by linarith) (Nat.le_succ _))))
    have : (N' : ℝ) ≤ B ^ (2 * κ) := by
      rw [pow_mul]; exact hN'.trans (pow_le_pow_left₀ (by positivity) (by nlinarith) κ)
    rw [pow_add, ← mul_assoc]
    gcongr
  rw [pow_mul] at aux_sym_4595
  generalize B ^ (e + 1) = X at x1 aux_sym_5404 aux_sym_4595
  have hX : 2 ≤ X := hB.trans x1
  obtain ⟨Φ, hΦ, h_step_30061⟩ := hF (aux_sym_6091.aux_sym_7674 v)
  have hw : ∀ T ∈ aux_sym_10858 g r, aux_sym_5475.aux_sym_1184 (aux_sym_358 T) ∈ aux_sym_7103 g ∧ aux_sym_10930 (aux_sym_5475.aux_sym_1184 (aux_sym_358 T)) = aux_sym_822 (aux_sym_358 T) := fun T hT => by
    have e1 := (aux_sym_4350 g).1 (aux_sym_358 T) hT.2
    exact ⟨by change sym _ ∈ aux_sym_5808 g; rw [e1]; exact hT.2, congrArg aux_sym_822 e1⟩
  have key := h₂ Γ (fun _ => π) 𝒯 A X (X ^ cF * (X ^ cF * X * ε)) v F hA hX
    (fun γ hγ => ⟨aux_lem_804 (hS γ hγ).1 x1, aux_lem_804 (hS γ hγ).2 x1⟩) aux_sym_5404 _ hm (aux_lem_804 hb.2.2.1 x1)
    (hT 𝔥 _ N' v (aux_sym_9307 _ a0) aux_sym_6589).1 (le_trans (le_of_eq (by ring)) aux_sym_4595) fun γ ⟨L, aux_sym_3055, aux_sym_2416⟩ => by
      obtain ⟨aux_sym_8407, aux_sym_6691⟩ := aux_sym_7754 γ ⟨L, aux_sym_3055.trans (by nlinarith), aux_sym_2416⟩
      rw [← hact, ← (hw _ aux_sym_8407.1).2]
      refine ((h_step_30061 _ (hw _ aux_sym_8407.1).1).2 X _ hX (by rw [(hw _ aux_sym_8407.1).2]; exact aux_lem_804 aux_sym_8407.2.2.1 x1)).2 fun p q => ?_
      refine aux_sym_6691 (fun T => Φ (aux_sym_5475.aux_sym_1184 (aux_sym_358 T)) p q) _
        (fun T hT => (hΦ p q).comp (differentiable_pi.2 fun a => hT _ _))
        (fun T hT => ((h_step_30061 _ (hw _ hT.1).1).2 X X hX (by rw [(hw _ hT.1).2]; exact aux_lem_804 hT.2.2.1 x1)).1
          (iff_of_matrix_lem_4.2 aux_sym_5404) p q) fun T h => ?_
      rw [(h_step_30061 _ (hw _ h.1).1).1 (by rw [(hw _ h.1).2]; exact (hT 𝔥 _ N' v (aux_sym_9307 _ (hq T h)) aux_sym_6589).1)]
      rfl
  intro τ hτ
  obtain ⟨-, -, d1, d2, -⟩ := (aux_sym_9088 g _).2.1 𝔥 a0
  exact (d2 _).1 ((d1 _).2 ⟨F.mem τ hτ false, a0.2.1,
    ((aux_sym_3490 g).2.2.1 𝔥 _).1 ((hT 𝔥 _ N' v (aux_sym_9307 _ a0) aux_sym_6589).2.2.2.1 _ (key τ hτ))⟩)
end aux_sym_2832.aux_sym_7288.aux_sym_7279
end
section
namespace aux_sym_2832.aux_sym_7288.aux_sym_7279
open Matrix Complex aux_sym_9078 Filter Topology Metric
open aux_sym_9078.aux_sym_5475 (complexDef_360 sym aux_sym_7103 auxDef_2809 aux_sym_10930 aux_sym_2041 auxDef_13176)
open aux_sym_9078.aux_sym_6091 (aux_sym_5701 aux_sym_10005 AuxNs1675 AuxStruct17 AuxStruct302 AuxNs457 Eqv auxDef_6215)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open aux_sym_9078.aux_sym_6091.G
theorem aux_lem_6221 (l1 : AuxNs382) (aux_sym_1247 : AuxNs459) (aux_sym_1112 : auxDef_12460) (aux_sym_9946 : auxDef_13014) (adm : complexDef_560) (aux_sym_4293 : auxDef_13299) (aux_sym_3923 : auxDef_4697) : auxDef_2493 := by
  intro g r R₀ hF₀
  obtain ⟨e₁, k₁, h₁⟩ := aux_sym_3923 g r R₀ hF₀
  obtain ⟨e₂, k₂, h₂⟩ := aux_sym_4293 (aux_sym_6975 g) (Fin r) R₀ hF₀.aux_sym_7269 (by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]; exact hF₀.c (by omega) (by omega))
  obtain ⟨e₃, k₃, h₃⟩ := aux_sym_4293 (Fin r) (Fin r) R₀ hF₀.aux_sym_7269 (by
    rw [Fintype.card_fin]; exact hF₀.c (by omega) (by omega))
  obtain ⟨e₄, k₄, h₄⟩ := aux_sym_3620.aux_le_lem_373 (Fintype.card (aux_sym_6975 g) + Fintype.card (Fin r)) 0
  refine ⟨(1 + e₁ + 2 * e₂ + 2 * e₃ + e₄) * 21, (by
    have aux_sym_3389 := fun j => aux_sym_3620.Le.aux_decl_256 (j := j) (aux_sym_3620.up (k := 11) k₁)
    have aux_sym_8407 := fun j => aux_sym_3620.Le.aux_decl_256 (j := j) (aux_sym_3620.up (k := 11) k₂)
    have aux_sym_6691 := fun j => aux_sym_3620.Le.aux_decl_256 (j := j) (aux_sym_3620.up (k := 11) k₃)
    have aux_sym_5404 := fun j => aux_sym_3620.Le.aux_decl_256 (j := j) (aux_sym_3620.aux_sym_8093 11 hF₀.aux_sym_73)
    have aux_sym_9087 := fun j => aux_sym_3620.Le.aux_decl_256 (j := j) (aux_sym_3620.aux_sym_8093 11 hF₀.r)
    refine aux_sym_3620.up (aux_sym_3620.aux_sym_302 (k := 11) hF₀.aux_sym_7269 ?_)
    rw [k₄, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    repeat' first
      | with_reducible exact aux_sym_3389 _
      | with_reducible exact aux_sym_8407 _
      | with_reducible exact aux_sym_6691 _
      | with_reducible exact aux_sym_5404 _
      | with_reducible exact aux_sym_9087 _
      | with_reducible apply aux_sym_3620.Le.add
      | with_reducible apply aux_sym_3620.Le.mul
      | with_reducible apply aux_sym_3620.Le.pow
      | with_reducible apply aux_sym_3620.Le.aux_lem_357
      | with_reducible apply aux_sym_3620.Le.max
      | with_reducible apply aux_sym_3620.AuxNs1116.aux_sym_145
      | with_reducible apply aux_sym_3620.AuxNs1116.aux_decl_221
      | with_reducible apply aux_sym_3620.AuxNs1116.add
      | with_reducible apply aux_sym_3620.AuxNs1116.mul
      | with_reducible apply aux_sym_3620.AuxNs1116.pow
      | with_reducible apply aux_sym_3620.AuxNs1116.max
      | (apply aux_sym_3620.Le.aux_lem_283; decide)
      | (apply aux_sym_3620.AuxNs1116.aux_lem_283; norm_num; done)), ?_⟩
  clear k₁ k₂ k₃ k₄ hF₀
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
end
section
namespace aux_sym_2832.aux_sym_7288.aux_sym_7279
open Matrix Complex aux_sym_9078 Filter Topology Metric
open aux_sym_9078.aux_sym_5475 (complexDef_360 sym aux_sym_7103 auxDef_2809 aux_sym_10930 aux_sym_2041 auxDef_13176)
open aux_sym_9078.aux_sym_6091 (aux_sym_5701 aux_sym_10005 AuxNs1675 AuxStruct17 AuxStruct302 AuxNs457 Eqv auxDef_6215)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open aux_sym_9078.aux_sym_6091.G
theorem exp_log_le_lem_102 (c₀ p R₀ : ℕ) (hR₀ : aux_sym_3620.aux_sym_6058 R₀) (k₁ : c₀ ≤ R₀) (k₂ : p ≤ R₀) : ∃ m c : ℕ, m ≤ aux_sym_3620.E 1 R₀ ∧ c ≤ aux_sym_3620.E 1 R₀ ∧
    ∀ Y Z R : ℝ, 2 ≤ Y → Y ≤ Z → Real.exp (-Y) ≤ R → ∃ Q J : ℕ, 0 < Q ∧ J ≤ Q ∧
    (∀ j < J, (j : ℝ) / Q ≤ R / 18) ∧ (Y + Real.log Q) ^ c₀ ≤ Z ^ c ∧ (Y + Real.log Q) ^ c₀ ≤ Real.exp Z ^ (m + 1) ∧
    (Real.exp Z ^ (m + 1)) ^ p * Real.exp Z ≤ J := by
  obtain ⟨k, k₃, hk⟩ := aux_sym_6091.aux_le_lem_5776 (c₀ * p) (c₀ * p + p + 7)
  obtain ⟨D, hD⟩ : ∃ D, D = ((k + 1) * c₀ + 1) * p + 1 := ⟨_, rfl⟩
  have h_step_48837 : (D + 6 : ℝ) ≤ 2 ^ k := by
    have : D + 6 ≤ 2 ^ k := le_trans (le_of_eq (by rw [hD]; ring)) hk
    exact_mod_cast this
  obtain ⟨c, k₄, hc⟩ := aux_sym_3620.aux_le_lem_373 ((D + 6) ^ c₀) c₀
  refine ⟨(k + 1) * c₀, c, (by
    have aux_sym_3389 := fun j => aux_sym_3620.Le.aux_decl_256 (j := j) (aux_sym_3620.aux_sym_8093 0 k₁)
    have aux_sym_8407 := fun j => aux_sym_3620.Le.aux_decl_256 (j := j) (aux_sym_3620.aux_sym_8093 0 k₂)
    refine aux_sym_3620.up (aux_sym_3620.aux_sym_302 (k := 0) hR₀ ?_)
    rw [k₃]
    repeat' first
      | with_reducible exact aux_sym_3389 _
      | with_reducible exact aux_sym_8407 _
      | with_reducible apply aux_sym_3620.Le.add
      | with_reducible apply aux_sym_3620.Le.mul
      | with_reducible apply aux_sym_3620.Le.pow
      | with_reducible apply aux_sym_3620.Le.aux_lem_357
      | with_reducible apply aux_sym_3620.Le.max
      | with_reducible apply aux_sym_3620.AuxNs1116.aux_sym_145
      | with_reducible apply aux_sym_3620.AuxNs1116.aux_decl_221
      | with_reducible apply aux_sym_3620.AuxNs1116.add
      | with_reducible apply aux_sym_3620.AuxNs1116.mul
      | with_reducible apply aux_sym_3620.AuxNs1116.pow
      | with_reducible apply aux_sym_3620.AuxNs1116.max
      | (apply aux_sym_3620.Le.aux_lem_283; decide)
      | (apply aux_sym_3620.AuxNs1116.aux_lem_283; norm_num; done)), (by
    have aux_sym_3389 := fun j => aux_sym_3620.Le.aux_decl_256 (j := j) (aux_sym_3620.aux_sym_8093 0 k₁)
    have aux_sym_8407 := fun j => aux_sym_3620.Le.aux_decl_256 (j := j) (aux_sym_3620.aux_sym_8093 0 k₂)
    refine aux_sym_3620.up (aux_sym_3620.aux_sym_302 (k := 0) hR₀ ?_)
    rw [k₄, hD, k₃]
    repeat' first
      | with_reducible exact aux_sym_3389 _
      | with_reducible exact aux_sym_8407 _
      | with_reducible apply aux_sym_3620.Le.add
      | with_reducible apply aux_sym_3620.Le.mul
      | with_reducible apply aux_sym_3620.Le.pow
      | with_reducible apply aux_sym_3620.Le.aux_lem_357
      | with_reducible apply aux_sym_3620.Le.max
      | with_reducible apply aux_sym_3620.AuxNs1116.aux_sym_145
      | with_reducible apply aux_sym_3620.AuxNs1116.aux_decl_221
      | with_reducible apply aux_sym_3620.AuxNs1116.add
      | with_reducible apply aux_sym_3620.AuxNs1116.mul
      | with_reducible apply aux_sym_3620.AuxNs1116.pow
      | with_reducible apply aux_sym_3620.AuxNs1116.max
      | (apply aux_sym_3620.Le.aux_lem_283; decide)
      | (apply aux_sym_3620.AuxNs1116.aux_lem_283; norm_num; done)), fun Y Z R hY h_step_4428 aux_sym_5404 => ?_⟩
  clear k₁ k₂ k₃ k₄ hR₀
  have hR : 0 < R := (Real.exp_pos _).trans_le aux_sym_5404
  set E := Real.exp Z with h_step_42058
  have h_step_25909 : Z + 1 ≤ E := Real.add_one_le_exp Z
  have aux_sym_4735 : 1 ≤ E := by linarith
  have hYE : Real.exp Y ≤ E := Real.exp_le_exp.2 h_step_4428
  set q := ⌈18 * E⌉₊ with hq
  set J := ⌈E ^ D⌉₊ with aux_sym_5952
  have aux_sym_1323 : 18 * E ≤ q := Nat.le_ceil _
  have q0 : 0 < q := Nat.ceil_pos.2 (by positivity)
  have aux_sym_9461 : 0 < J := Nat.ceil_pos.2 (by positivity)
  have h_step_17208 : (0 : ℝ) < (q * J : ℕ) := by exact_mod_cast mul_pos q0 aux_sym_9461
  have hQ : Real.log (q * J : ℕ) ≤ (D + 5) * Z := by
    have aux_sym_1492 : (q : ℝ) ≤ E ^ 4 := by
      have := (Nat.ceil_lt_add_one (show 0 ≤ 18 * E by positivity)).le
      have h4 : (3 : ℝ) ^ 3 ≤ E ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith) 3
      rw [pow_succ]
      nlinarith
    have aux_sym_2033 : (J : ℝ) ≤ E ^ (D + 1) := by
      have := (Nat.ceil_lt_add_one (show 0 ≤ E ^ D by positivity)).le
      have h4 : 1 ≤ E ^ D := one_le_pow₀ aux_sym_4735
      rw [pow_succ]
      nlinarith
    rw [Real.log_le_iff_le_exp h_step_17208, show (D + 5 : ℝ) = (4 + (D + 1) : ℕ) by push_cast; ring, Real.exp_nat_mul,
      pow_add, Nat.cast_mul]
    exact mul_le_mul aux_sym_1492 aux_sym_2033 (Nat.cast_nonneg _) (by positivity)
  have aux_sym_6438 : (Y + Real.log (q * J : ℕ)) ^ c₀ ≤ ((D + 6) * Z) ^ c₀ :=
    pow_le_pow_left₀ (add_nonneg (by linarith) (Real.log_natCast_nonneg _)) (by linarith) _
  refine ⟨q * J, J, mul_pos q0 aux_sym_9461, Nat.le_mul_of_pos_left J q0, fun j hj => ?_, aux_sym_6438.trans ?_, aux_sym_6438.trans ?_, ?_⟩
  · have h4 : 1 ≤ R * E := by
      have : Real.exp (-Y) * Real.exp Y = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      exact this.ge.trans (mul_le_mul aux_sym_5404 hYE (Real.exp_pos _).le hR.le)
    have h5 : (j : ℝ) ≤ J := by exact_mod_cast hj.le
    rw [div_le_iff₀ h_step_17208, Nat.cast_mul, ← mul_assoc]
    refine h5.trans (le_mul_of_one_le_left (Nat.cast_nonneg _) ?_)
    nlinarith
  · rw [mul_pow]
    exact hc Z (by linarith)
  · refine le_trans ?_ (pow_le_pow_right₀ aux_sym_4735 (Nat.le_succ _))
    rw [pow_mul]
    refine pow_le_pow_left₀ (mul_nonneg (by positivity) (by linarith)) ?_ _
    rw [pow_succ]
    exact mul_le_mul (h_step_48837.trans (pow_le_pow_left₀ zero_le_two (by linarith) k)) (by linarith) (by linarith)
      (by positivity)
  · rw [← pow_mul, ← pow_succ, ← hD]
    exact Nat.le_ceil _
theorem aux_le_lem_6740 (aux_sym_1112 : auxDef_12460) (aux_sym_4723 : auxDef_8349) (aux_sym_6905 : finrankComplexDef_5) (ms : auxDef_2604) (g r : ℕ) (c : ℝ) (hc : 0 < c) (R₀ : ℕ)
    (hF₀ : AuxStruct153 (g + r) R₀) (hc₀ : c⁻¹ ≤ R₀) : ∃ e : ℕ, e ≤ aux_sym_3620.E 25 R₀ ∧
    ∀ (𝔩 : Lie (g + r)) T N, auxDef_12497 c T → aux_sym_2832.aux_sym_5787 𝔩 T → aux_sym_2832.aux_sym_7570 𝔩 T → aux_sym_1601 𝔩 N →
      ∃ q v₀ s₀ 𝔥 U L, AuxNs3239 ((N + 2) ^ e) q v₀ s₀ 𝔥 U L 𝔩 := by
  obtain ⟨e, k₁, he⟩ := ms g r c hc R₀ hF₀.aux_sym_7269 hF₀.aux_sym_73 hF₀.r hc₀
  refine ⟨e, k₁, fun 𝔩 T N h1 h2 h3 h4 => ?_⟩
  obtain ⟨q, v₀, s₀, h_step_24355, a1, a2, a3, aux_sym_6438, aux_sym_6135, aux_sym_1912, a7, aux_sym_10581, aux_sym_6807, h_step_28555, h_step_54587⟩ := he 𝔩 T N h1 h2 h4
  have hα : aux_decl_405 (aux_sym_175 1 (aux_sym_8277 q v₀) (aux_sym_8277 q s₀)) := (((aux_sym_1112 g r).1 ℚ).1 _).2 ⟨1, one_mem _, _, _, (a3.map _).smul _, rfl⟩
  have hu : IsUnit (aux_sym_175 1 (aux_sym_8277 q v₀) (aux_sym_8277 q s₀)).det := SymplecticGroup.symplectic_det hα.1
  have h_step_34141 : aux_sym_9078.aux_sym_8668 (aux_sym_175 1 (aux_sym_8277 q v₀) (aux_sym_8277 q s₀)) h_step_24355 𝔩 := aux_sym_1912
  have aux_sym_8407 := (((aux_sym_4723 g r _ (aux_sym_4723 g r _ hα).1).2.2.2 𝔩 h_step_24355 fun A => by
    rw [h_step_34141, nonsing_inv_nonsing_inv _ hu, ← Matrix.mul_assoc, ← Matrix.mul_assoc, mul_nonsing_inv _ hu,
      Matrix.one_mul, Matrix.mul_assoc, mul_nonsing_inv _ hu, Matrix.mul_one]).2.2 T h1.1).2.1 h3
  obtain ⟨aux_sym_6691, -, aux_sym_5404, -⟩ := (aux_sym_6905 g r T h1.1).2.2.1 h_step_24355 aux_sym_8407.2.1 a7
  exact ⟨q, v₀, s₀, _, _, _, a1, a2, a3, fun i j => by exact_mod_cast aux_sym_6438 i j, fun i j => by exact_mod_cast aux_sym_6135 i j, aux_sym_6691,
    aux_sym_5404 (aux_sym_10581 h3) ▸ h_step_34141, aux_sym_6807, h_step_28555, h_step_54587⟩
theorem aux_lem_11817 (red : auxDef_8290) (aux_sym_4350 : aux_sym_5475.aux_sym_2033) (aux_sym_725 : aux_sym_5475.aux_sym_8014) (aux_sym_2090 : aux_sym_6091.distNormDef) (aux_sym_2347 : aux_sym_6091.aux_sym_2883) (aux_sym_1112 : auxDef_12460) (aux_sym_9946 : auxDef_13014) (aux_sym_8362 : finrankComplexIInfDef)
    (aux_sym_4723 : auxDef_8349) (aux_sym_6905 : finrankComplexDef_5) (ms : auxDef_2604) (aux_sym_2479 : auxDef_8500) (aux_sym_4440 : auxDef_378) (aux_sym_8370 : auxDef_3622) (aux_sym_8947 : auxDef_6230) (aux_sym_4293 : auxDef_13299) : complexDistExpDef_3 := by
  classical
  intro g r c₀ R₀ hF₀ k₀
  obtain ⟨c, k₁, hc, h_step_23599⟩ := red g R₀ hF₀.aux_sym_7269 hF₀.aux_sym_73
  obtain ⟨_, -, hE⟩ := aux_sym_2347 (g + r)
  obtain ⟨aux_sym_519, k₂, hB⟩ := aux_sym_4440 g r R₀ hF₀
  obtain ⟨aux_sym_3783, k₃, hR⟩ := aux_sym_8370 g r c hc _ (hF₀.up 1) k₁
  obtain ⟨aux_sym_8077, k₄, hM⟩ := aux_le_lem_6740 aux_sym_1112 aux_sym_4723 aux_sym_6905 ms g r c hc _ (hF₀.up 1) k₁
  obtain ⟨e, h_step_22847, s1, s2⟩ := aux_sym_8947 g r R₀ hF₀
  obtain ⟨aux_sym_2158, h_step_1136, hC⟩ := aux_sym_4293 (aux_sym_6975 (g + r)) (aux_sym_6975 (g + r)) R₀ hF₀.aux_sym_7269 (by
    rw [Fintype.card_sum, Fintype.card_fin]; exact hF₀.sq)
  obtain ⟨a1, aux_sym_4153⟩ : ∃ a, a = 2 * (aux_sym_519 + 1) * aux_sym_3783 + 2 * aux_sym_8077 := ⟨_, rfl⟩
  obtain ⟨a3, aux_sym_8664⟩ : ∃ a, a = ((a1 + 1 + 2) * (e + 1) + 2) * (e + 1) := ⟨_, rfl⟩
  have h_step_26263 : a3 ≤ aux_sym_3620.E 27 R₀ := (by
    have aux_sym_3389 := fun j => aux_sym_3620.Le.aux_decl_256 (j := j) (aux_sym_3620.up (k := 26) k₂)
    have aux_sym_8407 := fun j => aux_sym_3620.Le.aux_decl_256 (j := j) (aux_sym_3620.up (k := 26) (aux_sym_8258 k₃))
    have aux_sym_6691 := fun j => aux_sym_3620.Le.aux_decl_256 (j := j) (aux_sym_3620.up (k := 26) (aux_sym_8258 k₄))
    have aux_sym_5404 := fun j => aux_sym_3620.Le.aux_decl_256 (j := j) (aux_sym_3620.up (k := 26) h_step_22847)
    refine aux_sym_3620.up (aux_sym_3620.aux_sym_302 (k := 26) hF₀.aux_sym_7269 ?_)
    rw [aux_sym_8664, aux_sym_4153]
    repeat' first
      | with_reducible exact aux_sym_3389 _
      | with_reducible exact aux_sym_8407 _
      | with_reducible exact aux_sym_6691 _
      | with_reducible exact aux_sym_5404 _
      | with_reducible apply aux_sym_3620.Le.add
      | with_reducible apply aux_sym_3620.Le.mul
      | with_reducible apply aux_sym_3620.Le.pow
      | with_reducible apply aux_sym_3620.Le.aux_lem_357
      | with_reducible apply aux_sym_3620.Le.max
      | with_reducible apply aux_sym_3620.AuxNs1116.aux_sym_145
      | with_reducible apply aux_sym_3620.AuxNs1116.aux_decl_221
      | with_reducible apply aux_sym_3620.AuxNs1116.add
      | with_reducible apply aux_sym_3620.AuxNs1116.mul
      | with_reducible apply aux_sym_3620.AuxNs1116.pow
      | with_reducible apply aux_sym_3620.AuxNs1116.max
      | (apply aux_sym_3620.Le.aux_lem_283; decide)
      | (apply aux_sym_3620.AuxNs1116.aux_lem_283; norm_num; done))
  obtain ⟨m, c1, h_step_25434, h_step_3187, hp⟩ := exp_log_le_lem_102 c₀ ((a3 + 2) * aux_sym_2158) (aux_sym_3620.E 27 R₀) (hF₀.aux_sym_7269.E 27) (aux_sym_3620.aux_sym_8093 27 k₀) (by
    have aux_sym_3389 := fun j => aux_sym_3620.Le.aux_decl_256 (j := j) (aux_sym_3620.up (k := 26) k₂)
    have aux_sym_8407 := fun j => aux_sym_3620.Le.aux_decl_256 (j := j) (aux_sym_3620.up (k := 26) (aux_sym_8258 k₃))
    have aux_sym_6691 := fun j => aux_sym_3620.Le.aux_decl_256 (j := j) (aux_sym_3620.up (k := 26) (aux_sym_8258 k₄))
    have aux_sym_5404 := fun j => aux_sym_3620.Le.aux_decl_256 (j := j) (aux_sym_3620.up (k := 26) h_step_22847)
    have aux_sym_9087 := fun j => aux_sym_3620.Le.aux_decl_256 (j := j) (aux_sym_3620.up (k := 26) h_step_1136)
    refine aux_sym_3620.up (aux_sym_3620.aux_sym_302 (k := 26) hF₀.aux_sym_7269 ?_)
    rw [aux_sym_8664, aux_sym_4153]
    repeat' first
      | with_reducible exact aux_sym_3389 _
      | with_reducible exact aux_sym_8407 _
      | with_reducible exact aux_sym_6691 _
      | with_reducible exact aux_sym_5404 _
      | with_reducible exact aux_sym_9087 _
      | with_reducible apply aux_sym_3620.Le.add
      | with_reducible apply aux_sym_3620.Le.mul
      | with_reducible apply aux_sym_3620.Le.pow
      | with_reducible apply aux_sym_3620.Le.aux_lem_357
      | with_reducible apply aux_sym_3620.Le.max
      | with_reducible apply aux_sym_3620.AuxNs1116.aux_sym_145
      | with_reducible apply aux_sym_3620.AuxNs1116.aux_decl_221
      | with_reducible apply aux_sym_3620.AuxNs1116.add
      | with_reducible apply aux_sym_3620.AuxNs1116.mul
      | with_reducible apply aux_sym_3620.AuxNs1116.pow
      | with_reducible apply aux_sym_3620.AuxNs1116.max
      | (apply aux_sym_3620.Le.aux_lem_283; decide)
      | (apply aux_sym_3620.AuxNs1116.aux_lem_283; norm_num; done))
  obtain ⟨c2, k', h2⟩ := aux_sym_3620.aux_le_lem_373 (((m + 1) * a3 : ℕ) : ℝ) 1
  refine ⟨c1 + c2, (by
    have aux_sym_3389 := fun j => aux_sym_3620.Le.aux_decl_256 (j := j) (aux_sym_3620.up (k := 28) h_step_26263)
    have aux_sym_8407 := fun j => aux_sym_3620.Le.aux_decl_256 (j := j) (aux_sym_3620.up (k := 28) (aux_sym_8258 h_step_25434))
    have aux_sym_6691 := fun j => aux_sym_3620.Le.aux_decl_256 (j := j) (aux_sym_3620.up (k := 28) (aux_sym_8258 h_step_3187))
    refine aux_sym_3620.up (aux_sym_3620.aux_sym_302 (k := 28) hF₀.aux_sym_7269 ?_)
    rw [k']
    repeat' first
      | with_reducible exact aux_sym_3389 _
      | with_reducible exact aux_sym_8407 _
      | with_reducible exact aux_sym_6691 _
      | with_reducible apply aux_sym_3620.Le.add
      | with_reducible apply aux_sym_3620.Le.mul
      | with_reducible apply aux_sym_3620.Le.pow
      | with_reducible apply aux_sym_3620.Le.aux_lem_357
      | with_reducible apply aux_sym_3620.Le.max
      | with_reducible apply aux_sym_3620.AuxNs1116.aux_sym_145
      | with_reducible apply aux_sym_3620.AuxNs1116.aux_decl_221
      | with_reducible apply aux_sym_3620.AuxNs1116.add
      | with_reducible apply aux_sym_3620.AuxNs1116.mul
      | with_reducible apply aux_sym_3620.AuxNs1116.pow
      | with_reducible apply aux_sym_3620.AuxNs1116.max
      | (apply aux_sym_3620.Le.aux_lem_283; decide)
      | (apply aux_sym_3620.AuxNs1116.aux_lem_283; norm_num; done)), fun Γ _ ρ π 𝒯 A a lam Y Z δ D hδ hb h_step_4428 => ?_⟩
  clear k₀ k₁ k₂ k₃ k₄ h_step_22847 h_step_1136 h_step_26263 h_step_25434 h_step_3187 k' hF₀
  obtain ⟨aux_sym_8407, aux_sym_6691, aux_sym_5404⟩ := D.base
  have hY := D.two
  have aux_sym_1266 : 1 ≤ Z := by linarith
  obtain ⟨Q, J, q0, aux_sym_1323, ht, aux_sym_1492, aux_sym_4257, aux_sym_9620⟩ := hp Y Z a.R hY h_step_4428 aux_sym_5404
  have h_step_25909 := Real.add_one_le_exp Z
  have x1 : Real.exp Z ≤ Real.exp Z ^ (m + 1) := le_self_pow₀ (by linarith) (Nat.succ_ne_zero _)
  have aux_sym_9368 : (Real.exp Z ^ (m + 1)) ^ a3 ≤ Real.exp (Z ^ (c1 + c2)) := by
    rw [← pow_mul, ← Real.exp_nat_mul, Real.exp_le_exp]
    have := h2 Z (by linarith)
    rw [pow_one] at this
    exact this.trans (pow_le_pow_right₀ aux_sym_1266 (by omega))
  generalize Real.exp Z ^ (m + 1) = X at aux_sym_4257 aux_sym_9620 x1 aux_sym_9368
  have hX : 2 ≤ X := by linarith
  have hYX : Real.exp Y ≤ X := (Real.exp_le_exp.2 h_step_4428).trans x1
  have st : ∀ (N k l : ℕ), (N : ℝ) ≤ X ^ k → (((N + 2) ^ l : ℕ) : ℝ) ≤ X ^ ((k + 2) * l) := fun N k l h => by
    have h1 : 1 ≤ X ^ k := one_le_pow₀ (by linarith)
    have h2 := aux_le_lem_8938 hX k
    have h3 := aux_le_lem_8938 hX (k + 1)
    push_cast
    rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) (by linarith) l
  have aux_sym_9722 : ∀ N : ℕ, N ≤ (N + 2) ^ (e + 1) ∧ (N + 2) ^ e ≤ (N + 2) ^ (e + 1) := fun N =>
    ⟨(Nat.le_add_right N 2).trans (Nat.le_self_pow (Nat.succ_ne_zero _) _), Nat.pow_le_pow_right (by omega) (by omega)⟩
  obtain ⟨aux_sym_10678, n1, aux_sym_6544⟩ : ∃ N : ℕ, X ^ a1 ≤ N ∧ (N : ℝ) ≤ X ^ (a1 + 1) :=
    ⟨_, Nat.le_ceil _, (Nat.ceil_lt_add_one (by positivity)).le.trans
      (le_trans (by linarith [one_le_pow₀ (n := a1) (show (1 : ℝ) ≤ X by linarith)]) (aux_le_lem_8938 hX a1))⟩
  have aux_sym_1186 := st _ _ (e + 1) (st aux_sym_10678 _ (e + 1) aux_sym_6544)
  rw [← aux_sym_8664] at aux_sym_1186
  have aux_sym_9071 := (aux_sym_9722 aux_sym_10678).1
  have aux_sym_9878 := (aux_sym_9722 ((aux_sym_10678 + 2) ^ (e + 1))).1
  have hnm : ∀ j : ℕ, ‖(j : ℂ) / Q - a.c‖ = (j : ℝ) / Q := fun j => by
    rw [aux_sym_6691, sub_zero, norm_div, Complex.norm_natCast, Complex.norm_natCast]
  have key : ∀ j < J, aux_decl_967 lam (a.β (j / Q)) ∈ 𝒯 ∧
      AuxNs4273 (aux_sym_10014 ⊥ (aux_sym_47 δ.1 (aux_decl_967 lam (a.β (j / Q))))).toSubmodule (((aux_sym_10678 + 2) ^ (e + 1) + 2) ^ (e + 1)) ∧
      ∃ (N : ℕ) (γ : aux_sym_5458 (g + r)), (N : ℝ) ≤ Z ^ (c1 + c2) ∧ aux_sym_1601 (aux_sym_10014 ⊥ (aux_decl_967 lam (a.β (j / Q)))) N ∧ AuxNs3229 γ ∧ aux_sym_5701 aux_sym_10678 γ.1 ∧
        aux_sym_5701 aux_sym_10678 γ⁻¹.1 ∧ ∃ q v₀ s₀ 𝔥 U L, AuxNs3239 aux_sym_10678 q v₀ s₀ 𝔥 U L (aux_sym_10014 ⊥ (aux_sym_47 γ.1 (aux_sym_47 δ.1 (aux_decl_967 lam (a.β (j / Q)))))) := by
    intro j hj
    have t1 := ht j hj
    have t0 : 0 ≤ (j : ℝ) / Q := by positivity
    have h_step_12408 := aux_sym_8407.1
    obtain ⟨m1, N, h_step_52644, h_step_27639⟩ := D.aux_sym_6827 j Q q0 (hj.le.trans aux_sym_1323) (by linarith)
    have hball : (j : ℂ) / Q ∈ ball a.c a.R := by rw [mem_ball, dist_eq_norm, hnm]; linarith
    have ok := aux_lem_5384 aux_sym_4350 aux_sym_725 aux_sym_8407 δ
    have e1 : Eqv ((a.R + ‖(j : ℂ) / Q - a.c‖) / (a.R - ‖(j : ℂ) / Q - a.c‖)) (sym (auxDef_2809 δ (a.β a.c)))
      (sym (auxDef_2809 δ (a.β (j / Q)))) := aux_sym_2090 _ _ ok _ hball
    have aux_sym_6643 : sym (auxDef_2809 δ (a.β a.c)) ∈ aux_sym_5808 _ := ok.2.2 (mem_ball_self h_step_12408)
    have aux_sym_3055 : auxDef_2809 δ (a.β (j / Q)) ∈ aux_sym_7103 _ := ok.2.2 hball
    rw [hnm] at e1
    have e2 := ((hE _ aux_sym_6643).2.2.2 _ aux_sym_3055).2
    have aux_sym_7858 := (e2 2 one_le_two ((e2 _ (by rw [le_div_iff₀ (by linarith)]; linarith) e1).2.1 2 (by
      rw [div_le_iff₀ (by linarith)]; linarith))).2.2.2.2.1 _ (aux_sym_6691 ▸ hb)
    have hX2 : 2 * X ≤ X ^ 2 := by nlinarith
    obtain ⟨u1, -, aux_sym_8753⟩ := hB lam _ aux_sym_3055
    have aux_sym_10939 := (aux_sym_8753 (X ^ 2) (by linarith) (by linarith [D.sz]) (aux_lem_804 aux_sym_7858 (by linarith))).2
    rw [(hB lam _ (aux_sym_8407.2.2 hball)).2.1 δ hδ] at u1 aux_sym_10939
    obtain ⟨γ, hγ, hr⟩ := (aux_sym_9946 g r).2.2.2.2.2.2 c h_step_23599 _ u1
    have up : (X ^ 2) ^ aux_sym_519 ≤ (X ^ 2) ^ (aux_sym_519 + 1) := pow_le_pow_right₀ (by linarith) (Nat.le_succ _)
    obtain ⟨g1, g2⟩ := hR _ u1 γ ((X ^ 2) ^ (aux_sym_519 + 1))
      (le_trans (by linarith) (le_self_pow₀ (by linarith) (Nat.succ_ne_zero _)))
      ⟨aux_lem_804 aux_sym_10939.1 up, aux_lem_804 aux_sym_10939.2.1 up, aux_lem_804 aux_sym_10939.2.2 up⟩ hγ hr
    have aux_sym_3485 : ((X ^ 2) ^ (aux_sym_519 + 1)) ^ aux_sym_3783 ≤ aux_sym_10678 := by
      rw [← pow_mul, ← pow_mul, ← mul_assoc]
      exact (pow_le_pow_right₀ (by linarith) (by omega)).trans n1
    have aux_sym_7167 := (aux_sym_2479 g r _ (D.mem m1)).2.2.2 δ hδ
    have h_step_4620 := (aux_sym_2479 g r _ u1).2.2.2 γ hγ
    have aux_sym_7014 := ((aux_sym_4723 g r _ ((aux_sym_1112 g r).2.2.1 γ hγ).1).2.2.2 _ _ h_step_4620).1 γ rfl N
      (((aux_sym_4723 g r _ ((aux_sym_1112 g r).2.2.1 δ hδ).1).2.2.2 _ _ aux_sym_7167).1 δ rfl N h_step_52644)
    have ad := (aux_sym_2479 g r _ hr.1).1
    obtain ⟨q, v₀, s₀, 𝔥, U, L, hG⟩ := hM _ _ N hr (((aux_sym_8362 g r).2.2 _ hr.1).2.2.1 _ ad).1 ad aux_sym_7014
    have hG' := hG.mono (show (N + 2) ^ aux_sym_8077 ≤ aux_sym_10678 by
      have : ((N : ℝ) + 2) ^ aux_sym_8077 ≤ aux_sym_10678 := by
        refine le_trans ?_ ((pow_le_pow_right₀ (by linarith) (show 2 * aux_sym_8077 ≤ a1 by omega)).trans n1)
        rw [pow_mul]
        exact pow_le_pow_left₀ (by positivity) (by linarith) _
      exact_mod_cast this)
    have aux_sym_10046 : (aux_sym_10678 : ℝ) ≤ ((aux_sym_10678 + 2) ^ (e + 1) : ℕ) := Nat.cast_le.2 aux_sym_9071
    exact ⟨m1, of_matrix_lem_315 (s2 _ γ _ _ (aux_lem_804 g1 (aux_sym_3485.trans aux_sym_10046)) (aux_lem_804 g2 (aux_sym_3485.trans aux_sym_10046)) h_step_4620
      (of_matrix_lem_315 (s1 _ _ _ _ _ _ _ _ hG') (aux_sym_9722 aux_sym_10678).2)) (aux_sym_9722 _).2, N, γ,
      (h_step_27639.trans aux_sym_1492).trans (pow_le_pow_right₀ aux_sym_1266 (by omega)), h_step_52644, hγ, aux_lem_804 g1 aux_sym_3485, aux_lem_804 g2 aux_sym_3485, _, _, _, _, _, _, hG'⟩
  obtain ⟨𝒰, u1, aux_sym_8753⟩ := (hC (((aux_sym_10678 + 2) ^ (e + 1) + 2) ^ (e + 1))).1
  obtain ⟨W, -, hW⟩ := Finset.exists_le_card_fiber_of_nsmul_le_card_of_maps_to (s := Finset.range J)
    (f := fun j : ℕ => (aux_sym_10014 ⊥ (aux_sym_47 δ.1 (aux_decl_967 lam (a.β (j / Q))))).toSubmodule) (t := 𝒰) (b := Real.exp Z)
    (fun j hj => aux_sym_8753 _ (key j (Finset.mem_range.1 hj)).2.1) ⟨⊥, aux_sym_8753 _ bot_le⟩ (by
      rw [Finset.card_range, nsmul_eq_mul]
      exact (mul_le_mul_of_nonneg_right ((Nat.cast_le.2 u1).trans (st _ _ aux_sym_2158 aux_sym_1186)) (Real.exp_pos _).le).trans aux_sym_9620)
  obtain ⟨aux_sym_3336, hj0⟩ := Finset.card_pos.1 (Nat.cast_pos.1 ((Real.exp_pos Z).trans_le hW))
  refine ⟨aux_sym_10014 ⊥ (aux_sym_47 δ.1 (aux_decl_967 lam (a.β (aux_sym_3336 / Q)))), Finset.map ⟨fun j : ℕ => (j : ℂ) / Q, fun i j h => by
    exact_mod_cast (div_left_inj' (Nat.cast_ne_zero.2 q0.ne')).1 h⟩ _, by rw [Finset.card_map]; exact hW, fun t h => ?_⟩
  obtain ⟨j, hj, rfl⟩ := Finset.mem_map.1 h
  obtain ⟨f1, f2⟩ := Finset.mem_filter.1 hj
  obtain ⟨aux_sym_2616, aux_sym_9157⟩ := Finset.mem_filter.1 hj0
  obtain ⟨aux_sym_5336, -, N, γ, aux_sym_5555, aux_sym_3657, aux_sym_9236, aux_sym_4183, aux_sym_7150, q, v₀, s₀, 𝔥, U, L, aux_sym_9378⟩ := key j (Finset.mem_range.1 f1)
  have aux_sym_4544 : (aux_sym_10678 : ℝ) ≤ (((aux_sym_10678 + 2) ^ (e + 1) + 2) ^ (e + 1) : ℕ) := Nat.cast_le.2 (aux_sym_9071.trans aux_sym_9878)
  exact ⟨by rw [mem_closedBall, dist_eq_norm]; exact (hnm j).trans_le (ht j (Finset.mem_range.1 f1)), aux_sym_5336,
    LieSubalgebra.toSubmodule_injective (f2.trans aux_sym_9157.symm), N, _, γ, aux_sym_5555, aux_sym_1186.trans aux_sym_9368, aux_sym_3657,
    (key aux_sym_3336 (Finset.mem_range.1 aux_sym_2616)).2.1, aux_sym_9236, aux_lem_804 aux_sym_4183 aux_sym_4544, aux_lem_804 aux_sym_7150 aux_sym_4544, _, _, _, _, _, _, aux_sym_9378.mono (aux_sym_9071.trans aux_sym_9878)⟩
end aux_sym_2832.aux_sym_7288.aux_sym_7279
end
section
namespace aux_sym_2832.aux_sym_7288.aux_sym_7279
open Matrix Complex aux_sym_9078 Filter Topology Metric
open aux_sym_9078.aux_sym_5475 (complexDef_360 sym aux_sym_7103 auxDef_2809 aux_sym_10930 aux_sym_2041 auxDef_13176)
open aux_sym_9078.aux_sym_6091 (aux_sym_5701 aux_sym_10005 AuxNs1675 AuxStruct17 AuxStruct302 AuxNs457 Eqv auxDef_6215)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open aux_sym_9078.aux_sym_6091.G
theorem aux_lem_3386 (en : aux_sym_6091.auxDef_8332) (aux_sym_1247 : AuxNs459) (aux_sym_4350 : aux_sym_5475.aux_sym_2033) (aux_sym_725 : aux_sym_5475.aux_sym_8014) (aux_sym_2347 : aux_sym_6091.aux_sym_2883) (ch : aux_sym_6091.aux_sym_8136) (prop : aux_sym_6091.auxDef_12005) (aux_sym_1112 : auxDef_12460) (aux_sym_9946 : auxDef_13014)
    (aux_sym_3185 : auxDef_11251) (aux_sym_4723 : auxDef_8349) (aux_sym_2479 : auxDef_8500) (aux_sym_4440 : auxDef_378) (fix : auxDef_10392) (adm : complexDef_560) (c1 : auxDef_12000) (c2 : auxDef_2493) (aux_sym_7330 : complexDistExpDef_3) (aux_sym_2815 : auxDef_11606) :
    expDef_67 := by
  intro g r c₀ R₀ hF₀ k₀
  obtain ⟨C, k₁, hC, hE⟩ := en g R₀ hF₀.aux_sym_7269 hF₀.aux_sym_73
  obtain ⟨_, -, h_step_42058⟩ := aux_sym_2347 (g + r)
  obtain ⟨aux_sym_519, k₂, hB⟩ := aux_sym_4440 g r R₀ hF₀
  obtain ⟨c₁, k₃, h₁⟩ := c1 g r R₀ hF₀
  obtain ⟨c₂, k₄, h₂⟩ := c2 g r R₀ hF₀
  obtain ⟨aux_sym_10311, h_step_22847, hA⟩ := aux_sym_7330 g r c₀ R₀ hF₀ k₀
  obtain ⟨c, h_step_1136, hc⟩ := aux_sym_6091.aux_sym_6404.exp_le_lem_228 (((c₁ + c₂) * (aux_sym_519 + 1) * 2 : ℕ) : ℝ) (C + Fintype.card (aux_sym_6975 (g + r)) + 2 * c₁ + 8)
    (2 * c₁ + 3) (Nat.cast_nonneg _) (by clear * - hC; positivity) (by clear * - hC; positivity) aux_sym_10311
  refine ⟨c * aux_sym_10311, (by
    have aux_sym_3389 := fun j => aux_sym_3620.AuxNs1116.aux_decl_256 (j := j) (zero_le_one.trans hC) (aux_sym_3620.aux_le_lem_10282 (k := 29) k₁)
    have aux_sym_8407 := fun j => aux_sym_3620.Le.aux_decl_256 (j := j) (aux_sym_3620.up (k := 29) k₂)
    have aux_sym_6691 := fun j => aux_sym_3620.Le.aux_decl_256 (j := j) (aux_sym_3620.up (k := 29) k₃)
    have aux_sym_5404 := fun j => aux_sym_3620.Le.aux_decl_256 (j := j) (aux_sym_3620.up (k := 29) k₄)
    have aux_sym_9087 := fun j => aux_sym_3620.Le.aux_decl_256 (j := j) (aux_sym_3620.up (k := 29) h_step_22847)
    have aux_sym_7089 := fun j => aux_sym_3620.Le.aux_decl_256 (j := j) (aux_sym_3620.aux_sym_8093 29 hF₀.s)
    refine aux_sym_3620.up (aux_sym_3620.aux_sym_302 (k := 29) hF₀.aux_sym_7269 ?_)
    rw [h_step_1136, Fintype.card_sum, Fintype.card_fin]
    repeat' first
      | with_reducible exact aux_sym_3389 _
      | with_reducible exact aux_sym_8407 _
      | with_reducible exact aux_sym_6691 _
      | with_reducible exact aux_sym_5404 _
      | with_reducible exact aux_sym_9087 _
      | with_reducible exact aux_sym_7089 _
      | with_reducible apply aux_sym_3620.Le.add
      | with_reducible apply aux_sym_3620.Le.mul
      | with_reducible apply aux_sym_3620.Le.pow
      | with_reducible apply aux_sym_3620.Le.aux_lem_357
      | with_reducible apply aux_sym_3620.Le.max
      | with_reducible apply aux_sym_3620.AuxNs1116.aux_sym_145
      | with_reducible apply aux_sym_3620.AuxNs1116.aux_decl_221
      | with_reducible apply aux_sym_3620.AuxNs1116.add
      | with_reducible apply aux_sym_3620.AuxNs1116.mul
      | with_reducible apply aux_sym_3620.AuxNs1116.pow
      | with_reducible apply aux_sym_3620.AuxNs1116.max
      | (apply aux_sym_3620.Le.aux_lem_283; decide)
      | (apply aux_sym_3620.AuxNs1116.aux_lem_283; norm_num; done)), fun Γ _ ρ π 𝒯 A a lam Y δ D hδ hb => ?_⟩
  clear k₀ k₁ k₂ k₃ k₄ h_step_22847 h_step_1136 hF₀
  have hY := D.two
  obtain ⟨h_step_4428, hnum⟩ := hc Y hY
  obtain ⟨𝔮, P, hP, aux_sym_3246⟩ := hA Γ ρ π 𝒯 A a lam Y (Y ^ c) δ D hδ hb h_step_4428
  obtain ⟨t₀, ht₀⟩ : P.Nonempty := Finset.card_pos.1 (Nat.cast_pos.1 ((Real.exp_pos _).trans_le hP))
  obtain ⟨hball, hT₀, h_step_44743, N, N', γ, hN, hN', h_step_40194, hSp, hγ, g1, g2, q, v₀, s₀, 𝔥, U, L, hG⟩ := aux_sym_3246 t₀ ht₀
  refine ⟨_, hT₀, N, N', by rwa [pow_mul], by rwa [pow_mul], h_step_40194, h_step_44743 ▸ hSp,
    aux_sym_2815 g r c₀ Γ ρ π 𝒯 A a lam Y D _ hT₀ ?_⟩
  obtain ⟨h_step_6258, hc0, -⟩ := D.base
  obtain ⟨k, hk, hch⟩ := D.ch
  obtain ⟨k', hk'⟩ : ∃ k', k' = (c₁ + 1) * (k + 1) + 1 := ⟨_, rfl⟩
  have h_step_10441 : (2 : ℝ) ^ k' ≤ Real.exp ((2 * c₁ + 3) * Y) := (aux_sym_6091.aux_sym_6404.exp_le_lem_72 k').trans (Real.exp_le_exp.2 (by
    have : (0 : ℝ) ≤ c₁ := Nat.cast_nonneg _
    rw [hk']; push_cast; nlinarith))
  have hW : 0 ≤ (Y ^ c) ^ aux_sym_10311 := by positivity
  obtain ⟨B, eB⟩ : ∃ B, B = Real.exp (2 * ((Y ^ c) ^ aux_sym_10311 + (C + Fintype.card (aux_sym_6975 (g + r)) + 2 * c₁ + 8) * Y)) := ⟨_, rfl⟩
  obtain ⟨aux_sym_8407, aux_sym_6691, aux_sym_5404, aux_sym_9087, aux_sym_7089⟩ := exp_le_lem_300 C _ _ Y c₁ k' N' hC (Nat.cast_nonneg _) hW hY h_step_10441 hN' eB
  obtain ⟨n, n1, aux_sym_6544⟩ : ∃ n : ℕ, n * 2 ^ k' ≤ P.card ∧ (1 / 4) ^ n * (B ^ (aux_sym_519 + 1)) ^ (c₁ + c₂) ≤ 1 := by
    have hU : 0 ≤ (Y ^ c) ^ aux_sym_10311 + (C + Fintype.card (aux_sym_6975 (g + r)) + 2 * c₁ + 8) * Y := by positivity
    generalize (Y ^ c) ^ aux_sym_10311 + (C + Fintype.card (aux_sym_6975 (g + r)) + 2 * c₁ + 8) * Y = V at hU eB hnum
    refine ⟨⌈(((c₁ + c₂) * (aux_sym_519 + 1) * 2 : ℕ) : ℝ) * V⌉₊, ?_, ?_⟩
    · have := (mul_le_mul (Nat.ceil_lt_add_one (by positivity)).le h_step_10441 (by positivity) (by positivity)).trans
        (hnum.trans hP)
      exact_mod_cast this
    · have h1 := Nat.le_ceil ((((c₁ + c₂) * (aux_sym_519 + 1) * 2 : ℕ) : ℝ) * V)
      generalize ⌈(((c₁ + c₂) * (aux_sym_519 + 1) * 2 : ℕ) : ℝ) * V⌉₊ = n at h1 ⊢
      have h2 : (B ^ (aux_sym_519 + 1)) ^ (c₁ + c₂) ≤ 4 ^ n := by
        rw [eB, ← Real.exp_nat_mul, ← Real.exp_nat_mul]
        refine (Real.exp_le_exp.2 (le_trans (le_of_eq (by push_cast; ring)) h1)).trans ?_
        rw [← mul_one (n : ℝ), Real.exp_nat_mul]
        exact pow_le_pow_left₀ (Real.exp_pos _).le (by linarith [Real.exp_one_lt_d9]) n
      calc _ ≤ (1 / 4 : ℝ) ^ n * 4 ^ n := by gcongr
        _ = 1 := by rw [← mul_pow]; norm_num
  clear eB hnum h_step_10441 hN' hW hP
  have x1 : B ≤ B ^ (aux_sym_519 + 1) := le_self_pow₀ (by linarith) (Nat.succ_ne_zero _)
  have aux_sym_9368 : C * B ^ aux_sym_519 * 1 ≤ B ^ (aux_sym_519 + 1) := by
    rw [mul_one, pow_succ']; exact mul_le_mul_of_nonneg_right aux_sym_6691 (by positivity)
  have aux_sym_9616 : B ^ aux_sym_519 ≤ B ^ (aux_sym_519 + 1) := pow_le_pow_right₀ (by linarith) (Nat.le_succ _)
  have aux_sym_10448 : ∀ e ≤ c₁ + c₂, (1 / 4) ^ n * (B ^ (aux_sym_519 + 1)) ^ e ≤ 1 := fun e he =>
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) he) (by positivity)).trans aux_sym_6544
  obtain ⟨γ₀, p0⟩ := aux_exists_lem_126 aux_sym_1112 hγ
  obtain ⟨δ₀, p1⟩ := aux_exists_lem_126 aux_sym_1112 hδ
  have pp := p0.mul aux_sym_1247 aux_sym_1112 p1
  have aux_sym_4973 : ∀ t ∈ closedBall a.c (a.R / 18), a.β t ∈ aux_sym_7103 (g + r) := fun t ht =>
    h_step_6258.2.2 (closedBall_subset_ball (by linarith [h_step_6258.1]) ht)
  have aux_sym_6643 := h_step_6258.2.2 (mem_ball_self h_step_6258.1)
  have aux_sym_5952 : aux_sym_5701 (Fintype.card (aux_sym_6975 (g + r)) * (Fintype.card (aux_sym_6975 (g + r)) * (N' * Real.exp Y) * N'))
      (aux_sym_10930 (auxDef_2809 (γ * δ) (a.β a.c))) := by
    rw [((aux_sym_4350 _).2.2.2 δ _ aux_sym_6643).2.2.2 γ, ((aux_sym_725 _).2.2 γ).2 _ ((aux_sym_4350 _).2.2.2 δ _ aux_sym_6643).2.1, hc0]
    exact aux_lem_9406 (aux_lem_9406 (iff_of_matrix_lem_4.2 g1) hb) (iff_of_matrix_lem_4.2 g2)
  have z0 : ∀ t ∈ P, aux_sym_2832.aux_sym_7570 (aux_sym_10014 ⊥ (aux_sym_47 (γ * δ).1 (aux_decl_967 lam (a.β t₀)))) (aux_sym_47 (γ * δ).1 (aux_decl_967 lam (a.β t))) := fun t ht => by
    obtain ⟨-, a1, a2, -⟩ := aux_sym_3246 t ht
    obtain ⟨a3, aux_sym_6438⟩ := aux_eq_lem_6100 aux_sym_1247 aux_sym_1112 aux_sym_3185 hγ hδ (D.mem a1)
    obtain ⟨aux_sym_6135, aux_sym_1912⟩ := aux_eq_lem_6100 aux_sym_1247 aux_sym_1112 aux_sym_3185 hγ hδ (D.mem hT₀)
    rw [aux_sym_6438, aux_sym_1912]
    exact aux_lem_13836 aux_sym_1247 aux_sym_1112 aux_sym_4723 hγ ((aux_sym_2479 g r _ aux_sym_6135).2.2.2 γ hγ) (by rw [h_step_44743, ← a2]; exact (aux_sym_2479 g r _ a3).1)
  rw [← (aux_eq_lem_6100 aux_sym_1247 aux_sym_1112 aux_sym_3185 hγ hδ (D.mem hT₀)).2] at hG
  generalize γ * δ = κ at pp aux_sym_5952 z0 hG
  generalize γ₀ * δ₀ = aux_sym_6518 at pp
  have pc : ∀ ω, AuxStruct26 (auxDef_6215 κ ρ ω) (auxDef_6215 aux_sym_6518 π ω) := fun ω => (pp.mul aux_sym_1247 aux_sym_1112 (D.aux_sym_5410 ω)).mul aux_sym_1247 aux_sym_1112 (pp.aux_decl_130 aux_sym_1247 aux_sym_1112)
  have aux_sym_10896 : ∀ ω, aux_sym_47 (auxDef_6215 κ ρ ω).1 (aux_sym_47 κ.1 (aux_decl_967 lam (a.β t₀))) = aux_sym_47 κ.1 (aux_sym_47 (ρ ω).1 (aux_decl_967 lam (a.β t₀))) := fun ω => by
    rw [← (aux_eq_lem_6100 aux_sym_1247 aux_sym_1112 aux_sym_3185 (pc ω).1 pp.1 (D.mem hT₀)).2, ← (aux_eq_lem_6100 aux_sym_1247 aux_sym_1112 aux_sym_3185 pp.1 (D.aux_sym_5410 ω).1 (D.mem hT₀)).2,
      aux_sym_6091.aux_eq_lem_2954, inv_mul_cancel_right]
  have aux_sym_5852 : ∀ w ∈ aux_sym_7103 (g + r), Eqv (3 * 2 ^ k') (sym (auxDef_2809 κ (a.β a.c))) (sym w) → aux_sym_6115 (B ^ aux_sym_519) (aux_decl_967 lam w) := by
    intro w hw he
    have h1 : (1 : ℝ) ≤ 2 ^ k' := one_le_pow₀ one_le_two
    exact ⟨(hB lam w hw).1, (hB lam w hw).2.2 B aux_sym_8407 (D.sz.trans aux_sym_5404) (aux_lem_804
      ((((h_step_42058 _ ((aux_sym_4350 _).2.2.2 κ _ aux_sym_6643).2.1).2.2.2 _ hw).2 _ (by linarith) he).2.2.2.2.1 _ aux_sym_5952) aux_sym_7089)⟩
  have up : ∀ T : aux_sym_3628 (g + r), aux_sym_6115 (B ^ aux_sym_519) T → aux_sym_6115 (B ^ (aux_sym_519 + 1)) T := fun T h =>
    ⟨h.1, aux_lem_804 h.2.1 aux_sym_9616, aux_lem_804 h.2.2.1 aux_sym_9616, aux_lem_804 h.2.2.2.1 aux_sym_9616, aux_lem_804 h.2.2.2.2 aux_sym_9616⟩
  have h_step_1387 : ∀ i j, Differentiable ℂ fun w : complexDef_360 (g + r) => aux_decl_967 lam w i j := fun i j => by
    have : Differentiable ℂ fun w : complexDef_360 (g + r) => sym w i j := by
      simp only [sym, Matrix.of_apply]
      split_ifs <;> exact differentiable_apply _
    exact this.add_const _
  have aux_sym_7754 : ∀ ω, AuxNs457 A (c₁ + 1) ω → aux_sym_6115 (B ^ aux_sym_519) (aux_sym_47 (auxDef_6215 κ ρ ω).1 (aux_sym_47 κ.1 (aux_decl_967 lam (a.β t₀)))) ∧
      AuxNs6466 (aux_sym_10014 ⊥ (aux_sym_47 κ.1 (aux_decl_967 lam (a.β t₀)))) (B ^ (aux_sym_519 + 1)) ((1 / 4) ^ n)
        (aux_sym_47 (auxDef_6215 κ ρ ω).1 (aux_sym_47 κ.1 (aux_decl_967 lam (a.β t₀)))) := fun ω hω => by
    have s1 := (ch _ k a h_step_6258).2.2 Γ ρ A _ ω hch hω
    rw [← hk'] at s1
    obtain ⟨s2, aux_sym_7098⟩ := ((ch _ k' a h_step_6258).1 _ s1).2.2 _ _ ((aux_sym_725 _).2.2 κ).1 fun v aux_sym_6589 => ((aux_sym_4350 _).2.2.2 κ v aux_sym_6589).2.1
    have aux_sym_3055 := ((aux_sym_4350 _).2.2.2 (ρ ω) _ (aux_sym_4973 t₀ hball)).2.1
    rw [aux_sym_10896, ← (hB lam _ (aux_sym_4973 t₀ hball)).2.1 _ (D.aux_sym_5410 ω).1, ← (hB lam _ aux_sym_3055).2.1 κ pp.1]
    have aux_sym_9858 := aux_sym_5852 _ ((aux_sym_4350 _).2.2.2 κ _ aux_sym_3055).2.1 (prop _ k' 0 _ _ (fun _ => 0) 0 ∅ s2 (differentiable_const _) aux_sym_7098
      (fun _ _ _ => norm_zero.le) (fun z hz => absurd hz (Finset.notMem_empty z)) (by simp) t₀ hball).2
    exact ⟨aux_sym_9858, up _ aux_sym_9858, fun F M hF hM h0 => (prop _ k' n _ _ (fun w => F (aux_decl_967 lam w)) M P s2 (hF _ h_step_1387) aux_sym_7098
      (fun w hw he => hM _ (up _ (aux_sym_5852 w hw he))) (fun t ht => ⟨(aux_sym_3246 t ht).1, h0 _ (by
        rw [aux_sym_6091.eq_of_complex_lem_318, (hB lam _ (aux_sym_4973 t (aux_sym_3246 t ht).1)).2.1 κ pp.1]; exact z0 t ht)⟩) n1 t₀ hball).1⟩
  have wd : ∀ ω ∈ A, AuxNs457 A (c₁ + 1) ω := fun ω hω => ⟨[ω], by simp, by simpa using hω, by simp⟩
  have v1 := (aux_sym_7754 1 ⟨[], by simp, by simp, rfl⟩).1
  rw [map_one, aux_sym_324] at v1
  have s0 : aux_sym_2832.aux_sym_358 (aux_sym_47 κ.1 (aux_decl_967 lam (a.β t₀))) ∈ aux_sym_5808 g := v1.1.right
  have F := aux_sym_6091.aux_lem_7812 aux_sym_1247 D.pure fun _ => aux_sym_6518
  have hm : ∀ T ∈ 𝒯, (fun _ => aux_sym_2832.aux_sym_358 (aux_sym_47 κ.1 T)) ∈ aux_sym_6091.aux_sym_192 (fun _ => aux_sym_6518) '' ((fun T _ => aux_sym_2832.aux_sym_358 T) '' 𝒯) := fun T hT =>
    ⟨_, ⟨T, hT, rfl⟩, funext fun _ => (pp.aux_sym_358 aux_sym_1247 aux_sym_1112 aux_sym_9946 (D.mem hT)).symm⟩
  have ad := adm g r _ _ 𝔥 U L _ ((hG.2.2.1.map _).smul _) hG.2.2.2.2.2.1 hG.2.2.2.2.2.2.1
  have pu := h₁ Γ (auxDef_6215 κ ρ) (auxDef_6215 aux_sym_6518 π) _ A _ _ N' 𝔥 _ _ F D.gen (aux_sym_8407.trans x1) (aux_sym_9087.trans x1) (fun ω hω => by
      obtain ⟨a1, -, a2, -⟩ := (aux_sym_7754 ω (wd ω hω)).1
      have a3 : aux_sym_2832.aux_sym_358 _ ∈ aux_sym_5808 g := a1.2
      rw [(pc ω).aux_sym_358 aux_sym_1247 aux_sym_1112 aux_sym_9946 v1.1] at a2 a3
      have aux_sym_6438 := (hE _ s0).1 (auxDef_6215 aux_sym_6518 π ω)
      exact ⟨iff_of_matrix_lem_4.1 (aux_lem_804 (((hE _ s0).2.2.2 _ a3).1 _ 1 _ zero_le_one v1.2.2.1 a2 fun x => by
          rw [one_pow, one_mul]; exact (aux_sym_6438 x).le) aux_sym_9368),
        iff_of_matrix_lem_4.1 (aux_lem_804 (((hE _ a3).2.2.2 _ s0).1 _ 1 (aux_sym_2041 ℝ (auxDef_6215 aux_sym_6518 π ω)⁻¹) zero_le_one a2 v1.2.2.1 fun x => by
          rw [one_pow, one_mul, ← aux_sym_6438, Matrix.mulVec_mulVec, aux_eq_lem_14832, Matrix.one_mulVec]) aux_sym_9368)⟩)
    hG.2.2.2.2.2.2.2.1 (fun T hT => ((ad T hT.1).1 hT).1) (z0 t₀ ht₀) (hm _ hT₀) (up _ v1)
    (fun ω => (pc ω).aux_sym_358 aux_sym_1247 aux_sym_1112 aux_sym_9946 v1.1) (fun ω ⟨L, a1, a2⟩ => (aux_sym_7754 ω ⟨L, a1.trans (Nat.le_succ _), a2⟩).2)
    (by positivity) (aux_sym_10448 _ (Nat.le_add_right _ _))
  intro ω hω
  have a1 := h₂ _ _ N' q v₀ s₀ 𝔥 U L _ _ _ (aux_sym_8407.trans x1) (aux_sym_9087.trans x1) hG (z0 t₀ ht₀) (pc ω).1 (aux_sym_7754 ω (wd ω hω)).2
    (by rw [aux_sym_10896]; exact pu _ (hm _ (D.aux_sym_472 ω _ hT₀))) (fun x hx => by
      rw [← (pc ω).2]
      refine fix g ((fun τ => τ false) '' _) _ x ⟨_, _, hm _ hT₀, rfl⟩ ?_ (F.four false ω) ?_ ?_
      · rintro _ ⟨τ, hτ, rfl⟩
        exact F.mem τ hτ false
      · rintro _ ⟨τ, hτ, rfl⟩
        exact ⟨_, F.aux_sym_472 ω⁻¹ τ hτ, by rw [← map_inv]⟩
      · rintro _ ⟨τ, hτ, rfl⟩
        exact aux_lem_21089 hx (pu τ hτ).2.2) (by positivity) (aux_sym_10448 _ (Nat.le_add_left _ _))
  have a2 := aux_lem_13836 aux_sym_1247 aux_sym_1112 aux_sym_4723 (pp.aux_decl_130 aux_sym_1247 aux_sym_1112).1 (aux_lem_2776 κ ((aux_sym_2479 g r _ (D.mem hT₀)).2.2.2 κ pp.1)) a1
  rwa [aux_sym_10896, ← (aux_eq_lem_6100 aux_sym_1247 aux_sym_1112 aux_sym_3185 (pp.aux_decl_130 aux_sym_1247 aux_sym_1112).1 pp.1 (D.mem (D.aux_sym_472 ω _ hT₀))).2, inv_mul_cancel, aux_sym_324] at a2
end aux_sym_2832.aux_sym_7288.aux_sym_7279
end
