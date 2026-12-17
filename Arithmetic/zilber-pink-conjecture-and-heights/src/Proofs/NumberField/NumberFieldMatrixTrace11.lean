import Proofs.NumberField.NumberFieldMatrixTrace12
import Proofs.NumberField.NumberFieldMatrixTraceExists
import Proofs.NumberField.NumberFieldMatrixSubmoduleDefs
set_option autoImplicit false
noncomputable section
section
namespace aux_sym_2832.aux_sym_6662
open Matrix Complex aux_sym_9078 NumberField
open aux_sym_2832.aux_sym_7288 (AuxStruct297 complexDef_631 aux_sym_9507 aux_sym_638 aux_sym_9860 auxDef_11161 auxDef_12950 auxDef_13032 auxDef_14249 numberFieldFinrankRingHomDef_39 auxDef_6 submoduleDef_146 ht aux_sym_7418 complexDef_221 AuxNs3849 aux_sym_7939 numberFieldComplexDef_9 aux_sym_10314 complexDef_463 AuxNs104 aux_sym_9930 aux_sym_7848)
open aux_sym_2832.aux_sym_2594 (aux_sym_9152 aux_sym_2926 Ext AuxNs474 aux_sym_6067 aux_sym_5841 numberFieldFinrankFinsetDef_15 traceFinrankDef_2)
open aux_sym_2832.aux_sym_7288.G (aux_sym_3549 aux_sym_8489 mem_of_matrix_submodule_lem_21 linear_map_iff_of_matrix_submodule_lem mem_of_matrix_submodule_lem_8 mem_of_matrix_submodule_lem_16 aux_decl_596 aux_sym_10238 aux_iff_lem_2036 aux_sym_4684 aux_sym_154 pp aux_sym_7290)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g g₀ g₁ r : ℕ}
theorem aux_lem_4509 : Ext → traceDef_5 → submoduleDef_77 → matrixSubmoduleDef_10 → matrixDef_252 → auxDef_14266 := by
  intro E hO hR hS hK g r R₀ h_step_33566 hg hr
  obtain ⟨h_step_42461, aux_sym_7225, hO⟩ := hO r R₀ h_step_33566 hr
  obtain ⟨aux_sym_2847, aux_sym_9583, hR⟩ := hR g r R₀ h_step_33566 hg hr
  obtain ⟨cS, aux_sym_9270, hS⟩ := hS g r R₀ h_step_33566 hg hr
  have aux_sym_8407 := AuxNs518.aux_decl_6.pow aux_sym_2847
  have aux_sym_6691 := ((AuxNs518.const 2).mul (AuxNs518.aux_decl_6.pow h_step_42461)).mul (aux_sym_8407.mul aux_sym_8407)
  obtain ⟨c, aux_sym_10091, hc⟩ := (((((AuxNs518.const 2).mul aux_sym_6691).mul aux_sym_6691).add ((aux_sym_8407.add (AuxNs518.const 2)).pow cS)).add AuxNs518.aux_decl_6).aux_sym_249 (aux_sym_3620.aux_sym_302 (k := 11) h_step_33566 (by repeat' first | (apply aux_sym_3620.Le.aux_decl_227; with_reducible assumption) | (apply aux_sym_3620.Le.aux_decl_28; with_reducible assumption; decide) | (apply aux_sym_3620.Le.aux_lem_283; decide) | (with_reducible first | apply aux_sym_3620.Le.add | apply aux_sym_3620.Le.mul | apply aux_sym_3620.Le.pow | apply aux_sym_3620.Le.aux_lem_357 | apply aux_sym_3620.Le.card_lem_99 | apply aux_sym_3620.Le.card_lem_42 | apply aux_sym_3620.Le.card_lem_123 | apply aux_sym_3620.Le.card_option_lem_6 | apply aux_sym_3620.Le.card_lem_83 | apply aux_sym_3620.Le.card_lem_54)))
  clear aux_sym_8407 aux_sym_6691
  refine ⟨c, aux_sym_10091, fun σ T T' u Y 𝔨 B L mm t ad => ?_⟩
  replace hc := hc (Y + 2) (by omega)
  beta_reduce at hc
  obtain ⟨m1, -, -, -, aux_sym_8362, aux_sym_4723, aux_sym_6905⟩ := E.aux_sym_2765
  obtain ⟨D₀, χ, h_step_37084, h_step_2347, hχ, ho⟩ := hO L Y t.1.2.1 t.2.2.2
  obtain ⟨D, P, aux_sym_10601, pj, hB⟩ := hR (aux_sym_358 T) mm.src.2 B Y t.2.2.1 fun w h => mem_of_matrix_submodule_lem_21 (U := 𝔨.toSubmodule)
    (mulRightLinearMap _ ℝ (aux_sym_4062 w)) _ (fun a x => by
      have := aux_sym_8489 (K := ℝ) (t.1.2.2.1 a x w h)
      rwa [aux_sym_7288.G.aux_sym_9370] at this) _ (((aux_sym_6905 g r T mm.src).2.1 _ _ _ t.1).1.1 ad).1.2.2
  obtain ⟨P', pj', hP⟩ := hK g r σ _ _ _ D P mm.pure pj
  obtain ⟨γ, h_step_22272, B', aux_sym_7403, st, s1, s2, hB'⟩ := hS (aux_sym_358 T') mm.tgt.2 D P' pj'
  obtain ⟨aux_sym_7014, k⟩ := trace_eq_zero_of_matrix_ring_hom_lem E mm t.1 ad pj.2.1 hB hP pj.1
  clear hO hR hS hK hP hB
  have D1 : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.2 pj.1.ne'
  have D2 : (D₀ : ℚ) ≠ 0 := Nat.cast_ne_zero.2 h_step_37084.ne'
  have hq : ∀ X : AuxNs4330 r ℚ, X.IsSymm → (D₀ : ℚ) • X - (of fun i j => ((χ i j).map (Int.cast : ℤ → ℚ) * X).trace) ∈ L :=
    fun X x => mem_of_matrix_submodule_lem_8 (K := ℚ) (ho ℚ X x)
  have aux_sym_9241 : ∀ X : AuxNs4330 r ℚ, X.IsSymm → (∀ i j, ((χ i j).map (Int.cast : ℤ → ℚ) * X).trace = 0) → X ∈ L := fun X x h => by
    have := hq X x
    rwa [show (of fun i j => ((χ i j).map (Int.cast : ℤ → ℚ) * X).trace) = 0 from Matrix.ext h, sub_zero,
      Submodule.smul_mem_iff _ D2] at this
  have aux_sym_4960 : ∀ a b : aux_sym_2832.aux_sym_8656 g r ℚ, (matrixLinearMapDef_5 ℚ a b).IsSymm := fun a b => ((m1 g r).1 ℚ 0 0 0 0 0 a b 0 0).2.2.2.1
  have bL : ∀ a b, aux_sym_4831 D P' a → aux_sym_4831 D P' b → matrixLinearMapDef_5 ℚ a b ∈ L := fun a b x y =>
    aux_sym_9241 _ (aux_sym_4960 a b) fun i j => aux_sym_7014 _ (hχ i j).2.2.2 a b x y
  obtain ⟨pr, r1, r2, aux_sym_1252⟩ : ∃ pr : aux_sym_2832.aux_sym_8656 g r ℚ →ₗ[ℚ] aux_sym_2832.aux_sym_8656 g r ℚ, (∀ w, aux_sym_4831 D P' (pr w)) ∧
      (∀ w, AuxNs283 (P'.map (Int.castRingHom ℚ)) w = (D : ℚ) • pr w) ∧ ∀ w, aux_sym_10647 1 w → aux_sym_10647 D (pr w) :=
    ⟨(D : ℚ)⁻¹ • AuxNs283 (P'.map (Int.castRingHom ℚ)), fun w => by
      rw [LinearMap.smul_apply, ← map_smul]; exact of_matrix_lem_190 pj'.2.1 _, fun w => (smul_inv_smul₀ D1 _).symm,
      fun w ⟨_, W, e⟩ => ⟨pj.1, AuxNs283 P' W, by
        rw [Nat.cast_one, one_smul] at e
        rw [LinearMap.smul_apply, smul_inv_smul₀ D1, ← e]; exact aux_eq_lem_10686 (Int.castRingHom ℚ) P' W⟩⟩
  obtain ⟨p, s, hs, hw⟩ := (aux_sym_6905 g r T' mm.tgt).1
  obtain ⟨n₁, -, v1, aux_sym_1344⟩ := aux_eq_lem_13894 E (one_mem _) p hs mm.tgt
  have aux_sym_4629 := (aux_sym_4723 g r _ (aux_lem_23128 E (one_mem _) p hs)).2.2.1 ⊥ T' mm.tgt
  rw [show toR (1 : AuxNs196 g ℚ) = 1 from aux_sym_7288.G.matrix_eq_lem_314, Matrix.one_mul] at v1 aux_sym_1344
  generalize complexDef_601 (aux_sym_175 1 p s) T' = T₁ at hw n₁ v1 aux_sym_1344 aux_sym_4629
  have a₁ := ((aux_sym_8362 g r).2.2 T₁ n₁).1
  obtain ⟨t₁, le₁, e₁, -⟩ := (aux_sym_6905 g r T₁ n₁).2.2.1 _ a₁.2.1 (LieSubalgebra.le_normalizer _ hw)
  obtain ⟨-, aux_sym_6589, hss⟩ := ((aux_sym_6905 g r T₁ n₁).2.1 _ _ _ t₁).1.1 (by rw [← e₁ hw]; exact a₁)
  have mem : ∀ (c : ℤ) v X, aux_sym_241 (c : ℚ) 0 (v + (c : ℚ) • p) (X + matrixLinearMapDef_5 ℚ p v + (2 * c : ℚ) • s) ∈ aux_sym_2832.aux_decl_364 T₁ →
      aux_sym_241 (c : ℚ) 0 v X ∈ aux_sym_2974 ⊥ T' := fun c v X h => (aux_sym_4629 _).2 (by
    rw [aux_lem_19807 E (one_mem _) p hs c aux_sym_7288.G.aux_lem_26010]
    simpa [aux_eq_lem_16168, aux_sym_2974] using le_sup_left (b := aux_decl_215 g ⊥) h)
  have h_step_51756 : aux_decl_233 (aux_sym_2832.aux_decl_364 T₁) ≤ B'.comap (mulLeftLinearMap _ ℚ (aux_sym_345 γ.1)) := fun v h => (hB' v).2 (iff_of_matrix_lem_22.2
    (sub_eq_zero.1 (Matrix.ext fun i j => aux_eq_zero_lem_815 fun N aux_sym_3759 => by
      obtain ⟨b, z, n, -, hz, -, e, -⟩ := k 0 v (-matrixLinearMapDef_5 ℚ p v) (mem _ _ _ (by
        simpa using le₁ ((aux_iff_lem_156 E t₁).2 ⟨0, zero_mem _, v, h, 0, zero_mem _, rfl⟩))) N aux_sym_3759
      obtain ⟨x, hx⟩ := (aux_iff_lem_142.1 hz).2 i j
      simp only [Int.cast_zero, zero_smul, sub_zero] at e
      exact ⟨x, by rw [e, hx]; simp⟩)).symm)
  have lL : aux_decl_287 (aux_sym_2832.aux_decl_364 T₁) ≤ L := fun S h => aux_sym_9241 S (t₁.2.1 S h) fun i j => aux_eq_zero_lem_815 fun N aux_sym_3759 => by
    obtain ⟨b, z, n, -, -, -, -, e⟩ := k 0 0 S (mem _ _ _ (by
      simpa using le₁ ((aux_iff_lem_156 E t₁).2 ⟨0, zero_mem _, 0, zero_mem _, S, h, rfl⟩))) N aux_sym_3759
    simpa using e _ (hχ i j).2.2.2
  have aux_sym_6713 := k 1 (-p) (-((2 : ℚ) • s)) (mem _ _ _ (by simpa [aux_eq_zero_lem_964, aux_sym_237] using hw))
  simp only [Int.cast_one, one_smul, r2, ← smul_sub] at aux_sym_6713
  obtain ⟨w, aux_sym_8790⟩ : ∃ w, -p - pr (-p) = w := ⟨_, rfl⟩
  have aux_sym_9191 : ∀ b z (N : ℕ), (D : ℚ) • (-p - b - pr (-p - b)) = (N : ℚ) • z → b = w - (D : ℚ)⁻¹ • (N : ℚ) • z + pr b :=
    fun b z N e => by rw [← e, inv_smul_smul₀ D1, ← aux_sym_8790, map_sub]; abel
  have aux_sym_1254 : aux_sym_10647 D w := by
    obtain ⟨b, z, -, hb, hz, -, e, -⟩ := aux_sym_6713 1 one_pos
    have := ((hb.aux_sym_148 pj.1 (one_dvd _)).aux_sym_60 (aux_sym_1252 b hb)).add ((hz.aux_decl_448 pj.1).aux_sym_148 pj.1 (by simp))
    nth_rewrite 1 [aux_sym_9191 b z 1 e] at this
    simpa using this
  have aux_sym_687 := Nat.mul_pos pj.1 pj.1
  obtain ⟨X, aux_sym_4936⟩ : ∃ X, -((2 : ℚ) • s) + matrixLinearMapDef_5 ℚ (-p) w = X := ⟨_, rfl⟩
  have aux_sym_7779 : X.IsSymm := aux_sym_4936 ▸ (hs.smul _).neg.add (aux_sym_4960 _ _)
  obtain ⟨Ω, eΩ⟩ : ∃ Ω, (of fun i j => ((χ i j).map (Int.cast : ℤ → ℚ) * X).trace) = Ω := ⟨_, rfl⟩
  have h_step_19559 : aux_sym_10647 (D * D) Ω := eΩ ▸ aux_iff_lem_142.2 ⟨aux_sym_687, fun i j => by
    obtain ⟨q, q0, V, aux_sym_10544⟩ := exists_of_matrix_lem_7 (-p)
    obtain ⟨b, z, n, hb, hz, hn, e, e'⟩ := aux_sym_6713 q q0
    obtain ⟨x, hx⟩ := e' _ (hχ i j).2.2.2
    obtain ⟨y, hy⟩ := (((hn.aux_sym_148 aux_sym_687 (one_dvd _)).add ((((aux_sym_10647.int V).aux_sym_6869 hz).aux_decl_448 pj.1).aux_sym_148 aux_sym_687 (by simp))).aux_sym_60
      (aux_sym_1254.aux_sym_6869 (aux_sym_1252 b hb))).trace (χ i j)
    have : X = (-((2 : ℚ) • s) + matrixLinearMapDef_5 ℚ (-p) b - n) + (n + (D : ℚ)⁻¹ • matrixLinearMapDef_5 ℚ (V.map Int.cast) z - matrixLinearMapDef_5 ℚ w (pr b)) -
        matrixLinearMapDef_5 ℚ (pr (-p)) (pr b) := by
      rw [← aux_sym_4936, aux_sym_10544]
      exact aux_sym_4145 (aux_sym_9191 b z q e) aux_sym_8790 _ _
    refine ⟨(D * D : ℕ) * (q * x) + y, ?_⟩
    rw [of_apply, this, Matrix.mul_sub, Matrix.mul_add, trace_sub, trace_add, hx, aux_sym_7014 _ (hχ i j).2.2.2 _ _ (r1 _) (r1 _),
      sub_zero, mul_add, ← hy]
    push_cast
    rfl⟩
  obtain ⟨c₀, sc, aux_sym_7769, aux_sym_4538⟩ : ∃ c₀ : AuxNs4330 r ℚ, c₀.IsSymm ∧ aux_sym_10647 (2 * D₀ * (D * D)) c₀ ∧ (2 : ℚ)⁻¹ • X - c₀ ∈ L := by
    refine ⟨((2 * D₀ : ℕ) : ℚ)⁻¹ • Ω, IsSymm.smul (eΩ ▸ IsSymm.ext fun i j => by rw [of_apply, of_apply, (hχ i j).2.1]) _,
      h_step_19559.aux_decl_448 (by omega), ?_⟩
    have := L.smul_mem ((2 * D₀ : ℕ) : ℚ)⁻¹ (hq X aux_sym_7779)
    rwa [eΩ, smul_sub, smul_smul, show ((2 * D₀ : ℕ) : ℚ)⁻¹ * D₀ = 2⁻¹ by push_cast; field_simp] at this
  have h_step_27162 := ((E.fr.hL2 g).2.1 γ).1
  have h_step_27108 := SymplecticGroup.mem_iff'.1 h_step_27162
  have aux_sym_9805 : AuxNs2322 h_step_22272 B' L := ⟨aux_sym_7403.2.1, t.1.2.1, st, fun a x b y => by
    rw [← mul_nonsing_inv_cancel_left _ a (SymplecticGroup.symplectic_det h_step_27162)] at x ⊢
    rw [← mul_nonsing_inv_cancel_left _ b (SymplecticGroup.symplectic_det h_step_27162)] at y ⊢
    change auxDef_12835 _ _ ∈ L
    rw [aux_eq_lem_14233 (h_step_27108.trans (one_smul ℚ _).symm), one_smul]
    exact bL _ _ ((hB' _).1 x) ((hB' _).1 y)⟩
  obtain ⟨n₂, t2, v2, aux_sym_756⟩ := aux_eq_lem_13894 E h_step_27162 (aux_sym_345 γ.1 * -w) sc.neg mm.tgt
  have aux_sym_3129 : aux_sym_4028 T' + aux_sym_3549 ℝ (-w) ∈ aux_sym_9204 ℝ (B'.comap (mulLeftLinearMap _ ℚ (aux_sym_345 γ.1))) := by
    have := add_mem (le_of_matrix_submodule_lem_2 h_step_51756 aux_sym_6589) (aux_sym_8489 (A := pr (-p)) ((hB' _).2 (r1 _)))
    rwa [v1, add_assoc, show aux_sym_4062 p = aux_sym_3549 ℝ p from rfl, ← aux_sym_7288.G.eq_of_matrix_lem_646, show p + pr (-p) = -w by rw [← aux_sym_8790]; abel] at this
  have aux_sym_1323 : aux_sym_4062 (aux_sym_345 γ.1 * -w) = toR (aux_sym_345 γ.1) * aux_sym_3549 ℝ (-w) := aux_sym_7288.G.aux_sym_9370 _ _
  have up : (D + 2) ^ cS ≤ (Y + 2) ^ c := le_trans (by gcongr) ((Nat.le_add_left _ _).trans ((Nat.le_add_right _ _).trans hc))
  refine ⟨_, _, h_step_22272, B', aux_lem_23128 E h_step_27162 _ sc.neg, aux_lem_14029 ((aux_sym_10647.int γ.1).aux_sym_148 aux_sym_7769.1 (one_dvd _))
    (((aux_sym_10647.int γ.1).mul aux_sym_1254.aux_sym_191).aux_sym_148 aux_sym_7769.1 ⟨2 * D₀ * D, by ring⟩) aux_sym_7769.aux_sym_191,
    le_trans (by gcongr) ((Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans hc)),
    ⟨aux_sym_9805, of_matrix_lem_315 s1 up, of_matrix_lem_315 s2 up, of_matrix_lem_315 t.2.2.2 (by omega)⟩, ((aux_sym_6905 g r _ n₂).2.1 _ _ _ aux_sym_9805).1.2
      ⟨by rw [t2, ← (E.fr.hL2 g).1]; exact aux_sym_7403, ?_, ?_⟩⟩
  · rw [v2, aux_sym_1323, ← Matrix.mul_add]
    exact mem_of_matrix_submodule_lem_21 (mulLeftLinearMap _ ℝ (toR (aux_sym_345 γ.1))) _ (fun a x => by
      have := aux_sym_8489 (K := ℝ) (U := B') (A := aux_sym_345 γ.1 * a) x
      rwa [aux_sym_7288.G.aux_sym_9370] at this) _ aux_sym_3129
  · have aux_sym_8407 : matrixLinearMapDef_5 ℝ (aux_sym_3549 ℝ (pr (-p))) (aux_sym_4028 T' + aux_sym_3549 ℝ (-w)) ∈ aux_sym_9204 ℝ L := mem_of_matrix_submodule_lem_21 (matrixLinearMapDef_5 ℝ _) _
      (fun a x => aux_eq_lem_14730 (K := ℝ) _ a ▸ aux_sym_8489 (bL _ a (r1 _) ((hB' a).1 x))) _ aux_sym_3129
    have aux_sym_6691 := add_mem (le_of_matrix_submodule_lem_2 lL hss) (aux_sym_7288.G.complex_of_matrix_lem_11.2 (add_mem (aux_sym_8489 (K := ℝ) aux_sym_4538) (Submodule.smul_mem _ (2 : ℝ)⁻¹ aux_sym_8407)))
    have aux_sym_5404 : aux_sym_6869 (toR (aux_sym_345 γ.1) * aux_sym_3549 ℝ (-w)) (toR (aux_sym_345 γ.1) * aux_sym_4028 T') = matrixLinearMapDef_5 ℝ (aux_sym_3549 ℝ (-w)) (aux_sym_4028 T') :=
      (aux_eq_lem_14233 (k := 1) (by
        have := congrArg (aux_sym_3549 ℝ) h_step_27108
        rw [aux_sym_7288.G.aux_sym_9370, aux_sym_7288.G.aux_sym_9370, aux_sym_7288.G.aux_eq_lem_13394] at this
        exact this.trans (one_smul _ _).symm) _ _).trans (one_smul _ _)
    rwa [aux_sym_756, aux_sym_1323, aux_sym_5404, aux_sym_8404 aux_sym_8790 aux_sym_4936, ← add_assoc, ← aux_sym_1344]
end aux_sym_2832.aux_sym_6662
end
section
namespace aux_sym_2832.aux_sym_6662
open Matrix Complex aux_sym_9078 NumberField
open aux_sym_2832.aux_sym_7288 (AuxStruct297 complexDef_631 aux_sym_9507 aux_sym_638 aux_sym_9860 auxDef_11161 auxDef_12950 auxDef_13032 auxDef_14249 numberFieldFinrankRingHomDef_39 auxDef_6 submoduleDef_146 ht aux_sym_7418 complexDef_221 AuxNs3849 aux_sym_7939 numberFieldComplexDef_9 aux_sym_10314 complexDef_463 AuxNs104 aux_sym_9930 aux_sym_7848)
open aux_sym_2832.aux_sym_2594 (aux_sym_9152 aux_sym_2926 Ext AuxNs474 aux_sym_6067 aux_sym_5841 numberFieldFinrankFinsetDef_15 traceFinrankDef_2)
open aux_sym_2832.aux_sym_7288.G (aux_sym_3549 aux_sym_8489 mem_of_matrix_submodule_lem_21 aux_sym_9370 eq_of_matrix_lem_400 eq_of_matrix_lem_234 aux_eq_lem_13394 aux_decl_596 aux_sym_10238 submoduleDef_139 aux_sym_4484 auxDef_10761 aux_sym_2504 aux_sym_3102 aux_sym_6506 aux_lem_29001)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g g₀ g₁ r : ℕ}
theorem aux_lem_23508 (aux_sym_5558 : auxDef_2417) (aux_sym_629 : auxDef_5463) : Ext → auxDef_12811 → aux_sym_6401 → auxDef_1620 := by
  intro E hS hD g r R₀ hR hg hr
  have F : aux_sym_2504 := ⟨E.fr.aux_sym_9303, E.fr.hL2, E.aux_sym_2765.1, E.aux_sym_2765.2.1, E.aux_sym_2765.2.2.1, E.aux_sym_2765.2.2.2.1, E.aux_sym_2765.2.2.2.2.1, E.aux_sym_2765.2.2.2.2.2.1, aux_sym_5558, aux_sym_629⟩
  obtain ⟨cS, aux_sym_9270, hS⟩ := hS g R₀ hR hg
  have aux_sym_5409 := (((AuxNs6062.const (Fintype.card (aux_sym_6975 g))).add AuxNs6062.aux_sym_105).add (((AuxNs6062.aux_decl_6.pow 2).add AuxNs6062.aux_sym_105).pow cS)).add AuxNs6062.aux_decl_6
  obtain ⟨c, aux_sym_10091, hc⟩ := ((aux_sym_5409.pow 9).add (((AuxNs6062.aux_sym_105.mul aux_sym_5409).mul aux_sym_5409).mul ((AuxNs6062.aux_sym_105.mul AuxNs6062.aux_decl_6).mul AuxNs6062.aux_decl_6))).aux_sym_249 (aux_sym_3620.aux_sym_302 (k := 1) hR (by repeat' first | (apply aux_sym_3620.Le.aux_decl_227; with_reducible assumption) | (apply aux_sym_3620.Le.aux_decl_28; with_reducible assumption; decide) | (apply aux_sym_3620.Le.aux_lem_283; decide) | (with_reducible first | apply aux_sym_3620.Le.add | apply aux_sym_3620.Le.mul | apply aux_sym_3620.Le.pow | apply aux_sym_3620.Le.aux_lem_357 | apply aux_sym_3620.Le.card_lem_99 | apply aux_sym_3620.Le.card_lem_42 | apply aux_sym_3620.Le.card_lem_123 | apply aux_sym_3620.Le.card_option_lem_6 | apply aux_sym_3620.Le.card_lem_83 | apply aux_sym_3620.Le.card_lem_54)))
  refine ⟨c, aux_sym_10091, fun X T m ⟨γ, N, hγ, hN, aux_sym_1771⟩ => ?_⟩
  obtain ⟨β, ε, 𝔨, B, pβ, h_step_27517, aux_sym_10448, aux_sym_2758, e0, C⟩ := aux_sym_4281 E F (F.aux_sym_3423 m hγ).1 aux_sym_1771
  obtain ⟨k, aux_sym_9338, α, s, ⟨D, A, aux_sym_1531, aux_sym_10601, aux_sym_5053, eA⟩, e⟩ := hS _ ε aux_sym_10448 aux_sym_2758 C.adj
  obtain ⟨g₁, rfl⟩ := Nat.exists_eq_add_of_le aux_sym_9338
  have dg : (diagonal fun i : aux_sym_6975 (k + g₁) => if k ≤ ((Sum.elim id id i : Fin (k + g₁)) : ℕ) then (1 : ℚ) else 0) =
      up (Fin.natAdd k) 1 := by
    rw [← Matrix.mul_one (diagonal _), ← aux_eq_lem_5795 k g₁, mul_add, aux_eq_lem_14785 (aux_eq_lem_15092 _ _), aux_eq_lem_14785 (aux_eq_lem_15092 _ _), mul_one,
      mul_one]
    refine (congrArg₂ _ ((congrArg _ ?_).trans aux_lem_32589) (congrArg _ ?_)).trans (zero_add _)
    · exact (congrArg diagonal (funext (by rintro (a | a) <;> exact if_neg a.isLt.not_ge))).trans diagonal_zero
    · exact (congrArg diagonal (funext (by rintro (a | a) <;> exact if_pos (Nat.le_add_right _ _)))).trans diagonal_one
  rw [dg] at e
  obtain ⟨P, hP⟩ : ∃ P, Fintype.card (aux_sym_6975 (k + g₁)) + 2 + (N ^ 2 + 2) ^ cS + N = P := ⟨_, rfl⟩
  obtain ⟨T₀, m₀, T₁, m₁, h_step_7430, B₁, eT, t, r1⟩ := aux_sym_7495 E F hD (P := P) C s e aux_sym_1531
    (aux_sym_4484.up (show aux_sym_4484 ((N ^ 2 + 2) ^ cS) _ from ⟨A, aux_sym_5053, eA⟩) (by rw [pow_one]; omega)) (by omega) (by omega)
    (by rw [pow_one]; omega)
  have p := aux_lem_23128 E s (0 : aux_sym_2832.aux_sym_8656 _ r ℚ) isSymm_zero
  refine ⟨k, g₁, P ^ 9 + 2 * P * P * (2 * N * N), rfl, Nat.pos_of_ne_zero fun z => e0 ?_, ?_, aux_sym_175 α 0 0 * β * aux_sym_345 γ.1,
    _, T₀, m₀, T₁, m₁, h_step_7430, B₁, _, aux_lem_17282 (aux_lem_17282 p pβ) (F.aux_sym_9366 hγ),
    ((aux_lem_14029 ⟨aux_sym_1531, A, eA⟩ (matrix_lem_123 aux_sym_1531) (matrix_lem_123 aux_sym_1531)).mul h_step_27517).mul (aux_sym_10647.int γ.1), ?_, ?_, of_submodule_lem_4 t (Nat.le_add_right _ _), r1⟩
  · subst z
    rw [Subsingleton.elim (1 : AuxNs196 0 ℚ) 0, aux_lem_32589, zero_mul] at e
    rw [← nonsing_inv_mul_cancel_left _ ε (SymplecticGroup.symplectic_det s), e, mul_zero]
  · have aux_sym_3759 := Nat.cast_nonneg (α := ℝ) N
    refine le_trans ?_ ((hc (N + 2) (by linarith)).2.trans (pow_le_pow_left₀ (by linarith) (by linarith) c))
    have : (N : ℝ) ≤ N + 2 := by linarith
    generalize (N : ℝ) + 2 = W at this
    have aux_sym_5737 := aux_sym_3759.trans this
    rw [← hP]
    push_cast
    gcongr
  · have : D ≤ P := by omega
    rw [mul_one]
    exact le_add_left (by gcongr)
  · change complexDef_601 _ T = _
    rw [((F.aux_sym_3185 _ r T m).2.2.2 _ (F.aux_sym_9366 hγ)).2.2 _ (aux_lem_17282 p pβ), ← F.aux_sym_4863,
      ((F.aux_sym_3185 _ r _ (F.aux_sym_3423 m hγ).1).2.2.2 _ pβ).2.2 _ p, eT]
end aux_sym_2832.aux_sym_6662
end
section
namespace aux_sym_2832.aux_sym_6662
open Matrix Complex aux_sym_9078 NumberField
open aux_sym_2832.aux_sym_7288 (AuxStruct297 complexDef_631 aux_sym_9507 aux_sym_638 aux_sym_9860 auxDef_11161 auxDef_12950 auxDef_13032 auxDef_14249 numberFieldFinrankRingHomDef_39 auxDef_6 submoduleDef_146 ht aux_sym_7418 complexDef_221 AuxNs3849 aux_sym_7939 numberFieldComplexDef_9 aux_sym_10314 complexDef_463 AuxNs104 aux_sym_9930 aux_sym_7848)
open aux_sym_2832.aux_sym_2594 (aux_sym_9152 aux_sym_2926 Ext AuxNs474 aux_sym_6067 aux_sym_5841 numberFieldFinrankFinsetDef_15 traceFinrankDef_2)
open aux_sym_2832.aux_sym_7288.G (aux_sym_3549 aux_sym_8489 mem_of_matrix_submodule_lem_21 linear_map_iff_of_matrix_submodule_lem mem_of_matrix_submodule_lem_8 mem_of_matrix_submodule_lem_16 aux_decl_596 aux_sym_10238 aux_iff_lem_2036 aux_sym_4684 aux_sym_154 pp aux_sym_7290)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g g₀ g₁ r : ℕ}
theorem aux_lem_17366 : Ext → auxDef_7251 → auxDef_6 → auxDef_3982 → auxDef_14266 → aux_sym_6401 → auxDef_1620 → finrankDef_35 → finrankComplexDef_3 → auxDef_1935 → aux_sym_7288.numberFieldFinrankRingHomDef_15 := by
  intro E g2 h0 hQ hL hD hN hH hP hB g M lv r R₀ hR hg hr hM
  obtain ⟨-, -, -, -, aux_sym_9404, gc⟩ := E.b
  have M0 : 0 < M := (lv g le_rfl).elim fun _ x => x.elim fun _ y => y.aux_sym_5190.1
  obtain ⟨cN, bN, hN⟩ := hN g r R₀ hR hg hr
  obtain ⟨cH, aux_sym_3176, hH⟩ := hH g M (lv g le_rfl) r R₀ hR hg hr hM
  choose! aux_sym_6792 aux_sym_9583 hP using fun a (ha : a ≤ g) => hP a M (lv a ha) (g - a) r R₀ hR ((Nat.sub_le g a).trans hg) (ha.trans hg) hr hM
  choose! aux_sym_9065 bL hL using fun a (ha : a ≤ g) => hL a r R₀ hR (ha.trans hg) hr
  choose! aux_sym_5078 bQ hQ using fun a (ha : a ≤ g) => hQ a r R₀ hR (ha.trans hg) hr
  obtain ⟨c1, aux_sym_8407, h1⟩ : ∃ c1 ≤ aux_sym_3620.E 13 R₀, ∀ a ≤ g, aux_sym_6792 a + aux_sym_9065 a + aux_sym_5078 a + cH + Fintype.card (aux_sym_3063 a r M) ^ 2 ≤ c1 :=
    ⟨_, le_rfl, fun a ha => by
      have x1 := aux_sym_9583 a ha
      have aux_sym_9368 := bL a ha
      have aux_sym_9616 := bQ a ha
      have aux_sym_647 := ha.trans hg
      exact (aux_sym_3620.aux_sym_302 (k := 12) hR (by repeat' first | (apply aux_sym_3620.Le.aux_decl_227; with_reducible assumption) | (apply aux_sym_3620.Le.aux_decl_28; with_reducible assumption; decide) | (apply aux_sym_3620.Le.aux_lem_283; decide) | (with_reducible first | apply aux_sym_3620.Le.add | apply aux_sym_3620.Le.mul | apply aux_sym_3620.Le.pow | apply aux_sym_3620.Le.aux_lem_357 | apply aux_sym_3620.Le.card_lem_99 | apply aux_sym_3620.Le.card_lem_42 | apply aux_sym_3620.Le.card_lem_123 | apply aux_sym_3620.Le.card_option_lem_6 | apply aux_sym_3620.Le.card_lem_83 | apply aux_sym_3620.Le.card_lem_54)))⟩
  have aux_sym_9633 := (AuxNs6062.aux_decl_6.add AuxNs6062.aux_sym_105).pow cN
  have aux_sym_1632 := (aux_sym_9633.add AuxNs6062.aux_sym_105).pow c1
  obtain ⟨c, aux_sym_10091, hc⟩ := ((((AuxNs6062.const c1).mul (aux_sym_1632.mul (aux_sym_1632.add AuxNs6062.aux_sym_62))).add (aux_sym_1632.mul aux_sym_1632)).add
    ((((aux_sym_9633.mul aux_sym_1632).add ((aux_sym_1632.add aux_sym_9633).add (((AuxNs6062.aux_sym_62.add AuxNs6062.aux_decl_6).add AuxNs6062.aux_sym_105).pow c1))).add AuxNs6062.aux_sym_105).pow c1)).aux_sym_249 (aux_sym_3620.aux_sym_302 (k := 13) hR (by repeat' first | (apply aux_sym_3620.Le.aux_decl_227; with_reducible assumption) | (apply aux_sym_3620.Le.aux_decl_28; with_reducible assumption; decide) | (apply aux_sym_3620.Le.aux_lem_283; decide) | (with_reducible first | apply aux_sym_3620.Le.add | apply aux_sym_3620.Le.mul | apply aux_sym_3620.Le.pow | apply aux_sym_3620.Le.aux_lem_357 | apply aux_sym_3620.Le.card_lem_99 | apply aux_sym_3620.Le.card_lem_42 | apply aux_sym_3620.Le.card_lem_123 | apply aux_sym_3620.Le.card_option_lem_6 | apply aux_sym_3620.Le.card_lem_83 | apply aux_sym_3620.Le.card_lem_54)))
  clear aux_sym_9583 bL bQ bN aux_sym_3176 aux_sym_8407
  refine ⟨c, aux_sym_10091, fun X T k _ y aux_sym_5471 hT aux_sym_8177 => ?_⟩
  clear aux_sym_10091 hR hg hr hM
  obtain ⟨g₀, g₁, Y, rfl, g1, hY, α, D, T₀, m₀, T₁, m₁, 𝔨, B, L, pα, dα, aux_sym_10601, eα, t, ad, aux_sym_6589, ins⟩ := hN X T hT.1 aux_sym_8177
  have hP := hP g₁ (by omega)
  rw [Nat.add_sub_cancel] at hP
  obtain ⟨_, _, aux_sym_1573⟩ := (lv (g₀ + g₁) (by omega))
  obtain ⟨_, _, h_step_14771⟩ := (lv g₀ (by omega))
  obtain ⟨_, _, h_step_49490⟩ := (lv g₁ (by omega))
  have b := h1 (g₀ + g₁) le_rfl
  have b₀ := h1 g₀ (by omega)
  have b₁ := h1 g₁ (by omega)
  change complexDef_601 α T = _ at eα
  obtain ⟨k₁, l₁, d₁, p₁, t₁⟩ := hH T k α D ⟨hT.1, inferInstance, hT.2.1, fun i j => by
    have := (y (i, j)).2; rwa [hT.2.2] at this⟩ pα dα
  rw [eα] at p₁ t₁
  obtain ⟨S, k₂, aux_sym_8567, hs, l₂, d₂, p₂, t₂⟩ := hP T₀ m₀ T₁ m₁ k₁ Y 𝔨 B L p₁ t ad aux_sym_6589
  have := p₂.2.1
  have := aux_sym_1319 k₂
  have up : ∀ (W : ℝ) (a e : ℕ), X ≤ W → a ≤ Y → e ≤ c1 → ((a : ℝ) + 2) ^ e ≤ ((W + 2) ^ cN + 2) ^ c1 := fun W a e w ha he => by
    have : (a : ℝ) ≤ (W + 2) ^ cN := (Nat.cast_le.2 ha).trans (hY.trans (by gcongr))
    exact (pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) a]) he).trans (by gcongr)
  have u1 := up X D cH le_rfl aux_sym_10601 (by omega)
  have aux_sym_8753 := up X Y (aux_sym_6792 g₁) le_rfl le_rfl (by omega)
  have hX := (hc X aux_sym_5471).2
  beta_reduce at hX
  have aux_sym_1489 : 0 ≤ ((X + 2) ^ cN + 2) ^ c1 := by positivity
  have hX1 : c1 * (((X + 2) ^ cN + 2) ^ c1 * (((X + 2) ^ cN + 2) ^ c1 + 1)) + ((X + 2) ^ cN + 2) ^ c1 *
    ((X + 2) ^ cN + 2) ^ c1 ≤ X ^ c := le_trans (le_add_of_nonneg_right (by positivity)) hX
  clear hX
  generalize ((X + 2) ^ cN + 2) ^ c1 = V at u1 aux_sym_8753 aux_sym_1489 hX1
  refine ⟨g₀, by omega, T₀ + aux_sym_161 g₀ S, L, k₂, this, fun i => ⟨_, p₂.2.2.2 i.1 i.2⟩, l₁.trans l₂, ?_,
    ⟨p₂.1, p₂.2.2.1, fun _ => rfl⟩, ?_, t.1.2.1, fun σ T' h_step_15948 𝔲 Z hu z aux_sym_4629 h_step_40520 nb => ?_⟩
  · have a₂ : (Module.finrank ℚ k₂ : ℝ) ≤ Module.finrank ℚ k * (D + 2) ^ cH * (Y + 2) ^ aux_sym_6792 g₁ := by
      exact_mod_cast d₂.trans (Nat.mul_le_mul_right _ d₁)
    calc _ ≤ (Module.finrank ℚ k : ℝ) * V * V := a₂.trans (by gcongr)
      _ = V * V * Module.finrank ℚ k := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_trans (le_add_of_nonneg_left (by positivity)) hX1) (Nat.cast_nonneg _)
  · have aux_sym_3129 := aux_sym_6339 y
    have a := ((h0.1 _ _).2.2.2 k y (aux_lem_29386 (aux_sym_9404 _ r M _ _ aux_sym_1573) hT.1) hT.2.2).1
    have a₁ : complexDef_631 (co M (aux_sym_4711 T₀ T₁)) ≤ V * (ht y + 1) := t₁.trans
      ((mul_le_mul_of_nonneg_left (add_le_add_left a 1) (by positivity)).trans (by gcongr))
    have a₂ : complexDef_631 (co M (T₀ + aux_sym_161 g₀ S)) ≤ V * ((V + 1) * (ht y + 1)) := t₂.trans
      ((mul_le_mul_of_nonneg_left (show _ ≤ (V + 1) * (ht y + 1) by linarith) (by positivity)).trans (by gcongr))
    have a₃ : (Fintype.card (aux_sym_3063 g₀ r M) : ℝ) ^ 2 ≤ c1 := by exact_mod_cast le_trans (Nat.le_add_left _ _) b₀
    refine ((h0.1 _ _).2.2.2 k₂ _ (aux_lem_29386 (aux_sym_9404 _ r M _ _ h_step_14771) p₂.1) fun _ => rfl).2.trans ?_
    calc _ ≤ (Fintype.card (aux_sym_3063 g₀ r M) : ℝ) ^ 2 * (V * ((V + 1) * (ht y + 1))) := by gcongr
      _ ≤ c1 * (V * ((V + 1) * (ht y + 1))) := by gcongr
      _ = c1 * (V * (V + 1)) * (ht y + 1) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_trans (le_add_of_nonneg_right (by positivity)) hX1) (by positivity)
  have aux_sym_8455 := aux_le_lem_10394 nb
  obtain ⟨n₁, s1, s2, aux_sym_7098, -⟩ := shift E m₁ aux_sym_8567.neg
  have h_step_20637 := ((hD g₀ g₁ r).1 _ m₀ _ m₁).2.2.2.2.2.1 S aux_sym_8567
  have h_step_50672 : aux_sym_2832.aux_sym_7570 (mk true 𝔨 B L) (T₁ + aux_sym_161 g₁ (-S)) := ((E.aux_sym_2765.2.2.2.2.2.2 g₁ r _ n₁).2.1 𝔨 B L t.1).1.2
    ⟨s1.symm ▸ ad, s2.symm ▸ aux_sym_6589, by rwa [aux_sym_7098, ← sub_eq_add_neg]⟩
  obtain ⟨U, u, mk, h_step_24890⟩ := gc _ r M M0 aux_sym_1573.aux_sym_7594 σ (eq_of_ring_hom_complex_lem_34 M0 z) T hT.1
  obtain ⟨U₀, u₀, mk₀, h_step_28390⟩ := gc _ r M M0 h_step_14771.aux_sym_7594 σ (eq_of_ring_hom_complex_lem_34 M0 z) _ p₂.1
  obtain ⟨U₁, u₁, mk₁, -⟩ := gc _ r M M0 h_step_49490.aux_sym_7594 σ (eq_of_ring_hom_complex_lem_34 M0 z) _ n₁
  obtain ⟨γ, h_step_5350, h_step_45792, rfl⟩ := eq_of_ring_hom_complex_lem_84 E (aux_sym_9404 _ r M _ _ aux_sym_1573) h_step_24890 aux_sym_4629
  obtain ⟨γ₀, h_step_16805, h_step_17189, e₀⟩ := eq_of_ring_hom_complex_lem_84 E (aux_sym_9404 _ r M _ _ h_step_14771) h_step_40520 h_step_28390
  have h_step_17618 := hQ g₀ (by omega) γ₀ 1 1 _ Z _ _ h_step_16805 aux_lem_8354 h_step_17189 (aux_sym_918.aux_eq_lem_9282 ▸ aux_sym_10647.int 1) (aux_lem_15937 hu t.1.2.1) nb
  rw [← e₀, ((E.fr.hL2 _).2.2.1 _).1] at h_step_17618
  obtain ⟨aux_sym_2424, mk₂, -⟩ := ((E.aux_sym_7594.2.1 _ _).1 σ _ _ _ (((E.aux_sym_7594.2.1 _ _).1 σ _ _ _ mk₁).2.2.1 _ _ _ _ _ mk₀)).2.2.2 r (aux_sym_92 r)
  change RingHomComplexStruct2 σ (aux_sym_4711 _ _) (aux_sym_4711 _ _) _ at mk₂
  rw [h_step_20637, ← eα] at mk₂
  obtain ⟨β, pβ, aux_sym_3262, eβ⟩ := g2 _ r σ T U _ u aux_sym_2424 α pα mk mk₂
  obtain ⟨u', -, aux_sym_6253⟩ := ((E.aux_sym_7594.2.1 _ _).1 σ _ _ _ mk).1
  obtain ⟨β₁, D₁, h_step_22272, B', h_step_10733, h_step_25936, h_step_46719, t', aux_sym_7403⟩ := hL g₁ (by omega) σ _ _ _ Y 𝔨 B L mk₁ t h_step_50672
  obtain ⟨β₂, h_step_48265, h_step_33605, h_step_33631⟩ := ((hD g₀ g₁ r).1 _ mk₀.tgt _ mk₁.tgt).2.2.2.2.2.2.2 β₁ D₁ h_step_10733 h_step_25936
  have h_step_53011 := hB g₀ g₁ r _ _ _ _ ((Y + 2) ^ aux_sym_9065 g₁ + Y) _ 𝔨 B h_step_22272 B' L 𝔲 (of_submodule_lem_4 t (Nat.le_add_left _ _))
    (of_submodule_lem_4 t' (Nat.le_add_right _ _)) h_step_50672 aux_sym_7403 hu (h_step_20637.symm ▸ ins) h_step_17618
  rw [h_step_20637, ← eα, ← h_step_33631, eβ, ← ((E.aux_sym_2765.2.2.2.1 _ r U mk.tgt).2.2.2 β pβ).2.2 _ h_step_48265] at h_step_53011
  have h_step_878 := aux_lem_17282 h_step_48265 pβ
  have h_step_28898 := (E.aux_sym_2765.2.2.2.2.2.1 _ r _ h_step_878).1
  have h_step_9987 := hQ _ le_rfl (γ * (β₂ * β)⁻¹) α⁻¹ (D * D₁) 𝔲 _ _ _ (aux_lem_17282 h_step_5350 h_step_28898) (E.aux_sym_2765.2.2.2.2.2.1 _ r _ pα).1
    (by simpa [mul_comm D₁] using h_step_45792.mul ((h_step_33605.mul (dα.aux_sym_307 aux_sym_3262 aux_sym_6253)).aux_decl_130 h_step_878.1)) ((dα.aux_decl_130 pα.1).up h_step_25936.1) hu h_step_53011
  rw [aux_sym_3653 E pα hT.1, ((E.aux_sym_2765.2.2.2.1 _ r _ ((E.aux_sym_2765.2.2.2.1 _ r U mk.tgt).2.2.2 _ h_step_878).1).2.2.2 _ h_step_28898).2.2 _ h_step_5350,
    aux_sym_3653 E h_step_878 mk.tgt] at h_step_9987
  refine aux_lem_21254 h_step_9987 (le_trans ?_ (le_trans (le_add_of_nonneg_left ?_) (hc (X + Z) (by linarith)).2))
  · have v1 := up (X + Z) Y (aux_sym_9065 g₁) (by linarith) le_rfl (by omega)
    have v2 : (Y : ℝ) ≤ (X + Z + 2) ^ cN := hY.trans (by gcongr; linarith)
    have v3 : (D : ℝ) ≤ (X + Z + 2) ^ cN := (Nat.cast_le.2 aux_sym_10601).trans v2
    have aux_sym_5719 : (D₁ : ℝ) ≤ ((X + Z + 2) ^ cN + 2) ^ c1 := le_trans (by exact_mod_cast h_step_46719) v1
    have aux_sym_3314 : (1 + Z + 2) ^ aux_sym_5078 g₀ ≤ (1 + (X + Z) + 2) ^ c1 :=
      (pow_le_pow_right₀ (by linarith) (show _ ≤ c1 by omega)).trans (by gcongr; linarith)
    push_cast
    refine (pow_le_pow_right₀ (le_add_of_nonneg_of_le (by positivity) one_le_two) (show _ ≤ c1 by omega)).trans ?_
    gcongr
  · positivity
end aux_sym_2832.aux_sym_6662
end
