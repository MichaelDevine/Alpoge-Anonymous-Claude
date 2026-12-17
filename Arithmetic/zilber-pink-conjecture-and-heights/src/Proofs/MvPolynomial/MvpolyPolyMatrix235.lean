import Proofs.MvPolynomial.MvpolyMatrixSubmoduleEq45
import Proofs.MvPolynomial.MvpolyPolyMatrix79

set_option autoImplicit false
noncomputable section
namespace AuxNs1671.A
open Matrix Complex aux_sym_6671 aux_sym_6671.L Filter Topology Metric AuxNs6218 Module
open aux_sym_9078 (aux_sym_6975 aux_sym_3628)
open aux_sym_9078.aux_sym_5475 (aux_sym_6959 sym aux_sym_1184 matrixDef_329 aux_sym_1133 aux_sym_165 ConvexComplexStruct aux_sym_7206 mvpolyComplexEventuallyDef_8 matrixSubmoduleComplexDef_5 deriv_eq_lem_19 eq_of_nhds_lem_7 eq_zero_of_matrix_lem_41 card_le_of_complex_dist_lem)
open aux_sym_2832.aux_sym_5475 (AuxNs534)

theorem aux_sym_3463 {d n : Type} [Fintype d] [DecidableEq n] {c : (d → ℂ) → Matrix n n ℂ} {a Δ D} (aux_sym_8474 : ConvexComplexStruct a Δ D) (aux_sym_5420 : matrixDef_329 ℂ c D)
    (one : ∀ u ∈ Δ, c (a u) = 1) {aux_sym_2424} (hu₂ : aux_sym_2424 ∈ Δ) : AuxNs534 c (a aux_sym_2424) := by
  rintro ψ hψ ⟨D', hD', P, hP0, hP1⟩ aux_sym_5181
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff_ball.1 (hψ.eventually_analyticAt.and hD')
  have aux_sym_7163 := (aux_sym_8474.aux_sym_5420 aux_sym_2424 hu₂).continuousAt.tendsto
  have h1 : ∀ᶠ u in 𝓝 aux_sym_2424, DifferentiableAt ℂ (fun u => ψ (a u)) u ∧ fderiv ℂ (fun u => ψ (a u)) u = 0 := by
    filter_upwards [aux_sym_8474.isOpen.mem_nhds hu₂, aux_sym_7163.eventually aux_sym_5181, aux_sym_7163.eventually hψ.eventually_analyticAt] with u hu hk h_step_23711
    have hau := (aux_sym_8474.aux_sym_5420 u hu).differentiableAt
    refine ⟨h_step_23711.differentiableAt.comp u hau, ?_⟩
    rw [fderiv_fun_comp u h_step_23711.differentiableAt hau]
    ext1
    refine hk (fderiv ℂ a u 1) ?_
    rw [← deriv_eq_lem_19 (fun i j => (aux_sym_5420 i j _ (aux_sym_8474.maps hu)).differentiableAt) hau,
      eq_of_nhds_lem_7 (Filter.mem_of_superset (aux_sym_8474.isOpen.mem_nhds hu) one), eq_zero_of_matrix_lem_41]
  obtain ⟨η, hη, h2⟩ := Metric.eventually_nhds_iff_ball.1 h1
  have h3 : ∀ᶠ u in 𝓝 aux_sym_2424, ψ (a u) - ψ (a aux_sym_2424) = 0 := Filter.mem_of_superset (ball_mem_nhds _ hη) fun u hu =>
    sub_eq_zero.2 (isOpen_ball.is_const_of_fderiv_eq_zero (𝕜 := ℂ) (convex_ball _ _).isPreconnected
      (fun y hy => (h2 y hy).1.differentiableWithinAt) (fun y hy => (h2 y hy).2) hu (mem_ball_self hη))
  have h4 := (aux_sym_298.aux_lem_4231 _).1 (ball (a aux_sym_2424) ε) (fun w => ψ w - ψ (a aux_sym_2424)) a aux_sym_2424 isOpen_ball (convex_ball _ _).isPreconnected
    (fun w hw => (hb w hw).1.sub analyticAt_const)
    ⟨P.comp (Polynomial.X + Polynomial.C (MvPolynomial.C (ψ (a aux_sym_2424)))), Polynomial.comp_X_add_C_ne_zero_iff.2 hP0, fun w hw => by
      simpa [aux_sym_7206, Polynomial.map_comp, Polynomial.eval_comp] using hP1 w (hb w hw).2⟩
    (aux_sym_8474.ind aux_sym_2424 hu₂) ((aux_sym_7163.eventually (ball_mem_nhds _ hε)).and h3)
  exact Filter.mem_of_superset (ball_mem_nhds _ hε) fun w hw => sub_eq_zero.1 (h4 w hw)

theorem aux_sym_53 {V V₁ V₂ : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂]
    [Module ℂ V₂] (p : V →ₗ[ℂ] V₁) (i : V₂ →ₗ[ℂ] V) (h : Function.Injective i) (z : ∀ x, p (i x) = 0) (E : Submodule ℂ V) :
    finrank ℂ (E.map p) + finrank ℂ (E.comap i) ≤ finrank ℂ E := by
  rw [← (p.domRestrict E).finrank_range_add_finrank_ker, LinearMap.range_domRestrict]
  exact Nat.add_le_add_left (LinearMap.finrank_le_finrank_of_injective (f := (i.submoduleComap E).codRestrict _ fun x => z x)
    fun x y e => Subtype.ext (h (congrArg (·.1.1) e))) _
section
variable {p q : Type} [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q]
def auxDef_9037 : (Matrix p p ℂ × Matrix q q ℂ) →ₗ[ℂ] Matrix (p ⊕ q) (p ⊕ q) ℂ := ⟨⟨fun b => fromBlocks b.1 0 0 b.2,
  fun _ _ => by simp [fromBlocks_add]⟩, fun _ _ => by simp [fromBlocks_smul]⟩
end

variable {g r L M : ℕ} {B : AuxNs6218 g} {G : AuxNs4042 B r L M}
theorem aux_eq_lem_5382 (v : aux_sym_298.complexDef_360 G.aux_sym_3431) (b₁ b₂) : aux_sym_298.ev v (fromBlocks b₁ 0 0 b₂) = fromBlocks (fromBlocks 0 (aux_sym_9078.aux_sym_5475.ev (sym (v ∘ .inl)) b₁) 0 0) 0 0
    ((1 - B.D.aux_sym_68 B.D.y₀) * B.D.e2 (-(G.c.B *ᵥ v ∘ .inr)) * b₂ * (B.D.e2 (G.c.B *ᵥ v ∘ .inr) * B.D.aux_sym_68 B.D.y₀)) := by
  change (1 - fromBlocks _ 0 0 _) * G.aux_sym_2464.map _ * _ * G.aux_sym_4952.map _ * fromBlocks _ 0 0 _ = _
  rw [(G.hT v).1, (G.hT v).2, aux_lem_479, aux_lem_479, aux_sym_7797, aux_sym_7797, aux_sym_7797, aux_sym_7797, mul_assoc _ (B.D.e2 _) (B.D.aux_sym_68 _), aux_sym_9078.aux_sym_5475.ev,
    ← fromBlocks_toBlocks b₁]
  simp [fromBlocks_multiply, fromCols_mul_fromBlocks, fromCols_mul_fromRows]

theorem top (a : AuxStruct182) (x : AuxStruct44) (j : aux_sym_10635) (en : aux_sym_2832.aux_sym_5475.auxDef_11421) (aux_sym_3490 : auxDef_4440) {M' c₀} (Y : aux_sym_2832.aux_sym_5475.AuxStruct68 g r M' L c₀) {m d1 d2 : Type} [Fintype m]
    [Fintype d1] [Fintype d2] {U : aux_sym_298.AuxNs2909 G.aux_sym_3431 (Fin Y.n ⊕ m)} {v₁} {C : aux_sym_298.AuxNs4271 U v₁} {α ρ} {β : ℂ → d1 ⊕ d2 → ℂ} (hP : aux_sym_298.AuxStruct28 C α ρ β)
    (hU : ∀ v ∈ U.Ω, v ∘ .inl ∈ Y.U.Ω ∧ U.x v ∘ .inl = Y.U.x (v ∘ .inl))
    (hG : ∀ v ∈ C.W, ∃ Z, C.G v = fromBlocks (Y.C.aux_sym_5986 (v ∘ .inl)) 0 0 Z) : ∃ u ∈ ball 0 ρ, ∃ l, aux_sym_5787 l (G.aux_sym_283 (α u)) ∧
      (∀ᶠ t in 𝓝 u, G.aux_sym_283 (α t) ∈ aux_sym_179 l (G.aux_sym_283 (α u))) ∧ aux_sym_5355 l (G.aux_sym_283 (α u)) + 1 ≤ Fintype.card d1 := by
  classical
  obtain ⟨R⟩ := aux_sym_298.aux_lem_8864 _ _ _ _ U _ C _ _ β hP
  obtain ⟨X⟩ := aux_sym_298.aux_lem_1459 _ _ _ _ U _ C _ _ β hP R
  obtain ⟨u, hu, S, Γ, 𝔥, E, -, aux_sym_5928, cn, -, sec, h_step_6556, lie, aux_sym_8472, hE, aux_sym_398⟩ := aux_sym_298.aux_lem_27936 _ _ _ _ U _ C _ _ β hP X
  obtain ⟨can, det, one, -⟩ := aux_sym_298.aux_lem_13288 _ _ _ _ U _ C _ _ β X
  have aux_sym_6643 := X.aux_sym_8474.maps hu
  choose! Z aux_sym_5944 using hG
  have off : ∀ i k, (∀ A A', fromBlocks A 0 0 A' i k = (0 : ℂ)) → ∀ w ∈ X.D, X.aux_sym_7426 w i k = 0 := fun i k e =>
    (aux_sym_298.aux_lem_4231 _).1 _ _ β u X.aux_sym_8474.fld_1737 X.aux_sym_8474.conv.isPreconnected (X.aux_sym_8735 i k) ⟨X.Q.P (.inr (i, k)), fun z => X.Q.ne
      (zero_dvd_iff.1 (by simpa [z] using X.Q.lc (.inr (i, k)))), fun w hw => (X.aux_sym_2835 w hw).2 (.inr (i, k))⟩ (X.aux_sym_8474.ind u hu)
      (mem_of_superset (X.aux_sym_8474.isOpen.mem_nhds hu) fun t ht => ⟨X.aux_sym_8474.maps ht, by
        rw [(X.val t ht).2.2, aux_sym_5944 _ (hP.mem (X.sub ht)), e]⟩)
  have gb : ∀ w ∈ X.D, X.aux_sym_7426 w = fromBlocks (X.aux_sym_7426 w).toBlocks₁₁ 0 0 (X.aux_sym_7426 w).toBlocks₂₂ := fun w hw => by
    ext (i | i) (k | k)
    exacts [rfl, off _ _ (fun _ _ => rfl) w hw, off _ _ (fun _ _ => rfl) w hw, rfl]
  set c₁ := fun w => 1 * (X.aux_sym_7426 w).toBlocks₁₁ * (Y.C.aux_sym_5986 (X.s w ∘ .inl))⁻¹
  set c₂ := fun w => (X.aux_sym_7426 w).toBlocks₂₂ * (Z (X.s w))⁻¹
  have aux_sym_3044 : ∀ w ∈ X.D, X.c w = fromBlocks (c₁ w) 0 0 (c₂ w) := fun w hw => by
    have m := (X.aux_sym_1312 w hw).1
    rw [aux_sym_298.AuxStruct121.c, aux_sym_5944 _ m, of_matrix_det_lem_58 (aux_sym_5944 _ m ▸ (det_smul _ _).trans_ne (mul_ne_zero (pow_ne_zero _ (inv_ne_zero (C.ne _ m).1))
      (C.ne _ m).2)), gb w hw, aux_sym_7797, ← one_mul (toBlocks₁₁ _)]
  have aux_sym_6407 : ∀ w ∈ X.D, ∀ i, aux_sym_165 X.c i w = auxDef_9037 (aux_sym_165 c₁ i w, aux_sym_165 c₂ i w) := fun w hw i => by
    rw [aux_sym_165, eq_of_nhds_lem_7 (mem_of_superset (X.aux_sym_8474.fld_1737.mem_nhds hw) aux_sym_3044), aux_eq_lem_1236, aux_sym_3044 w hw, of_matrix_det_lem_58 (aux_sym_3044 w hw ▸ det w hw), aux_sym_7797]
    rfl
  obtain ⟨𝔨, rfl, aux_sym_5555⟩ : ∃ 𝔨, 𝔥 = Submodule.map auxDef_9037 𝔨 ∧ Submodule.span ℂ (Set.range fun i => aux_sym_165 c₁ i (β u)) = 𝔨.map (.fst ℂ _ _) :=
    ⟨Submodule.span ℂ (Set.range fun i => (aux_sym_165 c₁ i (β u), aux_sym_165 c₂ i (β u))), by
      simp only [h_step_6556, aux_sym_6407 _ aux_sym_6643, Submodule.map_span, ← Set.range_comp]; exact ⟨rfl, rfl⟩⟩
  have aux_sym_3657 : ∀ b, auxDef_9037 b ∈ 𝔨.map auxDef_9037 → b.1 ∈ 𝔨.map (.fst ℂ _ _) := fun b ⟨b', h1, h2⟩ => ⟨b', h1, (fromBlocks_inj.1 h2).1⟩
  obtain ⟨S₁, Γ₁, 𝔩, 𝔫, -, mon, h_step_33111, md₁⟩ := en g r _ _ Y.U _ Y.C ⟨fun i => X.Q.P (Sum.map .inl (Prod.map .inl .inl) i), X.Q.h, X.Q.ne,
    fun _ => X.Q.lc _, fun _ => X.Q.sep _⟩ X.D (β u) (fun w => X.s w ∘ .inl) (fun w => (X.aux_sym_7426 w).toBlocks₁₁) 1 Y.mu Y.full
    ⟨⟨X.aux_sym_8474.fld_1737, X.aux_sym_8474.conv, aux_sym_6643⟩, ⟨fun w hw => (complex_analytic_lem_27 _ _).comp (X.aux_sym_6307 w hw), fun i k => X.aux_sym_8735 _ _⟩, fun w hw =>
      ⟨⟨(X.aux_sym_2835 w hw).1, (hU _ (C.sub (X.aux_sym_1312 w hw).1)).1, fun i => by
        have := (X.aux_sym_2835 w hw).2 (Sum.map .inl (Prod.map .inl .inl) i)
        rw [← (aux_sym_298.aux_lem_28042 _ _ _ _ U _ C _ _ β hP X w hw).1] at this
        rw [← (hU _ (C.sub (X.aux_sym_1312 w hw).1)).2]
        cases i <;> exact this⟩, left_ne_zero_of_mul ((det_fromBlocks_zero₂₁ _ _ _).symm.trans_ne (gb w hw ▸ (X.aux_sym_1312 w hw).2.1))⟩, by
      rw [one_mul, (X.val u hu).2.2, aux_sym_5944 _ (hP.mem (X.sub hu)), X.aux_sym_5600 u hu]; rfl⟩
    (aux_sym_3463 X.aux_sym_8474 (fun i k => (can (.inl i) (.inl k)).congr X.aux_sym_8474.fld_1737 fun w hw => congrFun (congrFun (aux_sym_3044 w hw) (.inl i)) (.inl k))
      (fun t ht => (fromBlocks_inj.1 ((aux_sym_3044 _ (X.aux_sym_8474.maps ht)).symm.trans ((one t ht).trans fromBlocks_one.symm))).1) hu)
    (aux_sym_5555 ▸ by
      rintro _ ⟨b, hb, rfl⟩ _ ⟨b', hb', rfl⟩
      refine aux_sym_3657 (b * b' - b' * b) ?_
      rw [map_sub, show auxDef_9037 (b * b') = auxDef_9037 b * auxDef_9037 b' from (aux_sym_7797 _ _ _ _).symm,
        show auxDef_9037 (b' * b) = auxDef_9037 b' * auxDef_9037 b from (aux_sym_7797 _ _ _ _).symm]
      exact lie _ ⟨b, hb, rfl⟩ _ ⟨b', hb', rfl⟩) fun w hw i => aux_sym_5555.ge (aux_sym_3657 _ (aux_sym_6407 w hw i ▸ (sec w hw).2 i))
  obtain ⟨V, v1, v2⟩ := complex_eq_of_mvpoly_submodule_lem a x j G aux_sym_5928 cn lie aux_sym_8472 fun _ ⟨b, _, e⟩ => ⟨_, _, e.symm⟩
  have s1 : ∀ t ∈ X.Δ, (G.aux_sym_283 (α t)).1 ∈ (fun p => sym p.2.1) '' S₁ := fun t ht =>
    ⟨_, h_step_33111 _ (X.aux_sym_8474.maps ht), congrArg (fun v => sym (v ∘ Sum.inl)) (X.aux_sym_5600 t ht)⟩
  obtain ⟨n1, aux_sym_6544, -⟩ := mon.aux_sym_9307 _ (s1 u hu)
  obtain ⟨aux_sym_1186, aux_sym_9071⟩ := v1 _ (sec _ aux_sym_6643).1
  simp only [X.aux_sym_5600 u hu] at aux_sym_1186 aux_sym_9071 md₁
  let ι : aux_sym_3583 B.D.n ℚ →ₗ[ℚ] aux_sym_3583 B.E.n ℚ := LinearMap.funLeft ℚ ℚ B.e.symm ∘ₗ (LinearEquiv.sumArrowLequivProdArrow _ _ ℚ ℚ).symm.toLinearMap ∘ₗ .inr _ _ _
  obtain ⟨p1, p2⟩ := aux_sym_3490 g r B (𝔩, V) _ (V.comap ι) ⟨n1, aux_sym_1186⟩ fun _ => Iff.rfl
  obtain ⟨k, aux_sym_838, aux_sym_2364, aux_sym_7726⟩ := (x.aux_sym_5655 _ _ _).1 p1
  have aux_sym_8279 := ((x.aux_sym_5791 _ _ _ p1).2.1 k aux_sym_2364.1 aux_sym_7726.ge).1
  refine ⟨u, X.sub hu, (𝔩, V), ⟨n1, aux_sym_1186⟩, mem_of_superset (X.aux_sym_8474.isOpen.mem_nhds hu) fun t ht =>
    ⟨aux_sym_6544 (s1 t ht), X.aux_sym_5600 t ht ▸ aux_sym_9071 _ (sec _ (X.aux_sym_8474.maps ht)).1⟩, ?_⟩
  let π : aux_sym_298.AuxNs196 G.aux_sym_3431 ℂ →ₗ[ℂ] aux_sym_3628 (g + r) := ⟨⟨fun b => b.toBlocks₁₁.toBlocks₁₂, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  have q0 := aux_sym_53 π (auxDef_9037 ∘ₗ .inr ℂ _ _) (fun _ _ e => (fromBlocks_inj.1 e).2.2.2) (fun _ => rfl) E
  have aux_sym_1323 := md₁ (E.map π) fun _ h => (aux_sym_5555.le h).elim fun b hb => ⟨_, aux_sym_398 _ ⟨b, hb.1, rfl⟩, hb.2 ▸ congrArg π (aux_eq_lem_5382 _ b.1 b.2)⟩
  obtain ⟨aux_sym_2778, y2⟩ := G.c.bij.1 _ (U.aux_sym_8917 1 (one_mem _) _ (C.sub (hP.mem (X.sub hu)))).2
  obtain ⟨a1, -, -, -, -, -, a2⟩ := x.hc _ B.D.L _ B.D.mem
  obtain ⟨b, aux_sym_8407, aux_sym_6691⟩ := a1.surjOn aux_sym_2778
  obtain ⟨aux_sym_5404, aux_sym_9087⟩ := (x.coe B.D _ (mem_connectedComponentIn B.D.mem)).2.2 b aux_sym_8407
  have aux_sym_7089 := (G.c.bij.2 _ aux_sym_2778).2.2
  rw [aux_sym_6691] at aux_sym_5404 aux_sym_9087
  rw [y2, aux_sym_5404] at aux_sym_7089
  have aux_sym_1492 := aux_sym_298.aux_sym_6948.aux_le_lem_9829 B.D k (G.aux_sym_283 (α u)).2 _ _ (E.comap (auxDef_9037 ∘ₗ .inr ℂ _ _)) (fun z hz => by
    have := aux_sym_398 _ (v2 k ((x.aux_sym_5655 _ _ _).2 aux_sym_2364).2.1 aux_sym_838 z hz)
    rwa [aux_eq_lem_5382, aux_sym_9078.aux_sym_5475.ev, Matrix.mul_zero, Matrix.zero_mul, fromBlocks_zero] at this) fun z hz h0 =>
      aux_sym_298.aux_sym_6948.aux_lem_25856 B.D (aux_sym_7089 ▸ (a2 b aux_sym_8407).1.2) (aux_sym_7089 ▸ aux_sym_9087) (aux_sym_298.aux_sym_9507.aux_eq_lem_2314 B.D.mem (by
        rw [← G.c.op.2.2.2.2, ← mulVec_mulVec]; exact aux_sym_298.aux_sym_9507.eq_of_complex_lem_819 B.D.mem _)) hz ((mul_assoc _ _ _).trans h0)
  exact (Nat.succ_le_succ (p2.trans ((add_le_add aux_sym_1323 (aux_sym_8279.trans aux_sym_1492)).trans q0))).trans hE

theorem aux_lem_28795 (a : AuxStruct182) (x : AuxStruct44) (j : aux_sym_10635) (atlas : aux_sym_2832.aux_sym_5475.auxDef_7488) (en : aux_sym_2832.aux_sym_5475.auxDef_11421) (l1 : finrankDef_40) (aux_sym_2187 : complexEventuallyNhdsDef_6) (aux_sym_3490 : auxDef_4440) (aux_sym_2543 : complexOptionDef_7) : complexDistDef_27 := by
  classical
  intro g
  obtain ⟨M₀, aux_sym_7333, aux_sym_5807⟩ := atlas g
  refine ⟨M₀, aux_sym_7333, fun M hM hd h3 r B κ _ θ 𝒯 hB z c₀ ⟨⟨h_step_52617, m₁⟩, h_step_2741, m₂, t₁, ht₁, ne⟩ h0 => ?_⟩
  obtain ⟨L, -, -, 𝒞, -, aux_sym_5928⟩ := aux_sym_5807 M hM hd r c₀.1
  have hz : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have aux_sym_4960 : ∀ t ∈ ball (0 : ℂ) 1, sym (aux_sym_1184 (z t).1) = (z t).1 := fun t ht => aux_sym_9078.aux_sym_5475.aux_eq_lem_13595 (m₁ t ht).1
  obtain ⟨Y, -, hY⟩ := aux_sym_5928 (aux_sym_1184 (z 0).1) ((congrArg (· ∈ aux_sym_2832.aux_sym_10858 g r) (aux_sym_4960 0 hz)).mpr (m₁ 0 hz))
    ((aux_sym_4960 0 hz).symm ▸ left_ne_zero_of_mul (h0 0 hz))
  obtain ⟨G, U, v₁, C, e₁, -, -, -, hU, f₂, f₁, hG⟩ := aux_sym_2543 g r L M M B _ Y κ θ 𝒯 c₀.2 hM h3 hB _ ⟨m₁ 0 hz, m₂ 0 hz⟩ hY
    (right_ne_zero_of_mul (h0 0 hz))
  have aux_sym_8152 := fun t ht => G.c.bij.2 _ (m₂ t ht)
  let α : ℂ → aux_sym_298.complexDef_360 G.aux_sym_3431 := fun t => Sum.elim (aux_sym_1184 (z t).1) (G.c.cd (z t).2)
  have pa : ∀ t ∈ ball (0 : ℂ) 1, G.aux_sym_283 (α t) = z t := fun t ht => Prod.ext (aux_sym_4960 t ht) (aux_sym_8152 t ht).2.1
  obtain rfl : v₁ = α 0 := (Sum.elim_comp_inl_inr v₁).symm.trans (congrArg₂ Sum.elim
    ((aux_sym_9078.aux_sym_5475.aux_eq_lem_569 _).symm.trans (congrArg (aux_sym_1184 ·.1) e₁))
    ((G.c.bij.1 _ (U.aux_sym_8917 1 (one_mem _) _ (C.sub C.mem)).2).2.symm.trans (congrArg (G.c.cd ·.2) e₁)))
  obtain ⟨A, hA⟩ := G.c.B.mulVecLin.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 G.c.op.2.2.2.1)
  have lin : ∀ p, ∃ P : MvPolynomial _ ℂ, ∀ t ∈ ball (0 : ℂ) 1, α t p = MvPolynomial.eval (aux_decl_368 (z t)) P := by
    rintro (p | p)
    · exact ⟨.X (.inl p.1), fun t _ => (MvPolynomial.eval_X (f := aux_decl_368 (z t)) (Sum.inl p.1)).symm⟩
    · refine ⟨∑ i, .C (LinearMap.toMatrix' A p i) * .X (.inr i), fun t ht => (congrFun (LinearMap.congr_fun hA _) p).symm.trans ?_⟩
      simp only [map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, aux_decl_368, Sum.elim_inr, ← (aux_sym_8152 t ht).2.2]
      exact congrFun (LinearMap.toMatrix'_mulVec A _).symm p
  have aux_sym_5811 : aux_sym_9078.aux_sym_8435 fun t => aux_decl_368 (z t) := fun p => p.rec h_step_52617 h_step_2741
  have aux_sym_5420 := fun p => (aux_sym_5811 p).analyticOnNhd isOpen_ball
  have han : AnalyticOnNhd ℂ α (ball 0 1) := fun t ht => analyticAt_pi_iff.2 fun p => (lin p).elim fun P e =>
    AnalyticOnNhd.congr isOpen_ball (fun t ht => AnalyticAt.aeval_mvPolynomial (aux_sym_5420 · t ht) P) (fun t ht => (e t ht).symm) t ht
  obtain ⟨s, t, ρ, β, hP, ind⟩ := aux_sym_298.aux_lem_7087 _ _ U α C (han 0 hz) fun h => ne ((pa _ ht₁).symm.trans ((congrArg G.aux_sym_283
    (han.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const (convex_ball _ _).isPreconnected hz h ht₁)).trans e₁))
  have aux_sym_6682 : ball (0 : ℂ) (min ρ 1) ⊆ ball 0 ρ := ball_subset_ball (min_le_left _ _)
  have p0 := lt_min hP.pos one_pos
  obtain ⟨u, hu, l, n1, aux_sym_6544, aux_sym_1186⟩ := top a x j en aux_sym_3490 Y (ρ := min ρ 1) ⟨p0, hP.complex_dist_fld_2.mono aux_sym_6682, hP.mem.mono_left aux_sym_6682, hP.aux_sym_5950.mono aux_sym_6682, fun Q h =>
    (aux_sym_298.aux_lem_4231 _).2 _ β (convex_ball _ _).isPreconnected hP.aux_sym_5950 hP.ind 0 (mem_ball_self hP.pos) Q
      (mem_of_superset (ball_mem_nhds 0 p0) h), hP.ne, fun p => (hP.dist_fld_13 p).imp fun _ x => ⟨x.1, fun w h => x.2 w (aux_sym_6682 h)⟩,
    fun p => (hP.aux_sym_9447 p).imp fun _ x => ⟨x.1, fun w h => x.2 w (aux_sym_6682 h)⟩,
    fun i j => (hP.dist_fld_12 i j).imp fun _ x => ⟨x.1, fun w h => x.2 w (aux_sym_6682 h)⟩⟩ (fun v h => ⟨(hU v h).1, (hU v h).2.1⟩) hG
  replace hu := ball_subset_ball (min_le_right _ _) hu
  let ev : (Unit → ℂ) →L[ℂ] ℂ := .proj ()
  obtain ⟨_, rfl, aux_sym_9071⟩ := aux_sym_2187 g r B Unit (ev ⁻¹' ball 0 1) (fun w => z (ev w)) {aux_sym_179 l (G.aux_sym_283 (α u))} (isOpen_ball.preimage ev.continuous)
    (((convex_ball _ _).linear_preimage (ev.restrictScalars ℝ).toLinearMap).isConnected ⟨0, hz⟩)
    (fun w hw => (AnalyticAt.pi (aux_sym_5420 · _ hw)).comp (ev.analyticAt w)) (Set.image_subset_iff.2 fun w hw => ⟨m₁ _ hw, m₂ _ hw⟩)
    (Set.countable_singleton _) (fun _ e => ⟨l, _, n1, e⟩) ⟨fun _ => u, hu, ((ev.continuous.tendsto fun _ => u).eventually
      (aux_sym_6544.and (isOpen_ball.mem_nhds hu))).mono fun t ht => ⟨_, rfl, pa _ ht.2 ▸ ht.1⟩⟩
  obtain ⟨aux_sym_5336, aux_sym_5555, aux_sym_3657, -⟩ := (((l1 g r B).2 l _).2 n1).2.2.1 (z 0) (aux_sym_9071 ⟨0, hz, rfl⟩)
  refine ⟨l, aux_sym_5336, fun t ht => aux_sym_5555.ge (aux_sym_9071 ⟨fun _ => t, ht, rfl⟩), fun a' b ha hb => ?_⟩
  have : ∀ p, ∃ k, ∀ v ∈ U.Ω, U.x v (C.f p) = aux_sym_9078.F.aux_sym_138 (aux_sym_2838 (aux_sym_2832.co M) θ) c₀ (G.aux_sym_283 v) k := by
    rintro (p | p)
    · obtain ⟨k, e⟩ := Y.cf p
      refine ⟨(k, c₀.2), fun v h => ?_⟩
      rw [f₁, e]
      exact (congrFun (hU v h).2.1 _).trans (((Y.rat _ (hU v h).1).2 k).trans (mul_div_mul_right _ _ (hU v h).2.2.1).symm)
    · obtain ⟨k, e⟩ := f₂ p
      refine ⟨(c₀.1, k), fun v h => ?_⟩
      rw [e]
      exact ((hU v h).2.2.2 k).trans (mul_div_mul_left _ _ (Y.rat _ (hU v h).1).1).symm
  choose f hf using this
  have aux_sym_6283 : mvpolyComplexEventuallyDef_8 0 fun u (i : s) => Sum.elim (α u) (fun p => aux_sym_9078.F.aux_sym_138 (aux_sym_2838 (aux_sym_2832.co M) θ) c₀ (z u) (f p)) i.1 := fun P hP' => by
    refine ind P ?_
    filter_upwards [hP', ball_mem_nhds _ hP.pos, ball_mem_nhds (0 : ℂ) one_pos] with u h1 h2 h3
    simpa only [hf _ _ (C.sub (hP.mem h2)), pa u h3] using h1
  have h1 := card_le_of_complex_dist_lem s _ aux_sym_6283 (s.filter fun i => i.isLeft) (Finset.filter_subset _ _) a' _
    ((a.G.f.fld_1842 _ _ a' _ α aux_sym_5811 (fun p t ht => (analyticAt_pi_iff.1 (han t ht) p).differentiableAt.differentiableWithinAt) ha).2
      fun p => (lin p).elim fun P e => ⟨Polynomial.X - Polynomial.C P, ⟨0, hz, ((Polynomial.monic_X_sub_C _).map _).ne_zero⟩,
        fun t ht => by simp [e t ht]⟩) (by
    rintro (p | p) hp
    · exact ⟨p, fun u _ => rfl⟩
    · simp at hp)
  have h2 := card_le_of_complex_dist_lem s _ aux_sym_6283 (s.filter fun i => ¬ i.isLeft) (Finset.filter_subset _ _) b _ hb (by
    rintro (p | p) hp
    · simp at hp
    · exact ⟨f p, fun u _ => rfl⟩)
  have h4 := Finset.card_filter_add_card_filter_not (s := s) fun i => i.isLeft
  rw [Fintype.card_coe] at aux_sym_1186
  omega

theorem aux_lem_13422 (a : AuxStruct182) (x : AuxStruct44) (j : aux_sym_10635) : auxDef_12013 := fun atlas en _ _ _ _ l1 aux_sym_2187 aux_sym_3490 aux_sym_2543 _ => aux_lem_28795 a x j atlas en l1 aux_sym_2187 aux_sym_3490 aux_sym_2543
end AuxNs1671.A
