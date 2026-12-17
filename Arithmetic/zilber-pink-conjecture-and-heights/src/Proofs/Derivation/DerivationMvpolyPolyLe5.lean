import Mathlib
import Proofs.Convex.ConvexMvpolyPoly10
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace aux_sym_2832.aux_sym_5475
open Matrix Complex Filter Topology Metric aux_sym_9078 aux_sym_9078.aux_sym_5475
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem le_of_derivation_mvpoly_lem (aux_sym_1247 : AuxNs459) (aux_sym_6849 : aux_sym_11004) (aux_sym_7937 : auxDef_12460) (h_step_37193 : finrankComplexIInfDef) (h_step_38166 : auxDef_8349) (h_step_19404 : auxDef_2417) (h_step_16648 : complexEventuallyNhdsDef_8) (germ : complexDef_459)
    (tan : auxDef_12293) (least : auxDef_2834) (fin : auxDef_11421) (aux_sym_2375 : aux_sym_6374) (h_step_13237 : subfieldComplexDef_9) (h_step_680 : mvpolyPolySubfieldDef_2) (aux_sym_8562 : matrixSubfieldComplexDef) (aux_sym_3463 : auxDef_191) (aux_sym_5769 : complexDef_407)
    (h_step_12958 : detFinrankSubmoduleDef) (aux_sym_2958 : derivationMvpolyDetDef_3) {g r M L : ℕ} {c₀ : aux_sym_3063 g r M} (X : AuxStruct68 g r M L c₀) (hΛ : ∀ γ ∈ aux_sym_5353 g r M, AuxNs3229 γ)
    {K : Subfield ℂ} (hKc : IsAlgClosed K) {𝒢 : Set (MvPolynomial (Fin X.n) ℂ)} (h𝒢 : 𝒢.Finite)
    (h_step_33622 : ∀ P ∈ 𝒢, Over K P) (h_step_15606 : Ideal.span 𝒢 = X.P)
    (hR : ∀ j, ∃ R, R ≠ 0 ∧ mvpolyPolySubfieldDef K R ∧ ∀ v ∈ X.U.Ω, aux_sym_7206 R (fun p => X.U.x v (X.C.f p)) (X.U.x v j) = 0)
    {z : ℕ} (D : Fin z → Derivation ℚ ℂ ℂ) (hK : ∀ t, t ∈ K ↔ ∀ j, D j t = 0) (σ : AuxNs119 (g + r) → ℂ)
    {v : complexDef_360 (g + r)} (aux_sym_6589 : v ∈ X.U.Ω) {y : AuxNs196 (g + r) ℂ} (hy : y.det ≠ 0)
    (h_step_24349 : y.toBlocks₁₂ = sym (fun p => σ p.1) * y.toBlocks₂₂)
    (h_step_12033 : ∀ j, y.map (D j) = y * ∑ k, D j (X.U.x v (X.C.f k)) • X.C.B k v)
    (hind : LinearIndependent ℂ fun j k => D j (X.U.x v (X.ι k))) :
    ∃ 𝔫, aux_sym_2832.aux_sym_5787 𝔫 (sym v) ∧
      (∀ j, ∃ Δ ∈ aux_sym_5617 𝔫 (sym v), aux_decl_308 (F.aux_sym_138 (co M) c₀) (sym v) Δ = fun k => D j (X.U.x v (X.ι k))) ∧
      aux_sym_2832.aux_sym_5355 𝔫 (sym v) + z ≤ subfieldComplexDef_10 K σ + aux_sym_332 K (co M (sym v)) ∧
      (∃ T₀ ∈ aux_sym_2832.aux_sym_179 𝔫 (sym v), ∀ c k, co M T₀ k / co M T₀ c ∈ K) ∧
      ∀ 𝔮 T₁, aux_sym_2832.aux_sym_7570 𝔮 T₁ → F.aux_decl_367 (aux_sym_10858 g r) (co M) K (sym v) ⊆ aux_sym_1032 (aux_sym_5353 g r M) (aux_sym_2832.aux_sym_179 𝔮 T₁) →
        ∃ γ ∈ aux_sym_5353 g r M, ∃ h_step_31483, aux_sym_8668 (aux_sym_345 γ.1) 𝔫 h_step_31483 ∧ h_step_31483 ≤ 𝔮 ∧ aux_sym_2832.aux_sym_7570 𝔮 (aux_sym_47 γ.1 (sym v)) := by
  classical
  have hW : ∀ u ∈ X.U.Ω, u ∈ X.C.W := fun u hu => X.full.all.1 ▸ hu
  have h_step_39579 : ∀ u ∈ X.U.Ω, ∀ j, AnalyticAt ℂ (fun u => X.U.x u j) u := fun u hu => analyticAt_pi_iff.1 (X.U.aux_sym_5420 u hu)
  obtain ⟨n₁, n₂, a, hai, hn₁, h_step_37399, h_step_2762⟩ := h_step_13237 _ _ _ K σ (fun k => co M (sym v) k / co M (sym v) c₀)
    fun q : aux_sym_8611 (g + r) × aux_sym_8611 (g + r) => y q.1 q.2
  obtain ⟨Q, aux_sym_9049, s, aux_sym_7426, hS, hsa, hga, hQ, h_step_21100, h_step_20501, h_step_21532, h_step_12049, hδ⟩ := aux_sym_2958 _ _ _ _ X.U X.v1 X.C K 𝒢 a
    (fun p => σ p.1) y v aux_sym_6589 X.mu.sep X.full h𝒢 h_step_33622 (h_step_15606 ▸ X.aux_sym_1794) hai
    (fun p => h_step_37399 _ (isAlgebraic_algebraMap (⟨σ p.1, (le_sup_right : _ ≤ K ⊔ _)
      (Subfield.subset_closure (Or.inl ⟨_, rfl⟩))⟩ : ↥(K ⊔ Subfield.closure _))))
    (fun j => h_step_37399 _ (by
      obtain ⟨R, h1, h2, h3⟩ := hR j
      refine aux_lem_18200 (sup_le_sup_left (Subfield.closure_mono ?_) K) (h_step_680 _ K (fun u p => X.U.x u (X.C.f p))
        (fun u => X.U.x u j) v R (analyticAt_pi_iff.2 fun p => h_step_39579 v aux_sym_6589 _) (X.C.aux_sym_7565 v (hW v aux_sym_6589))
        (h_step_39579 v aux_sym_6589 j).continuousAt h1 h2 (Filter.mem_of_superset (X.U.isOpen.mem_nhds aux_sym_6589) h3))
      rintro _ ⟨p, rfl⟩
      obtain ⟨k, hk⟩ := X.cf p
      exact Or.inr ⟨k, by simp only [hk, (X.rat v aux_sym_6589).2]; rfl⟩)) (fun i j => h_step_2762 (i, j)) hy h_step_24349
  obtain ⟨⟨h_step_43265, h_step_3241, ha⟩, ⟨hs, hg⟩, h_step_2799, aux_sym_3753⟩ := id hS
  have h_step_54887 : ∀ w ∈ aux_sym_9049, s w ∈ X.U.Ω := fun w hw => (h_step_2799 w hw).1.2.1
  have h_step_43943 : ∀ u ∈ X.U.Ω, (X.C.aux_sym_5986 u).det ≠ 0 := fun u hu => (X.C.ne _ (hW u hu)).2
  set c0 : (Fin n₁ ⊕ Fin n₂ → ℂ) → AuxNs196 (g + r) ℂ := fun w => aux_sym_7426 w * (X.C.aux_sym_5986 (s w))⁻¹ with h_step_23380
  have hc0 : matrixDef_329 ℂ c0 aux_sym_9049 := fun i j w hw => analytic_of_matrix_lem (fun i j => hg i j w hw)
    (analytic_of_matrix_det_lem (fun i j => AnalyticAt.comp (g := fun u => X.C.aux_sym_5986 u i j) (X.C.complex_fld_14 i j _ (h_step_54887 w hw)) (hs w hw))
      (h_step_43943 _ (h_step_54887 w hw))) i j
  have hcd : ∀ w ∈ aux_sym_9049, (c0 w).det ≠ 0 := fun w hw => by
    simp only [c0, det_mul, det_nonsing_inv, Ring.inverse_eq_inv]
    exact mul_ne_zero (h_step_2799 w hw).2 (inv_ne_zero (h_step_43943 _ (h_step_54887 w hw)))
  have hD0 : ∀ j, aux_sym_1133 ℂ c0 a (fun i => D j (a i)) = 0 := fun j => hδ (D j) (fun t ht => (hK t).1 ht j) (h_step_12033 j)
  obtain ⟨sk, μ, h_step_52766, hμ⟩ := aux_sym_8562 _ _ K a (aux_sym_165 c0) hai h_step_21532
  have hdn := aux_sym_3463 _ _ _ K a c0 D sk μ hai hK
    (fun i j w hw => by rw [Set.mem_singleton_iff.1 hw]; exact hc0 i j a ha) (hcd a ha) h_step_52766 hμ hD0
  obtain ⟨h_step_8297, hom⟩ := aux_sym_5769 _ _ c0 aux_sym_9049 a sk μ h_step_43265 h_step_3241.isPreconnected ha hc0 hcd (fun i p q => by
    obtain ⟨-, P, hP, -, h⟩ := h_step_21532 i p q
    exact ⟨_, h, P, hP, fun w hw => hw⟩) h_step_52766 (fun i k => (hμ i k).1) hdn
  set A := X.C.aux_sym_5986 v * y⁻¹ with aux_sym_1012
  have h_step_43492 : A * y = X.C.aux_sym_5986 v := by rw [← hga, aux_sym_3753, hsa]
  have hA : A.det ≠ 0 := fun h0 => h_step_43943 v aux_sym_6589 (by rw [← h_step_43492, det_mul, h0, zero_mul])
  obtain ⟨e1, e2, aux_sym_7858, aux_sym_755⟩ := submodule_complex_eq_of_matrix_lem_3 h_step_43265 ha hc0 hA hdn h_step_8297 hom
  have aux_sym_9899 := fin g r _ _ X.U X.v1 X.C Q aux_sym_9049 a s aux_sym_7426 A X.mu X.full hS
  have hc : (fun w => A * aux_sym_7426 w * (X.C.aux_sym_5986 (s w))⁻¹) = fun w => A * c0 w := funext fun w => Matrix.mul_assoc _ _ _
  simp only [hc] at aux_sym_9899
  obtain ⟨S, Γ, 𝔩, 𝔫, hM, hn, h_step_6366, h_step_23904⟩ := aux_sym_9899 e2 aux_sym_7858 aux_sym_755
  rw [hsa] at h_step_23904
  obtain ⟨𝒩, h_step_34408, hKN, -, hN⟩ := aux_sym_2375 _ K a hai
  have hch : ∀ j n, D j (X.U.x v n) = fderiv ℂ (fun u => X.U.x u n) v (fderiv ℂ s a fun i => D j (a i)) := fun j n => by
    have := (hN _ ((h_step_34408 _).2 (h_step_21100 n))).2.2.2 (D j) fun t ht => (hK t).1 ht j
    rw [fderiv_fun_comp (g := fun u => X.U.x u n) a (h_step_39579 _ (h_step_54887 a ha) n).differentiableAt (hs a ha).differentiableAt,
      hsa] at this
    exact this
  obtain ⟨E, hE, aux_sym_398⟩ := (h_step_12958 _).1 _ _ z (sym v) (fun i => aux_sym_165 (fun w => A * c0 w) i a) (fun j i => D j (a i))
    (fun i => by
      rw [e1]
      exact (h_step_12958 _).2 _ _ A y _ (h_step_43492 ▸ h_step_43943 v aux_sym_6589) h_step_24349 (h_step_43492 ▸ X.C.flag v aux_sym_6589) (h_step_12049 i))
    (fun j => by rw [aux_lem_25351, complex_eq_of_matrix_analytic_lem A fun i j => hc0 i j a ha, hD0, Matrix.mul_zero, Matrix.zero_mul])
    (Fintype.linearIndependent_iff.2 fun l hl => Fintype.linearIndependent_iff.1 hind l (funext fun k => by
      have h1 := congrArg (fderiv ℂ (fun u => X.U.x u (X.ι k)) v)
        (h_step_20501 (∑ j, l j • fun i => D j (a i)) fun i => by simpa using congrFun hl i)
      simp only [map_sum, map_smul, map_zero, ← hch] at h1
      simpa using h1))
  obtain ⟨h_step_28412, hsub, -⟩ := hn.aux_sym_9307 _ ⟨_, h_step_6366 a ha, congrArg sym hsa⟩
  have hws : ∀ w ∈ aux_sym_9049, sym (s w) ∈ aux_sym_2832.aux_sym_179 𝔩 (sym v) := fun w hw => hsub ⟨_, h_step_6366 w hw, rfl⟩
  have aux_sym_8282 : ∀ u ∈ X.U.Ω, co M (sym u) = co M (sym u) c₀ • fun k => X.U.x u (X.ι k) := fun u hu => funext fun k => by
    rw [Pi.smul_apply, (X.rat u hu).2, smul_eq_mul, F.aux_sym_138, mul_div_cancel₀ _ (X.rat u hu).1]
  refine ⟨𝔩, h_step_28412, fun j => ⟨sym (fderiv ℂ s a fun i => D j (a i)), ?_, funext fun k => ?_⟩, ?_, ?_,
    fun 𝔮 T₁ hq hloc => ?_⟩
  · have h0 : a + (0 : ℂ) • (fun i => D j (a i)) = a := by simp
    have hl : HasDerivAt (fun t : ℂ => a + t • fun i => D j (a i)) (fun i => D j (a i)) 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).smul_const fun i => D j (a i)).const_add a
    have ht := hl.continuousAt.tendsto
    rw [h0] at ht
    have := tan g r 𝔩 (fun t => s (a + t • fun i => D j (a i)))
      (AnalyticAt.comp_of_eq (g := s) (f := fun t : ℂ => a + t • fun i => D j (a i)) (hs a ha)
        (analyticAt_const.add (analyticAt_id.smul analyticAt_const)) h0) (by
        rw [h0, hsa]
        exact (ht.eventually (h_step_43265.mem_nhds ha)).mono fun t h => hws _ h)
    rw [h0, hsa, show deriv (fun t : ℂ => s (a + t • fun i => D j (a i))) 0 = _ from
      ((hs a ha).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 hl h0.symm).deriv] at this
    exact this
  · set w := fderiv ℂ s a fun i => D j (a i) with hw
    have h1 := aux_eq_lem_1735 (h_step_39579 v aux_sym_6589 (X.ι k)).differentiableAt (sym w)
    rw [aux_eq_lem_569] at h1
    rw [hch, ← h1]
    have ht : Tendsto (fun t : ℂ => v + t • w) (𝓝 0) (𝓝 v) := by
      simpa using (show Continuous fun t : ℂ => v + t • w by fun_prop).tendsto 0
    refine Filter.EventuallyEq.deriv_eq ((ht.eventually (X.U.isOpen.mem_nhds aux_sym_6589)).mono fun t h => ?_)
    have h2 : sym v + t • sym w = sym (v + t • w) :=
      ((linearMapDef_78.map_add v (t • w)).trans (congrArg _ (linearMapDef_78.map_smul t w))).symm
    simp only [h2, aux_eq_lem_569, (X.rat _ h).2]
  · have h1 := h_step_23904 E aux_sym_398
    have h2 := le_of_subfield_complex_lem_7 K (co M (sym v)) c₀
    rw [Fintype.card_fin] at hE
    omega
  · obtain ⟨w, hwK, hw⟩ := (dense_pi Set.univ fun _ _ => complex_of_subfield_lem_3 hKc).exists_mem_open h_step_43265 ⟨a, ha⟩
    have hxK : ∀ n, X.U.x (s w) n ∈ K := fun n => aux_lem_14276 hKc (p := (Q.P (.inl n)).map (MvPolynomial.eval w))
      (fun h0 => by
        obtain ⟨t, ht⟩ := Q.lc (.inl n)
        have h1 := congrArg (fun p => p.coeff (Q.P (.inl n)).natDegree) h0
        simp only [Polynomial.coeff_map, Polynomial.coeff_natDegree, Polynomial.coeff_zero] at h1
        exact (h_step_2799 w hw).1.1 (by rw [ht, map_mul, h1, zero_mul]))
      (fun k => by rw [Polynomial.coeff_map]; exact aux_lem_80 (hQ _ k) fun i => hwK i trivial) ((h_step_2799 w hw).1.2.2 (.inl n))
    refine ⟨_, hws w hw, fun c k => ?_⟩
    rw [aux_sym_8282 _ (h_step_54887 w hw), Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
      mul_div_mul_left _ _ (X.rat _ (h_step_54887 w hw)).1]
    exact div_mem (hxK _) (hxK _)
  · have := le_of_convex_mvpoly_lem aux_sym_1247 aux_sym_6849 aux_sym_7937 h_step_37193 h_step_38166 h_step_19404 h_step_16648 germ least hM hn hΛ
      (σ := fun w => (s w, fun x => (A * aux_sym_7426 w) x.1 x.2)) h_step_43265 h_step_3241 ha
      (fun w hw => (hs w hw).prod (analyticAt_pi_iff.2 fun x => analytic_of_matrix_lem (f := fun _ => A)
        (fun _ _ => analyticAt_const) (fun i j => hg i j w hw) _ _)) h_step_6366 hq fun w hw =>
      hloc ⟨X.mu.mem _ (h_step_54887 w hw), by
        rintro _ ⟨k, P, hP, hPK, rfl⟩ h0
        let ψ : (Fin n₁ ⊕ Fin n₂ → ℂ) → ℂ := fun w => MvPolynomial.eval (fun k => X.U.x (s w) (X.ι k)) P
        have h1 : ψ ∈ 𝒩 := by
          have : ψ = ∑ m ∈ P.support, (fun _ => P.coeff m) * ∏ i, (fun w => X.U.x (s w) (X.ι i)) ^ m i := by
            funext w
            simp [ψ, MvPolynomial.eval_eq']
          rw [this]
          exact sum_mem fun m _ => mul_mem (hKN _ (hPK m)) (prod_mem fun i _ => pow_mem ((h_step_34408 _).2 (h_step_21100 _)) _)
        have h2 : AnalyticOnNhd ℂ ψ aux_sym_9049 := fun w hw => AnalyticAt.aeval_mvPolynomial
          (fun k => AnalyticAt.comp (g := fun u => X.U.x u (X.ι k)) (h_step_39579 _ (h_step_54887 w hw) _) (hs w hw)) P
        beta_reduce at h0 ⊢
        rw [aux_sym_8282 v aux_sym_6589, aux_lem_5346 hP, mul_eq_zero_iff_left (pow_ne_zero _ (X.rat v aux_sym_6589).1), ← hsa] at h0
        rw [aux_sym_8282 _ (h_step_54887 w hw), aux_lem_5346 hP, show MvPolynomial.eval _ P = 0 from
          h2.eqOn_zero_of_preconnected_of_eventuallyEq_zero h_step_3241.isPreconnected ha ((hN ψ h1).2.2.1 h0) hw, mul_zero]⟩
    rwa [hsa] at this

end aux_sym_2832.aux_sym_5475
