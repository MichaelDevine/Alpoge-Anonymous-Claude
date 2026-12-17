import Proofs.IntermediateField.IntermediateFieldPolyMatrix22
import Proofs.Padic.PadicMatrixSubmodule5
import Proofs.Polynomial.PolyMatrixTrace14

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_3199.A
open Matrix Finset Filter Topology aux_sym_6671.AuxNs5964 aux_sym_6671.L Polynomial Complex
open aux_sym_4504 (AuxNs6081 AuxNs742)
open aux_sym_4504.H (aux_sym_676 aux_sym_8633)
open aux_sym_7836 (AuxNs5604 Eqv)

variable {n : ℕ} {U : aux_sym_5898 n}
theorem aux_lem_7480 (σ : aux_sym_5908) {v : aux_sym_3583 n ℂ} (h : v ∈ aux_sym_13 U) : σ ∘ v ∈ aux_sym_13 U := aux_lem_3956.2 fun φ => aux_lem_3956.1 h (φ ∘ₗ (aux_sym_7115 σ).toLinearMap)
theorem aux_sym_3800 {x : aux_sym_3583 n ℝ} : aux_sym_135 x ∈ aux_sym_13 U ↔ x ∈ aux_sym_4713 U := ⟨fun h => aux_lem_33201.2 fun φ => aux_lem_3956.1 h (φ ∘ₗ reLm.restrictScalars ℚ),
  fun h => aux_lem_3956.2 fun φ => aux_lem_33201.1 h (φ ∘ₗ ofRealHom.toRatAlgHom.toLinearMap)⟩
theorem aux_lem_4604 {W : aux_sym_10453 n ℂ} (h : ∀ a ∈ U, aux_sym_2124 ℂ a ∈ W) : aux_sym_13 U ≤ W := Submodule.span_le.2 (Set.forall_mem_image.2 h)
theorem aux_iff_lem_145 {δ : aux_sym_5046 n ℚ} {b : ℂ} : b ∈ aux_sym_676 δ ↔ b ∈ aux_sym_638 δ := aux_sym_4504.H.aeval_iff_lem_4.trans (mem_rootSet_of_ne (aux_sym_4504.H.aux_lem_8853 δ)).symm
theorem rel {ι : Type} [Fintype ι] {δ : aux_sym_5046 n ℚ} {k : Top.aux_sym_6424} {wt : ℂ → ℤ} {q : ℕ} {w : AuxNs5604 q} {Q : ℚ[X]} {u : ℕ → aux_sym_5046 n ℤ}
    (hr : ∀ b ∈ aux_sym_638 δ, b ∈ k ∧ ‖b‖ = 1) (f : aux_sym_34 k w.σ) (aux_sym_1186 : ¬ q ∣ 3) (h3 : aux_sym_2711 3 (u 3) 1)
    (h1 : ∀ b ∈ aux_sym_638 δ, ‖aeval b Q‖ = 1 ∧ w.ν (aeval b Q) = w.ν q ^ wt b)
    (h2 : ∀ M, 0 < M → M.Coprime q → Eqv q M (aeval δ Q) (aux_sym_7836.aux_sym_3395 (u M))) (b : ι → ℂ) (hb : ∀ i, b i ∈ aux_sym_638 δ) (m : ι → ℤ) :
    ((∀ σ : aux_sym_5908, ∑ i, m i * wt (σ (b i)) = 0) → ∏ i, aeval (b i) Q ^ m i = 1) ∧
      ∀ t, 0 < t → (∏ i, aeval (b i) Q ^ m i) ^ t = 1 → ∀ σ : aux_sym_5908, ∑ i, m i * wt (σ (b i)) = 0 := by
  classical
  have q0 := w.ν.pos (Nat.cast_ne_zero.2 w.hp.1.ne_zero : (q : ℂ) ≠ 0)
  have e : ∀ σ : aux_sym_5908, σ (∏ i, aeval (b i) Q ^ m i) = ∏ i, aeval (σ (b i)) Q ^ m i := fun σ => by simp only [map_prod, map_zpow₀, aux_sym_5461]
  have v : ∀ σ : aux_sym_5908, w.ν (σ (∏ i, aeval (b i) Q ^ m i)) = w.ν q ^ ∑ i, m i * wt (σ (b i)) := fun σ => by
    rw [e]
    induction (univ : Finset ι) using Finset.induction_on with
    | empty => simp
    | insert i S a ih => rw [prod_insert a, sum_insert a, map_mul, ih, zpow_add₀ q0.ne', map_zpow₀, (h1 _ (aux_decl_216 σ (hb i))).2,
        ← _root_.zpow_mul, mul_comm (m i)]
  have y := aux_sym_8166 (wt := 0) (u := fun _ => u) (fun b m => ⟨(hr b m).1, (hr b m).2, rfl⟩) (fun _ _ => h3) w aux_sym_1186 f (fun b m => (h1 b m).1) h2
  refine ⟨fun h => aux_sym_6806 (mem_algebraicClosure_iff.1 (prod_mem fun i _ => zpow_mem (IntermediateField.adjoin_simple_le_iff.2
    (mem_algebraicClosure_iff.2 ⟨_, mem_rootSet.1 (hb i)⟩) (IntermediateField.algebra_adjoin_le_adjoin _ _
      (aeval_mem_adjoin_singleton ℚ _))) _)) (fun r p => ?_) (fun σ => by simp [e, fun i => (h1 _ (aux_decl_216 σ (hb i))).1, -map_prod])
    fun z => prod_le_of_complex_lem (aux_lem_102 z) (z.ν.nonneg _) fun i => aux_le_lem_4178 (aux_lem_102 z) ((y 3 z fun x => aux_sym_1186 x.symm.dvd).2 _ (hb i)).2 _, fun t t0 h σ =>
      (zpow_eq_one_iff_right₀ q0.le (aux_lem_102 w).ne).1 ((v σ).symm.trans (aux_eq_lem_5538 t0.ne' (by rw [← map_pow, h, map_one])))⟩
  rcases eq_or_ne r q with rfl | x
  · exact ⟨w, fun σ => by rw [v, h, zpow_zero]⟩
  · exact (aux_lem_19754 p).imp fun z _ σ => by rw [e]; simp [map_prod, fun i => ((y r z x).2 _ (aux_decl_216 σ (hb i))).1]

variable {D : AuxStruct54} {𝔱 : aux_sym_5898 D.n} {x : aux_sym_3583 D.n ℝ} {δ : aux_sym_5046 D.n ℚ}
theorem aux_sym_10757 {U : aux_sym_5898 D.n} (h : x ∈ D.X) (m : x ∈ aux_sym_4713 U) (a : U ≤ D.aux_sym_5619 U) : ∃ 𝔱, AuxNs6081 D 𝔱 x ∧ U ≤ 𝔱 := by
  obtain ⟨M, ⟨l, c⟩, z⟩ := set_has_maximal_iff_noetherian.2 inferInstance {W : aux_sym_5898 D.n | U ≤ W ∧ W ≤ D.aux_sym_5619 W} ⟨U, le_rfl, a⟩
  refine ⟨M, ⟨⟨h, fun a p b q => aux_iff_lem_1823.1 (c q) a p ▸ zero_mem _, aux_sym_2070.2 l m⟩, fun b => ⟨fun p => aux_iff_lem_1823.1 (c p), fun p =>
    (le_sup_left.eq_of_not_lt (z (M ⊔ ℚ ∙ b) ⟨l.trans le_sup_left, fun s hs => aux_iff_lem_1823.2 fun t ht => ?_⟩)).ge
      (Submodule.mem_sup_right (Submodule.mem_span_singleton_self b))⟩⟩, l⟩
  obtain ⟨s, hs', _, r, rfl⟩ := Submodule.mem_sup.1 hs
  obtain ⟨t, ht', _, r', rfl⟩ := Submodule.mem_sup.1 ht
  obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 r
  obtain ⟨r', rfl⟩ := Submodule.mem_span_singleton.1 r'
  simp [aux_sym_5935, aux_sym_8511, add_mulVec, mulVec_add, smul_mulVec, mulVec_smul, aux_sym_6513, aux_eq_lem_10312 b s, p s hs', p t ht',
    aux_iff_lem_1823.1 (c hs') t ht']
theorem aux_sym_1716 (mt : AuxNs6081 D 𝔱 x) : aux_sym_13 (D.aux_decl_364 x) = .span ℂ (Set.range fun σ : aux_sym_5908 => σ ∘ (I • aux_sym_135 x)) := by
  have c : ∀ U, x ∈ aux_sym_4713 U → Submodule.span ℂ (Set.range fun σ : aux_sym_5908 => σ ∘ (I • aux_sym_135 x)) ≤ aux_sym_13 U := fun U h =>
    Submodule.span_le.2 (Set.forall_mem_range.2 fun σ => aux_lem_7480 σ (Submodule.smul_mem _ _ (aux_sym_3800.2 h)))
  refine le_antisymm (aux_lem_4604 fun a h => (sInf_le (s := {U | D.Sub U ∧ x ∈ aux_sym_4713 U})
    (a := 𝔱 ⊓ ((Submodule.span ℂ (Set.range fun σ : aux_sym_5908 => σ ∘ (I • aux_sym_135 x))).restrictScalars ℚ).comap
      ((Algebra.linearMap ℚ ℂ).compLeft _))
    ⟨fun a p b q => (mt.2 b).1 q.1 a p.1 ▸ zero_mem _, aux_sym_3800.1 ((Submodule.smul_mem_iff _ I_ne_zero).1 (aux_decl_209
      (V := .span ℂ (Set.range fun σ : aux_sym_5908 => σ ∘ (I • aux_sym_135 x))) (fun σ v h => ?_)
      (fun m h => ?_) (Submodule.subset_span ⟨1, rfl⟩)))⟩ h).2) (c _ (aux_lem_32166 mt.1.1).2.2)
  · induction h using Submodule.span_induction with
    | mem _ h => obtain ⟨τ, rfl⟩ := h; exact Submodule.subset_span ⟨σ * τ, rfl⟩
    | zero => exact (_root_.funext fun _ => map_zero σ : σ ∘ (0 : aux_sym_3583 D.n ℂ) = 0).symm ▸ zero_mem _
    | add a b _ _ p q => exact (_root_.funext fun _ => map_add σ _ _ : σ ∘ (a + b) = σ ∘ a + σ ∘ b) ▸ add_mem p q
    | smul c a _ p => exact (_root_.funext fun _ => map_mul σ _ _ : σ ∘ (c • a) = σ c • σ ∘ a) ▸ Submodule.smul_mem _ _ p
  · rw [show (Int.cast ∘ m : aux_sym_3583 D.n ℂ) = aux_sym_135 (aux_sym_8218 (aux_sym_7755 m)) from _root_.funext fun i => by simp [aux_sym_135, aux_sym_8218, aux_sym_7755]] at h ⊢
    exact aux_sym_3800.2 (aux_sym_7515 ⟨aux_iff_lem_1369.1 (aux_sym_3800.1 (c _ mt.1.2.2 h)), h⟩)
theorem tor (mt : AuxNs6081 D 𝔱 x) (sp : AuxNs163 D 𝔱 δ) : ∃ (ω : ℂ → aux_sym_3583 D.n ℂ →ₗ[ℂ] ℂ) (wt : ℂ → ℤ), ∀ b ∈ aux_sym_676 δ, (∀ t ∈ aux_sym_13 𝔱, ∀ v,
    aux_sym_8633 ℂ δ *ᵥ v = b • v → ad D.L ℂ t *ᵥ v = ω b t • v) ∧ ∀ σ : aux_sym_5908, ω b (σ.symm ∘ (I • aux_sym_135 x)) = wt (σ b) := by
  have : ∀ b ∈ aux_sym_676 δ, ∃ ω : aux_sym_3583 D.n ℂ →ₗ[ℂ] ℂ, ∀ t ∈ aux_sym_13 𝔱, ∀ v, aux_sym_8633 ℂ δ *ᵥ v = b • v → ad D.L ℂ t *ᵥ v = ω t • v := fun b m => by
    obtain ⟨z, z0, e⟩ := aux_sym_4504.H.complex_ne_zero_lem_53 m
    obtain ⟨φ, p⟩ := Module.Projective.exists_dual_eq_one ℂ z0
    refine ⟨φ ∘ₗ toLin'.toLinearMap.flip z ∘ₗ aux_sym_5248 D.L ℂ, fun t h v w => aux_lem_4604 (W := LinearMap.eqLocus
      (toLin'.toLinearMap.flip v ∘ₗ aux_sym_5248 D.L ℂ) ((φ ∘ₗ toLin'.toLinearMap.flip z ∘ₗ aux_sym_5248 D.L ℂ).smulRight v)) (fun a h => ?_) h⟩
    obtain ⟨c, k⟩ := (aux_sym_4504.H.aux_sym_51 sp.2.2.1 sp.1.2.2 sp.2.2.2).2 (ad D.L ℚ a + 1) (by
      rw [add_mul, mul_add, sp.1.1.1, sp.1.2.2 a h, one_mul, mul_one]) (fun s p => by
        rw [add_mulVec, (mt.2 s).1 p a h, zero_add, one_mulVec]) b m
    simp only [map_add, map_one, add_mulVec, one_mulVec, ← eq_sub_iff_add_eq, show aux_sym_8633 ℂ (ad D.L ℚ a) = ad D.L ℂ (aux_sym_2124 ℂ a) from
      aux_decl_282 (algebraMap ℚ ℂ) a] at k
    change ad D.L ℂ (aux_sym_2124 ℂ a) *ᵥ v = φ (ad D.L ℂ (aux_sym_2124 ℂ a) *ᵥ z) • v
    rw [k v w, k z e, map_sub, map_smul, p, smul_eq_mul, mul_one, sub_smul, one_smul]
  choose! ω h using this
  have μ : I • aux_sym_135 x ∈ aux_sym_13 𝔱 := Submodule.smul_mem _ _ (aux_sym_3800.2 mt.1.2.2)
  have : ∀ b ∈ aux_sym_676 δ, ∃ w : ℤ, ω b (I • aux_sym_135 x) = w := fun b m => by
    obtain ⟨z, z0, e⟩ := aux_sym_4504.H.complex_ne_zero_lem_53 m
    have c := congrArg (· *ᵥ z) (show ad D.L ℂ (I • aux_sym_135 x) ^ 3 = ad D.L ℂ (I • aux_sym_135 x) by
      rw [aux_sym_8511, _root_.smul_pow, complex_eq_lem_155 (aux_sym_122.aux_sym_4841 mt.1.1), I_pow_three, neg_smul_neg])
    simp only [pow_three, ← mulVec_mulVec, h b m _ μ z e, mulVec_smul, smul_smul] at c
    replace c := smul_left_injective ℂ z0 c
    generalize ω b _ = s at c
    rcases mul_eq_zero.1 (show s * ((s - 1) * (s + 1)) = 0 by linear_combination c) with h | h
    · exact ⟨0, by simp [h]⟩
    exact (mul_eq_zero.1 h).elim (fun h => ⟨1, by simp [sub_eq_zero.1 h]⟩) fun h => ⟨-1, by simp [eq_neg_of_add_eq_zero_left h]⟩
  choose! wt hw using this
  refine ⟨ω, wt, fun b m => ⟨h b m, fun σ => ?_⟩⟩
  obtain ⟨z, z0, e⟩ := aux_sym_4504.H.complex_ne_zero_lem_53 m
  have m' := aux_iff_lem_145.2 (aux_decl_216 σ (aux_iff_lem_145.1 m))
  have := congrArg (σ.symm.toRingHom ∘ ·) (h _ m' _ μ (σ ∘ z) (((congrArg (· *ᵥ _) (Matrix.ext fun _ _ =>
    (map_ratCast σ _).symm)).trans (eq_of_matrix_ring_hom_lem_2 σ.toRingHom _ z).symm).trans (e ▸ _root_.funext fun _ => map_mul σ _ _)))
  simp only [eq_of_matrix_ring_hom_lem_2, aux_decl_282, hw _ m', show σ.symm.toRingHom ∘ σ ∘ z = z from _root_.funext fun _ => σ.symm_apply_apply _] at this
  exact smul_left_injective ℂ z0 ((h b m _ (aux_lem_7480 σ.symm μ) z e).symm.trans (this.trans (_root_.funext fun i => by simp)))

theorem aux_decl_384 {l : ℕ} [Fact l.Prime] {F : Type} [NormedField F] (J : ℚ_[l] →+* F) (h : ∀ a, ‖J a‖ = ‖a‖)
    (aux_sym_2268 : IsNonarchimedean (norm : F → ℝ)) : IsUltrametricDist F ∧ Continuous J :=
  ⟨IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm aux_sym_2268, (AddMonoidHomClass.isometry_of_norm J h).continuous⟩
section
variable {ω : ℂ → aux_sym_3583 D.n ℂ →ₗ[ℂ] ℂ} {wt : ℂ → ℤ} (mt : AuxNs6081 D 𝔱 x) (hω : ∀ b ∈ aux_sym_676 δ, (∀ t ∈ aux_sym_13 𝔱, ∀ v,
  aux_sym_8633 ℂ δ *ᵥ v = b • v → ad D.L ℂ t *ᵥ v = ω b t • v) ∧ ∀ σ : aux_sym_5908, ω b (σ.symm ∘ (I • aux_sym_135 x)) = wt (σ b))
include mt hω
theorem aux_sym_110 {l : ℕ} [Fact l.Prime] (aux_sym_6360 : auxDef_13449) (P : aux_sym_360 l) {F : Type} [NormedField F] [CharZero F] (e : ℂ →+* F)
    (aux_sym_2291 : Continuous (e.comp P.j)) (Q : ℕ → ℚ[X]) (g : aux_sym_5046 D.n ℚ_[l]) (y : aux_sym_3583 D.n ℚ_[l]) (i : ∀ s, AuxNs742 D 𝔱 (aeval δ (Q s)))
    (h : aux_sym_5128 g (ad D.L _ y)) (t : Tendsto (fun s => (aeval δ (Q s)).map (Rat.castHom ℚ_[l])) atTop (𝓝 g)) : P.j ∘ y ∈ aux_sym_13 𝔱 ∧
      ∀ b ∈ aux_sym_676 δ, ∃ t, Tendsto (fun s => e (aeval b (Q s))) atTop (𝓝 t) ∧ aux_sym_899 l t (e (ω b (P.j ∘ y))) := by
  have aux_sym_2778 : P.j ∘ y ∈ aux_sym_13 𝔱 := mem_of_ring_hom_complex_lem_11 _ (aux_sym_4674.2 fun φ => (mt.2 _).2 fun a m => _root_.funext fun c => by
    have f : g *ᵥ aux_sym_2124 ℚ_[l] a = aux_sym_2124 _ a := tendsto_nhds_unique
      (((continuous_id.matrix_mulVec (continuous_const (y := aux_sym_2124 ℚ_[l] a))).tendsto g).comp t) (tendsto_const_nhds.congr fun s =>
        (congrArg (aux_sym_2124 ℚ_[l]) ((i s).2.2 a m)).symm.trans (eq_of_matrix_ring_hom_lem_2 (Rat.castHom ℚ_[l]) (aeval δ (Q s)) a))
    have := congrArg φ (congrFun ((aux_eq_lem_10312 (aux_sym_2124 ℚ_[l] a) y).trans (neg_eq_zero.2 ((aux_sym_92 aux_sym_6360 P h).aux_decl_178 f))) c)
    rw [← show (ad D.L ℚ a).map (Rat.castHom ℚ_[l]) = ad D.L _ (aux_sym_2124 ℚ_[l] a) from aux_decl_282 _ a] at this
    simpa [mulVec, dotProduct, ← Rat.smul_def] using this)
  refine ⟨aux_sym_2778, fun b m => ?_⟩
  obtain ⟨z, z0, w⟩ := aux_sym_4504.H.complex_ne_zero_lem_53 m
  obtain ⟨c, zc⟩ := Function.ne_iff.1 z0
  replace zc := (_root_.map_ne_zero e).2 zc
  have e1 : ∀ A : aux_sym_5046 D.n ℚ, (A.map (Rat.castHom ℚ_[l])).map (e.comp P.j) *ᵥ (e ∘ z) = e ∘ (aux_sym_8633 ℂ A *ᵥ z) := fun A => by
    rw [eq_of_matrix_ring_hom_lem_2]
    exact congrArg (· *ᵥ (e ∘ z)) (Matrix.ext fun a b => (map_ratCast (e.comp P.j) (A a b)).trans (map_ratCast e (A a b)).symm)
  have t' : ∀ c, Tendsto (fun s => e (aeval b (Q s)) * e (z c)) atTop (𝓝 ((g.map (e.comp P.j) *ᵥ (e ∘ z)) c)) := fun c =>
    (tendsto_pi_nhds.1 ((((continuous_id.matrix_map aux_sym_2291).matrix_mulVec (continuous_const (y := e ∘ z))).tendsto g).comp t) c).congr
      fun s => (congrFun (e1 (aeval δ (Q s))) c).trans (by rw [aux_sym_4504.H.aeval_eq_of_poly_lem_5 w]; exact map_mul e _ _)
  have t1 := ((t' c).div_const (e (z c))).congr fun s => mul_div_cancel_right₀ _ zc
  refine ⟨_, t1, of_tendsto_nhds_lem_13 (π := of fun i _ => e (z i)) ((aux_sym_92 aux_sym_6360 P h).map aux_sym_2291) (fun p => zc (congrFun (congrFun p c) c))
    (Matrix.ext fun i _ => tendsto_nhds_unique (t' i) (t1.mul_const _)) (Matrix.ext fun i _ => ?_)⟩
  show ((ad D.L _ y).map (e.comp P.j) *ᵥ (e ∘ z)) i = _
  rw [RingHom.coe_comp, ← Matrix.map_map, ← eq_of_matrix_ring_hom_lem_2, aux_decl_282, (hω b m).1 _ aux_sym_2778 z w]
  exact map_mul e _ _
theorem aux_decl_558 (sp : AuxNs163 D 𝔱 δ) {y : aux_sym_3583 D.n ℂ} (aux_sym_2778 : y ∈ aux_sym_13 𝔱) (r : ∀ c : aux_sym_676 δ → ℤ, (∀ σ : aux_sym_5908, ∑ b, c b * wt (σ b) = 0) →
    ∑ b, c b * ω b y = 0) : y ∈ aux_sym_13 (D.aux_decl_364 x) := by
  classical
  have le : D.aux_decl_364 x ≤ 𝔱 := sInf_le mt.1.2
  let Ω : aux_sym_3583 D.n ℂ →ₗ[ℂ] aux_sym_676 δ → ℂ := LinearMap.pi fun b => ω b
  obtain ⟨y', m', z⟩ : Ω y ∈ (aux_sym_13 (D.aux_decl_364 x)).map Ω := by
    by_contra z
    obtain ⟨φ, p, p'⟩ := Submodule.exists_dual_map_eq_bot_of_notMem z inferInstance
    obtain ⟨c, rfl⟩ := (dotProductEquiv ℂ (aux_sym_676 δ)).surjective φ
    refine p ((dotProduct_comm _ _).trans (aux_decl_209 (V := ⨅ σ : aux_sym_5908, LinearMap.ker (dotProductEquiv ℂ _ fun b : aux_sym_676 δ => (wt (σ b) : ℂ)))
      (W := LinearMap.ker (dotProductEquiv ℂ _ (Ω y))) (fun τ v h => (Submodule.mem_iInf _).2 fun σ => by
        simpa [dotProduct] using congrArg τ ((Submodule.mem_iInf _).1 h σ)) (fun c h => ?_)
      ((Submodule.mem_iInf _).2 fun σ => (dotProduct_comm _ _).trans ((congrArg (c ⬝ᵥ ·) (_root_.funext fun b =>
        ((hω b b.2).2 σ).symm)).trans (p'.le ⟨_, ⟨_, (aux_sym_1716 mt).ge (Submodule.subset_span ⟨σ.symm, rfl⟩), rfl⟩, rfl⟩)))))
    simpa [dotProduct, mul_comm, Ω] using r c fun σ => Int.cast_injective (α := ℂ) (by
      simpa [dotProduct, mul_comm] using (Submodule.mem_iInf _).1 h σ)
  obtain rfl : y' = y := aux_injective_lem_139 (aux_sym_122.aux_sym_4841 mt.1.1) (toLin'.injective (LinearMap.ext ((aux_sym_4504.H.aux_lem_3426 sp.2.2.1).ext fun b m v w =>
    ((hω b m).1 _ (Submodule.span_mono (Set.image_mono le) m') v w).trans ((congrArg (· • v) (congrFun z ⟨b, m⟩)).trans
      ((hω b m).1 _ aux_sym_2778 v w).symm))))
  exact m'
theorem aux_sym_7837 (sp : AuxNs163 D 𝔱 δ) {w : aux_sym_3583 D.n ℂ} {χ : aux_sym_3583 D.n ℂ →ₗ[ℂ] ℂ} (hw : w ≠ 0 ∧ ∀ z ∈ aux_sym_13 (D.aux_decl_364 x), Lie.aux_sym_1028 D.L ℂ z w = χ z • w) :
    ∃ b ∈ aux_sym_676 δ, ∀ z ∈ aux_sym_13 (D.aux_decl_364 x), χ z = ω b z := by
  have le : D.aux_decl_364 x ≤ 𝔱 := sInf_le mt.1.2
  have K := aux_sym_4504.H.aux_lem_3426 sp.2.2.1
  obtain ⟨b, aux_sym_9404, p⟩ := exists_ne_zero_of_sum_ne_zero ((sum_mulVec _ _ _).symm.trans_ne (by rw [K.aux_sym_62, one_mulVec]; exact hw.1))
  refine ⟨b, aux_sym_9404, fun z a => smul_left_injective ℂ p ?_⟩
  have a' := Submodule.span_mono (Set.image_mono le) a
  have c : ad D.L ℂ z * aux_sym_8633 ℂ δ = aux_sym_8633 ℂ δ * ad D.L ℂ z := toLin'.injective (LinearMap.ext <| K.ext fun c m v w => by
    simp only [toLin'_apply, ← mulVec_mulVec, w, mulVec_smul, (hω c m).1 z a' v w, smul_comm c])
  simp only [← mulVec_smul, ← hw.2 z a, Lie.aux_sym_1028]
  rw [mulVec_smul, ← (hω b aux_sym_9404).1 z a' _ (K.aux_sym_7358 b _), mulVec_mulVec, mulVec_mulVec]
  exact congrArg (· *ᵥ _) (aeval_eq_of_poly_matrix_lem_8 c _).symm
end

theorem aux_sym_5006 (aux_sym_6360 : auxDef_13449) (pl : auxDef_6416) (aux_sym_8421 : aux_sym_2902.aux_sym_3388) (aux_sym_1734 : auxDef_13856) (sep : auxDef_13919) (aux_sym_1524 : detNormAevalDef) (fin : auxDef_5734) (S : aux_sym_10109) (ord : auxDef_6686 S) : auxDef_1261 S :=
    fun D x k l _ P aux_sym_7472 aux_sym_10991 cm => by
  classical
  have aux_sym_1303 : D.aux_decl_364 x ≤ D.aux_sym_5619 (D.aux_decl_364 x) := fun a p => aux_iff_lem_1823.2 fun b q => cm.2.le (Submodule.subset_span ⟨b, q, a, p, rfl⟩)
  obtain ⟨𝔱, mt, le⟩ := aux_sym_10757 cm.1 (aux_lem_32166 cm.1).2.2 aux_sym_1303
  obtain ⟨k₁, _, ord⟩ := ord D aux_sym_10991
  obtain ⟨δ, sp, aux_sym_5331, -⟩ := sep D 𝔱 x mt
  obtain ⟨N, aux_sym_3759, ord⟩ := ord 𝔱 x δ mt sp
  obtain ⟨ω, wt, hω⟩ := tor mt sp
  obtain ⟨E₀, _, aux_sym_549, dp⟩ := deep aux_sym_6360 P aux_sym_8421 fin aux_sym_7472
  have := (aux_lem_31479 δ).to_subtype
  have := IntermediateField.finiteDimensional_adjoin (K := ℚ) (S := aux_sym_638 δ) fun b h => IsAlgebraic.isIntegral ⟨_, mem_rootSet.1 h⟩
  obtain ⟨E, _, aux_sym_7933, l1⟩ : ∃ E : Top.aux_sym_6424, FiniteDimensional ℚ E ∧ E₀ ≤ E ∧ k₁ ⊔ IntermediateField.adjoin ℚ (aux_sym_638 δ) ≤ E :=
    ⟨E₀ ⊔ _, inferInstance, le_sup_left, le_sup_right⟩
  rw [← aux_eq_lem_13660 aux_sym_6360 P (aux_sym_549.trans aux_sym_7933), AuxNs5891, aux_sym_5578, inf_eq_left.2 aux_sym_1303]
  have nm : ∀ ψ, AuxNs742 D 𝔱 ψ → ∀ b ∈ aux_sym_638 ψ, ‖b‖ = 1 := fun ψ h => (aux_sym_1524 D x mt.1.1 ψ h.1.1 h.2.1 (aux_lem_31391 (W := LinearMap.eqLocus
    (aux_sym_4062 ψ).mulVecLin LinearMap.id).2 (fun a m => (eq_of_matrix_lem_481 ψ a).trans (congrArg aux_sym_8218 (h.2.2 a m))) mt.1.2.2)).2.2.1
  have H : ∀ q (w : AuxNs5604 q) u, ¬ q ∣ 3 * N * l → One w E → (S.C D).AuxNs1714 w.σ x x u → ∃ Q : ℚ[X], AuxNs742 D 𝔱 (aeval δ Q) ∧
      (∀ s, ∃ q, l.Coprime q ∧ Eqv q (l ^ s) (aeval δ Q) (aux_sym_7836.aux_sym_3395 (u (l ^ s)))) ∧ ∀ (ι : Type) [Fintype ι] (b : ι → ℂ),
        (∀ i, b i ∈ aux_sym_638 δ) → ∀ m : ι → ℤ, ((∀ σ : aux_sym_5908, ∑ i, m i * wt (σ (b i)) = 0) → ∏ i, aeval (b i) Q ^ m i = 1) ∧
          ∀ t, 0 < t → (∏ i, aeval (b i) Q ^ m i) ^ t = 1 → ∀ σ : aux_sym_5908, ∑ i, m i * wt (σ (b i)) = 0 := fun q w u nd o m => by
    obtain ⟨ψ, i, e, s⟩ := ord q w u (fun z => nd ((z.mul_left 3).mul_right l)) (o.mono l1) m
    obtain ⟨Q, rfl⟩ := aux_sym_5331 ψ i
    have c := (w.hp.1.coprime_iff_not_dvd.2 fun z => nd (z.mul_left _)).symm
    refine ⟨Q, i, fun s => ⟨q, c, e _ (aux_sym_3262 s) (c.pow_left s)⟩, fun ι _ => rel (fun b m => ⟨l1 (le_sup_right (a := k₁)
      (IntermediateField.subset_adjoin _ _ m)), nm δ sp.1 b m⟩) o.aux_sym_35 (fun z => nd ((z.mul_right N).mul_right l))
      ((S.C D).wf _ _ _ _ m).2.2.1 (fun b m => ?_) e⟩
    obtain ⟨z, z0, h⟩ := aux_sym_4504.H.complex_ne_zero_lem_53 (aux_iff_lem_145.2 m)
    exact ⟨nm _ i _ (mem_rootSet.2 ⟨aux_sym_4504.H.aux_lem_8853 _, (smul_eq_zero.1 ((aux_sym_4504.H.aeval_eq_of_poly_lem_5 (aux_sym_4504.H.aeval_eq_of_poly_lem_5 h Q) _).symm.trans (by
      rw [minpoly.aeval, map_zero, zero_mulVec]))).resolve_right z0⟩), s z _ _ z0 (((hω b (aux_iff_lem_145.2 m)).1 _ (Submodule.smul_mem _ _
        (aux_sym_3800.2 mt.1.2.2)) z h).trans (congrArg (· • z) ((hω b (aux_iff_lem_145.2 m)).2 1))) (aux_sym_4504.H.aeval_eq_of_poly_lem_5 h Q)⟩
  obtain ⟨F, _, e, _, aux_sym_2291, n1⟩ : ∃ (F : Type) (_ : NormedField F) (e : ℂ →+* F), IsUltrametricDist F ∧ Continuous (e.comp P.j) ∧
      ‖(l : F)‖ < 1 := by
    obtain ⟨v, aux_sym_6589⟩ := (pl l).2 P (.refl ℂ)
    have := @aux_decl_384 l _ ℂ v.ν.toNormedField P.j aux_sym_6589 v.aux_sym_2268
    exact ⟨ℂ, v.ν.toNormedField, RingHom.id ℂ, this.1, this.2, aux_lem_102 v⟩
  have := charZero_of_injective_ringHom e.injective
  have key := aux_sym_110 mt hω aux_sym_6360 P e aux_sym_2291
  have h1 : aux_sym_284 (S.C D) E x P ≤ aux_sym_13 (D.aux_decl_364 x) := aux_lem_3523.2 fun σ g y f ⟨⟨u, m, t⟩, h⟩ => by
    have : ∀ s, ∃ Q : ℚ[X], AuxNs742 D 𝔱 (aeval δ Q) ∧ (∃ q, l.Coprime q ∧ Eqv q (l ^ s) (aeval δ Q) (aux_sym_7836.aux_sym_3395 (u (l ^ s)))) ∧
        ∀ c : aux_sym_676 δ → ℤ, (∀ σ : aux_sym_5908, ∑ b, c b * wt (σ b) = 0) → ∏ b, aeval b.1 Q ^ c b = 1 := fun s => by
      obtain ⟨E', _, hE⟩ := (fin D _ k x aux_sym_7472 _ (aux_sym_3262 (l := l) s)).2
      obtain ⟨q, w, nd, o, a⟩ := aux_sym_1734 E (E ⊔ E') σ (3 * N * l) inferInstance le_sup_left f (mul_pos (by omega) (aux_sym_3262 1 |>.trans_eq (pow_one l)))
      have f' : aux_sym_34 (E ⊔ E') (σ⁻¹ * w.σ) := fun b m => σ.symm_apply_eq.2 (a b m)
      obtain ⟨u₁, m₁⟩ := (aux_sym_8421 D _ k x aux_sym_7472).2.1 _ fun b m => f' b (le_sup_left (b := E') (aux_sym_7933 (aux_sym_549 m)))
      obtain ⟨Q, i, v, r⟩ := H q w (fun N => u N * u₁ N) nd o
        ((congrArg ((S.C D).AuxNs1714 · x x _) (mul_inv_cancel_left σ w.σ)).mp ((S.C D).mul _ _ _ _ _ _ _ m₁ m))
      exact ⟨Q, i, (v s).imp fun _ v => ⟨v.1, aux_lem_18997 dvd_rfl (aux_lem_6856.1 (by
        rw [map_mul, aux_lem_6856.2 (hE _ _ (fun b m => f' b (le_sup_right (a := E) m)) m₁), map_one, mul_one])) v.2⟩,
        fun c => (r _ _ (fun b : aux_sym_676 δ => aux_iff_lem_145.1 b.2) c).1⟩
    choose Q i v r using this
    obtain ⟨aux_sym_2778, p⟩ := key Q g y i h (t.aux_decl_23 v)
    choose τ p1 p2 using fun b : aux_sym_676 δ => p b b.2
    refine aux_decl_558 mt hω sp aux_sym_2778 fun c h => e.injective ?_
    have a := sum_prod_lem_5 n1 p2 c
    have t0 : ∀ b, τ b ≠ 0 := fun b z => one_ne_zero (tendsto_nhds_unique ((p2 b).aux_sym_62 n1) (by
      simp only [z, zero_pow (aux_sym_3262 _).ne']; exact tendsto_const_nhds))
    rw [tendsto_nhds_unique (tendsto_finset_prod univ fun b _ => (p1 b).zpow₀ (c b) (.inl (t0 b))) (tendsto_const_nhds.congr fun s => by
      simpa only [map_prod, map_zpow₀, map_one] using congrArg e (r s c h).symm)] at a
    simpa using tendsto_nhds_unique a aux_lem_5837
  refine ⟨h1, fun s m w χ hw h => ?_⟩
  choose b aux_sym_9404 hb using fun i => aux_sym_7837 mt hω sp (hw i)
  obtain ⟨q, v, nd, o, -⟩ := aux_sym_1734 E E 1 (3 * N * l) ‹_› le_rfl (fun _ _ => rfl) (mul_pos (by omega) (aux_sym_3262 1 |>.trans_eq (pow_one l)))
  obtain ⟨g, y, ⟨u, mu, t⟩, lo⟩ := dp _ (o.mono aux_sym_7933).aux_sym_35
  obtain ⟨Q, i, ev, r⟩ := H q v u nd o mu
  have aux_sym_3129 := aux_lem_3523.1 (le_refl (aux_sym_284 (S.C D) E x P)) _ g y o.aux_sym_35 ⟨⟨u, mu, t⟩, lo⟩
  choose τ p1 p2 using fun i' => (key (fun _ => Q) g y (fun _ => i) lo (t.aux_decl_23 ev)).2 _ (aux_sym_9404 i')
  have a := sum_prod_lem_5 n1 p2 m
  rw [show ∑ i, m i * e (ω (b i) (P.j ∘ y)) = 0 by
    simpa [fun i => hb i _ (h1 aux_sym_3129)] using congrArg e (h _ ⟨h1 aux_sym_3129, Submodule.mem_sup_left aux_sym_3129⟩)] at a
  obtain ⟨c, c0, a⟩ := a.fin n1
  have := (r _ b (fun i => aux_iff_lem_145.1 (aux_sym_9404 i)) m).2 c c0 (e.injective (by
    simpa only [map_pow, map_prod, map_zpow₀, map_one, fun i => tendsto_nhds_unique tendsto_const_nhds (p1 i)] using a))
  intro z aux_sym_7331
  simp only [fun i => hb i z aux_sym_7331]
  simpa using ((aux_sym_1716 mt).le.trans (Submodule.span_le.2 (Set.forall_mem_range.2 fun σ => by
    simpa [← fun i => (hω _ (aux_sym_9404 i)).2 σ.symm] using congrArg (Int.cast : ℤ → ℂ) (this σ.symm))) :
      _ ≤ LinearMap.ker (∑ i, (m i : ℂ) • ω (b i))) aux_sym_7331

end aux_sym_6671.aux_sym_3199.A
