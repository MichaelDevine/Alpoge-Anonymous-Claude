import Proofs.MvPolynomial.MvpolyMatrixSubmoduleEq44
import Proofs.MvPolynomial.MvpolyMatrixSubgroupSubset

set_option autoImplicit false
noncomputable section
namespace aux_sym_2832.aux_sym_220
open Matrix Complex aux_sym_9078 MvPolynomial AuxNs893.aux_sym_220
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem eq_of_scheme_subgroup_lem (aux_sym_1305 : AuxNs6594) (m1 : auxDef_11792) (aux_sym_1112 : auxDef_12460) (aux_sym_9946 : auxDef_13014) (aux_sym_3185 : auxDef_11251) (aux_sym_8362 : finrankComplexIInfDef) (aux_sym_4723 : auxDef_8349) (pu : auxDef_1957) (tr : auxDef_13267)
    (aux_sym_8407 : aux_sym_10729) (hb : aux_sym_7922) (aux_sym_1403 : aux_sym_2832.auxDef_229) (aux_sym_10135 : auxDef_9635) (aux_sym_10622 : complexDef_390) {g r M N : ℕ} {c : ℝ} {𝒯 : Finset (Finset (aux_sym_6119 g M))}
    (G : aux_sym_8606 g M c 𝒯) (aux_sym_3759 : 0 < N) (aux_sym_3308 : N ∣ M) (D : AuxNs462 g r M ⊥)
    (sp : F.Spec (aux_sym_10858 g r) D.θ D.aux_sym_1043 D.aux_sym_251 D.AuxStruct232 (ex (1 / (2 * M ^ 2)))) {Γ : Subgroup (aux_sym_5458 (g + r))}
    (h1 : ∀ γ ∈ Γ, AuxNs3229 γ) (hN : ∀ γ : aux_sym_5458 (g + r), AuxNs3229 γ → (∀ i j, (N : ℤ) ∣ (γ.1 - 1) i j) → γ ∈ Γ) :
    F.aux_sym_223 (aux_sym_10858 g r) D.aux_sym_4243 = F.aux_sym_223 (aux_sym_10858 g r) (F.aux_sym_4243 (co M)) ∧ complexDef_509 (aux_sym_10858 g r) (aux_sym_10858 g r) (co M) (aux_sym_43 (N : ℚ)⁻¹)
      D.aux_sym_1043 (aux_decl_776 Γ) (subgroupDef_45 Γ) (subgroupDef_14 Γ) {Y | ∃ 𝔥 T, aux_sym_7570 𝔥 T ∧ Y = aux_sym_179 𝔥 T} := by
  have H : AuxNs165 := ⟨aux_sym_1305.fld_1768, aux_sym_1305.fld_1605, m1, aux_sym_1112, aux_sym_9946, aux_sym_3185⟩
  have hΓ : subgroupDef_7 Γ := ⟨h1, N, aux_sym_3759, hN⟩
  have hM : 0 < M := G.aux_sym_5190.1
  have s0 := D.symm
  have aux_sym_9404 := hb g r M c 𝒯 G
  obtain ⟨⟨h_step_53088, md'⟩, -⟩ := aux_sym_1403 g r M c 𝒯 G
  have n : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.2 aux_sym_3759.ne'
  have aux_sym_7635 := aux_sym_10883 (g := g) (r := r) (inv_mul_cancel₀ n)
  have aux_sym_4725 := aux_sym_10883 (g := g) (r := r) (mul_inv_cancel₀ n)
  have aux_sym_10448 := fun t T (h : T ∈ aux_sym_10858 g r) => (H.complex_eq_lem_593 t h).1
  have u0 : ∀ 𝔥 : Lie (g + r), aux_decl_215 g ⊥ ≤ 𝔥 := fun 𝔥 => LieSubalgebra.lieSpan_le.2 (by
    rintro _ ⟨S, h, rfl⟩
    rw [(Submodule.mem_bot ℚ).1 h]; simp)
  have aux_sym_4538 : F.aux_sym_223 (aux_sym_10858 g r) D.aux_sym_4243 = F.aux_sym_223 (aux_sym_10858 g r) (F.aux_sym_4243 (co M)) := (funext fun W => propext (by
    have := ((aux_sym_10135 g r M c 𝒯 G ⊥ D).2.1 ⊤).2.1 W
    rw [Subfield.coe_top] at this
    refine this.trans (and_iff_left_of_imp fun cl T t => ?_)
    rw [(((aux_sym_8362 g r).2.2 T (aux_sym_840 cl t)).2.2.2.2.2 ⊥ s0).2.2.2]
    rintro _ ⟨S, h, rfl⟩
    obtain rfl : S = 0 := by simpa [aux_sym_9204] using h
    simpa [aux_sym_161] using t))
  obtain ⟨-, e2, -⟩ := eq_of_complex_lem_789 aux_sym_4538 D.aux_sym_1043
  have aux_sym_4565 : ∀ δ ∈ aux_sym_5353 g r M, ∃ γ ∈ Γ, ∀ T ∈ aux_sym_10858 g r, aux_sym_43 (N : ℚ)⁻¹ (aux_sym_47 γ.1 T) = aux_sym_47 δ.1 (aux_sym_43 (N : ℚ)⁻¹ T) := by
    have k : ∀ δ : aux_sym_5458 (g + r), AuxNs3229 δ → AuxNs1940 (2 * M) (aux_sym_8626 δ.1) 1 →
        ∃ γ ∈ Γ, ∀ T ∈ aux_sym_10858 g r, aux_sym_43 (N : ℚ)⁻¹ (aux_sym_47 γ.1 T) = aux_sym_47 δ.1 (aux_sym_43 (N : ℚ)⁻¹ T) := fun δ p h => by
      obtain ⟨γ₀, b, κ, d⟩ := H.aux_decl_456 p
      obtain ⟨γ, e, k⟩ := H.lift N d
      exact ⟨γ, hN γ e.aux_sym_5410 (k (aux_sym_918.aux_sym_7137 (aux_sym_3308.mul_left 2) (H.aux_eq_lem_10275 d ▸ h))), fun T t => H.aux_sym_307 aux_sym_3759 d e t⟩
    intro δ hδ
    rcases (aux_sym_9404.aux_sym_6874 δ hδ).1 with h | ⟨rfl, h⟩
    · exact k δ ((aux_sym_9404.mem δ).1 hδ).1 h
    · let m : aux_sym_5458 (g + 0) := ⟨-1, SymplecticGroup.neg_mem (Submonoid.one_mem _)⟩
      obtain ⟨γ, x, y⟩ := k (m * δ) (fun j => j.elim0) fun i j => by
        have e : (aux_sym_8626 (m * δ).1 - 1) i j = -(aux_sym_8626 δ.1 - -1) i j := by
          simp [m, aux_sym_8626]; ring
        rw [e]; exact (h i j).neg_right
      refine ⟨γ, x, fun T t => ?_⟩
      rw [y T t, H.aux_lem_31527 (fun j => j.elim0) (fun j => j.elim0) (aux_sym_10448 _ T t), aux_sym_4863 m.1,
        show aux_sym_345 m.1 = -1 by rw [← aux_sym_918.aux_eq_lem_9282, ← aux_sym_918.aux_eq_lem_5993]]
      exact ((H.aux_sym_1247 _).2.2.1 _).2
  have aux_sym_4494 : ∃ S : Set (aux_sym_5458 (g + r)), S.Finite ∧ ∀ γ ∈ Γ, ∃ γ' ∈ S, γ' ∈ Γ ∧
      γ'⁻¹ * γ ∈ aux_sym_35 H fun T => co M (aux_sym_43 (N : ℚ)⁻¹ T) := by
    obtain ⟨S, aux_sym_5059, aux_sym_5381⟩ := aux_lem_184 (g := g) (r := r) (N * N) (Nat.mul_pos aux_sym_3759 aux_sym_3759) AuxNs3229
    obtain ⟨S', rp'⟩ := aux_sym_9404.fin
    have : ∀ δ : aux_sym_5458 (g + r), ∃ γ : aux_sym_5458 (g + r), AuxNs3229 δ → AuxNs3229 γ ∧
        ∀ T ∈ aux_sym_10858 g r, aux_sym_43 (N : ℚ)⁻¹ (aux_sym_47 γ.1 T) = aux_sym_47 δ.1 (aux_sym_43 (N : ℚ)⁻¹ T) := fun δ => by
      by_cases p : AuxNs3229 δ
      · obtain ⟨γ₀, b, κ, d⟩ := H.aux_decl_456 p
        obtain ⟨γ, e, -⟩ := H.lift N d
        exact ⟨γ, fun _ => ⟨e.aux_sym_5410, fun T t => H.aux_sym_307 aux_sym_3759 d e t⟩⟩
      · exact ⟨1, fun q => absurd q p⟩
    choose u hu using this
    refine mem_of_subgroup_lem_27 (aux_sym_5059.image2 (fun a b => a * u b) S'.finite_toSet) fun γ m => ?_
    obtain ⟨γ', a, b, d, -⟩ := aux_sym_5381 γ (hΓ.1 γ m)
    have aux_sym_9551 := AuxNs3229.mul (AuxNs3229.aux_decl_130 b) (hΓ.1 γ m)
    obtain ⟨δ, p, k⟩ := H.drop aux_sym_3759 aux_sym_9551 d
    obtain ⟨δ', x, y, w⟩ := (rp' δ p).2
    refine ⟨_, Set.mem_image2_of_mem a x, ?_⟩
    rw [_root_.mul_inv_rev, mul_assoc]
    refine ⟨AuxNs3229.mul (AuxNs3229.aux_decl_130 (hu δ' y).1) aux_sym_9551, fun T t => ?_⟩
    have t1 := H.aux_sym_7798 (AuxNs3229.aux_decl_130 (hu δ' y).1) (H.aux_sym_7798 aux_sym_9551 t)
    have := (hu δ' y).2 _ t1
    rw [(H.aux_lem_28887 (hu δ' y).1 (H.aux_sym_7798 aux_sym_9551 t)).1, k T t] at this
    have q := ((aux_sym_9404.mem _).1 w).2 _ (aux_sym_10448 (N : ℚ)⁻¹ T t)
    rwa [H.aux_lem_31527 p (AuxNs3229.aux_decl_130 y) (aux_sym_10448 _ T t), this, (H.aux_lem_28887 y (aux_sym_10448 _ _ t1)).2, ← H.aux_lem_31527 aux_sym_9551 (AuxNs3229.aux_decl_130 (hu δ' y).1) t] at q
  obtain ⟨e, e0, aux_sym_6602⟩ := wt H aux_sym_1305.fld_245 G.aux_sym_5190 (θ := fun T => co M (aux_sym_43 (N : ℚ)⁻¹ T)) fun T t x => by
    rw [aux_eq_lem_8891 aux_sym_8407 (aux_sym_10448 _ T t), (H.complex_eq_lem_593 _ t).2.1]
  have s1 : ∀ S', D.aux_sym_1043 S' ↔ ∃ Y ∈ {Y | ∃ 𝔥 T, aux_sym_7570 𝔥 T ∧ Y = aux_sym_179 𝔥 T}, S' = up (aux_sym_10858 g r) (co M) (aux_sym_43 (N : ℚ)⁻¹) Y := by
    intro S'
    constructor
    · rintro ⟨𝔥, T, a, -, rfl⟩
      obtain ⟨h_step_36266, x, y⟩ := aux_eq_lem_15521 H aux_sym_8362 pu N a
      refine ⟨_, ⟨h_step_36266, _, x, rfl⟩, ?_⟩
      rw [aux_eq_lem_2055 H aux_sym_9404 fun T t => aux_sym_10448 _ T t.1, ← y, Set.image_image]
      simp only [aux_sym_7635, Set.image_id']
    · rintro ⟨_, ⟨𝔥, T, a, rfl⟩, rfl⟩
      obtain ⟨h_step_36266, x, y⟩ := aux_eq_lem_15521 H aux_sym_8362 pu (N : ℚ)⁻¹ a
      exact ⟨h_step_36266, _, x, u0 _, by rw [aux_eq_lem_2055 H aux_sym_9404 fun T t => aux_sym_10448 _ T t.1, y]⟩
  obtain ⟨τ, hτ⟩ := (aux_sym_1305.fld_267 g).2.2.2
  obtain ⟨𝔭, -, hp⟩ := (aux_sym_8362 g r).2.1
  obtain ⟨p1, p2, aux_sym_838⟩ := hp _ (H.aux_sym_208 hτ 0 isSymm_zero)
  refine ⟨aux_sym_4538, aux_sym_2314 aux_sym_1305.fld_1254 aux_sym_1305.fld_560 tr (a := fun γ : aux_sym_5458 (g + r) => aux_sym_47 γ.1) (Γ := Γ) (σ := aux_sym_43 (N : ℚ)⁻¹) (R := subgroupDef_14 Γ)
    (aux_sym_1305.fld_1818 _ _ _ _ _ md').1 (e2 (aux_sym_1305.fld_2746 _ _ _ _ _ _ _ _ _ D.model sp).1) md'.ne
    (aux_sym_10448 _) ((s1 _).2 ⟨_, ⟨𝔭, _, p1, p2.symm⟩, rfl⟩)
    (fun T t => ⟨aux_sym_918.aux_sym_324 H.aux_sym_1247 T, fun γ a => ⟨H.aux_sym_7798 (hΓ.1 γ a) t, fun δ b => H.aux_lem_31527 (hΓ.1 γ a) (hΓ.1 δ b) t⟩⟩)
    (fun _ _ _ => Iff.rfl) (fun γ a W h => aux_mem_lem_308 H aux_sym_8407 aux_sym_9404 hM aux_sym_3308 (hΓ.1 γ a) h)
    (aux_sym_4494.imp fun S h => ⟨h.1, fun γ a => (h.2 γ a).imp fun _ b => ⟨b.1, b.2.1, b.2.2.2⟩⟩) (fun p a q b h => ?_) ?_ ?_
    {Y | ∃ 𝔥 T, aux_sym_7570 𝔥 T ∧ Y = aux_sym_179 𝔥 T} ?_ (fun S => ⟨?_, ?_⟩) fun S' _ => s1 S'⟩
  · obtain ⟨δ, x, y⟩ := aux_sym_9404.sep _ (aux_sym_10448 _ p a) _ (aux_sym_10448 _ q b) h
    obtain ⟨γ, u, w⟩ := aux_sym_4565 δ x
    exact ⟨γ, u, by rw [← aux_sym_4725 q, y, ← w p a, aux_sym_4725]⟩
  · rintro _ ⟨k, s, f, hf, rfl⟩
    have aux_sym_1850 : AuxNs262 Γ k (∑ μ ∈ s, f μ) := fun γ a T t => by
      simp only [Finset.sum_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun μ m => (hf μ m).inv γ a T t
    refine ⟨?_, fun γ a T t h => by rw [aux_sym_1850 γ a T t, h, mul_zero]⟩
    have w := aux_mem_lem_1417 aux_lem_17794 (d := 0) (mem_of_linear_map_complex_lem_2 (Q := Set.univ) (LinearMap.funLeft ℂ ℂ (aux_sym_43 N))
      (fun μ _ f h => (h.aux_sym_43 H N).aux_sym_179 trivial)
      (Submodule.sum_mem _ fun μ m => (of_subgroup_lem_28 H G hΓ (hf μ m)).aux_sym_179 trivial)) e
    generalize ∑ μ ∈ s, f μ = F at aux_sym_1850 w
    have := aux_decl_44 (σ := aux_sym_43 (N : ℚ)⁻¹) (aux_sym_10448 _) (eq_zero_of_complex_lem_152 aux_sym_8407 aux_sym_10622 G aux_sym_9404 w fun T t T' t' s hs => by
      obtain ⟨δ, x, rfl⟩ := aux_sym_9404.sep T t T' t' ⟨s, fun z => md'.ne T' t' (by rw [hs, z, zero_smul]), hs⟩
      obtain ⟨γ, u, y⟩ := aux_sym_4565 δ x
      have aux_sym_2778 := y _ (aux_sym_10448 N T t)
      rw [aux_sym_7635] at aux_sym_2778
      have := aux_sym_6602 γ (hΓ.1 γ u) (fun T t => by rw [y T t]; exact ((aux_sym_9404.mem δ).1 x).2 _ (aux_sym_10448 _ T t)) _ (aux_sym_10448 N T t) s
        (by rw [aux_sym_2778, aux_sym_7635, hs])
      change F _ ^ e = _ * F _ ^ e
      rw [← aux_sym_2778, aux_sym_4725, aux_sym_1850 γ u _ (aux_sym_10448 N T t), mul_pow, ← pow_mul, mul_comm k, pow_mul, ← this, ← pow_mul]
      congr 2; ring)
    convert this using 1
    refine Set.ext fun T => and_congr_right fun t => ?_
    simp [aux_sym_10448 _ T t, aux_sym_4725, e0.ne']
  · rintro _ ⟨k, P, hP, -, rfl⟩
    have w := aux_mem_lem_1417 aux_lem_24860 (d := 0) (eval_mem_of_mvpoly_complex_lem aux_lem_24860 (d := 0) (x := fun T => co M (aux_sym_43 (N : ℚ)⁻¹ T))
      (fun x => ((aux_lem_5727 H aux_sym_8407 G aux_sym_9404 x).aux_sym_43 H _).aux_sym_179 (aux_lem_21953 _ _)) hP) (2 * e)
    rw [mul_one, mul_assoc] at w
    obtain ⟨j, F, a, b, d⟩ := aux_lem_1349 H G.aux_sym_5190 hΓ.1 aux_sym_4494 aux_lem_24860 (d := 0) w fun γ m T t => by
      obtain ⟨s, -, hs⟩ : aux_sym_5591 (co M (aux_sym_43 (N : ℚ)⁻¹ T)) (co M (aux_sym_43 (N : ℚ)⁻¹ (aux_sym_47 γ.1 T))) := m.2 T t
      have := aux_sym_918.of_mvpoly_lem_378 hP (RingHom.id ℂ) s (co M (aux_sym_43 (N : ℚ)⁻¹ T))
      change eval _ P ^ _ = _ * eval _ P ^ _
      rw [pow_mul _ e, ← aux_sym_6602 γ m.1 m.2 T t s hs, hs, ← pow_mul, mul_comm _ k, pow_mul s, ← mul_pow]
      exact congrArg (· ^ _) this
    obtain ⟨s, u, x, rfl⟩ := split H hΓ.1 a (fun μ h => h.1) b
    exact ⟨_, ⟨_, s, u, fun μ m => (x μ m).2.1.aux_sym_198 H aux_sym_1305.fld_1586 G.aux_sym_5190 (x μ m).1 (x μ m).2.2, rfl⟩,
      fun T t => (d T t).trans (by simp [e0.ne'])⟩
  · rintro _ ⟨𝔥, T, a, rfl⟩
    exact ⟨fun _ h => h.1, fun γ m => let ⟨h_step_36266, x, y⟩ := aux_lem_4935 H aux_sym_1305.fld_2676 aux_sym_4723 (hΓ.1 γ m) a; ⟨h_step_36266, _, x, y⟩⟩
  · rintro ⟨𝔥, ⟨T, t⟩, rfl⟩
    obtain ⟨-, -, x, -, y, -⟩ := (aux_sym_8362 g r).2.2 T t.1
    obtain ⟨h_step_36266, a, b⟩ := y 𝔥 t
    exact ⟨_, ⟨h_step_36266, T, a, rfl⟩, by rw [(x h_step_36266 a).2, b]⟩
  · rintro ⟨_, ⟨𝔥, T, a, rfl⟩, rfl⟩
    have := (((aux_sym_8362 g r).2.2 T a.1).2.2.1 𝔥 a).2
    exact ⟨𝔥, ⟨T, this ▸ ⟨a.1, by rw [sub_self]; exact zero_mem _⟩⟩, by rw [this]⟩

end aux_sym_2832.aux_sym_220
