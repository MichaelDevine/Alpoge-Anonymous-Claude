import Proofs.MvPolynomial.MvpolyMatrixSubgroup8

set_option autoImplicit false
noncomputable section
namespace aux_sym_2832.aux_sym_220
open Matrix Complex aux_sym_9078 MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
variable {M : ℕ} {c : ℝ} {𝒯 : Finset (Finset (aux_sym_6119 g M))}

theorem eq_of_complex_lem_789 {A : Type} {X : Set A} {𝓕 𝓕' : Set (A → ℂ)} (h : F.aux_sym_223 X 𝓕 = F.aux_sym_223 X 𝓕') (aux_sym_1043 : Set A → Prop) :
    F.dim X 𝓕 = F.dim X 𝓕' ∧ (F.auxDef_10868 X 𝓕 aux_sym_1043 → F.auxDef_10868 X 𝓕' aux_sym_1043) ∧ (F.auxDef_7149 X 𝓕 aux_sym_1043 → F.auxDef_7149 X 𝓕' aux_sym_1043) := by
  have a : F.auxDef_14139 X 𝓕 = F.auxDef_14139 X 𝓕' := by unfold F.auxDef_14139; rw [h]
  have b : F.dim X 𝓕 = F.dim X 𝓕' := by unfold F.dim F.aux_decl_20; rw [a]
  refine ⟨b, ?_, ?_⟩
  · unfold F.auxDef_10868; rw [a]; exact id
  · unfold F.auxDef_7149 F.auxDef_1201 F.aux_sym_3781; rw [a, b]; exact id

theorem aux_mem_lem_2756 (H : AuxNs165) (aux_sym_9404 : DetComplexDerivStruct g r M 𝒯) {γ : aux_sym_5458 (g + r)} (p : AuxNs3229 γ) {W} (h : F.aux_sym_223 (aux_sym_10858 g r) (F.aux_sym_4243 (co M)) W) :
    F.aux_sym_223 (aux_sym_10858 g r) (F.aux_sym_4243 (co M)) {T ∈ aux_sym_10858 g r | aux_sym_47 γ.1 T ∈ W} := by
  obtain ⟨e, e0, aux_sym_1403⟩ := aux_sym_9404.mono
  obtain ⟨π, ζ, -, -, k⟩ := aux_sym_1403 γ p
  refine mem_of_complex_lem_154 (fun T t => H.aux_sym_7798 p t) (fun x => ζ (x.1, (π x.1).symm x.2)) (fun x => (x.1, (π x.1).symm x.2))
    (fun T t => ?_) h
  obtain ⟨s, s1, s2⟩ := k T t
  refine ⟨s, fun z => pow_ne_zero e (H.aux_sym_8781 p t) (by rw [← s1, z, zero_pow (by omega)]), funext fun x => ?_⟩
  simpa [mul_assoc] using s2 (x.1, (π x.1).symm x.2)

theorem aux_mem_lem_308 (H : AuxNs165) (aux_sym_8407 : aux_sym_10729) (aux_sym_9404 : DetComplexDerivStruct g r M 𝒯) (hM : 0 < M) {N : ℕ} (aux_sym_3308 : N ∣ M) {γ : aux_sym_5458 (g + r)} (p : AuxNs3229 γ)
    {W} (h : F.aux_sym_223 (aux_sym_10858 g r) (F.aux_sym_4243 (co M)) W) :
    F.aux_sym_223 (aux_sym_10858 g r) (F.aux_sym_4243 fun T => co M (aux_sym_43 (N : ℚ)⁻¹ T)) {T ∈ aux_sym_10858 g r | aux_sym_43 (N : ℚ)⁻¹ (aux_sym_47 γ.1 T) ∈ W} := by
  obtain ⟨γ₀, b, κ, d⟩ := H.aux_decl_456 p
  obtain ⟨δ, e⟩ := H.aux_sym_8502 γ₀ (0 : aux_sym_8656 g r ℤ) (c := 0) isSymm_zero fun i j => ⟨0, by simp [aux_sym_6010]⟩
  obtain ⟨L, rfl⟩ := aux_sym_3308
  have n0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.pos_of_mul_pos_right hM).ne'
  have aux_sym_7933 : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.pos_of_mul_pos_left hM).ne'
  have aux_sym_1850 : ∀ (o : aux_sym_6554 r) j, ∃ n : ℤ, aux_sym_317 o j = n := fun o j => by
    rcases o with _ | o
    · exact ⟨0, rfl⟩
    · simp only [aux_sym_317, Option.elim]; split_ifs
      exacts [⟨1, rfl⟩, ⟨0, rfl⟩]
  choose m hm using aux_sym_1850
  have aux_sym_8790 : ∀ o, (aux_sym_4062 ((N : ℚ)⁻¹ • aux_sym_6010 b) *ᵥ fun j => (aux_sym_317 o j : ℝ)) =
      fun i => ((L * (b *ᵥ m o) i : ℤ) : ℝ) / (N * L : ℕ) := fun o => by
    funext i
    simp only [Matrix.mulVec, dotProduct, hm, aux_sym_4062, aux_sym_6010, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul]
    push_cast
    rw [Finset.mul_sum, Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ => by field_simp
  choose π ζ hπ using fun x : aux_sym_3063 g r (N * L) => aux_lem_10001 hM (fun i => L * (b *ᵥ m x.1) i) x.2
  have aux_sym_4960 := fun v => aux_lem_20493 (H.aux_lem_8711 1 ((N : ℚ)⁻¹ • aux_sym_6010 b) (d.aux_sym_4960.smul ((N : ℚ)⁻¹ * (N : ℚ)⁻¹)) v)
  have t1 : toR (1 : AuxNs196 g ℚ) = 1 := by simp [toR]
  have c1 := mem_of_complex_lem_154 (a := fun T => aux_sym_283 (aux_sym_358 T) (aux_sym_4028 T + aux_sym_4062 ((N : ℚ)⁻¹ • aux_sym_6010 b))
    (aux_sym_9323 T + aux_sym_267 (aux_sym_76 1 ((N : ℚ)⁻¹ • aux_sym_6010 b) (((N : ℚ)⁻¹ * (N : ℚ)⁻¹) • κ) (aux_sym_4028 T))))
    (fun T t => H.aux_sym_208 t.2 _ (((H.aux_sym_9946 g r).1 T t).2.1.add (aux_sym_4960 _)))
    (fun x => ζ x * aux_sym_6144 (aux_sym_255 x.1) (aux_sym_267 (aux_sym_4062 (((N : ℚ)⁻¹ * (N : ℚ)⁻¹) • κ)))) (fun x => (x.1, π x)) (fun T t => by
      obtain ⟨τ, hτ, v, s, hs, rfl⟩ := H.rep t
      rw [H.aux_eq_lem_6941 hτ v hs, H.aux_eq_lem_12786 hτ v hs, H.aux_eq_lem_5798 hτ v hs]
      have u := hs.add (aux_sym_4960 v)
      refine ⟨1, one_ne_zero, funext fun x => ?_⟩
      rw [one_smul, aux_sym_2649 aux_sym_8407 (H.aux_sym_208 hτ _ u), aux_sym_2649 aux_sym_8407 t, H.aux_eq_lem_6941 hτ v hs, H.aux_eq_lem_12786 hτ v hs, H.aux_eq_lem_5798 hτ v hs,
        H.aux_eq_lem_6941 hτ _ u, H.aux_eq_lem_12786 hτ _ u, H.aux_eq_lem_5798 hτ _ u, aux_sym_76, t1, Matrix.one_mul, aux_sym_267, Matrix.map_add _ ofReal_add,
        aux_eq_lem_6301, aux_eq_lem_6301, ← aux_sym_267, ← aux_sym_267, complex_lem_283, Matrix.add_mulVec, aux_sym_8790]
      linear_combination (aux_sym_6144 (aux_sym_255 x.1) s * aux_sym_6144 (aux_sym_255 x.1) (aux_sym_267 (aux_sym_4062 (((N : ℚ)⁻¹ * (N : ℚ)⁻¹) • κ)))) * hπ x τ _) h
  convert aux_decl_44 (σ := aux_sym_43 (N : ℚ)⁻¹) (fun T t => (H.complex_eq_lem_593 _ t).1) (aux_mem_lem_2756 H aux_sym_9404 e.aux_sym_5410 c1) using 1
  refine Set.ext fun T => and_congr_right fun t => ?_
  have a1 := (H.complex_eq_lem_593 (N : ℚ)⁻¹ t).1
  simp only [Set.mem_ofPred_eq, a1, H.aux_sym_7798 e.aux_sym_5410 a1, true_and]
  obtain ⟨τ, hτ, v, s, hs, rfl⟩ := H.rep t
  have z : ∀ v : aux_sym_8656 g r ℝ, aux_sym_267 (aux_sym_76 (aux_sym_345 γ₀.1) (aux_sym_6010 0) 0 v) = 0 ∧ aux_sym_4062 (aux_sym_6010 (0 : aux_sym_8656 g r ℤ)) = 0 := fun v => by
    simp [aux_sym_76, aux_sym_6869, aux_sym_4062, aux_sym_6010, aux_sym_267]
  have a2 := aux_sym_918.aux_sym_9938 H.aux_sym_1247 γ₀ hτ
  rw [H.complex_eq_lem_729 _ d hτ v hs, complex_eq_lem_144, H.aux_lem_22877 hτ _ (hs.smul _) e, (z _).1, (z v).2, add_zero, add_zero,
    H.aux_eq_lem_6941 a2 _ (hs.smul _), H.aux_eq_lem_12786 a2 _ (hs.smul _), H.aux_eq_lem_5798 a2 _ (hs.smul _), aux_sym_76, aux_sym_76, t1, Matrix.one_mul]

theorem aux_eq_lem_2055 (H : AuxNs165) (aux_sym_9404 : DetComplexDerivStruct g r M 𝒯) {σ : aux_sym_3628 (g + r) → aux_sym_3628 (g + r)} {D} (m : ∀ T ∈ D, σ T ∈ aux_sym_10858 g r) :
    up (aux_sym_10858 g r) (co M) σ D = aux_sym_1032 (aux_sym_5353 g r M) (σ '' D) := by
  ext T; constructor
  · rintro ⟨t, p, hp, e⟩
    obtain ⟨γ, a, b⟩ := aux_sym_9404.sep _ (m p hp) T t e
    exact ⟨γ, a, _, ⟨p, hp, rfl⟩, b⟩
  · rintro ⟨γ, a, _, ⟨p, hp, rfl⟩, rfl⟩
    exact ⟨H.aux_sym_7798 ((aux_sym_9404.mem γ).1 a).1 (m p hp), p, hp, ((aux_sym_9404.mem γ).1 a).2 _ (m p hp)⟩
theorem aux_eq_lem_15521 (H : AuxNs165) (aux_sym_8362 : finrankComplexIInfDef) (pu : auxDef_1957) (t : ℚ) {𝔥 : Lie (g + r)} {T} (a : aux_sym_7570 𝔥 T) :
    ∃ h_step_36266, aux_sym_7570 h_step_36266 (aux_sym_43 t T) ∧ aux_sym_43 t '' aux_sym_179 𝔥 T = aux_sym_179 h_step_36266 (aux_sym_43 t T) := by
  obtain ⟨x, y, -, -, z⟩ := (pu g r r (t • 1)).1 T a.1
  obtain ⟨-, le, ad, -⟩ := (aux_sym_8362 g r).2.2 T a.1
  obtain ⟨n, e, -⟩ := z 𝔥 (ad 𝔥 a).1
  rw [(H.complex_eq_lem_593 t a.1).2.2.2.1, Set.image_congr fun T' (h : T' ∈ aux_sym_179 𝔥 T) => (H.complex_eq_lem_593 t h.1).2.2.2.1]
  refine ⟨_, ⟨x, n.2.1, Submodule.span_mono (Set.image_mono ?_) ((aux_sym_8362 g r).2.2 _ x).1.2.2⟩, e⟩
  rw [y]
  exact LieSubalgebra.lieSpan_mono fun A ⟨c, a', v, S, h, k⟩ => ⟨c, a', v, S, le 𝔥 a.2.2 h, k⟩
theorem aux_lem_4935 (H : AuxNs165) (aux_sym_6849 : aux_sym_11004) (aux_sym_4723 : auxDef_8349) {γ : aux_sym_5458 (g + r)} (p : AuxNs3229 γ) {𝔥 : Lie (g + r)} {T} (a : aux_sym_7570 𝔥 T) :
    ∃ h_step_36266, aux_sym_7570 h_step_36266 (aux_sym_47 γ.1 T) ∧ aux_sym_47 γ.1 '' aux_sym_179 𝔥 T = aux_sym_179 h_step_36266 (aux_sym_47 γ.1 T) := by
  obtain ⟨h_step_36266, j⟩ := (aux_sym_6849 _ _ (H.aux_lem_28118 γ)).1 𝔥
  obtain ⟨-, x, y, -⟩ := ((aux_sym_4723 g r _ ((H.aux_sym_1112 g r).2.2.1 γ p).1).2.2.2 𝔥 h_step_36266 j).2.2 T a.1
  rw [show aux_sym_47 γ.1 = complexDef_601 (aux_sym_345 γ.1) from funext (aux_sym_4863 _)]
  exact ⟨h_step_36266, x a, y⟩

theorem aux_sym_7770 (aux_sym_1305 : AuxNs6594) (m1 : auxDef_11792) (aux_sym_1112 : auxDef_12460) (aux_sym_9946 : auxDef_13014) (aux_sym_3185 : auxDef_11251) (aux_sym_8362 : finrankComplexIInfDef) (aux_sym_4723 : auxDef_8349) (pu : auxDef_1957) (tr : auxDef_13267)
    (aux_sym_8407 : aux_sym_10729) (go : auxDef_1748) (hb : aux_sym_7922) (aux_sym_1403 : aux_sym_2832.auxDef_229) (mu' : auxDef_8166) (aux_sym_10135 : auxDef_9635) (al : schemeFinrankDef) (aux_sym_10622 : complexDef_390) : auxDef_7059 := by
  intro z g r Γ hΓ
  have H : AuxNs165 := ⟨aux_sym_1305.fld_1768, aux_sym_1305.fld_1605, m1, aux_sym_1112, aux_sym_9946, aux_sym_3185⟩
  obtain ⟨N, aux_sym_3759, hN⟩ := hΓ.2
  obtain ⟨M₀, p₀, h⟩ := (((go g).aux_decl_400 (mu' g)).aux_decl_400 (al g)).aux_decl_400 (z g)
  have hM := Nat.mul_pos p₀ aux_sym_3759
  have aux_sym_3308 : N ∣ M₀ * N := Dvd.intro_left M₀ rfl
  obtain ⟨⟨⟨⟨c, 𝒯, G⟩, mu'⟩, al⟩, z⟩ := h _ hM (Dvd.intro N rfl)
  generalize M₀ * N = M at *
  have s0 : ∀ S ∈ (⊥ : Sub r), S.IsSymm := fun S h => (Submodule.mem_bot ℚ).1 h ▸ isSymm_zero
  obtain ⟨D⟩ := mu' r ⊥ s0
  have aux_sym_9404 := hb g r M c 𝒯 G
  obtain ⟨⟨h_step_53088, md'⟩, -⟩ := aux_sym_1403 g r M c 𝒯 G
  obtain ⟨sp, aux_sym_3558⟩ := al r ⊥ D
  have n : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.2 aux_sym_3759.ne'
  have aux_sym_7635 := aux_sym_10883 (g := g) (r := r) (inv_mul_cancel₀ n)
  have aux_sym_4725 := aux_sym_10883 (g := g) (r := r) (mul_inv_cancel₀ n)
  have aux_sym_10448 := fun t T (h : T ∈ aux_sym_10858 g r) => (H.complex_eq_lem_593 t h).1
  have u0 : ∀ 𝔥 : Lie (g + r), aux_decl_215 g ⊥ ≤ 𝔥 := fun 𝔥 => LieSubalgebra.lieSpan_le.2 (by
    rintro _ ⟨S, h, rfl⟩
    rw [(Submodule.mem_bot ℚ).1 h]; simp)
  obtain ⟨e1, e2, h_step_25258⟩ := eq_of_complex_lem_789 (X := aux_sym_10858 g r) (𝓕 := D.aux_sym_4243) (𝓕' := F.aux_sym_4243 (co M)) (funext fun W => propext (by
    have := ((aux_sym_10135 g r M c 𝒯 G ⊥ D).2.1 ⊤).2.1 W
    rw [Subfield.coe_top] at this
    refine this.trans (and_iff_left_of_imp fun cl T t => ?_)
    rw [(((aux_sym_8362 g r).2.2 T (aux_sym_840 cl t)).2.2.2.2.2 ⊥ s0).2.2.2]
    rintro _ ⟨S, h, rfl⟩
    obtain rfl : S = 0 := by simpa [aux_sym_9204] using h
    simpa [aux_sym_161] using t)) D.aux_sym_1043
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
  refine fin aux_sym_1305.fld_1254 aux_sym_1305.fld_476 aux_sym_1305.fld_560 aux_sym_1305.fld_2446 tr (a := fun γ : aux_sym_5458 (g + r) => aux_sym_47 γ.1) (Γ := Γ) (σ := aux_sym_43 (N : ℚ)⁻¹)
    (aux_sym_1305.fld_1818 _ _ _ _ _ md').1 (e2 (aux_sym_1305.fld_2746 _ _ _ _ _ _ _ _ _ D.model sp).1) (h_step_25258 fun V h => z r ⊥ D V h trivial) md'.ne
    (aux_sym_10448 _) ((s1 _).2 ⟨_, ⟨𝔭, _, p1, p2.symm⟩, rfl⟩) ?_
    (fun T t => ⟨aux_sym_918.aux_sym_324 H.aux_sym_1247 T, fun γ a => ⟨H.aux_sym_7798 (hΓ.1 γ a) t, fun δ b => H.aux_lem_31527 (hΓ.1 γ a) (hΓ.1 δ b) t⟩⟩)
    (fun _ _ _ => Iff.rfl) (fun γ a W h => aux_mem_lem_308 H aux_sym_8407 aux_sym_9404 hM aux_sym_3308 (hΓ.1 γ a) h)
    (aux_sym_4494.imp fun S h => ⟨h.1, fun γ a => (h.2 γ a).imp fun _ b => ⟨b.1, b.2.1, b.2.2.2⟩⟩) (fun p a q b h => ?_) ?_ ?_
    {Y | ∃ 𝔥 T, aux_sym_7570 𝔥 T ∧ Y = aux_sym_179 𝔥 T} ?_ (fun S => ⟨?_, ?_⟩) fun S' _ => s1 S'
  · have := aux_sym_3558 𝔭 _ p1 (u0 _)
    rw [finrank_bot, add_zero, p2, aux_sym_838, e1] at this
    rw [aux_eq_lem_2055 H aux_sym_9404 (aux_sym_10448 _), ← this]
    congr 2
    exact Set.Subset.antisymm (by rintro _ ⟨T, t, rfl⟩; exact aux_sym_10448 _ T t) fun T t => ⟨_, aux_sym_10448 N T t, aux_sym_7635 T⟩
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
