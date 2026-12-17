import Proofs.Matrix.MatrixTraceSubmoduleEq20

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace aux_sym_6671.aux_sym_5183.S
open Matrix Complex aux_sym_6671.L aux_sym_6671.LT.M
open W (aux_sym_816 aux_sym_1372 auxDef_2239 aux_sym_11009)
open aux_sym_10278 (aux_sym_9701 aux_sym_4416 AuxNs4985)
open LT.A (aux_sym_5908 aux_sym_360)
open Top.U (aux_sym_10744 aux_sym_3042)
variable {D : AuxStruct54} {J : aux_sym_3583 D.n ℝ} {E : aux_sym_6424} {ι : Type} [Fintype ι] [DecidableEq ι] {h : ι → ℂ} {ν : aux_sym_5908 → ι → ℤ}
  {𝔪 : Submodule ℂ (aux_sym_9930 ι)} {ρ : aux_sym_3583 D.n ℂ →ₗ[ℂ] aux_sym_9930 ι} {m : ℕ} {β : Matrix ι (Fin m) ℂ} {ϱ : Fin D.n → aux_sym_5046 m ℚ} {ψ a : aux_sym_5046 m ℚ}
  {z : aux_sym_5046 m ℝ} {n : aux_sym_5908 → ℤ} {K : AuxStruct41 E} {γ : Matrix (Fin m) ι ℂ} {α δ : ℂ} {X : aux_sym_5908 → aux_sym_9930 ι} {c : aux_sym_5046 m ℂ}

theorem aux_sym_229 (R : aux_sym_3135 D J E h ν 𝔪 ρ) {Y : aux_sym_5908 → aux_sym_9930 ι} (d : δ ≠ 0) (e : ∀ σ τ, (∀ x ∈ E, σ x = τ x) → Y σ = Y τ)
    (b : ∀ σ, aux_decl_170 σ.symm (Y σ) ∈ 𝔪) (s : ∀ σ, (Y (aux_sym_2528 σ))ᵀ * (diagonal fun p => σ (δ * h p)) +
      (diagonal fun p => σ (δ * h p)) * Y σ = 0) : ∃ x, ∀ σ, aux_sym_68 ρ σ x = Y σ := by
  have cm := R.mem.2.1
  have := cm.1
  obtain ⟨F, _, hF⟩ := intermediate_field_complex_iff_lem E
  obtain ⟨K⟩ := aux_nonempty_lem_69 F
  choose x u v using fun σ => R.lift _ (b σ)
  refine ⟨∑ t, K.s t ∘ x (K.s t), fun σ => ?_⟩
  obtain ⟨t, a⟩ := K.aux_sym_5928 σ
  have c : ∀ σ τ x, (∀ x ∈ E, σ x = τ x) → aux_sym_68 ρ σ x = aux_sym_68 ρ τ x := fun σ τ x k => by simp only [sum_eq_lem_801, eq_of_matrix_ring_hom_lem_33 (R.aux_sym_6188 _) k]
  have y : aux_sym_68 ρ (K.s t) (K.s t ∘ x (K.s t)) = Y (K.s t) := by rw [aux_sym_68, aux_sym_2848, u, aux_eq_lem_11897]
  rw [show aux_sym_68 ρ σ _ = ∑ t, aux_sym_68 ρ σ (K.s t ∘ x (K.s t)) by
    simp only [sum_eq_lem_801, Finset.sum_apply, Finset.sum_smul]; exact Finset.sum_comm, Finset.sum_eq_single
    (f := fun t => aux_sym_68 ρ σ (K.s t ∘ x (K.s t))) t (fun t' _ n =>
      (congrArg (aux_decl_170 σ) ((v _ ((K.s t').trans σ.symm)).resolve_left fun k => n (AuxStruct41.aux_sym_1952 fun w m =>
        (σ.symm_apply_eq.1 (k w ((hF w).1 m).1 ((hF w).1 m).2)).trans (a w m)))).trans (map_zero _)) (by simp)]
  rcases aux_sym_360.aux_sym_105 (σ := K.s t) (ρ := σ) cm fun b u v => (a b ((hF b).2 ⟨u, v⟩)).symm with k | k
  · rw [c _ _ _ k, e _ _ k, y]
  · rw [c σ (aux_sym_2528 (K.s t)) _ k, e σ (aux_sym_2528 (K.s t)) k]
    have := add_right_cancel ((y ▸ eq_zero_of_complex_lem_80 R δ (K.s t) (K.s t ∘ x (K.s t))).trans (s (K.s t)).symm)
    refine Matrix.ext fun p q => mul_right_cancel₀ ((K.s t).map_ne_zero_iff.2 (mul_ne_zero d (R.mem.2.2.2 p).2.2)) ?_
    simpa only [mul_diagonal, transpose_apply] using congrFun₂ this q p
section
variable (k : AuxStruct224 J h ν 𝔪 ρ β ϱ ψ a z n K γ α δ) {H : AuxStruct54} {φ : Matrix (Fin D.n) (Fin H.n) ℚ} {J' : aux_sym_3583 H.n ℝ} {h_step_6904 : Submodule ℂ (aux_sym_9930 ι)}
  (R : aux_sym_3135 H J' E h ν h_step_6904 (ρ ∘ₗ (aux_sym_9701 φ).mulVecLin))
include k
theorem aux_lem_975 (x) : Q β (fun σ => aux_sym_68 (ρ ∘ₗ (aux_sym_9701 φ).mulVecLin) σ x) (aux_sym_4416 ϱ (aux_sym_9701 φ *ᵥ x)) := (k.aux_sym_4062 _).congr fun σ => by
  rw [aux_sym_68, aux_sym_68, eq_of_matrix_lem_363]; rfl
theorem aux_lem_14908 (u : Q β X c) {P : aux_sym_5908 → aux_sym_9930 ι → Prop} (e : ∀ σ τ Y, (∀ x ∈ E, σ x = τ x) → P τ Y → P σ Y)
    (b : ∀ t, P (K.s t) (X (K.s t))) (σ) : P σ (X σ) := by
  obtain ⟨t, d⟩ := K.aux_sym_5928 σ
  rw [k.f.aux_sym_7739 u, eq_of_matrix_ring_hom_lem_33 k.f.aux_sym_9404 d, eq_of_matrix_ring_hom_lem_33 k.f.aux_sym_9945 d, ← k.f.aux_sym_7739 u]
  exact e _ _ _ d (b t)
include R
theorem aux_lem_9587 (b : c ∈ AuxNs4985 ϱ a φ) : ∃ X, Q β X c ∧ ∀ σ, aux_sym_1951 h_step_6904 (aux_decl_170 σ.symm (X σ)) :=
  (k.aux_sym_8218 b.1).imp fun _ q => ⟨q, fun σ => (aux_iff_lem_443 R).2 fun x => k.f.inj (q.mul (aux_lem_975 k x)) ((aux_lem_975 k x).mul q) (b.2 x) σ⟩
theorem aux_mem_lem_1899 (q : Q β X c) (b : ∀ t, aux_sym_1951 h_step_6904 (aux_decl_170 (K.s t).symm (X (K.s t)))) : c ∈ AuxNs4985 ϱ a φ :=
  ⟨(k.aux_sym_43 k.aux_sym_4055 q).symm, fun x => k.f.ext' (q.mul (aux_lem_975 k x)) ((aux_lem_975 k x).mul q) fun t => (aux_iff_lem_443 R).1 (b t) x⟩
theorem aux_sym_9307 {G : aux_sym_5046 m ℂ} (q : Q β X G) (s : Gᵀ * aux_sym_9701 ψ * G = aux_sym_9701 ψ)
    (b : ∀ t, ∃ G', G' * aux_decl_170 (K.s t).symm (X (K.s t)) = 1 ∧ ∀ Y ∈ h_step_6904, aux_decl_170 (K.s t).symm (X (K.s t)) * Y * G' ∈ h_step_6904) (x) :
    ∃ x', G * aux_sym_4416 ϱ (aux_sym_9701 φ *ᵥ x) = aux_sym_4416 ϱ (aux_sym_9701 φ *ᵥ x') * G := by
  choose W aux_sym_8407 aux_sym_6691 using b
  obtain ⟨G', X', q', e⟩ := k.f.aux_lem_32387 fun t => aux_decl_170 (K.s t) (W t)
  have i := k.f.ext' (q'.mul q) .aux_sym_62 fun t => by simpa only [map_mul, aux_eq_lem_11897, map_one, e] using congrArg (aux_decl_170 (K.s t)) (aux_sym_8407 t)
  have i' := mul_eq_one_comm.1 i
  have it := congrArg transpose i'
  have u := (q.mul (aux_lem_975 k (φ := φ) x)).mul q'
  have w := k.aux_sym_3752 (aux_sym_9701 φ *ᵥ x)
  rw [transpose_mul, transpose_one] at it
  have y : (G * aux_sym_4416 ϱ (aux_sym_9701 φ *ᵥ x) * G')ᵀ * aux_sym_9701 ψ * 1 + 1ᵀ * aux_sym_9701 ψ * (G * aux_sym_4416 ϱ (aux_sym_9701 φ *ᵥ x) * G') = AuxNs4330 β (fun _ => 0) K := by
    rw [transpose_mul, transpose_mul, transpose_one, show AuxNs4330 β (fun _ => 0) K = 0 by simp [AuxNs4330]]
    generalize aux_sym_4416 ϱ (aux_sym_9701 φ *ᵥ x) = r at w
    linear_combination (norm := noncomm_ring) G'ᵀ * w * G' + G'ᵀ * rᵀ * s * G' - G'ᵀ * rᵀ * Gᵀ * aux_sym_9701 ψ * i' + G'ᵀ * s * r * G' -
      it * aux_sym_9701 ψ * G * r * G'
  rw [k.aux_sym_6886, aux_eq_lem_6940 .aux_sym_62 u, aux_eq_lem_6940 u .aux_sym_62, aux_eq_lem_2619] at y
  have cg : ∀ σ τ : aux_sym_5908, (∀ x ∈ E, σ x = τ x) → _ = _ := fun σ τ d => (k.f.aux_sym_7739 u σ).trans ((by
    rw [eq_of_matrix_ring_hom_lem_33 k.f.aux_sym_9404 d, eq_of_matrix_ring_hom_lem_33 k.f.aux_sym_9945 d] : _ = _).trans (k.f.aux_sym_7739 u τ).symm)
  have := aux_nonempty_lem_105 R
  refine (aux_sym_229 R (δ := δ) (left_ne_zero_of_mul (k.aux_decl_271 (.refl ℂ) (Classical.arbitrary ι))) cg (aux_lem_14908 k u
    (P := fun σ Y => aux_decl_170 σ.symm Y ∈ h_step_6904) (fun σ τ Y d y => ?_) fun t => by
      simpa only [map_mul, e, aux_sym_68, aux_eq_lem_13765] using aux_sym_6691 t _ (R.ran _)) fun σ => ?_).imp fun x' v => by
    rw [k.f.ext (aux_lem_975 k x') u v, mul_assoc _ G', i, mul_one]
  · obtain ⟨w, y, -⟩ := R.lift _ y
    rw [← aux_eq_lem_11897 τ Y, ← y, ← aux_sym_2848 τ w, ← aux_sym_68, sum_eq_lem_801]
    simp only [← eq_of_matrix_ring_hom_lem_33 (R.aux_sym_6188 _) d, ← sum_eq_lem_801]
    rw [aux_sym_68, aux_eq_lem_13765]; exact R.ran _
  · obtain ⟨t, d⟩ := K.aux_sym_5928 σ
    have := congrArg (fun Y => (γ.map (K.s t))ᴴ * Y * γ.map (K.s t)) y
    rw [cg _ _ d, cg (aux_sym_2528 σ) (aux_sym_2528 (K.s t)) fun x m => congrArg star (d x m), funext fun p => d _ (k.aux_sym_6275 p)]
    simpa only [k.f.aux_eq_lem_3138, mul_one, transpose_one, one_mul] using this
variable {U : Finset ι} {e g : aux_sym_5046 m ℂ} (q : Q β (fun _ => aux_decl_188 U) e)
include q
theorem aux_eq_lem_13392 (u : ∀ σ C, aux_sym_1951 h_step_6904 C → aux_decl_188 U * C * aux_decl_188 U * aux_sym_92 (ν σ) = aux_sym_92 (ν σ) * (aux_decl_188 U * C * aux_decl_188 U)) (y : c ∈ AuxNs4985 ϱ a φ) :
    e * c * e * aux_sym_4416 ϱ (aux_sym_135 J) = aux_sym_4416 ϱ (aux_sym_135 J) * (e * c * e) := by
  obtain ⟨w, aux_sym_6386⟩ := k.aux_sym_6386
  obtain ⟨X, v, y⟩ := aux_lem_9587 k R y
  replace v := (q.mul v).mul q
  have b := k.f.ext (v.mul k.aux_sym_9685) (k.aux_sym_9685.mul v) fun σ => by
    have := congrArg (aux_decl_170 σ) (u σ _ (y σ))
    simp only [map_mul, aux_eq_lem_11897, eq_of_finset_lem_373, aux_eq_lem_13617] at this
    generalize aux_decl_188 U * X σ * aux_decl_188 U = Y at this
    ext p p'
    replace this := congrFun₂ this p p'
    simp only [aux_sym_92, ← diagonal_smul, mul_diagonal, diagonal_mul, Pi.smul_apply, smul_eq_mul] at this ⊢
    push_cast; linear_combination -2 * I * this
  rw [aux_sym_4731, two_smul, map_add, map_add, sum_lem_71, mul_add, add_mul, k.aux_sym_43 aux_sym_6386 v, add_left_inj, mul_add, add_mul, ← two_smul ℂ,
    ← two_smul ℂ] at b
  exact smul_right_injective _ two_ne_zero b
theorem aux_eq_lem_11773 (v : Q β X g) (s : ∀ c ∈ AuxNs4985 ϱ a φ, e * c * e * g = g * (e * c * e)) (t C) (y : aux_sym_1951 h_step_6904 C) :
    aux_decl_188 U * C * aux_decl_188 U * aux_decl_170 (K.s t).symm (X (K.s t)) = aux_decl_170 (K.s t).symm (X (K.s t)) * (aux_decl_188 U * C * aux_decl_188 U) := by
  obtain ⟨c, X', v', b⟩ := k.f.aux_lem_32387 (Pi.single t (aux_decl_170 (K.s t) C))
  have := s c (aux_mem_lem_1899 k R v' fun t' => by
    rw [b]
    obtain rfl | d := eq_or_ne t' t
    · rwa [Pi.single_eq_same, aux_eq_lem_13765]
    · rw [Pi.single_eq_of_ne d, map_zero]; exact fun _ _ => by rw [zero_mul, mul_zero])
  replace v' := (q.mul v').mul q
  simpa only [map_mul, b, Pi.single_eq_same, aux_eq_lem_13765, eq_of_finset_lem_373] using congrArg (aux_decl_170 (K.s t).symm)
    (k.f.inj (v'.mul v) (v.mul v') this (K.s t))
omit R in
theorem aux_exists_lem_531 (s2 : g * (1 - e) = 1 - e) (s : ∀ c ∈ AuxNs4985 ϱ a φ, e * c * e * g = g * (e * c * e)) : ∃ X, Q β X g := by
  have e1 := k.f.ext (q.mul q) q fun _ => eq_of_finset_lem_339 U
  have aux_sym_7858 := k.aux_sym_43 k.aux_sym_4055 q
  have c1 := s 1 ⟨by rw [one_mul, mul_one], fun _ => by rw [one_mul, mul_one]⟩
  have c2 := s _ ⟨rfl, fun x => k.aux_sym_43 k.aux_sym_4055 (k.aux_sym_4062 _)⟩
  rw [mul_one, e1] at c1
  rw [mul_assoc e, aux_sym_7858, ← mul_assoc e, e1] at c2
  exact k.aux_sym_8218 (by linear_combination (norm := noncomm_ring) s2 * aux_sym_9701 a - aux_sym_9701 a * s2 - c2 + aux_sym_9701 a * c1 - aux_sym_7858 * g + aux_sym_7858)
omit R q in
theorem det_eq_of_complex_lem_11 (v : Q β X g) (s : ∀ p ∈ Algebra.adjoin ℂ {aux_sym_9701 a}, p * p = p → (1 - p + p * g).det = 1) (t) :
    (aux_decl_170 (K.s t).symm (X (K.s t))).det = 1 := by
  obtain ⟨p, b⟩ := k.f.aux_decl_80 k.pr k.aux_sym_4055 (k.f.mk' (c := γ.map (K.s t) * β.map (K.s t)) fun t' => ⟨if t' = t then 1 else 0, by
    rw [← Matrix.mul_assoc, k.f.aux_sym_8675]; split_ifs with d <;> simp [d]⟩) fun t' => ⟨if t' = t then 1 else 0, by
      rw [← Matrix.mul_assoc, Matrix.mul_assoc _ (β.map _), k.f.aux_sym_8675, k.f.aux_sym_8675]; split_ifs <;> simp_all⟩
  have := s _ (by rw [b]; exact Polynomial.aeval_mem_adjoin_singleton ℂ _) (show γ.map (K.s t) * β.map (K.s t) * _ = _ by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (β.map _), k.f.aux_sym_62, Matrix.one_mul])
  rw [k.f.det v] at this
  exact ((K.s t).symm.toRingHom.map_det (X (K.s t))).symm.trans (by rw [this, map_one])
omit q in
theorem eq_of_complex_lem_849 {G : aux_sym_5046 m ℂ} {Γ : aux_sym_9930 ι → aux_sym_9930 ι} (v : Q β X g) (h_step_29469 : Q β (fun σ => Γ (X σ)) G) (s : gᵀ * aux_sym_9701 ψ * g = aux_sym_9701 ψ)
    (o : ∀ (σ : aux_sym_5908) Y, Γ (aux_decl_170 σ Y) = aux_decl_170 σ (Γ Y)) (y : ∀ t g', g'ᵀ * diagonal h * aux_decl_170 (K.s t).symm (X (K.s t)) = diagonal h →
      (Γ g')ᵀ * diagonal h * aux_decl_170 (K.s t).symm (Γ (X (K.s t))) = diagonal h) : Gᵀ * aux_sym_9701 ψ * G = aux_sym_9701 ψ := by
  rw [k.aux_sym_6886, aux_eq_lem_6940 v v] at s
  rw [k.aux_sym_6886, aux_eq_lem_6940 h_step_29469 h_step_29469]
  refine Finset.sum_congr rfl fun t _ => congrArg (fun Y : aux_sym_9930 ι => (β.map (K.s t))ᴴ * Y * β.map (K.s t)) ?_
  have b := congrArg (fun Y => (γ.map (K.s t))ᴴ * Y * γ.map (K.s t)) s
  have d : (diagonal fun p => K.s t (δ * h p)) = K.s t δ • aux_decl_170 (K.s t) (diagonal h) := by
    rw [eq_of_complex_lem_802, ← diagonal_smul]; exact congrArg _ (funext fun p => map_mul _ _ _)
  have := aux_nonempty_lem_105 R
  have tr : ∀ (σ : aux_sym_5908) (Y : aux_sym_9930 ι), aux_decl_170 σ Yᵀ = (aux_decl_170 σ Y)ᵀ := fun _ _ => rfl
  simp only [k.f.aux_eq_lem_3138, d, mul_smul_comm, smul_mul_assoc] at b ⊢
  have := congrArg (aux_decl_170 (K.s t)) (y t (aux_decl_170 (K.s t).symm (X (aux_sym_2528 (K.s t)))) (by
    simpa only [map_mul, aux_eq_lem_13765, tr] using congrArg (aux_decl_170 (K.s t).symm) (smul_right_injective _ (left_ne_zero_of_mul
      ((map_mul _ _ _).symm.trans_ne (k.aux_decl_271 (K.s t) (Classical.arbitrary ι)))) b)))
  simp only [o, map_mul, tr, aux_eq_lem_11897] at this
  rw [this]
end
theorem mvpoly_aeval_eq_of_matrix_lem_2 (σ : aux_sym_5908) (Ψ : Matrix ι ι (MvPolynomial (ι × ι) ℤ)) (Y : aux_sym_9930 ι) :
    Ψ.map (MvPolynomial.aeval fun i => Y.map σ i.1 i.2) = (Ψ.map (MvPolynomial.aeval fun i => Y i.1 i.2)).map σ := by
  ext p q
  simpa only [Matrix.map_apply, RingHom.coe_coe] using (aux_sym_5461 (σ : ℂ →+* ℂ) (fun i => Y i.1 i.2) (Ψ p q)).symm
theorem aux_sym_3790 : auxDef_6783 := fun D J E ι _ _ h ν 𝔪 ρ m β ϱ ψ a z n M H H' φ φ' J' aux_sym_2506 h_step_6904 h_step_21934 U U' e R' R u r => by
  obtain ⟨K, γ, α, δ, k⟩ := aux_decl_203 M
  obtain ⟨e', (r' : aux_sym_10910 β _ e')⟩ := k.f.matrix_complex_eq_lem_10 (of_finset_lem_17 U')
  have q := of_finset_lem_180 r'
  obtain ⟨e1, e2, -⟩ := k.eq_of_finset_lem_395 r'
  obtain ⟨u1, aux_sym_8753, aux_sym_10939, u4⟩ := u.sub
  obtain ⟨h_step_15726, aux_sym_6713⟩ := u.ext
  obtain ⟨Ψ, hΨ⟩ := k.f.mvpoly_matrix_exists_lem_2 h_step_15726
  extract_lets Γ at aux_sym_6713
  replace hΨ : ∀ g X, Q β X g → Q β (fun σ => Γ (X σ)) (Ψ.map (MvPolynomial.aeval fun i => g i.1 i.2)) := hΨ
  have o : ∀ (σ : aux_sym_5908) Y, Γ (aux_decl_170 σ Y) = aux_decl_170 σ (Γ Y) := fun σ Y => by simp only [Γ, ← aux_eq_lem_2437, mvpoly_aeval_eq_of_matrix_lem_2]
  clear_value Γ
  refine ⟨e', aux_lem_16628 ((aux_eq_lem_11993 _ _).trans (k.f.ext (q.mul (of_finset_lem_180 r)) q fun _ => ?_)), fun b y => ?_, ⟨e1, e2, aux_mem_lem_1899 k R q fun t => by
    rwa [eq_of_finset_lem_373], fun x y => R.inj x fun σ => u4 _ (R.ran _) ?_⟩, fun c => aux_eq_lem_13392 k R q u.iso, Ψ, fun g G hG s1 s2 aux_sym_7098 aux_sym_9858 aux_sym_4813 => ?_⟩
  · rw [aux_decl_188, aux_decl_188, diagonal_mul_diagonal]
    refine congrArg _ (funext fun p => ?_)
    by_cases d : p ∈ U' <;> simp [d, @u1 p]
  · obtain ⟨X, v, y⟩ := aux_lem_9587 k R' y
    exact k.f.ext (v.mul q) (q.mul v) fun σ => by simpa only [map_mul, aux_eq_lem_11897, eq_of_finset_lem_373] using congrArg (aux_decl_170 σ) (aux_sym_10939 _ (y σ))
  · simpa only [map_mul, aux_sym_68, aux_eq_lem_11897, eq_of_finset_lem_373, map_zero, RingEquiv.symm_symm] using congrArg (aux_decl_170 σ)
      (k.f.inj ((aux_lem_975 k x).mul q) .aux_sym_256 y σ.symm)
  obtain ⟨X, v⟩ := aux_exists_lem_531 k q s2 aux_sym_7098
  have h_step_29469 := hΨ g X v
  rw [← hG] at h_step_29469
  have y := fun t => aux_sym_6713.2 (aux_decl_170 (K.s t).symm (X (K.s t))) (by
    simpa only [map_mul, map_sub, map_one, eq_of_finset_lem_373] using congrArg (aux_decl_170 (K.s t).symm)
      (k.f.inj (v.mul (Q.aux_sym_62.aux_sym_60 q)) (Q.aux_sym_62.aux_sym_60 q) s2 (K.s t))) (aux_eq_lem_11773 k R q v aux_sym_7098 t) (det_eq_of_complex_lem_11 k v aux_sym_9858 t) (k.f.spec v aux_sym_4813 _)
  simp only [o] at y
  have s := eq_of_complex_lem_849 k R v h_step_29469 s1 o fun t => (y t).2.2.2
  have R₁ : aux_sym_3135 D J E h ν 𝔪 (ρ ∘ₗ (aux_sym_9701 (1 : aux_sym_5046 D.n ℚ)).mulVecLin) := by
    rw [show aux_sym_9701 (1 : aux_sym_5046 D.n ℚ) = 1 from Top.U.aux_eq_lem_9661, mulVecLin_one, LinearMap.comp_id]; exact M.aux_sym_8374.1
  refine ⟨fun d => k.f.ext h_step_29469 .aux_sym_62 fun σ => by rw [k.f.inj v .aux_sym_62 d σ, aux_sym_6713.1], k.f.ext' (h_step_29469.mul q) (v.mul q) fun t => by
    simpa only [map_mul, aux_eq_lem_11897, eq_of_finset_lem_373] using congrArg (aux_decl_170 (K.s t)) (y t).1, s, fun c b => ?_, fun x => ?_,
    aux_sym_9307 k R h_step_29469 s fun t => (y t).2.2.1 _ R.mem.2.2.1.lie⟩
  · obtain ⟨X', v', b⟩ := aux_lem_9587 k R b
    exact k.f.ext' (v'.mul h_step_29469) (h_step_29469.mul v') fun t => by
      simpa only [map_mul, aux_eq_lem_11897] using congrArg (aux_decl_170 (K.s t)) ((y t).2.1 _ (b (K.s t)))
  · simpa only [show aux_sym_9701 (1 : aux_sym_5046 D.n ℚ) = 1 from Top.U.aux_eq_lem_9661, one_mulVec] using aux_sym_9307 k R₁ h_step_29469 s (fun t => (y t).2.2.1 _
      fun Y b => M.aux_sym_8374.1.mem.2.2.1.lie _ ((R.lift Y b).elim fun x d => (congrArg (· ∈ 𝔪) d.1).mp (M.aux_sym_8374.1.ran _))) x
end aux_sym_6671.aux_sym_5183.S
