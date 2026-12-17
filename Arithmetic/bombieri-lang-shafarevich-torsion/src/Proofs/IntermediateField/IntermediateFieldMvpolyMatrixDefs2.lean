import Proofs.IntermediateField.IntermediateFieldMvpolyPolyEq20
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_10004.aux_sym_8303
open MvPolynomial IntermediateField AuxNs Matrix aux_sym_10004.AuxNs3998 aux_sym_10004.W
open aux_sym_10583 (aux_sym_138 aux_sym_79 aux_sym_407)
open aux_sym_10004.AuxNs6173 (AuxStruct101 AuxNs2883 auxDef_3446 Lift aux_sym_7939 auxDef_12274 auxDef_692)
noncomputable section
variable {κ k Ω W : Type} [Field κ] [Field k] [Field Ω] [Field W] [Algebra κ Ω] [Algebra κ W]

structure AuxNs3871 (G : aux_sym_328 κ 2) (m : ℕ) (ι : Fin 3 → aux_sym_7951 Ω 1) (q : aux_sym_7951 Ω 2) (m' : ℕ) (ι' : Fin 3 → aux_sym_7951 Ω 1) (q' : aux_sym_7951 Ω 2)
    (Φ : aux_sym_328 Ω 1) : Prop where
  pr : aux_sym_7730 m ι q
  aux_sym_7211 : aux_sym_7730 m' ι' q'
  app : ∃ c : Ω, c ≠ 0 ∧ ∀ t : Fin 2 → Ω, aux_sym_283 ι' (Φ.aux_sym_387 t) = c • G.aux_sym_387 (aux_sym_283 ι t)

section
variable {G : aux_sym_328 κ 2} {m m' m₂ m₂' : ℕ} {ι ι' ι₂ ι₂' : Fin 3 → aux_sym_7951 Ω 1} {q q' q₂ q₂' r : aux_sym_7951 Ω 2} {Φ Φ₂ : aux_sym_328 Ω 1}

theorem AuxNs3871.on (h : AuxNs3871 G m ι q m' ι' q' Φ) (t : Fin 2 → Ω) : eval (G.aux_sym_387 (aux_sym_283 ι t)) q' = 0 := by
  obtain ⟨c, c0, e⟩ := h.app
  have := aux_sym_8303.on h.aux_sym_7211 dvd_rfl (Φ.aux_sym_387 t)
  rw [e] at this
  exact (mul_eq_zero.1 ((aeval_eq_lem_68 h.aux_sym_7211.hom.2 c _).symm.trans this)).resolve_left (pow_ne_zero _ c0)

variable [IsAlgClosed Ω]

theorem AuxNs3871.aux_sym_377 (h : AuxNs3871 G m ι q m' ι' q' Φ) : Φ.d * m' = m * G.d := by
  obtain ⟨c, -, e⟩ := h.app
  obtain ⟨i, hi⟩ := h.aux_sym_7211.ex
  refine (Φ.aux_lem_10327 (h.aux_sym_7211.hom.1 i)).inj_right ?_ ((map_ne_zero_iff _ Φ.aux_injective_lem_156).2 hi)
  rw [show Φ.pull (ι' i) = C c * bind₁ ι (map (algebraMap κ Ω) (G.F i)) from MvPolynomial.funext fun t => by
    rw [aux_eq_lem_6503, map_mul, eval_C]
    exact (congrFun (e t) i).trans (congrArg (c * ·) ((aux_eq_lem_13378 t _).trans (aeval_map_algebraMap Ω _ _)).symm)]
  exact (((G.hom i).map _).aeval ι h.pr.hom.1).C_mul c

theorem AuxNs3871.aux_sym_4418 (h : AuxNs3871 G m ι q m' ι' q' Φ) {n : ℕ} (hr : r.IsHomogeneous n)
    (z : ∀ t, eval (G.aux_sym_387 (aux_sym_283 ι t)) r = 0) : q' ∣ r := by
  obtain ⟨c, -, e⟩ := h.app
  refine (h.aux_sym_7211.aux_sym_148 hr).1 ((map_eq_zero_iff _ Φ.aux_injective_lem_156).1 (MvPolynomial.funext fun t => ?_))
  rw [aux_eq_lem_6503, map_zero]
  exact (aux_eq_lem_13378 _ r).trans (by rw [e, aeval_eq_lem_68 hr]; exact mul_eq_zero_of_right _ (z t))

theorem aux_sym_158 [CharZero Ω] (aux_sym_5256 : auxDef_2537) (h₁ : AuxNs3871 G m ι q m' ι' q' Φ) (h₂ : AuxNs3871 G m₂ ι₂ q₂ m₂' ι₂' q₂' Φ₂) (d : q ∣ q₂) :
    m = m₂ ∧ ∃ M : Matrix (Fin 2) (Fin 2) Ω, M.det ≠ 0 ∧ (∀ t : Fin 2 → Ω, aux_sym_283 ι₂ t = aux_sym_283 ι (M *ᵥ t)) ∧
      (∀ t : Fin 2 → Ω, eval t Φ₂.aux_sym_211 = 0 → eval (M *ᵥ t) Φ.aux_sym_211 = 0) ∧ ∃ (M' : Matrix (Fin 2) (Fin 2) Ω) (c : Ω),
        M'.det ≠ 0 ∧ (∀ t : Fin 2 → Ω, aux_sym_283 ι' t = aux_sym_283 ι₂' (M' *ᵥ t)) ∧ ∀ t : Fin 2 → Ω, M' *ᵥ Φ.aux_sym_387 (M *ᵥ t) = c • Φ₂.aux_sym_387 t := by
  obtain ⟨rfl, M, hM, e⟩ := aux_sym_1626 aux_sym_5256 h₁.pr h₂.pr d
  obtain ⟨rfl, M', hM', e'⟩ := aux_sym_1626 aux_sym_5256 h₂.aux_sym_7211 h₁.aux_sym_7211 (h₂.aux_sym_4418 h₁.aux_sym_7211.hom.2 fun t => e t ▸ h₁.on _)
  obtain ⟨c₁, z₁, a₁⟩ := h₁.app
  obtain ⟨c₂, z₂, a₂⟩ := h₂.app
  obtain ⟨D, aux_sym_1531, hD⟩ := inj h₂.aux_sym_7211
  obtain ⟨Θ, hΘ⟩ : ∃ Θ, Θ = (aux_sym_378 M hM).auxDef_36 (Φ.auxDef_36 (aux_sym_378 M' hM')) := ⟨_, rfl⟩
  have ap : ∀ t : Fin 2 → Ω, Θ.aux_sym_387 t = M' *ᵥ Φ.aux_sym_387 (M *ᵥ t) := fun t => by
    rw [hΘ, aux_sym_328.aux_eq_lem_12705, aux_sym_328.aux_eq_lem_12705, eq_of_matrix_det_lem_74, eq_of_matrix_det_lem_74]
  have dg : Θ.d = Φ₂.d := hΘ ▸ ((one_mul _).trans (mul_one _)).trans
    (Nat.eq_of_mul_eq_mul_right h₁.aux_sym_7211.aux_sym_233 (h₁.aux_sym_377.trans h₂.aux_sym_377.symm))
  have z : Φ₂.pull D * (Θ.F 0 * Φ₂.F 1 - Θ.F 1 * Φ₂.F 0) = 0 := MvPolynomial.funext fun t => by
    rw [map_zero, map_mul, map_sub, map_mul, map_mul, aux_eq_lem_6503]
    exact hD Ω (Φ₂.aux_sym_387 t) (Θ.aux_sym_387 t) (c₁ / c₂) (div_ne_zero z₁ z₂) (by
      rw [ap, ← e', a₁, a₂, e, smul_smul, div_mul_cancel₀ _ z₂])
  obtain ⟨c, hc⟩ := aux_lem_538 Φ₂ (G := Θ.F) (dg ▸ Θ.hom 0) (sub_eq_zero.1 ((mul_eq_zero.1 z).resolve_left
    ((map_ne_zero_iff _ Φ₂.aux_injective_lem_156).2 aux_sym_1531)))
  refine ⟨rfl, M, hM, e, fun t z => ?_, M', c, hM', e', fun t => (ap t).symm.trans (_root_.funext fun i => ?_)⟩
  · have j : Θ.aux_sym_211 = C c ^ 2 * Φ₂.aux_sym_211 := by
      rw [aux_sym_328.aux_sym_211, aux_sym_328.aux_sym_211, det_fin_two, det_fin_two]
      simp only [of_apply]
      rw [hc, hc, pderiv_C_mul, pderiv_C_mul, pderiv_C_mul, pderiv_C_mul]
      ring
    have := congrArg (eval t) j
    rw [map_mul, z, mul_zero, hΘ, aux_sym_328.aux_eq_lem_16124, aux_sym_328.aux_eq_lem_16124, map_mul, aux_eq_lem_6503, map_mul, aux_eq_lem_6503, eq_of_matrix_det_lem_74] at this
    exact (mul_eq_zero.1 ((mul_eq_zero.1 this).resolve_right (eval_ne_zero_of_matrix_det_lem _ _))).resolve_left (eval_ne_zero_of_matrix_det_lem _ _)
  · have := congrArg (eval t) (hc i)
    rwa [map_mul, eval_C] at this
end

variable {f : aux_sym_328 κ 2} {b : ℕ} {m : ℕ → ℕ} {ι : ℕ → Fin 3 → aux_sym_7951 Ω 1} {q : ℕ → aux_sym_7951 Ω 2} {φ : ℕ → aux_sym_328 Ω 1}

theorem aux_lem_13974 (h : AlgHomStruct4 f b m ι q φ) (j : ℕ) :
    AlgHomStruct4 f b (fun s => m (j + s)) (fun s => ι (j + s)) (fun s => q (j + s)) fun s => φ (j + s) :=
  ⟨fun _ => h.pr _, fun _ => h.step _⟩

variable [IsAlgClosed Ω]

theorem aux_lem_3850 (h : AlgHomStruct4 f b m ι q φ) (n : ℕ) : AuxNs3871 (f.pow n) (m 0) (ι 0) (q 0) (m n) (ι n) (q n) (comp φ n) := by
  refine ⟨(h.pr 0).2, (h.pr n).2, ?_⟩
  induction n with
  | zero => exact ⟨1, one_ne_zero, fun t => by
      rw [one_smul, f.aux_eq_lem_9012]; exact congrArg _ (_root_.funext fun i => aeval_X t i)⟩
  | succ n ih =>
    obtain ⟨c, c0, e⟩ := ih
    obtain ⟨c', e'⟩ := h.step n
    have k : ∀ s : Fin 2 → Ω, aux_sym_283 (ι (n + 1)) ((φ n).aux_sym_387 s) = c' • f.aux_sym_387 (aux_sym_283 (ι n) s) := fun s => _root_.funext fun i => by
      have := congrArg (aeval s) (e' i)
      rwa [aux_sym_328.aeval_eq_lem_87, map_mul, aeval_C, aux_eq_lem_13378, aeval_map_algebraMap] at this
    refine ⟨c' * c ^ f.d, mul_ne_zero (fun z => ?_) (pow_ne_zero _ c0), fun t => ?_⟩
    · exact (φ n).aux_ne_zero_lem_715 (one_ne_zero (α := Fin 2 → Ω)) ((h.pr (n + 1)).2.nz _ fun i =>
        (congrFun (k 1) i).trans (by rw [z, zero_smul]; rfl))
    · rw [AuxNs3998.comp, aux_sym_328.aux_eq_lem_12705, k, e, f.aux_eq_lem_140, smul_smul, aux_sym_328.aux_eq_lem_8236, aux_sym_328.aux_eq_lem_12705]

theorem aux_lem_9096 [IsAlgClosed κ] (h : AlgHomStruct4 f b m ι q φ) : auxDef_76 f b (q 0) :=
  ⟨(h.pr 0).2.prime, (aux_sym_198 (h.pr 0).2).1, fun i => ⟨q i, (aux_sym_198 (h.pr i).2).1, (aux_sym_198 (h.pr i).2).2.trans_le (h.pr i).1,
    aux_lem_13051 (h.pr 0).2 (MvPolynomial.funext fun t => (aux_eq_lem_13378 t _).trans ((aux_eq_lem_1156 _ _ _).trans (((aux_lem_3850 h i).on t).trans
      (map_zero _).symm)))⟩⟩

theorem alg_hom_eq_of_matrix_det_lem_2 [IsAlgClosed k] [Algebra Ω W] (ρ : k →+* Ω) {L : Matrix (Fin 2) (Fin 2) k} (h : L.det ≠ 0) (s : Fin 2 → W) :
    (aux_decl_370 ρ (aux_sym_378 L h)).aux_sym_387 s = L.map ((algebraMap Ω W).comp ρ) *ᵥ s :=
  _root_.funext fun i => by simp [eq_of_ring_hom_lem_202, aux_sym_378, aux_sym_328.aux_sym_387, mulVec, dotProduct]

variable [CharZero Ω] [IsAlgClosed W] (aux_sym_5256 : auxDef_2537)
include aux_sym_5256

theorem ring_hom_of_alg_hom_lem (e : Ω →ₐ[κ] W) (h : AlgHomStruct4 f b m ι q φ) : AlgHomStruct4 f b m (fun j i => map (e : Ω →+* W) (ι j i))
    (fun j => map (e : Ω →+* W) (q j)) fun j => aux_decl_370 (e : Ω →+* W) (φ j) :=
  ⟨fun j => ⟨(h.pr j).1, aux_lem_28665 aux_sym_5256 _ (h.pr j).2⟩, fun j => (h.step j).elim fun c hc => ⟨e c, fun i => by
    have := congrArg (map (e : Ω →+* W)) (hc i)
    rwa [aux_sym_328.pull, map_bind₁, map_mul, map_C, map_bind₁, MvPolynomial.map_map, e.comp_algebraMap] at this⟩⟩

theorem aux_sym_110 [IsAlgClosed κ] [IsAlgClosed k] [CharZero k] [CharZero W] [Algebra Ω W] [IsScalarTower κ Ω W] (ρ : k →+* Ω)
    {φ : ℕ → aux_sym_328 k 1} (h : AlgHomStruct4 f b m ι q fun j => aux_decl_370 ρ (φ j)) {n : ℕ} {M₀ : Matrix (Fin 2) (Fin 2) Ω} (h0 : M₀.det ≠ 0)
    (h3 : ∀ v ∈ ({![1, 0], ![0, 1], ![1, 1]} : Set (Fin 2 → Ω)), eval (M₀ *ᵥ v) (comp (fun j => aux_decl_370 ρ (φ j)) n).aux_sym_211 = 0)
    {w t : Fin 2 → W} (hw : AlgebraicIndependent Ω w) (ht : t = (aux_sym_378 M₀ h0).aux_sym_387 w) (j : ℕ) :
    ∃ U : Set W, U.Finite ∧ ∀ (Ψ : W →ₐ[κ] W) (a : W), a ≠ 0 → Ψ ∘ aux_sym_283 (ι 0) t = a • (f.pow j).aux_sym_387 (aux_sym_283 (ι 0) t) →
      map (algebraMap Ω W) (q 0) ∣ up W (f.pow j) (aux_decl_78 Ψ (map (algebraMap Ω W) (q 0))) →
      Ψ (w 0 / w 1) ∈ U ∧ ∃ Θ : aux_sym_328 k 1, Θ.d = (f.pow j).d ∧ ∃ c : W, c ≠ 0 ∧ Ψ ∘ w = c • (aux_decl_370 ρ Θ).aux_sym_387 t := by
  obtain ⟨𝓝, fin, h_step_16069⟩ := norm ((algebraMap Ω W).comp ρ) (comp (fun s => φ (j + s)) n).aux_lem_28674 (aux_sym_328.aux_sym_3190 _)
  obtain ⟨y, hy⟩ : ∃ y : Fin 2 → W, y = (aux_decl_370 ρ (comp φ j)).aux_sym_387 t := ⟨_, rfl⟩
  refine ⟨_, fin.image fun L => (L.map ((algebraMap Ω W).comp ρ) *ᵥ y) 0 / (L.map ((algebraMap Ω W).comp ρ) *ᵥ y) 1,
    fun Ψ a a0 hx hq => ?_⟩
  have H : AlgHomStruct4 f b m (fun j i => map (algebraMap Ω W) (ι j i)) (fun j => map (algebraMap Ω W) (q j))
    fun j => aux_decl_370 (algebraMap Ω W) (aux_decl_370 ρ (φ j)) := ring_hom_of_alg_hom_lem aux_sym_5256 (IsScalarTower.toAlgHom κ Ω W) h
  obtain ⟨e, he⟩ : ∃ e, e = (Ψ : W →+* W).comp (algebraMap Ω W) := ⟨_, rfl⟩
  have H' : AlgHomStruct4 f b m (fun j i => map e (ι j i)) (fun j => map e (q j)) fun j => aux_decl_370 e (aux_decl_370 ρ (φ j)) :=
    he ▸ ring_hom_of_alg_hom_lem aux_sym_5256 (Ψ.comp (IsScalarTower.toAlgHom κ Ω W)) h
  have S := aux_lem_3850 H j
  have pi : ∀ j (s : Fin 2 → W), aux_sym_283 (fun l => map (algebraMap Ω W) (ι j l)) s = aux_sym_283 (ι j) s := fun j s =>
    _root_.funext fun l => aeval_map_algebraMap W s _
  obtain ⟨em, M, hM, e1, aux_sym_4731, -⟩ := aux_sym_158 aux_sym_5256 (aux_lem_3850 (aux_lem_13974 H j) n) (aux_lem_3850 H' n) (S.aux_sym_4418 ((h.pr 0).2.hom.2.map e) fun s => by
    have := on S.pr hq s
    rwa [aux_eq_lem_1156, MvPolynomial.map_map, ← he] at this)
  beta_reduce at em e1 aux_sym_4731
  rw [eq_of_ring_hom_lem_388, eq_of_ring_hom_lem_441, eq_of_ring_hom_lem_388 (algebraMap Ω W), eq_of_ring_hom_lem_388 ρ fun s => φ (j + s), eq_of_ring_hom_lem_441, eq_of_ring_hom_lem_441, MvPolynomial.map_map] at aux_sym_4731
  have r := fun v aux_sym_6589 => aux_sym_4731 (M₀.map e *ᵥ (e ∘ v)) (Eq.trans (congrArg (eval · _) (_root_.funext (e.map_mulVec M₀ v)).symm)
    ((aux_lem_7174 e _ _).trans ((congrArg e (h3 v aux_sym_6589)).trans (map_zero e))))
  obtain ⟨L, l1, aux_sym_7933, ν, hν⟩ := h_step_16069 (M * M₀.map e) (by
    rw [det_mul, ← e.mapMatrix_apply, ← e.map_det]; exact mul_ne_zero hM ((_root_.map_ne_zero e).2 h0)) (by
    have c : ∀ a b : Ω, e ∘ ![a, b] = ![e a, e b] := fun a b => _root_.funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)
    rintro _ (rfl | rfl | rfl) <;> rw [← mulVec_mulVec]
    · simpa only [c, map_one, map_zero] using r _ (.inl rfl)
    · simpa only [c, map_one, map_zero] using r _ (.inr (.inl rfl))
    · simpa only [c, map_one, map_zero] using r _ (.inr (.inr rfl)))
  obtain ⟨c, c0, hc⟩ := S.app
  have aux_sym_5336 := hc t
  beta_reduce at aux_sym_5336
  rw [pi, pi, eq_of_ring_hom_lem_388, eq_of_ring_hom_lem_388, alg_hom_eq_lem_120, ← hy] at aux_sym_5336
  have aux_sym_5555 : aux_sym_283 (ι j) (M *ᵥ (Ψ ∘ t)) = Ψ ∘ aux_sym_283 (ι 0) t := (pi j _).symm.trans ((e1 _).symm.trans (_root_.funext fun l =>
    (eval_map _ _ _).trans (he ▸ (map_aeval t (Ψ : W →+* W) _).symm)))
  obtain ⟨D, aux_sym_1531, hD⟩ := inj (h.pr j).2
  have yi : AlgebraicIndependent Ω y := hy ▸ aux_lem_15056 _ (ht ▸ aux_lem_15056 _ hw)
  obtain ⟨μ, hμ⟩ := aux_sym_187 (u := y) (v := M *ᵥ (Ψ ∘ t)) (fun z => yi.ne_zero 0 (congrFun z 0)) ((mul_eq_zero.1 (hD W y _ (a / c)
    (div_ne_zero a0 c0) (by rw [aux_sym_5555, hx, aux_sym_5336, smul_smul, div_mul_cancel₀ _ c0]))).resolve_left
      fun z => aux_sym_1531 (yi.eq_zero_of_aeval_eq_zero _ z))
  have aux_sym_3657 : Ψ ∘ t = M₀.map e *ᵥ (Ψ ∘ w) := _root_.funext fun l => by
    rw [ht, eq_of_matrix_det_lem_6, he]; exact (Ψ : W →+* W).map_mulVec _ _ _
  have aux_sym_9236 : Ψ ∘ w = (ν * μ) • L.map ((algebraMap Ω W).comp ρ) *ᵥ y := by
    rw [mul_smul, ← mulVec_smul _ μ, ← hμ, aux_sym_3657, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc, ← smul_mulVec, hν, one_mulVec]
  have n0 : ν * μ ≠ 0 := left_ne_zero_of_mul ((congrFun aux_sym_9236 0).symm.trans_ne ((_root_.map_ne_zero Ψ).2 (hw.ne_zero 0)))
  refine ⟨⟨L, l1, ?_⟩, (comp φ j).auxDef_36 (aux_sym_378 L aux_sym_7933), ?_, _, n0, by rw [eq_of_ring_hom_lem_331, aux_sym_328.aux_eq_lem_12705, ← hy, alg_hom_eq_of_matrix_det_lem_2, aux_sym_9236]⟩
  · rw [map_div₀]
    exact (mul_div_mul_left _ _ n0).symm.trans (congrArg₂ (· / ·) (congrFun aux_sym_9236 0) (congrFun aux_sym_9236 1)).symm
  · have := (aux_lem_3850 h j).aux_sym_377
    rw [eq_of_ring_hom_lem_388, show m j = m 0 from em, mul_comm (m 0)] at this
    exact (mul_one _).trans (Nat.eq_of_mul_eq_mul_right (h.pr 0).2.aux_sym_233 this)

end
end aux_sym_10004.aux_sym_8303
