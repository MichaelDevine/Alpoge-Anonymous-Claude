import Proofs.MatrixLinear.ArtinGaloisNs2390MatrixLinearEq
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ArtinGaloisNs2890.ArtinGaloisNs2390
open MvPolynomial IntermediateField PolynomialRingsNs Matrix ArtinGaloisNs2890.PolynomialRingsNs1370 ArtinGaloisNs2890.W
open ArtinGaloisNs3042 (linear_recurrence_le_lem mvpoly_poly_eq_lem_4 polyIdealPrimeDef)
open ArtinGaloisNs2890.ArtinGaloisNs2840 (ArtinGaloisNs846 ArtinGaloisNs1262 IsPolynomialRingsExistsPred112 Lift PolynomialRingsNs1702 IsMvpolyPolyMemPred14 IsPolyDiffExistsPred)
noncomputable section
variable {κ k Ω W : Type} [Field κ] [Field k] [Field Ω] [Field W] [Algebra κ Ω] [Algebra κ W]

structure ArtinGaloisNs1744 (G : ArtinGaloisNs82 κ 2) (m : ℕ) (ι : Fin 3 → MatrixLinearNs2040 Ω 1) (q : MatrixLinearNs2040 Ω 2) (m' : ℕ) (ι' : Fin 3 → MatrixLinearNs2040 Ω 1) (q' : MatrixLinearNs2040 Ω 2)
    (Φ : ArtinGaloisNs82 Ω 1) : Prop where
  pr : CoreArithmeticInjNs2 m ι q
  val_fld_4360 : CoreArithmeticInjNs2 m' ι' q'
  app : ∃ c : Ω, c ≠ 0 ∧ ∀ t : Fin 2 → Ω, IsConvexMeasureExistsPred2 ι' (Φ.matrix_linear_exists_lem_20 t) = c • G.matrix_linear_exists_lem_20 (IsConvexMeasureExistsPred2 ι t)

section
variable {G : ArtinGaloisNs82 κ 2} {m m' m₂ m₂' : ℕ} {ι ι' ι₂ ι₂' : Fin 3 → MatrixLinearNs2040 Ω 1} {q q' q₂ q₂' r : MatrixLinearNs2040 Ω 2} {Φ Φ₂ : ArtinGaloisNs82 Ω 1}

theorem ArtinGaloisNs1744.on (h : ArtinGaloisNs1744 G m ι q m' ι' q' Φ) (t : Fin 2 → Ω) : eval (G.matrix_linear_exists_lem_20 (IsConvexMeasureExistsPred2 ι t)) q' = 0 := by
  obtain ⟨c, c0, e⟩ := h.app
  have := ArtinGaloisNs2390.on h.val_fld_4360 dvd_rfl (Φ.matrix_linear_exists_lem_20 t)
  rw [e] at this
  exact (mul_eq_zero.1 ((matrix_linear_eq_lem_5798 h.val_fld_4360.hom.2 c _).symm.trans this)).resolve_left (pow_ne_zero _ c0)

variable [IsAlgClosed Ω]

theorem ArtinGaloisNs1744.deg_ne_lem (h : ArtinGaloisNs1744 G m ι q m' ι' q' Φ) : Φ.d * m' = m * G.d := by
  obtain ⟨c, -, e⟩ := h.app
  obtain ⟨i, hi⟩ := h.val_fld_4360.ex
  refine (Φ.matrix_linear_eq_lem_4342 (h.val_fld_4360.hom.1 i)).inj_right ?_ ((map_ne_zero_iff _ Φ.inj_eq_lem_200).2 hi)
  rw [show Φ.pull (ι' i) = C c * bind₁ ι (map (algebraMap κ Ω) (G.F i)) from MvPolynomial.funext fun t => by
    rw [combinatorics_graph_eq_of_zmod_lem_60, map_mul, eval_C]
    exact (congrFun (e t) i).trans (congrArg (c * ·) ((matrix_linear_eq_lem_11338 t _).trans (aeval_map_algebraMap Ω _ _)).symm)]
  exact (((G.hom i).map _).aeval ι h.pr.hom.1).C_mul c

theorem ArtinGaloisNs1744.IsAbsExistsPred156 (h : ArtinGaloisNs1744 G m ι q m' ι' q' Φ) {n : ℕ} (hr : r.IsHomogeneous n)
    (z : ∀ t, eval (G.matrix_linear_exists_lem_20 (IsConvexMeasureExistsPred2 ι t)) r = 0) : q' ∣ r := by
  obtain ⟨c, -, e⟩ := h.app
  refine (h.val_fld_4360.discr_finrank_dvd_lem hr).1 ((map_eq_zero_iff _ Φ.inj_eq_lem_200).1 (MvPolynomial.funext fun t => ?_))
  rw [combinatorics_graph_eq_of_zmod_lem_60, map_zero]
  exact (matrix_linear_eq_lem_11338 _ r).trans (by rw [e, matrix_linear_eq_lem_5798 hr]; exact mul_eq_zero_of_right _ (z t))

theorem val_mem_lem [CharZero Ω] (artin_galois_prop_of_mvpoly_poly_lem_186 : IsPolynomialRingsNeZeroPred12) (h₁ : ArtinGaloisNs1744 G m ι q m' ι' q' Φ) (h₂ : ArtinGaloisNs1744 G m₂ ι₂ q₂ m₂' ι₂' q₂' Φ₂) (d : q ∣ q₂) :
    m = m₂ ∧ ∃ M : Matrix (Fin 2) (Fin 2) Ω, M.det ≠ 0 ∧ (∀ t : Fin 2 → Ω, IsConvexMeasureExistsPred2 ι₂ t = IsConvexMeasureExistsPred2 ι (M *ᵥ t)) ∧
      (∀ t : Fin 2 → Ω, eval t Φ₂.matrix_linear_eq_lem_128 = 0 → eval (M *ᵥ t) Φ.matrix_linear_eq_lem_128 = 0) ∧ ∃ (M' : Matrix (Fin 2) (Fin 2) Ω) (c : Ω),
        M'.det ≠ 0 ∧ (∀ t : Fin 2 → Ω, IsConvexMeasureExistsPred2 ι' t = IsConvexMeasureExistsPred2 ι₂' (M' *ᵥ t)) ∧ ∀ t : Fin 2 → Ω, M' *ᵥ Φ.matrix_linear_exists_lem_20 (M *ᵥ t) = c • Φ₂.matrix_linear_exists_lem_20 t := by
  obtain ⟨rfl, M, hM, e⟩ := statement_type_bridge artin_galois_prop_of_mvpoly_poly_lem_186 h₁.pr h₂.pr d
  obtain ⟨rfl, M', hM', e'⟩ := statement_type_bridge artin_galois_prop_of_mvpoly_poly_lem_186 h₂.val_fld_4360 h₁.val_fld_4360 (h₂.IsAbsExistsPred156 h₁.val_fld_4360.hom.2 fun t => e t ▸ h₁.on _)
  obtain ⟨c₁, z₁, a₁⟩ := h₁.app
  obtain ⟨c₂, z₂, a₂⟩ := h₂.app
  obtain ⟨D, CoreArithmeticNs646, hD⟩ := inj h₂.val_fld_4360
  obtain ⟨Θ, hΘ⟩ : ∃ Θ, Θ = (matrix_linear_prop_of_mvpoly_poly_lem_16 M hM).matrixLinearDef_6 (Φ.matrixLinearDef_6 (matrix_linear_prop_of_mvpoly_poly_lem_16 M' hM')) := ⟨_, rfl⟩
  have ap : ∀ t : Fin 2 → Ω, Θ.matrix_linear_exists_lem_20 t = M' *ᵥ Φ.matrix_linear_exists_lem_20 (M *ᵥ t) := fun t => by
    rw [hΘ, ArtinGaloisNs82.matrix_linear_eq_lem_10810, ArtinGaloisNs82.matrix_linear_eq_lem_10810, matrix_linear_eq_of_matrix_det_lem_134, matrix_linear_eq_of_matrix_det_lem_134]
  have dg : Θ.d = Φ₂.d := hΘ ▸ ((one_mul _).trans (mul_one _)).trans
    (Nat.eq_of_mul_eq_mul_right h₁.val_fld_4360.nat_deg_exists_lem_2 (h₁.deg_ne_lem.trans h₂.deg_ne_lem.symm))
  have z : Φ₂.pull D * (Θ.F 0 * Φ₂.F 1 - Θ.F 1 * Φ₂.F 0) = 0 := MvPolynomial.funext fun t => by
    rw [map_zero, map_mul, map_sub, map_mul, map_mul, combinatorics_graph_eq_of_zmod_lem_60]
    exact hD Ω (Φ₂.matrix_linear_exists_lem_20 t) (Θ.matrix_linear_exists_lem_20 t) (c₁ / c₂) (div_ne_zero z₁ z₂) (by
      rw [ap, ← e', a₁, a₂, e, smul_smul, div_mul_cancel₀ _ z₂])
  obtain ⟨c, hc⟩ := polynomial_rings_eq_lem_86 Φ₂ (G := Θ.F) (dg ▸ Θ.hom 0) (sub_eq_zero.1 ((mul_eq_zero.1 z).resolve_left
    ((map_ne_zero_iff _ Φ₂.inj_eq_lem_200).2 CoreArithmeticNs646)))
  refine ⟨rfl, M, hM, e, fun t z => ?_, M', c, hM', e', fun t => (ap t).symm.trans (_root_.funext fun i => ?_)⟩
  · have j : Θ.matrix_linear_eq_lem_128 = C c ^ 2 * Φ₂.matrix_linear_eq_lem_128 := by
      rw [ArtinGaloisNs82.matrix_linear_eq_lem_128, ArtinGaloisNs82.matrix_linear_eq_lem_128, det_fin_two, det_fin_two]
      simp only [of_apply]
      rw [hc, hc, pderiv_C_mul, pderiv_C_mul, pderiv_C_mul, pderiv_C_mul]
      ring
    have := congrArg (eval t) j
    rw [map_mul, z, mul_zero, hΘ, ArtinGaloisNs82.matrix_det_prod_mem_lem_2, ArtinGaloisNs82.matrix_det_prod_mem_lem_2, map_mul, combinatorics_graph_eq_of_zmod_lem_60, map_mul, combinatorics_graph_eq_of_zmod_lem_60, matrix_linear_eq_of_matrix_det_lem_134] at this
    exact (mul_eq_zero.1 ((mul_eq_zero.1 this).resolve_right (matrix_linear_ne_zero_of_matrix_det_lem_14 _ _))).resolve_left (matrix_linear_ne_zero_of_matrix_det_lem_14 _ _)
  · have := congrArg (eval t) (hc i)
    rwa [map_mul, eval_C] at this
end

variable {f : ArtinGaloisNs82 κ 2} {b : ℕ} {m : ℕ → ℕ} {ι : ℕ → Fin 3 → MatrixLinearNs2040 Ω 1} {q : ℕ → MatrixLinearNs2040 Ω 2} {φ : ℕ → ArtinGaloisNs82 Ω 1}

theorem artin_galois_eq_lem_4302 (h : ArtinGaloisStruct630 f b m ι q φ) (j : ℕ) :
    ArtinGaloisStruct630 f b (fun s => m (j + s)) (fun s => ι (j + s)) (fun s => q (j + s)) fun s => φ (j + s) :=
  ⟨fun _ => h.pr _, fun _ => h.step _⟩

variable [IsAlgClosed Ω]

theorem abs_eq_lem_190 (h : ArtinGaloisStruct630 f b m ι q φ) (n : ℕ) : ArtinGaloisNs1744 (f.pow n) (m 0) (ι 0) (q 0) (m n) (ι n) (q n) (comp φ n) := by
  refine ⟨(h.pr 0).2, (h.pr n).2, ?_⟩
  induction n with
  | zero => exact ⟨1, one_ne_zero, fun t => by
      rw [one_smul, f.abs_eq_lem_822]; exact congrArg _ (_root_.funext fun i => aeval_X t i)⟩
  | succ n ih =>
    obtain ⟨c, c0, e⟩ := ih
    obtain ⟨c', e'⟩ := h.step n
    have k : ∀ s : Fin 2 → Ω, IsConvexMeasureExistsPred2 (ι (n + 1)) ((φ n).matrix_linear_exists_lem_20 s) = c' • f.matrix_linear_exists_lem_20 (IsConvexMeasureExistsPred2 (ι n) s) := fun s => _root_.funext fun i => by
      have := congrArg (aeval s) (e' i)
      rwa [ArtinGaloisNs82.matrix_linear_eq_lem_7390, map_mul, aeval_C, matrix_linear_eq_lem_11338, aeval_map_algebraMap] at this
    refine ⟨c' * c ^ f.d, mul_ne_zero (fun z => ?_) (pow_ne_zero _ c0), fun t => ?_⟩
    · exact (φ n).matrix_linear_ne_zero_lem_514 (one_ne_zero (α := Fin 2 → Ω)) ((h.pr (n + 1)).2.nz _ fun i =>
        (congrFun (k 1) i).trans (by rw [z, zero_smul]; rfl))
    · rw [PolynomialRingsNs1370.comp, ArtinGaloisNs82.matrix_linear_eq_lem_10810, k, e, f.artin_galois_eq_lem_66, smul_smul, ArtinGaloisNs82.matrix_linear_eq_lem_7078, ArtinGaloisNs82.matrix_linear_eq_lem_10810]

theorem mvpoly_poly_matrix_ne_zero_lem_2 [IsAlgClosed κ] (h : ArtinGaloisStruct630 f b m ι q φ) : IsSumExistsPred2 f b (q 0) :=
  ⟨(h.pr 0).2.prime, (sum_eq_lem_32 (h.pr 0).2).1, fun i => ⟨q i, (sum_eq_lem_32 (h.pr i).2).1, (sum_eq_lem_32 (h.pr i).2).2.trans_le (h.pr i).1,
    prime_exists_lem_40 (h.pr 0).2 (MvPolynomial.funext fun t => (matrix_linear_eq_lem_11338 t _).trans ((polynomial_rings_eq_of_mvpoly_poly_lem_64 _ _ _).trans (((abs_eq_lem_190 h i).on t).trans
      (map_zero _).symm)))⟩⟩

theorem artin_galois_eq_of_matrix_det_lem_22 [IsAlgClosed k] [Algebra Ω W] (ρ : k →+* Ω) {L : Matrix (Fin 2) (Fin 2) k} (h : L.det ≠ 0) (s : Fin 2 → W) :
    (complexAnalyticDef_6 ρ (matrix_linear_prop_of_mvpoly_poly_lem_16 L h)).matrix_linear_exists_lem_20 s = L.map ((algebraMap Ω W).comp ρ) *ᵥ s :=
  _root_.funext fun i => by simp [matrix_linear_eq_lem_5950, matrix_linear_prop_of_mvpoly_poly_lem_16, ArtinGaloisNs82.matrix_linear_exists_lem_20, mulVec, dotProduct]

variable [CharZero Ω] [IsAlgClosed W] (artin_galois_prop_of_mvpoly_poly_lem_186 : IsPolynomialRingsNeZeroPred12)
include artin_galois_prop_of_mvpoly_poly_lem_186

theorem artin_galois_eq_lem_668 (e : Ω →ₐ[κ] W) (h : ArtinGaloisStruct630 f b m ι q φ) : ArtinGaloisStruct630 f b m (fun j i => map (e : Ω →+* W) (ι j i))
    (fun j => map (e : Ω →+* W) (q j)) fun j => complexAnalyticDef_6 (e : Ω →+* W) (φ j) :=
  ⟨fun j => ⟨(h.pr j).1, matrix_linear_eq_lem_12088 artin_galois_prop_of_mvpoly_poly_lem_186 _ (h.pr j).2⟩, fun j => (h.step j).elim fun c hc => ⟨e c, fun i => by
    have := congrArg (map (e : Ω →+* W)) (hc i)
    rwa [ArtinGaloisNs82.pull, map_bind₁, map_mul, map_C, map_bind₁, MvPolynomial.map_map, e.comp_algebraMap] at this⟩⟩

theorem sum_eq_lem_20 [IsAlgClosed κ] [IsAlgClosed k] [CharZero k] [CharZero W] [Algebra Ω W] [IsScalarTower κ Ω W] (ρ : k →+* Ω)
    {φ : ℕ → ArtinGaloisNs82 k 1} (h : ArtinGaloisStruct630 f b m ι q fun j => complexAnalyticDef_6 ρ (φ j)) {n : ℕ} {M₀ : Matrix (Fin 2) (Fin 2) Ω} (h0 : M₀.det ≠ 0)
    (h3 : ∀ v ∈ ({![1, 0], ![0, 1], ![1, 1]} : Set (Fin 2 → Ω)), eval (M₀ *ᵥ v) (comp (fun j => complexAnalyticDef_6 ρ (φ j)) n).matrix_linear_eq_lem_128 = 0)
    {w t : Fin 2 → W} (hw : AlgebraicIndependent Ω w) (ht : t = (matrix_linear_prop_of_mvpoly_poly_lem_16 M₀ h0).matrix_linear_exists_lem_20 w) (j : ℕ) :
    ∃ U : Set W, U.Finite ∧ ∀ (Ψ : W →ₐ[κ] W) (a : W), a ≠ 0 → Ψ ∘ IsConvexMeasureExistsPred2 (ι 0) t = a • (f.pow j).matrix_linear_exists_lem_20 (IsConvexMeasureExistsPred2 (ι 0) t) →
      map (algebraMap Ω W) (q 0) ∣ up W (f.pow j) (witt_subspace_eq_lem_6 Ψ (map (algebraMap Ω W) (q 0))) →
      Ψ (w 0 / w 1) ∈ U ∧ ∃ Θ : ArtinGaloisNs82 k 1, Θ.d = (f.pow j).d ∧ ∃ c : W, c ≠ 0 ∧ Ψ ∘ w = c • (complexAnalyticDef_6 ρ Θ).matrix_linear_exists_lem_20 t := by
  obtain ⟨𝓝, fin, h_mem_hyp_1324⟩ := norm ((algebraMap Ω W).comp ρ) (comp (fun s => φ (j + s)) n).matrix_det_deriv_eq_lem_26 (ArtinGaloisNs82.matrix_linear_ne_zero_lem_274 _)
  obtain ⟨y, hy⟩ : ∃ y : Fin 2 → W, y = (complexAnalyticDef_6 ρ (comp φ j)).matrix_linear_exists_lem_20 t := ⟨_, rfl⟩
  refine ⟨_, fin.image fun L => (L.map ((algebraMap Ω W).comp ρ) *ᵥ y) 0 / (L.map ((algebraMap Ω W).comp ρ) *ᵥ y) 1,
    fun Ψ a a0 hx hq => ?_⟩
  have H : ArtinGaloisStruct630 f b m (fun j i => map (algebraMap Ω W) (ι j i)) (fun j => map (algebraMap Ω W) (q j))
    fun j => complexAnalyticDef_6 (algebraMap Ω W) (complexAnalyticDef_6 ρ (φ j)) := artin_galois_eq_lem_668 artin_galois_prop_of_mvpoly_poly_lem_186 (IsScalarTower.toAlgHom κ Ω W) h
  obtain ⟨e, he⟩ : ∃ e, e = (Ψ : W →+* W).comp (algebraMap Ω W) := ⟨_, rfl⟩
  have H' : ArtinGaloisStruct630 f b m (fun j i => map e (ι j i)) (fun j => map e (q j)) fun j => complexAnalyticDef_6 e (complexAnalyticDef_6 ρ (φ j)) :=
    he ▸ artin_galois_eq_lem_668 artin_galois_prop_of_mvpoly_poly_lem_186 (Ψ.comp (IsScalarTower.toAlgHom κ Ω W)) h
  have S := abs_eq_lem_190 H j
  have pi : ∀ j (s : Fin 2 → W), IsConvexMeasureExistsPred2 (fun l => map (algebraMap Ω W) (ι j l)) s = IsConvexMeasureExistsPred2 (ι j) s := fun j s =>
    _root_.funext fun l => aeval_map_algebraMap W s _
  obtain ⟨em, M, hM, e1, matrixDetDef_42, -⟩ := val_mem_lem artin_galois_prop_of_mvpoly_poly_lem_186 (abs_eq_lem_190 (artin_galois_eq_lem_4302 H j) n) (abs_eq_lem_190 H' n) (S.IsAbsExistsPred156 ((h.pr 0).2.hom.2.map e) fun s => by
    have := on S.pr hq s
    rwa [polynomial_rings_eq_of_mvpoly_poly_lem_64, MvPolynomial.map_map, ← he] at this)
  beta_reduce at em e1 matrixDetDef_42
  rw [matrix_linear_prop_of_abs_lem_32, matrix_det_deriv_eq_lem_28, matrix_linear_prop_of_abs_lem_32 (algebraMap Ω W), matrix_linear_prop_of_abs_lem_32 ρ fun s => φ (j + s), matrix_det_deriv_eq_lem_28, matrix_det_deriv_eq_lem_28, MvPolynomial.map_map] at matrixDetDef_42
  have r := fun v core_arithmetic_eq_lem_15176 => matrixDetDef_42 (M₀.map e *ᵥ (e ∘ v)) (Eq.trans (congrArg (eval · _) (_root_.funext (e.map_mulVec M₀ v)).symm)
    ((witt_subspace_eq_lem_746 e _ _).trans ((congrArg e (h3 v core_arithmetic_eq_lem_15176)).trans (map_zero e))))
  obtain ⟨L, l1, convexMeasureDef_642, ν, hν⟩ := h_mem_hyp_1324 (M * M₀.map e) (by
    rw [det_mul, ← e.mapMatrix_apply, ← e.map_det]; exact mul_ne_zero hM ((_root_.map_ne_zero e).2 h0)) (by
    have c : ∀ a b : Ω, e ∘ ![a, b] = ![e a, e b] := fun a b => _root_.funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)
    rintro _ (rfl | rfl | rfl) <;> rw [← mulVec_mulVec]
    · simpa only [c, map_one, map_zero] using r _ (.inl rfl)
    · simpa only [c, map_one, map_zero] using r _ (.inr (.inl rfl))
    · simpa only [c, map_one, map_zero] using r _ (.inr (.inr rfl)))
  obtain ⟨c, c0, hc⟩ := S.app
  have linear_recurrence_eq_lem_486 := hc t
  beta_reduce at linear_recurrence_eq_lem_486
  rw [pi, pi, matrix_linear_prop_of_abs_lem_32, matrix_linear_prop_of_abs_lem_32, matrix_linear_eq_lem_4430, ← hy] at linear_recurrence_eq_lem_486
  have linear_recurrence_eq_lem_500 : IsConvexMeasureExistsPred2 (ι j) (M *ᵥ (Ψ ∘ t)) = Ψ ∘ IsConvexMeasureExistsPred2 (ι 0) t := (pi j _).symm.trans ((e1 _).symm.trans (_root_.funext fun l =>
    (eval_map _ _ _).trans (he ▸ (map_aeval t (Ψ : W →+* W) _).symm)))
  obtain ⟨D, CoreArithmeticNs646, hD⟩ := inj (h.pr j).2
  have yi : AlgebraicIndependent Ω y := hy ▸ matrix_linear_prop_lem_1100 _ (ht ▸ matrix_linear_prop_lem_1100 _ hw)
  obtain ⟨μ, hμ⟩ := matrix_linear_eq_of_matrix_lem_4 (u := y) (v := M *ᵥ (Ψ ∘ t)) (fun z => yi.ne_zero 0 (congrFun z 0)) ((mul_eq_zero.1 (hD W y _ (a / c)
    (div_ne_zero a0 c0) (by rw [linear_recurrence_eq_lem_500, hx, linear_recurrence_eq_lem_486, smul_smul, div_mul_cancel₀ _ c0]))).resolve_left
      fun z => CoreArithmeticNs646 (yi.eq_zero_of_aeval_eq_zero _ z))
  have linear_recurrence_eq_lem_320 : Ψ ∘ t = M₀.map e *ᵥ (Ψ ∘ w) := _root_.funext fun l => by
    rw [ht, mvpoly_poly_exists_of_det_lem, he]; exact (Ψ : W →+* W).map_mulVec _ _ _
  have linear_recurrence_eq_lem_844 : Ψ ∘ w = (ν * μ) • L.map ((algebraMap Ω W).comp ρ) *ᵥ y := by
    rw [mul_smul, ← mulVec_smul _ μ, ← hμ, linear_recurrence_eq_lem_320, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc, ← smul_mulVec, hν, one_mulVec]
  have n0 : ν * μ ≠ 0 := left_ne_zero_of_mul ((congrFun linear_recurrence_eq_lem_844 0).symm.trans_ne ((_root_.map_ne_zero Ψ).2 (hw.ne_zero 0)))
  refine ⟨⟨L, l1, ?_⟩, (comp φ j).matrixLinearDef_6 (matrix_linear_prop_of_mvpoly_poly_lem_16 L convexMeasureDef_642), ?_, _, n0, by rw [abs_eq_lem_1140, ArtinGaloisNs82.matrix_linear_eq_lem_10810, ← hy, artin_galois_eq_of_matrix_det_lem_22, linear_recurrence_eq_lem_844]⟩
  · rw [map_div₀]
    exact (mul_div_mul_left _ _ n0).symm.trans (congrArg₂ (· / ·) (congrFun linear_recurrence_eq_lem_844 0) (congrFun linear_recurrence_eq_lem_844 1)).symm
  · have := (abs_eq_lem_190 h j).deg_ne_lem
    rw [matrix_linear_prop_of_abs_lem_32, show m j = m 0 from em, mul_comm (m 0)] at this
    exact (mul_one _).trans (Nat.eq_of_mul_eq_mul_right (h.pr 0).2.nat_deg_exists_lem_2 this)

end
end ArtinGaloisNs2890.ArtinGaloisNs2390
