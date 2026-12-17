import Proofs.Derivation.DerivationPolyMatrix3

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace aux_sym_6671.aux_sym_67.W.aux_sym_7370
open Polynomial Set Function aux_sym_6671.AuxNs6506 aux_sym_6671.aux_sym_4702
variable {a : aux_sym_3344} {k j : ℕ} {h : a.H} {γ : a.G} {S : aux_sym_7370 a k} {x : S.F} {P : S.R} {κ : Type} {Z : κ → a.H} {V : κ → S.F}
  {π : S.F →+* S.F} {Γ : Subgroup a.G} {e : ℕ} {χ : Finset (κ →₀ ℕ)}

theorem aux_eq_lem_10432 (u : S.aux_sym_3410 (k * j) x h) (f : a.j γ ^ (k * j) * a.π γ h = h) (e : P.1 = monomial j x) : S.aux_sym_1450 γ P = P :=
  Subtype.ext ((S.aux_eq_lem_6440 γ e).trans (by rw [((u.aux_sym_120 γ).eq u).1 f, e]))
theorem coeff_of_subgroup_lem {A : Subgroup a.G} (f : ∀ γ ∈ A, S.aux_sym_1450 γ P = P) (i : ℕ) : a.AuxStruct153 A (k * i) ((S.r P).coeff i) := fun γ m =>
  (((coeff_lem_34 P i).aux_sym_120 γ).eq (coeff_lem_34 P i)).2 (by
    rw [pow_mul, ← coeff_eq_of_poly_ring_hom_lem]; exact congrArg (fun Q : S.R => Q.1.coeff i) (f γ m))
theorem aux_eq_lem_2482 {u : S.F} (h : ∀ i, π (V i) * u = V i) (i l : κ) : π (V i / V l) = V i / V l := by
  by_cases z : u = 0
  · simp [show V l = 0 by rw [← h l, z, mul_zero]]
  rw [map_div₀, ← mul_div_mul_right _ _ z, h, h]
theorem aux_sym_3410.aux_decl_448 {w : ℕ} {y : S.F} {g : a.H} (u : S.aux_sym_3410 w x h) (v : S.aux_sym_3410 w y g) (n : g ≠ 0) : S.ψ (x / y) * S.ι g = S.ι h := by
  rw [u, v, ← mul_assoc, ← map_mul, div_mul_cancel₀ _ (mt v.z.2 n)]
variable (S) in
def aux_decl_14 (y : a.Y) : Subring S.M where
  carrier := {m | ∃ j b g f, S.aux_sym_3410 (k * j) b g ∧ a.ev y g ≠ 0 ∧ m * S.ι g = S.ι f}
  mul_mem' := by
    rintro _ _ ⟨_, _, _, f, u, n, p⟩ ⟨_, _, _, f', v, n', q⟩
    exact ⟨_, _, _, f * f', mul_add k _ _ ▸ u.mul v, by simp [n, n'], by rw [map_mul, map_mul, ← p, ← q]; ring⟩
  add_mem' := by
    rintro _ _ ⟨_, _, g, f, u, n, p⟩ ⟨_, _, g', f', v, n', q⟩
    exact ⟨_, _, _, f * g' + g * f', mul_add k _ _ ▸ u.mul v, by simp [n, n'], by simp only [map_mul, map_add, ← p, ← q]; ring⟩
  one_mem' := ⟨0, 1, 1, 1, by simp [aux_sym_3410], by simp, one_mul _⟩
  zero_mem' := ⟨0, 1, 1, 0, by simp [aux_sym_3410], by simp, by simp⟩
  neg_mem' := by
    rintro _ ⟨_, _, _, f, u, n, p⟩
    exact ⟨_, _, _, -f, u, n, by rw [neg_mul, p, map_neg]⟩
theorem aux_mem_lem_2419 {y : a.Y} {t : Fin a.n → S.M} (h : ∀ b, t b ∈ S.aux_decl_14 y) : S.aux_sym_165 t ∈ S.aux_decl_14 y := by
  rw [AuxStruct23.aux_sym_165, Matrix.det_apply']
  refine sum_mem fun σ _ => mul_mem (intCast_mem _ _) (prod_mem fun b _ => ?_)
  obtain ⟨_, _, g, f, u, n, p⟩ := h b
  refine ⟨_, _, _, a.d (σ b) f * g - f * a.d (σ b) g, mul_add k _ _ ▸ u.mul u, by simp [n], ?_⟩
  simp only [map_mul, map_sub, ← (S.aux_sym_1508 _).2, ← p, (S.aux_sym_1508 _).1.2, Matrix.of_apply, RingHom.id_apply]
  ring
variable (S) in
def AuxStruct4 (y : a.Y) : Subalgebra aux_sym_4014 S.F :=
  { (S.aux_decl_14 y).comap S.ψ with algebraMap_mem' := fun c => ⟨0, 1, 1, _, by simp [aux_sym_3410], by simp, by simpa [aux_sym_3410] using (S.alg_hom_complex_lem_11 c).symm⟩ }
theorem aux_decl_367 {N : Type} [CommRing N] [Algebra aux_sym_4014 N] (y : S.X) (τ : S.R →ₐ[aux_sym_4014] N) (u : ∀ g, ev y g ≠ 0 → IsUnit (τ g)) :
    (∀ c : S.AuxStruct4 y.2, ∃ f g : S.R, ev y g ≠ 0 ∧ C c.1 * g.1 = f.1) ∧
      ∃ θ : S.AuxStruct4 y.2 →ₐ[aux_sym_4014] N, ∀ c (f g : S.R), C c.1 * g.1 = f.1 → θ c * τ g = τ f := by
  have q : ∀ c : S.AuxStruct4 y.2, ∃ f g : S.R, ev y g ≠ 0 ∧ C c.1 * g.1 = f.1 := fun ⟨c, j, b, g, f, v, n, p⟩ =>
    ⟨aux_sym_3410.aux_sym_176 (j := j) (x := c * b) (h := f) (by rw [aux_sym_3410, ← p, v, map_mul, mul_assoc]), v.aux_sym_176, (aux_eq_lem_13738 v rfl y).trans_ne
      (mul_ne_zero n (pow_ne_zero _ y.1.ne_zero)), C_mul_monomial⟩
  obtain ⟨θ, t⟩ := aux_lem_5210 (i := S.R.val.toRingHom) Subtype.val_injective (C.comp (S.AuxStruct4 y.2).val.toRingHom) τ.toRingHom
    fun c => (q c).imp fun f => .imp fun g w => ⟨u g w.1, w.2⟩
  exact ⟨q, ⟨θ, fun c => by simpa using t (algebraMap aux_sym_4014 _ c) (algebraMap aux_sym_4014 _ c) 1 (mul_one _)⟩, t⟩
theorem aux_lem_14018 (r : ∀ i, S.aux_sym_3410 (k * 1) (V i) (Z i)) {I : Fin (a.n + 1) → κ} (n : Z (I 0) ≠ 0) : S.aux_sym_3410 (k * (k * (a.n + 1) + 1))
    (V (I 0) ^ (k * (a.n + 1)) * S.aux_decl_179 (fun b => V (I b.succ) / V (I 0)) ^ k) (a.aux_decl_357 (Z ∘ I) ^ k) := by
  rw [aux_sym_3410, map_pow, S.aux_eq_lem_2726 (f := Z ∘ I) n fun i => (r (I i)).aux_decl_448 (r _) n, S.aux_eq_lem_6924, comp_apply, r, map_mul, map_pow, map_pow]
  ring
theorem aux_sym_8814 (r : ∀ i, S.aux_sym_3410 (k * 1) (V i) (Z i)) (y : S.X) {I : Fin (a.n + 1) → κ} (n : a.ev y.2 (Z (I 0)) ≠ 0)
    (n' : a.ev y.2 (a.aux_decl_357 (Z ∘ I)) ≠ 0) : ∃! τ : S.R →ₐ[aux_sym_4014] MvPowerSeries (Fin a.n) ℂ,
      (∀ f, MvPowerSeries.constantCoeff (τ f) = ev y f) ∧ τ (r (I 0)).aux_sym_176 = .C (ev y (r (I 0)).aux_sym_176) ∧
        ∀ b, τ (r (I b.succ)).aux_sym_176 = .C (ev y (r (I b.succ)).aux_sym_176) + .X b := by
  have z0 : Z (I 0) ≠ 0 := fun z => n (by rw [z, map_zero])
  have v0 := mt (r _).z.2 z0
  have w := S.aux_eq_lem_2726 (f := Z ∘ I) z0 fun i => (r (I i)).aux_decl_448 (r _) z0
  have o := right_ne_zero_of_mul (w.symm.trans_ne (S.aux_sym_82 fun z => n' (by rw [z, map_zero])))
  obtain ⟨D, co⟩ := S.aux_sym_271 S.cof o
  have m : ∀ {j x h}, S.aux_sym_3410 (k * j) x h → x / V (I 0) ^ j ∈ S.AuxStruct4 y.2 := fun {j} _ _ u =>
    have := (mul_one k ▸ r (I 0) :).pow j
    ⟨j, _, _, _, this, by simp [n], u.aux_decl_448 this (pow_ne_zero _ z0)⟩
  have h1 := fun b : Fin a.n => (pow_one (V (I 0)) ▸ m (r (I b.succ)) :)
  have s0 := (aux_eq_lem_13738 (P := (r (I 0)).aux_sym_176) (r _) rfl y).trans_ne (mul_ne_zero n (pow_ne_zero _ y.1.ne_zero))
  have e1 : ∀ b : Fin a.n, C (V (I b.succ) / V (I 0)) * (r (I 0)).aux_sym_176.1 = (r (I b.succ)).aux_sym_176.1 := fun b =>
    C_mul_monomial.trans (congrArg _ (div_mul_cancel₀ _ v0))
  have e2 : ∀ {j x h} (u : S.aux_sym_3410 (k * j) x h), C (x / V (I 0) ^ j) * ((r (I 0)).aux_sym_176 ^ j).1 = u.aux_sym_176.1 := fun u => by
    simp [aux_sym_3410.aux_sym_176, monomial_pow, C_mul_monomial, v0]
  obtain ⟨q, ε, hε⟩ := aux_decl_367 y (ev y) fun _ => Ne.isUnit
  obtain ⟨θ, ⟨t0, t1, t2⟩, un⟩ := co.ring_hom_alg_hom_eq_of_subalgebra_lem (S.AuxStruct4 y.2) h1 (fun b c u => by
    have := co.det (δ := fun p y => S.δ p (S.ψ y)) (fun p => ⟨by simp [(S.aux_sym_1508 p).1.1], by simp [(S.aux_sym_1508 p).1.2]⟩) S.ψ.injective
      (update (fun b => V (I b.succ) / V (I 0)) b c)
    rw [show (Matrix.of fun p l => D p (update (fun b => V (I b.succ) / V (I 0)) b c l)) =
      (1 : Matrix _ _ _).updateCol b fun p => D p c from Matrix.ext fun p l => by
        simp only [Matrix.of_apply, update_apply, Matrix.updateCol_apply, apply_ite (D p), co.dt, Matrix.one_apply, eq_comm],
      ← Matrix.cramer_apply, Matrix.cramer_one] at this
    obtain ⟨l, hl⟩ := Nat.exists_eq_add_one.2 S.aux_sym_344.1
    refine (congrArg (· ∈ S.aux_decl_14 y.2) ((inv_mul_eq_iff_eq_mul₀ o).2 this)).mp (mul_mem ⟨_, _, _, Z (I 0) ^ (a.n + 1) *
      a.aux_decl_357 (Z ∘ I) ^ l, aux_lem_14018 r z0, by simp [n'], ?_⟩ (aux_mem_lem_2419 fun i => ?_))
    · rw [inv_mul_eq_iff_eq_mul₀ o, congrArg (a.aux_decl_357 (Z ∘ I) ^ ·) hl, pow_succ', map_mul, w, map_mul, map_pow _ (Z _), comp_apply]
      ring
    · rw [update_apply]
      split_ifs
      exacts [u, h1 i]) ε (inv_ne_zero s0)
  have key : ∀ τ : S.R →ₐ[aux_sym_4014] MvPowerSeries (Fin a.n) ℂ, (∀ f, MvPowerSeries.constantCoeff (τ f) = ev y f) ∧
      τ (r (I 0)).aux_sym_176 = .C (ev y (r (I 0)).aux_sym_176) ∧ (∀ b, τ (r (I b.succ)).aux_sym_176 = .C (ev y (r (I b.succ)).aux_sym_176) + .X b) →
      ∀ {j x h} (u : S.aux_sym_3410 (k * j) x h), τ u.aux_sym_176 = θ ⟨_, m u⟩ * .C (ev y (r (I 0)).aux_sym_176) ^ j := fun τ ⟨p1, p2, aux_sym_838⟩ _ _ _ u => by
    obtain ⟨-, θ', t⟩ := aux_decl_367 y τ fun g n => MvPowerSeries.isUnit_iff_constantCoeff.2 ((p1 g).trans_ne n).isUnit
    rw [← t ⟨_, m u⟩ _ _ (e2 u), map_pow, p2, ← un θ'.toRingHom ⟨fun c => (θ'.commutes c).trans
      (show algebraMap ℂ _ c.1 = _ from MvPowerSeries.algebraMap_apply), fun c => (q c).elim fun f ⟨g, n, e⟩ => mul_right_cancel₀ n (by
      rw [hε c f g e, ← p1, ← p1, ← map_mul, ← t c f g e]; rfl), fun b => (s0.isUnit.map MvPowerSeries.C).mul_right_cancel (by
      rw [add_mul, mul_right_comm, ← map_mul, ← map_mul, hε ⟨_, h1 b⟩ _ _ (e1 b), inv_mul_cancel₀ s0, map_one, one_mul, ← aux_sym_838,
        ← p2, ← t ⟨_, h1 b⟩ _ _ (e1 b)]; rfl)⟩]
    rfl
  refine existsUnique_of_exists_of_unique ?_ fun τ τ' u v => AlgHom.ext fun f => by
    rw [aux_eq_lem_2432 f, map_sum, map_sum]
    exact Finset.sum_congr rfl fun i _ => (key τ u _).trans (key τ' v _).symm
  have aux_sym_7974 := map_injective (S.AuxStruct4 y.2).val.toRingHom Subtype.val_injective
  obtain ⟨μ, hμ⟩ := aux_sym_111 (α := mapRingHom (S.AuxStruct4 y.2).val.toRingHom) aux_sym_7974 ((aux_sym_43 (.id _) (V (I 0))⁻¹).comp S.R.val.toRingHom) fun P =>
    (lifts_iff_coeff_lifts _).2 fun i => ⟨⟨_, m (coeff_lem_34 P i)⟩, ((coeff_eq_of_poly_ring_hom_lem _ _ _ _).trans (by rw [inv_pow, ← div_eq_mul_inv]; rfl)).symm⟩
  obtain ⟨τ, p⟩ : ∃ τ : S.R →+* MvPowerSeries (Fin a.n) ℂ, ∀ {j x h} (u : S.aux_sym_3410 (k * j) x h),
      τ u.aux_sym_176 = θ ⟨_, m u⟩ * .C (ev y (r (I 0)).aux_sym_176) ^ j :=
    ⟨(eval₂RingHom θ (.C (ev y (r (I 0)).aux_sym_176))).comp μ, fun {j} _ _ u => (congrArg (eval₂ _ _) (show μ u.aux_sym_176 =
      monomial j ⟨_, m u⟩ from aux_sym_7974 ((hμ _).trans ((eq_of_ring_hom_lem_139 _ _ _ _).trans (by simp [div_eq_mul_inv]))))).trans
        (eval₂_monomial _ _)⟩
  refine ⟨⟨τ, fun c => (p (S.alg_hom_complex_lem_11 c)).trans ?_⟩, fun f => ?_, (p _).trans ?_, fun b => (p _).trans ?_⟩
  · rw [pow_zero (MvPowerSeries.C _), mul_one]
    exact (congrArg θ (Subtype.ext (by simp))).trans ((t0 c).trans (MvPowerSeries.algebraMap_apply (R := ℂ)).symm)
  · rw [aux_eq_lem_2432 f, map_sum, map_sum, map_sum]
    exact Finset.sum_congr rfl fun i _ => (congrArg _ (p _)).trans (by simp [t1, ← hε ⟨_, m (coeff_lem_34 f i)⟩ _ _ (e2 _)])
  · rw [show (⟨_, m (r (I 0))⟩ : S.AuxStruct4 y.2) = 1 from Subtype.ext (by simp [v0]), map_one, one_mul, pow_one]
  · rw [show (⟨_, m (r (I b.succ))⟩ : S.AuxStruct4 y.2) = ⟨_, h1 b⟩ from Subtype.ext (by simp), t2, pow_one, add_mul, mul_right_comm,
      ← map_mul, ← map_mul, hε ⟨_, h1 b⟩ _ _ (e1 b), inv_mul_cancel₀ s0, map_one, one_mul]

variable [Fintype κ]
theorem mvpoly_aeval_eq_lem_29 (r : ∀ i, S.aux_sym_3410 (k * 1) (V i) (Z i)) {Q : MvPolynomial κ aux_sym_4014} (q : Q.IsHomogeneous j) :
    (MvPolynomial.aeval (fun i => (r i).aux_sym_176) Q).1 = monomial j (MvPolynomial.aeval V Q) := by
  rw [← C_mul_X_pow_eq_monomial, show C (MvPolynomial.aeval V Q) = _ from MvPolynomial.comp_aeval_apply V CAlgHom Q, ← aeval_eq_of_mvpoly_lem_43 q]
  exact (MvPolynomial.comp_aeval_apply _ S.R.val Q).trans (congrArg (MvPolynomial.aeval · Q)
    (funext fun i => C_mul_X_eq_monomial.symm))
theorem mvpoly_aeval_eq_of_linear_map_lem (r : ∀ i, S.aux_sym_3410 (k * 1) (V i) (Z i)) {Q : MvPolynomial κ ℂ} (q : Q.IsHomogeneous j)
    (u : S.aux_sym_3410 (k * j) x (MvPolynomial.aeval Z Q)) (Λ : ℂ →ₗ[aux_sym_4014] aux_sym_4014) : MvPolynomial.aeval V (aux_decl_138 Λ Q) = Λ 1 • x := by
  obtain ⟨L, l⟩ := S.aux_decl_188 Λ
  rw [aux_sym_3410, aeval_eq_of_mvpoly_complex_lem_14 r q, mul_one, mul_left_inj' (pow_ne_zero _ S.aux_sym_3848.1)] at u
  rw [← l.aux_decl_338, u, ← l, map_one, one_mul]
variable (Γ Z V e χ) in
structure aux_sym_1090 : Prop where
  re : ∀ i, S.aux_sym_3410 (k * 1) (V i) (Z i)
  op : Γ ∈ a.Op ∧ ∀ A ∈ a.Op, A.relIndex Γ ≠ 0
  aux_sym_4243 : ∀ i, a.AuxStruct153 Γ (k * 1) (Z i)
  full : ∀ j f, a.AuxStruct153 Γ (k * j) f → ∃ P : MvPolynomial κ ℂ, P.IsHomogeneous j ∧ f = MvPolynomial.aeval Z P
  free : ∀ g ∈ Γ, ∀ y : a.Y, g • y = y → g = 1
  aux_sym_6886 : ∀ A ≤ Γ, ∀ y y' : a.Y, (∀ g ∈ A, y' ≠ g • y) → ∃ i f, a.AuxStruct153 A i f ∧ a.ev y' f ≠ 0 ∧ a.ev y f = 0
  wz : ∀ y, ∃ I, a.ev y (Z (I 0)) ≠ 0 ∧ a.ev y (a.aux_decl_357 (Z ∘ I)) ≠ 0
  aux_sym_9719 : 0 < e ∧ ∀ c ∈ χ, c.degree = e
  p1 : ∀ y, ∃ c ∈ χ, ∀ i ∈ c.support, a.ev y (Z i) ≠ 0
  p2 : ∀ w : κ → ℂ, (∃ c ∈ χ, ∀ i ∈ c.support, w i ≠ 0) → (∀ j (P : MvPolynomial κ ℂ), P.IsHomogeneous j →
    MvPolynomial.aeval Z P = 0 → MvPolynomial.aeval w P = 0) → ∃ y : S.X, ∀ i, w i = a.ev y.2 (Z i) * y.1.1 ^ 1
namespace aux_sym_1090
variable (m : aux_sym_1090 Z V Γ e χ)
include m
theorem aux_sym_35 (g : γ ∈ Γ) (i : κ) : S.aux_sym_1450 γ (m.re i).aux_sym_176 = (m.re i).aux_sym_176 := aux_eq_lem_10432 (m.re i) (m.aux_sym_4243 i γ g) rfl
theorem aux_sym_4144 (f : S.R) : (∀ γ ∈ Γ, S.aux_sym_1450 γ f = f) ↔ f ∈ Algebra.adjoin aux_sym_4014 (range fun i => (m.re i).aux_sym_176) := by
  refine ⟨fun u => ?_, fun u γ g => Algebra.adjoin_le (S := AlgHom.equalizer (S.aux_sym_1450 γ).toAlgHom (.id _ _))
    (range_subset_iff.2 (m.aux_sym_35 g)) u⟩
  obtain ⟨Λ, l⟩ := (Algebra.linearMap aux_sym_4014 ℂ).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 (algebraMap aux_sym_4014 ℂ).injective)
  rw [aux_eq_lem_2432 f]
  refine sum_mem fun i _ => (m.full i _ (coeff_of_subgroup_lem u i)).elim fun Q q => aux_lem_16176.2 ⟨aux_decl_138 Λ Q, Subtype.ext ?_⟩
  rw [mvpoly_aeval_eq_lem_29 m.re (aux_lem_15153 Λ q.1), mvpoly_aeval_eq_of_linear_map_lem m.re q.1 (q.2 ▸ coeff_lem_34 f i), show Λ 1 = 1 from LinearMap.congr_fun l 1, one_smul]
  rfl
theorem aux_decl_321 {A : Subgroup a.G} (o : A ∈ a.Op) (l : A ≤ Γ) (y y' : S.X) (u : ∀ f, (∀ γ ∈ A, S.aux_sym_1450 γ f = f) → ev y' f = ev y f) :
    ∃ g ∈ A, y' = g • y := by
  obtain ⟨g, b, p⟩ : ∃ g ∈ A, y'.2 = g • y.2 := by_contra fun n => by
    obtain ⟨i, f, f1, f2, aux_sym_2616⟩ := m.aux_sym_6886 A l _ _ fun g b p => n ⟨g, b, p⟩
    obtain ⟨_, c, x, h, q, w⟩ := S.aux_lem_6962 o (mul_comm i k ▸ aux_sym_7250 f1 k)
    have : ∀ y : S.X, a.ev y.2 f ^ k * y.1.1 ^ i = ∑ l, c l * ev y (q l).1.aux_sym_176 := fun y => by
      simp only [← map_pow, w, map_sum, map_smul, smul_eq_mul, Finset.sum_mul, mul_assoc, fun l => aux_eq_lem_13738 (q l).1
        (P := (q l).1.aux_sym_176) rfl y]
    refine mul_ne_zero (pow_ne_zero k f2) (pow_ne_zero i y'.1.ne_zero) ?_
    rw [this, Finset.sum_congr rfl fun l _ => congrArg _ (u _ fun γ g => Subtype.ext ((S.aux_eq_lem_6440 γ rfl).trans
      (congrArg _ ((q l).2 γ g)))), ← this, aux_sym_2616, zero_pow S.aux_sym_344.1.ne', zero_mul]
  obtain ⟨I, n, -⟩ := m.wz y'.2
  have := (u _ fun γ g => m.aux_sym_35 (l g) (I 0)).trans (S.aux_sym_2867 g _ y).symm
  rw [m.aux_sym_35 (l b), aux_eq_lem_13738 (m.re _) rfl, aux_eq_lem_13738 (m.re _) rfl, pow_one, pow_one] at this
  exact ⟨g, b, Prod.ext (Units.ext (mul_left_cancel₀ n (this.trans (congrArg (a.ev · _ * _) p.symm)))) p⟩
theorem aux_sym_8060 (w : κ → ℂ) : (∃ y, w = fun i => ev y (m.re i).aux_sym_176) ↔ (∃ c ∈ χ, ∀ i ∈ c.support, w i ≠ 0) ∧
    ∀ P : MvPolynomial κ aux_sym_4014, MvPolynomial.aeval (fun i => (m.re i).aux_sym_176) P = 0 → MvPolynomial.aeval w P = 0 := by
  refine ⟨?_, fun ⟨c, u⟩ => (m.p2 w c fun j P p z => by_contra fun n => (linear_map_aeval_ne_zero_of_mvpoly_lem n).elim fun Λ t => t (u _ (Subtype.ext ?_))).imp
    fun y t => funext fun i => (t i).trans (aux_eq_lem_13738 (m.re i) rfl y).symm⟩
  · rintro ⟨y, rfl⟩
    exact ⟨(m.p1 y.2).imp fun c u => ⟨u.1, fun i v => (aux_eq_lem_13738 (m.re i) rfl y).trans_ne (mul_ne_zero (u.2 i v)
      (pow_ne_zero _ y.1.ne_zero))⟩, fun P p => (MvPolynomial.comp_aeval_apply _ (ev y) P).symm.trans (by rw [p, map_zero])⟩
  · rw [mvpoly_aeval_eq_lem_29 m.re (aux_lem_15153 Λ p), mvpoly_aeval_eq_of_linear_map_lem m.re p (x := 0) (by simp [aux_sym_3410, z]), smul_zero, map_zero]
    rfl
theorem aux_exists_lem_183 (I : Fin (a.n + 1) → κ) : ∃ h, S.aux_sym_3410 (k * (k * (a.n + 1) + 1))
    (V (I 0) ^ (k * (a.n + 1)) * S.aux_decl_179 (fun b => V (I b.succ) / V (I 0)) ^ k) h := by
  by_cases z : Z (I 0) = 0
  exacts [⟨0, by simp [aux_sym_3410, (m.re _).z.1 z, S.aux_sym_344.1.ne']⟩, ⟨_, aux_lem_14018 m.re z⟩]
theorem aux_eq_lem_5496 (I : Fin (a.n + 1) → κ) (g : γ ∈ Γ) : S.aux_sym_1450 γ (m.aux_exists_lem_183 I).choose_spec.aux_sym_176 = (m.aux_exists_lem_183 I).choose_spec.aux_sym_176 := by
  have u := fun i => (((m.re i).aux_sym_120 γ).eq (m.re i)).1 (m.aux_sym_4243 i γ g)
  have := S.eq_of_ring_hom_lem_212 (S.π γ) fun b => V (I b.succ) / V (I 0)
  simp only [aux_eq_lem_2482 u] at this
  refine Subtype.ext ((S.aux_eq_lem_6440 γ rfl).trans (congrArg _ (Eq.trans ?_ (congrArg₂ (· ^ _ * · ^ k) (u (I 0)) this.symm))))
  simp only [map_mul, map_pow]
  ring
def aux_sym_5355 : S.T.aux_sym_6412 where
  κ := κ
  z i := (m.re i).aux_sym_176
  aux_sym_7014 i := aux_sym_92.2 ⟨_, _, m.re i, rfl⟩
  Γ := Γ
  op := m.op
  full := m.aux_sym_4144
  free g b x _ h := m.free g b x.2 (congrArg Prod.snd h)
  sep _ := m.aux_decl_321
  e := e
  χ := χ
  aux_sym_9719 := m.aux_sym_9719
  aux_sym_8060 := m.aux_sym_8060
  J I := (m.aux_exists_lem_183 I).choose_spec.aux_sym_176
  jac I t h := by
    obtain rfl : t = fun b => V (I b.succ) / V (I 0) := funext fun b => (S.e.comp C).injective ((h b).trans (S.aux_eq_lem_13749 1 _ _))
    refine Eq.trans ?_ (congrArg (S.e (monomial 1 (V (I 0))) ^ (k * (a.n + 1)) * ·) (S.aux_sym_10069 _).symm)
    simp only [← map_pow, ← map_mul, monomial_pow, monomial_mul_monomial, one_mul]
    rfl
  aux_sym_4195 I _ := m.aux_eq_lem_5496 I
  aux_sym_8220 y := (m.wz y.2).imp fun I n => ⟨(map_mul (ev y) _ _).trans_ne (mul_ne_zero ((aux_eq_lem_13738 (m.re _) rfl y).trans_ne
    (mul_ne_zero n.1 (pow_ne_zero _ y.1.ne_zero))) ((aux_eq_lem_13738 (aux_lem_14018 m.re fun z => n.1 (by rw [z, map_zero])) rfl y).trans_ne
    (mul_ne_zero (by simp [n.2]) (pow_ne_zero _ y.1.ne_zero)))), aux_sym_8814 m.re y n.1 n.2⟩
theorem aux_eq_lem_12802 : m.aux_sym_5355.e = e := rfl
end aux_sym_1090

end aux_sym_6671.aux_sym_67.W.aux_sym_7370
