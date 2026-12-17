import Proofs.IntermediateField.IntermediateFieldMvpolyPolyEqZero2
import Proofs.IntermediateField.IntermediateFieldValuationMvpoly11
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_10004.AuxNs3998
open MvPolynomial IntermediateField AuxNs Matrix
open aux_sym_10583 (aux_sym_138 aux_sym_79 aux_sym_407 Over auxDef_1495)
noncomputable section
open aux_sym_10583.AuxNs406 (aux_sym_17 poly_alg_hom_eq_of_mvpoly_lem_4 poly_alg_hom_le_of_mvpoly_lem_7)
variable {κ Ω : Type} [Field κ] [Field Ω] [Algebra κ Ω] {O : ValuationSubring Ω} {a a' : Ω} {c c' : κ}

def aux_sym_7106 (O : ValuationSubring Ω) (a : Ω) (c : κ) : Prop := O.valuation (a - algebraMap κ Ω c) < 1

theorem aux_lem_8863 (O : ValuationSubring Ω) (c : κ) : aux_sym_7106 O (algebraMap κ Ω c) c := by simp [aux_sym_7106]
theorem aux_lem_33101 : aux_sym_7106 O a (0 : κ) ↔ O.valuation a < 1 := by simp [aux_sym_7106]
theorem aux_sym_7106.add (h : aux_sym_7106 O a c) (h' : aux_sym_7106 O a' c') : aux_sym_7106 O (a + a') (c + c') := by
  rw [aux_sym_7106, map_add (algebraMap κ Ω), add_sub_add_comm]; exact O.valuation.map_add_lt h h'
theorem aux_sym_7106.aux_sym_60 (h : aux_sym_7106 O a c) (h' : aux_sym_7106 O a' c') : aux_sym_7106 O (a - a') (c - c') := by
  rw [aux_sym_7106, map_sub (algebraMap κ Ω), sub_sub_sub_comm]; exact O.valuation.map_sub_lt h h'
theorem aux_sym_7106.mul (hO : Over κ O) (h : aux_sym_7106 O a c) (h' : aux_sym_7106 O a' c') : aux_sym_7106 O (a * a') (c * c') := by
  have h1 := fun c => (O.valuation_le_one_iff _).2 (hO c)
  have h2 : O.valuation a ≤ 1 := by simpa using O.valuation.map_add_le h.le (h1 c)
  rw [aux_sym_7106, map_mul (algebraMap κ Ω), show a * a' - algebraMap κ Ω c * algebraMap κ Ω c' =
    a * (a' - algebraMap κ Ω c') + algebraMap κ Ω c' * (a - algebraMap κ Ω c) by ring]
  refine O.valuation.map_add_lt ?_ ?_ <;> rw [map_mul]
  exacts [(mul_le_of_le_one_left' h2).trans_lt h', (mul_le_of_le_one_left' (h1 c')).trans_lt h]
theorem aux_sym_7106.aux_sym_303 (hO : Over κ O) (h : aux_sym_7106 O a c) (hc : c ≠ 0) : O.valuation a = 1 := by
  have h1 : O.valuation (algebraMap κ Ω c) = 1 := le_antisymm ((O.valuation_le_one_iff _).2 (hO c)) (by
    have := (O.valuation_le_one_iff _).2 (hO c⁻¹)
    rwa [map_inv₀, map_inv₀, inv_le_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 ((map_ne_zero _).2 hc)))] at this)
  exact (O.valuation.map_eq_of_sub_lt (lt_of_lt_of_eq h h1.symm)).trans h1
theorem aeval_of_mvpoly_lem_52 {σ : Type} (hO : Over κ O) {Y : σ → Ω} {y : σ → κ} (h : ∀ i, aux_sym_7106 O (Y i) (y i)) (P : MvPolynomial σ κ) :
    aux_sym_7106 O (aeval Y P) (aeval y P) := by
  induction P using MvPolynomial.induction_on with
  | C c => rw [aeval_C, aeval_C]; exact aux_lem_8863 O c
  | add P Q hP hQ => rw [map_add, map_add]; exact hP.add hQ
  | mul_X P i hP => rw [map_mul, map_mul, aeval_X, aeval_X]; exact hP.mul hO (h i)
theorem mvpoly_aeval_eq_lem_17 {σ : Type} [Fintype σ] (hO : Over κ O) {Y Y' : σ → Ω} {y : σ → κ} (h : ∀ i, aux_sym_7106 O (Y i) (y i))
    (h' : ∀ i, aux_sym_7106 O (Y' i) (y i)) (P : MvPolynomial σ κ) : ∃ g : σ → Ω, aeval Y' P - aeval Y P = ∑ j, g j * (Y' j - Y j) ∧
      ∀ j, aux_sym_7106 O (g j) (aeval y (pderiv j P)) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C c => exact ⟨0, by simp, fun j => by simp [aux_sym_7106]⟩
  | add P Q hP hQ =>
    obtain ⟨g, e, n⟩ := hP
    obtain ⟨g', e', n'⟩ := hQ
    refine ⟨g + g', ?_, fun j => by rw [map_add, map_add]; exact (n j).add (n' j)⟩
    simp only [map_add, Pi.add_apply, add_mul, Finset.sum_add_distrib, ← e, ← e']
    ring
  | mul_X P i hP =>
    obtain ⟨g, e, n⟩ := hP
    refine ⟨fun j => aeval Y P * aeval Y (pderiv j (X i : MvPolynomial σ κ)) + Y' i * g j, ?_, fun j => ?_⟩
    · simp only [map_mul, aeval_X, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum, ← e]
      rw [Finset.sum_eq_single i (fun j _ hj => by rw [pderiv_X_of_ne hj.symm, map_zero, zero_mul]) (by simp),
        pderiv_X_self, map_one]
      ring
    · rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, aeval_X]
      exact ((aeval_of_mvpoly_lem_52 hO h P).mul hO (aeval_of_mvpoly_lem_52 hO h _)).add ((h' i).mul hO (n j))

theorem aux_lem_23796 [IsAlgClosed Ω] (h : Polynomial Ω) {ζ : Ω} (hζ : O.valuation ζ ≤ 1)
    (h0 : O.valuation (h.eval 0) < O.valuation (h.eval ζ)) : ∃ z, O.valuation z < 1 ∧ h.eval z = 0 := by
  by_contra hn
  refine h0.not_ge ?_
  rw [(IsAlgClosed.splits h).eval_eq_prod_roots, (IsAlgClosed.splits h).eval_eq_prod_roots, map_mul, map_mul,
    map_multiset_prod, map_multiset_prod, Multiset.map_map, Multiset.map_map]
  refine mul_le_mul_right (Multiset.prod_map_le_prod_map₀ _ _ (fun _ _ => zero_le) fun z hz => ?_) _
  have : 1 ≤ O.valuation z := not_lt.1 fun h' => hn ⟨z, h', Polynomial.isRoot_of_mem_roots hz⟩
  simpa using O.valuation.map_sub_le (hζ.trans this) le_rfl

theorem aux_eq_lem_4401 {u v : Fin 2 → Ω} (hu : u ≠ 0) (h : v 0 * u 1 - v 1 * u 0 = 0) : ∃ ν : Ω, v = ν • u := by
  obtain ⟨k, hk⟩ := Function.ne_iff.1 hu
  refine ⟨v k / u k, funext fun i => ?_⟩
  rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hk]
  clear hk
  revert k i
  exact Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨rfl, (sub_eq_zero.1 h).symm⟩, Fin.forall_fin_two.2 ⟨sub_eq_zero.1 h, rfl⟩⟩

theorem aux_lem_28913 (κ : Type) [Field κ] : ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra κ Ω) (_ : IsAlgClosed Ω)
    (O : ValuationSubring Ω) (ε : Ω), Over κ O ∧ O.valuation ε < 1 ∧ Transcendental κ ε := by
  have hi := (algebraicIndependent_X Unit κ).map' (f := (IsScalarTower.toAlgHom κ (FractionRing (MvPolynomial Unit κ))
    (AlgebraicClosure (FractionRing (MvPolynomial Unit κ)))).comp (IsScalarTower.toAlgHom κ (MvPolynomial Unit κ) _))
    ((RingHom.injective (algebraMap (FractionRing (MvPolynomial Unit κ)) _)).comp (IsFractionRing.injective _ _))
  obtain ⟨y, hi⟩ : ∃ y : Unit → AlgebraicClosure (FractionRing (MvPolynomial Unit κ)), AlgebraicIndependent κ y :=
    ⟨_, hi⟩
  obtain ⟨O, hO⟩ := aux_sym_10583.D.aux_sym_2728 y (RingHom.ker_isPrime (eval (0 : Unit → κ)))
    fun P hP => hi.eq_zero_of_aeval_eq_zero P hP ▸ zero_mem _
  exact ⟨_, _, _, inferInstance, O, y (), hO.1, by simpa using (hO.2.2 (X ())).1 (by simp), hi.transcendental ()⟩

variable [IsAlgClosed κ] {m : ℕ} {ι : Fin 3 → aux_sym_7951 κ 1} {q : aux_sym_7951 κ 2}

theorem ne_zero_of_eval_lem_5 [IsAlgClosed Ω] (hO : Over κ O) (f : aux_sym_328 κ 2) {Y Y' : Fin 3 → Ω} {y : Fin 3 → κ} (h : ∀ i, aux_sym_7106 O (Y i) (y i))
    (h' : ∀ i, aux_sym_7106 O (Y' i) (y i)) (aux_sym_3129 : y ≠ 0) (hj : eval y f.aux_sym_211 ≠ 0) {l : Ω} (hl : f.aux_sym_387 Y' = l • f.aux_sym_387 Y) :
    ∃ μ : Ω, μ ≠ 0 ∧ Y' = μ • Y := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 (f.aux_ne_zero_lem_715 aux_sym_3129)
  have h1 := (aeval_of_mvpoly_lem_52 hO h' (f.F i)).aux_sym_60 (aeval_of_mvpoly_lem_52 hO h (f.F i))
  rw [sub_self, aux_lem_33101, show aeval Y' (f.F i) = l * aeval Y (f.F i) from congrFun hl i, ← sub_one_mul, map_mul,
    (aeval_of_mvpoly_lem_52 hO h (f.F i)).aux_sym_303 hO hi, mul_one] at h1
  have h2 : O.valuation l = 1 := aux_sym_7106.aux_sym_303 (c := 1) hO (by rwa [aux_sym_7106, map_one]) one_ne_zero
  obtain ⟨z, aux_sym_7014, aux_sym_619⟩ := aux_lem_23796 (O := O) ((1 + Polynomial.X) ^ f.d - Polynomial.C l) (ζ := -1) (by simp) (by
    simpa [zero_pow f.d_pos.ne', h2, O.valuation.map_sub_swap 1 l] using h1)
  have h3 : aux_sym_7106 O (1 + z) (1 : κ) := by simpa [aux_sym_7106] using aux_sym_7014
  have h4 : f.aux_sym_387 ((1 + z) • Y) = f.aux_sym_387 Y' := by
    rw [f.aux_eq_lem_140, hl, show (1 + z) ^ f.d = l by simpa [sub_eq_zero] using aux_sym_619]
  choose g e n using fun i => mvpoly_aeval_eq_lem_17 hO (Y := (1 + z) • Y) (fun i => by simpa using h3.mul hO (h i)) h' (f.F i)
  have h5 : aux_sym_7106 O (Matrix.of g).det (eval y f.aux_sym_211) := by
    rw [aux_sym_328.aux_sym_211, RingHom.map_det, Matrix.det_fin_three, Matrix.det_fin_three]
    have aux_sym_9946 := fun i j k => ((n 0 i).mul hO (n 1 j)).mul hO (n 2 k)
    exact (((((aux_sym_9946 0 1 2).aux_sym_60 (aux_sym_9946 0 2 1)).aux_sym_60 (aux_sym_9946 1 0 2)).add (aux_sym_9946 1 2 0)).add (aux_sym_9946 2 0 1)).aux_sym_60 (aux_sym_9946 2 1 0)
  exact ⟨1 + z, fun e => by simpa [e] using h3.aux_sym_303 hO one_ne_zero, sub_eq_zero.1 (Matrix.eq_zero_of_mulVec_eq_zero
    (show (Matrix.of g).det ≠ 0 from fun e => by simpa [e] using h5.aux_sym_303 hO hj) (funext fun i => (e i).symm.trans (sub_eq_zero.2 (congrFun h4 i).symm)))⟩

theorem aux_sym_7730.aux_decl_107 (h : aux_sym_7730 m ι q) (f : aux_sym_328 κ 2) (φ : aux_sym_328 κ 1) (ι' : Fin 3 → aux_sym_7951 κ 1) (m' : ℕ) (c : κ)
    (hι : ∀ i, (ι' i).IsHomogeneous m') (hc : c ≠ 0) (hs : ∀ i, φ.pull (ι' i) = C c * bind₁ ι (f.F i)) (t t' : Fin 2 → κ)
    (a a' : κ) (h1 : φ.aux_sym_387 t' = a • φ.aux_sym_387 t) (h2 : aux_sym_283 ι t' = a' • aux_sym_283 ι t) (hj : eval (aux_sym_283 ι t) f.aux_sym_211 ≠ 0) :
    ∃ a'' : κ, t' = a'' • t := by
  by_contra hn
  have p0 : aux_sym_283 ι t' ≠ 0 := fun e => hn ⟨0, (h.nz t' (congrFun e)).trans (zero_smul _ _).symm⟩
  obtain ⟨a0, aux_sym_3129⟩ := smul_ne_zero_iff.1 (h2.symm.trans_ne p0)
  have t0 : t ≠ 0 := fun e => aux_sym_3129 (funext fun j => by
    have := aeval_eq_lem_68 (h.hom.1 j) (0 : κ) t
    rwa [zero_smul, zero_pow h.aux_sym_233.ne', zero_mul, ← e] at this)
  have hD : t' 0 * t 1 - t' 1 * t 0 ≠ 0 := fun e => hn (aux_eq_lem_4401 t0 e)
  obtain ⟨Ω, _, _, _, O, ε, hO, e1, e2⟩ := aux_lem_28913 κ
  have aux_sym_10648 : ∀ (u v : Fin 2 → κ) (z : Ω) (ζ : κ), aux_sym_7106 O z ζ → ∀ i, aux_sym_7106 O (algebraMap κ Ω (u i) + algebraMap κ Ω (v i) * z)
      (u i + v i * ζ) := fun u v z ζ hz i => (aux_lem_8863 O _).add ((aux_lem_8863 O _).mul hO hz)
  obtain ⟨T, aux_sym_10039, hT⟩ : ∃ T : Fin 2 → Ω, (∀ i, aux_sym_7106 O (T i) (t i)) ∧ ∀ (H : aux_sym_7951 κ 1) e, H.IsHomogeneous e → aeval T H = 0 →
      H = 0 := ⟨_, fun i => by simpa using aux_sym_10648 t t' ε 0 (aux_lem_33101.2 e1) i, fun H e hH h0 => by_contra fun h_step_8519 =>
    e2 ⟨aux_sym_17 t t' H, fun e => h_step_8519 (aux_eq_zero_lem_1824 hH (fun e => hD (by linear_combination -e)) e), (poly_alg_hom_eq_of_mvpoly_lem_4 t t' ε H).trans h0⟩⟩
  obtain ⟨p, hp⟩ : ∃ p : Polynomial Ω, ∀ z, p.eval z =
      φ.aux_sym_387 (fun i => algebraMap κ Ω (t' i) + algebraMap κ Ω (t i) * z) 0 * φ.aux_sym_387 T 1 -
        φ.aux_sym_387 (fun i => algebraMap κ Ω (t' i) + algebraMap κ Ω (t i) * z) 1 * φ.aux_sym_387 T 0 :=
    ⟨(aux_sym_17 t' t (φ.F 0)).map (algebraMap κ Ω) * Polynomial.C (φ.aux_sym_387 T 1) -
      (aux_sym_17 t' t (φ.F 1)).map (algebraMap κ Ω) * Polynomial.C (φ.aux_sym_387 T 0), fun z => by
        simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_map_algebraMap, poly_alg_hom_eq_of_mvpoly_lem_4]
        rfl⟩
  have aux_sym_10535 : ∀ ζ : κ, aux_sym_7106 O (p.eval (algebraMap κ Ω ζ)) (φ.aux_sym_387 (fun i => t' i + t i * ζ) 0 * φ.aux_sym_387 t 1 -
      φ.aux_sym_387 (fun i => t' i + t i * ζ) 1 * φ.aux_sym_387 t 0) := fun ζ => by
    have := fun i j => (aeval_of_mvpoly_lem_52 hO (aux_sym_10648 t' t _ ζ (aux_lem_8863 O ζ)) (φ.F i)).mul hO (aeval_of_mvpoly_lem_52 hO aux_sym_10039 (φ.F j))
    rw [hp]
    exact (this 0 1).aux_sym_60 (this 1 0)
  obtain ⟨ζ, hζ⟩ : ∃ ζ : κ, φ.aux_sym_387 (fun i => t' i + t i * ζ) 0 * φ.aux_sym_387 t 1 -
      φ.aux_sym_387 (fun i => t' i + t i * ζ) 1 * φ.aux_sym_387 t 0 ≠ 0 := by
    by_contra hc
    have h3 := aux_eq_zero_lem_1824 (φ.aux_lem_10327 (((isHomogeneous_X κ 0).C_mul (φ.aux_sym_387 t 1)).sub
      ((isHomogeneous_X κ 1).C_mul (φ.aux_sym_387 t 0)))) hD (Polynomial.funext fun ζ => by
        refine (poly_alg_hom_eq_of_mvpoly_lem_4 t' t ζ _).trans ((φ.aeval_eq_lem_87 _ _).trans ?_)
        simpa [mul_comm] using not_not.1 fun h => hc ⟨ζ, h⟩)
    rw [map_eq_zero_iff _ φ.aux_injective_lem_156] at h3
    exact φ.aux_ne_zero_lem_715 t0 (funext (Fin.forall_fin_two.2 ⟨by simpa using congrArg (eval ![0, 1]) h3,
      by simpa using congrArg (eval ![1, 0]) h3⟩))
  obtain ⟨z, aux_sym_7014, aux_sym_619⟩ := aux_lem_23796 (O := O) p ((O.valuation_le_one_iff _).2 (hO ζ)) (by
    have := aux_sym_10535 0
    simp only [mul_zero, add_zero, map_zero, h1, Pi.smul_apply, smul_eq_mul] at this
    rw [(aux_sym_10535 ζ).aux_sym_303 hO hζ, ← aux_lem_33101 (κ := κ)]
    convert this using 1
    ring)
  have h_step_15069 : ∀ i, aux_sym_7106 O (algebraMap κ Ω (t' i) + algebraMap κ Ω (t i) * z) (t' i) := fun i => by
    simpa using aux_sym_10648 t' t z 0 (aux_lem_33101.2 aux_sym_7014) i
  rw [hp] at aux_sym_619
  replace h_step_15069 : ∀ i, aux_sym_7106 O ((fun i => algebraMap κ Ω (t' i) + algebraMap κ Ω (t i) * z) i) (t' i) := h_step_15069
  generalize (fun i => algebraMap κ Ω (t' i) + algebraMap κ Ω (t i) * z) = T' at aux_sym_619 h_step_15069
  obtain ⟨ν, hν⟩ := aux_eq_lem_4401 (φ.aux_ne_zero_lem_715 fun e : T = 0 => X_ne_zero _ (hT (X 0) 1 (isHomogeneous_X κ 0) (by simp [e]))) aux_sym_619
  have h4 : ∀ (U : Fin 2 → Ω) i, aeval (φ.aux_sym_387 U) (ι' i) = algebraMap κ Ω c * f.aux_sym_387 (aux_sym_283 ι U) i := fun U i => by
    rw [← φ.aeval_eq_lem_87, hs, map_mul, aeval_C, aeval_bind₁]
    rfl
  obtain ⟨μ, aux_sym_3731, hμ⟩ := ne_zero_of_eval_lem_5 hO f (Y := aux_sym_283 ι T) (Y' := algebraMap κ Ω a'⁻¹ • aux_sym_283 ι T') (fun i => aeval_of_mvpoly_lem_52 hO aux_sym_10039 (ι i))
    (fun i => by
      have := (aux_lem_8863 O a'⁻¹).mul hO (aeval_of_mvpoly_lem_52 hO h_step_15069 (ι i))
      rwa [show aeval t' (ι i) = a' * aux_sym_283 ι t i from congrFun h2 i, inv_mul_cancel_left₀ a0] at this) aux_sym_3129 hj
    (l := algebraMap κ Ω a'⁻¹ ^ f.d * ν ^ m') (by
      rw [f.aux_eq_lem_140, mul_smul]
      refine congrArg _ (funext fun i => mul_left_cancel₀ ((map_ne_zero (algebraMap κ Ω)).2 hc) ?_)
      rw [← h4, hν, aeval_eq_lem_68 (hι i), h4]
      exact mul_left_comm _ _ _)
  rw [map_inv₀, inv_smul_eq_iff₀ ((map_ne_zero _).2 a0), smul_smul] at hμ
  obtain ⟨A, B, n, hA, hB, h5, aux_sym_10106⟩ := h.aux_decl_130
  have h7 : ∀ U : Fin 2 → Ω, U 0 * aeval (aux_sym_283 ι U) A = U 1 * aeval (aux_sym_283 ι U) B := fun U => by
    have := congrArg (aeval U) aux_sym_10106
    rwa [map_mul, map_mul, aeval_X, aeval_X, aeval_bind₁, aeval_bind₁] at this
  have h_step_21241 := h7 T'
  rw [hμ, aeval_eq_lem_68 hA, aeval_eq_lem_68 hB] at h_step_21241
  have h_step_256 : aeval (aux_sym_283 ι T) A ≠ 0 := fun e => h5 ((h.aux_sym_148 hA).1 (hT _ _ (hA.aeval ι h.hom.1) ((aeval_bind₁ T ι A).trans e)))
  have := (((h_step_15069 0).mul hO (aux_sym_10039 1)).aux_sym_60 ((h_step_15069 1).mul hO (aux_sym_10039 0))).aux_sym_303 hO hD
  rw [show T' 0 * T 1 - T' 1 * T 0 = 0 from mul_right_cancel₀ (mul_ne_zero (pow_ne_zero n (mul_ne_zero
    ((map_ne_zero (algebraMap κ Ω)).2 a0) aux_sym_3731)) h_step_256) (by
      linear_combination T 1 * h_step_21241 - T' 1 * (algebraMap κ Ω a' * μ) ^ n * h7 T), map_zero] at this
  exact zero_ne_one this

theorem aux_sym_7730.map (h : aux_sym_7730 m ι q) (Ω : Type) [Field Ω] [Algebra κ Ω] :
    aux_sym_7730 m (fun i => map (algebraMap κ Ω) (ι i)) (map (algebraMap κ Ω) q) := by
  refine ⟨⟨fun i => (h.hom.1 i).map _, h.hom.2.map _⟩, fun t ht => funext fun s => ?_,
    (aux_sym_10583.AuxNs2392.alg_hom_of_mvpoly_lem_2 h.prime.irreducible).prime, by rw [← map_bind₁, h.on, map_zero]⟩
  obtain ⟨N, r, -, hr⟩ := aux_lem_346 ι m h.hom.1 h.nz
  have := congrArg (fun P => eval t (MvPolynomial.map (algebraMap κ Ω) P)) (hr s)
  simp only [map_sum, map_mul, ht, mul_zero, Finset.sum_const_zero, map_pow, map_X, eval_X] at this
  exact (pow_eq_zero_iff'.1 this.symm).1

theorem aux_sym_5256 : auxDef_2537 := fun _ _ _ _ _ _ _ h => ⟨fun _ hG => h.aux_sym_148 hG.2, fun _ _ _ _ ht => h.aux_sym_5256 ht, fun _ h' => h.aux_lem_361 h',
  fun Ω _ _ _ => h.map Ω, h.aux_decl_107⟩

end
end aux_sym_10004.AuxNs3998
