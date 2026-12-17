import Proofs.IntermediateField.IntermediateFieldMvpolyPolyEqZero2
import Proofs.IntermediateField.IntermediateFieldMvpolyPoly58
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_10004.aux_sym_8303
open MvPolynomial IntermediateField AuxNs Matrix aux_sym_10004.AuxNs3998 aux_sym_10004.W
open aux_sym_10583 (aux_sym_138 aux_sym_79 aux_sym_407)
open aux_sym_10004.AuxNs6173 (AuxStruct101 AuxNs2883 auxDef_3446 Lift aux_sym_7939 auxDef_12274 auxDef_692)
noncomputable section
variable {κ Ω W : Type} [Field κ] [Field Ω] [Field W] {N : ℕ}

theorem aux_sym_187 {u v : Fin 2 → Ω} (hu : u ≠ 0) (h : v 0 * u 1 - v 1 * u 0 = 0) : ∃ ν : Ω, v = ν • u := by
  obtain ⟨k, hk⟩ := Function.ne_iff.1 hu
  refine ⟨v k / u k, _root_.funext fun i => ?_⟩
  rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hk]
  clear hk
  revert k i
  exact Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨rfl, (sub_eq_zero.1 h).symm⟩, Fin.forall_fin_two.2 ⟨sub_eq_zero.1 h, rfl⟩⟩

theorem aux_lem_7174 {σ : Type} (e : Ω →+* W) (y : σ → Ω) (A : MvPolynomial σ Ω) : eval (e ∘ y) (map e A) = e (eval y A) :=
  (map_eval e y A).symm

def aux_sym_378 (M : Matrix (Fin 2) (Fin 2) Ω) (h : M.det ≠ 0) : aux_sym_328 Ω 1 where
  F i := ∑ j, C (M i j) * X j
  d := 1
  d_pos := one_pos
  hom _ := .sum _ _ _ fun j _ => (isHomogeneous_X _ j).C_mul _
  aux_sym_8135 y e := eq_zero_of_mulVec_eq_zero h (_root_.funext fun i => by simpa [mulVec, dotProduct] using e i)
theorem eq_of_matrix_det_lem_6 [Algebra Ω W] {M : Matrix (Fin 2) (Fin 2) Ω} (h : M.det ≠ 0) (t : Fin 2 → W) :
    (aux_sym_378 M h).aux_sym_387 t = M.map (algebraMap Ω W) *ᵥ t := _root_.funext fun i => by simp [aux_sym_378, aux_sym_328.aux_sym_387, mulVec, dotProduct]
theorem eq_of_matrix_det_lem_74 {M : Matrix (Fin 2) (Fin 2) Ω} (h : M.det ≠ 0) (t : Fin 2 → Ω) : (aux_sym_378 M h).aux_sym_387 t = M *ᵥ t := eq_of_matrix_det_lem_6 h t
theorem aux_eq_lem_6503 (f : aux_sym_328 Ω N) (y : Fin (N + 1) → Ω) (A : aux_sym_7951 Ω N) : eval y (f.pull A) = eval (f.aux_sym_387 y) A := f.aeval_eq_lem_87 y A

def aux_sym_225 {R : Type} [CommRing R] (a b c : Fin 2 → R) : Matrix (Fin 2) (Fin 2) R :=
  !![b 1 * (a 0 * c 1 - a 1 * c 0), -b 0 * (a 0 * c 1 - a 1 * c 0);
    -a 1 * (c 0 * b 1 - c 1 * b 0), a 0 * (c 0 * b 1 - c 1 * b 0)]
theorem eq_of_ring_hom_lem_119 (e : Ω →+* W) (a b c : Fin 2 → Ω) : (aux_sym_225 a b c).map e = aux_sym_225 (e ∘ a) (e ∘ b) (e ∘ c) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [aux_sym_225]
theorem eq_of_matrix_det_lem_17 {M : Matrix (Fin 2) (Fin 2) W} (hM : M.det ≠ 0) {a b c : Fin 2 → W} {α β γ : W}
    (h1 : M *ᵥ ![1, 0] = α • a) (h2 : M *ᵥ ![0, 1] = β • b) (h3 : M *ᵥ ![1, 1] = γ • c) : ∃ ν : W, ν • (aux_sym_225 a b c * M) = 1 := by
  have a0 : M 0 0 = α * a 0 := by simpa [mulVec, dotProduct] using congrFun h1 0
  have a1 : M 1 0 = α * a 1 := by simpa [mulVec, dotProduct] using congrFun h1 1
  have aux_sym_3389 : M 0 1 = β * b 0 := by simpa [mulVec, dotProduct] using congrFun h2 0
  have aux_sym_8407 : M 1 1 = β * b 1 := by simpa [mulVec, dotProduct] using congrFun h2 1
  have c0 : M 0 0 + M 0 1 = γ * c 0 := by simpa [mulVec, dotProduct] using congrFun h3 0
  have c1 : M 1 0 + M 1 1 = γ * c 1 := by simpa [mulVec, dotProduct] using congrFun h3 1
  have D : M.det = α * β * (a 0 * b 1 - a 1 * b 0) := by rw [det_fin_two, a0, a1, aux_sym_3389, aux_sym_8407]; ring
  have k : γ • (aux_sym_225 a b c * M) = (M.det * (a 0 * b 1 - a 1 * b 0)) • (1 : Matrix (Fin 2) (Fin 2) W) := by
    rw [a0, aux_sym_3389] at c0
    rw [a1, aux_sym_8407] at c1
    rw [D, eta_fin_two M, a0, a1, aux_sym_3389, aux_sym_8407, aux_sym_225, mul_fin_two, one_fin_two]
    refine Matrix.ext (Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨?_, ?_⟩, Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩) <;>
      simp only [Matrix.smul_apply, smul_eq_mul, of_apply, cons_val_zero, cons_val_one, cons_val_fin_one]
    · linear_combination α * (a 0 * b 1 - a 1 * b 0) * (a 1 * c0 - a 0 * c1)
    · ring
    · ring
    · linear_combination β * (a 0 * b 1 - a 1 * b 0) * (b 0 * c1 - b 1 * c0)
  exact ⟨_, by rw [mul_smul, k, inv_smul_smul₀ (mul_ne_zero hM (right_ne_zero_of_mul (D ▸ hM)))]⟩

variable [IsAlgClosed Ω]

def aux_decl_370 (e : Ω →+* W) (f : aux_sym_328 Ω N) : aux_sym_328 W N := letI := e.toAlgebra; aux_sym_10091 W f
theorem eq_of_ring_hom_lem_202 (e : Ω →+* W) (f : aux_sym_328 Ω N) (i) : (aux_decl_370 e f).F i = map e (f.F i) := rfl
theorem alg_hom_eq_lem_120 [Algebra Ω W] (f : aux_sym_328 Ω N) (y : Fin (N + 1) → W) : (aux_decl_370 (algebraMap Ω W) f).aux_sym_387 y = f.aux_sym_387 y :=
  _root_.funext fun i => aeval_map_algebraMap W y (f.F i)
theorem eq_of_ring_hom_lem_441 (e : Ω →+* W) (f : aux_sym_328 Ω N) : (aux_decl_370 e f).aux_sym_211 = map e f.aux_sym_211 := by
  rw [aux_sym_328.aux_sym_211, aux_sym_328.aux_sym_211, RingHom.map_det]
  exact congrArg Matrix.det (Matrix.ext fun i j => pderiv_map (f := f.F i))
theorem eq_of_ring_hom_lem_331 (e : Ω →+* W) (f g : aux_sym_328 Ω N) : aux_decl_370 e (f.auxDef_36 g) = (aux_decl_370 e f).auxDef_36 (aux_decl_370 e g) :=
  aux_sym_328.aux_eq_lem_14692 (_root_.funext fun _ => map_bind₁ _ _ _) rfl
theorem eq_of_ring_hom_lem_388 (e : Ω →+* W) (φ : ℕ → aux_sym_328 Ω 1) : ∀ n, comp (fun j => aux_decl_370 e (φ j)) n = aux_decl_370 e (comp φ n)
  | 0 => aux_sym_328.aux_eq_lem_14692 (_root_.funext fun _ => (map_X _ _).symm) rfl
  | n + 1 => (congrArg (aux_sym_328.auxDef_36 · _) (eq_of_ring_hom_lem_388 e φ n)).trans (eq_of_ring_hom_lem_331 e _ _).symm
theorem aux_lem_15056 [Algebra Ω W] (f : aux_sym_328 Ω N) {w : Fin (N + 1) → W} (h : AlgebraicIndependent Ω w) :
    AlgebraicIndependent Ω (f.aux_sym_387 w) := algebraicIndependent_iff.2 fun A e =>
  (map_eq_zero_iff _ f.aux_injective_lem_156).1 (h.eq_zero_of_aeval_eq_zero _ ((f.aeval_eq_lem_87 w A).trans e))
theorem aux_ne_zero_lem_1076 (f : aux_sym_328 Ω N) (i) : f.F i ≠ 0 := f.aux_eq_lem_1695 i ▸ (map_ne_zero_iff _ f.aux_injective_lem_156).2 (X_ne_zero i)

theorem aux_lem_538 (Θ : aux_sym_328 Ω 1) {G : Fin 2 → aux_sym_7951 Ω 1} (hG : (G 0).IsHomogeneous Θ.d) (h : G 0 * Θ.F 1 = G 1 * Θ.F 0) :
    ∃ c, ∀ i, G i = C c * Θ.F i := by
  have aux_sym_1175 := of_ring_hom_lem_182 Θ.pull.toRingHom Θ.aux_injective_lem_156 Θ.aux_lem_32796
    ((X_prime (i := (0 : Fin 2)) (R := Ω)).irreducible.isRelPrime_iff_not_dvd.2 (mt X_dvd_X.1 zero_ne_one))
  obtain ⟨g, e⟩ : Θ.F 0 ∣ G 0 := (show IsRelPrime (Θ.F 0) (Θ.F 1) from Θ.aux_eq_lem_1695 0 ▸ Θ.aux_eq_lem_1695 1 ▸ aux_sym_1175
    ).dvd_of_dvd_mul_right (h ▸ dvd_mul_left _ _)
  obtain ⟨c, rfl⟩ : ∃ c, g = C c := ⟨_, totalDegree_eq_zero_iff_eq_C.1 (by
    by_cases z : g = 0
    · rw [z, totalDegree_zero]
    have := hG.totalDegree_le
    rw [e, totalDegree_mul_of_isDomain (aux_ne_zero_lem_1076 Θ 0) z, (Θ.hom 0).totalDegree (aux_ne_zero_lem_1076 Θ 0)] at this
    omega)⟩
  refine ⟨c, Fin.forall_fin_two.2 ⟨e.trans (mul_comm _ _), mul_right_cancel₀ (aux_ne_zero_lem_1076 Θ 0) ?_⟩⟩
  rw [← h, e]; ring

theorem aux_decl_388 (g : Ω →+* W) {J : aux_sym_7951 Ω 1} {e : ℕ} (h : J.IsHomogeneous e) (h0 : J ≠ 0) : ∃ Z : Set (Fin 2 → Ω), Z.Finite ∧
    ∀ s : Fin 2 → W, eval s (map g J) = 0 → ∃ z ∈ Z, ∃ a : W, s = a • g ∘ z := by
  letI := g.toAlgebra
  have p : aux_sym_10583.AuxNs406.aux_sym_17 (![0, 1] : Fin 2 → Ω) ![1, 0] J ≠ 0 := fun e => h0 (aux_eq_zero_lem_1824 h (by simp) e)
  refine ⟨_, ((Polynomial.finite_setOf_isRoot p).image fun r => ![r, 1]).insert ![1, 0], fun s hs => ?_⟩
  replace hs : aeval s J = 0 := (eval_map g s J).symm.trans hs
  by_cases z : s 1 = 0
  · exact ⟨_, .inl rfl, s 0, _root_.funext (Fin.forall_fin_two.2 ⟨by simp, by simp [z]⟩)⟩
  obtain ⟨r, hr⟩ := minpoly.mem_range_of_degree_eq_one Ω _ (IsAlgClosed.degree_eq_one_of_irreducible Ω
    (minpoly.irreducible (not_not.1 fun n => aux_ne_zero_lem_1132 h h0 n hs : IsAlgebraic Ω (s 0 / s 1)).isIntegral))
  have e : s = s 1 • g ∘ ![r, 1] := _root_.funext (Fin.forall_fin_two.2
    ⟨(mul_div_cancel₀ _ z).symm.trans (congrArg (s 1 * ·) hr.symm), by simp⟩)
  refine ⟨_, .inr ⟨r, ?_, rfl⟩, _, e⟩
  rw [e, aeval_eq_lem_68 h] at hs
  refine (aux_sym_10583.AuxNs406.poly_alg_hom_eq_of_mvpoly_lem_4 _ _ r J).trans (Eq.trans (congrArg (eval · J) (_root_.funext ?_)) ((map_eq_zero g).1
    (((aux_lem_7174 g ![r, 1] J).symm.trans (eval_map _ _ _)).trans ((mul_eq_zero.1 hs).resolve_left (pow_ne_zero _ z)))))
  exact Fin.forall_fin_two.2 ⟨by simp, by simp⟩

theorem norm (g : Ω →+* W) {J : aux_sym_7951 Ω 1} {e : ℕ} (h : J.IsHomogeneous e) (h0 : J ≠ 0) :
    ∃ 𝓝 : Set (Matrix (Fin 2) (Fin 2) Ω), 𝓝.Finite ∧ ∀ M : Matrix (Fin 2) (Fin 2) W, M.det ≠ 0 →
      (∀ v ∈ ({![1, 0], ![0, 1], ![1, 1]} : Set (Fin 2 → W)), eval (M *ᵥ v) (map g J) = 0) →
      ∃ L ∈ 𝓝, L.det ≠ 0 ∧ ∃ ν : W, ν • (L.map g * M) = 1 := by
  obtain ⟨Z, f, aux_sym_5944⟩ := aux_decl_388 g h h0
  refine ⟨_, (f.prod (f.prod f)).image fun p => aux_sym_225 p.1 p.2.1 p.2.2, fun M hM r => ?_⟩
  obtain ⟨a, a1, α, a2⟩ := aux_sym_5944 _ (r _ (.inl rfl))
  obtain ⟨b, aux_sym_8407, β, aux_sym_6691⟩ := aux_sym_5944 _ (r _ (.inr (.inl rfl)))
  obtain ⟨c, c1, γ, c2⟩ := aux_sym_5944 _ (r _ (.inr (.inr rfl)))
  obtain ⟨ν, hν⟩ := eq_of_matrix_det_lem_17 hM a2 aux_sym_6691 c2
  rw [← eq_of_ring_hom_lem_119] at hν
  refine ⟨aux_sym_225 a b c, ⟨(a, b, c), ⟨a1, aux_sym_8407, c1⟩, rfl⟩, fun z => ?_, ν, hν⟩
  have := congrArg det hν
  rw [det_smul, det_mul, ← g.mapMatrix_apply, ← g.map_det, z, map_zero, zero_mul, mul_zero, det_one] at this
  exact zero_ne_one this

variable {m m' : ℕ} {ι ι' : Fin 3 → aux_sym_7951 Ω 1} {q q' r : aux_sym_7951 Ω 2}

omit [IsAlgClosed Ω] in
theorem aux_eq_lem_13378 [Algebra Ω W] (t : Fin 2 → W) (r : aux_sym_7951 Ω 2) : aeval t (bind₁ ι r) = aeval (aux_sym_283 ι t) r := aeval_bind₁ _ _ _
omit [IsAlgClosed Ω] in
theorem aux_sym_2531 [Algebra Ω W] (h : aux_sym_7730 m ι q) (c : W) (t : Fin 2 → W) : aux_sym_283 ι (c • t) = c ^ m • aux_sym_283 ι t :=
  _root_.funext fun i => aeval_eq_lem_68 (h.hom.1 i) c t
omit [IsAlgClosed Ω] in
theorem aux_sym_198 (h : aux_sym_7730 m ι q) : AuxNs781 q ∧ q.totalDegree = m := AuxNs781.mvpoly_eq_lem_164 h.hom.2 h.prime.ne_zero
omit [IsAlgClosed Ω] in
theorem on (h : aux_sym_7730 m ι q) (d : q ∣ r) (t : Fin 2 → Ω) : eval (aux_sym_283 ι t) r = 0 :=
  d.elim fun c e => (aux_eq_lem_13378 t r).symm.trans (by rw [e, map_mul, h.on, zero_mul, map_zero])

theorem aux_lem_13051 (h : aux_sym_7730 m ι q) (e : bind₁ ι r = 0) : q ∣ r := by
  rw [← sum_homogeneousComponent r]
  refine Finset.dvd_sum fun k hk => (h.aux_sym_148 (homogeneousComponent_isHomogeneous k r)).1 ?_
  have g : ∀ k, bind₁ ι (homogeneousComponent k r) ∈ homogeneousSubmodule _ Ω (m * k) := fun k =>
    (homogeneousComponent_isHomogeneous k r).aeval ι h.hom.1
  have := congrArg (homogeneousComponent (m * k)) ((congrArg (bind₁ ι) (sum_homogeneousComponent r)).trans e)
  rwa [map_sum, map_sum, map_zero, Finset.sum_eq_single_of_mem k hk fun j _ n => (homogeneousComponent_of_mem (g j)).trans
    (if_neg fun c => n (Nat.eq_of_mul_eq_mul_left h.aux_sym_233 c).symm), homogeneousComponent_of_mem (g k), if_pos rfl] at this

theorem inj (h : aux_sym_7730 m ι q) : ∃ D : aux_sym_7951 Ω 1, D ≠ 0 ∧ ∀ (W : Type) [Field W] [Algebra Ω W] (s s' : Fin 2 → W) (a : W),
    a ≠ 0 → aux_sym_283 ι s' = a • aux_sym_283 ι s → aeval s D * (s' 0 * s 1 - s' 1 * s 0) = 0 := by
  obtain ⟨A, B, n, hA, hB, h1, h2⟩ := h.aux_decl_130
  refine ⟨_, mt (h.aux_sym_148 hA).1 h1, fun W _ _ s s' a a0 e => mul_left_cancel₀ (pow_ne_zero n a0) ?_⟩
  have k := congrArg (aeval s) h2
  have k' := congrArg (aeval s') h2
  simp only [map_mul, aeval_X, aux_eq_lem_13378] at k k' ⊢
  rw [e, aeval_eq_lem_68 hA, aeval_eq_lem_68 hB] at k'
  linear_combination s 1 * k' - a ^ n * s' 1 * k

variable [CharZero Ω]

theorem eval_ne_zero_of_matrix_det_lem {M : Matrix (Fin 2) (Fin 2) Ω} (h : M.det ≠ 0) (t : Fin 2 → Ω) : eval t (aux_sym_378 M h).aux_sym_211 ≠ 0 := by
  have e := totalDegree_eq_zero_iff_eq_C.1 ((aux_sym_378 M h).aux_lem_28674.totalDegree (aux_sym_378 M h).aux_sym_3190)
  rw [e, eval_C]
  exact fun z => (aux_sym_378 M h).aux_sym_3190 (e.trans (by rw [z, map_zero]))

theorem aux_sym_1626 (aux_sym_5256 : auxDef_2537) (h : aux_sym_7730 m ι q) (h' : aux_sym_7730 m' ι' q') (d : q ∣ q') :
    m = m' ∧ ∃ M : Matrix (Fin 2) (Fin 2) Ω, M.det ≠ 0 ∧ ∀ t : Fin 2 → Ω, aux_sym_283 ι' t = aux_sym_283 ι (M *ᵥ t) := by
  have d' := (h.prime.associated_of_dvd h'.prime d).symm.dvd
  obtain rfl : m = m' := by
    rw [← (aux_sym_198 h).2, ← (aux_sym_198 h').2]
    exact (totalDegree_le_of_dvd_of_isDomain d h'.prime.ne_zero).antisymm (totalDegree_le_of_dvd_of_isDomain d' h.prime.ne_zero)
  exact ⟨rfl, (aux_sym_5256 Ω m ι q h).2.2.1 ι' ⟨⟨h'.hom.1, h.hom.2⟩, h'.nz, h.prime, (h'.aux_sym_148 h.hom.2).2 d'⟩⟩

theorem aux_lem_28665 (aux_sym_5256 : auxDef_2537) [IsAlgClosed W] (e : Ω →+* W) (h : aux_sym_7730 m ι q) : aux_sym_7730 m (fun i => map e (ι i)) (map e q) :=
  letI := e.toAlgebra; (aux_sym_5256 Ω m ι q h).2.2.2.1 W

end
end aux_sym_10004.aux_sym_8303
