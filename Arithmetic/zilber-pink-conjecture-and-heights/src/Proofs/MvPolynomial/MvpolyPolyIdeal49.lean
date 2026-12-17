import Proofs.MvPolynomial.MvpolyPolyAlgHom56
import Proofs.NumberField.NumberFieldMvpolyPoly139
import Proofs.MvPolynomial.MvpolyPolyMatrixMem12
import Proofs.Derivation.DerivationPolyMatrix2

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.M.AuxNs3119
open Polynomial aux_sym_4729.K AuxNs924 aux_sym_6671 aux_sym_6671.aux_sym_4702 aux_sym_6671.aux_sym_4702.aux_sym_6157.aux_sym_6412 aux_sym_6671.aux_sym_3000
open aux_sym_6671.aux_sym_4702.aux_sym_6157 hiding X ext
open aux_sym_6671.aux_sym_67.B (eq_of_complex_lem_220)
section
variable {κ A B : Type} [Fintype κ] [CommRing A] [CommRing B] (e : κ → ℕ) (v : κ → A)
def aux_sym_2167 : A[X] := ∑ i, monomial (e i) (v i)
theorem eq_of_ring_hom_lem_278 (φ : A →+* B) {s : B} {u : κ → B} (h : ∀ i, φ (v i) = s * u i) : (aux_sym_2167 e v).map φ = C s * aux_sym_2167 e u := by
  simp only [aux_sym_2167, Polynomial.map_sum, map_monomial, h, Finset.mul_sum, C_mul_monomial]
variable {e} (k : Function.Injective e)
include k
theorem coeff_eq_lem_65 (i : κ) : (aux_sym_2167 e v).coeff (e i) = v i := by classical simp [aux_sym_2167, coeff_monomial, k.eq_iff]
theorem aux_lem_9306 {v : κ → A} (h : ∃ i, v i ≠ 0) : aux_sym_2167 e v ≠ 0 := fun z => h.elim fun i n => n (by rw [← coeff_eq_lem_65 v k i, z, coeff_zero])
end
variable {T T' : aux_sym_6157} (m : T.aux_sym_6412) (m' : T'.aux_sym_6412) (L : aux_sym_8736 T T') (e : m.κ → ℕ) {ξ : T'.X} {R n : ℕ}
theorem of_complex_lem_237 (g : AuxStruct27 ξ) {f j} (h : ∀ s : ℂˣ, T'.ev (s • ξ) f = s.1 ^ j * T'.ev ξ f) : T'.aux_sym_235 j f := by
  have : T'.aux_sym_9676 f = monomial j f := map_injective (T'.ev ξ : T'.R →+* ℂ) g (eq_of_infinite_eval_eq _ _
    ((Set.finite_singleton 0).infinite_compl.mono fun s q => (eval_map _ _).trans ((ring_hom_complex_eq_lem_5 f ξ (.mk0 s q)).trans ((h _).trans (by simp [mul_comm])))))
  have k := coeff_lem_24 f j
  rwa [this, coeff_monomial_same] at k
theorem aux_sym_5312 (a i x) : T'.ev x (L.lam a (m.z i)) = L.s a x * aux_sym_6799 m (L.l x) i := ((L.ev.2 a 1 _ (m.aux_sym_7014 i)).2 x).trans (by rw [pow_one]; rfl)
theorem aux_sym_197 (a i) : T'.aux_sym_235 L.b (L.lam a (m.z i)) := mul_one L.b ▸ (L.ev.2 a 1 _ (m.aux_sym_7014 i)).1
def AuxNs78 : Set (m'.κ ⊕ Unit → ℂ) := {v | ∃ x, v ∘ .inl = aux_sym_6799 m' x ∧ (aux_sym_2167 e (aux_sym_6799 m (L.l x))).eval (v (.inr ())) = 0}
def aux_sym_5088 : MvPolynomial (m'.κ ⊕ Unit) aux_sym_4014 →ₐ[aux_sym_4014] T'.R[X] := MvPolynomial.aeval (Sum.elim (fun i => C (m'.z i)) fun _ => X)
theorem ring_hom_alg_hom_eq_lem_16 (g x) : (aux_sym_5088 m' g).map (T'.ev x : T'.R →+* ℂ) = aux_decl_187 (aux_sym_6799 m' x) (g.map (algebraMap aux_sym_4014 ℂ)) :=
  (MvPolynomial.comp_aeval_apply _ (mapAlgHom (T'.ev x)) g).trans ((congrArg (MvPolynomial.aeval · g)
    (funext (Sum.rec (fun _ => map_C _) fun _ => map_X _))).trans (MvPolynomial.aeval_map_algebraMap ℂ _ g).symm)
theorem aux_lem_14564 {g} : g ∈ MvPolynomial.vanishingIdeal ℂ (AuxNs78 m m' L e) ↔ ∀ x t, (aux_sym_2167 e (aux_sym_6799 m (L.l x))).eval t = 0 → (aux_decl_187 (aux_sym_6799 m' x) g).eval t = 0 :=
  ⟨fun h x t q => (mvpoly_eval_eq_of_complex_lem_16 _ _ _).trans (h _ ⟨x, rfl, q⟩), fun h v ⟨x, p, q⟩ => Eq.trans (by
    rw [mvpoly_eval_eq_of_complex_lem_16, ← p]; exact congrArg (MvPolynomial.eval · g) (funext (Sum.rec (fun _ => rfl) fun _ => rfl))) (h x _ q)⟩
theorem eq_of_poly_coeff_lem_13 {N : T'.R[X]} (h : ∀ j, N.coeff j ∈ T'.aux_sym_35 m'.Γ) : ∃ f, aux_sym_5088 m' f = N := by
  choose P p using fun j => (MvPolynomial.aeval m'.z).mem_range.1 ((Algebra.adjoin_range_eq_range_aeval _ _).le ((m'.full _).1 (h j)))
  refine ⟨∑ j ∈ N.support, (P j).rename .inl * .X (.inr ()) ^ j, (map_sum _ _ _).trans (Eq.trans (Finset.sum_congr rfl fun j _ => ?_) N.as_sum_support.symm)⟩
  rw [map_mul, map_pow, aux_sym_5088, MvPolynomial.aeval_X, MvPolynomial.aeval_rename, ← C_mul_X_pow_eq_monomial, ← p]
  exact congrArg (· * X ^ j) (MvPolynomial.comp_aeval_apply m'.z (CAlgHom (R := aux_sym_4014)) (P j)).symm
variable {e} (k : Function.Injective e)
include k
theorem aux_sym_8114 (y : T'.X) : ∃ f ∈ MvPolynomial.vanishingIdeal ℂ (AuxNs78 m m' L e), aux_decl_187 (aux_sym_6799 m' y) f ≠ 0 := by
  obtain ⟨Q, q⟩ : ∃ Q : T'.R[X], ∀ x, Q.map (T'.ev x : T'.R →+* ℂ) = aux_sym_2167 Fin.val (L.s · x) * aux_sym_2167 e (aux_sym_6799 m (L.l x)) :=
    ⟨∑ a, X ^ a.1 * aux_sym_2167 e fun i => L.lam a (m.z i), fun x => by
      rw [Polynomial.map_sum, aux_sym_2167, Finset.sum_mul]
      exact Finset.sum_congr rfl fun a _ => by
        rw [Polynomial.map_mul, eq_of_ring_hom_lem_278 _ _ (T'.ev x : T'.R →+* ℂ) (aux_sym_5312 m L a · x), Polynomial.map_pow, map_X, ← C_mul_X_pow_eq_monomial]; ring⟩
  obtain ⟨ι, _, γ, ⟨i, u⟩, fx⟩ := m'.norm Q
  obtain ⟨f, z⟩ := eq_of_poly_coeff_lem_13 m' fx
  replace z : ∀ x, aux_decl_187 (aux_sym_6799 m' x) (f.map (algebraMap aux_sym_4014 ℂ)) = ∏ i, (Q.map (T'.ρ (γ i) : T'.R →+* T'.R)).map (T'.ev x : T'.R →+* ℂ) := fun x => by
    rw [← ring_hom_alg_hom_eq_lem_16, z, Polynomial.map_prod]
  refine ⟨_, (aux_lem_14564 m m' L e).2 fun x t r => ?_, (z y).trans_ne (Finset.prod_ne_zero_iff.2 fun j _ => ?_)⟩
  · rw [z, eval_prod]; exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [u, q, eval_mul, r, mul_zero])
  · rw [Polynomial.map_map, show (T'.ev y : T'.R →+* ℂ).comp (T'.ρ (γ j) : T'.R →+* T'.R) = (T'.ev ((γ j).1⁻¹ • y) : T'.R →+* ℂ) from
      RingHom.ext (aux_eq_lem_303 (γ j).1 y), q]
    exact mul_ne_zero (aux_lem_9306 Fin.val_injective (L.aux_sym_5928 _)) (aux_lem_9306 k (m.aux_sym_1398 _))
theorem aux_sym_5928 (g : AuxStruct27 ξ) (l : ∀ i, e i ≤ n) (l' : n ≤ R) (c : Fintype.card (m'.κ ⊕ Unit) ≤ R) {D} (d : aux_sym_9569^[8] (aux_sym_9569^[8] (aux_sym_9569^[8] (R + 2))) ≤ D)
    (h : MvPolynomial.vanishingIdeal ℂ (AuxNs78 m m' L e) ≤ .span {f ∈ MvPolynomial.vanishingIdeal ℂ (AuxNs78 m m' L e) | AuxNs30 R f}) (y : T'.X) :
    ∃ W : m.κ → T'.R, (∃ i, T'.ev y (W i) ≠ 0) ∧ ∃ s, ∀ i, T'.aux_sym_235 ((R + 1) * n) (W i) ∧ T'.ev ξ (W i) = s * aux_sym_6799 m (L.l ξ) i ∧
      auxDef_241 D (aux_sym_6799 m' ξ, T'.ev ξ (W i)) := by
  obtain ⟨f, ⟨f1, f2⟩, aux_sym_2616⟩ : ∃ f ∈ {f ∈ MvPolynomial.vanishingIdeal ℂ (AuxNs78 m m' L e) | AuxNs30 R f}, aux_decl_187 (aux_sym_6799 m' y) f ≠ 0 := by
    by_contra! z
    obtain ⟨f, p, q⟩ := aux_sym_8114 m m' L k y
    exact q ((Ideal.span_le (I := RingHom.ker (aux_decl_187 (aux_sym_6799 m' y)))).2 z (h p))
  obtain ⟨δ, d1, f, p1, p2, aux_sym_838, aux_sym_2364⟩ := aux_decl_365 f2 aux_sym_2616
  obtain ⟨⟨j, aux_sym_3336⟩, a, a0⟩ := And.intro (m'.aux_sym_1398 y) (L.aux_sym_5928 ξ)
  have aux_sym_9445 : ∀ (s : ℂˣ) x, aux_sym_6799 m' (s • x) = s.1 • aux_sym_6799 m' x := fun s x => funext (aux_sym_4673 s x)
  have pm := fun a x => eq_of_ring_hom_lem_278 e _ (T'.ev x : T'.R →+* ℂ) (aux_sym_5312 m L a · x)
  have aux_sym_6886 := fun a (s : ℂˣ) => (eq_of_ring_hom_lem_278 e _ (T'.ev (s • ξ) : T'.R →+* ℂ) fun i => eq_of_complex_lem_220 (aux_sym_197 m L a i) s ξ).trans (congrArg _
    ((one_mul _).symm.trans (eq_of_ring_hom_lem_278 e _ (T'.ev ξ : T'.R →+* ℂ) fun i => (one_mul _).symm).symm))
  have P0 := (pm a ξ).trans_ne (mul_ne_zero (C_ne_zero.2 a0) (aux_lem_9306 k (m.aux_sym_1398 _)))
  have c' := c.trans (Nat.le_add_right R 2)
  have aux_sym_10825 := aux_sym_2248 (aux_lem_19969 ((c'.trans (aux_sym_2349 8 _)).trans (aux_sym_2349 8 _)) (aux_lem_8308 (c'.trans (aux_sym_2349 8 _)) (aux_lem_19969 c' (aux_sym_10128 (by omega) (.inl j))
    (e := R + 1 - δ) (by omega)) (aux_sym_2248 p1 ((Nat.le_add_right R 2).trans (aux_sym_2349 8 _))) ((Nat.le_add_left 2 R).trans (aux_sym_2349 8 _)))
    (e := n) (((l'.trans (Nat.le_add_right R 2)).trans (aux_sym_2349 8 _)).trans (aux_sym_2349 8 _))) d
  obtain ⟨G, h_step_37178⟩ := (MvPolynomial.mem_range_map_iff_coeffs_subset (f := algebraMap aux_sym_4014 ℂ)).2 fun c q => by
    obtain ⟨μ, -, rfl⟩ := MvPolynomial.mem_coeffs_iff.1 q
    obtain ⟨P, n, -, -, z⟩ := aux_sym_10825.2 μ
    exact ⟨⟨_, mem_algebraicClosure_iff.2 (IsAlgebraic.extendScalars Int.cast_injective ⟨P, n, z⟩)⟩, rfl⟩
  have aux_sym_7426 : ∀ x, (aux_sym_5088 m' G).map (T'.ev x : T'.R →+* ℂ) = (C (aux_sym_6799 m' x j) ^ (R + 1 - δ) * aux_decl_187 (aux_sym_6799 m' x) f) ^ n := fun x => by
    rw [ring_hom_alg_hom_eq_lem_16, h_step_37178]; simp [aux_decl_187]
  rw [← h_step_37178] at aux_sym_10825
  have aux_sym_3308 := of_poly_complex_lem_4 P0 (n := n) (natDegree_map_le.trans (natDegree_sum_le_of_forall_le _ _ fun i _ => (natDegree_monomial_le _).trans (l i)))
    (g := C (aux_sym_6799 m' ξ j) ^ (R + 1 - δ) * aux_decl_187 (aux_sym_6799 m' ξ) f) fun t z => by
      rw [eval_mul, aux_sym_2364 _ t fun s s0 => ?_, mul_zero]
      obtain ⟨b, aux_sym_3389⟩ := L.aux_sym_5928 (Units.mk0 s s0 • ξ)
      have := congrArg (eval t) ((pm b _).symm.trans (aux_sym_6886 b (.mk0 s s0)))
      rw [pm, eval_mul, eval_C, mul_eq_zero_iff_left a0] at z
      simp only [pm, eval_mul, eval_C, z, mul_zero, mul_eq_zero_iff_left aux_sym_3389] at this
      exact (congrArg (fun u => (aux_decl_187 u _).eval t) (aux_sym_9445 (.mk0 s s0) ξ)).symm.trans ((aux_lem_14564 m m' L e).1 f1 _ t this)
  rw [← aux_sym_7426] at aux_sym_3308
  choose H aux_sym_2954 using fun i => aux_sym_2441 T'.Ω g aux_sym_3308 (e i)
  simp only [coeff_eq_lem_65 _ k] at aux_sym_2954
  obtain ⟨h, aux_sym_3308⟩ := aux_sym_3308
  have aux_sym_9827 := fun i x => (Polynomial.map_mul _).symm.trans ((congrArg (Polynomial.map (T'.ev x : T'.R →+* ℂ)) (aux_sym_2954 i).symm).trans
    ((Polynomial.map_mul _).trans (congrArg (· * _) (map_C _))))
  have hx : ∀ i μ, T'.ev ξ ((H i).coeff μ) = T'.ev ξ (L.lam a (m.z i)) * h.coeff μ := fun i μ => (coeff_map (T'.ev ξ : T'.R →+* ℂ) μ).symm.trans
    ((congrArg (coeff · μ) (mul_left_cancel₀ P0 ((aux_sym_9827 i ξ).trans ((congrArg _ aux_sym_3308).trans (mul_left_comm _ _ _))))).trans (coeff_C_mul _))
  have aux_sym_2617 := (aux_sym_7426 y).trans_ne (pow_ne_zero n (mul_ne_zero (pow_ne_zero _ (C_ne_zero.2 aux_sym_3336)) p2))
  obtain ⟨i, μ, n0⟩ : ∃ i μ, T'.ev y ((H i).coeff μ) ≠ 0 := by
    by_contra! z
    rw [show aux_sym_5088 m' G = ∑ i, X ^ e i * H i from mul_left_cancel₀ (a := aux_sym_2167 e fun i => L.lam a (m.z i)) (fun z => P0 (by rw [z, Polynomial.map_zero])) (by
      simp only [Finset.mul_sum, mul_left_comm _ (X ^ _), ← aux_sym_2954]
      simp only [aux_sym_2167, Finset.sum_mul, ← C_mul_X_pow_eq_monomial, mul_assoc, mul_left_comm]), Polynomial.map_sum] at aux_sym_2617
    exact aux_sym_2617 (Finset.sum_eq_zero fun i _ => (Polynomial.map_mul _).trans (mul_eq_zero_of_right _ (Polynomial.ext fun μ => (coeff_map _ μ).trans (z i μ))))
  have h0 := right_ne_zero_of_mul ((hx i μ).symm.trans_ne fun z => n0 (by rw [g (z.trans (map_zero _).symm), map_zero]))
  refine ⟨fun i => (H i).coeff μ, ⟨i, n0⟩, L.s a ξ * h.coeff μ, fun i => ⟨of_complex_lem_237 g fun s => ?_, by rw [hx, aux_sym_5312]; ring, ?_⟩⟩
  · have : (H i).map (T'.ev (s • ξ) : T'.R →+* ℂ) = C (s.1 ^ ((R + 1) * n)) * (H i).map (T'.ev ξ : T'.R →+* ℂ) :=
      mul_left_cancel₀ ((aux_sym_6886 a s).trans_ne (mul_ne_zero (C_ne_zero.2 (pow_ne_zero _ s.ne_zero)) P0)) (by
        rw [aux_sym_9827, aux_sym_6886, mul_mul_mul_comm, aux_sym_9827, aux_sym_7426, aux_sym_7426, aux_sym_9445, aux_sym_838, ← Nat.sub_add_cancel (d1.trans (R.le_add_right 1))]
        simp only [RingHom.coe_coe, eq_of_complex_lem_220 (aux_sym_197 m L a i), Pi.smul_apply, smul_eq_mul, map_mul, map_pow, Nat.add_sub_cancel]; ring)
    exact (coeff_map (T'.ev _ : T'.R →+* ℂ) μ).symm.trans ((congrArg (coeff · μ) this).trans ((coeff_C_mul _).trans (congrArg _ (coeff_map _ μ))))
  · have := coeff_lem_62 aux_sym_10825 ((ring_hom_alg_hom_eq_lem_16 m' G ξ).symm.trans_ne (aux_sym_3308.trans_ne (mul_ne_zero P0 fun z => h0 (by rw [z, coeff_zero])))) (aux_sym_3308.symm.trans (ring_hom_alg_hom_eq_lem_16 m' G ξ))
      ((l i).trans (((((l'.trans (Nat.le_add_right R 2)).trans (aux_sym_2349 8 _)).trans (aux_sym_2349 8 _)).trans (aux_sym_2349 8 _)).trans d)) h0
    rwa [coeff_map, coeff_eq_lem_65 _ k, RingHom.coe_coe, ← hx] at this
omit k
theorem mk (g : AuxStruct27 ξ) {N b : ℕ} (aux_sym_3389 : 0 < b) (W : Fin N → m.κ → T'.R) (h : ∀ a, ∃ s, ∀ i, T'.aux_sym_235 b (W a i) ∧ T'.ev ξ (W a i) = s * aux_sym_6799 m (L.l ξ) i)
    (c : ∀ y, ∃ a i, T'.ev y (W a i) ≠ 0) : ∃ L' : aux_sym_8736 T T', L'.l = L.l ∧ L'.b = b ∧ L'.N = N ∧ ∀ a i, ∃ a', W a' i = L'.lam a (m.z i) := by
  choose s h using h
  choose ι n0 using fun y => m.aux_sym_1398 (L.l y)
  choose α a0 using L.aux_sym_5928
  let Λ (a) : T.R →ₐ[aux_sym_4014] ℂ := (eval₂AlgHom (T.ev (L.l ξ)) (s a) fun _ => .all _ _).comp T.aux_sym_9676
  have ev : ∀ a j f, T.aux_sym_235 j f → Λ a f = s a ^ j * T.ev (L.l ξ) f := fun a j f d =>
    (congrArg (eval₂ _ _) (aux_eq_lem_15515 d)).trans ((eval₂_monomial _ _).trans (mul_comm _ _))
  have aux_sym_3994 : ∀ a i, Λ a (m.z i) = T'.ev ξ (W a i) := fun a i => by rw [ev a 1 _ (m.aux_sym_7014 i), (h a i).2, pow_one]; rfl
  have id : ∀ a j f, T.aux_sym_235 j f → ∀ u i, T'.ev ξ (L.lam u (m.z i) ^ j) * Λ a f = T'.ev ξ (W a i ^ j * L.lam u f) := fun a j f d u i => by
    rw [ev a j f d, map_mul, map_pow, map_pow, aux_sym_5312, (h a i).2, (L.ev.2 u j f d).2]; ring
  have aux_sym_6643 : ∀ y j, T'.ev y (L.lam (α y) (m.z (ι y)) ^ j) ≠ 0 := fun y j => by rw [map_pow, aux_sym_5312]; exact pow_ne_zero _ (mul_ne_zero (a0 y) (n0 y))
  let ψ := (AlgEquiv.ofInjective (T'.ev ξ) g).symm
  have h_step_11656 : ∀ u, T'.ev ξ (ψ u) = u := fun u => congrArg Subtype.val (ψ.symm_apply_apply u)
  have r : ∀ a f, Λ a f ∈ (T'.ev ξ).range := fun a f => by
    have u : ∀ f ∈ m.A ⊤ ⊤, Λ a f ∈ (T'.ev ξ).range := m.aux_sym_4136 (S := ((T'.ev ξ).range.comap (Λ a)).toSubring)
      (fun c _ => Subalgebra.algebraMap_mem _ c) fun i => ⟨_, (aux_sym_3994 a i).symm⟩
    obtain ⟨n, f, d, rfl⟩ := T.aux_sym_8744 f
    letI := (T'.ev ξ).toRingHom.toAlgebra
    refine map_sum (Λ a) _ _ ▸ sum_mem fun j _ => ?_
    obtain ⟨P, p, q⟩ := (m.aux_lem_5776 (f j)).map_of_comp_eq (ψ.toAlgHom.toRingHom.comp
      (((Λ a).toRingHom.comp (m.A ⊤ ⊤).subtype).codRestrict (T'.ev ξ).range fun f => u f f.2)) (Λ a).toRingHom (RingHom.ext fun f => h_step_11656 ⟨_, u f f.2⟩)
    obtain ⟨v, z⟩ := aux_sym_3305.of_poly_ring_hom_lem_19 (.id _) p (fun z => aux_sym_6643 ξ j ((congrArg _ z).trans (map_zero _))) (g ((eval₂_at_apply (T'.ev ξ).toRingHom _).symm.trans
      ((eval₂_congr rfl (id a j _ (d j) _ _).symm rfl).trans ((scaleRoots_eval₂_mul _ _ _).trans ((mul_eq_zero_of_right _ q).trans (map_zero _).symm)))))
    exact ⟨v, mul_left_cancel₀ (aux_sym_6643 ξ j) ((map_mul _ _ _).symm.trans ((congrArg _ z).symm.trans (id a j _ (d j) _ _).symm))⟩
  obtain ⟨l, el⟩ : ∃ l : Fin N → T.R →ₐ[aux_sym_4014] T'.R, ∀ a f, T'.ev ξ (l a f) = Λ a f :=
    ⟨fun a => ψ.toAlgHom.comp ((Λ a).codRestrict _ (r a)), fun a f => h_step_11656 _⟩
  replace id := fun a j f d u i x => (map_mul _ _ _).symm.trans (congrArg (T'.ev x) (g ((map_mul _ _ _).trans ((congrArg _ (el a f)).trans (id a j f d u i)))))
  have aux_sym_5223 : ∀ a j f, T.aux_sym_235 j f → ∀ y, T'.ev y (l a f) = (T'.ev y (W a (ι y)) / aux_sym_6799 m (L.l y) (ι y)) ^ j * T.ev (L.l y) f := fun a j f d y =>
    mul_left_cancel₀ (aux_sym_6643 y j) (by
      rw [id a j f d, map_mul, map_pow, map_pow, aux_sym_5312, (L.ev.2 _ j f d).2, ← mul_assoc, ← mul_assoc, ← mul_pow, ← mul_pow, mul_assoc (L.s _ _),
        mul_div_cancel₀ (b := aux_sym_6799 m (L.l y) (ι y)) _ (n0 y), mul_comm (L.s _ _)])
  have aux_sym_7392 := fun a i => g ((el a _).trans (aux_sym_3994 a i))
  refine ⟨⟨L.l, N, l, _, b, ⟨aux_sym_3389, fun a j f d => ⟨of_complex_lem_237 g fun t => mul_left_cancel₀ ((eq_of_complex_lem_220 (aux_lem_17953 (aux_sym_197 m L _ _) j) t ξ).trans_ne
    (mul_ne_zero (pow_ne_zero _ t.ne_zero) (aux_sym_6643 ξ j))) ?_, aux_sym_5223 a j f d⟩⟩, fun y => (c y).imp fun a ⟨i, n⟩ z => n ?_⟩, rfl, rfl, rfl, fun a i => ⟨a, (aux_sym_7392 a i).symm⟩⟩
  · rw [id a j f d, eq_of_complex_lem_220 (aux_lem_10103 (aux_lem_17953 (h a _).1 j) (L.ev.2 _ j f d).1), eq_of_complex_lem_220 (aux_lem_17953 (aux_sym_197 m L _ _) j), mul_mul_mul_comm, id a j f d, add_comm, pow_add]
  · rw [← aux_sym_7392, aux_sym_5223 a 1 _ (m.aux_sym_7014 i), z, pow_one, zero_mul]
end aux_sym_4729.M.AuxNs3119
