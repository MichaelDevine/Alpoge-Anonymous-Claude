import Proofs.MvPolynomial.MvpolyPolyMatrixDefs7
import Proofs.MvPolynomial.MvpolyPolyMatrix237
import Proofs.IntermediateField.IntermediateFieldMvpolyPolyNeZero22
import Proofs.MvPolynomial.MvpolyIdealComplexLe2
import Proofs.Matrix.MatrixDetComplexDefs2
import Proofs.MvPolynomial.MvpolyPolyMatrix110
import Proofs.MvPolynomial.MvpolyPolyMatrixEqZero20
import Proofs.IntermediateField.IntermediateFieldMvpolyPoly142

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace aux_sym_4729.M.AuxNs6209
open aux_sym_6671 aux_sym_6671.aux_sym_4702 aux_sym_6671.aux_sym_4702.aux_sym_6157 Matrix MvPolynomial Set aux_sym_4729.K aux_sym_4729.AuxNs924
open Algebra (adjoin subset_adjoin adjoin_le)
open aux_sym_6671.AuxNs6506 (aux_lem_31761 aux_lem_451)
open aux_sym_6671.aux_sym_4702.aux_sym_9577 (aux_lem_19101 aux_sym_3263)

variable {R r j k : ℕ} {σ κ : Type} [Fintype σ] [Fintype κ]
theorem aux_sym_5606 (j R : ℕ) : R ≤ A j R := Function.id_le_iterate_of_id_le (fun x => (lt_ack_right 6 x).le) j R
theorem aux_sym_7019 : A j (A k R) = A (j + k) R := (Function.iterate_add_apply _ _ _ _).symm
theorem aux_sym_5053 (b : aux_sym_6058 R) : aux_sym_6058 (A j R) := b.trans (aux_sym_5606 j R)
theorem small {β : Type} [AuxNs165 ℂ β] (b : aux_sym_6058 R) (c : aux_decl_368 ℂ β ≤ A 1 R) {x : β} (h : aux_sym_9152 ℂ (A 2 (A 1 R)) () x) : auxDef_6426 ℂ (A 4 R) x :=
  AuxNs366.aux_sym_8548.1 Unit β _ (aux_sym_5053 (aux_sym_5053 b)) (Nat.zero_le _) (c.trans (aux_sym_5606 2 _)) () x nofun h
omit [Fintype σ] in
theorem lift {P : MvPolynomial σ ℂ} (h : AuxNs30 R P) : ∃ G : MvPolynomial σ aux_sym_4014, map (algebraMap aux_sym_4014 ℂ) G = P := by
  refine mem_range_map_iff_coeffs_subset.2 fun c u => ?_
  obtain ⟨μ, -, rfl⟩ := mem_coeffs_iff.1 u
  obtain ⟨p, p0, -, -, e⟩ := h.2 μ
  exact ⟨⟨_, mem_algebraicClosure_iff.2 (IsAlgebraic.extendScalars (algebraMap ℤ ℚ).injective_int ⟨p, p0, e⟩)⟩, rfl⟩
omit [Fintype σ] in
theorem aux_lem_23168 {G : MvPolynomial σ aux_sym_4014} (h : AuxNs30 R (map (algebraMap aux_sym_4014 ℂ) G)) : AuxNs30 R G :=
  ⟨by simpa only [totalDegree, support_map_of_injective G (algebraMap aux_sym_4014 ℂ).injective] using h.1,
    fun μ => K.AuxNs6209.aux_sym_7484 (algebraMap aux_sym_4014 ℂ) (coeff_map (algebraMap aux_sym_4014 ℂ) G μ ▸ h.2 μ)⟩
theorem aux_decl_448 (b : aux_sym_6058 R) (n : Fintype.card σ ≤ R) {P Q : MvPolynomial σ ℂ} (p : AuxNs30 R P) (P0 : P ≠ 0) (d : Q ∣ P) {μ} (e : Q.coeff μ = 1) :
    AuxNs30 (A 4 R) Q := by
  classical
  have : aux_sym_2733 (aux_sym_4813 b) (Fintype.card σ) 0 := ⟨n⟩
  have := aux_sym_360.aux_sym_1783 (s := aux_sym_4813 b) p
  have q := coeff_eq_of_mvpoly_lem_9 ((totalDegree_le_of_dvd_of_isDomain d P0).trans p.1)
  obtain ⟨μ, rfl⟩ : μ ∈ range (aux_sym_1403 : aux_sym_5412 σ R → _) := by_contra fun z => one_ne_zero (e.symm.trans (q ▸ coeff_eq_zero_lem_10 _ z))
  obtain ⟨Q', rfl⟩ := d
  have aux_sym_4494 : {c : aux_sym_5412 σ R → ℂ | (aux_sym_9551 c).coeff (aux_sym_1403 μ) = 1 ∧ aux_sym_9551 c ∣ Q * Q'}.Finite :=
    (mvpoly_coeff_eq_lem_47 P0 (aux_sym_1403 μ)).preimage (f := aux_sym_9551) fun c _ c' _ z => funext fun m => by rw [← coeff_eq_lem_174 c, z, coeff_eq_lem_174]
  have w := (AuxNs366.aux_lem_6471 Unit (aux_sym_5412 σ R → ℂ) _ (aux_sym_5053 b) (Nat.zero_le _) (aux_le_lem_3231 b _) (fun _ u => u.2 μ = 1 ∧ ∃ c : aux_sym_5412 σ R → ℂ, ∀ w : σ → ℂ,
    eval w (aux_sym_9551 u.2) * eval w (aux_sym_9551 c) = eval w (Q * Q')) (aux_lem_3209 b) () () (fun m => Q.coeff (aux_sym_1403 m)) ⟨e, fun m => Q'.coeff (aux_sym_1403 m), fun w => by
      rw [q, coeff_eq_of_mvpoly_lem_9 ((totalDegree_le_of_dvd_of_isDomain (Dvd.intro_left _ rfl) P0).trans p.1), map_mul]⟩).2
    (by
      refine aux_sym_4494.countable.mono ?_
      rintro c ⟨u, c', v⟩
      exact ⟨(coeff_eq_lem_174 c μ).trans u, aux_sym_9551 c', MvPolynomial.funext fun w => by rw [← v, ← map_mul]⟩)
  exact q ▸ of_card_lem_56 (fun m => small b (aux_le_lem_3231 b _) w.1 (m, ())) ((aux_le_lem_3231 b _).trans (aux_sym_5606 3 _))
section
variable (b : aux_sym_6058 R) (n : Fintype.card κ ≤ R) {V : (κ → ℂ) → Prop} (hV : aux_sym_7604 R V)
include b n hV
theorem aux_decl_271 : (aux_sym_7604 (A 1 R) fun p : Unit × (κ → ℂ) => V p.2) ∧ aux_decl_368 ℂ (κ → ℂ) ≤ A 1 R := by
  have : aux_sym_2733 (aux_sym_4813 b) (Fintype.card κ) 0 := ⟨n⟩
  have := (aux_sym_7622.aux_decl_157 (s := aux_sym_4813 b) hV).comp
  exact ⟨aux_lem_3209 b, aux_le_lem_3231 b _⟩
variable (l : r ≤ R)
include l
theorem aux_decl_247 : (aux_sym_7604 (A 1 R) fun p : Matrix (Fin r) κ ℂ × (Fin r → ℂ) => ∃ w, V w ∧ p.2 = p.1 *ᵥ w) ∧ aux_decl_368 ℂ (Matrix (Fin r) κ ℂ) ≤ A 1 R := by
  have : aux_sym_2733 (aux_sym_4813 b) (Fintype.card κ) 0 := ⟨n⟩
  have : aux_sym_2733 (aux_sym_4813 b) r 0 := ⟨l⟩
  have := (aux_sym_7622.aux_decl_157 (s := aux_sym_4813 b) hV).comp
  exact ⟨aux_lem_3209 b, aux_le_lem_3231 b _⟩
theorem aux_decl_328 {g : (κ → ℂ) × ℂ → ℂ} (h : aux_sym_7951 ℂ R g) {π : Matrix (Fin r) κ ℤ} (s : ∀ b i, |π b i| ≤ R) : (aux_sym_7604 (A 1 R) fun p : (Fin r → ℂ) × ℂ =>
    ∃ w, V w ∧ p.1 = π.map (Int.cast : ℤ → ℂ) *ᵥ w ∧ g (w, p.2) = 0 ∧ ∃ t, ¬ g (w, t) = 0) ∧ aux_decl_368 ℂ (Fin r → ℂ) ≤ A 1 R := by
  have : aux_sym_2733 (aux_sym_4813 b) (Fintype.card κ) 0 := ⟨n⟩
  have : aux_sym_2733 (aux_sym_4813 b) r 0 := ⟨l⟩
  have : ∀ x y, aux_sym_2733 (aux_sym_4813 b) (π x y).natAbs 0 := fun x y => ⟨Int.ofNat_le.1 ((Int.natCast_natAbs _).trans_le (s x y))⟩
  have := (aux_sym_7622.aux_decl_157 (s := aux_sym_4813 b) hV).comp
  have := (aux_sym_360.aux_decl_157 (s := aux_sym_4813 b) h).comp
  exact ⟨aux_lem_3209 b, aux_le_lem_3231 b _⟩
omit hV in
theorem aux_lem_570 {V : (κ → ℂ) × (Option (Fin r) → ℂ) → Prop} (hV : aux_sym_7604 R V) : (aux_sym_7604 (A 1 R) fun p : (Fin r → ℂ) × ℂ =>
    ∃ w, V w ∧ w.2 none = p.2 ∧ ∀ b, w.2 (some b) = p.1 b) ∧ aux_decl_368 ℂ (Fin r → ℂ) ≤ A 1 R := by
  have : aux_sym_2733 (aux_sym_4813 b) (Fintype.card κ) 0 := ⟨n⟩
  have : aux_sym_2733 (aux_sym_4813 b) r 0 := ⟨l⟩
  have := (aux_sym_7622.aux_decl_157 (s := aux_sym_4813 b) hV).comp
  exact ⟨aux_lem_3209 b, aux_le_lem_3231 b _⟩
end

variable {T : aux_sym_6157} (m : T.aux_sym_6412) {π : Matrix (Fin r) m.κ ℤ} {x : Fin r → T.R}
theorem aux_sym_407 : auxDef_9569 := aux_sym_4729.K.AuxNs3201.aux_sym_407 AuxNs366.aux_sym_8293 AuxNs366.aux_sym_4696 AuxNs366.aux_sym_8548 AuxNs366.aux_lem_10622 AuxNs366.aux_lem_6471
omit [Fintype σ] in
theorem aux_lem_7174 (y : T.X) (u : σ → T.R) (G : MvPolynomial σ aux_sym_4014) :
    aeval (fun i => T.ev y (u i)) (map (algebraMap aux_sym_4014 ℂ) G) = T.ev y (aeval u G) :=
  (aeval_map_algebraMap ℂ _ G).trans (comp_aeval_apply u (T.ev y) G).symm
theorem aux_sym_3469 (π : Matrix (Fin r) m.κ ℤ) (y : T.X) :
    (fun b => T.ev y ((π.map (Int.cast : ℤ → T.R) *ᵥ m.z) b)) = π.map (Int.cast : ℤ → ℂ) *ᵥ aux_sym_6799 m y := funext fun b => by
  simp [mulVec, dotProduct, aux_sym_6799]
theorem aux_sym_10982 (f : T.R) : IsIntegral (adjoin aux_sym_4014 (range m.z)) f :=
  (m.aux_lem_5776 f).map_of_comp_eq (Subring.inclusion (m.aux_sym_4136 (S := (adjoin aux_sym_4014 (range m.z)).toSubring)
    (fun c _ => Subalgebra.algebraMap_mem _ c) fun i => subset_adjoin ⟨i, rfl⟩)) (RingHom.id _) rfl
theorem of_subalgebra_lem_21 {S : Subalgebra aux_sym_4014 T.R} (h : ∀ i, IsIntegral S (m.z i)) (f : T.R) : IsIntegral S f :=
  aux_lem_31761 (fun _ u => adjoin_le (S := (integralClosure _ T.R).restrictScalars aux_sym_4014) (range_subset_iff.2 h) u) (aux_sym_10982 m f)
include m in
theorem gen : ∃ ξ : T.X, AuxStruct27 ξ := by
  have : Countable aux_sym_4014 := ((Algebraic.countable ℚ ℂ).mono fun x u => mem_algebraicClosure_iff.1 u).to_subtype
  have : Algebra.FiniteType aux_sym_4014 (adjoin aux_sym_4014 (range m.z)) := (Subalgebra.fg_iff_finiteType _).1 (Subalgebra.fg_def.2 ⟨_, finite_range _, rfl⟩)
  obtain ⟨φ, i⟩ := K.R.aux_sym_8372 (k := aux_sym_4014) (B := adjoin aux_sym_4014 (range m.z))
  obtain ⟨y, -⟩ := aux_sym_9577.aux_sym_4985 m
  obtain ⟨c, u, v⟩ := ((m.aux_sym_8060 _).1 ⟨y, rfl⟩).1
  let ζ : m.κ → adjoin aux_sym_4014 (range m.z) := fun i => ⟨_, subset_adjoin ⟨i, rfl⟩⟩
  have e : ∀ P : MvPolynomial m.κ aux_sym_4014, (aeval ζ P).1 = aeval m.z P := comp_aeval_apply ζ (Subalgebra.val _)
  obtain ⟨ξ, q⟩ := (m.aux_sym_8060 fun i => φ (ζ i)).2 ⟨⟨c, u, fun j a z => v j a ((congrArg (fun t => T.ev y t.1)
    ((map_eq_zero_iff φ i).1 z)).trans (map_zero _))⟩, fun P z => by
      rw [← comp_aeval_apply, show aeval ζ P = 0 from Subtype.ext ((e P).trans z), map_zero]⟩
  refine ⟨ξ, (injective_iff_map_eq_zero _).2 fun f z => by_contra fun aux_sym_1305 => ?_⟩
  obtain ⟨⟨_, a⟩, a0, t, w⟩ := (aux_sym_10982 m f).isAlgebraic.exists_nonzero_dvd (mem_nonZeroDivisors_of_ne_zero aux_sym_1305)
  obtain ⟨P, rfl⟩ := (Algebra.adjoin_range_eq_range_aeval aux_sym_4014 m.z).le a
  refine a0 ((Subtype.ext (e P)).symm.trans ((map_eq_zero_iff φ i).1 ?_))
  rw [comp_aeval_apply, q, ← comp_aeval_apply, show aeval m.z P = f * t from w, map_mul, z, zero_mul]
variable {m}
theorem aeval_lem_57 (a : AlgebraicIndependent aux_sym_4014 x) (c : ∀ i, IsIntegral (adjoin aux_sym_4014 (range x)) (m.z i)) (f : T.R) :
    (aeval (R := aux_sym_4014) x).toRingHom.IsIntegralElem f :=
  letI := (aeval (R := aux_sym_4014) x).toRingHom.toAlgebra
  (of_subalgebra_lem_21 m c f).map_of_comp_eq a.aevalEquiv.symm.toRingEquiv.toRingHom (RingHom.id _) (RingHom.ext fun u =>
    (a.algebraMap_aevalEquiv _).symm.trans (congrArg _ (a.aevalEquiv.apply_symm_apply u)))
theorem aux_sym_347 {f : T.R} (i : (aeval (R := aux_sym_4014) x).toRingHom.IsIntegralElem f) (a : Fin r → ℂ) :
    {c | ∃ y, (fun b => T.ev y (x b)) = a ∧ c = T.ev y f}.Finite := by
  obtain ⟨q, aux_sym_1323, aux_sym_1492⟩ := i
  refine (Polynomial.finite_setOf_isRoot (aux_sym_1323.map (aeval (R := aux_sym_4014) a).toRingHom).ne_zero).subset ?_
  rintro _ ⟨y, rfl, rfl⟩
  rw [← comp_aeval]
  exact (Polynomial.eval_map _ _).trans ((Polynomial.hom_eval₂ _ _ (T.ev y).toRingHom _).symm.trans
    ((congrArg (T.ev y) aux_sym_1492).trans (map_zero _)))
theorem aux_decl_78 (b : aux_sym_6058 R) (l : r ≤ R) (a : AlgebraicIndependent aux_sym_4014 x) (i : ∀ f, (aeval (R := aux_sym_4014) x).toRingHom.IsIntegralElem f) (f : T.R) {ξ}
    (G : AuxStruct27 ξ) (h : aux_sym_9152 ℂ (A 2 (A 1 R)) (fun b => T.ev ξ (x b)) (T.ev ξ f)) :
    ∃ Q : Polynomial (MvPolynomial (Fin r) aux_sym_4014), Q.Monic ∧ Irreducible Q ∧ Q.natDegree ≤ A 8 R ∧ (∀ i, AuxNs30 (A 8 R) (Q.coeff i)) ∧
      Q.eval₂ (aeval x : _ →ₐ[aux_sym_4014] T.R) f = 0 := by
  let := (aeval (R := aux_sym_4014) x).toRingHom.toAlgebra
  have := (faithfulSMul_iff_algebraMap_injective (MvPolynomial (Fin r) aux_sym_4014) T.R).2 a
  replace i : ∀ f : T.R, IsIntegral (MvPolynomial (Fin r) aux_sym_4014) f := i
  obtain ⟨P, p, e, t, e'⟩ := h ()
  have : aux_sym_2733 (aux_sym_4813 b) r 0 := ⟨l⟩
  have aux_sym_5404 : aux_sym_6058 (A 2 (A 1 R)) := aux_sym_5053 (aux_sym_5053 b)
  have n1 : Fintype.card (Option (Fin r)) ≤ A 2 (A 1 R) := (aux_le_lem_3231 b _).trans (aux_sym_5606 2 _)
  have p' := aux_sym_2248 (of_mvpoly_card_lem_2 (τ := (Fin r × Unit) ⊕ Unit) n1 ((aux_le_lem_3231 b _).trans (aux_sym_5606 2 _)) (K.P.aux_sym_105 aux_sym_5404)
    (f := fun j => X (j.elim (some ·.1) fun _ => none)) (fun _ => aux_sym_10128 (K.P.aux_sym_105 aux_sym_5404) _) p) (aux_le_lem_5047 aux_sym_5404)
  have v : ∀ t, aeval (fun o : Option _ => o.elim t fun b => T.ev ξ (x b)) (bind₁ (fun j : (Fin r × Unit) ⊕ Unit =>
      X (j.elim (some ·.1) fun _ => none)) P) = ev (fun b => T.ev ξ (x b), t) P := fun t => (aeval_bind₁ _ _ _).trans
    (congrArg (eval · P) (funext (Sum.rec (fun _ => aeval_X _ _) fun _ => aeval_X _ _)))
  obtain ⟨H, aux_sym_2954⟩ := lift p'
  rw [← aux_sym_2954] at p' v
  have d : minpoly (MvPolynomial (Fin r) aux_sym_4014) f ∣ optionEquivLeft aux_sym_4014 _ H := minpoly.isIntegrallyClosed_dvd (i f) (by
    have := (aux_lem_7174 ξ (fun o : Option _ => o.elim f x) H).symm.trans ((congrArg (aeval · _)
      (funext (Option.rec rfl fun _ => rfl))).trans ((v _).trans e))
    refine Eq.trans ?_ ((map_eq_zero_iff _ G).1 this)
    exact RingHom.congr_fun (ringHom_ext (f := (Polynomial.eval₂RingHom (aeval (R := aux_sym_4014) x).toRingHom f).comp
      (optionEquivLeft aux_sym_4014 (Fin r)).toRingEquiv.toRingHom) (g := (aeval (R := aux_sym_4014) fun o : Option _ => o.elim f x).toRingHom)
      (by simp) (Option.rec (by simp) (by simp))) H)
  obtain ⟨Q, aux_sym_1855⟩ := (optionEquivLeft aux_sym_4014 (Fin r)).surjective (minpoly (MvPolynomial (Fin r) aux_sym_4014) f)
  have s : AuxNs30 (A 8 R) Q := aux_lem_23168 (aux_decl_448 (aux_sym_5053 aux_sym_5404) (n1.trans (aux_sym_5606 1 _)) p' (fun z => e' (by rw [← v, z, map_zero]))
    (_root_.map_dvd _ ((map_dvd_iff (optionEquivLeft aux_sym_4014 (Fin r))).1 (aux_sym_1855 ▸ d))) (by
      rw [coeff_map, ← optionEquivLeft_coeff_coeff aux_sym_4014 Q _ 0, aux_sym_1855, (minpoly.monic (i f)).coeff_natDegree]; simp))
  refine ⟨_, minpoly.monic (i f), minpoly.irreducible (i f), ?_, fun j => ?_, minpoly.aeval _ f⟩ <;> rw [← aux_sym_1855]
  · exact (natDegree_optionEquivLeft _ _).trans_le ((degreeOf_le_totalDegree _ _).trans s.1)
  · exact ⟨(totalDegree_coeff_optionEquivLeft_le _ _ Q j).trans s.1, fun μ => (optionEquivLeft_coeff_coeff aux_sym_4014 Q j μ).symm ▸ s.2 _⟩
variable (b : aux_sym_6058 R) (n : Fintype.card m.κ ≤ R) (hV : aux_sym_7604 R (· ∈ range (aux_sym_6799 m)))
include b n hV
theorem mvpoly_poly_eq_zero_of_complex_lem (l : r ≤ R) (N : aux_sym_2934 m R π x) (f : T.R) {ξ} (G : AuxStruct27 ξ) (h : aux_sym_9152 ℂ R (aux_sym_6799 m ξ) (T.ev ξ f)) :
    ∃ Q : Polynomial (MvPolynomial (Fin r) aux_sym_4014), Q.Monic ∧ Irreducible Q ∧ Q.natDegree ≤ A 8 R ∧ (∀ i, AuxNs30 (A 8 R) (Q.coeff i)) ∧
      Q.eval₂ (aeval x : _ →ₐ[aux_sym_4014] T.R) f = 0 := by
  have i := aeval_lem_57 N.ind N.int
  have ex : ∀ y, (fun b => T.ev y (x b)) = π.map (Int.cast : ℤ → ℂ) *ᵥ aux_sym_6799 m y := fun y => by rw [N.eq]; exact aux_sym_3469 m π y
  obtain ⟨P, p, e, t⟩ := h ()
  obtain ⟨c1, c2⟩ := aux_decl_328 b n hV l (g := fun a => ev a P) (fun _ => ⟨P, p, fun _ => rfl⟩) N.sz
  exact aux_decl_78 b l N.ind i f G ((AuxNs366.aux_lem_6471 _ _ _ (aux_sym_5053 b) c2 (aux_le_lem_3231 b _) _ c1 () (fun b => T.ev ξ (x b)) (T.ev ξ f)
      ⟨_, ⟨ξ, rfl⟩, ex ξ, e, t⟩).2 (by
    obtain ⟨o, -, -, aux_sym_9003⟩ := K.R.opt P
    obtain ⟨ρ, aux_sym_6212⟩ : ∃ ρ : (m.κ → ℂ) → Polynomial ℂ, ∀ w t, (ρ w).eval t = ev (w, t) P := ⟨_, fun w t => ((Polynomial.eval_map _ _).trans
      (aux_sym_9003 ℂ w t)).trans (congrArg (eval · P) (funext (Sum.rec (fun _ => rfl) fun _ => rfl)))⟩
    refine (((Finite.pi' fun j => aux_sym_347 (i (m.z j)) fun b => T.ev ξ (x b)).biUnion fun w _ => (ρ w).roots.finite_toSet).subset ?_).countable
    rintro c ⟨_, ⟨y, rfl⟩, u, v, s, v'⟩
    exact mem_biUnion (x := aux_sym_6799 m y) (fun j => ⟨y, (ex y).trans u.symm, rfl⟩) ((Polynomial.mem_roots fun z =>
      v' (by rw [← aux_sym_6212, z, Polynomial.eval_zero])).2 ((aux_sym_6212 _ _).trans v)))).1
theorem matrix_le_lem_34 : ∃ (π : Matrix (Fin (T.n + 1)) m.κ ℤ) (x : _), T.n + 1 ≤ R ∧ aux_sym_2934 m (A 6 R) π x := by
  have aux_sym_3994 : ∀ {r} (π : Fin r → m.κ → ℤ), (fun b => ∑ i, π b i • m.z i) = (of π).map (Int.cast : ℤ → T.R) *ᵥ m.z := fun π =>
    funext fun b => Finset.sum_congr rfl fun _ _ => zsmul_eq_mul _ _
  obtain ⟨r, π, s, a, c⟩ := aux_lem_979 (k := aux_sym_4014) (n := A 5 R) m.z fun r l π h => by
    obtain ⟨c1, c2⟩ := aux_decl_247 b n hV (l.trans n)
    have I := ((aux_sym_407 _ _ _ _ ((of π).map Int.cast) (aux_sym_5053 b) c2 ((Fintype.card_fin r).trans_le ((l.trans n).trans (aux_sym_5606 1 R))) c1).2 _
      (mem_insert _ _)).1
    rw [aux_sym_3994] at h ⊢
    by_contra z
    refine h (algebraicIndependent_iff.2 fun P u => (map_eq_zero_iff _ (map_injective _ (algebraMap aux_sym_4014 ℂ).injective)).1
      ((I.trans (Ideal.span_eq_bot.2 fun g v => by_contra fun aux_sym_6713 => z ((aux_sym_6495 T.ev T.ind aux_sym_6713 fun y =>
        v.1 _ ⟨_, ⟨y, rfl⟩, aux_sym_3469 m _ y⟩).imp fun _ w => ⟨w.1, w.2.1.trans v.2, w.2.2⟩))).le ?_))
    rintro w ⟨_, ⟨y, rfl⟩, e⟩
    rw [show w = _ from e.trans (aux_sym_3469 m (of π) y).symm, aux_lem_7174, u, map_zero]
  obtain ⟨π₀, h⟩ := aux_sym_3263 m
  obtain ⟨-, a₀, c₀⟩ := h _ rfl
  obtain rfl : r = T.n + 1 := le_antisymm (aux_lem_451 a fun _ => (of_subalgebra_lem_21 m c₀ _).isAlgebraic) (aux_lem_451 a₀ fun _ => (of_subalgebra_lem_21 m c _).isAlgebraic)
  have aux_sym_7089 : aux_sym_6058 (A 5 R) := aux_sym_5053 b
  have : aux_sym_2733 (aux_sym_4813 aux_sym_7089) (Fintype.card m.κ) 0 := ⟨n.trans (aux_sym_5606 5 R)⟩
  refine ⟨of π, _, le_trans (aux_lem_451 (x := m.z ∘ (Fintype.equivFin _).symm) a fun _ => ?_) n,
    fun i j => (s i j).trans (Int.ofNat_le.2 (aux_le_lem_3231 aux_sym_7089 _)), aux_sym_3994 π, a, c⟩
  rw [EquivLike.range_comp]
  exact (aux_sym_10982 m _).isAlgebraic
omit b n hV
variable {F : ℕ → ℕ} (g : AuxStruct114 F)
include g
theorem aux_lem_11887 : mvpolyPolyMatrixDef_5 (aux_sym_4729.aux_sym_8270 F) := fun _ _ R h _ _ _ l N f _ G t => (mvpoly_poly_eq_zero_of_complex_lem h.1 h.2.1 h.2.2.2.2.2 l N f G t).imp fun _ u =>
  ⟨u.1, u.2.1, u.2.2.1.trans (aux_sym_4136 g (by omega) R), fun i => aux_sym_2248 (u.2.2.2.1 i) (aux_sym_4136 g (by omega) R), u.2.2.2.2⟩
theorem aux_lem_20797 (aux_sym_8744 : auxDef_6583 F) : mvpolyPolyAlgHomDef_27 (aux_sym_4729.aux_sym_8270 F) := fun T m R ⟨b, n, aux_sym_5336, aux_sym_5555, aux_sym_3657, hV⟩ x f s a c t => by
  obtain ⟨ξ, G⟩ := gen m
  have u : ∀ R, R ≤ F R := fun R => (aux_sym_5606 9 R).trans (g.le R)
  have : aux_sym_2733 (aux_sym_4813 b) T.n 0 := ⟨aux_sym_5555⟩
  have l : Fintype.card (Option (Fin (T.n + 1))) ≤ F R := (aux_le_lem_3231 b _).trans (aux_sym_4136 g (n := 1) (by omega) R)
  have h := aux_sym_8744 T m _ ⟨b.trans (u R), n.trans (u R), aux_sym_5336.trans (u R), aux_sym_5555.trans (u R), aux_sym_3657.trans (u R), K.P.aux_lem_13039 hV (u R)⟩ _
    (fun o : Option _ => o.elim f x) l fun o => (show AuxNs367 m R (o.elim f x) from o.rec t s).imp fun _ q =>
      ⟨q.1, q.2.1.trans (u R), fun i => (q.2.2.1 i).imp fun _ p => ⟨aux_sym_2248 p.1 (u R), p.2⟩, q.2.2.2⟩
  have aux_sym_6691 : aux_sym_6058 (F (F R)) := (b.trans (u R)).trans (u _)
  have aux_sym_1247 : T.n + 1 ≤ F (F R) := ((Nat.le_succ _).trans (by simpa using l)).trans (u _)
  have i := aeval_lem_57 a c
  obtain ⟨c1, c2⟩ := aux_lem_570 aux_sym_6691 ((n.trans (u R)).trans (u _)) aux_sym_1247 h
  have e := (aux_sym_4136 g (j := 8) (n := 97) (by omega) (F (F R))).trans_eq (Function.iterate_add_apply F 97 2 R).symm
  exact (aux_decl_78 aux_sym_6691 aux_sym_1247 a i f G ((AuxNs366.aux_lem_6471 _ _ _ (aux_sym_5053 aux_sym_6691) c2 (aux_le_lem_3231 aux_sym_6691 _) _ c1 () (fun b => T.ev ξ (x b)) (T.ev ξ f)
    ⟨_, ⟨ξ, rfl⟩, rfl, fun _ => rfl⟩).2 (by
      refine (aux_sym_347 (i f) fun b => T.ev ξ (x b)).countable.mono ?_
      rintro _ ⟨_, ⟨y, rfl⟩, v, w⟩
      exact ⟨y, funext w, v.symm⟩)).1).imp fun _ q => ⟨q.1, q.2.1, q.2.2.1.trans e, fun i => aux_sym_2248 (q.2.2.2.1 i) e, q.2.2.2.2⟩
theorem aux_lem_13842 : polyMatrixAevalDef (aux_sym_4729.aux_sym_8270 F) := fun T m R ⟨b, n, _, _, _, hV⟩ => by
  classical
  obtain ⟨π, x, l, N⟩ := matrix_le_lem_34 b n hV
  obtain ⟨ξ, G⟩ := gen m
  have := IsIntegrallyClosed.of_equiv N.ind.aevalEquiv.toRingEquiv
  have := charZero_of_injective_algebraMap (algebraMap aux_sym_4014 (adjoin aux_sym_4014 (range x))).injective
  have u := aux_sym_5606 6 R
  obtain ⟨s, h⟩ := aux_sym_168 (n := A 14 R) m.z N.int fun i => by
    obtain ⟨Q, aux_sym_1323, -, aux_sym_1492, -, aux_sym_4257⟩ := mvpoly_poly_eq_zero_of_complex_lem (aux_sym_5053 b) (n.trans u) (K.P.aux_lem_13039 hV u) (l.trans u) N (m.z i) G (aux_lem_21178 (R := A 5 R) (aux_sym_5053 b)
      (n.trans (aux_sym_5606 5 R)) (aux_sym_10128 (K.P.aux_sym_105 (aux_sym_5053 b)) i) (mvpoly_lem_295 (aux_lem_17504 (c := 1) (Int.ofNat_le.2 (K.P.aux_sym_105 (k := 1) (aux_sym_5053 b))) (K.P.aux_sym_105 (aux_sym_5053 b))))
      (by simp) (by simp [aux_sym_6799]))
    refine ⟨_, (aux_sym_1323.map N.ind.aevalEquiv.toRingEquiv.toRingHom).ne_zero, Polynomial.natDegree_map_le.trans aux_sym_1492,
      (Polynomial.eval₂_map _ _ _).trans (Eq.trans ?_ aux_sym_4257)⟩
    exact congrArg (Q.eval₂ · _) (RingHom.ext N.ind.algebraMap_aevalEquiv)
  have aux_sym_7089 : aux_sym_6058 (A 14 R) := aux_sym_5053 b
  have : aux_sym_2733 (aux_sym_4813 aux_sym_7089) (Fintype.card m.κ) 0 := ⟨n.trans (aux_sym_5606 14 R)⟩
  exact ⟨π, x, s, ⟨fun i j => (N.sz i j).trans (Int.ofNat_le.2 (aux_sym_4136 g (by omega) R)), N.eq, N.ind, N.int⟩, fun i =>
    ⟨(h i).1.trans (Int.ofNat_le.2 ((aux_le_lem_3231 aux_sym_7089 _).trans (aux_sym_7019.trans_le (aux_sym_4136 g (by omega) R)))), (h i).2⟩⟩
theorem aux_lem_1093 : auxDef_4192 (aux_sym_4729.aux_sym_8270 F) := fun T m R M => by
  obtain ⟨π, x, s, ⟨p, rfl, a, c⟩, h⟩ := aux_lem_13842 g T m R M
  obtain ⟨b, n, -, -, -, hV⟩ := M
  obtain ⟨c1, c2⟩ := aux_decl_271 b n hV
  obtain ⟨ξ, G⟩ := gen m
  refine ⟨le_antisymm (fun P u => K.R.ideal_mem_of_mvpoly_alg_hom_lem_3 (L := ℂ) ((((aux_sym_407 _ _ _ _ () (aux_sym_5053 b) (Nat.zero_le _) (n.trans (aux_sym_5606 1 R)) c1).2 _
    (mem_insert _ _)).2 nofun).trans_le (Ideal.span_mono fun f v => ?_) ?_)) (Ideal.span_le.2 fun _ => And.right), ⟨ξ, G⟩, ?_, π, s,
      fun i => ⟨(h i).1, fun j => p j i⟩, a, fun i => ⟨c i, ?_⟩⟩
  · obtain ⟨f, rfl⟩ := lift v.2
    exact ⟨f, ⟨aux_sym_2248 (aux_lem_23168 v.2) (aux_sym_7019.trans_le (aux_sym_4136 g (by omega) R)), aux_lem_19101 fun y => (aux_lem_7174 y _ f).symm.trans (v.1 _ ⟨y, rfl⟩)⟩, rfl⟩
  · rintro _ ⟨y, rfl⟩
    exact (aux_lem_7174 y _ P).trans ((congrArg _ u).trans (map_zero _))
  · obtain ⟨_, ⟨y, rfl⟩, t⟩ := (AuxNs366.aux_lem_6471 _ _ _ (aux_sym_5053 b) (Nat.zero_le _) c2 _ c1 () () _ ⟨ξ, rfl⟩).1
    exact ⟨y, fun j => aux_sym_8505 (small b c2 t j) (aux_sym_4136 g (by omega) R)⟩
  have k := (h i).2
  have := IsIntegrallyClosed.of_equiv a.aevalEquiv.toRingEquiv
  have i' := of_subalgebra_lem_21 m c
  generalize π.map (Int.cast : ℤ → T.R) *ᵥ m.z = x at *
  generalize ∑ i, s i • m.z i = y at *
  have := charZero_of_injective_algebraMap (algebraMap aux_sym_4014 (adjoin aux_sym_4014 (range x))).injective
  obtain ⟨t, t1, d, d0, e⟩ := (i' _).isAlgebraic.exists_nonzero_eq_adjoin_mul (mem_nonZeroDivisors_of_ne_zero fun z =>
    (Polynomial.degree_derivative_lt (minpoly.ne_zero (i' y))).not_ge (minpoly.IsIntegrallyClosed.degree_le_of_ne_zero
      (fun w => (minpoly.natDegree_pos (i' y)).ne' (Polynomial.natDegree_eq_zero_of_derivative_eq_zero w)) z))
  refine ⟨d.1, d.2, fun z => d0 (Subtype.ext z), ?_⟩
  rw [← union_singleton, Algebra.adjoin_union_eq_adjoin_adjoin, ← show _ = d.1 from e, mul_right_comm]
  exact mul_mem k (adjoin_le (singleton_subset_iff.2 (Polynomial.aeval_mem_adjoin_singleton _ y)) t1)

end aux_sym_4729.M.AuxNs6209
