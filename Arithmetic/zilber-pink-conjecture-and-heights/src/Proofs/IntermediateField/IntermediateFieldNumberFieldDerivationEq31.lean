import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation92
import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly142

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_5162.M
open MvPowerSeries aux_sym_6671.aux_sym_4504 aux_sym_6671.aux_sym_4504.aux_sym_5200 aux_sym_6671.aux_sym_4504.aux_sym_6424 aux_sym_6671.L Matrix Ideal.Quotient Topology
open Filter hiding mk map_map

theorem eq_of_ring_hom_lem_257 {R B : Type} [CommRing R] [CommRing B] {f f' : R →+* B} (u : Rˣ) (h : f u = f' u) : f u⁻¹.1 = f' u⁻¹.1 :=
  (u.isUnit.map f).mul_left_cancel (by rw [← map_mul, h, ← map_mul, u.mul_inv, map_one, map_one])
open Polynomial in
theorem eq_zero_of_derivation_ring_hom_lem {O R : Type} [CommRing O] [IsDomain O] [CharZero O] [CommRing R] [IsDomain R] {o : O →+* R} (i : ∀ a, o a = 0 → a = 0)
    {a : O} (h : IsIntegral ℤ a) (d : Derivation ℤ R R) : d (o a) = 0 := by
  have e : ∀ P : ℤ[X], aeval (o a) P = o (aeval a P) := aeval_algHom_apply o.toIntAlgHom a
  have := d.map_aeval (minpoly ℤ a) (o a)
  rw [e, e, minpoly.aeval, map_zero, map_zero] at this
  exact (mul_eq_zero.1 this.symm).resolve_left fun z => (degree_derivative_lt (minpoly.ne_zero h)).not_ge
    (minpoly.IsIntegrallyClosed.degree_le_of_ne_zero (mt derivative_eq_zero.1 (minpoly.natDegree_pos h).ne') (i _ z))

variable {D : AuxStruct54} {aux_sym_10149 : D.AuxNs171} {s : AuxStruct242} {K : IntermediateField ℚ ℂ} {N : ℕ} {g : AuxNs6498.DerivationMatrixDetStruct aux_sym_10149 s.s K N} {σ τ : Type} [Fintype σ]
  [Fintype τ] {ψ : g.R →+* aux_sym_4890 σ} {Y G : aux_sym_5046 s.s.N (aux_sym_4890 σ)} {W : aux_sym_3583 s.s.N (aux_sym_4890 σ)} {x : g.R →+* ℂ} {η : aux_sym_4890 σ →+* aux_sym_4890 τ} {Λ : aux_sym_5566.AuxStruct24 s.l}
section
variable {B B' : Type} [CommRing B] [CommRing B'] (j : ℂ →+* B) {q q' Y : aux_sym_5046 s.s.N B} {Z W : aux_sym_3583 s.s.N B}
theorem ring_hom_aux_2 (a : AuxNs1402 s.H s.μ Λ Z) (f : B →+* B') : AuxNs1402 s.H s.μ Λ (f ∘ Z) := fun i e => a i fun z => e ((congrArg f z).trans (map_zero f))
theorem aux_sym_4380 (a : AuxNs1402 s.H s.μ Λ Z) : AuxNs1402 s.H s.μ ⊤ (-Z) := fun i e => ⟨(a i (neg_ne_zero.1 e)).1, trivial⟩
theorem aux_lem_30365 : AuxNs6441 s.H s.μ (1 : aux_sym_5046 s.s.N B) := fun _ _ l => one_apply_ne fun e => l.ne (e ▸ rfl)
theorem aux_eq_lem_15509 (a : aux_sym_10576 s.H.L q) (e : q * q' = 1) (Z : aux_sym_3583 s.s.N B) : ex s.H (q *ᵥ Z) = q * ex s.H Z * q' := by
  simp only [ex, a.aux_eq_lem_13733 e, mul_add, add_mul, mul_one, e, sq, mul_smul_comm, smul_mul_assoc, mul_assoc]
  rw [← mul_assoc q' q, mul_eq_one_comm.1 e, one_mul]
include j
theorem aux_eq_zero_lem_567 (a : auxDef_3608 s.H ⊤ q) (f : AuxNs6441 s.H s.μ q) (l : AuxNs1402 s.H s.μ ⊤ Z) (h : AuxNs6441 s.H s.μ (q * ex s.H Z)) : Z = 0 :=
  ((aux_sym_1573 j).aux_sym_7269 a ((aux_sym_1573 j).aux_lem_27439 a f)).unique ⟨l, h⟩ ⟨fun _ e => (e rfl).elim, by simpa [ex, aux_eq_zero_lem_1359] using f⟩
theorem aux_sym_8248 (a : auxDef_3608 s.H ⊤ q) (f : AuxNs6441 s.H s.μ q) (l : AuxNs1402 s.H s.μ Λ Z) (l' : AuxNs1402 s.H s.μ ⊤ W) (h : AuxNs6441 s.H s.μ (Y * ex s.H W))
    (h' : AuxNs6441 s.H s.μ (ex s.H (-Z) * q * ex s.H W)) : AuxNs6441 s.H s.μ (Y * ex s.H (q⁻¹ *ᵥ Z)) := by
  have e := nonsing_inv_mul _ (det_lem_27 a)
  rw [aux_eq_lem_15509 (aux_lem_28887 a).1.2 e, ← mul_assoc]
  refine aux_sym_3805 (of_det_lem_7 h' (det_lem_27 (aux_lem_31527 (aux_lem_31527 ((aux_sym_1573 j).aux_lem_4144 (aux_sym_4380 l)) a) ((aux_sym_1573 j).aux_lem_4144 l'))).isRegular ?_) f
  simp only [mul_assoc]
  rwa [← mul_assoc (ex s.H Z), mul_eq_one_comm.1 ((aux_sym_1573 j).aux_eq_lem_14751 l), one_mul, ← mul_assoc _ q, e, one_mul]
theorem aux_sym_2616 {c : aux_sym_5046 s.s.N ℂ} (h : AuxNs6441 s.H s.μ (ex s.H (-Z) * c.map j * ex s.H W)) (f : B →+* B') {j' : ℂ →+* B'}
    (e : ∀ c, f (j c) = j' c) : AuxNs6441 s.H s.μ (ex s.H (-(f ∘ Z)) * c.map j' * ex s.H (f ∘ W)) := by
  have := aux_decl_667 h f
  rwa [Matrix.map_mul, Matrix.map_mul, (aux_sym_1573 (s := s) j).aux_eq_lem_8174, (aux_sym_1573 (s := s) j).aux_eq_lem_8174, map_map, show f ∘ j = j' from funext e,
    show f ∘ (-Z) = -(f ∘ Z) from funext fun _ => map_neg f _] at this
end
omit [Fintype σ] in
theorem aux_lem_29174 (h : IsUnit (G.map constantCoeff)) : IsUnit G := (isUnit_iff_isUnit_det _).2
  (isUnit_iff_constantCoeff.2 (RingHom.map_det constantCoeff G ▸ (isUnit_iff_isUnit_det _).1 h))
omit [Fintype σ] in
theorem aux_decl_164 (a : auxDef_3608 s.H ⊤ G) (f : AuxNs6441 s.H s.μ (G.map constantCoeff)) :
    ∃ W, (AuxNs1402 s.H s.μ ⊤ W ∧ ∀ i, constantCoeff (W i) = 0) ∧ AuxNs6441 s.H s.μ (G * ex s.H W) := by
  obtain ⟨W, ⟨l, h⟩, -⟩ := (aux_sym_1573 C).aux_sym_7269 a (aux_lem_29174 (by rw [aux_lem_25242]; exact (aux_sym_1573 (.id ℂ)).aux_lem_27439 (of_ring_hom_lem_48 a _) f))
  refine ⟨W, ⟨l, congrFun (aux_eq_zero_lem_567 (Z := constantCoeff ∘ W) (.id ℂ) (of_ring_hom_lem_48 a _) f (ring_hom_aux_2 l _) ?_)⟩, h⟩
  rw [← (aux_sym_1573 (s := s) C).aux_eq_lem_8174, ← Matrix.map_mul]; exact aux_decl_667 h _
omit [Fintype σ] in
theorem eq_of_derivation_complex_lem_3 (δ : Derivation ℂ (aux_sym_4890 σ) (aux_sym_4890 σ)) (v : aux_sym_3583 s.s.N (aux_sym_4890 σ)) : (ad s.H.L _ v).map δ = ad s.H.L _ (δ ∘ v) :=
  Matrix.ext fun i j => by simp [sum_eq_lem_148, mul_comm]
theorem aux_lem_12630 (y : Y.map constantCoeff = 1) (e : aux_sym_4312 g (aux_sym_7523 σ) ψ Y) : auxDef_3608 s.H ⊤ Y := by
  refine ⟨⟨aux_lem_29174 (y ▸ isUnit_one), LinearMap.congr_fun ((Pi.basisFun (aux_sym_4890 σ) _).ext (f₁ := .mulLeft _ Y ∘ₗ aux_sym_5248 s.H.L _)
    (f₂ := .mulRight _ Y ∘ₗ aux_sym_5248 s.H.L _ ∘ₗ Y.mulVecLin) fun i => ?_)⟩, fun _ _ _ => trivial⟩
  unfold aux_sym_4312 at e
  generalize hω : (∑ j, aux_sym_7523 σ (ψ (g.t j)) • fun c => ψ (g.A j c)) = ω at e
  rw [Pi.basisFun_apply]
  refine sub_eq_zero.1 (aux_lem_1707 (Y := Y * ad s.H.L _ (Pi.single i 1) - ad s.H.L _ (Y *ᵥ Pi.single i 1) * Y) (c := 0)
    (aux_lem_31000 (v := ω) fun c => ?_) (fun _ => ?_) ?_)
  · rw [← hω, Finset.sum_apply]; exact sum_mem fun j _ => Ideal.mul_mem_right _ _ (complex_mem_lem_56 _)
  · rw [Matrix.map_sub _ (map_sub _), Matrix.map_mul, Matrix.map_mul, ← aux_eq_lem_10227, ← aux_eq_lem_10227, ← aux_eq_lem_1058, y]; simp
  · rw [Matrix.map_sub _ (map_sub _), aux_eq_lem_12750, aux_eq_lem_12750, eq_of_derivation_complex_lem_3, eq_of_derivation_complex_lem_3, show aux_sym_7523 σ ∘ (Y *ᵥ Pi.single i 1) = Y.map (aux_sym_7523 σ) *ᵥ Pi.single i 1 by
      rw [mulVec_single_one, mulVec_single_one]; rfl, show aux_sym_7523 σ ∘ Pi.single i 1 = 0 from funext fun k => by
      simp [Pi.single_apply, apply_ite (aux_sym_7523 σ)], e, ← mulVec_mulVec, aux_eq_lem_5927, aux_eq_zero_lem_1359, zero_smul]
    noncomm_ring
variable (x ψ W) in
def aux_sym_4950 : Prop := ((∀ r, constantCoeff (ψ r) = x r) ∧ ∀ a, ψ (g.o a) = C (x (g.o a))) ∧ (AuxNs1402 s.H s.μ ⊤ W ∧ ∀ i, constantCoeff (W i) = 0) ∧
  ∃ Y : aux_sym_5046 s.s.N (aux_sym_4890 σ), Y.map constantCoeff = 1 ∧ AuxNs6441 s.H s.μ (Y * ex s.H W) ∧ ∀ δ, aux_sym_4312 g δ ψ Y
theorem aux_sym_4950.map (h : aux_sym_4950 ψ W x) (l : aux_sym_658 η) : aux_sym_4950 (η.comp ψ) (η ∘ W) x := by
  obtain ⟨a, b, Y, y, f, e⟩ := h
  refine ⟨⟨fun r => (l.2 _).trans (a.1 r), fun c => (congrArg η (a.2 c)).trans (l.1 _)⟩, ⟨ring_hom_aux_2 b.1 η, fun i => (l.2 _).trans (b.2 i)⟩,
    Y.map η, (Matrix.ext fun _ _ => l.2 _).trans y, ?_, of_derivation_mvpoly_lem_6 (fun _ => e _) l⟩
  rw [← (aux_sym_1573 (s := s) C).aux_eq_lem_8174, ← Matrix.map_mul]; exact aux_decl_667 f η
theorem aux_sym_4950.aux_sym_105 (h : aux_sym_4950 ψ W x) : (∀ r, ψ r - C (x r) ∈ aux_sym_2169 σ ℂ ^ 2) ↔ ∀ i, W i ∈ aux_sym_2169 σ ℂ ^ 2 := by
  obtain ⟨a, b, Y, y, f, e⟩ := h
  have h1 : ∀ r, ψ r - (C.comp x) r ∈ aux_sym_2169 σ ℂ ^ 1 := fun r => (pow_one (aux_sym_2169 σ ℂ)).ge (aux_sym_5023.2 (by simp [a.1]))
  have aux_sym_2778 : Y - 1 ∈ (aux_sym_2169 σ ℂ ^ 1).matrix _ := (pow_one (aux_sym_2169 σ ℂ)).symm ▸ complex_mem_lem_66 (y.trans aux_eq_lem_3478.symm)
  have e1 : aux_sym_4312 g (aux_sym_7523 σ) (C.comp x) 1 := Matrix.ext fun i j => by
    simp [show ∀ c, aux_sym_7523 σ (C c) = 0 from (aux_sym_7523 σ).map_algebraMap, aux_eq_zero_lem_1359, one_apply, apply_ite (aux_sym_7523 σ)]
  replace f := aux_decl_667 f (mk (aux_sym_2169 σ ℂ ^ 2))
  rw [Matrix.map_mul, (aux_sym_1573 (s := s) C).aux_eq_lem_8174] at f
  refine ⟨fun h i => eq_zero_iff_mem.1 (congrFun (aux_eq_zero_lem_567 ((mk _).comp C) aux_lem_28096 aux_lem_30365 (ring_hom_aux_2 b.1 _) ?_) i), fun h =>
    (aux_sym_302 one_ne_zero a.2 h1 y aux_sym_2778 (e _) e1 fun i j l => ?_).1⟩
  · rwa [← (mk (aux_sym_2169 σ ℂ ^ 2)).mapMatrix.map_one, show (mk _).mapMatrix 1 = Y.map (mk (aux_sym_2169 σ ℂ ^ 2)) from Matrix.ext fun i j =>
      (Ideal.Quotient.eq.2 ((sub_add_cancel (Y - 1) _ ▸ add_mem (aux_sym_10407 one_ne_zero h1 y aux_sym_2778 (e _) e1) (aux_lem_31000 fun c => by
        rw [Finset.sum_apply]; exact sum_mem fun j _ => Ideal.mul_mem_right _ _ (h _)) :) i j)).symm]
  · rw [show mk _ ∘ W = 0 from funext fun i => eq_zero_iff_mem.2 (h i)] at f
    simpa [ex, aux_eq_zero_lem_1359, aux_lem_30365 i j l] using f i j l
theorem aux_decl (h : ∀ a, x (g.o a) = (a : K)) (w : AuxNs1402 s.H s.μ ⊤ W ∧ ∀ i, constantCoeff (W i) = 0) : ∃ ψ, aux_sym_4950 ψ W x := by
  obtain ⟨ψ, a, b⟩ := ring_hom_eq_lem_91 g.aux_sym_4369 (g := C.comp x) aux_sym_7045 (MvPolynomial.eval₂Hom (C.comp (x.comp g.o)) fun i => C (x (g.t i)) + X i)
    (MvPolynomial.ringHom_ext (by simp) fun i => by simp [eq_zero_iff_mem.2 (aux_mem_lem_1690 (A := ℂ) i)])
  have o : ∀ c, ψ (g.o c) = C (x (g.o c)) := fun c => by simpa using a (.C c)
  have t : ∀ i, ψ (g.t i) = C (x (g.t i)) + X i := fun i => by simpa using a (.X i)
  have := g.dom
  have d : ∀ i r, pderiv i (ψ r) = ψ (g.d i r) := fun i r => sub_eq_zero.1 (aux_lem_6973 g.aux_sym_4369 (g := ψ) (δ := .mk'
    (fun r => pderiv i (ψ r) - ψ (g.d i r)) fun a b => by simp only [map_add]; ring) (fun a b => by simp; ring) (fun P => by
      refine sub_eq_zero.2 ?_
      induction P using MvPolynomial.induction_on with
      | C c => simp [o, eq_zero_of_derivation_ring_hom_lem (o := g.o) (fun a z => by simpa [z] using (h a).symm) (NumberField.RingOfIntegers.isIntegral c)]
      | add p q u v => simp only [map_add, u, v]
      | mul_X p j u =>
        simp only [map_mul, Derivation.leibniz, u, map_add, smul_eq_mul, MvPolynomial.eval₂Hom_X', g.dt]
        simp [t, pderiv_X, Pi.single_apply, apply_ite ψ, eq_comm]) r)
  obtain ⟨Y, y, e⟩ := flat (A := fun i => ad s.H.L _ (ψ ∘ g.A i)) fun i j => by
    rw [eq_of_derivation_complex_lem_3, eq_of_derivation_complex_lem_3, ← aux_sym_6328, ← aux_eq_lem_5927, aux_eq_lem_10227, aux_eq_lem_1058, s.hH.2.1]
    exact congrArg _ (funext fun c => by simp only [Pi.sub_apply, Function.comp_apply, d, ← map_sub, g.aux_sym_7285])
  have e' := of_derivation_mvpoly_lem (g := g) (ψ := ψ) fun i => (e i).trans (by simp [d, g.dt, apply_ite ψ]; rfl)
  obtain ⟨U, u, f⟩ := aux_decl_164 (aux_lem_12630 y (e' _)) (y ▸ aux_lem_30365)
  have F : aux_sym_4950 ψ U x := ⟨⟨fun r => by simpa [sub_eq_zero] using aux_sym_5023.1 (b r), o⟩, u, Y, y, f, e'⟩
  have lo : ∀ i, s.H.wt i ⬝ᵥ s.μ = -1 → ∃ k, (s.s.low k).1 = i := fun i l => ⟨s.s.low.symm ⟨i, Fin.ext (by
    have := s.hH.2.2 i; change (s.s.w i : ℕ) = 0; omega)⟩, by rw [Equiv.apply_symm_apply]⟩
  obtain ⟨φ, p, -, q⟩ := aux_decl_130 (G := fun k => U (s.s.low k).1) (fun _ => u.2 _) ((injective_iff_map_eq_zero (mulVecLin _)).2 fun v z => by
    obtain ⟨η, l⟩ := exists_of_complex_lem_43 v
    have := (F.map l.1).aux_sym_105.2 fun i => by_contra fun n => by
      obtain ⟨k, rfl⟩ := lo i (ring_hom_aux_2 u.1 η i fun e => n (e ▸ zero_mem _)).1
      exact n (by simpa [u.2] using l.aux_sym_105 z k)
    exact funext fun k => eq_zero_of_complex_lem_12 (k := 1) (by simpa [t, l.1.1, l.2] using this (g.t k)))
  obtain ⟨η, l, r⟩ := aux_eq_lem_895 (b := fun k => W (s.s.low k).1) fun _ => w.2 _
  refine ⟨_, (congrArg (aux_sym_4950 _ · x) (funext fun i => by_contra fun n => ?_)).mp (F.map (l.comp p))⟩
  obtain ⟨k, rfl⟩ := lo i ((ne_or_eq (W i) 0).elim (fun e => (w.1 i e).1) fun e => (ring_hom_aux_2 u.1 _ i (e ▸ n)).1)
  exact n ((congrArg η (q k)).trans (r k))

variable {y : aux_sym_3583 D.n ℝ} {E : aux_sym_2504 s D} {w : ℂ → aux_sym_3583 D.n ℝ} {Z : aux_sym_3583 s.s.N ℂ} {q : aux_sym_5046 s.s.N ℂ}
theorem aux_sym_8474 (aux_sym_4597 : complexAnalyticNhdsDef_3) (h : g.aux_sym_7508 x y E) (a : auxDef_3608 s.H ⊤ q) (f : AuxNs6441 s.H s.μ q) {ψ : g.R →+* aux_sym_4890 Unit} {W} (F : aux_sym_4950 ψ W x)
    (l : AuxNs1402 s.H s.μ Λ Z) (k : AuxNs6441 s.H s.μ (ex s.H (-fun i => X () * C (Z i)) * q.map C * ex s.H W)) (n : aux_sym_5109 s (q * E) Z w) (j) :
    aux_decl_553 (fun z => aux_sym_9078.F.aux_sym_138 (aux_sym_10149.θ 3) g.i (w z) j) (ψ (g.f j)) := by
  have e := nonsing_inv_mul _ (det_lem_27 a)
  obtain ⟨ψ', a1, a2, a3, aux_sym_6438⟩ := aux_sym_7620 aux_sym_4597 D aux_sym_10149 s K N g x y E (q⁻¹ *ᵥ Z) w h ⟨by
    have := congrArg (q⁻¹ * · * q) n.1
    simpa only [aux_sym_10576.aux_eq_lem_13733 (aux_lem_28887 a).1.2 e, pow_three, mul_assoc, mul_nonsing_inv_cancel_left _ _ (det_lem_27 a), zero_mul, mul_zero]
      using this, n.2.mono fun z m => by
    have := aux_sym_1498.1 ((aux_sym_4597 D s _ _ (aux_sym_1498.2 m)).2.1 _ (aux_lem_28887 a).1 (aux_lem_100 f (det_lem_27 a)))
    rw [AuxNs30, ← mulVec_smul, ← mulVec_neg, aux_eq_lem_15509 (aux_lem_28887 a).1.2 e, Matrix.mul_assoc, Matrix.mul_assoc]
    exact this⟩
  obtain ⟨b, c, Y, y, u, v⟩ := F
  have := aux_sym_8248 C (of_ring_hom_lem_48 a C) (aux_decl_667 f C) (fun i e => l i fun z => e (by rw [z, map_zero, mul_zero])) c.1 u k
  rw [← aux_lem_25977 (det_lem_27 a), show (fun i => X () * C (Z i)) = (X () : aux_sym_4890 Unit) • C ∘ Z from rfl, mulVec_smul, aux_eq_lem_1058] at this
  rw [aux_sym_1132 D aux_sym_10149 s K N g ψ ψ' _ (fun r => (b.1 r).trans (a1 r).symm) (fun r => (b.2 r).trans (a2 r).symm) ⟨Y, y, this, v (pderiv ())⟩ a3]
  exact aux_sym_6438 j
theorem aux_lem_30775 (aux_sym_4597 : complexAnalyticNhdsDef_3) : mvpolyMatrixComplexDef_30 := fun D aux_sym_10149 s K N g x y E Λ q c n δ h a f hk aux_sym_8322 e => by
  classical
  replace a : auxDef_3608 s.H ⊤ q := ⟨a, fun _ _ _ => trivial⟩
  obtain ⟨-, aux_sym_1247, aux_sym_2187, aux_sym_3490, -⟩ := aux_sym_4597 D s E y (aux_lem_900 h)
  obtain ⟨c', a', f', e'⟩ : ∃ c', auxDef_3608 s.H ⊤ c' ∧ AuxNs6441 s.H s.μ c' ∧ c' * c = 1 := by
    obtain ⟨β, -, b, -⟩ := hk.2.2
    have k : E * AuxNs6498.aux_decl_38 β * AuxNs6498.aux_decl_38 δ = E := by
      rw [Matrix.mul_assoc, show AuxNs6498.aux_decl_38 β * AuxNs6498.aux_decl_38 δ = 1 from (map_mul (Rat.castHom ℂ).mapMatrix β δ).symm.trans (b ▸ map_one _),
        Matrix.mul_one]
    obtain ⟨c', a', f', e'⟩ := aux_sym_2187 _ (aux_sym_8322 ▸ aux_sym_3490 n δ _ hk k :)
    obtain ⟨S, r⟩ := aux_eq_lem_9693 (aux_lem_900 h)
    exact ⟨c', ⟨a', fun _ _ _ => trivial⟩, f', by
      rw [← mul_one (c' * c), ← r, ← Matrix.mul_assoc, Matrix.mul_assoc c', ← e, ← Matrix.mul_assoc c']
      exact congrArg (· * S) ((congrArg (fun F : aux_sym_2504 s D => (F * AuxNs6498.aux_decl_38 δ : aux_sym_2504 s D)) e'.symm).trans k)⟩
  let ε : _ ≃ Fin (aux_decl_102 s Λ) := Finite.equivFin {i // s.H.wt i ⬝ᵥ s.μ = -1 ∧ s.H.wt i ∈ Λ}
  obtain ⟨Z, z, z0, aux_sym_7014, aux_sym_619⟩ : ∃ Z : aux_sym_3583 s.s.N (aux_sym_4890 (Fin (aux_decl_102 s Λ))), AuxNs1402 s.H s.μ Λ Z ∧ (∀ i, constantCoeff (Z i) = 0) ∧
      (∀ k, Z (ε.symm k).1 = X k) ∧ ∀ v η, aux_sym_7591 v η → ∃ V, AuxNs1402 s.H s.μ Λ V ∧ η ∘ Z = fun i => X () * C (V i) :=
    ⟨fun i => if m : _ then X (ε ⟨i, m⟩) else 0, fun i n => by_contra fun m => n (dite_eq_right m), fun i => by
      dsimp only; split_ifs <;> simp, fun k => (dite_eq_left (ε.symm k).2).trans (congrArg X (ε.apply_symm_apply k)), fun v η l =>
      ⟨fun i => if m : _ then v (ε ⟨i, m⟩) else 0, fun i n => by_contra fun m => n (dite_eq_right m), funext fun i => by
        dsimp only [Function.comp_apply]; split_ifs <;> simp [l.2]⟩⟩
  have cl := fun {Z : aux_sym_3583 s.s.N (aux_sym_4890 (Fin (aux_decl_102 s Λ)))} {q : aux_sym_5046 s.s.N ℂ} (l : AuxNs1402 s.H s.μ ⊤ (-Z)) (z : ∀ i, constantCoeff (Z i) = 0)
    (a : auxDef_3608 s.H ⊤ q) (f : AuxNs6441 s.H s.μ q) => aux_decl_164 (aux_lem_31527 ((aux_sym_1573 C).aux_lem_4144 l) (of_ring_hom_lem_48 a C)) (by
      rwa [Matrix.map_mul, aux_eq_lem_11651 fun i => by simp [z], one_mul])
  obtain ⟨W, w, k⟩ := cl (aux_sym_4380 z) z0 a f
  obtain ⟨W', w', k'⟩ := cl (aux_sym_4380 w.1) w.2 a' f'
  have n := (aux_sym_1573 C).aux_eq_lem_14751 w.1
  obtain ⟨ψ, F⟩ := aux_decl ((g.all x).1 ⟨_, _, h⟩) w
  obtain ⟨ψ', F'⟩ := aux_decl ((g.all x).1 ⟨_, _, h⟩) w'
  obtain ⟨I, i⟩ := aux_sym_6674 (M := aux_sym_378 (ψ ∘ g.f)) ((injective_iff_map_eq_zero (mulVecLin _)).2 fun v o => by
    obtain ⟨η, l⟩ := exists_of_complex_lem_43 v
    obtain ⟨u, u1, aux_sym_8753⟩ := g.eta
    have G := F.map l.1
    have t : Subring.closure (Set.range g.o ∪ Set.range g.f) ≤ ((mk (aux_sym_2169 Unit ℂ ^ 2)).comp (η.comp ψ)).eqLocus ((mk _).comp (C.comp x)) :=
      Subring.closure_le.2 (Set.union_subset (Set.range_subset_iff.2 fun c => congrArg (mk _) (G.1.2 c))
        (Set.range_subset_iff.2 fun j => Ideal.Quotient.eq.2 (F.1.1 (g.f j) ▸ l.aux_sym_105 o j :)))
    have r := aux_sym_2616 C (aux_sym_2616 C k η l.1.1) (mk (aux_sym_2169 Unit ℂ ^ 2)) (j' := (mk _).comp C) fun _ => rfl
    rw [show mk _ ∘ η ∘ W = 0 from funext fun i => eq_zero_iff_mem.2 (G.aux_sym_105.1 (aux_lem_10300 aux_sym_8753 (g' := C.comp x) (RingHom.ext fun r =>
      (Subring.closure_le (t := RingHom.eqLocus _ _)).2 (Set.insert_subset (eq_of_ring_hom_lem_257 u (t u1))
        (Subring.subset_closure.trans t)) r.2) fun r => aux_sym_5023.2 (by rw [map_sub, G.1.1]; exact sub_self _)) i),
      show ex s.H 0 = 1 by simp [ex, aux_eq_zero_lem_1359], mul_one] at r
    have := aux_eq_zero_lem_567 ((mk (aux_sym_2169 Unit ℂ ^ 2)).comp C) aux_lem_28096 aux_lem_30365 (aux_sym_4380 (ring_hom_aux_2 (ring_hom_aux_2 z η) (mk _)))
      (by rw [one_mul]; exact of_det_lem_7 (aux_decl_667 f _) (det_lem_27 (of_ring_hom_lem_48 a _)).isRegular r)
    refine funext fun k => eq_zero_of_complex_lem_12 (k := 1) ?_
    rw [pow_one, ← l.2, ← aux_sym_7014]
    exact eq_zero_iff_mem.1 (neg_eq_zero.1 (congrFun this (ε.symm k).1)))
  obtain ⟨φ, p, -, r⟩ := aux_decl_130 (G := fun i => ψ (g.f (I i)) - C (x (g.f (I i)))) (by simp [F.1.1]) (by
    convert i; ext; simp [← mvpoly_coeff_eq_lem_68])
  refine ⟨I, φ.comp ψ, φ.comp ψ', φ ∘ W, φ ∘ W', φ ∘ Z, ⟨(F.map p).1, (F.map p).2.1, (F.map p).2.2⟩,
    ⟨(F'.map p).1, (F'.map p).2.1, (F'.map p).2.2⟩, fun i => eq_add_of_sub_eq' (by rw [← r, map_sub, p.1]; rfl), ring_hom_aux_2 z φ,
    fun v v' o => ?_, aux_sym_2616 C k φ p.1, aux_sym_2616 C ?_ φ p.1, fun R m => ?_⟩
  · refine mulVec_injective_of_isUnit (.of_mul_eq_one_right _ ((p.aux_sym_378 _).symm.trans ((congrArg aux_sym_378 (funext r)).trans aux_lem_25961)))
      (funext fun k => ?_)
    simpa [mulVec, dotProduct, ← aux_sym_7014 k] using congrFun o (ε.symm k).1
  · have u : ex s.H (-W') * c.map C * ex s.H W * (ex s.H (-W) * c'.map C * ex s.H W') = 1 := by
      simp only [mul_assoc]
      rw [← mul_assoc (ex s.H W), mul_eq_one_comm.1 n, one_mul, ← mul_assoc (c.map C), ← Matrix.map_mul, mul_eq_one_comm.1 e',
        Matrix.map_one _ (map_zero _) (map_one _), one_mul, (aux_sym_1573 C).aux_eq_lem_14751 w'.1]
    exact inv_eq_left_inv u ▸ aux_lem_100 k' (isUnit_det_of_left_inverse u)
  refine (RingHom.congr_fun (MvPolynomial.ringHom_ext (f := (MvPolynomial.aeval _).toRingHom)
    (g := φ.comp (MvPolynomial.eval₂Hom C (Sum.elim (ψ ∘ g.f) (ψ' ∘ g.f)))) (fun c => by simp [p.1]; rfl)
    (by rintro (j | j) <;> simp)) R).trans ((congrArg φ (aux_sym_51 fun v η l => ?_)).trans (map_zero φ))
  obtain ⟨V, v1, v2⟩ := aux_sym_619 v η l
  obtain ⟨w, b⟩ := ((aux_sym_4597 D s _ y (aux_sym_1247 q a.1 f)).2.2.2.2 V (by rw [pow_three]; exact (aux_sym_1573 (.id ℂ)).aux_sym_9805 v1 v1 v1)).1
  have t := aux_sym_8474 aux_sym_4597 h a f (F.map l.1) v1 (v2 ▸ aux_sym_2616 C k η l.1.1) b
  have t' := aux_sym_8474 aux_sym_4597 h (aux_lem_31527 a a') (aux_sym_3805 f f') (F'.map l.1) v1 (w := fun z => AuxNs6498.aux_sym_79 δ (w z)) (v2 ▸ aux_sym_2616 C (by
    have := aux_sym_3805 k k'
    simp only [mul_assoc] at this
    rwa [← mul_assoc (ex s.H W), mul_eq_one_comm.1 n, one_mul, ← mul_assoc (q.map C), ← Matrix.map_mul, ← mul_assoc] at this) η l.1.1)
    ⟨b.1, b.2.mono fun z m => aux_sym_1498.1 ((aux_sym_4597 D s _ _ (aux_sym_1498.2 m)).2.2.2.1 _ δ _ hk (by
      simp only [Matrix.mul_assoc]; rw [e, ← Matrix.mul_assoc c', e', Matrix.one_mul]; rfl))⟩
  refine (RingHom.congr_fun (MvPolynomial.ringHom_ext (f := η.comp _) (g := T.comp (MvPolynomial.eval₂Hom aux_sym_13
    (Sum.elim (fun j => ⟨_, (t j).1⟩) fun j => ⟨_, (t' j).1⟩))) (fun c => by simp [power_series_eq_of_complex_lem, l.1.1]; rfl) ?_) R).trans
    ((aux_lem_167.2 ((m V w v1 b).mono fun z m => (RingHom.congr_fun (MvPolynomial.ringHom_ext (f := (ev z).comp _)
      (g := MvPolynomial.eval _) (fun c => by simp; rfl) (by rintro (j | j) <;> simp <;> rfl)) R).trans
        (Set.mem_ofPred_eq.mp m))).trans (map_zero T))
  rintro (j | j)
  exacts [by simpa using (aux_eq_lem_10026 (t j)).symm, by simpa using (aux_eq_lem_10026 (t' j)).symm]

end aux_sym_6671.aux_sym_5162.M
