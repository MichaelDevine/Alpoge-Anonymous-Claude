module
public import Proofs.Derivation.DerivationMvpolyMatrixEq15
public import Proofs.Derivation.DerivationMatrixDet4

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_6953.AuxNs6656.AuxNs2289
open MvPolynomial Matrix aux_sym_5167.AuxStruct51

section Algebra
variable {n A : Type} [Fintype n] [DecidableEq n] [CommRing A]

theorem det_sum_eq_of_matrix_lem_25 (N : Matrix n n A) (w : n → A) (k : n) :
    N.det * w k = ∑ j, (N.updateRow j w).det * N j k := by
  have h := congrFun (mulVec_cramer Nᵀ w) k
  simp only [mulVec, dotProduct, transpose_apply, cramer_apply, updateCol_transpose, det_transpose,
    Pi.smul_apply, smul_eq_mul] at h
  rw [← h]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

theorem matrix_det_eq_lem_29 (N B : Matrix n n A) :
    (Matrix.of fun i j => (N.updateRow j (B i)).det).det = B.det * N.det ^ (Fintype.card n - 1) := by
  have h : (Matrix.of fun i j => (N.updateRow j (B i)).det) = B * (adjugate Nᵀ)ᵀ := by
    ext i j
    rw [of_apply, mul_apply, ← det_transpose, ← updateCol_transpose, ← cramer_apply, cramer_eq_adjugate_mulVec]
    simp only [mulVec, dotProduct, transpose_apply]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  rw [h, det_mul, det_transpose, det_adjugate, det_transpose]

theorem aeval_eq_of_mvpoly_lem_209 {σ : Type} {w : σ → ℕ} {P : MvPolynomial σ ℤ} {d : ℕ}
    (hP : P.IsWeightedHomogeneous w d) (κ : A) (y : σ → A) :
    aeval (fun i => κ ^ w i * y i) P = κ ^ d * aeval y P := by
  conv_lhs => rw [P.as_sum]
  conv_rhs => rw [P.as_sum]
  rw [map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hw : Finsupp.weight w m = d := hP (mem_support_iff.mp hm)
  rw [aeval_monomial, aeval_monomial, ← hw, Finsupp.weight_apply]
  simp only [Finsupp.prod, Finsupp.sum, mul_pow, Finset.prod_mul_distrib, ← pow_mul,
    Finset.prod_pow_eq_pow_sum, smul_eq_mul]
  rw [show ∑ i ∈ m.support, w i * m i = ∑ i ∈ m.support, m i * w i from
    Finset.sum_congr rfl fun i _ => mul_comm _ _]
  ring

end Algebra

theorem aeval_eq_of_mvpoly_ring_hom_lem_28 {σ S S' : Type} [CommRing S] [CommRing S'] [Algebra ℤ S] [Algebra ℤ S'] (h : S →+* S')
    (x : σ → S) (P : MvPolynomial σ ℤ) : aeval (h ∘ x) P = h (aeval x P) := by
  simp only [aeval_def]
  rw [eval₂_comp_left]
  congr 1
  exact RingHom.ext_int _ _

variable {g M : ℕ}

theorem aux_eq_lem_6342 {F G : aux_sym_765 g} (h : ∀ p : aux_sym_1936 g, AuxNs6910.aux_sym_42 p F = AuxNs6910.aux_sym_42 p G) :
    F = G :=
  Subtype.ext (funext h)

theorem aux_eq_lem_2550 (c : aux_sym_10374 g M) (p : aux_sym_1936 g) :
    AuxNs6910.aux_sym_42 p (aux_sym_3115 M c) = p.1 none * matrixComplexDef_138 M (matrixDef_67 p.1) c :=
  aux_eq_lem_710 M c p

theorem aux_eq_lem_2167 (E : Fin g → aux_sym_10374 g M) (p : aux_sym_1936 g) :
    AuxNs6910.aux_sym_42 p (matrixDetDef_33 M E) = p.1 none ^ (g + 2) * matrixDetComplexDef_47 M (matrixDef_67 p.1) E :=
  aux_eq_lem_9482 M E p

variable (T : AuxNs4691 g M)

theorem aeval_eq_of_mvpoly_lem_127 (P : MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ) : T.ρ P = aeval (fun l => T.ρ (X l)) P := by
  have h : T.ρ = (aeval fun l => T.ρ (X l)).toRingHom :=
    MvPolynomial.ringHom_ext (fun r => RingHom.congr_fun (RingHom.ext_int (T.ρ.comp C)
      ((aeval fun l => T.ρ (X l)).toRingHom.comp C)) r) fun l => by simp
  exact RingHom.congr_fun h P

variable {R : aux_sym_10374 g M → auxDef_3815 g M → auxDef_3815 g M → aux_sym_10374 g M →
  MvPolynomial (Option (aux_sym_10374 g M)) ℤ}

def mvpolyAlgHomComplexDef_4 (R : aux_sym_10374 g M → auxDef_3815 g M → auxDef_3815 g M → aux_sym_10374 g M →
    MvPolynomial (Option (aux_sym_10374 g M)) ℤ) (a : aux_sym_10374 g M) (e e' : auxDef_3815 g M)
    (c : aux_sym_10374 g M) : aux_sym_765 g :=
  aeval (fun o : Option (aux_sym_10374 g M) => o.elim (algebraMap ℂ (aux_sym_765 g) (auxDef_11426 M)) (aux_sym_3115 M))
    (R a e e' c)

theorem alg_hom_of_mvpoly_lem (U : T.cone.A → MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ) (a : T.cone.θ) (e e' : (mvpolyOptionAevalDef_4 T R U).E)
    (c : T.cone.θ) : T.ρ ((mvpolyOptionAevalDef_4 T R U).R a e e' c) =
      algebraMap (aux_sym_765 g) (aux_sym_10545 g) (mvpolyAlgHomComplexDef_4 R (T.aux_sym_7857 a) e e' (T.aux_sym_7857 c)) := by
  change T.ρ (aeval _ (R (T.aux_sym_7857 a) e e' (T.aux_sym_7857 c))) = _
  unfold mvpolyAlgHomComplexDef_4
  rw [← aeval_eq_of_mvpoly_ring_hom_lem_28, ← aeval_eq_of_mvpoly_ring_hom_lem_28]
  congr 2
  funext o
  cases o with
  | none => simp [T.alg_hom_complex_fld_2, IsScalarTower.algebraMap_apply ℂ (aux_sym_765 g) (aux_sym_10545 g)]
  | some b => simp [T.alg_hom_fld_23]

theorem option_aeval_eq_lem_2 {s : ℕ} (hR : mvpolyOptionAevalDef_10 s R) (p : aux_sym_1936 g) (a e e' c) :
    AuxNs6910.aux_sym_42 p (mvpolyAlgHomComplexDef_4 R a e e' c) = p.1 none ^ 3 *
      aeval (fun o : Option (aux_sym_10374 g M) => o.elim (auxDef_11426 M) (matrixComplexDef_138 M (matrixDef_67 p.1)))
        (R a e e' c) := by
  show (AuxNs6910.aux_sym_42 p : aux_sym_765 g →+* ℂ) (aeval _ _) = _
  rw [← aeval_eq_of_mvpoly_ring_hom_lem_28, ← aeval_eq_of_mvpoly_lem_209 ((hR a e e').1 c).2]
  congr 2
  funext o
  cases o with
  | none =>
    show AuxNs6910.aux_sym_42 p (algebraMap ℂ (aux_sym_765 g) (auxDef_11426 M)) = p.1 none ^ 0 * auxDef_11426 M
    simp
  | some b =>
    show AuxNs6910.aux_sym_42 p (aux_sym_3115 M b) = p.1 none ^ 1 * matrixComplexDef_138 M (matrixDef_67 p.1) b
    rw [aux_eq_lem_2550, pow_one]

end aux_sym_5167.aux_sym_6953.AuxNs6656.AuxNs2289
