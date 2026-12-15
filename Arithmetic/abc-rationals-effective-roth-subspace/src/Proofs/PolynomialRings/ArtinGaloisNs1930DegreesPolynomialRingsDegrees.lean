import Proofs.ArtinGalois.ArtinGaloisNs1930ModelCoreArithmeticNs2430

noncomputable section
namespace ExplicitBounds.ArtinGaloisNs1930
open Arithmetic2 Arithmetic2.PlaneModel
open NumberField Polynomial IntermediateField Module WithZero Arithmetic2.D

section Degrees
variable {F : Type} [Field F]

private def PolynomialRingsDegreesNs (x : ArtinGaloisNs1316 F) (d : ℤ) : Prop := ∀ m ∈ x.support, ((m.sum fun _ e => e : ℕ) : ℤ) ≤ d

private lemma polynomial_rings_le_lem_546 (d : ℤ) : PolynomialRingsDegreesNs (0 : ArtinGaloisNs1316 F) d := by simp [PolynomialRingsDegreesNs]

private lemma PolynomialRingsDegreesNs.mono {x : ArtinGaloisNs1316 F} {d e : ℤ} (h : PolynomialRingsDegreesNs x d) (hde : d ≤ e) : PolynomialRingsDegreesNs x e :=
  fun m hm => (h m hm).trans hde

private lemma PolynomialRingsDegreesNs.add {x y : ArtinGaloisNs1316 F} {d : ℤ} (hx : PolynomialRingsDegreesNs x d) (hy : PolynomialRingsDegreesNs y d) : PolynomialRingsDegreesNs (x + y) d :=
  fun m hm => (Finset.mem_union.1 (MvPolynomial.support_add hm)).elim (hx m) (hy m)

private lemma PolynomialRingsDegreesNs.mvpoly_poly_eq_lem_14 {x : ArtinGaloisNs1316 F} {d : ℤ} (hx : PolynomialRingsDegreesNs x d) : PolynomialRingsDegreesNs (-x) d := by
  intro m hm
  rw [MvPolynomial.support_neg] at hm
  exact hx m hm

private lemma sum_mem_lem_1408 {ι : Type*} (s : Finset ι) (f : ι → ArtinGaloisNs1316 F) {d : ℤ}
    (h : ∀ k ∈ s, PolynomialRingsDegreesNs (f k) d) :
    PolynomialRingsDegreesNs (∑ k ∈ s, f k) d :=
  Finset.sum_induction f (fun x => PolynomialRingsDegreesNs x d) (fun _ _ hx hy => hx.add hy) (polynomial_rings_le_lem_546 d) h

private lemma PolynomialRingsDegreesNs.mul {x y : ArtinGaloisNs1316 F} {d e : ℤ} (hx : PolynomialRingsDegreesNs x d) (hy : PolynomialRingsDegreesNs y e) :
    PolynomialRingsDegreesNs (x * y) (d + e) := by
  classical
  intro m hm
  obtain ⟨p, hp, q, hq, rfl⟩ := Finset.mem_add.1 (MvPolynomial.support_mul x y hm)
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)]
  rw [Nat.cast_add]
  exact add_le_add (hx p hp) (hy q hq)

private lemma mvpoly_poly_supp_mem_lem_72 : PolynomialRingsDegreesNs (1 : ArtinGaloisNs1316 F) 0 := by
  intro m hm
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_one] at hm
  split_ifs at hm with h
  · subst h; simp
  · exact absurd rfl hm

private lemma sum_prod_mem_lem_136 {ι : Type*} (s : Finset ι) (f : ι → ArtinGaloisNs1316 F) (d : ι → ℤ)
    (h : ∀ k ∈ s, PolynomialRingsDegreesNs (f k) (d k)) : PolynomialRingsDegreesNs (∏ k ∈ s, f k) (∑ k ∈ s, d k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using mvpoly_poly_supp_mem_lem_72
  | insert k s hk ih =>
    rw [Finset.prod_insert hk, Finset.sum_insert hk]
    exact (h k (Finset.mem_insert_self k s)).mul (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

private lemma polynomial_rings_eq_lem_6578 {x : ArtinGaloisNs1316 F} {n : ℕ} (h : x.IsHomogeneous n) : PolynomialRingsDegreesNs x n := by
  intro m hm
  have := h (MvPolynomial.mem_support_iff.1 hm)
  rw [Finsupp.weight_apply] at this
  simp only [Pi.one_apply, smul_eq_mul, mul_one] at this
  exact_mod_cast this.le

private lemma mvpoly_poly_tot_deg_le_lem_16 {x : ArtinGaloisNs1316 F} {n : ℕ} (h : PolynomialRingsDegreesNs x n) : x.totalDegree ≤ n :=
  Finset.sup_le fun m hm => by exact_mod_cast h m hm

end Degrees

section h_step_hyp_25920
variable {F : Type} [Field F] {n : ℕ}

private lemma mvpoly_poly_matrix_eq_lem_70 (c : F) : PolynomialRingsDegreesNs (MvPolynomial.C c : ArtinGaloisNs1316 F) 0 := by
  intro m hm
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C] at hm
  split_ifs at hm with h
  · subst h; simp
  · exact absurd rfl hm

private def PolynomialRingsDegreesNs2 (a : ℕ) (w : ℤ) (E : Matrix (Fin n) (Fin n) (ArtinGaloisNs1316 F)) : Prop :=
  ∀ i j : Fin n, PolynomialRingsDegreesNs (E i j) (w + a * (j : ℕ) - a * (i : ℕ))

private lemma matrix_eq_lem_1824 (a : ℕ) : PolynomialRingsDegreesNs2 a 0 (1 : Matrix (Fin n) (Fin n) (ArtinGaloisNs1316 F)) := by
  intro i j
  rw [Matrix.one_apply]
  split_ifs with h
  · subst h; exact mvpoly_poly_supp_mem_lem_72.mono (le_of_eq (by ring))
  · exact polynomial_rings_le_lem_546 _

private lemma PolynomialRingsDegreesNs2.mul {a : ℕ} {w v : ℤ} {E E' : Matrix (Fin n) (Fin n) (ArtinGaloisNs1316 F)} (hE : PolynomialRingsDegreesNs2 a w E)
    (h_exp_le_hyp_114 : PolynomialRingsDegreesNs2 a v E') : PolynomialRingsDegreesNs2 a (w + v) (E * E') := by
  intro i j
  rw [Matrix.mul_apply]
  exact sum_mem_lem_1408 _ _ fun k _ => ((hE i k).mul (h_exp_le_hyp_114 k j)).mono (le_of_eq (by ring))

private lemma PolynomialRingsDegreesNs2.pow {a : ℕ} {w : ℤ} {E : Matrix (Fin n) (Fin n) (ArtinGaloisNs1316 F)} (hE : PolynomialRingsDegreesNs2 a w E)
    (k : ℕ) :
    PolynomialRingsDegreesNs2 a (k * w) (E ^ k) := by
  induction k with
  | zero => simpa using matrix_eq_lem_1824 (F := F) (n := n) a
  | succ k ih =>
    rw [pow_succ]
    have := ih.mul hE
    convert this using 2
    push_cast; ring

private lemma PolynomialRingsDegreesNs2.smul {a : ℕ} {w v : ℤ} {c : ArtinGaloisNs1316 F} {E : Matrix (Fin n) (Fin n) (ArtinGaloisNs1316 F)}
    (hc : PolynomialRingsDegreesNs c v)
    (hE : PolynomialRingsDegreesNs2 a w E) : PolynomialRingsDegreesNs2 a (v + w) (c • E) := by
  intro i j
  rw [Matrix.smul_apply, smul_eq_mul]
  exact (hc.mul (hE i j)).mono (le_of_eq (by ring))

private lemma sum_mem_of_matrix_lem_34 {ι : Type*} (s : Finset ι) (f : ι → Matrix (Fin n) (Fin n) (ArtinGaloisNs1316 F))
    {a : ℕ} {w : ℤ}
    (h : ∀ k ∈ s, PolynomialRingsDegreesNs2 a w (f k)) : PolynomialRingsDegreesNs2 a w (∑ k ∈ s, f k) := by
  intro i j
  rw [Matrix.sum_apply]
  exact sum_mem_lem_1408 _ _ fun k hk => h k hk i j

private lemma polynomial_rings_prop_of_matrix_coeff_lem {a : ℕ} {w : ℤ} {E : Matrix (Fin n) (Fin n) (ArtinGaloisNs1316 F)} (hE : PolynomialRingsDegreesNs2 a a E)
    (H : (ArtinGaloisNs1316 F)[X])
    (hH : ∀ k, PolynomialRingsDegreesNs (H.coeff k) (w - a * k)) : PolynomialRingsDegreesNs2 a w (aeval E H) := by
  rw [aeval_eq_sum_range]
  refine sum_mem_of_matrix_lem_34 _ _ fun k _ => ?_
  have := PolynomialRingsDegreesNs2.smul (hH k) (hE.pow k)
  convert this using 1
  ring

private lemma det_prop_of_matrix_lem_40 {a : ℕ} {w : ℤ} {E : Matrix (Fin n) (Fin n) (ArtinGaloisNs1316 F)} (hE : PolynomialRingsDegreesNs2 a w E) :
    PolynomialRingsDegreesNs E.det (n * w) := by
  rw [Matrix.det_apply]
  refine sum_mem_lem_1408 _ _ fun σ _ => ?_
  have mvpoly_poly_tot_deg_le_lem_206 : PolynomialRingsDegreesNs (∏ i, E (σ i) i) (n * w) := by
    have := sum_prod_mem_lem_136 Finset.univ (fun i => E (σ i) i)
      (fun i => w + a * ((i : Fin n) : ℕ) - a * ((σ i : Fin n) : ℕ)) fun i _ => hE (σ i) i
    convert this using 1
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib,
      Equiv.sum_comp σ (fun i : Fin n => (a : ℤ) * ((i : Fin n) : ℕ))]
    simp
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> rw [h]
  · rwa [one_smul]
  · rw [Units.neg_smul, one_smul]; exact mvpoly_poly_tot_deg_le_lem_206.mvpoly_poly_eq_lem_14

private def matrixNatDegDef {R : Type*} [CommRing R] (G : R[X]) :
    Matrix (Fin G.natDegree) (Fin G.natDegree) R :=
  Matrix.of fun i j => (X ^ ((j : ℕ) + 1) %ₘ G).coeff i

private lemma matrix_eq_lem_514 {R : Type*} [CommRing R] {G : R[X]} (hG : G.Monic) :
    Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hG).basis (AdjoinRoot.root G) =
        matrixNatDegDef G := by
  ext i j
  rw [Algebra.leftMulMatrix_eq_repr_mul, PowerBasis.coe_basis, AdjoinRoot.powerBasis'_gen,
      ← pow_succ',
    ← AdjoinRoot.mk_X, ← map_pow]
  exact (AdjoinRoot.powerBasisAux'_repr_apply_to_fun hG _ i).trans
      (by rw [AdjoinRoot.modByMonicHom_mk]; rfl)

private lemma det_eq_lem_38 {R : Type*} [CommRing R] {G : R[X]} (hG : G.Monic) (H : R[X]) :
    Algebra.norm R (AdjoinRoot.mk G H) = (aeval (matrixNatDegDef G) H).det := by
  rw [Algebra.norm_eq_matrix_det (AdjoinRoot.powerBasis' hG).basis, ← AdjoinRoot.aeval_eq,
      ← aeval_algHom_apply,
    matrix_eq_lem_514 hG]
  rfl

end h_step_hyp_25920

section Resultant
variable {F : Type} [Field F]

private lemma nat_deg_eq_lem_44 {R : Type*} [CommRing R] [Nontrivial R] {G : R[X]}
    (hG : G.Monic) :
    X ^ G.natDegree %ₘ G = X ^ G.natDegree - G := by
  have hX : (X ^ G.natDegree : R[X]).degree = G.degree := by
    rw [degree_X_pow, degree_eq_natDegree hG.ne_zero]
  have hlt := degree_sub_lt_left hX (monic_X_pow _).ne_zero
      (by rw [leadingCoeff_X_pow, hG.leadingCoeff])
  rw [hX] at hlt
  calc X ^ G.natDegree %ₘ G = (X ^ G.natDegree - G) %ₘ G := by
        rw [sub_modByMonic, modByMonic_self hG, sub_zero]
    _ = X ^ G.natDegree - G := (modByMonic_eq_self_iff hG).2 hlt

private lemma polynomial_rings_prop_of_coeff_nat_deg_lem_4 {G : (ArtinGaloisNs1316 F)[X]} {a : ℕ} (hG : G.Monic)
    (hom : ∀ k ≤ G.natDegree, (G.coeff k).IsHomogeneous (a * (G.natDegree - k))) :
        PolynomialRingsDegreesNs2 a a (matrixNatDegDef G) := by
  intro i j
  simp only [matrixNatDegDef, Matrix.of_apply]
  have hi := i.isLt
  have hj := j.isLt
  rcases Nat.lt_or_ge ((j : ℕ) + 1) G.natDegree with h | h
  · rw [(modByMonic_eq_self_iff hG).2
        (by rw [degree_X_pow, degree_eq_natDegree hG.ne_zero]; exact_mod_cast h),
      coeff_X_pow]
    split_ifs with hij
    · have e : (((i : ℕ) : ℤ)) = ((j : ℕ) : ℤ) + 1 := by exact_mod_cast hij
      exact mvpoly_poly_supp_mem_lem_72.mono (le_of_eq (by rw [e]; ring))
    · exact polynomial_rings_le_lem_546 _
  · have h_le_hyp_8252 : (j : ℕ) + 1 = G.natDegree := by omega
    rw [h_le_hyp_8252, nat_deg_eq_lem_44 hG, coeff_sub,             coeff_X_pow, ite_eq_right (Nat.ne_of_lt hi),
        zero_sub]
    refine (polynomial_rings_eq_lem_6578 (hom i hi.le)).mvpoly_poly_eq_lem_14.mono     (le_of_eq ?_)
    have e1 : (((G.natDegree - (i : ℕ) : ℕ)) : ℤ)   = (G.natDegree : ℤ) - (i : ℕ) := by omega
    have e2 : (G.natDegree : ℤ) = ((j : ℕ) : ℤ)     + 1 := by exact_mod_cast h_le_hyp_8252.symm
    rw [Nat.cast_mul, e1, e2]
    ring

private lemma deriv_nat_deg_le_of_coeff_lem {G : (ArtinGaloisNs1316 F)[X]} {a : ℕ} (hG : G.Monic)
    (hom : ∀ k ≤ G.natDegree, (G.coeff k).IsHomogeneous (a * (G.natDegree - k))) :
    (tensor_liouville_le_lem_2 G (derivative G)).totalDegree ≤ G.natDegree * (a * (G.natDegree - 1)) := by
  have hD : ∀ k : ℕ, PolynomialRingsDegreesNs ((derivative G).coeff k)
      (((a * (G.natDegree - 1) : ℕ) : ℤ) - a * k) := by
    intro k
    rw [coeff_derivative]
    rcases Nat.lt_or_ge k G.natDegree with hk | hk
    · have hc : ((k : ArtinGaloisNs1316 F) + 1) = MvPolynomial.C ((k : F) + 1) := by simp
      rw [hc]
      refine ((polynomial_rings_eq_lem_6578 (hom (k + 1) hk)).mul (mvpoly_poly_matrix_eq_lem_70 _)).mono              (le_of_eq ?_)
      have e1 : (((G.natDegree - (k + 1) : ℕ)) : ℤ) = (G.natDegree : ℤ)     - k - 1 := by omega
      have e2 : (((G.natDegree - 1 : ℕ)) : ℤ) = (G.natDegree : ℤ) - 1 :=    by omega
      rw [Nat.cast_mul, Nat.cast_mul, e1, e2]
      ring
    · rw [coeff_eq_zero_of_natDegree_lt (by omega : G.natDegree < k + 1), zero_mul]
      exact polynomial_rings_le_lem_546 _
  have := det_prop_of_matrix_lem_40 (polynomial_rings_prop_of_matrix_coeff_lem (polynomial_rings_prop_of_coeff_nat_deg_lem_4 hG hom) _ hD)
  rw [tensor_liouville_le_lem_2, det_eq_lem_38 hG]
  exact mvpoly_poly_tot_deg_le_lem_16 (by rw [Nat.cast_mul]; exact this)

private lemma polynomial_rings_eq_lem_2894 {R S : Type*} [CommRing R] [CommRing S] [Nontrivial S] (φ : R →+* S)
    {G : R[X]}
    (hG : G.Monic) (H : R[X]) :
    φ (Algebra.norm R (AdjoinRoot.mk G H)) = Algebra.norm S
        (AdjoinRoot.mk (G.map φ) (H.map φ)) := by
  rw [det_eq_lem_38 hG, det_eq_lem_38 (hG.map φ), RingHom.map_det]
  have IsPolyCoeffNatDegLePred6 : (G.map φ).natDegree = G.natDegree := hG.natDegree_map φ
  let e : Fin (G.map φ).natDegree ≃ Fin G.natDegree := finCongr IsPolyCoeffNatDegLePred6
  have abs_eq_lem_1044 : φ.mapMatrix (matrixNatDegDef G) = Matrix.reindex e e (matrixNatDegDef (G.map φ)) := by
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.reindex_apply,
        Matrix.submatrix_apply, matrixNatDegDef,
      Matrix.of_apply]
    rw [← coeff_map, map_modByMonic φ hG, Polynomial.map_pow, map_X]
    rfl
  have mvpoly_poly_coeff_eq_lem_106 : ∀ M : Matrix (Fin G.natDegree) (Fin G.natDegree) R,
      φ.mapMatrix (aeval M H) = aeval (φ.mapMatrix M) (H.map φ) := by
    intro M
    rw [aeval_eq_sum_range, aeval_eq_sum_range' (n := H.natDegree + 1)
      (Nat.lt_succ_of_le (natDegree_map_le))]
    simp only [map_sum, coeff_map]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← map_pow]
    ext i j
    simp [Matrix.smul_apply]
  rw [mvpoly_poly_coeff_eq_lem_106, abs_eq_lem_1044, ← Matrix.coe_reindexAlgEquiv S S e, aeval_algHom_apply, Matrix.coe_reindexAlgEquiv,
    Matrix.det_reindex_self]

end Resultant

section CoreArithmeticNs2430
variable {K : Type} [Field K] {Ω : Type} [Field Ω] [Algebra AlgebraicNumbers Ω]

private lemma mvpoly_poly_deriv_eq_lem_44 (C : CoreArithmeticNs2430 Ω) (i : K →+* AlgebraicNumbers) (P : ArtinGaloisNs1316 K) :
    C.d (MvPolynomial.eval₂Hom ((algebraMap AlgebraicNumbers Ω).comp i) ![1, C.t] P) =
      MvPolynomial.eval₂Hom ((algebraMap AlgebraicNumbers Ω).comp i) ![1, C.t] (MvPolynomial.pderiv 1 P) := by
  set ψ := MvPolynomial.eval₂Hom ((algebraMap AlgebraicNumbers Ω).comp i) ![1, C.t]
  induction P using MvPolynomial.induction_on with
  | C a => simp [ψ]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p n hp =>
    have hX : C.d (ψ (MvPolynomial.X n)) = ψ (MvPolynomial.pderiv 1 (MvPolynomial.X n)) := by
      fin_cases n <;> simp [ψ, MvPolynomial.pderiv_X, C.prop_fld_1214]
    rw [map_mul, Derivation.leibniz, hp, Derivation.leibniz, smul_eq_mul, smul_eq_mul, smul_eq_mul,
        smul_eq_mul,
      map_add, map_mul, map_mul, hX]

private lemma mvpoly_poly_deriv_eq_lem_110 (C : CoreArithmeticNs2430 Ω) (i : K →+* AlgebraicNumbers) (s : Ω) (P : (ArtinGaloisNs1316 K)[X]) :
    C.d (P.eval₂ (MvPolynomial.eval₂Hom ((algebraMap AlgebraicNumbers Ω).comp i) ![1, C.t]) s) =
      (val_iff_lem_160 1 P).eval₂ (MvPolynomial.eval₂Hom ((algebraMap AlgebraicNumbers Ω).comp i) ![1, C.t]) s +
        (derivative P).eval₂ (MvPolynomial.eval₂Hom ((algebraMap AlgebraicNumbers Ω).comp i) ![1, C.t])
            s * C.d s := by
  set ψ := MvPolynomial.eval₂Hom ((algebraMap AlgebraicNumbers Ω).comp i) ![1, C.t]
  have e1 : P.eval₂ ψ s = ∑ j ∈ P.support, ψ (P.coeff j) * s ^ j := eval₂_eq_sum
  have e2 : (val_iff_lem_160 1 P).eval₂ ψ s = ∑ j ∈ P.support,
      ψ (MvPolynomial.pderiv 1 (P.coeff j)) * s ^ j := by
    simp only [val_iff_lem_160, eval₂_finsetSum, eval₂_monomial]
  have matrix_linear_eq_lem_9940 : (derivative P).eval₂ ψ s = ∑ j ∈ P.support, ψ (P.coeff j) * j * s ^ (j - 1) := by
    rw [derivative_apply, Polynomial.sum_def, eval₂_finsetSum]
    simp only [eval₂_mul, eval₂_C, eval₂_X_pow, map_mul, map_natCast, eval₂_natCast]
  rw [e1, e2, matrix_linear_eq_lem_9940, map_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Derivation.leibniz, Derivation.leibniz_pow, mvpoly_poly_deriv_eq_lem_44]
  simp only [smul_eq_mul, nsmul_eq_mul]
  ring

private lemma mvpoly_poly_nat_deg_le_lem_2 (i : K →+* AlgebraicNumbers) (P : ArtinGaloisNs1316 K) :
    (MvPolynomial.eval₂Hom (Polynomial.C.comp i) ![1, X] P).natDegree ≤ P.totalDegree := by
  rw [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_eq']
  refine natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
  rw [Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, one_mul, RingHom.coe_comp,
      Function.comp_apply]
  refine (natDegree_C_mul_le _ _).trans ((natDegree_X_pow_le _).trans ?_)
  refine le_trans ?_ (MvPolynomial.le_totalDegree hm)
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]
  omega

end CoreArithmeticNs2430

theorem polynomial_rings_eq_lem_5766 : PolynomialRingsNs1190 := by
  intro K _ _ i Ω _ _ C s a l G ha h2 hF primeSpectrumIdealPrimeDef hs hR
  have : FiniteDimensional AlgebraicNumbers⟮C.t⟯ Ω := C.finite
  let h_step_hyp_22850 : ArtinGaloisNs1316 K →+* AlgebraicNumbers⟮C.t⟯ :=
    MvPolynomial.eval₂Hom ((algebraMap AlgebraicNumbers AlgebraicNumbers⟮C.t⟯).comp i) ![1, AdjoinSimple.gen AlgebraicNumbers C.t]
  set ψ : ArtinGaloisNs1316 K →+* Ω := MvPolynomial.eval₂Hom ((algebraMap AlgebraicNumbers Ω).comp i) ![1, C.t] with h_step_hyp_45494
  have hψ : (algebraMap AlgebraicNumbers⟮C.t⟯ Ω).comp h_step_hyp_22850 = ψ := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) (fun n => ?_)
    · simp [h_step_hyp_22850, ψ]
    · fin_cases n <;> simp [h_step_hyp_22850, ψ]
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ P : (ArtinGaloisNs1316 K)[X], aeval s (P.map h_step_hyp_22850) = P.eval₂ ψ s := fun P => by
    rw [aeval_def, eval₂_map, hψ]
  have htop : AlgebraicNumbers⟮C.t⟯⟮s⟯ = ⊤ :=
    restrictScalars_eq_top_iff.1 (by rw [adjoin_adjoin_left, Set.singleton_union]; exact primeSpectrumIdealPrimeDef)
  have hsi : IsIntegral AlgebraicNumbers⟮C.t⟯ s := .of_finite _ s
  have artin_galois_exists_of_submodule_matrix_lem : G.map h_step_hyp_22850 = minpoly AlgebraicNumbers⟮C.t⟯ s := by
    refine eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hsi) (hF.monic.map h_step_hyp_22850)
      (minpoly.dvd _ s (by rw [matrix_linear_eq_of_mvpoly_poly_lem_12]; exact hs)) ?_
    have := IntermediateField.adjoin.finrank hsi
    rw [htop, IntermediateField.finrank_top'] at this
    rw [hF.monic.natDegree_map, hF.deg, ← this]
    rfl
  have hnorm : ∀ p : AlgebraicNumbers⟮C.t⟯[X], Algebra.norm AlgebraicNumbers⟮C.t⟯ (AdjoinRoot.mk (minpoly AlgebraicNumbers⟮C.t⟯ s) p) =
      Algebra.norm AlgebraicNumbers⟮C.t⟯ (aeval s p) := by
    intro p
    let e : AdjoinRoot (minpoly AlgebraicNumbers⟮C.t⟯ s) ≃ₐ[AlgebraicNumbers⟮C.t⟯] Ω :=
      (adjoinRootEquivAdjoin _ hsi).trans ((equivOfEq htop).trans topEquiv)
    have he : e (AdjoinRoot.mk _ p) = aeval s p := by
      rw [← AdjoinRoot.aeval_eq, ← aeval_algHom_apply]
      congr 1
      simp [e, adjoinRootEquivAdjoin_apply_root]
    rw [← he, Algebra.norm_eq_of_algEquiv]
  have hres : ∀ H : (ArtinGaloisNs1316 K)[X], h_step_hyp_22850 (tensor_liouville_le_lem_2 G H) = Algebra.norm AlgebraicNumbers⟮C.t⟯ (H.eval₂ ψ s) := by
    intro H
    rw [tensor_liouville_le_lem_2, polynomial_rings_eq_lem_2894 h_step_hyp_22850 hF.monic, artin_galois_exists_of_submodule_matrix_lem, hnorm, matrix_linear_eq_of_mvpoly_poly_lem_12]
  have hd := mvpoly_poly_deriv_eq_lem_110 C i s G
  rw [← h_step_hyp_45494, hs, map_zero] at hd
  have hf : (mvpolyPolyDerivDef_68 G 0 (-1) (MvPolynomial.C (l : K) * MvPolynomial.X 0 ^ (a - 1))).eval₂ ψ s =
      (derivative G).eval₂ ψ s * ((l : Ω) + C.d s) := by
    simp only [mvpolyPolyDerivDef_68, eval₂_add, eval₂_mul, eval₂_C, map_mul, map_pow, map_zero, map_neg, map_one,
        zero_mul,
      zero_add]
    have h1 : ψ (MvPolynomial.X 0) = 1 := by simp [h_step_hyp_45494]
    have hl : ψ (MvPolynomial.C (l : K)) = l := by simp [h_step_hyp_45494]
    rw [eval₂_neg, eval₂_one, eval₂_pow, eval₂_C, h1, one_pow, hl]
    linear_combination hd
  have hG' : (derivative G).eval₂ ψ s ≠ 0 := by
    rw [← matrix_linear_eq_of_mvpoly_poly_lem_12, ← derivative_map, artin_galois_exists_of_submodule_matrix_lem]
    exact (Algebra.IsSeparable.isSeparable _ s).aeval_derivative_ne_zero (minpoly.aeval _ s)
  set ν := Algebra.norm AlgebraicNumbers⟮C.t⟯ ((l : Ω) + C.d s) with hν
  have hΔ : h_step_hyp_22850 (tensor_liouville_le_lem_2 G (derivative G)) ≠ 0 := by
    rw [hres]
    exact Algebra.norm_ne_zero_iff.2 hG'
  have hΦ : h_step_hyp_22850 (tensor_liouville_le_lem_2 G (mvpolyPolyDerivDef_68 G 0 (-1) (MvPolynomial.C (l : K) * MvPolynomial.X 0 ^ (a - 1)))) =
      h_step_hyp_22850 (tensor_liouville_le_lem_2 G (derivative G)) * ν := by
    rw [hres, hres, hf, map_mul]
  let ρ : ArtinGaloisNs1316 K →+* AlgebraicNumbers[X] := MvPolynomial.eval₂Hom (Polynomial.C.comp i) ![1, X]
  have hρ : ∀ P, ((h_step_hyp_22850 P : AlgebraicNumbers⟮C.t⟯) : Ω) = aeval C.t (ρ P) := by
    have : (algebraMap AlgebraicNumbers⟮C.t⟯ Ω).comp h_step_hyp_22850 = (aeval C.t).toRingHom.comp ρ := by
      rw [hψ]
      refine MvPolynomial.ringHom_ext (fun r => ?_) (fun n => ?_)
      · simp [ψ, ρ]
      · fin_cases n <;> simp [ψ, ρ]
    exact fun P => congrArg (fun f => f P) this
  refine ⟨ha, h2, hF, ?_, ?_, ?_⟩
  · simpa using (MvPolynomial.isHomogeneous_C (Fin 2) (l : K)).mul
        (MvPolynomial.isHomogeneous_X_pow 0 (a - 1))
  · let _ : Algebra K AlgebraicNumbers := i.toAlgebra
    let j : AlgebraicClosure K →ₐ[K] AlgebraicNumbers := IsAlgClosed.lift
    let h_step_hyp_62218 : ArtinGaloisNs1316 (AlgebraicClosure K) →+* AlgebraicNumbers⟮C.t⟯ :=
      MvPolynomial.eval₂Hom ((algebraMap AlgebraicNumbers AlgebraicNumbers⟮C.t⟯).comp j.toRingHom) ![1, AdjoinSimple.gen AlgebraicNumbers C.t]
    have hcomp : h_step_hyp_62218.comp (MvPolynomial.map (algebraMap K (AlgebraicClosure K))) = h_step_hyp_22850 := by
      refine MvPolynomial.ringHom_ext (fun r => ?_) (fun n => ?_)
      · simp only [h_step_hyp_62218, h_step_hyp_22850, RingHom.comp_apply, MvPolynomial.map_C, MvPolynomial.eval₂Hom_C,
          AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, AlgHom.commutes]
        rfl
      · simp [h_step_hyp_62218, h_step_hyp_22850]
    have h_eq_hyp_696 : (G.map (MvPolynomial.map (algebraMap K (AlgebraicClosure K)))).Monic :=
        hF.monic.map _
    have hirr : Irreducible (G.map h_step_hyp_22850) := artin_galois_exists_of_submodule_matrix_lem ▸ minpoly.irreducible hsi
    have key : ∀ P : (ArtinGaloisNs1316 (AlgebraicClosure K))[X], IsUnit P.leadingCoeff → IsUnit (P.map h_step_hyp_62218) →
        IsUnit P := by
      intro P hu h_eq_hyp_9392
      have h0 : h_step_hyp_62218 P.leadingCoeff ≠ 0 := (hu.map h_step_hyp_62218).ne_zero
      have hP := natDegree_eq_zero_of_isUnit h_eq_hyp_9392
      rw [natDegree_map_of_leadingCoeff_ne_zero _ h0] at hP
      have hc : P.coeff 0 = P.leadingCoeff := by rw [leadingCoeff, hP]
      rw [eq_C_of_natDegree_eq_zero hP, hc]
      exact isUnit_C.2 hu
    refine irreducible_iff.2 ⟨fun hu => ?_, fun P Q hPQ => ?_⟩
    · have := natDegree_eq_zero_of_isUnit hu
      rw [hF.monic.natDegree_map, hF.deg] at this
      omega
    · have hlc : P.leadingCoeff * Q.leadingCoeff = 1 := by
        rw [← leadingCoeff_mul, ← hPQ, h_eq_hyp_696.leadingCoeff]
      have mvpoly_poly_coeff_eq_lem_106 : G.map h_step_hyp_22850 = P.map h_step_hyp_62218 * Q.map h_step_hyp_62218 := by
        rw [← Polynomial.map_mul, ← hPQ, Polynomial.map_map, hcomp]
      rcases hirr.isUnit_or_isUnit mvpoly_poly_coeff_eq_lem_106 with h | h
      · exact Or.inl (key P (isUnit_iff_exists_inv.2 ⟨_, hlc⟩) h)
      · exact Or.inr (key Q (isUnit_iff_exists_inv.2 ⟨_, (mul_comm _ _).trans hlc⟩) h)
  · intro h h_tot_deg_hyp_6 h_step_hyp_54970
    obtain ⟨k, hk⟩ := h_tot_deg_hyp_6
    obtain ⟨m, hm⟩ := h_step_hyp_54970
    have h_step_hyp_55418 := hΔ
    rw [hk, map_mul] at h_step_hyp_55418
    have infPlaceFinPlaceDiscrDef : h_step_hyp_22850 h ≠ 0 := left_ne_zero_of_mul h_step_hyp_55418
    have core_arithmetic_exists_lem_758 : h_step_hyp_22850 k ≠ 0 := right_ne_zero_of_mul h_step_hyp_55418
    have artin_galois_eq_lem_782 : h_step_hyp_22850 m = h_step_hyp_22850 k * ν := by
      have := hΦ
      rw [hk, hm, map_mul, map_mul, mul_assoc] at this
      exact mul_left_cancel₀ infPlaceFinPlaceDiscrDef this
    have hB : ρ k ≠ 0 := by
      intro h0
      apply core_arithmetic_exists_lem_758
      have := hρ k
      rw [h0, map_zero] at this
      exact_mod_cast this
    have h_step_hyp_18246 := hR (ρ m) (ρ k) hB (by rw [← hρ, ← hρ, artin_galois_eq_lem_782]; push_cast; ring)
    have IsPolyCoeffNatDegLePred6 : (ρ k).natDegree ≤ k.totalDegree := mvpoly_poly_nat_deg_le_lem_2 i k
    have hom : ∀ j ≤ G.natDegree, (G.coeff j).IsHomogeneous (a * (G.natDegree - j)) := by
      intro j hj
      rw [hF.deg] at hj ⊢
      exact hF.hom j hj
    have h_le_hyp_7034 := deriv_nat_deg_le_of_coeff_lem hF.monic hom
    rw [hk, MvPolynomial.totalDegree_mul_of_isDomain (fun h0 => infPlaceFinPlaceDiscrDef (by rw [h0, map_zero]))
      (fun h0 => core_arithmetic_exists_lem_758 (by rw [h0, map_zero])), hF.deg] at h_le_hyp_7034
    have e : C.degree_2 * (a * (C.degree_2 - 1)) = a * C.degree_2 * (C.degree_2 - 1) := by ring
    omega

end ExplicitBounds.ArtinGaloisNs1930
