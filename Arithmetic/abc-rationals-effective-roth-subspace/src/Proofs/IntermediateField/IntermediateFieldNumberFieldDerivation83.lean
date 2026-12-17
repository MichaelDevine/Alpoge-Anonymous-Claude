import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivationDefs13

noncomputable section
namespace aux_sym_4781.AuxNs4211
open aux_sym_5167 aux_sym_5167.AuxNs5932
open NumberField Polynomial IntermediateField Module WithZero aux_sym_5167.D

section Degrees
variable {F : Type} [Field F]

private def AuxNs823 (x : AuxStruct153 F) (d : ℤ) : Prop := ∀ m ∈ x.support, ((m.sum fun _ e => e : ℕ) : ℤ) ≤ d

private lemma aux_lem_9331 (d : ℤ) : AuxNs823 (0 : AuxStruct153 F) d := by simp [AuxNs823]

private lemma AuxNs823.mono {x : AuxStruct153 F} {d e : ℤ} (h : AuxNs823 x d) (hde : d ≤ e) : AuxNs823 x e :=
  fun m hm => (h m hm).trans hde

private lemma AuxNs823.add {x y : AuxStruct153 F} {d : ℤ} (hx : AuxNs823 x d) (hy : AuxNs823 y d) : AuxNs823 (x + y) d :=
  fun m hm => (Finset.mem_union.1 (MvPolynomial.support_add hm)).elim (hx m) (hy m)

private lemma AuxNs823.aux_sym_191 {x : AuxStruct153 F} {d : ℤ} (hx : AuxNs823 x d) : AuxNs823 (-x) d := by
  intro m hm
  rw [MvPolynomial.support_neg] at hm
  exact hx m hm

private lemma sum_mem_of_finset_lem_49 {ι : Type*} (s : Finset ι) (f : ι → AuxStruct153 F) {d : ℤ}
    (h : ∀ k ∈ s, AuxNs823 (f k) d) :
    AuxNs823 (∑ k ∈ s, f k) d :=
  Finset.sum_induction f (fun x => AuxNs823 x d) (fun _ _ hx hy => hx.add hy) (aux_lem_9331 d) h

private lemma AuxNs823.mul {x y : AuxStruct153 F} {d e : ℤ} (hx : AuxNs823 x d) (hy : AuxNs823 y e) :
    AuxNs823 (x * y) (d + e) := by
  classical
  intro m hm
  obtain ⟨p, hp, q, hq, rfl⟩ := Finset.mem_add.1 (MvPolynomial.support_mul x y hm)
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)]
  rw [Nat.cast_add]
  exact add_le_add (hx p hp) (hy q hq)

private lemma aux_lem_19683 : AuxNs823 (1 : AuxStruct153 F) 0 := by
  intro m hm
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_one] at hm
  split_ifs at hm with h
  · subst h; simp
  · exact absurd rfl hm

private lemma sum_prod_mem_of_finset_lem_28 {ι : Type*} (s : Finset ι) (f : ι → AuxStruct153 F) (d : ι → ℤ)
    (h : ∀ k ∈ s, AuxNs823 (f k) (d k)) : AuxNs823 (∏ k ∈ s, f k) (∑ k ∈ s, d k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using aux_lem_19683
  | insert k s hk ih =>
    rw [Finset.prod_insert hk, Finset.sum_insert hk]
    exact (h k (Finset.mem_insert_self k s)).mul (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

private lemma aux_lem_29439 {x : AuxStruct153 F} {n : ℕ} (h : x.IsHomogeneous n) : AuxNs823 x n := by
  intro m hm
  have := h (MvPolynomial.mem_support_iff.1 hm)
  rw [Finsupp.weight_apply] at this
  simp only [Pi.one_apply, smul_eq_mul, mul_one] at this
  exact_mod_cast this.le

private lemma mvpoly_le_lem_16 {x : AuxStruct153 F} {n : ℕ} (h : AuxNs823 x n) : x.totalDegree ≤ n :=
  Finset.sup_le fun m hm => by exact_mod_cast h m hm

end Degrees

section h_step_22916
variable {F : Type} [Field F] {n : ℕ}

private lemma mvpoly_lem_285 (c : F) : AuxNs823 (MvPolynomial.C c : AuxStruct153 F) 0 := by
  intro m hm
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C] at hm
  split_ifs at hm with h
  · subst h; simp
  · exact absurd rfl hm

private def AuxNs5721 (a : ℕ) (w : ℤ) (E : Matrix (Fin n) (Fin n) (AuxStruct153 F)) : Prop :=
  ∀ i j : Fin n, AuxNs823 (E i j) (w + a * (j : ℕ) - a * (i : ℕ))

private lemma matrix_lem_87 (a : ℕ) : AuxNs5721 a 0 (1 : Matrix (Fin n) (Fin n) (AuxStruct153 F)) := by
  intro i j
  rw [Matrix.one_apply]
  split_ifs with h
  · subst h; exact aux_lem_19683.mono (le_of_eq (by ring))
  · exact aux_lem_9331 _

private lemma AuxNs5721.mul {a : ℕ} {w v : ℤ} {E E' : Matrix (Fin n) (Fin n) (AuxStruct153 F)} (hE : AuxNs5721 a w E)
    (h_step_42058 : AuxNs5721 a v E') : AuxNs5721 a (w + v) (E * E') := by
  intro i j
  rw [Matrix.mul_apply]
  exact sum_mem_of_finset_lem_49 _ _ fun k _ => ((hE i k).mul (h_step_42058 k j)).mono (le_of_eq (by ring))

private lemma AuxNs5721.pow {a : ℕ} {w : ℤ} {E : Matrix (Fin n) (Fin n) (AuxStruct153 F)} (hE : AuxNs5721 a w E)
    (k : ℕ) :
    AuxNs5721 a (k * w) (E ^ k) := by
  induction k with
  | zero => simpa using matrix_lem_87 (F := F) (n := n) a
  | succ k ih =>
    rw [pow_succ]
    have := ih.mul hE
    convert this using 2
    push_cast; ring

private lemma AuxNs5721.smul {a : ℕ} {w v : ℤ} {c : AuxStruct153 F} {E : Matrix (Fin n) (Fin n) (AuxStruct153 F)}
    (hc : AuxNs823 c v)
    (hE : AuxNs5721 a w E) : AuxNs5721 a (v + w) (c • E) := by
  intro i j
  rw [Matrix.smul_apply, smul_eq_mul]
  exact (hc.mul (hE i j)).mono (le_of_eq (by ring))

private lemma sum_mem_of_matrix_finset_lem_3 {ι : Type*} (s : Finset ι) (f : ι → Matrix (Fin n) (Fin n) (AuxStruct153 F))
    {a : ℕ} {w : ℤ}
    (h : ∀ k ∈ s, AuxNs5721 a w (f k)) : AuxNs5721 a w (∑ k ∈ s, f k) := by
  intro i j
  rw [Matrix.sum_apply]
  exact sum_mem_of_finset_lem_49 _ _ fun k hk => h k hk i j

private lemma aeval_of_matrix_coeff_lem {a : ℕ} {w : ℤ} {E : Matrix (Fin n) (Fin n) (AuxStruct153 F)} (hE : AuxNs5721 a a E)
    (H : (AuxStruct153 F)[X])
    (hH : ∀ k, AuxNs823 (H.coeff k) (w - a * k)) : AuxNs5721 a w (aeval E H) := by
  rw [aeval_eq_sum_range]
  refine sum_mem_of_matrix_finset_lem_3 _ _ fun k _ => ?_
  have := AuxNs5721.smul (hH k) (hE.pow k)
  convert this using 1
  ring

private lemma det_of_matrix_lem_16 {a : ℕ} {w : ℤ} {E : Matrix (Fin n) (Fin n) (AuxStruct153 F)} (hE : AuxNs5721 a w E) :
    AuxNs823 E.det (n * w) := by
  rw [Matrix.det_apply]
  refine sum_mem_of_finset_lem_49 _ _ fun σ _ => ?_
  have aux_sym_8200 : AuxNs823 (∏ i, E (σ i) i) (n * w) := by
    have := sum_prod_mem_of_finset_lem_28 Finset.univ (fun i => E (σ i) i)
      (fun i => w + a * ((i : Fin n) : ℕ) - a * ((σ i : Fin n) : ℕ)) fun i _ => hE (σ i) i
    convert this using 1
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib,
      Equiv.sum_comp σ (fun i : Fin n => (a : ℤ) * ((i : Fin n) : ℕ))]
    simp
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> rw [h]
  · rwa [one_smul]
  · rw [Units.neg_smul, one_smul]; exact aux_sym_8200.aux_sym_191

private def polyMatrixCoeffDef_10 {R : Type*} [CommRing R] (G : R[X]) :
    Matrix (Fin G.natDegree) (Fin G.natDegree) R :=
  Matrix.of fun i j => (X ^ ((j : ℕ) + 1) %ₘ G).coeff i

private lemma of_poly_lem_61 {R : Type*} [CommRing R] {G : R[X]} (hG : G.Monic) :
    Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hG).basis (AdjoinRoot.root G) =
        polyMatrixCoeffDef_10 G := by
  ext i j
  rw [Algebra.leftMulMatrix_eq_repr_mul, PowerBasis.coe_basis, AdjoinRoot.powerBasis'_gen,
      ← pow_succ',
    ← AdjoinRoot.mk_X, ← map_pow]
  exact (AdjoinRoot.powerBasisAux'_repr_apply_to_fun hG _ i).trans
      (by rw [AdjoinRoot.modByMonicHom_mk]; rfl)

private lemma det_norm_eq_of_poly_lem {R : Type*} [CommRing R] {G : R[X]} (hG : G.Monic) (H : R[X]) :
    Algebra.norm R (AdjoinRoot.mk G H) = (aeval (polyMatrixCoeffDef_10 G) H).det := by
  rw [Algebra.norm_eq_matrix_det (AdjoinRoot.powerBasis' hG).basis, ← AdjoinRoot.aeval_eq,
      ← aeval_algHom_apply,
    of_poly_lem_61 hG]
  rfl

end h_step_22916

section Resultant
variable {F : Type} [Field F]

private lemma poly_eq_lem_46 {R : Type*} [CommRing R] [Nontrivial R] {G : R[X]}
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

private lemma of_poly_coeff_lem_34 {G : (AuxStruct153 F)[X]} {a : ℕ} (hG : G.Monic)
    (hom : ∀ k ≤ G.natDegree, (G.coeff k).IsHomogeneous (a * (G.natDegree - k))) :
        AuxNs5721 a a (polyMatrixCoeffDef_10 G) := by
  intro i j
  simp only [polyMatrixCoeffDef_10, Matrix.of_apply]
  have hi := i.isLt
  have hj := j.isLt
  rcases Nat.lt_or_ge ((j : ℕ) + 1) G.natDegree with h | h
  · rw [(modByMonic_eq_self_iff hG).2
        (by rw [degree_X_pow, degree_eq_natDegree hG.ne_zero]; exact_mod_cast h),
      coeff_X_pow]
    split_ifs with hij
    · have e : (((i : ℕ) : ℤ)) = ((j : ℕ) : ℤ) + 1 := by exact_mod_cast hij
      exact aux_lem_19683.mono (le_of_eq (by rw [e]; ring))
    · exact aux_lem_9331 _
  · have h_step_29609 : (j : ℕ) + 1 = G.natDegree := by omega
    rw [h_step_29609, poly_eq_lem_46 hG, coeff_sub,             coeff_X_pow, ite_eq_right (Nat.ne_of_lt hi),
        zero_sub]
    refine (aux_lem_29439 (hom i hi.le)).aux_sym_191.mono     (le_of_eq ?_)
    have e1 : (((G.natDegree - (i : ℕ) : ℕ)) : ℤ)   = (G.natDegree : ℤ) - (i : ℕ) := by omega
    have e2 : (G.natDegree : ℤ) = ((j : ℕ) : ℤ)     + 1 := by exact_mod_cast h_step_29609.symm
    rw [Nat.cast_mul, e1, e2]
    ring

private lemma mvpoly_poly_le_of_coeff_lem {G : (AuxStruct153 F)[X]} {a : ℕ} (hG : G.Monic)
    (hom : ∀ k ≤ G.natDegree, (G.coeff k).IsHomogeneous (a * (G.natDegree - k))) :
    (aux_sym_81 G (derivative G)).totalDegree ≤ G.natDegree * (a * (G.natDegree - 1)) := by
  have hD : ∀ k : ℕ, AuxNs823 ((derivative G).coeff k)
      (((a * (G.natDegree - 1) : ℕ) : ℤ) - a * k) := by
    intro k
    rw [coeff_derivative]
    rcases Nat.lt_or_ge k G.natDegree with hk | hk
    · have hc : ((k : AuxStruct153 F) + 1) = MvPolynomial.C ((k : F) + 1) := by simp
      rw [hc]
      refine ((aux_lem_29439 (hom (k + 1) hk)).mul (mvpoly_lem_285 _)).mono              (le_of_eq ?_)
      have e1 : (((G.natDegree - (k + 1) : ℕ)) : ℤ) = (G.natDegree : ℤ)     - k - 1 := by omega
      have e2 : (((G.natDegree - 1 : ℕ)) : ℤ) = (G.natDegree : ℤ) - 1 :=    by omega
      rw [Nat.cast_mul, Nat.cast_mul, e1, e2]
      ring
    · rw [coeff_eq_zero_of_natDegree_lt (by omega : G.natDegree < k + 1), zero_mul]
      exact aux_lem_9331 _
  have := det_of_matrix_lem_16 (aeval_of_matrix_coeff_lem (of_poly_coeff_lem_34 hG hom) _ hD)
  rw [aux_sym_81, det_norm_eq_of_poly_lem hG]
  exact mvpoly_le_lem_16 (by rw [Nat.cast_mul]; exact this)

private lemma norm_of_poly_ring_hom_lem {R S : Type*} [CommRing R] [CommRing S] [Nontrivial S] (φ : R →+* S)
    {G : R[X]}
    (hG : G.Monic) (H : R[X]) :
    φ (Algebra.norm R (AdjoinRoot.mk G H)) = Algebra.norm S
        (AdjoinRoot.mk (G.map φ) (H.map φ)) := by
  rw [det_norm_eq_of_poly_lem hG, det_norm_eq_of_poly_lem (hG.map φ), RingHom.map_det]
  have aux_sym_8921 : (G.map φ).natDegree = G.natDegree := hG.natDegree_map φ
  let e : Fin (G.map φ).natDegree ≃ Fin G.natDegree := finCongr aux_sym_8921
  have aux_sym_7610 : φ.mapMatrix (polyMatrixCoeffDef_10 G) = Matrix.reindex e e (polyMatrixCoeffDef_10 (G.map φ)) := by
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.reindex_apply,
        Matrix.submatrix_apply, polyMatrixCoeffDef_10,
      Matrix.of_apply]
    rw [← coeff_map, map_modByMonic φ hG, Polynomial.map_pow, map_X]
    rfl
  have aux_sym_5060 : ∀ M : Matrix (Fin G.natDegree) (Fin G.natDegree) R,
      φ.mapMatrix (aeval M H) = aeval (φ.mapMatrix M) (H.map φ) := by
    intro M
    rw [aeval_eq_sum_range, aeval_eq_sum_range' (n := H.natDegree + 1)
      (Nat.lt_succ_of_le (natDegree_map_le))]
    simp only [map_sum, coeff_map]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← map_pow]
    ext i j
    simp [Matrix.smul_apply]
  rw [aux_sym_5060, aux_sym_7610, ← Matrix.coe_reindexAlgEquiv S S e, aeval_algHom_apply, Matrix.coe_reindexAlgEquiv,
    Matrix.det_reindex_self]

end Resultant

section AuxStruct209
variable {K : Type} [Field K] {Ω : Type} [Field Ω] [Algebra aux_sym_4014 Ω]

private lemma mvpoly_alg_hom_of_ring_hom_lem (C : AuxStruct209 Ω) (i : K →+* aux_sym_4014) (P : AuxStruct153 K) :
    C.d (MvPolynomial.eval₂Hom ((algebraMap aux_sym_4014 Ω).comp i) ![1, C.t] P) =
      MvPolynomial.eval₂Hom ((algebraMap aux_sym_4014 Ω).comp i) ![1, C.t] (MvPolynomial.pderiv 1 P) := by
  set ψ := MvPolynomial.eval₂Hom ((algebraMap aux_sym_4014 Ω).comp i) ![1, C.t]
  induction P using MvPolynomial.induction_on with
  | C a => simp [ψ]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p n hp =>
    have hX : C.d (ψ (MvPolynomial.X n)) = ψ (MvPolynomial.pderiv 1 (MvPolynomial.X n)) := by
      fin_cases n <;> simp [ψ, MvPolynomial.pderiv_X, C.fld_1546]
    rw [map_mul, Derivation.leibniz, hp, Derivation.leibniz, smul_eq_mul, smul_eq_mul, smul_eq_mul,
        smul_eq_mul,
      map_add, map_mul, map_mul, hX]

private lemma alg_hom_eval_of_ring_hom_lem_2 (C : AuxStruct209 Ω) (i : K →+* aux_sym_4014) (s : Ω) (P : (AuxStruct153 K)[X]) :
    C.d (P.eval₂ (MvPolynomial.eval₂Hom ((algebraMap aux_sym_4014 Ω).comp i) ![1, C.t]) s) =
      (aux_sym_3308 1 P).eval₂ (MvPolynomial.eval₂Hom ((algebraMap aux_sym_4014 Ω).comp i) ![1, C.t]) s +
        (derivative P).eval₂ (MvPolynomial.eval₂Hom ((algebraMap aux_sym_4014 Ω).comp i) ![1, C.t])
            s * C.d s := by
  set ψ := MvPolynomial.eval₂Hom ((algebraMap aux_sym_4014 Ω).comp i) ![1, C.t]
  have e1 : P.eval₂ ψ s = ∑ j ∈ P.support, ψ (P.coeff j) * s ^ j := eval₂_eq_sum
  have e2 : (aux_sym_3308 1 P).eval₂ ψ s = ∑ j ∈ P.support,
      ψ (MvPolynomial.pderiv 1 (P.coeff j)) * s ^ j := by
    simp only [aux_sym_3308, eval₂_finsetSum, eval₂_monomial]
  have aux_sym_7858 : (derivative P).eval₂ ψ s = ∑ j ∈ P.support, ψ (P.coeff j) * j * s ^ (j - 1) := by
    rw [derivative_apply, Polynomial.sum_def, eval₂_finsetSum]
    simp only [eval₂_mul, eval₂_C, eval₂_X_pow, map_mul, map_natCast, eval₂_natCast]
  rw [e1, e2, aux_sym_7858, map_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Derivation.leibniz, Derivation.leibniz_pow, mvpoly_alg_hom_of_ring_hom_lem]
  simp only [smul_eq_mul, nsmul_eq_mul]
  ring

private lemma mvpoly_poly_le_of_ring_hom_lem_2 (i : K →+* aux_sym_4014) (P : AuxStruct153 K) :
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

end AuxStruct209

theorem aux_decl_884 : AuxNs3519 := by
  intro K _ _ i Ω _ _ C s a l G ha h2 hF aux_sym_1270 hs hR
  have : FiniteDimensional aux_sym_4014⟮C.t⟯ Ω := C.finite
  let h_step_20216 : AuxStruct153 K →+* aux_sym_4014⟮C.t⟯ :=
    MvPolynomial.eval₂Hom ((algebraMap aux_sym_4014 aux_sym_4014⟮C.t⟯).comp i) ![1, AdjoinSimple.gen aux_sym_4014 C.t]
  set ψ : AuxStruct153 K →+* Ω := MvPolynomial.eval₂Hom ((algebraMap aux_sym_4014 Ω).comp i) ![1, C.t] with h_step_40154
  have hψ : (algebraMap aux_sym_4014⟮C.t⟯ Ω).comp h_step_20216 = ψ := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) (fun n => ?_)
    · simp [h_step_20216, ψ]
    · fin_cases n <;> simp [h_step_20216, ψ]
  have aux_sym_398 : ∀ P : (AuxStruct153 K)[X], aeval s (P.map h_step_20216) = P.eval₂ ψ s := fun P => by
    rw [aeval_def, eval₂_map, hψ]
  have htop : aux_sym_4014⟮C.t⟯⟮s⟯ = ⊤ :=
    restrictScalars_eq_top_iff.1 (by rw [adjoin_adjoin_left, Set.singleton_union]; exact aux_sym_1270)
  have hsi : IsIntegral aux_sym_4014⟮C.t⟯ s := .of_finite _ s
  have aux_sym_2099 : G.map h_step_20216 = minpoly aux_sym_4014⟮C.t⟯ s := by
    refine eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hsi) (hF.monic.map h_step_20216)
      (minpoly.dvd _ s (by rw [aux_sym_398]; exact hs)) ?_
    have := IntermediateField.adjoin.finrank hsi
    rw [htop, IntermediateField.finrank_top'] at this
    rw [hF.monic.natDegree_map, hF.deg, ← this]
    rfl
  have hnorm : ∀ p : aux_sym_4014⟮C.t⟯[X], Algebra.norm aux_sym_4014⟮C.t⟯ (AdjoinRoot.mk (minpoly aux_sym_4014⟮C.t⟯ s) p) =
      Algebra.norm aux_sym_4014⟮C.t⟯ (aeval s p) := by
    intro p
    let e : AdjoinRoot (minpoly aux_sym_4014⟮C.t⟯ s) ≃ₐ[aux_sym_4014⟮C.t⟯] Ω :=
      (adjoinRootEquivAdjoin _ hsi).trans ((equivOfEq htop).trans topEquiv)
    have he : e (AdjoinRoot.mk _ p) = aeval s p := by
      rw [← AdjoinRoot.aeval_eq, ← aeval_algHom_apply]
      congr 1
      simp [e, adjoinRootEquivAdjoin_apply_root]
    rw [← he, Algebra.norm_eq_of_algEquiv]
  have hres : ∀ H : (AuxStruct153 K)[X], h_step_20216 (aux_sym_81 G H) = Algebra.norm aux_sym_4014⟮C.t⟯ (H.eval₂ ψ s) := by
    intro H
    rw [aux_sym_81, norm_of_poly_ring_hom_lem h_step_20216 hF.monic, aux_sym_2099, hnorm, aux_sym_398]
  have hd := alg_hom_eval_of_ring_hom_lem_2 C i s G
  rw [← h_step_40154, hs, map_zero] at hd
  have hf : (aux_sym_9992 G 0 (-1) (MvPolynomial.C (l : K) * MvPolynomial.X 0 ^ (a - 1))).eval₂ ψ s =
      (derivative G).eval₂ ψ s * ((l : Ω) + C.d s) := by
    simp only [aux_sym_9992, eval₂_add, eval₂_mul, eval₂_C, map_mul, map_pow, map_zero, map_neg, map_one,
        zero_mul,
      zero_add]
    have h1 : ψ (MvPolynomial.X 0) = 1 := by simp [h_step_40154]
    have hl : ψ (MvPolynomial.C (l : K)) = l := by simp [h_step_40154]
    rw [eval₂_neg, eval₂_one, eval₂_pow, eval₂_C, h1, one_pow, hl]
    linear_combination hd
  have hG' : (derivative G).eval₂ ψ s ≠ 0 := by
    rw [← aux_sym_398, ← derivative_map, aux_sym_2099]
    exact (Algebra.IsSeparable.isSeparable _ s).aeval_derivative_ne_zero (minpoly.aeval _ s)
  set ν := Algebra.norm aux_sym_4014⟮C.t⟯ ((l : Ω) + C.d s) with hν
  have hΔ : h_step_20216 (aux_sym_81 G (derivative G)) ≠ 0 := by
    rw [hres]
    exact Algebra.norm_ne_zero_iff.2 hG'
  have hΦ : h_step_20216 (aux_sym_81 G (aux_sym_9992 G 0 (-1) (MvPolynomial.C (l : K) * MvPolynomial.X 0 ^ (a - 1)))) =
      h_step_20216 (aux_sym_81 G (derivative G)) * ν := by
    rw [hres, hres, hf, map_mul]
  let ρ : AuxStruct153 K →+* aux_sym_4014[X] := MvPolynomial.eval₂Hom (Polynomial.C.comp i) ![1, X]
  have hρ : ∀ P, ((h_step_20216 P : aux_sym_4014⟮C.t⟯) : Ω) = aeval C.t (ρ P) := by
    have : (algebraMap aux_sym_4014⟮C.t⟯ Ω).comp h_step_20216 = (aeval C.t).toRingHom.comp ρ := by
      rw [hψ]
      refine MvPolynomial.ringHom_ext (fun r => ?_) (fun n => ?_)
      · simp [ψ, ρ]
      · fin_cases n <;> simp [ψ, ρ]
    exact fun P => congrArg (fun f => f P) this
  refine ⟨ha, h2, hF, ?_, ?_, ?_⟩
  · simpa using (MvPolynomial.isHomogeneous_C (Fin 2) (l : K)).mul
        (MvPolynomial.isHomogeneous_X_pow 0 (a - 1))
  · let _ : Algebra K aux_sym_4014 := i.toAlgebra
    let j : AlgebraicClosure K →ₐ[K] aux_sym_4014 := IsAlgClosed.lift
    let h_step_55086 : AuxStruct153 (AlgebraicClosure K) →+* aux_sym_4014⟮C.t⟯ :=
      MvPolynomial.eval₂Hom ((algebraMap aux_sym_4014 aux_sym_4014⟮C.t⟯).comp j.toRingHom) ![1, AdjoinSimple.gen aux_sym_4014 C.t]
    have hcomp : h_step_55086.comp (MvPolynomial.map (algebraMap K (AlgebraicClosure K))) = h_step_20216 := by
      refine MvPolynomial.ringHom_ext (fun r => ?_) (fun n => ?_)
      · simp only [h_step_55086, h_step_20216, RingHom.comp_apply, MvPolynomial.map_C, MvPolynomial.eval₂Hom_C,
          AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, AlgHom.commutes]
        rfl
      · simp [h_step_55086, h_step_20216]
    have h_step_4260 : (G.map (MvPolynomial.map (algebraMap K (AlgebraicClosure K)))).Monic :=
        hF.monic.map _
    have hirr : Irreducible (G.map h_step_20216) := aux_sym_2099 ▸ minpoly.irreducible hsi
    have key : ∀ P : (AuxStruct153 (AlgebraicClosure K))[X], IsUnit P.leadingCoeff → IsUnit (P.map h_step_55086) →
        IsUnit P := by
      intro P hu h_step_53620
      have h0 : h_step_55086 P.leadingCoeff ≠ 0 := (hu.map h_step_55086).ne_zero
      have hP := natDegree_eq_zero_of_isUnit h_step_53620
      rw [natDegree_map_of_leadingCoeff_ne_zero _ h0] at hP
      have hc : P.coeff 0 = P.leadingCoeff := by rw [leadingCoeff, hP]
      rw [eq_C_of_natDegree_eq_zero hP, hc]
      exact isUnit_C.2 hu
    refine irreducible_iff.2 ⟨fun hu => ?_, fun P Q hPQ => ?_⟩
    · have := natDegree_eq_zero_of_isUnit hu
      rw [hF.monic.natDegree_map, hF.deg] at this
      omega
    · have hlc : P.leadingCoeff * Q.leadingCoeff = 1 := by
        rw [← leadingCoeff_mul, ← hPQ, h_step_4260.leadingCoeff]
      have aux_sym_5060 : G.map h_step_20216 = P.map h_step_55086 * Q.map h_step_55086 := by
        rw [← Polynomial.map_mul, ← hPQ, Polynomial.map_map, hcomp]
      rcases hirr.isUnit_or_isUnit aux_sym_5060 with h | h
      · exact Or.inl (key P (isUnit_iff_exists_inv.2 ⟨_, hlc⟩) h)
      · exact Or.inr (key Q (isUnit_iff_exists_inv.2 ⟨_, (mul_comm _ _).trans hlc⟩) h)
  · intro h h_step_37298 h_step_48666
    obtain ⟨k, hk⟩ := h_step_37298
    obtain ⟨m, hm⟩ := h_step_48666
    have h_step_49070 := hΔ
    rw [hk, map_mul] at h_step_49070
    have aux_sym_8602 : h_step_20216 h ≠ 0 := left_ne_zero_of_mul h_step_49070
    have aux_sym_6142 : h_step_20216 k ≠ 0 := right_ne_zero_of_mul h_step_49070
    have aux_sym_1068 : h_step_20216 m = h_step_20216 k * ν := by
      have := hΦ
      rw [hk, hm, map_mul, map_mul, mul_assoc] at this
      exact mul_left_cancel₀ aux_sym_8602 this
    have hB : ρ k ≠ 0 := by
      intro h0
      apply aux_sym_6142
      have := hρ k
      rw [h0, map_zero] at this
      exact_mod_cast this
    have h_step_16116 := hR (ρ m) (ρ k) hB (by rw [← hρ, ← hρ, aux_sym_1068]; push_cast; ring)
    have aux_sym_8921 : (ρ k).natDegree ≤ k.totalDegree := mvpoly_poly_le_of_ring_hom_lem_2 i k
    have hom : ∀ j ≤ G.natDegree, (G.coeff j).IsHomogeneous (a * (G.natDegree - j)) := by
      intro j hj
      rw [hF.deg] at hj ⊢
      exact hF.hom j hj
    have h_step_25190 := mvpoly_poly_le_of_coeff_lem hF.monic hom
    rw [hk, MvPolynomial.totalDegree_mul_of_isDomain (fun h0 => aux_sym_8602 (by rw [h0, map_zero]))
      (fun h0 => aux_sym_6142 (by rw [h0, map_zero])), hF.deg] at h_step_25190
    have e : C.aux_sym_327 * (a * (C.aux_sym_327 - 1)) = a * C.aux_sym_327 * (C.aux_sym_327 - 1) := by ring
    omega

end aux_sym_4781.AuxNs4211
