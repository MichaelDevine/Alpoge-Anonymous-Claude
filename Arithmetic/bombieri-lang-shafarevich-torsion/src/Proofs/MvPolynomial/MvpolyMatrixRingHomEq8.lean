module
public import Proofs.MvPolynomial.MvpolyRingHomAlgHom10

@[expose] public section

namespace aux_sym_5167.aux_sym_6953.AuxNs60

open MvPolynomial

variable {k : Type} [Field k]

private theorem mvpoly_eq_of_ring_hom_lem_15 {σ R S : Type} [CommRing R] [CommRing S]
    {φ : R →+* S} (hφ : Function.Injective φ) (Q : MvPolynomial σ R) :
    (map φ Q).totalDegree = Q.totalDegree := by
  simp only [totalDegree, support_map_of_injective Q hφ]

private theorem mvpoly_le_lem_115 {σ R : Type} [CommRing R] [Nontrivial R] [Fintype σ]
    (a : R) (b : σ → R) : (C a + ∑ s, X s * C (b s) : MvPolynomial σ R).totalDegree ≤ 1 := by
  refine (totalDegree_add _ _).trans (max_le (by simp) (totalDegree_finsetSum_le fun s _ => ?_))
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, add_zero]
  exact (totalDegree_X s).le

private theorem coeff_eval_eq_of_mvpoly_lem_3 {σ R : Type} [Finite σ] [CommRing R] [Algebra k R]
    (φ : R →+* R) (s : k) (Q : MvPolynomial σ R) (I : σ →₀ ℕ) :
    (eval₂ (C.comp φ) (fun i => s • X i) Q).coeff I = s ^ I.degree • φ (Q.coeff I) := by
  classical
  have := Fintype.ofFinite σ
  induction Q using MvPolynomial.induction_on' with
  | monomial J a =>
    have hX (i : σ) (e : ℕ) :
        (s • X i : MvPolynomial σ R) ^ e = C (algebraMap k R s) ^ e * X i ^ e := by
      rw [← algebraMap_smul R s (X i : MvPolynomial σ R), smul_eq_C_mul, mul_pow]
    have aux_sym_5952 : (J.prod fun i e => (s • X i : MvPolynomial σ R) ^ e) =
        monomial J (algebraMap k R (s ^ J.degree)) := by
      simp only [hX, Finsupp.prod_mul, monomial_eq, map_pow]
      congr 1
      rw [Finsupp.prod_pow, Finset.prod_pow_eq_pow_sum, Finsupp.degree_eq_sum]
    rw [eval₂_monomial, aux_sym_5952, RingHom.comp_apply, C_mul_monomial, coeff_monomial, coeff_monomial]
    split_ifs with h
    · rw [h, Algebra.smul_def, mul_comm]
    · rw [map_zero, smul_zero]
  | add Q Q' hQ hQ' =>
    simp only [eval₂_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hQ, hQ', map_add,
      smul_add]

private theorem aux_lem_31255 [Infinite k] : (Set.univ : Set kˣ).Infinite := by
  refine Set.Infinite.of_image Units.val ?_
  have : Units.val '' (Set.univ : Set kˣ) = {0}ᶜ := by
    ext x
    simp only [Set.image_univ, Set.mem_range, Set.mem_compl_singleton_iff]
    exact ⟨fun ⟨u, hu⟩ => hu ▸ u.ne_zero, fun hx => ⟨Units.mk0 x hx, rfl⟩⟩
  rw [this, Set.compl_eq_univ_sdiff]
  exact Set.infinite_univ.sdiff (Set.finite_singleton 0)

private theorem AuxStruct20.aux_eq_lem_3374 {𝒮 : AuxNs1802 k} (𝒜 : AuxStruct20 𝒮) (a : 𝒮.Red) :
    (𝒜.aux_sym_930 1).alg_hom_fld_27 a = a := by
  classical
  conv_rhs => rw [← DirectSum.sum_support_decompose 𝒮.grade a]
  conv_lhs => rw [← DirectSum.sum_support_decompose 𝒮.grade a, map_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [(𝒜.aux_sym_930 1).fld_1172 d _ (SetLike.coe_mem _), Units.val_one, one_pow, one_smul]

private theorem mvpoly_le_lem_103 (aux_sym_6395 : mvpolyMatrixDetDef_17) {p : ℕ} {𝒮 : AuxNs1802 k}
    {𝒜 : AuxStruct20 𝒮} {P : 𝒮.AuxNs214 → 𝒮.Frame → MvPolynomial 𝒮.Coord 𝒮.Red}
    (hP : 𝒜.auxDef_1948 p P) (l : 𝒮.AuxNs214) (f : 𝒮.Frame) : (P l f).totalDegree ≤ 𝒮.dim := by
  obtain ⟨-, h_step_16134, ϖ, -, -, aux_sym_8159⟩ := hP.1
  rw [← mvpoly_eq_of_ring_hom_lem_15 (φ := (𝒜.gen.coord : 𝒮.Red →+* 𝒜.Gen)) 𝒜.aux_sym_10295,
    show map _ (P l f) = _ from aux_sym_8159 l f, aux_sym_2482.aux_sym_5061.polynomial, aux_sym_2482.aux_sym_5061.auxDef_11137]
  refine aux_sym_6395 _ _ _ _ _ (fun i a => ?_) fun i b => ?_
  · simp only [Matrix.of_apply, Sum.elim_inl, Pi.add_apply, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, aux_sym_2482.aux_sym_5061.aux_sym_77]
    exact mvpoly_le_lem_115 _ _
  · simp [aux_sym_2482.aux_sym_5061.aux_sym_77]

private theorem coeff_eq_zero_of_mvpoly_prime_lem (h_step_14839 : submoduleAlgHomDef_9) (aux_sym_3318 : mvpolyRingHomPrimeDef_6)
    {p : ℕ} [Fact p.Prime] [CharP k p] [Infinite k] {𝒮 : AuxNs1802 k} {𝒜 : AuxStruct20 𝒮}
    {P : 𝒮.AuxNs214 → 𝒮.Frame → MvPolynomial 𝒮.Coord 𝒮.Red} (hP : 𝒜.auxDef_1948 p P)
    (l : 𝒮.AuxNs214) (f : 𝒮.Frame) (I : 𝒮.Coord →₀ ℕ) : (P l f).coeff I = 0 ∨
      ∃ d : ℕ, (d : ℤ) + p * (I.degree : ℕ) = 𝒮.aux_sym_257 p ∧ (P l f).coeff I ∈ 𝒮.grade d := by
  refine (h_step_14839 k 𝒮.Red 𝒮.grade Set.univ ((P l f).coeff I) (𝒮.aux_sym_257 p - p * I.degree)
    aux_lem_31255 fun t _ => ⟨(𝒜.aux_sym_930 t).alg_hom_fld_27, (𝒜.aux_sym_930 t).fld_1172, ?_⟩).imp_right
    fun ⟨d, hd, hmem⟩ => ⟨d, by omega, hmem⟩
  have h := congrArg (fun Q => Q.coeff I) (aux_sym_3318 p k 𝒮 𝒜 P hP t 0 l f)
  simp only [zero_smul, map_zero, add_zero, coeff_smul, coeff_eval_eq_of_mvpoly_lem_3] at h
  have ht : (t : k) ^ (p * I.degree) ≠ 0 := pow_ne_zero _ t.ne_zero
  rw [← Nat.cast_mul, zpow_sub₀ t.ne_zero, zpow_natCast, div_eq_inv_mul, mul_smul, ← h,
    smul_smul, ← pow_mul, inv_mul_cancel₀ ht, one_smul]
  rfl

private theorem aux_decl_183 (h_step_11660 : auxDef_13974) (aux_sym_3318 : mvpolyRingHomPrimeDef_6) {p : ℕ}
    [Fact p.Prime] [CharP k p] [Infinite k] {𝒮 : AuxNs1802 k} {𝒜 : AuxStruct20 𝒮}
    {P : 𝒮.AuxNs214 → 𝒮.Frame → MvPolynomial 𝒮.Coord 𝒮.Red} (hP : 𝒜.auxDef_1948 p P)
    (l : 𝒮.AuxNs214) (f : 𝒮.Frame) (A : Type) [CommRing A] (x : 𝒮.Red →+* A) (t : 𝒮.Coord → A)
    (z : A) : eval₂ x (fun i => t i + z * x (𝒮.red (𝒮.frame f i)) ^ p) (P l f) =
      eval₂ x t (P l f) := by
  have hC : (C.comp ((𝒜.aux_sym_930 1).alg_hom_fld_27 : 𝒮.Red →+* 𝒮.Red) :
      𝒮.Red →+* MvPolynomial 𝒮.Coord 𝒮.Red) = C :=
    RingHom.ext fun a => by simp [𝒜.aux_eq_lem_3374 a]
  have hinv (w : k) : aeval (fun i => X i + C (w • 𝒮.red (𝒮.frame f i) ^ p)) (P l f) = P l f := by
    have h := aux_sym_3318 p k 𝒮 𝒜 P hP 1 w l f
    simp only [hC, Units.val_one, one_pow, one_smul, one_zpow] at h
    rwa [aeval_def, algebraMap_eq]
  simpa only [map_pow] using h_step_11660 k 𝒮.Red 𝒮.Coord (P l f) _ hinv A x t z

theorem aux_lem_29240 : auxDef_2056 := by
  intro aux_sym_6395 h_step_14839 h_step_11660 aux_sym_3318 p _ k _ _ _ 𝒮 𝒜 P hP l f
  exact ⟨mvpoly_le_lem_103 aux_sym_6395 hP l f, coeff_eq_zero_of_mvpoly_prime_lem h_step_14839 aux_sym_3318 hP l f,
    aux_decl_183 h_step_11660 aux_sym_3318 hP l f⟩

end aux_sym_5167.aux_sym_6953.AuxNs60
