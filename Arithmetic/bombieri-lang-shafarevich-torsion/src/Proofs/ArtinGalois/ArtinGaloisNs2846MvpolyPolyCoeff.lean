import Proofs.MatrixLinear.MatrixLinearNs2160ArtinGaloisNs1316
set_option autoImplicit false

namespace MatrixLinearNs2160.ArtinGaloisNs2846
open MvPolynomial IntermediateField Filter ArtinGaloisNs3042 PolynomialRingsNs ENNReal
noncomputable section

theorem mvpoly_poly_coeff_eq_lem_182 {ι R : Type} [CommSemiring R] (S : Finset (ι →₀ ℕ)) (c : (ι →₀ ℕ) → R) (h : ∀ α ∉ S, c α = 0) :
    ∃ P : MvPolynomial ι R, ∀ α, P.coeff α = c α := by
  classical
  refine ⟨∑ α ∈ S, monomial α (c α), fun α => ?_⟩
  simp only [coeff_sum, coeff_monomial, Finset.sum_ite_eq']
  split_ifs with e
  exacts [rfl, (h α e).symm]

section
variable {k Q L : Type} [Field k] [Field Q] [Field L] [Algebra Q L] {M δ : ℕ} {I : Ideal (ArtinGaloisNs1316 M Q)} {F : Fin (M + 1) → ArtinGaloisNs1316 M Q}
theorem ideal_eq_zero_lem_14 (hI : Hom I) {x : Fin (M + 1) → L} (h : I ≤ polyIdealPrimeDef Q x) (c : L) : I ≤ polyIdealPrimeDef Q (c • x) := fun P hP => by
  rw [← sum_homogeneousComponent P]
  refine Ideal.sum_mem _ fun m _ => ?_
  show aeval (c • x) _ = 0
  rw [PolynomialRingsNs.matrix_linear_eq_lem_5798 (homogeneousComponent_isHomogeneous m P), show aeval x _ = 0 from h (hI P hP m), mul_zero]
theorem artin_galois_le_lem_2412 (hF : ∀ P ∈ I, bind₁ F P ∈ I) {x : Fin (M + 1) → L} (h : I ≤ polyIdealPrimeDef Q x) : I ≤ polyIdealPrimeDef Q (matrix_linear_exists_lem_20 F x) := fun P hP =>
  (aeval_bind₁ x F P).symm.trans (h (hF P hP))
theorem artin_galois_eq_lem_66 (hF : ∀ j, (F j).IsHomogeneous δ) (c : L) (x : Fin (M + 1) → L) : matrix_linear_exists_lem_20 F (c • x) = c ^ δ • matrix_linear_exists_lem_20 F x :=
  funext fun j => PolynomialRingsNs.matrix_linear_eq_lem_5798 (hF j) c x
theorem artin_galois_eq_lem_8700 (hF : ∀ j, (F j).IsHomogeneous δ) (c : L) (x : Fin (M + 1) → L) (n : ℕ) :
    (matrix_linear_exists_lem_20 F)^[n] (c • x) = c ^ δ ^ n • (matrix_linear_exists_lem_20 F)^[n] x := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, artin_galois_eq_lem_66 hF, ← pow_mul, ← pow_succ]
theorem sum_exists_lem_334 [IsAlgClosed Q] (hI : Hom I) (hF : ∀ j, (F j).IsHomogeneous δ)
    (nd : ∀ x : Fin (M + 1) → Q, I ≤ polyIdealPrimeDef Q x → matrix_linear_exists_lem_20 F x = 0 → x = 0) : ∃ (t : ℕ) (G : Fin (M + 1) → Fin (M + 1) → ArtinGaloisNs1316 M Q),
      ∀ i, X i ^ (t + δ) - ∑ j, G i j * F j ∈ I ∧ ∀ j, (G i j).IsHomogeneous t := by
  have h1 : ∀ i, X i ∈ (I ⊔ Ideal.span (Set.range F)).radical := fun i => by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := Q)]
    intro y hy
    rw [aeval_X, nd y (fun P hP => hy P (Ideal.mem_sup_left hP))
      (funext fun j => hy _ (Ideal.mem_sup_right (Ideal.subset_span ⟨j, rfl⟩)))]
    rfl
  choose n hn using h1
  have h2 : ∀ i, ∃ g : Fin (M + 1) → ArtinGaloisNs1316 M Q, X i ^ (Finset.univ.sup n + δ) - ∑ j, g j * F j ∈ I := fun i => by
    obtain ⟨p, hp, q, hq, e⟩ := Submodule.mem_sup.1 (Ideal.pow_mem_of_pow_mem _ (hn i)
      ((Finset.le_sup (Finset.mem_univ i)).trans (Nat.le_add_right _ δ)))
    obtain ⟨g, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.1 hq
    exact ⟨g, by rwa [← e, add_sub_cancel_right]⟩
  choose g hg using h2
  refine ⟨_, fun i j => homogeneousComponent (Finset.univ.sup n) (g i j), fun i =>
    ⟨?_, fun j => homogeneousComponent_isHomogeneous _ _⟩⟩
  have e : ∀ j, homogeneousComponent (Finset.univ.sup n + δ) (g i j * F j) =
      homogeneousComponent (Finset.univ.sup n) (g i j) * F j := fun j => by
    rw [← poly_coeff_ne_zero_of_mvpoly_lem_2, ← poly_coeff_ne_zero_of_mvpoly_lem_2, map_mul, mvpoly_poly_coeff_eq_lem_96 (hF j), ← mul_assoc, Polynomial.coeff_mul_X_pow,
      Polynomial.coeff_mul_C]
  have := hI _ (hg i) (Finset.univ.sup n + δ)
  rw [map_sub, map_sum, homogeneousComponent_of_mem (isHomogeneous_X_pow i _), if_pos rfl] at this
  simpa only [e] using this
theorem coeff_eq_zero_lem_284 [Algebra k Q] (E : IntermediateField k Q) : ∃ ρ : ArtinGaloisNs1316 M Q →+ ArtinGaloisNs1316 M Q,
    (∀ P α, (ρ P).coeff α ∈ E ∧ (P.coeff α = 0 → (ρ P).coeff α = 0)) ∧
    ∀ P, (∀ α, P.coeff α ∈ E) → ρ P = P ∧ ∀ R, ρ (R * P) = ρ R * P := by
  classical
  obtain ⟨π, hπ⟩ := (Algebra.linearMap E Q).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 (algebraMap E Q).injective)
  have p1 : ∀ a : Q, ∀ e ∈ E, (π (a * e) : Q) = π a * e := fun a e he => by
    rw [mul_comm a, mul_comm _ e]
    exact congrArg Subtype.val (π.map_smul ⟨e, he⟩ a)
  choose r hr using fun P : ArtinGaloisNs1316 M Q => mvpoly_poly_coeff_eq_lem_182 P.support (fun α => (π (P.coeff α) : Q)) fun α h => by
    rw [notMem_support_iff.1 h, map_zero]; rfl
  refine ⟨AddMonoidHom.mk' r fun P R => MvPolynomial.ext _ _ fun α => by simp [hr],
    fun P α => ⟨(hr P α).symm ▸ (π _).2, fun e => (hr P α).trans (by rw [e, map_zero]; rfl)⟩, fun P h =>
    ⟨MvPolynomial.ext _ _ fun α => (hr P α).trans (congrArg Subtype.val (LinearMap.congr_fun hπ ⟨_, h α⟩)),
      fun R => MvPolynomial.ext _ _ fun α => (hr _ α).trans ?_⟩⟩
  rw [coeff_mul, coeff_mul, map_sum, AddSubmonoidClass.coe_finset_sum]
  exact Finset.sum_congr rfl fun p _ => (p1 _ _ (h _)).trans (congrArg (· * _) (hr R _).symm)
theorem null [IsAlgClosed Q] [Algebra k Q] (hI : Hom I) (hF : ∀ j, (F j).IsHomogeneous δ)
    (nd : ∀ x : Fin (M + 1) → Q, I ≤ polyIdealPrimeDef Q x → matrix_linear_exists_lem_20 F x = 0 → x = 0) {E : IntermediateField k Q} (polynomial_rings_prop_lem_664 : CoreArithmeticNs2824 E I F) :
    ∃ (t : ℕ) (G : Fin (M + 1) → Fin (M + 1) → ArtinGaloisNs1316 M Q), ∀ i,
      X i ^ (t + δ) - ∑ j, G i j * F j ∈ I ∧ ∀ j, (G i j).IsHomogeneous t ∧ ∀ α, (G i j).coeff α ∈ E := by
  classical
  obtain ⟨t, G, h⟩ := sum_exists_lem_334 hI hF nd
  obtain ⟨ρ, r1, r2⟩ := coeff_eq_zero_lem_284 (M := M) E
  have matrix_linear_le_lem_238 : ∀ P ∈ I, ∀ R, ρ (R * P) ∈ I := fun P hP => by
    refine Submodule.span_induction (p := fun P _ => ∀ R, ρ (R * P) ∈ I) ?_ (fun R => by rw [mul_zero, map_zero]; exact I.zero_mem)
      (fun P P' _ _ a b R => by rw [mul_add, map_add]; exact I.add_mem (a R) (b R))
      (fun a P _ b R => by rw [smul_eq_mul, ← mul_assoc]; exact b _) (polynomial_rings_prop_lem_664.2.ge hP)
    rintro _ ⟨p, hp, rfl⟩ R
    rw [(r2 _ fun α => by rw [coeff_map]; exact (p.coeff α).2).2]
    exact I.mul_mem_left _ hp
  refine ⟨t, fun i j => ρ (G i j), fun i => ⟨?_, fun j => ⟨fun α a => (h i).2 j (mt (r1 _ α).2 a), fun α => (r1 _ α).1⟩⟩⟩
  have := matrix_linear_le_lem_238 _ (h i).1 1
  rw [one_mul, map_sub, map_sum, (r2 (X i ^ (t + δ)) fun α => by
    rw [coeff_X_pow]; split_ifs; exacts [one_mem E, zero_mem E]).1] at this
  simpa only [fun j => (r2 _ (polynomial_rings_prop_lem_664.1 j)).2] using this
end

variable {σ : CoreArithmeticNs3364}
theorem artin_galois_eq_lem_1890 (D : CoreArithmeticNs228 σ) (j) : (D.F j).IsHomogeneous D.δ := fun α a => by
  obtain ⟨i, e, e'⟩ := ((D.lim j α).and (σ.abs_iff_lem_24 ((D.F j).coeff α))).exists
  exact D.prop_fld_1646 i j (e ▸ mt e'.1 a)
theorem artin_galois_eq_lem_5204 {a b : σ.Q} (ha : ArtinGaloisNs2632 a) (hb : ArtinGaloisNs2632 b) : ArtinGaloisNs2632 (a * b) :=
  ((σ.combinatorics_graph_eventually_lem_20 a b).and (Eventually.and ha hb)).mono fun _ ⟨e, ⟨p, u⟩, q, v⟩ => ⟨p * q, e.trans (by rw [u, v, Rat.cast_mul])⟩
theorem artin_galois_mem_lem_26 (D : CoreArithmeticNs228 σ) {x} (h : x ∈ D.P) {c : σ.Q} (c0 : c ≠ 0) (r : ArtinGaloisNs2632 c) : c • x ∈ D.P := by
  refine ⟨smul_ne_zero c0 h.1, ideal_eq_zero_lem_14 D.hom h.2.1 c, fun j => artin_galois_eq_lem_5204 r (h.2.2.1 j), ?_⟩
  filter_upwards [h.2.2.2, eventually_all.2 fun j => σ.combinatorics_graph_eventually_lem_20 c (x j), σ.abs_iff_lem_24 c] with i ⟨m, n, a, l, e⟩ e1 e2
  have matrix_linear_eq_lem_9940 : (fun j => σ.rep ((c • x) j) i) = σ.rep c i • fun j => σ.rep (x j) i := funext e1
  refine ⟨m, n, σ.rep c i ^ D.δ ^ n * a / σ.rep c i ^ D.δ ^ m, l, ?_⟩
  rw [matrix_linear_eq_lem_9940, artin_galois_eq_lem_8700 (D.prop_fld_1646 i), artin_galois_eq_lem_8700 (D.prop_fld_1646 i), e, smul_smul, smul_smul, div_mul_cancel₀ _ (pow_ne_zero _ (mt e2.1 c0))]

theorem artin_galois_eq_lem_4852 : MatrixLinearStruct122 := fun _ D => ⟨fun _ h _ => artin_galois_mem_lem_26 D h, artin_galois_eq_lem_1890 D, fun _ => null D.hom (artin_galois_eq_lem_1890 D) D.nd⟩

end
end MatrixLinearNs2160.ArtinGaloisNs2846
