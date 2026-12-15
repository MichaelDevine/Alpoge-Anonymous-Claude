import Proofs.PolynomialRings.PolynomialRingsNs1000SumExistsPred8
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ArtinGaloisNs2890.PolynomialRingsNs1370
open MvPolynomial Filter PolynomialRingsNs Matrix PolynomialRingsNs1000
open ArtinGaloisNs2890.ArtinGaloisNs2840 (ArtinGaloisNs846 ArtinGaloisNs1262 PolynomialRingsNs1702)
noncomputable section
variable {κ : Type} [Field κ]

theorem PolynomialRingsNs1000.card_lt_lem_44 {m : ℕ} {ι : Fin 3 → MatrixLinearNs2040 κ 1} {q : MatrixLinearNs2040 κ 2} (h : CoreArithmeticInjNs2 m ι q) : 0 < m := Nat.pos_of_ne_zero fun e =>
  h.prime.not_unit (mvpoly_poly_tot_deg_iff_lem_10.2 ⟨h.prime.ne_zero, (h.hom.2.totalDegree h.prime.ne_zero).trans e⟩)
theorem PolynomialRingsNs1000.tensor_liouville_le_lem_78 {f : ArtinGaloisNs82 κ 2} {b m ι q} {φ : ℕ → ArtinGaloisNs82 κ 1} (h : ArtinGaloisStruct630 f b m ι q φ) (j : ℕ) : (φ j).d ≤ b * f.d := by
  obtain ⟨c, hc⟩ := h.step j
  have p := (h.pr (j + 1)).2
  obtain ⟨i, hi⟩ : ∃ i, (φ j).pull (ι (j + 1) i) ≠ 0 := by
    by_contra! n
    refine one_ne_zero ((φ j).prop_fld_1726 1 (congrFun (p.nz (fun l => eval 1 ((φ j).F l)) fun i => ?_)))
    rw [← matrix_linear_eq_lem_13820]
    exact (congrArg (eval 1) (n i)).trans (map_zero _)
  have h1 : ((φ j).pull (ι (j + 1) i)).IsHomogeneous ((φ j).d * m (j + 1)) := (p.hom.1 i).aeval _ (φ j).hom
  have h2 : ((φ j).pull (ι (j + 1) i)).IsHomogeneous (m j * f.d) := by
    rw [hc]; exact (((f.hom i).map _).aeval _ (h.pr j).2.hom.1).C_mul _
  exact ((Nat.le_mul_of_pos_right _ (card_lt_lem_44 p)).trans_eq (h1.inj_right h2 hi)).trans (Nat.mul_le_mul_right _ (h.pr j).1)
theorem PolynomialRingsNs1000.tensor_liouville_eq_lem_792 {φ : ℕ → ArtinGaloisNs82 κ 1} {b : ℕ} (h : ∀ n, (φ n).d ≤ b) :
    ∃ φ' : ArtinGaloisNs82 (ArtinGaloisLocNs κ) 1, ∀ i, MatrixLinearNs2860 (fun n => (φ n).F i) (φ'.F i) := by
  obtain ⟨d, -, hd⟩ := artin_galois_eventually_lem_20 (.of_forall h)
  choose F a using fun i => tendsto_eq_lem_416 (.of_forall fun n => ((φ n).hom i).totalDegree_le.trans (h n))
  exact ⟨⟨F, d, let ⟨n, e⟩ := hd.exists; e ▸ (φ n).d_pos, fun i => ((a i).hom d).2 (hd.mono fun n e => e ▸ (φ n).hom i),
    (polynomial_rings_iff_of_mvpoly_poly_lem_110 a).2 (.of_forall fun n => (φ n).prop_fld_1726)⟩, a⟩
def PolynomialRingsNs1000.SurjStruct4 (kt : Subfield κ) : Subfield (ArtinGaloisLocNs κ) :=
  { (π.comp (kt.subtype.compLeft ℕ)).range with
    inv_mem' := by
      rintro _ ⟨s, rfl⟩
      exact ⟨s⁻¹, Germ.coe_inv (fun n => (s n : κ))⟩ }
theorem PolynomialRingsNs1000.tensor_liouville_mem_lem_10 {kt : Subfield κ} {s : ℕ → κ} (h : ∀ᶠ n in IsSumExistsPred8, s n ∈ kt) : π s ∈ SurjStruct4 kt := by
  obtain ⟨r, hr⟩ := (h.mono fun n e => (⟨⟨s n, e⟩, rfl⟩ : ∃ r : kt, (r : κ) = s n)).choice
  exact ⟨r, polynomial_rings_iff_lem_546.2 hr⟩
theorem PolynomialRingsNs1000.tensor_liouville_eq_lem_632 {kt : Subfield κ} (h : ArtinGaloisNs1262 kt) : ArtinGaloisNs1262 (SurjStruct4 kt) := by
  rintro c ⟨p, p0, p1⟩
  obtain ⟨s, rfl⟩ := surj_exists_lem c
  obtain ⟨P, hP⟩ := (Polynomial.mem_lifts _).1 ((Polynomial.lifts_iff_coeff_lifts (f := π.comp (kt.subtype.compLeft ℕ))
    (p.map (algebraMap _ (ArtinGaloisLocNs κ)))).2 fun i => by rw [Polynomial.coeff_map]; exact (p.coeff i).2)
  have a : π (kt.subtype.compLeft ℕ (P.coeff p.natDegree)) ≠ 0 := fun e => Polynomial.leadingCoeff_ne_zero.2 p0 (Subtype.ext (by
    have := congrArg (fun r : Polynomial (ArtinGaloisLocNs κ) => r.coeff p.natDegree) hP
    simp only [Polynomial.coeff_map] at this
    exact this.symm.trans e))
  have b : π (P.eval₂ (kt.subtype.compLeft ℕ) s) = 0 := by
    rw [Polynomial.hom_eval₂, ← Polynomial.eval_map, hP, Polynomial.eval_map_algebraMap, p1]
  refine tensor_liouville_mem_lem_10 (((polynomial_rings_iff_lem_122.1 a).and (polynomial_rings_iff_lem_90.1 b)).mono fun n e => h _ ⟨P.map (ev kt n), fun z => e.1 ?_, ?_⟩)
  · have := congrArg (fun r : Polynomial kt => ((r.coeff p.natDegree : kt) : κ)) z
    simp only [Polynomial.coeff_map] at this
    exact this
  · rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    exact (Polynomial.hom_eval₂ P _ (ev κ n) s).symm.trans e.2
theorem PolynomialRingsNs1000.witt_eq_of_prime_lem_20 (ι : Fin 3 → MatrixLinearNs2040 κ 1) (t : Fin 2 → κ) : IsConvexMeasureExistsPred2 ι t = fun i => eval t (ι i) := by
  funext i
  rw [IsConvexMeasureExistsPred2, aeval_eq_eval]
theorem PolynomialRingsNs1000.tensor_liouville_prop_of_mvpoly_poly_lem_4 [IsAlgClosed κ] [CharZero κ] (artin_galois_prop_of_mvpoly_poly_lem_186 : IsPolynomialRingsNeZeroPred12) {f : ArtinGaloisNs82 κ 2} {m} {ι : Fin 3 → MatrixLinearNs2040 κ 1} {q} {Y : Set (MatrixLinearNs848 → κ)}
    (p : CoreArithmeticInjNs2 m ι q) (core_arithmetic_le_lem_1694 : ∀ z ∈ Y, z ∘ .inl = IsConvexMeasureExistsPred2 ι (z ∘ .inr)) (y2 : ∀ G : MatrixLinearNs2040 κ 1, PolynomialRingsNs232 G → ∃ z ∈ Y, eval (z ∘ .inr) G ≠ 0)
    (fx : FinrankStruct108 f Y) {l : ℕ} {ψ : ArtinGaloisNs82 κ 1} {R : Finset (MvPolynomial MatrixLinearNs848 κ)} {M : Matrix (Fin 2) (Fin 2) κ}
    (hc : MatrixLinearNs510 f l ψ R) (hM : M.det ≠ 0) (h : ∀ t, CoreArithmeticNs1934 R (IsConvexMeasureExistsPred2 ι t) (M *ᵥ t)) {P : MvPolynomial MatrixLinearNs848 κ} (hP : P ∈ R)
    {G : MatrixLinearNs2040 κ 2} (g1 : PolynomialRingsNs232 G) {s : Fin 2 → κ} (g2 : ∀ y, eval y G = eval (Sum.elim y s) P) : q ∣ G := by
  obtain ⟨A, hA, eA⟩ : ∃ A : Fin 2 → MvPolynomial MatrixLinearNs848 κ, (∀ i, PolynomialRingsNs2090 (A i) (0, 1)) ∧
      ∀ (z : MatrixLinearNs848 → κ) i, eval z (A i) = (M *ᵥ (z ∘ .inr)) i := by
    refine ⟨fun i => ∑ k : Fin 2, C (M i k) * X (.inr k), fun i => ?_, fun z i => by simp [mulVec, dotProduct]⟩
    refine IsWeightedHomogeneous.sum _ _ _ fun k _ => IsWeightedHomogeneous.C_mul ?_ _
    exact isWeightedHomogeneous_X κ _ (Sum.inr k : MatrixLinearNs848)
  have h3 : ∀ z ∈ Y, CoreArithmeticNs1934 R (z ∘ .inl) fun i => eval z (A i) := fun z hz => by
    rw [show (fun i => eval z (A i)) = M *ᵥ (z ∘ .inr) from funext (eA z), core_arithmetic_le_lem_1694 z hz]
    exact h _
  rcases fx l ψ R A (0, 1) hc hA h3 with a | ⟨c, c0, a⟩
  · refine ((artin_galois_prop_of_mvpoly_poly_lem_186 κ m ι q p).1 G g1).1 (by_contra fun ne => ?_)
    have hh : (bind₁ ι G).IsHomogeneous (m * G.totalDegree) := g1.2.aeval ι p.hom.1
    obtain ⟨z, hz, u⟩ := y2 _ (PolynomialRingsNs232.tot_deg_eq_lem_24 hh ne).1
    have w := a z hz s P hP
    rw [core_arithmetic_le_lem_1694 z hz, witt_eq_of_prime_lem_20, aeval_eq_eval] at w
    rw [matrix_linear_eq_lem_13820, g2] at u
    exact u w
  · obtain ⟨H, hH, coreArithmeticDef_776⟩ : ∃ H : MatrixLinearNs2040 κ 1, H.IsHomogeneous 1 ∧ ∀ t : Fin 2 → κ, eval t H = (c ᵥ* M) ⬝ᵥ t := by
      generalize c ᵥ* M = v
      exact ⟨∑ k : Fin 2, C (v k) * X k, IsHomogeneous.sum _ _ _ fun k _ => isHomogeneous_C_mul_X (v k) k,
        fun t => by simp [dotProduct]⟩
    have H0 : H ≠ 0 := fun z => c0 (eq_zero_of_vecMul_eq_zero hM (dotProduct_eq_zero _ fun t => by rw [← coreArithmeticDef_776, z, map_zero]))
    obtain ⟨z, hz, u⟩ := y2 H (PolynomialRingsNs232.tot_deg_eq_lem_24 hH H0).1
    have w := a z hz
    simp only [eA] at w
    rw [coreArithmeticDef_776, ← dotProduct_mulVec] at u
    exact (u w).elim

theorem sum_prod_eq_lem_152 : IsMatrixLinearEqPred454 := by
  intro artin_galois_prop_of_mvpoly_poly_lem_186 κ _ _ _ f _ kt b m ι q φ Y hc h
  let _ : Algebra κ (ArtinGaloisLocNs κ) := (π.comp (Pi.constRingHom ℕ κ)).toAlgebra
  have IsAbelianHeightsLePred24 : ∀ {τ : Type} (G : MvPolynomial τ κ), MatrixLinearNs2860 (fun _ => G) (map (algebraMap κ (ArtinGaloisLocNs κ)) G) := MatrixLinearNs2860.const
  have mvpoly_poly_supp_le_lem_98 : ∀ {τ : Type} (y : ℕ → τ → κ) (G : MvPolynomial τ κ),
      aeval (fun i => π fun n => y n i) G = π fun n => eval (y n) G := fun y G => by
    rw [aeval_def, ← eval_map]; exact (IsAbelianHeightsLePred24 G).eval y
  choose m' m1 log_sum_prod_exists_lem using fun j => artin_galois_eventually_lem_20 (m := fun n => m (n + j)) (.of_forall fun n => (h.mvpoly_poly_deriv_eq_lem_24.pr _).1)
  choose ι' q' p1 p2 core_arithmetic_ne_zero_lem_70 using fun j => mvpoly_poly_coeff_eventually_lem_2 (m := m' j) (ι := fun n => ι (n + j)) (q := fun n => q (n + j))
    ((log_sum_prod_exists_lem j).mono fun n e => e ▸ (h.mvpoly_poly_deriv_eq_lem_24.pr _).2)
  choose φ' f1 using fun j => tensor_liouville_eq_lem_792 (φ := fun n => φ (n + j)) fun n => tensor_liouville_le_lem_78 h.mvpoly_poly_deriv_eq_lem_24 _
  have fin : ∀ G : MatrixLinearNs2040 κ 2, (∀ᶠ n in IsSumExistsPred8, q n ∣ G) → G = 0 := fun G d => by_contra fun ne =>
    notMem_hyperfilter_of_finite (abs_dvd_of_prime_lem (fun n => (h.mvpoly_poly_deriv_eq_lem_24.pr n).2.prime) h.ne ne) d
  have h_step_hyp_6010 : ∀ t : ℕ → Fin 2 → κ, IsConvexMeasureExistsPred2 (ι' 0) (fun i => π fun n => t n i) = fun i => π fun n => IsConvexMeasureExistsPred2 (ι n) (t n) i :=
    fun t => by simp only [witt_eq_of_prime_lem_20]; exact funext fun i => (p2 0 i).eval t
  refine ⟨ArtinGaloisLocNs κ, _, submodule_mem_lem_6, _, SurjStruct4 kt, m', ι', q', φ', ⟨fun j => ⟨m1 j, p1 j⟩, fun j => ?_⟩, tensor_liouville_eq_lem_632 hc,
    fun j i α => ?_, fun P Q a c => ?_, fun G d => fin G ((core_arithmetic_ne_zero_lem_70 0).discr_finrank_dvd_lem (IsAbelianHeightsLePred24 G) d), fun l Z convexMeasureDef_642 z0 matrix_linear_mem_lem_1776 matrix_linear_ne_zero_lem_38 t t' t0 a => ?_,
    fun l ψ R M h_finrank_le_hyp_130 hM a P hP => by_contra fun ne => ?_⟩
  · choose c hc using h.mvpoly_poly_deriv_eq_lem_24.step
    exact ⟨π fun n => c (n + j), fun i => ((MatrixLinearNs2860.polynomial_rings_eq_lem_4 (f1 j) (p2 (j + 1) i)).eq ((MatrixLinearNs2860.C _).mul (MatrixLinearNs2860.polynomial_rings_eq_lem_4 (p2 j)
      (IsAbelianHeightsLePred24 (f.F i))))).2 (.of_forall fun n => (hc (n + j) i).trans (by rw [Algebra.algebraMap_self, MvPolynomial.map_id]))⟩
  · rw [(f1 j i).coeff]
    exact tensor_liouville_mem_lem_10 (.of_forall fun n => h.polynomial_rings_exists_lem_300 _ i α)
  · choose r hr using fun x : SurjStruct4 kt => x.2
    rw [show (Subtype.val : SurjStruct4 kt → ArtinGaloisLocNs κ) = fun x => π fun n => (r x n : κ) from funext fun x => (hr x).symm,
      mvpoly_poly_supp_le_lem_98 fun n x => (r x n : κ)] at a c
    obtain ⟨n, u⟩ := ((polynomial_rings_iff_lem_90.1 a).and (polynomial_rings_iff_lem_122.1 c)).exists
    exact ⟨_, fun x => (r x n).2, u⟩
  · obtain ⟨t, rfl⟩ := polynomial_rings_iff_lem_300 t
    obtain ⟨t', rfl⟩ := polynomial_rings_iff_lem_300 t'
    simp only [h_step_hyp_6010, mvpoly_poly_supp_le_lem_98, polynomial_rings_iff_lem_90, ← eventually_and, ← eventually_all_finset] at a
    obtain ⟨c, hc⟩ := ((a.and (Ultrafilter.eventually_not.2 (matrix_linear_iff_lem_12.not.1 t0))).mono fun n u =>
      h.one n l Z convexMeasureDef_642 z0 matrix_linear_mem_lem_1776 matrix_linear_ne_zero_lem_38 (t n) (t' n) u.2 (by simpa only [aeval_eq_eval] using u.1)).choice
    exact ⟨π c, funext fun i => (polynomial_rings_iff_lem_546.2 (hc.mono fun n e => congrFun e i)).trans (map_mul π c fun n => t n i)⟩
  · obtain ⟨e, hR⟩ := h_finrank_le_hyp_130.prop_fld_2218 P hP
    choose N hN using fun i k => surj_exists_lem (M i k)
    obtain rfl : π.mapMatrix (Matrix.of N) = M := Matrix.ext hN
    generalize Matrix.of N = N at hM a
    rw [← RingHom.map_det, polynomial_rings_iff_lem_122] at hM
    obtain ⟨z, hz⟩ : ∃ z, eval z P ≠ 0 := not_forall.1 fun u => ne (MvPolynomial.funext fun z => (u z).trans (map_zero _).symm)
    have g2 : ∀ y : Fin 3 → κ, eval y (bind₁ (Sum.elim X fun k => C (z (.inr k))) P : MatrixLinearNs2040 κ 2) =
        eval (Sum.elim y (z ∘ .inr)) P := fun y => by
      rw [matrix_linear_eq_lem_13820]
      congr 2
      funext i
      cases i <;> simp
    have matrixLinearDef_936 : (bind₁ (Sum.elim X fun k => C (z (.inr k))) P : MatrixLinearNs2040 κ 2) ≠ 0 := fun u => hz (by
      rw [← Sum.elim_comp_inl_inr z, ← g2, u, map_zero])
    have g1 := (PolynomialRingsNs232.tot_deg_eq_lem_24 (polynomial_rings_prop_of_mvpoly_poly_lem_840 hR (AddMonoidHom.fst ℕ ℕ) (by
      rintro (i | k)
      exacts [isHomogeneous_X κ i, isHomogeneous_C _ _])) matrixLinearDef_936).1
    have a' : ∀ᶠ n in IsSumExistsPred8, ∀ t, ∀ P' ∈ R, eval (Sum.elim (IsConvexMeasureExistsPred2 (ι n) t) ((ev κ n).mapMatrix N *ᵥ t)) P' = 0 :=
      tensor_liouville_eq_of_fin_place_lem fun t => (eventually_all_finset R).2 fun P' hP' => by
      rw [← polynomial_rings_iff_lem_90, ← mvpoly_poly_supp_le_lem_98 fun n => Sum.elim (IsConvexMeasureExistsPred2 (ι n) (t n)) ((ev κ n).mapMatrix N *ᵥ t n),
        ← a (fun i => π fun n => t n i) P' hP', h_step_hyp_6010]
      congr 2
      funext i
      cases i with
      | inl i => rfl
      | inr i =>
        refine Eq.trans (congrArg π (funext fun n => ?_)) (π.map_mulVec N (fun i n => t n i) i)
        exact ((ev κ n).map_mulVec N (fun i n => t n i) i).symm
    exact matrixLinearDef_936 (fin _ ((hM.and a').mono fun n u => tensor_liouville_prop_of_mvpoly_poly_lem_4 artin_galois_prop_of_mvpoly_poly_lem_186 (h.mvpoly_poly_deriv_eq_lem_24.pr n).2 (h.abelian_heights_exists_lem_188 n).1 (h.abelian_heights_exists_lem_188 n).2 (h.fx n) h_finrank_le_hyp_130
      (fun w => u.1 (((ev κ n).map_det N).trans w)) (fun t P' hP' => by simpa only [aeval_eq_eval] using u.2 t P' hP')
      hP g1 g2))

end
end ArtinGaloisNs2890.PolynomialRingsNs1370
