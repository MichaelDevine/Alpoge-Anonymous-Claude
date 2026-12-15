import Proofs.MatrixLinear.CoreArithmeticNs48OneArtinGaloisLt

noncomputable section

namespace Arithmetic2.Parshin.CoreArithmeticNs48.ArtinGaloisUltraNs

open CoreArithmeticNs3662 IntermediateField Filter

open scoped Classical

theorem artin_galois_finite_of_mvpoly_poly_lem {K L : Type} [Field K] [Field L] [Algebra K L] (w : Fin 2 → L)
    (hw : adjoin K (Set.range w) = ⊤) {P : MvPolynomial (Fin 2) K} (hP : P ≠ 0)
    (h_eq_hyp_998 : MvPolynomial.aeval w P = 0) (j j' : Fin 2) (hj : Transcendental K (w j)) (coeff_ne_zero_of_val_lem : j' ≠ j) :
    FiniteDimensional K⟮w j⟯ L := by
  have h_lin_indep_not_hyp : ¬ AlgebraicIndependent K w := fun h => hP (h.eq_zero_of_aeval_eq_zero P h_eq_hyp_998)
  have halg : IsAlgebraic K⟮w j⟯ (w j') := by
    by_contra matrix_linear_mem_lem_1702
    apply h_lin_indep_not_hyp
    have h1 : AlgebraicIndepOn K w {j} := (algebraicIndependent_singleton_iff ⟨j, rfl⟩).mpr hj
    have h2 := (AlgebraicIndepOn.insert_iff (x := w) (s := {j}) (i := j') (by simpa using coeff_ne_zero_of_val_lem)).mpr
      ⟨h1, by rw [Set.image_singleton, ← transcendental_adjoin_iff]; exact matrix_linear_mem_lem_1702⟩
    have huniv : (insert j' {j} : Set (Fin 2)) = Set.univ := by
      ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_univ, iff_true]
      fin_cases j <;> fin_cases j' <;> fin_cases x <;> simp_all
    rw [huniv] at h2
    exact AlgebraicIndepOn.univ.mp h2
  have hfin := adjoin.finiteDimensional halg.isIntegral
  have htop : adjoin K⟮w j⟯ {w j'} = ⊤ := by
    rw [← restrictScalars_eq_top_iff (K := K), adjoin_adjoin_left, ← hw]
    congr 1
    ext x
    simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_range]
    constructor
    · rintro (rfl | rfl) <;> exact ⟨_, rfl⟩
    · rintro ⟨y, rfl⟩
      fin_cases j <;> fin_cases j' <;> fin_cases y <;> simp_all
  rw [htop] at hfin
  exact (IntermediateField.topEquiv (F := K⟮w j⟯) (E := L)).toLinearEquiv.finiteDimensional

theorem artin_galois_eq_lem_9962 {I : Type} {U : Filter I} {A A' : Type} {B : I → Type} [Field A] [Field A']
    [∀ i, Field (B i)] {φ : ∀ i, A → B i} (h : TensorLiouvilleNs154 U φ) (g : A' →+* A) :
    TensorLiouvilleNs154 U fun i a => φ i (g a) :=
  ⟨fun a b => by simpa only [map_add] using h.add (g a) (g b),
    fun a b => by simpa only [map_mul] using h.mul (g a) (g b), by simpa only [map_one] using h.one⟩

section Ultra

variable {I : Type} {U : Ultrafilter I} {B : I → Type} [∀ i, Field (B i)] {A : Type} [Field A]
  {π : (∀ i, B i) →+* A}

theorem artin_galois_iff_lem_282 (hπ : ∀ a, π a = 0 ↔ ∀ᶠ i in U, a i = 0) (f g : ∀ i, B i) :
    π f = π g ↔ ∀ᶠ i in U, f i = g i := by
  rw [← sub_eq_zero, ← map_sub, hπ]
  simp only [Pi.sub_apply, sub_eq_zero]

theorem matrix_linear_eq_lem_13990 (hs : Function.Surjective π) (hπ : ∀ a, π a = 0 ↔ ∀ᶠ i in U, a i = 0)
    (f : ∀ i, B i) : ∀ᶠ i in U, Function.surjInv hs (π f) i = f i :=
  (artin_galois_iff_lem_282 hπ _ _).mp (Function.surjInv_eq hs _)

theorem artin_galois_eq_of_surj_lem_10 (hs : Function.Surjective π) (hπ : ∀ a, π a = 0 ↔ ∀ᶠ i in U, a i = 0) :
    TensorLiouvilleNs154 (U : Filter I) fun i (a : A) => Function.surjInv hs a i :=
  ⟨fun a b => (artin_galois_iff_lem_282 hπ (Function.surjInv hs (a + b)) (Function.surjInv hs a + Function.surjInv hs b)).mp
      (by rw [map_add, Function.surjInv_eq hs, Function.surjInv_eq hs, Function.surjInv_eq hs]),
    fun a b => (artin_galois_iff_lem_282 hπ (Function.surjInv hs (a * b)) (Function.surjInv hs a * Function.surjInv hs b)).mp
      (by rw [map_mul, Function.surjInv_eq hs, Function.surjInv_eq hs, Function.surjInv_eq hs]),
    (artin_galois_iff_lem_282 hπ (Function.surjInv hs 1) 1).mp (by simp [Function.surjInv_eq hs])⟩

end Ultra

theorem mvpoly_poly_coeff_mem_lem_80 {R S : Type} [CommRing R] [CommRing S] [Algebra R S] (w : Fin 2 → S)
    (p : MvPolynomial (Fin 2) R) (s : Finset (Fin 2 →₀ ℕ)) (hs : p.support ⊆ s) :
    MvPolynomial.aeval w p = ∑ m ∈ s, algebraMap R S (p.coeff m) * (w 0 ^ m 0 * w 1 ^ m 1) := by
  conv_lhs => rw [p.as_sum]
  rw [map_sum, Finset.sum_subset hs]
  · refine Finset.sum_congr rfl fun m _ => ?_
    rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]
  · intro m _ hm
    rw [MvPolynomial.notMem_support_iff.mp hm, MvPolynomial.monomial_zero, map_zero]

theorem artin_galois_prop_of_inj_lem_58 {K₀ L' : Type} [Field K₀] [CharZero K₀] [Field L'] {κ : Type} (a₀ : κ → K₀)
    (g : L' →+* K₀) (hg : ∀ l, g l ∈ adjoin ℚ (Set.range a₀))
    (halg : ∀ x : K₀, ∃ p : Polynomial L', p ≠ 0 ∧ p.eval₂ g x = 0) :
    Algebra.IsAlgebraic (adjoin ℚ (Set.range a₀)) K₀ := by
  refine ⟨fun x => ?_⟩
  obtain ⟨p, hp, hpx⟩ := halg x
  let f : L' →+* adjoin ℚ (Set.range a₀) := g.codRestrict _ hg
  refine ⟨p.map f, (Polynomial.map_ne_zero_iff f.injective).mpr hp, ?_⟩
  rw [Polynomial.aeval_def, Polynomial.eval₂_map]
  have : (algebraMap (adjoin ℚ (Set.range a₀)) K₀).comp f = g := RingHom.ext fun _ => rfl
  rw [this]
  exact hpx



end Arithmetic2.Parshin.CoreArithmeticNs48.ArtinGaloisUltraNs

namespace Arithmetic2.Parshin.CoreArithmeticNs48

open CoreArithmeticNs3662 IntermediateField Filter ArtinGaloisUltraNs

open scoped Classical

theorem artin_galois_eq_lem_7238 : IsMatrixLinearEqPred1124 := by
  intro _ hP I U k F _ _ _ _ z G n κ _ a hG ha
  obtain ⟨K, _, h_step_hyp_20790, matrix_linear_exists_of_surj_lem, h_step_hyp_56120, h_cont_hyp_248, core_arithmetic_exists_lem_758⟩ := hP I U (fun _ => k)
  have : IsAlgClosed K := h_cont_hyp_248 fun i => MatrixLinearNs232.val_fld_182 (k := k) (F := F i)
  have : CharZero K := core_arithmetic_exists_lem_758 fun i => MatrixLinearNs232.val_fld_5046 (k := k) (F := F i)
  obtain ⟨Mf, _, matrixLinearDef_738, hFs, h_step_hyp_10432, -, -⟩ := hP I U F
  let ψ : (I → k) →+* Mf :=
    matrixLinearDef_738.comp (RingHom.pi fun i => (algebraMap k (F i)).comp (Pi.evalRingHom (fun _ => k) i))
  have det_exists_lem_30 : RingHom.ker h_step_hyp_20790 ≤ RingHom.ker ψ := by
    intro f hf
    rw [RingHom.mem_ker, h_step_hyp_56120] at hf
    rw [RingHom.mem_ker, RingHom.comp_apply, h_step_hyp_10432]
    filter_upwards [hf] with i hi
    show algebraMap k (F i) (f i) = 0
    rw [hi, map_zero]
  let ι' : K →+* Mf := h_step_hyp_20790.liftOfSurjective matrix_linear_exists_of_surj_lem ⟨ψ, det_exists_lem_30⟩
  have hι' : ∀ f : I → k, ι' (h_step_hyp_20790 f) = matrixLinearDef_738 fun i => algebraMap k (F i) (f i) := fun f =>
    h_step_hyp_20790.liftOfSurjective_comp_apply matrix_linear_exists_of_surj_lem ⟨ψ, det_exists_lem_30⟩ f
  set sk := Function.surjInv matrix_linear_exists_of_surj_lem with hsk
  set sF := Function.surjInv hFs with hsF
  let polynomial_rings_mem_lem_360 : κ → K := fun t => h_step_hyp_20790 (a t)
  let L : IntermediateField ℚ K := adjoin ℚ (Set.range polynomial_rings_mem_lem_360)
  let k₀ := AlgebraicClosure L
  have : Module.IsTorsionFree L K := DivisionSemiring.to_moduleIsTorsionFree
  let ι : k₀ →ₐ[L] K := IsAlgClosed.lift
  let : Algebra k₀ Mf := (ι'.comp ι.toRingHom).toAlgebra
  let h_step_hyp_63352 : Fin 2 → Mf := fun j => matrixLinearDef_738 fun i => z i j
  let E : IntermediateField k₀ Mf := adjoin k₀ (Set.range h_step_hyp_63352)
  let z₀ : Fin 2 → E := fun j => ⟨h_step_hyp_63352 j, subset_adjoin _ _ ⟨j, rfl⟩⟩
  let a₀ : κ → k₀ := fun t => algebraMap L k₀ ⟨polynomial_rings_mem_lem_360 t, subset_adjoin _ _ ⟨t, rfl⟩⟩
  let φ : I → k₀ → k := fun i c => sk (ι c) i
  let Φ : ∀ i, E → F i := fun i f => sF (f : Mf) i
  have h_le_hyp_6602 : ∀ t, ι (a₀ t) = polynomial_rings_mem_lem_360 t := fun t => ι.commutes _
  have hcoe : ∀ c : k₀, ((algebraMap k₀ E c : E) : Mf) = ι' (ι c) := fun c => rfl
  have h_step_hyp_53436 : ∀ c : k₀, ι' (ι c) = matrixLinearDef_738 fun i => algebraMap k (F i) (sk (ι c) i) := fun c => by
    conv_lhs => rw [← Function.surjInv_eq matrix_linear_exists_of_surj_lem (ι c)]
    exact hι' _
  have h_step_hyp_10522 : ∀ᶠ i in (U : Filter I), ∀ j, Φ i (z₀ j) = z i j :=
    eventually_all.mpr fun j => matrix_linear_eq_lem_13990 hFs h_step_hyp_10432 fun i => z i j
  have h_eventually_hyp_66 : ∀ᶠ i in (U : Filter I), ∀ t, φ i (a₀ t) = a t i :=
    eventually_all.mpr fun t => by
      simp only [φ, h_le_hyp_6602]
      exact matrix_linear_eq_lem_13990 matrix_linear_exists_of_surj_lem h_step_hyp_56120 (a t)
  have htop : adjoin k₀ (Set.range z₀) = ⊤ := by
    apply map_injective E.val
    have hz : E.val '' Set.range z₀ = Set.range h_step_hyp_63352 := by
      rw [← Set.range_comp]
      rfl
    rw [adjoin_map, hz]
    ext x
    rw [IntermediateField.mem_map]
    constructor
    · intro hx
      exact ⟨⟨x, hx⟩, mem_top, rfl⟩
    · rintro ⟨y, -, rfl⟩
      exact y.2
  let box : Finset (Fin 2 →₀ ℕ) := Finset.Iic (Finsupp.equivFunOnFinite.symm fun _ => n)
  have prod_prop_lem : ∀ m, m ∈ box ↔ m 0 ≤ n ∧ m 1 ≤ n := fun m => by
    simp [box, Finset.mem_Iic, Finsupp.le_def, Fin.forall_fin_two]
  let tm : ∀ m, m ∈ box → κ := fun m hm => Classical.choose (ha m ((prod_prop_lem m).1 hm).1 ((prod_prop_lem m).1 hm).2)
  have htm : ∀ m hm i, (G i).coeff m = a (tm m hm) i := fun m hm =>
    Classical.choose_spec (ha m ((prod_prop_lem m).1 hm).1 ((prod_prop_lem m).1 hm).2)
  let G₀ : MvPolynomial (Fin 2) k₀ := ∑ m ∈ box.attach, MvPolynomial.monomial m.1 (a₀ (tm m.1 m.2))
  have hsupp : ∀ i, (G i).support ⊆ box := fun i m hm => by
    have h1 := MvPolynomial.le_totalDegree hm
    have h2 := (hG i).2.2.2
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at h1
    exact (prod_prop_lem m).2 ⟨by omega, by omega⟩
  have matrix_linear_exists_lem_288 : (fun i => MvPolynomial.aeval (z i) (G i)) = ∑ m ∈ box.attach,
      ((fun i => algebraMap k (F i) (a (tm m.1 m.2) i)) *
        ((fun i => z i 0) ^ m.1 0 * (fun i => z i 1) ^ m.1 1)) := by
    funext i
    rw [Finset.sum_apply, mvpoly_poly_coeff_mem_lem_80 (z i) (G i) box (hsupp i), ← Finset.sum_attach]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [htm m.1 m.2 i]
    rfl
  have h_mvpoly_poly_hyp_150 : MvPolynomial.aeval h_step_hyp_63352 G₀ = matrixLinearDef_738 fun i => MvPolynomial.aeval (z i) (G i) := by
    rw [matrix_linear_exists_lem_288, map_sum]
    simp only [map_sum, MvPolynomial.aeval_monomial,
      Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]
    refine Finset.sum_congr rfl fun m _ => ?_
    show ι' (ι (a₀ _)) * _ = _
    rw [map_mul, map_mul, map_pow, map_pow, h_le_hyp_6602, ← hι']
  have matrix_linear_eq_of_mvpoly_poly_lem_444 : MvPolynomial.aeval z₀ G₀ = 0 := by
    have h1 : E.val (MvPolynomial.aeval z₀ G₀) = 0 := by
      rw [MvPolynomial.comp_aeval_apply]
      change MvPolynomial.aeval h_step_hyp_63352 G₀ = 0
      rw [h_mvpoly_poly_hyp_150]
      have : (fun i => MvPolynomial.aeval (z i) (G i)) = 0 := funext fun i => (hG i).2.2.1
      rw [this, map_zero]
    exact E.val.toRingHom.injective (h1.trans (map_zero _).symm)
  have h_step_hyp_40776 : ∀ m (hm : m ∈ box), G₀.coeff m = a₀ (tm m hm) := fun m hm => by
    simp only [G₀, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    rw [Finset.sum_eq_single ⟨m, hm⟩]
    · simp
    · intro b _ hb
      exact ite_eq_right_iff.mpr fun h => absurd (Subtype.ext h) hb
    · intro h
      exact absurd (Finset.mem_attach _ _) h
  have h_ne_zero_hyp_192 : G₀ ≠ 0 := by
    have hex : ∀ᶠ i in (U : Filter I), ∃ m ∈ (box : Set (Fin 2 →₀ ℕ)), (G i).coeff m ≠ 0 :=
      .of_forall fun i => by
        obtain ⟨m, hm⟩ := MvPolynomial.ne_zero_iff.mp (hG i).2.1
        exact ⟨m, hsupp i (MvPolynomial.mem_support_iff.mpr hm), hm⟩
    obtain ⟨m, hmb, hm⟩ := (Ultrafilter.eventually_exists_mem_iff box.finite_toSet).mp hex
    have h_le_hyp_12820 : m ∈ box := hmb
    have coeff_ne_zero_of_val_lem : polynomial_rings_mem_lem_360 (tm m h_le_hyp_12820) ≠ 0 := by
      intro h0
      rw [h_step_hyp_56120] at h0
      obtain ⟨i, h1, h2⟩ := (hm.and h0).exists
      exact h1 (by rw [htm m h_le_hyp_12820 i]; exact h2)
    intro h0
    have hc := h_step_hyp_40776 m h_le_hyp_12820
    rw [h0] at hc
    apply coeff_ne_zero_of_val_lem
    rw [← h_le_hyp_6602, ← hc]
    simp
  have h_not_hyp_46 : ∃ j, Transcendental k₀ (z₀ j) := by
    by_contra hno
    simp only [not_exists] at hno
    have hc : ∀ j, ∃ c : k₀, algebraMap k₀ E c = z₀ j := fun j => by
      have halg : IsAlgebraic k₀ (z₀ j) := not_not.mp (hno j)
      have : Algebra.IsAlgebraic k₀ k₀⟮z₀ j⟯ := isAlgebraic_adjoin_simple halg.isIntegral
      have hbot := eq_bot_of_isAlgClosed_of_isAlgebraic k₀⟮z₀ j⟯
      have hmem : z₀ j ∈ (⊥ : IntermediateField k₀ E) := hbot ▸ mem_adjoin_simple_self k₀ (z₀ j)
      exact mem_bot.mp hmem
    choose c hc using hc
    have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ᶠ i in (U : Filter I), ∀ j, z i j = algebraMap k (F i) (sk (ι (c j)) i) :=
      eventually_all.mpr fun j => by
        have h1 : h_step_hyp_63352 j = matrixLinearDef_738 fun i => algebraMap k (F i) (sk (ι (c j)) i) := by
          rw [← h_step_hyp_53436, ← hcoe, hc j]
        exact (artin_galois_iff_lem_282 h_step_hyp_10432 _ _).mp h1
    obtain ⟨i, hi⟩ := matrix_linear_eq_of_mvpoly_poly_lem_12.exists
    obtain ⟨x, hx, -⟩ := MatrixLinearNs232.prime_spectrum_abs_mem_lem (k := k) (F := F i)
    have hle : adjoin k (Set.range (z i)) ≤ ⊥ := by
      rw [adjoin_le_iff]
      rintro _ ⟨j, rfl⟩
      rw [hi j]
      exact IntermediateField.algebraMap_mem _ _
    have hxb : x ∈ (⊥ : IntermediateField k (F i)) := hle ((hG i).1 ▸ mem_top)
    obtain ⟨d, rfl⟩ := mem_bot.mp hxb
    exact hx (isAlgebraic_algebraMap d)
  have h_mem_hyp_2010 : MatrixLinearNs232 k₀ E := by
    obtain ⟨j, hj⟩ := h_not_hyp_46
    refine ⟨inferInstance, inferInstance, z₀ j, hj, ?_⟩
    exact artin_galois_finite_of_mvpoly_poly_lem z₀ htop h_ne_zero_hyp_192 matrix_linear_eq_of_mvpoly_poly_lem_444 j (1 - j) hj (by fin_cases j <;> decide)
  refine ⟨k₀, E, inferInstance, inferInstance, inferInstance, h_mem_hyp_2010, inferInstance, φ, Φ, z₀, a₀,
    ⟨?_, ?_, ?_, ?_⟩, htop, h_step_hyp_10522.and h_eventually_hyp_66, ?_⟩
  · exact artin_galois_eq_lem_9962 (artin_galois_eq_of_surj_lem_10 matrix_linear_exists_of_surj_lem h_step_hyp_56120) ι.toRingHom
  · exact artin_galois_eq_lem_9962 (artin_galois_eq_of_surj_lem_10 hFs h_step_hyp_10432) (algebraMap E Mf)
  · intro c
    show ∀ᶠ i in (U : Filter I), sF _ i = _
    rw [hcoe, h_step_hyp_53436]
    exact matrix_linear_eq_lem_13990 hFs h_step_hyp_10432 _
  · refine ⟨Finset.univ.image z₀, ?_⟩
    filter_upwards [h_step_hyp_10522] with i hi
    have : (fun j => Φ i (z₀ j)) = z i := funext hi
    rw [Finset.coe_image, Finset.coe_univ, Set.image_image, Set.image_univ, this]
    exact (hG i).1
  · refine artin_galois_prop_of_inj_lem_58 a₀ (algebraMap L k₀) (fun l => ?_) (fun x => ?_)
    · let h_step_hyp_62870 : k₀ →ₐ[ℚ] K := ι.toRingHom.toRatAlgHom
      have mvpoly_poly_coeff_eq_lem_106 : (adjoin ℚ (Set.range a₀)).map h_step_hyp_62870 = L := by
        have hf : ⇑h_step_hyp_62870 ∘ a₀ = polynomial_rings_mem_lem_360 := funext h_le_hyp_6602
        rw [adjoin_map, ← Set.range_comp, hf]
      have hl : (l : K) ∈ (adjoin ℚ (Set.range a₀)).map h_step_hyp_62870 := by
        rw [mvpoly_poly_coeff_eq_lem_106]
        exact l.2
      rw [IntermediateField.mem_map] at hl
      obtain ⟨y, hy, artin_galois_eq_lem_3756⟩ := hl
      have : algebraMap L k₀ l = y := ι.toRingHom.injective (by
        rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ι.commutes]
        exact artin_galois_eq_lem_3756.symm)
      rw [this]
      exact hy
    · obtain ⟨p, hp, hpx⟩ := Algebra.IsAlgebraic.isAlgebraic (R := L) x
      exact ⟨p, hp, by rwa [Polynomial.aeval_def] at hpx⟩

end Arithmetic2.Parshin.CoreArithmeticNs48
