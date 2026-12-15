import Proofs.WittSubspace.WittSubspaceNs138AtPrimeWittSubspaceAt
import Proofs.PolynomialRings.PolynomialRingsWittNsWittWittSubspaceEqPart2

section

noncomputable section
namespace ExplicitBounds.PolynomialRingsNs1930.WittSubspaceNs138
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial
  PolynomialRingsNs1930.WittSubspaceNs138.PolynomialRingsWittNs
open PlacedTensorLiouville.MatrixLinearNs370 (AlgClosureLoc6)

section PolynomialRingsWittNs
variable {p : ℕ} [Fact p.Prime] {γ Φ : Type} {s : ℕ} (𝓜 : WittSubspaceNs940.ArtinGaloisNs3096 γ s Φ Unit)
  (c : γ → WittVector p (AlgClosureLoc6 p)) (n : ℕ) (hn : 0 < n)

private theorem irred_prop_lem_8 (i : Fin (PolynomialRingsWittNs.mvpolyPolyMvpolyDef_58 (PolynomialRingsWittNs.mvpolyPolyDef_326 𝓜
    c)).length) :
    Fact (Irreducible (PolynomialRingsWittNs.polyMvpolyPolyDef_8 (AlgClosureLoc6 p) s n (PolynomialRingsWittNs.mvpolyPolyDef_326 𝓜 c) hn i)) :=
  ⟨PolynomialRingsWittNs.irred_prop_of_mvpoly_poly_lem_6 (AlgClosureLoc6 p) s n (PolynomialRingsWittNs.mvpoly_poly_coeff_eq_lem_230 𝓜 c) hn i⟩

private abbrev PolynomialRingsStruct204 (i : Fin (PolynomialRingsWittNs.mvpolyPolyMvpolyDef_58 (PolynomialRingsWittNs.mvpolyPolyDef_326 𝓜
    c)).length) : Type :=
  AdjoinRoot (PolynomialRingsWittNs.polyMvpolyPolyDef_8 (AlgClosureLoc6 p) s n (PolynomialRingsWittNs.mvpolyPolyDef_326 𝓜 c) hn i)

private def polynomialRingsDef_1068 (i : Fin (PolynomialRingsWittNs.mvpolyPolyMvpolyDef_58 (PolynomialRingsWittNs.mvpolyPolyDef_326 𝓜 c)).length) :
    PolynomialRingsWittNs.PolynomialRingsStruct60 (AlgClosureLoc6 p) s n →ₐ[AlgClosureLoc6 p] PolynomialRingsStruct204 𝓜 c n hn i :=
  ((Algebra.ofId (PolynomialRingsWittNs.PolynomialRingsStruct404 (AlgClosureLoc6 p) s n) (PolynomialRingsStruct204 𝓜 c n hn i)).restrictScalars (AlgClosureLoc6
      p)).comp
    (IsScalarTower.toAlgHom (AlgClosureLoc6 p) (PolynomialRingsWittNs.PolynomialRingsStruct60 (AlgClosureLoc6 p) s n) (PolynomialRingsWittNs.PolynomialRingsStruct404 (AlgClosureLoc6 p) s
        n))

private def polynomialRingsDef_262 (i : Fin (PolynomialRingsWittNs.mvpolyPolyMvpolyDef_58 (PolynomialRingsWittNs.mvpolyPolyDef_326 𝓜 c)).length)
    :
    ArtinGaloisNs1088 p (Fin s) (PolynomialRingsStruct204 𝓜 c n hn i) :=
  fun l => WittVector.mk p fun j => if h : j < n then polynomialRingsDef_1068 𝓜 c n hn i (X ⟨(l, j), h⟩) else 0

private theorem polynomial_rings_eq_lem_4894 (i : Fin (PolynomialRingsWittNs.mvpolyPolyMvpolyDef_58 (PolynomialRingsWittNs.mvpolyPolyDef_326 𝓜
    c)).length) :
    ev (AlgClosureLoc6 p) (fun _ : Fin s => n) (polynomialRingsDef_262 𝓜 c n hn i) = polynomialRingsDef_1068 𝓜 c n hn i :=
  MvPolynomial.algHom_ext fun w => by
    simp [ev, polynomialRingsDef_262, w.2]
    rfl

private theorem inj_prop_lem_88 (i : Fin (PolynomialRingsWittNs.mvpolyPolyMvpolyDef_58 (PolynomialRingsWittNs.mvpolyPolyDef_326 𝓜
    c)).length) :
    Function.Injective (polynomialRingsDef_1068 𝓜 c n hn i) := by
  have := irred_prop_lem_8 𝓜 c n hn i
  intro x y h
  apply IsFractionRing.injective (PolynomialRingsWittNs.PolynomialRingsStruct60 (AlgClosureLoc6 p) s n) (PolynomialRingsWittNs.PolynomialRingsStruct404 (AlgClosureLoc6 p) s
      n)
  exact (algebraMap (PolynomialRingsWittNs.PolynomialRingsStruct404 (AlgClosureLoc6 p) s n) (PolynomialRingsStruct204 𝓜 c n hn i)).injective h

private theorem polynomial_rings_eq_lem_6100 (i : Fin (PolynomialRingsWittNs.mvpolyPolyMvpolyDef_58 (PolynomialRingsWittNs.mvpolyPolyDef_326 𝓜
    c)).length) :
    PolynomialRingsWittNs.matrixDef_676 (polynomialRingsDef_262 𝓜 c n hn i) = (polynomialRingsDef_1068 𝓜 c n hn i).comp
        (PolynomialRingsWittNs.IsWittSubspaceLtPred (AlgClosureLoc6 p) s n hn) :=
  MvPolynomial.algHom_ext fun l => by
    simp [PolynomialRingsWittNs.matrixDef_676, polynomialRingsDef_262, hn, PolynomialRingsWittNs.IsWittSubspaceLtPred,
        PolynomialRingsWittNs.polyDef_94]

private theorem mvpoly_poly_eq_zero_lem_116 (i : Fin (PolynomialRingsWittNs.mvpolyPolyMvpolyDef_58 (PolynomialRingsWittNs.mvpolyPolyDef_326 𝓜
    c)).length) :
    ((PolynomialRingsWittNs.mvpolyPolyMvpolyDef_324 (PolynomialRingsWittNs.mvpolyPolyDef_326 𝓜 c) i).map
      (PolynomialRingsWittNs.matrixDef_676 (polynomialRingsDef_262 𝓜 c n hn i) :
        MvPolynomial (Fin s) (AlgClosureLoc6 p) →+* PolynomialRingsStruct204 𝓜 c n hn i)).eval
        (AdjoinRoot.root _) = 0 := by
  have e : (PolynomialRingsWittNs.matrixDef_676 (polynomialRingsDef_262 𝓜 c n hn i) :
      MvPolynomial (Fin s) (AlgClosureLoc6 p) →+* PolynomialRingsStruct204 𝓜 c n hn i) =
      (AdjoinRoot.of _).comp (PolynomialRingsWittNs.IsMvpolyPolyLtPred32 (AlgClosureLoc6 p) s n hn) := by
    rw [polynomial_rings_eq_lem_6100]
    exact RingHom.ext fun x => rfl
  rw [e, ← Polynomial.map_map, Polynomial.eval_map]
  exact AdjoinRoot.eval₂_root _

end PolynomialRingsWittNs

theorem artin_galois_eq_lem_5028 : MatrixLinearNs1894 := by
  intro γ Φ _ _ s 𝓜 I n g hV hn p _ c hc
  obtain ⟨hM, hC, hB⟩ := hV
  obtain ⟨a, a', _, _, hCe⟩ := hC
  by_cases hd : PolynomialRingsWittNs.mvpolyPolyDef_770 𝓜 c = 0
  · refine ⟨0, fun _ => AlgClosureLoc6 p, fun _ => inferInstance, fun _ => inferInstance, fun i => i.elim0,
      fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
      fun Ω' _ _ T' witt_fld v' h _ => ?_⟩
    exfalso
    have h0 : (mvpolyPolyDef_56 (PolynomialRingsWittNs.wittCoeffDef_2 c Ω') T' 𝓜.dl).coeff 0 = 0 := by
      rw [PolynomialRingsWittNs.coeff_eq_of_witt_mvpoly_lem_2]
      change PolynomialRingsWittNs.matrixDef_676 T' (PolynomialRingsWittNs.mvpolyPolyDef_770 𝓜 c) = 0
      rw [hd, map_zero]
    have h1 := h.1.map WittVector.constantCoeff
    rw [WittVector.constantCoeff_apply] at h1
    exact not_isUnit_zero (h0 ▸ h1)
  set q := PolynomialRingsWittNs.mvpolyPolyDef_326 𝓜 c with h_step_hyp_38540
  have hq : q.Monic := PolynomialRingsWittNs.mvpoly_poly_coeff_eq_lem_230 𝓜 c
  have inst : ∀ i, Fact (Irreducible (PolynomialRingsWittNs.polyMvpolyPolyDef_8 (AlgClosureLoc6 p) s n q hn i)) :=
      irred_prop_lem_8 𝓜 c n hn
  have hex : ∀ i, ∃ (Θ : WittVector p (PolynomialRingsStruct204 𝓜 c n hn i))
      (v : ArtinGaloisNs1088 p Φ (PolynomialRingsStruct204 𝓜 c n hn i)), Θ.coeff 0 = AdjoinRoot.root _ ∧
        ArtinGaloisNs1010 𝓜 p c (polynomialRingsDef_262 𝓜 c n hn i) Θ v := fun i =>
    PolynomialRingsWittNs.witt_coeff_exists_of_mvpoly_poly_lem 𝓜 hM hc _ _
      (by
        rw [polynomial_rings_eq_lem_6100, AlgHom.comp_apply]
        intro h0
        have h1 : PolynomialRingsWittNs.IsWittSubspaceLtPred (AlgClosureLoc6 p) s n hn (PolynomialRingsWittNs.mvpolyPolyDef_770 𝓜 c) = 0 :=
          inj_prop_lem_88 𝓜 c n hn i (by rw [h0, map_zero])
        exact hd (PolynomialRingsWittNs.inj_exists_lem_46 (AlgClosureLoc6 p) s n hn (by rw [h1, map_zero])))
      (by
        rw [show (PolynomialRingsWittNs.mvpolyPolyDef_326 𝓜 c).map (PolynomialRingsWittNs.matrixDef_676 (polynomialRingsDef_262 𝓜 c n hn
            i) :
            MvPolynomial (Fin s) (AlgClosureLoc6 p) →+* PolynomialRingsStruct204 𝓜 c n hn i) =
              (PolynomialRingsWittNs.mvpolyPolyMvpolyDef_324 q i * PolynomialRingsWittNs.mvpolyPolyMvpolyDef_354 q i).map (PolynomialRingsWittNs.matrixDef_676
                  (polynomialRingsDef_262 𝓜 c n hn i) :
                MvPolynomial (Fin s) (AlgClosureLoc6 p) →+* PolynomialRingsStruct204 𝓜 c n hn i)
                    by rw [PolynomialRingsWittNs.polynomial_rings_eq_lem_4806 hq i],
          Polynomial.map_mul, Polynomial.eval_mul, mvpoly_poly_eq_zero_lem_116, zero_mul])
  choose Θ v h_le_hyp_6660 matrix_linear_exists_lem_288 using hex
  let G : Option (Fin s) → MvPolynomial Φ (AlgClosureLoc6 p) :=
    fun o => o.elim (X a - X a') fun l => X (𝓜.fr 𝓜.root l)
  have hG : ∀ o, (G o).totalDegree ≤ 1 := by
    intro o
    cases o with
    | none => exact (totalDegree_sub _ _).trans (by simp [totalDegree_X])
    | some l => simp [G, totalDegree_X]
  have h_step_hyp_59862 : ∀ i, IsMvpolyPolyPropPred66 I (PolynomialRingsWittNs.wittCoeffDef_2 c (PolynomialRingsStruct204 𝓜 c n hn i)) :=
      fun i =>
    PolynomialRingsWittNs.witt_subspace_prop_of_mvpoly_poly_lem_276 (WittVector.map (algebraMap (AlgClosureLoc6 p) (PolynomialRingsStruct204 𝓜 c n hn i))) hc
  have zmodDef_48 : ∀ i j, aeval (fun f => (v j f).coeff 0)
      (bind₁ G ((optionEquivLeft (AlgClosureLoc6 p) (Fin s)).symm (PolynomialRingsWittNs.mvpolyPolyMvpolyDef_354 q i))) =
        ((PolynomialRingsWittNs.mvpolyPolyMvpolyDef_354 q i).map (PolynomialRingsWittNs.matrixDef_676 (polynomialRingsDef_262 𝓜 c n hn j) :
          MvPolynomial (Fin s) (AlgClosureLoc6 p) →+* _)).eval ((Θ j).coeff 0) := by
    intro i j
    obtain ⟨-, -, hfr, -, -⟩ := hM _ _ _ _ _ (h_step_hyp_59862 j) (matrix_linear_exists_lem_288 j).1 (matrix_linear_exists_lem_288 j).2.1 (matrix_linear_exists_lem_288 j).2.2
    have h_mem_hyp_3354 := (hCe _ _ _ _ _ (h_step_hyp_59862 j) (matrix_linear_exists_lem_288 j).1 (matrix_linear_exists_lem_288 j).2.1 (matrix_linear_exists_lem_288 j).2.2).1
    rw [aeval_bind₁]
    have hy : (fun o => aeval (fun f => (v j f).coeff 0) (G o)) =
        fun o => o.elim ((Θ j).coeff 0) fun l => (polynomialRingsDef_262 𝓜 c n hn j l).coeff 0 := by
      funext o
      cases o with
      | none =>
        have := congrArg WittVector.constantCoeff h_mem_hyp_3354
        rw [map_sub] at this
        simpa [G] using this
      | some l => simp [G, hfr l]
    rw [hy, PolynomialRingsWittNs.mvpoly_poly_eq_lem_904]
    rfl
  refine ⟨(PolynomialRingsWittNs.mvpolyPolyMvpolyDef_58 q).length, PolynomialRingsStruct204 𝓜 c n hn, fun i => inferInstance,
    fun i => inferInstance, polynomialRingsDef_262 𝓜 c n hn, Θ, v,
    fun i => bind₁ G ((optionEquivLeft (AlgClosureLoc6 p) (Fin s)).symm (PolynomialRingsWittNs.mvpolyPolyMvpolyDef_354 q i)),
    fun i => ⟨matrix_linear_exists_lem_288 i, ?_, ?_, fun j => ?_⟩, ?_⟩
  · rw [polynomial_rings_eq_lem_4894]; exact inj_prop_lem_88 𝓜 c n hn i
  · refine (PolynomialRingsWittNs.tot_deg_le_of_mvpoly_poly_lem_124 G hG _).trans ?_
    have hsym := PolynomialRingsWittNs.tot_deg_le_of_mvpoly_poly_lem_54 q g (Polynomial.natDegree_map_le.trans hB.2.2.1.1)
      (fun k => by
        rw [h_step_hyp_38540, PolynomialRingsWittNs.mvpolyPolyDef_326, Polynomial.coeff_map]
        exact (PolynomialRingsWittNs.mvpoly_poly_tot_deg_le_lem_82 _ _).trans (hB.2.2.1.2 k).1)
    have hne1 : (optionEquivLeft (AlgClosureLoc6 p) (Fin s)).symm (PolynomialRingsWittNs.mvpolyPolyMvpolyDef_324 q i) ≠ 0 := fun h =>
      (PolynomialRingsWittNs.polynomial_rings_prop_lem_1368 hq i).ne_zero
        ((optionEquivLeft (AlgClosureLoc6 p) (Fin s)).symm.injective (h.trans (map_zero _).symm))
    have hne2 : (optionEquivLeft (AlgClosureLoc6 p) (Fin s)).symm (PolynomialRingsWittNs.mvpolyPolyMvpolyDef_354 q i) ≠ 0 := fun h =>
      (Polynomial.monic_prod_of_monic _ _ fun k _ => PolynomialRingsWittNs.polynomial_rings_prop_lem_1368 hq k).ne_zero
        ((optionEquivLeft (AlgClosureLoc6 p) (Fin s)).symm.injective (h.trans (map_zero _).symm))
    rw [← PolynomialRingsWittNs.polynomial_rings_eq_lem_4806 hq i, map_mul, totalDegree_mul_of_isDomain hne1 hne2] at hsym
    omega
  · rw [zmodDef_48]
    by_cases hij : i = j
    · subst hij
      simp only [iff_true]
      intro h0
      have hu := ((hM _ _ _ _ _ (h_step_hyp_59862 i) (matrix_linear_exists_lem_288 i).1 (matrix_linear_exists_lem_288 i).2.1 (matrix_linear_exists_lem_288 i).2.2).1).map
        WittVector.constantCoeff
      rw [WittVector.constantCoeff_apply, PolynomialRingsWittNs.mvpoly_poly_eq_of_witt_lem_10, ←
          Polynomial.derivative_map,
        ← Polynomial.derivative_map] at hu
      change IsUnit (Polynomial.eval _ (Polynomial.derivative (q.map _))) at hu
      rw [← PolynomialRingsWittNs.polynomial_rings_eq_lem_4806 hq i, Polynomial.map_mul, Polynomial.derivative_mul,
          Polynomial.eval_add,
        Polynomial.eval_mul, Polynomial.eval_mul, h0, h_le_hyp_6660 i, mvpoly_poly_eq_zero_lem_116] at hu
      simp at hu
    · simp only [hij, iff_false, not_not]
      rw [PolynomialRingsWittNs.mvpolyPolyMvpolyDef_354, Polynomial.map_prod, Polynomial.eval_prod]
      refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩) ?_
      rw [h_le_hyp_6660 j]
      exact mvpoly_poly_eq_zero_lem_116 𝓜 c n hn j
  · intro Ω' _ _ T' witt_fld v' h hinj
    have h_step_hyp_6406 : IsMvpolyPolyPropPred66 I (PolynomialRingsWittNs.wittCoeffDef_2 c Ω') :=
      PolynomialRingsWittNs.witt_subspace_prop_of_mvpoly_poly_lem_276 (WittVector.map (algebraMap (AlgClosureLoc6 p) Ω')) hc
    obtain ⟨h_step_hyp_34896, v'', h'', h_step_hyp_28062, hv''⟩ := PolynomialRingsWittNs.deriv_exists_of_mvpoly_poly_lem_14 𝓜 hM hc hn h
    let μ : PolynomialRingsWittNs.PolynomialRingsStruct404 (AlgClosureLoc6 p) s n →ₐ[AlgClosureLoc6 p] Ω' := IsFractionRing.liftAlgHom hinj
    have hμ : ∀ x, μ (algebraMap (PolynomialRingsWittNs.PolynomialRingsStruct60 (AlgClosureLoc6 p) s n) (PolynomialRingsWittNs.PolynomialRingsStruct404 (AlgClosureLoc6 p) s
        n) x) =
        ev (AlgClosureLoc6 p) (fun _ : Fin s => n) T' x := fun x => by
      simp [μ]
    have hβ : (ev (AlgClosureLoc6 p)
        (fun _ : Fin s => n) T').comp (PolynomialRingsWittNs.IsWittSubspaceLtPred (AlgClosureLoc6 p) s n hn) =
            PolynomialRingsWittNs.matrixDef_676 T' :=
      MvPolynomial.algHom_ext fun l => by
        rw [AlgHom.comp_apply, PolynomialRingsWittNs.IsWittSubspaceLtPred, rename_X, PolynomialRingsWittNs.matrixDef_676, aeval_X, ev]
        exact aeval_X _ _
    have h_prod_ne_zero_hyp_6 : (q.map (PolynomialRingsWittNs.matrixDef_676 T' : MvPolynomial (Fin s) (AlgClosureLoc6 p) →+* Ω')).eval
        (witt_fld.coeff 0) =
        0 := by
      have := congrArg (fun x : WittVector p Ω' => x.coeff 0) h.2.1
      simp only [WittVector.zero_coeff] at this
      rw [← this]
      exact (PolynomialRingsWittNs.mvpoly_poly_eq_of_witt_lem_10 c T' witt_fld 𝓜.W).symm
    rw [← PolynomialRingsWittNs.poly_prod_eq_lem_4 hq, Polynomial.map_prod, Polynomial.eval_prod,
      Finset.prod_eq_zero_iff] at h_prod_ne_zero_hyp_6
    obtain ⟨i, -, hi⟩ := h_prod_ne_zero_hyp_6
    have hcomp : (μ : PolynomialRingsWittNs.PolynomialRingsStruct404 (AlgClosureLoc6 p) s n →+* Ω').comp (PolynomialRingsWittNs.IsMvpolyPolyLtPred32 (AlgClosureLoc6 p)
        s n hn) =
        (PolynomialRingsWittNs.matrixDef_676 T' : MvPolynomial (Fin s) (AlgClosureLoc6 p) →+* Ω') := by
      rw [← hβ]
      exact RingHom.ext fun x => hμ _
    have witt_subspace_prop_of_mvpoly_poly_lem_138 : Polynomial.eval₂ (μ : PolynomialRingsWittNs.PolynomialRingsStruct404 (AlgClosureLoc6 p) s n →+* Ω') (witt_fld.coeff 0)
        (PolynomialRingsWittNs.polyMvpolyPolyDef_8 (AlgClosureLoc6 p) s n q hn i) = 0 := by
      rw [PolynomialRingsWittNs.polyMvpolyPolyDef_8, Polynomial.eval₂_map, hcomp, ← Polynomial.eval_map]
      exact hi
    let χ := AdjoinRoot.liftAlgHom (PolynomialRingsWittNs.polyMvpolyPolyDef_8 (AlgClosureLoc6 p) s n q hn i) μ (witt_fld.coeff 0) witt_subspace_prop_of_mvpoly_poly_lem_138
    have h_step_hyp_48270 : ∀ x, χ (polynomialRingsDef_1068 𝓜 c n hn i x) = ev (AlgClosureLoc6 p) (fun _ : Fin s => n) T' x := fun x => by
      rw [← hμ]
      exact AdjoinRoot.lift_of witt_subspace_prop_of_mvpoly_poly_lem_138
    have h_step_hyp_45468 : χ (AdjoinRoot.root _) = witt_fld.coeff 0 := AdjoinRoot.lift_root witt_subspace_prop_of_mvpoly_poly_lem_138
    refine ⟨i, χ, fun f j hj => ?_⟩
    have hP : WittVector.map (χ : PolynomialRingsStruct204 𝓜 c n hn i →+* Ω') ∘
        PolynomialRingsWittNs.wittCoeffDef_2 c (PolynomialRingsStruct204 𝓜 c n hn i) = PolynomialRingsWittNs.wittCoeffDef_2 c Ω' := by
      funext g'
      ext k
      simp [WittVector.map_coeff]
    have hT : WittVector.map (χ : PolynomialRingsStruct204 𝓜 c n hn i →+* Ω') ∘ polynomialRingsDef_262 𝓜 c n hn i =
        PolynomialRingsWittNs.IsWittMvpolyPolyExistsPred40 n T' := by
      funext l
      ext k
      simp only [Function.comp_apply, WittVector.map_coeff, polynomialRingsDef_262, PolynomialRingsWittNs.IsWittMvpolyPolyExistsPred40]
      by_cases hk : k < n
      · simp only [hk, dite_true, ite_true, WittVector.coeff_mk]
        rw [RingHom.coe_coe, h_step_hyp_48270, ev]
        exact aeval_X _ _
      · simp [hk]
    have h_step_hyp_31246 := PolynomialRingsWittNs.polynomial_rings_prop_lem_524 𝓜 (WittVector.map (χ : PolynomialRingsStruct204 𝓜 c n hn i →+* Ω'))
        (matrix_linear_exists_lem_288 i)
    rw [hP, hT] at h_step_hyp_31246
    have : CharP Ω' p := charP_of_injective_ringHom (algebraMap (AlgClosureLoc6 p) Ω').injective p
    have h_witt_hyp_18 : WittVector.map (χ : PolynomialRingsStruct204 𝓜 c n hn i →+* Ω') (Θ i) = h_step_hyp_34896 := by
      refine PolynomialRingsWittNs.polynomial_rings_eq_of_witt_poly_lem (𝓜.W.map (mvpolyPolyDef_56 (PolynomialRingsWittNs.wittCoeffDef_2 c Ω')
          (PolynomialRingsWittNs.IsWittMvpolyPolyExistsPred40 n T'))) ?_ ?_ ?_ ?_
      · rw [Polynomial.eval_map]; exact h''.2.1
      · rw [Polynomial.eval_map]; exact h_step_hyp_31246.2.1
      · rw [WittVector.map_coeff, h_le_hyp_6660 i, h_step_hyp_28062]
        exact h_step_hyp_45468.symm
      · rw [Polynomial.derivative_map, Polynomial.eval_map]
        exact ((hM _ _ _ _ _ h_step_hyp_6406 h''.1 h''.2.1 h''.2.2).1).map WittVector.constantCoeff
    have h_val_hyp_16 : WittVector.map (χ : PolynomialRingsStruct204 𝓜 c n hn i →+* Ω') (v i f) = v'' f := by
      apply h''.1.mul_left_cancel
      rw [h''.2.2 f, ← h_witt_hyp_18]
      exact h_step_hyp_31246.2.2 f
    rw [← hv'' f j hj, ← h_val_hyp_16, WittVector.map_coeff]
    rfl

end ExplicitBounds.PolynomialRingsNs1930.WittSubspaceNs138
