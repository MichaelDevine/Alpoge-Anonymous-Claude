import Mathlib
import Proofs.ArtinGalois.ArtinGaloisNs618ArtinGaloisIff
import Proofs.ArtinGalois.MatrixLinearNs1854ArtinGaloisNe
import Proofs.ArtinGalois.AbelianHeightsNs494PolynomialRingsNs1248

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AbelianHeightsNs494.ArtinGaloisNs894

open Filter Topology PolynomialRingsNs360 AbelianHeightsNs446
open TensorLiouvilleNs66.Z (hyp)
open PolynomialRingsNs1492 (mvpolyPolyIdealDef_142 matrix_linear_le_lem_32 artinGaloisDef_1206 matrix_linear_le_lem_12 primeDef_4)

noncomputable section

theorem artin_galois_eq_lem_4738 {C F ι : Type} [Field C] [Field F] [Algebra C F] [Finite ι] (x : ι → F) :
    ((mvpolyPolyIdealDef_142 C x : ℕ) : ℕ∞) = TensorLiouvilleNs66.artinGaloisDef_56 C (Set.range x) :=
  ENat.natCast_toNat (ne_top_of_le_ne_top (Set.finite_range x).encard_lt_top.ne
    ((AlgebraicIndependent.matroid C F).eRk_le_encard _))

theorem artin_galois_le_lem_2846 {C F ι κ : Type} [Field C] [Field F] [Algebra C F] [Finite ι] [Finite κ] (c : κ → F)
    (P : ι → F) (h : ∀ l, IsAlgebraic (IntermediateField.adjoin C (Set.range P)) (c l)) : mvpolyPolyIdealDef_142 C c ≤ mvpolyPolyIdealDef_142 C P := by
  have h1 := TensorLiouvilleNs66.S.ArtinGaloisNs618.artin_galois_subset_lem_48 C F (Set.range c) (Set.range P) (by rintro _ ⟨l, rfl⟩; exact h l)
  have h2 : ((mvpolyPolyIdealDef_142 C c : ℕ) : ℕ∞) ≤ (mvpolyPolyIdealDef_142 C P : ℕ) := by
    rw [artin_galois_eq_lem_4738, artin_galois_eq_lem_4738, ← h1]
    exact (AlgebraicIndependent.matroid C F).eRk_mono Set.subset_union_left
  exact_mod_cast h2

theorem artin_galois_prop_lem_440 {C F : Type} [Field C] [Field F] [Algebra C F] {K : IntermediateField C F} {u : F}
    (h : u ∈ K) : IsAlgebraic K u := isAlgebraic_algebraMap (⟨u, h⟩ : K)

theorem artin_galois_le_lem_1782 {C F ι : Type} [Field C] [Field F] [Algebra C F] (P : ι → F) (i : ι) :
    P i ∈ IntermediateField.adjoin C (Set.range P) := IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩

theorem artin_galois_iff_lem_438 {F : Type} (f g : ℕ → F) :
    (Germ.ofFun f : TensorLiouvilleNs66.Z.CoreArithmeticNs212 F) = Germ.ofFun g ↔ ∀ᶠ m in hyp, f m = g m := Germ.coe_eq

theorem artin_galois_iff_lem_368 {F : Type} [Field F] (f : ℕ → F) :
    (Germ.ofFun f : TensorLiouvilleNs66.Z.CoreArithmeticNs212 F) = 0 ↔ ∀ᶠ m in hyp, f m = 0 := artin_galois_iff_lem_438 f fun _ => 0

theorem mvpoly_poly_eq_lem_446 {R F ι : Type} [CommRing R] [Field F] [Algebra R F] [Algebra R (TensorLiouvilleNs66.Z.CoreArithmeticNs212 F)]
    [Subsingleton (R →+* TensorLiouvilleNs66.Z.CoreArithmeticNs212 F)] (v : ℕ → ι → F) (G : MvPolynomial ι R) :
    MvPolynomial.aeval (matrix_linear_le_lem_32 v) G = Germ.ofFun fun m => MvPolynomial.aeval (v m) G :=
  DFunLike.congr_fun (MvPolynomial.ringHom_ext' (f := (MvPolynomial.aeval (matrix_linear_le_lem_32 v)).toRingHom)
    (g := (Germ.coeRingHom hyp).comp (Pi.ringHom fun m => (MvPolynomial.aeval (v m)).toRingHom))
    (Subsingleton.elim _ _) fun i => (MvPolynomial.aeval_X _ _).trans
      (congrArg Germ.ofFun (funext fun m => (MvPolynomial.aeval_X (v m) i).symm))) G

theorem artin_galois_le_of_mvpoly_poly_lem_8 {F F' ι : Type} [Field F] [Field F'] [CharZero F] [CharZero F'] [Fintype ι]
    (v : ℕ → ι → F) (w : ℕ → ι → F') (h : ∀ G : MvPolynomial ι ℚ,
      (∀ᶠ m in hyp, MvPolynomial.aeval (v m) G = 0) → ∀ᶠ m in hyp, MvPolynomial.aeval (w m) G = 0) :
    mvpolyPolyIdealDef_142 ℚ (matrix_linear_le_lem_32 w) ≤ mvpolyPolyIdealDef_142 ℚ (matrix_linear_le_lem_32 v) :=
  PolynomialRingsNs1492.MatrixLinearNs1854.core_arithmetic_eq_lem_12466.1 ℚ _ _ ι _ _ fun G hG => by
    rw [mvpoly_poly_eq_lem_446, artin_galois_iff_lem_368] at hG ⊢
    exact h G hG

theorem artin_galois_eq_lem_6284 {F F' ι : Type} [Field F] [Field F'] [CharZero F] [CharZero F'] [Fintype ι]
    (v : ℕ → ι → F) (w : ℕ → ι → F') (φ : ℕ → F →+* F') (h : ∀ᶠ m in hyp, ∀ i, w m i = φ m (v m i)) :
    mvpolyPolyIdealDef_142 ℚ (matrix_linear_le_lem_32 w) = mvpolyPolyIdealDef_142 ℚ (matrix_linear_le_lem_32 v) := by
  have h1 : ∀ᶠ m in hyp, ∀ G : MvPolynomial ι ℚ,
      MvPolynomial.aeval (w m) G = φ m (MvPolynomial.aeval (v m) G) := h.mono fun m hm G => by
    rw [funext hm]; exact (MvPolynomial.comp_aeval_apply (f := v m) (φ m).toRatAlgHom G).symm
  exact le_antisymm (artin_galois_le_of_mvpoly_poly_lem_8 v w fun G hG => (hG.and h1).mono fun m hm => by rw [hm.2, hm.1, map_zero])
    (artin_galois_le_of_mvpoly_poly_lem_8 w v fun G hG => (hG.and h1).mono fun m hm => (map_eq_zero (φ m)).mp (hm.2 G ▸ hm.1))

theorem artin_galois_exists_lem_650 (C : Type) {F : Type} [Field C] [Field F] [Algebra C F] (p : Empty → F) : mvpolyPolyIdealDef_142 C p = 0 := by
  simp [mvpolyPolyIdealDef_142, TensorLiouvilleNs66.artinGaloisDef_56, Set.range_eq_empty]

theorem artin_galois_le_lem_554 {C F ι κ : Type} [Field C] [Field F] [CharZero C] [CharZero F] [Algebra C F] [Fintype ι]
    [Fintype κ] (P : ι → F) (c : κ → F) (h1 : ∀ l, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range P)) (c l))
    (h2 : ∀ l, ∃ u : C, algebraMap C F u = c l) : mvpolyPolyIdealDef_142 C P + mvpolyPolyIdealDef_142 ℚ c ≤ mvpolyPolyIdealDef_142 ℚ P := by
  classical
  have h3 : PolynomialRingsNs1492.tensorPower (fun l => Pi.single (Sum.inr l) 1) (Sum.elim P c) = c := funext fun l => by
    unfold PolynomialRingsNs1492.tensorPower PolynomialRingsNs1492.mvpolyPolySumDef_62
    rw [Finset.prod_eq_single (Sum.inr l) (fun j _ h => by simp [h]) (by simp)]; simp
  have h4 := PolynomialRingsNs1492.MatrixLinearNs1854.core_arithmetic_eq_lem_12466.2.2.1 C F (ι ⊕ κ) κ Empty Empty.elim (Sum.elim P c)
    (fun l => Pi.single (Sum.inr l) 1) (fun l => by
      obtain ⟨u, hu⟩ := h2 l
      rw [h3, ← hu]; exact IntermediateField.algebraMap_mem _ _)
  have core_arithmetic_eq_lem_23628 : mvpolyPolyIdealDef_142 ℚ (Sum.elim P c) ≤ mvpolyPolyIdealDef_142 ℚ P := artin_galois_le_lem_2846 _ _ (Sum.rec (fun i => artin_galois_prop_lem_440 (artin_galois_le_lem_1782 P i)) h1)
  have h7 : mvpolyPolyIdealDef_142 C P ≤ mvpolyPolyIdealDef_142 C (Sum.elim Empty.elim (Sum.elim P c)) := artin_galois_le_lem_2846 _ _
    fun i => artin_galois_prop_lem_440 (artin_galois_le_lem_1782 (Sum.elim Empty.elim (Sum.elim P c)) (Sum.inr (Sum.inl i)))
  rw [h3, artin_galois_exists_lem_650] at h4
  omega

variable {E : AbelianHeightsStruct160} {s : ℕ} {κ : Fin s → ℂ}

theorem artin_galois_prop_lem_1982 (ac : IsPolynomialRingsExistsPred286 E κ) (F : Subfield ℂ) (hF : ∀ i, κ i ∈ F) {ι : Type} [Fintype ι] (a : ι → PolynomialRingsNs1248 E)
    {P : ι → MatrixLinearNs1090 E} (hP : ∀ i, IsArtinGaloisMemPred6 F (P i)) : IsArtinGaloisMemPred6 F (sum_eq_lem_42 a P) :=
  Finset.sum_induction _ (IsArtinGaloisMemPred6 F) (fun u v hu core_arithmetic_eq_lem_15176 => ((ac.2.2.1 F hF u v 0).2.1 hu).2 core_arithmetic_eq_lem_15176)
    (ac.2.2.1 F hF 0 0 0).1 fun i _ => ((ac.2.2.1 F hF (P i) 0 (a i)).2.1 (hP i)).1

theorem artin_galois_eq_lem_7528 (σ : MatrixLinearNs1222 κ) (i : Fin s) : σ.toAlgHom.toRingHom (κ i) = κ i :=
  σ.commutes ⟨κ i, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩

theorem artin_galois_eq_lem_4318 (ac : IsPolynomialRingsExistsPred286 E κ) (σ : MatrixLinearNs1222 κ) {ι : Type} (P : ι → MatrixLinearNs1090 E) (i : ι ⊕ ι) :
    co (core_arithmetic_eq_lem_24108 σ P) i = σ.toAlgHom.toRingHom (co P i) := by
  rcases i with i | i
  exacts [(ac.1 _ (artin_galois_eq_lem_7528 σ) (P i) 0 0).2.1, (ac.1 _ (artin_galois_eq_lem_7528 σ) (P i) 0 0).2.2.1]

theorem artin_galois_eq_lem_2222 {ι : Type} [Fintype ι] [DecidableEq ι] (P : ι → MatrixLinearNs1090 E) (i : ι) :
    sum_eq_lem_42 (Pi.single i 1) P = P i := by
  unfold sum_eq_lem_42
  rw [Finset.sum_eq_single i (fun j _ h => by simp [h]) (by simp), Pi.single_eq_same, one_smul]

theorem submodule_sum_eq_lem_2 {ι : Type} [Fintype ι] (a : ι → PolynomialRingsNs1248 E) (z : ι → ℂ) :
    sum_eq_lem_42 a (fun i => (Submodule.Quotient.mk (z i) : MatrixLinearNs1090 E)) = Submodule.Quotient.mk (∑ i, (a i : ℂ) * z i) :=
  (map_sum (submoduleDef_70 E).mkQ (fun i => a i • z i) Finset.univ).symm

theorem core_arithmetic_le_lem_2348 {n : ℕ} {A B : Submodule (PolynomialRingsNs1248 E) (Fin n → PolynomialRingsNs1248 E)} (polynomial_rings_eq_lem_4406 : SchemesCurvesNs650 E) (h : A ≤ B) : finrankSubmoduleSubmoduleDef_2 A ≤ finrankSubmoduleSubmoduleDef_2 B :=
  (polynomial_rings_eq_lem_4406.1 (Fin n) B A).2.2.2.2.1 fun a ha => ⟨1, one_ne_zero, by rw [one_smul]; exact h ha⟩

theorem artin_galois_eq_lem_1174 : ∀ E {s} (κ : Fin s → ℂ), Base E κ → CoreArithmeticNs180 E κ → ArtinGaloisStruct376 E → PolynomialRingsNs1868 E κ := by
  rintro E s κ bs log_sum_prod_exists_lem wz n P0 polynomial_rings_eq_lem_496 ⟨σ, η, hG, hO⟩
  have hb := (log_sum_prod_exists_lem.1 n P0 polynomial_rings_eq_lem_496).1 σ
  have t1 : artinGaloisDef_952 η ≤ artinGaloisDef_952 fun m => core_arithmetic_eq_lem_24108 (σ m) (P0 m) := (artin_galois_le_of_mvpoly_poly_lem_8 _ _ hG).trans (artin_galois_eq_lem_6284 (fun m => co (P0 m))
    (fun m => co (core_arithmetic_eq_lem_24108 (σ m) (P0 m))) (fun m => (σ m).toAlgHom.toRingHom)
    (.of_forall fun m => artin_galois_eq_lem_4318 bs.act (σ m) (P0 m))).ge
  obtain ⟨P, hP⟩ : ∃ P, P = fun m => core_arithmetic_eq_lem_24108 (σ m) (P0 m) := ⟨_, rfl⟩
  replace hO : ∀ᶠ m in hyp, IsMvpolyPolyEqZeroPred24 (P m) (η m) := by rw [hP]; exact hO
  rw [← hP] at hb t1
  obtain ⟨b, hi, hs, -⟩ := (bs.polynomial_rings_eq_lem_4406.1 (Fin n) (IsSubmoduleAbsEventuallyPred η) ⊥).2.1
  obtain ⟨-, h1, -, h2⟩ := (bs.act.2.2.2.1 (Fin n)).2 η
  have t2 : artinGaloisDef_952 (fun m => artinGaloisDef_1316 b (η m)) = artinGaloisDef_952 fun m => artinGaloisDef_1316 b (P m) :=
    artin_galois_eq_lem_6284 _ _ (fun _ => RingHom.id ℂ) ((h2.and hO).mono fun m hm =>
      congrFun (congrArg co (funext fun l => hm.2.2.2 _ (hm.1 (hs l)))))
  have matrix_linear_le_lem_2088 : artinGaloisDef_1206 AlgebraicNumbers (fun m => co (η m)) + artinGaloisDef_952 (fun m => artinGaloisDef_1316 b (η m)) ≤ artinGaloisDef_952 η := by
    let _ := PolynomialRingsNs1492.artinGaloisDef_708 AlgebraicNumbers ℂ
    refine artin_galois_le_lem_554 (C := TensorLiouvilleNs66.Z.CoreArithmeticNs212 AlgebraicNumbers) _ _ (fun l => ?_) fun l => ?_
    · obtain ⟨θ, hat, h3, h4⟩ := bs.hat
      let F := (algebraicClosure (IntermediateField.adjoin ℚ (Set.range (matrix_linear_le_lem_32 fun m => co (η m))))
        (TensorLiouvilleNs66.Z.CoreArithmeticNs212 ℂ)).toSubfield.map θ.toRingHom
      have h5 : ∀ l, IsArtinGaloisMemPred6 F (hat fun m => sum_eq_lem_42 (b l) (η m)) := fun l => by
        have core_arithmetic_eq_lem_23628 := artin_galois_prop_lem_1982 bs.act F (fun i => ⟨TensorLiouvilleNs66.Z.artinGaloisDef_494 (κ i), mem_algebraicClosure_iff.2
          (((bs.ackermannBound.1 i).algHom TensorLiouvilleNs66.Z.artinGaloisDef_494.toRatAlgHom).tower_top _), h3 _ (bs.ackermannBound.1 i)⟩) (b l)
          (P := fun i => hat fun m => η m i) fun i =>
          ⟨⟨_, mem_algebraicClosure_iff.2 (artin_galois_prop_lem_440 (artin_galois_le_lem_1782 _ (Sum.inl i))), (h4 _).2.1.symm⟩,
            ⟨_, mem_algebraicClosure_iff.2 (artin_galois_prop_lem_440 (artin_galois_le_lem_1782 _ (Sum.inr i))), (h4 _).2.2.symm⟩⟩
        simp only [sum_eq_lem_42, ← map_smul, ← map_sum] at core_arithmetic_eq_lem_23628
        rwa [show (fun m => sum_eq_lem_42 (b l) (η m)) = ∑ i, b l i • fun m => η m i from
          funext fun m => by rw [Finset.sum_apply]; rfl]
      rcases l with l | l
      · obtain ⟨u, hu, e⟩ := (h5 l).1
        obtain rfl := θ.injective (e.trans (h4 _).2.1)
        exact mem_algebraicClosure_iff.1 hu
      · obtain ⟨u, hu, e⟩ := (h5 l).2
        obtain rfl := θ.injective (e.trans (h4 _).2.2)
        exact mem_algebraicClosure_iff.1 hu
    · have h3 : ∀ᶠ m in hyp, ∃ u : AlgebraicNumbers, algebraMap AlgebraicNumbers ℂ u = co (artinGaloisDef_1316 b (η m)) l := by
        rcases l with l | l
        · exact ((h1 _).1 (hs l)).mono fun m hm => ⟨⟨_, mem_algebraicClosure_iff.2 hm.1⟩, rfl⟩
        · exact ((h1 _).1 (hs l)).mono fun m hm => ⟨⟨_, mem_algebraicClosure_iff.2 hm.2⟩, rfl⟩
      obtain ⟨u, hu⟩ := h3.choice
      exact ⟨Germ.ofFun u, (artin_galois_iff_lem_438 _ _).mpr hu⟩
  have matrix_linear_eq_lem_12402 : finrankSubmoduleSubmoduleDef_2 (IsSubmoduleAbsEventuallyPred η) < n := (h2.and hO).exists.elim fun m hm => (core_arithmetic_le_lem_2348 bs.polynomial_rings_eq_lem_4406 hm.1).trans_lt hm.2.1
  obtain ⟨m, ⟨⟨e2, matrix_linear_eq_lem_9940⟩, matrix_linear_eq_lem_662⟩, matrix_linear_eq_lem_8308⟩ := (((h2.and hO).and (wz _ η)).and (hb.2.2.2 _ b matrix_linear_eq_lem_12402 hi)).exists
  have matrix_linear_prop_lem_1706 := (core_arithmetic_le_lem_2348 bs.polynomial_rings_eq_lem_4406 (sup_le_sup_right ((Submodule.span_le.mpr
    (Set.range_subset_iff.mpr hs)).trans e2) (MatrixLinearNs596 (P m)))).trans matrix_linear_eq_lem_9940.2.1
  omega

end

end AbelianHeightsNs494.ArtinGaloisNs894
