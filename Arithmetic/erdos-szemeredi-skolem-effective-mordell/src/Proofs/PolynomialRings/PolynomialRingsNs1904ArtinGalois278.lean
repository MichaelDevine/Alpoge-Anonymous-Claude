module
public import Proofs.WittSubspace.PolynomialRingsNs1904PolynomialRingsNs958
public import Proofs.PolynomialRings.AbelianHeightsSumMemMvpoly
public import Proofs.CombinatoricsGraph.EffectiveFormMvpolyPolySuppPart2

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights.PolynomialRingsNs1904

open MvPolynomial Arithmetic2.V.EffectiveForm Arithmetic2.ArtinGaloisNs1256 Arithmetic2.MatrixLinearNs88 Arithmetic2.PolynomialRingsNs260 Arithmetic2.AbelianHeights Fintype
open scoped Nat

variable {g : ℕ}

private theorem artin_galois_prop_lem_278 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {a b : ℕ} (hab : a ≤ b)
    (h : AlgOfSize a y x) : AlgOfSize b y x := by
  obtain ⟨P, hP, hb, hx⟩ := h
  exact ⟨P, hP, (combinatorics_graph_eq_lem_6106 (Option τ) (Option τ) a b P P).1 hab hb, hx⟩

private theorem combinatorics_graph_le_lem_1332 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (b : ℕ) : b ≤ G b :=
  le_trans (by omega) ((Nat.le_self_pow (by omega) (b + 2)).trans (hG.2 b))

private theorem abs_le_lem_1902 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (b : ℕ) : ∀ n, b ≤ G^[n] b
  | 0 => le_rfl
  | n + 1 => by
    rw [Function.iterate_succ_apply']
    exact (abs_le_lem_1902 hG b n).trans (combinatorics_graph_le_lem_1332 hG _)

private theorem polynomial_rings_le_lem_778 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) {i j : ℕ} (hij : i ≤ j) (b : ℕ) :
    G^[i] b ≤ G^[j] b := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [Function.iterate_add_apply]
  exact (hG.1.iterate i) (abs_le_lem_1902 hG b k)

private theorem polynomial_rings_mem_of_mvpoly_poly_lem_66 {K ι : Type} [CommRing K] (S : Subring K) (v : ι → K) (core_arithmetic_eq_lem_15176 : ∀ l, v l ∈ S)
    (P : MvPolynomial ι ℤ) : aeval v P ∈ S := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add]; exact S.add_mem hp hq
  | mul_X p l hp => simpa using S.mul_mem hp (core_arithmetic_eq_lem_15176 l)

theorem polynomial_rings_prop_of_mvpoly_poly_lem_114 {R K Λ ι κ : Type} [CommRing R] [Field K] [CharZero K] [Algebra R K] [Fintype Λ] [Fintype ι] [Fintype κ]
    (hinj : Function.Injective (algebraMap R K)) (w : Λ → R)
    (hw : Function.Surjective (aeval w : MvPolynomial Λ ℤ →ₐ[ℤ] R)) (y : ι → K) (hy : ∀ a, y a ≠ 0)
    {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (hA : IsWittSubspaceEqPred448 G) {s : ℕ}
    (log_height_finrank_log_le_lem_8 : WittSubspaceStruct272 s (Sum.elim (fun l => algebraMap R K (w l)) y)) (hκ : Fintype.card κ ≤ s)
    (H : κ → MvPolynomial Λ ℤ) (hH : ∀ i, Bounded2 s (H i)) (h_ne_zero_hyp_280 : ∀ i, aeval w (H i) ≠ 0)
    {N : ℕ} (val_fld_4070 : 0 < N) (hN : (G^[10] s)! ∣ N) (D : κ → R) (hD : ∀ i, D i = (N : R) * aeval w (H i))
    (hV : IsWittSubspaceNeZeroPred8 G) [LinearOrder ι] (hg : ∀ i, IsMvpolyPolyIdealEqZeroPred10 (matrixLinearDef_4 K (D i)) y)
    (polynomial_rings_eq_of_mvpoly_poly_lem_560 : ∀ i, IsWittSubspaceEqPred300 (matrixLinearDef_4 K (D i)) y) (i : κ) (B' : Type) [CommRing B'] [Algebra (matrixLinearDef_4 K (D i)) B']
    (q m : ℕ) (hm : G^[20] s ≤ m) :
    MatrixLinearNs8.WittSubspaceVanishingNs2 (MatrixLinearNs8.mvpolyPolyMvpolyDef_116 (RingHom.ker (aeval (R := matrixLinearDef_4 K (D i)) y)) (Unit →₀ B'))
      (MatrixLinearNs8.mvpolyPolySubmoduleDef_4 (RingHom.ker (aeval (R := matrixLinearDef_4 K (D i)) y)) (Unit →₀ B')) q m := by
  classical
  obtain ⟨τ, _, y₀, hind, hτ, h_mem_hyp_3262, hsize⟩ := log_height_finrank_log_le_lem_8
  set E : ArtinGaloisNs758 := ArtinGaloisNs758.mk K τ y₀ hind with hE
  set h : K := algebraMap R K (aeval w (H i)) with hh
  let w' : Option Λ → K := fun o => o.elim h⁻¹ fun l => algebraMap R K (w l)
  have mvpoly_poly_coeff_eq_lem_106 : ∀ P : MvPolynomial Λ ℤ, algebraMap R K (aeval w P) = aeval (fun l => algebraMap R K (w l)) P := by
    intro P
    induction P using MvPolynomial.induction_on <;> simp_all
  have infPlaceFinPlaceDiscrDef : h ≠ 0 := (map_ne_zero_iff _ hinj).2 (h_ne_zero_hyp_280 i)
  have hd : algebraMap R K (D i) = (N : K) * h := by rw [hD i, map_mul, map_natCast]
  have hsub : (matrixLinearDef_4 K (D i)).toSubring = mvpolyPolyIdealDef_44 N w' := by
    apply le_antisymm
    · change (Algebra.adjoin R {(algebraMap R K (D i))⁻¹}).toSubring ≤ _
      rw [Algebra.adjoin_eq_ring_closure, Subring.closure_le]
      rintro x (⟨r, rfl⟩ | hx)
      · obtain ⟨P, rfl⟩ := hw r
        rw [mvpoly_poly_coeff_eq_lem_106]
        exact polynomial_rings_mem_of_mvpoly_poly_lem_66 _ _
          (fun l => Subring.subset_closure (Set.mem_insert_of_mem _
            (show algebraMap R K (w l) ∈ Set.range w' from ⟨some l, rfl⟩))) P
      · rw [Set.mem_singleton_iff] at hx
        rw [hx, hd, mul_inv]
        exact Subring.mul_mem _ (Subring.subset_closure (Set.mem_insert _ _))
          (Subring.subset_closure (Set.mem_insert_of_mem _ (show h⁻¹ ∈ Set.range w' from ⟨none, rfl⟩)))
    · rw [mvpolyPolyIdealDef_44, Subring.closure_le]
      rintro x (rfl | ⟨o, rfl⟩)
      · have hx : (N : K)⁻¹ = h * (algebraMap R K (D i))⁻¹ := by
          rw [hd]
          field_simp
        rw [SetLike.mem_coe, Subalgebra.mem_toSubring, hx]
        exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) (Algebra.subset_adjoin rfl)
      · rw [SetLike.mem_coe, Subalgebra.mem_toSubring]
        cases o with
        | none =>
          have hx : h⁻¹ = (N : K) * (algebraMap R K (D i))⁻¹ := by
            rw [hd, mul_inv, ← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.2 val_fld_4070.ne'), one_mul]
          change h⁻¹ ∈ _
          rw [hx]
          exact Subalgebra.mul_mem _ (Subalgebra.natCast_mem _ N) (Algebra.subset_adjoin rfl)
        | some l => exact Subalgebra.algebraMap_mem _ (w l)
  have hs1 : s + 1 ≤ G s := le_trans (by omega) ((Nat.le_self_pow (by omega) (s + 2)).trans (hG.2 s))
  have hcard := h_mem_hyp_3262
  rw [Fintype.card_sum] at hcard
  have hw' : E.ConvexMeasureNs1988 (G s) w' := by
    refine ⟨hτ.trans (combinatorics_graph_le_lem_1332 hG s), ?_, fun o => ?_⟩
    · rw [Fintype.card_option]
      omega
    · cases o with
      | none =>
        refine (hA.1.1.2.1 E s Λ).1 (fun l => algebraMap R K (w l)) h⁻¹ (fun l => hsize (.inl l))
          ⟨1, H i, ?_, hH i, ?_, ?_⟩
        · simpa using (combinatorics_graph_eq_lem_6106 Λ Λ s s 0 0).2.2.2.1 1 (by simp [Nat.one_le_two_pow])
        · rw [← mvpoly_poly_coeff_eq_lem_106]
          exact infPlaceFinPlaceDiscrDef
        · rw [← mvpoly_poly_coeff_eq_lem_106, map_one, ← hh, mul_inv_cancel₀ infPlaceFinPlaceDiscrDef]
      | some l => exact artin_galois_prop_lem_278 (combinatorics_graph_le_lem_1332 hG s) (hsize (.inl l))
  have hy' : E.ConvexMeasureNs1988 (G s) y :=
    ⟨hτ.trans (combinatorics_graph_le_lem_1332 hG s), by omega, fun a => artin_galois_prop_lem_278 (combinatorics_graph_le_lem_1332 hG s) (hsize (.inr a))⟩
  have h_dvd_hyp_186 : (G (G s))! ∣ N :=
    (Nat.factorial_dvd_factorial (polynomial_rings_le_lem_778 hG (by norm_num : 2 ≤ 10) s)).trans hN
  have key : ∀ T : Subring K, T = mvpolyPolyIdealDef_44 N w' →
      (∀ F ∈ RingHom.ker (aeval (R := T) y), ∀ m, homogeneousComponent m F ∈ RingHom.ker (aeval (R := T) y)) →
      (∀ a, Module.Flat T (Localization.Away (Ideal.Quotient.mk (RingHom.ker (aeval (R := T) y)) (X a)))) →
      ∀ (B' : Type) [CommRing B'] [Algebra T B'] (q m : ℕ), G (G s) ≤ m →
        MatrixLinearNs8.WittSubspaceVanishingNs2 (MatrixLinearNs8.mvpolyPolyMvpolyDef_116 (RingHom.ker (aeval (R := T) y)) (Unit →₀ B'))
          (MatrixLinearNs8.mvpolyPolySubmoduleDef_4 (RingHom.ker (aeval (R := T) y)) (Unit →₀ B')) q m := by
    rintro T rfl hhom matrix_linear_exists_of_mvpoly_poly_lem_80 B' _ _ q m hm
    exact hV E (G s) (Option Λ) ι w' y N hw' hy' val_fld_4070.ne' h_dvd_hyp_186 hhom matrix_linear_exists_of_mvpoly_poly_lem_80 B' Unit q m hm
  exact key (matrixLinearDef_4 K (D i)).toSubring hsub
    (fun F hF m => by
      rw [RingHom.mem_ker] at hF ⊢
      exact hg i F hF m)
    (fun c => ideal_prop_lem_74 hy (hg i) c (polynomial_rings_eq_of_mvpoly_poly_lem_560 i c)) B' q m
    ((polynomial_rings_le_lem_778 hG (by norm_num : 2 ≤ 20) s).trans hm)

end Arithmetic2.AbelianHeights.PolynomialRingsNs1904
