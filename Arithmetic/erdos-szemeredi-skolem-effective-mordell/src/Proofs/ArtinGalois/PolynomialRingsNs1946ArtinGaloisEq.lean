module

public import Proofs.PolynomialRings.PolynomialRingsNs1946PolynomialRingsNe
public import Proofs.PolynomialRings.PolynomialRingsNs1946MatrixLinearEq
public import Proofs.PolynomialRings.PolynomialRingsNs1946PolyCoeffEq
public import Proofs.ArtinGalois.PolynomialRingsNs1946ArtinGaloisEqPart2
public import Proofs.ArtinGalois.PolynomialRingsNs1946MvpolyPolySupp
public import Proofs.ArtinGalois.ArtinGaloisNs1256PolynomialRingsMvpoly
public import Mathlib.FieldTheory.RatFunc.AsPolynomial

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights.MatrixLinearNs2836.PolynomialRingsNs1946

open MvPolynomial Arithmetic2.V.EffectiveForm Arithmetic2.ArtinGaloisNs1256 Fintype

namespace ArtinGaloisNs716

theorem artin_galois_eq_lem_6694 {τ K L : Type} [CommRing K] [CommRing L] [Algebra K L] {y : τ → K} {x : K}
    {g : ℕ} (Z : L) (hx : AlgOfSize g y x) :
    AlgOfSize g (fun o : Option τ => o.elim Z fun i => algebraMap K L (y i)) (algebraMap K L x) := by
  obtain ⟨H, hH, hb, core_arithmetic_eq_lem_15176⟩ := hx
  refine ⟨rename (Option.map some) H, fun h => hH ?_, (combinatorics_graph_eq_lem_6106 _ _ g g H H).2.2.2.2.2.2.2.2.2.1 hb _, ?_⟩
  · exact rename_injective _ (Option.map_injective (Option.some_injective _)) (by simpa using h)
  · rw [aeval_rename]
    have hc : ((fun o : Option (Option τ) => o.elim (algebraMap K L x) fun o =>
        o.elim Z fun i => algebraMap K L (y i)) ∘ Option.map some) =
        (algebraMap K L) ∘ (fun o : Option τ => o.elim x y) := by
      funext o; cases o <;> rfl
    rw [hc]
    have h1 := MvPolynomial.eval₂_comp_left (algebraMap K L) (algebraMap ℤ K) (fun o : Option τ => o.elim x y) H
    have h2 : (algebraMap K L).comp (algebraMap ℤ K) = algebraMap ℤ L := RingHom.ext_int _ _
    rw [h2] at h1
    change eval₂ (algebraMap ℤ L) _ H = 0
    rw [← h1]
    change algebraMap K L (aeval (fun o : Option τ => o.elim x y) H) = 0
    rw [core_arithmetic_eq_lem_15176, map_zero]

theorem artin_galois_prop_of_mvpoly_poly_lem_284 {L : Type} [Field L] [CharZero L] {r : ℕ} (t : Fin r → L)
    (W : Polynomial (MvPolynomial (Fin r) ℤ)) (hW : W.Monic) (z : L) (hz : W.eval₂ (aeval t).toRingHom z = 0) :
    IsIntegral (Algebra.adjoin (gen (Empty.elim : Empty → L)) (Set.range t)) z := by
  let S := Algebra.adjoin (gen (Empty.elim : Empty → L)) (Set.range t)
  let φ : MvPolynomial (Fin r) ℤ →+* S :=
    (aeval fun j => (⟨t j, Algebra.subset_adjoin ⟨j, rfl⟩⟩ : S)).toRingHom
  have hφ : (algebraMap S L).comp φ = (aeval t).toRingHom := MvPolynomial.ringHom_ext (fun _ => by simp)
    (fun j => by simp [φ])
  refine ⟨W.map φ, hW.map φ, ?_⟩
  rw [Polynomial.eval₂_map, hφ, hz]

theorem artin_galois_prop_of_mvpoly_poly_lem_342 {G : ℕ → ℕ} (h_step_hyp_56674 : PolynomialRingsNs10.WittSubspaceNs60 G) (E : ArtinGaloisNs758) {ι : Type} (v : ι → E.K) {g : ℕ}
    (core_arithmetic_eq_lem_15176 : ∀ o, AlgOfSize g E.y (v o)) (p : MvPolynomial ι ℤ) (hp : Bounded2 g p) :
    AlgOfSize (G g) E.y (aeval v p) := by
  refine (h_step_hyp_56674 E g ι).1 v _ core_arithmetic_eq_lem_15176 ⟨p, 1, hp, ?_, by simp, by simp⟩
  simpa using mvpoly_poly_eq_lem_2534 (σ := ι) (g := g) 1 (by simp [Nat.one_le_two_pow])

theorem artin_galois_prop_lem_1868 (hA : IsPolynomialRingsNeZeroPred38) (hB : PolynomialRingsNs1398) (hC : MvpolyPolyCoeffStruct4)
    (hD : IsMvpolyPolyIffPred20) {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (hT : Arithmetic2.AbelianHeights.MatrixLinearNs2836.PolynomialRingsNs54 G) (E : ArtinGaloisNs758) (s ρ : ℕ)
    {ι α β : Type} [Fintype ι] [Fintype α] [Fintype β] [Nonempty E.τ] (w : ι → E.K) (θ : α → ι) (u : β → ι)
    (T : E.τ → α) (hw : E.ConvexMeasureNs1988 s w) (hcard : card α + card β + ρ ≤ s) (h_step_hyp_27948 : w ∘ θ ∘ T = E.y)
    (matrix_linear_le_lem_796 : ∃ a, w (θ a) = 1) (hu : w ∘ u ≠ 0) (L : Type) [Field L] [CharZero L] [Algebra E.K L] (Z : L)
    (IsConvexMeasureExistsPred82 : Transcendental E.K Z) : ∃ n, Nonempty (Cone (G^[99 ^ 2] s) ρ w θ u Z n) := by
  classical
  obtain ⟨a₀, ha₀⟩ := matrix_linear_le_lem_796
  obtain ⟨⟨⟨-, h_step_hyp_56674, -, prop_fld_2140, h_step_hyp_23118, -, -, -, -, -, hInt, -⟩, -⟩, -, -, h_le_hyp_12420, hPL, -⟩ := id hT
  obtain ⟨i₀, hi₀⟩ : ∃ i, w (u i) ≠ 0 := by
    by_contra h; push_neg at h; exact hu (funext h)
  obtain ⟨hind, hbasis⟩ := hA E L Z IsConvexMeasureExistsPred82
  let E' : ArtinGaloisNs758 := ArtinGaloisNs758.mk L (Option E.τ) (fun o => o.elim Z fun i => algebraMap E.K L (E.y i)) hind
  set lt : Option ι → L := IsCardAbsSumLePred2 Z w with hlt
  have hs1 : 1 ≤ s := by have := Fintype.card_pos_iff.mpr ⟨a₀⟩; omega
  have h_step_hyp_62560 : ∀ o, AlgOfSize s E'.y (lt o) := by
    rintro (_ | l)
    · exact artin_galois_prop_lem_3028 hs1 (mvpoly_poly_ne_lem_8 E'.y none)
    · exact artin_galois_eq_lem_6694 Z (hw.2.2 l)
  have hX1 : ∀ o : Option ι, Bounded2 1 (X o : MvPolynomial (Option ι) ℤ) := fun o =>
    (combinatorics_graph_eq_lem_6106 (Option ι) (Option ι) 1 1 0 0).2.2.1 o
  have h_step_hyp_52084 : ∀ g : ℕ, Bounded2 g (1 : MvPolynomial (Option ι) ℤ) := fun g => by
    simpa using mvpoly_poly_eq_lem_2534 (σ := Option ι) (g := g) 1 (by simp [Nat.one_le_two_pow])
  set pr : β × α × α → L := schemesCurvesDef_318 ρ θ u lt with hpr
  set sp : β × α × α → MvPolynomial (Option ι) ℤ := schemesCurvesDef_318 ρ θ u (X : Option ι → MvPolynomial (Option ι) ℤ)
    with h_step_hyp_19218
  have mvpoly_poly_submodule_exists_lem_6 : ∀ q, Bounded2 (s + 3) (sp q) := fun q =>
    polynomial_rings_prop_of_mvpoly_poly_lem_220 (by omega) (matrix_linear_prop_of_mvpoly_poly_lem_318 (matrix_linear_prop_of_mvpoly_poly_lem_318 (matrix_linear_prop_of_mvpoly_poly_lem_318 (hX1 _) (hX1 _))
      (matrix_linear_prop_of_mvpoly_poly_lem_24 (hX1 _) ρ)) (hX1 _))
  have h_step_hyp_55040 : ∀ q, aeval lt (sp q) = pr q := fun q => by simp [h_step_hyp_19218, hpr, schemesCurvesDef_318]
  set tensorLiouvilleDef_130 : Option ι → MvPolynomial (Option ι) ℤ := fun o => o.elim (X none) fun l => X none * X (some l)
    with h_step_hyp_55914
  have h_step_hyp_19240 : ∀ o, Bounded2 (s + 3) (tensorLiouvilleDef_130 o) := by
    rintro (_ | l)
    · exact polynomial_rings_prop_of_mvpoly_poly_lem_220 (by omega) (hX1 none)
    · exact polynomial_rings_prop_of_mvpoly_poly_lem_220 (by omega) (matrix_linear_prop_of_mvpoly_poly_lem_318 (hX1 none) (hX1 (some l)))
  set c : Option ι → E.K := fun o => o.elim 1 w with h_step_hyp_13634
  set xs : Option ι → L := fun o => Z * algebraMap E.K (L) (c o) with h_step_hyp_32736
  have h_step_hyp_49498 : ∀ o, aeval lt (tensorLiouvilleDef_130 o) = xs o := by
    rintro (_ | l) <;> simp [h_step_hyp_55914, h_step_hyp_32736, h_step_hyp_13634, hlt, IsCardAbsSumLePred2]
  have h_step_hyp_39808 : ∀ o, AlgOfSize (s + 3) E'.y (lt o) := fun o => artin_galois_prop_lem_3028 (by omega) (h_step_hyp_62560 o)
  have hquot : ∀ (p : MvPolynomial (Option ι) ℤ), Bounded2 (s + 3) p → AlgOfSize (G (s + 3)) E'.y (aeval lt p) :=
    fun p hp => artin_galois_prop_of_mvpoly_poly_lem_342 h_step_hyp_56674 E' lt h_step_hyp_39808 p hp
  set g1 := G^[4] s with hg1
  have h_step_hyp_16544 : G (s + 3) ≤ g1 := CoreArithmeticNs3170.abelian_heights_le_lem_2 hG (i := 3) (CoreArithmeticNs3170.artin_galois_le_lem_3310 hG 3 s)
  have h_le_hyp_14300 : s ≤ g1 := CoreArithmeticNs3170.core_arithmetic_le_lem_262 hG 4 s
  have h_card_le_hyp_136 : Fintype.card E'.τ ≤ g1 := by
    change Fintype.card (Option E.τ) ≤ g1
    rw [Fintype.card_option]
    exact (Nat.succ_le_succ hw.1).trans ((CoreArithmeticNs3170.artin_galois_le_lem_3310 hG 1 s).trans (CoreArithmeticNs3170.core_arithmetic_le_lem_2330 hG (by norm_num) le_rfl))
  have h_card_hyp_24 : Fintype.card (β × α × α) ≤ g1 := by
    rw [Fintype.card_prod, Fintype.card_prod, ← mul_assoc]
    have h1 : Fintype.card β * Fintype.card α ≤ G^[1] s :=
      CoreArithmeticNs3170.tensor_liouville_le_lem_8 hG (i := 0) (by simp; omega) (by simp; omega)
    have h2 : Fintype.card β * Fintype.card α * Fintype.card α ≤ G^[2] s :=
      CoreArithmeticNs3170.tensor_liouville_le_lem_8 hG h1 (by have := CoreArithmeticNs3170.core_arithmetic_le_lem_262 hG 1 s; omega)
    exact h2.trans (CoreArithmeticNs3170.core_arithmetic_le_lem_2330 hG (by norm_num) le_rfl)
  have h_step_hyp_22222 : Fintype.card (Option ι) ≤ g1 := by
    rw [Fintype.card_option]
    exact (Nat.succ_le_succ hw.2.1).trans ((CoreArithmeticNs3170.artin_galois_le_lem_3310 hG 1 s).trans (CoreArithmeticNs3170.core_arithmetic_le_lem_2330 hG (by norm_num) le_rfl))
  have h_step_hyp_50136 : E'.ConvexMeasureNs1988 g1 pr := ⟨h_card_le_hyp_136, h_card_hyp_24, fun q => artin_galois_prop_lem_3028 h_step_hyp_16544 (by rw [← h_step_hyp_55040]; exact hquot _ (mvpoly_poly_submodule_exists_lem_6 q))⟩
  have h_le_hyp_12698 : ∀ k, g1 ≤ k → E'.ConvexMeasureNs1988 k xs := fun k hk => ⟨h_card_le_hyp_136.trans hk, h_step_hyp_22222.trans hk, fun o =>
    artin_galois_prop_lem_3028 (h_step_hyp_16544.trans hk) (by rw [← h_step_hyp_49498]; exact hquot _ (h_step_hyp_19240 o))⟩
  obtain ⟨r, ℓ, hℓ, h_has_deriv_hyp_4, h_step_hyp_16246, h_step_hyp_23768⟩ := h_le_hyp_12420 E' g1 Empty (β × α × α) Empty.elim pr
    ⟨h_card_le_hyp_136, by simp, fun e => e.elim⟩ h_step_hyp_50136
  set t : Fin r → L := fun k => ∑ q, (ℓ k q : L) * pr q with ht
  have h_step_hyp_59332 : AlgebraicIndependent ℚ t := artin_galois_prop_lem_52 h_step_hyp_16246
  have h_step_hyp_49338 : pr (i₀, a₀, a₀) = Z * algebraMap E.K (L) (w (u i₀)) := by
    simp [hpr, schemesCurvesDef_318, hlt, IsCardAbsSumLePred2, ha₀]
  have h_step_hyp_37208 : ∀ i, pr (i₀, a₀, T i) =
      Z * algebraMap E.K (L) (w (u i₀)) * algebraMap E.K (L) (E.y i) := by
    intro i
    have h : w (θ (T i)) = E.y i := congrFun h_step_hyp_27948 i
    simp [hpr, schemesCurvesDef_318, hlt, IsCardAbsSumLePred2, ha₀, h]
  obtain ⟨norm_le_lem_480, h_step_hyp_56006, h_step_hyp_63250⟩ := hbasis s ι w (u i₀) r t (fun l => hw.2.2 l) hi₀ h_step_hyp_59332
    (by rw [← h_step_hyp_49338]; exact h_step_hyp_23768 _) (fun i => by rw [← h_step_hyp_37208]; exact h_step_hyp_23768 _)
  obtain ⟨n, rfl⟩ : ∃ n, r = n + 2 := ⟨r - 2, by omega⟩
  set a : Fin (n + 2) → E.K := fun j => ∑ q, (ℓ j q : E.K) * (w (u q.1) * w (θ q.2.1) ^ ρ * w (θ q.2.2))
    with h_step_hyp_7092
  have core_arithmetic_prop_lem_2528 : t = fun j => Z * algebraMap E.K L (a j) := by
    funext j
    simp only [ht, h_step_hyp_7092, hpr, schemesCurvesDef_318, hlt, IsCardAbsSumLePred2, map_sum, map_mul, map_pow, map_intCast, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    simp only [Option.elim]
    ring
  have h_step_hyp_41088 : AlgebraicIndependent ℚ (fun j => Z * algebraMap E.K L (a j)) := core_arithmetic_prop_lem_2528 ▸ h_step_hyp_59332
  have h_eq_hyp_1800 : ∀ o, IsAlgebraic (gen t) (xs o) := by
    rintro (_ | l)
    · simpa [h_step_hyp_32736, h_step_hyp_13634] using h_step_hyp_56006
    · exact h_step_hyp_63250 l
  have h_step_hyp_6248 : ∀ o, ∃ (e : ℕ) (h : MvPolynomial (Fin (n + 2)) ℤ) (W : Polynomial (MvPolynomial (Fin (n + 2)) ℤ)),
      e ≤ G (G g1) ∧ h.IsHomogeneous e ∧ Bounded2 (G (G g1)) h ∧ aeval t h ≠ 0 ∧ W.Monic ∧
        PolynomialRingsNs1488 ((G (G g1) + 1) ^ 2) W ∧ W.eval₂ (aeval t).toRingHom (aeval t h * xs o) = 0 := by
    intro o
    have hnot : ¬ AlgebraicIndependent (gen t) fun _ : Unit => xs o := by
      rw [algebraicIndependent_unique_type_iff]
      exact fun h => h (h_eq_hyp_1800 o)
    obtain ⟨P, hPb, hP0, i, hPi⟩ := prop_fld_2140 E' (G g1) (Fin (n + 2)) Unit t (fun _ => xs o) h_has_deriv_hyp_4
      ⟨h_has_deriv_hyp_4.1, by rw [Fintype.card_unit]; have := CoreArithmeticNs3170.core_arithmetic_le_lem_36 hG g1; omega, fun _ => ((h_le_hyp_12698 (G g1) (CoreArithmeticNs3170.core_arithmetic_le_lem_36 hG g1).le).2.2 o)⟩ hnot
    cases i
    rw [core_arithmetic_prop_lem_2528] at hP0 hPi ⊢
    exact hB E.K L Z IsConvexMeasureExistsPred82 (n + 2) (G (G g1)) a (c o) P h_step_hyp_41088 hPb hP0 hPi
  choose e h W he hhom h_step_hyp_32836 infPlaceFinPlaceDiscrDef h_step_hyp_59764 h_step_hyp_44912 hWr using h_step_hyp_6248
  set d : MvPolynomial (Fin (n + 2)) ℤ := ∏ o, h o with h_abs_hyp_130
  set core_arithmetic_exists_lem_920 : ℕ := ∑ o, e o with h_step_hyp_62698
  have h_step_hyp_23012 : d.IsHomogeneous core_arithmetic_exists_lem_920 := IsHomogeneous.prod _ _ _ fun o _ => hhom o
  have core_arithmetic_exists_lem_828 : aeval t d ≠ 0 := by
    rw [h_abs_hyp_130, map_prod]; exact Finset.prod_ne_zero_iff.mpr fun o _ => infPlaceFinPlaceDiscrDef o
  set cof : Option ι → MvPolynomial (Fin (n + 2)) ℤ := fun o => ∏ o' ∈ Finset.univ.erase o, h o' with h_eq_hyp_4600
  have h_step_hyp_38074 : ∀ o, d = cof o * h o := fun o => (Finset.prod_erase_mul _ _ (Finset.mem_univ o)).symm
  set x' : Option ι → L := fun o => aeval t d * xs o with hx'
  have hQ : ∀ o, ((W o).scaleRoots (cof o)).Monic ∧
      ((W o).scaleRoots (cof o)).eval₂ (aeval t).toRingHom (x' o) = 0 := by
    intro o
    refine ⟨(Polynomial.monic_scaleRoots_iff _).2 (h_step_hyp_59764 o), ?_⟩
    have h1 := Polynomial.scaleRoots_eval₂_mul (p := W o) (aeval t).toRingHom (aeval t (h o) * xs o) (cof o)
    rw [hWr o, mul_zero] at h1
    have h2 : x' o = (aeval t).toRingHom (cof o) * (aeval t (h o) * xs o) := by
      simp only [hx', AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      rw [h_step_hyp_38074 o, map_mul, mul_assoc]
    rw [h2, h1]
  obtain ⟨nn, hnn, hprim⟩ := hPL E' (G g1) (Fin (n + 2)) (Option ι) t xs h_has_deriv_hyp_4
    (h_le_hyp_12698 (G g1) (CoreArithmeticNs3170.core_arithmetic_le_lem_36 hG g1).le) h_eq_hyp_1800
  obtain ⟨F, h_eq_hyp_1120, h_step_hyp_31110⟩ := mvpoly_poly_deg_eq_zero_lem h_step_hyp_59332 x' nn (fun o => (W o).scaleRoots (cof o))
    (fun o => (hQ o).1) (fun o => (hQ o).2)
  set y : L := ∑ o, (nn o : L) * x' o with hy
  have h_step_hyp_40478 : y = aeval t d * ∑ o, (nn o : L) * xs o := by
    rw [hy, Finset.mul_sum]; refine Finset.sum_congr rfl fun o _ => ?_; simp only [hx']; ring
  set b : E.K := aeval a d * ∑ o, (nn o : E.K) * c o with hb
  have hyb : y = Z ^ (core_arithmetic_exists_lem_920 + 1) * algebraMap E.K L b := by
    rw [h_step_hyp_40478, core_arithmetic_prop_lem_2528, PolynomialRingsNs1398.matrix_linear_eq_of_mvpoly_poly_lem_186 h_step_hyp_23012 Z a, hb, map_mul, map_sum, Finset.mul_sum,
      Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun o _ => ?_
    simp only [h_step_hyp_32736, map_mul, map_intCast]
    ring
  have h_step_hyp_12454 := hC E.K L Z IsConvexMeasureExistsPred82 (n + 2) (core_arithmetic_exists_lem_920 + 1) a b F h_eq_hyp_1120 (by intro P; rw [← hyb, ← core_arithmetic_prop_lem_2528]; exact h_step_hyp_31110 P)
  obtain ⟨N, PolynomialRingsNs922, val_fld_4070, h_abs_le_hyp_192, h_eq_hyp_998⟩ := mvpoly_poly_exists_of_card_lem hG hInt h_step_hyp_23118 E' (G g1) (n + 2) t h_has_deriv_hyp_4 pr
    (h_card_hyp_24.trans (CoreArithmeticNs3170.core_arithmetic_le_lem_36 hG g1).le) (fun q => artin_galois_prop_lem_3028 (CoreArithmeticNs3170.core_arithmetic_le_lem_36 hG g1).le (h_step_hyp_50136.2.2 q)) h_step_hyp_23768
  set sum_le_lem_864 : Fin (n + 2) → MvPolynomial (Option ι) ℤ := fun j => ∑ q, C (ℓ j q) * sp q with hfp
  have h_step_hyp_7238 : ∀ j, aeval lt (sum_le_lem_864 j) = t j := fun j => by simp [hfp, ht, h_step_hyp_55040, map_sum]
  set Y : MvPolynomial (Option ι) ℤ := aeval sum_le_lem_864 d * ∑ o, C (nn o : ℤ) * tensorLiouvilleDef_130 o with hY
  have hcomp : ∀ p : MvPolynomial (Fin (n + 2)) ℤ, aeval lt (aeval sum_le_lem_864 p) = aeval t p := fun p => by
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval,
      show (fun i => aeval lt (sum_le_lem_864 i)) = t from funext h_step_hyp_7238]
  have h_step_hyp_5208 : aeval lt Y = y := by
    rw [hY, map_mul, hcomp, h_step_hyp_40478, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun o _ => ?_
    rw [map_mul, h_step_hyp_49498]
    simp
  have hgen : ∀ p : MvPolynomial (Fin (n + 2)) ℤ, aeval t p ∈ gen t := fun p => by
    induction p using MvPolynomial.induction_on with
    | C m => simpa using intCast_mem (gen t) m
    | add p q hp hq => rw [map_add]; exact add_mem hp hq
    | mul_X p j hp =>
      rw [map_mul, aeval_X]
      exact mul_mem hp (IntermediateField.subset_adjoin ℚ _ ⟨j, rfl⟩)
  have h_mem_hyp_4302 : ∀ o, lt o ∈ IntermediateField.adjoin (gen t) {y} := by
    have hdm : aeval t d ∈ IntermediateField.adjoin (gen t) {y} :=
      IntermediateField.algebraMap_mem _ (⟨aeval t d, hgen d⟩ : gen t)
    have val_fld_2606 : ∑ o, (nn o : L) * xs o ∈ IntermediateField.adjoin (gen t) {y} := by
      have : ∑ o, (nn o : L) * xs o = y / aeval t d := by rw [h_step_hyp_40478]; field_simp
      rw [this]
      exact div_mem (IntermediateField.mem_adjoin_simple_self _ _) hdm
    have hle := (IntermediateField.adjoin_simple_le_iff).2 val_fld_2606
    have h_mem_hyp_3124 : ∀ o, xs o ∈ IntermediateField.adjoin (gen t) {y} := fun o => hle (hprim o)
    rintro (_ | l)
    · simpa [h_step_hyp_32736, h_step_hyp_13634, hlt, IsCardAbsSumLePred2] using h_mem_hyp_3124 none
    · have : lt (some l) = xs (some l) / xs none := by
        simp only [h_step_hyp_32736, h_step_hyp_13634, hlt, IsCardAbsSumLePred2, Option.elim, map_one, mul_one]
        field_simp [IsConvexMeasureExistsPred82.ne_zero]
      rw [this]
      exact div_mem (h_mem_hyp_3124 _) (h_mem_hyp_3124 _)
  have it : ∀ k, G (G^[k] s) = G^[k + 1] s := fun k => (Function.iterate_succ_apply' G k s).symm
  have up : ∀ {x i j : ℕ}, x ≤ G^[i] s → i ≤ j → x ≤ G^[j] s := fun hx hij => CoreArithmeticNs3170.up hG hx hij
  have sum_le_lem_220 : ∀ k, s ≤ G^[k] s := fun k => CoreArithmeticNs3170.core_arithmetic_le_lem_262 hG k s
  have witt_subspace_eq_lem_2272 : s + 3 ≤ G^[3] s := CoreArithmeticNs3170.artin_galois_le_lem_3310 hG 3 s
  have val_fld_2938 : G g1 = G^[5] s := it 4
  have val_fld_4718 : G (G g1) = G^[6] s := by rw [val_fld_2938, it]
  have h_step_hyp_59724 : ∀ j, Bounded2 (G^[7] s) (sum_le_lem_864 j) := fun j => by
    have h_abs_hyp_36 : ∀ q ∈ (Finset.univ : Finset (β × α × α)), Bounded2 (G^[5] s + (s + 3)) (C (ℓ j q) * sp q) :=
      fun q _ => matrix_linear_prop_of_mvpoly_poly_lem_318 (mvpoly_poly_eq_lem_2534 _ ((hℓ j q).trans (by rw [val_fld_2938]; exact Nat.lt_two_pow_self.le))) (mvpoly_poly_submodule_exists_lem_6 q)
    refine polynomial_rings_prop_of_mvpoly_poly_lem_220 ?_ (card_sum_mem_of_mvpoly_poly_lem_18 Finset.univ _ h_abs_hyp_36).1
    rw [Finset.card_univ]
    exact CoreArithmeticNs3170.log_le_lem_14 hG (CoreArithmeticNs3170.log_le_lem_14 hG (i := 5) le_rfl (up witt_subspace_eq_lem_2272 (by norm_num))) (up h_card_hyp_24 (by norm_num))
  have hdb : Bounded2 (G^[7] s) d := by
    refine polynomial_rings_prop_of_mvpoly_poly_lem_220 ?_ (card_sum_mem_of_mvpoly_poly_lem_18 Finset.univ h fun o _ => h_step_hyp_32836 o).2
    rw [Finset.card_univ, val_fld_4718]
    exact CoreArithmeticNs3170.tensor_liouville_le_lem_8 hG (up h_step_hyp_22222 (by norm_num)) le_rfl
  have h_step_hyp_2754 : Bounded2 (G^[9] s) (aeval sum_le_lem_864 d) := by
    refine polynomial_rings_prop_of_mvpoly_poly_lem_220 ?_ ((combinatorics_graph_eq_lem_6106 (Fin (n + 2)) (Option ι) (G^[7] s) (G^[7] s) d 0).2.2.2.2.2.2.2.2.2.2.2.1
      hdb sum_le_lem_864 h_step_hyp_59724)
    exact CoreArithmeticNs3170.log_le_lem_14 hG (i := 8) (up le_rfl (by norm_num)) (CoreArithmeticNs3170.tensor_liouville_le_lem_8 hG le_rfl le_rfl)
  have finrank_le_lem_260 : Bounded2 (G^[8] s) (∑ o, C (nn o : ℤ) * tensorLiouvilleDef_130 o) := by
    have h_abs_hyp_36 : ∀ o ∈ (Finset.univ : Finset (Option ι)), Bounded2 (G^[6] s + (s + 3)) (C (nn o : ℤ) * tensorLiouvilleDef_130 o) :=
      fun o _ => matrix_linear_prop_of_mvpoly_poly_lem_318 (mvpoly_poly_eq_lem_2534 _ ((hnn o).trans (by rw [val_fld_4718]; exact Nat.lt_two_pow_self.le))) (h_step_hyp_19240 o)
    refine polynomial_rings_prop_of_mvpoly_poly_lem_220 ?_ (card_sum_mem_of_mvpoly_poly_lem_18 Finset.univ _ h_abs_hyp_36).1
    rw [Finset.card_univ]
    exact CoreArithmeticNs3170.log_le_lem_14 hG (CoreArithmeticNs3170.log_le_lem_14 hG (i := 6) le_rfl (up witt_subspace_eq_lem_2272 (by norm_num))) (up h_step_hyp_22222 (by norm_num))
  have h_le_hyp_1480 : Bounded2 (G^[10] s) Y :=
    polynomial_rings_prop_of_mvpoly_poly_lem_220 (CoreArithmeticNs3170.log_le_lem_14 hG (i := 9) le_rfl (up le_rfl (by norm_num))) (matrix_linear_prop_of_mvpoly_poly_lem_318 h_step_hyp_2754 finrank_le_lem_260)
  have h_le_hyp_6062 : AlgOfSize (G^[11] s) E'.y y := by
    rw [← h_step_hyp_5208, ← it]
    exact artin_galois_prop_of_mvpoly_poly_lem_342 h_step_hyp_56674 E' lt (fun o => artin_galois_prop_lem_3028 (sum_le_lem_220 10) (h_step_hyp_62560 o)) Y h_le_hyp_1480
  have h_step_hyp_10288 : E'.ConvexMeasureNs1988 (G^[11] s) t := ArtinGaloisNs758.ConvexMeasureNs1988.mono' h_has_deriv_hyp_4 (by rw [val_fld_2938]; exact up le_rfl (by norm_num))
  have h_step_hyp_7018 := artin_galois_prop_of_mvpoly_poly_lem_284 t F h_eq_hyp_1120 y ((h_step_hyp_31110 F).2 dvd_rfl)
  have h_step_hyp_11026 : PolynomialRingsNs1488 (G^[51] s) F := by
    have := hD G hG hT E' (G^[11] s) (n + 2) t y h_step_hyp_10288 h_step_hyp_59332 h_le_hyp_6062 h_step_hyp_7018 F h_eq_hyp_1120 h_step_hyp_31110
    rwa [← Function.iterate_add_apply] at this
  have hn : n + 2 ≤ G^[5] s := by have := h_has_deriv_hyp_4.2.1; simp only [Fintype.card_fin] at this; rwa [val_fld_2938] at this
  have hed : core_arithmetic_exists_lem_920 + 1 ≤ G^[8] s := by
    have h1 : core_arithmetic_exists_lem_920 ≤ Fintype.card (Option ι) * G^[6] s := by
      rw [h_step_hyp_62698, ← val_fld_4718]
      simpa [Finset.card_univ] using Finset.sum_le_card_nsmul Finset.univ e _ fun o _ => he o
    exact CoreArithmeticNs3170.log_le_lem_14 hG (h1.trans (CoreArithmeticNs3170.tensor_liouville_le_lem_8 hG (up h_step_hyp_22222 (by norm_num)) le_rfl))
      (up (hs1.trans (sum_le_lem_220 0)) (by norm_num))
  have hN : N ≤ G^[14] s := by have := h_abs_le_hyp_192; rwa [val_fld_2938, ← Function.iterate_add_apply] at this
  have h_step_hyp_40298 : ∀ q, PolynomialRingsNs1488 (G^[14] s) (PolynomialRingsNs922 q) := fun q => by
    have := (h_eq_hyp_998 q).2.1; rwa [val_fld_2938, ← Function.iterate_add_apply] at this
  have toS : ∀ {x k : ℕ}, x ≤ G^[k] s → k ≤ 99 ^ 2 → x ≤ G^[99 ^ 2] s := fun hx hk => up hx hk
  have hsize : n + (core_arithmetic_exists_lem_920 + 1) + N ≤ G^[99 ^ 2] s :=
    toS (CoreArithmeticNs3170.log_le_lem_14 hG (i := 14) (CoreArithmeticNs3170.log_le_lem_14 hG (i := 13) (up (i := 5) (by omega) (by norm_num))
      (up hed (by norm_num))) hN) (by norm_num)
  refine ⟨n, ⟨⟨core_arithmetic_exists_lem_920 + 1, F, ℓ, N, y, Y, 1,
    ⟨hsize, artin_galois_prop_of_mvpoly_poly_lem_438 (toS le_rfl (by norm_num)) h_step_hyp_11026,
      fun j q => (hℓ j q).trans (toS (le_of_eq val_fld_2938) (by norm_num)),
      polynomial_rings_prop_of_mvpoly_poly_lem_220 (toS le_rfl (by norm_num)) h_le_hyp_1480, mvpoly_poly_eq_lem_2534 1 (by rw [Int.natAbs_one]; exact Nat.one_le_two_pow)⟩,
    ⟨Nat.succ_pos _, val_fld_4070, by rw [map_one]; exact one_ne_zero⟩, h_eq_hyp_1120, h_step_hyp_12454, h_step_hyp_59332, h_step_hyp_31110,
    fun q => ⟨PolynomialRingsNs922 q, (h_eq_hyp_998 q).1, artin_galois_prop_of_mvpoly_poly_lem_438 (toS le_rfl (by norm_num)) (h_step_hyp_40298 q), (h_eq_hyp_998 q).2.2⟩,
    ⟨by rw [map_one, map_one, one_mul]; exact h_step_hyp_5208.symm, h_mem_hyp_4302⟩⟩⟩⟩

public theorem witt_subspace_eq_lem_3186 (hA : IsPolynomialRingsNeZeroPred38) (hB : PolynomialRingsNs1398) (hC : MvpolyPolyCoeffStruct4)
    (hD : IsMvpolyPolyIffPred20) : ArtinGaloisNs716 := by
  intro G hG hT E s ρ ι α β _ _ _ _ w θ u T hw hcard h_step_hyp_27948 matrix_linear_le_lem_796 hu
  obtain ⟨n, hn⟩ := artin_galois_prop_lem_1868 hA hB hC hD hG hT E s ρ w θ u T hw hcard h_step_hyp_27948 matrix_linear_le_lem_796 hu
    (RatFunc E.K) RatFunc.X RatFunc.transcendental_X
  exact ⟨RatFunc E.K, inferInstance, inferInstance, inferInstance, RatFunc.X, n, RatFunc.transcendental_X, hn⟩


end ArtinGaloisNs716

open ArtinGaloisNs716 in
public theorem artin_galois_eq_lem_8988 : ArtinGaloisNs716 :=
  witt_subspace_eq_lem_3186 artin_galois_mem_lem_946 polynomial_rings_eq_lem_6648 polynomial_rings_eq_lem_2462 artin_galois_eq_lem_2992

end Arithmetic2.AbelianHeights.MatrixLinearNs2836.PolynomialRingsNs1946
