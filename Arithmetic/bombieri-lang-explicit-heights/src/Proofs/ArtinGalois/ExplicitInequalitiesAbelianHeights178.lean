module
public import Proofs.CoreArithmetic.ExplicitInequalitiesCoreArithmeticLe
public import Proofs.SchemesCurves.Bounded2SchemesCurves158
public import Proofs.AbelianHeights.Bounded2ProdEq206
public import Proofs.CombinatoricsGraph.EffectiveFormMvpolyPolySuppPart4
public import Proofs.CoreArithmetic.EffectiveFormWittSubspaceLe

@[expose] public section

noncomputable section
namespace Arithmetic2.V.Bounded2.ExplicitInequalities

open AbcStatement NumberField Height MvPolynomial Module Arithmetic2.V.EffectiveForm
open scoped IntermediateField.algebraAdjoinAdjoin

namespace ArtinGaloisNs442

theorem abelian_heights_prop_lem_178 {σ F : Type} [CommRing F] {e e' : ℕ} {t : σ → F} (h : e ≤ e') (he : Exceptional e t) :
    Exceptional e' t :=
  let ⟨H, hH, hb, hz⟩ := he
  ⟨H, hH, CombinatoricsGraphNs518.witt_subspace_prop_of_mvpoly_poly_lem_190 h hb, hz⟩

theorem polynomial_rings_eq_lem_4206 {K F : Type} [Field K] [Field F] (z : Arithmetic2.V.CoreArithmeticNs62 K F) {u : K} (hu : u ∈ z.A) :
    z.val u = z.φ ⟨u, hu⟩ := by
  simp [Arithmetic2.V.CoreArithmeticNs62.val, hu]

theorem mvpoly_poly_mem_lem_304 {K F ι : Type} [Field K] [Field F] (z : Arithmetic2.V.CoreArithmeticNs62 K F) {u : ι → K} (hu : ∀ i, u i ∈ z.A)
    (c : MvPolynomial ι ℤ) : aeval u c ∈ z.A ∧ z.val (aeval u c) = aeval (fun i => z.val (u i)) c := by
  let u' : ι → z.A := fun i => ⟨u i, hu i⟩
  have h1 : aeval u c = ((aeval u' c : z.A) : K) := (comp_aeval_apply (f := u') z.A.subtype.toIntAlgHom c).symm
  have hm : aeval u c ∈ z.A := h1 ▸ (aeval u' c).2
  refine ⟨hm, ?_⟩
  rw [polynomial_rings_eq_lem_4206 z hm]
  have h2 : (⟨aeval u c, hm⟩ : z.A) = aeval u' c := Subtype.ext h1
  have h3 : z.φ (aeval u' c) = aeval (fun i => z.φ.toIntAlgHom (u' i)) c := comp_aeval_apply (f := u') z.φ.toIntAlgHom c
  rw [h2, h3]
  exact congrArg (fun v => aeval v c) (funext fun i => (polynomial_rings_eq_lem_4206 z (hu i)).symm)

theorem artin_galois_mem_lem_24 {K F : Type} [Field K] [Field F] (z : Arithmetic2.V.CoreArithmeticNs62 K F) {u v : K} (hu : u ∈ z.A) (core_arithmetic_eq_lem_15176 : v ∈ z.A) :
    z.val (u * v) = z.val u * z.val v := by
  rw [polynomial_rings_eq_lem_4206 z (z.A.mul_mem hu core_arithmetic_eq_lem_15176), polynomial_rings_eq_lem_4206 z hu, polynomial_rings_eq_lem_4206 z core_arithmetic_eq_lem_15176, ← map_mul]
  rfl

theorem polynomial_rings_ne_zero_lem_4 {K F : Type} [Field K] [Field F] (z : Arithmetic2.V.CoreArithmeticNs62 K F) {u : K} (hu : u ∈ z.A)
    (hi : u⁻¹ ∈ z.A) (h0 : u ≠ 0) : z.val u ≠ 0 := by
  intro h
  have h1 := artin_galois_mem_lem_24 z hu hi
  rw [mul_inv_cancel₀ h0, polynomial_rings_eq_lem_4206 z z.A.one_mem, h, zero_mul] at h1
  exact one_ne_zero ((map_one z.φ).symm.trans h1)

theorem artin_galois_eq_zero_lem_6 {K F : Type} [Field K] [Field F] (z : Arithmetic2.V.CoreArithmeticNs62 K F) : z.val 0 = 0 := by
  rw [polynomial_rings_eq_lem_4206 z z.A.zero_mem]
  exact map_zero z.φ

theorem polynomial_rings_eq_of_mvpoly_poly_lem_666 {σ K : Type} [CommRing K] (y : σ → K) (x : K) (H : MvPolynomial (Option σ) ℤ) :
    (optionEquivLeft ℤ σ H).eval₂ (aeval y).toRingHom x = aeval (fun o : Option σ => o.elim x y) H := by
  have h : (Polynomial.eval₂RingHom (aeval y).toRingHom x).comp (optionEquivLeft ℤ σ).toRingEquiv.toRingHom =
      (aeval (fun o : Option σ => o.elim x y)).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp
    · intro o
      cases o <;> simp [optionEquivLeft_X_none, optionEquivLeft_X_some]
  exact DFunLike.congr_fun h H

theorem polynomial_rings_ne_zero_of_mvpoly_poly_lem_110 {σ K : Type} [Field K] [CharZero K] {y : σ → K} (hy : AlgebraicIndependent ℚ y)
    {p : MvPolynomial σ ℤ} (hp : p ≠ 0) : aeval y p ≠ 0 := by
  intro h
  apply hp
  have h' : aeval y (map (algebraMap ℤ ℚ) p) = aeval y (0 : MvPolynomial σ ℚ) := by
    rw [aeval_map_algebraMap, h, map_zero]
  have h'' : map (algebraMap ℤ ℚ) p = map (algebraMap ℤ ℚ) (0 : MvPolynomial σ ℤ) := by
    rw [hy h', map_zero]
  exact map_injective _ (RingHom.injective_int (algebraMap ℤ ℚ)) h''

theorem mvpolyPolyAbsDef_2 {G : ℕ → ℕ} (witt_subspace_eq_of_mvpoly_poly_lem_350 : PolynomialRingsNs10.CoreArithmeticNs134 G) {g : ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)}
    (hP : IsWittSubspaceLePred70 g P T) (hn : P.n + 1 ≤ G g) (hg : g ≤ G g) {r : Fin P.n → P.K}
    (hr : AlgebraicIndependent ℚ r) (hrs : ∀ i, AlgOfSize (G g) (P.x ∘ T) (r i)) (b : Fin (P.M + 1)) :
    ∃ H : MvPolynomial (Option (Fin P.n)) ℤ, H ≠ 0 ∧ Bounded2 (G (G g)) H ∧
      aeval (fun o : Option (Fin P.n) => o.elim (P.x b) r) H = 0 := by
  let E : ArtinGaloisNs758 := ⟨P.K, Fin P.n, P.x ∘ T, hP.2.1⟩
  have sumDef_588 : E.ConvexMeasureNs1988 (G g) (fun o : Option (Fin P.n) => o.elim (P.x b) r) := by
    refine ⟨?_, ?_, ?_⟩
    · change Fintype.card (Fin P.n) ≤ G g
      simp only [Fintype.card_fin]
      omega
    · simp only [Fintype.card_option, Fintype.card_fin]
      exact hn
    · rintro (_ | i)
      · exact abelian_heights_prop_lem_178 hg (hP.2.2.1 b)
      · exact hrs i
  have h_lin_indep_not_hyp : ¬ AlgebraicIndependent ℚ (fun o : Option (Fin P.n) => o.elim (P.x b) r) := by
    intro h
    have ht := (hr.option_iff_transcendental (P.x b)).1 h
    rw [← IntermediateField.transcendental_adjoin_iff] at ht
    exact ht ((schemes_curves_eq_lem_2306 P r hr).isAlgebraic (P.x b))
  exact witt_subspace_eq_of_mvpoly_poly_lem_350.2.2.1 E (G g) _ _ sumDef_588 h_lin_indep_not_hyp

end ArtinGaloisNs442

open ArtinGaloisNs442 in
theorem artin_galois_eq_lem_434 : ArtinGaloisNs442 := by
  classical
  intro G G' hL witt_subspace_eq_of_mvpoly_poly_lem_350 point root g P T f hP hind hq
  have hG : CoreArithmeticNs3170 G := hL.1
  have mvpoly_poly_ideal_exists_lem_42 : ∀ {i j : ℕ}, i ≤ j → G^[i] g ≤ G^[j] g := fun h => hG.core_arithmetic_le_lem_2330 h le_rfl
  have hr1 : 0 < P.r := by
    obtain ⟨j, _⟩ := P.proper
    exact j.pos
  have h_le_hyp_11278 : P.n ≤ P.M + 1 := by
    simpa using Fintype.card_le_of_injective T hP.2.1.injective.of_comp
  have h_le_hyp_13138 : g < G^[1] g := hG.core_arithmetic_le_lem_36 g
  have hn1 : P.n + 1 ≤ G^[1] g := by have := hP.1; omega
  have hM1 : P.M + 1 ≤ G^[1] g := by have := hP.1; omega
  have hg2 : g + P.n * g ≤ G^[2] g := by
    have := hG.tensor_liouville_le_lem_8 (i := 1) hn1 h_le_hyp_13138.le
    calc g + P.n * g = (P.n + 1) * g := by ring
      _ ≤ _ := this
  choose a b ha hb polynomial_rings_eq_lem_496 hab using hq
  obtain ⟨p, hp⟩ : ∃ p : Fin (P.n + 1) → MvPolynomial (Fin (P.M + 1)) ℤ,
      ∀ i, p i = a i * ∏ j ∈ Finset.univ.erase i, b j := ⟨_, fun _ => rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : P.K, q = (∏ j, aeval P.x (b j)) / f 0 := ⟨_, rfl⟩
  have h_step_hyp_7254 : ∀ i, q * f i = aeval P.x (p i) := by
    intro i
    rw [hp, hq, map_mul, map_prod, ← hab i,
      ← Finset.mul_prod_erase Finset.univ (fun j => aeval P.x (b j)) (Finset.mem_univ i)]
    ring
  have hpb : ∀ i, Bounded2 (G^[2] g) (p i) := by
    intro i
    rw [hp]
    have h1 := CombinatoricsGraphNs518.polynomial_rings_prop_of_mvpoly_poly_lem_300 (ha i) (CombinatoricsGraphNs518.prod_mem_of_mvpoly_poly_lem_12 (Finset.univ.erase i) b fun j _ => hb j)
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel] at h1
    exact CombinatoricsGraphNs518.witt_subspace_prop_of_mvpoly_poly_lem_190 hg2 h1
  refine ⟨p, q, fun i => ⟨CombinatoricsGraphNs518.witt_subspace_prop_of_mvpoly_poly_lem_190 (hL.le (i := 2) le_rfl (by norm_num)) (hpb i), h_step_hyp_7254 i⟩, ?_⟩
  set r : Fin P.n → P.K := fun i => f i.succ / f 0 with hr
  let E : ArtinGaloisNs758 := ⟨P.K, Fin P.n, P.x ∘ T, hP.2.1⟩
  have hx : ∀ l, AlgOfSize g (P.x ∘ T) (P.x l) := hP.2.2.1
  have hxm : ∀ {e}, g ≤ e → ∀ l, AlgOfSize e (P.x ∘ T) (P.x l) := fun he l => abelian_heights_prop_lem_178 he (hx l)
  have hrs : ∀ i, AlgOfSize (G g) (P.x ∘ T) (r i) := fun i =>
    (witt_subspace_eq_of_mvpoly_poly_lem_350.2.1 E g (Fin (P.M + 1))).1 P.x (r i) hx ⟨a i.succ, b i.succ, ha _, hb _, polynomial_rings_eq_lem_496 _, hab _⟩
  choose H h_ne_zero_hyp_280 h_step_hyp_60686 h_step_hyp_24646 using fun l => mvpolyPolyAbsDef_2 witt_subspace_eq_of_mvpoly_poly_lem_350 hP hn1 h_le_hyp_13138.le hind hrs l
  obtain ⟨R, hR⟩ : ∃ R : Fin (P.M + 1) → Polynomial (MvPolynomial (Fin P.n) ℤ),
      ∀ l, R l = optionEquivLeft ℤ (Fin P.n) (H l) := ⟨_, fun _ => rfl⟩
  have h_step_hyp_14068 : ∀ l, R l ≠ 0 := fun l => by
    rw [hR]
    exact (map_ne_zero_iff _ (optionEquivLeft ℤ (Fin P.n)).injective).2 (h_ne_zero_hyp_280 l)
  have hRb : ∀ l, PolynomialRingsNs1488 (G^[2] g) (R l) := fun l => by
    rw [hR]
    exact CombinatoricsGraphNs518.combinatorics_graph_prop_of_mvpoly_poly_lem_118 (h_step_hyp_60686 l)
  have h_step_hyp_41694 : ∀ l, aeval r (R l).leadingCoeff ≠ 0 := fun l =>
    polynomial_rings_ne_zero_of_mvpoly_poly_lem_110 hind (Polynomial.leadingCoeff_ne_zero.2 (h_step_hyp_14068 l))
  have log_height_finrank_le_lem_62 : ∀ {ι : Type} (w : ι → P.K) (v : P.K), (∀ l, AlgOfSize (G^[2] g) (P.x ∘ T) (w l)) →
      QuotOfSize (G^[2] g) w v → AlgOfSize (G^[3] g) (P.x ∘ T) v := fun w v hw core_arithmetic_eq_lem_15176 =>
    (witt_subspace_eq_of_mvpoly_poly_lem_350.2.1 E (G^[2] g) _).1 w v hw core_arithmetic_eq_lem_15176
  have hinv : ∀ {ι : Type} (w : ι → P.K) (c : MvPolynomial ι ℤ), Bounded2 (G^[2] g) c →
      (∀ l, AlgOfSize (G^[2] g) (P.x ∘ T) (w l)) → AlgOfSize (G^[3] g) (P.x ∘ T) (aeval w c)⁻¹ := by
    intro ι w c hc hw
    have h1 : Bounded2 (G^[2] g) (C 1 : MvPolynomial ι ℤ) := CombinatoricsGraphNs518.mvpoly_poly_tot_deg_le_lem_60 (by simpa using Nat.one_le_two_pow)
    by_cases h0 : aeval w c = 0
    · rw [h0, inv_zero]
      exact log_height_finrank_le_lem_62 w 0 hw ⟨0, C 1, CombinatoricsGraphNs518.mvpoly_poly_le_lem_90 _, h1, by simp, by simp⟩
    · exact log_height_finrank_le_lem_62 w _ hw ⟨C 1, c, h1, hc, h0, by simp [h0]⟩
  let 𝒢 : Finset P.K := Finset.univ.image r ∪
    insert (aeval P.x (p 0))⁻¹ (Finset.univ.image fun l => (aeval r (R l).leadingCoeff)⁻¹)
  have h_lt_hyp_1852 : Field.FewOptimal (G^[3] g) E.y 𝒢 := by
    refine ⟨?_, ?_⟩
    · have c1 : (Finset.univ.image r).card ≤ P.n := Finset.card_image_le.trans (by simp)
      have c2 : (Finset.univ.image fun l => (aeval r (R l).leadingCoeff)⁻¹).card ≤ P.M + 1 :=
        Finset.card_image_le.trans (by simp)
      have matrix_linear_eq_lem_12938 := Finset.card_union_le (Finset.univ.image r)
        (insert (aeval P.x (p 0))⁻¹ (Finset.univ.image fun l => (aeval r (R l).leadingCoeff)⁻¹))
      have combinatoricsGraphDef_634 := Finset.card_insert_le (aeval P.x (p 0))⁻¹
        (Finset.univ.image fun l => (aeval r (R l).leadingCoeff)⁻¹)
      have h1 : P.n + 1 + (P.M + 1) ≤ G^[2] g := hG.log_le_lem_14 (i := 1) hn1 hM1
      have h2 := mvpoly_poly_ideal_exists_lem_42 (show 2 ≤ 3 by norm_num)
      change (Finset.univ.image r ∪ insert (aeval P.x (p 0))⁻¹
        (Finset.univ.image fun l => (aeval r (R l).leadingCoeff)⁻¹)).card ≤ G^[3] g
      omega
    · intro v core_arithmetic_eq_lem_15176
      simp only [𝒢, Finset.mem_union, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at core_arithmetic_eq_lem_15176
      rcases core_arithmetic_eq_lem_15176 with ⟨i, rfl⟩ | rfl | ⟨l, rfl⟩
      · exact abelian_heights_prop_lem_178 (mvpoly_poly_ideal_exists_lem_42 (by norm_num : 1 ≤ 3)) (hrs i)
      · exact hinv P.x (p 0) (hpb 0) (hxm (mvpoly_poly_ideal_exists_lem_42 (by norm_num : 0 ≤ 2)))
      · exact hinv r _ ((hRb l).2 _) fun i => abelian_heights_prop_lem_178 (mvpoly_poly_ideal_exists_lem_42 (by norm_num : 1 ≤ 2)) (hrs i)
  have sumDef_588 : E.ConvexMeasureNs1988 (G^[3] g) P.x := by
    refine ⟨?_, ?_, hxm (mvpoly_poly_ideal_exists_lem_42 (by norm_num : 0 ≤ 3))⟩
    · change Fintype.card (Fin P.n) ≤ _
      have := mvpoly_poly_ideal_exists_lem_42 (show 1 ≤ 3 by norm_num)
      rw [Fintype.card_fin]
      omega
    · have := mvpoly_poly_ideal_exists_lem_42 (show 1 ≤ 3 by norm_num)
      rw [Fintype.card_fin]
      omega
  obtain ⟨h, h_step_hyp_32836, infPlaceFinPlaceDiscrDef, matrix_linear_exists_lem_288⟩ := point E (G^[3] g) (Fin (P.M + 1)) P.x 𝒢 sumDef_588 P.adjoin_x h_lt_hyp_1852
  obtain ⟨N, val_fld_4070, h_le_hyp_4398, h_step_hyp_62912⟩ := witt_subspace_eq_of_mvpoly_poly_lem_350.2.2.2.2.2.2.2.2.1 E (G (G^[3] g)) (Fin (P.M + 1)) P.x T h rfl
    (hxm (mvpoly_poly_ideal_exists_lem_42 (by norm_num : 0 ≤ 4))) h_step_hyp_32836 infPlaceFinPlaceDiscrDef
  intro F _ _ y hy
  by_cases hyh : aeval y h = 0
  · left
    exact ⟨N, val_fld_4070, CombinatoricsGraphNs518.witt_subspace_prop_of_mvpoly_poly_lem_190 (hL.le (i := 5) le_rfl (by norm_num)) h_le_hyp_4398, h_step_hyp_62912 F y hy hyh⟩
  right
  obtain ⟨z, h_step_hyp_56860, hzx⟩ := matrix_linear_exists_lem_288 F y hy hyh
  have hxA : ∀ l, P.x l ∈ z.A := fun l => (hzx l).1
  have h_le_hyp_3174 : ∀ i, r i ∈ z.A := fun i =>
    h_step_hyp_56860 _ (Finset.mem_union_left _ (Finset.mem_image_of_mem r (Finset.mem_univ i)))
  have h_step_hyp_53576 : ∀ j, aeval P.x (p j) ∈ z.A ∧ z.val (aeval P.x (p j)) = aeval y (p j) := by
    intro j
    obtain ⟨h1, h2⟩ := mvpoly_poly_mem_lem_304 z hxA (p j)
    exact ⟨h1, h2.trans (congrArg (fun v => aeval v (p j)) (funext fun l => (hzx l).2))⟩
  obtain ⟨w, hw⟩ : ∃ w : Fin P.n → F, w = fun i => z.val (r i) := ⟨_, rfl⟩
  have hwq : ∀ i, w i = aeval y (p i.succ) / aeval y (p 0) := by
    intro i
    have core_arithmetic_eq_zero_lem_46 : f 0 ≠ 0 := fun h0 => hind.ne_zero i (by simp [hr, h0])
    have hp0 : aeval P.x (p 0) ≠ 0 := by
      rw [← h_step_hyp_7254, hq, div_mul_cancel₀ _ core_arithmetic_eq_zero_lem_46]
      exact Finset.prod_ne_zero_iff.2 fun j _ => polynomial_rings_eq_lem_496 j
    have h_mem_hyp_546 : (aeval P.x (p 0))⁻¹ ∈ z.A :=
      h_step_hyp_56860 _ (Finset.mem_union_right _ (Finset.mem_insert_self _ _))
    have hy0 : aeval y (p 0) ≠ 0 := by
      rw [← (h_step_hyp_53576 0).2]
      exact polynomial_rings_ne_zero_lem_4 z (h_step_hyp_53576 0).1 h_mem_hyp_546 hp0
    have hrel : r i * aeval P.x (p 0) = aeval P.x (p i.succ) := by
      rw [← h_step_hyp_7254, ← h_step_hyp_7254, hr]
      field_simp
    have h1 := artin_galois_mem_lem_24 z (h_le_hyp_3174 i) (h_step_hyp_53576 0).1
    rw [hrel, (h_step_hyp_53576 0).2, (h_step_hyp_53576 i.succ).2] at h1
    rw [hw]
    exact eq_div_of_mul_eq hy0 h1.symm
  set L := logHeight fun j => aeval y (p j) with h_log_abs_hyp_20
  have h_step_hyp_18508 : ∀ i, ht (w i) ≤ L / finrank ℚ F := by
    intro i
    rw [ht, hwq i, logHeight₁_div_eq_logHeight]
    gcongr
    have h1 : (![aeval y (p i.succ), aeval y (p 0)] : Fin 2 → F) = (fun j => aeval y (p j)) ∘ ![i.succ, 0] := by
      funext k
      fin_cases k <;> rfl
    rw [h1]
    exact logHeight_comp_le _ _
  have witt_subspace_prop_of_mvpoly_poly_lem_138 : ∀ l, ht (y l) ≤ G (G^[2] g) * (1 + ∑ i, ht (w i)) := by
    intro l
    have h_step_hyp_61688 := mvpoly_poly_mem_lem_304 z h_le_hyp_3174 (R l).leadingCoeff
    have hci : (aeval r (R l).leadingCoeff)⁻¹ ∈ z.A :=
      h_step_hyp_56860 _ (Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ l))))
    have h_step_hyp_22396 : aeval w ((R l).coeff (R l).natDegree) ≠ 0 := by
      rw [hw, ← Polynomial.leadingCoeff, ← h_step_hyp_61688.2]
      exact polynomial_rings_ne_zero_lem_4 z h_step_hyp_61688.1 hci (h_step_hyp_41694 l)
    have hu : ∀ o : Option (Fin P.n), o.elim (P.x l) r ∈ z.A := by
      rintro (_ | i)
      · exact hxA l
      · exact h_le_hyp_3174 i
    have h0 : z.val (aeval (fun o : Option (Fin P.n) => o.elim (P.x l) r) (H l)) =
        aeval (fun o : Option (Fin P.n) => z.val (o.elim (P.x l) r)) (H l) := (mvpoly_poly_mem_lem_304 z hu (H l)).2
    rw [h_step_hyp_24646 l, artin_galois_eq_zero_lem_6] at h0
    have h_eq_hyp_9734 : (fun o : Option (Fin P.n) => o.elim (y l) w) = fun o => z.val (o.elim (P.x l) r) := by
      funext o
      cases o <;> simp [(hzx l).2, hw]
    have heval : (R l).eval₂ (aeval w).toRingHom (y l) = 0 := by
      rw [hR, polynomial_rings_eq_of_mvpoly_poly_lem_666, h_eq_hyp_9734, ← h0]
    exact root (G^[2] g) F (Fin P.n) w (y l) (R l) (hRb l) ⟨_, h_step_hyp_22396⟩ heval
  have hd : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.2 finrank_pos
  have h_le_hyp_4022 : 0 ≤ L := logHeight_nonneg _
  have h_step_hyp_46074 : ∀ l, logHeight₁ (y l) ≤ (((P.n + 1) * G (G^[2] g) : ℕ) : ℝ) * (finrank ℚ F + L) := by
    intro l
    have h1 : ∑ i, ht (w i) ≤ P.n * (L / finrank ℚ F) := by
      calc ∑ i, ht (w i) ≤ ∑ _i : Fin P.n, L / finrank ℚ F := Finset.sum_le_sum fun i _ => h_step_hyp_18508 i
        _ = P.n * (L / finrank ℚ F) := by simp
    have h2 : ht (y l) ≤ G (G^[2] g) * (1 + P.n * (L / finrank ℚ F)) := (witt_subspace_prop_of_mvpoly_poly_lem_138 l).trans (by gcongr)
    have artin_galois_eq_lem_3756 : logHeight₁ (y l) = finrank ℚ F * ht (y l) := by
      rw [ht]
      field_simp
    have val_fld_5594 : (0 : ℝ) ≤ G (G^[2] g) := Nat.cast_nonneg _
    have core_arithmetic_le_lem_1142 : (0 : ℝ) ≤ P.n := Nat.cast_nonneg _
    rw [artin_galois_eq_lem_3756]
    calc (finrank ℚ F : ℝ) * ht (y l) ≤ finrank ℚ F * (G (G^[2] g) * (1 + P.n * (L / finrank ℚ F))) := by
          gcongr
      _ = G (G^[2] g) * (finrank ℚ F + P.n * L) := by
          field_simp
      _ ≤ _ := by
          push_cast
          nlinarith [mul_nonneg (mul_nonneg val_fld_5594 core_arithmetic_le_lem_1142) hd.le, mul_nonneg val_fld_5594 h_le_hyp_4022]
  have h_eq_hyp_6070 : (P.M + 1) * ((P.n + 1) * G (G^[2] g)) ≤ G' g := by
    have e1 : (P.n + 1) * G (G^[2] g) ≤ G^[4] g := hG.tensor_liouville_le_lem_8 (i := 3) (hn1.trans (mvpoly_poly_ideal_exists_lem_42 (by norm_num))) le_rfl
    exact hL.le (hG.tensor_liouville_le_lem_8 (i := 4) (hM1.trans (mvpoly_poly_ideal_exists_lem_42 (by norm_num))) e1) (by norm_num)
  calc logHeight y ≤ ∑ l, logHeight₁ (y l) := log_height_sum_le_lem_16 y
    _ ≤ ∑ _l : Fin (P.M + 1), (((P.n + 1) * G (G^[2] g) : ℕ) : ℝ) * (finrank ℚ F + L) :=
        Finset.sum_le_sum fun l _ => h_step_hyp_46074 l
    _ = (((P.M + 1) * ((P.n + 1) * G (G^[2] g)) : ℕ) : ℝ) * (finrank ℚ F + L) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring
    _ ≤ G' g * (finrank ℚ F + L) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast h_eq_hyp_6070) (by positivity)

end Arithmetic2.V.Bounded2.ExplicitInequalities
