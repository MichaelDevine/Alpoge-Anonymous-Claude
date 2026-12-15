import Proofs.CoreArithmetic.EffectiveFormWittSubspaceLe
import Proofs.CombinatoricsGraph.EffectiveFormMvpolyPolySuppPart2
import Proofs.PolynomialRings.ArtinGaloisNs2226PolynomialRingsEq
import Proofs.ArtinGalois.ArtinGaloisNs2226ArtinGaloisMem
import Proofs.ArtinGalois.ArtinGaloisNs2226ArtinGaloisIff
import Proofs.PolynomialRings.ConeCoreArithmeticNs2252

noncomputable section

namespace Arithmetic2.MilnorWood.Cone

open MvPolynomial Module Arithmetic2.V Arithmetic2.V.EffectiveForm PolynomialRingsNs966
open MvPolynomial Module Arithmetic2.V Arithmetic2.V.EffectiveForm PolynomialRingsNs966


namespace CombinatoricsGraphNs780

theorem combinatorics_graph_prop_of_inj_lem_4 {K L τ : Type} [CommRing K] [CommRing L] (φ : K →+* L)
    (hφ : Function.Injective φ) {g : ℕ} {y : τ → K} {x : K}
    (h : AlgOfSize g (φ ∘ y) (φ x)) : AlgOfSize g y x := by
  obtain ⟨H, h_ne_zero_hyp_280, h_step_hyp_60686, hH⟩ := h
  refine ⟨H, h_ne_zero_hyp_280, h_step_hyp_60686, hφ ?_⟩
  have e : (fun o : Option τ => o.elim (φ x) (φ ∘ y)) =
      φ ∘ fun o : Option τ => o.elim x y := by
    funext o; cases o <;> rfl
  rw [map_zero, ← hH, e]
  exact DFunLike.congr_fun
    (MvPolynomial.comp_aeval (R := ℤ) (f := fun o : Option τ => o.elim x y) φ.toIntAlgHom) H

theorem artin_galois_prop_lem_3028 {K τ : Type} [CommRing K] {g g' : ℕ} (hg : g ≤ g') {y : τ → K}
    {x : K} (h : AlgOfSize g y x) : AlgOfSize g' y x := by
  obtain ⟨H, h_ne_zero_hyp_280, h_step_hyp_60686, hH⟩ := h
  exact ⟨H, h_ne_zero_hyp_280, (combinatorics_graph_eq_lem_6106 (Option τ) Empty g g' H 0).1 hg h_step_hyp_60686, hH⟩

theorem combinatorics_graph_eq_of_mvpoly_poly_lem_58 {K σ : Type} [CommRing K] (z : σ → K) (r : K)
    (R : MvPolynomial (Option σ) ℤ) :
    aeval (fun o : Option σ => o.elim r z) R =
      (optionEquivLeft ℤ σ R).eval₂ (aeval z).toRingHom r := by
  induction R using MvPolynomial.induction_on with
  | C a => rw [optionEquivLeft_C, Polynomial.eval₂_C]; simp
  | add p q hp hq => simp [hp, hq, Polynomial.eval₂_add]
  | mul_X p o hp =>
    cases o <;> simp [hp, Polynomial.eval₂_mul, optionEquivLeft_X_none, optionEquivLeft_X_some]

theorem polynomial_rings_prop_of_poly_coeff_lem_8 {K : Type} [CommRing K] {n b : ℕ} (z : Fin n → K)
    (W : Polynomial (MvPolynomial (Fin n) ℤ)) (hW : W.Monic) (hb : PolynomialRingsNs1488 b W) (r : K)
    (hr : W.eval₂ (aeval z).toRingHom r = 0) : AlgOfSize (2 * b + 1) z r := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h_le_hyp_4630⟩ :=
    combinatorics_graph_eq_lem_6106 (Fin n) Empty b b 0 0
  refine ⟨(optionEquivLeft ℤ (Fin n)).symm W, ?_, ?_, ?_⟩
  · simpa using hW.ne_zero
  · exact h_le_hyp_4630 _ (by simpa using hb)
  · rw [combinatorics_graph_eq_of_mvpoly_poly_lem_58]; simpa using hr

theorem combinatorics_graph_prop_lem_1190 {K : Type} [CommRing K] [Nontrivial K] {n : ℕ} (z : Fin n → K)
    (l : Fin n) : AlgOfSize 2 z (z l) := by
  obtain ⟨-, -, h3, -, -, -, -⟩ := combinatorics_graph_eq_lem_6106 (Option (Fin n)) Empty 1 1 0 0
  obtain ⟨-, -, -, -, h5, -⟩ := combinatorics_graph_eq_lem_6106 (Option (Fin n)) Empty 1 1 (X (some l)) 0
  obtain ⟨-, -, -, -, -, core_arithmetic_eq_lem_23628, -⟩ := combinatorics_graph_eq_lem_6106 (Option (Fin n)) Empty 1 1 (X none) (-X (some l))
  refine ⟨X none - X (some l), ?_, ?_, ?_⟩
  · rw [sub_ne_zero]; intro h
    exact Option.some_ne_none l (MvPolynomial.X_injective h).symm
  · rw [sub_eq_add_neg]; exact core_arithmetic_eq_lem_23628 (h3 _) (h5 (h3 _))
  · simp

theorem combinatorics_graph_prop_of_card_lem_16 (m j : ℕ) :
    Bounded2 (j + m.choose j) (MvPolynomial.esymm (Fin m) ℤ j) := by
  obtain ⟨-, -, h3, -, -, -, -, -, -, -, -, -, h13, -⟩ := combinatorics_graph_eq_lem_6106 (Fin m) (Fin m) 1 0 0 0
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, h_eq_hyp_2564, -⟩ :=
    combinatorics_graph_eq_lem_6106 (Fin m) (Finset (Fin m)) j 0 0 0
  have mvpoly_poly_tot_deg_le_lem_206 : ∀ t ∈ Finset.powersetCard j (Finset.univ : Finset (Fin m)),
      Bounded2 j (∏ i ∈ t, (X i : MvPolynomial (Fin m) ℤ)) := by
    intro t ht
    have hc := (Finset.mem_powersetCard.mp ht).2
    simpa [hc] using (h13 t (fun i => X i) (fun i _ => h3 i)).2
  have := (h_eq_hyp_2564 _ (fun t => ∏ i ∈ t, (X i : MvPolynomial (Fin m) ℤ)) mvpoly_poly_tot_deg_le_lem_206).1
  simpa [MvPolynomial.esymm, Finset.card_powersetCard] using this

theorem coeff_prop_of_poly_card_lem (G : ℕ → ℕ) (h_step_hyp_56674 : PolynomialRingsNs10.WittSubspaceNs60 G) (EB : ArtinGaloisNs758) (p : Polynomial EB.K)
    (hp : p.Monic) (hsplit : p.roots.card = p.natDegree) (b M g2 : ℕ)
    (witt_subspace_prop_of_mvpoly_poly_lem_138 : ∀ r ∈ p.roots, AlgOfSize b EB.y r) (IsPolyCoeffNatDegLePred6 : p.natDegree ≤ M) (hb : b ≤ g2)
    (hM : M + 2 ^ M ≤ g2) (k : ℕ) (hk : k ≤ p.natDegree) :
    AlgOfSize (G g2) EB.y (p.coeff k) := by
  have core_arithmetic_eq_lem_15176 := Polynomial.coeff_eq_esymm_roots_of_card hsplit hk
  rw [hp.leadingCoeff, one_mul] at core_arithmetic_eq_lem_15176
  set j := p.natDegree - k with h_step_hyp_56164
  have hj : j ≤ M := by omega
  set R := p.roots
  let v : Fin R.toList.length → EB.K := R.toList.get
  have hv' : R.esymm j = aeval v (MvPolynomial.esymm (Fin R.toList.length) ℤ j) := by
    rw [MvPolynomial.aeval_esymm_eq_multiset_esymm, Fin.univ_val_map, List.ofFn_get,
      Multiset.coe_toList]
  have hlen : R.toList.length = p.natDegree := by rw [Multiset.length_toList, hsplit]
  have hvs : ∀ i, AlgOfSize g2 EB.y (v i) := fun i =>
    artin_galois_prop_lem_3028 hb (witt_subspace_prop_of_mvpoly_poly_lem_138 _ (Multiset.mem_toList.mp (List.get_mem _ _)))
  have hB : Bounded2 g2 (MvPolynomial.esymm (Fin R.toList.length) ℤ j) := by
    have h1 := combinatorics_graph_prop_of_card_lem_16 R.toList.length j
    have h2 := Nat.choose_le_two_pow R.toList.length j
    have h3 : 2 ^ R.toList.length ≤ 2 ^ M := Nat.pow_le_pow_right (by norm_num) (by omega)
    exact (combinatorics_graph_eq_lem_6106 _ Empty _ g2 _ 0).1 (by omega) h1
  have hB1 : Bounded2 g2 (1 : MvPolynomial (Fin R.toList.length) ℤ) := by
    have := (combinatorics_graph_eq_lem_6106 (Fin R.toList.length) Empty g2 0 0 0).2.2.2.1 1
      (by simpa using Nat.one_le_two_pow)
    simpa using this
  refine (h_step_hyp_56674 EB g2 (Fin R.toList.length)).1 v _ hvs ?_
  rcases neg_one_pow_eq_or EB.K j with h1 | h1
  · refine ⟨_, 1, hB, hB1, by simp, ?_⟩
    rw [map_one, one_mul, core_arithmetic_eq_lem_15176, h1, one_mul, hv']
  · refine ⟨_, 1, (combinatorics_graph_eq_lem_6106 _ Empty g2 0 _ 0).2.2.2.2.1 hB, hB1, by simp, ?_⟩
    rw [map_one, one_mul, core_arithmetic_eq_lem_15176, h1, neg_one_mul, hv', map_neg]

end CombinatoricsGraphNs780


theorem CombinatoricsGraphNs780 : IsPolynomialRingsEqPred1632 := by
  intro h_step_hyp_53232 G G' h_step_hyp_58680 hL h_step_hyp_20206 s n X Y ι hι hS
  obtain ⟨-, h_step_hyp_56674, -⟩ := hL
  have h_step_hyp_55074 := h_step_hyp_58680.1
  obtain ⟨y, W, ⟨h_step_hyp_59764, h_exp_norm_hyp, -, hgen⟩, h_step_hyp_44912, -⟩ := h_step_hyp_20206 s Y.K n Y.τ hS
  let f : X.K →ₐ[ℚ] Y.K := ι.toRatAlgHom
  have hfinj : Function.Injective f := ι.injective
  let L : IntermediateField ℚ Y.K := f.fieldRange
  have hfτ : ∀ l, f (X.τ l) = Y.τ l := fun l => congrFun hι l
  have h_le_hyp_8000 : gen Y.τ ≤ L := IntermediateField.adjoin_le_iff.mpr (by
    rintro _ ⟨l, rfl⟩; exact ⟨X.τ l, hfτ l⟩)
  let artinGaloisDef_144 := gen Y.τ
  let K : IntermediateField artinGaloisDef_144 Y.K := IntermediateField.extendScalars h_le_hyp_8000
  let schemesCurvesDef_408 : MvPolynomial (Fin n) ℤ →+* artinGaloisDef_144 :=
    (aeval fun i => (⟨Y.τ i, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩ : artinGaloisDef_144)).toRingHom
  have h_ne_zero_hyp_34 : (algebraMap artinGaloisDef_144 Y.K).comp schemesCurvesDef_408 = (aeval Y.τ).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro a; simp [schemesCurvesDef_408]
    · intro i; simp [schemesCurvesDef_408]
  have hy0 : Polynomial.aeval y (W.map schemesCurvesDef_408) = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_map, h_ne_zero_hyp_34]; exact h_exp_norm_hyp
  have hint : IsIntegral artinGaloisDef_144 y := ⟨W.map schemesCurvesDef_408, h_step_hyp_59764.map schemesCurvesDef_408, by rwa [Polynomial.aeval_def] at hy0⟩
  have hprim : IntermediateField.adjoin artinGaloisDef_144 {y} = ⊤ := by
    apply IntermediateField.restrictScalars_injective ℚ
    rw [IntermediateField.adjoin_adjoin_left, IntermediateField.restrictScalars_top, ← hgen]
    congr 1
    ext x; simp [Option.exists, eq_comm]
  have := IntermediateField.adjoin.finiteDimensional hint
  have : FiniteDimensional artinGaloisDef_144 Y.K :=
    LinearEquiv.finiteDimensional
      ((IntermediateField.equivOfEq hprim).trans IntermediateField.topEquiv).toLinearEquiv
  have h_eq_hyp_4968 := IntermediateField.adjoin_minpoly_coeff_of_exists_primitive_element artinGaloisDef_144 hprim K
  have h_integrable_hyp_68 : IsIntegral K y := hint.tower_top
  set g := (minpoly K y).map (algebraMap K Y.K) with hg
  set M := (minpoly K y).natDegree with hM
  have h_nat_deg_le_hyp_24 : g.natDegree = M := by simp [g, M, Polynomial.natDegree_map]
  let c : Fin (M + 1) → Y.K := fun k => g.coeff k
  have h_le_hyp_15204 : ∀ k, c k ∈ K := fun k => by simp [c, g, Polynomial.coeff_map]
  have hKc : IntermediateField.adjoin artinGaloisDef_144 (Set.range c) = K := by
    apply le_antisymm
    · rw [IntermediateField.adjoin_le_iff]; rintro _ ⟨k, rfl⟩; exact h_le_hyp_15204 k
    · rw [← h_eq_hyp_4968]; apply IntermediateField.adjoin.mono
      intro a ha
      obtain ⟨k, hk, rfl⟩ := Polynomial.mem_coeffs_iff.mp ha
      have : k ≤ M := h_nat_deg_le_hyp_24 ▸ Polynomial.le_natDegree_of_mem_supp k hk
      exact ⟨⟨k, by omega⟩, rfl⟩
  have hLc : L = IntermediateField.adjoin ℚ (Set.range Y.τ ∪ Set.range c) := by
    rw [← IntermediateField.adjoin_adjoin_left, hKc]; rfl
  have hpre : ∀ k, ∃ x, f x = c k := fun k => h_le_hyp_15204 k
  choose pre hpre using hpre
  let w : Fin (n + (M + 1)) → X.K := Fin.append X.τ pre
  let E := AlgebraicClosure Y.K
  let e : Y.K →+* E := algebraMap Y.K E
  let EB : ArtinGaloisNs758 := ⟨E, Fin n, e ∘ Y.τ, Y.basis.1.map' (f := e.toRatAlgHom) e.injective⟩
  let CoreArithmeticNs1250 : Polynomial E := W.map (aeval (e ∘ Y.τ)).toRingHom
  have h_le_hyp_7008 : CoreArithmeticNs1250.Monic := h_step_hyp_59764.map _
  have hdvd : g.map e ∣ CoreArithmeticNs1250 := by
    have h1 : minpoly K y ∣ (W.map schemesCurvesDef_408).map (algebraMap artinGaloisDef_144 K) :=
      (minpoly.dvd_map_of_isScalarTower artinGaloisDef_144 K y).trans
        (Polynomial.map_dvd _ (minpoly.dvd artinGaloisDef_144 y hy0))
    have h2 := Polynomial.map_dvd e (Polynomial.map_dvd (algebraMap K Y.K) h1)
    have h3 : ((((W.map schemesCurvesDef_408).map (algebraMap artinGaloisDef_144 K)).map (algebraMap K Y.K)).map e) = CoreArithmeticNs1250 := by
      simp only [Polynomial.map_map, CoreArithmeticNs1250]
      congr 1
      apply MvPolynomial.ringHom_ext
      · intro a; simp
      · intro i; simp [schemesCurvesDef_408, e]
    rwa [h3] at h2
  have h_le_hyp_1368 : (g.map e).Monic := ((minpoly.monic h_integrable_hyp_68).map _).map _
  have hsplit : (g.map e).roots.card = (g.map e).natDegree :=
    Polynomial.splits_iff_card_roots.mp (IsAlgClosed.splits _)
  have h_step_hyp_35106 : (g.map e).natDegree = M := by rw [Polynomial.natDegree_map, h_nat_deg_le_hyp_24]
  have hle : (g.map e).roots ≤ CoreArithmeticNs1250.roots := Polynomial.roots.le_of_dvd h_le_hyp_7008.ne_zero hdvd
  have h_step_hyp_39898 : M ≤ G s := by
    have a1 := Multiset.card_le_card hle
    have a2 := Polynomial.card_roots' CoreArithmeticNs1250
    have a3 : CoreArithmeticNs1250.natDegree ≤ W.natDegree := Polynomial.natDegree_map_le
    have polynomial_rings_le_lem_1128 := h_step_hyp_44912.1
    omega
  have witt_subspace_prop_of_mvpoly_poly_lem_138 : ∀ r ∈ (g.map e).roots, AlgOfSize (2 * G s + 1) EB.y r := by
    intro r hr
    have hr' : CoreArithmeticNs1250.IsRoot r := (Polynomial.mem_roots h_le_hyp_7008.ne_zero).mp (Multiset.mem_of_le hle hr)
    apply CombinatoricsGraphNs780.polynomial_rings_prop_of_poly_coeff_lem_8 (e ∘ Y.τ) W h_step_hyp_59764 h_step_hyp_44912 r
    have := hr'.eq_zero
    rwa [Polynomial.eval_map] at this
  obtain ⟨BinaryPolynomial, hP2⟩ : ∃ BinaryPolynomial, 2 ^ G s = BinaryPolynomial := ⟨_, rfl⟩
  obtain ⟨g2, h_eq_hyp_512⟩ : ∃ g2, g2 = 2 * G s + 1 + BinaryPolynomial := ⟨_, rfl⟩
  have hg2 : G g2 ≤ G' s := by
    have mvpoly_poly_eq_lem_1986 : G s ≤ G^[1] s := le_rfl
    have polynomial_rings_eq_lem_4406 : 2 ≤ G^[1] s := by
      have := h_step_hyp_55074.witt_subspace_le_lem_236 s; simp only [Function.iterate_one]; omega
    have polynomial_rings_eq_lem_3516 : 2 * G s ≤ G^[2] s := h_step_hyp_55074.tensor_liouville_le_lem_8 polynomial_rings_eq_lem_4406 mvpoly_poly_eq_lem_1986
    have polynomial_rings_exists_lem_690 : 1 ≤ G^[2] s := h_step_hyp_55074.up (by omega : 1 ≤ G^[1] s) (by norm_num)
    have core_arithmetic_le_lem_4402 : 2 * G s + 1 ≤ G^[3] s := h_step_hyp_55074.log_le_lem_14 polynomial_rings_eq_lem_3516 polynomial_rings_exists_lem_690
    have val_fld_2500 : BinaryPolynomial ≤ G^[3] s := hP2 ▸ h_step_hyp_55074.up (h_step_hyp_55074.core_arithmetic_le_lem_770 mvpoly_poly_eq_lem_1986) (by norm_num)
    have val_fld_2352 : g2 ≤ G^[4] s := h_eq_hyp_512 ▸ h_step_hyp_55074.log_le_lem_14 core_arithmetic_le_lem_4402 val_fld_2500
    exact h_step_hyp_58680.le (h_step_hyp_55074.abelian_heights_le_lem_2 val_fld_2352) (by norm_num)
  have h_step_hyp_40776 : ∀ k, AlgOfSize (G' s) X.τ (pre k) := by
    intro k
    have hk : (k : ℕ) ≤ (g.map e).natDegree := by rw [h_step_hyp_35106]; omega
    have h_le_hyp_4614 : 2 ^ M ≤ BinaryPolynomial := hP2 ▸ Nat.pow_le_pow_right (by norm_num) h_step_hyp_39898
    have hE : AlgOfSize (G g2) EB.y ((g.map e).coeff k) :=
      CombinatoricsGraphNs780.coeff_prop_of_poly_card_lem G h_step_hyp_56674 EB _ h_le_hyp_1368 hsplit (2 * G s + 1) M g2 witt_subspace_prop_of_mvpoly_poly_lem_138 h_step_hyp_35106.le
        (by omega) (h_eq_hyp_512 ▸ Nat.add_le_add (by omega) h_le_hyp_4614) k hk
    rw [Polynomial.coeff_map] at hE
    have hY : AlgOfSize (G g2) Y.τ (c k) := CombinatoricsGraphNs780.combinatorics_graph_prop_of_inj_lem_4 e e.injective hE
    rw [← hpre k, ← hι] at hY
    exact CombinatoricsGraphNs780.artin_galois_prop_lem_3028 hg2
      (CombinatoricsGraphNs780.combinatorics_graph_prop_of_inj_lem_4 ι ι.injective hY)
  have hsG : s ≤ G s := (h_step_hyp_55074.core_arithmetic_le_lem_36 s).le
  have h_step_hyp_40434 : 2 * G s + 1 ≤ G' s := le_trans (by omega) (le_trans (h_step_hyp_55074.core_arithmetic_le_lem_36 g2).le hg2)
  refine ⟨X.basis.1, by have := hS.2.1; omega, n + (M + 1), by have := hS.2.1; omega, w, ?_, ?_⟩
  · intro i
    refine Fin.addCases (fun l => ?_) (fun k => ?_) i
    · have h2 := h_step_hyp_55074.witt_subspace_le_lem_236 s
      simpa [w] using CombinatoricsGraphNs780.artin_galois_prop_lem_3028 (g' := G' s) (by omega)
        (CombinatoricsGraphNs780.combinatorics_graph_prop_lem_1190 X.τ l)
    · simpa [w] using h_step_hyp_40776 k
  · rw [eq_top_iff]; intro x _
    have hx : f x ∈ L := ⟨x, rfl⟩
    rw [hLc] at hx
    have hsub :
        IntermediateField.adjoin ℚ (Set.range Y.τ ∪ Set.range c) ≤ (gen w).map f := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ (⟨l, rfl⟩ | ⟨k, rfl⟩)
      · exact ⟨X.τ l,
          IntermediateField.subset_adjoin _ _ ⟨Fin.castAdd _ l, by simp [w]⟩, hfτ l⟩
      · exact ⟨pre k,
          IntermediateField.subset_adjoin _ _ ⟨Fin.natAdd _ k, by simp [w]⟩, hpre k⟩
    obtain ⟨z, hz, hzx⟩ := hsub hx
    rwa [← hfinj hzx]

end Arithmetic2.MilnorWood.Cone
