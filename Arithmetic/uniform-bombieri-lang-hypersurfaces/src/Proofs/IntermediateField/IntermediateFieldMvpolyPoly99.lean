import Proofs.General.AuxLeLemmas21
import Proofs.MvPolynomial.MvpolyPolyMatrix83
import Proofs.MvPolynomial.MvpolyFinsetCoeffEq5
import Proofs.IntermediateField.IntermediateFieldTraceRingHomMem
import Proofs.IntermediateField.IntermediateFieldIff
import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyDefs11

noncomputable section

namespace aux_sym_5167.aux_sym_7962.Cone

open MvPolynomial Module aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 AuxNs2938
open MvPolynomial Module aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 AuxNs2938


namespace AuxNs4979

theorem aux_lem_3958 {K L τ : Type} [CommRing K] [CommRing L] (φ : K →+* L)
    (hφ : Function.Injective φ) {g : ℕ} {y : τ → K} {x : K}
    (h : aux_sym_9536 g (φ ∘ y) (φ x)) : aux_sym_9536 g y x := by
  obtain ⟨H, h_step_8519, h_step_53716, hH⟩ := h
  refine ⟨H, h_step_8519, h_step_53716, hφ ?_⟩
  have e : (fun o : Option τ => o.elim (φ x) (φ ∘ y)) =
      φ ∘ fun o : Option τ => o.elim x y := by
    funext o; cases o <;> rfl
  rw [map_zero, ← hH, e]
  exact DFunLike.congr_fun
    (MvPolynomial.comp_aeval (R := ℤ) (f := fun o : Option τ => o.elim x y) φ.toIntAlgHom) H

theorem aux_sym_10705 {K τ : Type} [CommRing K] {g g' : ℕ} (hg : g ≤ g') {y : τ → K}
    {x : K} (h : aux_sym_9536 g y x) : aux_sym_9536 g' y x := by
  obtain ⟨H, h_step_8519, h_step_53716, hH⟩ := h
  exact ⟨H, h_step_8519, (aux_lem_31905 (Option τ) Empty g g' H 0).1 hg h_step_53716, hH⟩

theorem option_aeval_of_mvpoly_lem_9 {K σ : Type} [CommRing K] (z : σ → K) (r : K)
    (R : MvPolynomial (Option σ) ℤ) :
    aeval (fun o : Option σ => o.elim r z) R =
      (optionEquivLeft ℤ σ R).eval₂ (aeval z).toRingHom r := by
  induction R using MvPolynomial.induction_on with
  | C a => rw [optionEquivLeft_C, Polynomial.eval₂_C]; simp
  | add p q hp hq => simp [hp, hq, Polynomial.eval₂_add]
  | mul_X p o hp =>
    cases o <;> simp [hp, Polynomial.eval₂_mul, optionEquivLeft_X_none, optionEquivLeft_X_some]

theorem aux_lem_26023 {K : Type} [CommRing K] {n b : ℕ} (z : Fin n → K)
    (W : Polynomial (MvPolynomial (Fin n) ℤ)) (hW : W.Monic) (hb : AuxNs4315 b W) (r : K)
    (hr : W.eval₂ (aeval z).toRingHom r = 0) : aux_sym_9536 (2 * b + 1) z r := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h_step_16774⟩ :=
    aux_lem_31905 (Fin n) Empty b b 0 0
  refine ⟨(optionEquivLeft ℤ (Fin n)).symm W, ?_, ?_, ?_⟩
  · simpa using hW.ne_zero
  · exact h_step_16774 _ (by simpa using hb)
  · rw [option_aeval_of_mvpoly_lem_9]; simpa using hr

theorem aux_lem_24770 {K : Type} [CommRing K] [Nontrivial K] {n : ℕ} (z : Fin n → K)
    (l : Fin n) : aux_sym_9536 2 z (z l) := by
  obtain ⟨-, -, h3, -, -, -, -⟩ := aux_lem_31905 (Option (Fin n)) Empty 1 1 0 0
  obtain ⟨-, -, -, -, h5, -⟩ := aux_lem_31905 (Option (Fin n)) Empty 1 1 (X (some l)) 0
  obtain ⟨-, -, -, -, -, aux_sym_10106, -⟩ := aux_lem_31905 (Option (Fin n)) Empty 1 1 (X none) (-X (some l))
  refine ⟨X none - X (some l), ?_, ?_, ?_⟩
  · rw [sub_ne_zero]; intro h
    exact Option.some_ne_none l (MvPolynomial.X_injective h).symm
  · rw [sub_eq_add_neg]; exact aux_sym_10106 (h3 _) (h5 (h3 _))
  · simp

theorem aux_lem_11974 (m j : ℕ) :
    aux_sym_388 (j + m.choose j) (MvPolynomial.esymm (Fin m) ℤ j) := by
  obtain ⟨-, -, h3, -, -, -, -, -, -, -, -, -, h13, -⟩ := aux_lem_31905 (Fin m) (Fin m) 1 0 0 0
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, h_step_14754, -⟩ :=
    aux_lem_31905 (Fin m) (Finset (Fin m)) j 0 0 0
  have aux_sym_8200 : ∀ t ∈ Finset.powersetCard j (Finset.univ : Finset (Fin m)),
      aux_sym_388 j (∏ i ∈ t, (X i : MvPolynomial (Fin m) ℤ)) := by
    intro t ht
    have hc := (Finset.mem_powersetCard.mp ht).2
    simpa [hc] using (h13 t (fun i => X i) (fun i _ => h3 i)).2
  have := (h_step_14754 _ (fun t => ∏ i ∈ t, (X i : MvPolynomial (Fin m) ℤ)) aux_sym_8200).1
  simpa [MvPolynomial.esymm, Finset.card_powersetCard] using this

theorem aux_lem_20575 (G : ℕ → ℕ) (h_step_50180 : AuxNs32.aux_sym_309 G) (EB : AuxNs1828) (p : Polynomial EB.K)
    (hp : p.Monic) (hsplit : p.roots.card = p.natDegree) (b M g2 : ℕ)
    (aux_sym_5102 : ∀ r ∈ p.roots, aux_sym_9536 b EB.y r) (aux_sym_8921 : p.natDegree ≤ M) (hb : b ≤ g2)
    (hM : M + 2 ^ M ≤ g2) (k : ℕ) (hk : k ≤ p.natDegree) :
    aux_sym_9536 (G g2) EB.y (p.coeff k) := by
  have aux_sym_6589 := Polynomial.coeff_eq_esymm_roots_of_card hsplit hk
  rw [hp.leadingCoeff, one_mul] at aux_sym_6589
  set j := p.natDegree - k with h_step_49728
  have hj : j ≤ M := by omega
  set R := p.roots
  let v : Fin R.toList.length → EB.K := R.toList.get
  have hv' : R.esymm j = aeval v (MvPolynomial.esymm (Fin R.toList.length) ℤ j) := by
    rw [MvPolynomial.aeval_esymm_eq_multiset_esymm, Fin.univ_val_map, List.ofFn_get,
      Multiset.coe_toList]
  have hlen : R.toList.length = p.natDegree := by rw [Multiset.length_toList, hsplit]
  have hvs : ∀ i, aux_sym_9536 g2 EB.y (v i) := fun i =>
    aux_sym_10705 hb (aux_sym_5102 _ (Multiset.mem_toList.mp (List.get_mem _ _)))
  have hB : aux_sym_388 g2 (MvPolynomial.esymm (Fin R.toList.length) ℤ j) := by
    have h1 := aux_lem_11974 R.toList.length j
    have h2 := Nat.choose_le_two_pow R.toList.length j
    have h3 : 2 ^ R.toList.length ≤ 2 ^ M := Nat.pow_le_pow_right (by norm_num) (by omega)
    exact (aux_lem_31905 _ Empty _ g2 _ 0).1 (by omega) h1
  have hB1 : aux_sym_388 g2 (1 : MvPolynomial (Fin R.toList.length) ℤ) := by
    have := (aux_lem_31905 (Fin R.toList.length) Empty g2 0 0 0).2.2.2.1 1
      (by simpa using Nat.one_le_two_pow)
    simpa using this
  refine (h_step_50180 EB g2 (Fin R.toList.length)).1 v _ hvs ?_
  rcases neg_one_pow_eq_or EB.K j with h1 | h1
  · refine ⟨_, 1, hB, hB1, by simp, ?_⟩
    rw [map_one, one_mul, aux_sym_6589, h1, one_mul, hv']
  · refine ⟨_, 1, (aux_lem_31905 _ Empty g2 0 _ 0).2.2.2.2.1 hB, hB1, by simp, ?_⟩
    rw [map_one, one_mul, aux_sym_6589, h1, neg_one_mul, hv', map_neg]

end AuxNs4979


theorem AuxNs4979 : auxDef_13775 := by
  intro h_step_47123 G G' h_step_51950 hL h_step_17875 s n X Y ι hι hS
  obtain ⟨-, h_step_50180, -⟩ := hL
  have h_step_48755 := h_step_51950.1
  obtain ⟨y, W, ⟨h_step_52881, h_step_22255, -, hgen⟩, h_step_39649, -⟩ := h_step_17875 s Y.K n Y.τ hS
  let f : X.K →ₐ[ℚ] Y.K := ι.toRatAlgHom
  have hfinj : Function.Injective f := ι.injective
  let L : IntermediateField ℚ Y.K := f.fieldRange
  have hfτ : ∀ l, f (X.τ l) = Y.τ l := fun l => congrFun hι l
  have h_step_28676 : gen Y.τ ≤ L := IntermediateField.adjoin_le_iff.mpr (by
    rintro _ ⟨l, rfl⟩; exact ⟨X.τ l, hfτ l⟩)
  let aux_sym_849 := gen Y.τ
  let K : IntermediateField aux_sym_849 Y.K := IntermediateField.extendScalars h_step_28676
  let aux_sym_5027 : MvPolynomial (Fin n) ℤ →+* aux_sym_849 :=
    (aeval fun i => (⟨Y.τ i, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩ : aux_sym_849)).toRingHom
  have h_step_1004 : (algebraMap aux_sym_849 Y.K).comp aux_sym_5027 = (aeval Y.τ).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro a; simp [aux_sym_5027]
    · intro i; simp [aux_sym_5027]
  have hy0 : Polynomial.aeval y (W.map aux_sym_5027) = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_map, h_step_1004]; exact h_step_22255
  have hint : IsIntegral aux_sym_849 y := ⟨W.map aux_sym_5027, h_step_52881.map aux_sym_5027, by rwa [Polynomial.aeval_def] at hy0⟩
  have hprim : IntermediateField.adjoin aux_sym_849 {y} = ⊤ := by
    apply IntermediateField.restrictScalars_injective ℚ
    rw [IntermediateField.adjoin_adjoin_left, IntermediateField.restrictScalars_top, ← hgen]
    congr 1
    ext x; simp [Option.exists, eq_comm]
  have := IntermediateField.adjoin.finiteDimensional hint
  have : FiniteDimensional aux_sym_849 Y.K :=
    LinearEquiv.finiteDimensional
      ((IntermediateField.equivOfEq hprim).trans IntermediateField.topEquiv).toLinearEquiv
  have h_step_28780 := IntermediateField.adjoin_minpoly_coeff_of_exists_primitive_element aux_sym_849 hprim K
  have h_step_24071 : IsIntegral K y := hint.tower_top
  set g := (minpoly K y).map (algebraMap K Y.K) with hg
  set M := (minpoly K y).natDegree with hM
  have h_step_10762 : g.natDegree = M := by simp [g, M, Polynomial.natDegree_map]
  let c : Fin (M + 1) → Y.K := fun k => g.coeff k
  have h_step_55273 : ∀ k, c k ∈ K := fun k => by simp [c, g, Polynomial.coeff_map]
  have hKc : IntermediateField.adjoin aux_sym_849 (Set.range c) = K := by
    apply le_antisymm
    · rw [IntermediateField.adjoin_le_iff]; rintro _ ⟨k, rfl⟩; exact h_step_55273 k
    · rw [← h_step_28780]; apply IntermediateField.adjoin.mono
      intro a ha
      obtain ⟨k, hk, rfl⟩ := Polynomial.mem_coeffs_iff.mp ha
      have : k ≤ M := h_step_10762 ▸ Polynomial.le_natDegree_of_mem_supp k hk
      exact ⟨⟨k, by omega⟩, rfl⟩
  have hLc : L = IntermediateField.adjoin ℚ (Set.range Y.τ ∪ Set.range c) := by
    rw [← IntermediateField.adjoin_adjoin_left, hKc]; rfl
  have hpre : ∀ k, ∃ x, f x = c k := fun k => h_step_55273 k
  choose pre hpre using hpre
  let w : Fin (n + (M + 1)) → X.K := Fin.append X.τ pre
  let E := AlgebraicClosure Y.K
  let e : Y.K →+* E := algebraMap Y.K E
  let EB : AuxNs1828 := ⟨E, Fin n, e ∘ Y.τ, Y.basis.1.map' (f := e.toRatAlgHom) e.injective⟩
  let aux_sym_3252 : Polynomial E := W.map (aeval (e ∘ Y.τ)).toRingHom
  have h_step_25124 : aux_sym_3252.Monic := h_step_52881.map _
  have hdvd : g.map e ∣ aux_sym_3252 := by
    have h1 : minpoly K y ∣ (W.map aux_sym_5027).map (algebraMap aux_sym_849 K) :=
      (minpoly.dvd_map_of_isScalarTower aux_sym_849 K y).trans
        (Polynomial.map_dvd _ (minpoly.dvd aux_sym_849 y hy0))
    have h2 := Polynomial.map_dvd e (Polynomial.map_dvd (algebraMap K Y.K) h1)
    have h3 : ((((W.map aux_sym_5027).map (algebraMap aux_sym_849 K)).map (algebraMap K Y.K)).map e) = aux_sym_3252 := by
      simp only [Polynomial.map_map, aux_sym_3252]
      congr 1
      apply MvPolynomial.ringHom_ext
      · intro a; simp
      · intro i; simp [aux_sym_5027, e]
    rwa [h3] at h2
  have h_step_5022 : (g.map e).Monic := ((minpoly.monic h_step_24071).map _).map _
  have hsplit : (g.map e).roots.card = (g.map e).natDegree :=
    Polynomial.splits_iff_card_roots.mp (IsAlgClosed.splits _)
  have h_step_30953 : (g.map e).natDegree = M := by rw [Polynomial.natDegree_map, h_step_10762]
  have hle : (g.map e).roots ≤ aux_sym_3252.roots := Polynomial.roots.le_of_dvd h_step_25124.ne_zero hdvd
  have h_step_35219 : M ≤ G s := by
    have a1 := Multiset.card_le_card hle
    have a2 := Polynomial.card_roots' aux_sym_3252
    have a3 : aux_sym_3252.natDegree ≤ W.natDegree := Polynomial.natDegree_map_le
    have aux_sym_6438 := h_step_39649.1
    omega
  have aux_sym_5102 : ∀ r ∈ (g.map e).roots, aux_sym_9536 (2 * G s + 1) EB.y r := by
    intro r hr
    have hr' : aux_sym_3252.IsRoot r := (Polynomial.mem_roots h_step_25124.ne_zero).mp (Multiset.mem_of_le hle hr)
    apply AuxNs4979.aux_lem_26023 (e ∘ Y.τ) W h_step_52881 h_step_39649 r
    have := hr'.eq_zero
    rwa [Polynomial.eval_map] at this
  obtain ⟨aux_sym_3199, hP2⟩ : ∃ aux_sym_3199, 2 ^ G s = aux_sym_3199 := ⟨_, rfl⟩
  obtain ⟨g2, h_step_3168⟩ : ∃ g2, g2 = 2 * G s + 1 + aux_sym_3199 := ⟨_, rfl⟩
  have hg2 : G g2 ≤ G' s := by
    have aux_sym_8407 : G s ≤ G^[1] s := le_rfl
    have aux_sym_6691 : 2 ≤ G^[1] s := by
      have := h_step_48755.aux_le_lem_2123 s; simp only [Function.iterate_one]; omega
    have aux_sym_5404 : 2 * G s ≤ G^[2] s := h_step_48755.aux_sym_351 aux_sym_6691 aux_sym_8407
    have aux_sym_9087 : 1 ≤ G^[2] s := h_step_48755.up (by omega : 1 ≤ G^[1] s) (by norm_num)
    have aux_sym_7089 : 2 * G s + 1 ≤ G^[3] s := h_step_48755.aux_sym_266 aux_sym_5404 aux_sym_9087
    have aux_sym_4226 : aux_sym_3199 ≤ G^[3] s := hP2 ▸ h_step_48755.up (h_step_48755.aux_sym_1341 aux_sym_8407) (by norm_num)
    have aux_sym_3940 : g2 ≤ G^[4] s := h_step_3168 ▸ h_step_48755.aux_sym_266 aux_sym_7089 aux_sym_4226
    exact h_step_51950.le (h_step_48755.aux_le_lem_6 aux_sym_3940) (by norm_num)
  have h_step_36023 : ∀ k, aux_sym_9536 (G' s) X.τ (pre k) := by
    intro k
    have hk : (k : ℕ) ≤ (g.map e).natDegree := by rw [h_step_30953]; omega
    have h_step_16736 : 2 ^ M ≤ aux_sym_3199 := hP2 ▸ Nat.pow_le_pow_right (by norm_num) h_step_35219
    have hE : aux_sym_9536 (G g2) EB.y ((g.map e).coeff k) :=
      AuxNs4979.aux_lem_20575 G h_step_50180 EB _ h_step_5022 hsplit (2 * G s + 1) M g2 aux_sym_5102 h_step_30953.le
        (by omega) (h_step_3168 ▸ Nat.add_le_add (by omega) h_step_16736) k hk
    rw [Polynomial.coeff_map] at hE
    have hY : aux_sym_9536 (G g2) Y.τ (c k) := AuxNs4979.aux_lem_3958 e e.injective hE
    rw [← hpre k, ← hι] at hY
    exact AuxNs4979.aux_sym_10705 hg2
      (AuxNs4979.aux_lem_3958 ι ι.injective hY)
  have hsG : s ≤ G s := (h_step_48755.aux_sym_117 s).le
  have h_step_35702 : 2 * G s + 1 ≤ G' s := le_trans (by omega) (le_trans (h_step_48755.aux_sym_117 g2).le hg2)
  refine ⟨X.basis.1, by have := hS.2.1; omega, n + (M + 1), by have := hS.2.1; omega, w, ?_, ?_⟩
  · intro i
    refine Fin.addCases (fun l => ?_) (fun k => ?_) i
    · have h2 := h_step_48755.aux_le_lem_2123 s
      simpa [w] using AuxNs4979.aux_sym_10705 (g' := G' s) (by omega)
        (AuxNs4979.aux_lem_24770 X.τ l)
    · simpa [w] using h_step_36023 k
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

end aux_sym_5167.aux_sym_7962.Cone
