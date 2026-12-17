import Proofs.IntermediateField.IntermediateFieldMvpolyPoly134

noncomputable section

namespace aux_sym_5167.AuxNs5782.AuxNs483

open MvPolynomial V.aux_sym_956

theorem aeval_of_mvpoly_lem_11 {σ B B' : Type} [CommRing B] [CommRing B'] [Algebra ℤ B] [Algebra ℤ B'] (φ : B →+* B')
    (v : σ → B) (P : MvPolynomial σ ℤ) : φ (aeval v P) = aeval (φ ∘ v) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

variable {N : ℕ} {η : ℕ → ℂ} {T : List ℕ}

theorem aux_eq_lem_218 (p : AuxNs44) (x : ℕ → aux_decl_864 N η) : ((p.val x : aux_decl_864 N η) : ℂ) = p.val fun k => (x k : ℂ) :=
  (aux_eq_lem_13763 (aux_decl_864 N η).val.toRingHom x p).symm

theorem complex_eq_lem_325 (hT : ∀ i ∈ T, i < N) {i : ℕ} (hi : i < N) :
    (fun k => ((aux_decl_83 (intermediateFieldDef_3 N η i) (aux_sym_10779 N η T) k : aux_decl_864 N η) : ℂ)) = aux_decl_83 (η i) (aux_sym_357 T η) := by
  funext k
  cases k with
  | zero => exact complex_eq_lem_564 N η hi
  | succ k => exact complex_eq_lem_624 N η T hT k

theorem of_list_lem_23 (h : mvpolyCoeffMultisetDef) (hT : ∀ i ∈ T, i < N) {Q : List AuxNs44} (hQ : AuxNs141 N T Q η) {i : ℕ}
    (hi : i < N) : IsAlgebraic (aux_sym_9507 N η T) (intermediateFieldDef_3 N η i) := by
  rcases hQ i hi with h_step_53039 | ⟨h0, h1⟩
  · obtain ⟨l, hl, rfl⟩ := List.getElem_of_mem h_step_53039
    have hm : intermediateFieldDef_3 N η T[l] ∈ aux_sym_9507 N η T := Algebra.subset_adjoin ⟨⟨l, hl⟩, rfl⟩
    exact isAlgebraic_algebraMap (⟨_, hm⟩ : aux_sym_9507 N η T)
  obtain ⟨E, hE⟩ : ∃ E, E = (Q.getD i []).val (X : ℕ → MvPolynomial ℕ ℤ) := ⟨_, rfl⟩
  have aux_sym_1515 : ∀ x : ℕ → aux_decl_864 N η, (Q.getD i []).val x = aeval x E := fun x => by
    rw [hE]; exact (h _ []).2.2.2.2.2.1 _ x
  have h_step_21337 : ∀ x : ℕ → aux_decl_864 N η, ((Q.getD i []).aux_decl_81 0).val x = aeval x (pderiv 0 E) := fun x => by
    rw [mvpoly_eq_lem_141 h, hE]
  let vA : ℕ → Polynomial (aux_sym_9507 N η T) := aux_decl_83 Polynomial.X fun k => Polynomial.C ⟨aux_sym_10779 N η T k, aux_mem_lem_734 N η T k⟩
  let vK : ℕ → Polynomial (aux_decl_864 N η) := aux_decl_83 Polynomial.X fun k => Polynomial.C (aux_sym_10779 N η T k)
  have aux_sym_5060 : Polynomial.map (algebraMap (aux_sym_9507 N η T) (aux_decl_864 N η)) (aeval vA E) = aeval vK E := by
    have : ⇑(Polynomial.mapRingHom (algebraMap (aux_sym_9507 N η T) (aux_decl_864 N η))) ∘ vA = vK := by
      funext k
      cases k with
      | zero => simp [vA, vK]
      | succ k => simp [vA, vK]
    rw [← Polynomial.coe_mapRingHom, aeval_of_mvpoly_lem_11, this]
  have aux_sym_398 : ∀ z (P : MvPolynomial ℕ ℤ), Polynomial.eval z (aeval vK P) = aeval (aux_decl_83 z (aux_sym_10779 N η T)) P := by
    intro z P
    have : ⇑(Polynomial.evalRingHom z) ∘ vK = aux_decl_83 z (aux_sym_10779 N η T) := by
      funext k
      cases k <;> simp [vK]
    rw [← Polynomial.coe_evalRingHom, aeval_of_mvpoly_lem_11, this]
  have aux_sym_2511 : Polynomial.derivative (aeval vK E) = aeval vK (pderiv 0 E) := by
    have := aeval_eq_of_derivation_lem_3 (Polynomial.derivative' : Derivation (aux_decl_864 N η) _ _) vK {0} ?_ E
    · simpa [vK] using this
    · intro k hk
      cases k with
      | zero => simp at hk
      | succ k => simp [vK]
  have hK : aeval vK E ≠ 0 := by
    intro h_step_51736
    have := congrArg (Polynomial.eval (intermediateFieldDef_3 N η i)) (congrArg Polynomial.derivative h_step_51736)
    rw [aux_sym_2511, aux_sym_398, Polynomial.derivative_zero, Polynomial.eval_zero, ← h_step_21337] at this
    apply h1
    rw [← complex_eq_lem_325 hT hi, ← aux_eq_lem_218, this, ZeroMemClass.coe_zero]
  have hp0 : aeval vA E ≠ 0 := fun hp => hK (by rw [← aux_sym_5060, hp, Polynomial.map_zero])
  have aux_sym_5102 : (aeval vA E).eval₂ (algebraMap (aux_sym_9507 N η T) (aux_decl_864 N η)) (intermediateFieldDef_3 N η i) = 0 := by
    rw [← Polynomial.eval_map, aux_sym_5060, aux_sym_398, ← aux_sym_1515]
    have : (((Q.getD i []).val (aux_decl_83 (intermediateFieldDef_3 N η i) (aux_sym_10779 N η T)) : aux_decl_864 N η) : ℂ) = 0 := by
      rw [aux_eq_lem_218, complex_eq_lem_325 hT hi]
      exact h0
    exact_mod_cast this
  exact ⟨aeval vA E, hp0, aux_sym_5102⟩

theorem of_list_lem_28 (h : mvpolyCoeffMultisetDef) (hT : ∀ i ∈ T, i < N) {Q : List AuxNs44} (hQ : AuxNs141 N T Q η)
    (y : aux_decl_864 N η) : IsAlgebraic (aux_sym_9507 N η T) y ∧ aux_sym_96 N η T y := by
  have hy : y ∈ IntermediateField.adjoin ℚ (Set.range fun i : Fin N => intermediateFieldDef_3 N η i) := by
    rw [intermediate_field_eq_lem_32]
    exact IntermediateField.mem_top
  induction hy using IntermediateField.adjoin_induction with
  | mem y hy =>
    obtain ⟨i, rfl⟩ := hy
    exact ⟨of_list_lem_23 h hT hQ i.2, ⟨1, by simp, of_mvpoly_lem_285 _ _⟩⟩
  | algebraMap q =>
    have hm : algebraMap ℚ (aux_decl_864 N η) q ∈ aux_sym_9507 N η T := Subalgebra.algebraMap_mem _ q
    exact ⟨isAlgebraic_algebraMap (⟨_, hm⟩ : aux_sym_9507 N η T), aux_lem_19404 hm⟩
  | add y z _ _ hy hz => exact ⟨hy.1.add hz.1, hy.2.add hz.2⟩
  | inv y _ hy => exact ⟨IsAlgebraic.inv_iff.mpr hy.1, hy.2.aux_decl_130 hy.1⟩
  | mul y z _ _ hy hz => exact ⟨hy.1.mul hz.1, hy.2.mul hz.2⟩

theorem of_list_lem_33 (h : mvpolyCoeffMultisetDef) (hT : ∀ i ∈ T, i < N) (hgen : AuxNs4317 T η) {Q : List AuxNs44}
    (hQ : AuxNs141 N T Q η) : IsTranscendenceBasis ℚ (aux_sym_10772 N η T) := by
  refine isTranscendenceBasis_iff_algebraicIndependent_isAlgebraic.mpr
    ⟨?_, ⟨fun y => (of_list_lem_28 h hT hQ y).1⟩⟩
  refine AlgebraicIndependent.of_comp (aux_decl_864 N η).val ?_
  have : ((aux_decl_864 N η).val ∘ aux_sym_10772 N η T) = fun l => η (T.get l) := by
    funext l
    exact complex_eq_lem_564 N η (hT _ (List.get_mem T l))
  rw [this]
  exact hgen

theorem aux_lem_6477 (h : mvpolyCoeffMultisetDef) (hT : ∀ i ∈ T, i < N) {Q : List AuxNs44} (hQ : AuxNs141 N T Q η) {k : ℕ}
    (y : Fin k → aux_decl_864 N η) : ∃ D : MvPolynomial ℕ ℤ, aeval (aux_sym_10779 N η T) D ≠ 0 ∧ ∀ j, AuxNs4323 N η T D (y j) := by
  choose D hD hP using fun j => (of_list_lem_28 h hT hQ (y j)).2
  refine ⟨∏ j, D j, by rw [map_prod]; exact Finset.prod_ne_zero_iff.mpr fun j _ => hD j, fun j => ?_⟩
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
  exact (hP j).aux_lem_129 (by rw [map_prod]; exact Finset.prod_ne_zero_iff.mpr fun i _ => hD i)

end aux_sym_5167.AuxNs5782.AuxNs483
