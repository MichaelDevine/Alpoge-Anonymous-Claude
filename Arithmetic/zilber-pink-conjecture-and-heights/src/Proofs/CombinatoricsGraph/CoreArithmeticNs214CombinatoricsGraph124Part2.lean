module

public import Proofs.CombinatoricsGraph.CoreArithmeticNs214CombinatoricsGraphEqPart3
public import Proofs.CombinatoricsGraph.CoreArithmeticNs214CoreArithmeticEqPart2

@[expose] public section

namespace PlacedTensorLiouville.PlaquetteModels.CoreArithmeticNs214
open Finset CombinatoricsGraphNs1028 Classical
open TensorSpectrum (BitHypercube)
open W (F)
open Comp (LinearRecurrenceNs152)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

variable {l T T' z D₀ mvpolyPolyDef_182 km σ₁ h_step_hyp_53514 : ℕ} [hz : Fact (2 ≤ z)] {𝓜 : MatrixLinearNs2886 l} {mvpolyPolyDef_780 : Val}
  {Pl U C : Type} [Fintype Pl]
  [Fintype U] [Fintype C]

abbrev combinatoricsGraphDef_124 (h : CombinatoricsGraphNs380 𝓜 mvpolyPolyDef_780) (D₀ mvpolyPolyDef_182 z : ℕ) [Fact (2 ≤ z)] (P : CoreArithmeticStruct58) (p : TensorLiouvilleNs32) (km σ₁ h_step_hyp_53514 : ℕ)
    {MatrixLinearNs1324 : Type} [Fintype MatrixLinearNs1324] (f : (MatrixLinearNs1324 → ArtinGaloisJoinNs l) → ConvexMeasureNs1494) : CoreArithmeticNs3622 :=
  ⟨combinatoricsGraphDef_160 h D₀ mvpolyPolyDef_182, MatrixLinearNs1324, z, ⟨1, 0, z, .refl _, le_rfl⟩, P, p, 0, km, σ₁, h_step_hyp_53514, f⟩

def CombinatoricsGraphNs1088.polynomial_rings_le_of_nat_deg_lem {A : Type} (ε : BitHypercube T' × BitHypercube l ≃+ BitHypercube T) (arg : C → A → BitHypercube T × (Pl ⊕ U))
    (φ : C → (A → F) → ConvexMeasureNs1494) (t₀ : A) : CombinatoricsGraphNs1088 C A Pl U → Bool → (Option A → ArtinGaloisJoinNs l) → ConvexMeasureNs1494
  | .inl c, false => fun a => propIndicator (a (some c.2) = a none)
  | .inl c, true => if c.2 = t₀ then
      fun a => ∏ q, φ c.1 fun r => a (some r) (q + (ε.symm (arg c.1 r).1).2) else 1
  | .inr _, _ => 1

lemma CombinatoricsGraphNs1088.prod_eq_lem_282 {A : Type} [Fintype A] (ε : BitHypercube T' × BitHypercube l ≃+ BitHypercube T)
    (arg : C → A → BitHypercube T × (Pl ⊕ U)) (φ : C → (A → F) → ConvexMeasureNs1494) (t₀ : A)
    (a : CombinatoricsGraphNs1088 C A Pl U × BitHypercube T' → Option A → ArtinGaloisJoinNs l) :
    ∏ v, ∏ b, CombinatoricsGraphNs1088.polynomial_rings_le_of_nat_deg_lem ε arg φ t₀ v.1 b (a v) =
      propIndicator (∀ c t g, a (.inl (c, t), g) (some t) = a (.inl (c, t), g) none) *
      ∏ g, ∏ c, ∏ q, φ c fun r => a (.inl (c, t₀), g) (some r) (q + (ε.symm (arg c r).1).2) := by
  rw [Fintype.prod_prod_type_right]
  simp only [Fintype.prod_sum_type, Fintype.prod_prod_type, Fintype.prod_bool, CombinatoricsGraphNs1088.polynomial_rings_le_of_nat_deg_lem, prod_ite_eq',
    mem_univ, if_true, ite_apply, Pi.one_apply, prod_const_one, mul_one, prod_mul_distrib, prod_eq_lem_438]
  rw [mul_comm]
  exact congrArg₂ _ (core_arithmetic_eq_lem_7614 ⟨fun h c t g => h g (c, t), fun h g matrix_linear_le_lem_368 => h matrix_linear_le_lem_368.1 matrix_linear_le_lem_368.2 g⟩) rfl

lemma sum_prod_le_lem_56 : card (@ArtinGaloisNs1916 mvpolyPolyDef_780) = mvpolyPolyDef_780.a + 3 := by
  simp [ArtinGaloisNs1916, add_comm]

lemma combinatorics_graph_prop_of_sum_prod_lem_2 (h : CombinatoricsGraphNs380 𝓜 mvpolyPolyDef_780) (hm : 2 * 2 ^ l ≤ mvpolyPolyDef_182) (ha : mvpolyPolyDef_780.a + 3 ≤ z) {P : CoreArithmeticStruct58} {p : TensorLiouvilleNs32}
    (hV : mvpolyPolyDef_780.ConvexMeasureSitesNs2 D₀ 0 P.i₀) (ε : BitHypercube T' × BitHypercube l ≃+ BitHypercube T) (arg : C → @ArtinGaloisNs1916 mvpolyPolyDef_780 → BitHypercube T × (Pl ⊕ U))
    (rel : C → @CoreArithmeticNs638 mvpolyPolyDef_780) {f : (BitHypercube T → Pl → F) → ConvexMeasureNs1494}
    (hf : ∀ x, f x = ∑ u : BitHypercube T → U → F, ∏ g, ∏ c, @CoreArithmeticNs638.ev mvpolyPolyDef_780 (rel c) fun t =>
      Sum.elim (x (g + (arg c t).1)) (u (g + (arg c t).1)) (arg c t).2)
    {σ : Equiv.Perm (CombinatoricsGraphNs1088 C (@ArtinGaloisNs1916 mvpolyPolyDef_780) Pl U)} {ρ : Equiv.Perm (@ArtinGaloisNs1916 mvpolyPolyDef_780)}
    (s1 : ∀ p, CombinatoricsGraphNs1088.combinatoricsGraphDef_34 arg (σ p) = CombinatoricsGraphNs1088.combinatoricsGraphDef_34 arg p)
    (s2 : ∀ (β : Type) (w : _ → β), (∀ p, w p = w (σ p)) →
      ∀ p q, CombinatoricsGraphNs1088.combinatoricsGraphDef_34 arg q = CombinatoricsGraphNs1088.combinatoricsGraphDef_34 arg p → w p = w q)
    (r2 : ∀ (β : Type) (w : _ → β), (∀ t, w t = w (ρ t)) → ∀ t t', w t = w t')
    (ArtinGaloisNs636 : (Empty → F) → Prop)
    {f' : (Pl × BitHypercube T' → ArtinGaloisJoinNs l) → ConvexMeasureNs1494}
    (hf' : ∀ x, f' x = f fun g q => x (q, (ε.symm g).1) (ε.symm g).2) :
    AbelianHeightsNs16 (combinatoricsGraphDef_124 h D₀ mvpolyPolyDef_182 z P p km σ₁ h_step_hyp_53514 f') 0 (card (CombinatoricsGraphNs1088 C (@ArtinGaloisNs1916 mvpolyPolyDef_780) Pl U × BitHypercube T') * (mvpolyPolyDef_780.a + 6))
      ArtinGaloisNs636 (fun _ => f')
      fun _ (a : CombinatoricsGraphNs1088 C (@ArtinGaloisNs1916 mvpolyPolyDef_780) Pl U × BitHypercube T' → Option (@ArtinGaloisNs1916 mvpolyPolyDef_780) → ArtinGaloisJoinNs l) =>
        propIndicator ((∀ p g, a (p, g) none = a (σ p, g + (CombinatoricsGraphNs1088.IsTensorLiouvilleLtPred ε arg p - CombinatoricsGraphNs1088.IsTensorLiouvilleLtPred ε arg (σ p))) none) ∧
          ∀ p g r, a (p, g) (some r) = a (CombinatoricsGraphNs1088.IsAbsExistsPred256 ρ p, g) (some r)) := by
  have hz' := hz.out
  refine ⟨Bool, inferInstance, fun v i _ => CombinatoricsGraphNs1088.matrix_linear_le_lem_32 v i,
    fun v b _ => CombinatoricsGraphNs1088.polynomial_rings_le_of_nat_deg_lem ε arg (fun c => (rel c).ev) (.inl 0) v.1 b,
    by simp [CoreArithmeticNs104.matrix_linear_le_lem_4, sum_prod_le_lem_56]; omega, by simp [CoreArithmeticNs104.matrix_linear_le_lem_4]; omega,
    fun _ _ => (CoreArithmeticNs16.const _).mono (by simp [CoreArithmeticNs104.matrix_linear_le_lem_4]) zero_le',
    fun _ _ => (CoreArithmeticNs16.const _).mono (by simp [CoreArithmeticNs104.matrix_linear_le_lem_4]) zero_le',
    ?_, ?_, fun _ o => CombinatoricsGraphNs1088.combinatorics_graph_eq_lem_1610 o, ?_⟩
  · rintro ⟨c | p, g⟩ (_ | _) κ
    · exact CombinatoricsGraphNs916.eq h _ _
    · dsimp only [CombinatoricsGraphNs1088.polynomial_rings_le_of_nat_deg_lem]
      split_ifs
      · exact CombinatoricsGraphNs916.computable_abs_exists_lem h hV hm (rel c.1) some _
      · exact CombinatoricsGraphNs916.mvpoly_poly_eq_lem
    all_goals exact CombinatoricsGraphNs916.mvpoly_poly_eq_lem
  · intro κ _
    refine (sum_le_card_nsmul _ _ (mvpolyPolyDef_780.a + 6) fun v _ => ?_).trans (by rw [card_univ, smul_eq_mul])
    unfold absDef
    refine (Nat.add_le_add (card_le_univ _) (card_le_univ _)).trans ?_
    simp only [Fintype.card_option, Fintype.card_bool, sum_prod_le_lem_56]
    omega
  · intro κ x
    simp only [hf', hf]
    rw [Fintype.sum_congr _ _ fun u => (CombinatoricsGraphNs1088.prod_eq_lem_60 ε arg x (fun c => (rel c).ev) (.inl 0) u).symm,
      CombinatoricsGraphNs1088.sum_eq_lem_48 ε arg x s1 s2 r2 fun a => ∏ g, ∏ c, ∏ q, (rel c).ev fun r =>
        a (.inl (c, .inl 0), g) (some r) (q + (ε.symm (arg c r).1).2)]
    refine Fintype.sum_congr _ _ fun a => ?_
    rw [prod_mul_distrib, prod_eq_lem_438, CombinatoricsGraphNs1088.prod_eq_lem_282, ← mul_assoc, tensor_liouville_eq_zero_lem_10, mul_right_comm, tensor_liouville_eq_zero_lem_10]
    exact congrArg (· * _) (core_arithmetic_eq_lem_7614 ⟨fun h => ⟨⟨h.sat, h.own⟩, h.var, h.fac⟩,
      fun h => ⟨h.1.1, h.1.2, h.2.1, h.2.2⟩⟩)

lemma combinatorics_graph_le_lem_1444 {A : Type} [Fintype A] {y : ℕ} (hA : 3 ≤ card A) (hy : 1 ≤ y) (hP : card Pl ≤ y)
    (hU : card U ≤ y) (hC : card C ≤ y) : card (CombinatoricsGraphNs1088 C A Pl U) ≤ 2 * card A * y := by
  simp only [CombinatoricsGraphNs1088, Fintype.card_sum, Fintype.card_prod, Fintype.card_option]
  nlinarith [mul_le_mul_of_nonneg_right hC (Nat.zero_le (card A)),
    mul_le_mul_of_nonneg_right hA (Nat.zero_le y)]

theorem wittSubspaceDef_60 (h : CombinatoricsGraphNs380 𝓜 mvpolyPolyDef_780) (hm : 2 * 2 ^ l ≤ mvpolyPolyDef_182) (ha : mvpolyPolyDef_780.a + 3 ≤ z) {P : CoreArithmeticStruct58} {p : TensorLiouvilleNs32}
    (hV : mvpolyPolyDef_780.ConvexMeasureSitesNs2 D₀ 0 P.i₀) {D : Type} [Fintype D] (hD : 4 ≤ card D)
    (ε : BitHypercube T' × BitHypercube l ≃+ BitHypercube T) {y : ℕ}
    (hy : 1 ≤ y) (hP : card Pl ≤ y) {f : (BitHypercube T → Pl → F) → ConvexMeasureNs1494} (hf : @TensorLiouvilleNs180 mvpolyPolyDef_780 _ _ y f) {B : ℕ}
    (hB : B = card D * (2 * ((mvpolyPolyDef_780.a + 3) ^ 2 * y * 2 ^ T'))) :
    MatrixLinearNs1270 (combinatoricsGraphDef_124 h D₀ mvpolyPolyDef_182 z P p km σ₁ h_step_hyp_53514 fun x : Pl × BitHypercube T' → ArtinGaloisJoinNs l =>
             f fun g q => x (q, (ε.symm g).1) (ε.symm g).2)
      0 D 0 B (mvpolyPolyDef_780.a + 3) (2 * (mvpolyPolyDef_780.a + 3) * y) T' B (B ^ 2) := by
  subst hB
  obtain ⟨U, C, _, _, arg, rel, hU, hC, hf⟩ := hf
  obtain ⟨σ, s1, s2⟩ := combinatorics_graph_eq_lem_1134 (CombinatoricsGraphNs1088.combinatoricsGraphDef_34 (Pl := Pl) arg)
  obtain ⟨ρ, r2⟩ := combinatorics_graph_eq_lem_26 (@ArtinGaloisNs1916 mvpolyPolyDef_780)
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := Bool) (β := D) (by simp; omega)
  obtain ⟨β, hβ⟩ : ∃ β : D → Bool, β.Surjective := ⟨_, Function.invFun_surjective e.injective⟩
  let en : Fin (mvpolyPolyDef_780.a + 3) ≃ @ArtinGaloisNs1916 mvpolyPolyDef_780 := (Fintype.equivFinOfCardEq sum_prod_le_lem_56).symm
  have hX : card (CombinatoricsGraphNs1088 C (@ArtinGaloisNs1916 mvpolyPolyDef_780) Pl U) ≤ 2 * (mvpolyPolyDef_780.a + 3) * y := by
    have := combinatorics_graph_le_lem_1444 (A := @ArtinGaloisNs1916 mvpolyPolyDef_780) (by rw [sum_prod_le_lem_56]; omega) hy hP hU hC
    rwa [sum_prod_le_lem_56] at this
  let π' := fun b : Bool => Equiv.prodShear (cond b (CombinatoricsGraphNs1088.IsAbsExistsPred256 ρ) σ)
    fun p => Equiv.addRight (cond b 0 (CombinatoricsGraphNs1088.IsTensorLiouvilleLtPred ε arg p - CombinatoricsGraphNs1088.IsTensorLiouvilleLtPred ε arg (σ p)))
  let cell : Bool → Fin z → Option (@ArtinGaloisNs1916 mvpolyPolyDef_780) := fun b j =>
    cond b (if hj : j.1 < mvpolyPolyDef_780.a + 3 then some (en ⟨j, hj⟩) else none) none
  have hXB : card (CombinatoricsGraphNs1088 C (@ArtinGaloisNs1916 mvpolyPolyDef_780) Pl U × BitHypercube T') * (mvpolyPolyDef_780.a + 3) ≤
      2 * ((mvpolyPolyDef_780.a + 3) ^ 2 * y * 2 ^ T') := by
    rw [Fintype.card_prod, show card (BitHypercube T') = 2 ^ T' by simp]
    nlinarith [Nat.mul_le_mul_right (2 ^ T') hX]
  refine ⟨_, inferInstance, ⟨(.inr none, 0)⟩, fun k => π' (β k),
    card D * card (CombinatoricsGraphNs1088 C (@ArtinGaloisNs1916 mvpolyPolyDef_780) Pl U × BitHypercube T') * ((mvpolyPolyDef_780.a + 3 : ℕ) : ℝ) ^ 2, ?_,
    ⟨_, inferInstance, Equiv.refl _, hX, fun k => combinatorics_graph_iff_lem_372.2 ⟨_,
      fun p => cond (β k) 0 (CombinatoricsGraphNs1088.IsTensorLiouvilleLtPred ε arg p - CombinatoricsGraphNs1088.IsTensorLiouvilleLtPred ε arg (σ p)),
      fun _ _ => rfl⟩⟩,
    ⟨Empty, Option (@ArtinGaloisNs1916 mvpolyPolyDef_780), inferInstance, inferInstance, fun k _ => cell (β k),
      fun k _ _ => cond (β k) (mvpolyPolyDef_780.a + 3) 1, nofun, _, by simp, CoreArithmeticLawsNs.core_arithmetic_eq_lem_114 _, ?_,
      fun _ _ => CoreArithmeticNs1426.const _,
      fun k _ _ => by show cond _ _ _ ≤ _; cases β k <;> simp, fun ω _ => ?_⟩, ?_⟩
  · exact_mod_cast (Nat.le_mul_of_pos_right _ (by omega)).trans
      ((Nat.le_mul_of_pos_left _ (by omega)).trans (Nat.mul_le_mul_left _ hXB))
  · refine ((combinatorics_graph_prop_of_sum_prod_lem_2 h hm ha hV ε arg rel hf s1 s2 r2 _ fun _ => rfl).mono le_rfl ?_).congr
      fun ω a => core_arithmetic_eq_lem_7614 ?_
    · refine le_trans ?_ (Nat.mul_le_mul_right _ (show 2 ≤ card D by omega))
      nlinarith
    refine ⟨fun H => ⟨fun p g => ?_, fun p g r => ?_⟩, fun ⟨H1, H2⟩ k ⟨p, g⟩ j hj => ?_⟩
    · obtain ⟨k, hk⟩ := hβ false
      simpa [combinatorics_graph_eq_lem_5482, hk, cell, π'] using H k (p, g) ⟨0, by show 0 < z; omega⟩ (by simp [hk])
    · obtain ⟨k, hk⟩ := hβ true
      simpa [combinatorics_graph_eq_lem_5482, hk, cell, π', en] using
        H k (p, g) ⟨(en.symm r).1, by show _ < z; have := (en.symm r).2; omega⟩ (by simp [hk])
    · cases hk : β k
      · simpa [combinatorics_graph_eq_lem_5482, hk, cell, π'] using H1 p g
      · simp only [hk, cond_true] at hj
        simpa [combinatorics_graph_eq_lem_5482, hk, cell, π', hj] using H2 p g _
  · have : ∀ k, cond (β k) (mvpolyPolyDef_780.a + 3) 1 ≤ mvpolyPolyDef_780.a + 3 := fun k => by
      cases β k <;> simp
    exact (sum_le_sum fun k _ => sum_le_sum fun o _ =>
      pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.2 (this k)) 2).trans (by simp [mul_assoc])
  · have := Nat.cast_le (α := ℝ).2
      (pow_le_pow_left₀ zero_le' (Nat.mul_le_mul_left (card D) hXB) 2)
    push_cast at this ⊢
    nlinarith [this]
end
end PlacedTensorLiouville.PlaquetteModels.CoreArithmeticNs214
