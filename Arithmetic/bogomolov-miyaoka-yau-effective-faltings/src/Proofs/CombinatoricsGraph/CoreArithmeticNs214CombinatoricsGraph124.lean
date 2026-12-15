module

public import Proofs.CombinatoricsGraph.CoreArithmeticNs214CombinatoricsGraphEq
public import Proofs.CombinatoricsGraph.CoreArithmeticNs214CoreArithmeticEq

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

variable {l T T' z D₀ mvpolyPolyDef_182 km σ₁ h_step_hyp_53514 : ℕ} [hz : Fact (2 ≤ z)] {𝓜 : MatrixLinearNs2886 l} {mvpolyPolyDef_780 : Val} {Pl U C : Type} [Fintype Pl]
  [Fintype U] [Fintype C]

abbrev combinatoricsGraphDef_124 (h : CombinatoricsGraphNs380 𝓜 mvpolyPolyDef_780) (D₀ mvpolyPolyDef_182 z : ℕ) [Fact (2 ≤ z)] (P : CoreArithmeticStruct58) (p : TensorLiouvilleNs32) (km σ₁ h_step_hyp_53514 : ℕ) {MatrixLinearNs1324 : Type}
    [Fintype MatrixLinearNs1324] (f : (MatrixLinearNs1324 → ArtinGaloisJoinNs l) → ConvexMeasureNs1494) : CoreArithmeticNs3622 :=
  ⟨combinatoricsGraphDef_160 h D₀ mvpolyPolyDef_182, MatrixLinearNs1324, z, ⟨1, 0, z, .refl _, le_rfl⟩, P, p, 0, km, σ₁, h_step_hyp_53514, f⟩

def CombinatoricsGraphNs1088.polynomial_rings_le_of_nat_deg_lem {A : Type} (ε : BitHypercube T' × BitHypercube l ≃+ BitHypercube T) (arg : C → A → BitHypercube T × (Pl ⊕ U)) (φ : C → (A → F) → ConvexMeasureNs1494)
    (t₀ : A) : CombinatoricsGraphNs1088 C A Pl U → Bool → (Option A → ArtinGaloisJoinNs l) → ConvexMeasureNs1494
  | .inl c, false => fun a => propIndicator (a (some c.2) = a none)
  | .inl c, true => if c.2 = t₀ then fun a => ∏ q, φ c.1 fun r => a (some r) (q + (ε.symm (arg c.1 r).1).2) else 1
  | .inr _, _ => 1

lemma CombinatoricsGraphNs1088.prod_eq_lem_282 {A : Type} [Fintype A] (ε : BitHypercube T' × BitHypercube l ≃+ BitHypercube T) (arg : C → A → BitHypercube T × (Pl ⊕ U))
    (φ : C → (A → F) → ConvexMeasureNs1494) (t₀ : A) (a : CombinatoricsGraphNs1088 C A Pl U × BitHypercube T' → Option A → ArtinGaloisJoinNs l) :
    ∏ v, ∏ b, CombinatoricsGraphNs1088.polynomial_rings_le_of_nat_deg_lem ε arg φ t₀ v.1 b (a v) = propIndicator (∀ c t g, a (.inl (c, t), g) (some t) = a (.inl (c, t), g) none) *
      ∏ g, ∏ c, ∏ q, φ c fun r => a (.inl (c, t₀), g) (some r) (q + (ε.symm (arg c r).1).2) := by
  rw [Fintype.prod_prod_type_right]
  simp only [Fintype.prod_sum_type, Fintype.prod_prod_type, Fintype.prod_bool, CombinatoricsGraphNs1088.polynomial_rings_le_of_nat_deg_lem, ite_apply, Pi.one_apply,
    prod_const_one, mul_one, prod_mul_distrib, prod_ite_eq', mem_univ, ite_true, prod_eq_lem_438]
  rw [mul_comm]
  exact congrArg (· * _) (core_arithmetic_eq_lem_7614 ⟨fun h c t g => h g (c, t), fun h g c => h c.1 c.2 g⟩)

lemma sum_prod_le_lem_56 : card (@ArtinGaloisNs1916 mvpolyPolyDef_780) = mvpolyPolyDef_780.a + 3 := by simp [add_comm]

lemma combinatorics_graph_prop_of_sum_prod_lem_2 (h : CombinatoricsGraphNs380 𝓜 mvpolyPolyDef_780) (hm : 2 * 2 ^ l ≤ mvpolyPolyDef_182) (ha : mvpolyPolyDef_780.a + 3 ≤ z) {P : CoreArithmeticStruct58} {p : TensorLiouvilleNs32}
    (hV : mvpolyPolyDef_780.ConvexMeasureSitesNs2 D₀ 0 P.i₀) (ε : BitHypercube T' × BitHypercube l ≃+ BitHypercube T) (arg : C → @ArtinGaloisNs1916 mvpolyPolyDef_780 → BitHypercube T × (Pl ⊕ U))
    (rel : C → @CoreArithmeticNs638 mvpolyPolyDef_780) {f : (BitHypercube T → Pl → F) → ConvexMeasureNs1494}
    (hf : ∀ x, f x = ∑ u : BitHypercube T → U → F, ∏ g, ∏ c, @CoreArithmeticNs638.ev mvpolyPolyDef_780 (rel c) fun t =>
      Sum.elim (x (g + (arg c t).1)) (u (g + (arg c t).1)) (arg c t).2)
    {σ : Equiv.Perm (CombinatoricsGraphNs1088 C (@ArtinGaloisNs1916 mvpolyPolyDef_780) Pl U)} {ρ : Equiv.Perm (@ArtinGaloisNs1916 mvpolyPolyDef_780)} (s1 : ∀ p, CombinatoricsGraphNs1088.combinatoricsGraphDef_34 arg (σ p) = CombinatoricsGraphNs1088.combinatoricsGraphDef_34 arg p)
    (s2 : ∀ (β : Type) (w : _ → β), (∀ p, w p = w (σ p)) → ∀ p q, CombinatoricsGraphNs1088.combinatoricsGraphDef_34 arg q = CombinatoricsGraphNs1088.combinatoricsGraphDef_34 arg p → w p = w q)
    (r2 : ∀ (β : Type) (w : _ → β), (∀ t, w t = w (ρ t)) → ∀ t t', w t = w t') (ArtinGaloisNs636 : (Empty → F) → Prop)
    {f' : (Pl × BitHypercube T' → ArtinGaloisJoinNs l) → ConvexMeasureNs1494} (hf' : ∀ x, f' x = f fun g q => x (q, (ε.symm g).1) (ε.symm g).2) :
    AbelianHeightsNs16 (combinatoricsGraphDef_124 h D₀ mvpolyPolyDef_182 z P p km σ₁ h_step_hyp_53514 f') 0 (card (CombinatoricsGraphNs1088 C (@ArtinGaloisNs1916 mvpolyPolyDef_780) Pl U × BitHypercube T') * (mvpolyPolyDef_780.a + 6)) ArtinGaloisNs636 (fun _ => f')
      fun _ (a : CombinatoricsGraphNs1088 C (@ArtinGaloisNs1916 mvpolyPolyDef_780) Pl U × BitHypercube T' → Option (@ArtinGaloisNs1916 mvpolyPolyDef_780) → ArtinGaloisJoinNs l) =>
        propIndicator ((∀ p g, a (p, g) none = a (σ p, g + (CombinatoricsGraphNs1088.IsTensorLiouvilleLtPred ε arg p - CombinatoricsGraphNs1088.IsTensorLiouvilleLtPred ε arg (σ p))) none) ∧
          ∀ p g r, a (p, g) (some r) = a (CombinatoricsGraphNs1088.IsAbsExistsPred256 ρ p, g) (some r)) := by
  have matrix_linear_ne_zero_lem_38 := hz.out
  refine ⟨Bool, inferInstance, fun v i _ => CombinatoricsGraphNs1088.matrix_linear_le_lem_32 v i, fun v b _ => CombinatoricsGraphNs1088.polynomial_rings_le_of_nat_deg_lem ε arg (fun c => @CoreArithmeticNs638.ev mvpolyPolyDef_780 (rel c))
    (.inl 0) v.1 b, by simp [CoreArithmeticNs104.matrix_linear_le_lem_4]; omega, by simp [CoreArithmeticNs104.matrix_linear_le_lem_4]; omega,
    fun _ _ => (CoreArithmeticNs16.const _).mono (by simp [CoreArithmeticNs104.matrix_linear_le_lem_4]) zero_le, fun _ _ => (CoreArithmeticNs16.const _).mono (by simp [CoreArithmeticNs104.matrix_linear_le_lem_4]) zero_le,
    ?_, fun κ _ => ?_, fun κ o => CombinatoricsGraphNs1088.combinatorics_graph_eq_lem_1610 o, fun κ x => ?_⟩
  · rintro ⟨c | c, g⟩ (_ | _) _
    · exact CombinatoricsGraphNs916.eq h ..
    · simp only [CombinatoricsGraphNs1088.polynomial_rings_le_of_nat_deg_lem]
      split_ifs
      exacts [CombinatoricsGraphNs916.computable_abs_exists_lem h hV hm (rel c.1) some _, CombinatoricsGraphNs916.mvpoly_poly_eq_lem]
    all_goals exact CombinatoricsGraphNs916.mvpoly_poly_eq_lem
  · refine (sum_le_card_nsmul _ _ (card (Option (@ArtinGaloisNs1916 mvpolyPolyDef_780)) + card Bool) fun v _ =>
      add_le_add (card_le_univ _) (card_le_univ _)).trans ?_
    rw [Fintype.card_option, sum_prod_le_lem_56, Fintype.card_bool]
    exact le_rfl
  · dsimp only
    rw [hf', hf]
    simp only [← CombinatoricsGraphNs1088.prod_eq_lem_60 ε arg x (fun c => @CoreArithmeticNs638.ev mvpolyPolyDef_780 (rel c)) (.inl 0)]
    refine (CombinatoricsGraphNs1088.sum_eq_lem_48 ε arg x s1 s2 r2 fun a => ∏ g, ∏ c, ∏ q, @CoreArithmeticNs638.ev mvpolyPolyDef_780 (rel c) fun r =>
      a (.inl (c, .inl 0), g) (some r) (q + (ε.symm (arg c r).1).2)).trans (sum_congr rfl fun a _ => ?_)
    rw [prod_mul_distrib, prod_eq_lem_438, CombinatoricsGraphNs1088.prod_eq_lem_282, ← mul_assoc, mul_right_comm, tensor_liouville_eq_zero_lem_10, tensor_liouville_eq_zero_lem_10]
    exact congrArg (· * _) (core_arithmetic_eq_lem_7614 ⟨fun k => ⟨⟨k.1, k.2⟩, k.3, k.4⟩, fun k => ⟨k.1.1, k.1.2, k.2.1, k.2.2⟩⟩)

lemma combinatorics_graph_le_lem_1444 {A : Type} [Fintype A] {y : ℕ} (hA : 3 ≤ card A) (hy : 1 ≤ y) (hP : card Pl ≤ y) (hU : card U ≤ y)
    (hC : card C ≤ y) : card (CombinatoricsGraphNs1088 C A Pl U) ≤ 2 * card A * y := by
  have := Nat.mul_le_mul_right (card A) hC
  have := Nat.mul_le_mul_right y hA
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_option]
  nlinarith

theorem wittSubspaceDef_60 (h : CombinatoricsGraphNs380 𝓜 mvpolyPolyDef_780) (hm : 2 * 2 ^ l ≤ mvpolyPolyDef_182) (ha : mvpolyPolyDef_780.a + 3 ≤ z) {P : CoreArithmeticStruct58} {p : TensorLiouvilleNs32}
    (hV : mvpolyPolyDef_780.ConvexMeasureSitesNs2 D₀ 0 P.i₀) {D : Type} [Fintype D] (hD : 4 ≤ card D) (ε : BitHypercube T' × BitHypercube l ≃+ BitHypercube T) {y : ℕ}
    (hy : 1 ≤ y) (hP : card Pl ≤ y) {f : (BitHypercube T → Pl → F) → ConvexMeasureNs1494} (hf : @TensorLiouvilleNs180 mvpolyPolyDef_780 _ _ y f) {B : ℕ}
    (hB : B = card D * (2 * ((mvpolyPolyDef_780.a + 3) ^ 2 * y * 2 ^ T'))) :
    MatrixLinearNs1270 (combinatoricsGraphDef_124 h D₀ mvpolyPolyDef_182 z P p km σ₁ h_step_hyp_53514 fun x : Pl × BitHypercube T' → ArtinGaloisJoinNs l => f fun g q => x (q, (ε.symm g).1) (ε.symm g).2)
      0 D 0 B (mvpolyPolyDef_780.a + 3) (2 * (mvpolyPolyDef_780.a + 3) * y) T' B (B ^ 2) := by
  obtain ⟨U, C, _, _, arg, rel, h1, h2, h3⟩ := hf
  obtain ⟨σ, s1, s2⟩ := combinatorics_graph_eq_lem_1134 (CombinatoricsGraphNs1088.combinatoricsGraphDef_34 arg)
  obtain ⟨ρ, r2⟩ := combinatorics_graph_eq_lem_26 (@ArtinGaloisNs1916 mvpolyPolyDef_780)
  obtain ⟨β, hβ⟩ : ∃ β : D → Bool, β.Surjective := by
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := Bool) (β := D) (le_trans (by simp) hD)
    exact ⟨_, Function.invFun_surjective e.injective⟩
  obtain ⟨α, hα⟩ : ∃ α, α = mvpolyPolyDef_780.a + 3 := ⟨_, rfl⟩
  let en : Fin α ≃ @ArtinGaloisNs1916 mvpolyPolyDef_780 := (Fintype.equivFinOfCardEq (sum_prod_le_lem_56.trans hα.symm)).symm
  have hY : card (CombinatoricsGraphNs1088 C (@ArtinGaloisNs1916 mvpolyPolyDef_780) Pl U) ≤ 2 * α * y := by
    simpa only [sum_prod_le_lem_56, hα] using combinatorics_graph_le_lem_1444 (A := @ArtinGaloisNs1916 mvpolyPolyDef_780) (sum_prod_le_lem_56 ▸ Nat.le_add_left ..) hy hP h1 h2
  have hX : card (CombinatoricsGraphNs1088 C (@ArtinGaloisNs1916 mvpolyPolyDef_780) Pl U × BitHypercube T') * α ≤ 2 * (α ^ 2 * y * 2 ^ T') := by
    rw [Fintype.card_prod]
    exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul hY (by simp : _ ≤ 2 ^ T'))).trans_eq (by ring)
  have hS := combinatorics_graph_prop_of_sum_prod_lem_2 (km := km) (σ₁ := σ₁) (h_step_hyp_53514 := h_step_hyp_53514) (p := p) h hm ha hV ε arg rel h3 s1 s2 r2 (CoreArithmeticNs3170 σ₁ nofun)
    fun _ => rfl
  rw [← hα] at hB ha ⊢
  generalize hN : card (CombinatoricsGraphNs1088 C (@ArtinGaloisNs1916 mvpolyPolyDef_780) Pl U × BitHypercube T') = prop_fld_2348 at hX hS
  have hB' : card D * (prop_fld_2348 * α) ≤ B := hB ▸ Nat.mul_le_mul_left _ hX
  have val_fld_3474 : 4 * (prop_fld_2348 * α) ≤ B := (Nat.mul_le_mul_right _ hD).trans hB'
  have hl : ∀ k, cond (β k) α 1 ≤ α := fun k => by cases β k; exacts [by simp; omega, le_rfl]
  let π : Bool → Equiv.Perm (CombinatoricsGraphNs1088 C (@ArtinGaloisNs1916 mvpolyPolyDef_780) Pl U × BitHypercube T') := fun b => Equiv.prodShear (cond b (CombinatoricsGraphNs1088.IsAbsExistsPred256 ρ) σ) fun p =>
    Equiv.addRight (cond b 0 (CombinatoricsGraphNs1088.IsTensorLiouvilleLtPred ε arg p - CombinatoricsGraphNs1088.IsTensorLiouvilleLtPred ε arg (σ p)))
  let cell : Bool → Fin z → Option (@ArtinGaloisNs1916 mvpolyPolyDef_780) := fun b j =>
    cond b (if e : j.1 < α then some (en ⟨j, e⟩) else none) none
  refine ⟨_, _, ⟨(.inr none, 0)⟩, fun k => π (β k), card D * (prop_fld_2348 * α ^ 2), ?_, ⟨_, _, .refl _, hY, fun k =>
    combinatorics_graph_iff_lem_372.2 ⟨_, fun p => cond (β k) 0 (CombinatoricsGraphNs1088.IsTensorLiouvilleLtPred ε arg p - CombinatoricsGraphNs1088.IsTensorLiouvilleLtPred ε arg (σ p)), fun _ _ => rfl⟩⟩,
    ⟨Empty, Option (@ArtinGaloisNs1916 mvpolyPolyDef_780), inferInstance, inferInstance, fun k _ => cell (β k), fun k _ _ => cond (β k) α 1, nofun,
      _, by simp, CoreArithmeticLawsNs.core_arithmetic_eq_lem_114 _, (hS.mono le_rfl ?_).congr fun ω a => core_arithmetic_eq_lem_7614 ?_, fun _ _ => CoreArithmeticNs1426.const _,
      fun k _ _ => ?_, fun ω _ => ?_⟩, ?_⟩
  · rw [hN, Nat.cast_le]
    nlinarith [Nat.zero_le (prop_fld_2348 * mvpolyPolyDef_780.a)]
  · nlinarith [Nat.zero_le (prop_fld_2348 * mvpolyPolyDef_780.a)]
  · refine (hβ.forall (p := fun b => ∀ o (j : Fin z), j.1 < cond b α 1 →
      a o (cell b j) = a (π b o) (cell b j))).symm.trans (Bool.forall_bool.trans (and_congr ?_ ?_))
    · exact ⟨fun k p g => k (p, g) ⟨0, by omega⟩ one_pos, fun k o _ _ => k o.1 o.2⟩
    · refine ⟨fun k p g r => ?_, fun k o j hj => ?_⟩
      · simpa [cell, π] using k (p, g) ⟨en.symm r, (en.symm r).2.trans_le ha⟩ (en.symm r).2
      · simpa [cell, π, show j.1 < α from hj] using k o.1 o.2 (en ⟨j, hj⟩)
  · exact hl k
  · refine (sum_le_card_nsmul _ _ (prop_fld_2348 * α ^ 2 : ℝ) fun k _ => (sum_le_card_nsmul _ _ (α ^ 2 : ℝ) fun o _ => ?_).trans
      (by rw [card_univ, hN, nsmul_eq_mul])).trans (by rw [card_univ, nsmul_eq_mul])
    exact pow_le_pow_left₀ (by positivity) (Nat.cast_le.2 (hl k)) 2
  · rw [hN]
    refine le_trans (le_of_eq ?_) (pow_le_pow_left₀ (by positivity) (Nat.cast_le.2 hB') 2)
    push_cast
    ring

end
end PlacedTensorLiouville.PlaquetteModels.CoreArithmeticNs214
