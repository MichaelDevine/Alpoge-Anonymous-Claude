import Proofs.ArtinGalois.UniformBoundsSurjExistsPred12

set_option autoImplicit false
noncomputable section
namespace UniformBounds.ArtinGaloisNs3108
open MvPolynomial IntermediateField DynamicalSetting Set UniformBounds.GeneralPosition
variable {k : Type} [Field k] {N : ℕ}

theorem mvpoly_poly_le_of_ncard_lem {α β : Type} {s : Set α} (hs : s.Finite) (f : α → Set β) (b : ℕ∞) (h : ∀ i ∈ s, (f i).encard ≤ b) : (⋃ i ∈ s, f i).encard ≤ s.encard * b := by
  induction s, hs using Set.Finite.induction_on with
  | empty => simp
  | insert ha _ ih =>
    rw [biUnion_insert, encard_insert_of_notMem ha, add_mul, one_mul, add_comm]
    exact (encard_union_le _ _).trans (add_le_add (h _ (mem_insert _ _)) (ih fun i hi => h i (mem_insert_of_mem _ hi)))

def IsMvpolyPolyIdealIffPred26 (Z : Set (Fin N → k)) : Ideal (MvPolynomial (Fin N) k) := ⨅ x ∈ Z, RingHom.ker (eval x)
theorem ideal_prime_iff_of_mvpoly_poly_lem {Z : Set (Fin N → k)} {P : MvPolynomial (Fin N) k} : P ∈ IsMvpolyPolyIdealIffPred26 Z ↔ ∀ x ∈ Z, eval x P = 0 := by
  simp only [IsMvpolyPolyIdealIffPred26, Ideal.mem_iInf, RingHom.mem_ker]
theorem prime_eq_lem_70 {X Z : Set (Fin N → k)} (h : Irred X Z) : (IsMvpolyPolyIdealIffPred26 Z).IsPrime := by
  refine ⟨fun e => ?_, fun {A B} q => ?_⟩
  · obtain ⟨x, hx⟩ := h.2.1
    simpa using ideal_prime_iff_of_mvpoly_poly_lem.1 ((Ideal.eq_top_iff_one _).1 e) x hx
  · simpa only [ideal_prime_iff_of_mvpoly_poly_lem] using h.2.2 A B (ideal_prime_iff_of_mvpoly_poly_lem.1 q)
theorem artin_galois_le_lem_734 {X Z : Set (Fin N → k)} (h : Irred X Z) : (IsMvpolyPolyIdealIffPred26 Z).height ≤ N := by
  have := Ideal.height_le_ringKrullDim_of_ne_top (prime_eq_lem_70 h).ne_top
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field, zero_add, ENat.card_eq_coe_fintype_card, Fintype.card_fin] at this
  exact WithBot.coe_le_coe.1 this
theorem artin_galois_subset_lem_18 {X Z : Set (Fin N → k)} (h : Irred X Z) : Z ⊆ X := by
  obtain ⟨T, rfl⟩ := h.1
  exact fun _ hx => hx.1
theorem tensor_liouville_le_lem_94 {δ δ' : ℕ} (h : δ ≤ δ') {X : Set (Fin N → k)} (c : GeneralPosition.CutOutInWeight δ X) : GeneralPosition.CutOutInWeight δ' X := c.imp fun _ c => ⟨fun A hA => (c.1 A hA).trans h, c.2⟩
theorem artin_galois_eq_lem_3634 {δ δ' : ℕ} (h : δ ≤ δ') {X : Set (Fin N → k)} (c : GeneralPosition.Dominates δ X) : GeneralPosition.Dominates δ' X := by
  obtain ⟨L, _, _, ξ, a, b, W, h1, h2, h3, h4, h5⟩ := c
  refine ⟨L, inferInstance, inferInstance, ξ, fun i => if q : i.1 < δ then a ⟨i, q⟩ else 0, b, W, h1, fun i => ?_, h3.trans h, h4.trans (le_antisymm ?_ ?_), h5⟩
  · by_cases q : i.1 < δ
    · simpa only [q, dite_true] using (h2 _).trans h
    · simp [q]
  · refine adjoin.mono _ _ _ (range_subset_iff.2 fun i => ⟨⟨i, i.2.trans_le h⟩, ?_⟩)
    simp only [i.2, dite_true]
  · refine adjoin_le_iff.2 (range_subset_iff.2 fun i => ?_)
    by_cases q : i.1 < δ
    · simp only [q, dite_true]
      exact subset_adjoin k _ ⟨⟨i, q⟩, rfl⟩
    · simp only [q, dite_false, map_zero, zero_div]
      exact zero_mem _

theorem propIndicator (μ : ℕ → ℕ) (Q : Set k → Prop)
    (comp : ∀ δ, ∃ B : ℕ, ∀ X : Set (Fin N → k), GeneralPosition.CutOutInWeight δ X → ∃ 𝒵 : Set (Set (Fin N → k)), 𝒵.encard ≤ B ∧ ⋃₀ 𝒵 = X ∧ ∀ Z ∈ 𝒵, Irred X Z ∧ GeneralPosition.CutOutInWeight B Z)
    (threeSiteGhzOrWittVar : ∀ δ, ∃ B : ℕ, ∀ K, Q K → ∀ X : Set (Fin N → k), GeneralPosition.CutOutInWeight δ X → GeneralPosition.Dominates δ X → ∃ P : MvPolynomial (Fin N) k, P.totalDegree ≤ B ∧ (∃ x ∈ X, eval x P ≠ 0) ∧
      ∀ x ∈ GeneralPosition.points_2 K X, eval x P = 0) (n : ℕ) : ∀ δ, ∃ B : ℕ, ∀ K, Q K → ∀ X : Set (Fin N → k), GeneralPosition.CutOutInWeight δ X → (∀ Z, Irred X Z → (N : ℕ∞) < (IsMvpolyPolyIdealIffPred26 Z).height + n) →
      ∃ 𝒵 : Set (Set (Fin N → k)), 𝒵.encard ≤ B ∧ GeneralPosition.points_2 K X ⊆ ⋃₀ 𝒵 ∧ ∀ Z ∈ 𝒵, Irred X Z ∧ ∃ e ≤ B, GeneralPosition.CutOutInWeight e Z ∧ ¬ GeneralPosition.Dominates (μ e) Z := by
  induction n with
  | zero =>
    intro δ
    obtain ⟨B, hB⟩ := comp δ
    refine ⟨B, fun K _ X c h => ?_⟩
    obtain ⟨𝒵, h1, h2, h3⟩ := hB X c
    refine ⟨𝒵, h1, fun x hx => h2.ge hx.1, fun Z IsConvexMeasureExistsPred82 => ((h Z (h3 Z IsConvexMeasureExistsPred82).1).not_ge ?_).elim⟩
    simpa using artin_galois_le_lem_734 (h3 Z IsConvexMeasureExistsPred82).1
  | succ n ih =>
    intro δ
    obtain ⟨B₁, h₁⟩ := comp δ
    obtain ⟨B₂, h₂⟩ := threeSiteGhzOrWittVar (max B₁ (μ B₁))
    obtain ⟨B₃, h₃⟩ := ih (max B₁ B₂)
    refine ⟨B₁ * (B₃ + 1) + (B₁ + B₃), fun K hK X c h => ?_⟩
    obtain ⟨𝒵, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38, matrix_linear_mem_lem_616⟩ := h₁ X c
    have : ∀ Z ∈ 𝒵, ∃ 𝒴 : Set (Set (Fin N → k)), 𝒴.encard ≤ (B₃ + 1 : ℕ) ∧ GeneralPosition.points_2 K Z ⊆ ⋃₀ 𝒴 ∧
        ∀ Y ∈ 𝒴, Irred X Y ∧ ∃ e ≤ B₁ + B₃, GeneralPosition.CutOutInWeight e Y ∧ ¬ GeneralPosition.Dominates (μ e) Y := fun Z IsConvexMeasureExistsPred82 => by
      obtain ⟨iZ, matrixLinearDef_836⟩ := matrix_linear_mem_lem_616 Z IsConvexMeasureExistsPred82
      by_cases q : GeneralPosition.Dominates (μ B₁) Z
      · obtain ⟨P, p1, ⟨x, hx, p2⟩, core_arithmetic_ne_zero_lem_70⟩ := h₂ K hK Z (tensor_liouville_le_lem_94 (le_max_left _ _) matrixLinearDef_836) (artin_galois_eq_lem_3634 (le_max_right _ _) q)
        obtain ⟨𝒴, core_arithmetic_le_lem_1694, y2, h_val_hyp_172⟩ := h₃ K hK {x ∈ Z | eval x P = 0} (by
          obtain ⟨T, hT, rfl⟩ := matrixLinearDef_836
          refine ⟨insert P T, forall_mem_insert.2 ⟨p1.trans (le_max_right _ _), fun A hA => (hT A hA).trans (le_max_left _ _)⟩, Set.ext fun y => ?_⟩
          exact and_comm.trans (forall_mem_insert (P := fun A => eval y A = 0)).symm) fun Y iY => by
            have := prime_eq_lem_70 iZ
            have := prime_eq_lem_70 iY
            have lt : IsMvpolyPolyIdealIffPred26 Z < IsMvpolyPolyIdealIffPred26 Y := ⟨fun A hA => ideal_prime_iff_of_mvpoly_poly_lem.2 fun y hy => ideal_prime_iff_of_mvpoly_poly_lem.1 hA y (artin_galois_subset_lem_18 iY hy).1,
              fun le => p2 (ideal_prime_iff_of_mvpoly_poly_lem.1 (le (ideal_prime_iff_of_mvpoly_poly_lem.2 fun y hy => (artin_galois_subset_lem_18 iY hy).2)) x hx)⟩
            refine (h Z iZ).trans_le ?_
            rw [Nat.cast_succ, add_comm (n : ℕ∞), ← add_assoc]
            exact add_le_add (Ideal.height_add_one_le_of_lt_of_isPrime lt) le_rfl
        refine ⟨𝒴, core_arithmetic_le_lem_1694.trans (Nat.cast_le.2 B₃.le_succ), fun y hy => y2 ⟨⟨hy.1, core_arithmetic_ne_zero_lem_70 y hy⟩, hy.2⟩, fun Y hY => ?_⟩
        obtain ⟨iY, e, he, abelianHeightsDef_244, coreArithmeticDef_1150⟩ := h_val_hyp_172 Y hY
        refine ⟨⟨?_, iY.2⟩, e, he.trans (Nat.le_add_left _ _), abelianHeightsDef_244, coreArithmeticDef_1150⟩
        obtain ⟨T, -, hT⟩ := abelianHeightsDef_244
        exact ⟨T, Set.ext fun y => ⟨fun hy => ⟨artin_galois_subset_lem_18 iZ (artin_galois_subset_lem_18 iY hy).1, hT.le hy⟩, fun hy => hT.ge hy.2⟩⟩
      · refine ⟨{Z}, by rw [encard_singleton]; exact Nat.one_le_cast.2 B₃.succ_pos, fun y hy => ⟨Z, rfl, hy.1⟩, ?_⟩
        rintro _ rfl
        exact ⟨iZ, B₁, Nat.le_add_right _ _, matrixLinearDef_836, q⟩
    choose! f f1 f2 linear_recurrence_eq_lem_228 using this
    refine ⟨⋃ Z ∈ 𝒵, f Z, (mvpoly_poly_le_of_ncard_lem (finite_of_encard_le_coe matrix_linear_mem_lem_1776) f _ f1).trans ?_, fun x hx => ?_, fun Y hY => ?_⟩
    · refine (mul_le_mul' matrix_linear_mem_lem_1776 le_rfl).trans ?_
      rw [← Nat.cast_mul]
      exact Nat.cast_le.2 (Nat.le_add_right _ _)
    · obtain ⟨Z, IsConvexMeasureExistsPred82, abelianHeightsDef_482⟩ := matrix_linear_ne_zero_lem_38.ge hx.1
      obtain ⟨Y, hY, coreArithmeticDef_2510⟩ := f2 Z IsConvexMeasureExistsPred82 ⟨abelianHeightsDef_482, hx.2⟩
      exact ⟨Y, mem_biUnion IsConvexMeasureExistsPred82 hY, coreArithmeticDef_2510⟩
    · obtain ⟨Z, IsConvexMeasureExistsPred82, hY⟩ := mem_iUnion₂.1 hY
      obtain ⟨iY, e, he, q⟩ := linear_recurrence_eq_lem_228 Z IsConvexMeasureExistsPred82 Y hY
      exact ⟨iY, e, he.trans (Nat.le_add_left _ _), q⟩

theorem artin_galois_eq_lem_3696 : UniformBounds.IsArtinGaloisEqPred1536 := by
  intro comp threeSiteGhzOrWittVar μ k _ _ _ N δ d
  obtain ⟨B, hB⟩ := propIndicator μ (fun K => ∃ t : Set k, AlgebraicIndepOn ℚ id t ∧ ∃ K' : IntermediateField (adjoin ℚ t) k, Module.rank (adjoin ℚ t) K' ≤ d ∧ K = K') (comp k N)
    (fun δ => (threeSiteGhzOrWittVar k N δ d).imp fun B hB K ⟨t, ht, K', hK, e⟩ => e ▸ hB t ht K' hK) (N + 1) δ
  exact ⟨B, fun t ht K hK X c => hB K ⟨t, ht, K, hK, rfl⟩ X c fun Z _ => (Nat.cast_lt.2 N.lt_succ_self).trans_le le_add_self⟩

end UniformBounds.ArtinGaloisNs3108
