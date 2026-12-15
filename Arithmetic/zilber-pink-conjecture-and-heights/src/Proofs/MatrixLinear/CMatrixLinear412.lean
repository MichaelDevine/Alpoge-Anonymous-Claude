import Proofs.MatrixLinear.CWittSubspace50

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.C
open Matrix Complex MatrixLinearNs2372 Filter Topology MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
variable {M : ℕ} {𝔲 : Sub r}

theorem matrix_linear_prop_lem_412 (D : TensorLiouvilleNs16 g r M 𝔲) {σ : ℂ ≃+* ℂ} {p p' : ArtinGaloisNs1088 (g + r)} (h : F.ArtinGaloisNs4 (absDef_574 g r) (co M) σ p p') :
    F.ArtinGaloisNs4 (absDef_574 g r) D.θ σ p p' := by
  obtain ⟨N, hN⟩ := deg_abs_exists_lem D
  refine ⟨h.1, h.2.1, ?_⟩
  rw [show (fun i => σ (D.θ p i)) = prod_eq_lem_2 D.α fun i => σ (co M p i) from funext fun i => by
    simp only [TensorLiouvilleNs16.θ, prod_eq_lem_2, map_finsuppProd, map_pow]]
  exact matrix_linear_prop_of_deg_lem hN h.2.2
theorem matrix_linear_exists_lem_322 (cl : CoreArithmeticNs2082) {c : ℝ} {𝒯 : Finset (Finset (MatrixLinearNs1568 g M))} (hg : CoreArithmeticNs3170 g M c 𝒯) {𝔥 : Lie (g + r)} {T : ArtinGaloisNs1088 (g + r)}
    (a : ConvexMeasureNs1540 𝔥 T) {x : tensorLiouvilleDef_74 g r M → ℂ} (o : MatrixLinearNs2764 𝒯 x) (h : ∀ n P, P.IsHomogeneous n → Over F.AlgebraicNumbers P →
      (∀ y ∈ submoduleAbsDef 𝔥 T, eval (co M y) P = 0) → eval x P = 0) : ∃ y ∈ submoduleAbsDef 𝔥 T, ConvexMeasureNs1122 (co M y) x := by
  obtain ⟨-, -, d, im⟩ := cl g r M c 𝒯 hg 𝔥 T a
  refine im x o fun n P hP z => ?_
  have := d n P hP z
  clear hP z
  induction this using Submodule.span_induction with
  | mem Q q => exact h n Q q.1 q.2.1 q.2.2
  | zero => exact map_zero _
  | add _ _ _ _ a b => rw [map_add, a, b, add_zero]
  | smul t _ _ a => rw [smul_eval, a, mul_zero]

variable (G : PolynomialRingsStruct232) (l : coreArithmeticDef_1042)
include G l
theorem matrix_linear_eq_lem_8302 {V W : Set (ArtinGaloisNs1088 (g + r))} (h : W ⊆ absDef_574 g r) (s : V ⊆ abelian_heights_le_lem_94 (artin_galois_eq_lem_4852 g r M) W) :
    abelian_heights_le_lem_94 (artin_galois_eq_lem_4852 g r M) V ⊆ abelian_heights_le_lem_94 (artin_galois_eq_lem_4852 g r M) W := by
  rintro _ ⟨γ, a, x, b, rfl⟩
  obtain ⟨δ, c, y, d, rfl⟩ := s b
  exact ⟨γ * δ, mul_mem a c, y, d, (core_arithmetic_eq_lem_24950 G l (tensor_liouville_eq_lem_816 l c) (tensor_liouville_eq_lem_816 l a) (h d)).symm⟩
theorem core_arithmetic_exists_lem_986 {𝔥 : Lie (g + r)} {T p : ArtinGaloisNs1088 (g + r)} (a : ConvexMeasureNs1540 𝔥 T) (h : p ∈ abelian_heights_le_lem_94 (artin_galois_eq_lem_4852 g r M) (submoduleAbsDef 𝔥 T)) :
    ∃ h_step_hyp_41076, (ConvexMeasureNs1540 h_step_hyp_41076 p ∧ submoduleAbsDef h_step_hyp_41076 p ⊆ abelian_heights_le_lem_94 (artin_galois_eq_lem_4852 g r M) (submoduleAbsDef 𝔥 T)) ∧ ∀ 𝔲, subsetEqualIndicator g 𝔲 ≤ 𝔥 → subsetEqualIndicator g 𝔲 ≤ h_step_hyp_41076 := by
  obtain ⟨γ, hγ, x, hx, rfl⟩ := h
  obtain ⟨h_step_hyp_41076, c⟩ := matrix_linear_exists_lem_996 G γ 𝔥
  obtain ⟨-, u, t⟩ := matrix_linear_dvd_lem_14 G l (tensor_liouville_eq_lem_816 l hγ) c
  refine ⟨h_step_hyp_41076, ⟨(t x hx.1).2.1 (a.artin_galois_iff_lem_678.1 hx), ?_⟩, u⟩
  rw [← (t x hx.1).2.2.1, a.closed_eq_lem_28 (a.artin_galois_iff_lem_678.1 hx)]
  rintro _ ⟨y, hy, rfl⟩
  exact ⟨γ, hγ, y, hy, rfl⟩

theorem matrix_linear_eq_lem_8392 (mvpoly_poly_eq_lem_1986 : WittSubspaceNs1172) (good : IsAbelianHeightsLtPred4) (coreArithmeticDef_2492 : ConvexMeasureNs1604) (val_lt_lem_128 : IsTensorLiouvilleMemPred4) (gc : IsComplexAnalyticExistsPred40) (artin_galois_eq_lem_5126 : IsAbsMemPred40) (cl : CoreArithmeticNs2082) (core_arithmetic_eq_lem_23704 : AbsStruct78) : IsFinrankLePred20 := by
  refine fun g => ConvexMeasureNs412.mono (good g) fun M _ ⟨c, 𝒯, hg⟩ r 𝔲 D => ?_
  have b := coreArithmeticDef_2492 g r M c 𝒯 hg
  obtain ⟨d0, q, -⟩ := core_arithmetic_eq_lem_23704 g r M c 𝒯 hg 𝔲 D
  obtain ⟨witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, matrix_linear_ne_zero_lem_334⟩ := q F.AlgebraicNumbers
  have key : ∀ 𝔥 T, ConvexMeasureNs1540 𝔥 T → subsetEqualIndicator g 𝔲 ≤ 𝔥 → F.Subvariety (absDef_574 g r) D.polynomial_rings_iff_lem_218 (abelian_heights_le_lem_94 (artin_galois_eq_lem_4852 g r M) (submoduleAbsDef 𝔥 T)) ∧
      F.dim (absDef_574 g r) D.polynomial_rings_iff_lem_218 (abelian_heights_le_lem_94 (artin_galois_eq_lem_4852 g r M) (submoduleAbsDef 𝔥 T)) + Module.finrank ℚ 𝔲 = finrankDef_12 𝔥 T := fun 𝔥 T a u => by
    obtain ⟨x, hx, e, s⟩ := (cl g r M c 𝒯 hg 𝔥 T a).2.1
    have e1 : abelian_heights_le_lem_94 (artin_galois_eq_lem_4852 g r M) (submoduleAbsDef 𝔥 T) = F.core_arithmetic_eq_lem_236 (absDef_574 g r) (co M) F.AlgebraicNumbers x := by
      refine Set.Subset.antisymm ?_ fun y hy => ?_
      · rintro _ ⟨γ, hγ, y, hy, rfl⟩
        exact ⟨polynomial_rings_mem_lem_578 G l (tensor_liouville_eq_lem_816 l hγ) hy.1, fun f m z =>
          (convex_measure_eq_zero_lem_1000 m (((b.mem γ).1 hγ).2 y hy.1)).2 ((s hy).2 f m z)⟩
      · obtain ⟨z, hz, p⟩ := matrix_linear_exists_lem_322 cl hg a (b.off y hy.1) fun n P h o z => hy.2 _ ⟨n, P, h, o, rfl⟩ (z x hx)
        obtain ⟨γ, hγ, e⟩ := b.sep z hz.1 y hy.1 p
        exact ⟨γ, hγ, z, hz, e⟩
    have st : ∀ y ∈ abelian_heights_le_lem_94 (artin_galois_eq_lem_4852 g r M) (submoduleAbsDef 𝔥 T), submoduleAbsDef (subsetEqualIndicator g 𝔲) y ⊆ abelian_heights_le_lem_94 (artin_galois_eq_lem_4852 g r M) (submoduleAbsDef 𝔥 T) := fun y hy =>
      let ⟨_, h, h'⟩ := core_arithmetic_exists_lem_986 G l a hy
      (submodule_exists_lem_20 (h' 𝔲 u) y).trans h.2
    have e2 : abelian_heights_le_lem_94 (artin_galois_eq_lem_4852 g r M) (submoduleAbsDef 𝔥 T) = D.core_arithmetic_eq_lem_236 F.AlgebraicNumbers x := Set.Subset.antisymm
      (fun y hy => ⟨(e1.le hy).1, fun f m => (e1.le hy).2 f (witt_subspace_eq_lem_336 m)⟩)
      (abs_eq_lem_836 ((core_arithmetic_exists_lem_182 _).2 ⟨e1 ▸ core_arithmetic_mem_lem_608 _ _ _ _, st⟩) (artin_galois_mem_lem_1248 _ hx))
    rw [← e, (matrix_linear_ne_zero_lem_334 x hx.1).2.2.2 (e1 ▸ st x (artin_galois_mem_lem_1248 _ hx)), e2, (matrix_linear_ne_zero_lem_334 x hx.1).2.2.1 inferInstance]
    exact ⟨((G.f.val_fld_3504 _ _ _ _ _ D.model).2 d0 _ inferInstance x hx.1).1, rfl⟩
  have artinGaloisDef_260 := fun T h => ((l.val_fld_3830 g r).2.2 T h).2.2.2.2.2 𝔲 D.symm
  refine ⟨⟨?_, ?_, fun p hp => ⟨⟨⟨_, p, (artinGaloisDef_260 p hp).1, le_sup_right, rfl⟩, artin_galois_mem_lem_1248 _ (matrix_linear_mem_lem_1500 _ hp)⟩, ?_⟩,
    fun σ hσ p hp => ?_, fun N => ?_⟩, fun 𝔥 T a u => (key 𝔥 T a u).2⟩
  · obtain ⟨𝔭, T, a, e, h⟩ := tensor_liouville_exists_lem_92 G l (g := g) (r := r)
    refine ⟨𝔭, T, a, fun A m => h A ((artinGaloisDef_260 T a.1).2.1.2.1 A m), ?_⟩
    rw [e]
    refine Set.Subset.antisymm (fun _ => artin_galois_mem_lem_1248 _) ?_
    rintro _ ⟨γ, hγ, y, hy, rfl⟩
    exact polynomial_rings_mem_lem_578 G l (tensor_liouville_eq_lem_816 l hγ) hy
  · rintro _ ⟨𝔥, T, a, u, rfl⟩
    exact ⟨(key 𝔥 T a u).1, matrix_linear_prop_lem_2142 G mvpoly_poly_eq_lem_1986 hg b artin_galois_eq_lem_5126 D fun y hy => (core_arithmetic_exists_lem_986 G l a hy).imp fun _ h => h.1⟩
  · rintro _ ⟨⟨𝔥, T, a, u, rfl⟩, m⟩
    obtain ⟨h_step_hyp_41076, h, h'⟩ := core_arithmetic_exists_lem_986 G l a m
    exact matrix_linear_eq_lem_8302 G l (fun _ h => h.1) ((submodule_exists_lem_20 (sup_le (h.1.matrix_linear_le_lem_1848 l) (h' 𝔲 u)) p).trans h.2)
  · obtain ⟨p', u, mk, co⟩ := gc g r M hg.polynomial_rings_prop_lem_952.1 hg.galois_mem_lem_4 σ hσ p hp
    exact ⟨p', matrix_linear_prop_lem_412 D co, Nat.add_right_cancel ((key _ p' (artinGaloisDef_260 p' mk.tgt).1 le_sup_right).2.trans
      ((val_lt_lem_128 g r σ p p' u 𝔲 mk D.symm).1.trans (key _ p (artinGaloisDef_260 p hp).1 le_sup_right).2.symm))⟩
  · obtain ⟨𝒩, f, h_mem_hyp_2676⟩ := (l.val_fld_1900 g r).2.1 c N hg.red.1
    obtain ⟨s, hs⟩ := b.fin
    refine ((s.finite_toSet.image2 (fun (γ : IsMultiplicativeSpectrumPoint (g + r)) 𝔥 => abelian_heights_le_lem_94 (artin_galois_eq_lem_4852 g r M) (arithmeticAction γ⁻¹.1 '' {x | ConvexMeasureNs1540 𝔥 x})) f)).subset ?_
    rintro _ ⟨-, 𝔥, T, a, z, rfl⟩
    obtain ⟨γ, hγ, red⟩ := (l.val_fld_1226 g r).2.2.2.2.2.2 c hg.red.2 T a.1
    obtain ⟨h_step_hyp_41076, val_lt_lem_128⟩ := matrix_linear_exists_lem_996 G γ 𝔥
    obtain ⟨t1, -, t⟩ := matrix_linear_dvd_lem_14 G l hγ val_lt_lem_128
    obtain ⟨δ, hδ, i, m⟩ := (hs γ hγ).2
    have a' := (t T a.1).2.1 a
    refine ⟨δ, hδ, h_step_hyp_41076, (h_mem_hyp_2676 _ _ red (t1 N z)).1 a', ?_⟩
    dsimp only
    rw [show {x | ConvexMeasureNs1540 h_step_hyp_41076 x} = arithmeticAction γ.1 '' submoduleAbsDef 𝔥 T from (t T a.1).2.2.1 ▸ Set.ext fun x => a'.artin_galois_iff_lem_678.symm, Set.image_image,
      Set.image_congr fun x (h : x ∈ submoduleAbsDef 𝔥 T) => (core_arithmetic_eq_lem_24950 G l hγ (matrix_linear_eq_lem_3084 l i) h.1).symm]
    refine Set.Subset.antisymm (matrix_linear_eq_lem_8302 G l (fun _ h => h.1) ?_) (matrix_linear_eq_lem_8302 G l ?_ fun y hy =>
      ⟨_, inv_mem m, _, ⟨y, hy, rfl⟩, (matrix_linear_eq_lem_4446 G l (tensor_liouville_eq_lem_816 l m) hy.1).symm⟩) <;> rintro _ ⟨y, hy, rfl⟩
    exacts [⟨_, m, y, hy, rfl⟩, polynomial_rings_mem_lem_578 G l (tensor_liouville_eq_lem_816 l m) hy.1]

theorem matrix_linear_eq_lem_12682 (mvpoly_poly_eq_lem_1986 : WittSubspaceNs1172) (good : IsAbelianHeightsLtPred4) (coreArithmeticDef_2492 : ConvexMeasureNs1604) (gc : IsComplexAnalyticExistsPred40) (cl : CoreArithmeticNs2082) : IsMvpolyPolyAbsExistsPred10 := by
  refine fun g => ConvexMeasureNs412.mono (OptimalSubvarieties.ConvexMeasureNs412.core_arithmetic_eq_lem_264 (good g) (good (g + g))) ?_
  rintro M - ⟨⟨c, 𝒯, hg⟩, c₂, h_step_hyp_7054, hg₂⟩ r 𝔮 𝔟 val_fld_1926 val_fld_1400 a a' sl ha hw ha'
  have b := coreArithmeticDef_2492 g r M c 𝒯 hg
  obtain ⟨𝔥, h_iff_hyp_74⟩ := (l.val_fld_366 g r g r).2.2.2 𝔮 𝔟 val_fld_1926 ha.2.1 sl.le.1 sl.le.2.1 sl.le.2.2.1
  have a₂ := (h_iff_hyp_74 _).2 ⟨a, a', rfl, ha, ha', hw⟩
  obtain ⟨π₁, π₂, hπ, mvpoly_poly_ideal_mem_lem_34⟩ := (mvpoly_poly_eq_lem_1986 g r).2 g r M
  let 𝒜 : Set (MvPolynomial (tensorLiouvilleDef_74 g r M × tensorLiouvilleDef_74 g r M) ℂ) := {P | (Over F.AlgebraicNumbers P ∧ ∃ n, P.IsHomogeneous n) ∧
    ∀ x y, ConvexMeasureNs1540 𝔮 x → ConvexMeasureNs1540 val_fld_1926 y → y ∈ submoduleAbsDef 𝔟 x → eval (fun k => co M x k.1 * co M y k.2) P = 0}
  have pp : ∀ P ∈ 𝒜, ∀ {x x' y y' : tensorLiouvilleDef_74 g r M → ℂ}, ConvexMeasureNs1122 x x' → ConvexMeasureNs1122 y y' → eval (fun k => x k.1 * y k.2) P = 0 →
      eval (fun k => x' k.1 * y' k.2) P = 0 := by
    rintro P ⟨⟨-, n, hP⟩, -⟩ x _ y _ ⟨s, -, rfl⟩ ⟨t, -, rfl⟩ e
    rw [← mul_eq_zero_of_right ((s * t) ^ n) e, ← artin_galois_eq_zero_of_mvpoly_poly_lem_26 hP]
    congr 2
    exact funext fun k => mul_mul_mul_comm _ _ _ _
  have key : ∀ p ∈ absDef_574 g r, ∀ p' ∈ absDef_574 g r, (∀ P ∈ 𝒜, eval (fun k => co M p k.1 * co M p' k.2) P = 0) →
      ∃ γ ∈ artin_galois_eq_lem_4852 g r M, ∃ γ' ∈ artin_galois_eq_lem_4852 g r M, ConvexMeasureNs1540 𝔮 (arithmeticAction γ.1 p) ∧ ConvexMeasureNs1540 val_fld_1926 (arithmeticAction γ'.1 p') ∧
        arithmeticAction γ'.1 p' ∈ submoduleAbsDef 𝔟 (arithmeticAction γ.1 p) := fun p hp p' hp' h => by
    obtain ⟨z, hz, s, s0, e⟩ := matrix_linear_exists_lem_322 cl hg₂ a₂ ((coreArithmeticDef_2492 _ _ M c₂ h_step_hyp_7054 hg₂).off _ (((l.val_fld_366 g r g r).1 p p').1.2 ⟨hp, hp'⟩))
      fun n P hP o z => by
        rw [funext (hπ p hp p' hp')]
        refine (eval_rename (fun k => (π₁ k, π₂ k)) (fun k => co M p k.1 * co M p' k.2) P).symm.trans
          (h _ ⟨⟨polynomial_rings_prop_of_mvpoly_poly_lem_910 o _, n, hP.rename_isHomogeneous⟩,
          fun x y a1 a2 a3 => (eval_rename _ _ P).trans ?_⟩)
        have := z _ (a₂.artin_galois_iff_lem_678.2 ((h_iff_hyp_74 _).2 ⟨x, y, rfl, a1, a2, a3⟩))
        rwa [funext (hπ x a1.1 y a2.1)] at this
    obtain ⟨x, y, rfl, a1, a2, a3⟩ := (h_iff_hyp_74 z).1 (a₂.artin_galois_iff_lem_678.1 hz)
    have e1 : ∀ k k', k.1 = none ∨ k'.1 = none → co M p k * co M p' k' = s * (co M x k * co M y k') := fun k k' h => by
      obtain ⟨i, rfl, rfl⟩ := mvpoly_poly_ideal_mem_lem_34 k k' h
      rw [← hπ p hp p' hp', ← hπ x a1.1 y a2.1, e]; rfl
    obtain ⟨u, hu⟩ := (b.off p hp).2 none
    obtain ⟨u', hu'⟩ := (b.off p' hp').2 none
    have n0 := right_ne_zero_of_mul ((e1 (none, u) (none, u') (.inl rfl)).symm.trans_ne (mul_ne_zero hu hu'))
    obtain ⟨γ, hγ, e2⟩ := b.sep p hp x a1.1 (matrix_linear_eq_lem_3008 ⟨_, div_ne_zero (mul_ne_zero s0 (right_ne_zero_of_mul n0)) hu',
      funext fun k => by rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hu', e1 k (none, u') (.inr rfl)]; ring⟩)
    obtain ⟨γ', hγ', matrix_linear_eq_lem_9940⟩ := b.sep p' hp' y a2.1 (matrix_linear_eq_lem_3008 ⟨_, div_ne_zero (mul_ne_zero s0 (left_ne_zero_of_mul n0)) hu,
      funext fun k => by
        rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hu, mul_comm, e1 (none, u) k (.inl rfl)]; ring⟩)
    exact ⟨γ, hγ, γ', hγ', e2 ▸ a1, matrix_linear_eq_lem_9940 ▸ a2, e2 ▸ matrix_linear_eq_lem_9940 ▸ a3⟩
  constructor
  · intro 𝔲 D D₁ u c₀ i
    refine (G.f.val_fld_6430 _ (polynomial_rings_eq_lem_6862 _ _)).2.1 _ ((Set.countable_iUnion (ι := IsMultiplicativeSpectrumPoint (g + r)) (t := fun δ =>
      (fun y => D₁.θ y i / D₁.θ y c₀) '' {y | ConvexMeasureNs1540 𝔮 (arithmeticAction δ.1 a) ∧ y ∈ submoduleAbsDef 𝔟 (arithmeticAction δ.1 a) ∧ ConvexMeasureNs1540 val_fld_1926 y})
      fun δ => Set.Subsingleton.countable ?_).mono ?_)
    · rintro _ ⟨y, hy, rfl⟩ _ ⟨y', hy', rfl⟩
      exact mvpoly_poly_iff_lem_160 ((D₁.sep y' hy'.2.2.1 y hy.2.2.1).2 (artin_galois_mem_lem_1248 _
        ((l.val_fld_3704 g r 𝔮 𝔟 val_fld_1926 𝔲 val_fld_1400 _ y' sl u hy'.1 hy'.2.1 hy'.2.2).2.2.le ⟨hy.2.1, hy'.2.2.artin_galois_iff_lem_678.2 hy.2.2⟩))) _ _
    rintro _ ⟨σ, fx, rfl⟩
    have matrixMatrixDef_222 : ∀ t ∈ F.AlgebraicNumbers, σ t = t := fun t h => fx t ((le_sup_left : F.AlgebraicNumbers ≤ _) h)
    obtain ⟨p, -, -, c1⟩ := gc g r M hg.polynomial_rings_prop_lem_952.1 hg.galois_mem_lem_4 σ (matrixMatrixDef_222 _ (artin_galois_mem_lem_34 hg.polynomial_rings_prop_lem_952.1)) a ha.1
    obtain ⟨p', -, -, c2⟩ := gc g r M hg.polynomial_rings_prop_lem_952.1 hg.galois_mem_lem_4 σ (matrixMatrixDef_222 _ (artin_galois_mem_lem_34 hg.polynomial_rings_prop_lem_952.1)) a' ha'.1
    obtain ⟨γ, hγ, γ', hγ', a1, a2, a3⟩ := key p c1.2.1 p' c2.2.1 fun P m => pp P m c1.2.2 c2.2.2 (by
      have := congrArg σ (m.2 a a' ha ha' hw)
      simp only [eval_eq, map_sum, map_mul, map_prod, map_pow, map_zero, matrixMatrixDef_222 _ (m.1.1 _)] at this ⊢
      exact this)
    obtain ⟨δ, hδ, x, hx, e⟩ := (D.sep a ha.1 _ a1.1).1 (matrix_linear_eq_lem_12252 (matrix_linear_eq_lem_12252 (polynomial_rings_eq_lem_1118 (D.matrix_linear_ne_zero_of_matrix_lem_2 ha.1) fx)
      (matrix_linear_prop_lem_412 D c1).2.2) (D.combinatorics_graph_prop_lem_1018 G l hγ c1.2.1))
    have core_arithmetic_le_lem_4728 := tensor_liouville_eq_lem_816 l hδ
    have w := submodule_exists_lem_20 u _ (((matrix_linear_dvd_lem_14 G l core_arithmetic_le_lem_4728 ((l.val_fld_1450 g r _ ((l.val_fld_346 g r).2.2.1 δ core_arithmetic_le_lem_4728).1).2.1 𝔲)).2.2 a ha.1).2.2.1.le
      ⟨x, hx, e.symm⟩)
    refine Set.mem_iUnion.2 ⟨δ, _, ⟨⟨polynomial_rings_mem_lem_578 G l core_arithmetic_le_lem_4728 ha.1, ha.2.1, ?_⟩, ⟨a3.1, ?_⟩, a2⟩, ?_⟩
    · simpa using sub_mem a1.2.2 (linear_recurrence_iff_lem_90 sl.le.1 w.2)
    · simpa using add_mem a3.2 w.2
    · rw [map_div₀]
      exact mvpoly_poly_iff_lem_160 (matrix_linear_eq_lem_12252 (matrix_linear_prop_lem_412 D₁ c2).2.2 (D₁.combinatorics_graph_prop_lem_1018 G l hγ' c2.2.1)) _ _
  · obtain ⟨𝒬, s, e⟩ := (Submodule.fg_span_iff_fg_span_finset_subset 𝒜).1
      (IsNoetherian.noetherian (Ideal.span 𝒜))
    refine ⟨𝒬, fun P h => (s h).1, fun p hp p' hp' => ⟨fun h => key p hp p' hp' fun P m =>
      (Ideal.span_le (I := RingHom.ker (eval _))).2 h (e.le (Submodule.subset_span m)), ?_⟩⟩
    rintro ⟨γ, hγ, γ', hγ', a1, a2, a3⟩ P h
    exact pp P (s h) (matrix_linear_eq_lem_3008 (((b.mem γ).1 hγ).2 p hp)) (matrix_linear_eq_lem_3008 (((b.mem γ').1 hγ').2 p' hp')) ((s h).2 _ _ a1 a2 a3)

end OptimalSubvarieties.C
