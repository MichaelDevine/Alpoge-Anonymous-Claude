module
public import Proofs.ArtinGalois.LogCotangentCombinatoricsGraphNs148
public import Proofs.CoreArithmetic.LogCotangentReduce

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
namespace PolynomialRingsNs1838
open MvPolynomial CoreArithmeticNs2500

variable {S : MatrixLinearNs708} {O : ValuationSubring S.E}

private def mvpolyPolyDef_792 (hO : S.ArtinGaloisNs3078 O) (j : Fin S.G.n) (l : Fin (S.r + 1)) :
    MvPolynomial (Fin (S.r + 1) ⊕ Fin (S.r + 1)) O :=
  ∑ α ∈ (S.G.law j l).support, monomial α ⟨algebraMap S.k S.E ((S.G.law j l).coeff α), hO.1 j l α⟩

private theorem polynomial_rings_eq_lem_2878 (hO : S.ArtinGaloisNs3078 O) (j : Fin S.G.n) (l : Fin (S.r + 1)) :
    map O.subtype (mvpolyPolyDef_792 hO j l) = map (algebraMap S.k S.E) (S.G.law j l) := by
  rw [mvpolyPolyDef_792, map_sum]
  conv_rhs => rw [(S.G.law j l).as_sum, map_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [map_monomial, map_monomial]
  rfl

private theorem tot_deg_le_lem_192 (hO : S.ArtinGaloisNs3078 O) (j : Fin S.G.n) (l : Fin (S.r + 1)) :
    (map (IsLocalRing.residue O) (mvpolyPolyDef_792 hO j l)).totalDegree ≤ (S.G.law j l).totalDegree := by
  refine (Finset.sup_mono (support_map_subset _ _)).trans ?_
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun α hα => ?_)
  exact (totalDegree_monomial_le _ _).trans (le_totalDegree hα)

private theorem polynomial_rings_mem_lem_444 (hO : S.ArtinGaloisNs3078 O) (j : Fin S.G.n) (l : Fin (S.r + 1))
    (x : Fin (S.r + 1) ⊕ Fin (S.r + 1) → S.E) (hx : ∀ i, x i ∈ O) :
    aeval x (S.G.law j l) ∈ O ∧
      eval (fun i => reduce O (x i)) (map (IsLocalRing.residue O) (mvpolyPolyDef_792 hO j l)) =
        reduce O (aeval x (S.G.law j l)) := by
  set x' : Fin (S.r + 1) ⊕ Fin (S.r + 1) → O := fun i => ⟨x i, hx i⟩
  have zmodDef_48 : aeval x (S.G.law j l) = (eval x' (mvpolyPolyDef_792 hO j l) : S.E) := by
    have h := eval₂_comp_left O.subtype (RingHom.id O) x' (mvpolyPolyDef_792 hO j l)
    rw [RingHom.comp_id] at h
    rw [aeval_def, eval₂_eq_eval_map, ← polynomial_rings_eq_lem_2878 hO, eval_map]
    exact h.symm
  have h_step_hyp_26672 : (fun i => reduce O (x i)) = IsLocalRing.residue O ∘ x' := funext fun i => core_arithmetic_eq_lem_694 O (hx i)
  refine ⟨zmodDef_48 ▸ (eval x' (mvpolyPolyDef_792 hO j l)).2, ?_⟩
  rw [zmodDef_48, val_eq_lem_346, h_step_hyp_26672, eval_map]
  have h := eval₂_comp_left (IsLocalRing.residue O) (RingHom.id O) x' (mvpolyPolyDef_792 hO j l)
  rw [RingHom.comp_id] at h
  exact h.symm

private theorem val_iff_lem_180 {a : S.E} (ha : a ∈ O) :
    O.valuation a = 1 ↔ reduce O a ≠ 0 := by
  rw [Ne, mvpoly_poly_val_iff_lem_4 O ha, not_lt]
  exact ⟨fun h => h.ge, fun h => le_antisymm ((O.valuation_le_one_iff a).2 ha) h⟩

private theorem val_eq_lem_452 {e : Fin (S.r + 1) → S.E} (he : S.CoreArithmeticNs148 O e) (t : S.E)
    (ht : ∀ l, t * e l ∈ O) (l : Fin (S.r + 1)) (hl : O.valuation (t * e l) = 1) : O.valuation t = 1 := by
  obtain ⟨he, o, -, ho⟩ := he
  have h1 : O.valuation t ≤ 1 := by
    have h := (O.valuation_le_one_iff _).2 (ht o)
    rwa [map_mul, ho, mul_one] at h
  refine le_antisymm h1 (not_lt.1 fun h => ?_)
  have h2 : O.valuation (t * e l) < 1 := by
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 (he l))) h
  exact h2.ne hl

private theorem polynomial_rings_prop_of_val_lem_30 {e : Fin (S.r + 1) → S.E} (he : S.CoreArithmeticNs148 O e) {t : S.E}
    (ht : O.valuation t = 1) : S.CoreArithmeticNs148 O (t • e) := by
  obtain ⟨he, o, ho, h_ne_hyp_284⟩ := he
  have h_mem_hyp_2992 : t ∈ O := (O.valuation_le_one_iff t).1 ht.le
  refine ⟨fun l => mul_mem h_mem_hyp_2992 (he l), o, ho, ?_⟩
  change O.valuation (t * e o) = 1
  rw [map_mul, ht, h_ne_hyp_284, one_mul]

private theorem convex_measure_eq_lem_6258 {p : S.G.CoreArithmeticNs62 S.E} {x : Fin (S.r + 1) → S.E} (hx : p.ConvexMeasureNs74 x) {t : S.E} (ht : t ≠ 0) :
    p.ConvexMeasureNs74 (t • x) := by
  obtain ⟨h0, hp⟩ := hx
  refine ⟨smul_ne_zero ht h0, ?_⟩
  rw [← hp, Projectivization.mk_eq_mk_iff']
  exact ⟨t, rfl⟩

private theorem polynomial_rings_ne_zero_lem_196 {p : S.G.CoreArithmeticNs62 S.E} {x y : Fin (S.r + 1) → S.E} (hx : p.ConvexMeasureNs74 x) (hy : p.ConvexMeasureNs74 y) :
    ∃ t : S.E, t ≠ 0 ∧ t • x = y := by
  obtain ⟨hx0, hx⟩ := hx
  obtain ⟨hy0, hy⟩ := hy
  obtain ⟨t, ht⟩ := (Projectivization.mk_eq_mk_iff' S.E y x hy0 hx0).1 (hy.trans hx.symm)
  refine ⟨t, fun h => hy0 ?_, ht⟩
  rw [← ht, h, zero_smul]

private theorem polynomial_rings_eq_lem_4002 {t : S.E} (ht : t ∈ O) {x : Fin (S.r + 1) → S.E} (hx : ∀ l, x l ∈ O) :
    (fun l => reduce O ((t • x) l)) = reduce O t • fun l => reduce O (x l) :=
  funext fun l => matrix_linear_mem_of_mvpoly_poly_lem_108 O ht (hx l)

private theorem polynomial_rings_eq_lem_5542 (x y : Fin (S.r + 1) → S.E) :
    Sum.elim (fun l => reduce O (x l)) (fun l => reduce O (y l)) = fun i => reduce O (Sum.elim x y i) := by
  funext i
  cases i <;> rfl

theorem polynomial_rings_prop_of_mvpoly_poly_lem_826 (S : MatrixLinearNs708) (O : ValuationSubring S.E) (hO : S.ArtinGaloisNs3078 O)
    (H H₁ : AddSubgroup (S.G.CoreArithmeticNs62 S.E)) (hH : ∀ p, p ∈ H ↔ S.Integral O p)
    (h_iff_hyp_86 : ∀ p ∈ H, ∀ q ∈ H, p - q ∈ H₁ ↔ S.CoreArithmeticNs22 O p q) :
    ∃ (law : Fin S.G.n → Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1) ⊕ Fin (S.r + 1)) (IsLocalRing.ResidueField O))
      (c : MvpolyPolyStruct308 law (H ⧸ H₁.addSubgroupOf H)), (∀ j l, (law j l).totalDegree ≤ (S.G.law j l).totalDegree) ∧
        ∀ v x, c.Has v x ↔
        ∃ p : H, (p : H ⧸ H₁.addSubgroupOf H) = v ∧ ∃ y, (p : S.G.CoreArithmeticNs62 S.E).ConvexMeasureNs74 y ∧ S.CoreArithmeticNs148 O y ∧
          x = fun l => reduce O (y l) := by
  have h_step_hyp_42558 : ∀ {a b : Fin (S.r + 1) → S.E}, (∀ l, a l ∈ O) → (∀ l, b l ∈ O) → ∀ i, Sum.elim a b i ∈ O := by
    rintro a b ha hb (i | i)
    exacts [ha i, hb i]
  refine ⟨fun j l => map (IsLocalRing.residue O) (mvpolyPolyDef_792 hO j l),
    { Has := fun v x => ∃ p : H, (p : H ⧸ H₁.addSubgroupOf H) = v ∧ ∃ y, (p : S.G.CoreArithmeticNs62 S.E).ConvexMeasureNs74 y ∧
        S.CoreArithmeticNs148 O y ∧ x = fun l => reduce O (y l)
      polynomial_rings_prop_lem_754 := ?_, ne_zero := ?_, schemes_curves_iff_lem_138 := ?_, ext := ?_, complete := ?_, sound := ?_ },
    fun j l => tot_deg_le_lem_192 hO j l, fun v x => Iff.rfl⟩
  · intro v
    obtain ⟨p, rfl⟩ := QuotientAddGroup.mk_surjective v
    obtain ⟨y, hy, hyp⟩ := (hH p).1 p.2
    exact ⟨_, p, rfl, y, hy, hyp, rfl⟩
  · rintro v x ⟨p, -, y, -, ⟨h_mem_hyp_2612, o, -, ho⟩, rfl⟩ h
    exact (val_iff_lem_180 (h_mem_hyp_2612 o)).1 ho (congrFun h o)
  · rintro v x y ⟨p, rfl, a, hpa, ha, rfl⟩
    constructor
    · rintro ⟨q, hq, b, hqb, hb, rfl⟩
      have hpq : S.CoreArithmeticNs22 O p q := by
        rw [← h_iff_hyp_86 p p.2 q q.2]
        have h := QuotientAddGroup.eq_iff_sub_mem.1 hq.symm
        simpa [AddSubgroup.mem_addSubgroupOf] using h
      obtain ⟨x', y', h_step_hyp_2054, h_step_hyp_26050, hx', hxy'⟩ := hpq
      have h_mem_hyp_1988 : ∀ l, y' l ∈ O := fun l => by
        have h1 : x' l - y' l ∈ O := (O.valuation_le_one_iff _).1 (hxy' l).le
        simpa using O.sub_mem (hx'.1 l) h1
      have h_step_hyp_26672 : ∀ l, reduce O (x' l) = reduce O (y' l) := fun l =>
        (core_arithmetic_iff_lem_520 O (hx'.1 l) (h_mem_hyp_1988 l)).2 (hxy' l)
      obtain ⟨t, -, rfl⟩ := polynomial_rings_ne_zero_lem_196 hpa h_step_hyp_2054
      obtain ⟨s, -, rfl⟩ := polynomial_rings_ne_zero_lem_196 hqb h_step_hyp_26050
      obtain ⟨o, -, ho⟩ := hx'.2
      have ht : O.valuation t = 1 := val_eq_lem_452 ha t hx'.1 o ho
      have hs : O.valuation s = 1 := val_eq_lem_452 hb s h_mem_hyp_1988 o
        ((val_iff_lem_180 (h_mem_hyp_1988 o)).2
          (h_step_hyp_26672 o ▸ (val_iff_lem_180 (hx'.1 o)).1 ho))
      have h_mem_hyp_2992 : t ∈ O := (O.valuation_le_one_iff t).1 ht.le
      have h_eq_hyp_2826 : s ∈ O := (O.valuation_le_one_iff s).1 hs.le
      have ht' := (val_iff_lem_180 h_mem_hyp_2992).1 ht
      have hs' := (val_iff_lem_180 h_eq_hyp_2826).1 hs
      refine ⟨(reduce O s)⁻¹ * reduce O t, mul_ne_zero (inv_ne_zero hs') ht', funext fun l => ?_⟩
      have h := h_step_hyp_26672 l
      change reduce O (t * a l) = reduce O (s * b l) at h
      rw [matrix_linear_mem_of_mvpoly_poly_lem_108 O h_mem_hyp_2992 (ha.1 l), matrix_linear_mem_of_mvpoly_poly_lem_108 O h_eq_hyp_2826 (hb.1 l)] at h
      change reduce O (b l) = (reduce O s)⁻¹ * reduce O t * reduce O (a l)
      rw [mul_assoc, h, ← mul_assoc, inv_mul_cancel₀ hs', one_mul]
    · rintro ⟨c, hc, rfl⟩
      obtain ⟨u, hu, rfl⟩ := val_eq_lem_382 O hc
      have h_mem_hyp_922 : u ∈ O := (O.valuation_le_one_iff u).1 hu.le
      have hu0 : u ≠ 0 := fun h => by rw [h, map_zero] at hu; exact zero_ne_one hu
      exact ⟨p, rfl, u • a, convex_measure_eq_lem_6258 hpa hu0, polynomial_rings_prop_of_val_lem_30 ha hu, (polynomial_rings_eq_lem_4002 h_mem_hyp_922 ha.1).symm⟩
  · rintro v w x ⟨p, rfl, a, hpa, ha, rfl⟩ ⟨q, rfl, b, hqb, hb, hab⟩
    rw [QuotientAddGroup.eq_iff_sub_mem, AddSubgroup.mem_addSubgroupOf, AddSubgroup.coe_sub,
      h_iff_hyp_86 p p.2 q q.2]
    exact ⟨a, b, hpa, hqb, ha, fun l => (core_arithmetic_iff_lem_520 O (ha.1 l) (hb.1 l)).1 (congrFun hab l)⟩
  · rintro v w x y ⟨p, rfl, a, hpa, ha, rfl⟩ ⟨q, rfl, b, hqb, hb, rfl⟩
    obtain ⟨j, hj, o, -, ho⟩ := hO.2.2 p q a b hpa hqb ha hb
    refine ⟨j, o, ?_⟩
    rw [polynomial_rings_eq_lem_5542, (polynomial_rings_mem_lem_444 hO j o _ (h_step_hyp_42558 ha.1 hb.1)).2]
    exact (val_iff_lem_180 (hj o)).1 ho
  · rintro v w x y ⟨p, rfl, a, hpa, ha, rfl⟩ ⟨q, rfl, b, hqb, hb, rfl⟩ j l hjl
    have hmem : ∀ l, aeval (Sum.elim a b) (S.G.law j l) ∈ O := fun l =>
      (polynomial_rings_mem_lem_444 hO j l _ (h_step_hyp_42558 ha.1 hb.1)).1
    have h_step_hyp_26672 : ∀ l, eval (Sum.elim (fun l => reduce O (a l)) fun l => reduce O (b l))
        (map (IsLocalRing.residue O) (mvpolyPolyDef_792 hO j l)) = reduce O (aeval (Sum.elim a b) (S.G.law j l)) :=
      fun l => by rw [polynomial_rings_eq_lem_5542, (polynomial_rings_mem_lem_444 hO j l _ (h_step_hyp_42558 ha.1 hb.1)).2]
    change eval _ (map (IsLocalRing.residue O) (mvpolyPolyDef_792 hO j l)) ≠ 0 at hjl
    rw [h_step_hyp_26672 l] at hjl
    have core_arithmetic_eq_lem_15176 := (val_iff_lem_180 (hmem l)).2 hjl
    have h_step_hyp_21172 : aeval (Sum.elim a b) (S.G.law j l) ≠ 0 := fun h => by
      rw [h, map_zero] at core_arithmetic_eq_lem_15176
      exact zero_ne_one core_arithmetic_eq_lem_15176
    have hpq : ((p : S.G.CoreArithmeticNs62 S.E) - q).ConvexMeasureNs74 fun l => aeval (Sum.elim a b) (S.G.law j l) :=
      S.G.sound S.E p.1 q.1 a b hpa hqb j l h_step_hyp_21172
    obtain ⟨e, hpe, he⟩ := (hH _).1 (sub_mem p.2 q.2)
    obtain ⟨t, -, h_step_hyp_18114⟩ := polynomial_rings_ne_zero_lem_196 hpe hpq
    have hz : ∀ l, t * e l = aeval (Sum.elim a b) (S.G.law j l) := fun l => congrFun h_step_hyp_18114 l
    have ht : O.valuation t = 1 := val_eq_lem_452 he t (fun l => (hz l) ▸ hmem l) l ((hz l) ▸ core_arithmetic_eq_lem_15176)
    refine ⟨p - q, QuotientAddGroup.mk_sub _ _ _, _, by rw [AddSubgroup.coe_sub]; exact hpq,
      h_step_hyp_18114 ▸ polynomial_rings_prop_of_val_lem_30 he ht, funext fun l => h_step_hyp_26672 l⟩

end PolynomialRingsNs1838
end Corollaries.LogCotangent
