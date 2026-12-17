module
public import Proofs.Galois.GaloisIntermediateFieldNumberField29
public import Proofs.LocalRing.LocalRingEq

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294
namespace AuxNs5481
open MvPolynomial AuxNs4270

variable {S : AuxNs1802} {O : ValuationSubring S.E}

private def mvpolyAlgHomCoeffDef_3 (hO : S.AuxNs6688 O) (j : Fin S.G.n) (l : Fin (S.r + 1)) :
    MvPolynomial (Fin (S.r + 1) ⊕ Fin (S.r + 1)) O :=
  ∑ α ∈ (S.G.law j l).support, monomial α ⟨algebraMap S.k S.E ((S.G.law j l).coeff α), hO.1 j l α⟩

private theorem alg_hom_eq_lem_150 (hO : S.AuxNs6688 O) (j : Fin S.G.n) (l : Fin (S.r + 1)) :
    map O.subtype (mvpolyAlgHomCoeffDef_3 hO j l) = map (algebraMap S.k S.E) (S.G.law j l) := by
  rw [mvpolyAlgHomCoeffDef_3, map_sum]
  conv_rhs => rw [(S.G.law j l).as_sum, map_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [map_monomial, map_monomial]
  rfl

private theorem mvpoly_local_ring_le_lem (hO : S.AuxNs6688 O) (j : Fin S.G.n) (l : Fin (S.r + 1)) :
    (map (IsLocalRing.residue O) (mvpolyAlgHomCoeffDef_3 hO j l)).totalDegree ≤ (S.G.law j l).totalDegree := by
  refine (Finset.sup_mono (support_map_subset _ _)).trans ?_
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun α hα => ?_)
  exact (totalDegree_monomial_le _ _).trans (le_totalDegree hα)

private theorem local_ring_aeval_mem_lem (hO : S.AuxNs6688 O) (j : Fin S.G.n) (l : Fin (S.r + 1))
    (x : Fin (S.r + 1) ⊕ Fin (S.r + 1) → S.E) (hx : ∀ i, x i ∈ O) :
    aeval x (S.G.law j l) ∈ O ∧
      eval (fun i => reduce O (x i)) (map (IsLocalRing.residue O) (mvpolyAlgHomCoeffDef_3 hO j l)) =
        reduce O (aeval x (S.G.law j l)) := by
  set x' : Fin (S.r + 1) ⊕ Fin (S.r + 1) → O := fun i => ⟨x i, hx i⟩
  have aux_sym_1515 : aeval x (S.G.law j l) = (eval x' (mvpolyAlgHomCoeffDef_3 hO j l) : S.E) := by
    have h := eval₂_comp_left O.subtype (RingHom.id O) x' (mvpolyAlgHomCoeffDef_3 hO j l)
    rw [RingHom.comp_id] at h
    rw [aeval_def, eval₂_eq_eval_map, ← alg_hom_eq_lem_150 hO, eval_map]
    exact h.symm
  have h_step_23599 : (fun i => reduce O (x i)) = IsLocalRing.residue O ∘ x' := funext fun i => aux_eq_lem_542 O (hx i)
  refine ⟨aux_sym_1515 ▸ (eval x' (mvpolyAlgHomCoeffDef_3 hO j l)).2, ?_⟩
  rw [aux_sym_1515, aux_lem_25203, h_step_23599, eval_map]
  have h := eval₂_comp_left (IsLocalRing.residue O) (RingHom.id O) x' (mvpolyAlgHomCoeffDef_3 hO j l)
  rw [RingHom.comp_id] at h
  exact h.symm

private theorem aux_iff_lem_724 {a : S.E} (ha : a ∈ O) :
    O.valuation a = 1 ↔ reduce O a ≠ 0 := by
  rw [Ne, aux_iff_lem_1298 O ha, not_lt]
  exact ⟨fun h => h.ge, fun h => le_antisymm ((O.valuation_le_one_iff a).2 ha) h⟩

private theorem aux_eq_lem_16087 {e : Fin (S.r + 1) → S.E} (he : S.AuxNs294 O e) (t : S.E)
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

private theorem aux_lem_31951 {e : Fin (S.r + 1) → S.E} (he : S.AuxNs294 O e) {t : S.E}
    (ht : O.valuation t = 1) : S.AuxNs294 O (t • e) := by
  obtain ⟨he, o, ho, h_step_34659⟩ := he
  have h_step_38711 : t ∈ O := (O.valuation_le_one_iff t).1 ht.le
  refine ⟨fun l => mul_mem h_step_38711 (he l), o, ho, ?_⟩
  change O.valuation (t * e o) = 1
  rw [map_mul, ht, h_step_34659, one_mul]

private theorem aux_lem_27231 {p : S.G.AuxStruct13 S.E} {x : Fin (S.r + 1) → S.E} (hx : p.AuxNs346 x) {t : S.E} (ht : t ≠ 0) :
    p.AuxNs346 (t • x) := by
  obtain ⟨h0, hp⟩ := hx
  refine ⟨smul_ne_zero ht h0, ?_⟩
  rw [← hp, Projectivization.mk_eq_mk_iff']
  exact ⟨t, rfl⟩

private theorem aux_ne_zero_lem_436 {p : S.G.AuxStruct13 S.E} {x y : Fin (S.r + 1) → S.E} (hx : p.AuxNs346 x) (hy : p.AuxNs346 y) :
    ∃ t : S.E, t ≠ 0 ∧ t • x = y := by
  obtain ⟨hx0, hx⟩ := hx
  obtain ⟨hy0, hy⟩ := hy
  obtain ⟨t, ht⟩ := (Projectivization.mk_eq_mk_iff' S.E y x hy0 hx0).1 (hy.trans hx.symm)
  refine ⟨t, fun h => hy0 ?_, ht⟩
  rw [← ht, h, zero_smul]

private theorem aux_eq_lem_8955 {t : S.E} (ht : t ∈ O) {x : Fin (S.r + 1) → S.E} (hx : ∀ l, x l ∈ O) :
    (fun l => reduce O ((t • x) l)) = reduce O t • fun l => reduce O (x l) :=
  funext fun l => aux_lem_17956 O ht (hx l)

private theorem aux_eq_lem_12374 (x y : Fin (S.r + 1) → S.E) :
    Sum.elim (fun l => reduce O (x l)) (fun l => reduce O (y l)) = fun i => reduce O (Sum.elim x y i) := by
  funext i
  cases i <;> rfl

theorem mvpoly_local_ring_iff_lem_2 (S : AuxNs1802) (O : ValuationSubring S.E) (hO : S.AuxNs6688 O)
    (H H₁ : AddSubgroup (S.G.AuxStruct13 S.E)) (hH : ∀ p, p ∈ H ↔ S.Integral O p)
    (h_step_45267 : ∀ p ∈ H, ∀ q ∈ H, p - q ∈ H₁ ↔ S.AuxNs56 O p q) :
    ∃ (law : Fin S.G.n → Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1) ⊕ Fin (S.r + 1)) (IsLocalRing.ResidueField O))
      (c : MvpolyEvalStruct4 law (H ⧸ H₁.addSubgroupOf H)), (∀ j l, (law j l).totalDegree ≤ (S.G.law j l).totalDegree) ∧
        ∀ v x, c.Has v x ↔
        ∃ p : H, (p : H ⧸ H₁.addSubgroupOf H) = v ∧ ∃ y, (p : S.G.AuxStruct13 S.E).AuxNs346 y ∧ S.AuxNs294 O y ∧
          x = fun l => reduce O (y l) := by
  have h_step_37571 : ∀ {a b : Fin (S.r + 1) → S.E}, (∀ l, a l ∈ O) → (∀ l, b l ∈ O) → ∀ i, Sum.elim a b i ∈ O := by
    rintro a b ha hb (i | i)
    exacts [ha i, hb i]
  refine ⟨fun j l => map (IsLocalRing.residue O) (mvpolyAlgHomCoeffDef_3 hO j l),
    { Has := fun v x => ∃ p : H, (p : H ⧸ H₁.addSubgroupOf H) = v ∧ ∃ y, (p : S.G.AuxStruct13 S.E).AuxNs346 y ∧
        S.AuxNs294 O y ∧ x = fun l => reduce O (y l)
      aux_sym_4080 := ?_, ne_zero := ?_, aux_sym_6230 := ?_, ext := ?_, complete := ?_, sound := ?_ },
    fun j l => mvpoly_local_ring_le_lem hO j l, fun v x => Iff.rfl⟩
  · intro v
    obtain ⟨p, rfl⟩ := QuotientAddGroup.mk_surjective v
    obtain ⟨y, hy, hyp⟩ := (hH p).1 p.2
    exact ⟨_, p, rfl, y, hy, hyp, rfl⟩
  · rintro v x ⟨p, -, y, -, ⟨h_step_33697, o, -, ho⟩, rfl⟩ h
    exact (aux_iff_lem_724 (h_step_33697 o)).1 ho (congrFun h o)
  · rintro v x y ⟨p, rfl, a, hpa, ha, rfl⟩
    constructor
    · rintro ⟨q, hq, b, hqb, hb, rfl⟩
      have hpq : S.AuxNs56 O p q := by
        rw [← h_step_45267 p p.2 q q.2]
        have h := QuotientAddGroup.eq_iff_sub_mem.1 hq.symm
        simpa [AddSubgroup.mem_addSubgroupOf] using h
      obtain ⟨x', y', h_step_1773, h_step_23030, hx', hxy'⟩ := hpq
      have h_step_25538 : ∀ l, y' l ∈ O := fun l => by
        have h1 : x' l - y' l ∈ O := (O.valuation_le_one_iff _).1 (hxy' l).le
        simpa using O.sub_mem (hx'.1 l) h1
      have h_step_23599 : ∀ l, reduce O (x' l) = reduce O (y' l) := fun l =>
        (aux_iff_lem_982 O (hx'.1 l) (h_step_25538 l)).2 (hxy' l)
      obtain ⟨t, -, rfl⟩ := aux_ne_zero_lem_436 hpa h_step_1773
      obtain ⟨s, -, rfl⟩ := aux_ne_zero_lem_436 hqb h_step_23030
      obtain ⟨o, -, ho⟩ := hx'.2
      have ht : O.valuation t = 1 := aux_eq_lem_16087 ha t hx'.1 o ho
      have hs : O.valuation s = 1 := aux_eq_lem_16087 hb s h_step_25538 o
        ((aux_iff_lem_724 (h_step_25538 o)).2
          (h_step_23599 o ▸ (aux_iff_lem_724 (hx'.1 o)).1 ho))
      have h_step_38711 : t ∈ O := (O.valuation_le_one_iff t).1 ht.le
      have h_step_16278 : s ∈ O := (O.valuation_le_one_iff s).1 hs.le
      have ht' := (aux_iff_lem_724 h_step_38711).1 ht
      have hs' := (aux_iff_lem_724 h_step_16278).1 hs
      refine ⟨(reduce O s)⁻¹ * reduce O t, mul_ne_zero (inv_ne_zero hs') ht', funext fun l => ?_⟩
      have h := h_step_23599 l
      change reduce O (t * a l) = reduce O (s * b l) at h
      rw [aux_lem_17956 O h_step_38711 (ha.1 l), aux_lem_17956 O h_step_16278 (hb.1 l)] at h
      change reduce O (b l) = (reduce O s)⁻¹ * reduce O t * reduce O (a l)
      rw [mul_assoc, h, ← mul_assoc, inv_mul_cancel₀ hs', one_mul]
    · rintro ⟨c, hc, rfl⟩
      obtain ⟨u, hu, rfl⟩ := eq_of_local_ring_lem_12 O hc
      have h_step_11422 : u ∈ O := (O.valuation_le_one_iff u).1 hu.le
      have hu0 : u ≠ 0 := fun h => by rw [h, map_zero] at hu; exact zero_ne_one hu
      exact ⟨p, rfl, u • a, aux_lem_27231 hpa hu0, aux_lem_31951 ha hu, (aux_eq_lem_8955 h_step_11422 ha.1).symm⟩
  · rintro v w x ⟨p, rfl, a, hpa, ha, rfl⟩ ⟨q, rfl, b, hqb, hb, hab⟩
    rw [QuotientAddGroup.eq_iff_sub_mem, AddSubgroup.mem_addSubgroupOf, AddSubgroup.coe_sub,
      h_step_45267 p p.2 q q.2]
    exact ⟨a, b, hpa, hqb, ha, fun l => (aux_iff_lem_982 O (ha.1 l) (hb.1 l)).1 (congrFun hab l)⟩
  · rintro v w x y ⟨p, rfl, a, hpa, ha, rfl⟩ ⟨q, rfl, b, hqb, hb, rfl⟩
    obtain ⟨j, hj, o, -, ho⟩ := hO.2.2 p q a b hpa hqb ha hb
    refine ⟨j, o, ?_⟩
    rw [aux_eq_lem_12374, (local_ring_aeval_mem_lem hO j o _ (h_step_37571 ha.1 hb.1)).2]
    exact (aux_iff_lem_724 (hj o)).1 ho
  · rintro v w x y ⟨p, rfl, a, hpa, ha, rfl⟩ ⟨q, rfl, b, hqb, hb, rfl⟩ j l hjl
    have hmem : ∀ l, aeval (Sum.elim a b) (S.G.law j l) ∈ O := fun l =>
      (local_ring_aeval_mem_lem hO j l _ (h_step_37571 ha.1 hb.1)).1
    have h_step_23599 : ∀ l, eval (Sum.elim (fun l => reduce O (a l)) fun l => reduce O (b l))
        (map (IsLocalRing.residue O) (mvpolyAlgHomCoeffDef_3 hO j l)) = reduce O (aeval (Sum.elim a b) (S.G.law j l)) :=
      fun l => by rw [aux_eq_lem_12374, (local_ring_aeval_mem_lem hO j l _ (h_step_37571 ha.1 hb.1)).2]
    change eval _ (map (IsLocalRing.residue O) (mvpolyAlgHomCoeffDef_3 hO j l)) ≠ 0 at hjl
    rw [h_step_23599 l] at hjl
    have aux_sym_6589 := (aux_iff_lem_724 (hmem l)).2 hjl
    have h_step_18726 : aeval (Sum.elim a b) (S.G.law j l) ≠ 0 := fun h => by
      rw [h, map_zero] at aux_sym_6589
      exact zero_ne_one aux_sym_6589
    have hpq : ((p : S.G.AuxStruct13 S.E) - q).AuxNs346 fun l => aeval (Sum.elim a b) (S.G.law j l) :=
      S.G.sound S.E p.1 q.1 a b hpa hqb j l h_step_18726
    obtain ⟨e, hpe, he⟩ := (hH _).1 (sub_mem p.2 q.2)
    obtain ⟨t, -, h_step_16013⟩ := aux_ne_zero_lem_436 hpe hpq
    have hz : ∀ l, t * e l = aeval (Sum.elim a b) (S.G.law j l) := fun l => congrFun h_step_16013 l
    have ht : O.valuation t = 1 := aux_eq_lem_16087 he t (fun l => (hz l) ▸ hmem l) l ((hz l) ▸ aux_sym_6589)
    refine ⟨p - q, QuotientAddGroup.mk_sub _ _ _, _, by rw [AddSubgroup.coe_sub]; exact hpq,
      h_step_16013 ▸ aux_lem_31951 he ht, funext fun l => h_step_23599 l⟩

end AuxNs5481
end AuxNs3019.AuxNs3294
