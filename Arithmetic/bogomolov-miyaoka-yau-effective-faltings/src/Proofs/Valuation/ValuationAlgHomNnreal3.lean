import Proofs.Valuation.ValuationAlgHomNnreal4

namespace aux_sym_5167.AuxNs6291.AuxNs253

open scoped Classical NNReal

theorem aux_lem_32260 : auxDef_8891 := by
  intro cl aux_sym_2765 aux_sym_6762 co aux_sym_1168 L Ω F _ _ _ _ _ _ t ht hg X b S M hM x hx
  have op := S.aux_iff_lem_272.1 hx
  have aux_sym_7136 : ∀ y, M.Over y (M.sp x) ↔ M.sp y = M.sp x := fun y => by simp [AuxStruct121.Over, op]
  obtain ⟨c1, c2, aux_sym_10146, -⟩ := aux_sym_2765.coord L Ω F t ht X b S M hM.pre (M.sp x)
  obtain ⟨mid, aux_sym_7014⟩ := c1 x (M.aux_sym_9276 x)
  change x.aux_sym_61 (aux_sym_5619 M x) = 1 at aux_sym_7014
  have small : M.v (M.sp x).1 (algebraMap Ω F (x.val (M.par (M.sp x)))) < 1 := by rw [hM.ext]; exact mid.1
  have aux_sym_6534 : M.v (M.sp x).1 (aux_sym_5619 M x) = 1 := by rw [aux_sym_5619, Valuation.map_sub_eq_of_lt_left _ (aux_sym_10146 ▸ small), aux_sym_10146]
  have aux_sym_8374 : M.red (M.sp x).1 (aux_sym_5619 M x) = auxDef_12100 M (M.sp x) := by
    rw [aux_sym_5619, hM.toAuxStruct159.aux_eq_lem_5028 aux_sym_10146.le small.le, (hM.aux_sym_2057 _ _ small.le).2 small, sub_zero, auxDef_12100]
  have aux_sym_1382 : X.D (aux_sym_5619 M x) = X.D (M.par (M.sp x)) := by simp [aux_sym_5619]
  have z0 : aux_sym_5619 M x ≠ 0 := fun h => by simp [h] at aux_sym_6534
  have aux_sym_5163 : ∀ y ≠ x, M.sp y = M.sp x → y.aux_sym_61 (aux_sym_5619 M x) = 0 := fun y hy e => by
    have r := (hM.par (M.sp x)).1.1 y ((aux_sym_7136 y).2 e)
    have rc := y.aux_sym_1816 cl.fld_124 (x.val (M.par (M.sp x)))
    refine (y.aux_iff_lem_31 cl z0 (y.aux_sym_3675 cl.aux_sym_7194 cl.aux_sym_3120 r rc)).1 ?_
    rw [aux_sym_5619, y.aux_lem_432 cl r rc, y.alg_hom_eq_lem_71 cl.aux_sym_7194 cl.aux_sym_3120 cl.fld_124 cl.aux_sym_7926, sub_ne_zero]
    exact fun h => hy ((c2 _ mid).unique ⟨(aux_sym_7136 y).2 e, h⟩ ⟨M.aux_sym_9276 x, rfl⟩)
  have mem : ∀ (j : ℤ) h, M.v (M.sp x).1 h ≤ 1 → x.aux_decl_218 (-j) h → (∀ y ≠ x, M.sp y = M.sp x → y.aux_decl_218 0 h) →
      aux_sym_5619 M x ^ j * h ∈ M.AuxStruct4 (M.sp x) := fun j h h1 h2 h3 => by
    have : M.v (M.sp x).1 (aux_sym_5619 M x ^ j * h) ≤ 1 := by simpa [aux_sym_6534] using h1
    refine ⟨fun y hy => ?_, this, by rwa [op]⟩
    by_cases e : y = x
    · subst e
      simpa using y.aux_sym_1014 cl.aux_sym_7194 (n := j) (Or.inr (by rw [y.aux_eq_lem_11419 cl.aux_sym_7194 z0, aux_sym_7014, mul_one])) h2
    · simpa using y.aux_sym_1014 cl.aux_sym_7194 (n := 0) (a := aux_sym_5619 M x ^ j)
        (Or.inr (by rw [y.aux_eq_lem_11419 cl.aux_sym_7194 z0, aux_sym_5163 y e ((aux_sym_7136 y).1 hy), mul_zero])) (h3 y e ((aux_sym_7136 y).1 hy))
  have aux_sym_5985 : ∀ (j : ℤ) h, M.v (M.sp x).1 h ≤ 1 →
      M.red (M.sp x).1 (aux_sym_5619 M x ^ j * h) = auxDef_12100 M (M.sp x) ^ j * M.red (M.sp x).1 h := fun j h h1 => by
    rw [hM.aux_sym_6601 _ _ _ (by simp [aux_sym_6534]) h1, hM.toAuxStruct159.aux_eq_lem_1979 aux_sym_6534, aux_sym_8374]
  obtain ⟨a1, -, a3, aux_sym_6438, aux_sym_6135, -, a7, -⟩ := co Ω F X x _ aux_sym_7014
  obtain ⟨aux_sym_8407, -, aux_sym_5404, aux_sym_9087, aux_sym_7089, -, aux_sym_3940, -⟩ := co L _ (S.X _) (M.sp x).2 (auxDef_12100 M (M.sp x)) (hM.par _).2.1
  have nat : ∀ m : ℕ, ∀ h ∈ M.AuxStruct4 (M.sp x),
      aux_sym_7087 b.1 (x.aux_decl_4 (aux_sym_5619 M x) m h) ((M.sp x).2.aux_decl_4 (auxDef_12100 M (M.sp x)) m (M.red (M.sp x).1 h)) := by
    intro m
    induction m with
    | zero =>
      intro h hh
      rw [Nat.cast_zero, ← a7 h (hh.1 x (M.aux_sym_9276 x)), ← aux_sym_3940 _ (hM.value _ h hh).1]
      exact (hM.value _ h hh).2 x (M.aux_sym_9276 x)
    | succ m ih =>
      intro h hh
      have aux_sym_8261 : aux_sym_7087 b.1 (-x.val h) (-(M.sp x).2.val (M.red (M.sp x).1 h)) := by
        simpa using (aux_lem_26779 0).aux_sym_60 ((hM.value _ h hh).2 x (M.aux_sym_9276 x))
      have aux_sym_5049 : M.v (M.sp x).1 (algebraMap Ω F (-x.val h)) ≤ 1 := by rw [hM.ext]; exact aux_sym_8261.le
      have v1 := (M.v (M.sp x).1).map_add_le hh.2.1 aux_sym_5049
      have := ih _ (mem (-1) _ v1 (by simpa [sub_eq_add_neg] using x.alg_hom_lem_99 cl (hh.1 x (M.aux_sym_9276 x)))
        fun y _ e => cl.aux_sym_3120 Ω F y _ _ _ (hh.1 y ((aux_sym_7136 y).2 e)) (y.aux_sym_1816 cl.fld_124 _))
      rw [aux_sym_5985 _ _ v1, hM.aux_sym_3771 _ _ _ hh.2.1 aux_sym_5049, hM.toAuxStruct159.alg_hom_eq_lem_282 (b.alg_hom_le_lem _) aux_sym_8261, a3, aux_sym_5404, a1, aux_sym_8407,
        aux_sym_6438, aux_sym_9087, if_neg (by omega), if_neg (by omega), add_zero, add_zero] at this
      simpa using this
  have all : ∀ h, M.v (M.sp x).1 h ≤ 1 → (∀ y ≠ x, M.sp y = M.sp x → y.aux_decl_218 0 h) → ∀ i,
      aux_sym_7087 b.1 (x.aux_decl_4 (aux_sym_5619 M x) i h) ((M.sp x).2.aux_decl_4 (auxDef_12100 M (M.sp x)) i (M.red (M.sp x).1 h)) := by
    intro h h1 h2 i
    have := nat (i.natAbs + (x.aux_sym_61 h).natAbs) _ (mem (i.natAbs + (x.aux_sym_61 h).natAbs - i) h h1 (Or.inr (by omega)) h2)
    rw [aux_sym_5985 _ _ h1, a3, aux_sym_5404] at this
    simpa using this
  refine ⟨aux_sym_7014, aux_sym_1382, aux_sym_6534, aux_sym_8374, all, fun n q hq hr i => ?_⟩
  obtain ⟨e1, e2⟩ := (aux_sym_1168 L Ω F t ht hg X b S M hM).2.2.2.2.2.2.1 (M.sp x) n q
  rw [auxDef_5497, aux_decl_138, aux_decl_138, aux_sym_1382, ← e2 hq]
  refine all _ (e1 ▸ hq) (fun y hy e => ?_) i
  have := ((co Ω F X y _ (c1 y ((aux_sym_7136 y).2 e)).2).2.2.2.2.2.2.2.2.1 n 0 q).1 (by simpa using hr y hy e)
  simpa using this

end aux_sym_5167.AuxNs6291.AuxNs253
