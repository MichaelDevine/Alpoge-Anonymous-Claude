import Proofs.MatrixLinear.MatrixLinearNs228CoreArithmeticEq

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs228
open PureShimura.ArtinGaloisNs1350 PureShimura.ArtinGaloisNs1350.CombinatoricsGraphNs618 PureShimura.SchemesCurvesNs PureShimura.SchemesCurvesNs.P PureShimura.MatrixLinearNs832 MvPowerSeries IsLocalRing Matrix
open scoped Classical
variable {T : CombinatoricsGraphNs618} {m : T.MatrixLinearNs1644} {V : ValuationSubring ℂ} {Δ : Subgroup T.G} {x : T.X} {η : T.G} {p : ℕ} {f : T.R} {I : MatrixLinearNs1568 m} {τ : WittSubspaceNs304 T}

theorem coeff_eq_lem_692 (x : T.X) : ∃ ε, MatrixLinearNs1610 x ε ∧ ∀ j f, T.PolynomialRingsNs64 j f → ε f = T.ev x f * j := ⟨.mk' (fun f => T.ev x ((T.artinGaloisDef_1432 f).derivative.eval 1))
  fun f g => by simp, ⟨fun f g => by simp [artin_galois_eq_lem_9130, mul_comm, add_comm], fun a => by simp [Polynomial.algebraMap_apply]⟩,
  fun j f h => by simp [artin_galois_eq_lem_9866 h, Polynomial.derivative_monomial]⟩
theorem mvpolyPolyMatrixDef_120 (G : ArtinGaloisNs636 m V p) {κ : Type} [Field κ] {r : m.A V ⊤ →+* κ} {s δ Φ φ} (polynomial_rings_iff_lem_218 : ConvexMeasureNs1988 p r x s δ Φ φ) (c : IsMvpolyPolyPropPred34 m V x I τ) {j : ℕ}
    (d : T.PolynomialRingsNs64 j f) (i : PolynomialRingsNs1006 V (τ f)) (z : V.valuation (T.ev x f) < 1) (n : ¬ ∀ b, V.valuation (coeff (.single b 1) (τ f)) < 1) :
    ∃ i, ∀ v, MatrixLinearNs1610 x v → (∀ b, v (m.z (I b)) ∈ V) → V.valuation (v f) < 1 → (∀ b, V.valuation (v (Φ i (m.z (I b)))) < 1) →
      ∀ b, V.valuation (v (m.z (I b))) < 1 := by
  obtain ⟨v, l, ⟨t1, t2⟩, matrix_linear_le_lem_2088⟩ := polynomial_rings_iff_lem_218.tg
  obtain ⟨ε, e1, e2⟩ := coeff_eq_lem_692 x
  obtain ⟨_, _, _, -, tac_step_4⟩ := G.2
  have abelianHeightsDef_526 : ∀ a : V, residue V a = 0 ↔ V.valuation a.1 < 1 := fun a => (residue_eq_zero_iff a).trans (V.valuation_lt_one_iff a)
  have complexAnalyticDef_58 : ∀ i, ε (m.z i) = T.ev x (m.z i) := fun i => by rw [e2 1 _ (m.matrix_linear_mem_lem_1776 i), Nat.cast_one, mul_one]
  have val_fld_2292 : ∀ j i, ε (Φ j (m.z i)) = T.ev x (m.z i) := fun j i => by
    rw [e2 1 _ fun t y => show T.ev (t • y) (Φ j _) = _ * T.ev y (Φ j _) by
      rw [(polynomial_rings_iff_lem_218.pf j).pb, (polynomial_rings_iff_lem_218.pf j).pb, T.polynomialRingsDef_124, smul_smul, mul_comm (s j), mul_smul]
      exact m.matrix_linear_mem_lem_1776 i t _, (polynomial_rings_iff_lem_218.pf j).pb, (polynomial_rings_iff_lem_218.fix.2 j).1, Nat.cast_one, mul_one]
  let w : Fin (T.n + 1) → T.R →+ ℂ := Fin.cons ε fun i => (v i).toAddMonoidHom
  have tensorPower : ∀ a, MatrixLinearNs1610 x (w a) := Fin.cases e1 fun i => ⟨t1 i, fun a => show v i _ = 0 by
    rw [Algebra.algebraMap_eq_smul_one, map_smul, show v i 1 = 0 by simpa using t1 i 1 1, smul_zero]⟩
  let M : Fin T.n → Matrix (Fin (T.n + 1)) (Fin (T.n + 1)) V := fun j b' b =>
    ⟨_, (val_eq_lem_62 (polynomial_rings_iff_lem_218.pf j) c ((polynomial_rings_iff_lem_218.fix.2 j).1.symm ▸ polynomial_rings_iff_lem_218.fix.1) (zmodZmodDef_140 m V (I b'))).1 (.single b 1)⟩
  have dt : ∀ u (h : MatrixLinearNs1610 x u) (q : ∀ b, u (m.z (I b)) ∈ V) g (i : PolynomialRingsNs1006 V (τ g)), (residue V ∘ fun b => ⟨_, q b⟩) ⬝ᵥ
      (residue V ∘ fun b => ⟨_, i (.single b 1)⟩) = residue V ⟨u g, (val_lt_lem_122 G c h i).1 q⟩ := fun u h q g i =>
    ((residue V).map_dotProduct _ _).symm.trans (congrArg _ (Subtype.ext ((map_sum V.subtype _ _).trans (deriv_sum_eq_of_coeff_lem G c h g).symm)))
  have q0 : ∀ b, ε (m.z (I b)) ∈ V := fun b => (complexAnalyticDef_58 _).symm ▸ c.1.1 _
  have sumDef_200 : ¬ V.valuation (ε (m.z (I 0))) < 1 := fun o => c.2.1.elim fun a u => u.2.not_lt (by
    rw [complexAnalyticDef_2, mul_left_comm, map_mul (T.ev x), ← complexAnalyticDef_58]
    exact combinatorics_graph_iff_lem_358 o (m.artin_galois_mem_lem_456 c.1.1 _ (mul_mem (m.matrix_linear_mem_lem_1684 V a) (schemes_curves_mem_lem_16 G I))))
  refine (matrix_linear_prop_of_mvpoly_poly_lem_16 V V.toSubring (residue V) (fun a => (abelianHeightsDef_526 a).1) M (of fun b a => w a (m.z (I b))) (Ne.isUnit fun o => ?_)
    (fun j => Fin.cons 1 (l j)) (fun j => Matrix.ext fun b a => ?_) (fun _ => rfl) (fun j i o => (matrix_linear_le_lem_2088 j i).2.trans (if_neg o.symm))
    (fun j => ((matrix_linear_le_lem_2088 j j).2.trans (if_pos rfl)).trans_lt tac_step_4.polynomial_rings_eq_zero_of_inj_lem_4.1) (y := residue V ∘ fun b => ⟨_, q0 b⟩)
    (η := residue V ∘ fun b => ⟨_, i (.single b 1)⟩) (fun o => sumDef_200 ((abelianHeightsDef_526 _).1 (congrFun o 0))) (fun j => funext fun b =>
      (dotProduct_comm _ _).trans ((dt ε e1 q0 _ (val_eq_lem_62 (polynomial_rings_iff_lem_218.pf j) c ((polynomial_rings_iff_lem_218.fix.2 j).1.symm ▸ polynomial_rings_iff_lem_218.fix.1) (zmodZmodDef_140 m V (I b))).1).trans
        (congrArg _ (Subtype.ext ((val_fld_2292 j _).trans (complexAnalyticDef_58 _).symm))))) (fun o => n fun b => (abelianHeightsDef_526 _).1 (congrFun o b))
    ((dt ε e1 q0 f i).trans ((abelianHeightsDef_526 _).2 ((congrArg _ (e2 j f d)).trans_lt (combinatorics_graph_iff_lem_358 z (natCast_mem V j)))))).imp fun j h u a q mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406 b =>
      (abelianHeightsDef_526 ⟨_, q b⟩).1 (congrFun (h _ ((dt u a q f i).trans ((abelianHeightsDef_526 _).2 mvpoly_poly_eq_lem_1986)) (funext fun b => (dotProduct_comm _ _).trans
        ((dt u a q _ (val_eq_lem_62 (polynomial_rings_iff_lem_218.pf j) c ((polynomial_rings_iff_lem_218.fix.2 j).1.symm ▸ polynomial_rings_iff_lem_218.fix.1) (zmodZmodDef_140 m V (I b))).1).trans ((abelianHeightsDef_526 _).2 (polynomial_rings_eq_lem_4406 b))))) b)
  · obtain ⟨a, a0, a1⟩ := exists_mulVec_eq_zero_iff.2 o
    have k : ∀ g, ∑ i, a i * w i g = 0 := fun g => by
      simp only [deriv_sum_eq_of_coeff_lem G c (tensorPower _) g, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_eq_zero fun b _ => by
        simp only [← mul_assoc, ← Finset.sum_mul]
        exact mul_eq_zero_of_left ((dotProduct_comm a fun i => w i (m.z (I b))).trans (congrFun a1 b)) _
    have linear_recurrence_eq_lem_486 := congrFun (t2 (a 0) (fun i => a i.succ) fun i => complexAnalyticDef_58 i ▸ (Fin.sum_univ_succ _).symm.trans (k (m.z i)))
    have := k (m.z (I 0))
    rw [Fin.sum_univ_succ, Finset.sum_eq_zero fun i _ => mul_eq_zero_of_left (linear_recurrence_eq_lem_486 i) _, add_zero] at this
    exact a0 (funext (Fin.cases ((mul_eq_zero.1 this).resolve_right fun o : ε _ = 0 => sumDef_200 (by rw [o, map_zero]; exact zero_lt_one)) linear_recurrence_eq_lem_486))
  · rw [mul_diagonal, mul_apply]
    refine ((Finset.sum_congr rfl fun _ _ => mul_comm _ _).trans (deriv_sum_eq_of_coeff_lem G c (tensorPower a) (Φ j (m.z (I b)))).symm).trans ?_
    exact Fin.cases ((val_fld_2292 j _).trans ((mul_one _).trans (complexAnalyticDef_58 _)).symm) (fun i => ((matrix_linear_le_lem_2088 j i).1 _).trans (mul_comm _ _)) a

variable (m V Δ x f) in
def ComplexAnalyticNs88 : Prop := f ∈ m.B V ⊥ ∧ (∀ y I τ, IsMvpolyPolyPropPred34 m V y I τ → PolynomialRingsNs1006 V (τ f)) ∧ PolynomialRingsNs2168 V Δ x f
theorem ComplexAnalyticNs88.matrix_linear_eq_lem_120 (mvpolyPolyAbsDef_78 : AbsStruct34) (G : ArtinGaloisNs636 m V p) (abs_ne_zero_lem_140 : CoreArithmeticNs2718 m V Δ) (h : ComplexAnalyticNs88 m V Δ x f) (a : η ∈ Δ) : ComplexAnalyticNs88 m V Δ x (T.ρ η f) :=
  ⟨((abs_ne_zero_lem_140 η a).1.1 f).2 h.1, fun y I τ c => ((mvpolyPolyAbsDef_78 T m V p G ((1 : ℂˣ) • η⁻¹ • y)).1 ((one_smul ℂˣ (η⁻¹ • y)).symm ▸ ((abs_ne_zero_lem_140 _ (inv_mem a)).1.2 y).2 c.1)).elim
    fun _ ⟨_, c'⟩ => (log_card_sum_le_lem G (fun x f => by rw [one_smul, artin_galois_eq_lem_146]) c.2.2.1 c' ((abs_ne_zero_lem_140 η a).2 y I τ c) f).1 (h.2.1 _ _ _ c'),
    fun γ b t u => by rw [artin_galois_eq_lem_146, T.polynomialRingsDef_124, ← mul_smul]; exact h.2.2 _ (mul_mem (inv_mem a) b) t u⟩
theorem mvpoly_poly_tot_deg_le_lem_20 (mvpolyPolyAbsDef_78 : AbsStruct34) (measurableDef_2 : IsIdealExistsPred8) (eg : IsArtinGaloisExistsPred132) (G : ArtinGaloisNs636 m V p) (abs_ne_zero_lem_140 : CoreArithmeticNs2718 m V Δ) (le : m.Γ ≤ Δ) (pt : m.ArtinGaloisNs1088 V x) (IsMvpolyPolyCoeffNeZeroPred : m.WittSubspaceNs42 AlgebraicNumbers x)
    (h : ComplexAnalyticNs88 m V Δ x f) (a : η ∈ Δ) (c : IsMvpolyPolyPropPred34 m V (η • x) I τ) {v} (d : MatrixLinearNs1610 (η • x) v) (q : ∀ b, v (m.z (I b)) ∈ V)
    (z : ∀ g ∈ m.A V ⊤, PolynomialRingsNs2168 V Δ x g → V.valuation (v g) < 1) : V.valuation (v f) < 1 := by
  have k := fun γ (b : γ ∈ m.Γ) => h.matrix_linear_eq_lem_120 mvpolyPolyAbsDef_78 G abs_ne_zero_lem_140 (le b)
  obtain ⟨A, l, e, fx⟩ := eg T m V p G _ I τ c (convex_measure_prop_of_zmod_lem_308 IsMvpolyPolyCoeffNeZeroPred η) {f} fun g b γ o => Finset.mem_singleton.1 b ▸ (k γ o).2.1 _ _ _ c
  have l' : m.ConvexMeasureSitesNs A := ⟨l.1, l.2.1, l.2.2⟩
  obtain ⟨u, u1, core_arithmetic_eq_lem_20322, wittMvpolyPolyDef_84⟩ := val_exists_lem_190 G l e c.1 (convex_measure_prop_of_zmod_lem_308 IsMvpolyPolyCoeffNeZeroPred η)
  obtain ⟨_, _, _, -, tac_step_4⟩ := G.2
  have := m.artin_galois_eq_lem_8906 l.1
  have := Fintype.ofFinite (m.IsSubmoduleCardProdLePred A)
  have schemesCurvesDef_832 : u * f ∈ m.B V A := mul_mem u1 (m.val_exists_lem_148.2 ⟨fx f (Finset.mem_singleton_self f), (m.val_exists_lem_148.1 h.1).2⟩)
  have s : ∀ γ ∈ m.Γ, V.valuation (T.ev (η • x) (T.ρ γ f) * v (T.ρ γ u)) < 1 := fun γ b => combinatorics_graph_iff_lem_358
    (one_smul ℂˣ (η • x) ▸ (k γ b).2.2 η a 1 (map_one _)) ((val_lt_lem_122 G c d ((measurableDef_2 T m V p G A l.1 l.2.1 e).1 _ _ _ c _ (l'.artin_galois_exists_of_submodule_lem V b u1))).1 q)
  have := z _ (tac_step_4.core_arithmetic_eq_lem_90 (artin_galois_eq_lem_6736 (m := m) (m.val_exists_lem_148.1 schemesCurvesDef_832).1).1 (m.val_exists_lem_148.1 (sum_mem fun g _ => l'.artin_galois_exists_of_submodule_lem V g.out.2 schemesCurvesDef_832)).2) fun γ b t o => by
    rw [map_sum]
    refine V.valuation.map_sum_lt one_ne_zero fun g _ => ?_
    rw [map_mul, map_mul, mul_comm]
    exact combinatorics_graph_iff_lem_358 ((k _ g.out.2).2.2 γ b t o) (MatrixLinearNs1644.val_lt_lem_84 (convex_measure_eq_lem_1706 o (((abs_ne_zero_lem_140 γ b).1.2 x).2 pt)).1 (l'.artin_galois_exists_of_submodule_lem V g.out.2 u1))
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (QuotientGroup.mk 1)), core_arithmetic_eq_zero_lem_8 (m.val_exists_lem_148.1 schemesCurvesDef_832).1, map_add, map_sum, map_mul, d.1] at this
  have := V.valuation.map_sub_lt (V.valuation.map_sub_lt this (V.valuation.map_sum_lt (s := Finset.univ.erase (QuotientGroup.mk 1 : m.IsSubmoduleCardProdLePred A))
    (f := fun g => v (T.ρ g.out.1 (u * f))) one_ne_zero fun g o => by
      rw [map_mul, d.1]
      exact V.valuation.map_add_lt (combinatorics_graph_iff_lem_358 (wittMvpolyPolyDef_84 _ g.out.2 fun b => (Finset.mem_erase.1 o).1 ((QuotientGroup.out_eq' g).symm.trans
        (QuotientGroup.eq.2 (by simpa [Subgroup.mem_subgroupOf] using b)))) ((val_lt_lem_122 G c d ((k _ g.out.2).2.1 _ _ _ c)).1 q))
        (s _ g.out.2))) (s 1 (one_mem _))
  simpa [core_arithmetic_eq_lem_20322] using this
theorem polynomial_rings_eq_zero_of_inj_lem_4 (mvpolyPolyAbsDef_78 : AbsStruct34) (measurableDef_2 : IsIdealExistsPred8) (eg : IsArtinGaloisExistsPred132) (G : ArtinGaloisNs636 m V p) (abs_ne_zero_lem_140 : CoreArithmeticNs2718 m V Δ) (le : m.Γ ≤ Δ) (IsMvpolyPolyCoeffNeZeroPred : m.WittSubspaceNs42 AlgebraicNumbers x) (h : ComplexAnalyticNs88 m V Δ x f)
    (c : IsMvpolyPolyPropPred34 m V x I τ) {s δ Φ} (pb : PolynomialRingsNs1260 s δ Φ) (fx : s • δ • x = x) (j : ∀ v, MatrixLinearNs1610 x v → (∀ b, v (m.z (I b)) ∈ V) → V.valuation (v f) < 1 →
      (∀ b, V.valuation (v (Φ (m.z (I b)))) < 1) → ∀ b, V.valuation (v (m.z (I b))) < 1) (a : η ∈ Δ) (a' : δ * η * δ⁻¹ ∈ Δ) {I' τ'}
    (c' : IsMvpolyPolyPropPred34 m V (η • x) I' τ') {v} (d : MatrixLinearNs1610 (η • x) v) (q : ∀ b, v (m.z (I' b)) ∈ V)
    (z : ∀ g ∈ m.A V ⊤, PolynomialRingsNs2168 V Δ x g → V.valuation (v g) < 1) (z' : ∀ i, V.valuation (v (Φ (m.z i))) < 1) (i : m.κ) :
    V.valuation (v (m.z i)) < 1 := by
  have d' := d.comp (T.ρ η) fun g => T.matrix_linear_eq_lem_3452 η g x
  obtain ⟨I₂, τ₂, c₂⟩ := (mvpolyPolyAbsDef_78 T m V p G _).1 (((abs_ne_zero_lem_140 _ a').1.2 x).2 c.1)
  rw [← artin_galois_eq_lem_12 η (m.z i)]
  refine (val_lt_lem_122 G c d' ((abs_ne_zero_lem_140 _ (inv_mem a)).2 _ _ _ c i)).2 (j _ d' (fun b => (val_lt_lem_122 G c' d ((abs_ne_zero_lem_140 η a).2 _ _ _ c' _)).1 q)
    (mvpoly_poly_tot_deg_le_lem_20 mvpolyPolyAbsDef_78 measurableDef_2 eg G abs_ne_zero_lem_140 le c.1 IsMvpolyPolyCoeffNeZeroPred (h.matrix_linear_eq_lem_120 mvpolyPolyAbsDef_78 G abs_ne_zero_lem_140 a) a c' d q z) fun b => ?_)
  have := (val_lt_lem_122 G c₂ (d.comp Φ fun g => (pb _ g).trans (by rw [artin_galois_eq_lem_976 fx])) ((abs_ne_zero_lem_140 _ a').2 _ _ _ c₂ (I b))).2 fun b => z' _
  exact (congrArg (V.valuation <| v ·) (show T.ρ η (Φ (m.z (I b))) = Φ (T.ρ (δ * η * δ⁻¹) (m.z (I b))) by
    rw [matrix_linear_eq_lem_6188 pb, show δ⁻¹ * (δ * η * δ⁻¹) * δ = η by group])).trans_lt this

end PureShimura.MatrixLinearNs228
