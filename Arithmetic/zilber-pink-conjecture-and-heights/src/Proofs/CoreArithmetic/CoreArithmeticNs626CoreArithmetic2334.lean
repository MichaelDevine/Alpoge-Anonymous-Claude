import Proofs.ArtinGalois.MatrixLinearNs832LinearRecurrenceNs94
set_option autoImplicit false
set_option pp.maxSteps 40
noncomputable section
namespace PureShimura.MatrixLinearNs832.CoreArithmeticNs626
open Matrix MvPowerSeries PureShimura.ArtinGaloisNs1350 PureShimura.ArtinGaloisNs1350.CombinatoricsGraphNs618 PureShimura.SchemesCurvesNs
variable {T : CombinatoricsGraphNs618} {m : T.MatrixLinearNs1644} {V : ValuationSubring ℂ} {p : ℕ} {x : T.X} {I : MatrixLinearNs1568 m} {τ : WittSubspaceNs304 T}

theorem core_arithmetic_prop_lem_2334 {σ : Type} {A A' B B' U U' Z Z' : MvPowerSeries σ ℂ} (a : PolynomialRingsNs1006 V A) (a' : PolynomialRingsNs1006 V A') (b : PolynomialRingsNs1006 V B) (b' : PolynomialRingsNs1006 V B')
    (u : PolynomialRingsNs1006 V U) (u' : PolynomialRingsNs1006 V U') (z : PolynomialRingsNs1006 V Z) (z' : PolynomialRingsNs1006 V Z') (h1 : CoreArithmeticNs3798 V (A * B - U)) (h2 : CoreArithmeticNs3798 V (A' * B' - U'))
    (h3 : CoreArithmeticNs3798 V (U * B' * Z - U' * B * Z')) (h4 : ¬ CoreArithmeticNs3798 V (B * B')) : CoreArithmeticNs3798 V (A * Z - A' * Z') := by
  have li : ∀ {F : MvPowerSeries σ ℂ}, PolynomialRingsNs1006 V F → ∃ G, MvPowerSeries.map V.subtype G = F := fun h => ⟨fun a => ⟨_, h a⟩, rfl⟩
  have matrix_linear_le_lem_2338 : ∀ G : MvPowerSeries σ V, CoreArithmeticNs3798 V (MvPowerSeries.map V.subtype G) ↔ MvPowerSeries.map (IsLocalRing.residue V) G = 0 :=
    fun G => (forall_congr' fun a => ((IsLocalRing.residue_eq_zero_iff _).trans (V.valuation_lt_one_iff _)).symm).trans
      MvPowerSeries.ext_iff.symm
  obtain ⟨⟨A, rfl⟩, ⟨A', rfl⟩, ⟨B, rfl⟩, ⟨B', rfl⟩, ⟨U, rfl⟩, ⟨U', rfl⟩, ⟨Z, rfl⟩, Z', rfl⟩ :=
    And.intro (li a) (And.intro (li a') (And.intro (li b) (And.intro (li b') (And.intro (li u) (And.intro (li u')
      (And.intro (li z) (li z')))))))
  simp only [← map_mul, ← map_sub, matrix_linear_le_lem_2338] at h1 h2 h3 h4 ⊢
  simp only [map_mul, map_sub] at h1 h2 h3 h4 ⊢
  refine (mul_eq_zero.1 ?_).resolve_left h4
  linear_combination MvPowerSeries.map (IsLocalRing.residue V) B' * MvPowerSeries.map (IsLocalRing.residue V) Z * h1 -
    MvPowerSeries.map (IsLocalRing.residue V) B * MvPowerSeries.map (IsLocalRing.residue V) Z' * h2 + h3
theorem core_arithmetic_eq_lem_17476 (inj : AbsStruct34) (cmp : IsMatrixLinearEqPred1446) : IsArtinGaloisExistsPred280 := by
  intro T m _ V p κ _ _ _ r _ G _ R _ x s δ Φ φ F h t I τ c mvpoly_poly_tot_deg_exists_lem_18
  have mvpolyPolyAbsDef_78 := (inj T m V p G _).2 I τ c
  have key : ∀ L : List (Fin T.n), ∃ s' Φ', PolynomialRingsNs1260 s' (L.map δ).prod Φ' ∧ s' • (L.map δ).prod • t • x = t • x ∧
      SchemesCurvesNs522 Φ' r r (L.map φ).prod τ := fun L => by
    induction L with
    | nil => exact ⟨1, AlgEquiv.refl, fun y f => by simp, by simp, fun a => ⟨(mvpolyPolyAbsDef_78 a).1, fun u b e => (mvpolyPolyAbsDef_78 (a * b - u)).2.2
        ((R.1 _).1 (by rw [map_sub, map_mul]; exact sub_eq_zero.2 e))⟩⟩
    | cons j L ih =>
      obtain ⟨s', Φ', h1, h2, h3⟩ := ih
      have fx : s j • δ j • t • x = t • x := by rw [T.polynomialRingsDef_124, smul_comm, (F.fix.2 j).1]
      have e : ∀ y : T.X, (s' * s j) • ((j :: L).map δ).prod • y = s' • (L.map δ).prod • s j • δ j • y := fun y => by
        rw [List.map_cons, List.prod_cons, (Commute.list_prod_right _ _ (List.forall_mem_map.2 fun i _ => (F.fix.2 i).2 j)).eq,
          mul_smul, mul_smul, T.polynomialRingsDef_124]
      exact ⟨s' * s j, Φ'.trans (Φ j), fun y f => by rw [e]; exact ((F.pf j).pb y _).trans (h1 _ f), by rw [e, fx, h2],
        cmp T m m V p κ κ r r G G R R m κ r (s j) (δ j) (Φ j) (φ j) _ I τ Φ' _ I τ (F.pf j).pb c
          ((F.pf j).reg 1 (one_mem _) 1 (one_mem _) _ _ I τ (by rw [one_mul, mul_one]; exact (F.pf j).pb) c
            (by rw [one_mul, mul_one, fx]; exact c.1)) (fx.symm ▸ c) h3⟩
  obtain ⟨s', Φ', h1, h2, h3⟩ := key (List.finRange T.n)
  rw [← List.ofFn_eq_map] at h1 h2 h3
  generalize (List.ofFn φ).prod = ψ at h h3
  have fr : ∀ a : κ, ∃ u b, r b ≠ 0 ∧ a * r b = r u := fun a => by
    obtain ⟨u, b, rfl⟩ := R.2 a
    by_cases z : r b = 0
    · exact ⟨0, 1, by simp, by simp [z]⟩
    · exact ⟨u, b, z, div_mul_cancel₀ _ z⟩
  refine ⟨s', Φ', ⟨c, mvpoly_poly_tot_deg_exists_lem_18⟩, ⟨h1, h2⟩, fun i => ⟨(h3 (zmodZmodDef_140 m V i)).1, fun j => ?_⟩⟩
  obtain ⟨u, b, matrix_linear_eq_lem_4104, e⟩ := fr (ψ (r (zmodZmodDef_140 m V i)))
  obtain ⟨u', b', h_lt_hyp_748, e'⟩ := fr (ψ (r (zmodZmodDef_140 m V j)))
  have id : ψ (r (zmodZmodDef_140 m V i)) * r (zmodZmodDef_140 m V j) ^ p = r (zmodZmodDef_140 m V i) ^ p * ψ (r (zmodZmodDef_140 m V j)) := by
    by_cases z : r (zmodZmodDef_140 m V j) = 0
    · rw [z, map_zero, zero_pow G.1.ne_zero, mul_zero, mul_zero]
    · rw [← div_eq_div_iff ((map_ne_zero ψ).2 z) (pow_ne_zero p z), ← map_div₀, h, div_pow]
  have linear_recurrence_eq_lem_486 := (h3 _).2 _ _ e
  have linear_recurrence_eq_lem_500 := (h3 _).2 _ _ e'
  have linear_recurrence_eq_lem_320 : CoreArithmeticNs3798 V (τ (u.1 * b'.1 * m.z j ^ p - u'.1 * b.1 * m.z i ^ p)) :=
    (mvpolyPolyAbsDef_78 (u * b' * zmodZmodDef_140 m V j ^ p - u' * b * zmodZmodDef_140 m V i ^ p)).2.2 ((R.1 _).1 (by
      simp only [map_sub, map_mul, map_pow, ← e, ← e']; linear_combination r b * r b' * id))
  have linear_recurrence_eq_lem_844 : ¬ CoreArithmeticNs3798 V (τ (b.1 * b'.1)) := fun z => mul_ne_zero matrix_linear_eq_lem_4104 h_lt_hyp_748 ((map_mul r b b').symm.trans ((R.1 _).2 ((mvpolyPolyAbsDef_78 (b * b')).2.1 z)))
  simp only [map_sub, map_mul] at linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500 linear_recurrence_eq_lem_320 linear_recurrence_eq_lem_844 ⊢
  exact core_arithmetic_prop_lem_2334 (h3 (zmodZmodDef_140 m V i)).1 (h3 (zmodZmodDef_140 m V j)).1 (mvpolyPolyAbsDef_78 b).1 (mvpolyPolyAbsDef_78 b').1 (mvpolyPolyAbsDef_78 u).1 (mvpolyPolyAbsDef_78 u').1 (mvpolyPolyAbsDef_78 (zmodZmodDef_140 m V j ^ p)).1 (mvpolyPolyAbsDef_78 (zmodZmodDef_140 m V i ^ p)).1 linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500 linear_recurrence_eq_lem_320 linear_recurrence_eq_lem_844

end PureShimura.MatrixLinearNs832.CoreArithmeticNs626
