import Proofs.MatrixLinear.CoreArithmeticNs2522ConvexMeasureFixed
import Proofs.ArtinGalois.ArtinGaloisNs50AbsExistsComputable
import Proofs.CoreArithmetic.CoreArithmeticNs2522SchemesCurves950

namespace CoreArithmeticNs2522

open SchemesCurvesGaloisNs4 NumberField IntermediateField ArtinGaloisNs790.ArtinGaloisNs2322

section
variable {K : AlgClosureLoc10} [NumberField K] {g k m n : ℕ} {c : ArtinGaloisNs2698 g k m} {A : SchemesCurvesNs602 K}

omit [NumberField K] in
theorem ideal_norm_iff_lem {w : ArtinGaloisNs2550 K} (E : CoreArithmeticNs40 w) (x : 𝓞 K) : ‖E.e (x : K)‖ = 1 ↔ x ∉ w.asIdeal := by
  rw [E.above, not_lt]
  exact ⟨fun h => h.ge, le_antisymm (combinatorics_graph_le_of_fin_place_lem_2 (E.e.comp (algebraMap K AlgebraicNumbers)) x)⟩

theorem ArtinGaloisNs2698.CoreArithmeticModelNs.core_arithmetic_iff_lem_972 (v : c.CoreArithmeticModelNs K n) (d : c.ArtinGaloisNs138 A) (x : 𝓞 K) :
    c.AbsStruct18 K ((2 * x : 𝓞 K) : K) ↔ ∀ (w : ArtinGaloisNs2550 K) (E : CoreArithmeticNs40 w), ‖E.e ((2 * x : 𝓞 K) : K)‖ = 1 → ArtinGaloisNs3078 A w := by
  have odd {w : ArtinGaloisNs2550 K} (E : CoreArithmeticNs40 w) (h : ‖E.e ((2 * x : 𝓞 K) : K)‖ = 1) : ¬ CoreArithmeticNs1746 w 2 := fun o =>
    (ideal_norm_iff_lem E _).1 h (w.asIdeal.mul_mem_right x (by simpa [CoreArithmeticNs1746] using o))
  refine ⟨fun h w E u => (v.core_arithmetic_iff_lem_70 d w (odd E u)).2 fun E' => ?_, fun h => ?_⟩
  · replace u := (ideal_norm_iff_lem E' _).2 ((ideal_norm_iff_lem E _).1 u)
    refine ⟨fun a b => ?_, fun s f l a ha t e i j => h.fixed l a ha t e i j E'.p E'.e s u f⟩
    obtain ⟨_, ⟨b', ⟨t, e⟩, rfl⟩, o⟩ := h.core_arithmetic_eq_of_log_prime_lem a b E'.p E'.e u
    exact ⟨b', t, e, o⟩
  have key (p : ℕ) [Fact p.Prime] (ι : AlgebraicNumbers →+* PadicAlgCl p) (u : ‖ι ((2 * x : 𝓞 K) : K)‖ = 1) :=
    let E : CoreArithmeticNs40 (prime_eventually_lem (ι.comp (algebraMap K AlgebraicNumbers))) := ⟨p, ι, fun _ => Iff.rfl⟩
    (v.core_arithmetic_iff_lem_70 d _ (odd E u)).1 (h _ E u) E
  refine ⟨fun a b p _ ι u => ?_, fun l a ha t e i j p _ ι s u f => (key p ι u).2 s f l a ha t e i j⟩
  obtain ⟨b', t, e, o⟩ := (key p ι u).1 a b
  exact ⟨_, ⟨b', ⟨t, e⟩, rfl⟩, o⟩

end

variable [Primcodable AlgebraicNumbers]

theorem schemes_curves_exists_of_scheme_lem_6 (field : IsComputableEqPred28) : ∃ N : (AlgebraicNumbers × AlgebraicNumbers) × ℕ → ℕ, Computable N ∧
    ∀ (α δ : AlgebraicNumbers) (b : ℕ) [NumberField ℚ⟮α⟯], 2 ≤ N ((α, δ), b) ∧ b ≤ N ((α, δ), b) ∧
      (discr ℚ⟮α⟯).natAbs ≤ N ((α, δ), b) ∧ ∀ (p : ℕ) [Fact p.Prime] (ι : AlgebraicNumbers →+* PadicAlgCl p), δ ≠ 0 →
        N ((α, δ), b) < p → 1 ≤ ‖ι (2 * δ)‖ := by
  have : LinearRecurrenceNs142.LinearRecurrenceNatNs8.ComputableTypeclass := ⟨field.1, field.2⟩
  obtain ⟨S, hS, s⟩ := LinearRecurrenceNs142.LinearRecurrenceNs24.computable_iff_lem_20
  obtain ⟨Φ, hΦ, d⟩ := LinearRecurrenceNs142.discr_finrank_exists_lem
  have h : Computable fun x : (AlgebraicNumbers × AlgebraicNumbers) × ℕ => (S [x.1.1, 2 * x.1.2]).2 :=
    LinearRecurrenceNs142.LinearRecurrenceNatNs8.snd (hS.comp (Computable.list_cons.comp (LinearRecurrenceNs142.LinearRecurrenceNatNs8.computable_eq_lem_10 .fst) (Computable.list_cons.comp (field.2.comp (.const 2) (LinearRecurrenceNs142.LinearRecurrenceNatNs8.snd .fst)) (.const []))))
  refine ⟨_, LinearRecurrenceNs142.LinearRecurrenceNatNs8.add (LinearRecurrenceNs142.LinearRecurrenceNatNs8.add (LinearRecurrenceNs142.LinearRecurrenceNatNs8.add (.const 2) .snd) h) (hΦ.1.comp h), fun α δ b _ =>
    ⟨by dsimp only; omega, by dsimp only; omega, le_add_left (d _ _ (AdjoinSimple.gen ℚ α) ?_ ?_).2,
      fun p _ ι o l => norm_le_of_prime_lem_106 ι (((s _).2 _).1 ((s [α, 2 * δ]).1 _ (by simp)))
        (mul_ne_zero two_ne_zero o) (by dsimp only at l; omega)⟩⟩
  · exact lift_injective _ (by rw [lift_top, lift_adjoin_simple]; rfl)
  · exact (LinearRecurrenceNs142.poly_iff_lem_18 (algebraMap ℚ⟮α⟯ AlgebraicNumbers)).1 (((s _).2 _).1 ((s [α, 2 * δ]).1 α (by simp)))

theorem computable_exists_lem_6 (field : IsComputableEqPred28) {β : ℕ → ℕ} (complete : IsDiscrFinrankComputableExistsPred6 β) :
    ∃ R, Computable R ∧ ∀ b, (∀ n, b ≤ n → b ≤ β n) → IsFinrankExistsPred130 R b := by
  obtain ⟨H, hH, complete⟩ := complete
  obtain ⟨R, hR, search⟩ := artin_galois_eq_lem_7060 (fun f => core_arithmetic_eq_lem_12988 f) field
  obtain ⟨N, hN, level⟩ := schemes_curves_exists_of_scheme_lem_6 field
  refine ⟨fun x => (List.range (x.2 + 1)).flatMap fun g => R (((x.1.1, 2 * x.1.2), N x), g, H (N x)), LinearRecurrenceNs142.LinearRecurrenceNatNs8.computable_eq_lem_28
    (LinearRecurrenceNs142.LinearRecurrenceNatNs8.computable_eq_lem_14 (LinearRecurrenceNs142.LinearRecurrenceNatNs8.add .snd (.const 1)))
    (h := fun (x : (AlgebraicNumbers × AlgebraicNumbers) × ℕ) g => R (((x.1.1, 2 * x.1.2), N x), g, H (N x)))
    (hR.comp ((((LinearRecurrenceNs142.LinearRecurrenceNatNs8.computable_eq_lem_10 (LinearRecurrenceNs142.LinearRecurrenceNatNs8.computable_eq_lem_10 .fst)).pair (field.2.comp (.const 2) (LinearRecurrenceNs142.LinearRecurrenceNatNs8.snd (LinearRecurrenceNs142.LinearRecurrenceNatNs8.computable_eq_lem_10 .fst)))).pair
      (hN.comp .fst)).pair (Computable.snd.pair (hH.comp (hN.comp .fst))))),
    fun b hb α δ _ deg m o i => ?_⟩
  obtain ⟨h₂, h₃, matrix_linear_eq_lem_10600, matrix_linear_mem_of_mvpoly_poly_lem_134⟩ := level α δ b
  obtain ⟨x, hx⟩ : ∃ x : 𝓞 ℚ⟮α⟯, (((2 * x : 𝓞 ℚ⟮α⟯) : ℚ⟮α⟯) : AlgebraicNumbers) = 2 * δ :=
    ⟨⟨⟨δ, m⟩, (isIntegral_algHom_iff (ℚ⟮α⟯.val.toRingHom.toIntAlgHom) Subtype.val_injective).1 i⟩, rfl⟩
  refine ⟨fun y hy => ?_, fun A good => ?_⟩
  · obtain ⟨g, hg, hy⟩ := List.mem_flatMap.1 hy
    obtain ⟨k, m, c, valid, test, polynomialRingsDef_824⟩ := (search α _ _ g _).1 y hy
    obtain ⟨A, dim, h_step_hyp_35862, -⟩ := valid.core_arithmetic_exists_of_discr_finrank_lem
    exact ⟨A, ⟨dim.trans_le (Nat.lt_succ_iff.1 (List.mem_range.1 hg)),
      hx ▸ (valid.core_arithmetic_iff_lem_972 h_step_hyp_35862 x).1 (hx ▸ test)⟩, polynomialRingsDef_824 A h_step_hyp_35862⟩
  · obtain ⟨k, m, c, valid, small, h_step_hyp_35862⟩ := complete _ _ A h₂ (le_min (deg.trans (hb _ h₃)) (deg.trans h₃)) matrix_linear_eq_lem_10600
      ⟨good.1.trans (hb _ h₃), fun w E l => good.2 w E (le_antisymm
        (hx ▸ combinatorics_graph_le_of_fin_place_lem_2 (E.e.comp (algebraMap ℚ⟮α⟯ AlgebraicNumbers)) (2 * x)) (matrix_linear_mem_of_mvpoly_poly_lem_134 _ E.e o l))⟩
    obtain ⟨y, hy, polynomialRingsDef_824⟩ := (search α (2 * δ) _ _ _).2 k m c valid
      (hx ▸ (valid.core_arithmetic_iff_lem_972 h_step_hyp_35862 x).2 (hx ▸ good.2)) small
    exact ⟨y, List.mem_flatMap.2 ⟨_, List.mem_range.2 (Nat.lt_succ_iff.2 good.1), hy⟩, polynomialRingsDef_824 A h_step_hyp_35862⟩

theorem computable_exists_lem_50 (field : IsComputableEqPred28) (h : WittSubspaceNs424.PolynomialRingsNs106 ∨ Arithmetic2.AbelianHeights.IsLogHeightDiscrFinrankExistsPred26) (b : ℕ) :
    ∃ R, Computable R ∧ IsFinrankExistsPred130 R b :=
  have ⟨_, _, h, level⟩ := abelian_heights_exists_lem_154 h
  (computable_exists_lem_6 field ((core_arithmetic_eq_lem_8184 h level b).core_arithmetic_prop_of_computable_lem_26 (.const b))).imp
    fun _ k => ⟨k.1, k.2 b fun _ _ => le_rfl⟩

omit [Primcodable AlgebraicNumbers] in
theorem artin_galois_eq_lem_2432 : IsComputableExistsPred152 := fun field => ⟨fun h => computable_exists_lem_50 field (.inl h), fun h =>
  (computable_exists_lem_6 field ((core_arithmetic_eq_lem_2684 h).core_arithmetic_prop_of_computable_lem_26 .id)).imp fun _ k => ⟨k.1, fun b => k.2 b fun _ l => l⟩⟩

end CoreArithmeticNs2522
