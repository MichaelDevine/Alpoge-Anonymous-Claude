import Proofs.CoreArithmetic.CoreArithmeticNs2522CoreArithmeticComputablePart2
import Proofs.MatrixLinear.CoreArithmeticNs2522InjEq320
import Proofs.ArtinGalois.ArtinGaloisNs50ComputableExists36

namespace CoreArithmeticNs2522

open SchemesCurvesGaloisNs4 NumberField IntermediateField ArtinGaloisNs790.ArtinGaloisNs2322

section
variable {K : AlgClosureLoc10} [NumberField K] {g k m n : ℕ} {c : ArtinGaloisNs2698 g k m} {β : ℕ → ℕ}

omit [NumberField K] in
theorem norm_iff_lem_38 {A : SchemesCurvesNs602 K} (x : 𝓞 K) : (∀ (w : ArtinGaloisNs2550 K) (E : CoreArithmeticNs40 w), ‖E.e (x : K)‖ = 1 → ArtinGaloisNs3078 A w) ↔
    (∀ (w : ArtinGaloisNs2550 K) (E : CoreArithmeticNs40 w), ‖E.e ((2 * x : 𝓞 K) : K)‖ = 1 → ArtinGaloisNs3078 A w) ∧
      ∀ (w : ArtinGaloisNs2550 K) (E : CoreArithmeticNs40 w), ‖E.e ((3 * x : 𝓞 K) : K)‖ = 1 → ArtinGaloisNs3078 A w := by
  simp only [ideal_norm_iff_lem]
  refine ⟨fun h => ⟨fun w E o => h w E (mt (w.asIdeal.mul_mem_left 2) o),
    fun w E o => h w E (mt (w.asIdeal.mul_mem_left 3) o)⟩, fun h w E o => ?_⟩
  by_cases p : 2 * x ∈ w.asIdeal
  · exact h.2 w E fun q => o (by simpa only [show 3 * x - 2 * x = x by ring] using w.asIdeal.sub_mem q p)
  · exact h.1 w E p

theorem ArtinGaloisNs2698.CoreArithmeticModelNs.artin_galois_prop_of_discr_finrank_lem (covers : CoreArithmeticNs150 β) (v : c.CoreArithmeticModelNs K n) (h₂ : 2 ≤ n)
    (deg : Module.finrank ℚ K ≤ min (β n) n) (matrix_linear_eq_lem_10600 : (discr K).natAbs ≤ n) (hg : g ≤ β n) (B : SchemesCurvesNs602 K)
    (dim : dim B = g) (d : c.ArtinGaloisNs138 B) : IsArtinGaloisExistsPred398 B := by
  obtain ⟨A, good, a, a₀, ha⟩ := matrix_linear_eq_lem_11752 core_arithmetic_eq_lem_18782 g k m c K n h₂ v
  obtain ⟨b, b₀, hb⟩ := d
  obtain ⟨H, -, h⟩ := covers
  exact fun e _ F => ⟨_, h n K B e _ F (deg.trans (min_le_left _ _)) ((F.dim_eq.symm.trans dim).trans_le hg)
    ⟨deg.trans (min_le_right _ _), matrix_linear_eq_lem_10600⟩ fun w E l =>
      (schemes_curves_prop_lem_506 b a (fun y => (hb y).trans (ha y).symm) b₀ a₀).matrix_linear_eq_lem_12950 (good.2 w E l)⟩

end

variable [Primcodable AlgebraicNumbers]

theorem computable_exists_lem_22 (field : IsComputableEqPred28) {β : ℕ → ℕ} (covers : CoreArithmeticNs150 β) (complete : IsDiscrFinrankComputableExistsPred2 β) :
    ∃ R, Computable R ∧ ∀ b, (∀ n, b ≤ n → b ≤ β n) → IsFinrankExistsPred182 R b := by
  obtain ⟨H, hH, complete⟩ := complete
  obtain ⟨R, hR, search⟩ := artin_galois_eq_lem_6634 (fun f => core_arithmetic_eq_lem_12988 f) field
  obtain ⟨N, hN, level⟩ := schemes_curves_exists_of_scheme_lem_6 field
  refine ⟨fun x => (List.range (x.2 + 1)).flatMap fun g => R ((x.1, N x), g, H (N x)), LinearRecurrenceNs142.LinearRecurrenceNatNs8.computable_eq_lem_28
    (LinearRecurrenceNs142.LinearRecurrenceNatNs8.computable_eq_lem_14 (LinearRecurrenceNs142.LinearRecurrenceNatNs8.add .snd (.const 1))) (h := fun (x : (AlgebraicNumbers × AlgebraicNumbers) × ℕ) g => R ((x.1, N x), g, H (N x)))
    (hR.comp (((LinearRecurrenceNs142.LinearRecurrenceNatNs8.computable_eq_lem_10 .fst).pair (hN.comp .fst)).pair (Computable.snd.pair (hH.comp (hN.comp .fst))))),
    fun b hb α δ _ deg m o i => ?_⟩
  obtain ⟨h₂, h₃, matrix_linear_eq_lem_10600, matrix_linear_mem_of_mvpoly_poly_lem_134⟩ := level α δ b
  replace deg := le_min (deg.trans (hb _ h₃)) (deg.trans h₃)
  obtain ⟨x, rfl⟩ : ∃ x : 𝓞 ℚ⟮α⟯, ((x : ℚ⟮α⟯) : AlgebraicNumbers) = δ :=
    ⟨⟨⟨δ, m⟩, (isIntegral_algHom_iff (ℚ⟮α⟯.val.toRingHom.toIntAlgHom) Subtype.val_injective).1 i⟩, rfl⟩
  have two : (((2 * x : 𝓞 ℚ⟮α⟯) : ℚ⟮α⟯) : AlgebraicNumbers) = 2 * ((x : ℚ⟮α⟯) : AlgebraicNumbers) := rfl
  have three : (((3 * x : 𝓞 ℚ⟮α⟯) : ℚ⟮α⟯) : AlgebraicNumbers) = 3 * ((x : ℚ⟮α⟯) : AlgebraicNumbers) := rfl
  refine ⟨fun y hy => ?_, fun A good => ?_⟩
  · obtain ⟨g, hg, hy⟩ := List.mem_flatMap.1 hy
    replace hg := Nat.lt_succ_iff.1 (List.mem_range.1 hg)
    obtain ⟨k, m, c, nine, valid, test, test', polynomialRingsDef_824⟩ := (search α _ _ g _).1 y hy
    obtain ⟨A, dim, h_step_hyp_35862, -⟩ := valid.core_arithmetic_exists_of_discr_finrank_lem
    rw [← two] at test
    rw [← three] at test'
    exact ⟨A, ⟨dim.trans_le hg, (norm_iff_lem_38 x).2 ⟨(valid.core_arithmetic_iff_lem_972 h_step_hyp_35862 x).1 test, (valid.norm_iff_lem_74 nine
      (valid.artin_galois_prop_of_discr_finrank_lem covers h₂ deg matrix_linear_eq_lem_10600 (hg.trans (hb _ h₃))) h_step_hyp_35862 x).1 test'⟩⟩, polynomialRingsDef_824 A h_step_hyp_35862⟩
  · obtain ⟨p, q⟩ := (norm_iff_lem_38 x).1 good.2
    obtain ⟨k, m, c, nine, valid, small, h_step_hyp_35862⟩ := complete _ _ A h₂ deg matrix_linear_eq_lem_10600 ⟨good.1.trans (hb _ h₃),
      fun w E l => p w E (le_antisymm (combinatorics_graph_le_of_fin_place_lem_2 (E.e.comp (algebraMap ℚ⟮α⟯ AlgebraicNumbers)) (2 * x)) (two ▸ matrix_linear_mem_of_mvpoly_poly_lem_134 _ E.e o l))⟩
    have test := (valid.core_arithmetic_iff_lem_972 h_step_hyp_35862 x).2 p
    have test' := (valid.norm_iff_lem_74 nine (valid.artin_galois_prop_of_discr_finrank_lem covers h₂ deg matrix_linear_eq_lem_10600 (good.1.trans (hb _ h₃)))
      h_step_hyp_35862 x).2 q
    rw [two] at test
    rw [three] at test'
    obtain ⟨y, hy, polynomialRingsDef_824⟩ := (search α _ _ _ _).2 k m c nine valid test test' small
    exact ⟨y, List.mem_flatMap.2 ⟨_, List.mem_range.2 (Nat.lt_succ_iff.2 good.1), hy⟩, polynomialRingsDef_824 A h_step_hyp_35862⟩

theorem CoreArithmeticNs1858.computable_exists_lem_22 (field : IsComputableEqPred28) {β : ℕ → ℕ} (h : CoreArithmeticNs1858 β)
    (hβ : Computable β) : ∃ R, Computable R ∧ ∀ b, (∀ n, b ≤ n → b ≤ β n) → IsFinrankExistsPred182 R b :=
  have covers := core_arithmetic_eq_lem_19332 matrix_linear_eq_lem_10028 (h.computable_eq_lem_76 hβ)
  CoreArithmeticNs2522.computable_exists_lem_22 field covers (core_arithmetic_prop_of_computable_lem_16 hβ matrix_linear_eq_lem_10028 core_arithmetic_eq_lem_21912 covers
    (artin_galois_eq_of_computable_lem_18 hβ (h.abelian_heights_eq_lem_1204 hβ)) core_arithmetic_eq_lem_18782 artin_galois_eq_lem_8414 submodule_sum_ne_zero_lem)

theorem computable_exists_lem_24 (field : IsComputableEqPred28) (h : WittSubspaceNs424.PolynomialRingsNs106 ∨ Arithmetic2.AbelianHeights.IsLogHeightDiscrFinrankExistsPred26) (b : ℕ) :
    ∃ R, Computable R ∧ IsFinrankExistsPred182 R b :=
  have ⟨_, _, h, level⟩ := abelian_heights_exists_lem_154 h
  ((core_arithmetic_eq_lem_8184 h level b).computable_exists_lem_22 field (.const b)).imp fun _ k => ⟨k.1, k.2 b fun _ _ => le_rfl⟩

omit [Primcodable AlgebraicNumbers] in
theorem artin_galois_eq_lem_1830 : IsComputableExistsPred92 := ⟨core_arithmetic_eq_lem_21522, fun field =>
  ⟨fun h => computable_exists_lem_24 field (.inl h), fun h =>
    ((core_arithmetic_eq_lem_2684 h).computable_exists_lem_22 field .id).imp fun _ k => ⟨k.1, fun b => k.2 b fun _ l => l⟩⟩⟩

end CoreArithmeticNs2522
