import Proofs.ArtinGalois.CoreArithmeticNs2522ArtinGaloisEqPart4
import Proofs.CoreArithmetic.CoreArithmeticNs2522CoreArithmeticExistsPart3

namespace CoreArithmeticNs2522

open ArtinGaloisNs50 SchemesCurvesGaloisNs4 NumberField IntermediateField ArtinGaloisNs790.ArtinGaloisNs2322

theorem Isomorphic.mvpoly_poly_ideal_eq_lem {K : AlgClosureLoc10} {A B : SchemesCurvesNs602 K} (h : Isomorphic A B) : dim A = dim B := by
  obtain ⟨f, -⟩ := h
  exact congrArg (fun x => (WithBot.unbotD 0 x).toNat) (IsHomeomorph.topologicalKrullDim_eq _
    (AlgebraicGeometry.Scheme.homeoOfIso ((CategoryTheory.Over.forget _).mapIso f)).isHomeomorph)

noncomputable def equations (g : ℕ) (x : SearchProcedure) : ArtinGaloisStruct642 :=
  (x.2.2.2.1, x.2.2.2.2.map (sum_eq_lem_2612 (wittSubspaceDef_174 g (16 * x.1.1)) x.1.2))

def IsComputableExistsPred174 (g q d : ℕ) : ℕ := 9 * (q * q * (polynomialRingsDef_400 g q d).factorial)

variable [Primcodable AlgebraicNumbers]

private theorem card_le_lem_1018 (field : IsComputableEqPred28) {D H : ℕ → ℕ → ℕ} {q : ℕ → ℕ}
    (hD : Computable₂ D) (hH : Computable₂ H) (hq : Computable q) (q₀ : ∀ n, q n ≠ 0) :
    ∃ R : ((AlgebraicNumbers × AlgebraicNumbers) × ℕ) × ℕ → List ArtinGaloisStruct642, Computable R ∧ ∀ α δ n g, ∃ (ζ : AlgebraicNumbers) (k : ℕ) (L : List SearchProcedure),
      k = IsComputableExistsPred174 g (q n) (D n (q n)) ∧ IsPrimitiveRoot ζ (2 * artinGaloisDef_112 g k ^ 2) ∧
      R (((α, δ), n), g) = (core_arithmetic_exists_lem_36 (fun x y => open Classical in decide ((artinGaloisDef_20 g x).CoreArithmeticStruct220
        (artinGaloisDef_20 g ((x.1.1, y.1.2), y.2)) ℚ⟮α⟯ (q n) (D n (q n)))) L).map (equations g) ∧
      (∀ x ∈ L, ComputableStruct α δ ζ n g k (q n) (polynomialRingsDef_400 g (q n) (D n (q n))) x) ∧
      ∀ m (c : ArtinGaloisNs2698 g k m), c.CoreArithmeticModelNs ℚ⟮α⟯ n → c.AbsStruct18 ℚ⟮α⟯ (2 * δ) → c.AbsStruct46 ℚ⟮α⟯ (3 * δ) →
        c.ConvexMeasureNs1206 ζ (q n) (polynomialRingsDef_400 g (q n) (D n (q n))) → c.ConvexMeasurePermNs (H n k) →
          ∃ y, ((k, m), y) ∈ L ∧ artinGaloisDef_20 g ((k, m), y) = c := by
  classical
  have : LinearRecurrenceNs142.LinearRecurrenceNatNs8.ComputableTypeclass := ⟨field.1, field.2⟩
  obtain ⟨L, hL, l⟩ := inj_ne_zero_lem_4 field (core_arithmetic_eq_lem_12988 field)
  obtain ⟨Z, IsConvexMeasureExistsPred82, z⟩ := computable_ne_zero_lem field
  have n : Computable fun x : ((AlgebraicNumbers × AlgebraicNumbers) × ℕ) × ℕ => x.1.2 := LinearRecurrenceNs142.LinearRecurrenceNatNs8.snd .fst
  have q' := hq.comp n
  have d := hD.comp n q'
  have r : Computable fun x : ((AlgebraicNumbers × AlgebraicNumbers) × ℕ) × ℕ => polynomialRingsDef_400 x.2 (q x.1.2) (D x.1.2 (q x.1.2)) :=
    LinearRecurrenceNs142.LinearRecurrenceNatNs8.add (LinearRecurrenceNs142.LinearRecurrenceNatNs8.add (LinearRecurrenceNs142.LinearRecurrenceNatNs8.add (LinearRecurrenceNs142.LinearRecurrenceNatNs8.mul (computable_eq_lem_946 .snd q') d) (LinearRecurrenceNs142.LinearRecurrenceNatNs8.mul (.const 8) d))
      (LinearRecurrenceNs142.LinearRecurrenceNatNs8.mul d d)) (.const 1)
  have k : Computable fun x : ((AlgebraicNumbers × AlgebraicNumbers) × ℕ) × ℕ => IsComputableExistsPred174 x.2 (q x.1.2) (D x.1.2 (q x.1.2)) :=
    LinearRecurrenceNs142.LinearRecurrenceNatNs8.mul (.const 9) (LinearRecurrenceNs142.LinearRecurrenceNatNs8.mul (LinearRecurrenceNs142.LinearRecurrenceNatNs8.mul q' q') (LinearRecurrenceNs142.LinearRecurrenceNatNs8.factorial_2 r))
  have ζ := IsConvexMeasureExistsPred82.comp (LinearRecurrenceNs142.LinearRecurrenceNatNs8.mul (.const 2) (LinearRecurrenceNs142.LinearRecurrenceNatNs8.pow (computable_eq_lem_666 .snd k) (.const 2)))
  have c := hL.comp ((Computable.fst.pair (Computable.snd.pair (hH.comp n k))).pair (k.pair (ζ.pair (q'.pair r))))
  have T := (LinearRecurrenceNs142.LinearRecurrenceNatNs8.computable_eq_lem_722 artin_galois_eq_of_computable_lem_14 (g := fun x : (((AlgebraicNumbers × AlgebraicNumbers) × ℕ) × ℕ) × SearchProcedure × SearchProcedure =>
    (((x.1.1.1.1, q x.1.1.2, D x.1.1.2 (q x.1.1.2)), x.1.2), x.2)) ((((LinearRecurrenceNs142.LinearRecurrenceNatNs8.computable_eq_lem_10 (LinearRecurrenceNs142.LinearRecurrenceNatNs8.computable_eq_lem_10 (LinearRecurrenceNs142.LinearRecurrenceNatNs8.computable_eq_lem_10 .fst))).pair
      ((q'.comp .fst).pair (d.comp .fst))).pair (LinearRecurrenceNs142.LinearRecurrenceNatNs8.snd .fst)).pair .snd)).decide
  have x : Computable fun x : (((AlgebraicNumbers × AlgebraicNumbers) × ℕ) × ℕ) × SearchProcedure => x.2.2.2.2 := LinearRecurrenceNs142.LinearRecurrenceNatNs8.snd (LinearRecurrenceNs142.LinearRecurrenceNatNs8.snd (LinearRecurrenceNs142.LinearRecurrenceNatNs8.snd .snd))
  have e : Computable fun x : (((AlgebraicNumbers × AlgebraicNumbers) × ℕ) × ℕ) × SearchProcedure => equations x.1.2 x.2 := (LinearRecurrenceNs142.LinearRecurrenceNatNs8.computable_eq_lem_10 x).pair
    (computable_eq_lem_1338 (computable_eq_lem_946 (LinearRecurrenceNs142.LinearRecurrenceNatNs8.snd .fst) (LinearRecurrenceNs142.LinearRecurrenceNatNs8.computable_eq_lem_10 (LinearRecurrenceNs142.LinearRecurrenceNatNs8.computable_eq_lem_10 .snd))) (LinearRecurrenceNs142.LinearRecurrenceNatNs8.snd (LinearRecurrenceNs142.LinearRecurrenceNatNs8.computable_eq_lem_10 .snd))
      (LinearRecurrenceNs142.LinearRecurrenceNatNs8.snd x))
  refine ⟨_, computable_eq_lem_996 (computable_eq_lem_330 (T := fun (a : ((AlgebraicNumbers × AlgebraicNumbers) × ℕ) × ℕ) x y => decide ((artinGaloisDef_20 a.2 x).CoreArithmeticStruct220
    (artinGaloisDef_20 a.2 ((x.1.1, y.1.2), y.2)) ℚ⟮a.1.1.1⟯ (q a.1.2) (D a.1.2 (q a.1.2)))) T c) e, fun α δ n g =>
      ⟨_, _, _, rfl, z _ ?_, rfl, l _ _ _ _ _ _ _ _ _⟩⟩
  have := q₀ n
  unfold artinGaloisDef_112 wittSubspaceDef_174 IsComputableExistsPred174
  positivity

theorem computable_exists_lem_20 (field : IsComputableEqPred28) {β : ℕ → ℕ} {D H : ℕ → ℕ → ℕ}
    {q : ℕ → ℕ} (hD : Computable₂ D) (hH : Computable₂ H) (hq : Computable q) (q₀ : ∀ n, q n ≠ 0) (covers : CoreArithmeticNs150 β)
    (sound : IsPolynomialRingsEqPred1208) (complete : IsDiscrFinrankLePred2 β D) (coreArithmeticDef_826 : IsDiscrFinrankExistsPred4 β q H) :
    ∃ R, Computable R ∧ ∀ b, (∀ n, b ≤ n → b ≤ β n) → IsFinrankNeZeroPred18 R b := by
  classical
  obtain ⟨R, hR, card_le_lem_910⟩ := card_le_lem_1018 field hD hH hq q₀
  obtain ⟨N, hN, level⟩ := schemes_curves_exists_of_scheme_lem_6 field
  refine ⟨fun x => (List.range (x.2 + 1)).flatMap fun g => R ((x.1, N x), g), LinearRecurrenceNs142.LinearRecurrenceNatNs8.computable_eq_lem_28
    (LinearRecurrenceNs142.LinearRecurrenceNatNs8.computable_eq_lem_14 (LinearRecurrenceNs142.LinearRecurrenceNatNs8.add .snd (.const 1))) (h := fun (x : (AlgebraicNumbers × AlgebraicNumbers) × ℕ) g => R ((x.1, N x), g))
    (hR.comp (((LinearRecurrenceNs142.LinearRecurrenceNatNs8.computable_eq_lem_10 .fst).pair (hN.comp .fst)).pair .snd)), fun b hb => ?_⟩
  have key (α δ : AlgebraicNumbers) [NumberField ℚ⟮α⟯] (deg : Module.finrank ℚ ℚ⟮α⟯ ≤ b) (m : δ ∈ ℚ⟮α⟯) (o : δ ≠ 0)
      (i : IsIntegral ℤ δ) (g : ℕ) (hg : g ≤ b) :
      (∀ x ∈ R (((α, δ), N ((α, δ), b)), g), ∃ A : SchemesCurvesNs602 ℚ⟮α⟯, dim A = g ∧ AbsStruct18 b δ A ∧ CoreArithmeticNs3336 x A) ∧
      (∀ A : SchemesCurvesNs602 ℚ⟮α⟯, dim A = g → AbsStruct18 b δ A → ∃ x ∈ R (((α, δ), N ((α, δ), b)), g), CoreArithmeticNs3336 x A) ∧
      (R (((α, δ), N ((α, δ), b)), g)).Pairwise fun x y =>
        ∀ A B : SchemesCurvesNs602 ℚ⟮α⟯, CoreArithmeticNs3336 x A → CoreArithmeticNs3336 y B → ¬ Isomorphic A B := by
    obtain ⟨h₂, h₃, matrix_linear_eq_lem_10600, matrix_linear_mem_of_mvpoly_poly_lem_134⟩ := level α δ b
    replace deg := le_min (deg.trans (hb _ h₃)) (deg.trans h₃)
    obtain ⟨ζ, k, L, hk, root, e, pass, artinGaloisDef_1072⟩ := card_le_lem_910 α δ (N ((α, δ), b)) g
    generalize N ((α, δ), b) = n at *
    obtain ⟨x, rfl⟩ : ∃ x : 𝓞 ℚ⟮α⟯, ((x : ℚ⟮α⟯) : AlgebraicNumbers) = δ :=
      ⟨⟨⟨δ, m⟩, (isIntegral_algHom_iff (ℚ⟮α⟯.val.toRingHom.toIntAlgHom) Subtype.val_injective).1 i⟩, rfl⟩
    have two : (((2 * x : 𝓞 ℚ⟮α⟯) : ℚ⟮α⟯) : AlgebraicNumbers) = 2 * ((x : ℚ⟮α⟯) : AlgebraicNumbers) := rfl
    have three : (((3 * x : 𝓞 ℚ⟮α⟯) : ℚ⟮α⟯) : AlgebraicNumbers) = 3 * ((x : ℚ⟮α⟯) : AlgebraicNumbers) := rfl
    have nine : 9 ∣ k := hk ▸ dvd_mul_right _ _
    have above {A : SchemesCurvesNs602 ℚ⟮α⟯} (good : AbsStruct18 b ((x : ℚ⟮α⟯) : AlgebraicNumbers) A) : IsArtinGaloisLePred30 (β n) n A :=
      ⟨good.1.trans (hb _ h₃), fun w E l => ((norm_iff_lem_38 x).1 good.2).1 w E
        (le_antisymm (combinatorics_graph_le_of_fin_place_lem_2 (E.e.comp (algebraMap ℚ⟮α⟯ AlgebraicNumbers)) (2 * x)) (two ▸ matrix_linear_mem_of_mvpoly_poly_lem_134 _ E.e o l))⟩
    have core_arithmetic_prop_lem_162 (y) (hy : y ∈ L) : ∃ A : SchemesCurvesNs602 ℚ⟮α⟯, dim A = g ∧ AbsStruct18 b ((x : ℚ⟮α⟯) : AlgebraicNumbers) A ∧
        (artinGaloisDef_20 g y).ArtinGaloisNs138 A ∧ CoreArithmeticNs3336 (equations g y) A := by
      have p := pass y hy
      obtain ⟨A, dim, h_step_hyp_35862, -⟩ := p.valid.core_arithmetic_exists_of_discr_finrank_lem
      exact ⟨A, dim, ⟨dim.trans_le hg, (norm_iff_lem_38 x).2 ⟨(p.valid.core_arithmetic_iff_lem_972 h_step_hyp_35862 x).1 (two ▸ p.two),
        (p.valid.norm_iff_lem_74 (p.exponent ▸ nine) (p.valid.artin_galois_prop_of_discr_finrank_lem covers h₂ deg matrix_linear_eq_lem_10600 (hg.trans (hb _ h₃)))
          h_step_hyp_35862 x).1 (three ▸ p.three)⟩⟩, h_step_hyp_35862, polynomialRingsDef_824 p.length p.valid A h_step_hyp_35862⟩
    obtain ⟨sub, pair, cover⟩ := core_arithmetic_exists_lem_86 (fun x y => open Classical in decide ((artinGaloisDef_20 g x).CoreArithmeticStruct220
      (artinGaloisDef_20 g ((x.1.1, y.1.2), y.2)) ℚ⟮α⟯ (q n) (D n (q n)))) L
    rw [e]
    refine ⟨List.forall_mem_map.2 fun y hy => (core_arithmetic_prop_lem_162 y (sub.subset hy)).imp fun _ h => ⟨h.1, h.2.1, h.2.2.2⟩,
      ?_, List.pairwise_map.2 (pair.imp_of_mem ?_)⟩
    · rintro A rfl good
      obtain ⟨p, p'⟩ := (norm_iff_lem_38 x).1 good.2
      obtain ⟨m, c, valid, small, h_step_hyp_35862, f⟩ := coreArithmeticDef_826 _ n A k _ ζ h₂ deg matrix_linear_eq_lem_10600 (above good)
        (by have := q₀ n; rw [hk, IsComputableExistsPred174]; positivity) (Dvd.intro_left 9 hk.symm) root
      obtain ⟨y, hy, rfl⟩ := artinGaloisDef_1072 m c valid (two ▸ (valid.core_arithmetic_iff_lem_972 h_step_hyp_35862 x).2 p) (three ▸
        (valid.norm_iff_lem_74 nine (valid.artin_galois_prop_of_discr_finrank_lem covers h₂ deg matrix_linear_eq_lem_10600 (hg.trans (hb _ h₃))) h_step_hyp_35862 x).2 p') f small
      obtain h | ⟨⟨⟨k', m'⟩, z⟩, hz, h⟩ := cover _ hy
      · exact ⟨_, List.mem_map_of_mem h, polynomialRingsDef_824 (pass _ hy).length valid A h_step_hyp_35862⟩
      · obtain ⟨B, -, -, d, p⟩ := core_arithmetic_prop_lem_162 _ (sub.subset hz)
        have u := pass _ (sub.subset hz)
        obtain rfl : k' = k := u.exponent
        exact ⟨_, List.mem_map_of_mem hz, p.schemes_curves_prop_lem_350
          (sound _ n n _ _ _ _ _ _ ζ _ _ A B valid u.valid f u.coreArithmeticDef_826 h_step_hyp_35862 d (by simpa using h))⟩
    · rintro ⟨⟨k₁, m₁⟩, y⟩ ⟨⟨k₂, m₂⟩, z⟩ hy hz h A B p p' j
      obtain ⟨A', -, good, d, r⟩ := core_arithmetic_prop_lem_162 _ (sub.subset hy)
      obtain ⟨B', -, -, d', r'⟩ := core_arithmetic_prop_lem_162 _ (sub.subset hz)
      have u := pass _ (sub.subset hy)
      have v := pass _ (sub.subset hz)
      obtain rfl : k₁ = k := u.exponent
      obtain rfl : k₂ = k₁ := v.exponent
      exact (show ¬ _ by simpa using h) (complete _ n n n _ _ _ _ _ _ ζ _ _ A' B' deg matrix_linear_eq_lem_10600 (hg.trans (hb _ h₃)) (above good)
        u.valid v.valid u.coreArithmeticDef_826 v.coreArithmeticDef_826 d d' (((p'.schemes_curves_prop_lem_350 j).schemes_curves_prop_lem_350 (r.schemes_curves_prop_lem_950 p)).schemes_curves_prop_lem_950 r'))
  refine ⟨fun α δ _ deg m o i => ⟨fun x hx => ?_, fun A good => ?_⟩, fun α δ _ deg m o i =>
    List.pairwise_flatMap.2 ⟨fun g hg => (key α δ deg m o i g (Nat.lt_succ_iff.1 (List.mem_range.1 hg))).2.2,
      List.pairwise_lt_range.imp_of_mem fun {g g'} hg hg' l x hx y hy A B p p' j => l.ne ?_⟩⟩
  · obtain ⟨g, hg, hx⟩ := List.mem_flatMap.1 hx
    exact ((key α δ deg m o i g (Nat.lt_succ_iff.1 (List.mem_range.1 hg))).1 x hx).imp fun _ h => h.2
  · obtain ⟨x, hx, p⟩ := (key α δ deg m o i _ good.1).2.1 A rfl good
    exact ⟨x, List.mem_flatMap.2 ⟨_, List.mem_range.2 (Nat.lt_succ_iff.2 good.1), hx⟩, p⟩
  · obtain ⟨A', rfl, -, r⟩ := (key α δ deg m o i g (Nat.lt_succ_iff.1 (List.mem_range.1 hg))).1 x hx
    obtain ⟨B', rfl, -, r'⟩ := (key α δ deg m o i g' (Nat.lt_succ_iff.1 (List.mem_range.1 hg'))).1 y hy
    exact (r.schemes_curves_prop_lem_950 p).mvpoly_poly_ideal_eq_lem.trans (j.mvpoly_poly_ideal_eq_lem.trans (p'.schemes_curves_prop_lem_950 r').mvpoly_poly_ideal_eq_lem)

end CoreArithmeticNs2522
