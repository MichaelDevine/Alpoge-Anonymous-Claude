import Proofs.ArtinGalois.CoreArithmeticNs2522SubmoduleAbsSum

namespace CoreArithmeticNs2522

open ArtinGaloisNs50 SchemesCurvesGaloisNs4 LinearRecurrenceNs142.LinearRecurrenceNatNs8 IntermediateField

variable [Primcodable AlgebraicNumbers]

attribute [local irreducible] ArtinGaloisNs2698.CoreArithmeticStruct220 in
theorem artin_galois_eq_of_computable_lem_14 [ComputableTypeclass] : ComputablePred fun x : ((AlgebraicNumbers × ℕ × ℕ) × ℕ) × SearchProcedure × SearchProcedure =>
    (artinGaloisDef_20 x.1.2 x.2.1).CoreArithmeticStruct220 (artinGaloisDef_20 x.1.2 ((x.2.1.1.1, x.2.2.1.2), x.2.2.2)) ℚ⟮x.1.1.1⟯ x.1.1.2.1 x.1.1.2.2 :=
  have x : Computable fun x : ((AlgebraicNumbers × ℕ × ℕ) × ℕ) × SearchProcedure × SearchProcedure => x.2.1 := computable_eq_lem_10 .snd
  have y : Computable fun x : ((AlgebraicNumbers × ℕ × ℕ) × ℕ) × SearchProcedure × SearchProcedure => x.2.2 := snd .snd
  (computable_eq_lem_1234 (C := fun x => x.2.1.2.1.1) (C' := fun x => x.2.2.2.1.1) (W := fun x => x.2.1.2.1.2.1)
    (W' := fun x => x.2.2.2.1.2.1) (F := fun x => x.2.1.2.2.2.2) (F' := fun x => x.2.2.2.2.2.2)
    (ν := fun x => x.2.1.2.1.2.2) (ν' := fun x => x.2.2.2.1.2.2) (snd .fst) (computable_eq_lem_10 (computable_eq_lem_10 x)) (snd (computable_eq_lem_10 x)) (snd (computable_eq_lem_10 y))
    (computable_eq_lem_10 (snd (computable_eq_lem_10 .fst))) (snd (snd (computable_eq_lem_10 .fst))) (computable_eq_lem_10 (computable_eq_lem_10 .fst)) (computable_eq_lem_10 (snd (snd x))) (computable_eq_lem_10 (snd (snd y)))
    (computable_eq_lem_10 (snd (snd (snd x)))) (computable_eq_lem_10 (snd (snd (snd y))))).of_eq fun _ => Iff.rfl

structure ComputableStruct (α δ ζ : AlgebraicNumbers) (n g k q R : ℕ) (x : SearchProcedure) : Prop where
  exponent : x.1.1 = k
  length : x.2.2.2.1.length = x.1.2
  valid : (artinGaloisDef_20 g x).CoreArithmeticModelNs ℚ⟮α⟯ n
  two : (artinGaloisDef_20 g x).AbsStruct18 ℚ⟮α⟯ (2 * δ)
  three : (artinGaloisDef_20 g x).AbsStruct46 ℚ⟮α⟯ (3 * δ)
  coreArithmeticDef_826 : (artinGaloisDef_20 g x).ConvexMeasureNs1206 ζ q R

theorem inj_ne_zero_lem_4 (c : IsComputableEqPred28) (D : ComputableStruct4) :
    ∃ L : (((AlgebraicNumbers × AlgebraicNumbers) × ℕ) × ℕ × ℕ) × ℕ × AlgebraicNumbers × ℕ × ℕ → List SearchProcedure, Computable L ∧ ∀ α δ n g H k ζ q R,
      (∀ x ∈ L ((((α, δ), n), g, H), k, ζ, q, R), ComputableStruct α δ ζ n g k q R x) ∧
      ∀ m (c : ArtinGaloisNs2698 g k m), c.CoreArithmeticModelNs ℚ⟮α⟯ n → c.AbsStruct18 ℚ⟮α⟯ (2 * δ) → c.AbsStruct46 ℚ⟮α⟯ (3 * δ) → c.ConvexMeasureNs1206 ζ q R →
        c.ConvexMeasurePermNs H → ∃ y, ((k, m), y) ∈ L ((((α, δ), n), g, H), k, ζ, q, R) ∧ artinGaloisDef_20 g ((k, m), y) = c := by
  classical
  have : ComputableTypeclass := ⟨c.1, c.2⟩
  obtain ⟨S, hS, s⟩ := LinearRecurrenceNs142.LinearRecurrenceNs24.computable_iff_lem_14
  have π : Computable fun x : (((AlgebraicNumbers × AlgebraicNumbers) × ℕ) × ℕ × ℕ) × ℕ × ℕ × ℕ => x.1.2.1 := computable_eq_lem_10 (snd .fst)
  have T := pow (mul (mul (const 16) (computable_eq_lem_10 .snd)) (computable_eq_lem_666 π (computable_eq_lem_10 .snd))) π
  have H := computable_eq_lem_14 (add (snd (Computable.snd (α := (AlgebraicNumbers × AlgebraicNumbers) × ℕ) (β := ℕ × ℕ))) (const 1))
  have L := computable_eq_lem_644 (computable_eq_lem_1038 H (computable_eq_lem_1038 H H)) (computable_eq_lem_96 π
    (computable_eq_lem_10 .snd) (computable_eq_lem_10 (snd .snd)) (snd (snd .snd)) (mul T T) (computable_eq_lem_946 π (computable_eq_lem_10 .snd)) (hS.comp (snd (snd .fst))))
  have x : Computable fun x : (((AlgebraicNumbers × AlgebraicNumbers) × ℕ) × ℕ × ℕ) × SearchProcedure => x.2.2 := snd .snd
  have v : ComputablePred fun x : (((AlgebraicNumbers × AlgebraicNumbers) × ℕ) × ℕ × ℕ) × SearchProcedure =>
      (artinGaloisDef_20 x.1.2.1 x.2).CoreArithmeticModelNs ℚ⟮x.1.1.1.1⟯ x.1.1.2 :=
    computable_eq_lem_408 D (computable_eq_lem_10 (snd .fst)) (computable_eq_lem_10 (computable_eq_lem_10 .snd)) (snd (computable_eq_lem_10 .snd)) (snd (computable_eq_lem_10 .fst)) (computable_eq_lem_10 (computable_eq_lem_10 x))
      (computable_eq_lem_10 (snd (computable_eq_lem_10 x))) (computable_eq_lem_10 (snd x)) (snd (snd (snd x))) (snd (snd (computable_eq_lem_10 x))) (computable_eq_lem_10 (snd (snd x)))
        (computable_eq_lem_10 (computable_eq_lem_10 (computable_eq_lem_10 .fst)))
  have w : ComputablePred fun x : (((AlgebraicNumbers × AlgebraicNumbers) × ℕ) × ℕ × ℕ) × SearchProcedure =>
      (artinGaloisDef_20 x.1.2.1 x.2).AbsStruct18 ℚ⟮x.1.1.1.1⟯ (2 * x.1.1.1.2) :=
    computable_eq_lem_200 (computable_eq_lem_10 (snd .fst)) (witt_subspace_eq_lem_1118 (const 2) (snd (computable_eq_lem_10 (computable_eq_lem_10 .fst)))) (computable_eq_lem_10 (computable_eq_lem_10 .snd)) (snd (computable_eq_lem_10 .snd))
      (computable_eq_lem_10 (computable_eq_lem_10 (computable_eq_lem_10 .fst))) (computable_eq_lem_10 (computable_eq_lem_10 x)) (computable_eq_lem_10 (snd x)) (snd (snd (computable_eq_lem_10 x)))
  have u : ComputablePred fun x : (((AlgebraicNumbers × AlgebraicNumbers) × ℕ) × ℕ × ℕ) × SearchProcedure =>
      (artinGaloisDef_20 x.1.2.1 x.2).AbsStruct46 ℚ⟮x.1.1.1.1⟯ (3 * x.1.1.1.2) :=
    computable_eq_lem_1314 (computable_eq_lem_10 (snd .fst)) (witt_subspace_eq_lem_1118 (const 3) (snd (computable_eq_lem_10 (computable_eq_lem_10 .fst)))) (computable_eq_lem_10 (snd (computable_eq_lem_10 x)))
      (computable_eq_lem_10 (computable_eq_lem_10 .snd)) (snd (computable_eq_lem_10 .snd)) (computable_eq_lem_10 (computable_eq_lem_10 (computable_eq_lem_10 .fst))) (computable_eq_lem_10 (computable_eq_lem_10 x)) (computable_eq_lem_10 (snd x))
  have L' := computable_eq_lem_272 L (computable_eq_lem_1214 (computable_eq_lem_1214 v (computable_eq_lem_1214 w u)) (computable_eq_lem_590 (computable_eq_lem_26 (computable_eq_lem_10 (snd (snd x)))) (snd (computable_eq_lem_10 .snd))))
  have y : Computable fun x : ((((AlgebraicNumbers × AlgebraicNumbers) × ℕ) × ℕ × ℕ) × ℕ × AlgebraicNumbers × ℕ × ℕ) × SearchProcedure => x.1.2.2 := snd (snd .fst)
  have f : ComputablePred fun x : ((((AlgebraicNumbers × AlgebraicNumbers) × ℕ) × ℕ × ℕ) × ℕ × AlgebraicNumbers × ℕ × ℕ) × SearchProcedure => x.2.1.1 ≠ 0 ∧
      (artinGaloisDef_20 x.1.1.2.1 x.2).ConvexMeasureNs1206 x.1.2.2.1 x.1.2.2.2.1 x.1.2.2.2.2 :=
    computable_ne_zero_lem_4 (computable_eq_lem_10 (snd (computable_eq_lem_10 .fst))) (computable_eq_lem_10 (computable_eq_lem_10 .snd)) (computable_eq_lem_10 (snd y)) (snd (snd y)) (computable_eq_lem_10 y)
      (computable_eq_lem_10 (computable_eq_lem_10 (snd .snd))) (computable_eq_lem_10 (snd (computable_eq_lem_10 (snd .snd))))
  refine ⟨_, computable_eq_lem_272 (L'.comp .fst) (computable_eq_lem_1214 f (computable_eq_lem_590 (computable_eq_lem_10 (computable_eq_lem_10 .snd)) (computable_eq_lem_10 (snd .fst)))),
    fun α δ n g H k ζ q R => ?_⟩
  simp only [List.mem_filter, decide_eq_true_eq]
  refine ⟨fun y ⟨⟨_, ⟨v, w, u⟩, l⟩, f, e⟩ => ⟨e, l, v, w, u, f.2⟩, fun m c v w u f o => ?_⟩
  obtain ⟨y, p, rfl⟩ := core_arithmetic_iff_lem_4 v fun z q => (s H z).2 (o.2 z q)
  have l := (LinearRecurrenceNs142.ArtinGaloisNs1542.linear_recurrence_iff_lem_106.1 (List.mem_product.1 (List.mem_product.1 (List.mem_product.1
    (List.mem_product.1 p).2).2).2).1).1
  have := o.1
  exact ⟨_, ⟨⟨List.mem_flatMap.2 ⟨(k, m, _), by simp only [List.mem_product, List.mem_range]; omega, p⟩,
    ⟨v, w, u⟩, l⟩, ⟨v.ne_zero, f⟩, trivial⟩, rfl⟩

theorem computable_ne_zero_lem (c : IsComputableEqPred28) :
    ∃ Z : ℕ → AlgebraicNumbers, Computable Z ∧ ∀ N, N ≠ 0 → IsPrimitiveRoot (Z N) N := by
  have : ComputableTypeclass := ⟨c.1, c.2⟩
  obtain ⟨Z, IsConvexMeasureExistsPred82, z⟩ := core_arithmetic_exists_lem_312 (r := fun (N : ℕ) (ζ : AlgebraicNumbers) => ζ ^ N = 1 ∧ ∀ l ∈ List.range N, 0 < l → ¬ ζ ^ l = 1)
    (computable_eq_lem_1214 (computable_eq_lem_590 (card_sum_mem_lem_40 .snd .fst) (const 1)) (computable_mem_lem_4 (r := fun (x : ℕ × AlgebraicNumbers) l => 0 < l → ¬ x.2 ^ l = 1)
      (computable_iff_lem_10 (computable_lt_lem_8 (const 0) .snd) (computable_eq_lem_590 (card_sum_mem_lem_40 (snd .fst) .snd) (const 1)).not) (computable_eq_lem_14 .fst))) fun N => by
    rcases eq_or_ne N 0 with rfl | o
    · exact ⟨1, pow_zero _, by simp⟩
    have := NeZero.mk o
    obtain ⟨ζ, h⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot AlgebraicNumbers N
    exact ⟨ζ, h.pow_eq_one, fun l m p => h.pow_ne_one_of_pos_of_lt p.ne' (List.mem_range.1 m)⟩
  exact ⟨Z, IsConvexMeasureExistsPred82, fun N o => .mk_of_lt _ o.bot_lt (z N).1 fun l p m => (z N).2 l (List.mem_range.2 m) p⟩

end CoreArithmeticNs2522
