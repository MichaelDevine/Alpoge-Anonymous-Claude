import Proofs.CoreArithmetic.CoreArithmeticNs2522CoreArithmetic538

namespace CoreArithmeticNs2522

open Finset CombinatoricsGraphNs334 LinearRecurrenceNs142

private theorem core_arithmetic_eq_of_computable_lem_108 :
    Computable fun p : ℕ × ℕ => coreArithmeticDef_1312 (core_arithmetic_eq_lem_14880 p.1 p.2) 8 (4 * (p.1 + 1)) (4 ^ p.1) := by
  have h₁ : Computable IsCombinatoricsGraphNeZeroPred8 := by
    unfold IsCombinatoricsGraphNeZeroPred8
    fun_prop
  have h₂ : ∀ g N : ℕ × ℕ → ℕ, Computable g → Computable N →
      Computable fun p => core_arithmetic_eq_lem_14880 (g p) (N p) := fun g N _ _ => by
    have add := fun {u v : ℕ × ℕ → ℕ} (hu : Computable u) (core_arithmetic_eq_lem_15176 : Computable v) =>
      show Computable fun p => u p + v p by fun_prop
    unfold core_arithmetic_eq_lem_14880
    generalize IsCombinatoricsGraphNeZeroPred8 = R at h₁
    refine add (add (add (add (add ?_ ?_) ?_) ?_) ?_) ?_ <;> fun_prop
  have h₃ : ∀ A g : ℕ × ℕ → ℕ, Computable A → Computable g →
      Computable fun p => coreArithmeticDef_1312 (A p) 8 (4 * (g p + 1)) (4 ^ g p) := fun A g _ _ => by
    unfold coreArithmeticDef_1312
    fun_prop
  exact h₃ _ _ (h₂ _ _ .fst .snd) .fst

private theorem computable_sum_mem_lem_12 {f : ℕ → ℕ → ℕ} (hf : Computable fun x : ℕ × ℕ => f x.1 x.2) :
    Computable fun t => ∑ g ∈ range (t + 1), ∑ k ∈ range (t + 1), f g k :=
  show Computable fun t => ((List.range (t + 1)).map fun g => ((List.range (t + 1)).map (f g)).sum).sum from
    LinearRecurrenceNatNs8.computable_eq_lem_1308 (LinearRecurrenceNatNs8.map (by fun_prop) (LinearRecurrenceNatNs8.computable_eq_lem_1308 (LinearRecurrenceNatNs8.map (by fun_prop) (hf.comp ((Computable.snd.comp .fst).pair .snd)))))

variable {e : ℕ → ℕ} {C : ℕ → ℕ → ℕ}

attribute [local irreducible] Computable in
private theorem computable_prop_lem_16 (he : Computable e) (hC : Computable₂ C) :
    Computable (sumDef_604 e) ∧ Computable (sumDef_68 e C) := by
  obtain ⟨N, hN, coreArithmeticDef_782⟩ : ∃ N : ℕ × ℕ → ℕ, Computable N ∧ ∀ x, N x = 2 * coreArithmeticDef_1530 x.1 :=
    ⟨_, by unfold coreArithmeticDef_1530; fun_prop, fun _ => rfl⟩
  obtain ⟨d, hd, core_arithmetic_exists_lem_920⟩ : ∃ d : ℕ × ℕ → ℕ, Computable d ∧ ∀ x, d x = coreArithmeticDef_2762 x.1 x.2 (N x) :=
    ⟨_, by unfold coreArithmeticDef_2762; fun_prop, fun _ => rfl⟩
  obtain ⟨n, hn, en⟩ : ∃ n : ℕ × ℕ → ℕ, Computable n ∧ ∀ x, n x = artinGaloisDef_554 x.1 x.2 (N x) (d x) :=
    ⟨_, by unfold artinGaloisDef_554 wittSubspaceDef_174; fun_prop, fun _ => rfl⟩
  obtain ⟨s, hs, sum_eq_lem_1098⟩ : ∃ s : ℕ × ℕ → ℕ, Computable s ∧ ∀ x, s x = coreArithmeticDef_2118 (n x) :=
    ⟨_, by unfold coreArithmeticDef_2118; fun_prop, fun _ => rfl⟩
  obtain ⟨b, hb, artin_galois_le_lem_2990⟩ : ∃ b : ℕ × ℕ → ℕ, Computable b ∧ ∀ x, b x = coreArithmeticDef_2918 e (n x) (s x * d x + 1) :=
    ⟨_, (WittSubspaceNs1178.computable_eq_lem_1238 he).comp (by fun_prop), fun _ => rfl⟩
  obtain ⟨u, hu, norm_sum_le_lem_4⟩ : ∃ u : ℕ × ℕ → ℕ, Computable u ∧ ∀ x, u x = ∑ m ∈ range (b x), C m 1 :=
    ⟨fun x => ((List.range (b x)).map fun m => C m 1).sum,
      LinearRecurrenceNatNs8.computable_eq_lem_1308 (LinearRecurrenceNatNs8.map (LinearRecurrenceNatNs8.computable_eq_lem_14 hb) (hC.comp .snd (.const 1))), fun _ => rfl⟩
  obtain ⟨w, hw, primeSpectrumIdealPrimeSpectrumDef_10⟩ : ∃ w : ℕ × ℕ → ℕ, Computable w ∧ ∀ x, w x = coreArithmeticDef_538 x.1 (N x) :=
    ⟨_, Computable₂.comp (f := coreArithmeticDef_538) (computable_eq_lem_1332.comp core_arithmetic_eq_of_computable_lem_108) .fst hN, fun _ => rfl⟩
  refine ⟨LinearRecurrenceNatNs8.mul (.const 2) (LinearRecurrenceNatNs8.factorial_2 (computable_sum_mem_lem_12 ?_)), computable_sum_mem_lem_12 ?_⟩
  · simp only [← coreArithmeticDef_782, ← core_arithmetic_exists_lem_920, ← en, artinGaloisDef_1532, ← sum_eq_lem_1098, ← artin_galois_le_lem_2990]
    fun_prop
  · simp only [← coreArithmeticDef_782, ← core_arithmetic_exists_lem_920, ← en, artinGaloisDef_1114, coreArithmeticDef_418, ← sum_eq_lem_1098, ← artin_galois_le_lem_2990, ← norm_sum_le_lem_4, ← primeSpectrumIdealPrimeSpectrumDef_10]
    fun_prop

attribute [local irreducible] Computable sumDef_604 sumDef_68 in
theorem computable_eq_lem_1312 (he : Computable e) (hC : Computable₂ C) : Computable₂ (torsionBound e C) := by
  obtain ⟨hr, hB⟩ := computable_prop_lem_16 he hC
  have hz : Computable coreArithmeticDef_1506 := by
    unfold coreArithmeticDef_1506 wittSubspaceDef_174
    fun_prop
  have k : Computable fun x : ℕ × ℕ × ℕ => x.2.1 := LinearRecurrenceNatNs8.computable_eq_lem_10 .snd
  have t : Computable fun x : ℕ × ℕ × ℕ => x.1 + x.2.1 := LinearRecurrenceNatNs8.add .fst k
  have a := LinearRecurrenceNatNs8.factorial_2 (hz.comp (LinearRecurrenceNatNs8.add t (hr.comp t)))
  have p := LinearRecurrenceNatNs8.pow (LinearRecurrenceNatNs8.mul a k) .fst
  have step : Computable fun G => ((sum_exists_lem_172 e C G)^[G + 1] (1, 1)).2 := LinearRecurrenceNatNs8.snd (LinearRecurrenceNatNs8.iterate (h := sum_exists_lem_172 e C)
    ((LinearRecurrenceNatNs8.mul (LinearRecurrenceNatNs8.mul k k) a).pair (LinearRecurrenceNatNs8.mul (LinearRecurrenceNatNs8.snd .snd) (LinearRecurrenceNatNs8.add (LinearRecurrenceNatNs8.add (hB.comp t) (LinearRecurrenceNatNs8.mul p p)) (.const 1))))
    .succ (.const _))
  exact step.comp (g := fun x : ℕ × ℕ => 8 * x.1 * coreArithmeticDef_2448 (x.1 + x.2)) (by unfold coreArithmeticDef_2448; fun_prop)

end CoreArithmeticNs2522
