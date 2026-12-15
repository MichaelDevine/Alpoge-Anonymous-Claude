import Proofs.ArtinGalois.CoreArithmeticNs2522ArtinGalois1374
import Proofs.ArtinGalois.CoreArithmeticNs2522SumEq276
import Proofs.AbelianHeights.CoreArithmeticNs2522AbelianHeightsNe

namespace CoreArithmeticNs2522

open SchemesCurvesGaloisNs4 Height Module NumberField

def artinGaloisDef_1436 (e : ℕ → ℕ) (C : ℕ → ℕ → ℕ) (g k N n : ℕ) : ℕ :=
  let d := polynomialRingsDef_1084 g k N n
  let c := artinGaloisDef_784 e C g k N (coreArithmeticDef_538 g N) d * (n + 1)
  (c + (1 + c) * polynomialRingsDef_270 g N d (1 + c * 2 + 4 ^ g * d) ^ 2 + 1) * d

variable {e : ℕ → ℕ} {C : ℕ → ℕ → ℕ} {g k N n c c' : ℕ} {p : ℤ → Prop}

theorem ArtinGaloisNs1912.mono (h : ArtinGaloisNs1912 g k N n c p) (hc : c ≤ c') : ArtinGaloisNs1912 g k N n c' p :=
  fun K _ A σ m X P z η a b d f q => by
    obtain ⟨L, f₁, f₂, i, y, r, deg, le⟩ := h K A σ m X P z η a b d f q
    have : 0 < c * η := by linarith [logHeight_nonneg y]
    exact ⟨L, f₁, f₂, i, y, r, deg.trans hc, le.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hc)
      (pos_of_mul_pos_right this c.cast_nonneg).le)⟩

theorem artin_galois_prop_of_log_height_galois_lem (level : IsAbelianHeightsNeZeroPred36 g N) (h : ∀ (K : AlgClosureLoc10) [NumberField K] (L : Type) [Field L]
    [NumberField L] [Algebra K L] [IsGalois K L] (o : ArtinGaloisNs2794 g N L) η, finrank ℚ L ≤ polynomialRingsDef_1084 g k N n →
      p (discr K) → o.AbelianHeightsNs536 η → (∀ e C c, WittSubspaceNs424.PolynomialRingsNs780 e C → LogHeightFinrankMatrixStruct g N c → logHeight (o.y 0) ≤
        artinGaloisDef_784 e C g k N c (polynomialRingsDef_1084 g k N n) * (η + 1 + Real.log |(discr K : ℝ)|)) →
      1 + logHeight (o.y 0) ≤ c * η) : ArtinGaloisNs1912 g k N n ((c + 1) * polynomialRingsDef_1084 g k N n) p := by
  intro K _ A σ m X P z η hK hp dense hz abelian_heights_le_lem_190
  have N₀ : N ≠ 0 := (lt_of_lt_of_le (by unfold coreArithmeticDef_1530; positivity) level.2.1).ne'
  have even : Even N := even_iff_two_dvd.2 (.trans (by decide) level.2.2)
  obtain ⟨L, f₁, f₂, _, _, Y, deg, h_step_hyp_61992, -, rfl⟩ := X.GaloisFinrankFinrankStruct N₀ (.trans (by decide) level.2.2) hK dense hz
  obtain ⟨o, D, e₁, e₂, -, convexMeasureDef_102, value, forms⟩ := Y.mvpoly_poly_finrank_exists_lem_4 N₀ even
  replace convexMeasureDef_102 := convexMeasureDef_102 η abelian_heights_le_lem_190
  have h_eq_hyp_66 : 0 ≤ η := nonneg_of_mul_nonneg_right convexMeasureDef_102.tensor_liouville_le_lem_6 (Nat.cast_pos.2 finrank_pos)
  refine ⟨L, f₁, f₂, o.i, o.y 0, by rw [← h_step_hyp_61992, ← e₁, ← o.abelian_heights_eq_zero_lem_126]; exact o.core_arithmetic_prop_of_matrix_lem_110 0,
    deg.trans (Nat.le_mul_of_pos_left _ c.succ_pos), (h K L o _ deg hp convexMeasureDef_102 fun e C c matrix_linear_dvd_of_ideal_prime_lem wittSubspaceDef_534 =>
      o.artin_galois_prop_of_mvpoly_poly_lem_154 matrix_linear_dvd_of_ideal_prime_lem wittSubspaceDef_534 N₀ even Y.ne_zero deg e₁ e₂ D value forms convexMeasureDef_102).trans ?_⟩
  rw [Nat.cast_mul, ← mul_assoc]
  gcongr
  · exact c.le_succ
  · exact (Nat.le_mul_of_pos_left _ finrank_pos).trans ((finrank_mul_finrank ℚ K L).trans_le deg)

theorem artin_galois_le_lem_654 (matrix_linear_dvd_of_ideal_prime_lem : WittSubspaceNs424.PolynomialRingsNs780 e C) (level : IsAbelianHeightsNeZeroPred36 g N) (k n : ℕ) :
    ArtinGaloisNs1912 g k N n (artinGaloisDef_1436 e C g k N n) (·.natAbs ≤ n) :=
  artin_galois_prop_of_log_height_galois_lem level fun K _ L _ _ _ _ o η deg hp convexMeasureDef_102 h => convexMeasureDef_102.log_height_le_of_finrank_lem_4 level.1
    (lt_of_lt_of_le (by unfold coreArithmeticDef_1530; positivity) level.2.1).ne'
    (even_iff_two_dvd.2 (.trans (by decide) level.2.2)) deg
    ((h e C _ matrix_linear_dvd_of_ideal_prime_lem (abelian_heights_ne_zero_lem_286 level.2.1 (.trans (by decide) level.2.2))).trans (by
      have : Real.log |(discr K : ℝ)| ≤ n := (Real.log_le_self (abs_nonneg _)).trans (by
        rw [← Int.cast_abs, ← Nat.cast_natAbs]
        exact Nat.cast_le.2 hp)
      rw [Nat.cast_mul, mul_assoc, Nat.cast_succ]
      gcongr
      nlinarith [mul_nonneg n.cast_nonneg convexMeasureDef_102.tensor_liouville_le_lem_6]))

open CombinatoricsGraphNs334 in
private theorem computable_eq_lem_242 : Computable₂ coreArithmeticDef_538 := by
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
  exact computable_eq_lem_1332.comp (h₃ _ _ (h₂ _ _ .fst .snd) .fst)

attribute [local irreducible] Computable in
theorem computable_eq_lem_680 (he : Computable e) (hC : Computable₂ C) {α : Type} [Primcodable α] {g k N t : α → ℕ}
    (hg : Computable g) (hk : Computable k) (hN : Computable N) (ht : Computable t) :
    Computable fun x => artinGaloisDef_1436 e C (g x) (k x) (N x) (t x) := by
  have name {f : α → ℕ} (h : Computable f) : ∃ u : α → ℕ, Computable u ∧ ∀ x, f x = u x := ⟨f, h, fun _ => rfl⟩
  obtain ⟨d, hd, core_arithmetic_exists_lem_920⟩ := name (f := fun x => polynomialRingsDef_1084 (g x) (k x) (N x) (t x))
    (by unfold polynomialRingsDef_1084; fun_prop)
  obtain ⟨n, hn, en⟩ := name (f := fun x => artinGaloisDef_554 (g x) (k x) (N x) (d x))
    (by unfold artinGaloisDef_554 wittSubspaceDef_174; fun_prop)
  obtain ⟨s, hs, sum_eq_lem_1098⟩ := name (f := fun x => coreArithmeticDef_2118 (n x)) (by unfold coreArithmeticDef_2118; fun_prop)
  obtain ⟨b, hb, artin_galois_le_lem_2990⟩ := name (f := fun x => coreArithmeticDef_2918 e (n x) (s x * d x + 1))
    ((WittSubspaceNs1178.computable_eq_lem_1238 he).comp (by fun_prop))
  obtain ⟨u, hu, norm_sum_le_lem_4⟩ := name (f := fun x => ∑ t ∈ Finset.range (d x + 1), ∑ m ∈ Finset.range (b x), C m t)
    (show Computable fun x => ((List.range (d x + 1)).map fun t => ((List.range (b x)).map (C · t)).sum).sum from
      LinearRecurrenceNs142.LinearRecurrenceNatNs8.computable_eq_lem_1308 (LinearRecurrenceNs142.LinearRecurrenceNatNs8.map (by fun_prop) (LinearRecurrenceNs142.LinearRecurrenceNatNs8.computable_eq_lem_1308 (LinearRecurrenceNs142.LinearRecurrenceNatNs8.map (LinearRecurrenceNs142.LinearRecurrenceNatNs8.computable_eq_lem_14 (hb.comp .fst))
        (hC.comp .snd (Computable.snd.comp .fst))))))
  obtain ⟨w, hw, primeSpectrumIdealPrimeSpectrumDef_10⟩ := name (computable_eq_lem_242.comp hg hN)
  obtain ⟨m, hm, em⟩ := name (f := fun x => IsMvpolyPolyNeZeroPred (g x) (2 * k x) ((b x + n x * n x) * (d x * N x ^ 2)))
    (by unfold IsMvpolyPolyNeZeroPred; fun_prop)
  obtain ⟨c, hc, mvpoly_poly_eq_lem_1066⟩ := name (f := fun x => artinGaloisDef_784 e C (g x) (k x) (N x) (w x) (d x) * (t x + 1)) (by
    simp only [artinGaloisDef_784, artinGaloisDef_1374, coreArithmeticDef_418, artinGaloisDef_1532, en, sum_eq_lem_1098, artin_galois_le_lem_2990, norm_sum_le_lem_4, em]
    fun_prop)
  obtain ⟨z, hz, complexAnalyticDef_58⟩ := name (LinearRecurrenceNs142.LinearRecurrenceNatNs8.computable_eq_lem_1308 (LinearRecurrenceNs142.LinearRecurrenceNatNs8.map (computable_eq_lem_1242.comp
    (g := fun x => 3 ^ (1 + c x * 2 + 4 ^ g x * d x + d x)) (by fun_prop)) (h := fun _ => List.length)
      (Computable.list_length.comp .snd)))
  simp only [artinGaloisDef_1436, polynomialRingsDef_270, IsMvpolyPolyNeZeroPred, core_arithmetic_exists_lem_920, primeSpectrumIdealPrimeSpectrumDef_10, mvpoly_poly_eq_lem_1066, complexAnalyticDef_58]
  fun_prop

theorem computable_eq_lem_98 : IsComputableExistsPred170 := by
  refine ⟨fun ⟨_, _, h⟩ g k N n level => ⟨_, artin_galois_le_lem_654 h level k n⟩, fun ⟨e, C, he, hC, h⟩ => ?_,
    fun h g k N d level => ?_⟩
  · have sum {α : Type} [Primcodable α] {f : α × ℕ → ℕ} {t : α → ℕ} (hf : Computable f) (ht : Computable t) :
        Computable fun x => ((List.range (t x + 1)).map fun i => f (x, i)).sum :=
      LinearRecurrenceNs142.LinearRecurrenceNatNs8.computable_eq_lem_1308 (LinearRecurrenceNs142.LinearRecurrenceNatNs8.map (by fun_prop) hf)
    refine ⟨_, sum (sum (sum (computable_eq_lem_680 he hC (g := (·.1.1.2)) (k := (·.1.2)) (t := (·.1.1.1))
      (by fun_prop) (by fun_prop) .snd (by fun_prop)) (Computable.fst.comp .fst)) .fst) .id,
      fun g k N n le level => (artin_galois_le_lem_654 h level k n).mono ?_⟩
    refine le_trans ?_ (sum_le_lem_488 _ (show g ≤ n by omega))
    refine le_trans ?_ (sum_le_lem_488 _ (show k ≤ n by omega))
    exact sum_le_lem_488 (artinGaloisDef_1436 e C g k · n) (show N ≤ n by omega)
  · obtain ⟨c, hc⟩ := (abelian_heights_eq_lem_806 g N _ level.1 level.2.1 (.trans (by decide) level.2.2)).1 h
    exact ⟨_, artin_galois_prop_of_log_height_galois_lem level fun _ _ L _ _ _ _ o η deg _ convexMeasureDef_102 _ => hc L o η deg trivial convexMeasureDef_102⟩

end CoreArithmeticNs2522
