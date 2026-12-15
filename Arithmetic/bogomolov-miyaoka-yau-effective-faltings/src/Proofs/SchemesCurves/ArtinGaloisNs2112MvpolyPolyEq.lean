import Proofs.ArtinGalois.ArtinGaloisNs2112PolynomialRingsMem
import Proofs.ArtinGalois.ArtinGaloisNs2112ArtinGaloisEqPart4

noncomputable section

namespace Arithmetic2.ArtinGaloisNs2112

open Arithmetic2.V.SchemeSetting

namespace SchemesCurvesNs952

open Classical in
theorem IsMvpolyPolyEqPred34 {M α : Type} [CommMonoid M] [Fintype α] {n c : ℕ} (J : α → Fin n)
    (ι : Fin c → Option (Fin n)) (hι : ∀ j j' i, ι j = some i → ι j' = some i → j = j')
    (ψ : Fin c → Fin n → M) :
    ∏ x, (if h : ∃ j, ι j = some (J x) then ψ h.choose (J x) else 1) =
      ∏ j, (ι j).elim 1 fun i => ψ j i ^ Fintype.card {x // J x = i} := by
  have step : ∀ x, (if h : ∃ j, ι j = some (J x) then ψ h.choose (J x) else 1) =
      ∏ j, if ι j = some (J x) then ψ j (J x) else 1 := by
    intro x
    split_ifs with h
    · rw [Finset.prod_eq_single h.choose]
      · rw [if_pos h.choose_spec]
      · intro j _ hj
        rw [if_neg]
        intro hj'
        exact hj (hι _ _ _ hj' h.choose_spec)
      · intro hn
        exact absurd (Finset.mem_univ _) hn
    · symm
      apply Finset.prod_eq_one
      intro j _
      rw [if_neg]
      exact fun hj => h ⟨j, hj⟩
  rw [Finset.prod_congr rfl fun x _ => step x, Finset.prod_comm]
  refine Finset.prod_congr rfl fun j _ => ?_
  cases ι j with
  | none => simp
  | some i =>
    simp only [Option.elim, Option.some.injEq]
    rw [Finset.prod_congr rfl fun x _ => (show (if i = J x then ψ j (J x) else 1) =
      if J x = i then ψ j i else 1 by
        by_cases h : J x = i
        · rw [if_pos h.symm, if_pos h, h]
        · rw [if_neg (Ne.symm h), if_neg h])]
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one, Fintype.card_subtype]

open Classical in
theorem card_prod_exists_lem_2 {M : Type} [CommMonoid M] {m p n c : ℕ} (J : Fin m → Fin p → Fin n)
    (ι : Fin c → Option (Fin n)) (hι : ∀ j j' i, ι j = some i → ι j' = some i → j = j')
    (ψ : Fin c → Fin n → M) :
    ∏ e, ∏ a, (if h : ∃ j, ι j = some (J e a) then ψ h.choose (J e a) else 1) =
      ∏ j, (ι j).elim 1 fun i => ψ j i ^ Fintype.card {x : Fin m × Fin p // J x.1 x.2 = i} := by
  rw [← IsMvpolyPolyEqPred34 (fun x : Fin m × Fin p => J x.1 x.2) ι hι ψ, Fintype.prod_prod_type]

theorem schemes_curves_le_lem_192 {k L w : ℕ} (hw : w ≤ L) : w * k ≤ (k - k * (L - w) / L) * L := by
  have h1 := Nat.div_mul_le_self (k * (L - w)) L
  have h2 : k * (L - w) + k * w = k * L := by rw [← mul_add, Nat.sub_add_cancel hw]
  rw [Nat.sub_mul, mul_comm w k]
  generalize k * (L - w) / L * L = D at h1 ⊢
  generalize k * (L - w) = A at h1 h2 ⊢
  generalize k * w = B at h2 ⊢
  generalize k * L = C at h2 ⊢
  omega

theorem core_arithmetic_le_lem_226 {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {n c : ℕ} (ι : Fin c → Option (Fin n))
    (w : Fin n → Γ) (k : Fin n → ℕ) (level : ℕ) (wt : Fin c → ℕ) (hw : ∀ j, wt j ≤ level)
    (hw0 : ∀ j i, ι j = some i → w i ≠ 0) (hw1 : ∀ i, w i ≤ 1) (a : Γ) (ha : a ≤ 1) :
    (a * (∏ j, (ι j).elim 1 fun i => w i ^ k i) /
        ∏ j, (ι j).elim 1 fun i => w i ^ (k i * (level - wt j) / level)) ^ level ≤
      ∏ j, (ι j).elim 1 fun i => (w i ^ wt j) ^ k i := by
  have hf : ∀ j i, k i * (level - wt j) / level ≤ k i := fun j i => by
    rcases Nat.eq_zero_or_pos level with h | h
    · simp [h]
    · exact Nat.div_le_of_le_mul
        (by rw [mul_comm level]; exact Nat.mul_le_mul_left _ (Nat.sub_le _ _))
  have hsplit : (∏ j, (ι j).elim 1 fun i => w i ^ k i) =
      (∏ j, (ι j).elim 1 fun i => w i ^ (k i - k i * (level - wt j) / level)) *
        ∏ j, (ι j).elim 1 fun i => w i ^ (k i * (level - wt j) / level) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    cases ι j with
    | none => simp
    | some i =>
      simp only [Option.elim]
      rw [← pow_add, Nat.sub_add_cancel (hf j i)]
  have coeff_ne_zero_of_val_lem : (∏ j, (ι j).elim 1 fun i => w i ^ (k i * (level - wt j) / level)) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro j _
    cases h : ι j with
    | none => exact one_ne_zero
    | some i => exact pow_ne_zero _ (hw0 j i h)
  rw [hsplit, ← mul_assoc, mul_div_cancel_right₀ _ coeff_ne_zero_of_val_lem, mul_pow, ← Finset.prod_pow]
  refine le_trans (mul_le_mul' (pow_le_one' ha _) (Finset.prod_le_prod' fun j _ => ?_))
    (one_mul _).le
  cases ι j with
  | none => simp
  | some i =>
    simp only [Option.elim]
    rw [← pow_mul, ← pow_mul]
    exact pow_le_pow_right_of_le_one' (hw1 i) (schemes_curves_le_lem_192 (hw j))

variable {L K : Type} [Field L] [Field K] [Algebra L K]

def valDef (O : ValuationSubring K) (y : K) : K := if O.valuation y = 1 then y else 1 + y

theorem val_eq_lem_246 {O : ValuationSubring K} {y : K} (hy : y ∈ O) :
    O.valuation (valDef O y) = 1 := by
  unfold valDef
  split_ifs with h
  · exact h
  · exact Valuation.map_one_add_of_lt _ (lt_of_le_of_ne ((O.valuation_le_one_iff y).mpr hy) h)

variable (L) in
theorem schemes_curves_eq_lem_2346 (O : ValuationSubring K) (y : K) :
    KaehlerDifferential.D L K (valDef O y) = KaehlerDifferential.D L K y := by
  unfold valDef
  split_ifs <;> simp

theorem schemes_curves_ne_zero_of_prime_lem {X : ArtinGaloisNs80 L K} (Δ : PolynomialRingsNs1372 X) {b : Fin (X.M + 1)}
    {q : PrimeSpectrum (X.artin_galois_eq_lem_7100 b)} {n : ℕ} {z : Fin n → K} {ι : Fin Δ.count → Option (Fin n)}
    (hA : PolynomialRingsNs1616 Δ b q z ι) {O : ValuationSubring K} (hO : X.localRing b q ⊆ O)
    {j : Fin Δ.count} {i : Fin n} (hj : ι j = some i) :
    Δ.MvpolyPolyStruct58 O j (z i) ∧ z i ≠ 0 := by
  have coreArithmeticDef_2274 := hA.ideal j
  rw [hj] at coreArithmeticDef_2274
  have hz : z i ∈ submodule_abs_le_of_matrix_lem (X.localRing b q) (mvpolyPolyDef_636 Δ b j) := by
    rw [coreArithmeticDef_2274]
    exact ⟨fun _ => 1, fun _ => (core_arithmetic_eq_lem_236 q).one_mem, by simp⟩
  have heq : ∀ l, ∃ r ∈ X.localRing b q, mvpolyPolyDef_636 Δ b j l = r * z i := by
    intro l
    have h := artin_galois_mem_of_prime_lem_42 q (mvpolyPolyDef_636 Δ b j) l
    rw [coreArithmeticDef_2274] at h
    obtain ⟨c, hc, h⟩ := h
    exact ⟨c 0, hc 0, by simpa using h⟩
  obtain ⟨l1, val_fld_1682⟩ := Δ.proper j
  obtain ⟨convexMeasureDef_642, -, h_ne_zero_hyp_608⟩ := Finset.exists_max_image Finset.univ
    (fun l => O.valuation (mvpolyPolyDef_636 Δ b j l)) ⟨l1, Finset.mem_univ _⟩
  have hxb : X.x b ^ Δ.deg j ≠ 0 := pow_ne_zero _ (X.x_ne b)
  have hle : O.valuation (z i) ≤ O.valuation (mvpolyPolyDef_636 Δ b j convexMeasureDef_642) := by
    obtain ⟨c, hc, h⟩ := hz
    rw [h]
    apply Valuation.map_sum_le
    intro l _
    rw [Valuation.map_mul]
    calc _ ≤ 1 * O.valuation (mvpolyPolyDef_636 Δ b j l) :=
          mul_le_mul_left ((O.valuation_le_one_iff _).mpr (hO (hc l))) _
      _ ≤ _ := by rw [one_mul]; exact h_ne_zero_hyp_608 l (Finset.mem_univ _)
  have IsSumExistsPred28 : O.valuation (mvpolyPolyDef_636 Δ b j convexMeasureDef_642) ≤ O.valuation (z i) := by
    obtain ⟨r, hr, h⟩ := heq convexMeasureDef_642
    rw [h, Valuation.map_mul]
    calc _ ≤ 1 * O.valuation (z i) := mul_le_mul_left ((O.valuation_le_one_iff _).mpr (hO hr)) _
      _ = _ := one_mul _
  have e1 : ∀ l, MvPolynomial.aeval X.x (Δ.eqn j l) = mvpolyPolyDef_636 Δ b j l * X.x b ^ Δ.deg j :=
    fun l => by
    unfold mvpolyPolyDef_636
    rw [div_mul_cancel₀ _ hxb]
  refine ⟨⟨b, convexMeasureDef_642, fun i' => hO (ideal_prime_mem_lem_18 q (polynomial_rings_mem_lem_478 X b i')),
    le_antisymm hle IsSumExistsPred28, fun l' => ?_⟩, ?_⟩
  · rw [e1, e1, Valuation.map_mul, Valuation.map_mul]
    exact mul_le_mul_left (h_ne_zero_hyp_608 l' (Finset.mem_univ _)) _
  · intro h0
    obtain ⟨r, -, h⟩ := heq l1
    apply val_fld_1682
    have h' : mvpolyPolyDef_636 Δ b j l1 = 0 := by rw [h, h0, mul_zero]
    unfold mvpolyPolyDef_636 at h'
    exact (div_eq_zero_iff.mp h').resolve_right hxb

open Classical in
theorem term {X : ArtinGaloisNs80 L K} (Δ : PolynomialRingsNs1372 X) {b : Fin (X.M + 1)} {q : PrimeSpectrum (X.artin_galois_eq_lem_7100 b)}
    {n p m : ℕ} {z : Fin n → K} {ι : Fin Δ.count → Option (Fin n)}
    (hw : ∀ j, Δ.weight j ≤ Δ.level) (hA : PolynomialRingsNs1616 Δ b q z ι) {O : ValuationSubring K}
    (hO : X.localRing b q ⊆ O) (J : Fin m → Fin p → Fin n) {c : K} (hc : c ∈ O) :
    ∃ (c' : K) (z' : Fin m → Fin p → K) (convexMeasureDef_462 : Fin m → Fin p → Option (Fin Δ.count)),
      (∀ e i, (convexMeasureDef_462 e i).elim (O.valuation (z' e i) = 1) fun j => Δ.MvpolyPolyStruct58 O j (z' e i) ∨
        (Δ.weight j = 0 ∧ ∃ x, Δ.MvpolyPolyStruct58 O j x ∧ O.valuation x < 1)) ∧
      O.valuation c' ^ Δ.level ≤ ∏ e, ∏ i, O.valuation (z' e i) ^ (convexMeasureDef_462 e i).elim 0 Δ.weight ∧
      (c' / ∏ e, ∏ i, z' e i) •
          (PiTensorProduct.tprod K fun e => wedgeD L p (z' e) : PluriForm L K p m) =
        (c / ∏ j, (ι j).elim 1 fun i => z i ^ (Fintype.card {a : Fin m × Fin p // J a.1 a.2 = i} *
          (Δ.level - Δ.weight j) / Δ.level)) •
          (PiTensorProduct.tprod K fun e => wedgeD L p (z ∘ J e) : PluriForm L K p m) := by
  have h_mem_hyp_2126 : ∀ i, z i ∈ O := fun i =>
    hO (prime_mem_lem_10 q (hA.parameters ▸ artin_galois_mem_of_prime_lem_42 q z i))
  obtain ⟨Z, IsConvexMeasureExistsPred82⟩ : ∃ Z : Fin m → Fin p → K, Z = fun e a =>
      if ∃ j, ι j = some (J e a) then z (J e a) else valDef O (z (J e a)) := ⟨_, rfl⟩
  obtain ⟨convexMeasureDef_462, val_fld_5684⟩ : ∃ convexMeasureDef_462 : Fin m → Fin p → Option (Fin Δ.count), convexMeasureDef_462 = fun e a =>
      if h : ∃ j, ι j = some (J e a) then some h.choose else none := ⟨_, rfl⟩
  have h_mem_hyp_1520 : ∀ e a, O.valuation (Z e a) =
      if h : ∃ j, ι j = some (J e a) then O.valuation (z (J e a)) else 1 := by
    intro e a
    rw [IsConvexMeasureExistsPred82]
    dsimp only
    split_ifs with h
    · rfl
    · exact val_eq_lem_246 (h_mem_hyp_2126 _)
  have h_diff_hyp : ∀ e a, Z e a ≠ 0 := by
    intro e a
    by_cases h : ∃ j, ι j = some (J e a)
    · rw [IsConvexMeasureExistsPred82]
      dsimp only
      rw [if_pos h]
      exact (schemes_curves_ne_zero_of_prime_lem Δ hA hO h.choose_spec).2
    · intro h0
      have h1 := h_mem_hyp_1520 e a
      rw [dif_neg h, h0, map_zero] at h1
      exact zero_ne_one h1
  have hP : ∏ e, ∏ a, Z e a ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun e _ => Finset.prod_ne_zero_iff.mpr fun a _ => h_diff_hyp e a
  refine ⟨c * (∏ e, ∏ a, Z e a) / ∏ j, (ι j).elim 1 fun i =>
      z i ^ (Fintype.card {a : Fin m × Fin p // J a.1 a.2 = i} * (Δ.level - Δ.weight j) / Δ.level),
    Z, convexMeasureDef_462, ?_, ?_, ?_⟩
  · intro e a
    rw [val_fld_5684]
    dsimp only
    by_cases h : ∃ j, ι j = some (J e a)
    · rw [dif_pos h]
      have hz : Z e a = z (J e a) := by rw [IsConvexMeasureExistsPred82]; dsimp only; rw [if_pos h]
      rw [hz]
      exact Or.inl (schemes_curves_ne_zero_of_prime_lem Δ hA hO h.choose_spec).1
    · rw [dif_neg h]
      have h1 := h_mem_hyp_1520 e a
      rw [dif_neg h] at h1
      exact h1
  · have mvpolyPolyMatrixDef_154 : O.valuation (∏ e, ∏ a, Z e a) = ∏ j, (ι j).elim 1 fun i =>
        O.valuation (z i) ^ Fintype.card {x : Fin m × Fin p // J x.1 x.2 = i} := by
      rw [map_prod]
      simp only [map_prod]
      exact (Finset.prod_congr rfl fun e _ => Finset.prod_congr rfl fun a _ => h_mem_hyp_1520 e a).trans
        (card_prod_exists_lem_2 J ι hA.distinct (fun _ i => O.valuation (z i)))
    have h_mem_hyp_3984 : ∏ e, ∏ a, O.valuation (Z e a) ^ (convexMeasureDef_462 e a).elim 0 Δ.weight = ∏ j, (ι j).elim 1
        fun i => (O.valuation (z i) ^ Δ.weight j) ^
          Fintype.card {x : Fin m × Fin p // J x.1 x.2 = i} := by
      refine (Finset.prod_congr rfl fun e _ => Finset.prod_congr rfl fun a _ => ?_).trans
        (card_prod_exists_lem_2 J ι hA.distinct (fun j i => O.valuation (z i) ^ Δ.weight j))
      rw [h_mem_hyp_1520, val_fld_5684]
      dsimp only
      split_ifs with h
      · rfl
      · simp
    have h_ideal_eq_hyp_44 : ∀ F : Fin Δ.count → Fin n → ℕ, O.valuation (∏ j, (ι j).elim 1 fun i => z i ^ F j i) =
        ∏ j, (ι j).elim 1 fun i => O.valuation (z i) ^ F j i := by
      intro F
      rw [map_prod]
      refine Finset.prod_congr rfl fun j _ => ?_
      cases ι j <;> simp
    rw [map_div₀, map_mul, mvpolyPolyMatrixDef_154, h_ideal_eq_hyp_44, h_mem_hyp_3984]
    exact core_arithmetic_le_lem_226 ι (fun i => O.valuation (z i)) _ Δ.level Δ.weight hw
      (fun j i h => (Valuation.ne_zero_iff _).mpr (schemes_curves_ne_zero_of_prime_lem Δ hA hO h).2)
      (fun i => (O.valuation_le_one_iff _).mpr (h_mem_hyp_2126 i)) _ ((O.valuation_le_one_iff _).mpr hc)
  · have hT : (fun e => wedgeD L p (Z e)) = fun e => wedgeD L p (z ∘ J e) := by
      funext e
      unfold wedgeD
      congr 1
      funext a
      rw [IsConvexMeasureExistsPred82]
      dsimp only [Function.comp]
      split_ifs
      · rfl
      · exact schemes_curves_eq_lem_2346 L O _
    rw [hT, mul_div_right_comm, mul_div_cancel_right₀ _ hP]

end SchemesCurvesNs952

theorem SchemesCurvesNs952 : PrimeStruct16 := by
  intro L K _ _ _ X Δ n p m b q z ι ω O hw hA hT hO
  unfold IsArtinGaloisPropPred32 at hT
  obtain ⟨c, hc, rfl⟩ := hT
  choose c' z' convexMeasureDef_462 h1 h2 h3 using fun J =>
    Arithmetic2.ArtinGaloisNs2112.SchemesCurvesNs952.term Δ hw hA hO J (hO (hc J))
  let σ := (Fintype.equivFin (Fin m → Fin p → Fin n)).symm
  unfold PolynomialRingsNs1372.LinearRecurrenceNs
  refine ⟨_, fun a => c' (σ a), fun a => z' (σ a), fun a => convexMeasureDef_462 (σ a), fun a => h1 (σ a),
    fun a => h2 (σ a), ?_⟩
  exact (Finset.sum_congr rfl fun J _ => (h3 J).symm).trans (Equiv.sum_comp σ (fun J =>
    (c' J / ∏ e, ∏ i, z' J e i) •
      (PiTensorProduct.tprod K fun e => wedgeD L p (z' J e) : PluriForm L K p m))).symm

end Arithmetic2.ArtinGaloisNs2112
