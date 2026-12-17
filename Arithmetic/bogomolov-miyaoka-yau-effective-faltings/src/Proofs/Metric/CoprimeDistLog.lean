import Proofs.Finset.LogEnnrealNnreal

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_5167.E.AuxNs124
open aux_sym_4249 aux_sym_4249.aux_sym_279 aux_sym_10020
open aux_sym_4249.AuxNs4096 (aux_sym_7815)

def AuxNs335 : Prop := ∀ (A : aux_sym_279) (d : AuxNs273 A) (k : ℕ) (E : AuxNs3693 A k), E.aux_sym_10349 (0, 1) → ∀ s : Finset Nat.Primes,
  ∑ ℓ ∈ s, AuxNs4651.aux_decl_515 E ℓ * Real.log ℓ ≤ aux_sym_953 d E

def aux_sym_2246 : Prop := ∀ (A : aux_sym_279) (k : ℕ) (E : AuxNs3693 A k) (s : ℤ) (j : ℕ), 2 ≤ k → E.aux_sym_10349 ((s : ℚ), 1) →
  E.aux_decl_973 (j + 1) ≤ aux_sym_4418 (aux_sym_10033.matrixDef_277 !![1, -s; 0, 1] (j + 1))
    (aux_sym_10033.aux_sym_3244 fun i : Fin (j + 1) => (E.aux_sym_347 ((s : ℚ), 1)).step ((E.aux_sym_5734 : ℝ) - j - (i : ℕ) * k))

def aux_sym_6164 : Prop := ∀ (A : aux_sym_279) (k : ℕ) (E : AuxNs3693 A k) (ℓ : Nat.Primes) (s : ℤ) (j : ℕ), 2 ≤ k → s ≠ 0 → E.aux_sym_10349 ((s : ℚ), 1) →
  (A.aux_sym_2528 ℓ (E.aux_decl_973 (j + 1))).map (AuxNs4651.ev 0 (j + 1)) ≤
    (A.pl ℓ).T.aux_sym_9569 (((E.aux_sym_5734 : ℝ) - j) / k * padicValInt ℓ s)
      ((A.pl ℓ).fld_2693 ((padicValInt ℓ s : ℝ≥0) • (k : ℝ≥0)⁻¹ • E.aux_sym_347 ((s : ℚ), 1))).pt.1

def aux_sym_7561 : Prop := ∀ (A : aux_sym_279) (ℓ : Nat.Primes) (y : A.M.F) (R : ℕ) (ξ : ℝ≥0), aux_sym_10033.AuxNs2652 y R →
  (A.pl ℓ).T.aux_sym_388 ((A.pl ℓ).fld_2693 (ξ • y)).pt.1 (ξ * R) ∧
  (∀ a : ℤ, (A.pl ℓ).T.aux_sym_9569 (-((ξ : ℝ) * a)) (A.aux_sym_2528 ℓ (y.step a)) ≤ ((A.pl ℓ).fld_2693 (ξ • y)).pt.1) ∧
  ∀ G : (A.pl ℓ).T.Sub Unit, (A.pl ℓ).T.aux_sym_9569 (ξ * R) (A.pl ℓ).T.o ≤ G →
    (A.pl ℓ).T.rel ((A.pl ℓ).fld_2693 (ξ • y)).pt.1 G ≤
      ∑ a ∈ Finset.Ioc (-(R : ℤ)) R, (A.pl ℓ).T.rel ((A.pl ℓ).T.aux_sym_9569 (-((ξ : ℝ) * a)) (A.aux_sym_2528 ℓ (y.step a))) G

def aux_sym_8862 : Prop := ∀ (A : aux_sym_279) (_ : AuxNs273 A) (k : ℕ) (E : AuxNs3693 A k) (ℓ : Nat.Primes) (s : ℤ), 2 ≤ k → s ≠ 0 →
  E.aux_sym_10349 (0, 1) → E.aux_sym_10349 ((s : ℚ), 1) →
  dist ((A.pl ℓ).aux_sym_344 ((padicValInt ℓ s : ℝ≥0) • (k : ℝ≥0)⁻¹ • E.aux_sym_347 (0, 1)))
    ((A.pl ℓ).aux_sym_344 ((padicValInt ℓ s : ℝ≥0) • (k : ℝ≥0)⁻¹ • E.aux_sym_347 ((s : ℚ), 1))) ^ 2 ≤
    8 * ((padicValInt ℓ s : ℝ) * E.aux_sym_5734 / k) * AuxNs4651.aux_decl_515 E ℓ

def aux_sym_11020 : Prop := ∀ (A : aux_sym_279) (k : ℕ) (E : AuxNs3693 A k) (ℓ : Nat.Primes) (s u : ℤ) (j G : ℕ), 2 ≤ k → s ≠ 0 → u ∣ s →
  E.aux_sym_10349 (0, 1) → E.aux_sym_10349 ((s : ℚ), 1) →
  (A.pl ℓ).T.rel (A.aux_sym_2528 ℓ ((E.aux_sym_347 (0, 1)).step ((E.aux_sym_5734 : ℝ) - j)))
    ((A.pl ℓ).T.aux_sym_3054 ((G : ℝ) * padicValInt ℓ u) (A.aux_sym_2528 ℓ ((E.aux_sym_347 ((s : ℚ), 1)).step ((E.aux_sym_5734 : ℝ) - j - G * k)))) ≤
    A.matrixEnnrealNnrealDef_2 ℓ (AuxNs4651.ev 0 (j + 1)) (E.aux_decl_973 (j + 1))

def aux_sym_10324 : Prop := ∀ (A : aux_sym_279) (d : AuxNs273 A) (k : ℕ) (E : AuxNs3693 A k) (s : ℤ) (u G L : ℕ) (a₀ : ℤ), 2 ≤ k → s ≠ 0 →
  (u : ℤ) ∣ s → E.aux_sym_10349 (0, 1) → E.aux_sym_10349 ((s : ℚ), 1) → 0 < L → ∃ a : ℤ, a₀ < a ∧ a ≤ a₀ + L ∧
    L * AuxNs1675.logSumDef_29 A u G ((E.aux_sym_347 (0, 1)).step a) ((E.aux_sym_347 ((s : ℚ), 1)).step ((a : ℝ) - G * k)) ≤ aux_sym_953 d E

def AuxNs475 : Prop := ∀ (A : aux_sym_279) (d : AuxNs273 A) (q : Nat.Primes) (g : aux_sym_4202 aux_sym_247) (n : A.X q),
  (∀ T, A.aux_sym_7820 q (aux_decl_657 A g T) (g • n) = A.aux_sym_7820 q T n) ∧ (∀ T, A.AuxNs457 T → AuxNs3026 d q (g • n) (aux_decl_657 A g T) = AuxNs3026 d q n T) ∧
  (∀ y, A.AuxNs1526 y → logDef_120 d q (g • n) (A.toAuxStruct53.aux_sym_192 g y) = logDef_120 d q n y) ∧
  ∀ y z, A.aux_sym_139 q (A.toAuxStruct53.aux_sym_192 g y) (A.toAuxStruct53.aux_sym_192 g z) = A.aux_sym_139 q y z

def aux_sym_1183 : Prop := ∀ (A : aux_sym_279) (d : AuxNs273 A) (q : Nat.Primes) (n n' : A.X q), (A.pl q).aux_sym_10069 n = 0 → (A.pl q).aux_sym_10069 n' = 0 →
  (∀ T, |AuxNs3026 d q n T - AuxNs3026 d q n' T| ≤ Real.log q * dist n n') ∧
  (∀ y, |logDef_120 d q n y - logDef_120 d q n' y| ≤ Real.log q * (aux_sym_2804 y.aux_sym_2728 * dist n n')) ∧
  (∀ S T : A.M.Sub Unit, |A.aux_sym_7820 q S n - A.aux_sym_7820 q T n| ≤ √(AuxStruct315.aux_decl_247 S T) * dist n AuxNs423.o) ∧
  (∀ y, A.AuxNs1526 y → -logDef_120 d q n y ≤ Real.log q * dist n AuxNs423.o * aux_sym_2804 y.aux_sym_2728) ∧
  ∀ y w : A.M.F, logDef_120 d q ((A.pl q).aux_sym_344 w) y ≤ d.D y - Real.log q * aux_sym_6129 y.aux_sym_2728 w.aux_sym_2728

def aux_sym_6445 : Prop := ∀ (A : aux_sym_279) (d : AuxNs273 A) (q : Nat.Primes) (n : A.X q), (A.pl q).aux_sym_10069 n = 0 →
  (∀ (T : A.M.Sub Unit) (c : ℝ≥0), logDef_120 d q n (c • aux_sym_6440.aux_sym_294 T) = -(c * AuxNs3026 d q n T)) ∧
  ∀ (C : ℝ) (y z : A.M.F) (R : ℕ), d.logDef_47 C → 1 ≤ R → A.AuxNs1526 y → A.AuxNs1526 z → aux_sym_10033.AuxNs2652 y R → aux_sym_10033.AuxNs2652 z R →
    logDef_120 d q n (y ⊞₂ z) ≤ logDef_120 d q n y + logDef_120 d q n z + C * R * Real.log (2 * R)

def aux_sym_3388 : Prop := ∀ (A : aux_sym_279) (d : AuxNs273 A) (q : Nat.Primes) (n : A.X q) (S T : A.M.Sub Unit), A.AuxNs457 S → A.AuxNs457 T →
  0 ≤ logDef_89 A q S T ∧ AuxNs3026 d q n S + AuxNs3026 d q n T + logDef_89 A q S T ≤ AuxNs3026 d q n (S ⊔ T) + AuxNs3026 d q n (S ⊓ T) + 4

def AuxNs81 : Prop := ∀ (A : aux_sym_279) (d : AuxNs273 A) (q : Nat.Primes) (n : A.X q) (y : A.M.F) (R L : ℕ) (a : ℤ),
  (A.pl q).aux_sym_10069 n = 0 → A.AuxNs1526 y → aux_sym_10033.AuxNs2652 y R → 0 < L →
  A.AuxNs1526 (AuxNs1028.AuxNs6111.aux_sym_5108 (a : ℝ) (L : ℝ≥0) y) ∧ aux_sym_10033.AuxNs2652 (AuxNs1028.AuxNs6111.aux_sym_5108 (a : ℝ) (L : ℝ≥0) y) (R + L) ∧
  d.D (AuxNs1028.AuxNs6111.aux_sym_5108 (a : ℝ) (L : ℝ≥0) y) ≤ d.D y ∧ aux_sym_2804 (AuxNs1028.AuxNs6111.aux_sym_5108 (a : ℝ) (L : ℝ≥0) y).aux_sym_2728 ≤ aux_sym_2804 y.aux_sym_2728 ∧
  (∀ P, A.auxDef_6224 P (AuxNs1028.AuxNs6111.aux_sym_5108 (a : ℝ) (L : ℝ≥0) y) = AuxNs1028.AuxNs6111.aux_sym_5108 (a : ℝ) (L : ℝ≥0) (A.auxDef_6224 P y)) ∧
  ∃ c : ℤ, a < c ∧ c ≤ a + L ∧
    logDef_120 d q n (AuxNs1028.AuxNs6111.aux_sym_5108 (a : ℝ) (L : ℝ≥0) y) - logDef_120 d q n y ≤ L * AuxNs3026 d q n (y.step c)

def aux_sym_9099 : Prop := ∀ (A : aux_sym_279) (_ : AuxNs273 A) (q : Nat.Primes) (U U' : A.M.Sub Unit), A.AuxNs457 U → A.AuxNs457 U' →
  (∀ (m : ℕ) (φ φ' : ℝ), 0 ≤ φ → φ ≤ φ' → AuxNs1675.logSumDef_29 A m φ U U' ≤ AuxNs1675.logSumDef_29 A m φ' U U') ∧
  (∀ (m : ℕ) (φ : ℝ) (V : A.M.Sub Unit), 0 ≤ φ → ¬ (q : ℕ) ∣ m →
    AuxNs1675.logSumDef_29 A m φ (U ⊔ U') V ≤ AuxNs1675.logSumDef_29 A m φ U V + AuxNs1675.logSumDef_29 A m φ U' V + logDef_89 A q U U' ∧
    AuxNs1675.logSumDef_29 A m φ V (U ⊓ U') ≤ AuxNs1675.logSumDef_29 A m φ V U + AuxNs1675.logSumDef_29 A m φ V U' + logDef_89 A q U U') ∧
  ∀ (ι : Type) [Fintype ι] (m : ι → ℕ) (φ : ι → ℝ), (∀ f, 0 ≤ φ f) → (∀ f, ¬ (q : ℕ) ∣ m f) →
    Pairwise (fun f f' => Nat.Coprime (m f) (m f')) →
    ∑ f, (Real.log (m f) * φ f * AuxStruct315.rel U U' - AuxNs1675.logSumDef_29 A (m f) (φ f) U U') ≤ logDef_89 A q U U'

def aux_sym_5021 : Prop := ∀ (L : Type) [Lattice L] (α : Type) (v : α → L) (ok : α → Prop) (f : L → ℝ) (j : L → L → ℝ) (e : ℝ) (N : ℕ),
  0 ≤ e → (∀ a, ok a → -e ≤ f (v a)) → (∀ x : aux_sym_7815 α, x.AuxNs366 ok → AuxNs1675.aux_sym_6548 x ≤ N → f (x.eval v) ≤ e) →
  (∀ x x' : aux_sym_7815 α, x.AuxNs366 ok → x'.AuxNs366 ok → 0 ≤ j (x.eval v) (x'.eval v) ∧
    f (x.eval v) + f (x'.eval v) + j (x.eval v) (x'.eval v) ≤ f (x.eval v ⊔ x'.eval v) + f (x.eval v ⊓ x'.eval v) + e) →
  (∀ x : aux_sym_7815 α, x.AuxNs366 ok → AuxNs1675.aux_sym_6548 x ≤ N → -f (x.eval v) ≤ (3 * AuxNs1675.aux_sym_6548 x - 2) * e) ∧
  ∀ x x' : aux_sym_7815 α, x.AuxNs366 ok → x'.AuxNs366 ok → AuxNs1675.aux_sym_6548 x + AuxNs1675.aux_sym_6548 x' ≤ N →
    j (x.eval v) (x'.eval v) ≤ 3 * (AuxNs1675.aux_sym_6548 x + AuxNs1675.aux_sym_6548 x') * e

end aux_sym_5167.E.AuxNs124
