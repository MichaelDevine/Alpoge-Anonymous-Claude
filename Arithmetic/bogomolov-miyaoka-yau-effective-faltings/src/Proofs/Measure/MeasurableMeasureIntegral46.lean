import Proofs.Measure.MeasurableMeasureIntegral49
import Proofs.General.AuxLemmas796

noncomputable section
open NumberField Module Polynomial MeasureTheory Height IntermediateField Filter
open scoped LaurentSeries ENNReal Real
namespace aux_sym_5167.aux_sym_7962.AuxNs1254
open aux_sym_5167.aux_sym_7962.Field aux_sym_5167.aux_sym_7962.AuxNs3968

section
variable {k K K' κ L M : Type} [Field k] [Field K] [Field K'] [Field κ] [Field L] [Algebra k K] [Algebra K K']
  [Algebra κ L] [AddCommGroup M] [Module K M]

def finrankAlgHomDef_2 (n : ℕ) (f : K) (w : K') : Prop := w ^ n = algebraMap K K' f ∧ K⟮w⟯ = ⊤ ∧ finrank K K' = n

def AuxNs5030 (n : ℕ) (f : K) : Prop := ∀ (d : ℕ) (h : K), 0 < d → d < n → h ^ (2 * n) ≠ f ^ (2 * d)

variable (κ) in
def AuxNs3656 (w : AbsoluteValue k ℝ) {V : ValuationSubring K} (ρ : V →+* L) (φ : V) : Prop :=
  (∀ a, algebraMap k K a ∈ V ↔ w a ≤ 1) ∧ Function.Surjective ρ ∧
    ρ '' {f | f.1 ∈ (algebraMap k K).range} = (algebraMap κ L).range ∧ ρ φ ∉ (algebraMap κ L).range ∧
      finrank κ⟮ρ φ⟯ L = finrank k⟮φ.1⟯ K

def laurentAlgHomDef_12 (i j : K →ₐ[k] k⸨X⸩) (h : K) : Prop := ∀ P : ValuationSubring K, (∀ a, algebraMap k K a ∈ P) →
  (∃ y ∈ P, (i y).order < 0) → (∃ y ∈ P, (j y).order < 0) → h ∈ P

def laurentAlgHomDef_6 (i j : K →ₐ[k] k⸨X⸩) (e : ℕ) (f : K) : Prop := (∃ t, (i t).order = 1) ∧ (∃ t, (j t).order = 1) ∧
  0 < e ∧ (i f).order = e ∧ (j f).order = -e ∧ laurentAlgHomDef_12 i j f ∧ laurentAlgHomDef_12 i j f⁻¹

def AuxNs4866 (O : ValuationSubring K) (D : K → M) (s : Set K) (η : M) : Prop :=
  η ∈ AddSubgroup.closure {m | ∃ a ∈ O, ∃ u ∈ O, u ∈ Subfield.closure s ∧ m = a • D u}

def AuxNs334 (t x y : K) : K := ((5 * t ^ 2 - 6 * t + 5) * x ^ 4 - (18 * t ^ 2 - 12 * t + 2) * x ^ 3 +
  (27 * t ^ 2 - 18 * t + 3) * x ^ 2 - (20 * t ^ 2 - 12 * t) * x + 6 * t ^ 2 - ((2 * t - 2) * x - 2 * t) * y) /
    ((t - 3) ^ 2 * x ^ 4)

def aux_decl_107 (n : ℕ) : ℤ[X] := (X - 3) ^ n + 1
end

def auxDef_2350 (P : ∀ (k K K' : Type) [Field k] [Field K] [Field K'] [Algebra k K] [Algebra K K'] [Algebra k K'], Prop) :
    Prop := ∀ (k K K' : Type) [Field k] [Field K] [Field K'] [Algebra k K] [Algebra K K'] [Algebra k K']
  [IsScalarTower k K K'], P k K K'

def AuxNs2013 : Prop := ∀ (k K : Type) [Field k] [PerfectField k] [Field K] [Algebra k K] (φ : K)
  (j : K →ₐ[k] k⸨X⸩), FiniteDimensional k⟮φ⟯ K → (∃ t, (j t).order = 1) → ∃ g, auxDef_11259 k K g

def auxDef_6867 : Prop := ∀ (K : Type) [Field K] (n : ℕ) (f : K), 0 < n → AuxNs5030 n f →
  ∃ (K' : Type) (_ : Field K') (_ : Algebra K K') (w : K'), finrankAlgHomDef_2 n f w

def laurentAlgHomCoeffDef : Prop := auxDef_2350 fun k K K' _ _ _ _ _ _ => ∀ (n : ℕ) (f : K) (w : K') (j : K →ₐ[k] k⸨X⸩) (c : k),
  (n : k) ≠ 0 → finrankAlgHomDef_2 n f w → c ≠ 0 → (j f).order = 0 → (j f).coeff 0 = c ^ n → ∃ j' : K' →ₐ[k] k⸨X⸩,
    (∀ y, j' (algebraMap K K' y) = j y) ∧ (j' w).order = 0 ∧ (j' w).coeff 0 = c

def AuxNs5072 : Prop := auxDef_2350 fun k K K' _ _ _ _ _ _ => ∀ (n : ℕ) (f φ : K) (w : K') (a : Fin n → K), (n : k) ≠ 0 →
  finrankAlgHomDef_2 n f w → (IsIntegral (Algebra.adjoin k {algebraMap K K' φ}) (∑ i, a i • w ^ i.1) ↔
    ∀ i, IsIntegral (Algebra.adjoin k {φ}) (a i ^ n * f ^ i.1))

def finrankSubmoduleEventuallyDef : Prop := auxDef_10119 fun {k K} _ _ _ g j => ∀ i e f, laurentAlgHomDef_6 i j e f → ∀ α : ℤ, ∀ᶠ β : ℤ in atTop,
  ∀ W : Submodule k K, (∀ h, h ∈ W ↔ h = 0 ∨ laurentAlgHomDef_12 i j h ∧ -α ≤ (i h).order ∧ -β ≤ (j h).order) →
    FiniteDimensional k W ∧ (finrank k W : ℤ) + g = α + β + 1

def AuxNs6742 : Prop := auxDef_2350 fun k K K' _ _ _ _ _ _ => ∀ (g g' n e : ℕ) (f : K) (w : K') (i j : K →ₐ[k] k⸨X⸩),
  PerfectField k → (n : k) ≠ 0 → auxDef_11259 k K g → laurentAlgHomDef_6 i j e f → finrankAlgHomDef_2 n f w → auxDef_11259 k K' g' →
    g' + n.gcd e = n * g + 1

def numberFieldPlacePolyDef_14 : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K] (G : ℤ[X]) (N : ℤ)
  (x y : K) (w : FinitePlace F), (∀ (κ : Type) [Field κ], (N : κ) ≠ 0 → (2 : κ) ≠ 0 ∧
    (G.map (Int.castRingHom κ)).Separable ∧ 0 < (G.map (Int.castRingHom κ)).natDegree) → w N = 1 →
  AuxNs1564 (G.map (Int.castRingHom F)) x y → ∃ (V : ValuationSubring K) (κ L : Type) (_ : Field κ) (_ : Field L)
    (_ : Algebra κ L) (ρ : V →+* L) (hx : x ∈ V) (hy : y ∈ V), Finite κ ∧ (N : κ) ≠ 0 ∧ AuxNs3656 κ w.1 ρ ⟨x, hx⟩ ∧
      AuxNs1564 (G.map (Int.castRingHom κ)) (ρ ⟨x, hx⟩) (ρ ⟨y, hy⟩)

def ringHomDef_178 : Prop := auxDef_2350 fun k K K' _ _ _ _ _ _ => auxDef_2350 fun κ L L' _ _ _ _ _ _ =>
  ∀ (v : AbsoluteValue k ℝ) (V : ValuationSubring K) (ρ : V →+* L) (φ f : V) (g n : ℕ) (w : K') (w' : L'), 0 < n →
    AuxNs3656 κ v ρ φ → finrankAlgHomDef_2 n f.1 w → finrankAlgHomDef_2 n (ρ f) w' → auxDef_11259 κ L' g → finrankRingHomAlgHomDef K' g v

def auxDef_12423 : Prop := auxDef_10119 fun {k K} _ _ _ _ j => ∀ η : k⸨X⸩, (∀ O : ValuationSubring K,
  (∀ a, algebraMap k K a ∈ O) → η ∈ AddSubgroup.closure {m | ∃ a ∈ O, ∃ u ∈ O,
    m = j a * LaurentSeries.derivative k (j u)}) → IsPluriform2 1 (regularOff_2 j) η

def derivationSubfieldDef : Prop := ∀ (L : Type) [Field L] (D : Derivation ℤ L L) (O : ValuationSubring L) (s : Set L) (η : L),
  AuxNs4866 O D s η → ∃ u ∈ Subfield.closure s, O.valuation η ≤ O.valuation (D u / u)

def measurableIntegralPolyDef : Prop := ∀ (Φ Ψ : ℂ[X][X]) (h : ℂ → ℝ≥0∞), (∀ i, Ψ.coeff i = derivative (Φ.coeff i)) → Measurable h →
  ∫⁻ T, ∑' z : {z | Φ.evalEval z T = 0 ∧ (derivative Φ).evalEval z T ≠ 0 ∧ Ψ.evalEval z T ≠ 0},
    h z * ‖(derivative Φ).evalEval z.1 T / Ψ.evalEval z.1 T‖ₑ ^ 2 ≤ Φ.natDegree * ∫⁻ z, h z

def polyLaurentFinrankDef : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (g : ℕ) (G p : k[X]) (x y : K) (a b : k)
  (j : K →ₐ[k] k⸨X⸩) (σ : k →+* ℂ), auxDef_11259 k K g → auxDef_1945 j x y a b → y ^ 2 = aeval x G →
    finrank k⟮x⟯ K ^ 2 * aux_sym_127 (p.map σ) (G.map σ) ≤ 1 → HasUnitMass2 1 (regularOff_2 j) (j (aeval x p / y)) σ

def AuxNs1467 : Prop := (∀ (c : ℂ) (p G : ℂ[X]), c ≠ 0 → aux_sym_127 (C c * p) G = ‖c‖ₑ ^ 2 * aux_sym_127 p G) ∧
  ∀ G : ℂ[X], G.Separable → 3 ≤ G.natDegree → aux_sym_127 1 G < ⊤

def AuxNs2243 : Prop := ∀ (F : Type) [Field F] [NumberField F] (A : Subalgebra F F⸨X⸩) (η : InfinitePlace F → F⸨X⸩)
  (θ θ' : F⸨X⸩) (b c : F) (R : ℕ) (h : ℝ), b ≠ 0 → R ≠ 0 →
  (∀ v, IsPluriform2 1 A (η v) ∧ (η v).coeff 0 ≠ 0 ∧ ∀ σ, InfinitePlace.mk σ = v → HasUnitMass2 1 A (η v) σ) →
  IsPluriform2 1 A θ → IsPluriform2 1 A θ' → θ.coeff 0 = R / b → θ'.coeff 0 = R * c / b →
  (∀ v : FinitePlace F, (v c < 1 → auxDef_13581 1 A θ v.1) ∧ auxDef_13581 1 A θ' v.1) → FormsLe2 1 (aux_sym_383 A F) h →
    logHeight₁ c - finrank ℚ F * Real.log R +
      ∑ v : InfinitePlace F, v.mult * (Real.log (v ((η v).coeff 0 * b)) - log⁺ (v c)) ≤ h

def auxDef_5635 : Prop := auxDef_12975 fun {k K} _ _ _ _ x y => ∀ j a b, auxDef_1945 j x y a b → ∀ P : ValuationSubring K,
  (∀ c, algebraMap k K c ∈ P) → P.valuation (x - algebraMap k K a) < 1 → P.valuation (y - algebraMap k K b) < 1 →
    ∀ z ∈ P, 0 ≤ (j z).order

def AuxNs6823 : Prop := ∀ (κ K : Type) [Field κ] [Field K] [Algebra κ K] (t : κ) (x y : K),
  6 * (t * (t + 1) * (3 * t - 1) * (t - 3)) ≠ 0 → AuxNs1564 (aux_sym_104 t) x y →
    (∃ i j : K →ₐ[κ] κ⸨X⸩, laurentAlgHomDef_6 i j 4 (AuxNs334 (algebraMap κ K t) x y) ∧
      ∀ h, laurentAlgHomDef_5 j h → (j h).order ≠ -1 ∧ (j h).order ≠ -2) ∧ ∃ q : K →ₐ[κ] κ⸨X⸩, (∃ s, (q s).order = 1) ∧
        (q (AuxNs334 (algebraMap κ K t) x y)).order = 0 ∧ (q (AuxNs334 (algebraMap κ K t) x y)).coeff 0 = 1

def algHomDef_54 : Prop := auxDef_2350 fun κ K K' _ _ _ _ _ _ => ∀ (n : ℕ) (t : κ) (x y : K), PerfectField κ →
  (n : κ) ≠ 0 → 6 * (t * (t + 1) * (3 * t - 1) * (t - 3)) ≠ 0 → AuxNs1564 (aux_sym_104 t) x y →
    AuxNs5030 n (AuxNs334 (algebraMap κ K t) x y) ∧
      ∀ w : K', finrankAlgHomDef_2 n (AuxNs334 (algebraMap κ K t) x y) w → auxDef_11259 κ K' (2 * n + 1 - n.gcd 4)

def AuxNs5766 : Prop := ∀ (n t : ℕ) (a : ℚ), 0 < n → 13 ≤ t → a = (3 * t ^ 2 + 6 * t - 1) / (4 * (t ^ 2 - 1)) →
  ∃ (K : Type) (_ : Field K) (_ : Algebra ℚ K) (x y : K) (j : K →ₐ[ℚ] ℚ⸨X⸩) (b : ℚ), y ^ 2 = aeval x (aux_sym_104 (t : ℤ)) ∧
    auxDef_1945 j x y a b ∧ finrank ℚ⟮x⟯ K = 2 * n ∧ auxDef_11259 ℚ K (2 * n + 1 - n.gcd 4) ∧ ∀ w : FinitePlace ℚ,
      w (6 * n * (t * (t + 1) * (3 * t - 1) * (t - 3))) = 1 → finrankRingHomAlgHomDef K (2 * n + 1 - n.gcd 4) w.1

def AuxNs6878 : Prop := ∀ n : ℕ, 0 < n → ∃ N : ℤ, N ≠ 0 ∧ ∀ (κ : Type) [Field κ], (N : κ) ≠ 0 →
  (10 : κ) ≠ 0 ∧ (((X ^ 3 - 2) * aux_decl_107 n).map (Int.castRingHom κ)).Separable

def AuxNs2513 : Prop := auxDef_2350 fun κ K K' _ _ _ _ _ _ => ∀ (G H : κ[X]) (x y : K), PerfectField κ → (2 : κ) ≠ 0 →
  (G * H).Separable → G.natDegree = 3 → 0 < H.natDegree → AuxNs1564 G x y → AuxNs5030 2 (aeval x H) ∧
    ∀ (w : K') g, finrankAlgHomDef_2 2 (aeval x H) w → auxDef_11259 κ K' g → g = H.natDegree + 1

def derivationAevalDef_7 : Prop := ∀ n : ℕ, 0 < n → ∃ R : ℕ, R ≠ 0 ∧ ∀ (L M : Type) [Field L] [AddCommGroup M] [Module L M]
  (D : Derivation ℤ L M) (O : ValuationSubring L) (x y w : L), y * w ≠ 0 → y ^ 2 = x ^ 3 - 2 →
    w ^ 2 = aeval x (aux_decl_107 n) → AuxNs4866 O D {x, y, w} ((R / y) • D x) ∧ AuxNs4866 O D {x, y, w} ((R / (y * w)) • D x)

def auxDef_2319 : Prop := ∀ n : ℕ, 0 < n → ∃ N : ℤ, N ≠ 0 ∧ ∀ (F : Type) [Field F] [NumberField F] (a b c : F), b ≠ 0 →
  c ≠ 0 → b ^ 2 = a ^ 3 - 2 → c ^ 2 = aeval a (aux_decl_107 n) → ∃ (K : Type) (_ : Field K) (_ : Algebra F K) (x y w : K)
    (j : K →ₐ[F] F⸨X⸩), y ^ 2 = x ^ 3 - 2 ∧ w ^ 2 = aeval x (aux_decl_107 n) ∧ auxDef_1945 j x y a b ∧ auxDef_1945 j x w a c ∧
      finrank F⟮x⟯ K = 4 ∧ auxDef_11259 F K (n + 1) ∧ ∀ v : FinitePlace F, v N = 1 → finrankRingHomAlgHomDef K (n + 1) v.1

def AuxNs2716 : Prop := ∀ (n r : ℕ) (α β B : ℝ), 0 < n → numberFieldPlaceLaurentDef_3 (n + 1) r α β B → ∃ s : ℝ,
  ∀ (F : Type) [Field F] [NumberField F] (a b c : F), finrank ℚ F ≤ r → b ≠ 0 → c ≠ 0 → b ^ 2 = a ^ 3 - 2 →
    c ^ 2 = aeval a (aux_decl_107 n) → logHeight₁ c ≤ β * Real.log |(NumberField.discr F : ℝ)| + s

structure AuxStruct230 : Prop extends AuxStruct306 where
  slope : AuxNs1082.AuxNs215
  aux_sym_4498 : AuxNs1082.laurentFinrankSubmoduleDef
  fld_1591 : polyDef_105
  normal : AuxNs285
  fld_596 : evalDef_15
  reverse : polyDef
  fld_1408 : aux_sym_3690
  leibniz : AuxNs328
  radical : AuxNs320
  fld_1871 : derivationPolyAlgHomDef_3
  aux_sym_8827 : AuxNs2278
  aux_sym_2621 : AuxNs4734
  aux_sym_4270 : numberFieldPlaceFinrankDef_85
  fld_930 : evalDef_10
  fld_91 : derivationAevalDef_9
  fld_709 : complexDef_503
  fld_2929 : logAevalDef_2
  fld_1304 : aevalDef_10
  aux_sym_10833 : AuxNs3092
  aux_sym_577 : numberFieldFinrankLogDef_92

def auxDef_8521 : Prop := AuxStruct230 → AuxNs2013
def auxDef_9792 : Prop := AuxStruct230 → finrankSubmoduleEventuallyDef
def auxDef_2231 : Prop := AuxStruct230 → AuxNs5072 → finrankSubmoduleEventuallyDef → AuxNs6742
def auxDef_2235 : Prop := AuxStruct230 → numberFieldPlacePolyDef_14
def auxDef_2706 : Prop := AuxStruct230 → auxDef_12423
def auxDef_4521 : Prop := AuxStruct230 → measurableIntegralPolyDef
def auxDef_8995 : Prop := AuxStruct230 → measurableIntegralPolyDef → polyLaurentFinrankDef
def auxDef_7803 : Prop := AuxStruct230 → AuxNs2243
def auxDef_4568 : Prop := AuxStruct230 → auxDef_5635 → AuxNs6823
def auxDef_12573 : Prop := AuxStruct230 → auxDef_5635
def auxDef_6165 : Prop := AuxStruct230 → AuxNs2013 → laurentAlgHomCoeffDef → AuxNs6742 → AuxNs6823 → algHomDef_54
def auxDef_2656 : Prop :=
  AuxStruct230 → auxDef_6867 → laurentAlgHomCoeffDef → numberFieldPlacePolyDef_14 → ringHomDef_178 → algHomDef_54 → AuxNs5766
def auxDef_9729 : Prop := AuxStruct230 → auxDef_12423 → polyLaurentFinrankDef → AuxNs1467 → AuxNs2243 → AuxNs5766 → AuxNs5686
def auxDef_3580 : Prop := AuxStruct230 → AuxNs5072 → AuxNs2513
def auxDef_353 : Prop := AuxStruct230 → AuxNs6878 → derivationAevalDef_7
def auxDef_4311 : Prop :=
  AuxStruct230 → AuxNs2013 → auxDef_6867 → laurentAlgHomCoeffDef → numberFieldPlacePolyDef_14 → ringHomDef_178 → AuxNs6878 → AuxNs2513 → auxDef_2319
def auxDef_9968 : Prop :=
  AuxStruct230 → auxDef_12423 → derivationSubfieldDef → polyLaurentFinrankDef → AuxNs1467 → AuxNs2243 → AuxNs6878 → derivationAevalDef_7 → auxDef_2319 → AuxNs2716
def auxDef_5307 : Prop := AuxStruct230 → AuxNs2716 → AuxNs6905

theorem of_log_lem_27 (b : AuxStruct230) (gen : auxDef_8521) (h_step_1761 : auxDef_6867) (aux_sym_5695 : laurentAlgHomCoeffDef) (par : AuxNs5072)
    (two : auxDef_9792) (aux_sym_10783 : auxDef_2231) (hyp : auxDef_2235) (red : ringHomDef_178) (loc : auxDef_2706)
    (log : derivationSubfieldDef) (h_step_16080 : auxDef_4521) (aux_sym_9816 : auxDef_8995) (law : AuxNs1467) (aux_sym_7649 : auxDef_7803) (div : auxDef_4568)
    (h_step_11836 : auxDef_6165) (cof : auxDef_2656) (one : auxDef_9729) (aux_sym_3283 : AuxNs6878) (h_step_6596 : auxDef_3580)
    (h_step_31764 : auxDef_353) (h_step_38901 : auxDef_4311) (h_step_53740 : auxDef_9968) (fin : auxDef_5307)
    (aux_sym_7065 : auxDef_12573) : AuxNs5686 ∧ AuxNs6905 :=
  ⟨one b (loc b) (aux_sym_9816 b (h_step_16080 b)) law (aux_sym_7649 b)
      (cof b h_step_1761 aux_sym_5695 (hyp b) red (h_step_11836 b (gen b) aux_sym_5695 (aux_sym_10783 b par (two b)) (div b (aux_sym_7065 b)))),
    fin b (h_step_53740 b (loc b) log (aux_sym_9816 b (h_step_16080 b)) law (aux_sym_7649 b) aux_sym_3283 (h_step_31764 b aux_sym_3283)
      (h_step_38901 b (gen b) h_step_1761 aux_sym_5695 (hyp b) red aux_sym_3283 (h_step_6596 b par)))⟩

end aux_sym_5167.aux_sym_7962.AuxNs1254
