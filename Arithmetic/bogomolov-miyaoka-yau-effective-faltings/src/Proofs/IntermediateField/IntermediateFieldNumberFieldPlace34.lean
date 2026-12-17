import Proofs.NumberField.NumberFieldPlaceLaurent8
import Proofs.General.AuxDefs36
import Proofs.NumberField.NumberFieldPolyFinrank8

noncomputable section
namespace aux_sym_5167.AuxNs2369.AuxNs5212
open aux_sym_7962 CategoryTheory AlgebraicGeometry Module NumberField KaehlerDifferential Height IntermediateField
open AuxNs409 AuxStruct314 AuxNs2369.aux_sym_126
open AuxNs3968 (AuxNs2916 AuxNs381)
open AuxNs5246 (AuxNs923 AuxNs1905 AuxNs1991)
open LaurentSeries (derivative)
open scoped LaurentSeries

def aux_decl_119 {K L : Type} [Field K] [Field L] [Algebra K L] {D k : ℕ} (y z : L) (q : Fin D × Fin k → K) : L :=
  ∑ i, algebraMap K L (q i) * (y ^ (i.1 : ℕ) * z ^ (i.2 : ℕ))

def auxDef_6644 (K : Type) {L : Type} [Field K] [Field L] [Algebra K L] (D k : ℕ) (y z u : L) : Prop :=
  ∃ p q : Fin D × Fin k → K, (p ≠ 0 ∨ q ≠ 0) ∧ u * aux_decl_119 y z q = aux_decl_119 y z p

def auxDef_408 (K : Type) {L : Type} [Field K] [Field L] [Algebra K L] (u : L) (n : ℕ) : Prop :=
  Transcendental K u ∧ FiniteDimensional K⟮u⟯ L ∧ finrank K⟮u⟯ L ≤ n

def AuxNs258 : Prop := ∀ k n : ℕ, ∃ D, ∀ (K L : Type) [Field K] [CharZero K] [Field L] [Algebra K L] (y z u : L),
  auxDef_408 K y k → auxDef_408 K z n → auxDef_408 K u n → auxDef_6644 K D k y z u

def laurentAlgHomDef_19 : Prop := ∀ (K L : Type) [Field K] [Field L] [Algebra K L] (j : L →ₐ[K] K⸨X⸩) (k : ℕ) (y z : L), 0 < k →
  AuxNs2916 k (j y) → AuxNs2916 (k + 1) (j z) → (∀ f ∈ Algebra.adjoin K {y, z}, (j f).order ≤ 0) → K⟮y, z⟯ = ⊤ →
    auxDef_408 K y k ∧ auxDef_408 K z (k + 1)

def ringHomAlgHomDef_39 : Prop := ∀ (F K F' K' : Type) [Field F] [Field K] [Field F'] [Field K'] [Algebra F K] [Algebra F' K']
  (σ : F →+* F') (ψ : K →+* K') (u : K) (n : ℕ), ψ.comp (algebraMap F K) = (algebraMap F' K').comp σ →
  adjoin F' (Set.range ψ) = ⊤ → Algebra.Transcendental F' K' → auxDef_408 F u n → auxDef_408 F' (ψ u) n

def AuxNs159 : Prop := ∀ (F K E : Type) [Field F] [Field K] [Field E] [Algebra F K] (σ : F →+* E) (Θ : K →+* E⸨X⸩)
  (τ u d : K), Θ.comp (algebraMap F K) = (algebraMap E E⸨X⸩).comp σ → D F K u = d • D F K τ →
    derivative E (Θ u) = Θ d * derivative E (Θ τ)

def laurentAlgHomSubalgebraDef_2 (B : Subalgebra ℂ ℂ⸨X⸩) (ev : ℂ → B →ₐ[ℂ] ℂ) : Prop := (∀ f, AuxNs381 {a | ‖a‖ ≤ 1} f → f ∈ B) ∧
  (∀ f, IsIntegral B f → (∃ c ∈ B, c ≠ 0 ∧ c * f ∈ B) → f ∈ B) ∧ ∀ f : B,
    (∀ s ∈ Metric.ball (0 : ℂ) 1 \ {0}, HasSum (fun n : ℤ => f.1.coeff n * s ^ n) (ev s f)) ∧
    (∃ f' : B, f'.1 = LaurentSeries.derivative ℂ f.1 ∧ ∀ s ∈ Metric.ball (0 : ℂ) 1 \ {0}, HasDerivAt (ev · f) (ev s f') s) ∧
    (f ≠ 0 → {s ∈ Metric.ball (0 : ℂ) 1 \ {0} | ev s f = 0}.Countable) ∧ ((∀ n < 0, f.1.coeff n = 0) →
      DifferentiableOn ℂ (Function.update (ev · f) 0 (f.1.coeff 0)) (Metric.ball 0 1))

theorem aux_exists_lem_19 (h : AuxNs1991) : ∃ B ev, laurentAlgHomSubalgebraDef_2 B ev := h

def AuxNs4705 (k : ℕ) (y : ℂ⸨X⸩) : Prop := AuxNs2916 k y ∧ AuxNs381 {a | ‖a‖ ≤ 1} y

def laurentAlgHomSubalgebraDef (B : Subalgebra ℂ ℂ⸨X⸩) (k : ℕ) (η : ℂ⸨X⸩) : Prop := (∀ n < 0, η.coeff n = 0) ∧ ∃ (y : ℂ⸨X⸩) (n e : ℕ)
  (a : Fin n → ℂ), AuxNs4705 k y ∧ (∀ i, ‖a i‖ ≤ 1) ∧ (∏ i, (y - algebraMap ℂ _ (a i))) ^ e * η ∈ B

def auxDef_248 : Prop := ∀ (ι : Type) [Fintype ι] (w : ι → ℕ) (M : ℕ) (Λ ρ : ℝ), Function.Injective w → 0 < ρ →
  ∃ r₀ > (0 : ℝ), ∀ Q : Finset (ι → ℂ), Q.card ≤ M → ∃ r ∈ Set.Icc r₀ ρ, ∀ q ∈ Q, q ≠ 0 →
    ∃ i, q i ≠ 0 ∧ ∀ j ≠ i, Λ * (‖q j‖ / r ^ w j) ≤ ‖q i‖ / r ^ w i

def laurentComplexNormDef : Prop := ∀ k D M : ℕ, 0 < k → ∃ c : ℝ, ∀ B ev (y z : ℂ⸨X⸩) (Q : Finset (Fin D × Fin k → ℂ)),
  laurentAlgHomSubalgebraDef_2 B ev → AuxNs4705 k y → AuxNs4705 (k + 1) z → Q.card ≤ M → ∃ r ∈ Set.Ioo (0 : ℝ) (1 / 50), ∀ q ∈ Q, q ≠ 0 →
    ∀ a a' : B, a.1 = aux_decl_119 y z q → a'.1 = derivative ℂ a.1 → ∀ s : ℂ, ‖s‖ = r →
      ev s a ≠ 0 ∧ ‖ev s a'‖ ≤ c * ‖ev s a‖

def AuxNs183 : Prop := ∀ (k D M m N : ℕ), 0 < k → ∃ c ≥ (1 : ℝ), ∀ B ev (y z η : ℂ⸨X⸩) (L : Type) [Field L] [Countable L]
  (Θ : L →+* ℂ⸨X⸩) (Z : Finset (ℂ⸨X⸩ × L)), laurentAlgHomSubalgebraDef_2 B ev → AuxNs4705 k y → AuxNs4705 (k + 1) z →
  (∀ f, Θ f ∈ ℂ⟮y, z⟯) → laurentAlgHomSubalgebraDef B k η → Z.card ≤ M →
  (∀ x ∈ Z, x.1 ≠ 0 ∧ auxDef_6644 ℂ D k y z x.1 ∧ η = Θ x.2 * (derivative ℂ x.1 / x.1) ^ m) →
  (∀ χ : L →+* ℂ, (∀ f a, Θ f = algebraMap ℂ _ a → χ f = a) → ∃ x ∈ Z, ‖χ x.2‖ ≤ N) → ‖η.coeff 0‖ ≤ c

section
variable {F K : Type} [Field F] [Field K] [Algebra F K]

variable (F) in
def finrankDef_53 (τ : K) (M : ℕ) (z : K × K) : Prop := D F K z.1 = z.2 • D F K τ ∧ z.2 ≠ 0 ∧ finrank F⟮z.1⟯ K ≤ M

def AuxNs627 (σ : F →+* ℂ) (m M N : ℕ) (s τ : K) : Prop := ∃ Z : Finset (K × K), Z.card ≤ M ∧ (∀ z ∈ Z, finrankDef_53 F τ M z) ∧
  ∀ χ : AuxNs43 K σ, ∃ z ∈ Z, ‖χ.1 (s * (z.1 / z.2) ^ m)‖ ≤ N

end

def auxDef_6949 : Prop := ∀ k m M N : ℕ, 0 < k → ∃ c ≥ (1 : ℝ), numberFieldDef_95 fun F K _ _ _ _ => ∀ B ev (σ : F →+* ℂ)
  (Θ : K →+* ℂ⸨X⸩) (y z : ℂ⸨X⸩) (s τ : K), laurentAlgHomSubalgebraDef_2 B ev → Θ.comp (algebraMap F K) = (algebraMap ℂ _).comp σ →
  AuxNs4705 k y → AuxNs4705 (k + 1) z → (∀ f ∈ Algebra.adjoin ℂ {y, z}, f.order ≤ 0) → adjoin ℂ (Set.range Θ) = ℂ⟮y, z⟯ →
  Transcendental F τ → laurentAlgHomSubalgebraDef B k (Θ s * derivative ℂ (Θ τ) ^ m) → AuxNs627 σ m M N s τ →
    ‖(Θ s * derivative ℂ (Θ τ) ^ m).coeff 0‖ ≤ c

def auxDef_12518 : Prop := ∀ g m M N : ℕ, 0 < g → ∃ c ≥ (1 : ℝ), numberFieldDef_95 fun F K _ _ _ _ => ∀ (E : Type) [Field E]
  [Algebra F E] (j : K →ₐ[F] F⸨X⸩) (n : ℕ) (χ : Fin n → regularOff_2 j →ₐ[F] F) (σ : E →+* ℂ) (ι : regularOff_2 j →ₐ[F] E⸨X⸩)
  (μ : E) (s τ : K), (j τ).order = 1 → AuxNs923 g (regularOff_2 j) → IsMarkedDisc2 g χ (InfinitePlace.mk σ).1 ι μ →
  IsPolarForm2 m χ (j s * derivative F (j τ) ^ m) → AuxNs627 (σ.comp (algebraMap F E)) m M N s τ →
    ‖σ (μ ^ m * algebraMap F E ((j s * derivative F (j τ) ^ m).coeff 0))‖ ≤ c

def polyRingHomAlgHomDef_12 : Prop := ∀ m M N : ℕ, ∃ c ≥ (1 : ℝ), numberFieldDef_95 fun F K _ _ _ _ => ∀ (σ : F →+* ℂ) (T s : K) (n e : ℕ)
  (β : Fin n → F) (p : Polynomial F) (R : ℝ), Transcendental F T → F⟮T⟯ = ⊤ → 0 < R → (∀ j, ‖σ (β j)‖ ≤ R) →
  s * (∏ j, (1 - algebraMap F K (β j) * T)) ^ e = Polynomial.aeval T p → AuxNs627 σ m M N s T →
    ‖σ (p.coeff 0)‖ ≤ c * R ^ m

def numberFieldPlaceLogDef_6 {F : Type} [Field F] [NumberField F] {C : AuxNs2369 F} (x : C.AuxStruct13) (T : Set C.X) (m M N : ℕ) (h : ℝ) :
    Prop := ∀ (t : C.field) (s : InfinitePlace F → C.field) (a : InfinitePlace F → F) (s' : FinitePlace F → C.field)
  (a' : FinitePlace F → F), auxDef_14182 x t →
  (∀ v, AuxNs6166 x T m t (s v) (a v) ∧ ∀ σ, InfinitePlace.mk σ = v → AuxNs627 σ m M N (s v) t) →
  (∀ v, AuxNs6166 x T m t (s' v) (a' v) ∧ IsLogarithmic2 (s' v • aux_decl_196 F m (D F _ t)) v.1) →
  {v : FinitePlace F | v (a' v) ≠ 1}.Finite →
    ∑ v : InfinitePlace F, v.mult * Real.log (v (a v)) + ∑ᶠ v : FinitePlace F, Real.log (v (a' v)) ≤ h

def numberFieldFinrankDef_85 (g n : ℕ) : Prop := ∀ m M N : ℕ, 0 < m → ∃ c : ℝ, ∀ (F E : Type) [Field F] [NumberField F] [Field E]
  [NumberField E] [Algebra F E] (P : Pair F) (σ : P.AuxStruct11 E n) (h : ℝ), P.C.aux_sym_2928 = g → P.numberFieldPolyFinrankDef_55 h →
    numberFieldPlaceLogDef_6 σ.x (σ.p ⁻¹' P.Δ) m M N (finrank ℚ E * (m * h + c))

def auxDef_9670 : Prop := ∀ g n, 0 < g → numberFieldFinrankDef_85 g n

def auxDef_7603 : Prop := ∀ n, 2 ≤ n → numberFieldFinrankDef_85 0 n

def algHomFinsetCardDef_2 {E : Type} [Field E] {C : AuxNs2369 E} (x : C.AuxStruct13) (T : Set C.X) {n n' : ℕ}
    (a : Fin n → E) (b : Fin n' → E) (m k M : ℕ) (N : ℕ+) : Prop := ∃ (τ : C.field) (l : E)
  (Y : Set (C.field × E)) (Z : Finset (C.field × C.field)), auxDef_14182 x τ ∧ l ≠ 0 ∧ Y.Finite ∧
    (∀ y ∈ Y, AuxNs6166 x T m τ y.1 y.2) ∧ Z.card ≤ M ∧ (∀ z ∈ Z, finrankDef_53 E τ M z) ∧
    ∀ β : ℕ+ → Set E, aux_decl_937 β → ∃ y ∈ Y, (∃ j, ∀ i, ∃ G ∈ β N, l * a i ^ m = G * b j ^ m * y.2 ^ k) ∧
      ∀ β' : ℕ+ → Set C.field, aux_decl_937 β' → (∀ M, Set.MapsTo (algebraMap E _) (β M) (β' M)) →
        ∃ z ∈ Z, y.1 * (z.1 / z.2) ^ m ∈ β' N

def auxDef_5298 : Prop := ∀ (m k M : ℕ) (N : ℕ+), 0 < m → ∃ c : ℝ, ∀ (E : Type) [Field E] [NumberField E]
  (C : AuxNs2369 E) (x : C.AuxStruct13) T (n n' : ℕ) (a : Fin n → E) (b : Fin n' → E) (h : ℝ), a ≠ 0 → b ≠ 0 →
  algHomFinsetCardDef_2 x T a b m k M N → numberFieldPlaceLogDef_6 x T m M N h → m * (logHeight a - logHeight b) ≤ k * h + c * finrank ℚ E

def numberFieldDef_52 : Prop := ∀ (Φ : AuxStruct323) (ν ν' : ℕ) (s : Fin ν → Φ.K) (r : Fin ν' → Φ.K) (k : ℕ),
  schemeDef_130 Φ.π Φ.aux_decl_95 → aux_decl_163 Φ.aux_decl_95 s r k → ∃ m > 0, ∃ (M : ℕ) (N : ℕ+), ∀ (E : Type) [Field E] [NumberField E]
    (φ : Φ.aux_sym_2892 E) (x : φ.C.AuxStruct13) a b, φ.i x.aux_decl_415 ∉ Set.range Φ.z → auxDef_197 (x.1 ≫ φ.i) s a →
      auxDef_197 (x.1 ≫ φ.i) r b → algHomFinsetCardDef_2 x (φ.i ⁻¹' Set.range Φ.z) a b m k M N

def auxDef_5490 : Prop := AuxStruct341 → AuxNs258
def auxDef_3201 : Prop := auxDef_248 → laurentComplexNormDef
def auxDef_4752 : Prop := laurentComplexNormDef → AuxNs183
def auxDef_11173 : Prop := AuxStruct341 → AuxNs258 → laurentAlgHomDef_19 → ringHomAlgHomDef_39 → AuxNs159 → AuxNs183 → auxDef_6949
def AuxNs2128 : Prop := AuxStruct341 → AuxNs1905 → AuxNs1991 → AuxNs3697.AuxNs157.auxDef_132 → auxDef_6949 → auxDef_12518
def auxDef_12569 : Prop := AuxStruct341 → AuxNs1991 → auxDef_6949 → polyRingHomAlgHomDef_12

theorem aux_lem_8292 (aux_sym_2006 : auxDef_9670) (lines : auxDef_7603) (bound : auxDef_5298) (cells : numberFieldDef_52) :
    auxDef_12521 := by
  intro g n hyp Φ ν ν' s r k aux_sym_7363 hk aux_sym_1070
  obtain ⟨m, hm, M, N, hc⟩ := cells Φ ν ν' s r k aux_sym_7363 aux_sym_1070
  obtain ⟨c, hb⟩ := bound m k M N hm
  obtain ⟨c', ht⟩ : ∃ c' : ℝ, _ := (g.eq_zero_or_pos.elim (fun e => e ▸ lines n (by omega)) (aux_sym_2006 g n) : numberFieldFinrankDef_85 g n)
    m M N hm
  refine ⟨(c' + c / k) / m, ?_⟩
  rintro F _ _ P w gen ⟨E, _, _, _, σ, t, i, a, b, hi, hz, ha, hb', rfl⟩ h hh
  have key := hb E σ.C σ.x _ ν ν' a b _ ha.1 hb'.1
    (hc E ⟨σ.C, t, i, hi⟩ σ.x a b (fun h => P.off (σ.point ▸ hz.le h)) ha hb') (by
      have := ht F E P σ h gen hh
      rwa [← hz] at this)
  have pos : (0 : ℝ) < finrank ℚ E := by exact_mod_cast finrank_pos
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  rw [div_le_iff₀ (by positivity)]
  refine le_of_mul_le_mul_left (key.trans_eq ?_) hm'
  field_simp
  ring

end aux_sym_5167.AuxNs2369.AuxNs5212
