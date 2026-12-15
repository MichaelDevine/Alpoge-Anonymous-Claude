import Proofs.ArtinGalois.CoreArithmeticNs2522SizeCoreArithmeticModel
import Proofs.ArtinGalois.CoreArithmeticNs1526ArtinGaloisMemPart2
import Proofs.MatrixLinear.CoreArithmeticNs1526FinrankEq200Part2
import Proofs.CoreArithmetic.CoreArithmeticNs1526CoreArithmeticIffPart2
import Proofs.CoreArithmetic.CoreArithmeticNs1526ExplicitConstantsFormPart2

open ExplicitBounds.SchemesCurvesGaloisNs ExplicitBounds.TorusFourierNs22
namespace CoreArithmeticNs2522.CoreArithmeticNs1526

variable {s n g k m j ν : ℕ} {f : Fin (s + 1) → ℤ} (φ : CoreArithmeticNs2216 f →+* ArtinGaloisStruct462) (ζ : CoreArithmeticNs2216 f)
  (y : CoreArithmeticStruct10 (Fin g) (artinGaloisDef_112 g k) → CoreArithmeticNs2216 f) (c : Finset (CoreArithmeticStruct10 (Fin g) k))
  (v : Fin m → CoreArithmeticStruct10 (Fin g) (16 * k * artinGaloisDef_112 g k) → CoreArithmeticNs2216 f) (o : Fin m → CoreArithmeticNs2216 f)
  (F : Fin j → (Fin (wittSubspaceDef_174 g (16 * k)) → Fin m) → CoreArithmeticNs2216 f)

noncomputable def matrixLinearDef_288 : ArtinGaloisNs2698 g k m where
  classes := c
  table l b := φ (coreArithmeticDef_1916 k ζ y l b)
  matrixMatrixDef_44 b := φ (coreArithmeticDef_1916 k ζ y (0 : CoreArithmeticStruct10 (Fin g) 1) b)
  value i := φ ∘ v i
  origin := φ ∘ o
  forms := List.ofFn fun i => φ ∘ F i

private theorem submodule_abs_eq_lem_8 {ι W : Type} [AddCommGroup W] [Module ArtinGaloisStruct462 W] (p : ι →
    Prop) [DecidablePred p] (u : ι → W) :
    Submodule.span ArtinGaloisStruct462 (Set.range fun i => if p i then u i else 0) = Submodule.span ArtinGaloisStruct462
      (u '' {i | p i}) := by
  refine le_antisymm (Submodule.span_le.2 (Set.range_subset_iff.2 fun i => ?_))
    (Submodule.span_mono (Set.image_subset_iff.2 fun i hi => ⟨i, ite_eq_left hi⟩))
  split_ifs with hi
  exacts [Submodule.subset_span ⟨i, hi, rfl⟩, zero_mem _]

private theorem abs_iff_lem_68 {ι : Type} {p q : ι → Prop} [DecidablePred p] (e : ∀ i, p i ↔
    q i) {z : ι →
    CoreArithmeticNs2216 f} {δ u : ArtinGaloisStruct462} :
    IsPrimeNormExistsPred2 δ u (Set.range fun i => φ (if p i then z i else 0)) ↔
      IsPrimeNormExistsPred2 δ u ((fun i => φ (z i)) '' {i | q i}) := by
  refine forall₄_congr fun _ _ ι _ => ⟨?_, fun ⟨_, ⟨i, hi, e'⟩, k⟩ =>
    ⟨_, ⟨i, (congrArg φ (ite_eq_left ((e i).2 hi))).trans e'⟩, k⟩⟩
  rintro ⟨_, ⟨i, rfl⟩, k⟩
  by_cases hi : p i
  · exact ⟨_, ⟨i, (e i).1 hi, (congrArg φ (ite_eq_left hi)).symm⟩, k⟩
  · simp [hi] at k

private theorem inj_iff_lem_10 {r : ℕ} :
    Function.Injective (artinGaloisDef_1424 (g := g) (r := r)) :=
  Fin.val_injective.comp ((finFunctionFinEquiv.prodCongr finFunctionFinEquiv).trans
    finProdFinEquiv).injective

private theorem matrix_linear_iff_lem_1074 {r : ℕ} {a l : (Fin g → ℤ) × (Fin g → ℤ)} {p : Prop} :
    (IsAbsEqPred2 (r * k) l (r • a) → p) ↔ ∀ t, l = r • (a + k • t) → p := by
  simp only [core_arithmetic_iff_lem_74, forall_exists_index, smul_add, mul_smul]

private theorem matrix_linear_eq_lem_11468 {r t : ℕ} {l : CoreArithmeticStruct10 (Fin g) t} (hl : coreArithmeticDef_2590 l = 0)
    (b : CoreArithmeticStruct10 (Fin g) r) :
    coreArithmeticDef_1916 k ζ y l b = coreArithmeticDef_1916 k ζ y (0 : CoreArithmeticStruct10 (Fin g) 1) b := by
  rw [coreArithmeticDef_1916, hl]
  rfl

variable {φ ζ y c v o F} {Z : Finset (CoreArithmeticNs2216 f)} (h : ArtinGaloisNs766 Z φ) {K : schemesCurvesDef_174}
    [NumberField K]
  {β : Module.Basis (Fin n) ℚ K} {κ : Fin n → CoreArithmeticNs2216 f} (hκ : ∀ i, φ (κ i) = β i) {δ : CoreArithmeticNs2216 f}
    (δ₀ : δ ≠ 0)
  (int : IsIntegral ℤ (φ δ))
include h hκ δ₀ int

theorem submodule_abs_sum_iff_lem_4 (k₀ : k ≠ 0) {C : ArtinGaloisNs2698 g k m} (e : C = matrixLinearDef_288 φ ζ y c v o F) :
    MatrixLinearNs402 k ζ y Z κ δ c v o F ↔ ((∃ a ∈ C.classes, coreArithmeticDef_2590 a = 0) ∧ MatrixLinearNs994 ζ y) ∧
      Submodule.span ArtinGaloisStruct462 (Set.range C.value) = Submodule.span ArtinGaloisStruct462 ((fun b l =>
        C.table l b) '' {b | C.IsArtinGaloisMemPred54 b}) ∧
      (∀ u, (∀ l, ∑ μ, u μ * ∏ a, C.value (μ a) l = 0) ↔
        u ∈ Submodule.span ArtinGaloisStruct462 {Q | Q ∈ C.forms}) ∧
      (∀ l, coreArithmeticDef_2590 l = 0 → ∀ i, C.value i l = C.origin i) ∧ C.AbsStruct18 K (2 * φ δ) ∧
        C.AbsStruct46 K (3 * φ δ) := by
  classical
  subst e
  have mul (q : ℕ) [q.AtLeastTwo] : φ (OfNat.ofNat q * δ) = OfNat.ofNat q * φ δ := by
    rw [map_mul, map_ofNat]
  have ne (q : ℕ) [q.AtLeastTwo] : OfNat.ofNat q * δ ≠ 0 := fun o =>
    mul_ne_zero (OfNat.ofNat_ne_zero q) ((map_ne_zero_iff φ h.injective).2 δ₀)
      ((mul q).symm.trans (o ▸ map_zero φ))
  have it (q : ℕ) [q.AtLeastTwo] : IsIntegral ℤ (φ (OfNat.ofNat q * δ)) :=
    mul q ▸ (isIntegral_natCast q).mul int
  have : NeZero (16 * k * artinGaloisDef_112 g k) := ⟨by
    unfold artinGaloisDef_112 wittSubspaceDef_174
    positivity⟩
  refine and_congr .rfl (and_congr ((matrix_linear_iff_lem_98 h.injective).trans (Eq.congr_right ?_))
    (and_congr ?_
    (and_congr (forall₃_congr fun _ _ _ => h.injective.eq_iff.symm) ?_)))
  · rw [← submodule_abs_eq_lem_8]
    refine congrArg (Submodule.span ArtinGaloisStruct462 <| Set.range ·) (funext fun b => funext fun l => ?_)
    rw [Function.comp_apply, apply_ite φ, map_zero, ite_apply]
    exact ite_congr rfl (fun _ => rfl) fun _ => rfl
  · refine Iff.trans (by simp) ((sum_iff_of_card_lem h.injective (A := F)
      (A' := fun l μ => ∏ a, v (μ a) l)).trans ?_)
    simp only [matrixLinearDef_288, map_prod, Function.comp_apply, List.mem_ofFn']
    rfl
  simp only [h.witt_subspace_iff_of_inj_lem inj_iff_lem_10 (ne _) (it _),
    h.artin_galois_iff_lem_508 hκ (ne _) (it _), mul,
    abs_iff_lem_68 φ fun _ => core_arithmetic_iff_lem_74, matrix_linear_iff_lem_1074]
  simp only [core_arithmetic_iff_lem_74, zero_add]
  refine ⟨fun ⟨a, b, d⟩ => ⟨⟨a, fun l x hx t e i i' => (d l x hx i i').1 t e⟩, fun l hl => ?_,
    fun l x hx t e i i' => (d l x hx i i').2 t e⟩, fun ⟨a, b⟩ => ⟨a.core_arithmetic_eq_of_log_prime_lem, ?_, fun l x hx i i' =>
      ⟨fun t e => a.fixed l x hx t e i i', fun t e => b.fixed l x hx t e i i'⟩⟩⟩
  · simpa only [matrixLinearDef_288, matrix_linear_eq_lem_11468 ζ y hl] using b
  · simpa only [matrixLinearDef_288,
      matrix_linear_eq_lem_11468 ζ y (l := (0 : CoreArithmeticStruct10 _ (16 * k * artinGaloisDef_112 g k))) rfl] using
      b.core_arithmetic_eq_of_log_prime_lem 0 rfl

theorem MatrixLinearNs402.valid (a : MatrixLinearNs402 k ζ y Z κ δ c v o F) (k₀ : k ≠ 0) (nine : 9 ∣ k)
    (nat_deg_ne_zero_of_coeff_lem : (∀ i, φ (o i) ∈ K) ∧ ∀ i μ, φ (F i μ) ∈ K) (discr_log_prime_le_lem : ∀ z ∈ K,
      IsPrimeLtPred12 ν z)
    (unit : ∀ (p : ℕ) [Fact p.Prime] (ι : ArtinGaloisStruct462 →+* PadicAlgCl p), ν < p → ‖ι (2 * φ δ)‖ = 1) :
    (matrixLinearDef_288 φ ζ y c v o F).CoreArithmeticModelNs K ν ∧ (matrixLinearDef_288 φ ζ y c v o F).AbsStruct18 K (2 * φ δ) ∧
      (matrixLinearDef_288 φ ζ y c v o F).AbsStruct46 K (3 * φ δ) := by
  obtain ⟨⟨zero, null⟩, matrix_linear_eq_zero_of_matrix_sum_lem, kernel, origin, two, three⟩ := (submodule_abs_sum_iff_lem_4 h hκ δ₀ int k₀ rfl).1 a
  refine ⟨⟨k₀, zero, null.core_arithmetic_prop_of_inj_lem_36 (core_arithmetic_le_lem_2724 g (by omega)) (Dvd.dvd.mul_right (by
    omega) _)
    (dvd_mul_right _ _) h.injective, matrix_linear_eq_zero_of_matrix_sum_lem, kernel,
      ⟨nat_deg_ne_zero_of_coeff_lem.1, List.forall_mem_ofFn_iff.2 nat_deg_ne_zero_of_coeff_lem.2⟩,
    fun l hl => ⟨origin l hl, fun b b' e => congrArg φ ?_⟩, fun a b p _ ι hp =>
      two.core_arithmetic_eq_of_log_prime_lem a b p ι (unit p ι hp),
    fun l a ha t e i i' p _ ι γ hp fr => two.fixed l a ha t e i i' p ι
      ⟨γ, fun z hz => discr_log_prime_le_lem z hz p ι γ hp fr⟩ (unit p ι hp) fr⟩, two, three⟩
  rw [matrix_linear_eq_lem_11468 ζ y hl, coreArithmeticDef_1916, coreArithmeticDef_1916, e, smul_smul]
  congr 2
  rw [artinGaloisDef_112, Nat.mul_div_cancel_left _ (by omega), eq_comm, Nat.div_eq_iff_eq_mul_right (by
    decide) ⟨_, by
    rw [show 16 * k = 8 * (2 * k) by omega, mul_assoc]⟩]
  ring

theorem matrix_linear_prop_lem_176 (null : MatrixLinearNs994 ζ y) (valid : (matrixLinearDef_288 φ ζ y c v o F).CoreArithmeticModelNs K ν)
    (two : (matrixLinearDef_288 φ ζ y c v o F).AbsStruct18 K (2 * φ δ))
      (three : (matrixLinearDef_288 φ ζ y c v o F).AbsStruct46 K (3 * φ δ)) :
    MatrixLinearNs402 k ζ y Z κ δ c v o F := by
  exact (submodule_abs_sum_iff_lem_4 h hκ δ₀ int valid.ne_zero rfl).2 ⟨⟨valid.zero_mem, null⟩, valid.matrix_linear_eq_zero_of_matrix_sum_lem,
    valid.kernel,
    fun l hl => (valid.zero l hl).1, two, three⟩

end CoreArithmeticNs2522.CoreArithmeticNs1526
