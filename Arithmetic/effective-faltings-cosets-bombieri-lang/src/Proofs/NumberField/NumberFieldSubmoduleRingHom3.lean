import Proofs.IntermediateField.IntermediateFieldNumberFieldPoly23
import Proofs.IntermediateField.IntermediateFieldNumberFieldValuationMem5
import Proofs.Matrix.MatrixFinrankSubmoduleEq3
import Proofs.Polynomial.PolyMatrixRingHomIff2
import Proofs.Matrix.MatrixDetFinset14

open aux_sym_4781.AuxNs326 aux_sym_4781.AuxNs5210
namespace AuxNs4304.AuxNs2639

variable {s n g k m j ν : ℕ} {f : Fin (s + 1) → ℤ} (φ : aux_sym_5890 f →+* aux_sym_7787) (ζ : aux_sym_5890 f)
  (y : auxDef_246 (Fin g) (aux_sym_608 g k) → aux_sym_5890 f) (c : Finset (auxDef_246 (Fin g) k))
  (v : Fin m → auxDef_246 (Fin g) (16 * k * aux_sym_608 g k) → aux_sym_5890 f) (o : Fin m → aux_sym_5890 f)
  (F : Fin j → (Fin (auxDef_1742 g (16 * k)) → Fin m) → aux_sym_5890 f)

noncomputable def aux_sym_2098 : AuxNs5881 g k m where
  classes := c
  table l b := φ (auxDef_9145 k ζ y l b)
  aux_sym_1156 b := φ (auxDef_9145 k ζ y (0 : auxDef_246 (Fin g) 1) b)
  value i := φ ∘ v i
  origin := φ ∘ o
  aux_sym_4531 := List.ofFn fun i => φ ∘ F i

private theorem submodule_eq_lem_15 {ι W : Type} [AddCommGroup W] [Module aux_sym_7787 W] (p : ι →
    Prop) [DecidablePred p] (u : ι → W) :
    Submodule.span aux_sym_7787 (Set.range fun i => if p i then u i else 0) = Submodule.span aux_sym_7787
      (u '' {i | p i}) := by
  refine le_antisymm (Submodule.span_le.2 (Set.range_subset_iff.2 fun i => ?_))
    (Submodule.span_mono (Set.image_subset_iff.2 fun i hi => ⟨i, ite_eq_left hi⟩))
  split_ifs with hi
  exacts [Submodule.subset_span ⟨i, hi, rfl⟩, zero_mem _]

private theorem aux_iff_lem_671 {ι : Type} {p q : ι → Prop} [DecidablePred p] (e : ∀ i, p i ↔
    q i) {z : ι →
    aux_sym_5890 f} {δ u : aux_sym_7787} :
    ringHomPrimeNormDef_3 δ u (Set.range fun i => φ (if p i then z i else 0)) ↔
      ringHomPrimeNormDef_3 δ u ((fun i => φ (z i)) '' {i | q i}) := by
  refine forall₄_congr fun _ _ ι _ => ⟨?_, fun ⟨_, ⟨i, hi, e'⟩, k⟩ =>
    ⟨_, ⟨i, (congrArg φ (ite_eq_left ((e i).2 hi))).trans e'⟩, k⟩⟩
  rintro ⟨_, ⟨i, rfl⟩, k⟩
  by_cases hi : p i
  · exact ⟨_, ⟨i, (e i).1 hi, (congrArg φ (ite_eq_left hi)).symm⟩, k⟩
  · simp [hi] at k

private theorem aux_injective_lem_82 {r : ℕ} :
    Function.Injective (auxDef_12421 (g := g) (r := r)) :=
  Fin.val_injective.comp ((finFunctionFinEquiv.prodCongr finFunctionFinEquiv).trans
    finProdFinEquiv).injective

private theorem aux_iff_lem_1747 {r : ℕ} {a l : (Fin g → ℤ) × (Fin g → ℤ)} {p : Prop} :
    (aux_decl_141 (r * k) l (r • a) → p) ↔ ∀ t, l = r • (a + k • t) → p := by
  simp only [aux_iff_lem_133, forall_exists_index, smul_add, mul_smul]

private theorem aux_eq_lem_13545 {r t : ℕ} {l : auxDef_246 (Fin g) t} (hl : auxDef_12637 l = 0)
    (b : auxDef_246 (Fin g) r) :
    auxDef_9145 k ζ y l b = auxDef_9145 k ζ y (0 : auxDef_246 (Fin g) 1) b := by
  rw [auxDef_9145, hl]
  rfl

variable {φ ζ y c v o F} {Z : Finset (aux_sym_5890 f)} (h : AuxNs1843 Z φ) {K : intermediateFieldDef_13}
    [NumberField K]
  {β : Module.Basis (Fin n) ℚ K} {κ : Fin n → aux_sym_5890 f} (hκ : ∀ i, φ (κ i) = β i) {δ : aux_sym_5890 f}
    (δ₀ : δ ≠ 0)
  (int : IsIntegral ℤ (φ δ))
include h hκ δ₀ int

theorem submodule_sum_iff_lem_4 (k₀ : k ≠ 0) {C : AuxNs5881 g k m} (e : C = aux_sym_2098 φ ζ y c v o F) :
    AuxNs1139 k ζ y Z κ δ c v o F ↔ ((∃ a ∈ C.classes, auxDef_12637 a = 0) ∧ AuxNs2564 ζ y) ∧
      Submodule.span aux_sym_7787 (Set.range C.value) = Submodule.span aux_sym_7787 ((fun b l =>
        C.table l b) '' {b | C.auxDef_11207 b}) ∧
      (∀ u, (∀ l, ∑ μ, u μ * ∏ a, C.value (μ a) l = 0) ↔
        u ∈ Submodule.span aux_sym_7787 {Q | Q ∈ C.aux_sym_4531}) ∧
      (∀ l, auxDef_12637 l = 0 → ∀ i, C.value i l = C.origin i) ∧ C.aux_decl_507 K (2 * φ δ) ∧
        C.AuxStruct145 K (3 * φ δ) := by
  classical
  subst e
  have mul (q : ℕ) [q.AtLeastTwo] : φ (OfNat.ofNat q * δ) = OfNat.ofNat q * φ δ := by
    rw [map_mul, map_ofNat]
  have ne (q : ℕ) [q.AtLeastTwo] : OfNat.ofNat q * δ ≠ 0 := fun o =>
    mul_ne_zero (OfNat.ofNat_ne_zero q) ((map_ne_zero_iff φ h.injective).2 δ₀)
      ((mul q).symm.trans (o ▸ map_zero φ))
  have it (q : ℕ) [q.AtLeastTwo] : IsIntegral ℤ (φ (OfNat.ofNat q * δ)) :=
    mul q ▸ (isIntegral_natCast q).mul int
  have : NeZero (16 * k * aux_sym_608 g k) := ⟨by
    unfold aux_sym_608 auxDef_1742
    positivity⟩
  refine and_congr .rfl (and_congr ((aux_iff_lem_182 h.injective).trans (Eq.congr_right ?_))
    (and_congr ?_
    (and_congr (forall₃_congr fun _ _ _ => h.injective.eq_iff.symm) ?_)))
  · rw [← submodule_eq_lem_15]
    refine congrArg (Submodule.span aux_sym_7787 <| Set.range ·) (funext fun b => funext fun l => ?_)
    rw [Function.comp_apply, apply_ite φ, map_zero, ite_apply]
    exact ite_congr rfl (fun _ => rfl) fun _ => rfl
  · refine Iff.trans (by simp) ((card_sum_iff_lem h.injective (A := F)
      (A' := fun l μ => ∏ a, v (μ a) l)).trans ?_)
    simp only [aux_sym_2098, map_prod, Function.comp_apply, List.mem_ofFn']
    rfl
  simp only [h.aux_iff_lem_1256 aux_injective_lem_82 (ne _) (it _),
    h.iff_of_number_field_lem_7 hκ (ne _) (it _), mul,
    aux_iff_lem_671 φ fun _ => aux_iff_lem_133, aux_iff_lem_1747]
  simp only [aux_iff_lem_133, zero_add]
  refine ⟨fun ⟨a, b, d⟩ => ⟨⟨a, fun l x hx t e i i' => (d l x hx i i').1 t e⟩, fun l hl => ?_,
    fun l x hx t e i i' => (d l x hx i i').2 t e⟩, fun ⟨a, b⟩ => ⟨a.aux_sym_5199, ?_, fun l x hx i i' =>
      ⟨fun t e => a.fixed l x hx t e i i', fun t e => b.fixed l x hx t e i i'⟩⟩⟩
  · simpa only [aux_sym_2098, aux_eq_lem_13545 ζ y hl] using b
  · simpa only [aux_sym_2098,
      aux_eq_lem_13545 ζ y (l := (0 : auxDef_246 _ (16 * k * aux_sym_608 g k))) rfl] using
      b.aux_sym_5199 0 rfl

theorem AuxNs1139.valid (a : AuxNs1139 k ζ y Z κ δ c v o F) (k₀ : k ≠ 0) (nine : 9 ∣ k)
    (aux_sym_1762 : (∀ i, φ (o i) ∈ K) ∧ ∀ i μ, φ (F i μ) ∈ K) (aux_sym_6812 : ∀ z ∈ K,
      ringHomPrimeDef_8 ν z)
    (unit : ∀ (p : ℕ) [Fact p.Prime] (ι : aux_sym_7787 →+* PadicAlgCl p), ν < p → ‖ι (2 * φ δ)‖ = 1) :
    (aux_sym_2098 φ ζ y c v o F).AuxNs91 K ν ∧ (aux_sym_2098 φ ζ y c v o F).aux_decl_507 K (2 * φ δ) ∧
      (aux_sym_2098 φ ζ y c v o F).AuxStruct145 K (3 * φ δ) := by
  obtain ⟨⟨zero, null⟩, aux_sym_2770, kernel, origin, two, three⟩ := (submodule_sum_iff_lem_4 h hκ δ₀ int k₀ rfl).1 a
  refine ⟨⟨k₀, zero, null.aux_sym_6334 (aux_le_lem_4119 g (by omega)) (Dvd.dvd.mul_right (by
    omega) _)
    (dvd_mul_right _ _) h.injective, aux_sym_2770, kernel,
      ⟨aux_sym_1762.1, List.forall_mem_ofFn_iff.2 aux_sym_1762.2⟩,
    fun l hl => ⟨origin l hl, fun b b' e => congrArg φ ?_⟩, fun a b p _ ι hp =>
      two.aux_sym_5199 a b p ι (unit p ι hp),
    fun l a ha t e i i' p _ ι γ hp fr => two.fixed l a ha t e i i' p ι
      ⟨γ, fun z hz => aux_sym_6812 z hz p ι γ hp fr⟩ (unit p ι hp) fr⟩, two, three⟩
  rw [aux_eq_lem_13545 ζ y hl, auxDef_9145, auxDef_9145, e, smul_smul]
  congr 2
  rw [aux_sym_608, Nat.mul_div_cancel_left _ (by omega), eq_comm, Nat.div_eq_iff_eq_mul_right (by
    decide) ⟨_, by
    rw [show 16 * k = 8 * (2 * k) by omega, mul_assoc]⟩]
  ring

theorem aux_lem_2444 (null : AuxNs2564 ζ y) (valid : (aux_sym_2098 φ ζ y c v o F).AuxNs91 K ν)
    (two : (aux_sym_2098 φ ζ y c v o F).aux_decl_507 K (2 * φ δ))
      (three : (aux_sym_2098 φ ζ y c v o F).AuxStruct145 K (3 * φ δ)) :
    AuxNs1139 k ζ y Z κ δ c v o F := by
  exact (submodule_sum_iff_lem_4 h hκ δ₀ int valid.ne_zero rfl).2 ⟨⟨valid.zero_mem, null⟩, valid.aux_sym_2770,
    valid.kernel,
    fun l hl => (valid.zero l hl).1, two, three⟩

end AuxNs4304.AuxNs2639
