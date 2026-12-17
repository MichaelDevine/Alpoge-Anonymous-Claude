module

public import Proofs.Measure.MeasureAlgHomZmod5
import Proofs.Measure.MeasureZmodPrimeEq29
import Proofs.General.AuxLeLemmas161

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256
open aux_sym_10020 AuxNs355

def aux_sym_4209 {p : ℕ} : Type := {γ : ℝ → ℝ≥0 // Measurable γ ∧ BddAbove (γ '' Set.Ico 1 p)}
namespace aux_sym_4209
variable {p : ℕ}
private theorem aux_decl_379 {f : ℝ → ℝ≥0} (C : ℝ≥0) (h : ∀ μ ∈ Set.Ico (1 : ℝ) p, f μ ≤ C) :
    BddAbove (f '' Set.Ico 1 p) := ⟨C, by rintro _ ⟨μ, hμ, rfl⟩; exact h μ hμ⟩
private theorem bound (γ : aux_sym_4209 (p := p)) : ∃ C, ∀ μ ∈ Set.Ico (1 : ℝ) p, γ.1 μ ≤ C :=
  γ.2.2.imp fun _ hC μ hμ => hC ⟨μ, hμ, rfl⟩
theorem measurable_of_nnreal_lem_2 (c : ℝ≥0) :
    Measurable (fun _ : ℝ => c) ∧ BddAbove ((fun _ : ℝ => c) '' Set.Ico 1 p) :=
  ⟨measurable_const, aux_decl_379 c fun _ _ => le_rfl⟩
def const (c : ℝ≥0) : aux_sym_4209 (p := p) := ⟨fun _ => c, measurable_of_nnreal_lem_2 c⟩
theorem measurable_lem_149 (γ γ' : aux_sym_4209 (p := p)) : Measurable (fun μ => γ.1 μ + γ'.1 μ) ∧
    BddAbove ((fun μ => γ.1 μ + γ'.1 μ) '' Set.Ico 1 p) := by
  obtain ⟨C, hC⟩ := bound γ
  obtain ⟨C', hC'⟩ := bound γ'
  exact ⟨γ.2.1.add γ'.2.1, aux_decl_379 (C + C') fun μ hμ => add_le_add (hC μ hμ) (hC' μ hμ)⟩
def add (γ γ' : aux_sym_4209 (p := p)) : aux_sym_4209 (p := p) := ⟨_, measurable_lem_149 γ γ'⟩
theorem of_nnreal_lem_173 (c : ℝ≥0) (γ : aux_sym_4209 (p := p)) : Measurable (fun μ => c * γ.1 μ) ∧
    BddAbove ((fun μ => c * γ.1 μ) '' Set.Ico 1 p) := by
  obtain ⟨C, hC⟩ := bound γ
  exact ⟨γ.2.1.const_mul c, aux_decl_379 (c * C) fun μ hμ =>
    mul_le_mul_of_nonneg_left (hC μ hμ) (by positivity)⟩
def smul (c : ℝ≥0) (γ : aux_sym_4209 (p := p)) : aux_sym_4209 (p := p) := ⟨_, of_nnreal_lem_173 c γ⟩
theorem measurable_lem_103 (γ γ' : aux_sym_4209 (p := p)) : Measurable (fun μ => γ.1 μ - γ'.1 μ) ∧
    BddAbove ((fun μ => γ.1 μ - γ'.1 μ) '' Set.Ico 1 p) := by
  obtain ⟨C, hC⟩ := bound γ
  exact ⟨γ.2.1.sub γ'.2.1, aux_decl_379 C fun μ hμ => tsub_le_self.trans (hC μ hμ)⟩
def aux_decl_180 (γ γ' : aux_sym_4209 (p := p)) : aux_sym_4209 (p := p) := ⟨_, measurable_lem_103 γ γ'⟩
def auxDef_10748 (p : ℕ) (t μ : ℝ) : ℝ := if t = 0 then 0 else μ * (p : ℝ) ^ ⌈Real.logb p (t / μ)⌉
theorem measurable_of_prime_lem [Fact p.Prime] (γ : aux_sym_4209 (p := p)) :
    Measurable (fun μ => (auxDef_10748 p (γ.1 μ) μ).toNNReal) ∧
    BddAbove ((fun μ => (auxDef_10748 p (γ.1 μ) μ).toNNReal) '' Set.Ico 1 p) := by
  obtain ⟨C, hC⟩ := bound γ
  have hγ := γ.2.1.coe_nnreal_real
  refine ⟨Measurable.real_toNNReal ?_, aux_decl_379 (p * C) fun μ hμ => Real.toNNReal_le_iff_le_coe.2 ?_⟩
  · unfold auxDef_10748 Real.logb
    exact Measurable.ite (hγ (measurableSet_singleton 0)) measurable_const (by fun_prop)
  unfold auxDef_10748
  split_ifs with h0
  · positivity
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have h := (AuxNs507.aux_sym_208 (μ := μ) hp ((NNReal.coe_nonneg _).lt_of_ne' h0) (by linarith [hμ.1])).2
  push_cast
  exact h.le.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hC μ hμ) (by positivity))
def aux_sym_145 [Fact p.Prime] (γ : aux_sym_4209 (p := p)) : aux_sym_4209 (p := p) := ⟨_, measurable_of_prime_lem γ⟩
def auxDef_13334 [Fact p.Prime] (γ : aux_sym_4209 (p := p)) : aux_sym_4209 (p := p) := γ.aux_sym_145.aux_decl_180 (γ.smul ((p + 1) / 2))
def primeDef_69 [Fact p.Prime] (γ : aux_sym_4209 (p := p)) : aux_sym_4209 (p := p) := (γ.smul ((p + 1) / 2)).aux_decl_180 γ.aux_sym_145
def measureIntegralDef_2 (γ : aux_sym_4209 (p := p)) (m : Measure ℝ) : ℝ :=
  ∫ μ, 2 * ((p + 1) * γ.1 μ / 2 - auxDef_10748 p (γ.1 μ) μ) ^ 2 ∂m
end aux_sym_4209
def measureNnrealDef (p : ℕ) (m : Measure ℝ) (l : ℝ≥0) : Prop := 0 < l ∧ m {μ | aux_sym_4209.auxDef_10748 p l μ = l} = 0
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable {M N : aux_sym_3844.{0} K} {a : AuxStruct247 (AuxNs6406 p) M} {b : AuxStruct247 (AuxNs6406 p) N}
structure AuxNs6157 (X : AuxNs112 a) where
  m : Measure ℝ
  fin : IsFiniteMeasure m
  supp : m (Set.Ico 1 (p : ℝ))ᶜ = 0
  aux_sym_8338 : aux_sym_4209 (p := p) → AuxNs112 a
  add : ∀ γ γ' h_step_32211 : aux_sym_4209, (∀ μ, h_step_32211.1 μ = γ.1 μ + γ'.1 μ) → (aux_sym_8338 γ).AuxNs3724 (aux_sym_8338 γ') (aux_sym_8338 h_step_32211)
  smul : ∀ (c : ℝ≥0) (γ γ' : aux_sym_4209), (∀ μ, γ'.1 μ = c * γ.1 μ) → (aux_sym_8338 γ').Eqv (c • aux_sym_8338 γ)
  aux_sym_4277 : ∀ γ γ', (aux_sym_8338 γ).aux_sym_1324 (aux_sym_8338 γ') = ∫ μ, (γ.1 μ * γ'.1 μ : ℝ) ∂m
  one : (aux_sym_8338 (.const 1)).Eqv X
  indicator_fld : ∀ (I : Set ℝ) (γ : aux_sym_4209), (∀ μ, γ.1 μ = I.indicator Real.toNNReal μ) →
    (aux_sym_8338 γ).AuxNs5483
namespace AuxNs6157
open AuxNs112 AuxNs4545
variable {X : AuxNs112 a} (B : AuxNs6157 X)
theorem aux_sym_258 (γ γ') : AuxNs415 (B.aux_sym_8338 γ) (B.aux_sym_8338 γ') := (B.add γ γ' (.add γ γ') fun _ => rfl).1
theorem of_nnreal_lem_358 (l : ℝ≥0) : (B.aux_sym_8338 (.const l)).Eqv (l • X) :=
  aux_lem_4045 (B.smul l (.const 1) (.const l) fun _ => (mul_one l).symm) (of_nnreal_lem_157 B.one l)
theorem aux_mem_lem_1392 : ∀ᵐ μ ∂B.m, μ ∈ Set.Ico (1 : ℝ) p := ae_iff.2 B.supp
theorem integral_eq_lem_106 {f g : ℝ → ℝ} (h : ∀ μ ∈ Set.Ico (1 : ℝ) p, f μ = g μ) :
    ∫ μ, f μ ∂B.m = ∫ μ, g μ ∂B.m := integral_congr_ae (B.aux_mem_lem_1392.mono h)
theorem aux_lem_341 (γ : aux_sym_4209 (p := p)) : MemLp (fun μ => (γ.1 μ : ℝ)) 2 B.m := by
  have := B.fin
  obtain ⟨C, hC⟩ := γ.2.2
  refine .of_bound γ.2.1.coe_nnreal_real.aestronglyMeasurable C (B.aux_mem_lem_1392.mono fun μ hμ => ?_)
  simpa using hC ⟨μ, hμ, rfl⟩
theorem aux_sym_75 (γ γ' : aux_sym_4209 (p := p)) :
    Integrable (fun μ => (γ.1 μ * γ'.1 μ : ℝ)) B.m :=
  (B.aux_lem_341 γ).integrable_mul (B.aux_lem_341 γ')
theorem integral_lem_4 (s t : ℝ) (γ γ' : aux_sym_4209 (p := p)) :
    ∫ μ, (s * γ.1 μ - t * γ'.1 μ : ℝ) ^ 2 ∂B.m =
    s ^ 2 * aux_sym_1324 (B.aux_sym_8338 γ) (B.aux_sym_8338 γ) + t ^ 2 * aux_sym_1324 (B.aux_sym_8338 γ') (B.aux_sym_8338 γ') -
      2 * s * t * aux_sym_1324 (B.aux_sym_8338 γ) (B.aux_sym_8338 γ') := by
  have i := fun γ γ' => (B.aux_sym_75 γ γ').const_mul
  simp only [B.aux_sym_4277, ← integral_const_mul]
  rw [← integral_add (i _ _ _) (i _ _ _), ← integral_sub _ (i _ _ _)]
  · congr 1 with μ
    ring
  exact (i _ _ _).add (i _ _ _)
theorem integral_lem_12 (γ γ' : aux_sym_4209 (p := p)) : ∫ μ, (γ.1 μ - γ'.1 μ : ℝ) ^ 2 ∂B.m =
    aux_sym_1324 (B.aux_sym_8338 γ) (B.aux_sym_8338 γ) + aux_sym_1324 (B.aux_sym_8338 γ') (B.aux_sym_8338 γ') - 2 * aux_sym_1324 (B.aux_sym_8338 γ) (B.aux_sym_8338 γ') := by
  simpa using B.integral_lem_4 1 1 γ γ'
theorem aux_sym_4449 (γ γ') :
    dist ((B.aux_sym_8338 γ).f 0) ((B.aux_sym_8338 γ').f 0) ^ 2 = ∫ μ, (γ.1 μ - γ'.1 μ : ℝ) ^ 2 ∂B.m ∧
    dist ((B.aux_sym_8338 γ).h 0) ((B.aux_sym_8338 γ').h 0) ^ 2 = ∫ μ, (γ.1 μ - γ'.1 μ : ℝ) ^ 2 ∂B.m := by
  rw [dist_eq_lem_158 (B.aux_sym_258 γ γ'), and_self, dist_eq_lem_143, B.integral_lem_12]
theorem aux_lem_1367 {γ γ' : aux_sym_4209} (h : γ.1 =ᵐ[B.m] γ'.1) : Eqv (B.aux_sym_8338 γ) (B.aux_sym_8338 γ') := by
  refine aux_lem_32579 (B.aux_sym_258 γ γ') (le_of_eq ?_)
  rw [← B.integral_lem_12]
  exact integral_eq_zero_of_ae (h.mono fun μ hμ => by simp [hμ])
theorem aux_lem_4160 {γ γ' h_step_32211 : aux_sym_4209} (h : ∀ μ ∈ Set.Ico (1 : ℝ) p, h_step_32211.1 μ = γ.1 μ + γ'.1 μ) :
    AuxNs3724 (B.aux_sym_8338 γ) (B.aux_sym_8338 γ') (B.aux_sym_8338 h_step_32211) :=
  aux_lem_2535 (B.add γ γ' (.add γ γ') fun _ => rfl) (aux_lem_25646 _) (aux_lem_25646 _)
    (B.aux_lem_1367 (B.aux_mem_lem_1392.mono fun μ hμ => (h μ hμ).symm))
theorem of_nnreal_lem_175 {c : ℝ≥0} {γ γ' : aux_sym_4209} (h : ∀ μ ∈ Set.Ico (1 : ℝ) p, γ'.1 μ = c * γ.1 μ) :
    Eqv (B.aux_sym_8338 γ') (c • B.aux_sym_8338 γ) :=
  aux_lem_4045 (B.aux_lem_1367 (γ' := γ.smul c) (B.aux_mem_lem_1392.mono h)) (B.smul c γ _ fun _ => rfl)
theorem aux_lem_59 {γ γ' : aux_sym_4209} (h : ∀ μ ∈ Set.Ico (1 : ℝ) p, γ.1 μ ≤ γ'.1 μ) :
    Le (B.aux_sym_8338 γ) (B.aux_sym_8338 γ') :=
  ⟨B.aux_sym_8338 (γ'.aux_decl_180 γ), B.aux_lem_4160 fun μ hμ => (add_tsub_cancel_of_le (h μ hμ)).symm⟩
def aux_sym_5807 (γ γ' : aux_sym_4209 (p := p)) (i : ℕ) : M.F := (B.aux_sym_8338 γ).f i ⊞₂ (B.aux_sym_8338 γ').h i
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
private theorem aux_lem_13704 {A C : AuxNs112 a} (h : AuxNs415 A C) (i : ℕ) :
    aux_sym_6129 (A.f i) (C.h i) = -aux_sym_1324 A C := by rw [h.aux_lem_32212 (aux_lem_23404 i) (aux_ne_zero_lem_5 i)]; simp
theorem aux_lem_14124 (γ γ' i) : aux_sym_6440.aux_sym_9799 (B.aux_sym_5807 γ γ' i) (B.aux_sym_5807 γ' γ i) := by
  have c := B.aux_sym_258 γ γ'
  have o := fun γ => (B.aux_sym_8338 γ).aux_sym_1109 (aux_lem_23404 i) (d := e p i) (by simp)
  rw [aux_sym_5807, aux_sym_5807, aux_sym_7494 ((B.aux_sym_8338 γ').f i)]
  have k := c.of_zmod_lem_89 (d := e p i) (aux_lem_23404 i) (by simp) (aux_ne_zero_lem_5 i) (.inr ⟨1, by simp⟩)
  have k' := c.of_zmod_lem_146 (d := e p i) (aux_lem_23404 i) (by simp) (aux_lem_23404 i) (.inr ⟨1, by simp⟩)
  exact (aux_lem_24100 (o γ').symm (o γ) ((o γ').symm.aux_iff_lem_232.1 k.symm)
    ((o γ').symm.aux_iff_lem_232.1 k'.symm)).1
theorem integral_eq_lem_35 (γ γ' i) : aux_sym_2804 (B.aux_sym_5807 γ γ' i) ^ 2 = ∫ μ, (γ.1 μ - γ'.1 μ : ℝ) ^ 2 ∂B.m := by
  have hf : aux_sym_2804 ((B.aux_sym_8338 γ).f i) = _ := (B.aux_sym_8338 γ).aux_sym_2657 (aux_ne_zero_lem_5 i)
  have hh : aux_sym_2804 ((B.aux_sym_8338 γ').h i) = _ := (B.aux_sym_8338 γ').aux_eq_lem_15784 (aux_lem_23404 i)
  rw [aux_sym_5807, aux_eq_lem_15214, hf, hh, aux_lem_13704 (B.aux_sym_258 γ γ'), ← aux_lem_31733, ← aux_lem_31733, B.integral_lem_12]
  ring
variable [IsAlgClosed K] (hM : M.aux_sym_127 = 1)
private def aux_sym_6637 {b : AuxStruct247 (AuxNs6406 p) N} (Φ : AuxNs112 a → AuxNs112 b)
    (eqv : ∀ {A C}, Eqv A C → Eqv (Φ A) (Φ C))
    (sum : ∀ {A C D}, AuxNs3724 A C D → AuxNs3724 (Φ A) (Φ C) (Φ D))
    (smul : ∀ (c : ℝ≥0) A, Φ (c • A) = c • Φ A)
    (aux_sym_881 : ∀ {A C}, AuxNs415 A C → aux_sym_1324 (Φ A) (Φ C) = aux_sym_1324 A C)
    (aux_sym_4357 : ∀ {A}, A.AuxNs5483 → (Φ A).AuxNs5483) : AuxNs6157 (Φ X) where
  m := B.m
  fin := B.fin
  supp := B.supp
  aux_sym_8338 γ := Φ (B.aux_sym_8338 γ)
  add γ γ' h_step_32211 h := sum (B.add γ γ' h_step_32211 h)
  smul c γ γ' h := smul c _ ▸ eqv (B.smul c γ γ' h)
  aux_sym_4277 γ γ' := (aux_sym_881 (B.aux_sym_258 γ γ')).trans (B.aux_sym_4277 γ γ')
  one := eqv B.one
  indicator_fld I γ h := aux_sym_4357 (B.indicator_fld I γ h)
include hM in
theorem aux_lem_12589 (i : AuxNs651 a b) :
    ∃ B' : AuxNs6157 (X.aux_decl_668 i), B'.m = B.m ∧ ∀ γ, B'.aux_sym_8338 γ = (B.aux_sym_8338 γ).aux_decl_668 i :=
  ⟨B.aux_sym_6637 (·.aux_decl_668 i) (fun h => ⟨congrArg i.aux_sym_4638 h.1, congrArg i.aux_sym_4638 h.2⟩)
    (fun h => ⟨(aux_iff_lem_1316 i).2 h.1, (congrArg i.aux_sym_4638 h.2.1).trans (aux_sym_1736 _ _ _ _),
      (congrArg i.aux_sym_4638 h.2.2).trans (aux_sym_1736 _ _ _ _)⟩)
    (eq_of_nnreal_lem_521 i) (fun _ => aux_eq_lem_5471 i.hom (i.aux_sym_6360 Unit) _ _) (aux_iff_lem_1170 hM i).2,
    rfl, fun _ => rfl⟩
include hM in
theorem aux_lem_11435 :
    ∃ B' : AuxNs6157 X.aux_decl_343, B'.m = B.m ∧ ∀ γ, B'.aux_sym_8338 γ = (B.aux_sym_8338 γ).aux_decl_343 :=
  ⟨B.aux_sym_6637 (·.aux_decl_343) (fun h => ⟨by rw [aux_eq_lem_2885, aux_eq_lem_2885, h.2], by rw [aux_eq_lem_13608, aux_eq_lem_13608, h.1]⟩)
    (fun h => ⟨h.1.aux_decl_343, by rw [aux_eq_lem_2885, aux_eq_lem_2885, aux_eq_lem_2885, h.2.2],
      by rw [aux_eq_lem_13608, aux_eq_lem_13608, aux_eq_lem_13608, h.2.1]⟩)
    eq_of_nnreal_lem_296 (fun {A C} h => by
      show aux_sym_6129 (A.aux_decl_343.f 0) (C.aux_decl_343.f 0) = _
      rw [aux_eq_lem_2885, aux_eq_lem_2885]
      exact h.aux_eq_lem_5502 (aux_lem_23404 0))
    (AuxNs5483.aux_decl_343 hM), rfl, fun _ => rfl⟩
include hM in
theorem aux_lem_8555 (ι) :
    ∃ B' : AuxNs6157 (X.aux_sym_81 ι), B'.m = B.m ∧ ∀ γ, B'.aux_sym_8338 γ = (B.aux_sym_8338 γ).aux_sym_81 ι :=
  ⟨B.aux_sym_6637 (·.aux_sym_81 ι)
    (fun h => ⟨by rw [aux_eq_lem_13953, aux_eq_lem_13953]; exact h.F (aux_ne_zero_lem_5 (ι 0)),
      by rw [aux_eq_lem_2392, aux_eq_lem_2392]; exact h.H (aux_lem_23404 (ι 0))⟩)
    (fun h => ⟨h.1.aux_sym_81 ι, by rw [aux_eq_lem_13953, aux_eq_lem_13953, aux_eq_lem_13953]; exact h.F (aux_ne_zero_lem_5 (ι 0)),
      by rw [aux_eq_lem_2392, aux_eq_lem_2392, aux_eq_lem_2392]; exact h.H (aux_lem_23404 (ι 0))⟩)
    (fun c A => eq_of_nnreal_lem_31 c A ι)
    (fun {A C} h => by
      show aux_sym_6129 ((A.aux_sym_81 ι).f 0) ((C.aux_sym_81 ι).f 0) = _
      rw [aux_eq_lem_13953, aux_eq_lem_13953]
      exact h.aux_eq_lem_7142 (aux_ne_zero_lem_5 (ι 0)))
    (AuxNs5483.aux_sym_81 hM · ι), rfl, fun _ => rfl⟩
def map (i : AuxNs651 a b) : AuxNs6157 (X.aux_decl_668 i) := (B.aux_lem_12589 hM i).choose
def aux_decl_343 : AuxNs6157 X.aux_decl_343 := (B.aux_lem_11435 hM).choose
def aux_sym_81 (ι : ℕ ↪ ℕ) : AuxNs6157 (X.aux_sym_81 ι) := (B.aux_lem_8555 hM ι).choose
@[simp] theorem aux_eq_lem_11968 (i : AuxNs651 a b) : (B.map hM i).m = B.m := (B.aux_lem_12589 hM i).choose_spec.1
@[simp] theorem aux_eq_lem_7663 (i : AuxNs651 a b) (γ) : (B.map hM i).aux_sym_8338 γ = (B.aux_sym_8338 γ).aux_decl_668 i :=
  (B.aux_lem_12589 hM i).choose_spec.2 γ
@[simp] theorem aux_eq_lem_10602 : (B.aux_decl_343 hM).m = B.m := (B.aux_lem_11435 hM).choose_spec.1
@[simp] theorem aux_eq_lem_13704 (γ) : (B.aux_decl_343 hM).aux_sym_8338 γ = (B.aux_sym_8338 γ).aux_decl_343 :=
  (B.aux_lem_11435 hM).choose_spec.2 γ
@[simp] theorem aux_eq_lem_1124 (ι) : (B.aux_sym_81 hM ι).m = B.m := (B.aux_lem_8555 hM ι).choose_spec.1
@[simp] theorem aux_eq_lem_14303 (ι γ) : (B.aux_sym_81 hM ι).aux_sym_8338 γ = (B.aux_sym_8338 γ).aux_sym_81 ι :=
  (B.aux_lem_8555 hM ι).choose_spec.2 γ
end AuxNs6157
end aux_sym_4249.aux_sym_1256
