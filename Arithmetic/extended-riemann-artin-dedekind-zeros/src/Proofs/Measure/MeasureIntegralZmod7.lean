module

public import Proofs.Measure.MeasurableMeasureIntegrable98
public import Proofs.Measure.MeasureZmodPrimeNe2

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256
open aux_sym_10020 AuxNs355 AuxNs112 AuxNs5992
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime]

omit [Fact p.Prime] in
theorem aux_sym_4209.aux_lem_341 (γ : aux_sym_4209 (p := p)) {m : Measure ℝ} [IsFiniteMeasure m]
    (h : m (Set.Ico 1 (p : ℝ))ᶜ = 0) : MemLp (fun μ => (γ.1 μ : ℝ)) 2 m := by
  obtain ⟨C, hC⟩ := γ.2.2
  have on : ∀ᵐ μ ∂m, μ ∈ Set.Ico (1 : ℝ) p := h
  exact .of_bound γ.2.1.coe_nnreal_real.aestronglyMeasurable C
    (on.mono fun μ hμ => by rw [Real.norm_eq_abs, NNReal.abs_eq]; exact hC ⟨μ, hμ, rfl⟩)

variable {M : aux_sym_3844.{0} K} {a : AuxStruct247 (AuxNs6406 p) M}
theorem AuxNs112.AuxNs415.dist_eq_lem_58 {X Y : AuxNs112 a} (h : AuxNs415 X Y) (s) :
    dist (X.aux_sym_9018 s) (Y.aux_sym_9018 s) ^ 2 = dist (X.f 0) (Y.f 0) ^ 2 / 2 := by
  simp only [dist_lem, aux_eq_lem_3986, h.aux_eq_lem_4255]; ring

namespace AuxNs6157
variable [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] {X : AuxNs112 a}
  (B : AuxNs6157 X)
def zmodDef_62 (γ γ' : aux_sym_4209 (p := p)) (s t : OnePoint (ZMod p)) : M.F :=
  (B.aux_sym_8338 γ).aux_sym_9018 s ⊞₂ (B.aux_sym_8338 γ').aux_sym_9018 t
variable {s t u : OnePoint (ZMod p)}
theorem aux_eq_lem_8614 (γ δ : aux_sym_4209) (s) :
    (B.aux_sym_8338 (γ.add δ)).aux_sym_9018 s = (B.aux_sym_8338 γ).aux_sym_9018 s ⊞₂ (B.aux_sym_8338 δ).aux_sym_9018 s :=
  (B.add γ δ (γ.add δ) fun _ => rfl).aux_sym_9018 s
theorem eq_of_nnreal_lem_429 (c : ℝ≥0) (γ : aux_sym_4209) (s) : (B.aux_sym_8338 (γ.smul c)).aux_sym_9018 s = c • (B.aux_sym_8338 γ).aux_sym_9018 s :=
  ((B.smul c γ (γ.smul c) fun _ => rfl).aux_sym_9018 s).trans (AuxNs112.eq_of_nnreal_lem_429 c _ s)
theorem aux_sym_9782 (γ : aux_sym_4209) (s t) : B.zmodDef_62 γ (.const 0) s t = (B.aux_sym_8338 γ).aux_sym_9018 s := by
  simp only [zmodDef_62, (B.of_nnreal_lem_358 0).aux_sym_9018 t, AuxNs112.eq_of_nnreal_lem_429, aux_sym_10020.nnreal_eq_zero_lem_2, aux_sym_4274]
theorem aux_sym_3293 (γ γ' : aux_sym_4209) (s t) : B.zmodDef_62 γ' γ s t = B.zmodDef_62 γ γ' t s := aux_sym_7494 _ _
theorem aux_sym_1191 (c : ℝ≥0) (γ γ' : aux_sym_4209) (s t) :
    B.zmodDef_62 (γ.smul c) (γ'.smul c) s t = c • B.zmodDef_62 γ γ' s t := by
  simp only [zmodDef_62, eq_of_nnreal_lem_429, aux_sym_7451]
theorem aux_eq_lem_4750 (h : s ≠ t) (γ γ' δ δ' : aux_sym_4209) :
    B.zmodDef_62 (γ.add δ) (γ'.add δ') s t = B.zmodDef_62 γ γ' s t ⊞₂ B.zmodDef_62 δ δ' s t := by
  have c := B.aux_sym_258
  simp only [zmodDef_62, aux_eq_lem_8614]
  exact aux_sym_5591.aux_eq_lem_10110 ((B.aux_sym_8338 δ).aux_lem_15396 h) ((B.aux_sym_8338 δ').aux_lem_15396 h.symm) (aux_lem_21263 (c γ δ) h)
    (aux_lem_30185 (c γ' δ) h) (aux_lem_30185 (c γ δ') h.symm) (aux_lem_21263 (c γ' δ') h.symm)
    (aux_lem_30185 (c δ δ') h.symm)
private theorem aux_eq_lem_4946 (h : s ≠ t) (γ γ' δ' : aux_sym_4209) :
    B.zmodDef_62 γ γ' s t ⊞₂ ((B.aux_sym_8338 δ').aux_sym_9018 s ⊞₂ (B.aux_sym_8338 γ').aux_sym_9018 s) = (B.aux_sym_8338 (γ.add δ')).aux_sym_9018 s := by
  have c := B.aux_sym_258
  rw [aux_eq_lem_8614, zmodDef_62]
  exact aux_sym_5591.aux_eq_lem_14498 ((B.aux_sym_8338 γ').aux_lem_15396 h.symm) (aux_lem_30185 (c γ γ') h.symm)
    (aux_lem_30185 (c δ' γ') h.symm)
theorem integral_dist_lem (h : s ≠ t) (γ γ' δ δ' : aux_sym_4209) : dist (B.zmodDef_62 γ γ' s t) (B.zmodDef_62 δ δ' s t) ^ 2 =
    (∫ μ, ((γ.1 μ - γ'.1 μ : ℝ) - (δ.1 μ - δ'.1 μ : ℝ)) ^ 2 ∂B.m) / 2 := by
  set N := B.aux_sym_8338 (δ'.add γ')
  have aux_sym_2786 := N.aux_lem_15396 h
  have par : ∀ η η', aux_sym_5591 (N.aux_sym_9018 s) (N.aux_sym_9018 t) (B.zmodDef_62 η η' s t) := fun η η' =>
    aux_sym_5591.box aux_sym_2786 (aux_lem_21263 (B.aux_sym_258 _ _) h) (aux_lem_30185 (B.aux_sym_258 _ _) h)
  have e := aux_sym_5591.dist_lem_19 aux_sym_2786 (par γ γ') (par δ δ')
  rw [aux_eq_lem_8614, B.aux_eq_lem_4946 h, aux_sym_7494 ((B.aux_sym_8338 δ').aux_sym_9018 s), B.aux_eq_lem_4946 h] at e
  rw [← e, (B.aux_sym_258 _ _).dist_eq_lem_58, (B.aux_sym_4449 _ _).1]
  congr 2 with μ
  simp only [aux_sym_4209.add, NNReal.coe_add]
  ring
theorem dist_lt_of_measure_integral_lem (h : s ≠ t) {m : Measure ℝ} [IsFiniteMeasure m]
    (hm : m (Set.Ico 1 (p : ℝ))ᶜ = 0) (le : B.m ≤ m) {γ γ' δ δ' : aux_sym_4209} {ε : ℝ} (hε : 0 < ε)
    (aux_sym_3679 : ∫ μ, ((γ.1 μ - γ'.1 μ : ℝ) - (δ.1 μ - δ'.1 μ : ℝ)) ^ 2 ∂m < ε ^ 2) :
    dist (B.zmodDef_62 γ γ' s t) (B.zmodDef_62 δ δ' s t) < ε := by
  have int := (((γ.aux_lem_341 hm).sub (γ'.aux_lem_341 hm)).sub ((δ.aux_lem_341 hm).sub (δ'.aux_lem_341 hm))).integrable_sq
  have mono := integral_mono_measure le (.of_forall fun _ => sq_nonneg _) int
  simp only [Pi.sub_apply] at mono
  exact (pow_lt_pow_iff_left₀ dist_nonneg hε.le two_ne_zero).1
    (by rw [B.integral_dist_lem h]; linarith [sq_nonneg ε])
theorem aux_eq_lem_16511 (h : s ≠ t) {γ γ' δ δ' : aux_sym_4209} (e : ∀ μ, γ.1 μ + δ'.1 μ = δ.1 μ + γ'.1 μ) :
    B.zmodDef_62 γ γ' s t = B.zmodDef_62 δ δ' s t := by
  rw [← dist_eq_zero, ← pow_eq_zero_iff two_ne_zero, B.integral_dist_lem h, div_eq_zero_iff]
  refine .inl (integral_eq_zero_of_ae (.of_forall fun μ => ?_))
  have : (γ.1 μ + δ'.1 μ : ℝ) = δ.1 μ + γ'.1 μ := by exact_mod_cast e μ
  simp only [Pi.zero_apply, pow_eq_zero_iff two_ne_zero]
  linarith
theorem nnreal_eq_lem_62 (hst : s ≠ t) (aux_sym_10045 : s ≠ u) (htu : t ≠ u) (γ γ' : aux_sym_4209) :
    B.zmodDef_62 γ γ' s t ⊞₂ B.zmodDef_62 γ γ' s u = (2 : ℝ≥0) • (B.aux_sym_8338 (γ.aux_decl_180 γ')).aux_sym_9018 s := by
  set P := B.aux_sym_8338 (γ.aux_decl_180 γ')
  set N := B.aux_sym_8338 (γ'.aux_decl_180 γ)
  have e : ∀ μ, γ.1 μ + (γ'.aux_decl_180 γ).1 μ = (γ.aux_decl_180 γ').1 μ + γ'.1 μ := fun μ =>
    add_tsub_eq_max.trans tsub_add_eq_max.symm
  have aux_sym_8686 : aux_sym_1324 P N = 0 := by
    rw [B.aux_sym_4277]
    refine integral_eq_zero_of_ae (.of_forall fun μ => ?_)
    change ((γ.1 μ - γ'.1 μ : ℝ≥0) : ℝ) * (γ'.1 μ - γ.1 μ : ℝ≥0) = 0
    rcases le_total (γ.1 μ) (γ'.1 μ) with le | le <;> simp [tsub_eq_zero_of_le le]
  have par : aux_sym_5591 (N.aux_sym_9018 t) (N.aux_sym_9018 u) (P.aux_sym_9018 s) := by
    show aux_sym_6129 _ _ + aux_sym_6129 _ _ = 0
    rw [(B.aux_sym_258 _ _).aux_eq_zero_lem_183 aux_sym_8686, (B.aux_sym_258 _ _).aux_eq_zero_lem_183 aux_sym_8686, add_zero]
  rw [B.aux_eq_lem_16511 hst e, B.aux_eq_lem_16511 aux_sym_10045 e, zmodDef_62, zmodDef_62,
    aux_sym_5591.aux_eq_lem_14498 (N.aux_lem_15396 htu) par par, ← one_add_one_eq_two, ← aux_sym_2792,
    _root_.one_smul]
end AuxNs6157

end aux_sym_4249.aux_sym_1256
