module

public import Proofs.Measure.MeasurableMeasureIntegrable20
public import Proofs.Measure.MeasureZmodPrimeNe

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256
open aux_sym_10020 AuxNs355 AuxNs112 AuxNs5992
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime]

omit [Fact p.Prime] in
theorem aux_sym_4209.aux_lem_341 (γ : aux_sym_4209 (p := p)) {m : Measure ℝ} [IsFiniteMeasure m] (h : m (Set.Ico 1 (p : ℝ))ᶜ = 0) :
    MemLp (fun μ => (γ.1 μ : ℝ)) 2 m := by
  obtain ⟨C, hC⟩ := γ.2.2
  refine MemLp.of_bound γ.2.1.coe_nnreal_real.aestronglyMeasurable C (mem_of_superset h fun μ hμ => ?_)
  simpa using hC ⟨μ, hμ, rfl⟩

variable {M : aux_sym_3844.{0} K} {a : AuxStruct247 (AuxNs6406 p) M}
theorem AuxNs112.AuxNs415.dist_eq_lem_58 {X Y : AuxNs112 a} (h : AuxNs415 X Y) (s) :
    dist (X.aux_sym_9018 s) (Y.aux_sym_9018 s) ^ 2 = dist (X.f 0) (Y.f 0) ^ 2 / 2 := by
  rw [dist_lem, dist_lem, aux_eq_lem_3986, aux_eq_lem_3986, h.aux_eq_lem_4255]
  ring

namespace AuxNs6157
variable [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] {X : AuxNs112 a} (B : AuxNs6157 X)
def zmodDef_62 (γ γ' : aux_sym_4209 (p := p)) (s t : OnePoint (ZMod p)) : M.F := (B.aux_sym_8338 γ).aux_sym_9018 s ⊞₂ (B.aux_sym_8338 γ').aux_sym_9018 t
variable {s t u : OnePoint (ZMod p)}
theorem aux_eq_lem_8614 (γ δ : aux_sym_4209) (s) : (B.aux_sym_8338 (γ.add δ)).aux_sym_9018 s = (B.aux_sym_8338 γ).aux_sym_9018 s ⊞₂ (B.aux_sym_8338 δ).aux_sym_9018 s :=
  (B.add γ δ _ fun _ => rfl).aux_sym_9018 s
theorem eq_of_nnreal_lem_429 (c : ℝ≥0) (γ : aux_sym_4209) (s) : (B.aux_sym_8338 (γ.smul c)).aux_sym_9018 s = c • (B.aux_sym_8338 γ).aux_sym_9018 s := by
  rw [(B.smul c γ _ fun _ => rfl).aux_sym_9018, AuxNs112.eq_of_nnreal_lem_429]
theorem aux_sym_9782 (γ : aux_sym_4209) (s t) : B.zmodDef_62 γ (.const 0) s t = (B.aux_sym_8338 γ).aux_sym_9018 s := by
  rw [zmodDef_62, (B.of_nnreal_lem_358 0).aux_sym_9018, AuxNs112.eq_of_nnreal_lem_429, aux_sym_10020.nnreal_eq_zero_lem_2, aux_sym_4274]
theorem aux_sym_3293 (γ γ' : aux_sym_4209) (s t) : B.zmodDef_62 γ' γ s t = B.zmodDef_62 γ γ' t s := aux_sym_7494 _ _
theorem aux_sym_1191 (c : ℝ≥0) (γ γ' : aux_sym_4209) (s t) : B.zmodDef_62 (γ.smul c) (γ'.smul c) s t = c • B.zmodDef_62 γ γ' s t := by
  rw [zmodDef_62, eq_of_nnreal_lem_429, eq_of_nnreal_lem_429, ← aux_sym_7451, zmodDef_62]
theorem aux_eq_lem_4750 (h : s ≠ t) (γ γ' δ δ' : aux_sym_4209) :
    B.zmodDef_62 (γ.add δ) (γ'.add δ') s t = B.zmodDef_62 γ γ' s t ⊞₂ B.zmodDef_62 δ δ' s t := by
  rw [zmodDef_62, aux_eq_lem_8614, aux_eq_lem_8614, aux_sym_5591.aux_eq_lem_10110 ((B.aux_sym_8338 δ).aux_lem_15396 h) ((B.aux_sym_8338 δ').aux_lem_15396 h.symm)
    (aux_lem_21263 (B.aux_sym_258 _ _) h) (aux_lem_30185 (B.aux_sym_258 _ _) h) (aux_lem_30185 (B.aux_sym_258 _ _) h.symm)
    (aux_lem_21263 (B.aux_sym_258 _ _) h.symm) (aux_lem_30185 (B.aux_sym_258 _ _) h.symm), zmodDef_62, zmodDef_62]
private theorem aux_eq_lem_4946 (h : s ≠ t) (γ γ' δ' : aux_sym_4209) :
    B.zmodDef_62 γ γ' s t ⊞₂ ((B.aux_sym_8338 δ').aux_sym_9018 s ⊞₂ (B.aux_sym_8338 γ').aux_sym_9018 s) = (B.aux_sym_8338 (γ.add δ')).aux_sym_9018 s := by
  rw [zmodDef_62, aux_eq_lem_8614, aux_sym_5591.aux_eq_lem_14498 ((B.aux_sym_8338 γ').aux_lem_15396 h.symm) (aux_lem_30185 (B.aux_sym_258 _ _) h.symm)
    (aux_lem_30185 (B.aux_sym_258 _ _) h.symm)]
theorem integral_dist_lem (h : s ≠ t) (γ γ' δ δ' : aux_sym_4209) : dist (B.zmodDef_62 γ γ' s t) (B.zmodDef_62 δ δ' s t) ^ 2 =
    (∫ μ, ((γ.1 μ - γ'.1 μ : ℝ) - (δ.1 μ - δ'.1 μ : ℝ)) ^ 2 ∂B.m) / 2 := by
  have aux_sym_2786 := (B.aux_sym_8338 (δ'.add γ')).aux_lem_15396 h
  have par : ∀ η η', aux_sym_5591 ((B.aux_sym_8338 (δ'.add γ')).aux_sym_9018 s) ((B.aux_sym_8338 (δ'.add γ')).aux_sym_9018 t) (B.zmodDef_62 η η' s t) :=
    fun η η' => aux_sym_5591.box aux_sym_2786 (aux_lem_21263 (B.aux_sym_258 _ _) h) (aux_lem_30185 (B.aux_sym_258 _ _) h)
  rw [← aux_sym_5591.dist_lem_19 aux_sym_2786 (par γ γ') (par δ δ'), aux_eq_lem_8614, B.aux_eq_lem_4946 h, aux_sym_7494 ((B.aux_sym_8338 δ').aux_sym_9018 s),
    B.aux_eq_lem_4946 h, (B.aux_sym_258 _ _).dist_eq_lem_58, (B.aux_sym_4449 _ _).1]
  congr 2 with μ
  simp only [aux_sym_4209.add, NNReal.coe_add]
  ring
theorem dist_lt_of_measure_integral_lem (h : s ≠ t) {m : Measure ℝ} [IsFiniteMeasure m] (hm : m (Set.Ico 1 (p : ℝ))ᶜ = 0) (le : B.m ≤ m)
    {γ γ' δ δ' : aux_sym_4209} {ε : ℝ} (hε : 0 < ε)
    (aux_sym_3679 : ∫ μ, ((γ.1 μ - γ'.1 μ : ℝ) - (δ.1 μ - δ'.1 μ : ℝ)) ^ 2 ∂m < ε ^ 2) :
    dist (B.zmodDef_62 γ γ' s t) (B.zmodDef_62 δ δ' s t) < ε := by
  have mono := integral_mono_measure le (.of_forall fun _ => sq_nonneg _)
    (((γ.aux_lem_341 hm).sub (γ'.aux_lem_341 hm)).sub ((δ.aux_lem_341 hm).sub (δ'.aux_lem_341 hm))).integrable_sq
  refine lt_of_pow_lt_pow_left₀ 2 hε.le ?_
  rw [B.integral_dist_lem h]
  exact (div_lt_iff₀ two_pos).2 ((mono.trans_lt aux_sym_3679).trans (by nlinarith [sq_pos_of_pos hε]))
theorem aux_eq_lem_16511 (h : s ≠ t) {γ γ' δ δ' : aux_sym_4209} (e : ∀ μ, γ.1 μ + δ'.1 μ = δ.1 μ + γ'.1 μ) :
    B.zmodDef_62 γ γ' s t = B.zmodDef_62 δ δ' s t := by
  have zero : ∀ μ, ((γ.1 μ - γ'.1 μ : ℝ) - (δ.1 μ - δ'.1 μ : ℝ)) ^ 2 = 0 := fun μ => by
    have : (γ.1 μ + δ'.1 μ : ℝ) = δ.1 μ + γ'.1 μ := by exact_mod_cast e μ
    exact pow_eq_zero_iff two_ne_zero |>.2 (by linarith)
  have := B.integral_dist_lem h γ γ' δ δ'
  simp only [zero, integral_zero, zero_div] at this
  exact dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)
theorem nnreal_eq_lem_62 (hst : s ≠ t) (aux_sym_10045 : s ≠ u) (htu : t ≠ u) (γ γ' : aux_sym_4209) :
    B.zmodDef_62 γ γ' s t ⊞₂ B.zmodDef_62 γ γ' s u = (2 : ℝ≥0) • (B.aux_sym_8338 (γ.aux_decl_180 γ')).aux_sym_9018 s := by
  have diff : ∀ μ, γ.1 μ + (γ'.aux_decl_180 γ).1 μ = (γ.aux_decl_180 γ').1 μ + γ'.1 μ := fun μ => by
    change γ.1 μ + (γ'.1 μ - γ.1 μ) = γ.1 μ - γ'.1 μ + γ'.1 μ
    rw [add_tsub_eq_max, tsub_add_eq_max]
  have aux_sym_8686 : aux_sym_1324 (B.aux_sym_8338 (γ.aux_decl_180 γ')) (B.aux_sym_8338 (γ'.aux_decl_180 γ)) = 0 := by
    rw [B.aux_sym_4277]
    refine integral_eq_zero_of_ae (.of_forall fun μ => ?_)
    change ((γ.1 μ - γ'.1 μ : ℝ≥0) : ℝ) * (γ'.1 μ - γ.1 μ : ℝ≥0) = 0
    rcases le_total (γ.1 μ) (γ'.1 μ) with le | le <;> simp [tsub_eq_zero_of_le le]
  have par : aux_sym_5591 ((B.aux_sym_8338 (γ'.aux_decl_180 γ)).aux_sym_9018 t) ((B.aux_sym_8338 (γ'.aux_decl_180 γ)).aux_sym_9018 u) ((B.aux_sym_8338 (γ.aux_decl_180 γ')).aux_sym_9018 s) := by
    rw [aux_sym_5591, (B.aux_sym_258 _ _).aux_eq_zero_lem_183 aux_sym_8686, (B.aux_sym_258 _ _).aux_eq_zero_lem_183 aux_sym_8686, add_zero]
  rw [B.aux_eq_lem_16511 hst diff, B.aux_eq_lem_16511 aux_sym_10045 diff, zmodDef_62, zmodDef_62,
    aux_sym_5591.aux_eq_lem_14498 ((B.aux_sym_8338 _).aux_lem_15396 htu) par par, ← one_add_one_eq_two, ← aux_sym_2792, _root_.one_smul]
end AuxNs6157

end aux_sym_4249.aux_sym_1256
