module

public import Proofs.Measure.MeasurableMeasureSubmodule4
public import Proofs.Measure.MeasurePolyMatrixDefs3
import Proofs.Prime.PrimeFinsetEq

@[expose] public section

open MeasureTheory Filter Topology
noncomputable section
namespace aux_sym_4249.AuxNs4096.AuxNs2534
open aux_sym_10020 aux_sym_4249.aux_sym_1256
variable {K : Type} [Field K]

theorem finset_sum_eq_of_prime_lem_4 (p : ℕ) [Fact p.Prime] [CharP K p] (k : ℕ) {g : ℤ → K}
    (hg : Function.Periodic g (p ^ k : ℕ)) :
    ∃ co : ℕ → K, ∀ H, g H = ∑ i ∈ Finset.range (p ^ k), co i * auxDef_8940 K (-1) (-1) i H := by
  have hq : 0 < p ^ k := pow_pos (Fact.out : p.Prime).pos k
  let G : ℤ → K := fun r => g (-r - 1)
  refine ⟨fun i => (fwdDiff 1)^[i] G 0, fun H => ?_⟩
  have hq' : (0 : ℤ) < (p ^ k : ℕ) := by exact_mod_cast hq
  obtain ⟨r, hr⟩ := Int.eq_ofNat_of_zero_le (Int.emod_nonneg (-H - 1) hq'.ne')
  have hrq : r < p ^ k := by exact_mod_cast hr ▸ Int.emod_lt_of_pos (-H - 1) hq'
  have hH : -H - 1 = r + (-H - 1) / (p ^ k : ℕ) * (p ^ k : ℕ) := by rw [← hr, Int.emod_add_ediv_mul]
  have h₁ : g H = G r := by
    rw [← hg.int_mul ((-H - 1) / (p ^ k : ℕ)) H]
    congr 1
    simp only [Int.cast_id]
    omega
  have h₂ : ∀ i ∈ Finset.range (p ^ k), auxDef_8940 K (-1) (-1) i H = r.choose i := by
    intro i hi
    have aux_sym_5201 : Function.Periodic (fun m : ℤ => ((Ring.choose m i : ℤ) : K)) (p ^ k : ℕ) :=
      fun m => AuxNs1007.aux_eq_lem_12522 K p m (Finset.mem_range.1 hi)
    have := aux_sym_5201.int_mul ((-H - 1) / (p ^ k : ℕ)) r
    simp only [Int.cast_id] at this
    rw [auxDef_8940, show -1 * H + -1 = -H - 1 by ring, hH, this, Ring.choose_natCast, Int.cast_natCast]
  have h₃ := shift_eq_sum_fwdDiff_iter 1 G r 0
  rw [zero_add, nsmul_one] at h₃
  rw [h₁, h₃, Finset.sum_subset (Finset.range_subset_range.2 hrq) fun i _ hi => by
    rw [Nat.choose_eq_zero_of_lt (by simpa using hi), zero_smul]]
  exact Finset.sum_congr rfl fun i hi => by rw [h₂ i hi, nsmul_eq_mul, mul_comm]

variable {p : ℕ}

theorem aux_eq_lem_12300 (hp : p ≠ 0) (j l : ℕ) (a : ℝ) : auxDef_820 p j a = auxDef_820 p (j + l) a / (p ^ l : ℕ) := by
  have : (p : ℝ) ≠ 0 := by exact_mod_cast hp
  rw [auxDef_820, auxDef_820, ← Int.floor_div_natCast]
  congr 1
  push_cast
  field_simp
  ring

def auxDef_4098 (K : Type) (p D : ℕ) : Set (ℝ → K) :=
  {f | ∃ (k : ℕ) (g : ℤ → K), Function.Periodic g (p ^ k : ℕ) ∧ f = g ∘ auxDef_820 p (D + k)}

theorem aux_lem_13266 {β : Type} (hp : p ≠ 0) {k : ℕ} (l : ℕ) {g : ℤ → β} (hg : Function.Periodic g (p ^ k : ℕ)) :
    Function.Periodic (fun n : ℤ => g (n / (p ^ l : ℕ))) (p ^ (k + l) : ℕ) := by
  intro n
  have h : ((p ^ l : ℕ) : ℤ) ≠ 0 := by exact_mod_cast pow_ne_zero l hp
  show g _ = g _
  rw [pow_add, Nat.cast_mul, Int.add_mul_ediv_right _ _ h, hg]

theorem aux_mem_lem_1493 (hp : p ≠ 0) (D : ℕ) : ∀ f ∈ auxDef_4098 K p D, ∀ f' ∈ auxDef_4098 K p D, f * f' ∈ auxDef_4098 K p D := by
  rintro _ ⟨k, g, hg, rfl⟩ _ ⟨l, g', hg', rfl⟩
  refine ⟨k + l, (fun n => g (n / (p ^ l : ℕ))) * fun n => g' (n / (p ^ k : ℕ)),
    (aux_lem_13266 hp l hg).mul (add_comm l k ▸ aux_lem_13266 hp k hg'), funext fun a => ?_⟩
  simp only [Pi.mul_apply, Function.comp_apply]
  rw [aux_eq_lem_12300 hp (D + k) l a, aux_eq_lem_12300 hp (D + l) k a, add_assoc, add_assoc, add_comm l k]

theorem aux_eq_lem_10244 (hp : p ≠ 0) (D k : ℕ) (a : ℝ) : auxDef_820 p (D + k) (aux_sym_27 p D a) = auxDef_820 p (D + k) a % (p ^ k : ℕ) := by
  have : (p : ℝ) ≠ 0 := by exact_mod_cast hp
  rw [Int.emod_def, ← aux_eq_lem_12300 hp, auxDef_820, auxDef_820, ← Int.floor_sub_intCast, aux_sym_27]
  congr 1
  push_cast
  field_simp
  ring

theorem tendsto_nhds_lem_136 (hp : 1 < p) (D : ℕ) (a : ℝ) :
    Tendsto (fun k => (auxDef_820 p (D + k) a : ℝ) / (p : ℝ) ^ (D + k)) atTop (𝓝 a) := by
  have hp' : (1 : ℝ) < p := by exact_mod_cast hp
  have hpos : ∀ k, (0 : ℝ) < (p : ℝ) ^ (D + k) := fun k => by positivity
  have h0 : Tendsto (fun k => a - 1 / (p : ℝ) ^ (D + k)) atTop (𝓝 (a - 0)) :=
    tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop
      ((tendsto_pow_atTop_atTop_of_one_lt hp').comp (tendsto_add_atTop_nat D |>.congr fun k => add_comm k D)))
  rw [sub_zero] at h0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le h0 tendsto_const_nhds (fun k => ?_) fun k => ?_
  · simp only
    rw [le_div_iff₀ (hpos k), sub_mul, one_div_mul_cancel (hpos k).ne']
    exact (Int.sub_one_lt_floor _).le
  · simp only
    rw [div_le_iff₀ (hpos k)]
    exact Int.floor_le _

theorem measurable_lem_136 (hp : 1 < p) (D : ℕ) :
    Measurable[.generateFrom (submoduleIndicatorDef (auxDef_4098 K p D))] (aux_sym_27 p D) := by
  refine @measurable_of_tendsto_metrizable ℝ ℝ (.generateFrom (submoduleIndicatorDef (auxDef_4098 K p D))) _ _ _ _
    (fun k a => (auxDef_820 p (D + k) (aux_sym_27 p D a) : ℝ) / (p : ℝ) ^ (D + k)) _ (fun k => ?_)
    (tendsto_pi_nhds.2 fun a => tendsto_nhds_lem_136 hp D _)
  refine measurable_of_indicator_lem fun T _ => ⟨k, fun n => T.indicator 1 (((n % (p ^ k : ℕ) : ℤ) : ℝ) / (p : ℝ) ^ (D + k)),
    fun n => by simp only [Int.add_emod_right], funext fun a => ?_⟩
  rw [Function.comp_apply, ← aux_eq_lem_10244 (by omega)]
  rfl

end aux_sym_4249.AuxNs4096.AuxNs2534
