module

public import Proofs.Measure.MeasureIntegralMatrix9
public import Proofs.Measure.MeasureMatrixDetEq11
public import Proofs.Finset.FinsetSum29
import Proofs.General.EnnrealEq2

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
open aux_sym_10020 AuxNs355

def AuxNs5430 (f : Nat.Primes → ℝ≥0∞) : Prop :=
  ∑' ℓ : Nat.Primes, ENNReal.ofReal (Real.log ℓ) * f ℓ ≠ ∞

namespace AuxNs5430
variable {f g : Nat.Primes → ℝ≥0∞}

theorem aux_sym_256 : AuxNs5430 fun _ => 0 := by
  simp [AuxNs5430]
theorem mono (hg : AuxNs5430 g) (h : ∀ ℓ, f ℓ ≤ g ℓ) : AuxNs5430 f :=
  ne_top_of_le_ne_top hg (ENNReal.tsum_le_tsum fun ℓ => by gcongr; exact h ℓ)
theorem add (hf : AuxNs5430 f) (hg : AuxNs5430 g) : AuxNs5430 fun ℓ => f ℓ + g ℓ := by
  simp_all [AuxNs5430, mul_add, ENNReal.tsum_add]
theorem aux_lem_149 (hf : AuxNs5430 f) (ℓ : Nat.Primes) : f ℓ ≠ ∞ := fun h =>
  ENNReal.ne_top_of_tsum_ne_top hf ℓ (by
    rw [h, ENNReal.mul_top
      (ENNReal.ofReal_pos.2 (Real.log_pos (by exact_mod_cast ℓ.2.one_lt))).ne'])
theorem aux_lem_247 (hf : AuxNs5430 f) : Summable fun ℓ : Nat.Primes => Real.log ℓ * (f ℓ).toReal :=
  (ENNReal.summable_toReal hf).congr fun ℓ => by
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.log_natCast_nonneg _)]
theorem of_log_lem (hf : AuxNs5430 f) {w : Nat.Primes → ℝ} {c : ℝ}
    (hw : ∀ ℓ, |w ℓ| ≤ c * Real.log ℓ) :
    Summable fun ℓ => w ℓ * (f ℓ).toReal :=
  (hf.aux_lem_247.mul_left c).of_norm_bounded fun ℓ => by
    simpa [abs_mul, mul_assoc] using mul_le_mul_of_nonneg_right (hw ℓ) ENNReal.toReal_nonneg
end AuxNs5430

namespace aux_sym_279
variable {A : aux_sym_279}

variable (A) in
abbrev AuxNs6153 := A.M.Sub Unit × ∀ ℓ, (A.pl ℓ).T.toAuxStruct26.Sub Unit

instance : IsModularLattice A.AuxNs6153 where
  sup_inf_le_assoc_of_le {_} b {_} h :=
    ⟨IsModularLattice.sup_inf_le_assoc_of_le b.1 h.1,
      fun ℓ => IsModularLattice.sup_inf_le_assoc_of_le (b.2 ℓ) (h.2 ℓ)⟩

def aux_decl_669 (S : A.M.Sub Unit) : A.AuxNs6153 := (S, fun ℓ => A.aux_sym_2528 ℓ S)

namespace AuxNs6153
def aux_sym_294 (a : A.AuxNs6153) (ℓ : Nat.Primes) : ℝ≥0∞ := (A.pl ℓ).T.rel (A.aux_sym_2528 ℓ a.1) (a.2 ℓ)

structure aux_sym_8606 (a : A.AuxNs6153) : Prop where
  word : A.AuxNs457 a.1
  le : ∀ ℓ, a.2 ℓ ≤ A.aux_sym_2528 ℓ a.1
  fin : AuxNs5430 a.aux_sym_294

variable {a b : A.AuxNs6153}

theorem aux_eq_zero_lem_1004 (S : A.M.Sub Unit) (ℓ : Nat.Primes) : (aux_decl_669 S).aux_sym_294 ℓ = 0 :=
  (A.pl ℓ).T.aux_sym_7315 le_rfl

theorem aux_lem_28602 {S : A.M.Sub Unit} (h : A.AuxNs457 S) : (aux_decl_669 S).aux_sym_8606 :=
  ⟨h, fun _ => le_rfl, AuxNs5430.aux_sym_256.mono fun ℓ => (aux_eq_zero_lem_1004 S ℓ).le⟩

private theorem aux_le_lem_3515 (ℓ : Nat.Primes) :
    A.aux_sym_2528 ℓ a.1 ⊔ A.aux_sym_2528 ℓ b.1 ≤ A.aux_sym_2528 ℓ (a.1 ⊔ b.1) :=
  sup_le ((A.aux_sym_2528 ℓ).mono le_sup_left) ((A.aux_sym_2528 ℓ).mono le_sup_right)

theorem aux_lem_19269 (ha : a.aux_sym_8606) (hb : b.aux_sym_8606) (ℓ : Nat.Primes) :
    (a ⊔ b).aux_sym_294 ℓ + (a ⊓ b).aux_sym_294 ℓ =
      a.aux_sym_294 ℓ + b.aux_sym_294 ℓ + (A.pl ℓ).T.rel (A.aux_sym_2528 ℓ (a.1 ⊔ b.1)) (A.aux_sym_2528 ℓ a.1 ⊔ A.aux_sym_2528 ℓ b.1) := by
  show (A.pl ℓ).T.rel (A.aux_sym_2528 ℓ (a.1 ⊔ b.1)) (a.2 ℓ ⊔ b.2 ℓ) +
    (A.pl ℓ).T.rel (A.aux_sym_2528 ℓ (a.1 ⊓ b.1)) (a.2 ℓ ⊓ b.2 ℓ) = _
  rw [(A.pl ℓ).T.rel_add (sup_le_sup (ha.le ℓ) (hb.le ℓ)) (aux_le_lem_3515 ℓ), aux_eq_lem_9675, add_assoc,
    ← (A.pl ℓ).T.aux_eq_lem_11512 (ha.le ℓ) (hb.le ℓ)]
  exact add_comm _ _

variable (d : AuxNs273 A)
include d

theorem aux_lem_14886 (ha : a.aux_sym_8606) (hb : b.aux_sym_8606) :
    AuxNs5430 fun ℓ => (A.pl ℓ).T.rel (A.aux_sym_2528 ℓ (a.1 ⊔ b.1)) (A.aux_sym_2528 ℓ a.1 ⊔ A.aux_sym_2528 ℓ b.1) := by
  simpa [AuxNs5430, auxDef_10820, matrixEnnrealNnrealDef_2, aux_sym_9362, Matrix.fromCols_map, AuxStruct26.Sub.matrix_eq_lem_72, A.fld_2377] using
    d.summable (Matrix.fromCols 1 1 : Matrix Unit (Unit ⊕ Unit) ℤ) _ (aux_lem_33532 ha.word hb.word)

theorem aux_sym_8606.aux_decl_213 (ha : a.aux_sym_8606) (hb : b.aux_sym_8606) : (a ⊔ b).aux_sym_8606 :=
  ⟨aux_lem_28282 ha.word hb.word, fun ℓ => (sup_le_sup (ha.le ℓ) (hb.le ℓ)).trans (aux_le_lem_3515 ℓ),
    ((ha.fin.add hb.fin).add (aux_lem_14886 d ha hb)).mono fun ℓ =>
      le_self_add.trans_eq (aux_lem_19269 ha hb ℓ)⟩

theorem aux_sym_8606.aux_decl_208 (ha : a.aux_sym_8606) (hb : b.aux_sym_8606) : (a ⊓ b).aux_sym_8606 :=
  ⟨aux_lem_2807 ha.word hb.word,
    fun ℓ => (inf_le_inf (ha.le ℓ) (hb.le ℓ)).trans_eq (aux_eq_lem_9675 ℓ _ _).symm,
    ((ha.fin.add hb.fin).add (aux_lem_14886 d ha hb)).mono fun ℓ =>
      le_add_self.trans_eq (aux_lem_19269 ha hb ℓ)⟩

theorem sum_of_log_lem_4 (ha : a.aux_sym_8606) (hb : b.aux_sym_8606) {w : Nat.Primes → ℝ} {c : ℝ}
    (hw : ∀ ℓ, |w ℓ| ≤ c * Real.log ℓ) :
    ∑' ℓ, w ℓ * ((a ⊔ b).aux_sym_294 ℓ).toReal + ∑' ℓ, w ℓ * ((a ⊓ b).aux_sym_294 ℓ).toReal =
      ∑' ℓ, w ℓ * (a.aux_sym_294 ℓ).toReal + ∑' ℓ, w ℓ * (b.aux_sym_294 ℓ).toReal +
        ∑' ℓ, w ℓ * A.auxDef_9267 ℓ a.1 b.1 := by
  have hs := (ha.aux_decl_213 d hb).fin
  have hi := (ha.aux_decl_208 d hb).fin
  have hd := aux_lem_14886 d ha hb
  have hd' : Summable fun ℓ => w ℓ * A.auxDef_9267 ℓ a.1 b.1 := hd.of_log_lem hw
  refine ((hs.of_log_lem hw).hasSum.add (hi.of_log_lem hw).hasSum).unique ?_
  convert ((ha.fin.of_log_lem hw).hasSum.add (hb.fin.of_log_lem hw).hasSum).add hd'.hasSum
    using 1
  funext ℓ
  rw [← mul_add, ← ENNReal.toReal_add (hs.aux_lem_149 ℓ) (hi.aux_lem_149 ℓ), aux_lem_19269 ha hb ℓ,
    ENNReal.toReal_add (ENNReal.add_ne_top.2 ⟨ha.fin.aux_lem_149 ℓ, hb.fin.aux_lem_149 ℓ⟩) (hd.aux_lem_149 ℓ),
    ENNReal.toReal_add (ha.fin.aux_lem_149 ℓ) (hb.fin.aux_lem_149 ℓ), auxDef_9267]
  ring
end AuxNs6153

variable {r : ℕ} {Y Z : ℤ → A.M.Sub Unit}

theorem aux_eq_lem_13367 : aux_decl_669 (⊥ : A.M.Sub Unit) = ⊥ :=
  Prod.ext rfl (funext fun ℓ => aux_eq_lem_7196 ℓ)

theorem aux_mono_lem_7 : Monotone (aux_decl_669 : A.M.Sub Unit → A.AuxNs6153) := fun _ _ h =>
  ⟨h, fun ℓ => (A.aux_sym_2528 ℓ).mono h⟩

theorem aux_lem_4001 (hY : AuxNs278.aux_decl_987 r Y) : AuxNs278.aux_decl_987 r fun j => aux_decl_669 (Y j) :=
  ⟨aux_mono_lem_7.comp_antitone hY.anti, fun j => aux_mono_lem_7 (hY.top j),
    fun j hj => by rw [hY.bot j hj, aux_eq_lem_13367]⟩

def auxDef_12078 (r : ℕ) (Y Z : ℤ → A.M.Sub Unit) (i : ℤ) : A.AuxNs6153 :=
  AuxNs278.conv r (fun j => aux_decl_669 (Y j)) (fun j => aux_decl_669 (Z j)) i

theorem aux_eq_lem_1751 (i : ℤ) : (auxDef_12078 r Y Z i).1 = AuxNs278.conv r Y Z i :=
  Finset.apply_sup_eq_sup_comp Prod.fst (fun _ _ => rfl) rfl

theorem finset_eq_lem_117 (i : ℤ) (ℓ : Nat.Primes) :
    (auxDef_12078 r Y Z i).2 ℓ = (Finset.Icc (-(r : ℤ)) r).sup fun j => A.aux_sym_2528 ℓ (Y j ⊓ Z (i - j)) := by
  rw [auxDef_12078, AuxNs278.conv,
    Finset.apply_sup_eq_sup_comp (fun a : A.AuxNs6153 => a.2 ℓ) (fun _ _ => rfl) rfl]
  simp only [Function.comp_def, aux_eq_lem_9675]
  rfl

theorem aux_lem_14852 (d : AuxNs273 A) (h : ∀ j, A.AuxNs457 (Y j) ∧ A.AuxNs457 (Z j)) (i : ℤ) :
    (auxDef_12078 r Y Z i).aux_sym_8606 := by
  unfold auxDef_12078 AuxNs278.conv
  exact Finset.sup_induction (by rw [← aux_eq_lem_13367]; exact AuxNs6153.aux_lem_28602 aux_sym_9692)
    (fun _ h₁ _ h₂ => h₁.aux_decl_213 d h₂)
    fun j _ => (AuxNs6153.aux_lem_28602 (h j).1).aux_decl_208 d (AuxNs6153.aux_lem_28602 (h (i - j)).2)

theorem finset_sum_le_of_log_lem (d : AuxNs273 A) (hY : AuxNs278.aux_decl_987 r Y) (aux_sym_5944 : AuxNs278.aux_decl_987 r Z) {q : ℕ}
    (hq : 2 * r ≤ 2 ^ q) (h0 : Y (-r) = Z (-r)) (h : ∀ j, A.AuxNs457 (Y j) ∧ A.AuxNs457 (Z j))
    (χ : A.M.Sub Unit → ℝ) (h₀ : χ ⊥ = 0) {w : Nat.Primes → ℝ} {c : ℝ}
    (hw : ∀ ℓ, |w ℓ| ≤ c * Real.log ℓ)
    {e : ℝ} (hχ : ∀ S S', A.AuxNs457 S → A.AuxNs457 S' →
      χ S + χ S' + ∑' ℓ, w ℓ * A.auxDef_9267 ℓ S S' - e ≤ χ (S ⊔ S') + χ (S ⊓ S')) :
    ∑ i ∈ Finset.Ioc (-(r : ℤ)) r, (χ (Y i) + χ (Z i)) +
        ∑ i ∈ Finset.Ioc (-(2 * r : ℤ)) (2 * r), ∑' ℓ, w ℓ * ((auxDef_12078 r Y Z i).aux_sym_294 ℓ).toReal -
          2 ^ q * (q + 1) * e ≤
      ∑ i ∈ Finset.Ioc (-(2 * r : ℤ)) (2 * r), χ (AuxNs278.conv r Y Z i) := by
  have h_step_34750 : ∀ S, χ (aux_decl_669 S).1 - ∑' ℓ, w ℓ * ((aux_decl_669 S).aux_sym_294 ℓ).toReal = χ S := fun S => by
    simp [AuxNs6153.aux_eq_zero_lem_1004]; rfl
  have key := AuxNs278.sum_le_lem_271 (aux_lem_4001 hY) (aux_lem_4001 aux_sym_5944) hq (congrArg aux_decl_669 h0)
    AuxNs6153.aux_sym_8606 (fun j => ⟨AuxNs6153.aux_lem_28602 (h j).1, AuxNs6153.aux_lem_28602 (h j).2⟩)
    (fun _ _ ha hb => ha.aux_decl_213 d hb) (fun _ _ ha hb => ha.aux_decl_208 d hb)
    (fun a => χ a.1 - ∑' ℓ, w ℓ * (a.aux_sym_294 ℓ).toReal) (by rw [← aux_eq_lem_13367, h_step_34750, h₀]) e
    fun a b ha hb => by
      simp only [Prod.fst_sup, Prod.fst_inf]
      linarith [AuxNs6153.sum_of_log_lem_4 d ha hb hw, hχ a.1 b.1 ha.word hb.word]
  have hc : ∀ i, AuxNs278.conv r (fun j => aux_decl_669 (Y j)) (fun j => aux_decl_669 (Z j)) i = auxDef_12078 r Y Z i :=
    fun _ => rfl
  simp only [h_step_34750, Finset.sum_sub_distrib, hc, aux_eq_lem_1751] at key
  linarith

end aux_sym_279
end aux_sym_4249
