import Proofs.NumberField.NumberFieldLogEnnreal6
import Proofs.General.EnnrealEq2

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs263.AuxNs2030
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 NumberField aux_sym_349 aux_sym_5167.aux_sym_10058 aux_sym_5167.aux_sym_10058.AuxNs4887

namespace AuxNs1382
variable {A : AuxStruct6}

theorem aux_eq_lem_9675 (ℓ : Nat.Primes) (S S' : A.M.Sub Unit) :
    A.B.aux_sym_2528 ℓ (S ⊓ S') = A.B.aux_sym_2528 ℓ S ⊓ A.B.aux_sym_2528 ℓ S' := by
  have h1 : aux_sym_9362 A.F (1 : Matrix Unit Unit ℤ) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
  simpa only [h1, AuxStruct26.Sub.aux_lem_27450] using A.B.aux_sym_4424 ℓ 1 S S'

theorem matrix_lem_74 (ℓ : Nat.Primes) (S S' : A.M.Sub Unit) :
    A.B.matrixEnnrealNnrealDef_2 ℓ (Matrix.fromCols (1 : Matrix Unit Unit ℤ) 1) (S.aux_sym_6126 S') =
      (A.aux_sym_68 ℓ).T.rel (A.B.aux_sym_2528 ℓ (S ⊔ S')) (A.B.aux_sym_2528 ℓ S ⊔ A.B.aux_sym_2528 ℓ S') := by
  have : aux_sym_9362 A.F (Matrix.fromCols (1 : Matrix Unit Unit ℤ) (1 : Matrix Unit Unit ℤ)) = Matrix.fromCols 1 1 := by
    ext i (j | j) <;> simp [aux_sym_9362]
  rw [AuxNs4244.matrixEnnrealNnrealDef_2, this, A.B.fld_2377, AuxStruct26.Sub.matrix_eq_lem_72, AuxStruct26.Sub.matrix_eq_lem_72]
  simp only [AuxStruct26.Sub.aux_lem_78]

theorem aux_lem_19474 {S S' : A.M.Sub Unit} (h : A.AuxNs457 S) (h' : A.AuxNs457 S') :
    AuxNs5430 fun ℓ => (A.aux_sym_68 ℓ).T.rel (A.B.aux_sym_2528 ℓ (S ⊔ S')) (A.B.aux_sym_2528 ℓ S ⊔ A.B.aux_sym_2528 ℓ S') := by
  simp only [← matrix_lem_74]
  exact A.dg.summable _ _ (AuxStruct26.AuxNs457.aux_sym_6126 h h')

theorem aux_eq_zero_lem_1401 (S : A.M.Sub Unit) (ℓ : Nat.Primes) : (aux_decl_669 S).index ℓ = 0 :=
  (A.aux_sym_68 ℓ).T.aux_sym_7315 le_rfl

theorem aux_lem_28602 {S : A.M.Sub Unit} (h : A.AuxNs457 S) : (aux_decl_669 S).aux_sym_8606 :=
  ⟨h, fun _ => le_rfl, AuxNs5430.aux_sym_256.mono fun ℓ => (aux_eq_zero_lem_1401 S ℓ).le⟩

variable {a b : AuxNs6153 A}

theorem aux_lem_18534 (ha : a.aux_sym_8606) (hb : b.aux_sym_8606) (ℓ : Nat.Primes) :
    (a ⊔ b).index ℓ + (a ⊓ b).index ℓ =
      a.index ℓ + b.index ℓ + (A.aux_sym_68 ℓ).T.rel (A.B.aux_sym_2528 ℓ (a.1 ⊔ b.1)) (A.B.aux_sym_2528 ℓ a.1 ⊔ A.B.aux_sym_2528 ℓ b.1) := by
  have hle : A.B.aux_sym_2528 ℓ a.1 ⊔ A.B.aux_sym_2528 ℓ b.1 ≤ A.B.aux_sym_2528 ℓ (a.1 ⊔ b.1) := (A.B.aux_sym_2528 ℓ).mono.le_map_sup _ _
  simp only [AuxNs6153.index, Prod.fst_sup, Prod.snd_sup, Prod.fst_inf, Prod.snd_inf, Pi.sup_apply, Pi.inf_apply]
  rw [aux_eq_lem_9675, (A.aux_sym_68 ℓ).T.rel_add (sup_le_sup (ha.le ℓ) (hb.le ℓ)) hle, add_assoc,
    ← (A.aux_sym_68 ℓ).T.aux_eq_lem_11512 (ha.le ℓ) (hb.le ℓ), add_comm]

theorem aux_sym_8606.aux_decl_213 (ha : a.aux_sym_8606) (hb : b.aux_sym_8606) : (a ⊔ b).aux_sym_8606 where
  word := AuxStruct26.AuxNs457.sup ha.word hb.word
  le ℓ := (sup_le_sup (ha.le ℓ) (hb.le ℓ)).trans ((A.B.aux_sym_2528 ℓ).mono.le_map_sup _ _)
  fin := ((ha.fin.add hb.fin).add (aux_lem_19474 ha.word hb.word)).mono fun ℓ =>
    le_self_add.trans (aux_lem_18534 ha hb ℓ).le

theorem aux_sym_8606.aux_decl_208 (ha : a.aux_sym_8606) (hb : b.aux_sym_8606) : (a ⊓ b).aux_sym_8606 where
  word := AuxStruct26.AuxNs457.inf ha.word hb.word
  le ℓ := (inf_le_inf (ha.le ℓ) (hb.le ℓ)).trans (aux_eq_lem_9675 ℓ _ _).ge
  fin := ((ha.fin.add hb.fin).add (aux_lem_19474 ha.word hb.word)).mono fun ℓ =>
    le_add_self.trans (aux_lem_18534 ha hb ℓ).le

theorem sum_of_log_lem (ha : a.aux_sym_8606) (hb : b.aux_sym_8606) {w : Nat.Primes → ℝ} {c : ℝ}
    (hw : ∀ ℓ, |w ℓ| ≤ c * Real.log ℓ) :
    ∑' ℓ, w ℓ * ((a ⊔ b).index ℓ).toReal + ∑' ℓ, w ℓ * ((a ⊓ b).index ℓ).toReal =
      ∑' ℓ, w ℓ * (a.index ℓ).toReal + ∑' ℓ, w ℓ * (b.index ℓ).toReal + ∑' ℓ, w ℓ * A.B.auxDef_9267 ℓ a.1 b.1 := by
  have hs := aux_lem_19474 ha.word hb.word
  have hsup := aux_sym_8606.aux_decl_213 ha hb
  have hinf := aux_sym_8606.aux_decl_208 ha hb
  rw [← (hsup.fin.of_log_lem hw).tsum_add (hinf.fin.of_log_lem hw),
    ← (ha.fin.of_log_lem hw).tsum_add (hb.fin.of_log_lem hw)]
  refine Eq.trans (tsum_congr fun ℓ => ?_)
    (((ha.fin.of_log_lem hw).add (hb.fin.of_log_lem hw)).tsum_add (hs.of_log_lem hw))
  rw [← mul_add, ← ENNReal.toReal_add (hsup.fin.aux_lem_149 ℓ) (hinf.fin.aux_lem_149 ℓ),
    aux_lem_18534 ha hb, ENNReal.toReal_add ((ha.fin.add hb.fin).aux_lem_149 ℓ) (hs.aux_lem_149 ℓ),
    ENNReal.toReal_add (ha.fin.aux_lem_149 ℓ) (hb.fin.aux_lem_149 ℓ), mul_add, mul_add]
  rfl

end AuxNs1382

open AuxNs1382 in
theorem aux_lem_17825 : AuxNs1382 := fun _ =>
  ⟨fun _ h => aux_lem_28602 h, fun _ _ ha hb =>
    ⟨aux_sym_8606.aux_decl_213 ha hb, aux_sym_8606.aux_decl_208 ha hb, fun _ _ hw => sum_of_log_lem ha hb hw⟩⟩

end aux_sym_5167.aux_sym_10058.AuxNs263.AuxNs2030
