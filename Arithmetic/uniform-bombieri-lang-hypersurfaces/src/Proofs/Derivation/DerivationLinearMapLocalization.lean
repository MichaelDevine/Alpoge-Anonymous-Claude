module
public import Proofs.Derivation.DerivationLocalizationAlgHom

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_9420
open scoped TensorProduct

namespace AuxNs6546

section Fractions

variable {k A : Type} [Field k] [CommRing A] [IsDomain A] [Algebra k A]

def derivationLocalizationAlgHomDef (δ : Derivation k A A) (a s : A) : FractionRing A :=
  (algebraMap A (FractionRing A) (δ a) * algebraMap A (FractionRing A) s -
      algebraMap A (FractionRing A) a * algebraMap A (FractionRing A) (δ s)) /
    algebraMap A (FractionRing A) s ^ 2

omit [IsDomain A] in
theorem alg_hom_ne_zero_lem {s : A} (hs : s ≠ 0) : algebraMap A (FractionRing A) s ≠ 0 :=
  (map_ne_zero_iff _ (IsFractionRing.injective A (FractionRing A))).2 hs

theorem eq_of_derivation_lem_101 (δ : Derivation k A A) {a s b t : A} (hs : s ≠ 0) (ht : t ≠ 0)
    (h : a * t = b * s) : derivationLocalizationAlgHomDef δ a s = derivationLocalizationAlgHomDef δ b t := by
  have h2 := congrArg δ h
  simp only [Derivation.leibniz, smul_eq_mul] at h2
  have h1 := congrArg (algebraMap A (FractionRing A)) h
  have h2' := congrArg (algebraMap A (FractionRing A)) h2
  simp only [map_mul, map_add] at h1 h2'
  unfold derivationLocalizationAlgHomDef
  rw [div_eq_div_iff (pow_ne_zero 2 (alg_hom_ne_zero_lem hs)) (pow_ne_zero 2 (alg_hom_ne_zero_lem ht))]
  linear_combination (algebraMap A (FractionRing A) s * algebraMap A (FractionRing A) t) * h2' -
    (algebraMap A (FractionRing A) t * algebraMap A (FractionRing A) (δ s) +
      algebraMap A (FractionRing A) s * algebraMap A (FractionRing A) (δ t)) * h1

def aux_sym_383 (δ : Derivation k A A) (z : FractionRing A) : FractionRing A :=
  derivationLocalizationAlgHomDef δ (IsLocalization.sec (nonZeroDivisors A) z).1 (IsLocalization.sec (nonZeroDivisors A) z).2

theorem alg_hom_eq_of_derivation_lem_41 (δ : Derivation k A A) {a s : A} (hs : s ≠ 0) :
    aux_sym_383 δ (algebraMap A (FractionRing A) a / algebraMap A (FractionRing A) s) = derivationLocalizationAlgHomDef δ a s := by
  unfold aux_sym_383
  set p := IsLocalization.sec (nonZeroDivisors A)
    (algebraMap A (FractionRing A) a / algebraMap A (FractionRing A) s)
  have hp : algebraMap A (FractionRing A) p.1 / algebraMap A (FractionRing A) p.2 =
      algebraMap A (FractionRing A) a / algebraMap A (FractionRing A) s := by
    rw [← IsFractionRing.mk'_eq_div, IsLocalization.mk'_sec]
  have hp2 : (p.2 : A) ≠ 0 := nonZeroDivisors.coe_ne_zero p.2
  rw [div_eq_div_iff (alg_hom_ne_zero_lem hp2) (alg_hom_ne_zero_lem hs)] at hp
  apply eq_of_derivation_lem_101 δ hp2 hs
  apply IsFractionRing.injective A (FractionRing A)
  simpa only [map_mul] using hp

theorem alg_hom_eq_lem_176 (δ : Derivation k A A) (a : A) :
    aux_sym_383 δ (algebraMap A (FractionRing A) a) = algebraMap A (FractionRing A) (δ a) := by
  have h := alg_hom_eq_of_derivation_lem_41 δ (a := a) one_ne_zero
  rw [map_one, div_one] at h
  rw [h]
  simp [derivationLocalizationAlgHomDef]

theorem aux_eq_lem_6161 (δ : Derivation k A A) (x y : FractionRing A) :
    aux_sym_383 δ (x + y) = aux_sym_383 δ x + aux_sym_383 δ y := by
  obtain ⟨a, s, hs, rfl⟩ := IsFractionRing.div_surjective A x
  obtain ⟨b, t, ht, rfl⟩ := IsFractionRing.div_surjective A y
  rw [mem_nonZeroDivisors_iff_ne_zero] at hs ht
  have hs' := alg_hom_ne_zero_lem hs
  have ht' := alg_hom_ne_zero_lem ht
  have hsum : algebraMap A (FractionRing A) a / algebraMap A (FractionRing A) s +
      algebraMap A (FractionRing A) b / algebraMap A (FractionRing A) t =
      algebraMap A (FractionRing A) (a * t + b * s) / algebraMap A (FractionRing A) (s * t) := by
    rw [map_add, map_mul, map_mul, map_mul]
    field_simp
  rw [hsum, alg_hom_eq_of_derivation_lem_41 δ (mul_ne_zero hs ht), alg_hom_eq_of_derivation_lem_41 δ hs, alg_hom_eq_of_derivation_lem_41 δ ht]
  unfold derivationLocalizationAlgHomDef
  simp only [Derivation.leibniz, map_add, smul_eq_mul, map_mul]
  field_simp
  ring

theorem aux_eq_lem_6842 (δ : Derivation k A A) (x y : FractionRing A) :
    aux_sym_383 δ (x * y) = x * aux_sym_383 δ y + y * aux_sym_383 δ x := by
  obtain ⟨a, s, hs, rfl⟩ := IsFractionRing.div_surjective A x
  obtain ⟨b, t, ht, rfl⟩ := IsFractionRing.div_surjective A y
  rw [mem_nonZeroDivisors_iff_ne_zero] at hs ht
  have hs' := alg_hom_ne_zero_lem hs
  have ht' := alg_hom_ne_zero_lem ht
  have aux_sym_8200 : algebraMap A (FractionRing A) a / algebraMap A (FractionRing A) s *
      (algebraMap A (FractionRing A) b / algebraMap A (FractionRing A) t) =
      algebraMap A (FractionRing A) (a * b) / algebraMap A (FractionRing A) (s * t) := by
    rw [map_mul, map_mul]
    field_simp
  rw [aux_sym_8200, alg_hom_eq_of_derivation_lem_41 δ (mul_ne_zero hs ht), alg_hom_eq_of_derivation_lem_41 δ hs, alg_hom_eq_of_derivation_lem_41 δ ht]
  unfold derivationLocalizationAlgHomDef
  simp only [Derivation.leibniz, map_add, smul_eq_mul, map_mul]
  field_simp
  ring

theorem eq_of_derivation_localization_lem_2 (δ : Derivation k A A) (c : k) (x : FractionRing A) :
    aux_sym_383 δ (c • x) = c • aux_sym_383 δ x := by
  rw [Algebra.smul_def, Algebra.smul_def, IsScalarTower.algebraMap_apply k A (FractionRing A), aux_eq_lem_6842,
    alg_hom_eq_lem_176, Derivation.map_algebraMap, map_zero, mul_zero, add_zero]

def derivationLinearMapLocalizationDef (δ : Derivation k A A) : Derivation k (FractionRing A) (FractionRing A) :=
  Derivation.mk' { toFun := aux_sym_383 δ, map_add' := aux_eq_lem_6161 δ, map_smul' := eq_of_derivation_localization_lem_2 δ }
    fun x y => by simpa only [LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul] using aux_eq_lem_6842 δ x y

theorem localization_alg_hom_eq_of_derivation_lem (δ : Derivation k A A) (a : A) :
    derivationLinearMapLocalizationDef δ (algebraMap A (FractionRing A) a) = algebraMap A (FractionRing A) (δ a) :=
  alg_hom_eq_lem_176 δ a

end Fractions

section Tensor

variable {k K L : Type} [Field k] [Field K] [Algebra k K] [Field L] [Algebra k L]

def auxDef_4792 (D₁ : Derivation k L L) (D₂ : Derivation k K K) : L ⊗[k] K →ₗ[k] L ⊗[k] K :=
  TensorProduct.map (D₁ : L →ₗ[k] L) LinearMap.id + TensorProduct.map LinearMap.id (D₂ : K →ₗ[k] K)

theorem aux_eq_lem_12668 (D₁ : Derivation k L L) (D₂ : Derivation k K K) (x : L) (y : K) :
    auxDef_4792 D₁ D₂ (x ⊗ₜ y) = D₁ x ⊗ₜ y + x ⊗ₜ D₂ y := by
  simp [auxDef_4792]

theorem eq_of_derivation_lem_195 (D₁ : Derivation k L L) (D₂ : Derivation k K K) (u v : L ⊗[k] K) :
    auxDef_4792 D₁ D₂ (u * v) = u * auxDef_4792 D₁ D₂ v + v * auxDef_4792 D₁ D₂ u := by
  induction u using TensorProduct.inductionOn with
  | add u₁ aux_sym_2424 h₁ h₂ => simp only [add_mul, map_add, h₁, h₂]; ring
  | tmul x y =>
    induction v using TensorProduct.inductionOn with
    | add v₁ v₂ h₁ h₂ => simp only [mul_add, map_add, h₁, h₂]; ring
    | tmul x' y' =>
      simp only [Algebra.TensorProduct.tmul_mul_tmul, aux_eq_lem_12668, Derivation.leibniz, smul_eq_mul,
        mul_add, TensorProduct.tmul_add, TensorProduct.add_tmul]
      rw [mul_comm y' y, mul_comm x' x]
      abel

def derivationDef_61 (D₁ : Derivation k L L) (D₂ : Derivation k K K) : Derivation k (L ⊗[k] K) (L ⊗[k] K) :=
  Derivation.mk' (auxDef_4792 D₁ D₂) fun u v => by
    simpa only [smul_eq_mul] using eq_of_derivation_lem_195 D₁ D₂ u v

end Tensor

end AuxNs6546

open AuxNs6546 in
theorem aux_lem_2056 : AuxNs6546 := by
  intro k K L _ _ _ _ _ _ D₁ D₂
  refine ⟨derivationLinearMapLocalizationDef (derivationDef_61 D₁ D₂), fun c => ?_, fun f => ?_⟩
  · rw [localization_alg_hom_eq_of_derivation_lem]
    simp [derivationDef_61, aux_eq_lem_12668]
  · rw [localization_alg_hom_eq_of_derivation_lem]
    simp [derivationDef_61, aux_eq_lem_12668]

end aux_sym_5167.aux_sym_9420
