import Mathlib
import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly23
import Proofs.Derivation.DerivationMvpolyLocalizationEq

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AuxNs3786.B

open Filter Topology MvPolynomial
open aux_sym_2662.Z (aux_sym_10665 auxDef_1609)

noncomputable section

abbrev aux_sym_6119 (n : ℕ) : Type := (Fin n × Fin 4) ⊕ ((Fin n × Fin 4) ⊕ Unit)

def aux_sym_3093 {n : ℕ} (z : Fin n → aux_sym_10665) (aux_sym_6739 : ∀ i s, 0 < ((z i : auxDef_1609 → ℂ) s).im) (i : Fin n) : Fin 4 → aux_sym_10665 :=
  ![complexDef_481 (z i) (aux_sym_6739 i), complexDef_64 (z i) (aux_sym_6739 i), complexDef_377 (z i) (aux_sym_6739 i), complexDef_453 (z i) (aux_sym_6739 i)]

def aux_sym_7006 [IsDomain aux_sym_10665] {n : ℕ} (z : Fin n → aux_sym_10665) (aux_sym_6739 : ∀ i s, 0 < ((z i : auxDef_1609 → ℂ) s).im)
    (aux_sym_10943 : Fin n → Fin 4 → ℂ) : aux_sym_6119 n → FractionRing aux_sym_10665 :=
  Sum.elim (fun p => algebraMap aux_sym_10665 _ (aux_sym_3093 z aux_sym_6739 p.1 p.2))
    (Sum.elim (fun p => algebraMap ℂ _ (aux_sym_10943 p.1 p.2)) fun _ => algebraMap aux_sym_10665 _ complexDef_195)

def aux_sym_7732 {n : ℕ} (q : Option (Fin n)) : aux_sym_6119 n := q.elim (.inr (.inr ())) fun b => .inl (b, 0)

def complexOptionDef_15 {n : ℕ} (z : Fin n → aux_sym_10665) (aux_sym_6739 : ∀ i s, 0 < ((z i : auxDef_1609 → ℂ) s).im) (q : Option (Fin n)) : aux_sym_10665 :=
  q.elim complexDef_195 fun b => complexDef_481 (z b) (aux_sym_6739 b)

theorem alg_hom_eq_of_complex_option_lem [IsDomain aux_sym_10665] {n : ℕ} (z : Fin n → aux_sym_10665) (aux_sym_6739 : ∀ i s, 0 < ((z i : auxDef_1609 → ℂ) s).im)
    (aux_sym_10943 : Fin n → Fin 4 → ℂ) (q : Option (Fin n)) :
    aux_sym_7006 z aux_sym_6739 aux_sym_10943 (aux_sym_7732 q) = algebraMap aux_sym_10665 _ (complexOptionDef_15 z aux_sym_6739 q) := by cases q <;> rfl

theorem eq_of_complex_option_lem_4 {n : ℕ} (z : Fin n → aux_sym_10665) (aux_sym_6739 : ∀ i s, 0 < ((z i : auxDef_1609 → ℂ) s).im) (s : auxDef_1609)
    (q : Option (Fin n)) : aux_decl_984 s (complexOptionDef_15 z aux_sym_6739 q) = aux_sym_7915 z q s := by cases q <;> rfl

theorem alg_hom_complex_eq_lem_5 (s : auxDef_1609) (c : ℂ) : aux_decl_984 s (algebraMap ℂ aux_sym_10665 c) = c := rfl

theorem ne_zero_of_intermediate_field_localization_lem_2 [IsDomain aux_sym_10665] {k : IntermediateField ℚ ℂ} {E : IntermediateField k (FractionRing aux_sym_10665)}
    (φ : E →ₐ[k] ℂ) {u : E} (h : (u : FractionRing aux_sym_10665) ≠ 0) : φ u ≠ 0 := fun h' =>
  h (by simp [(map_eq_zero φ).1 h'])

variable [IsDomain aux_sym_10665] {n : ℕ} {k : IntermediateField ℚ ℂ}

set_option maxHeartbeats 800000 in
theorem of_intermediate_field_derivation_lem_4 (z : Fin n → aux_sym_10665) (aux_sym_6739 : ∀ i s, 0 < ((z i : auxDef_1609 → ℂ) s).im) (aux_sym_10943 : Fin n → Fin 4 → ℂ)
    (aux_sym_1531 : Derivation ℂ (FractionRing aux_sym_10665) (FractionRing aux_sym_10665))
    (hD0 : ∀ f : aux_sym_10665, ∃ g : aux_sym_10665, (g : auxDef_1609 → ℂ) = aux_sym_2662.Z.aux_decl_179 f ∧
      aux_sym_1531 (algebraMap aux_sym_10665 (FractionRing aux_sym_10665) f) = algebraMap aux_sym_10665 (FractionRing aux_sym_10665) g)
    {E : IntermediateField k (FractionRing aux_sym_10665)} (φ : E →ₐ[k] ℂ) (D : Derivation k ℂ ℂ) (y' l' : aux_sym_6119 n → E)
    (hy1 : ∀ j, (y' j : FractionRing aux_sym_10665) = aux_sym_7006 z aux_sym_6739 aux_sym_10943 j)
    (aux_sym_2961 : ∀ j, (l' j : FractionRing aux_sym_10665) = aux_sym_1531 (aux_sym_7006 z aux_sym_6739 aux_sym_10943 j)) (hD : ∀ j, D (φ (y' j)) = φ (l' j))
    (s0 : auxDef_1609) (i : Fin n) :
    auxDef_1317 D (φ (y' (.inl (i, 0)))) (φ (y' (.inl (i, 1)))) (φ (y' (.inl (i, 2)))) (φ (y' (.inl (i, 3)))) := by
  show _ ∧ _ ∧ _ ∧ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Ne, ← sub_eq_zero, ← map_pow, ← map_pow, ← map_sub]
    refine ne_zero_of_intermediate_field_localization_lem_2 φ ?_
    push_cast [hy1]
    exact localization_alg_hom_ne_zero_of_complex_lem (z i) (aux_sym_6739 i) s0
  · rw [hD, hD]
    have := congrArg φ (Subtype.ext (show (l' (.inl (i, 1)) : FractionRing aux_sym_10665) =
      ((l' (.inl (i, 0)) * (y' (.inl (i, 1)) ^ 2 - y' (.inl (i, 2))) : E) : FractionRing aux_sym_10665) by
        push_cast [aux_sym_2961, hy1]; exact (localization_alg_hom_eq_of_derivation_lem_2 aux_sym_1531 hD0 (z i) (aux_sym_6739 i)).1))
    simpa only [map_mul, map_sub, map_pow] using this
  · rw [hD, hD]
    have := congrArg φ (Subtype.ext (show (l' (.inl (i, 2)) : FractionRing aux_sym_10665) =
      ((l' (.inl (i, 0)) * (4 * (y' (.inl (i, 1)) * y' (.inl (i, 2)) - y' (.inl (i, 3)))) : E) :
        FractionRing aux_sym_10665) by
        push_cast [aux_sym_2961, hy1]; exact (localization_alg_hom_eq_of_derivation_lem_2 aux_sym_1531 hD0 (z i) (aux_sym_6739 i)).2.1))
    simpa only [map_mul, map_sub, map_ofNat] using this
  · rw [hD, hD]
    have := congrArg φ (Subtype.ext (show (l' (.inl (i, 3)) : FractionRing aux_sym_10665) =
      ((l' (.inl (i, 0)) * (6 * (y' (.inl (i, 1)) * y' (.inl (i, 3)) - y' (.inl (i, 2)) ^ 2)) : E) :
        FractionRing aux_sym_10665) by
        push_cast [aux_sym_2961, hy1]; exact (localization_alg_hom_eq_of_derivation_lem_2 aux_sym_1531 hD0 (z i) (aux_sym_6739 i)).2.2))
    simpa only [map_mul, map_sub, map_ofNat, map_pow] using this

set_option synthInstance.maxHeartbeats 200000 in
theorem complex_iff_of_intermediate_field_derivation_lem (z : Fin n → aux_sym_10665) (aux_sym_6739 : ∀ i s, 0 < ((z i : auxDef_1609 → ℂ) s).im) (aux_sym_10943 : Fin n → Fin 4 → ℂ)
    (aux_sym_1531 : Derivation ℂ (FractionRing aux_sym_10665) (FractionRing aux_sym_10665))
    (aux_sym_5181 : ∀ u : FractionRing aux_sym_10665, aux_sym_1531 u = 0 → ∃ c : ℂ, algebraMap ℂ (FractionRing aux_sym_10665) c = u)
    {E : IntermediateField k (FractionRing aux_sym_10665)} (φ : E →ₐ[k] ℂ) (D : Derivation k ℂ ℂ) (y' l' : aux_sym_6119 n → E)
    (aux_sym_2961 : ∀ j, (l' j : FractionRing aux_sym_10665) = aux_sym_1531 (aux_sym_7006 z aux_sym_6739 aux_sym_10943 j)) (hD : ∀ j, D (φ (y' j)) = φ (l' j))
    (i : Fin n) : D (φ (y' (.inl (i, 0)))) = 0 ↔ ∃ c, ∀ s, (z i : auxDef_1609 → ℂ) s = c := by
  rw [hD, map_eq_zero, ← ZeroMemClass.coe_eq_zero, aux_sym_2961]
  show aux_sym_1531 (algebraMap aux_sym_10665 (FractionRing aux_sym_10665) (complexDef_481 (z i) (aux_sym_6739 i))) = 0 ↔ _
  have hκ : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by simp [Real.pi_ne_zero]
  constructor
  · intro h
    obtain ⟨d, hd⟩ := aux_sym_5181 _ h
    rw [IsScalarTower.algebraMap_apply ℂ aux_sym_10665 (FractionRing aux_sym_10665)] at hd
    have h2 := IsFractionRing.injective aux_sym_10665 (FractionRing aux_sym_10665) hd
    refine ⟨12 * d / (2 * Real.pi * Complex.I), fun s => ?_⟩
    have h3 := congrArg (aux_decl_984 s) h2
    rw [alg_hom_complex_eq_lem_5, eq_of_complex_lem_534] at h3
    rw [eq_div_iff hκ, h3]
    simp only [aux_sym_6470]
    ring
  · rintro ⟨c, hc⟩
    have e : complexDef_481 (z i) (aux_sym_6739 i) = algebraMap ℂ aux_sym_10665 (2 * Real.pi * Complex.I * c / 12) := aux_eq_lem_10933 fun s => by
      rw [alg_hom_complex_eq_lem_5, eq_of_complex_lem_534]
      simp only [aux_sym_6470, hc s]
    rw [e, ← IsScalarTower.algebraMap_apply, aux_sym_1531.map_algebraMap]

theorem of_complex_lem_259 (z : Fin n → aux_sym_10665) (aux_sym_6739 : ∀ i s, 0 < ((z i : auxDef_1609 → ℂ) s).im) (aux_sym_10943 : Fin n → Fin 4 → ℂ)
    (aux_sym_1531 : Derivation ℂ (FractionRing aux_sym_10665) (FractionRing aux_sym_10665))
    {E : IntermediateField k (FractionRing aux_sym_10665)} (φ : E →ₐ[k] ℂ) (D : Derivation k ℂ ℂ) (y' l' : aux_sym_6119 n → E)
    (aux_sym_2961 : ∀ j, (l' j : FractionRing aux_sym_10665) = aux_sym_1531 (aux_sym_7006 z aux_sym_6739 aux_sym_10943 j)) (hD : ∀ j, D (φ (y' j)) = φ (l' j))
    (i : Fin n) (e : Fin 4) : D (φ (y' (.inr (.inl (i, e))))) = 0 := by
  rw [hD]
  have : l' (.inr (.inl (i, e))) = 0 := Subtype.ext (by
    rw [aux_sym_2961, ZeroMemClass.coe_zero]
    exact aux_sym_1531.map_algebraMap _)
  rw [this, map_zero]

theorem ne_zero_of_intermediate_field_localization_lem (z : Fin n → aux_sym_10665) (aux_sym_6739 : ∀ i s, 0 < ((z i : auxDef_1609 → ℂ) s).im) (aux_sym_10943 : Fin n → Fin 4 → ℂ)
    {E : IntermediateField k (FractionRing aux_sym_10665)} (φ : E →ₐ[k] ℂ) (y' : aux_sym_6119 n → E)
    (hy1 : ∀ j, (y' j : FractionRing aux_sym_10665) = aux_sym_7006 z aux_sym_6739 aux_sym_10943 j) (s0 : auxDef_1609) (i : Fin n) (o : Option (Fin n))
    (hmo : ∀ s, aux_sym_10943 i 2 * aux_sym_7915 z o s + aux_sym_10943 i 3 ≠ 0 ∧
      aux_sym_6470 (z i) s * (aux_sym_10943 i 2 * aux_sym_7915 z o s + aux_sym_10943 i 3) = aux_sym_10943 i 0 * aux_sym_7915 z o s + aux_sym_10943 i 1) :
    φ (y' (.inr (.inl (i, 2)))) * φ (y' (aux_sym_7732 o)) + φ (y' (.inr (.inl (i, 3)))) ≠ 0 ∧
      φ (y' (.inl (i, 0))) * (φ (y' (.inr (.inl (i, 2)))) * φ (y' (aux_sym_7732 o)) + φ (y' (.inr (.inl (i, 3))))) =
        φ (y' (.inr (.inl (i, 0)))) * φ (y' (aux_sym_7732 o)) + φ (y' (.inr (.inl (i, 1)))) := by
  have hAn : complexDef_481 (z i) (aux_sym_6739 i) * (algebraMap ℂ aux_sym_10665 (aux_sym_10943 i 2) * complexOptionDef_15 z aux_sym_6739 o + algebraMap ℂ aux_sym_10665 (aux_sym_10943 i 3)) =
      algebraMap ℂ aux_sym_10665 (aux_sym_10943 i 0) * complexOptionDef_15 z aux_sym_6739 o + algebraMap ℂ aux_sym_10665 (aux_sym_10943 i 1) := aux_eq_lem_10933 fun s => by
    simp only [map_mul, map_add, alg_hom_complex_eq_lem_5, eq_of_complex_option_lem_4, eq_of_complex_lem_534]
    exact (hmo s).2
  refine ⟨?_, ?_⟩
  · rw [← map_mul, ← map_add]
    refine ne_zero_of_intermediate_field_localization_lem_2 φ ?_
    push_cast [hy1]
    rw [alg_hom_eq_of_complex_option_lem]
    show algebraMap ℂ (FractionRing aux_sym_10665) (aux_sym_10943 i 2) * _ + algebraMap ℂ (FractionRing aux_sym_10665) (aux_sym_10943 i 3) ≠ 0
    rw [IsScalarTower.algebraMap_apply ℂ aux_sym_10665 (FractionRing aux_sym_10665) (aux_sym_10943 i 2),
      IsScalarTower.algebraMap_apply ℂ aux_sym_10665 (FractionRing aux_sym_10665) (aux_sym_10943 i 3), ← map_mul, ← map_add]
    refine aux_ne_zero_lem_830 s0 ?_
    simp only [map_mul, map_add, alg_hom_complex_eq_lem_5, eq_of_complex_option_lem_4]
    exact (hmo s0).1
  · have := congrArg φ (Subtype.ext (show
      ((y' (.inl (i, 0)) * (y' (.inr (.inl (i, 2))) * y' (aux_sym_7732 o) + y' (.inr (.inl (i, 3)))) : E) : FractionRing aux_sym_10665) =
      ((y' (.inr (.inl (i, 0))) * y' (aux_sym_7732 o) + y' (.inr (.inl (i, 1))) : E) : FractionRing aux_sym_10665) by
        push_cast [hy1]
        rw [alg_hom_eq_of_complex_option_lem]
        have h := congrArg (algebraMap aux_sym_10665 (FractionRing aux_sym_10665)) hAn
        simp only [map_mul, map_add, ← IsScalarTower.algebraMap_apply ℂ aux_sym_10665 (FractionRing aux_sym_10665)] at h
        exact h))
    simpa only [map_mul, map_add] using this

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem complex_aeval_iff_of_intermediate_field_lem (z : Fin n → aux_sym_10665) (aux_sym_6739 : ∀ i s, 0 < ((z i : auxDef_1609 → ℂ) s).im) (aux_sym_10943 : Fin n → Fin 4 → ℂ)
    (hj : ∀ i, (fun s => aux_sym_2662.aux_sym_5590 ((z i : auxDef_1609 → ℂ) s)) ∈ aux_sym_10665)
    {E : IntermediateField k (FractionRing aux_sym_10665)} (φ : E →ₐ[k] ℂ) (y' : aux_sym_6119 n → E)
    (hy1 : ∀ j, (y' j : FractionRing aux_sym_10665) = aux_sym_7006 z aux_sym_6739 aux_sym_10943 j) (s0 : auxDef_1609) (G : MvPolynomial (Fin n) k) :
    aeval (aux_sym_2662.auxDef_2825 (fun i => φ (y' (.inl (i, 2)))) (fun i => φ (y' (.inl (i, 3))))) G = 0 ↔
      ∀ s, aeval (fun i => aux_sym_2662.aux_sym_5590 ((z i : auxDef_1609 → ℂ) s)) G = 0 := by
  let h_step_30882 : Fin n → aux_sym_10665 := fun i => ⟨_, hj i⟩
  let h_step_15380 : Fin n → E := fun i => 1728 * y' (.inl (i, 2)) ^ 3 / (y' (.inl (i, 2)) ^ 3 - y' (.inl (i, 3)) ^ 2)
  have e1 : aux_sym_2662.auxDef_2825 (fun i => φ (y' (.inl (i, 2)))) (fun i => φ (y' (.inl (i, 3)))) = fun i => φ (h_step_15380 i) := by
    funext i; simp only [aux_sym_2662.auxDef_2825, h_step_15380, map_div₀, map_mul, map_pow, map_sub, map_ofNat]
  have e2 : (fun i => E.val (h_step_15380 i)) = fun i => IsScalarTower.toAlgHom k aux_sym_10665 (FractionRing aux_sym_10665) (h_step_30882 i) := by
    funext i
    show ((h_step_15380 i : E) : FractionRing aux_sym_10665) = algebraMap aux_sym_10665 (FractionRing aux_sym_10665) (h_step_30882 i)
    simp only [h_step_15380]
    push_cast [hy1]
    exact aux_sym_10451 (z i) (aux_sym_6739 i) s0 (h_step_30882 i) fun s => rfl
  rw [e1, ← comp_aeval_apply, map_eq_zero, ← map_eq_zero E.val, comp_aeval_apply, e2, ← comp_aeval_apply,
    map_eq_zero_iff _ (by exact IsFractionRing.injective aux_sym_10665 (FractionRing aux_sym_10665))]
  exact ⟨fun h s => by
      have := congrArg ((aux_decl_984 s).restrictScalars k) h
      rwa [map_zero, comp_aeval_apply] at this,
    fun h => aux_eq_lem_10933 fun s => by
      have := comp_aeval_apply h_step_30882 ((aux_decl_984 s).restrictScalars k) G
      rw [AlgHom.restrictScalars_apply] at this
      rw [this, map_zero]
      exact h s⟩

end

end AuxNs3786.B
