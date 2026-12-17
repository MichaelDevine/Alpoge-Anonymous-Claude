import Mathlib
import Proofs.NumberField.NumberFieldMvpolyFinrank47
import Proofs.Galois.GaloisIntermediateFieldNumberField12
import Proofs.NumberField.NumberFieldPlaceFinrank19
import Proofs.IntermediateField.IntermediateFieldNumberFieldPlaceEq
import Proofs.IntermediateField.IntermediateFieldNumberFieldPlaceEq9
import Proofs.IntermediateField.IntermediateFieldNumberFieldPlaceMem10
import Proofs.Polynomial.PolyPrimeCoprimeLe3
import Proofs.IntermediateField.IntermediateFieldNumberFieldPoly112

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AuxNs4326.aux_sym_2948

noncomputable section

theorem sum_le_of_number_field_lem_4 {K : Type} [Field K] [NumberField K] {ι : Type} [Fintype ι] (ξ : ι → K) :
    Height.logHeight (aux_sym_8266.G.optionDef_69 ξ) ≤ ∑ i, Height.logHeight₁ (ξ i) := by
  classical
  have hx : ∀ a : ι, (![ξ a, 1] : Fin 2 → K) ≠ 0 := fun a h => by simpa using congrFun h 1
  have h_step_24489 := Height.logHeight_fun_prod_eq (x := fun a : ι => (![ξ a, 1] : Fin 2 → K)) hx
  let f : Option ι → (ι → Fin 2) := fun o => o.elim (fun _ => 1) (fun i a => if a = i then 0 else 1)
  have hcomp : aux_sym_8266.G.optionDef_69 ξ =
      (fun I : ι → Fin 2 => ∏ a, (fun a : ι => (![ξ a, 1] : Fin 2 → K)) a (I a)) ∘ f := by
    funext o
    cases o with
    | none => simp [aux_sym_8266.G.optionDef_69, f]
    | some i => simp [aux_sym_8266.G.optionDef_69, f, apply_ite, Finset.prod_ite_eq']
  rw [hcomp]
  calc _ ≤ _ := Height.logHeight_comp_le f _
    _ = ∑ a, Height.logHeight ((fun a : ι => (![ξ a, 1] : Fin 2 → K)) a) := h_step_24489
    _ = ∑ a, Height.logHeight₁ (ξ a) := by simp [Height.logHeight₁_eq_logHeight]

theorem aux_lem_6704 : AuxNs4326.aux_sym_6350 := by
  intro F _ _ _
  classical
  let φ : F →ₐ[ℚ] ℂ := IsAlgClosed.lift
  have hφ : ∀ x : F, aux_sym_8266.aux_decl_372 (φ x) = aux_sym_8266.aux_decl_372 x := fun x => aux_sym_8266.G.aux_lem_33105 F ℂ (φ : F →+* ℂ) x
  have halg : ∀ x : F, IsAlgebraic ℚ (φ x) := fun x => (Algebra.IsAlgebraic.isAlgebraic x).algHom φ
  obtain ⟨h_step_38678, h_step_31083, h_step_39013, -, -, -⟩ := aux_sym_2662.AuxNs5951.aux_lem_24707
  have h_step_4065 : aux_sym_8266.aux_decl_372 (1 : ℂ) = 0 := by
    have h := h_step_39013 1 2 isAlgebraic_one
    rw [one_zpow] at h
    norm_num at h
    linarith
  have h_step_5488 : aux_sym_8266.aux_decl_372 (-1 : ℂ) = 0 := by
    have h := h_step_39013 (-1) 2 (by simpa using halg (-1))
    have e : ((-1 : ℂ) ^ (2 : ℤ)) = 1 := by norm_num
    rw [e, h_step_4065] at h
    norm_num at h
    linarith
  have h_step_31638 : aux_sym_8266.aux_decl_372 (1 : F) = 0 := by rw [← hφ, map_one, h_step_4065]
  have hmul : ∀ u v : F, aux_sym_8266.aux_decl_372 (u * v) ≤ aux_sym_8266.aux_decl_372 u + aux_sym_8266.aux_decl_372 v := by
    intro u v
    have h := h_step_38678 (φ u) (φ v) (halg u) (halg v)
    rw [← map_mul, hφ, hφ, hφ] at h
    exact h
  have aux_sym_5406 : ∀ (u : F) (r : ℤ), aux_sym_8266.aux_decl_372 (u ^ r) = |(r : ℝ)| * aux_sym_8266.aux_decl_372 u := by
    intro u r
    have h := h_step_39013 (φ u) r (halg u)
    rw [← map_zpow₀, hφ, hφ] at h
    exact h
  have hnn : ∀ x : F, 0 ≤ aux_sym_8266.aux_decl_372 x := fun x => aux_sym_2662.AuxNs5951.IntermediateFieldNumberFieldNs26.aux_le_lem_3271 x
  have aux_sym_8200 : ∀ {ι : Type} (s : Finset ι) (g : ι → F),
      aux_sym_8266.aux_decl_372 (∏ i ∈ s, g i) ≤ ∑ i ∈ s, aux_sym_8266.aux_decl_372 (g i) := by
    intro ι s g
    induction s using Finset.induction_on with
    | empty => simp [h_step_31638]
    | insert j s hj ih =>
      rw [Finset.prod_insert hj, Finset.sum_insert hj]
      exact le_trans (hmul _ _) (by linarith)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u v
    refine ⟨hnn u, hmul u v, ?_, ?_, aux_sym_5406 u⟩
    · have e2 : aux_sym_8266.aux_decl_372 ((φ v)⁻¹) = aux_sym_8266.aux_decl_372 v := by
        have h := h_step_39013 (φ v) (-1) (halg v)
        rw [zpow_neg_one] at h
        rw [h, hφ]
        norm_num
      have h := h_step_38678 (φ u) ((φ v)⁻¹) (halg u) (by rw [← map_inv₀]; exact halg v⁻¹)
      rw [e2, hφ, ← map_inv₀, ← map_mul, hφ, ← div_eq_mul_inv] at h
      exact h
    · have h := h_step_31083 (φ u) (-1) (halg u) (by simpa using halg (-1))
      have e : φ u + -1 = φ (u - 1) := by simp [sub_eq_add_neg]
      rw [e, hφ, hφ, h_step_5488] at h
      have := Real.log_two_lt_d9
      linarith
  · intro ι _ y G
    let K : IntermediateField ℚ F := IntermediateField.adjoin ℚ (Set.range y)
    haveI : FiniteDimensional ℚ K := IntermediateField.finiteDimensional_adjoin
      (fun x _ => (Algebra.IsAlgebraic.isAlgebraic x).isIntegral)
    haveI : NumberField K := {}
    let ξ : ι → K := fun i => ⟨y i, IntermediateField.subset_adjoin ℚ _ ⟨i, rfl⟩⟩
    have h_step_18130 : y = algebraMap K F ∘ ξ := rfl
    have hd : (0 : ℝ) < (Module.finrank ℚ K : ℝ) := by
      have := Module.finrank_pos (R := ℚ) (M := K); exact_mod_cast this
    have aux_sym_398 : aux_sym_8266.aux_decl_372 (MvPolynomial.aeval y G) = aux_sym_8266.aux_decl_372 (MvPolynomial.aeval ξ G) := by
      rw [h_step_18130, MvPolynomial.aeval_algebraMap_apply]
      exact aux_sym_8266.G.aux_lem_33105 K F (algebraMap K F) _
    have hξ : ∀ i, aux_sym_8266.aux_decl_372 (ξ i) = aux_sym_8266.aux_decl_372 (y i) := fun i =>
      (aux_sym_8266.G.aux_lem_33105 K F (algebraMap K F) (ξ i)).symm
    have aux_sym_7004 := aux_sym_8266.G.aux_lem_2061 K ι G ξ
    rw [aux_sym_8266.G.aux_lem_28578 K] at aux_sym_7004
    have hpj := sum_le_of_number_field_lem_4 ξ
    have hsum : ∑ i, Height.logHeight₁ (ξ i) = (Module.finrank ℚ K : ℝ) * AuxNs4326.aux_decl_254 y := by
      unfold AuxNs4326.aux_decl_254
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [aux_sym_8266.G.aux_lem_28578 K, hξ]
    have aux_sym_5417 : Real.log (aux_sym_8266.G.aux_sym_1060 G : ℝ) ≤ (aux_sym_8266.G.aux_sym_1060 G : ℝ) :=
      Real.log_le_self (Nat.cast_nonneg _)
    have aux_sym_8921 : (0 : ℝ) ≤ (G.totalDegree : ℝ) := Nat.cast_nonneg _
    rw [aux_sym_398]
    have h1 : (Module.finrank ℚ K : ℝ) * aux_sym_8266.aux_decl_372 (MvPolynomial.aeval ξ G) ≤
        (Module.finrank ℚ K : ℝ) * ((G.totalDegree : ℝ) * AuxNs4326.aux_decl_254 y + (aux_sym_8266.G.aux_sym_1060 G : ℝ)) := by
      have h2 : (G.totalDegree : ℝ) * Height.logHeight (aux_sym_8266.G.optionDef_69 ξ) ≤
          (G.totalDegree : ℝ) * ((Module.finrank ℚ K : ℝ) * AuxNs4326.aux_decl_254 y) := by
        rw [← hsum]; exact mul_le_mul_of_nonneg_left hpj aux_sym_8921
      have h3 : (Module.finrank ℚ K : ℝ) * Real.log (aux_sym_8266.G.aux_sym_1060 G : ℝ) ≤
          (Module.finrank ℚ K : ℝ) * (aux_sym_8266.G.aux_sym_1060 G : ℝ) :=
        mul_le_mul_of_nonneg_left aux_sym_5417 hd.le
      nlinarith
    exact le_of_mul_le_mul_left h1 hd
  · intro ι _ y a T ha
    unfold AuxNs4326.aux_sym_6281 AuxNs4326.aux_decl_254
    calc aux_sym_8266.aux_decl_372 (∏ i, y i ^ a i) ≤ ∑ i, aux_sym_8266.aux_decl_372 (y i ^ a i) := aux_sym_8200 _ _
      _ = ∑ i, |(a i : ℝ)| * aux_sym_8266.aux_decl_372 (y i) := Finset.sum_congr rfl fun i _ => aux_sym_5406 _ _
      _ ≤ ∑ i, T * aux_sym_8266.aux_decl_372 (y i) :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (ha i) (hnn _)
      _ = T * ∑ i, aux_sym_8266.aux_decl_372 (y i) := (Finset.mul_sum _ _ _).symm
  · intro n y a H Q hy h_step_8828 ha0 aux_sym_4153 hQ
    let P : Fin 0 ⊕ Fin n → ℂ := fun s => Sum.elim (fun i : Fin 0 => Fin.elim0 i) (fun j => φ (y j)) s
    have h_step_48230 : ∀ j, P (Sum.inr j) = φ (y j) := fun j => rfl
    have h_step_49800 : ∀ b : Fin n → ℤ, aux_sym_2662.aux_sym_8126 b P = φ (AuxNs4326.aux_sym_6281 b y) := by
      intro b
      unfold aux_sym_2662.aux_sym_8126 AuxNs4326.aux_sym_6281
      rw [map_prod]
      exact Finset.prod_congr rfl fun j _ => by rw [h_step_48230, map_zpow₀]
    have hP0 : ∀ j, P (Sum.inr j) ≠ 0 := fun j => by
      rw [h_step_48230]; exact (map_ne_zero φ).mpr (hy j)
    have h_step_23070 : ∀ j, IsAlgebraic ℚ (P (Sum.inr j)) := fun j => by rw [h_step_48230]; exact halg _
    have h_step_31056 : ∀ j, aux_sym_8266.aux_decl_372 (P (Sum.inr j)) ≤ H := fun j => by rw [h_step_48230, hφ]; exact h_step_8828 j
    have hPa : aux_sym_2662.aux_sym_8126 a P = 1 := by rw [h_step_49800, aux_sym_4153, map_one]
    refine ⟨?_, ?_⟩
    · obtain ⟨b, aux_sym_989, h_step_53993, hbz, -, h_step_29025⟩ :=
        aux_sym_2662.AuxNs5951.IntermediateFieldNumberFieldNs26.aux_lem_31815 0 n P a H Q hP0 h_step_23070 h_step_31056 ha0 hPa hQ
      refine ⟨b, aux_sym_989, h_step_53993, hbz, ?_⟩
      rw [h_step_49800, hφ] at h_step_29025
      exact h_step_29025
    · intro h_step_8207
      let K : IntermediateField ℚ F := IntermediateField.adjoin ℚ (Set.range y)
      haveI : FiniteDimensional ℚ K := IntermediateField.finiteDimensional_adjoin
        (fun x _ => (Algebra.IsAlgebraic.isAlgebraic x).isIntegral)
      let K' : IntermediateField ℚ ℂ := K.map φ
      let eK : K ≃ₐ[ℚ] K' := IntermediateField.equivMap K φ
      haveI : FiniteDimensional ℚ K' := LinearEquiv.finiteDimensional eK.toLinearEquiv
      have hr : Module.finrank ℚ K' = AuxNs4326.aux_sym_92 y := (LinearEquiv.finrank_eq eK.toLinearEquiv).symm
      have h_step_50015 : ∀ j, P (Sum.inr j) ∈ K' := fun j => by
        rw [h_step_48230]
        exact ⟨y j, IntermediateField.subset_adjoin ℚ _ ⟨j, rfl⟩, rfl⟩
      obtain ⟨c, hc0, hc1, hcb, hcz, -⟩ :=
        aux_sym_2662.AuxNs5951.IntermediateFieldNumberFieldNs26.aux_lem_9006 aux_sym_2662.AuxNs5951.aux_lem_18853 aux_sym_2662.AuxNs5951.aux_lem_15994 0 n P a H Q (AuxNs4326.aux_sym_92 y) K'
          inferInstance hr.le h_step_50015 hP0 h_step_31056 ha0 hPa hQ h_step_8207
      refine ⟨c, hc0, ?_, hcb, hcz⟩
      rw [h_step_49800] at hc1
      exact φ.toRingHom.injective (by simpa using hc1)

end

end AuxNs4326.aux_sym_2948
