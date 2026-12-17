import Proofs.NumberField.NumberFieldMvpolyMatrixDefs9
import Proofs.Matrix.MatrixSubmoduleLinearMap80
import Proofs.MvPolynomial.MvpolyMatrixSubgroup20

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_4730.AuxNs1340
open Matrix aux_sym_6671.L aux_sym_6671.AuxStruct54 aux_sym_6671.H aux_sym_6671.aux_sym_4730.Ab
open aux_sym_6671.aux_sym_122 (aux_sym_7129)
open AuxNs1671 (sumDef_94)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {n l : ℕ} {D : AuxStruct54} {G : Type} [Group G] {ρ : Bool → G →* D.aux_sym_5807 3} {𝒯 : Set (Bool → aux_sym_3583 D.n ℝ)} {Λ : Set (aux_sym_5046 D.n ℤ)}
  {U V W : aux_sym_5898 D.n} {x y : aux_sym_3583 D.n ℝ} {v w : aux_sym_5046 D.n ℤ}

theorem aux_sym_8406 {E : Type} [AddCommGroup E] [Module ℚ E] (B : aux_sym_3583 n ℚ →ₗ[ℚ] aux_sym_3583 n ℚ →ₗ[ℚ] E) (a M : aux_sym_5046 n ℚ) :
    ∑ i, ∑ j, (a * M * aᵀ) i j • B (Pi.single i 1) (Pi.single j 1) = ∑ k, ∑ l, M k l • B (a *ᵥ Pi.single k 1) (a *ᵥ Pi.single l 1) := by
  have e : ∀ k, a *ᵥ Pi.single k 1 = ∑ i, a i k • (Pi.single i 1 : aux_sym_3583 n ℚ) := fun k => by
    ext r; simp [Finset.sum_apply, Pi.single_apply]
  have s : ∀ f : Fin n → Fin n → Fin n → Fin n → E, ∑ i, ∑ j, ∑ l, ∑ k, f i j l k = ∑ k, ∑ l, ∑ j, ∑ i, f i j l k := fun f =>
    calc _ = ∑ p : (Fin n × Fin n) × Fin n × Fin n, f p.1.1 p.1.2 p.2.1 p.2.2 := by simp only [Fintype.sum_prod_type]
      _ = _ := by simp only [Fintype.sum_prod_type_right]
  simp only [e, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, Finset.smul_sum, smul_smul, mul_apply, transpose_apply,
    Finset.sum_mul, Finset.sum_smul]
  rw [s]
  simp only [mul_comm, mul_left_comm]
theorem aux_lem_4102 (α : D.aux_sym_5807 3) (h : sumDef_94 D y v w) : sumDef_94 D (aux_sym_47 α.1 y) (α.1.1 * v * α.1⁻¹.1) (α.1.1 * w * α.1⁻¹.1) := by
  obtain ⟨V, N, p, q, t, pr, e⟩ := h
  have aux_sym_1524 := aux_sym_5800.aux_decl_416 α
  refine ⟨_, N, _, q, (aux_sym_5800.aux_sym_6849 α t.1).2.2 t, aux_lem_212 aux_sym_1524 pr, ?_⟩
  have m : ∀ u : aux_sym_5046 D.n ℤ, (α.1.1 * u * α.1⁻¹.1).map (Int.cast : ℤ → ℚ) = aux_sym_7426 ℚ α.1 * u.map Int.cast * aux_sym_7426 ℚ α.1⁻¹ := fun u =>
    (Matrix.map_mul (f := Int.castRingHom ℚ)).trans (congrArg (· * _) (Matrix.map_mul (f := Int.castRingHom ℚ)))
  have i := (aux_eq_lem_10532 (R := ℚ) α.1).2
  have u := (det_ne_zero_lem_7 (R := ℚ) D.mem).isUnit
  have k : aux_sym_7426 ℚ α.1⁻¹ * (aux_sym_9261 D.L ℚ)⁻¹ = (aux_sym_9261 D.L ℚ)⁻¹ * (aux_sym_7426 ℚ α.1)ᵀ := by
    linear_combination (norm := noncomm_ring) -(aux_sym_9261 D.L ℚ)⁻¹ * aux_eq_lem_15457 (R := ℚ) aux_sym_1524 * aux_sym_7426 ℚ α.1⁻¹ * (aux_sym_9261 D.L ℚ)⁻¹ -
      nonsing_inv_mul _ u * aux_sym_7426 ℚ α.1⁻¹ * (aux_sym_9261 D.L ℚ)⁻¹ + (aux_sym_9261 D.L ℚ)⁻¹ * (aux_sym_7426 ℚ α.1)ᵀ * aux_sym_9261 D.L ℚ * (aux_eq_lem_10532 (R := ℚ) α.1).1 * (aux_sym_9261 D.L ℚ)⁻¹ +
      (aux_sym_9261 D.L ℚ)⁻¹ * (aux_sym_7426 ℚ α.1)ᵀ * mul_nonsing_inv _ u
  rw [m, m, m, e, mul_assoc _ (aux_sym_7426 ℚ α.1⁻¹), k, ← mul_assoc, mul_assoc _ (p.map _), mul_smul_comm, smul_mul_assoc]
  generalize v.map (Int.cast : ℤ → ℚ) = z
  refine congrArg _ (Eq.trans ?_ (aux_sym_8406 (LinearMap.mk₂ ℚ (fun a b => ⁅aux_sym_5248 D.L ℚ a, ⁅aux_sym_5248 D.L ℚ b, aux_sym_7426 ℚ α.1 * z * aux_sym_7426 ℚ α.1⁻¹⁆⁆)
    (by simp) (by simp) (by simp) (by simp)) _ _).symm)
  simp only [Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => congrArg _ ?_
  change _ = ⁅ad D.L ℚ _, ⁅ad D.L ℚ _, _⁆⁆
  have j : ∀ A, aux_sym_7426 ℚ α.1⁻¹ * (aux_sym_7426 ℚ α.1 * A) = A := fun A => by rw [← mul_assoc, i, one_mul]
  simp only [aux_eq_lem_8366 aux_sym_1524, Ring.lie_def, mul_sub, sub_mul, mul_assoc, j]

def aux_sym_3574 (C : Set (aux_sym_5046 n ℤ)) (l : ℕ) (P : aux_sym_5046 n ℤ → Prop) : Prop :=
  (∀ w, P w) ∨ ∃ K : Submodule (ZMod l) (aux_sym_5046 n (ZMod l)), (∃ w ∈ C, aux_sym_3555 l w ∉ K) ∧ ∀ w, aux_sym_3555 l w ∉ K → P w
theorem aux_lem_117 {ι : Type} [Fintype ι] {C : Set (aux_sym_5046 n ℤ)} {P : ι → aux_sym_5046 n ℤ → Prop} (hl : l.Prime) (c : Fintype.card ι < l)
    (h : ∀ i, aux_sym_3574 C l (P i)) : ∃ w ∈ Submodule.span ℤ C, ∀ i, P i w := by
  classical
  have := Fact.mk hl
  choose K a b using fun i : {i // ¬ ∀ w, P i w} => (h i).resolve_left i.2
  obtain ⟨u, -, m⟩ := Set.exists_of_ssubset (Submodule.iUnion_ssubset_of_forall_ne_top_of_card_lt Finset.univ
    (fun i => (K i).comap (Submodule.span (ZMod l) (aux_sym_3555 l '' C)).subtype) (fun i e => (a i).elim fun w k =>
      k.2 (Submodule.eq_top_iff'.1 e ⟨_, Submodule.subset_span ⟨w, k.1, rfl⟩⟩)) (by
        rw [ENat.card_eq_coe_fintype_card, ZMod.card]
        exact_mod_cast (Fintype.card_subtype_le _).trans_lt c))
  obtain ⟨w, k, e⟩ : ∃ w ∈ Submodule.span ℤ C, aux_sym_3555 l w = u.1 := Submodule.span_induction
    (p := fun u _ => ∃ w ∈ Submodule.span ℤ C, aux_sym_3555 l w = u) (by rintro _ ⟨w, k, e⟩; exact ⟨w, Submodule.subset_span k, e⟩)
    ⟨0, zero_mem _, by ext; simp⟩ (fun _ _ _ _ ⟨w, k, e⟩ ⟨w', k', e'⟩ => ⟨_, add_mem k k', by rw [← e, ← e']; ext; simp⟩)
    (fun s _ _ ⟨w, k, e⟩ => ⟨_, Submodule.smul_mem _ (s.cast : ℤ) k, by
      rw [← e]; ext; simp only [map_apply, Matrix.smul_apply, smul_eq_mul, Int.cast_mul, ZMod.intCast_cast, ZMod.cast_id', id]⟩) u.2
  exact ⟨w, k, fun i => by_contra fun q => q (b ⟨i, fun z => q (z w)⟩ w fun z => m
    (Set.mem_biUnion (Finset.mem_univ (⟨i, fun z => q (z w)⟩ : {i // ¬ ∀ w, P i w})) (show u.1 ∈ _ from e ▸ z)))⟩
theorem aux_lem_21005 {C : Set (aux_sym_5046 n ℤ)} {P : aux_sym_5046 n ℤ → Prop} {q : Prop} (h : q → aux_sym_3574 C l P) : aux_sym_3574 C l fun w => q → P w := by
  by_cases k : q
  exacts [Or.imp (fun a w _ => a w) (fun ⟨K, a, b⟩ => ⟨K, a, fun w m _ => b w m⟩) (h k), .inl fun _ a => absurd a k]
theorem aux_lem_23433 (α : D.aux_sym_5807 3) {P P' : aux_sym_5046 D.n ℤ → Prop} (k : ∀ w, P (α.1.1 * w * α.1⁻¹.1) → P' w)
    (h : aux_sym_3574 {w | sumDef_94 D (aux_sym_47 α.1 y) (α.1.1 * v * α.1⁻¹.1) w} l P) : aux_sym_3574 {w | sumDef_94 D y v w} l P' := by
  refine h.imp (fun a w => k w (a _)) fun ⟨K, ⟨w, a, b⟩, c⟩ => ⟨K.comap (LinearMap.mulRight _ (aux_sym_3555 l α.1⁻¹.1) ∘ₗ
    LinearMap.mulLeft _ (aux_sym_3555 l α.1.1)), ⟨α.1⁻¹.1 * w * α.1.1, ?_, fun m => b ?_⟩, fun w m => k w (c _ (by rwa [aux_sym_5800.aux_eq_lem_5339, aux_sym_5800.aux_eq_lem_5339]))⟩
  · have := aux_lem_4102 α⁻¹ a
    rw [Subgroup.coe_inv, aux_sym_5800.aux_sym_3653, inv_inv] at this
    simpa only [Set.mem_ofPred_eq, mul_assoc, Units.inv_mul, mul_one, Units.inv_mul_cancel_left] using this
  · have : aux_sym_3555 l α.1.1 * aux_sym_3555 l (α.1⁻¹.1 * w * α.1.1) * aux_sym_3555 l α.1⁻¹.1 ∈ K := m
    simpa only [← aux_sym_5800.aux_eq_lem_5339, mul_assoc, Units.mul_inv, mul_one, Units.mul_inv_cancel_left] using this

def aux_sym_7990 (Λ : Set (aux_sym_5046 D.n ℤ)) (a : aux_sym_3583 D.n ℝ) : Prop := ∀ z : aux_sym_5046 D.n ℝ, (∀ u ∈ submoduleDef_133 Λ, Commute u z) → aux_sym_4596 a a z = 0
theorem aux_lem_11769 {z : aux_sym_5046 D.n ℝ} (h : ∀ u ∈ Λ, Commute (aux_sym_7674 u) z) : ∀ u ∈ submoduleDef_133 Λ, Commute u z := fun u m =>
  sub_eq_zero.1 (mem_of_submodule_linear_map_lem_4 (LinearMap.mulRight ℝ z - LinearMap.mulLeft ℝ z) ⊥ (fun u k => sub_eq_zero.2 (h u k)) u m)
theorem aux_iff_lem_1320 (Λ : Set (aux_sym_5046 D.n ℤ)) : ∃ W : aux_sym_5898 D.n, ∀ a, a ∈ aux_sym_4713 W ↔ aux_sym_7990 Λ a := by
  have f : ∀ (φ : ℝ →ₗ[ℚ] ℚ) (A : aux_sym_5046 D.n ℝ) (z : aux_sym_5046 D.n ℚ), (A * aux_sym_4062 z).map φ = A.map φ * z ∧ (aux_sym_4062 z * A).map φ = z * A.map φ :=
    fun φ A z => by
      constructor <;> ext <;> simp only [aux_sym_4062, mul_apply, map_apply, map_sum] <;> refine Finset.sum_congr rfl fun k _ => ?_
      · rw [mul_comm, ← Rat.smul_def, map_smul, smul_eq_mul, mul_comm]
      · rw [← Rat.smul_def, map_smul, smul_eq_mul]
  have t : ∀ u : aux_sym_5046 D.n ℤ, aux_sym_7674 u = aux_sym_4062 (u.map Int.cast) := fun u => Matrix.ext fun _ _ => (Rat.cast_intCast _).symm
  refine ⟨⨅ (z : aux_sym_5046 D.n ℚ) (_ : ∀ u ∈ Λ, Commute (u.map Int.cast) z),
    LinearMap.eqLocus (LinearMap.mulRight ℚ z ∘ₗ aux_sym_5248 D.L ℚ) (LinearMap.mulLeft ℚ z ∘ₗ aux_sym_5248 D.L ℚ), fun a => ⟨fun m z c => ?_, fun h => ?_⟩⟩
  · refine sub_eq_zero.2 ((aux_lem_31391 (W := LinearMap.eqLocus (LinearMap.mulRight ℝ z ∘ₗ aux_sym_5248 D.L ℝ) (LinearMap.mulLeft ℝ z ∘ₗ aux_sym_5248 D.L ℝ))).2
      (fun b k => ?_) m)
    change ad D.L ℝ _ * z = z * ad D.L ℝ _
    rw [aux_eq_lem_11692]
    refine Matrix.ext fun i j => sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff ℚ _).1 fun φ => ?_)
    have := (Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 k (z.map φ)) fun u q =>
      (f φ z _).2.symm.trans ((congrArg (·.map φ) (t u ▸ (c _ (aux_mem_lem_1948 q)).eq)).trans (f φ z _).1)
    rw [map_sub, sub_eq_zero]
    exact congrFun₂ ((f φ z _).2.trans (Eq.trans this (f φ z _).1.symm)) i j
  · refine aux_lem_33201.2 fun φ => (Submodule.mem_iInf _).2 fun z => (Submodule.mem_iInf _).2 fun c => ?_
    have e : (ad D.L ℝ a).map φ = ad D.L ℚ (φ ∘ a) := by
      ext; simp [ad, Matrix.sum_apply, mul_comm (a _), ← zsmul_eq_mul, mul_comm (φ _)]
    have := congrArg (·.map φ) (sub_eq_zero.1 (h (aux_sym_4062 z) (aux_lem_11769 fun u q => by
      rw [t]; exact (aux_eq_lem_15563 _ _).symm.trans ((congrArg aux_sym_4062 (c u q).eq).trans (aux_eq_lem_15563 _ _)))))
    exact show ad D.L ℚ (φ ∘ a) * z = z * ad D.L ℚ (φ ∘ a) from e ▸ (f φ _ z).1.symm.trans (Eq.trans this (f φ _ z).2)
theorem aux_sym_7990.ad (st : Stab (aux_sym_4596 y y) Λ) (h : aux_sym_7990 Λ x) : aux_sym_7990 Λ (ad D.L ℝ y *ᵥ x) := fun z c => by
  have a := h z c
  have b := h (aux_sym_4596 y y z) fun u m => by
    have p := (c u m).eq
    have q := (c _ (st u m)).eq
    rw [aux_eq_lem_13019] at q ⊢
    change _ * _ = _ * _
    linear_combination (norm := noncomm_ring) aux_sym_6671.ad D.L ℝ y * p - p * aux_sym_6671.ad D.L ℝ y - q
  simp only [aux_eq_lem_13019, aux_eq_lem_5927] at a b ⊢
  linear_combination (norm := noncomm_ring) aux_sym_6671.ad D.L ℝ y * a - a * aux_sym_6671.ad D.L ℝ y - b
def aux_sym_2857 (𝒯 : Set (Bool → aux_sym_3583 D.n ℝ)) (v : aux_sym_5046 D.n ℤ) (y : aux_sym_3583 D.n ℝ) : Prop := ∃ V W, D.AuxNs458 V y ∧ V ≠ ⊥ ∧ V ≤ W ∧ aux_sym_4713 W ⊓ D.pp y ≤ aux_sym_4713 V ∧
  (∀ t ∈ 𝒯, D.aux_sym_5787 W (t false)) ∧ ∀ a ∈ aux_sym_4713 V, aux_sym_4596 a a (aux_sym_7674 v) = 0
theorem aux_decl_24 (lv : F.aux_sym_3085) (F : AuxStruct302 ρ 𝒯) {s} (hs : s ∈ 𝒯) (i : AuxNs262 (ρ false) (ρ false) Λ) (st : Stab (aux_sym_4596 (s false) (s false)) Λ)
    (t : D.AuxNs458 V (s false)) (e : ∀ a ∈ D.pp (s false), a ∈ aux_sym_4713 V ↔ aux_sym_7990 Λ a) (b : aux_sym_7990 Λ x) (ne : ad D.L ℝ (s false) *ᵥ x ≠ 0)
    (z : ∀ a ∈ aux_sym_4713 V, aux_sym_4596 a a (aux_sym_7674 v) = 0) : aux_sym_2857 𝒯 v (s false) := by
  obtain ⟨W, m⟩ := aux_iff_lem_1320 Λ
  have aux_sym_6682 : D.Sub W := fun a p a' p' => aux_iff_lem_1369.1 ((m _).2 fun z c => by
    have u := (m _).1 (aux_sym_7515 p) z c
    have u' := (m _).1 (aux_sym_7515 p') z c
    rw [← aux_eq_lem_7051]
    simp only [aux_eq_lem_13019, aux_eq_lem_5927] at u u' ⊢
    linear_combination (norm := noncomm_ring) ad D.L ℝ (aux_sym_8218 a) * u' + u * ad D.L ℝ (aux_sym_8218 a') - ad D.L ℝ (aux_sym_8218 a') * u - u' * ad D.L ℝ (aux_sym_8218 a))
  have k := @aux_mem_lem_2634 _ _ _ _ _ lv F W fun γ a p => aux_iff_lem_1369.1 (by
    rw [aux_sym_122.eq_of_matrix_lem_167, aux_sym_122.aux_eq_lem_9447]
    refine (m _).2 fun z c => ?_
    have g := aux_sym_3 (ρ false γ)
    have g' := aux_decl_375 (ρ false γ)
    have := (m _).1 (aux_sym_7515 p) (aux_sym_7674 (ρ false γ)⁻¹.1.1 * z * aux_sym_7674 (ρ false γ).1.1) fun u q => by
      have := (c _ (aux_mem_lem_2444 (i γ) u q)).eq
      change _ * _ = _ * _
      generalize aux_sym_7674 (ρ false γ).1.1 = A, aux_sym_7674 (ρ false γ)⁻¹.1.1 = B at *
      linear_combination (norm := noncomm_ring) B * this * A - g' * u * B * z * A + B * z * A * u * g'
    rw [aux_eq_lem_13019] at this ⊢
    rw [aux_eq_lem_2100 lv]
    generalize aux_sym_7674 (ρ false γ).1.1 = A, aux_sym_7674 (ρ false γ)⁻¹.1.1 = B, ad D.L ℝ (aux_sym_8218 a) = X at *
    linear_combination (norm := noncomm_ring) A * this * B - A * X * B * z * g + g * z * A * X * B)
  refine ⟨V, W, t, fun h0 => ne ?_, t.2 W aux_sym_6682 fun a p => (m a).2 ((e a p.2).1 p.1), fun a p => (e a p.2).2 ((m a).1 p.1),
    fun τ hτ => ⟨(F.mem τ hτ).1 _, aux_sym_6682, fun a p => ?_⟩, z⟩
  · refine (aux_lem_31391 (U := V) (W := ⊥)).2 (fun w k => ?_) ((e _ ⟨_, rfl⟩).2 (b.ad st))
    rw [h0, Submodule.mem_bot] at k
    exact k ▸ funext fun _ => Rat.cast_zero
  · rw [← sub_add_cancel (τ false) (s false), aux_sym_5935, add_mulVec]
    exact add_mem (k hτ hs (aux_sym_7515 p)) ((m _).2 (((m _).1 (aux_sym_7515 p)).ad st))

end aux_sym_6671.aux_sym_4730.AuxNs1340
