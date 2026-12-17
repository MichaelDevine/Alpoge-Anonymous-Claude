import Proofs.Matrix.MatrixTraceSubmodule15
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_2962.AuxNs5054
open Matrix Complex Filter Topology aux_sym_6671.L AuxNs1657 AuxNs3862
variable {D : AuxStruct54} {N M : ℕ} {u v : aux_sym_5046 D.n ℤ} {γ β : aux_sym_5527 D.n} {y : aux_sym_3583 D.n ℝ}

theorem aux_decl_202 (c2 : F.aux_sym_2246) (h : γ ∈ D.aux_sym_5807 3) (hy : y ∈ D.X) (e : aux_sym_47 γ y = y) : γ = 1 := by
  have b : aux_sym_4713 (⊥ : aux_sym_5898 D.n) = ⊥ := le_bot_iff.1 (aux_lem_31391.2 fun x a => by
    rw [show x = 0 from a]; exact funext fun _ => Rat.cast_zero)
  have w : D.aux_sym_179 ⊥ y = {y} := Set.ext fun x => ⟨fun a => sub_eq_zero.1 (b.le a.2), fun a => by
    rw [show x = y from a]; exact ⟨hy, by rw [sub_self]; exact zero_mem _⟩⟩
  have := (c2 D ⊥ y γ h ⟨⟨hy, fun x a z _ => by rw [show x = 0 from a, aux_eq_zero_lem_1359, zero_mulVec]; rfl, fun x a => by
    rw [show aux_sym_8218 x = 0 from b.le (aux_sym_7515 a), mulVec_zero]; exact zero_mem _⟩, fun _ _ _ => bot_le⟩ (by rw [w, Set.image_singleton, e])).2
  exact Units.ext (Matrix.map_injective (Int.cast_injective (α := ℚ)) ((mulVec_injective (funext fun z => (this z (aux_iff_lem_1823.2 fun x a => by
    rw [show x = 0 from a, aux_eq_zero_lem_1359, zero_mulVec])).trans (one_mulVec z).symm)).trans aux_eq_lem_9070.symm))
def aux_sym_10149 (D : AuxStruct54) (a : aux_sym_3583 D.n ℤ) : Prop := ∀ x ∈ D.X, ad D.L ℝ x *ᵥ aux_sym_8218 (aux_sym_7755 a) = 0
def aux_sym_9497 {R : Type} [CommRing R] (z : aux_sym_5046 D.n R) : Prop := aux_sym_6671.N.AuxNs120 D z ∧ ∀ a, aux_sym_10149 D a → z *ᵥ (Int.castRingHom R ∘ a) = Int.castRingHom R ∘ a
section
variable {R : Type} [CommRing R] {z z' : aux_sym_5046 D.n R}
theorem aux_sym_9497.mul (a : aux_sym_9497 z) (b : aux_sym_9497 z') : aux_sym_9497 (z * z') := ⟨aux_lem_16729 a.1 b.1, fun x h => by rw [← mulVec_mulVec, b.2 x h, a.2 x h]⟩
theorem aux_sym_9497.aux_decl_130 (a : aux_sym_9497 z) : aux_sym_9497 z⁻¹ := ⟨aux_lem_19507 a.1, fun x h => by
  conv_lhs => rw [← a.2 x h, mulVec_mulVec, nonsing_inv_mul _ a.1.1, one_mulVec]⟩
theorem aux_lem_28238 (el : nhdsNormExpDef) (h : γ ∈ D.aux_sym_5807 3) : aux_sym_9497 (aux_sym_3395 R γ.1) :=
  ⟨aux_lem_20448 _ ⟨(isUnit_iff_isUnit_det _).1 γ.isUnit, (((aux_lem_8125 D 3).1 γ).1 h).1.1⟩, fun a k => by
    have := ((el D).2.2.1 γ h).2 (aux_sym_7755 a) k
    rw [aux_eq_lem_2050, show γ.1 *ᵥ a = a from funext fun i => Int.cast_injective (α := ℚ)
      ((congrFun (aux_eq_lem_2050 (Int.castRingHom ℚ) γ.1 a) i).symm.trans (congrFun this i))]⟩
end
theorem aux_iff_lem_1460 : aux_sym_9497 (aux_sym_3395 (ZMod N) u) ↔ IsUnit (aux_sym_3395 (ZMod N) u) ∧ ∀ a, aux_sym_2711 N (u * ad D.L ℤ a) (ad D.L ℤ (u *ᵥ a) * u) ∧
    (aux_sym_10149 D a → ∀ i, (N : ℤ) ∣ (u *ᵥ a - a) i) := by
  have k : ∀ a, aux_sym_3395 (ZMod N) u *ᵥ (Int.castRingHom _ ∘ a) = Int.castRingHom _ ∘ a ↔ ∀ i, (N : ℤ) ∣ (u *ᵥ a - a) i := fun a => by
    rw [aux_eq_lem_2050, funext_iff]
    exact forall_congr' fun i => eq_comm.trans (ZMod.intCast_eq_intCast_iff_dvd_sub (a i) _ N)
  refine ⟨fun h => ⟨aux_lem_14198 h.1, fun a => ⟨aux_iff_lem_1224.2 (by rw [map_mul, map_mul, aux_eq_lem_10227, aux_eq_lem_10227, ← aux_eq_lem_2050, h.1.2]), fun c => (k a).1 (h.2 a c)⟩⟩,
    fun h => ⟨⟨(isUnit_iff_isUnit_det _).1 h.1, (MatrixTraceNs8.aux_iff_lem_423 _ u).2 fun j => aux_iff_lem_1224.1 (h.2 _).1⟩, fun a c => (k a).2 ((h.2 a).2 c)⟩⟩
theorem aux_lem_24660 (h : γ ∈ D.aux_sym_5807 3) (e : aux_sym_3395 (ZMod N) γ.1 = 1) : γ ∈ D.aux_sym_5807 N :=
  ((aux_lem_8125 D N).1 γ).2 ⟨(((aux_lem_8125 D 3).1 γ).1 h).1, aux_iff_lem_1224.2 (e.trans (map_one _).symm)⟩
theorem aux_decl_44 (h : M ∣ N) (e : aux_sym_3395 (ZMod N) u = aux_sym_3395 (ZMod N) v) : aux_sym_3395 (ZMod M) u = aux_sym_3395 (ZMod M) v :=
  aux_iff_lem_1224.1 fun i j => (Int.natCast_dvd_natCast.2 h).trans (aux_iff_lem_1224.2 e i j)

theorem aux_sym_7989 (aux_sym_10256 : F.aux_sym_3740) (aux_sym_2926 : MatrixSubmoduleNs20.aux_sym_10117) (aux_sym_2 : aux_sym_6966) (aux_sym_8116 : complexEventuallyNhdsDef_17) (D : AuxStruct54) : ∃ (N₁ : ℕ) (ι : Type) (_ : Fintype ι) (γ : ι → aux_sym_5527 D.n), 0 < N₁ ∧
    (∀ i, γ i ∈ D.aux_sym_5807 3) ∧ ∀ M u v, aux_sym_9497 (aux_sym_3395 (ZMod (N₁ * M)) u) → aux_sym_9497 (aux_sym_3395 (ZMod (N₁ * M)) v) → (∀ i, ∃ b : aux_sym_5046 D.n (ZMod (N₁ * M)),
      aux_sym_3395 (ZMod (N₁ * M)) u * aux_sym_3395 (ZMod (N₁ * M)) (γ i).1 = b * aux_sym_3395 (ZMod (N₁ * M)) u ∧
        aux_sym_3395 (ZMod (N₁ * M)) v * aux_sym_3395 (ZMod (N₁ * M)) (γ i).1 = b * aux_sym_3395 (ZMod (N₁ * M)) v) → aux_sym_2711 M u v := by
  obtain ⟨e, he, -⟩ := aux_sym_2 D
  obtain ⟨V, t, s, sp⟩ := aux_sym_2926 D 3 three_pos dvd_rfl
  obtain ⟨π, h, aux_sym_5923⟩ := aux_decl_188 aux_sym_10256 aux_sym_2 aux_sym_8116 he t s
  choose n c g hg using fun i => Submodule.mem_span_set'.1 (sp _ (aux_sym_5923 (Pi.single i 1)))
  choose γ h_step_37974 h_step_44019 using fun i j => (g i j).2
  obtain ⟨⟨b, aux_sym_3389⟩, hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ)
    (Sum.elim (fun p : Σ i, Fin (n i) => c p.1 p.2) fun p : Fin D.n × Fin D.n => π p.1 p.2)
  choose z hz using hb
  have aux_sym_5270 : (aux_sym_9261 D.L ℤ).det ≠ 0 := fun k => det_ne_zero_lem_7 (R := ℚ) D.mem (by
    rw [show aux_sym_9261 D.L ℚ = aux_sym_3395 ℚ (aux_sym_9261 D.L ℤ) from rfl, ← RingHom.map_det, k, map_zero])
  have aux_sym_3759 := Int.natAbs_pos.2 (mul_ne_zero aux_sym_5270 (nonZeroDivisors.ne_zero aux_sym_3389))
  refine ⟨_, Σ i, Fin (n i), inferInstance, fun p => γ p.1 p.2, aux_sym_3759, fun p => h_step_37974 _ _, fun M u v hu aux_sym_6589 H l i => ?_⟩
  obtain ⟨a, ha⟩ : ∃ a : aux_sym_3583 D.n ℤ, Int.castRingHom ℚ ∘ a = b • π *ᵥ Pi.single i 1 :=
    ⟨fun k => z (.inr (k, i)), funext fun k => (hz _).trans (by simp)⟩
  have a1 : ad D.L ℤ a = ∑ j, z (.inl ⟨i, j⟩) • ((γ i j).1 - 1) := Matrix.map_injective (Int.cast_injective (α := ℚ)) (by
    show aux_sym_3395 ℚ _ = aux_sym_3395 ℚ _
    rw [aux_eq_lem_10227, ha, aux_eq_lem_15803, map_zsmul, ← aux_eq_lem_15803, ← hg, map_sum, Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ => by
      rw [map_zsmul, map_sub, map_one, ← h_step_44019, ← smul_assoc, ← Int.cast_smul_eq_zsmul ℚ (z _)]
      exact congrArg (· • _) (hz (.inl ⟨i, j⟩)).symm)
  have a2 : aux_sym_10149 D (b • Pi.single i 1 - a) := fun y hy => by
    have e0 : aux_sym_7755 (b • Pi.single i 1 - a) = (1 - π) *ᵥ (b • Pi.single i 1) := by
      rw [sub_mulVec, one_mulVec, mulVec_smul, ← ha, ← aux_sym_9171 (Int.castRingHom ℚ)]
      exact funext fun k => by simp [aux_sym_7755]
    have := (he.2 (aux_sym_8218 (aux_sym_7755 (b • Pi.single i 1 - a)))).2 y hy
    rwa [show e *ᵥ _ = 0 by rw [e0, ← eq_of_matrix_lem_481, mulVec_mulVec, show aux_sym_4062 (1 - π) = aux_sym_4062 1 - aux_sym_4062 π from map_sub (aux_sym_3042 ℝ) _ _, aux_eq_lem_4667, mul_sub,
      mul_one, h.aux_sym_2, sub_self, zero_mulVec], sub_zero] at this
  refine Int.dvd_of_mul_dvd_mul_left (Nat.cast_ne_zero.2 aux_sym_3759.ne') ?_
  rw [← Nat.cast_mul, Int.natCast_natAbs, ← abs_dvd_abs, abs_mul, abs_abs, ← abs_mul, abs_dvd_abs, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  generalize ((aux_sym_9261 D.L ℤ).det * b).natAbs * M = N at *
  have w := aux_sym_6589.aux_decl_130.mul hu
  have aux_sym_6643 := mul_nonsing_inv_cancel_left _ (aux_sym_3395 (ZMod N) u) aux_sym_6589.1.1
  have aux_sym_3055 : ∀ j, (aux_sym_3395 (ZMod N) v)⁻¹ * aux_sym_3395 (ZMod N) u * aux_sym_3395 (ZMod N) (γ i j).1 = aux_sym_3395 (ZMod N) (γ i j).1 * ((aux_sym_3395 (ZMod N) v)⁻¹ * aux_sym_3395 (ZMod N) u) := fun j =>
    (aux_lem_14198 aux_sym_6589.1).mul_left_cancel (by
      obtain ⟨c, c1, c2⟩ := H ⟨i, j⟩
      rw [← mul_assoc, aux_sym_6643, ← mul_assoc, c1, c2, mul_assoc, aux_sym_6643])
  generalize (aux_sym_3395 (ZMod N) v)⁻¹ * aux_sym_3395 (ZMod N) u = x at *
  have aux_sym_2416 : ad D.L (ZMod N) ((x - 1) *ᵥ (Int.castRingHom _ ∘ a)) = 0 := by
    rw [sub_mulVec, one_mulVec, aux_sym_6328, sub_eq_zero]
    refine (aux_lem_14198 w.1).mul_right_cancel ?_
    rw [← w.1.2, ← aux_eq_lem_10227, a1, map_sum, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by
      rw [map_zsmul, map_sub, map_one, mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, aux_sym_3055, mul_one, one_mul]
  have aux_sym_9490 : (x - 1) *ᵥ (Int.castRingHom _ ∘ a) = b • (x - 1) *ᵥ Pi.single i 1 := by
    have := w.2 _ a2
    rw [show Int.castRingHom (ZMod N) ∘ (b • Pi.single i 1 - a) = b • Pi.single i 1 - Int.castRingHom _ ∘ a from by
      rw [← aux_sym_9171 (Int.castRingHom (ZMod N))]; exact funext fun k => by simp, mulVec_sub, sub_eq_sub_iff_sub_eq_sub] at this
    rw [← mulVec_smul, sub_mulVec, sub_mulVec, one_mulVec, one_mulVec, this]
  have aux_sym_4648 := congrArg (fun t => (aux_sym_3395 (ZMod N) v *ᵥ (aux_sym_9261 D.L (ZMod N)).adjugate *ᵥ t) l)
    (show aux_sym_9261 D.L (ZMod N) *ᵥ (b • (x - 1) *ᵥ Pi.single i 1) = 0 from funext fun k => by
      rw [← single_one_dotProduct k (_ *ᵥ _), trace_eq_lem_82, ← aux_sym_9490, aux_sym_2416, mul_zero, trace_zero]; rfl)
  simp only [mulVec_zero] at aux_sym_4648
  rw [mulVec_mulVec _ (adjugate _), adjugate_mul, smul_mulVec, one_mulVec, mulVec_smul, mulVec_smul, mulVec_mulVec, mul_sub, aux_sym_6643,
    mul_one, ← map_sub, mulVec_single_one, show aux_sym_9261 D.L (ZMod N) = aux_sym_3395 (ZMod N) (aux_sym_9261 D.L ℤ) from rfl, ← RingHom.map_det] at aux_sym_4648
  simpa [mul_assoc] using aux_sym_4648

theorem aux_sym_168 (T : Set ℂ) (f : T.Finite) (h : ∀ z ∈ T, IsAlgebraic ℚ z) :
    ∃ ζ, IsAlgebraic ℚ ζ ∧ ∀ σ : ℂ ≃+* ℂ, σ ζ = ζ → ∀ z ∈ T, σ z = z := by
  haveI := f.to_subtype
  haveI : FiniteDimensional ℚ (IntermediateField.adjoin ℚ T) := IntermediateField.finiteDimensional_adjoin fun z hz => (h z hz).isIntegral
  obtain ⟨ζ, hζ⟩ := Field.exists_primitive_element ℚ (IntermediateField.adjoin ℚ T)
  refine ⟨ζ, (Algebra.IsAlgebraic.isAlgebraic ζ).algHom (IntermediateField.val _), fun τ hτ z hz => ?_⟩
  have f : ∀ z : IntermediateField.adjoin ℚ T, τ z = z := fun z => by
    have hz : z ∈ IntermediateField.adjoin ℚ {ζ} := hζ ▸ trivial
    induction hz using IntermediateField.adjoin_induction with
    | mem x hx => rw [hx]; exact hτ
    | algebraMap q => simp
    | add x y _ _ hx hy => rw [IntermediateField.coe_add, map_add, hx, hy]
    | mul x y _ _ hx hy => rw [IntermediateField.coe_mul, map_mul, hx, hy]
    | inv x _ hx => rw [IntermediateField.coe_inv, map_inv₀, hx]
  exact f ⟨z, IntermediateField.subset_adjoin _ _ hz⟩

end aux_sym_6671.aux_sym_2962.AuxNs5054
