import Proofs.Matrix.MatrixDetTraceEq43
import Proofs.Matrix.MatrixDetTrace29
import Proofs.Measure.MeasureMatrixSubmodule2

set_option autoImplicit false
noncomputable section
namespace aux_sym_2281.U
open Matrix AuxNs383 aux_sym_2281.B
open aux_sym_9078 (aux_sym_3628 AuxNs196 aux_sym_5458 aux_sym_6975 aux_sym_47 aux_sym_108 aux_sym_5808 aux_sym_822 toR aux_sym_2941 AuxNs382 AuxNs459 aux_sym_1764 auxDef_12687 aux_sym_448 aux_sym_7618 matrixDef_73)
open aux_sym_6671 (MatrixSumStruct ad aux_sym_9261 aux_sym_8060 auxDef_4889)
open AuxNs383.aux_sym_3673.N (aux_sym_9084 aux_sym_3459 aux_eq_lem_16609 aux_eq_lem_170 aux_eq_lem_5275 aux_lem_29280 aux_eq_lem_10303 aux_eq_lem_5658 trace_eq_lem_40 aux_le_lem_5115)
open AuxNs383.aux_sym_3673.N renaming ad → aux_sym_4629
variable {g n m : ℕ} {L : MatrixSumStruct n} {J₀ : Fin n → ℝ}

theorem den {κ : Type} [Fintype κ] (A : κ → AuxNs196 g ℚ) :
    ∃ (D : ℤ) (C : κ → AuxNs196 g ℤ), (D : ℝ) ≠ 0 ∧ ∀ k, aux_sym_3459 (C k) = (D : ℝ) • toR (A k) := by
  obtain ⟨D, h⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ)
    fun p : κ × aux_sym_6975 g × aux_sym_6975 g => A p.1 p.2.1 p.2.2
  choose c hc using h
  exact ⟨D, fun k => of fun i j => c (k, i, j), Int.cast_ne_zero.2 (nonZeroDivisors.ne_zero D.2), fun k =>
    Matrix.ext fun i j => by simpa [aux_sym_3459, toR] using congrArg (Rat.cast : ℚ → ℝ) (hc (k, i, j))⟩

theorem aux_lem_9933 (δ ε : aux_sym_5458 g) (Y) : aux_sym_4629 (δ * ε) Y = aux_sym_4629 δ (aux_sym_4629 ε Y) := by
  rw [aux_eq_lem_170, aux_eq_lem_170, aux_eq_lem_170]
  simp only [_root_.mul_inv_rev, Submonoid.coe_mul, map_mul, mul_assoc]

theorem aux_eq_lem_13811 (Y : AuxNs196 g ℝ) : aux_sym_4629 1 Y = Y := by
  rw [aux_eq_lem_170, inv_one, Submonoid.coe_one, map_one, mul_one, one_mul]

open scoped MatrixOrder in
theorem aux_lem_17924 {P : Matrix (Fin n) (Fin n) ℝ} (h : P.PosDef) :
    ∃ C : ℝ, ∀ X, (P * X).PosSemidef → ∀ i, (P * X) i i ≤ C * X.trace := by
  obtain ⟨c, c0, H⟩ := aux_sym_9078.AuxNs6879.sum_le_of_matrix_lem_34 h.inv
  refine ⟨c⁻¹, fun X p i => (le_inv_mul_iff₀ c0).2 ?_⟩
  obtain ⟨B, e⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.1 p.nonneg
  conv_rhs => rw [← nonsing_inv_mul_cancel_left P X ((isUnit_iff_isUnit_det _).1 h.isUnit), e, ← mul_assoc,
    trace_mul_comm]
  rw [e, mul_apply, Finset.mul_sum]
  exact Finset.sum_le_sum fun k _ => (mul_le_mul_of_nonneg_left ((sq (B k i)).ge.trans
    (Finset.single_le_sum (fun j _ => sq_nonneg (B k j)) (Finset.mem_univ i))) c0.le).trans (H (B k))

theorem index {G A : Type} [Group G] (H : Subgroup G) (f : G → A) (h : (Set.range f).Finite)
    (k : ∀ a b, f a = f b → a * b⁻¹ ∈ H) : H.FiniteIndex := by
  have := h.to_subtype
  have := Finite.of_injective (fun q : G ⧸ H => (⟨f q.out⁻¹, _, rfl⟩ : Set.range f)) fun p q e => by
    rw [← p.out_eq', ← q.out_eq']
    exact QuotientGroup.eq.2 (inv_inv q.out ▸ k _ _ (Subtype.ext_iff.1 e))
  exact H.finiteIndex_of_finite_quotient

variable {c : aux_sym_280 L J₀ g m}

theorem aux_sym_5344 (l1 : AuxNs382) {τ x} (h : c.aux_sym_9773 τ x) (u) :
    aux_sym_822 τ * aux_sym_3178 ℝ c u * aux_sym_822 τ = -aux_sym_3178 ℝ c ((1 + (2 : ℝ) • ad L ℝ x ^ 2) *ᵥ u) := by
  have a := ((l1 g).1 τ h.1.1).1
  rw [h.2] at a ⊢
  rw [add_mulVec, one_mulVec, smul_mulVec, sq, ← mulVec_mulVec, map_add, map_smul, ← aux_eq_lem_9753,
    ← smul_right_inj (two_ne_zero' ℝ), smul_neg, smul_add, smul_sub, ← mul_smul_comm 2 _ (aux_sym_3178 ℝ c _),
    ← smul_mul_assoc 2 (aux_sym_3178 ℝ c _), ← aux_eq_lem_9753, two_smul, two_smul]
  linear_combination (norm := noncomm_ring) a * aux_sym_3178 ℝ c u + aux_sym_3178 ℝ c u * a

theorem aux_sym_3795 (l1 : AuxNs382) {τ x} (h : c.aux_sym_9773 τ x) (w) : aux_sym_822 τ * aux_sym_10856 ℝ c w * aux_sym_822 τ = -aux_sym_10856 ℝ c w := by
  have a := ((l1 g).1 τ h.1.1).1
  rw [h.2] at a ⊢
  rw [← show aux_sym_10856 ℝ c w * c.aux_sym_180 x = c.aux_sym_180 x * _ from ((aux_lem_13279 c w x).smul_right 2).add_right (aux_lem_23420 c w _), mul_assoc, a,
    mul_neg_one]

theorem aux_lem_28132 {γ} (h : auxDef_4889 L J₀ γ) (x) : (1 + (2 : ℝ) • ad L ℝ (aux_sym_7426 ℝ γ *ᵥ x) ^ 2) * aux_sym_7426 ℝ γ =
    aux_sym_7426 ℝ γ * (1 + (2 : ℝ) • ad L ℝ x ^ 2) := by
  rw [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, sq, sq, mul_assoc, ← aux_eq_lem_13218 h, ← mul_assoc,
    ← aux_eq_lem_13218 h, mul_assoc]

theorem aux_sym_251 (aux_sym_3490 : aux_sym_1764) (x w) : aux_sym_2941 (aux_sym_3178 ℝ c x + aux_sym_10856 ℝ c w) := by
  obtain ⟨s, a, b⟩ := (aux_sym_3490 g).2.1
  exact (b _).1 (Submodule.span_mono (Set.image_mono fun A h => (a A).2 (aux_lem_26047 c aux_sym_3490 A h)) ((aux_lem_33201 c _).2 ⟨x, w, rfl⟩))

theorem norm (l1 : AuxNs382) (aux_sym_3490 : aux_sym_1764) (p : J₀ ∈ aux_sym_8060 L) : ∃ C : ℝ, ∀ γ, auxDef_4889 L J₀ γ → ∀ τ, c.aux_sym_9773 τ (aux_sym_7426 ℝ γ *ᵥ J₀) → ∀ i,
    aux_sym_9084 (aux_sym_822 τ) (aux_sym_3178 ℝ c (aux_sym_7426 ℝ γ *ᵥ Pi.single i 1)) (aux_sym_3178 ℝ c (aux_sym_7426 ℝ γ *ᵥ Pi.single i 1)) ≤ C := by
  obtain ⟨C, H⟩ := aux_lem_17924 p.2
  obtain ⟨T, hT⟩ : ∃ T : Matrix (Fin n) (Fin n) ℝ, ∀ u v, u ⬝ᵥ T *ᵥ v = (aux_sym_3178 ℝ c u * aux_sym_3178 ℝ c v).trace :=
    ⟨of fun i j => (toR (c.ρ i) * toR (c.ρ j)).trace, fun u v => by
      rw [aux_eq_lem_11820, aux_eq_lem_11820, Finset.sum_mul_sum]
      simp only [smul_mul_smul_comm, trace_sum, trace_smul, dotProduct, mulVec,
        Finset.mul_sum, of_apply, smul_eq_mul, toR, mul_assoc, mul_comm (v _)]⟩
  have aux_sym_4960 := (conjTranspose_eq_transpose_of_trivial _).symm.trans p.2.1
  refine ⟨C * ((aux_sym_9261 L ℝ)⁻¹ * T).trace, fun γ a τ o i => ?_⟩
  have k : ∀ u v, u ⬝ᵥ (-(aux_sym_9261 L ℝ * (1 + (2 : ℝ) • ad L ℝ J₀ ^ 2)) * (aux_sym_7426 ℝ γ⁻¹ * ((aux_sym_9261 L ℝ)⁻¹ * T * aux_sym_7426 ℝ γ))) *ᵥ v =
      aux_sym_9084 (aux_sym_822 τ) (aux_sym_3178 ℝ c (aux_sym_7426 ℝ γ *ᵥ u)) (aux_sym_3178 ℝ c (aux_sym_7426 ℝ γ *ᵥ v)) := fun u v => by
    rw [aux_sym_9084, aux_sym_5344 l1 o, neg_mul (aux_sym_3178 ℝ c _), trace_neg, ← hT, mulVec_mulVec u, aux_lem_28132 a, ← aux_sym_4960,
      transpose_neg, transpose_mul, aux_eq_lem_13520, neg_mul, neg_mulVec, dotProduct_neg, mul_assoc, ← mul_assoc (aux_sym_9261 L ℝ),
      show aux_sym_9261 L ℝ * aux_sym_7426 ℝ γ⁻¹ = (aux_sym_7426 ℝ γ)ᵀ * aux_sym_9261 L ℝ by
        conv_lhs => rw [← aux_eq_lem_15457 a, mul_assoc, (aux_eq_lem_10532 γ).1, mul_one], mul_assoc, mul_assoc _ T,
      mul_nonsing_inv_cancel_left _ _ (det_ne_zero_lem_7 p).isUnit, ← mul_assoc, ← transpose_mul, ← mulVec_mulVec,
      dotProduct_mulVec, vecMul_transpose, mulVec_mulVec v]
  have := H _ (.of_dotProduct_mulVec_nonneg (aux_lem_10768 fun u v => by
    rw [conjTranspose_eq_transpose_of_trivial, mulVec_transpose, dotProduct_comm, ← dotProduct_mulVec, k, k, aux_sym_9084, aux_sym_9084,
      mul_assoc, trace_mul_comm, ← mul_assoc]) fun u => (aux_le_lem_5115 l1 o.1.1 (by simpa using aux_sym_251 (c := c) aux_sym_3490 _ 0)).trans_eq
        (k u u).symm) i
  rw [trace_mul_comm, mul_assoc _ (aux_sym_7426 ℝ γ), (aux_eq_lem_10532 γ).1, mul_one] at this
  rw [← k, mulVec_single_one, single_one_dotProduct]
  exact this

theorem aux_sym_1125 (l1 : AuxNs382) (aux_sym_1247 : AuxNs459) (aux_sym_3490 : aux_sym_1764) (red : auxDef_12687) (aux_sym_9858 : aux_sym_448) (aux_sym_4813 : aux_sym_7618) (pt : auxDef_2992) : subgroupDef_12 := by
  intro g n m L J₀ c p Γ a hΓ ha
  have o : ∀ γ : Γ, c.aux_sym_9773 (a γ c.τ₀) (aux_sym_7426 ℝ γ.1 *ᵥ J₀) := fun γ => ha γ _ _ (aux_lem_16505 c l1)
  have sg : ∀ (δ : aux_sym_5458 g), ∀ τ ∈ aux_sym_5808 g, aux_sym_47 δ.1 τ ∈ aux_sym_5808 g := fun δ τ s => by
    rw [(aux_sym_1247 g).1]; exact (((aux_sym_1247 g).2.2.2 _ ((aux_sym_1247 g).2.1 _).1).2 _ s).1
  refine ⟨?_, ?_⟩
  · obtain ⟨r, aux_sym_6612, red⟩ := red g
    obtain ⟨r', r1, aux_sym_9858⟩ := aux_sym_9858 g r aux_sym_6612
    obtain ⟨B, aux_sym_4813⟩ := aux_sym_4813 (aux_sym_6975 g) r' r1
    obtain ⟨D, C, aux_sym_1531, hC⟩ := den (Sum.elim c.ρ c.z)
    obtain ⟨N, hN⟩ := norm (c := c) l1 aux_sym_3490 p
    choose δ hδ using fun γ => red _ (o γ).1.1
    obtain ⟨F, f1, f2⟩ : ∃ F : Γ → Fin n ⊕ Fin m → AuxNs196 g ℤ,
        (∀ γ i, matrixDef_73 (F γ (.inl i)) = (D : ℝ) • aux_sym_4629 (δ γ) (aux_sym_3178 ℝ c (aux_sym_7426 ℝ γ.1 *ᵥ Pi.single i 1))) ∧
          ∀ γ k, matrixDef_73 (F γ (.inr k)) = (D : ℝ) • aux_sym_4629 (δ γ) (aux_sym_10856 ℝ c (Pi.single k 1)) :=
      ⟨fun γ k => (δ γ).1 * Sum.elim (fun i => ∑ j, γ.1.1 j i • C (.inl j)) (fun k => C (.inr k)) k * (δ γ)⁻¹.1,
        fun γ i => by
          rw [← map_smul, aux_eq_lem_170, mulVec_single_one, aux_eq_lem_11820, Finset.smul_sum]
          refine (map_mul aux_sym_3459 _ _).trans (congrArg (· * _) ((map_mul aux_sym_3459 _ _).trans (congrArg _
            ((map_sum aux_sym_3459 _ _).trans (Finset.sum_congr rfl fun j _ => ?_)))))
          rw [map_zsmul, hC, ← Int.cast_smul_eq_zsmul ℝ, smul_comm]
          rfl, fun γ k => by
          rw [← map_smul, aux_eq_lem_170, aux_sym_10856, Fintype.linearCombination_apply_single, one_smul]
          exact (map_mul aux_sym_3459 _ _).trans (congrArg (· * _) ((map_mul aux_sym_3459 _ _).trans (congrArg _ (hC (.inr k)))))⟩
    have g1 : ∀ γ v, aux_sym_4629 (δ γ) (aux_sym_3178 ℝ c (aux_sym_7426 ℝ γ.1 *ᵥ v)) = ∑ i, (v i / D) • matrixDef_73 (F γ (.inl i)) := fun γ v => by
      simp only [f1, smul_smul, div_mul_cancel₀ _ aux_sym_1531, ← map_smul, ← mulVec_smul, ← map_sum, ← mulVec_sum,
        ← pi_eq_sum_univ']
    have g2 : ∀ γ w, aux_sym_4629 (δ γ) (aux_sym_10856 ℝ c w) = ∑ i, (w i / D) • matrixDef_73 (F γ (.inr i)) := fun γ v => by
      simp only [f2, smul_smul, div_mul_cancel₀ _ aux_sym_1531, ← map_smul, ← map_sum, ← pi_eq_sum_univ']
    have s1 : ∀ x, aux_sym_2941 (aux_sym_3178 ℝ c x) := fun x => by simpa using aux_sym_251 (c := c) aux_sym_3490 x 0
    have s2 : ∀ w, aux_sym_2941 (aux_sym_10856 ℝ c w) := fun w => by simpa using aux_sym_251 (c := c) aux_sym_3490 0 w
    obtain ⟨ν, hν⟩ := ((Set.finite_range fun k => (-aux_sym_10856 ℝ c (Pi.single k 1) * aux_sym_10856 ℝ c (Pi.single k 1)).trace).insert
      N).insert 1 |>.bddAbove
    have aux_sym_2926 : ∀ γ k i j, |(F γ k i j : ℝ)| ≤ B * (D * (D * ν)) := fun γ k => by
      have s := (o γ).1.1
      have d := mul_self_pos.2 aux_sym_1531
      refine aux_sym_4813 _ _ _ (Set.range (F γ)) (aux_sym_9858 _ (hδ γ)).1 (mul_assoc (D : ℝ) _ _ ▸ mul_pos d
        (one_pos.trans_le (hν (.inl rfl)))) ?_ _ ⟨k, rfl⟩ ?_
      · rintro _ ⟨j | j, rfl⟩ <;> simp only [f1, f2, transpose_smul, smul_mul_assoc, mul_smul_comm, trace_smul,
          smul_eq_mul, ← mul_assoc (D : ℝ)] <;> refine mul_le_mul_of_nonneg_left ?_ d.le
        · rw [trace_eq_lem_40 l1 (sg _ _ s) (aux_lem_29280 _ (s1 _)), aux_eq_lem_10303 aux_sym_1247 _ s, aux_eq_lem_5275]
          exact (hN _ (hΓ _ γ.2) _ (o γ) j).trans (hν (.inr (.inl rfl)))
        · rw [trace_eq_lem_40 l1 (sg _ _ s) (aux_lem_29280 _ (s2 _)), aux_eq_lem_10303 aux_sym_1247 _ s, aux_eq_lem_5275, aux_sym_9084, aux_sym_3795 l1 (o γ)]
          exact hν (.inr (.inr ⟨j, rfl⟩))
      · obtain k | k := k <;> simp only [f1, f2, transpose_smul, smul_mul_assoc, mul_smul_comm] <;>
          refine Submodule.smul_mem _ _ ?_
        · rw [aux_eq_lem_5658 l1 (sg _ _ s) (aux_lem_29280 _ (s1 _)), aux_eq_lem_10303 aux_sym_1247 _ s, ← map_mul, ← map_mul, aux_sym_5344 l1 (o γ), map_neg,
            mulVec_mulVec, show _ * aux_sym_7426 ℝ γ.1 = _ from aux_lem_28132 (hΓ _ γ.2) J₀, ← mulVec_mulVec, g1]
          exact neg_mem (sum_mem fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, ⟨_, rfl⟩, rfl⟩))
        · rw [aux_eq_lem_5658 l1 (sg _ _ s) (aux_lem_29280 _ (s2 _)), aux_eq_lem_10303 aux_sym_1247 _ s, ← map_mul, ← map_mul, aux_sym_3795 l1 (o γ), map_neg, g2]
          exact neg_mem (sum_mem fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, ⟨_, rfl⟩, rfl⟩))
    obtain ⟨b, hb⟩ := exists_nat_ge (B * (D * (D * ν)))
    have aux_sym_1850 : ∀ (ε : aux_sym_5458 g) Y, aux_sym_4629 ε⁻¹ (aux_sym_4629 ε Y) = Y := fun ε Y => by rw [← aux_lem_9933, inv_mul_cancel, aux_eq_lem_13811]
    let H : Subgroup Γ :=
      { carrier := {γ | ∃ ε, (∀ v, aux_sym_4629 ε (aux_sym_3178 ℝ c v) = aux_sym_3178 ℝ c (aux_sym_7426 ℝ γ.1 *ᵥ v)) ∧ ∀ w, aux_sym_4629 ε (aux_sym_10856 ℝ c w) = aux_sym_10856 ℝ c w}
        one_mem' := ⟨1, fun v => by rw [aux_eq_lem_13811, Subgroup.coe_one, aux_eq_lem_9070, one_mulVec], fun _ => aux_eq_lem_13811 _⟩
        mul_mem' := fun ⟨ε, a, b⟩ ⟨ε', a', b'⟩ => ⟨ε * ε', fun v => by
          rw [aux_lem_9933, a', a, Subgroup.coe_mul, aux_eq_lem_4990, mulVec_mulVec], fun w => by rw [aux_lem_9933, b', b]⟩
        inv_mem' := fun {γ} ⟨ε, a, b⟩ => ⟨ε⁻¹, fun v => by
          rw [← aux_sym_1850 ε (aux_sym_3178 ℝ c (_ *ᵥ _)), a, mulVec_mulVec, Subgroup.coe_inv, (aux_eq_lem_10532 γ.1).1, one_mulVec],
          fun w => (congrArg _ (b w).symm).trans (aux_sym_1850 _ _)⟩ }
    refine ⟨H, index H F ((Set.Finite.pi' fun _ => Set.Finite.pi' fun _ => Set.Finite.pi' fun _ =>
      Set.finite_Icc (-b : ℤ) b).subset (by
        rintro _ ⟨γ, rfl⟩ k i j
        exact abs_le.1 (by exact_mod_cast (aux_sym_2926 γ k i j).trans hb))) fun γ γ' e => ⟨(δ γ)⁻¹ * δ γ', fun v => ?_,
          fun w => by rw [aux_lem_9933, g2, ← e, ← g2, aux_sym_1850]⟩, fun γ ⟨ε, e1, e2⟩ => ⟨ε, Subgroup.subset_closure fun A h => ?_,
            fun τ h => ?_⟩⟩
    · rw [Subgroup.coe_mul, aux_eq_lem_4990, ← mulVec_mulVec, ← aux_sym_1850 (δ γ) (aux_sym_3178 ℝ c (_ *ᵥ _)), g1, e, ← g1, mulVec_mulVec,
        Subgroup.coe_inv, (aux_eq_lem_10532 γ'.1).1, one_mulVec, aux_lem_9933]
    · obtain ⟨x, w, rfl⟩ := (aux_iff_lem_1141 c A).1 h
      refine ⟨_, (aux_iff_lem_1141 c _).2 ⟨aux_sym_7426 ℚ γ.1 *ᵥ x, w, rfl⟩, ?_⟩
      change aux_sym_3459 _ * toR _ = toR _ * aux_sym_3459 _
      rw [aux_eq_lem_1742, aux_eq_lem_1742, aux_eq_lem_799, aux_eq_lem_799, aux_eq_lem_15426, show (fun i => ((aux_sym_7426 ℚ γ.1 *ᵥ x) i : ℝ)) = aux_sym_7426 ℝ γ.1 *ᵥ fun i => x i from
        funext fun i => by simp [mulVec, dotProduct], ← e1]
      conv_rhs => rw [← e2, ← map_add, aux_eq_lem_170, mul_assoc, aux_eq_lem_16609, mul_one]
    · obtain ⟨x, -, q⟩ := pt g n m L J₀ c p τ h
      refine (l1 g).2.1 (ha γ _ _ q).1.1 (sg _ _ h.1) ?_
      rw [(ha γ _ _ q).2, aux_eq_lem_10303 aux_sym_1247 _ h.1, q.2, aux_eq_lem_5116, aux_eq_lem_5116, map_add, map_smul, e1, e2]
      rfl
  · obtain ⟨r, aux_sym_6612, H⟩ := aux_sym_9078.AuxNs6879.sum_le_of_matrix_lem_34 p.2
    choose b hb using fun j => exists_nat_ge
      ((-(aux_sym_9261 L ℝ * (1 + (2 : ℝ) • ad L ℝ J₀ ^ 2)) : Matrix _ _ ℝ) j j / r)
    refine .of_finite_image (f := fun γ : Γ => γ.1.1) ((Set.Finite.pi' fun _ => Set.Finite.pi' fun j =>
      Set.finite_Icc (-b j : ℤ) (b j)).subset ?_) fun _ _ _ _ e => Subtype.ext (Units.ext e)
    rintro _ ⟨γ, h, rfl⟩ i j
    have e : aux_sym_7426 ℝ γ.1 *ᵥ J₀ = J₀ := aux_injective_lem_323 c ((o γ).2.symm.trans ((congrArg aux_sym_822 (h _ (aux_lem_16505 c l1).1)).trans (aux_lem_16505 c l1).2))
    have t := aux_lem_28132 (hΓ _ γ.2) J₀
    have := (mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun k _ => sq_nonneg _) (Finset.mem_univ i)) aux_sym_6612.le).trans
      (H (aux_sym_7426 ℝ γ.1 *ᵥ Pi.single j 1))
    rw [e] at t
    rw [mulVec_mulVec, neg_mul, mul_assoc, t, ← mul_assoc, dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose,
      mulVec_mulVec, mul_neg, ← mul_assoc, ← mul_assoc, aux_eq_lem_15457 (hΓ _ γ.2), mulVec_single_one, mulVec_single_one,
      dotProduct_single_one, ← le_div_iff₀' aux_sym_6612] at this
    have k : γ.1.1 i j ^ 2 ≤ b j := by exact_mod_cast show ((γ.1.1 i j : ℤ) : ℝ) ^ 2 ≤ b j from this.trans (hb j)
    exact abs_le.1 ((Int.le_self_sq _).trans ((sq_abs _).trans_le k))

end aux_sym_2281.U
