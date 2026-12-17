import Mathlib
import Proofs.Matrix.MatrixDetFinrank24

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_6929
open Matrix
open L (aux_sym_10576)

section gen
variable {n : ℕ} {L : MatrixSumStruct n} {K : Type} [Field K] {v : Val K}

theorem aux_eq_lem_6810 {A B : aux_sym_5046 n K} (h : ∀ y, A *ᵥ y = B *ᵥ y) : A = B :=
  Matrix.toLin'.injective (LinearMap.ext fun y => by simpa [Matrix.toLin'_apply] using h y)

theorem of_matrix_lem_191 {ι κ : Type} {r s : ℝ} {A : Matrix ι κ K} (h : aux_sym_8736 v r A) (e : r ≤ s) : aux_sym_8736 v s A :=
  fun i j => (h i j).trans e
theorem aux_lem_25741 {ι : Type} {r s : ℝ} {x : ι → K} (h : AuxNs34 v r x) (e : r ≤ s) : AuxNs34 v s x := fun i => (h i).trans e
theorem aux_lem_3687 {ι : Type} {r : ℝ} {x y : ι → K} (a : AuxNs34 v r x) (b : AuxNs34 v r y) : AuxNs34 v r (x - y) := by
  rw [sub_eq_add_neg]; exact AuxNs34.add a fun i => by simpa using b i
theorem aux_lem_17487 {ι : Type} {r : ℝ} (h : 0 ≤ r) : AuxNs34 v r (0 : ι → K) := fun i => by simpa using h

theorem aux_iff_lem_596 {h y : aux_sym_3583 n K} {i : ℤ} : y ∈ wt L h i ↔ ad L K h *ᵥ y = (i : K) • y := by
  simp [wt, Module.End.mem_eigenspace_iff]

theorem aux_mem_lem_332 {h y : aux_sym_3583 n K} {i j : ℤ} (hj : j ≤ i) (hy : y ∈ wt L h j) : y ∈ lo L h i :=
  (le_iSup₂ (f := fun j (_ : j ≤ i) => wt L h j) j hj) hy

theorem aux_mem_lem_1646 {h : aux_sym_3583 n K} {M : aux_sym_5046 n K} (hM : M * ad L K h = ad L K h * M) {j : ℤ} {y : aux_sym_3583 n K}
    (hy : y ∈ wt L h j) : M *ᵥ y ∈ wt L h j := by
  rw [aux_iff_lem_596] at *
  rw [mulVec_mulVec, ← hM, ← mulVec_mulVec, hy, mulVec_smul]

theorem aux_mem_lem_1832 {h : aux_sym_3583 n K} {M : aux_sym_5046 n K} (hM : M * ad L K h = ad L K h * M) (i : ℤ) {y : aux_sym_3583 n K}
    (hy : y ∈ lo L h i) : M *ᵥ y ∈ lo L h i := by
  have : lo L h i ≤ (lo L h i).comap M.mulVecLin := iSup₂_le fun j hj z hz => by
    simp only [Submodule.mem_comap, Matrix.mulVecLin_apply]
    exact aux_mem_lem_332 hj (aux_mem_lem_1646 hM hz)
  exact this hy

theorem aux_eq_lem_9630 {c : ℕ} {h : aux_sym_3583 n K} (hz : aux_sym_9732 L c h) {A B : aux_sym_5046 n K}
    (e : ∀ i ∈ Set.Icc (-c : ℤ) c, ∀ y ∈ wt L h i, A *ᵥ y = B *ᵥ y) : A = B := by
  apply aux_eq_lem_6810
  intro y
  have hle : (⨆ i ∈ Set.Icc (-c : ℤ) c, wt L h i) ≤ LinearMap.ker (A - B).mulVecLin :=
    iSup₂_le fun i hi z hz => by simp [sub_mulVec, e i hi z hz]
  have : y ∈ LinearMap.ker (A - B).mulVecLin := hle (by unfold aux_sym_9732 at hz; rw [hz]; exact Submodule.mem_top)
  simpa [sub_mulVec, sub_eq_zero] using this

theorem aux_lem_2156 {c c' : ℕ} {h : aux_sym_3583 n K} (hz : aux_sym_9732 L c h) (hc : c ≤ c') : aux_sym_9732 L c' h := by
  unfold aux_sym_9732 at *
  exact top_unique (hz.symm.le.trans (biSup_mono fun i hi => ⟨by have := hi.1; omega, by have := hi.2; omega⟩))

theorem aux_eq_lem_10247 {z : aux_sym_5046 n K} (hz : z ∈ aux_sym_5619 L K) (a : aux_sym_3583 n K) : ad L K (z *ᵥ a) = z * ad L K a := aux_eq_lem_6810 fun y => by
  have hz' : ∀ x, z * ad L K x = ad L K x * z := hz
  rw [aux_sym_6671.L.aux_eq_lem_10312, mulVec_mulVec, ← hz' y, ← mulVec_mulVec, aux_sym_6671.L.aux_eq_lem_10312 y a, mulVec_neg, neg_neg, mulVec_mulVec]

theorem aux_eq_lem_14268 {g : GL (Fin n) K} (h : g ∈ G L K) : (aux_sym_10576 L g.1 ∧ aux_sym_10576 L g⁻¹.1) ∧
    (∀ z ∈ aux_sym_5619 L K, z * g.1 = g.1 * z) ∧ (∀ z ∈ aux_sym_5619 L K, z * g⁻¹.1 = g⁻¹.1 * z) := by
  obtain ⟨h1, h2⟩ := Subgroup.mem_inf.1 h
  have a := (Submonoid.mem_units_iff _ _).1 h1
  have b := (Submonoid.mem_units_iff _ _).1 h2
  exact ⟨a, fun z hz => Submonoid.mem_centralizer_iff.1 b.1 z hz, fun z hz => Submonoid.mem_centralizer_iff.1 b.2 z hz⟩

theorem aux_eq_lem_5937 {S : Set (aux_sym_5046 n K)} {g : GL (Fin n) K} (h : g ∈ aux_decl_411 S) :
    (∀ z ∈ S, z * g.1 = g.1 * z) ∧ (∀ z ∈ S, z * g⁻¹.1 = g⁻¹.1 * z) := by
  have b := (Submonoid.mem_units_iff _ _).1 h
  exact ⟨fun z hz => Submonoid.mem_centralizer_iff.1 b.1 z hz, fun z hz => Submonoid.mem_centralizer_iff.1 b.2 z hz⟩

theorem aux_mem_lem_1396 {S T : Set (aux_sym_5046 n K)} (hST : S ⊆ T) {g : GL (Fin n) K} (h : g ∈ aux_decl_411 T) : g ∈ aux_decl_411 S := by
  have b := (Submonoid.mem_units_iff _ _).1 h
  exact (Submonoid.mem_units_iff _ _).2 ⟨Submonoid.centralizer_le hST b.1, Submonoid.centralizer_le hST b.2⟩

theorem aux_eq_lem_6376 {x : aux_sym_3583 n K} {g : GL (Fin n) K} (h : g ∈ aux_decl_371 x) : g.1 *ᵥ x = x ∧ g⁻¹.1 *ᵥ x = x :=
  (Submonoid.mem_units_iff _ _).1 h

theorem aux_mem_lem_2303 {r : ℝ} {g : GL (Fin n) K} (h : g ∈ aux_sym_10459 L v r) : g ∈ G L K ∧ aux_sym_8736 v 1 g.1 ∧ aux_sym_8736 v 1 g⁻¹.1 := by
  obtain ⟨h1, h2⟩ := Subgroup.mem_inf.1 h
  have b := (Submonoid.mem_units_iff _ _).1 h2
  exact ⟨h1, b.1.1, b.2.1⟩

theorem aux_le_lem_4543 {h : aux_sym_3583 n K} {r : ℝ} {g : GL (Fin n) K} (hg : g ∈ aux_sym_7328 L v h r) : ∀ i, ∀ x ∈ lo L h i, ∀ s, 0 ≤ s →
    AuxNs34 v s x → ∃ y ∈ lo L h i, AuxNs34 v s y ∧ AuxNs34 v (|r| * s) (g.1 *ᵥ x - y) := ((Submonoid.mem_units_iff _ _).1 hg).1.2

end gen

section h_step_38870
variable {l : ℕ} [Fact l.Prime]
theorem aux_ne_zero_lem_367 : (l : ℚ_[l]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero
theorem aux_le_lem_10075 : (1 : ℝ) ≤ l := by exact_mod_cast (Fact.out : l.Prime).one_lt.le
theorem aux_le_lem_691 (β : ℕ) : (1 : ℝ) ≤ (l : ℝ) ^ β := one_le_pow₀ aux_le_lem_10075
end h_step_38870

section aux_sym_9828
variable {n : ℕ} {L : MatrixSumStruct n} {l : ℕ} [Fact l.Prime] {c a β : ℕ} {B : Prop} {δ w t : aux_sym_9710 n l}
  (d : aux_sym_5268 L l c a β B δ w t)

theorem aux_eq_lem_4503 : ad L ℚ_[l] d.x = d.e₁ * ad L ℚ_[l] d.x := by
  conv_lhs => rw [← d.cut.2.2.2.1]
  exact aux_eq_lem_10247 d.cut.1 d.x

theorem aux_mem_lem_670 {y : aux_sym_3583 n ℚ_[l]} (hy : d.e₁ *ᵥ y = 0) : y ∈ wt L d.x 0 := by
  rw [aux_iff_lem_596]
  have hc : ∀ x, d.e₁ * ad L ℚ_[l] x = ad L ℚ_[l] x * d.e₁ := d.cut.1
  rw [aux_eq_lem_4503 d, hc, ← mulVec_mulVec, hy, mulVec_zero]; simp

theorem aux_eq_lem_16021 : ad L ℚ_[l] d.x * ad L ℚ_[l] d.h' = ad L ℚ_[l] d.h' * ad L ℚ_[l] d.x := by
  have h0 : ad L ℚ_[l] d.x *ᵥ d.h' = 0 := by simpa [aux_iff_lem_596] using aux_mem_lem_670 d d.cut.2.2.2.2
  have := aux_sym_6671.L.aux_eq_lem_5927 (L := L) d.x d.h'
  rw [h0, aux_sym_6671.L.aux_eq_zero_lem_1359] at this
  exact sub_eq_zero.1 this.symm

theorem aux_eq_zero_lem_2123 : ad L ℚ_[l] d.h' * d.e₁ = 0 := by
  have hc : ∀ x, d.e₁ * ad L ℚ_[l] x = ad L ℚ_[l] x * d.e₁ := d.cut.1
  rw [← hc, ← aux_eq_lem_10247 d.cut.1, d.cut.2.2.2.2, aux_sym_6671.L.aux_eq_zero_lem_1359]

theorem aux_eq_lem_8225 {i : ℤ} {y : aux_sym_3583 n ℚ_[l]} (hy : y ∈ wt L d.x i) : d.t₀.1 *ᵥ y = (l : ℚ_[l]) ^ ((a : ℤ) * i) • y :=
  d.tt.2.2 i y hy

theorem aux_eq_lem_3860 {i : ℤ} {y : aux_sym_3583 n ℚ_[l]} (hy : y ∈ wt L d.x i) :
    d.t₀⁻¹.1 *ᵥ y = (l : ℚ_[l]) ^ (-((a : ℤ) * i)) • y := by
  have h1 : d.t₀⁻¹.1 *ᵥ (d.t₀.1 *ᵥ y) = y := by rw [mulVec_mulVec, Units.inv_mul, one_mulVec]
  rw [aux_eq_lem_8225 d hy, mulVec_smul] at h1
  conv_rhs => rw [← h1]
  rw [smul_smul, _root_.zpow_neg, inv_mul_cancel₀ (zpow_ne_zero _ aux_ne_zero_lem_367), one_smul]

theorem aux_lem_17060 {M : aux_sym_5046 n ℚ_[l]} (hM : M * ad L ℚ_[l] d.x = ad L ℚ_[l] d.x * M) :
    Commute d.t₀.1 M ∧ Commute d.t₀⁻¹.1 M := by
  constructor <;> refine aux_eq_lem_9630 d.ty.1.aux_sym_1289.2.1 fun i _ y hy => ?_ <;> rw [← mulVec_mulVec, ← mulVec_mulVec]
  · rw [aux_eq_lem_8225 d (aux_mem_lem_1646 hM hy), aux_eq_lem_8225 d hy, mulVec_smul]
  · rw [aux_eq_lem_3860 d (aux_mem_lem_1646 hM hy), aux_eq_lem_3860 d hy, mulVec_smul]

theorem aux_eq_lem_6188 : d.t₀.1 * (1 - d.e₁) = 1 - d.e₁ ∧ d.t₀⁻¹.1 * (1 - d.e₁) = 1 - d.e₁ := by
  have hk : ∀ y, (1 - d.e₁) *ᵥ y ∈ wt L d.x 0 := fun y => aux_mem_lem_670 d (by
    rw [mulVec_mulVec, mul_sub, mul_one, d.cut.2.1, sub_self, zero_mulVec])
  constructor <;> refine aux_eq_lem_6810 fun y => ?_ <;> rw [← mulVec_mulVec]
  · rw [aux_eq_lem_8225 d (hk y)]; simp
  · rw [aux_eq_lem_3860 d (hk y)]; simp

end aux_sym_9828

section h_step_22016
variable {n : ℕ} {L : MatrixSumStruct n} {l : ℕ} [Fact l.Prime] {c a β : ℕ} {B : Prop} {δ w t : aux_sym_9710 n l}
  (d : aux_sym_5268 L l c a β B δ w t)

variable (L) in
def primeDef_91 (l β aux_sym_7491 c : ℕ) [Fact l.Prime] : Prop := ∀ h, aux_sym_9732 L c h → AuxNs34 (aux_sym_10744 l) ((l : ℝ) ^ β) h → ∀ S : Set ℤ,
  ∃ π ∈ Algebra.adjoin ℚ {ad L ℚ_[l] h}, aux_sym_8736 (aux_sym_10744 l) (((l : ℝ) ^ β) ^ aux_sym_7491) π ∧
    ∀ i, ∀ y ∈ wt L h i, (i ∈ S → π *ᵥ y = y) ∧ (i ∉ S → π *ᵥ y = (0 : aux_sym_3583 n ℚ_[l]))

theorem aux_eq_zero_lem_1408 {aux_sym_7491 : ℕ} (hg : primeDef_91 L l β aux_sym_7491 c) : ∃ π : ℤ → aux_sym_5046 n ℚ_[l], ∀ i,
    π i ∈ Algebra.adjoin ℚ {ad L ℚ_[l] d.x} ∧ aux_sym_8736 (aux_sym_10744 l) (((l : ℝ) ^ β) ^ aux_sym_7491) (π i) ∧
    ∀ j, ∀ y ∈ wt L d.x j, (j = i → π i *ᵥ y = y) ∧ (j ≠ i → π i *ᵥ y = 0) := by
  have hc : n + 2 ≤ c := d.ok.1.1
  have hz : aux_sym_9732 L c d.x := aux_lem_2156 d.ty.1.aux_sym_1289.2.1 (by omega)
  have hb : AuxNs34 (aux_sym_10744 l) ((l : ℝ) ^ β) d.x := d.aux_sym_2926.1 d.x (by simp)
  choose π hπ using fun i : ℤ => hg d.x hz hb {i}
  exact ⟨π, fun i => ⟨(hπ i).1, (hπ i).2.1, fun j y hy =>
    ⟨fun e => ((hπ i).2.2 j y hy).1 (by simp [e]), fun e => ((hπ i).2.2 j y hy).2 (by simpa using e)⟩⟩⟩

theorem finset_sum_eq_lem_162 (π : ℤ → aux_sym_5046 n ℚ_[l]) (hπ : ∀ i j, ∀ y ∈ wt L d.x j, (j = i → π i *ᵥ y = y) ∧ (j ≠ i → π i *ᵥ y = 0))
    (f : ℤ → ℚ_[l]) {M : aux_sym_5046 n ℚ_[l]} (hM : ∀ j, ∀ y ∈ wt L d.x j, M *ᵥ y = f j • y) :
    M = ∑ i ∈ Finset.Icc (-2 : ℤ) 2, f i • π i := by
  refine aux_eq_lem_9630 d.ty.1.aux_sym_1289.2.1 fun j hj y hy => ?_
  rw [hM j y hy, Matrix.sum_mulVec, Finset.sum_eq_single j]
  · rw [smul_mulVec, (hπ j j y hy).1 rfl]
  · intro i _ hij; rw [smul_mulVec, (hπ i j y hy).2 (Ne.symm hij), smul_zero]
  · intro hj'; exact absurd (Finset.mem_Icc.2 (by simpa using hj)) hj'

theorem sum_mem_of_norm_finset_lem {ι : Type} (s : Finset ι) (f : ι → ℚ_[l]) (π : ι → aux_sym_5046 n ℚ_[l]) {R r : ℝ} (hR : 0 ≤ R)
    (hr : 0 ≤ r) (hf : ∀ i ∈ s, ‖f i‖ ≤ R) (hπ : ∀ i ∈ s, aux_sym_8736 (aux_sym_10744 l) r (π i)) :
    aux_sym_8736 (aux_sym_10744 l) (R * r) (∑ i ∈ s, f i • π i) := fun p q => by
  rw [Matrix.sum_apply]
  exact aux_le_lem_93 s (mul_nonneg hR hr) fun i hi => by
    rw [Matrix.smul_apply, smul_eq_mul]
    exact (map_mul _ _ _).trans_le (mul_le_mul (hf i hi) (hπ i hi p q) ((aux_sym_10744 l).ν.nonneg _) hR)

theorem norm_le_of_finset_lem_4 {i : ℤ} (hi : i ∈ Finset.Icc (-2 : ℤ) 2) (s : ℤ) (hs : s = (a : ℤ) * i ∨ s = -((a : ℤ) * i)) :
    ‖(l : ℚ_[l]) ^ s‖ ≤ ((l : ℝ) ^ a) ^ 2 := by
  rw [Padic.norm_p_zpow, ← pow_mul, ← zpow_natCast]
  apply zpow_le_zpow_right₀ aux_le_lem_10075
  have := Finset.mem_Icc.1 hi
  have ha : (0 : ℤ) ≤ a := by positivity
  push_cast
  rcases hs with rfl | rfl <;> nlinarith

theorem aux_lem_10305 {aux_sym_7491 : ℕ} (hg : primeDef_91 L l β aux_sym_7491 c) :
    aux_sym_8736 (aux_sym_10744 l) (((l : ℝ) ^ a) ^ 2 * ((l : ℝ) ^ β) ^ aux_sym_7491) d.t₀.1 ∧
    aux_sym_8736 (aux_sym_10744 l) (((l : ℝ) ^ a) ^ 2 * ((l : ℝ) ^ β) ^ aux_sym_7491) d.t₀⁻¹.1 := by
  obtain ⟨π, hπ⟩ := aux_eq_zero_lem_1408 d hg
  have hs := finset_sum_eq_lem_162 d π (fun i j y hy => (hπ i).2.2 j y hy)
  refine ⟨?_, ?_⟩
  · rw [hs (fun i => (l : ℚ_[l]) ^ ((a : ℤ) * i)) (fun j y hy => aux_eq_lem_8225 d hy)]
    exact sum_mem_of_norm_finset_lem _ _ _ (by positivity) (by positivity) (fun i hi => norm_le_of_finset_lem_4 hi _ (Or.inl rfl))
      (fun i _ => (hπ i).2.1)
  · rw [hs (fun i => (l : ℚ_[l]) ^ (-((a : ℤ) * i))) (fun j y hy => aux_eq_lem_3860 d hy)]
    exact sum_mem_of_norm_finset_lem _ _ _ (by positivity) (by positivity) (fun i hi => norm_le_of_finset_lem_4 hi _ (Or.inr rfl))
      (fun i _ => (hπ i).2.1)

theorem aux_mem_lem_551 {C : ℕ} {k : aux_sym_9710 n l} (hk : k ∈ d.P C) : k ∈ aux_sym_10459 L (aux_sym_10744 l) ((l : ℝ) ^ (C * β))⁻¹ ∧ k ∈ aux_decl_411 {d.e, w.1} ∧
    k ∈ aux_sym_7328 L (aux_sym_10744 l) d.h' ((l : ℝ) ^ (a + C * β))⁻¹ ∧ k ∈ aux_decl_371 (d.x - d.e *ᵥ d.x) := by
  simp only [aux_sym_5268.P, Subgroup.mem_inf] at hk
  exact ⟨hk.1.1.1.1, hk.1.1.1.2, hk.2, hk.1.1.2⟩

theorem norm_mem_lem_2 {κ : aux_sym_9710 n l} (hκ : κ ∈ d.K') :
    κ ∈ aux_sym_10459 L (aux_sym_10744 l) ‖(3 : ℚ_[l])‖ ∧ κ ∈ aux_sym_7328 L (aux_sym_10744 l) d.h' ((l : ℝ) ^ a)⁻¹ := Subgroup.mem_inf.1 hκ

theorem aux_eq_lem_906 : t ∈ G L ℚ_[l] ∧ t.1 *ᵥ d.h' = d.h' := by
  have h1 := Subgroup.mem_inf.1 d.tt.1
  have h2 : t ∈ aux_decl_411 {δ.1} := aux_mem_lem_1396 (Set.singleton_subset_iff.2 (Set.mem_insert _ _)) h1.2
  exact ⟨h1.1, (aux_eq_lem_6376 (Subgroup.mem_inf.1 ((d.ww.2.2 t h1.1).2.1 h2)).2).1⟩

end h_step_22016

section h_step_4004
variable {n : ℕ} {L : MatrixSumStruct n} {l : ℕ} [Fact l.Prime] {c a β : ℕ} {B : Prop} {δ w t : aux_sym_9710 n l}
  (d : aux_sym_5268 L l c a β B δ w t)

theorem aux_eq_lem_16318 : ad L ℚ_[l] d.x * d.e = d.e * ad L ℚ_[l] (d.e *ᵥ d.x) := by
  have h1 := d.ty.1.mem.2.2.2.1
  rw [aux_sym_6671.L.aux_sym_6328, sub_mul, sub_eq_zero] at h1
  rw [h1]
  exact (d.ty.1.aux_sym_3817.2.2 (d.e *ᵥ d.x) (by rw [mulVec_mulVec, d.ty.1.aux_sym_3817.1])).1

theorem aux_eq_zero_lem_1518 {z : aux_sym_3583 n ℚ_[l]} (hz : ad L ℚ_[l] z * d.e = 0) :
    ad L ℚ_[l] (ad L ℚ_[l] d.x *ᵥ z) * d.e = 0 := by
  rw [aux_sym_6671.L.aux_eq_lem_5927, sub_mul, mul_assoc, hz, mul_assoc, aux_eq_lem_16318 d, ← mul_assoc (ad L ℚ_[l] z), hz]; simp

theorem aux_eq_zero_lem_1247 {z : aux_sym_3583 n ℚ_[l]} (hz : ad L ℚ_[l] z * d.e = 0) : ad L ℚ_[l] (d.e *ᵥ d.x) *ᵥ z = 0 := by
  rw [aux_sym_6671.L.aux_eq_lem_10312, mulVec_mulVec, hz, zero_mulVec, neg_zero]

theorem aux_eq_zero_lem_220 {p : aux_sym_5046 n ℚ_[l]} (hp : p ∈ Algebra.adjoin ℚ {ad L ℚ_[l] d.x}) :
    ∀ z, ad L ℚ_[l] z * d.e = 0 → ad L ℚ_[l] (p *ᵥ z) * d.e = 0 := by
  induction hp using Algebra.adjoin_induction with
  | mem x hx =>
    rw [Set.mem_singleton_iff] at hx; subst hx
    exact fun z hz => aux_eq_zero_lem_1518 d hz
  | algebraMap r =>
    intro z hz
    rw [Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec, aux_sym_6671.L.aux_eq_lem_15803, LinearMap.map_smul_of_tower,
      ← aux_sym_6671.L.aux_eq_lem_15803, smul_mul_assoc, hz, smul_zero]
  | add x y _ _ hx hy =>
    intro z hz; rw [add_mulVec, aux_sym_6671.L.aux_sym_5935, add_mul, hx z hz, hy z hz, add_zero]
  | mul x y _ _ hx hy =>
    intro z hz; rw [← mulVec_mulVec]; exact hx _ (hy z hz)

theorem aux_lem_15302 {aux_sym_7491 C : ℕ} (hg : primeDef_91 L l β aux_sym_7491 c) {k : aux_sym_9710 n l} (hk : k ∈ d.P C) (y : aux_sym_3583 n ℚ_[l])
    (hy : ad L ℚ_[l] y * d.e = 0) (hb : AuxNs34 (aux_sym_10744 l) 1 ((k * t)⁻¹.1 *ᵥ y)) :
    AuxNs34 (aux_sym_10744 l) ((l : ℝ) ^ β) (d.t₀⁻¹.1 *ᵥ y) := by
  obtain ⟨h_step_20869, h_step_51816, -, h_step_33075⟩ := aux_mem_lem_551 d hk
  obtain ⟨h_step_515, aux_sym_6640, -⟩ := aux_mem_lem_2303 h_step_20869
  obtain ⟨⟨h_step_6652, h_step_28375⟩, -, -⟩ := aux_eq_lem_14268 h_step_515
  have hce := aux_eq_lem_5937 h_step_51816
  have aux_sym_8524 : d.e * k.1 = k.1 * d.e := hce.1 _ (by simp)
  have h_step_53919 : d.e * k⁻¹.1 = k⁻¹.1 * d.e := hce.2 _ (by simp)
  have hx1 : k.1 *ᵥ (d.x - d.e *ᵥ d.x) = d.x - d.e *ᵥ d.x := (aux_eq_lem_6376 h_step_33075).1
  have h_step_45489 : ∀ z, ad L ℚ_[l] z * d.e = 0 → ad L ℚ_[l] (k.1 *ᵥ z) * d.e = 0 := fun z hz => by
    rw [h_step_6652.aux_eq_lem_13733 (Units.mul_inv k) z, mul_assoc, ← h_step_53919, ← mul_assoc, mul_assoc k.1, hz]; simp
  have h_step_54525 : ad L ℚ_[l] (k⁻¹.1 *ᵥ y) * d.e = 0 := by
    rw [h_step_28375.aux_eq_lem_13733 (Units.inv_mul k) y, mul_assoc, ← aux_sym_8524, ← mul_assoc, mul_assoc k⁻¹.1, hy]; simp
  have h_step_20801 : ∀ i z, ad L ℚ_[l] z * d.e = 0 → z ∈ wt L d.x i → k.1 *ᵥ z ∈ wt L d.x i := fun i z hz hzi => by
    rw [aux_iff_lem_596] at *
    have hsplit : ad L ℚ_[l] d.x = ad L ℚ_[l] (d.x - d.e *ᵥ d.x) + ad L ℚ_[l] (d.e *ᵥ d.x) := by
      rw [← aux_sym_6671.L.aux_sym_5935, sub_add_cancel]
    have hc1 : k.1 * ad L ℚ_[l] (d.x - d.e *ᵥ d.x) = ad L ℚ_[l] (d.x - d.e *ᵥ d.x) * k.1 := by
      rw [h_step_6652, hx1]
    rw [hsplit, add_mulVec, aux_eq_zero_lem_1247 d (h_step_45489 z hz), add_zero, mulVec_mulVec, ← hc1, ← mulVec_mulVec,
      aux_sym_6671.L.aux_sym_6328, sub_mulVec, aux_eq_zero_lem_1247 d hz, sub_zero, hzi, mulVec_smul]
  obtain ⟨π, hπ⟩ := aux_eq_zero_lem_1408 d hg
  have hs := finset_sum_eq_lem_162 d π (fun i j y hy => (hπ i).2.2 j y hy)
  have h1 : (1 : aux_sym_5046 n ℚ_[l]) = ∑ i ∈ Finset.Icc (-2 : ℤ) 2, (1 : ℚ_[l]) • π i :=
    hs (fun _ => 1) (fun j y _ => by rw [one_mulVec, one_smul])
  have h_step_42874 : ∀ i z, π i *ᵥ z ∈ wt L d.x i := fun i z => by
    have : ad L ℚ_[l] d.x * π i = (i : ℚ_[l]) • π i := aux_eq_lem_9630 d.ty.1.aux_sym_1289.2.1 fun j _ y hy => by
      rw [← mulVec_mulVec, smul_mulVec]
      by_cases hji : j = i
      · subst hji; rw [(hπ j).2.2 j y hy |>.1 rfl]; exact (aux_iff_lem_596.1 hy)
      · rw [((hπ i).2.2 j y hy).2 hji, mulVec_zero, smul_zero]
    rw [aux_iff_lem_596, mulVec_mulVec, this, smul_mulVec]
  have hcomm : ∀ z, ad L ℚ_[l] z * d.e = 0 → d.t₀⁻¹.1 *ᵥ (k.1 *ᵥ z) = k.1 *ᵥ (d.t₀⁻¹.1 *ᵥ z) := fun z hz => by
    have hz' : z = ∑ i ∈ Finset.Icc (-2 : ℤ) 2, π i *ᵥ z := by
      conv_lhs => rw [← one_mulVec z, h1]
      rw [Matrix.sum_mulVec]; simp only [one_smul]
    rw [hz', Matrix.mulVec_sum, Matrix.mulVec_sum, Matrix.mulVec_sum, Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [aux_eq_lem_3860 d (h_step_20801 i _ (aux_eq_zero_lem_220 d (hπ i).1 z hz) (h_step_42874 i z)), aux_eq_lem_3860 d (h_step_42874 i z), mulVec_smul]
  have hm := d.aux_sym_2926.2.2.2.1
  have heq : d.t₀⁻¹.1 *ᵥ (k⁻¹.1 *ᵥ y) = (d.t₀⁻¹ * t).1 *ᵥ ((k * t)⁻¹.1 *ᵥ y) := by
    rw [mulVec_mulVec, mulVec_mulVec, ← Units.val_mul, ← Units.val_mul]
    congr 2; group
  have hy' : y = k.1 *ᵥ (k⁻¹.1 *ᵥ y) := by rw [mulVec_mulVec, Units.mul_inv, one_mulVec]
  rw [hy', hcomm _ h_step_54525, heq]
  have := aux_sym_6640.aux_sym_317 (hm.aux_sym_317 hb (by positivity) zero_le_one) zero_le_one (by positivity)
  simpa using this

end h_step_4004

section h_step_24431
variable {n : ℕ} {L : MatrixSumStruct n} {l : ℕ} [Fact l.Prime] {c a β : ℕ} {B : Prop} {δ w t : aux_sym_9710 n l}
  (d : aux_sym_5268 L l c a β B δ w t)

theorem aux_lem_14491 {r : ℝ} {A B' : aux_sym_5046 n ℚ_[l]} (ha : aux_sym_8736 (aux_sym_10744 l) r A) (hb : aux_sym_8736 (aux_sym_10744 l) r B') : aux_sym_8736 (aux_sym_10744 l) r (A - B') :=
  fun i => aux_lem_3687 (ha i) (hb i)

variable (L) in
def auxDef_6862 (h' y : aux_sym_3583 n ℚ_[l]) (s e : ℝ) : Prop := ∃ z ∈ lo L h' 0, AuxNs34 (aux_sym_10744 l) s z ∧ AuxNs34 (aux_sym_10744 l) e (y - z)

theorem aux_lem_17921 {h' : aux_sym_3583 n ℚ_[l]} {g : aux_sym_9710 n l} {r ρ s e : ℝ} {y : aux_sym_3583 n ℚ_[l]} (hg : g ∈ aux_sym_7328 L (aux_sym_10744 l) h' r)
    (hg1 : aux_sym_8736 (aux_sym_10744 l) 1 g.1) (hr : |r| ≤ ρ) (hs : 0 ≤ s) (he : ρ * s ≤ e) (h : auxDef_6862 L h' y s e) :
    auxDef_6862 L h' (g.1 *ᵥ y) s e := by
  obtain ⟨z, hz, hzs, hyz⟩ := h
  obtain ⟨z', hz', h_step_50337, h_step_5611⟩ := aux_le_lem_4543 hg 0 z hz s hs hzs
  have he0 : 0 ≤ e := le_trans (mul_nonneg ((abs_nonneg r).trans hr) hs) he
  refine ⟨z', hz', h_step_50337, ?_⟩
  have : g.1 *ᵥ y - z' = g.1 *ᵥ (y - z) + (g.1 *ᵥ z - z') := by rw [mulVec_sub]; abel
  rw [this]
  refine AuxNs34.add ?_ (aux_lem_25741 h_step_5611 ((mul_le_mul_of_nonneg_right hr hs).trans he))
  simpa using hg1.aux_sym_317 hyz zero_le_one he0

theorem aux_lem_32771 {h' : aux_sym_3583 n ℚ_[l]} {M : aux_sym_5046 n ℚ_[l]} {b s e : ℝ} {y : aux_sym_3583 n ℚ_[l]}
    (hM : M * ad L ℚ_[l] h' = ad L ℚ_[l] h' * M) (hMb : aux_sym_8736 (aux_sym_10744 l) b M) (hb : 0 ≤ b) (hs : 0 ≤ s) (he : 0 ≤ e)
    (h : auxDef_6862 L h' y s e) : auxDef_6862 L h' (M *ᵥ y) (b * s) (b * e) := by
  obtain ⟨z, hz, hzs, hyz⟩ := h
  exact ⟨M *ᵥ z, aux_mem_lem_1832 hM 0 hz, hMb.aux_sym_317 hzs hb hs, by rw [← mulVec_sub]; exact hMb.aux_sym_317 hyz hb he⟩

theorem aux_mem_lem_484 {aux_sym_7491 C : ℕ} (hg : primeDef_91 L l β aux_sym_7491 c) {k k' κ : aux_sym_9710 n l} (hk : k ∈ d.P C) (hk' : k' ∈ d.P C)
    (hκ : κ ∈ d.K') :
    aux_sym_5701 (aux_sym_10744 l) (((l : ℝ) ^ a) ^ 4 * ((l : ℝ) ^ β) ^ (2 * aux_sym_7491 + 3)) ((k * t) * κ * (k' * t)⁻¹) ∧
    aux_sym_8736 (aux_sym_10744 l) (((l : ℝ) ^ β) ^ 3) (((k * t) * κ * (k' * t)⁻¹).1 * (1 - d.e₁)) ∧
    ∀ y ∈ lo L d.h' 0, AuxNs34 (aux_sym_10744 l) 1 y → ∃ y' ∈ lo L d.h' 0,
      AuxNs34 (aux_sym_10744 l) (((l : ℝ) ^ β) ^ 3 / (l : ℝ) ^ a) (((k * t) * κ * (k' * t)⁻¹).1 *ᵥ y - y') := by
  set g := (k * t) * κ * (k' * t)⁻¹ with h_step_45057
  have hb1 : (1 : ℝ) ≤ (l : ℝ) ^ β := aux_le_lem_691 β
  have aux_sym_989 : (0 : ℝ) ≤ (l : ℝ) ^ β := by positivity
  obtain ⟨h_step_20869, -, hkp, -⟩ := aux_mem_lem_551 d hk
  obtain ⟨h_step_4429, -, h_step_36381, -⟩ := aux_mem_lem_551 d hk'
  obtain ⟨h_step_27920, h_step_27824⟩ := norm_mem_lem_2 d hκ
  obtain ⟨h_step_515, aux_sym_6640, hki⟩ := aux_mem_lem_2303 h_step_20869
  obtain ⟨h_step_30239, h_step_9919, h_step_26382⟩ := aux_mem_lem_2303 h_step_4429
  obtain ⟨h_step_52158, h_step_9480, h_step_12730⟩ := aux_mem_lem_2303 h_step_27920
  obtain ⟨h_step_25335, h_step_7003⟩ := aux_eq_lem_906 d
  obtain ⟨⟨h_step_42719, h_step_55602⟩, htc, h_step_28444⟩ := aux_eq_lem_14268 h_step_25335
  have h_step_48542 := (aux_eq_lem_14268 h_step_515).2
  have h_step_43682 := (aux_eq_lem_14268 h_step_30239).2
  have h_step_46623 := (aux_eq_lem_14268 h_step_52158).2
  have ce : ∀ {M : aux_sym_5046 n ℚ_[l]}, (∀ z ∈ aux_sym_5619 L ℚ_[l], z * M = M * z) → Commute d.e₁ M := fun h => h _ d.cut.1
  have h_step_39788 : d.e₁ * ad L ℚ_[l] d.x = ad L ℚ_[l] d.x * d.e₁ := d.cut.1 d.x
  have h_step_12941 := aux_lem_17060 d h_step_39788
  have h_step_11530 : (d.t₀⁻¹ * t).1 = d.t₀⁻¹.1 * t.1 := Units.val_mul _ _
  have h_step_37048 : (d.t₀⁻¹ * t)⁻¹.1 = t⁻¹.1 * d.t₀.1 := by rw [_root_.mul_inv_rev, inv_inv, Units.val_mul]
  have ht : t.1 = d.t₀.1 * (d.t₀⁻¹ * t).1 := by rw [← Units.val_mul, mul_inv_cancel_left]
  have hti : t⁻¹.1 = (d.t₀⁻¹ * t)⁻¹.1 * d.t₀⁻¹.1 := by rw [← Units.val_mul]; congr 1; group
  have aux_sym_1951 : Commute d.e₁ (d.t₀⁻¹ * t).1 := by rw [h_step_11530]; exact h_step_12941.2.symm.mul_right (ce htc)
  have h_step_43958 : Commute d.e₁ (d.t₀⁻¹ * t)⁻¹.1 := by rw [h_step_37048]; exact (ce h_step_28444).mul_right h_step_12941.1.symm
  have hm := d.aux_sym_2926.2.2.2.1
  have hmi := d.aux_sym_2926.2.2.2.2
  have h_step_29478 := aux_lem_10305 d hg
  have aux_sym_8993 : aux_sym_8736 (aux_sym_10744 l) (((l : ℝ) ^ a) ^ 2 * ((l : ℝ) ^ β) ^ aux_sym_7491 * (l : ℝ) ^ β) t.1 := by
    rw [ht]; exact h_step_29478.1.mul hm (by positivity) aux_sym_989
  have h_step_11024 : aux_sym_8736 (aux_sym_10744 l) ((l : ℝ) ^ β * (((l : ℝ) ^ a) ^ 2 * ((l : ℝ) ^ β) ^ aux_sym_7491)) t⁻¹.1 := by
    rw [hti]; exact hmi.mul h_step_29478.2 aux_sym_989 (by positivity)
  have hg1 : g.1 = k.1 * t.1 * κ.1 * (t⁻¹.1 * k'⁻¹.1) := by rw [h_step_45057]; simp only [_root_.mul_inv_rev, Units.val_mul]
  have h_step_30961 : g⁻¹.1 = k'.1 * t.1 * κ⁻¹.1 * (t⁻¹.1 * k⁻¹.1) := by
    rw [h_step_45057]; simp only [_root_.mul_inv_rev, inv_inv, Units.val_mul, mul_assoc]
  have aux_sym_3740 : ∀ {P Q R S U : aux_sym_5046 n ℚ_[l]} {X Y : ℝ}, 0 ≤ X → 0 ≤ Y → aux_sym_8736 (aux_sym_10744 l) 1 P → aux_sym_8736 (aux_sym_10744 l) X Q →
      aux_sym_8736 (aux_sym_10744 l) 1 R → aux_sym_8736 (aux_sym_10744 l) Y S → aux_sym_8736 (aux_sym_10744 l) 1 U → aux_sym_8736 (aux_sym_10744 l) (X * Y) (P * Q * R * (S * U)) :=
    fun hX hY hP hQ hR hS hU => by
      simpa using ((hP.mul hQ zero_le_one hX).mul hR (mul_nonneg zero_le_one hX) zero_le_one).mul
        (hS.mul hU hY zero_le_one) (mul_nonneg (mul_nonneg zero_le_one hX) zero_le_one) (mul_nonneg hY zero_le_one)
  have hXY : ((l : ℝ) ^ a) ^ 2 * ((l : ℝ) ^ β) ^ aux_sym_7491 * (l : ℝ) ^ β * ((l : ℝ) ^ β * (((l : ℝ) ^ a) ^ 2 *
      ((l : ℝ) ^ β) ^ aux_sym_7491)) ≤ ((l : ℝ) ^ a) ^ 4 * ((l : ℝ) ^ β) ^ (2 * aux_sym_7491 + 3) := by
    have : ((l : ℝ) ^ a) ^ 2 * ((l : ℝ) ^ β) ^ aux_sym_7491 * (l : ℝ) ^ β * ((l : ℝ) ^ β * (((l : ℝ) ^ a) ^ 2 *
      ((l : ℝ) ^ β) ^ aux_sym_7491)) = ((l : ℝ) ^ a) ^ 4 * ((l : ℝ) ^ β) ^ (2 * aux_sym_7491 + 2) := by ring
    rw [this]; exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hb1 (by omega)) (by positivity)
  have h_step_7328 : ∀ {M : aux_sym_5046 n ℚ_[l]}, Commute d.e₁ M → Commute (1 - d.e₁) M := fun h => (Commute.one_left _).sub_left h
  have hY : Commute (1 - d.e₁) ((d.t₀⁻¹ * t).1 * κ.1 * (d.t₀⁻¹ * t)⁻¹.1 * k'⁻¹.1) :=
    h_step_7328 (((aux_sym_1951.mul_right (ce h_step_46623.1)).mul_right h_step_43958).mul_right (ce h_step_43682.2))
  have h1 : d.t₀⁻¹.1 * (k'⁻¹.1 * (1 - d.e₁)) = k'⁻¹.1 * (1 - d.e₁) := by
    rw [← (h_step_7328 (ce h_step_43682.2)).eq, ← mul_assoc, (aux_eq_lem_6188 d).2]
  have hE : g.1 * (1 - d.e₁) = k.1 * ((d.t₀⁻¹ * t).1 * κ.1 * (d.t₀⁻¹ * t)⁻¹.1) * (k'⁻¹.1 * (1 - d.e₁)) := by
    calc _ = k.1 * (d.t₀.1 * (((d.t₀⁻¹ * t).1 * κ.1 * (d.t₀⁻¹ * t)⁻¹.1 * k'⁻¹.1) * (1 - d.e₁))) := by
          rw [hg1, ht, hti]; simp only [mul_assoc]; rw [h1]
      _ = k.1 * (((d.t₀⁻¹ * t).1 * κ.1 * (d.t₀⁻¹ * t)⁻¹.1 * k'⁻¹.1) * (1 - d.e₁)) := by
          rw [← hY.eq, ← mul_assoc d.t₀.1, (aux_eq_lem_6188 d).1]
      _ = _ := by simp only [mul_assoc]
  have h_step_8288 : aux_sym_8736 (aux_sym_10744 l) ((l : ℝ) ^ β) (1 - d.e₁) := aux_lem_14491 (of_matrix_lem_191 aux_lem_25994 hb1) d.aux_sym_2926.2.2.1
  have h_step_23917 : aux_sym_8736 (aux_sym_10744 l) ((l : ℝ) ^ β * 1 * (l : ℝ) ^ β) ((d.t₀⁻¹ * t).1 * κ.1 * (d.t₀⁻¹ * t)⁻¹.1) :=
    (hm.mul h_step_9480 aux_sym_989 zero_le_one).mul hmi (by positivity) aux_sym_989
  have h_step_52475 : aux_sym_8736 (aux_sym_10744 l) (1 * (l : ℝ) ^ β) (k'⁻¹.1 * (1 - d.e₁)) := h_step_26382.mul h_step_8288 zero_le_one aux_sym_989
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rw [hg1]; exact of_matrix_lem_191 (aux_sym_3740 (by positivity) (by positivity) aux_sym_6640 aux_sym_8993 h_step_9480 h_step_11024 h_step_26382) hXY
  · rw [h_step_30961]; exact of_matrix_lem_191 (aux_sym_3740 (by positivity) (by positivity) h_step_9919 aux_sym_8993 h_step_12730 h_step_11024 hki) hXY
  · rw [hE]
    exact of_matrix_lem_191 ((aux_sym_6640.mul h_step_23917 zero_le_one (by positivity)).mul h_step_52475 (by positivity) (by positivity))
      (le_of_eq (by ring))
  · intro y hy hy1
    have h_step_17229 : (0 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).pos
    have hr1 : |((l : ℝ) ^ a)⁻¹| ≤ ((l : ℝ) ^ a)⁻¹ := le_of_eq (abs_of_pos (inv_pos.2 (pow_pos h_step_17229 _)))
    have aux_sym_4352 : |((l : ℝ) ^ (a + C * β))⁻¹| ≤ ((l : ℝ) ^ a)⁻¹ := by
      rw [abs_of_pos (inv_pos.2 (pow_pos h_step_17229 _))]; exact inv_anti₀ (pow_pos h_step_17229 _) (pow_le_pow_right₀ aux_le_lem_10075 (by omega))
    have hw0 : ∀ u : aux_sym_3583 n ℚ_[l], d.e₁ *ᵥ u ∈ lo L d.h' 0 := fun u =>
      aux_mem_lem_332 le_rfl (by rw [aux_iff_lem_596, mulVec_mulVec, aux_eq_zero_lem_2123 d, zero_mulVec]; simp)
    have h_step_18726 : (1 - d.e₁) *ᵥ y ∈ lo L d.h' 0 := by
      rw [sub_mulVec, one_mulVec]; exact Submodule.sub_mem _ hy (hw0 y)
    have h_step_38555 : AuxNs34 (aux_sym_10744 l) ((l : ℝ) ^ β * 1) ((1 - d.e₁) *ᵥ y) := h_step_8288.aux_sym_317 hy1 aux_sym_989 zero_le_one
    have s0 : auxDef_6862 L d.h' ((1 - d.e₁) *ᵥ y) ((l : ℝ) ^ β) (((l : ℝ) ^ a)⁻¹ * (l : ℝ) ^ β) :=
      ⟨_, h_step_18726, by simpa using h_step_38555, by rw [sub_self]; exact aux_lem_17487 (by positivity)⟩
    have h_step_31972 : Commute t.1 (ad L ℚ_[l] d.h') := by show _ = _; rw [h_step_42719, h_step_7003]
    have h_step_14893 : t⁻¹.1 *ᵥ d.h' = d.h' := by
      conv_lhs => rw [← h_step_7003]
      rw [mulVec_mulVec, Units.inv_mul, one_mulVec]
    have h_step_17360 : Commute t⁻¹.1 (ad L ℚ_[l] d.h') := by show _ = _; rw [h_step_55602, h_step_14893]
    have h_step_34455 := aux_lem_17060 d (M := ad L ℚ_[l] d.h') (aux_eq_lem_16021 d).symm
    have h_step_36768 : Commute (d.t₀⁻¹ * t).1 (ad L ℚ_[l] d.h') := by rw [h_step_11530]; exact h_step_34455.2.mul_left h_step_31972
    have h_step_38423 : Commute (d.t₀⁻¹ * t)⁻¹.1 (ad L ℚ_[l] d.h') := by rw [h_step_37048]; exact h_step_17360.mul_left h_step_34455.1
    have s1 := aux_lem_17921 (Subgroup.inv_mem _ h_step_36381) h_step_26382 aux_sym_4352 aux_sym_989 le_rfl s0
    have s2 := aux_lem_32771 h_step_38423.eq hmi aux_sym_989 aux_sym_989 (by positivity) s1
    have aux_sym_7098 := aux_lem_17921 h_step_27824 h_step_9480 hr1 (by positivity) (le_of_eq (by ring)) s2
    have aux_sym_9858 := aux_lem_32771 h_step_36768.eq hm aux_sym_989 (by positivity) (by positivity) aux_sym_7098
    have aux_sym_4813 := aux_lem_17921 hkp aux_sym_6640 aux_sym_4352 (by positivity) (le_of_eq (by ring)) aux_sym_9858
    obtain ⟨z, hz, -, hwz⟩ := aux_sym_4813
    have hw : k.1 *ᵥ ((d.t₀⁻¹ * t).1 *ᵥ (κ.1 *ᵥ ((d.t₀⁻¹ * t)⁻¹.1 *ᵥ (k'⁻¹.1 *ᵥ ((1 - d.e₁) *ᵥ y))))) =
        (g.1 * (1 - d.e₁)) *ᵥ y := by rw [hE]; simp only [mulVec_mulVec, mul_assoc]
    have aux_sym_2711 : Commute d.e₁ g.1 := by
      rw [hg1]
      exact (((ce h_step_48542.1).mul_right (ce htc)).mul_right (ce h_step_46623.1)).mul_right ((ce h_step_28444).mul_right (ce h_step_43682.2))
    refine ⟨g.1 *ᵥ (d.e₁ *ᵥ y) + z, Submodule.add_mem _ ?_ hz, ?_⟩
    · rw [mulVec_mulVec, ← aux_sym_2711.eq, ← mulVec_mulVec]; exact hw0 _
    · have : g.1 *ᵥ y - (g.1 *ᵥ (d.e₁ *ᵥ y) + z) = (g.1 * (1 - d.e₁)) *ᵥ y - z := by
        rw [← mulVec_mulVec, sub_mulVec, one_mulVec, mulVec_sub]; abel
      rw [this, ← hw]
      exact aux_lem_25741 hwz (le_of_eq (by ring))

end h_step_24431

theorem aux_lem_4492 (hG : auxDef_9884) : auxDef_11408 := by
  intro c
  obtain ⟨aux_sym_7491, h_step_48981⟩ := hG c
  refine ⟨0, fun C _ => ⟨2 * aux_sym_7491 + 3, fun n L l _ a β B δ w t d => ?_⟩⟩
  have hg : primeDef_91 L l β aux_sym_7491 c := h_step_48981 n L ℚ_[l] (aux_sym_10744 l) _ d.ok.1
  have hb1 : (1 : ℝ) ≤ (l : ℝ) ^ β := aux_le_lem_691 β
  have e1 : (l : ℝ) ^ (4 * a + (2 * aux_sym_7491 + 3) * β) = ((l : ℝ) ^ a) ^ 4 * ((l : ℝ) ^ β) ^ (2 * aux_sym_7491 + 3) := by
    rw [pow_add, pow_mul', pow_mul']
  have e2 : (l : ℝ) ^ ((2 * aux_sym_7491 + 3) * β) = ((l : ℝ) ^ β) ^ (2 * aux_sym_7491 + 3) := by rw [pow_mul']
  intro k hk
  refine ⟨fun k' hk' κ hκ => ?_, fun y hy hb => ?_⟩
  · try intro g
    obtain ⟨h1, h2, h3⟩ := aux_mem_lem_484 d hg hk hk' hκ
    refine ⟨by rw [e1]; exact h1, by rw [e2]; exact of_matrix_lem_191 h2 (pow_le_pow_right₀ hb1 (by omega)),
      fun y hy hy1 => ?_⟩
    obtain ⟨y', hy', h⟩ := h3 y hy hy1
    refine ⟨y', hy', aux_lem_25741 h ?_⟩
    rw [e2]
    exact div_le_div_of_nonneg_right (pow_le_pow_right₀ hb1 (by omega)) (by positivity)
  · rw [e2]; exact aux_lem_25741 (aux_lem_15302 d hg hk y hy hb) (le_self_pow₀ hb1 (by omega))

end aux_sym_6671.aux_sym_6929
