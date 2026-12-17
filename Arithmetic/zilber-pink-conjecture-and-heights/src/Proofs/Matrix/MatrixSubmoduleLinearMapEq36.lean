import Mathlib
import Proofs.Matrix.MatrixDetFinrank24
import Proofs.Matrix.MatrixDetSubmoduleLe15
import Proofs.Matrix.MatrixFinrankSubmoduleLe4

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
namespace aux_sym_6671.aux_sym_6929
open Matrix

section
variable {n : ℕ} (L : MatrixSumStruct n) {K : Type} [Field K] [CharZero K] (v : Val K)

theorem sum_eq_of_finset_lem_118 {ι : Type} (A : aux_sym_5046 n K) (s : Finset ι) (x : ι → aux_sym_3583 n K) :
    A *ᵥ (∑ i ∈ s, x i) = ∑ i ∈ s, A *ᵥ x i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, mulVec_add, ih]

theorem aux_mem_lem_1082 {H x : aux_sym_3583 n K} {j : ℤ} (hx : x ∈ lo L H j) : ad L K H *ᵥ x - (j : K) • x ∈ lo L H (j - 1) := by
  have key : lo L H j ≤ (lo L H (j - 1)).comap ((ad L K H).mulVecLin - (j : K) • LinearMap.id) := by
    refine iSup₂_le fun k hk y hy => ?_
    simp only [Submodule.mem_comap, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
      Matrix.mulVecLin_apply]
    rw [(aux_iff_lem_1164 L).1 hy, ← sub_smul]
    rcases hk.lt_or_eq with hk | hk
    · exact (lo L H (j - 1)).smul_mem _ (aux_le_lem_8250 L H (by omega) (aux_le_lem_3808 L H k hy))
    · subst hk; simp
  have := key hx
  simpa using this

theorem aux_mem_lem_1660 {g : aux_sym_5046 n K} (hg : aux_sym_6671.L.aux_sym_10576 L g) {H x : aux_sym_3583 n K} {j : ℤ} (hx : x ∈ wt L H j) :
    g *ᵥ x ∈ wt L (g *ᵥ H) j := by
  rw [aux_iff_lem_1164] at *
  rw [mulVec_mulVec, ← hg H, ← mulVec_mulVec, hx, mulVec_smul]

theorem comap_le_lem_10 {g : aux_sym_5046 n K} (hg : aux_sym_6671.L.aux_sym_10576 L g) (H : aux_sym_3583 n K) (i : ℤ) :
    lo L H i ≤ (lo L (g *ᵥ H) i).comap g.mulVecLin :=
  iSup₂_le fun k hk y hy => aux_le_lem_8250 L _ hk (aux_le_lem_3808 L _ k (aux_mem_lem_1660 L hg hy))

theorem aux_eq_lem_16236 {g : GL (Fin n) K} (hg : aux_sym_6671.L.aux_sym_10576 L g.1) (H : aux_sym_3583 n K) (i : ℤ) :
    lo L (g.1 *ᵥ H) i = (lo L H i).map g.1.mulVecLin := by
  refine le_antisymm (fun x hx => ?_) (Submodule.map_le_iff_le_comap.2 (comap_le_lem_10 L hg H i))
  have hg' : aux_sym_6671.L.aux_sym_10576 L (g⁻¹).1 := hg.aux_decl_130 (Units.mul_inv g)
  have := comap_le_lem_10 L hg' (g.1 *ᵥ H) i hx
  simp only [Submodule.mem_comap, Matrix.mulVecLin_apply, mulVec_mulVec, Units.inv_mul, one_mulVec] at this
  exact Submodule.mem_map.2 ⟨_, this, by simp [mulVec_mulVec]⟩

theorem aux_mem_lem_2239 {c : ℕ} {h : aux_sym_3583 n K} {π : aux_sym_5046 n K} {k : ℤ}
    (hπ : ∀ j, ∀ y ∈ wt L h j, (j ∈ ({k} : Set ℤ) → π *ᵥ y = y) ∧ (j ∉ ({k} : Set ℤ) → π *ᵥ y = 0))
    (hz : aux_sym_9732 L c h) (x : aux_sym_3583 n K) : π *ᵥ x ∈ wt L h k := by
  have key : (⊤ : Submodule K (aux_sym_3583 n K)) ≤ (wt L h k).comap π.mulVecLin := by
    refine hz.symm.le.trans (iSup₂_le fun j _ y hy => ?_)
    simp only [Submodule.mem_comap, Matrix.mulVecLin_apply]
    by_cases hj : j = k
    · subst hj; rw [(hπ j y hy).1 rfl]; exact hy
    · rw [(hπ j y hy).2 hj]; exact Submodule.zero_mem _
  exact key Submodule.mem_top

theorem aux_eq_zero_lem_1218 {h : aux_sym_3583 n K} {π : aux_sym_5046 n K} {k : ℤ}
    (hπ : ∀ j, ∀ y ∈ wt L h j, (j ∈ ({k} : Set ℤ) → π *ᵥ y = y) ∧ (j ∉ ({k} : Set ℤ) → π *ᵥ y = 0))
    {l : ℤ} (hl : l < k) {x : aux_sym_3583 n K} (hx : x ∈ lo L h l) : π *ᵥ x = 0 := by
  have key : lo L h l ≤ LinearMap.ker π.mulVecLin :=
    iSup₂_le fun j hj y hy => by
      simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply]
      exact (hπ j y hy).2 (by simp only [Set.mem_singleton_iff]; omega)
  simpa using key hx

theorem finset_sum_eq_lem_3 {c : ℕ} {h : aux_sym_3583 n K} {h_step_18135 : ℤ → aux_sym_5046 n K}
    (hπ : ∀ k, ∀ j, ∀ y ∈ wt L h j, (j ∈ ({k} : Set ℤ) → h_step_18135 k *ᵥ y = y) ∧ (j ∉ ({k} : Set ℤ) → h_step_18135 k *ᵥ y = 0))
    (hz : aux_sym_9732 L c h) (x : aux_sym_3583 n K) : ∑ k ∈ Finset.Icc (-(c : ℤ)) c, h_step_18135 k *ᵥ x = x := by
  have key : (⊤ : Submodule K (aux_sym_3583 n K)) ≤ LinearMap.ker ((∑ k ∈ Finset.Icc (-(c : ℤ)) c, h_step_18135 k) - 1).mulVecLin := by
    refine hz.symm.le.trans (iSup₂_le fun j hj y hy => ?_)
    simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply, sub_mulVec, one_mulVec, sum_eq_of_finset_lem_66, sub_eq_zero]
    rw [Finset.sum_eq_single j (fun k _ hk => (hπ k j y hy).2 (by simpa using Ne.symm hk))
      (fun hj' => absurd (Finset.mem_Icc.2 hj) hj'), (hπ j j y hy).1 rfl]
  have := key (Submodule.mem_top (x := x))
  simpa [sub_mulVec, sum_eq_of_finset_lem_66, sub_eq_zero] using this

theorem aux_eq_lem_1289 {c : ℕ} {h : aux_sym_3583 n K} {π π' : aux_sym_5046 n K} {j k : ℤ}
    (hπ : ∀ i, ∀ y ∈ wt L h i, (i ∈ ({k} : Set ℤ) → π *ᵥ y = y) ∧ (i ∉ ({k} : Set ℤ) → π *ᵥ y = 0))
    (hπ' : ∀ i, ∀ y ∈ wt L h i, (i ∈ ({j + k} : Set ℤ) → π' *ᵥ y = y) ∧ (i ∉ ({j + k} : Set ℤ) → π' *ᵥ y = 0))
    (hz : aux_sym_9732 L c h) {y : aux_sym_3583 n K} (hy : y ∈ wt L h j) (d : aux_sym_3583 n K) :
    π' *ᵥ (ad L K d *ᵥ y) = ad L K (π *ᵥ d) *ᵥ y := by
  let T : aux_sym_3583 n K →ₗ[K] aux_sym_3583 n K := π'.mulVecLin ∘ₗ linearMapDef_87 L y - linearMapDef_87 L y ∘ₗ π.mulVecLin
  have key : (⊤ : Submodule K (aux_sym_3583 n K)) ≤ LinearMap.ker T := by
    refine hz.symm.le.trans (iSup₂_le fun l _ x hx => ?_)
    simp only [T, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.comp_apply, Matrix.mulVecLin_apply, linearMapDef_87,
      LinearMap.coe_mk, AddHom.coe_mk, sub_eq_zero]
    have hb := aux_mem_lem_918 L hx hy
    by_cases hl : l = k
    · subst hl; rw [(hπ' _ _ hb).1 (by simp; ring), (hπ l x hx).1 rfl]
    · rw [(hπ' _ _ hb).2 (by simp; omega), (hπ l x hx).2 hl, aux_sym_6671.L.aux_eq_zero_lem_1359, zero_mulVec]
  have := key (Submodule.mem_top (x := d))
  simpa [T, linearMapDef_87, sub_eq_zero] using this
end

theorem aux_lem_11189 (hG : auxDef_9884) (hE : auxDef_9297) (hU : auxDef_14023) (hF : aux_sym_4146) : aux_sym_10213 := by
  intro c
  obtain ⟨aux_sym_7491, h_step_48981⟩ := hG c
  obtain ⟨aux_sym_1549, hCE⟩ := hE c
  obtain ⟨aux_sym_7765, h_step_43362⟩ := hU c
  obtain ⟨aux_sym_10302, hCF⟩ := hF c
  refine ⟨(aux_sym_7765 + aux_sym_10302 + 2) * (aux_sym_7765 + 1) + aux_sym_7491, ?_⟩
  intro n L K _ _ v b h_step_6258 V h h' r s hz hh hV h_step_12512 h0 hrs aux_sym_8090
  have hb := aux_le_lem_8817 L v h_step_6258
  have hp : ∀ k : ℕ, 1 ≤ b ^ k := fun k => one_le_pow₀ hb
  have hp0 : ∀ k : ℕ, 0 ≤ b ^ k := fun k => by linarith [hp k]
  have h_step_32698 : ∀ k ≤ (aux_sym_7765 + aux_sym_10302 + 2) * (aux_sym_7765 + 1) + aux_sym_7491, b ^ k * r ≤ b ^ ((aux_sym_7765 + aux_sym_10302 + 2) * (aux_sym_7765 + 1) + aux_sym_7491) * r :=
    fun k hk => mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hb hk) h0
  obtain ⟨h_step_38913, -, -⟩ := hCE n L K v b h_step_6258
  have hz' := aux_lem_18057 L hz
  have h_step_31715 : -h ∈ V := V.neg_mem h_step_12512
  have hs0 : 0 ≤ s := h0.trans hrs
  have h_step_43070 : ∀ g : GL (Fin n) K, g ∈ aux_sym_9965 L K → aux_sym_6671.L.aux_sym_10576 L g.1 := fun g hg =>
    ((Submonoid.mem_units_iff _ _).1 (h_step_38913 hg).1).1
  constructor
  · intro hcf hz2 h_step_21037 hs aux_sym_4595 h_step_42453
    have h_step_44322 := hCF n L K v b h_step_6258 V h r (fun i => V ⊓ lo L h' i) Set.univ hz hh hV h_step_12512 h0
      (lt_of_le_of_lt (h_step_32698 aux_sym_10302 (by nlinarith)) aux_sym_4595) trivial
      (fun i _ => ⟨inf_le_left, fun x hx y hy => ⟨hV x hx.1 y hy.1, by simpa using aux_mem_lem_74 L hx.2 hy.2⟩,
        (h_step_42453 i).1, (h_step_42453 i).2⟩)
    obtain ⟨u, hu, h_step_31892⟩ := h_step_44322
    have hr1 : b ^ aux_sym_10302 * r < 1 := lt_of_le_of_lt (h_step_32698 aux_sym_10302 (by nlinarith)) aux_sym_4595
    have hB := (h_step_43362 n L K v b h_step_6258 V h (b ^ aux_sym_10302 * r) hz hh hV h_step_12512 (mul_nonneg (hp0 _) h0) (by linarith)).2
    obtain ⟨huG, -, h_step_25764, -, -, -⟩ := hB u hu
    obtain ⟨-, h_step_6804, -, -, -, -⟩ := hB u⁻¹ h_step_25764
    have hδ : b ^ aux_sym_7765 * (b ^ aux_sym_10302 * r) = b ^ (aux_sym_7765 + aux_sym_10302) * r := by ring
    have hδ1 : b ^ aux_sym_7765 * (b ^ aux_sym_10302 * r) ≤ 1 := by
      rw [hδ]; linarith [h_step_32698 (aux_sym_7765 + aux_sym_10302) (by nlinarith)]
    have h_step_29557 : aux_sym_8736 v 1 (u⁻¹).1 := aux_lem_1197 v h_step_6804 hδ1
    have h_step_53620 : aux_sym_6671.L.aux_sym_10576 L (u⁻¹).1 := h_step_43070 _ ((aux_sym_9965 L K).inv_mem huG)
    have h_step_17912 : ∀ i y, y ∈ V ⊓ lo L h i → u.1 *ᵥ y ∈ V ⊓ lo L h' i := fun i y hy => by
      rw [← h_step_31892 i trivial]; exact Submodule.mem_map_of_mem hy
    have h_step_14939 : ∀ i w, w ∈ V ⊓ lo L h' i → (u⁻¹).1 *ᵥ w ∈ V ⊓ lo L h i := fun i w hw => by
      rw [← h_step_31892 i trivial] at hw
      obtain ⟨z, aux_sym_10234, rfl⟩ := hw
      simpa [mulVec_mulVec] using aux_sym_10234
    obtain ⟨h2, h_step_269⟩ : ∃ h2, h2 = (u⁻¹).1 *ᵥ h' := ⟨_, rfl⟩
    have h_step_4827 : h' ∈ V ⊓ lo L h' 0 :=
      ⟨h_step_21037, aux_le_lem_3808 L h' 0 ((aux_iff_lem_1164 L).2 (by rw [aux_sym_6671.L.aux_sym_6513]; simp))⟩
    have h_step_33598 : h2 ∈ V := by rw [h_step_269]; exact (h_step_14939 0 h' h_step_4827).1
    have h_step_31238 : h2 - h ∈ V := V.sub_mem h_step_33598 h_step_12512
    have aux_sym_4735 : ∀ j y, y ∈ V → y ∈ wt L h j → ad L K (h2 - h) *ᵥ y ∈ lo L h (j - 1) := by
      intro j y hy hyw
      have huy := h_step_17912 j y ⟨hy, aux_le_lem_3808 L h j hyw⟩
      have hw : ad L K h' *ᵥ (u.1 *ᵥ y) - (j : K) • (u.1 *ᵥ y) ∈ V ⊓ lo L h' (j - 1) :=
        ⟨V.sub_mem (hV h' h_step_21037 _ huy.1) (V.smul_mem _ huy.1), aux_mem_lem_1082 L huy.2⟩
      have := (h_step_14939 (j - 1) _ hw).2
      have e1 : (u⁻¹).1 *ᵥ (ad L K h' *ᵥ (u.1 *ᵥ y)) = ad L K h2 *ᵥ y := by
        rw [mulVec_mulVec, h_step_53620 h', ← mulVec_mulVec, mulVec_mulVec y (u⁻¹).1 u.1, h_step_269]; simp
      have e2 : (u⁻¹).1 *ᵥ ((j : K) • (u.1 *ᵥ y)) = (j : K) • y := by
        rw [mulVec_smul, mulVec_mulVec]; simp
      rw [mulVec_sub, e1, e2] at this
      rw [aux_sym_6671.L.aux_sym_6328, sub_mulVec, (aux_iff_lem_1164 L).1 hyw]
      exact this
    have h_step_26577 := h_step_48981 n L K v b h_step_6258 h hz hh
    choose h_step_18135 h_step_16337 h_step_8219 h_step_38609 using fun k : ℤ => h_step_26577 {k}
    have h_step_28903 : ∀ x ∈ V, ad L K h *ᵥ x ∈ V := fun x hx => hV h h_step_12512 x hx
    have aux_sym_4296 : ∀ k : ℤ, 0 ≤ k → ∀ y ∈ V, ad L K (h_step_18135 k *ᵥ (h2 - h)) *ᵥ y = 0 := by
      intro k hk y hy
      rw [← finset_sum_eq_lem_3 L h_step_38609 hz y, sum_eq_of_finset_lem_118]
      refine Finset.sum_eq_zero fun j _ => ?_
      have h_step_11435 : h_step_18135 j *ᵥ y ∈ V := mem_of_submodule_lem_99 h_step_28903 (h_step_16337 j) hy
      have h_step_46896 : h_step_18135 j *ᵥ y ∈ wt L h j := aux_mem_lem_2239 L (h_step_38609 j) hz y
      rw [← aux_eq_lem_1289 L (h_step_38609 k) (h_step_38609 (j + k)) hz h_step_46896]
      exact aux_eq_zero_lem_1218 L (h_step_38609 (j + k)) (by omega : j - 1 < j + k) (aux_sym_4735 j _ h_step_11435 h_step_46896)
    have aux_sym_6142 : ∀ k : ℤ, 0 ≤ k → h_step_18135 k *ᵥ (h2 - h) = 0 := fun k hk =>
      hcf _ (mem_of_submodule_lem_99 h_step_28903 (h_step_16337 k) h_step_31238) (aux_sym_4296 k hk)
    have h_step_33208 : h2 - h ∈ lo L h (-1) := by
      rw [← finset_sum_eq_lem_3 L h_step_38609 hz (h2 - h)]
      refine Submodule.sum_mem _ fun k _ => ?_
      by_cases hk : 0 ≤ k
      · rw [aux_sym_6142 k hk]; exact Submodule.zero_mem _
      · exact aux_le_lem_8250 L h (by omega) (aux_le_lem_3808 L h k (aux_mem_lem_2239 L (h_step_38609 k) hz _))
    set aux_sym_5985 := b ^ (aux_sym_7765 + aux_sym_10302 + 1) * s with hrm
    have h_step_8389 : 0 ≤ aux_sym_5985 := mul_nonneg (hp0 _) hs0
    have hdb : AuxNs34 v aux_sym_5985 (h2 - h) := by
      have e : h2 - h = (u⁻¹).1 *ᵥ (h' - h) + ((u⁻¹).1 - 1) *ᵥ h := by
        rw [h_step_269, mulVec_sub, sub_mulVec, one_mulVec]; abel
      rw [e]
      refine AuxNs34.add (aux_lem_20014 v (h_step_29557.aux_sym_317 hs zero_le_one hs0) ?_)
        (aux_lem_20014 v (h_step_6804.aux_sym_317 hh (mul_nonneg (hp0 _) (mul_nonneg (hp0 _) h0)) (by linarith)) ?_)
      · rw [hrm, one_mul]; nlinarith [hp (aux_sym_7765 + aux_sym_10302 + 1)]
      · rw [hδ, hrm]
        calc b ^ (aux_sym_7765 + aux_sym_10302) * r * b ≤ b ^ (aux_sym_7765 + aux_sym_10302) * s * b :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrs (hp0 _)) (by linarith)
          _ = b ^ (aux_sym_7765 + aux_sym_10302 + 1) * s := by ring
    set b' := b ^ (aux_sym_7765 + aux_sym_10302 + 2) with hb'
    have hbb' : b ≤ b' := by
      calc b = b ^ 1 := (pow_one b).symm
        _ ≤ b' := pow_le_pow_right₀ hb (by omega)
    have h_step_28227 : AuxNs149 L v c b' := ⟨h_step_6258.1, le_trans h_step_6258.2 (mul_le_mul_of_nonneg_right hbb' (v.ν.nonneg _))⟩
    have h_step_29403 : aux_sym_5985 ≤ b' := by
      rw [hrm, hb']
      calc b ^ (aux_sym_7765 + aux_sym_10302 + 1) * s ≤ b ^ (aux_sym_7765 + aux_sym_10302 + 1) * b := mul_le_mul_of_nonneg_left aux_sym_8090 (hp0 _)
        _ = b ^ (aux_sym_7765 + aux_sym_10302 + 2) := by ring
    have hmem : -(h2 - h) ∈ V ⊓ lo L (-(-h)) (-1) := by
      rw [neg_neg]; exact ⟨V.neg_mem h_step_31238, (lo L h (-1)).neg_mem h_step_33208⟩
    obtain ⟨u', hu', h_step_11623⟩ := (h_step_43362 n L K v b' h_step_28227 V (-h) aux_sym_5985 hz' (aux_lem_20014 v (aux_lem_16629 v hh) hbb') hV h_step_31715
      h_step_8389 h_step_29403).1 _ hmem (aux_lem_16629 v hdb)
    refine ⟨u, u', of_submodule_lem_44 L v hu (h_step_32698 aux_sym_10302 (by nlinarith)), of_submodule_lem_44 L v hu' ?_, ?_⟩
    · rw [hb', hrm, ← mul_assoc, ← pow_mul, ← pow_add]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hb (by nlinarith)) hs0
    · have e : u'.1 *ᵥ h = h2 := by
        have := congrArg Neg.neg h_step_11623
        rw [Matrix.mulVec_neg, neg_neg] at this
        rw [this]; abel
      rw [Units.val_mul, ← mulVec_mulVec, e, h_step_269, mulVec_mulVec]; simp
  · intro u u' hu hu' hh' i
    by_cases h_step_34892 : 1 ≤ b ^ ((aux_sym_7765 + aux_sym_10302 + 2) * (aux_sym_7765 + 1) + aux_sym_7491) * r
    · have triv : ∀ P Q : Submodule K (aux_sym_3583 n K), aux_sym_7087 v (b ^ ((aux_sym_7765 + aux_sym_10302 + 2) * (aux_sym_7765 + 1) + aux_sym_7491) * r) P Q :=
        fun P Q x _ t t0 ht => ⟨0, Q.zero_mem, fun k => by simpa using t0, fun k => by
          simpa using (ht k).trans (by nlinarith)⟩
      exact ⟨triv _ _, triv _ _⟩
    push_neg at h_step_34892
    have h_step_46061 := (h_step_43362 n L K v b h_step_6258 V h r hz hh hV h_step_12512 h0 (hrs.trans aux_sym_8090)).2
    have hBs := (h_step_43362 n L K v b h_step_6258 V (-h) s hz' (aux_lem_16629 v hh) hV h_step_31715 hs0 aux_sym_8090).2
    obtain ⟨huG, aux_sym_1520, h_step_25764, -, -, -⟩ := h_step_46061 u hu
    obtain ⟨-, h_step_6804, -, -, -, -⟩ := h_step_46061 u⁻¹ h_step_25764
    obtain ⟨h_step_51471, -, h_step_810, -, h_step_49565, -⟩ := hBs u' hu'
    obtain ⟨-, -, -, -, h_step_34522, -⟩ := hBs u'⁻¹ h_step_810
    simp only [neg_neg] at h_step_49565 h_step_34522
    have hcu : b ^ aux_sym_7765 * r ≤ b ^ ((aux_sym_7765 + aux_sym_10302 + 2) * (aux_sym_7765 + 1) + aux_sym_7491) * r := h_step_32698 aux_sym_7765 (by nlinarith)
    have h_step_29311 : 0 ≤ b ^ aux_sym_7765 * r := mul_nonneg (hp0 _) h0
    have hu1 : aux_sym_8736 v 1 u.1 := aux_lem_1197 v aux_sym_1520 (by linarith)
    have h_step_46587 : aux_sym_8736 v 1 (u⁻¹).1 := aux_lem_1197 v h_step_6804 (by linarith)
    have hg : aux_sym_6671.L.aux_sym_10576 L (u * u').1 := h_step_43070 _ ((aux_sym_9965 L K).mul_mem huG h_step_51471)
    have hlo : lo L h' i = (lo L h i).map (u * u').1.mulVecLin := by rw [hh']; exact aux_eq_lem_16236 L hg h i
    have keep : ∀ (w : GL (Fin n) K), (∀ i, ∀ y ∈ lo L h i, w.1 *ᵥ y - y ∈ lo L h (i - 1)) →
        ∀ y ∈ lo L h i, w.1 *ᵥ y ∈ lo L h i := fun w hw y hy => by
      have := (lo L h i).add_mem hy (aux_le_lem_8250 L h (by omega) (hw i y hy))
      simpa using this
    refine ⟨fun x hx t t0 ht => ?_, fun x hx t t0 ht => ?_⟩
    · rw [hlo] at hx
      obtain ⟨z', hz', rfl⟩ := hx
      refine ⟨u'.1 *ᵥ z', keep u' h_step_49565 z' hz', ?_, ?_⟩
      · have := h_step_46587.aux_sym_317 ht zero_le_one t0
        simpa [mulVec_mulVec] using this
      · have hzt : AuxNs34 v t (u'.1 *ᵥ z') := by
          have := h_step_46587.aux_sym_317 ht zero_le_one t0
          simpa [mulVec_mulVec] using this
        have e : (u * u').1.mulVecLin z' - u'.1 *ᵥ z' = (u.1 - 1) *ᵥ (u'.1 *ᵥ z') := by
          rw [Matrix.mulVecLin_apply, Units.val_mul, sub_mulVec, one_mulVec, mulVec_mulVec]
        rw [e]
        exact aux_lem_20014 v (aux_sym_1520.aux_sym_317 hzt h_step_29311 t0) (mul_le_mul_of_nonneg_right hcu t0)
    · have hy : u.1 *ᵥ x ∈ lo L h' i := by
        rw [hlo]
        refine Submodule.mem_map.2 ⟨(u'⁻¹).1 *ᵥ x, keep u'⁻¹ h_step_34522 x hx, ?_⟩
        simp [mulVec_mulVec]
      refine ⟨u.1 *ᵥ x, hy, by simpa using hu1.aux_sym_317 ht zero_le_one t0, ?_⟩
      have e : x - u.1 *ᵥ x = -((u.1 - 1) *ᵥ x) := by rw [sub_mulVec, one_mulVec]; abel
      rw [e]
      exact aux_lem_16629 v (aux_lem_20014 v (aux_sym_1520.aux_sym_317 ht h_step_29311 t0) (mul_le_mul_of_nonneg_right hcu t0))

theorem aux_lem_15616 : aux_sym_10213 := aux_lem_11189 aux_lem_7604 aux_lem_1069 aux_lem_30072 aux_lem_30181

end aux_sym_6671.aux_sym_6929
