import Proofs.General.AuxLemmas744

noncomputable section

open scoped LaurentSeries
open HahnSeries (single)

namespace aux_sym_5167.aux_sym_7962.AuxNs3697.aux_sym_10109
open AuxNs3968 AuxNs204

variable {R : Type} [CommRing R] {g n : ℕ}

private lemma aux_eq_lem_9193 (p : ℕ → R) (a : R) (y : R⸨X⸩) : aux_sym_42 p (a • y) = a * aux_sym_42 p y := by
  have hfin : (Function.support fun l : ℕ => y.coeff (-(l : ℤ)) * p l).Finite := by
    refine (Finset.range ((-y.order).toNat + 1)).finite_toSet.subset fun l hl => ?_
    simp only [Function.mem_support, Finset.coe_range, Set.mem_Iio] at hl ⊢
    by_contra hlt
    apply hl
    rw [HahnSeries.coeff_eq_zero_of_lt_order, zero_mul]
    omega
  simp only [aux_sym_42, HahnSeries.coeff_smul, smul_eq_mul, mul_assoc]
  exact (mul_finsum' _ _ hfin).symm

private lemma eq_of_laurent_alg_hom_lem_9 {μ : Rˣ} {σ : R⸨X⸩ ≃ₐ[R] R⸨X⸩}
    (hσ : ∀ y k, (σ y).coeff k = (μ ^ k : Rˣ) * y.coeff k) (p : ℕ → R) (y : R⸨X⸩) :
    aux_sym_42 (fun j => (μ : R) ^ j * p j) (σ y) = aux_sym_42 p y := by
  simp only [aux_sym_42, hσ]
  refine finsum_congr fun l => ?_
  have h : ((μ ^ (-(l : ℤ)) : Rˣ) : R) * (μ : R) ^ l = 1 := by
    rw [zpow_neg, zpow_natCast, ← Units.val_pow_eq_pow_val, Units.inv_mul]
  linear_combination (y.coeff (-(l : ℤ)) * p l) * h

private lemma AuxStruct209.AuxNs4645.aux_eq_lem_105 {C C' : AuxStruct209 R g} {μ : Rˣ} {σ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (h : C.AuxNs4645 μ C')
    (hσ : ∀ y k, (σ y).coeff k = (μ ^ k : Rˣ) * y.coeff k) (j : ℕ) : C'.f j = (μ : R) ^ j • σ (C.f j) := by
  ext k
  have h := h.2 j (k + j)
  simp only [AuxStruct209.c, add_sub_cancel_right] at h
  rw [h, HahnSeries.coeff_smul, hσ, smul_eq_mul, zpow_add, zpow_natCast, Units.val_mul,
    Units.val_pow_eq_pow_val]
  ring

private lemma of_laurent_alg_hom_lem_21 {C C' : AuxStruct209 R g} {μ : Rˣ} {σ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (h : C.AuxNs4645 μ C')
    (hσ : ∀ y k, (σ y).coeff k = (μ ^ k : Rˣ) * y.coeff k) {p : ℕ → R} (hp : aux_decl_954 C p) :
    aux_decl_954 C' (fun j => (μ : R) ^ j * p j) := by
  refine ⟨by simp [hp.1], fun j hj => by show (μ : R) ^ j * p j = 0; rw [hp.2.1 j (h.1 ▸ hj), mul_zero], fun a b => ?_⟩
  rw [AuxStruct209.AuxNs4645.aux_eq_lem_105 h hσ a, AuxStruct209.AuxNs4645.aux_eq_lem_105 h hσ b, ← HahnSeries.C_mul_eq_smul,
    ← HahnSeries.C_mul_eq_smul]
  have hm : HahnSeries.C ((μ : R) ^ a) * σ (C.f a) * (HahnSeries.C ((μ : R) ^ b) * σ (C.f b)) =
      HahnSeries.C ((μ : R) ^ a * (μ : R) ^ b) * σ (C.f a * C.f b) := by
    rw [map_mul, map_mul]
    ring
  rw [hm, HahnSeries.C_mul_eq_smul, aux_eq_lem_9193, eq_of_laurent_alg_hom_lem_9 hσ, ← hp.2.2 a b]
  ring

private lemma aux_sym_126.aux_iff_lem_467 {M M' : aux_sym_126 R g n} {μ : Rˣ} :
    M.AuxNs4645 μ M' ↔ M.toAuxStruct209.AuxNs4645 μ M'.toAuxStruct209 ∧ ∀ i j, M'.val i j = (μ : R) ^ j * M.val i j := by
  constructor
  · rintro ⟨hg, he⟩
    refine ⟨⟨hg, fun j w => he (Sum.inl (j, w))⟩, fun i j => ?_⟩
    simpa [aux_sym_126.aux_sym_201, AuxNs73.aux_sym_257] using he (Sum.inr (i, j))
  · rintro ⟨⟨hg, hc⟩, aux_sym_6589⟩
    refine ⟨hg, ?_⟩
    rintro (⟨j, w⟩ | ⟨i, j⟩)
    · exact hc j w
    · simpa [aux_sym_126.aux_sym_201, AuxNs73.aux_sym_257] using aux_sym_6589 i j

private lemma AuxStruct209.AuxNs4645.aux_lem_392 {C C' C'' : AuxStruct209 R g} {μ : Rˣ} (h' : C.AuxNs4645 μ C')
    (h'' : C.AuxNs4645 μ C'') : C' = C'' := by
  obtain ⟨G', f'⟩ := C'
  obtain ⟨G'', f''⟩ := C''
  obtain ⟨hg', hc'⟩ := h'
  obtain ⟨h_step_55590, aux_sym_1661⟩ := h''
  have hf : f' = f'' := by
    funext j
    ext k
    have h1 := hc' j (k + j)
    have h2 := aux_sym_1661 j (k + j)
    simp only [AuxStruct209.c, add_sub_cancel_right] at h1 h2
    rw [h1, h2]
  simp only at hg' h_step_55590
  subst hf
  rw [hg', h_step_55590]

private lemma aux_sym_126.AuxNs4645.aux_lem_392 {M M' M'' : aux_sym_126 R g n} {μ : Rˣ} (h' : M.AuxNs4645 μ M')
    (h'' : M.AuxNs4645 μ M'') : M' = M'' := by
  obtain ⟨C', v'⟩ := M'
  obtain ⟨C'', v''⟩ := M''
  rw [aux_sym_126.aux_iff_lem_467] at h' h''
  have hc : C' = C'' := AuxStruct209.AuxNs4645.aux_lem_392 h'.1 h''.1
  subst hc
  have aux_sym_6589 : v' = v'' := by
    funext i j
    exact (h'.2 i j).trans (h''.2 i j).symm
  subst aux_sym_6589
  rfl

private lemma eq_of_laurent_lem_4 (a : R) (x : R⸨X⸩) (j : ℕ) : (a • x) ^ j = a ^ j • x ^ j := by
  rw [← HahnSeries.C_mul_eq_smul, ← HahnSeries.C_mul_eq_smul, mul_pow, map_pow]

private lemma mem_of_laurent_subalgebra_lem (A : Subalgebra R R⸨X⸩) (a : R) {x : R⸨X⸩} (hx : x ∈ A) : a • x ∈ A := by
  rw [← HahnSeries.C_mul_eq_smul]
  refine A.mul_mem ?_ hx
  have h : (algebraMap R R⸨X⸩ a) = HahnSeries.C a := by
    rw [HahnSeries.algebraMap_apply']
    simp
  exact h ▸ A.algebraMap_mem a

private lemma aux_sym_126.alg_hom_lem_196 (pl : aux_decl_999) (cells : AuxNs66) {M : aux_sym_126 R g n} (hM : M.AuxNs91) :
    M.AuxNs199 M 1 AlgEquiv.refl := by
  refine ⟨⟨(cells.aux_sym_10313.aux_sym_7914 R).1, ?_⟩, fun i j => ?_⟩
  · ext y
    simp
  · exact (((pl R g M.toAuxStruct209 hM.1).2 (M.val i) (hM.2 i)).2.1 j).symm

private lemma aux_sym_126.aux_lem_4866 (pl : aux_decl_999) (cells : AuxNs66) {M : aux_sym_126 R g n} (hM : M.AuxNs91) (μ : Rˣ) :
    ∃ M' Φ, M'.AuxNs91 ∧ M.AuxNs4645 μ M' ∧ M.AuxNs199 M' μ Φ ∧ ∀ S, M.AuxNs2025 S → M'.AuxNs2025 S := by
  obtain ⟨C', Φ, hC', aux_sym_9897, hiso, hΦ, -, hN, hE⟩ := (cells.aux_sym_10313.aux_sym_9134 R g M.toAuxStruct209 hM.1).2.2.2.2.1 μ
  have aux_sym_6589 : (⟨C', fun i j => (μ : R) ^ j * M.val i j⟩ : aux_sym_126 R g n).AuxNs91 :=
    ⟨hC', fun i => of_laurent_alg_hom_lem_21 aux_sym_9897 hΦ (hM.2 i)⟩
  refine ⟨⟨C', fun i j => (μ : R) ^ j * M.val i j⟩, Φ, aux_sym_6589, aux_sym_126.aux_iff_lem_467.2 ⟨aux_sym_9897, fun _ _ => rfl⟩,
    ⟨hiso, fun i j => ?_⟩, fun S hS => ⟨⟨hC', hE hS.1.2.1, hN hS.1.2.2.1, aux_sym_9897.1.trans hS.1.2.2.2⟩, aux_sym_6589⟩⟩
  change M.val i j = aux_sym_42 (fun j => (μ : R) ^ j * M.val i j) (Φ (M.f j))
  rw [eq_of_laurent_alg_hom_lem_9 hΦ]
  exact (((pl R g _ hM.1).2 _ (hM.2 i)).2.1 j).symm

private lemma aux_sym_126.AuxNs199.symm (pl : aux_decl_999) (cells : AuxNs66) {M D : aux_sym_126 R g n} (hM : M.AuxNs91)
    (hD : D.AuxNs91) {μ : Rˣ} {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (h : M.AuxNs199 D μ Φ) : D.AuxNs199 M μ⁻¹ Φ.symm := by
  refine ⟨⟨(((cells.aux_sym_10313.aux_sym_7914 R).2 μ).2 Φ h.1.1).1, ?_⟩, fun i j => ?_⟩
  · rw [← h.1.2, Subalgebra.map_map]
    ext y
    simp
  · have hy : Φ.symm (D.f j) ∈ M.ring := by
      have hf : D.f j ∈ D.ring := Algebra.subset_adjoin ⟨j, rfl⟩
      rw [← h.1.2] at hf
      obtain ⟨x, hx, hxe⟩ := Subalgebra.mem_map.1 hf
      have : x = Φ.symm (D.f j) := by
        rw [← hxe]
        simp
      exact this ▸ hx
    have hF := (((pl R g M.toAuxStruct209 hM.1).2 (M.val i) (hM.2 i)).2.2.2.2.2 D.toAuxStruct209 μ Φ hD.1 h.1).2
      (D.val i) (hD.2 i) (h.2 i) _ hy
    rw [hF, AlgEquiv.apply_symm_apply, ((pl R g D.toAuxStruct209 hD.1).2 (D.val i) (hD.2 i)).2.1 j]

private lemma aux_sym_126.AuxNs199.aux_lem_417 (pl : aux_decl_999) (cells : AuxNs66) {M D : aux_sym_126 R g n} (hM : M.AuxNs91)
    (hD : D.AuxNs91) {μ : Rˣ} {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (h : M.AuxNs199 D μ Φ) (hg : M.AuxNs168) : D.AuxNs168 := by
  intro L _ _ ρ
  refine ⟨fun _ => ⟨?_, ?_⟩, fun _ => ⟨(), by simp⟩⟩
  · obtain ⟨Φ', h_step_43071, hcomm⟩ := (((cells.aux_sym_10313.aux_sym_7914 R).2 μ).2 Φ h.1.1).2.2.1 L ρ
    have h_step_42482 := ((cells.aux_sym_10313.aux_sym_9134 R g M.toAuxStruct209 hM.1).2.2.2.2.2.1 L ρ).2.2.2.2 D.toAuxStruct209 μ Φ Φ'
      hD.1 h.1 h_step_43071 hcomm
    have hic : IsIntegrallyClosed (M.toAuxStruct209.map ρ).ring := ((hg L ρ).1 ⟨(), by simp⟩).1
    change IsIntegrallyClosed (D.toAuxStruct209.map ρ).ring
    rw [← h_step_42482.2]
    exact IsIntegrallyClosed.of_equiv (AlgEquiv.subalgebraMap Φ' (M.toAuxStruct209.map ρ).ring).toRingEquiv
  · intro i j hij
    have hinj : Function.Injective (M.map ρ).val := ((hg L ρ).1 ⟨(), by simp⟩).2
    apply hinj
    change ρ ∘ M.val i = ρ ∘ M.val j
    change ρ ∘ D.val i = ρ ∘ D.val j at hij
    funext k
    simp only [Function.comp_apply, h.2 i k, h.2 j k]
    rw [← ((pl R g D.toAuxStruct209 hD.1).2 (D.val i) (hD.2 i)).2.2.2.2.1 L ρ |>.2,
      ← ((pl R g D.toAuxStruct209 hD.1).2 (D.val j) (hD.2 j)).2.2.2.2.1 L ρ |>.2, hij]

private lemma aux_sym_126.AuxNs199.aux_sym_8494 (pl : aux_decl_999) {M D : aux_sym_126 R g n} (hM : M.AuxNs91)
    (hD : D.AuxNs91) {μ : Rˣ} {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (h : M.AuxNs199 D μ Φ) (hb : M.aux_sym_9380) : D.aux_sym_9380 := by
  obtain ⟨T, hT, h_step_1243⟩ := hb
  have hc := h.1.1 (-1) T (fun m hm => hT.2 m (by simpa using hm))
  refine ⟨(μ : R) • Φ T, ⟨?_, fun m hm => ?_⟩, fun j hj => ⟨?_, fun i => ?_⟩⟩
  · have h1 : (-((1 : ℕ) : ℤ)) = -1 := by simp
    rw [HahnSeries.coeff_smul, h1, hc.2, smul_eq_mul, show T.coeff (-1) = 1 by simpa using hT.1, mul_one,
      ← Units.val_mul, zpow_neg_one, mul_inv_cancel, Units.val_one]
  · rw [HahnSeries.coeff_smul, hc.1 m (by simpa using hm), smul_zero]
  · rw [eq_of_laurent_lem_4, ← map_pow]
    refine mem_of_laurent_subalgebra_lem _ _ ?_
    rw [← h.1.2]
    exact Subalgebra.mem_map.2 ⟨_, (h_step_1243 j hj).1, rfl⟩
  · rw [eq_of_laurent_lem_4, ← map_pow, aux_eq_lem_9193,
      ← (((pl R g M.toAuxStruct209 hM.1).2 (M.val i) (hM.2 i)).2.2.2.2.2 D.toAuxStruct209 μ Φ hD.1 h.1).2
        (D.val i) (hD.2 i) (h.2 i) _ (h_step_1243 j hj).1, (h_step_1243 j hj).2 i, mul_zero]

private lemma aux_sym_126.AuxNs199.trans (pl : aux_decl_999) (cells : AuxNs66) {M D D' : aux_sym_126 R g n}
    (hD : D.AuxNs91) (hD' : D'.AuxNs91) {μ ν : Rˣ} {Φ Ψ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (h : M.AuxNs199 D μ Φ) (h' : D.AuxNs199 D' ν Ψ) :
    M.AuxNs199 D' (μ * ν) (Φ.trans Ψ) := by
  refine ⟨⟨(((cells.aux_sym_10313.aux_sym_7914 R).2 μ).2 Φ h.1.1).2.1 ν Ψ h'.1.1, ?_⟩, fun i j => ?_⟩
  · rw [← h'.1.2, ← h.1.2, Subalgebra.map_map]
    congr 1
  · have hy : Φ (M.f j) ∈ D.ring := by
      rw [← h.1.2]
      exact Subalgebra.mem_map.2 ⟨_, Algebra.subset_adjoin ⟨j, rfl⟩, rfl⟩
    rw [h.2 i j, AlgEquiv.trans_apply]
    exact (((pl R g D.toAuxStruct209 hD.1).2 (D.val i) (hD.2 i)).2.2.2.2.2 D'.toAuxStruct209 ν Ψ hD'.1 h'.1).2
      (D'.val i) (hD'.2 i) (h'.2 i) _ hy

private lemma eq_of_laurent_alg_hom_lem_27 (Ψ : R⸨X⸩ ≃ₐ[R] R⸨X⸩) (r : R) (y : R⸨X⸩) : Ψ (r • y) = r • Ψ y := by
  rw [← HahnSeries.C_mul_eq_smul, ← HahnSeries.C_mul_eq_smul, map_mul]
  congr 1
  have h : (algebraMap R R⸨X⸩ r) = HahnSeries.C r := by
    rw [HahnSeries.algebraMap_apply']
    simp
  rw [← h]
  exact Ψ.commutes r

private lemma aux_sym_126.AuxNs6072.aux_sym_226 (cells : AuxNs66) {M M' D D' : aux_sym_126 R g n} (hM : M.AuxNs91)
    {μ : Rˣ} {S : Finset ℕ} {b : Fin (2 * g) → R} (hM' : M.AuxNs4645 μ M') (hD' : D.AuxNs4645 μ D')
    (hs : M.AuxNs6072 S b D) : ∃ b', M'.AuxNs6072 S b' D' := by
  obtain ⟨⟨⟨aux_sym_989, -, h_step_48966, -⟩, hN, h_step_4656⟩, h_step_38058, Φ, ⟨hiso, aux_sym_1515⟩, aux_sym_875⟩ := hs
  rw [aux_sym_126.aux_iff_lem_467] at hM' hD'
  obtain ⟨C₁, aux_sym_2595, -, hC₁, h_step_10371, h_step_7858, -, -, -⟩ := (cells.aux_sym_10313.aux_sym_9134 R g M.toAuxStruct209 hM.1).2.2.2.2.1 μ
  obtain ⟨D₁, h_step_13421, h_step_20319, h_step_41229, h_step_22877, h_step_26462, h_step_34931, h_step_22190, -⟩ :=
    (cells.aux_sym_10313.aux_sym_9134 R g D.toAuxStruct209 h_step_38058.1).2.2.2.2.1 μ
  obtain rfl := AuxStruct209.AuxNs4645.aux_lem_392 hM'.1 hC₁
  obtain rfl := AuxStruct209.AuxNs4645.aux_lem_392 hD'.1 h_step_41229
  have h_step_53332 := cells.aux_sym_10313.aux_sym_7914 R
  have hsymm := ((h_step_53332.2 μ).2 aux_sym_2595 h_step_10371.1).1
  have h1 := ((h_step_53332.2 1).2 Φ hiso.1).2.1 μ h_step_13421 h_step_22877.1
  have h2 := ((h_step_53332.2 μ⁻¹).2 aux_sym_2595.symm hsymm).2.1 _ _ h1
  rw [one_mul, inv_mul_cancel] at h2
  have hf := AuxStruct209.AuxNs4645.aux_eq_lem_105 hM'.1 h_step_7858
  have h_step_41106 : ∀ i, D'.val i = fun j => (μ : R) ^ j * D.val i j := fun i => funext (hD'.2 i)
  have aux_sym_7267 : M'.aux_sym_262 (fun h : Fin (2 * g) => (μ : R) ^ (2 * g - h.1) * b h) =
      (μ : R) ^ (2 * g) • aux_sym_2595 (M.aux_sym_262 b) := by
    simp only [AuxStruct209.aux_sym_262, hf, map_add, map_sum, eq_of_laurent_alg_hom_lem_27, smul_add, Finset.smul_sum, smul_smul]
    congr 1
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [mul_right_comm, ← pow_add, Nat.sub_add_cancel h.2.le]
  have h_step_35653 : M'.ring.map (aux_sym_2595.symm.trans (Φ.trans h_step_13421) : R⸨X⸩ →ₐ[R] R⸨X⸩) = D'.ring := by
    rw [← h_step_22877.2, ← hiso.2, ← h_step_10371.2, Subalgebra.map_map, Subalgebra.map_map]
    congr 1
    ext y
    simp
  have h_step_17135 : (aux_sym_2595.symm.trans (Φ.trans h_step_13421)) (M'.aux_sym_262 fun h : Fin (2 * g) => (μ : R) ^ (2 * g - h.1) * b h) =
      single (-(2 * g : ℕ) : ℤ) 1 := by
    rw [aux_sym_7267, AlgEquiv.trans_apply, AlgEquiv.trans_apply, eq_of_laurent_alg_hom_lem_27, AlgEquiv.symm_apply_apply,
      eq_of_laurent_alg_hom_lem_27, aux_sym_875, eq_of_laurent_alg_hom_lem_27]
    ext k
    rw [HahnSeries.coeff_smul, h_step_26462, smul_eq_mul, HahnSeries.coeff_single]
    split_ifs with hk
    · subst hk
      rw [mul_one, ← Units.val_pow_eq_pow_val, ← Units.val_mul, zpow_neg, zpow_natCast,
        mul_inv_cancel, Units.val_one]
    · simp
  have h_step_35492 : D'.AuxNs91 := ⟨h_step_20319, fun i => by rw [h_step_41106 i]; exact of_laurent_alg_hom_lem_21 hD'.1 h_step_26462 (h_step_38058.2 i)⟩
  refine ⟨fun h => (μ : R) ^ (2 * g - h.1) * b h,
    ⟨⟨fun h hh => ?_, h_step_20319, by rw [hD'.1.1, h_step_48966], aux_sym_2595.symm.trans (Φ.trans h_step_13421), ⟨h2, h_step_35653⟩, h_step_17135⟩, h_step_22190 hN,
      by rw [h_step_34931]; exact h_step_4656⟩, h_step_35492, aux_sym_2595.symm.trans (Φ.trans h_step_13421), ⟨⟨h2, h_step_35653⟩, fun i j => ?_⟩, h_step_17135⟩
  · simp [aux_sym_989 h (hM'.1.1 ▸ hh)]
  · rw [hM'.2 i j, hf j, AlgEquiv.trans_apply, AlgEquiv.trans_apply, eq_of_laurent_alg_hom_lem_27, AlgEquiv.symm_apply_apply,
      eq_of_laurent_alg_hom_lem_27, eq_of_laurent_alg_hom_lem_27, h_step_41106 i, aux_eq_lem_9193, eq_of_laurent_alg_hom_lem_9 h_step_26462, ← aux_sym_1515 i j]

private lemma aux_sym_126.exists_of_finset_lem (pl : aux_decl_999) (cells : AuxNs66) {M : aux_sym_126 R g n} (hg : 0 < g)
    (hM : M.AuxNs91) (hs : IsUnit (small g : R)) {S : Finset ℕ} {b : Fin (2 * g) → R} {C' : AuxStruct209 R g}
    (hC : M.toAuxStruct209.AuxNs6072 S b C') : ∃! p, M.AuxNs6072 S b ⟨C', p⟩ := by
  obtain ⟨h_step_22929, hMp⟩ := hM
  have hC' := hC
  obtain ⟨⟨-, h_step_31245, -, h_step_13866, h_step_27982, h_step_36520⟩, -, -⟩ := hC'
  have h2g : IsUnit ((2 * g : ℕ) : R) := by
    refine isUnit_of_dvd_unit (Nat.cast_dvd_cast (Nat.dvd_factorial (by omega) ?_)) hs
    calc 2 * g ≤ 4 * g + 2 := by omega
      _ ≤ (4 * g + 2) ^ 4 := Nat.le_self_pow (by norm_num) _
  have h_step_53332 := cells.aux_sym_10313.aux_sym_7914 R
  have hsymm := (((h_step_53332.2 1).2 h_step_13866 h_step_27982.1).1)
  have hmonic : AuxNs2916 (2 * g) (M.aux_sym_262 b) := by
    have hy : M.aux_sym_262 b = h_step_13866.symm (single (-(2 * g : ℕ) : ℤ) 1) := by
      rw [← h_step_36520, AlgEquiv.symm_apply_apply]
    have hz : ∀ m < (-(2 * g : ℕ) : ℤ), (single (-(2 * g : ℕ) : ℤ) (1 : R)).coeff m = 0 := fun m hm => by
      simp only [HahnSeries.coeff_single]
      split_ifs with h
      · omega
      · rfl
    have h1 := hsymm _ _ hz
    refine ⟨?_, fun m hm => ?_⟩
    · rw [hy, h1.2]
      simp
    · rw [hy]
      exact h1.1 m hm
  obtain ⟨h_step_6231, -, huniq⟩ := cells.aux_sym_10313.root R (2 * g) (M.aux_sym_262 b) (by omega) h2g hmonic
  have aux_sym_2202 := fun i => ((pl R g M.toAuxStruct209 h_step_22929).2 (M.val i) (hMp i)).2.2.2.2.2 C' 1 h_step_13866 h_step_31245 h_step_27982
  choose p hp hpu using fun i => (aux_sym_2202 i).1
  refine ⟨p, ⟨hC, ⟨h_step_31245, fun i => (hp i).1⟩, h_step_13866, ⟨h_step_27982, fun i j => (hp i).2 j⟩, h_step_36520⟩, ?_⟩
  rintro q ⟨-, hqv, h_step_13061, h_step_9885, h_step_32558⟩
  have e1 := huniq h_step_13061 ⟨h_step_9885.1.1, h_step_32558⟩
  have e0 := huniq h_step_13866 ⟨h_step_27982.1, h_step_36520⟩
  have e : h_step_13061 = h_step_13866 := e1.trans e0.symm
  subst e
  funext i
  exact hpu i (q i) ⟨hqv.2 i, h_step_9885.2 i⟩

private lemma aux_sym_126.AuxNs199.map (pl : aux_decl_999) (cells : AuxNs66) {M D : aux_sym_126 R g n} (hM : M.AuxNs91)
    (hD : D.AuxNs91) {μ : Rˣ} {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (h : M.AuxNs199 D μ Φ) {R' : Type} [CommRing R'] (ρ : R →+* R') :
    ∃ Φ' : R'⸨X⸩ ≃ₐ[R'] R'⸨X⸩, (M.map ρ).AuxNs199 (D.map ρ) (Units.map (ρ : R →* R') μ) Φ' ∧
      ∀ y : R⸨X⸩, Φ' (y.map ρ) = (Φ y).map ρ := by
  obtain ⟨h_step_22929, -⟩ := hM
  obtain ⟨h_step_3241, h_step_13365⟩ := hD
  obtain ⟨Φ', h_step_43071, hcomm⟩ := (((cells.aux_sym_10313.aux_sym_7914 R).2 μ).2 Φ h.1.1).2.2.1 R' ρ
  have h_step_42482 := ((cells.aux_sym_10313.aux_sym_9134 R g M.toAuxStruct209 h_step_22929).2.2.2.2.2.1 R' ρ).2.2.2.2 D.toAuxStruct209 μ Φ Φ' h_step_3241
    h.1 h_step_43071 hcomm
  refine ⟨Φ', ⟨h_step_42482, fun i j => ?_⟩, hcomm⟩
  show ρ (M.val i j) = aux_sym_42 (ρ ∘ D.val i) (Φ' ((M.f j).map ρ))
  rw [hcomm, (((pl R g D.toAuxStruct209 h_step_3241).2 (D.val i) (h_step_13365 i)).2.2.2.2.1 R' ρ).2, h.2 i j]

private lemma aux_sym_126.of_ring_hom_lem_37 (pl : aux_decl_999) (cells : AuxNs66) {M : aux_sym_126 R g n} (hM : M.AuxNs91)
    {R' : Type} [CommRing R'] (ρ : R →+* R') : (M.map ρ).AuxNs91 := by
  obtain ⟨hC, hp⟩ := hM
  exact ⟨((cells.aux_sym_10313.aux_sym_9134 R g M.toAuxStruct209 hC).2.2.2.2.2.1 R' ρ).1,
    fun i => (((pl R g M.toAuxStruct209 hC).2 (M.val i) (hp i)).2.2.2.2.1 R' ρ).1⟩

private lemma AuxStruct209.eq_of_ring_hom_lem_264 (C : AuxStruct209 R g) {a : ℕ} (b : Fin a → R) {R' : Type} [CommRing R'] (ρ : R →+* R') :
    (C.map ρ).aux_sym_262 (ρ ∘ b) = (C.aux_sym_262 b).map ρ := by
  ext k
  simp [AuxStruct209.aux_sym_262, AuxStruct209.map, HahnSeries.map]

private lemma aux_sym_126.AuxNs6072.map (pl : aux_decl_999) (cells : AuxNs66) {M D : aux_sym_126 R g n} (hM : M.AuxNs91)
    {S : Finset ℕ} {b : Fin (2 * g) → R} (hs : M.AuxNs6072 S b D) {R' : Type} [CommRing R'] (ρ : R →+* R') :
    (M.map ρ).AuxNs6072 S (ρ ∘ b) (D.map ρ) := by
  obtain ⟨⟨⟨aux_sym_989, h_step_38058, h_step_48966, -⟩, hN, h_step_4656⟩, h_step_41106, Φ, hiso, aux_sym_875⟩ := hs
  obtain ⟨Φ', h_step_42482, hcomm⟩ := aux_sym_126.AuxNs199.map pl cells hM h_step_41106 hiso ρ
  rw [map_one] at h_step_42482
  have hD := (cells.aux_sym_10313.aux_sym_9134 R g D.toAuxStruct209 h_step_38058).2.2.2.2.2.1 R' ρ
  have aux_sym_7267 : Φ' ((M.map ρ).toAuxStruct209.aux_sym_262 (ρ ∘ b)) = single (-(2 * g : ℕ) : ℤ) 1 := by
    rw [show (M.map ρ).toAuxStruct209 = M.toAuxStruct209.map ρ from rfl, AuxStruct209.eq_of_ring_hom_lem_264, hcomm, aux_sym_875]
    ext k
    simp [HahnSeries.map, HahnSeries.coeff_single]
  refine ⟨⟨⟨fun h hh => ?_, hD.1, h_step_48966, Φ', h_step_42482.1, aux_sym_7267⟩, hD.2.2.1 hN, ?_⟩,
    aux_sym_126.of_ring_hom_lem_37 pl cells h_step_41106 ρ, Φ', h_step_42482, aux_sym_7267⟩
  · show ρ (b h) = 0
    rw [aux_sym_989 h hh, map_zero]
  · show IsUnit (D.toAuxStruct209.map ρ).aux_sym_211
    rw [hD.2.1]
    exact h_step_4656.map ρ

theorem aux_lem_26963 : auxDef_12702 := by
  intro aux_sym_5141 pl R _ g n M hg hM
  have cells := aux_sym_5141.cells
  refine ⟨aux_sym_126.alg_hom_lem_196 pl cells hM, aux_sym_126.aux_lem_4866 pl cells hM, fun _ _ _ => aux_sym_126.AuxNs4645.aux_lem_392,
    fun D μ Φ hD h => ⟨aux_sym_126.AuxNs199.symm pl cells hM hD h, aux_sym_126.AuxNs199.aux_lem_417 pl cells hM hD h,
      aux_sym_126.AuxNs199.aux_sym_8494 pl hM hD h, fun D' ν Ψ hD' h' => aux_sym_126.AuxNs199.trans pl cells hD hD' h h'⟩,
    fun _ _ _ _ _ _ hM' hD' hs => aux_sym_126.AuxNs6072.aux_sym_226 cells hM hM' hD' hs,
    fun hs _ _ _ hC => aux_sym_126.exists_of_finset_lem pl cells hg hM hs hC,
    fun R' _ ρ => ⟨aux_sym_126.of_ring_hom_lem_37 pl cells hM ρ, fun _ _ _ hs => aux_sym_126.AuxNs6072.map pl cells hM hs ρ,
      fun D μ Φ hD h => (aux_sym_126.AuxNs199.map pl cells hM hD h ρ).imp fun _ h => h.1⟩⟩

end aux_sym_5167.aux_sym_7962.AuxNs3697.aux_sym_10109
