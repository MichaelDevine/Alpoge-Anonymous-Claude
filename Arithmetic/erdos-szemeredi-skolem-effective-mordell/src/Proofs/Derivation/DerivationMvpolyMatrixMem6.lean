module
public import Proofs.Derivation.DerivationMatrixDet14
public import Proofs.MvPolynomial.MvpolyMatrixRingHomEq18
public import Proofs.MvPolynomial.MvpolyRingHomAlgHomEq13

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953.AuxNs6656.AuxNs1337

open MvPolynomial aux_sym_5167.aux_sym_6953 aux_sym_5167.AuxStruct51 aux_sym_5167.AuxNs256 Matrix Complex

variable {g M : ℕ}

theorem aux_mem_lem_606 (T : AuxNs4691 g M) {N : ℕ} (hN : 0 < N) (hc : T.c ∣ N) (o : Fin T.r) :
    (T.c : auxDef_9557 g)⁻¹ ∈ aux_decl_45 (auxDef_9557 g) (T.aux_decl_360 N o) := by
  obtain ⟨q, hq⟩ := hc
  have aux_sym_2439 : (q : auxDef_9557 g) ≠ 0 := Nat.cast_ne_zero.2 fun h => by simp [h] at hq; omega
  have h_step_55273 : (T.c : auxDef_9557 g) ≠ 0 := Nat.cast_ne_zero.2 T.aux_sym_5219.ne'
  have hch := T.alg_hom_ne_zero_lem_7 o
  have e : (T.c : auxDef_9557 g)⁻¹ = (q : auxDef_9557 g) *
      algebraMap T.cone.auxDef_10237 (auxDef_9557 g) (T.cone.aux_sym_4193 (T.ch o)) *
        (algebraMap T.cone.auxDef_10237 (auxDef_9557 g) (T.aux_decl_360 N o))⁻¹ := by
    rw [T.alg_hom_lem_156, hq]
    push_cast
    field_simp
  rw [e]
  exact mul_mem (mul_mem (Subalgebra.natCast_mem _ q) (Subalgebra.algebraMap_mem _ _))
    (Algebra.subset_adjoin (Set.mem_singleton _))

theorem alg_hom_mem_lem_50 (T : AuxNs4691 g M) {N : ℕ} (hN : 0 < N) (hc : T.c ∣ N) (o : Fin T.r)
    (f : Frame g M) :
    algHomComplexDef_19 g (auxDef_10476 M f) ∈ (algebraMap (T.auxDef_8912 N o) (auxDef_9557 g)).range := by
  have h_step_55273 : (T.c : auxDef_9557 g) ≠ 0 := Nat.cast_ne_zero.2 T.aux_sym_5219.ne'
  refine ⟨⟨(T.c : auxDef_9557 g)⁻¹, aux_mem_lem_606 T hN hc o⟩ *
    algebraMap T.cone.auxDef_10237 (T.auxDef_8912 N o) (T.cone.aux_sym_4193 (T.cone.W (T.aux_sym_3847.symm f))), ?_⟩
  rw [map_mul, T.alg_hom_lem_52]
  show (T.c : auxDef_9557 g)⁻¹ * algebraMap T.cone.auxDef_10237 (auxDef_9557 g) (T.cone.aux_sym_4193 (T.cone.W (T.aux_sym_3847.symm f))) = _
  rw [T.alg_hom_eq_of_mvpoly_lem_21, T.alg_hom_fld_18, Equiv.apply_symm_apply, alg_hom_eq_lem_175, ← mul_assoc,
    inv_mul_cancel₀ h_step_55273, one_mul]

theorem alg_hom_eq_lem_101 (T : AuxNs4691 g M) (a : T.cone.θ) :
    algebraMap T.cone.auxDef_10237 (auxDef_9557 g) (T.cone.aux_sym_4193 (X (.inl a))) = algHomComplexDef_19 g (aux_sym_3115 M (T.aux_sym_7857 a)) := by
  simpa using AuxNs5683.AuxNs4691.alg_hom_lem_73 T (T.aux_sym_7857 a)

theorem alg_hom_lem_47 (T : AuxNs4691 g M) (φ : T.cone.Φ) :
    algebraMap T.cone.auxDef_10237 (auxDef_9557 g) (T.cone.aux_sym_4193 (T.cone.W φ)) =
      T.c * algHomComplexDef_19 g (auxDef_10476 M (T.aux_sym_3847 φ)) := by
  rw [T.alg_hom_eq_of_mvpoly_lem_21, T.alg_hom_fld_18, alg_hom_eq_lem_175]

theorem sum_eq_lem_837 {ι : Type} [Fintype ι] (f : Frame g M) (i : optionDef_95 g) (w : ι → optionDef_95 g → auxDef_9557 g) :
    detSumDef_4 f i (∑ c, w c) = ∑ c, detSumDef_4 f i (w c) := by
  simp only [sum_eq_lem_468, Finset.sum_apply, Finset.mul_sum]
  exact Finset.sum_comm

theorem ideal_alg_hom_of_mvpoly_lem_3 (T : AuxNs4691 g M) (R : aux_sym_10374 g M → auxDef_3815 g M →
    auxDef_3815 g M → aux_sym_10374 g M → MvPolynomial (Option (aux_sym_10374 g M)) ℤ)
    (U : T.cone.A → MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ) (a : T.cone.θ) (e e' : auxDef_3815 g M)
    (c : T.cone.θ) :
    algebraMap T.cone.auxDef_10237 (auxDef_9557 g) (Ideal.Quotient.mk T.cone.I ((mvpolyOptionAevalDef_4 T R U).R a e e' c)) =
      aeval (fun o : Option (aux_sym_10374 g M) => o.elim (algebraMap ℂ (auxDef_9557 g) (auxDef_11426 M))
        fun b => algHomComplexDef_19 g (aux_sym_3115 M b)) (R (T.aux_sym_7857 a) e e' (T.aux_sym_7857 c)) := by
  show ((algebraMap T.cone.auxDef_10237 (auxDef_9557 g)).comp (Ideal.Quotient.mk T.cone.I)) (aeval _ _) = _
  erw [aeval_eq_of_mvpoly_ring_hom_lem_19]
  congr 2
  funext o
  cases o with
  | none =>
    show algebraMap T.cone.auxDef_10237 (auxDef_9557 g) (T.cone.aux_sym_4193 T.root) = _
    rw [T.alg_hom_eq_of_mvpoly_lem_15, T.alg_hom_complex_fld_2, alg_hom_complex_eq_lem_12]
    rfl
  | some b =>
    show algebraMap T.cone.auxDef_10237 (auxDef_9557 g) (T.cone.aux_sym_4193 (X (.inl (T.aux_sym_7857.symm b)))) = _
    rw [alg_hom_eq_lem_101, Equiv.apply_symm_apply]
    rfl

theorem derivation_matrix_eq_of_mvpoly_lem (T : AuxNs4691 g M) (hM : 0 < M) (h2 : 2 ∣ M) {N : ℕ} (hN : 0 < N) (hN2 : 2 * T.N₀ ∣ N)
    (hc : T.c ∣ N) {s : ℕ} {R : aux_sym_10374 g M → auxDef_3815 g M → auxDef_3815 g M →
      aux_sym_10374 g M → MvPolynomial (Option (aux_sym_10374 g M)) ℤ} (hR : mvpolyOptionAevalDef_10 s R)
    (U : T.cone.A → MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ) (c₀ : aux_sym_10374 g M) (φ : T.cone.Φ)
    (i : optionDef_95 g) :
    ∃ (v : Matrix (Fin g) (Fin g) (auxDef_9557 g)) (d : aux_sym_10374 g M → Derivation ℤ (auxDef_9557 g) (auxDef_9557 g)),
      (∀ c j, d c (algebraMap T.cone.auxDef_10237 (auxDef_9557 g) (T.cone.aux_sym_4193 (X (.inl (T.aux_sym_7857.symm (T.aux_sym_3847 φ j)))))) =
        if i = j then algebraMap T.cone.auxDef_10237 (auxDef_9557 g) (T.cone.aux_sym_4193 (T.cone.W φ)) else 0) ∧
      (∀ o c a, d c (algHomDef_256 M a / algHomDef_256 M c) ∈
        aux_sym_7565 (aux_decl_45 (auxDef_9557 g) (T.aux_decl_360 N o)) (algHomDef_256 M) c) ∧
      (∀ c z, d c z = d c₀ z - ∑ j, ∑ l, v j l *
        (derivationComplexDef_9 l (algHomDef_256 M c / algHomDef_256 M c₀) /
          (algHomDef_256 M c / algHomDef_256 M c₀) * derivationComplexDef_9 j z)) ∧
      (∀ o (e e' : aux_sym_10374 g M), auxDef_640 M e ⬝ᵥ v *ᵥ auxDef_640 M e' ∈
        aux_decl_45 (auxDef_9557 g) (T.aux_decl_360 N o)) ∧
      ∀ a (e e' : auxDef_3815 g M), 2 ^ g * algebraMap T.cone.auxDef_10237 (auxDef_9557 g)
          (Ideal.Quotient.mk T.cone.I (X (.inl a))) ^ 2 * (auxDef_640 M e.1 ⬝ᵥ v *ᵥ auxDef_640 M e'.1) =
        ∑ c, algebraMap T.cone.auxDef_10237 (auxDef_9557 g) (Ideal.Quotient.mk T.cone.I ((mvpolyOptionAevalDef_4 T R U).R a e e' c)) *
          d c₀ (algebraMap T.cone.auxDef_10237 (auxDef_9557 g) (Ideal.Quotient.mk T.cone.I (X (.inl c)))) := by
  set f := T.aux_sym_3847 φ
  have B := fun o => (T.alg_hom_eq_lem_418 (M := M) hN hN2 o).choose
  have hW := fun o => alg_hom_mem_lem_50 T hN hc o
  let d : aux_sym_10374 g M → Derivation ℤ (auxDef_9557 g) (auxDef_9557 g) :=
    fun c => (T.c : ℤ) • (derivationComplexSumDef_2 f i c).restrictScalars ℤ
  have hd : ∀ c z, d c z = (T.c : auxDef_9557 g) * derivationComplexSumDef_2 f i c z := by
    intro c z
    show (T.c : ℤ) • derivationComplexSumDef_2 f i c z = _
    rw [zsmul_eq_mul, Int.cast_natCast]
  have aux_sym_6589 : ∀ e e' : aux_sym_10374 g M, auxDef_640 M e ⬝ᵥ ((T.c : auxDef_9557 g) • matrixDef_239 f i) *ᵥ
      auxDef_640 M e' = (T.c : auxDef_9557 g) * detSumDef_4 f i (auxDef_9442 g • auxDef_9028 M e e') := by
    intro e e'
    rw [Matrix.smul_mulVec, dotProduct_smul, aux_lem_29742, smul_eq_mul]
  refine ⟨(T.c : auxDef_9557 g) • matrixDef_239 f i, d, fun c j => ?_, fun o c a => ?_, fun c z => ?_, fun o e e' => ?_,
    fun a e e' => ?_⟩
  · rw [hd, alg_hom_eq_lem_101, Equiv.apply_symm_apply, aux_eq_lem_5535, alg_hom_lem_47]
    split_ifs
    · rfl
    · simp
  · rw [hd]
    exact mul_mem (Subalgebra.natCast_mem _ _) (mem_of_alg_hom_lem_10 hM h2 (B o) (hW o) f i c a)
  · rw [hd, hd, sum_eq_lem_280 f i c c₀ z, mul_sub, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [Matrix.smul_apply, smul_eq_mul]
    ring
  · rw [aux_sym_6589]
    obtain ⟨b, hb⟩ := alg_hom_mem_lem_68 (hW o) f i ((B o).aux_mem_lem_915 hM h2 e e')
    rw [← hb]
    exact mul_mem (Subalgebra.natCast_mem _ _) b.2
  · have key := alg_hom_complex_of_mvpoly_lem_8 hR (T.aux_sym_7857 a) e e'
    rw [aux_sym_6589]
    simp only [ideal_alg_hom_of_mvpoly_lem_3, hd, alg_hom_eq_lem_101, aux_eq_lem_15886]
    calc (2 : auxDef_9557 g) ^ g * algHomComplexDef_19 g (aux_sym_3115 M (T.aux_sym_7857 a)) ^ 2 *
          ((T.c : auxDef_9557 g) * detSumDef_4 f i (auxDef_9442 g • auxDef_9028 M e.1 e'.1))
        = (T.c : auxDef_9557 g) * detSumDef_4 f i
            (((2 : auxDef_9557 g) ^ g * algHomComplexDef_19 g (aux_sym_3115 M (T.aux_sym_7857 a)) ^ 2) •
              (auxDef_9442 g • auxDef_9028 M e.1 e'.1)) := by
          simp only [aux_eq_lem_10775]
          ring
      _ = ∑ c', aeval (fun o : Option (aux_sym_10374 g M) => o.elim (algebraMap ℂ (auxDef_9557 g) (auxDef_11426 M))
            fun b => algHomComplexDef_19 g (aux_sym_3115 M b)) (R (T.aux_sym_7857 a) e e' c') *
              ((T.c : auxDef_9557 g) * detSumDef_4 f i (auxDef_1063 M c')) := by
          rw [key, sum_eq_lem_837, Finset.mul_sum]
          refine Finset.sum_congr rfl fun c' _ => ?_
          rw [aux_eq_lem_10775]
          ring
      _ = _ := (Equiv.sum_comp T.aux_sym_7857 fun c' => aeval (fun o : Option (aux_sym_10374 g M) =>
            o.elim (algebraMap ℂ (auxDef_9557 g) (auxDef_11426 M)) fun b => algHomComplexDef_19 g (aux_sym_3115 M b))
              (R (T.aux_sym_7857 a) e e' c') * ((T.c : auxDef_9557 g) * detSumDef_4 f i (auxDef_1063 M c'))).symm

end aux_sym_5167.aux_sym_6953.AuxNs6656.AuxNs1337
