import Proofs.Matrix.MatrixDetTraceDefs8
import Proofs.IntermediateField.IntermediateFieldMatrixRingHomEq2
import Proofs.IntermediateField.IntermediateFieldMatrixTraceIff2
import Proofs.MvPolynomial.MvpolyRingHomAlgHomEq16
import Proofs.Matrix.MatrixDetComplex13

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.LT.M
open Matrix Complex aux_sym_6671.Lie aux_sym_6671.L aux_sym_6671.Top aux_sym_6671.Top.U
variable {n r : ℕ} {L : MatrixSumStruct n} {J : aux_sym_3583 n ℝ} {E : aux_sym_6424} {A : Matrix (Fin r) (Fin r) ℤ} {ι : Type} [Fintype ι] [DecidableEq ι]

theorem aux_nonempty_lem_69 (F : aux_sym_6424) [FiniteDimensional ℚ F] : Nonempty (AuxStruct41 F) := aux_sym_6199 fun φ =>
  (aux_sym_9078.F.aux_lem_3728 F.toSubfield (Module.finBasis ℚ F).equivFun.injective.countable).1 φ.toRingHom
omit [Fintype ι] [DecidableEq ι] in
theorem sum_eq_lem_186 (ρ : aux_sym_3583 n ℂ →ₗ[ℂ] Matrix ι ι ℂ) (x : aux_sym_3583 n ℂ) : ρ x = ∑ k, x k • ρ (Pi.single k 1) := by
  conv_lhs => rw [pi_eq_sum_univ' x]
  simp only [map_sum, map_smul]
omit [Fintype ι] [DecidableEq ι] in
theorem aux_lem_14912 (ρ : aux_sym_3583 n ℂ →ₗ[ℂ] Matrix ι ι ℂ) (σ : ℂ ≃+* ℂ) (x : aux_sym_3583 n ℂ) :
    (ρ x).map σ = ∑ k, σ (x k) • (ρ (Pi.single k 1)).map σ := by
  rw [sum_eq_lem_186 ρ x]; ext; simp [Matrix.sum_apply]
theorem aux_eq_lem_8107 {R : Type} [CommRing R] (i j k : Fin n) : (ad L R (Pi.single i 1) *ᵥ Pi.single j 1) k = L.c i k j := by
  simp [ad, Pi.single_apply, Matrix.sum_apply]
theorem aux_sym_96.eq_zero_of_complex_lem_115 (R : aux_sym_96 L J E ι) {c : aux_sym_3583 n ℚ} (z : R.ρ (aux_sym_10744 ℂ c) = 0) : c = 0 := funext fun k =>
  Rat.cast_eq_zero.1 (congrFun (R.inj _ fun σ => (congrArg R.ρ (funext fun _ => map_ratCast σ _)).trans z) k)
theorem aux_sym_96.AuxNs334 (R : aux_sym_96 L J E ι) (cm : aux_sym_3590 E) : ∃ g m, Nonempty (aux_sym_2281.aux_sym_280 L J g m) := by
  have := cm.1
  obtain ⟨F, _, hF⟩ := intermediate_field_complex_iff_lem E
  obtain ⟨K⟩ := aux_nonempty_lem_69 F
  obtain ⟨g, ρ, z, t, a, b, c, d, e⟩ := M.AuxNs334 K hF cm.2.2 (B := fun k => R.ρ (Pi.single k 1)) (y := J) cm.2.1 R.aux_sym_6188
    (fun p => (hF _).2 (R.hm p)) (fun k => by simpa only [Pi.star_single, star_one] using R.aux_sym_3752 (Pi.single k 1)) fun σ => by
      simpa only [aux_lem_14912 R.ρ σ (_ ∘ _), Function.comp_apply, RingEquiv.apply_symm_apply, aux_sym_135] using R.aux_sym_4448 σ
  obtain ⟨τ, p, q⟩ := aux_sym_5903 (e _ rfl).1 (e _ rfl).2
  exact ⟨g, _, ⟨⟨ρ, z, t, τ, Fintype.linearIndependent_iff.2 fun c u => congrFun (R.eq_zero_of_complex_lem_115 ((sum_eq_lem_186 _ _).trans ((a c).1 u))),
    fun i j => (a _).2 i j (by rw [← R.lie, sum_eq_lem_186]; simp only [aux_eq_lem_8107, Rat.cast_intCast]), b, c, d, p, q⟩⟩⟩
theorem aux_exists_lem_506 (h : 0 ∈ aux_sym_8060 L) : ∃ g m, Nonempty (aux_sym_2281.aux_sym_280 L 0 g m) := by
  obtain ⟨z, T, a, b, c, d⟩ := matrix_complex_eq_zero_lem_2 (Q := -aux_sym_9261 L ℚ) (by
    have := h.2
    rw [aux_eq_zero_lem_1359, zero_pow two_ne_zero, smul_zero, add_zero, mul_one] at this
    convert this using 1
    ext; simp [aux_sym_9261])
  have s : ∀ x : aux_sym_3583 n ℚ, ad L ℚ x = ∑ k, x k • ad L ℚ (Pi.single k 1) := fun x => by
    conv_lhs => rw [pi_eq_sum_univ' x]
    simp only [sum_eq_of_finset_lem_161, aux_sym_8511]
  refine ⟨n, 1, ⟨⟨fun i => fromBlocks (ad L ℚ (Pi.single i 1)) 0 0 (-(ad L ℚ (Pi.single i 1))ᵀ), fun _ => z, fun _ => 1, T,
    Fintype.linearIndependent_iff.2 fun c u => congrFun (aux_eq_zero_lem_300 h ((s c).trans (Matrix.ext fun p q => ?_))),
    fun i j => sum_of_matrix_lem_15 (by rw [← aux_eq_lem_5927, s]; simp only [aux_eq_lem_8107]), fun i => aux_sym_10937 _, fun _ => a, fun _ => ⟨fun i => b _ (by
      rw [mul_neg, neg_mul, ← neg_add, aux_eq_zero_lem_1453, neg_zero]), fun _ => rfl⟩, c, by simpa [aux_sym_9078.auxDef_6068] using d⟩⟩⟩
  simpa [Matrix.sum_apply] using congrFun₂ u (.inl p) (.inl q)

theorem aux_lem_28087 (h : aux_sym_7490 A) {l μ : Fin r → ℤ} (z : μ ≠ 0) (a : AuxNs21 A l μ) : auxDef_4564 Aᵀ l := by
  have k := h.con {i | ∃ μ, AuxNs21 A l μ ∧ μ i ≠ 0} ((Function.ne_iff.1 z).imp fun i b => ⟨μ, a, b⟩) fun i ⟨μ, a, b⟩ j c => by
    refine (_root_.em (μ j = 0)).elim (fun y => ⟨μ - Pi.single i (μ i) ᵥ* Aᵀ, fun m m' o o' => ?_, ?_⟩) fun y => ⟨μ, a, y⟩
    · rw [aux_eq_lem_14259]
      convert a _ _ (o.s m i) (o'.s m' i) using 2
      rw [mulVec_transpose, sub_vecMul]
      simp only [Pi.sub_apply, Pi.single_sub]; abel
    · obtain ⟨d, d1, d2⟩ := h.pos
      have := congrFun₂ d2.1 i j
      rw [conjTranspose_apply, star_trivial, mul_diagonal, mul_diagonal] at this
      simpa [y, b] using left_ne_zero_of_mul (this ▸ mul_ne_zero c (d1 j).ne')
  have q : ∀ j m', aux_decl_482 Aᵀ (Aᵀ j) m' → ∀ m, aux_decl_482 A l m → |(Pi.single j 1 - m') ⬝ᵥ (l - m ᵥ* A)| ≤ 1 := fun j m' o => by
    induction o with
    | z =>
      intro m o
      obtain ⟨μ, a, b⟩ := k.ge (Set.mem_univ j)
      have u := a _ _ o (o.s m j)
      have v := a _ _ (o.s m j) o
      rw [sub_add_cancel_left, neg_dotProduct, single_dotProduct] at u
      rw [add_sub_cancel_left, single_dotProduct] at v
      rw [sub_zero, single_dotProduct, one_mul]
      exact (le_mul_of_one_le_right (abs_nonneg _) (Int.one_le_abs b)).trans ((abs_mul _ _).ge.trans (abs_le'.2 ⟨v, u⟩))
    | s m' i _ ih =>
      intro m o
      have := ih _ (o.s m i)
      rw [add_vecMul, ← sub_sub, aux_eq_lem_14259, sub_sub, mulVec_sub, mulVec_single_one, ← vecMul_transpose] at this
      exact this
  rintro _ ⟨j, m, o, rfl⟩
  simpa only [zero_vecMul, sub_zero] using q j m o 0 .z

attribute [local instance 100] LieRing.ofAssociativeRing in
theorem aux_lem_29013 (P : AuxNs2409 L J E A ⊤) (aux_sym_5952 : J ∈ aux_sym_8060 L) (cm : aux_sym_3590 E) (z : J ≠ 0) {g m} (C : aux_sym_2281.aux_sym_280 L J g m) :
    Ab A (Set.range P.μ) := by
  let φ : aux_sym_9078.AuxNs196 g ℚ →+* aux_sym_9078.AuxNs196 g ℂ := (Rat.castHom ℂ).mapMatrix
  obtain ⟨ρ, hρ⟩ : ∃ ρ : aux_sym_3583 n ℂ →ₗ[ℂ] aux_sym_9078.AuxNs196 g ℂ, ∀ x, ρ x = ∑ k, x k • φ (C.ρ k) :=
    ⟨Fintype.linearCombination ℂ fun k => φ (C.ρ k), fun _ => rfl⟩
  have lie : ∀ x y, ⁅ρ x, ρ y⁆ = ρ (ad L ℂ x *ᵥ y) := fun x y => by
    rw [hρ, hρ, hρ]
    refine (aux_sym_4242 _ (fun i j => ?_) x y).symm
    rw [← map_mul, ← map_mul, ← map_sub, C.lie]
    ext; simp [φ, Matrix.sum_apply]
  have := cm.1
  obtain ⟨K⟩ := aux_nonempty_lem_69 E
  have inj : ∀ x, ρ x = 0 → x = 0 := fun x q => K.inj (B := fun k (p : _ × _) => (C.ρ k p.1 p.2 : ℂ))
    (fun _ _ => SubfieldClass.ratCast_mem E _) (fun c u => funext (Fintype.linearIndependent_iff.1 C.ind c
      (Matrix.ext fun a b => by rw [Matrix.sum_apply]; exact_mod_cast u (a, b)))) fun t p => by
    simpa [hρ, φ, Matrix.sum_apply] using congrFun₂ q p.1 p.2
  have aux_sym_1168 : ∀ σ : ℂ ≃+* ℂ, AuxNs297 A (fun i => ρ (σ ∘ P.e i)) fun i => ρ (σ ∘ P.f i) := fun σ =>
    have r := (aux_sym_4373.aux_sym_1168 P cm σ).2
    ⟨fun i j => by rw [lie, lie, ← map_zsmul]; exact congrArg ρ (r.he i j), fun i j => by
      rw [lie, lie, ← map_zsmul]; exact congrArg ρ (r.hf i j), fun i j d => by
      rw [lie, ← ρ.map_zero]; exact congrArg ρ (r.aux_sym_2110 i j d)⟩
  have ne := fun σ i q => U.aux_sym_4373.aux_sym_82 P σ i (inj _ q)
  obtain ⟨l, aux_sym_7933, v, v0, q⟩ := (aux_sym_1168 (RingEquiv.refl ℂ)).wt (V := Fin g ⊕ Fin g → ℂ) P.aux_sym_1814.1.two (ne _) ⟨0, P.aux_sym_1814.2⟩ fun q =>
    ne _ _ (ext_of_mulVec_single fun i => (LinearMap.congr_fun q _).trans (zero_mulVec _).symm)
  obtain ⟨x, sq, aux_sym_822⟩ : ∃ x : aux_sym_9078.AuxNs196 g ℂ, x * x = -1 ∧ x = (2 : ℂ) • ρ (aux_sym_135 J) + ∑ k, (C.t k : ℂ) • φ (C.z k) := by
    obtain ⟨a, -, -, -, b⟩ := (aux_sym_9078.aux_lem_18853 g).1 _ C.mem
    refine ⟨ofRealHom.mapMatrix (aux_sym_9078.aux_sym_822 C.τ₀), by rw [← map_mul, a, map_neg, map_one], ?_⟩
    rw [← (b _).1 C.aux_sym_822]
    ext; simp [hρ, φ, aux_sym_135, Matrix.sum_apply]
  have aux_sym_3354 : ∀ (y : aux_sym_3583 n ℂ) (c : ℂ), ad L ℂ (aux_sym_135 J) *ᵥ y = c • y → ⁅x, ρ y⁆ = (2 * c) • ρ y := fun y c u => by
    rw [aux_sym_822, add_lie, smul_lie, lie, u, map_smul, smul_smul, hρ y]
    simp only [sum_lie, lie_sum, smul_lie, lie_smul, Ring.lie_def (φ _), ← map_mul, (C.aux_sym_5619 _).1, sub_self, smul_zero,
      Finset.sum_const_zero, add_zero]
  have aux_sym_8248 : ∀ σ, AuxNs21 A l (P.μ σ) := fun σ => by
    have a := fun i => And.intro ((aux_sym_3354 _ _ (P.aux_sym_4448 σ i)).trans (congrArg (· • _) (by ring : _ = P.μ σ i * (2 * I))))
      ((aux_sym_3354 _ _ (aux_sym_4373.aux_sym_106 P cm σ i)).trans (congrArg (· • _) (by ring : _ = -(P.μ σ i * (2 * I)))))
    obtain ⟨c, w⟩ := AuxNs4342.z (A := A) (l := l) (v := σ ∘ v) a (fun u => v0 (funext fun i => σ.map_eq_zero_iff.1 (congrFun u i)))
      fun j => by
        have u := q j
        rw [lie] at u ⊢
        rw [← complex_eq_lem_65]
        refine funext fun i => show (_ *ᵥ _) i = _ from ?_
        have := congrArg σ (congrFun (show ρ (ad L ℂ (P.e j) *ᵥ P.f j) *ᵥ v = _ from u) i)
        generalize ad L ℂ (P.e j) *ᵥ P.f j = y at this ⊢
        simpa [hρ, φ, mulVec, dotProduct, Matrix.sum_apply] using this
    have k : ∀ m, aux_decl_482 A l m → AuxNs4342 (Fin g ⊕ Fin g → ℂ) x c A _ _ (P.μ σ) l m := fun m o => by
      induction o with
      | z => exact w
      | s m i _ ih => exact ih.s (aux_sym_1168 σ) P.aux_sym_1814.1.two (ne σ) a i
    exact fun m m' o o' => (k m o).aux_sym_105 (fun w => (mulVec_mulVec _ _ _).trans (by rw [sq, neg_mulVec, one_mulVec])) (k m' o')
  obtain ⟨σ, u⟩ := aux_ne_zero_lem_798 P aux_sym_5952 z
  exact ⟨l, ⟨aux_sym_7933, aux_lem_28087 P.aux_sym_1814.1 u (aux_sym_8248 σ)⟩, Set.forall_mem_range.2 aux_sym_8248⟩

theorem aux_lem_946 : auxDef_10081 := fun _ _ _ aux_sym_5952 _ _ _ P cm => ⟨fun h => h.elim (fun e => by subst e; exact aux_exists_lem_506 aux_sym_5952) fun a =>
  let ⟨_, _, ⟨R⟩⟩ := rep P aux_sym_5952 cm a; R.AuxNs334 cm, fun ⟨_, _, ⟨C⟩⟩ => or_iff_not_imp_left.2 fun z => aux_lem_29013 P aux_sym_5952 cm z C⟩
end aux_sym_6671.LT.M
