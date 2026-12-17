import Proofs.Matrix.MatrixDetTrace35

set_option autoImplicit false
noncomputable section
namespace aux_sym_2281.B
open Matrix Complex AuxNs383 Finset
open aux_sym_9078 (aux_sym_3628 AuxNs196 aux_sym_5458 Lie aux_sym_6975 aux_sym_47 den auxDef_6068 aux_sym_108 aux_sym_5808 aux_sym_822 toR aux_sym_345 aux_sym_7570 aux_sym_5355 aux_sym_4713 aux_sym_19 aux_sym_2941 AuxNs382 AuxNs459 aux_sym_6390 aux_sym_1764 aux_sym_9137 aux_sym_5787 aux_sym_179)
open aux_sym_6671 (MatrixSumStruct ad aux_sym_9261 aux_sym_8060 aux_sym_94 aux_sym_3558 aux_sym_2504 AuxNs564 auxDef_4889 AuxNs326)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g n m : ℕ} {L : MatrixSumStruct n} {J₀ : Fin n → ℝ}

section
variable {R : Type} [CommRing R]

theorem aux_lem_10768 {κ : Type} [Fintype κ] [DecidableEq κ] {A B : Matrix κ κ R} (h : ∀ u v, u ⬝ᵥ A *ᵥ v = u ⬝ᵥ B *ᵥ v) : A = B := by
  ext i j
  simpa using h (Pi.single i 1) (Pi.single j 1)

theorem aux_sym_1028 {κ : Type} [Fintype κ] [DecidableEq κ] (M : Fin n → Matrix κ κ R)
    (h : ∀ i j, M i * M j - M j * M i = ∑ k, (L.c i k j : R) • M k) (x y : Fin n → R) :
    ∑ k, (ad L R x *ᵥ y) k • M k = (∑ i, x i • M i) * (∑ j, y j • M j) - (∑ j, y j • M j) * ∑ i, x i • M i := by
  have e : (∑ i, x i • M i) * (∑ j, y j • M j) - (∑ j, y j • M j) * ∑ i, x i • M i =
      ∑ i, ∑ j, (x i * y j) • (M i * M j - M j * M i) := by
    simp only [sum_mul_sum, smul_sub, sum_sub_distrib, smul_mul_smul_comm]
    congr 1
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [mul_comm (y j)]
  rw [e]
  simp only [h, smul_sum, smul_smul, mulVec, dotProduct, ad, Matrix.sum_apply, Matrix.smul_apply, map_apply, smul_eq_mul,
    sum_mul, sum_smul]
  refine ((sum_comm.trans (sum_congr rfl fun _ _ => sum_comm)).trans sum_comm).trans ?_
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => by rw [mul_right_comm]

variable (L R) in
def aux_sym_5248 : (Fin n → R) →ₗ[R] Matrix (Fin n) (Fin n) R := Fintype.linearCombination R fun i => (L.c i).map (Int.cast : ℤ → R)
theorem aux_eq_lem_15803 (x : Fin n → R) : ad L R x = aux_sym_5248 L R x := rfl

theorem aux_eq_lem_5927 (x y : Fin n → R) : ad L R (ad L R x *ᵥ y) = ad L R x * ad L R y - ad L R y * ad L R x :=
  aux_sym_1028 _ (fun i j => by
    have := congrArg (Int.castRingHom R).mapMatrix (L.jac i j)
    rw [map_sub, map_mul, map_mul, map_sum] at this
    exact this.trans (sum_congr rfl fun k _ => (map_zsmul _ _ _).trans (Int.cast_smul_eq_zsmul R _ _).symm)) x y

theorem aux_eq_lem_10312 (x y : Fin n → R) : ad L R x *ᵥ y = -(ad L R y *ᵥ x) := funext fun k => by
  simp only [mulVec, dotProduct, ad, Matrix.sum_apply, Matrix.smul_apply, map_apply, smul_eq_mul, sum_mul, Pi.neg_apply,
    ← sum_neg_distrib]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [L.alt i j k]; push_cast; ring

theorem trace_eq_lem_82 (x y : Fin n → R) : x ⬝ᵥ aux_sym_9261 L R *ᵥ y = (ad L R x * ad L R y).trace := by
  have e : ∀ i j, aux_sym_9261 L R i j = ((L.c i).map (Int.cast : ℤ → R) * (L.c j).map (Int.cast : ℤ → R)).trace := fun i j => by
    simp [aux_sym_9261, trace, mul_apply]
  rw [ad, ad, sum_mul_sum]
  simp only [smul_mul_smul_comm, trace_sum, trace_smul]
  simp only [mulVec, dotProduct, mul_sum, e, smul_eq_mul]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

theorem aux_eq_lem_13520 : (aux_sym_9261 L R)ᵀ = aux_sym_9261 L R := Matrix.ext fun i j => congrArg Int.cast (trace_mul_comm _ _)

theorem aux_eq_zero_lem_1453 (x : Fin n → R) : (ad L R x)ᵀ * aux_sym_9261 L R + aux_sym_9261 L R * ad L R x = 0 := aux_lem_10768 fun u v => by
  rw [add_mulVec, dotProduct_add, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec u, vecMul_transpose, trace_eq_lem_82, trace_eq_lem_82,
    aux_eq_lem_5927, aux_eq_lem_5927, zero_mulVec, dotProduct_zero, sub_mul, mul_sub, trace_sub, trace_sub, mul_assoc, trace_mul_comm (ad L R x),
    mul_assoc, mul_assoc]
  ring

variable (R) in
abbrev aux_sym_7426 (γ : GL (Fin n) ℤ) : Matrix (Fin n) (Fin n) R := γ.1.map (Int.cast : ℤ → R)
theorem aux_eq_lem_4990 (γ δ : GL (Fin n) ℤ) : aux_sym_7426 R (γ * δ) = aux_sym_7426 R γ * aux_sym_7426 R δ := Matrix.map_mul (f := Int.castRingHom R)
theorem aux_eq_lem_9070 : aux_sym_7426 R (1 : GL (Fin n) ℤ) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
theorem aux_eq_lem_10532 (γ : GL (Fin n) ℤ) : aux_sym_7426 R γ * aux_sym_7426 R γ⁻¹ = 1 ∧ aux_sym_7426 R γ⁻¹ * aux_sym_7426 R γ = 1 :=
  ⟨by rw [← aux_eq_lem_4990, mul_inv_cancel, aux_eq_lem_9070], by rw [← aux_eq_lem_4990, inv_mul_cancel, aux_eq_lem_9070]⟩

theorem aux_eq_lem_13218 {γ : GL (Fin n) ℤ} (h : auxDef_4889 L J₀ γ) (x : Fin n → R) :
    aux_sym_7426 R γ * ad L R x = ad L R (aux_sym_7426 R γ *ᵥ x) * aux_sym_7426 R γ := by
  have mp : ∀ y : Fin n → ℤ, (ad L ℤ y).map (Int.cast : ℤ → R) = ad L R fun i => y i := fun y => by
    ext p q
    simp only [ad, Matrix.sum_apply, Matrix.smul_apply, map_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul, Int.cast_id]
  have e : ∀ i, aux_sym_7426 R γ * aux_sym_5248 L R (Pi.single i 1) = aux_sym_5248 L R (aux_sym_7426 R γ *ᵥ Pi.single i 1) * aux_sym_7426 R γ := fun i => by
    have := congrArg (Int.castRingHom R).mapMatrix (h.1 (Pi.single i 1))
    rw [map_mul, map_mul] at this
    refine (congrArg _ ((congrArg _ (funext fun k => ?_)).trans (mp _).symm)).trans
      (this.trans (congrArg (· * aux_sym_7426 R γ) ((mp _).trans (congrArg _ (funext fun k => ?_)))))
    · simp [Pi.single_apply]
    · simp
  rw [aux_eq_lem_15803, aux_eq_lem_15803, pi_eq_sum_univ' x]
  simp only [map_sum, map_smul, mulVec_sum, mulVec_smul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, e]

theorem aux_eq_lem_8366 {γ : GL (Fin n) ℤ} (h : auxDef_4889 L J₀ γ) (x : Fin n → R) :
    ad L R (aux_sym_7426 R γ *ᵥ x) = aux_sym_7426 R γ * ad L R x * aux_sym_7426 R γ⁻¹ := by rw [aux_eq_lem_13218 h, mul_assoc, (aux_eq_lem_10532 γ).1, mul_one]

theorem aux_eq_lem_15457 {γ : GL (Fin n) ℤ} (h : auxDef_4889 L J₀ γ) : (aux_sym_7426 R γ)ᵀ * aux_sym_9261 L R * aux_sym_7426 R γ = aux_sym_9261 L R := aux_lem_10768 fun u v => by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec u, vecMul_transpose, trace_eq_lem_82, trace_eq_lem_82, aux_eq_lem_8366 h u, mul_assoc,
    aux_eq_lem_8366 h v, ← mul_assoc (aux_sym_7426 R γ⁻¹), ← mul_assoc (aux_sym_7426 R γ⁻¹), (aux_eq_lem_10532 γ).2, one_mul, ← mul_assoc, trace_mul_comm,
    ← mul_assoc, ← mul_assoc, (aux_eq_lem_10532 γ).2, one_mul]
end

variable {R : Type} [Field R] [CharZero R]

theorem det_ne_zero_lem_7 (h : J₀ ∈ aux_sym_8060 L) : (aux_sym_9261 L R).det ≠ 0 := by
  have e : ∀ (S : Type) [CommRing S], (aux_sym_9261 L S).det = ((aux_sym_9261 L ℤ).det : ℤ) := fun S _ => (Int.cast_det (aux_sym_9261 L ℤ)).symm
  have := h.2.det_pos.ne'
  rw [det_neg, det_mul, e] at this
  rw [e]
  exact Int.cast_ne_zero.2 (Int.cast_ne_zero.1 (left_ne_zero_of_mul (right_ne_zero_of_mul this)))

theorem aux_eq_zero_lem_300 (h : J₀ ∈ aux_sym_8060 L) {x : Fin n → R} (e : ad L R x = 0) : x = 0 :=
  eq_zero_of_mulVec_eq_zero (det_ne_zero_lem_7 h) (funext fun i => by
    have := trace_eq_lem_82 (L := L) (Pi.single i 1) x
    rwa [e, mul_zero, trace_zero, single_dotProduct, one_mul] at this)

variable (c : aux_sym_280 L J₀ g m)

variable (R) in
def aux_sym_3178 : (Fin n → R) →ₗ[R] AuxNs196 g R := Fintype.linearCombination R fun i => (c.ρ i).map (Rat.cast : ℚ → R)
variable (R) in
def aux_sym_10856 : (Fin m → R) →ₗ[R] AuxNs196 g R := Fintype.linearCombination R fun i => (c.z i).map (Rat.cast : ℚ → R)
omit [CharZero R] in
theorem aux_eq_lem_11820 (x : Fin n → R) : aux_sym_3178 R c x = ∑ i, x i • (c.ρ i).map (Rat.cast : ℚ → R) := rfl
omit [CharZero R] in
theorem sum_eq_lem_212 (x : Fin m → R) : aux_sym_10856 R c x = ∑ i, x i • (c.z i).map (Rat.cast : ℚ → R) := rfl
theorem aux_eq_lem_5116 (x : Fin n → ℝ) : c.aux_sym_180 x = (2 : ℝ) • aux_sym_3178 ℝ c x + aux_sym_10856 ℝ c c.t := rfl

theorem aux_injective_lem_357 : Function.Injective (aux_sym_3178 R c) := by
  have a : LinearIndependent ℚ fun i (p : aux_sym_6975 g × aux_sym_6975 g) => c.ρ i p.1 p.2 := Fintype.linearIndependent_iff.2 fun x h =>
    Fintype.linearIndependent_iff.1 c.ind x (Matrix.ext fun p q => by simpa [Matrix.sum_apply] using congrFun h (p, q))
  refine (injective_iff_map_eq_zero _).2 fun x h => funext (Fintype.linearIndependent_iff.1
    ((linearIndependent_algebraMap_comp_iff (S := R)).2 a) x (funext fun p => ?_))
  simpa [aux_sym_3178, Fintype.linearCombination_apply, Matrix.sum_apply] using congrFun (congrFun h p.1) p.2

theorem aux_eq_lem_9621 (x y : Fin n → R) : aux_sym_3178 R c (ad L R x *ᵥ y) = aux_sym_3178 R c x * aux_sym_3178 R c y - aux_sym_3178 R c y * aux_sym_3178 R c x :=
  aux_sym_1028 _ (fun i j => by
    have := congrArg (Rat.castHom R).mapMatrix (c.lie i j)
    rw [map_sub, map_mul, map_mul, map_sum] at this
    exact this.trans (sum_congr rfl fun k _ => Matrix.ext fun p q => by simp)) x y

theorem aux_lem_13279 (w : Fin m → R) (x : Fin n → R) : Commute (aux_sym_10856 R c w) (aux_sym_3178 R c x) := by
  rw [sum_eq_lem_212, aux_eq_lem_11820]
  exact Commute.sum_left _ _ _ fun k _ => (Commute.sum_right _ _ _ fun i _ =>
    (Commute.map ((c.aux_sym_5619 k).1 i) (Rat.castHom R).mapMatrix).smul_right _).smul_left _
theorem aux_lem_23420 (w w' : Fin m → R) : Commute (aux_sym_10856 R c w) (aux_sym_10856 R c w') := by
  rw [sum_eq_lem_212, sum_eq_lem_212]
  exact Commute.sum_left _ _ _ fun k _ => (Commute.sum_right _ _ _ fun i _ =>
    (Commute.map ((c.aux_sym_5619 k).2 i) (Rat.castHom R).mapMatrix).smul_right _).smul_left _

theorem aux_eq_lem_2687 (x y : Fin n → R) (w w' : Fin m → R) : (aux_sym_3178 R c x + aux_sym_10856 R c w) * (aux_sym_3178 R c y + aux_sym_10856 R c w') -
    (aux_sym_3178 R c y + aux_sym_10856 R c w') * (aux_sym_3178 R c x + aux_sym_10856 R c w) = aux_sym_3178 R c (ad L R x *ᵥ y) := by
  simp only [aux_eq_lem_9621, add_mul, mul_add, (aux_lem_13279 c w y).eq, (aux_lem_13279 c w' x).eq, (aux_lem_23420 c w w').eq]
  abel

theorem aux_eq_lem_14169 (h : J₀ ∈ aux_sym_8060 L) {x y : Fin n → R} {A B : AuxNs196 g R} (a : ∀ u, Commute A (aux_sym_3178 R c u))
    (b : ∀ u, Commute B (aux_sym_3178 R c u)) (e : aux_sym_3178 R c x + A = aux_sym_3178 R c y + B) : x = y := by
  refine sub_eq_zero.1 (aux_eq_zero_lem_300 h (aux_lem_10768 fun u v => congrArg _ (aux_injective_lem_357 c ?_)))
  rw [aux_eq_lem_9621, zero_mulVec, map_zero, map_sub, show aux_sym_3178 R c x - aux_sym_3178 R c y = B - A from sub_eq_sub_iff_add_eq_add.2
    (e.trans (add_comm _ _)), ((b v).sub_left (a v)).eq, sub_self]

theorem aux_eq_lem_799 (x : Fin n → ℚ) : toR (aux_sym_3178 ℚ c x) = aux_sym_3178 ℝ c fun i => x i := by
  ext p q; simp [toR, aux_sym_3178, Fintype.linearCombination_apply, Matrix.sum_apply]
theorem aux_eq_lem_15426 (x : Fin m → ℚ) : toR (aux_sym_10856 ℚ c x) = aux_sym_10856 ℝ c fun i => x i := by
  ext p q; simp [toR, aux_sym_10856, Fintype.linearCombination_apply, Matrix.sum_apply]
theorem aux_eq_lem_1742 (A B : AuxNs196 g ℚ) : toR (A + B) = toR A + toR B := Matrix.map_add _ Rat.cast_add _ _

theorem aux_iff_lem_1141 (A : AuxNs196 g ℚ) : A ∈ c.aux_sym_260 ↔ ∃ x w, A = aux_sym_3178 ℚ c x + aux_sym_10856 ℚ c w := by
  refine ⟨fun h => ?_, ?_⟩
  · let H : Lie g := { (aux_sym_3178 ℚ c).range ⊔ (aux_sym_10856 ℚ c).range with
      lie_mem' := fun {A B} a b => by
        obtain ⟨_, ⟨x, rfl⟩, _, ⟨w, rfl⟩, rfl⟩ := Submodule.mem_sup.1 a
        obtain ⟨_, ⟨y, rfl⟩, _, ⟨w', rfl⟩, rfl⟩ := Submodule.mem_sup.1 b
        exact Submodule.mem_sup_left ⟨_, (aux_eq_lem_2687 c x y w w').symm⟩ }
    have : c.aux_sym_260 ≤ H := LieSubalgebra.lieSpan_le.2 (by
      rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
      · exact Submodule.mem_sup_left ⟨Pi.single i 1, (Fintype.linearCombination_apply_single _ _ _ _).trans (one_smul _ _)⟩
      · exact Submodule.mem_sup_right ⟨Pi.single i 1, (Fintype.linearCombination_apply_single _ _ _ _).trans (one_smul _ _)⟩)
    obtain ⟨_, ⟨x, rfl⟩, _, ⟨w, rfl⟩, rfl⟩ := Submodule.mem_sup.1 (this h)
    exact ⟨x, w, rfl⟩
  · rintro ⟨x, w, rfl⟩
    rw [aux_eq_lem_11820, sum_eq_lem_212]
    exact add_mem (sum_mem fun i _ => c.aux_sym_260.smul_mem _ (LieSubalgebra.subset_lieSpan (Or.inl ⟨i, rfl⟩)))
      (sum_mem fun i _ => c.aux_sym_260.smul_mem _ (LieSubalgebra.subset_lieSpan (Or.inr ⟨i, rfl⟩)))

theorem aux_lem_33201 (Y : AuxNs196 g ℝ) : Y ∈ aux_sym_4713 c.aux_sym_260 ↔ ∃ x w, Y = aux_sym_3178 ℝ c x + aux_sym_10856 ℝ c w := by
  refine ⟨fun h => ?_, ?_⟩
  · have : aux_sym_4713 c.aux_sym_260 ≤ (aux_sym_3178 ℝ c).range ⊔ (aux_sym_10856 ℝ c).range := Submodule.span_le.2 (by
      rintro _ ⟨A, a, rfl⟩
      obtain ⟨x, w, rfl⟩ := (aux_iff_lem_1141 c A).1 a
      exact Submodule.mem_sup.2 ⟨_, ⟨_, (aux_eq_lem_799 c x).symm⟩, _, ⟨_, (aux_eq_lem_15426 c w).symm⟩, (aux_eq_lem_1742 _ _).symm⟩)
    obtain ⟨_, ⟨x, rfl⟩, _, ⟨w, rfl⟩, rfl⟩ := Submodule.mem_sup.1 (this h)
    exact ⟨x, w, rfl⟩
  · rintro ⟨x, w, rfl⟩
    rw [aux_eq_lem_11820, sum_eq_lem_212]
    exact add_mem (sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span
      ⟨_, LieSubalgebra.subset_lieSpan (Or.inl ⟨i, rfl⟩), rfl⟩)) (sum_mem fun i _ => Submodule.smul_mem _ _
        (Submodule.subset_span ⟨_, LieSubalgebra.subset_lieSpan (Or.inr ⟨i, rfl⟩), rfl⟩))

theorem aux_mem_lem_1796 (x : Fin n → ℝ) : c.aux_sym_180 x ∈ aux_sym_4713 c.aux_sym_260 := (aux_lem_33201 c _).2 ⟨(2 : ℝ) • x, c.t, by rw [map_smul]; rfl⟩
theorem aux_injective_lem_323 : Function.Injective c.aux_sym_180 := fun x y h =>
  aux_injective_lem_357 c (smul_right_injective _ two_ne_zero (add_right_cancel h))
theorem aux_lem_15014 (x y : Fin n → ℝ) (w : Fin m → ℝ) : c.aux_sym_180 x * (aux_sym_3178 ℝ c y + aux_sym_10856 ℝ c w) - (aux_sym_3178 ℝ c y + aux_sym_10856 ℝ c w) * c.aux_sym_180 x =
    (2 : ℝ) • aux_sym_3178 ℝ c (ad L ℝ x *ᵥ y) := by
  rw [aux_eq_lem_5116, ← map_smul, aux_eq_lem_2687, aux_eq_lem_15803, map_smul, smul_mulVec, map_smul, aux_eq_lem_15803]
theorem aux_eq_lem_9753 (x y : Fin n → ℝ) : c.aux_sym_180 x * aux_sym_3178 ℝ c y - aux_sym_3178 ℝ c y * c.aux_sym_180 x = (2 : ℝ) • aux_sym_3178 ℝ c (ad L ℝ x *ᵥ y) := by
  simpa using aux_lem_15014 c x y 0

theorem aux_lem_26047 (aux_sym_3490 : aux_sym_1764) : aux_sym_9078.auxDef_7669 c.aux_sym_260 := fun A h => by
  obtain ⟨𝔰, h1, -⟩ := (aux_sym_3490 g).2.1
  exact (h1 A).1 ((LieSubalgebra.lieSpan_le (K := 𝔰)).2 (by
    rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
    exacts [(h1 _).2 (c.fld_2670 i), (h1 _).2 (c.aux_sym_7711 i)]) h)

theorem aux_lem_16505 (l1 : AuxNs382) : c.aux_sym_9773 c.τ₀ J₀ :=
  ⟨⟨c.mem, _, aux_mem_lem_1796 c J₀, c.aux_sym_822⟩, ((((l1 g).1 _ c.mem).2.2.2.2 _).1 c.aux_sym_822).symm⟩
theorem aux_lem_25057 (l1 : AuxNs382) {τ : aux_sym_3628 g} {x : Fin n → ℝ} (h : τ ∈ aux_sym_5808 g) (e : aux_sym_822 τ = c.aux_sym_180 x) : c.aux_sym_9773 τ x :=
  ⟨⟨h, _, aux_mem_lem_1796 c x, (((l1 g).1 _ h).2.2.2.2 _).2 e.symm⟩, e⟩
variable {c}
theorem aux_decl_282 (aux_sym_3490 : aux_sym_1764) {τ : aux_sym_3628 g} {x : Fin n → ℝ} (h : c.aux_sym_9773 τ x) : aux_sym_7570 c.aux_sym_260 τ := ⟨h.1.1, aux_lem_26047 c aux_sym_3490, h.2 ▸ aux_mem_lem_1796 c x⟩

theorem aux_sym_9331 (l1 : AuxNs382) {τ : aux_sym_3628 g} {x : Fin n → ℝ} (h : c.aux_sym_9773 τ x) :
    aux_sym_4713 c.aux_sym_260 ⊓ aux_sym_19 τ = (ad L ℝ x).mulVecLin.range.map (aux_sym_3178 ℝ c) := by
  have s := ((l1 g).1 τ h.1.1).1
  have aux_sym_5420 : ∀ A, A ∈ aux_sym_19 τ ↔ aux_sym_822 τ * A + A * aux_sym_822 τ = 0 := fun A => Iff.rfl
  rw [h.2] at s aux_sym_5420
  refine Submodule.ext fun A => ⟨fun ⟨a, b⟩ => ?_, ?_⟩
  · obtain ⟨y, w, e⟩ := (aux_lem_33201 c A).1 a
    have e1 := aux_lem_15014 c x y w
    have e2 := aux_eq_lem_9753 c x (ad L ℝ x *ᵥ y)
    have b' := eq_neg_of_add_eq_zero_right ((aux_sym_5420 A).1 b)
    rw [← e, b', sub_neg_eq_add, ← two_smul ℝ] at e1
    rw [← smul_right_injective _ two_ne_zero e1, mul_assoc, b', mul_neg, ← mul_assoc, s, sub_neg_eq_add, ← two_smul ℝ] at e2
    exact ⟨_, ⟨-(ad L ℝ x *ᵥ y), rfl⟩, by
      rw [mulVecLin_apply, mulVec_neg, map_neg, ← smul_right_injective _ two_ne_zero e2, neg_one_mul, neg_neg]⟩
  · rintro ⟨_, ⟨y, rfl⟩, rfl⟩
    refine ⟨(aux_lem_33201 c _).2 ⟨_, 0, ((congrArg _ (map_zero (aux_sym_10856 ℝ c))).trans (add_zero _)).symm⟩,
      ((aux_sym_19 τ).smul_mem_iff (two_ne_zero (α := ℝ))).1 ((aux_sym_5420 _).2 ?_)⟩
    rw [mulVecLin_apply, ← aux_eq_lem_9753, mul_sub, sub_mul, ← mul_assoc, ← mul_assoc, s, mul_assoc (aux_sym_3178 ℝ c y), s,
      neg_one_mul, mul_neg_one]
    abel

theorem aux_decl_33 (l1 : AuxNs382) (aux_sym_3490 : aux_sym_1764) : auxDef_3558 := fun g n m L J₀ c h => ⟨aux_decl_282 aux_sym_3490 (aux_lem_16505 c l1), aux_lem_16505 c l1, by
  rw [aux_sym_5355, aux_sym_9331 l1 (aux_lem_16505 c l1), ← (Submodule.equivMapOfInjective _ (aux_injective_lem_357 c) _).finrank_eq]; rfl, det_ne_zero_lem_7 h, aux_iff_lem_1141 c,
  fun R _ _ => ⟨aux_injective_lem_357 c, (injective_iff_map_eq_zero (aux_sym_5248 L R)).2 fun _ => aux_eq_zero_lem_300 h,
    fun x y => ⟨aux_eq_lem_9621 c x y, aux_eq_lem_5927 x y, trace_eq_lem_82 x y, aux_eq_zero_lem_1453 x⟩⟩⟩

end aux_sym_2281.B
