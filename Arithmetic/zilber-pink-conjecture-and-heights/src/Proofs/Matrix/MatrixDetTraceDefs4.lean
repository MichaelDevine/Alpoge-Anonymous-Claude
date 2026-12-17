import Proofs.Matrix.MatrixSubmoduleLinearMapEq63

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace AuxNs1671.S
open Matrix aux_sym_6671 aux_sym_6671.L Set
open NormedSpace (exp)
variable {n m : ℕ} {D : aux_sym_2482 n} {L' : MatrixSumStruct m} {α : Matrix (Fin m) (Fin n) ℚ} {β : Matrix (Fin n) (Fin m) ℚ}
  {R : Type} [Field R] [CharZero R]

structure AuxStruct17 (D : aux_sym_2482 n) (L' : MatrixSumStruct m) (α : Matrix (Fin m) (Fin n) ℚ) (β : Matrix (Fin n) (Fin m) ℚ) : Prop where
  inv : α * β = 1
  aux_sym_3389 : AuxNs49 D ℚ * β = β
  ker : ∀ x, α *ᵥ x = 0 ↔ AuxNs49 D ℚ * ad D.L ℚ x = 0
  hom : ∀ x, α * ad D.L ℚ x = ad L' ℚ (α *ᵥ x) * α
theorem aux_decl_275 {M : Matrix (Fin m) (Fin n) R} (h : ∀ x, AuxNs49 D R * ad D.L R x = 0 → M *ᵥ x = 0) : M * AuxNs49 D R = M := aux_eq_lem_4159 fun v => by
  rw [← mulVec_mulVec, ← sub_eq_zero, ← mulVec_sub]
  exact h _ (by rw [aux_eq_lem_10219, mulVec_sub, (aux_eq_zero_lem_1977 (aux_lem_419 v)).1, sub_self, aux_eq_zero_lem_1359, zero_mul])
theorem aux_decl_76 (D : aux_sym_2482 n) : ∃ (m : ℕ) (L' : MatrixSumStruct m), ∃ α β, AuxStruct17 D L' α β := by
  obtain ⟨m, L', α, β, a, b, c⟩ := aux_sym_10745 (L := D.L) (LinearMap.ker (LinearMap.mulLeft ℚ (AuxNs49 D ℚ) ∘ₗ aux_sym_5248 D.L ℚ)) fun x y h => by
    change AuxNs49 D ℚ * ad D.L ℚ _ = 0 at *
    rw [aux_eq_lem_5927, mul_sub, ← mul_assoc, ← mul_assoc, h, ← aux_eq_lem_8590, mul_assoc _ _ (ad _ _ y), h]; simp
  exact ⟨m, L', α, AuxNs49 D ℚ * β, by rw [← Matrix.mul_assoc, aux_decl_275 fun x => (b x).2, a], by rw [← Matrix.mul_assoc, aux_eq_lem_10339], b, c⟩
namespace AuxStruct17
variable (A : AuxStruct17 D L' α β) {x y : aux_sym_3583 n R}
include A
theorem aux_eq_lem_11462 (u : aux_sym_3583 m R) : aux_sym_3042 R α *ᵥ aux_sym_3042 R β *ᵥ u = u := by rw [mulVec_mulVec, ← eq_of_matrix_lem_643, A.inv, aux_eq_lem_9661, one_mulVec]
theorem aux_mem_lem_1226 (u : aux_sym_3583 m R) : aux_sym_3042 R β *ᵥ u ∈ G D R 0 := by rw [← A.aux_sym_3389, eq_of_matrix_lem_643, aux_eq_lem_6243, ← mulVec_mulVec]; exact aux_lem_419 _
theorem aux_sym_3937 : aux_sym_3042 R α *ᵥ x = 0 ↔ AuxNs49 D R * ad D.L R x = 0 :=
  ⟨fun h => of_linear_map_lem_17 fun φ => by
    rw [← aux_eq_lem_6243, aux_eq_lem_4021, aux_eq_lem_3564, (A.ker _).1 (by rw [← aux_eq_lem_13155, h]; exact funext fun _ => φ.map_zero), Matrix.map_zero _ φ.map_zero],
  fun h => eq_zero_of_linear_map_lem_18 fun φ => by rw [aux_eq_lem_13155, A.ker, ← aux_eq_lem_3564, ← aux_eq_lem_4021, aux_eq_lem_6243, h, Matrix.map_zero _ φ.map_zero]⟩
theorem aux_decl_569 (x : aux_sym_3583 n R) : aux_sym_3042 R α * ad D.L R x = ad L' R (aux_sym_3042 R α *ᵥ x) * aux_sym_3042 R α :=
  of_linear_map_lem_17 fun φ => by rw [aux_eq_lem_4021, aux_sym_6485, aux_eq_lem_3564, aux_eq_lem_3564, aux_eq_lem_13155, A.hom]
theorem aux_eq_lem_3631 (x y : aux_sym_3583 n R) : aux_sym_3042 R α *ᵥ ad D.L R x *ᵥ y = ad L' R (aux_sym_3042 R α *ᵥ x) *ᵥ aux_sym_3042 R α *ᵥ y := by
  rw [mulVec_mulVec, A.aux_decl_569, ← mulVec_mulVec]
theorem aux_eq_lem_9396 : aux_sym_3042 R α * AuxNs49 D R = aux_sym_3042 R α := aux_decl_275 fun _ => A.aux_sym_3937.2
theorem aux_sym_7481 : aux_sym_3042 R α *ᵥ aux_decl_221 R D.w = 0 := A.aux_sym_3937.2 (aux_eq_lem_4159 fun v => by
  rw [aux_eq_lem_10219, (aux_eq_zero_lem_1977 aux_sym_6643).1, ← mulVec_mulVec, ← W, aux_iff_lem_718.1 (aux_lem_419 v)]; simp)
theorem aux_sym_7989 (hx : x ∈ G D R 0) : aux_sym_3042 R α *ᵥ x = 0 ↔ ∀ y ∈ G D R 0, ad D.L R x *ᵥ y = 0 := by
  rw [A.aux_sym_3937, aux_eq_lem_10219, (aux_eq_zero_lem_1977 hx).1]
  exact ⟨fun h y m => by rw [← (aux_eq_zero_lem_1977 m).1, mulVec_mulVec, h, zero_mulVec], fun h => aux_eq_lem_4159 fun v => by
    rw [← mulVec_mulVec, h _ (aux_lem_419 v), zero_mulVec]⟩
theorem trace_eq_lem_86 (x y : aux_sym_3583 n R) :
    (aux_sym_3042 R α *ᵥ x) ⬝ᵥ aux_sym_9261 L' R *ᵥ aux_sym_3042 R α *ᵥ y = (AuxNs49 D R * ad D.L R x * (AuxNs49 D R * ad D.L R y)).trace := by
  have q : AuxNs49 D R * ad D.L R y * aux_sym_3042 R β * aux_sym_3042 R α = AuxNs49 D R * ad D.L R y := aux_eq_lem_4159 fun v => by
    have := congrArg (· *ᵥ y) (A.aux_sym_3937.1 (show aux_sym_3042 R α *ᵥ (v - aux_sym_3042 R β *ᵥ aux_sym_3042 R α *ᵥ v) = 0 by rw [mulVec_sub, A.aux_eq_lem_11462, sub_self]))
    simp only [← mulVec_mulVec, zero_mulVec] at this ⊢
    rw [aux_eq_lem_10312, mulVec_neg, neg_eq_zero, mulVec_sub, mulVec_sub, sub_eq_zero] at this
    exact this.symm
  rw [trace_eq_lem_82, ← q, ← Matrix.mul_assoc, trace_mul_comm _ (aux_sym_3042 R α)]
  refine congrArg _ (aux_eq_lem_4159 fun u => ?_)
  simp only [← Matrix.mul_assoc, A.aux_eq_lem_9396]
  simp only [← mulVec_mulVec, A.aux_eq_lem_3631]
  rw [mulVec_mulVec _ (aux_sym_3042 R α), A.aux_eq_lem_9396, A.aux_eq_lem_3631, A.aux_eq_lem_11462]
end AuxStruct17

theorem aux_lem_26519 {L : MatrixSumStruct n} {δ : aux_sym_5046 n R} (d : ∀ y z, δ *ᵥ ad L R y *ᵥ z = ad L R (δ *ᵥ y) *ᵥ z + ad L R y *ᵥ δ *ᵥ z) {x u : aux_sym_3583 n R}
    (hx : (δ ^ 3) *ᵥ x = -(δ *ᵥ x)) (hu : (δ ^ 3) *ᵥ u = -(δ *ᵥ u))
    (h : (δ ^ 3) *ᵥ ad L R x *ᵥ δ *ᵥ u = -(δ *ᵥ ad L R x *ᵥ δ *ᵥ u)) :
    (1 + (2 : R) • δ ^ 2) *ᵥ ad L R ((1 + (2 : R) • δ ^ 2) *ᵥ x) *ᵥ u = ad L R x *ᵥ (1 + (2 : R) • δ ^ 2) *ᵥ u := by
  simp only [pow_three, ← mulVec_mulVec] at hx hu
  simp only [pow_three, pow_two, ← mulVec_mulVec, d, mulVec_add, add_mulVec, one_mulVec, smul_mulVec, mulVec_smul, aux_sym_5935, aux_sym_8511,
    hx, hu, mulVec_neg, aux_eq_lem_14178, neg_mulVec] at h ⊢
  linear_combination (norm := module) (4 / 3 : R) • h
theorem aux_sym_1691 {L : MatrixSumStruct n} (y : aux_sym_3583 n R) : (aux_sym_9261 L R * aux_sym_2332 L y)ᵀ = aux_sym_9261 L R * aux_sym_2332 L y := by
  have := aux_eq_lem_351 (L := L) y
  simp only [aux_sym_2332, transpose_mul, transpose_add, transpose_one, two_smul, pow_two, aux_eq_lem_13520]
  linear_combination (norm := noncomm_ring) 2 * ((ad L R y)ᵀ * this - this * ad L R y)
variable {J J' J₀ d : aux_sym_3583 n ℝ}
theorem aux_lem_16944 (h : AuxNs94 D J) {x : aux_sym_3583 n ℝ} (hx : x ∈ G D ℝ 0) (z : AuxNs49 D ℝ * ad D.L ℝ x ≠ 0) :
    (AuxNs49 D ℝ * ad D.L ℝ x * (AuxNs49 D ℝ * ad D.L ℝ (aux_sym_2332 D.L J *ᵥ x))).trace < 0 := by
  obtain ⟨H, e⟩ : ∃ H : aux_sym_5046 n ℝ, ∀ v, H *ᵥ v = AuxNs49 D ℝ *ᵥ v - aux_sym_8248 D ℝ (AuxNs49 D ℝ *ᵥ v) • aux_decl_221 ℝ D.w :=
    ⟨(1 - vecMulVec (aux_decl_221 ℝ D.w) _) * AuxNs49 D ℝ, fun v => by
      rw [← mulVec_mulVec, sub_mulVec, one_mulVec, vecMulVec_mulVec, op_smul_eq_smul, aux_sym_8248, dotProduct_comm]⟩
  have h0 : ∀ v, H *ᵥ v ∈ G D ℝ 0 := fun v => e v ▸ sub_mem (aux_lem_419 v) ((G D ℝ 0).smul_mem _ aux_sym_6643)
  have h1 : ∀ y ∈ G D ℝ 0, AuxNs49 D ℝ * ad D.L ℝ y = ad D.L ℝ y * H ∧ H * (ad D.L ℝ y * H) = ad D.L ℝ y * H := fun y m =>
    ⟨aux_eq_lem_4159 fun v => by rw [aux_eq_lem_10219, (aux_eq_zero_lem_1977 m).1, ← mulVec_mulVec, ← mulVec_mulVec, e, mulVec_sub, mulVec_smul, aux_eq_lem_3853 m]; simp,
      aux_eq_lem_4159 fun v => by rw [← mulVec_mulVec, ← mulVec_mulVec, e, (aux_eq_zero_lem_1977 (aux_lem_12509 m (h0 v))).1, aux_eq_zero_lem_352, zero_smul, sub_zero]⟩
  have mt : aux_sym_2332 D.L J *ᵥ x ∈ G D ℝ 0 := by
    rw [aux_sym_2332, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec]
    exact add_mem hx ((G D ℝ 0).smul_mem _ (aux_lem_12509 (j := 0) h.1 (aux_lem_12509 (j := 0) h.1 hx)))
  have h2 : aux_sym_2332 D.L J * (ad D.L ℝ (aux_sym_2332 D.L J *ᵥ x) * H) = ad D.L ℝ x * aux_sym_2332 D.L J * H := aux_eq_lem_4159 fun v => by
    simp only [← mulVec_mulVec]
    exact aux_lem_26519 (aux_sym_211 J) (h.2.1 _ hx).1 (h.2.1 _ (h0 v)).1 (h.2.1 _ (aux_lem_12509 hx (aux_lem_12509 (j := 0) h.1 (h0 v)))).1
  refine LT.A.aux_sym_8424 (Q := -(Hᵀ * (aux_sym_9261 D.L ℝ * aux_sym_2332 D.L J) * H) + (1 - H)ᵀ * (1 - H)) (PosDef.of_dotProduct_mulVec_pos ?_ fun v v0 => ?_) ?_ z
  · refine (conjTranspose_eq_transpose_of_trivial _).trans ?_
    rw [transpose_add, transpose_neg, transpose_mul, transpose_mul Hᵀ, aux_sym_1691, transpose_mul]; simp [mul_assoc]
  · rw [star_trivial, add_mulVec, neg_mulVec, dotProduct_add, dotProduct_neg, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec _ (1 - H)ᵀ,
      dotProduct_mulVec v, dotProduct_mulVec v, vecMul_transpose, vecMul_transpose]
    by_cases c : H *ᵥ v = 0
    · rw [sub_mulVec, c]
      simpa using (dotProduct_self_star_pos_iff (v := v)).2 v0
    · have := (h.2.1 _ (h0 v)).2 c (e v ▸ aux_sym_1099 (aux_sym_9502 h) _)
      exact add_pos_of_pos_of_nonneg (neg_pos.2 this) (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)
  · have a := congrArg transpose (h1 x hx).2
    have b := (h1 _ mt).2
    have c := aux_eq_lem_351 (L := D.L) x
    rw [(h1 x hx).1, (h1 _ mt).1]
    simp only [transpose_mul, transpose_sub, transpose_one] at a ⊢
    linear_combination (norm := noncomm_ring) -(a * (aux_sym_9261 D.L ℝ * aux_sym_2332 D.L J * H + 1 - H)) - Hᵀ * c * aux_sym_2332 D.L J * H -
      Hᵀ * aux_sym_9261 D.L ℝ * h2 - (Hᵀ * aux_sym_9261 D.L ℝ * aux_sym_2332 D.L J + 1 - Hᵀ) * b
theorem AuxStruct17.aux_sym_8060 (A : AuxStruct17 D L' α β) (h : AuxNs94 D J) : aux_sym_3042 ℝ α *ᵥ J ∈ aux_sym_6671.aux_sym_8060 L' := by
  refine ⟨aux_eq_lem_4159 fun u => ?_, PosDef.of_dotProduct_mulVec_pos (congrArg (-·) (aux_sym_1691 _)) fun u u0 => ?_⟩
  · simpa only [pow_three, ← mulVec_mulVec, neg_mulVec, mulVec_neg, A.aux_eq_lem_3631, A.aux_eq_lem_11462] using congrArg (aux_sym_3042 ℝ α *ᵥ ·) (h.2.1 _ (A.aux_mem_lem_1226 u)).1
  · have := aux_lem_16944 h (A.aux_mem_lem_1226 u) fun z => u0 ((A.aux_eq_lem_11462 u).symm.trans (A.aux_sym_3937.2 z))
    rw [← A.trace_eq_lem_86] at this
    simpa only [star_trivial, neg_mulVec, dotProduct_neg, neg_pos, aux_sym_2332, pow_two, ← mulVec_mulVec, add_mulVec, one_mulVec, smul_mulVec,
      mulVec_add (aux_sym_3042 ℝ α), mulVec_smul (aux_sym_3042 ℝ α), A.aux_eq_lem_3631, A.aux_eq_lem_11462] using this

def aux_sym_7951 (D : aux_sym_2482 n) (J χ : aux_sym_3583 n ℝ) : Prop := ∀ v ∈ G D ℝ 1, v ≠ 0 → 0 < χ ⬝ᵥ ad D.L ℝ v *ᵥ ad D.L ℝ J *ᵥ v
theorem aux_sym_8472 {a a' : aux_sym_5046 n ℝ} (ha : aux_sym_10576 D.L a) (e : a * a' = 1) (w : a *ᵥ aux_decl_221 ℝ D.w = aux_decl_221 ℝ D.w) (f : ∀ s ∈ G D ℝ 2, a *ᵥ s = s)
    (h : AuxNs94 D J) : AuxNs94 D (a *ᵥ J) ∧ ∀ χ, aux_sym_7951 D J χ → aux_sym_7951 D (a *ᵥ J) χ := by
  have g : ∀ {b : aux_sym_5046 n ℝ}, aux_sym_10576 D.L b → b *ᵥ aux_decl_221 ℝ D.w = aux_decl_221 ℝ D.w → ∀ k, ∀ x ∈ G D ℝ k, b *ᵥ x ∈ G D ℝ k := fun hb w k x m => by
    rw [aux_iff_lem_718, ← mulVec_smul, ← aux_iff_lem_718.1 m, W, hb.aux_sym_1028, w]
  have s : ∀ k, ∀ x ∈ G D ℝ k, ∃ y ∈ G D ℝ k, (x ≠ 0 → y ≠ 0) ∧ x = a *ᵥ y := fun k x m => by
    have : x = a *ᵥ a' *ᵥ x := by rw [mulVec_mulVec, e, one_mulVec]
    refine ⟨_, g (ha.aux_decl_130 e) ?_ k x m, fun x0 z => x0 (by rw [this, z, mulVec_zero]), this⟩
    conv_lhs => rw [← w, mulVec_mulVec, mul_eq_one_comm.1 e, one_mulVec]
  have k : ∀ u v, (a *ᵥ u) ⬝ᵥ aux_sym_9261 D.L ℝ *ᵥ a *ᵥ v = u ⬝ᵥ aux_sym_9261 D.L ℝ *ᵥ v := fun u v => by
    rw [← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, ha.aux_sym_9261 e]
  have p : ∀ χ, aux_sym_7951 D J χ → aux_sym_7951 D (a *ᵥ J) χ := fun χ p v m v0 => by
    obtain ⟨y, my, aux_sym_3129, rfl⟩ := s _ v m
    rw [← ha.aux_sym_1028, ← ha.aux_sym_1028, f _ (aux_lem_12509 my (aux_lem_12509 (j := 0) h.1 my))]
    exact p y my (aux_sym_3129 v0)
  obtain ⟨h0, h1, ⟨χ, h2⟩, h3⟩ := h
  refine ⟨⟨g ha w 0 J h0, fun x m => ?_, ⟨χ, fun v m => ⟨?_, p χ (fun v m => (h2 v m).2) v m⟩⟩, fun s m => ?_⟩, p⟩
  · obtain ⟨y, my, aux_sym_3129, rfl⟩ := s _ x m
    refine ⟨?_, fun x0 q => ?_⟩
    · simpa only [pow_three, ← mulVec_mulVec, mulVec_neg, ha.aux_sym_1028] using congrArg (a *ᵥ ·) (h1 y my).1
    · have := (h1 y my).2 (aux_sym_3129 x0) (by rw [← k, w, q])
      rw [← mulVec_mulVec, ← k] at this
      simpa only [pow_two, ← mulVec_mulVec, add_mulVec, one_mulVec, smul_mulVec, mulVec_add a, mulVec_smul a, ha.aux_sym_1028] using this
  · obtain ⟨y, my, -, rfl⟩ := s _ v m
    simpa only [pow_two, ← mulVec_mulVec, smul_mulVec, mulVec_smul a, mulVec_neg, ha.aux_sym_1028] using congrArg (a *ᵥ ·) (h2 y my).1
  · rw [← f s m, ← ha.aux_sym_1028, h3 s m, mulVec_zero]
theorem exp_eq_lem_73 {N : aux_sym_5046 n ℝ} {v : aux_sym_3583 n ℝ} (h : N *ᵥ v = 0) : exp N *ᵥ v = v := funext fun i => by
  have := LT.A.exp_eq_of_matrix_lem_4 (φ := of fun i (_ : Fin 1) => v i) (M := 0) (N := N)
    ((Matrix.mul_zero _).trans (Matrix.ext fun i _ => (congrFun h i).symm))
  rw [NormedSpace.exp_zero, Matrix.mul_one] at this
  exact (congrFun (congrFun this i) 0).symm
abbrev aux_sym_7783 (D : aux_sym_2482 n) (J₀ : aux_sym_3583 n ℝ) := connectedComponentIn {J | AuxNs94 D J} J₀
def aux_sym_6097 (D : aux_sym_2482 n) (α : Matrix (Fin m) (Fin n) ℚ) (J₀ J : aux_sym_3583 n ℝ) : Prop := (∀ χ, aux_sym_7951 D J₀ χ → aux_sym_7951 D J χ) ∧
  ∀ z ∈ G D ℝ 0, aux_sym_3042 ℝ α *ᵥ z = 0 → z ⬝ᵥ aux_sym_9261 D.L ℝ *ᵥ (J - J₀) = 0
theorem aux_sym_7783.aux_lem_276 (h : J ∈ aux_sym_7783 D J₀) : AuxNs94 D J := connectedComponentIn_subset {J | AuxNs94 D J} J₀ h
namespace AuxStruct17
variable (A : AuxStruct17 D L' α β)
include A
theorem aux_lem_221 (h : AuxNs94 D J₀) : MapsTo (aux_sym_3042 ℝ α).mulVec (aux_sym_7783 D J₀) (aux_sym_6671.aux_sym_94 L' (aux_sym_3042 ℝ α *ᵥ J₀)) := fun _ m =>
  (isPreconnected_connectedComponentIn.image (aux_sym_3042 ℝ α).mulVec
    (continuous_const.matrix_mulVec continuous_id).continuousOn).subset_connectedComponentIn (F := aux_sym_6671.aux_sym_8060 L')
    (mem_image_of_mem _ (mem_connectedComponentIn h)) (image_subset_iff.2 fun _ q => A.aux_sym_8060 (aux_sym_7783.aux_lem_276 q)) (mem_image_of_mem _ m)
theorem aux_sym_1139 (h : AuxNs94 D J₀) {y : aux_sym_3583 m ℝ} (hy : y ∈ aux_sym_6671.aux_sym_94 L' (aux_sym_3042 ℝ α *ᵥ J₀)) : ∃ J ∈ aux_sym_7783 D J₀, aux_sym_3042 ℝ α *ᵥ J = y ∧ aux_sym_6097 D α J₀ J := by
  obtain ⟨Z, -, -, rfl⟩ := (aux_lem_25823 m L' _ (A.aux_sym_8060 h)).2.2.2.2.2.1 y hy
  obtain ⟨Y, aux_sym_3415, aux_sym_6754, rfl⟩ : ∃ Y ∈ G D ℝ 0, aux_sym_8248 D ℝ Y = 0 ∧ aux_sym_3042 ℝ α *ᵥ Y = Z := ⟨_, sub_mem (A.aux_mem_lem_1226 Z) ((G D ℝ 0).smul_mem _ aux_sym_6643),
    by rw [aux_eq_lem_5002, aux_sym_1099 (aux_sym_9502 h), mul_zero], by rw [mulVec_sub, mulVec_smul, A.aux_sym_7481, A.aux_eq_lem_11462, smul_zero, sub_zero]⟩
  have p := fun t : ℝ => aux_sym_8472 (a := exp (t • ad D.L ℝ Y)) (aux_sym_8511 (L := D.L) t Y ▸ exp_lem_16 _) (exp_eq_lem_88 _)
    (exp_eq_lem_73 (by rw [smul_mulVec, aux_eq_lem_3853 aux_sym_3415]; simp)) (fun s m => exp_eq_lem_73 (by rw [smul_mulVec, aux_eq_lem_7754 (aux_sym_9502 h) _ m, aux_sym_6754]; simp)) h
  refine ⟨exp (ad D.L ℝ Y) *ᵥ J₀, (isPreconnected_range ((continuous_exp_lem_8 (ad D.L ℝ Y)).matrix_mulVec
    (continuous_const (y := J₀)))).subset_connectedComponentIn ⟨0, by simp⟩ (range_subset_iff.2 fun t => (p t).1) ⟨1, by simp⟩,
    by rw [mulVec_mulVec, LT.A.exp_eq_of_matrix_lem_4 (A.aux_decl_569 Y), mulVec_mulVec], by simpa using (p 1).2, fun z z0 q => ?_⟩
  rw [mulVec_sub, dotProduct_sub, sub_eq_zero]
  conv_lhs => rw [← exp_eq_lem_73 (N := ad D.L ℝ Y) (v := z) (by rw [aux_eq_lem_10312, (A.aux_sym_7989 z0).1 q Y aux_sym_3415, neg_zero])]
  rw [← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, (exp_lem_16 Y).aux_sym_9261 (exp_eq_lem_88 _)]
theorem aux_sym_7755 (h : AuxNs94 D J) (d0 : d ∈ G D ℝ 0) (q : aux_sym_3042 ℝ α *ᵥ d = 0) (a : aux_decl_221 ℝ D.w ⬝ᵥ aux_sym_9261 D.L ℝ *ᵥ d = 0)
    (b : d ⬝ᵥ aux_sym_9261 D.L ℝ *ᵥ d = 0) : d = 0 := by_contra fun z => by
  have := (h.2.1 d d0).2 z ((aux_eq_lem_3627 _ _).trans a)
  rw [← mulVec_mulVec, add_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, aux_eq_lem_10312 J d, (A.aux_sym_7989 d0).1 q J h.1] at this
  simp [b] at this
theorem aux_sym_8728 (h : AuxNs94 D J) (h' : AuxNs94 D J') (q : aux_sym_3042 ℝ α *ᵥ (J - J') = 0) : ad D.L ℝ (J - J') ^ 3 = -ad D.L ℝ (J - J') := by
  have z := (A.aux_sym_7989 (sub_mem (S := Submodule ℝ _) h.1 h'.1)).1 q
  have c := congrArg (ad D.L ℝ) (z J h.1)
  have aux_sym_619 : ∀ s ∈ G D ℝ 2, ad D.L ℝ (J - J') *ᵥ s = 0 := fun s m => by rw [aux_sym_6328, sub_mulVec, h.2.2.2 s m, h'.2.2.2 s m, sub_zero]
  refine aux_eq_lem_4159 fun v => ?_
  rw [← aux_decl_456 (D := D) v]
  simp only [mulVec_add, neg_mulVec, z _ (aux_lem_419 v), aux_sym_619 _ (aux_sym_1112 v)]
  rw [pow_succ, ← mulVec_mulVec, ← mulVec_mulVec (aux_sym_3199 D ℝ *ᵥ v), z _ (aux_lem_419 v), aux_sym_619 _ (aux_sym_1112 v), ← pow_succ]
  rw [aux_eq_lem_5927, aux_eq_zero_lem_1359, aux_sym_6328] at c
  have a1 := congrArg (ad D.L ℝ J *ᵥ ·) (h.2.2.1.choose_spec _ (aux_sym_341 v)).1
  have a2 := (h.2.2.1.choose_spec _ (aux_lem_12509 (j := 0) h'.1 (aux_sym_341 v))).1
  have a3 := congrArg (ad D.L ℝ J *ᵥ ·) (h'.2.2.1.choose_spec _ (aux_sym_341 v)).1
  have aux_sym_6438 := congrArg (ad D.L ℝ J' *ᵥ ·) (h'.2.2.1.choose_spec _ (aux_sym_341 v)).1
  rw [aux_sym_6328]
  generalize ad D.L ℝ J = X, ad D.L ℝ J' = Y at *
  rw [show (X - Y) ^ (2 + 1) = X * X ^ 2 - (X ^ 2 * Y + X ^ 2 * Y + X ^ 2 * Y) + (X * Y ^ 2 + X * Y ^ 2 + X * Y ^ 2) - Y * Y ^ 2 by
    linear_combination (norm := noncomm_ring) 2 * (X * c) + c * X - 2 * (c * Y) - Y * c]
  simp only [sub_mulVec, add_mulVec, ← mulVec_mulVec, smul_mulVec, mulVec_smul, mulVec_neg, mulVec_zero] at *
  linear_combination (norm := module) (4 : ℝ)⁻¹ • (a1 - (3 : ℝ) • a2 + (3 : ℝ) • a3 - aux_sym_6438)
theorem aux_sym_3262 (h : AuxNs94 D J₀) (aux_sym_5952 : J ∈ aux_sym_7783 D J₀) : aux_sym_6097 D α J₀ J := by
  obtain ⟨Q, e⟩ : ∃ Q : aux_sym_5046 n ℝ, ∀ v x, v ⬝ᵥ Q *ᵥ x = (AuxNs49 D ℝ *ᵥ v - aux_sym_3042 ℝ β *ᵥ aux_sym_3042 ℝ α *ᵥ v) ⬝ᵥ aux_sym_9261 D.L ℝ *ᵥ x :=
    ⟨(AuxNs49 D ℝ - aux_sym_3042 ℝ β * aux_sym_3042 ℝ α)ᵀ * aux_sym_9261 D.L ℝ, fun v x => by
      rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, sub_mulVec, mulVec_mulVec]⟩
  obtain ⟨Λ, l⟩ := ((aux_sym_3042 ℝ α).mulVecLin.prod (Q.mulVecLin.prod (1 - AuxNs49 D ℝ).mulVecLin)).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot'.2 fun x q => by
      obtain ⟨aux_sym_1323, aux_sym_1492, aux_sym_4257⟩ : aux_sym_3042 ℝ α *ᵥ x = 0 ∧ Q *ᵥ x = 0 ∧ (1 - AuxNs49 D ℝ) *ᵥ x = 0 := 
        ⟨congrArg Prod.fst q, congrArg (·.2.1) q, congrArg (·.2.2) q⟩
      rw [sub_mulVec, one_mulVec, sub_eq_zero] at aux_sym_4257
      exact A.aux_sym_7755 h (aux_sym_4257 ▸ aux_lem_419 x) aux_sym_1323 (by simpa [aux_sym_1492, A.aux_sym_7481, aux_eq_zero_lem_1977 aux_sym_6643, -mulVec_mulVec] using (e (aux_decl_221 ℝ D.w) x).symm)
        (by simpa [aux_sym_1492, aux_sym_1323, ← aux_sym_4257, -mulVec_mulVec] using (e x x).symm))
  let f := fun J => (1 + ad D.L ℝ (Λ (0, Q *ᵥ (J - J₀), 0)) ^ 2).det
  have k : ∀ J ∈ aux_sym_7783 D J₀, f J ≠ 0 → f J = 1 ∧ aux_sym_6097 D α J₀ J := fun J m z => by
    obtain ⟨J', m', q, p⟩ := A.aux_sym_1139 h (A.aux_lem_221 h m)
    have d0 : J - J' ∈ G D ℝ 0 := sub_mem (S := Submodule ℝ _) (aux_sym_7783.aux_lem_276 m).1 (aux_sym_7783.aux_lem_276 m').1
    have q' : aux_sym_3042 ℝ α *ᵥ (J - J') = 0 := by rw [mulVec_sub, q, sub_self]
    have e1 : Q *ᵥ (J' - J₀) = 0 := dotProduct_self_eq_zero.1 ((e _ _).trans (p.2 _ (sub_mem (aux_lem_419 _) (A.aux_mem_lem_1226 _))
      (by rw [mulVec_sub, A.aux_eq_lem_11462, mulVec_mulVec, A.aux_eq_lem_9396, sub_self])))
    have e2 : Λ (0, Q *ᵥ (J - J₀), 0) = J - J' := (congrArg Λ (Prod.ext q'.symm (Prod.ext
      (show _ = Q *ᵥ (J - J') by rw [← sub_add_sub_cancel J J' J₀, mulVec_add, e1, add_zero])
      (show 0 = (1 - AuxNs49 D ℝ) *ᵥ (J - J') by rw [sub_mulVec, (aux_eq_zero_lem_1977 d0).1, one_mulVec, sub_self])))).trans (LinearMap.congr_fun l _)
    simp only [f, e2] at z ⊢
    have aux_sym_7858 : ad D.L ℝ (J - J') = 0 := ((isUnit_iff_isUnit_det _).2 z.isUnit).mul_left_eq_zero.1 (by
      linear_combination (norm := noncomm_ring) A.aux_sym_8728 (aux_sym_7783.aux_lem_276 m) (aux_sym_7783.aux_lem_276 m') q')
    exact ⟨by simp [aux_sym_7858], sub_eq_zero.1 (A.aux_sym_7755 h d0 q' (by simp [trace_eq_lem_82, aux_sym_7858]) (by simp [trace_eq_lem_82, aux_sym_7858])) ▸ p⟩
  have c : Continuous f := (continuous_const.add (((aux_sym_5248 D.L ℝ ∘ₗ Λ).continuous_of_finiteDimensional.comp (continuous_const.prodMk
    ((continuous_const.matrix_mulVec (continuous_id.sub continuous_const)).prodMk continuous_const))).pow 2)).matrix_det
  refine (k J aux_sym_5952 fun z => ?_).2
  obtain ⟨J', m, q⟩ := isPreconnected_connectedComponentIn.intermediate_value aux_sym_5952 (mem_connectedComponentIn h) c.continuousOn
    (show (2⁻¹ : ℝ) ∈ _ from ⟨by rw [z]; norm_num, by simp [f, Prod.mk_zero_zero, aux_eq_zero_lem_1359]; norm_num⟩)
  have := (k J' m (by rw [q]; norm_num)).1
  norm_num [q] at this
theorem aux_lem_472 (h : AuxNs94 D J₀) : BijOn (aux_sym_3042 ℝ α).mulVec (aux_sym_7783 D J₀) (aux_sym_6671.aux_sym_94 L' (aux_sym_3042 ℝ α *ᵥ J₀)) := by
  refine ⟨A.aux_lem_221 h, fun J m J' m' q => ?_, fun y hy => (A.aux_sym_1139 h hy).imp fun _ a => ⟨a.1, a.2.1⟩⟩
  have d0 : J - J' ∈ G D ℝ 0 := sub_mem (S := Submodule ℝ _) (aux_sym_7783.aux_lem_276 m).1 (aux_sym_7783.aux_lem_276 m').1
  have q' : aux_sym_3042 ℝ α *ᵥ (J - J') = 0 := by rw [mulVec_sub, q, sub_self]
  have k : ∀ z ∈ G D ℝ 0, aux_sym_3042 ℝ α *ᵥ z = 0 → z ⬝ᵥ aux_sym_9261 D.L ℝ *ᵥ (J - J') = 0 := fun z a b => by
    rw [← sub_sub_sub_cancel_right J J' J₀, mulVec_sub, dotProduct_sub, (A.aux_sym_3262 h m).2 z a b, (A.aux_sym_3262 h m').2 z a b, sub_zero]
  exact sub_eq_zero.1 (A.aux_sym_7755 h d0 q' (k _ aux_sym_6643 A.aux_sym_7481) (k _ d0 q'))
theorem aux_decl_128 : α.rank = m :=
  le_antisymm (rank_le_height α) (by simpa [A.inv] using rank_mul_le_left α β)
end AuxStruct17
theorem aux_sym_1508 : auxDef_13631 := fun _ D J₀ h =>
  let ⟨m, L', α, _, A⟩ := aux_decl_76 D
  ⟨⟨m, L', _, A.aux_sym_8060 h⟩, α, A.aux_decl_128, A.hom, fun _ hx => A.aux_sym_7989 (R := ℚ) hx, rfl, A.aux_lem_472 h, fun _ aux_sym_5952 z z0 q =>
    (A.aux_sym_3262 h aux_sym_5952).2 _ (aux_sym_5801 (Rat.castHom ℝ) z0) ((aux_sym_4256 α z).trans (funext fun i => by simp [q]))⟩
end AuxNs1671.S
