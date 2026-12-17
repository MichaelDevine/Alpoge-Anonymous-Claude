import Proofs.Polynomial.PolyMatrixTraceMem2
import Proofs.Padic.PadicMatrixSubmodule
import Proofs.Polynomial.PolyMatrixTrace16
import Proofs.Matrix.MatrixRingHomComplex5

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_3199.aux_sym_9917
open Matrix Complex aux_sym_6671.L aux_sym_6671.aux_sym_4958 W
open aux_sym_9078 (AuxNs196 toR aux_sym_822)
open AuxNs2111 (aux_sym_5908)
open Lie (aux_sym_1028)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable {n g : ℕ} {L : MatrixSumStruct n} {ι κ K K' : Type} [Fintype ι] [DecidableEq ι] [Field K] [Field K']
theorem aux_mem_lem_1247 (f : K →+* K') {s : Set (Matrix ι ι K)} {B : Subalgebra K' (Matrix ι ι K')} (h : ∀ a ∈ s, a.map f ∈ B) {x}
    (m : x ∈ Algebra.adjoin K s) : x.map f ∈ B := by
  change f.mapMatrix x ∈ B
  induction m using Algebra.adjoin_induction with
  | mem x m => exact h x m
  | algebraMap r => exact Set.mem_of_eq_of_mem (Matrix.diagonal_map (map_zero f)) (B.algebraMap_mem (f r))
  | add x y _ _ p q => rw [map_add]; exact add_mem p q
  | mul x y _ _ p q => rw [map_mul]; exact mul_mem p q
omit [Fintype ι] [DecidableEq ι] in
theorem eq_of_ring_hom_lem_241 [CharZero K] [CharZero K'] (f : K →+* K') (ρ : aux_sym_3583 n ℚ →ₗ[ℚ] Matrix ι ι ℚ) (x : aux_sym_3583 n K) :
    (aux_sym_6249 ρ K x).map f = aux_sym_6249 ρ K' (f ∘ x) := by
  ext i j; simp [aux_sym_6249, Fintype.linearCombination_apply, Matrix.sum_apply]
theorem aux_lem_10966 (f : K →+* K') (c : K) (x : κ → K) : f ∘ (c • x) = f c • (f ∘ x) := funext fun _ => map_mul f _ _
def aux_decl_11 (f : K →+* K') (W : Submodule K' (κ → K')) : Submodule K (κ → K) where
  carrier := {x | f ∘ x ∈ W}
  add_mem' {a b} p q := show f ∘ (a + b) ∈ W from (funext fun _ => map_add f _ _ : f ∘ (a + b) = f ∘ a + f ∘ b) ▸ add_mem p q
  zero_mem' := Set.mem_of_eq_of_mem (x := f ∘ (0 : κ → K)) (funext fun _ => map_zero f) W.zero_mem
  smul_mem' c x p := show f ∘ (c • x) ∈ W from aux_lem_10966 f c x ▸ W.smul_mem _ p
theorem mem_of_submodule_ring_hom_lem_2 {f : K →+* K'} {W : Submodule K' (κ → K')} {x z} (e : f ∘ x = z) (m : z ∈ W) : x ∈ aux_decl_11 f W := show f ∘ x ∈ W from e ▸ m
theorem eq_of_ring_hom_complex_lem_105 [CharZero K] (f : K →+* ℂ) (x : aux_sym_3583 n ℚ) : (f ∘ fun i => (x i : K)) = aux_sym_135 (aux_sym_8218 x) :=
  funext fun _ => (map_ratCast f _).trans (ofReal_ratCast _).symm
theorem aux_sym_4536 {U : aux_sym_5898 n} {x} (m : x ∈ U) : aux_sym_135 (aux_sym_8218 x) ∈ aux_sym_13 U := Submodule.subset_span ⟨x, m, rfl⟩
theorem aux_lem_27600 {U V : aux_sym_5898 n} (h : U ≤ V) : aux_sym_13 U ≤ aux_sym_13 V := aux_lem_4604 fun _ m => aux_sym_4536 (h m)
theorem aux_lem_16909 {M : Type} [AddCommGroup M] [Module ℂ M] {U V : aux_sym_5898 n} (B : aux_sym_3583 n ℂ →ₗ[ℂ] aux_sym_3583 n ℂ →ₗ[ℂ] M)
    (h : ∀ x ∈ U, ∀ z ∈ V, B (aux_sym_135 (aux_sym_8218 x)) (aux_sym_135 (aux_sym_8218 z)) = 0) : ∀ x ∈ aux_sym_13 U, ∀ z ∈ aux_sym_13 V, B x z = 0 := fun x a _ b =>
  aux_lem_4604 (W := LinearMap.ker (B x)) (fun z b => aux_lem_4604 (W := LinearMap.ker (B.flip _)) (fun x a => h x a z b) a) b
variable (L) in
def linearMapComplexDef_15 : aux_sym_3583 n ℂ →ₗ[ℂ] aux_sym_3583 n ℂ →ₗ[ℂ] aux_sym_3583 n ℂ := mulVecBilin ℂ ℂ ∘ₗ aux_sym_5248 L ℂ
theorem aux_eq_lem_9837 (x z : aux_sym_3583 n ℚ) : ad L ℂ (aux_sym_135 (aux_sym_8218 x)) *ᵥ aux_sym_135 (aux_sym_8218 z) = aux_sym_135 (aux_sym_8218 (ad L ℚ x *ᵥ z)) := by rw [← aux_eq_lem_7051, complex_eq_lem_619, aux_sym_1028]
theorem aux_lem_24311 {U V : aux_sym_5898 n} (h : ∀ x ∈ U, ∀ z ∈ V, ad L ℚ z *ᵥ x = 0) : ∀ x ∈ aux_sym_13 U, ∀ z ∈ aux_sym_13 V, ad L ℂ x *ᵥ z = 0 :=
  aux_lem_16909 (linearMapComplexDef_15 L) fun x a z b => (aux_eq_lem_9837 x z).trans (by rw [aux_eq_lem_10312, h x a z b, neg_zero, complex_eq_lem_441]; exact funext fun _ => Rat.cast_zero)
theorem aux_lem_22225 {V : aux_sym_10453 n ℂ} (h : aux_sym_10233 L V) : AuxNs2617 L V := ⟨h.1, fun I l s a => eq_bot_iff.2 fun x m => h.2 x (l m) fun y p =>
  a x m _ (aux_eq_lem_10312 (L := L) x y ▸ neg_mem (s y p x m))⟩

variable {D : AuxStruct54} {y : aux_sym_3583 D.n ℝ} {U : aux_sym_5898 D.n} {ρ : aux_sym_3583 D.n ℚ →ₗ[ℚ] AuxNs196 g ℚ} {τ : aux_sym_9078.aux_sym_3628 g} {i : AuxNs196 g ℚ}
theorem complex_eq_lem_388 (h : ∀ x ∈ U, ∀ x' ∈ U, ρ (ad D.L ℚ x *ᵥ x') = ρ x * ρ x' - ρ x' * ρ x) : ∀ x ∈ aux_sym_13 U, ∀ z ∈ aux_sym_13 U,
    aux_sym_6249 ρ ℂ (ad D.L ℂ x *ᵥ z) = aux_sym_6249 ρ ℂ x * aux_sym_6249 ρ ℂ z - aux_sym_6249 ρ ℂ z * aux_sym_6249 ρ ℂ x := fun x a z b => sub_eq_zero.1
  (aux_lem_16909 ((linearMapComplexDef_15 D.L).compr₂ (aux_sym_6249 ρ ℂ) - LinearMap.compl₁₂ (LinearMap.mul ℂ (AuxNs196 g ℂ) - (LinearMap.mul ℂ _).flip) (aux_sym_6249 ρ ℂ) (aux_sym_6249 ρ ℂ)) (fun x a z b =>
    sub_eq_zero.2 (by
      change aux_sym_6249 ρ ℂ (ad D.L ℂ _ *ᵥ _) = aux_sym_6249 ρ ℂ _ * aux_sym_6249 ρ ℂ _ - aux_sym_6249 ρ ℂ _ * aux_sym_6249 ρ ℂ _
      rw [aux_eq_lem_9837]; simp only [complex_eq_lem_441, aux_eq_lem_6151, h x a z b]
      exact (map_sub (Rat.castHom ℂ).mapMatrix _ _).trans (by rw [map_mul, map_mul]; rfl))) x a z b)
theorem complex_eq_of_ring_hom_lem_15 [CharZero K] (f : K →+* ℂ) {Λ : AuxNs196 g K} {w : aux_sym_3583 D.n K} (h : ∀ x ∈ U, Λ * aux_sym_6249 ρ K (fun i => x i) -
    aux_sym_6249 ρ K (fun i => x i) * Λ = aux_sym_6249 ρ K (ad D.L K w *ᵥ fun i => x i)) : ∀ x ∈ aux_sym_13 U,
      Λ.map f * aux_sym_6249 ρ ℂ x - aux_sym_6249 ρ ℂ x * Λ.map f = aux_sym_6249 ρ ℂ (ad D.L ℂ (f ∘ w) *ᵥ x) :=
  aux_lem_4604 (W := LinearMap.eqLocus ((LinearMap.mulLeft ℂ _ - LinearMap.mulRight ℂ _) ∘ₗ aux_sym_6249 ρ ℂ) (aux_sym_6249 ρ ℂ ∘ₗ linearMapComplexDef_15 D.L (f ∘ w))) fun x m => by
    have := congrArg f.mapMatrix (h x m)
    simp only [map_sub, map_mul, RingHom.mapMatrix_apply, eq_of_ring_hom_lem_241, aux_lem_20762, eq_of_ring_hom_complex_lem_105] at this
    exact this
theorem aux_eq_lem_13155 (φ : ℂ →ₗ[ℚ] ℚ) (A : aux_sym_5046 n ℚ) (x : aux_sym_3583 n ℂ) : φ ∘ (A.map (Rat.castHom ℂ) *ᵥ x) = A *ᵥ (φ ∘ x) :=
  funext fun i => by simp [mulVec, dotProduct, ← Rat.smul_def]
theorem aux_eq_zero_lem_341 (h : y ∈ D.X) (t : ∀ b ∈ aux_sym_4713 U, ad D.L ℝ y *ᵥ b ∈ aux_sym_4713 U) (x : aux_sym_3583 D.n ℂ) (p : ∀ b ∈ aux_sym_13 U, ad D.L ℂ b *ᵥ x = 0)
    (q : ∀ z, (∀ b ∈ aux_sym_13 U, ad D.L ℂ b *ᵥ z = 0) → (ad D.L ℂ x * ad D.L ℂ z).trace = 0) : x = 0 := by
  have k : ∀ z ∈ aux_sym_4713 (D.aux_sym_5619 U), ad D.L ℝ y *ᵥ z ∈ aux_sym_4713 (D.aux_sym_5619 U) := fun z m => aux_iff_lem_1689.2 fun b o => by
    rw [aux_sym_211, aux_iff_lem_1689.1 m b o, aux_iff_lem_1689.1 m _ (aux_eq_lem_10312 (L := D.L) b y ▸ neg_mem (t b o)), mulVec_zero, add_zero]
  refine funext fun j => (Module.Basis.ofVectorSpace ℚ ℂ).ext_elem fun o => ?_
  change (Module.Basis.ofVectorSpace ℚ ℂ).coord o _ = (Module.Basis.ofVectorSpace ℚ ℂ).coord o 0
  generalize (Module.Basis.ofVectorSpace ℚ ℂ).coord o = φ
  have m : aux_sym_8218 (φ ∘ x) ∈ aux_sym_4713 (D.aux_sym_5619 U) := aux_sym_7515 (aux_iff_lem_1823.2 fun b o => by
    rw [← aux_eq_lem_13155, aux_eq_lem_10227, show Rat.castHom ℂ ∘ b = aux_sym_135 (aux_sym_8218 b) from (complex_eq_lem_441 b).symm, p _ (aux_sym_4536 o)]; exact funext fun _ => map_zero φ)
  refine (Rat.cast_eq_zero (α := ℝ).1 (congrFun (by_contra fun n => (aux_lt_lem_951 h n).ne ?_ : aux_sym_8218 (φ ∘ x) = 0) j)).trans (map_zero φ).symm
  refine (aux_lem_31391 (W := LinearMap.ker (dotProductBilin ℝ ℝ (aux_sym_8218 (φ ∘ x)) ∘ₗ (aux_sym_9261 D.L ℝ).mulVecLin))).2 (fun w o => ?_)
    (aux_eq_lem_1590 (y := y) _ ▸ add_mem m (Submodule.smul_mem _ _ (k _ (k _ m))))
  have := congrArg (fun c => (φ c : ℝ)) ((trace_eq_lem_82 _ _).trans (q _ fun b u => (aux_eq_lem_10312 _ _).trans (neg_eq_zero.2
    (aux_lem_24311 (fun x a z b => aux_iff_lem_1823.1 a z b) _ (aux_sym_4536 o) b u))))
  change aux_sym_8218 (φ ∘ x) ⬝ᵥ aux_sym_9261 D.L ℝ *ᵥ aux_sym_8218 w = 0
  rw [show aux_sym_9261 D.L ℂ *ᵥ aux_sym_135 (aux_sym_8218 w) = fun i => ((aux_sym_9261 D.L ℚ *ᵥ w) i : ℂ) by ext; simp [aux_sym_9261, mulVec, dotProduct, aux_sym_135, aux_sym_8218]] at this
  rw [show aux_sym_9261 D.L ℝ *ᵥ aux_sym_8218 w = fun i => ((aux_sym_9261 D.L ℚ *ᵥ w) i : ℝ) by ext; simp [aux_sym_9261, mulVec, dotProduct, aux_sym_8218]]
  rw [dotProduct_comm] at this ⊢
  simp only [dotProduct, ← Rat.smul_def, map_sum, map_smul, map_zero] at this
  simpa [dotProduct, aux_sym_8218] using this
theorem complex_eq_lem_730 (h : aux_sym_3254 y U ρ τ i) : ∀ x ∈ aux_sym_13 U, i.map Rat.cast * aux_sym_6249 ρ ℂ x = aux_sym_6249 ρ ℂ x * i.map Rat.cast := fun x m => sub_eq_zero.1
  ((complex_eq_of_ring_hom_lem_15 (Rat.castHom ℂ) (w := 0) (fun x m => by
    rw [aux_eq_zero_lem_1359, zero_mulVec, map_zero, aux_eq_lem_6151]; exact sub_eq_zero.2 (h.im.2.2 x m)) x m).trans (by
      rw [show Rat.castHom ℂ ∘ (0 : aux_sym_3583 D.n ℚ) = 0 from funext fun _ => map_zero _, aux_eq_zero_lem_1359, zero_mulVec, map_zero]))
theorem complex_mem_of_linear_map_lem (h : aux_sym_3254 y U ρ τ i) {m : ℕ} {σ : aux_sym_3583 D.n ℂ →ₗ[ℂ] aux_sym_5046 m ℂ} (s : aux_sym_1043 y U σ) {S : Set (aux_sym_3583 D.n ℂ)} (l : S ⊆ aux_sym_13 U) {x}
    (a : x ∈ aux_sym_13 U) (b : aux_sym_6249 ρ ℂ x ∈ Algebra.adjoin ℂ (aux_sym_6249 ρ ℂ '' S ∪ {i.map Rat.cast})) : σ x ∈ Algebra.adjoin ℂ (σ '' S) := by
  have u := h.un m σ s 1
  rw [one_smul] at u
  set F := FreeAlgebra.lift ℂ fun x : U => (ρ x).map (Rat.cast : ℚ → ℂ)
  set F' := FreeAlgebra.lift ℂ fun x : U => σ (aux_sym_135 (aux_sym_8218 x))
  set j := i.map (Rat.cast : ℚ → ℂ)
  have k : ∀ x ∈ aux_sym_13 U, ∃ p, F p = aux_sym_6249 ρ ℂ x ∧ F' p = σ x := fun x a => (aux_lem_4604 (W := (LinearMap.range (F.toLinearMap.prod
    F'.toLinearMap)).comap ((aux_sym_6249 ρ ℂ).prod σ)) (fun x m => ⟨FreeAlgebra.ι ℂ ⟨x, m⟩, Prod.ext ((FreeAlgebra.lift_ι_apply _ _).trans
      ((congrArg _ (complex_eq_lem_441 x)).trans (aux_eq_lem_6151 ρ ℂ x)).symm) (FreeAlgebra.lift_ι_apply _ _)⟩) a).imp fun _ => Prod.ext_iff.1
  have c : ∀ p, Commute (1 + I • j) (F p) := fun p => (Commute.one_left _).add_left (Commute.smul_left (by
    induction p with
    | grade0 r => rw [AlgHom.commutes]; exact Algebra.commute_algebraMap_right _ _
    | grade1 x => rw [FreeAlgebra.lift_ι_apply, ← aux_eq_lem_6151, ← complex_eq_lem_441]; exact complex_eq_lem_730 h _ (aux_sym_4536 x.2)
    | mul a b p q => rw [map_mul]; exact p.mul_right q
    | add a b p q => rw [map_add]; exact p.add_right q) I)
  have aux_sym_4775 : j * j = -1 := (map_mul (Rat.castHom ℂ).mapMatrix i i).symm.trans (by rw [h.im.1, map_neg, map_one])
  have z : ∀ b ∈ Algebra.adjoin ℂ (aux_sym_6249 ρ ℂ '' S ∪ {j}), ∃ p, (1 + I • j) * b = (1 + I • j) * F p ∧ F' p ∈ Algebra.adjoin ℂ (σ '' S) :=
    fun b m => by
      induction m using Algebra.adjoin_induction with
      | mem x m =>
        obtain ⟨x, m, rfl⟩ | rfl := m
        · exact (k x (l m)).imp fun p e => ⟨by rw [e.1], Algebra.subset_adjoin ⟨x, m, by rw [e.2]⟩⟩
        · refine ⟨-I • 1, ?_, by rw [map_smul, map_one]; exact Subalgebra.smul_mem _ (one_mem _) _⟩
          rw [map_smul, map_one, mul_smul_comm, mul_one, add_mul, one_mul, smul_mul_assoc, aux_sym_4775, smul_add, smul_smul, neg_mul, I_mul_I]; module
      | algebraMap r => exact ⟨algebraMap _ _ r, by rw [AlgHom.commutes], by rw [AlgHom.commutes]; exact Subalgebra.algebraMap_mem _ r⟩
      | add x y _ _ p q =>
        obtain ⟨p, a, b⟩ := p; obtain ⟨q, a', b'⟩ := q
        exact ⟨p + q, by rw [map_add, mul_add, mul_add, a, a'], map_add F' p q ▸ add_mem b b'⟩
      | mul x y _ _ p q =>
        obtain ⟨p, a, b⟩ := p; obtain ⟨q, a', b'⟩ := q
        exact ⟨p * q, by rw [map_mul, ← mul_assoc, a, (c p).eq, mul_assoc, a', ← mul_assoc, ← (c p).eq, mul_assoc],
          map_mul F' p q ▸ mul_mem b b'⟩
  obtain ⟨p, e, o⟩ := z _ b
  obtain ⟨q, e1, e2⟩ := k x a
  rwa [← e2, sub_eq_zero.1 ((map_sub F' q p).symm.trans (u _ (by rw [map_sub, mul_sub, e1, e, sub_self])))]
theorem aux_iff_lem_1556 (h : y ∈ D.X) {x : aux_sym_3583 D.n ℂ} : D.aux_sym_68 y *ᵥ x = x ∨ D.pm y *ᵥ x = x ↔
    ad D.L ℂ (I • aux_sym_135 y) *ᵥ x = x ∨ ad D.L ℂ (I • aux_sym_135 y) *ᵥ x = -x := by
  have c := aux_lem_30361 (aux_mem_lem_2605 h)
  rw [aux_eq_lem_15987, aux_eq_lem_16556, aux_sym_8511, ← aux_decl_427, or_comm]
  refine ⟨Or.imp (fun e => by conv_lhs => rw [← e, mulVec_mulVec, aux_eq_lem_1232 c, e]) (aux_sym_10408.wt c), Or.imp (fun e => ?_) fun e => ?_⟩
  · rw [complexDef_267, smul_mulVec, add_mulVec, ← mulVec_mulVec, e, e]; module
  · rw [complexDef_523, smul_mulVec, sub_mulVec, ← mulVec_mulVec, e, mulVec_neg, e]; module
def aux_sym_2211 {V : aux_sym_10453 n ℂ} (s : Lie.Sub L V) (σ : aux_sym_3583 n ℂ →ₗ[ℂ] Matrix ι ι ℂ)
    (h : ∀ x ∈ V, ∀ z ∈ V, σ (ad L ℂ x *ᵥ z) = σ x * σ z - σ z * σ x) : aux_sym_6682 s →ₗ⁅ℂ⁆ Matrix ι ι ℂ :=
  ⟨σ ∘ₗ V.subtype, fun {x y} => h _ x.2 _ y.2⟩
theorem complex_eq_lem_131 {ω} (o : ω ∈ aux_sym_6671.W.auxDef_2239 D) (z v : aux_sym_3583 D.n ℂ) :
    ad D.L ℂ z *ᵥ ω.map (Rat.castHom ℂ) *ᵥ v = ω.map (Rat.castHom ℂ) *ᵥ ad D.L ℂ z *ᵥ v := by
  refine (mulVec_mulVec _ _ _).trans ((congrArg (· *ᵥ v) ?_).trans (mulVec_mulVec _ _ _).symm)
  refine aux_lem_4604 (U := ⊤) (W := LinearMap.eqLocus (LinearMap.mulRight ℂ _ ∘ₗ aux_sym_5248 D.L ℂ) (LinearMap.mulLeft ℂ _ ∘ₗ aux_sym_5248 D.L ℂ))
    (fun q _ => ?_) (aux_lem_3956.2 fun _ => trivial)
  change ad D.L ℂ _ * _ = _ * ad D.L ℂ _
  rw [← eq_of_ring_hom_complex_lem_105 (Rat.castHom ℂ), ← aux_eq_lem_10227, ← Matrix.map_mul, ← Matrix.map_mul]
  rw [o]
theorem aux_sym_4960 (t : aux_sym_5908) (x : aux_sym_3583 n ℂ) : t ∘ t.symm ∘ x = x := funext fun _ => t.apply_symm_apply _
theorem aux_sym_8728 (hy : y ∈ D.X) (t : aux_sym_5908) (z : aux_sym_3583 D.n ℂ) : aux_sym_1028 D.L ℂ (t ∘ (I • aux_sym_135 y)) (aux_sym_1028 D.L ℂ (t ∘ (I • aux_sym_135 y))
    (aux_sym_1028 D.L ℂ (t ∘ (I • aux_sym_135 y)) z)) = aux_sym_1028 D.L ℂ (t ∘ (I • aux_sym_135 y)) z := by
  have := congrArg (fun A => t ∘ (A *ᵥ (t.symm ∘ z))) (aux_lem_30361 (aux_mem_lem_2605 hy))
  simp only [aux_decl_427, ← aux_sym_8511, ← mulVec_mulVec] at this
  change t ∘ aux_sym_1028 _ _ _ (aux_sym_1028 _ _ _ (aux_sym_1028 _ _ _ _)) = t ∘ aux_sym_1028 _ _ _ _ at this
  simpa only [aux_eq_lem_10829, aux_sym_4960] using this
theorem aux_sym_6499 {Z E H V W : aux_sym_10453 D.n ℂ} (aux_sym_4640 : aux_sym_10233 D.L V) (s : AuxStruct23 (𝔤 := G D.L ℂ) Z E H (aux_sym_6682 aux_sym_4640.1)) (aux_sym_8077 : aux_sym_13 U = Z ⊔ (E ⊔ V)) (t : aux_sym_5908)
    {l : List (aux_sym_5046 D.n ℂ)} (l1 : ∀ A ∈ l, ∃ Z ∈ aux_sym_13 U, ad D.L ℂ Z ^ 3 = 0 ∧ A = D.e2 Z)
    (aux_sym_1247 : ∀ w, t ∘ w ∈ W → t ∘ ((l.prod * aux_decl_427 D.L (aux_sym_135 y) * l.prod⁻¹) *ᵥ w) ∈ W) : ∃ α α' : Module.End ℂ (G D.L ℂ),
    AuxNs2478 (𝔤 := G D.L ℂ) (Z ⊔ (E ⊔ V) : aux_sym_10453 D.n ℂ) (aux_sym_6682 aux_sym_4640.1) α ∧
    AuxNs2478 (𝔤 := G D.L ℂ) (Z ⊔ (E ⊔ V) : aux_sym_10453 D.n ℂ) (aux_sym_6682 aux_sym_4640.1) α' ∧ α * α' = 1 ∧ α' * α = 1 ∧
      ∀ w ∈ W, aux_sym_1028 D.L ℂ (α (t ∘ (I • aux_sym_135 y))) w ∈ W := by
  have := aux_sym_4640.aux_sym_9261
  let ψ : aux_sym_5046 D.n ℂ →* Module.End ℂ (G D.L ℂ) := (Matrix.toLinAlgEquiv' (R := ℂ)).toMonoidHom.comp (t : ℂ →+* ℂ).mapMatrix.toMonoidHom
  have k : ∀ x ∈ aux_sym_13 U, ad D.L ℂ x ^ 3 = 0 →
      AuxNs2478 (𝔤 := G D.L ℂ) (Z ⊔ (E ⊔ V) : aux_sym_10453 D.n ℂ) (aux_sym_6682 aux_sym_4640.1) (ψ (aux_sym_7377 (ad D.L ℂ x))) := fun Z p q => by
    have q' : ad D.L ℂ (t ∘ Z) ^ 3 = 0 := (congrArg (· ^ 3) (aux_eq_lem_10227 (t : ℂ →+* ℂ) Z)).symm.trans
      ((map_pow (t : ℂ →+* ℂ).mapMatrix _ 3).symm.trans (by rw [q, map_zero]))
    have e : ∀ z, ψ (aux_sym_7377 (ad D.L ℂ Z)) z = aux_sym_7377 (ad D.L ℂ (t ∘ Z)) *ᵥ z := fun z => congrArg (· *ᵥ z)
      (show (t : ℂ →+* ℂ).mapMatrix _ = _ by
        rw [aux_sym_7377, aux_sym_7377, map_add, map_add, map_one, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply, Matrix.map_smul' _ _ _ (map_mul _),
          Matrix.map_pow, aux_eq_lem_10227, map_inv₀, map_ofNat]; rfl)
    refine s.aux_sym_9570 (aux_sym_8077.le (mem_of_ring_hom_complex_lem_6 t p)) (fun z : aux_sym_3583 D.n ℂ => ?_) (fun z : aux_sym_3583 D.n ℂ => (e z).trans ?_) fun u v => ?_
    · have := congrArg (· *ᵥ z) q'
      simp only [pow_three, ← mulVec_mulVec, zero_mulVec] at this
      exact this
    · rw [aux_sym_7377, add_mulVec, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec]; rfl
    · rw [e, e, e]; exact (complex_lem_91 q').aux_sym_1028 u v
  obtain ⟨g', e, o, aux_sym_7635, aux_sym_4725⟩ := List.prod_induction (fun A => ∃ A', A * A' = 1 ∧ aux_sym_10576 D.L A ∧
    AuxNs2478 (𝔤 := G D.L ℂ) (Z ⊔ (E ⊔ V) : aux_sym_10453 D.n ℂ) (aux_sym_6682 aux_sym_4640.1) (ψ A) ∧
    AuxNs2478 (𝔤 := G D.L ℂ) (Z ⊔ (E ⊔ V) : aux_sym_10453 D.n ℂ) (aux_sym_6682 aux_sym_4640.1) (ψ A'))
    (fun A B ⟨A', e, o, p, q⟩ ⟨B', e', o', p', q'⟩ => ⟨B' * A', by rw [mul_assoc, ← mul_assoc B, e', one_mul, e], o.mul o',
      map_mul ψ A B ▸ p.mul s.aux_sym_192 p', map_mul ψ B' A' ▸ q'.mul s.aux_sym_192 q⟩)
    ⟨1, mul_one _, fun x => by simp, map_one ψ ▸ AuxNs2478.aux_sym_62, map_one ψ ▸ AuxNs2478.aux_sym_62⟩ fun A u => by
      obtain ⟨Z, p, q, rfl⟩ := l1 A u
      exact ⟨_, aux_eq_lem_1726 q, complex_lem_91 q, k Z p q, aux_eq_lem_14178 (L := D.L) Z ▸ k _ (neg_mem p) (by rw [aux_eq_lem_14178, neg_pow, q, mul_zero])⟩
  refine ⟨_, _, aux_sym_7635, aux_sym_4725, by rw [← map_mul, e, map_one], by rw [← map_mul, mul_eq_one_comm.1 e, map_one], fun z p => ?_⟩
  have := aux_sym_1247 _ ((aux_sym_4960 t z).symm ▸ p)
  rw [inv_eq_right_inv e, aux_decl_427, ← aux_sym_8511, ← o.aux_eq_lem_13733 e, ← aux_sym_1028, aux_eq_lem_10829, aux_sym_4960] at this
  exact Set.mem_of_eq_of_mem (congrArg (aux_sym_1028 D.L ℂ · z) (aux_eq_lem_2050 (t : ℂ →+* ℂ) _ _).symm) this
set_option maxHeartbeats 800000 in
theorem aux_sym_229 (fx : auxDef_10044) (aux_sym_1305 : ∀ c : ℂ, (∀ σ : aux_sym_5908, σ c = c) → ∃ q : ℚ, (q : ℂ) = c) {𝔢 : aux_sym_5898 D.n} (d : AuxNs998 y U 𝔢)
    (m : D.aux_decl_364 y = aux_sym_5578 y ⊔ D.aux_sym_1508 (D.aux_decl_364 y)) (ke : AuxNs2617 D.L (aux_sym_13 𝔢)) (aux_sym_5271 : AuxNs2617 D.L (aux_sym_13 U)) (h : aux_sym_3254 y U ρ τ i) {H : aux_sym_10453 D.n ℂ}
    (h1 : Lie.Sub D.L H) (h2 : H ≤ aux_sym_13 (D.aux_decl_364 y))
    (rk : ∀ x ∈ 𝔢, aux_sym_135 (aux_sym_8218 x) ∈ Submodule.span ℂ {b | ∃ ω ∈ aux_sym_6671.W.auxDef_2239 D, ∃ a ∈ H, b = ω.map (Rat.castHom ℂ) *ᵥ a})
    (ht : ∀ W ≤ aux_sym_13 (D.aux_sym_1508 (D.aux_decl_364 y)), (∀ a ∈ H, ∀ w ∈ W, ad D.L ℂ a *ᵥ w ∈ W) → ∀ t : aux_sym_5908, ∃ l : List (aux_sym_5046 D.n ℂ),
      (∀ A ∈ l, ∃ Z ∈ aux_sym_13 (D.aux_decl_364 y), ad D.L ℂ Z ^ 3 = 0 ∧ A = D.e2 Z) ∧
        ∀ w, t ∘ w ∈ W → t ∘ ((l.prod * aux_decl_427 D.L (aux_sym_135 y) * l.prod⁻¹) *ᵥ w) ∈ W)
    (ar : ∀ (N : Submodule ℂ (AuxNs196 g ℂ)) (B : Subalgebra ℂ (AuxNs196 g ℂ)), 1 ∈ N → (∀ a ∈ N, ∀ b ∈ N, a * b - b * a ∈ N) →
      (∀ t : aux_sym_5908, ∀ a ∈ N, a.map t ∈ N) → (aux_sym_822 τ).map ofReal ∈ N → (∀ Λ ∈ N, ∀ x ∈ H,
        (∀ z ∈ aux_sym_13 U, Λ * aux_sym_6249 ρ ℂ z - aux_sym_6249 ρ ℂ z * Λ = aux_sym_6249 ρ ℂ (ad D.L ℂ x *ᵥ z)) → Λ ∈ B) → ∀ x ∈ aux_sym_13 U, aux_sym_6249 ρ ℂ x ∈ B) :
    ∀ 𝔰, 𝔰 = aux_sym_13 (D.aux_sym_1508 (D.aux_decl_364 y)) ⊓ (H ⊔ aux_sym_13 (aux_sym_5578 y)) → AuxNs2617 D.L 𝔰 ∧ 𝔰 ≤ H ∧
      (∀ a, AuxNs4985 D.L a (aux_sym_13 (aux_sym_5578 y) ⊔ aux_sym_13 𝔢 ⊔ 𝔰) → AuxNs4985 D.L a (aux_sym_13 U)) ∧ ∀ m (σ : aux_sym_3583 D.n ℂ →ₗ[ℂ] aux_sym_5046 m ℂ), aux_sym_1043 y U σ →
        ∀ x ∈ aux_sym_13 U, σ x ∈ Algebra.adjoin ℂ (σ '' ↑(aux_sym_13 U ⊓ (𝔰 ⊔ aux_sym_13 𝔢))) := by
  have hy := d.2.1.1.1
  have aux_sym_2578 : U ≤ D.aux_decl_364 y := (le_sup_right.trans d.2.2.1.le).trans (le_sup_right.trans m.ge)
  have zc : ∀ x ∈ aux_sym_5578 y, ∀ z ∈ D.aux_decl_364 y, ad D.L ℚ z *ᵥ x = 0 := fun x u => aux_iff_lem_1823.1 u.2
  have aux_sym_8077 : aux_sym_13 (D.aux_decl_364 y) = aux_sym_13 (aux_sym_5578 y) ⊔ (aux_sym_13 𝔢 ⊔ aux_sym_13 U) := by rw [← Ab.aux_lem_30431, ← Ab.aux_lem_30431, d.2.2.1, ← m]
  obtain ⟨w, aux_sym_3055, a₀, a1, e0⟩ := Submodule.mem_sup.1 (show y ∈ aux_sym_4713 (aux_sym_5578 y ⊔ 𝔢) ⊔ aux_sym_4713 U by
    rw [← aux_eq_lem_6613, sup_assoc, d.2.2.1, ← m]; exact (aux_lem_32166 hy).2.2)
  rw [← d.2.2.1, Ab.aux_lem_30431] at ht ⊢
  rintro _ rfl
  have aux_sym_4640 := aux_lem_19419 aux_sym_5271
  have := aux_sym_4640.aux_sym_9261
  have s : AuxStruct23 (𝔤 := G D.L ℂ) (aux_sym_13 (aux_sym_5578 y)) (aux_sym_13 𝔢) H (aux_sym_6682 aux_sym_4640.1) := ⟨fun a p b q => aux_lem_24311 zc a p b (aux_sym_8077.ge q),
    aux_lem_24311 fun x u z v => aux_iff_lem_1823.1 (d.2.2.2.1 u) z v, aux_lem_19419 ke, h1, h2.trans aux_sym_8077.le⟩
  have hom := complex_eq_lem_388 fun x a => (h.re.2.2.2.1 x a).2
  have inj := Ab.complex_lem_329 h.re.2.2.1
  have a2 : ∀ (t : aux_sym_5908) (r : ℂ), t ∘ (r • aux_sym_135 a₀) ∈ aux_sym_13 U := fun t r => mem_of_ring_hom_complex_lem_6 t (Submodule.smul_mem _ r (aux_sym_3800.2 a1))
  have aux_sym_2416 : ∀ (t : aux_sym_5908) (r : ℂ), t ∘ (r • aux_sym_135 w) ∈ aux_sym_13 (aux_sym_5578 y) ⊔ aux_sym_13 𝔢 ∧ t ∘ (r • aux_sym_135 y) = t ∘ (r • aux_sym_135 w) + t ∘ (r • aux_sym_135 a₀) := fun t r =>
    ⟨Ab.aux_lem_30431.le (mem_of_ring_hom_complex_lem_6 t (Submodule.smul_mem _ r (aux_sym_3800.2 aux_sym_3055))), funext fun j => by simp [← congrFun e0 j, aux_sym_135, mul_add]⟩
  have key : ∀ (t : aux_sym_5908) (r : ℂ), ∀ x ∈ aux_sym_13 U, ad D.L ℂ (t ∘ (r • aux_sym_135 y)) *ᵥ x = ad D.L ℂ (t ∘ (r • aux_sym_135 a₀)) *ᵥ x := fun t r x p =>
    (congrArg (ad D.L ℂ · *ᵥ x) (aux_sym_2416 t r).2).trans (s.aux_sym_529.eq (aux_sym_2416 t r).1 p _)
  have sc : ∀ (t : aux_sym_5908) (r : ℂ), t ∘ (r • aux_sym_135 a₀) = t (r * -I) • t ∘ (I • aux_sym_135 a₀) := fun t r => funext fun j =>
    (congrArg t (show r * _ = r * -I * (I * _) by linear_combination r * aux_sym_135 a₀ j * I_mul_I)).trans (map_mul t _ _)
  let a : aux_sym_5908 → aux_sym_6682 aux_sym_4640.1 := fun t => ⟨_, a2 t I⟩
  have aux_sym_8248 : ∀ t : aux_sym_5908, ∀ x (p : x ∈ aux_sym_13 U), D.aux_sym_68 y *ᵥ x = x ∨ D.pm y *ᵥ x = x ↔ ⁅a t, (⟨_, mem_of_ring_hom_complex_lem_6 t p⟩ : aux_sym_6682 aux_sym_4640.1)⁆ = ⟨_, mem_of_ring_hom_complex_lem_6 t p⟩ ∨
      ⁅a t, (⟨_, mem_of_ring_hom_complex_lem_6 t p⟩ : aux_sym_6682 aux_sym_4640.1)⁆ = -⟨_, mem_of_ring_hom_complex_lem_6 t p⟩ := fun t x p => by
    have e := (aux_eq_lem_10829 t _ _).trans (key t I _ (mem_of_ring_hom_complex_lem_6 t p))
    rw [Subtype.ext_iff, Subtype.ext_iff]
    exact (aux_iff_lem_1556 hy).trans (or_congr (t.injective.comp_left.eq_iff.symm.trans e.congr_left)
      (t.injective.comp_left.eq_iff.symm.trans (Eq.congr e (funext fun _ => map_neg t _))))
  have sp : ∀ m (σ : aux_sym_3583 D.n ℂ →ₗ[ℂ] aux_sym_5046 m ℂ) (p : aux_sym_1043 y U σ), AuxNs4126 (Set.range a) (aux_sym_2211 aux_sym_4640.1 σ fun x u => (p x u).1) :=
    fun m σ p => Set.forall_mem_range.2 fun t x e => by
      obtain ⟨x, u, rfl⟩ : ∃ x', ∃ u : x' ∈ aux_sym_13 U, x = ⟨_, mem_of_ring_hom_complex_lem_6 t u⟩ := ⟨_, mem_of_ring_hom_complex_lem_6 t.symm x.2, Subtype.ext (aux_sym_4960 t _).symm⟩
      exact (p x u).2 ((aux_sym_8248 t x u).2 e) t
  let c : aux_sym_5908 → AuxNs196 g ℂ := fun t => (aux_sym_822 τ).map ((t : ℂ →+* ℂ).comp ofRealHom) - aux_sym_6249 ρ ℂ (t ∘ ((2 : ℂ) • aux_sym_135 a₀))
  have c1 : ∀ t : aux_sym_5908, c t ∈ Algebra.adjoin ℂ {aux_sym_6249 ρ ℂ (t ∘ (I • aux_sym_135 a₀)), i.map Rat.cast} := fun t => by
    have k : ∀ r : ℂ, aux_sym_6249 ρ ℂ (t ∘ (r • aux_sym_135 a₀)) ∈ Algebra.adjoin ℂ {aux_sym_6249 ρ ℂ (t ∘ (I • aux_sym_135 a₀)), i.map Rat.cast} := fun r => by
      rw [sc t r, map_smul]; exact Subalgebra.smul_mem _ (Algebra.subset_adjoin (Set.mem_insert _ _)) _
    refine sub_mem (aux_mem_lem_1247 _ ?_ (h.aux_sym_822 a₀ a1 (sub_eq_of_eq_add e0.symm ▸ aux_sym_2070.2 (sup_le
      (fun x u => aux_iff_lem_1823.2 fun z v => zc x u z (aux_sym_2578 v)) d.2.2.2.1) aux_sym_3055))) (k 2)
    rintro _ (rfl | rfl)
    · exact Set.mem_of_eq_of_mem ((eq_of_ring_hom_lem_241 _ ρ a₀).trans (by rw [one_smul]; rfl)) (k 1)
    · exact Algebra.subset_adjoin (Or.inr (Matrix.ext fun _ _ => map_ratCast ((t : ℂ →+* ℂ).comp ofRealHom) _))
  have c2 : ∀ t, ∀ x ∈ aux_sym_13 U, Commute (aux_sym_6249 ρ ℂ x) (c t) := fun t x p => by
    have := complex_eq_of_ring_hom_lem_15 ((t : ℂ →+* ℂ).comp ofRealHom) (w := (2 : ℝ) • y) (fun x p => (Ab.aux_eq_lem_11964 h.re (aux_sym_7515 p)).trans (by
      rw [aux_sym_8511, smul_mulVec, map_smul]; rfl)) x p
    rw [show _ ∘ ((2 : ℝ) • y) = t ∘ ((2 : ℂ) • aux_sym_135 y) from funext fun _ => congrArg t (by simp [aux_sym_135]), key t 2 x p,
      hom _ (a2 t 2) x p] at this
    change _ * (_ - _) = (_ - _) * _
    linear_combination (norm := noncomm_ring) -this
  have aux_sym_10311 : ∀ x ∈ aux_sym_13 U, ∀ p ∈ Algebra.adjoin ℂ (Set.range c), Commute (aux_sym_6249 ρ ℂ x) p := fun x u p v =>
    Algebra.commute_of_mem_adjoin_of_forall_mem_commute v (Set.forall_mem_range.2 fun t => c2 t x u)
  have aux_sym_519 : ∀ p ∈ Algebra.adjoin ℂ (Set.range c), ∀ q ∈ Algebra.adjoin ℂ (Set.range c), Commute p q := fun p u q v =>
    Algebra.commute_of_mem_adjoin_of_forall_mem_commute v (Set.forall_mem_range.2 fun t =>
      Algebra.commute_of_mem_adjoin_of_forall_mem_commute (c1 t) (by
        rintro _ (rfl | rfl)
        · exact (aux_sym_10311 _ (a2 t I) p u).symm
        · exact (Algebra.commute_of_mem_adjoin_of_forall_mem_commute u (Set.forall_mem_range.2 fun t =>
            Algebra.commute_of_mem_adjoin_of_forall_mem_commute (c1 t) (by
              rintro _ (rfl | rfl)
              exacts [complex_eq_lem_730 h _ (a2 t I), Commute.refl _]))).symm))
  refine And.elim (fun r1 r => ?_) (aux_sym_216 fx s ((aux_lem_4604 rk).trans (Submodule.span_le.2 fun _ ⟨ω, o, b, u, e⟩ =>
    Submodule.subset_span (M := G D.L ℂ) ⟨(ω.map (Rat.castHom ℂ)).mulVecLin, b, u, complex_eq_lem_131 o, e⟩)) (μ := fun t : aux_sym_5908 => t ∘ (I • aux_sym_135 y)) (a := a)
    (R := aux_sym_2211 aux_sym_4640.1 _ hom) (fun x z e => Subtype.ext (inj x.2 z.2 e)) (c := c)
    (fun t => ⟨Set.mem_of_eq_of_mem (sub_eq_of_eq_add (aux_sym_2416 t I).2) (aux_sym_2416 t I).1, aux_sym_8728 hy t⟩) (fun t => (ht _ inf_le_left
      (fun a p b q => (s.aux_decl_381 a (le_sup_left (a := H) p) b q).1) t).elim fun _ l => aux_sym_6499 aux_sym_4640 s aux_sym_8077 t l.1 l.2)
    (fun t => ⟨c1 t, fun x => (c2 t _ x.2).symm⟩) (fun x => complex_eq_lem_730 h _ x.2) (fun x => ar ((aux_sym_13 U).map (aux_sym_6249 ρ ℂ) ⊔
      (Algebra.adjoin ℂ (Set.range c)).toSubmodule) _ (Submodule.mem_sup_right (one_mem (Algebra.adjoin ℂ _))) (fun p u₀ q v₀ => ?_)
        (fun t p u₀ => ?_) ?_ (fun Λ u₀ z v e => ?_) _ x.2) (fun m σ p x q => ?_)
    (d.2.2.2.2.imp fun m ⟨σ, p, q⟩ => ⟨_, sp m σ p, fun x z e => Subtype.ext (q x.2 z.2 e)⟩) (fun W l b k x p => ?_)
    ⟨aux_sym_5248 D.L ℂ, fun {x y} => aux_eq_lem_5927 x y⟩ fun x p q => aux_eq_zero_lem_341 (U := aux_sym_5578 y ⊔ 𝔢) hy (fun b u => aux_sym_3800.1 (complex_eq_lem_619 (L := D.L) y b ▸ Ab.aux_lem_30431.ge
      (s.aux_sym_7331.sup₂ s.aux_sym_5495 _ (aux_sym_8077.le (aux_sym_3800.2 (aux_lem_32166 hy).2.2)) _ (Ab.aux_lem_30431.le (aux_sym_3800.2 u))))) x (fun b u => p b (Ab.aux_lem_30431.le u))
        fun z u => q z fun b v => u b (Ab.aux_lem_30431.ge v))
  · exact ⟨aux_lem_22225 ⟨fun a p b q => (s.aux_decl_381 a p.2 b q).1, r1⟩, r.1, r.2.1, fun m σ p x u => Algebra.adjoin_mono
      (by rintro _ ⟨z, v, rfl⟩; exact ⟨z.1, ⟨z.2, v⟩, rfl⟩) (r.2.2 m _ (sp m σ p) ⟨x, u⟩)⟩
  · obtain ⟨_, ⟨x, u, rfl⟩, p, u', rfl⟩ := Submodule.mem_sup.1 u₀
    obtain ⟨_, ⟨z, v, rfl⟩, q, v', rfl⟩ := Submodule.mem_sup.1 v₀
    refine Submodule.mem_sup_left ⟨_, aux_sym_4640.1 x u z v, (hom x u z v).trans ?_⟩
    linear_combination (norm := noncomm_ring) (aux_sym_10311 z v p u').eq - (aux_sym_10311 x u q v').eq - (aux_sym_519 p u' q v').eq
  · obtain ⟨_, ⟨x, u, rfl⟩, p, u', rfl⟩ := Submodule.mem_sup.1 u₀
    refine Set.mem_of_eq_of_mem (map_add (t : ℂ →+* ℂ).mapMatrix _ _) (Submodule.add_mem_sup ⟨_, mem_of_ring_hom_complex_lem_6 t u, (eq_of_ring_hom_lem_241 (t : ℂ →+* ℂ) ρ x).symm⟩
      (aux_mem_lem_1247 (t : ℂ →+* ℂ) (B := Algebra.adjoin ℂ (Set.range c)) (Set.forall_mem_range.2 fun t' => Algebra.subset_adjoin ⟨t'.trans t, ?_⟩) u'))
    exact (congrArg (_ - ·) (eq_of_ring_hom_lem_241 (t : ℂ →+* ℂ) ρ _).symm).trans (map_sub (t : ℂ →+* ℂ).mapMatrix _ _).symm
  · exact Set.mem_of_eq_of_mem (add_sub_cancel _ _).symm (Submodule.add_mem_sup ⟨_, a2 1 2, rfl⟩ (Algebra.subset_adjoin ⟨1, rfl⟩))
  · obtain ⟨_, ⟨x, u, rfl⟩, p, u', rfl⟩ := Submodule.mem_sup.1 u₀
    obtain ⟨b, o, q, o', rfl⟩ := Submodule.mem_sup.1 ((sup_assoc (aux_sym_13 (aux_sym_5578 y)) _ _).ge (aux_sym_8077.le (h2 v)))
    have k : ∀ z ∈ aux_sym_13 U, ad D.L ℂ (x - q) *ᵥ z = 0 := fun z r => by
      rw [aux_sym_6328, sub_mulVec, sub_eq_zero]
      refine inj (aux_sym_4640.1 x u z r) (aux_sym_4640.1 q o' z r) ((hom x u z r).trans (.trans ?_ ((e z r).trans (congrArg _ (s.aux_sym_529.eq o r q)))))
      linear_combination (norm := noncomm_ring) (aux_sym_10311 z r p u').eq
    obtain rfl := sub_eq_zero.1 (aux_sym_4640.2 _ (sub_mem u o') fun z r => by rw [k z r, mulVec_zero])
    exact add_mem (Algebra.subset_adjoin (Or.inl ⟨⟨x, u⟩, s.toh (le_sup_left (a := H) v) u
      (Set.mem_of_eq_of_mem (add_sub_cancel_right b x) o), rfl⟩)) (Algebra.adjoin_mono Set.subset_union_right u')
  · obtain ⟨σ', e⟩ := LinearMap.exists_extend (p := aux_sym_13 U) σ.toLinearMap
    replace e : ∀ x : aux_sym_6682 aux_sym_4640.1, σ' x.1 = σ x := LinearMap.congr_fun e
    refine e x ▸ Algebra.adjoin_mono ?_ (complex_mem_of_linear_map_lem h (S := Subtype.val '' (s.aux_sym_260 : Set (aux_sym_6682 aux_sym_4640.1))) (fun x u => ⟨fun z v => ?_, fun o t => ?_⟩)
      (fun _ ⟨z, _, r⟩ => r ▸ z.2) x.2 (Set.image_comp _ _ _ ▸ q))
    · rintro _ ⟨_, ⟨z, v, rfl⟩, rfl⟩
      exact ⟨z, v, (e z).symm⟩
    · rw [e ⟨x, u⟩, e ⟨z, v⟩]; exact (e ⁅⟨x, u⟩, ⟨z, v⟩⁆).trans (σ.map_lie _ _)
    · exact (congrArg (· ^ 2) (e ⟨_, mem_of_ring_hom_complex_lem_6 t u⟩)).trans (p _ ⟨t, rfl⟩ _ ((aux_sym_8248 t x u).1 o))
  · have aux_sym_3 := fun {x} => Submodule.mem_iInf (x := x) fun t : aux_sym_5908 => aux_decl_11 (κ := Fin D.n) (t : ℂ →+* ℂ) W
    refine aux_sym_3.1 (aux_lem_10805 aux_sym_1305 d.2.1 (fun u p v q => aux_sym_3.2 fun t => mem_of_submodule_ring_hom_lem_2 (aux_eq_lem_10829 t u v) (b _ (l (aux_sym_3.1 p t)) _ (aux_sym_3.1 q t)))
      (fun t' u p => aux_sym_3.2 fun t => mem_of_submodule_ring_hom_lem_2 (z := t'.trans t ∘ u) rfl (aux_sym_3.1 p (t'.trans t))) (fun u p => aux_sym_3.2 fun t => ?_) p) 1
    have r := mem_of_ring_hom_complex_lem_6 t (aux_sym_3800.2 (neg_mem (aux_sym_10238 d.2.1.1.2.2 u p.1)))
    refine mem_of_submodule_ring_hom_lem_2 (.trans ?_ (key t 1 _ r)) (b.symm _ (Set.mem_of_eq_of_mem (sc t 1) (W.smul_mem _ (k t))) _ r)
    rw [one_smul, ← aux_sym_1028, ← aux_eq_lem_10829, ← complex_eq_lem_619, mulVec_neg, aux_eq_lem_12914 hy p.2, neg_neg]; rfl

end aux_sym_6671.aux_sym_3199.aux_sym_9917
