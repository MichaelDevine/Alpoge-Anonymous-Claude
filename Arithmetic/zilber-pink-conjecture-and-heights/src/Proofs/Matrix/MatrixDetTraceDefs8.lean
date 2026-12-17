import Proofs.Matrix.MatrixDetComplex73
import Proofs.Matrix.MatrixDetTraceMem
import Proofs.Matrix.MatrixDetSubmodule19
import Proofs.Matrix.MatrixSubmoduleLinearMapEq67

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.LT.M
open Matrix Complex aux_sym_6671.Lie aux_sym_6671.L aux_sym_6671.Top aux_sym_6671.Top.U
open scoped ComplexOrder
variable {n r : ℕ} {L : MatrixSumStruct n} {J : aux_sym_3583 n ℝ} {E : aux_sym_6424} {A : Matrix (Fin r) (Fin r) ℤ}

structure aux_sym_96 (L : MatrixSumStruct n) (J : aux_sym_3583 n ℝ) (E : aux_sym_6424) (ι : Type) [Fintype ι] [DecidableEq ι] where
  ρ : aux_sym_3583 n ℂ →ₗ[ℂ] Matrix ι ι ℂ
  h : ι → ℂ
  lie : ∀ x y, ρ (ad L ℂ x *ᵥ y) = ρ x * ρ y - ρ y * ρ x
  tr : ∀ x, (ρ x).trace = 0
  aux_sym_6188 : ∀ k p q, ρ (Pi.single k 1) p q ∈ E
  hm : ∀ p, h p ∈ E ∧ star (h p) = h p
  aux_sym_3752 : ∀ x, (ρ x)ᴴ * diagonal h + diagonal h * ρ (star x) = 0
  inj : ∀ x : aux_sym_3583 n ℂ, (∀ σ : ℂ ≃+* ℂ, ρ (σ ∘ x) = 0) → x = 0
  aux_sym_4448 : ∀ σ : ℂ ≃+* ℂ, ∃ (a η : ℝ) (ε : ι → ℝ), η ≠ 0 ∧ (∀ p, (ε p = 1 ∨ ε p = -1) ∧ 0 < η * ε p * (σ (h p)).re) ∧
    (2 : ℂ) • (ρ (σ.symm ∘ aux_sym_135 J)).map σ = diagonal fun p => I * (a + ε p)

def G (_ : MatrixSumStruct n) := aux_sym_3583 n ℂ
instance : LieRing (G L) := aux_sym_8942 L ℂ
instance : LieAlgebra ℂ (G L) := la L ℂ
instance : FiniteDimensional ℂ (G L) := inferInstanceAs (FiniteDimensional ℂ (aux_sym_3583 n ℂ))
variable (L) in
def linearMapComplexDef_34 : G L →ₛₗ[starRingEnd ℂ] G L := (starLinearEquiv ℂ : aux_sym_3583 n ℂ ≃ₗ⋆[ℂ] aux_sym_3583 n ℂ).toLinearMap
section
variable (σ : ℂ ≃+* ℂ) (x z : aux_sym_3583 n ℂ)
theorem complex_eq_lem_65 : σ ∘ (ad L ℂ x *ᵥ z) = ad L ℂ (σ ∘ x) *ᵥ σ ∘ z := funext fun i => by
  simp [ad, mulVec, dotProduct, Matrix.sum_apply]
theorem aux_sym_3502 (c : ℂ) : σ ∘ (c • x) = σ c • σ ∘ x := funext fun _ => map_mul σ _ _
theorem aux_eq_lem_7625 : σ ∘ σ.symm ∘ x = x := funext fun _ => σ.apply_symm_apply _
theorem aux_sym_2848 : σ.symm ∘ σ ∘ x = x := funext fun _ => σ.symm_apply_apply _
theorem aux_decl_149 : σ ∘ (0 : aux_sym_3583 n ℂ) = 0 := funext fun _ => map_zero σ
theorem aux_eq_lem_8564 (y : aux_sym_3583 n ℝ) : star (aux_sym_135 y) = aux_sym_135 y := funext fun _ => conj_ofReal _
variable {σ x z} in
theorem complex_eq_lem_194 {l : ℂ} (h : ad L ℂ x *ᵥ σ ∘ z = l • σ ∘ z) : ad L ℂ (σ.symm ∘ x) *ᵥ z = σ.symm l • z := by
  simpa only [complex_eq_lem_65, aux_sym_3502, aux_sym_2848] using congrArg (σ.symm ∘ ·) h
end
theorem aux_sym_5353 (x y : G L) : linearMapComplexDef_34 L ⁅x, y⁆ = ⁅linearMapComplexDef_34 L x, linearMapComplexDef_34 L y⁆ := complex_eq_lem_65 starRingAut x y
theorem aux_eq_lem_9080 (x : G L) : linearMapComplexDef_34 L (linearMapComplexDef_34 L x) = x := star_star (R := aux_sym_3583 n ℂ) x
theorem det_ne_zero_lem_42 (h : aux_sym_7490 A) : A.det ≠ 0 := fun z => by
  obtain ⟨d, -, p⟩ := h.pos
  obtain ⟨v, a, b⟩ := exists_vecMul_eq_zero_iff.2 z
  have := p.dotProduct_mulVec_pos a
  rw [star_trivial, ← mulVec_mulVec, dotProduct_mulVec, b, zero_dotProduct] at this
  exact this.false
theorem aux_eq_lem_9399 {ι : Type} [Finite ι] {ν : ι → ℤ} (h : ∀ p q, ν p - ν q ≤ 1) : ∃ k, ∀ p, ν p = k ∨ ν p = k + 1 := by
  cases isEmpty_or_nonempty ι
  · exact ⟨0, isEmptyElim⟩
  · obtain ⟨q, a⟩ := Finite.exists_min ν
    exact ⟨ν q, fun p => by have := a p; have := h p q; omega⟩
theorem aux_eq_lem_13155 (φ : ℂ →ₗ[E] ℂ) {κ : Type} [Fintype κ] {a : κ → ℂ} (h : ∀ k, a k ∈ E) (x : κ → ℂ) :
    φ (∑ k, a k * x k) = ∑ k, a k * φ (x k) :=
  (map_sum φ _ _).trans (Finset.sum_congr rfl fun k _ => φ.map_smul ⟨_, h k⟩ _)
theorem aux_eq_lem_3564 (φ : ℂ →ₗ[E] ℂ) {y : aux_sym_3583 n ℂ} (h : ∀ k, y k ∈ E) (x : aux_sym_3583 n ℂ) : φ ∘ (ad L ℂ y *ᵥ x) = ad L ℂ y *ᵥ φ ∘ x :=
  funext fun i => aux_eq_lem_13155 φ (fun j => by
    rw [ad, Matrix.sum_apply]; exact sum_mem fun k _ => mul_mem (h k) (intCast_mem E _)) x
theorem sum_prod_eq_of_finset_lem {ι : Type} [DecidableEq ι] (s : Finset ι) (a : ι → ℤ) : ∏ i ∈ s, (-1 : ℝ) ^ a i = (-1) ^ ∑ i ∈ s, a i := by
  induction s using Finset.induction with
  | empty => simp
  | insert i s m ih => rw [Finset.prod_insert m, Finset.sum_insert m, ih, zpow_add₀ (by norm_num)]

namespace aux_sym_4373
variable (P : AuxNs2409 L J E A ⊤)
include P
theorem gen (W : Submodule ℂ (aux_sym_3583 n ℂ)) (a : Lie.Sub L W) (b : ∀ (σ : ℂ ≃+* ℂ) i, σ ∘ P.e i ∈ W) (x) : x ∈ W :=
  P.gen.2 ⟨a, b⟩ (aux_sym_4674.2 fun _ => trivial)
theorem aux_sym_9789 (cm : aux_sym_3590 E) (i) : P.c i ∈ E := by
  obtain ⟨k, a⟩ := Function.ne_iff.1 (P.mem i).1
  have b : star (P.e i k) = P.c i * P.f i k := congrFun (P.mem i).2.2 k
  rw [eq_div_of_mul_eq (right_ne_zero_of_mul (b ▸ star_ne_zero.2 a)) b.symm]
  exact div_mem (cm.2.2 starRingAut _ ((P.mem i).2.1 k).1).1 ((P.mem i).2.1 k).2
theorem aux_sym_3644 (cm : aux_sym_3590 E) (σ : ℂ ≃+* ℂ) (i) : star (σ ∘ P.e i) = σ (P.c i) • σ ∘ P.f i := by
  rw [← aux_sym_3502, ← (P.mem i).2.2]
  exact funext fun k => (cm.2.2 σ _ ((P.mem i).2.1 k).1).2.symm
theorem aux_sym_1168 (cm : aux_sym_3590 E) (σ : ℂ ≃+* ℂ) : (∀ i, σ (P.c i) ≠ 0 ∧ star (σ (P.c i)) = σ (P.c i) ∧
    linearMapComplexDef_34 L (σ ∘ P.f i) = (σ (P.c i))⁻¹ • σ ∘ P.e i) ∧ AuxNs297 (L := G L) A (fun i => σ ∘ P.e i) fun i => σ ∘ P.f i :=
  aux_lem_29 (linearMapComplexDef_34 L) aux_sym_5353 aux_eq_lem_9080 (aux_sym_3644 P cm σ) P.aux_sym_1814.1.two (U.aux_sym_4373.aux_sym_82 P σ) (fun i j => by
    have := congrArg (σ ∘ ·) (P.rel i j).1
    simp only [aux_sym_1028, complex_eq_lem_65] at this
    exact this.trans (funext fun k => map_zsmul σ _ _)) fun i j d =>
    (complex_eq_lem_65 σ _ _).symm.trans ((congrArg (σ ∘ ·) ((P.rel i j).2 d)).trans (aux_decl_149 σ))
theorem aux_sym_106 (cm : aux_sym_3590 E) (σ : ℂ ≃+* ℂ) (i) : ad L ℂ (aux_sym_135 J) *ᵥ σ ∘ P.f i = -(I * P.μ σ i) • σ ∘ P.f i :=
  eq_of_complex_lem_404 (linearMapComplexDef_34 L) aux_sym_5353 (aux_sym_3644 P cm σ) (aux_sym_1168 P cm σ).1 (aux_eq_lem_8564 J) (by simp) (P.aux_sym_4448 σ i)
variable (aux_sym_5952 : J ∈ aux_sym_8060 L) (cm : aux_sym_3590 E)
include aux_sym_5952 cm
theorem top (x : G L) : ∃ y ∈ aux_sym_251 (L := G L) P.e P.f, x - y ∈ aux_sym_7755 (L := G L) P.e P.f := by
  have : LieAlgebra.IsKilling ℂ (G L) := aux_lem_29580 L ℂ aux_sym_5952
  have k := P.aux_sym_407 (aux_sym_251 (L := G L) P.e P.f).toSubmodule (fun x a y b => LieSubalgebra.lie_mem (L := G L) _ a b) (aux_sym (L := G L))
  refine aux_lem_29753 (L := G L) (gen P (aux_sym_251 (L := G L) P.e P.f).normalizer.toSubmodule (fun x a y b => LieSubalgebra.lie_mem (L := G L) _ a b) fun σ i =>
    aux_sym_2804 (L := G L) fun j => ⟨k σ i j, ?_⟩) x
  have s := (aux_sym_1168 P cm (RingEquiv.refl ℂ)).1
  have := aux_mem_lem_691 (linearMapComplexDef_34 L) aux_sym_5353 (fun i => (P.mem i).2.2) s (k (σ.trans starRingAut) i j)
  replace this : ad L ℂ (star (star (σ ∘ P.e i))) *ᵥ star (P.e j) ∈ (aux_sym_251 (L := G L) P.e P.f).toSubmodule := (aux_sym_5353 _ _ ▸ this :)
  rw [star_star, (P.mem j).2.2, mulVec_smul] at this
  exact (Submodule.smul_mem_iff _ (s j).1).1 this
theorem aux_sym_178 (σ : ℂ ≃+* ℂ) (i) : 0 < (-(σ (P.c i)).re)⁻¹ * (-1) ^ P.μ σ i := by
  have q : (-(aux_sym_9261 L ℝ * (1 + (2 : ℝ) • ad L ℝ J ^ 2))).map ofReal = -(aux_sym_9261 L ℂ * (1 + (2 : ℂ) • ad L ℂ (aux_sym_135 J) ^ 2)) := by
    rw [complex_eq_lem_278, complex_eq_lem_106, two_smul, two_smul]
    change ofRealHom.mapMatrix _ = -(ofRealHom.mapMatrix _ * (1 + (ofRealHom.mapMatrix _ ^ 2 + ofRealHom.mapMatrix _ ^ 2)))
    simp only [map_neg, map_mul, map_add, map_one, map_pow]
  have a := aux_sym_6061 (linearMapComplexDef_34 L) aux_sym_5353 (aux_sym_3644 P cm σ) (aux_sym_1168 P cm σ).1 (aux_sym_1168 P cm σ).2 P.aux_sym_1814.1.two (U.aux_sym_4373.aux_sym_82 P σ) (aux_eq_lem_8564 J) (killingForm ℂ (G L))
    (LieModule.traceForm_apply_lie_apply ℂ _ _) (fun (y : aux_sym_3583 n ℂ) d => by
      have := (q ▸ aux_sym_5219 aux_sym_5952.2).dotProduct_mulVec_pos d
      rw [neg_mulVec, dotProduct_neg, ← mulVec_mulVec, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec] at this
      exact this.trans_eq (congrArg _ (aux_lem_22468 L ℂ _ _).symm)) (P.aux_sym_4448 σ i)
  have b := congrArg (· *ᵥ σ ∘ P.e i) (complex_eq_lem_155 aux_sym_5952)
  simp only [pow_three, ← mulVec_mulVec, show ad L ℂ (aux_sym_135 J) *ᵥ _ = _ from P.aux_sym_4448 σ i, mulVec_smul, neg_mulVec, smul_smul,
    ← neg_smul] at b
  have d : ((P.μ σ i * ((P.μ σ i - 1) * (P.μ σ i + 1)) : ℤ) : ℂ) = 0 := by
    push_cast
    linear_combination I * smul_left_injective ℂ (U.aux_sym_4373.aux_sym_82 P σ i) b - ((P.μ σ i : ℂ) ^ 3 * (I * I - 1) + P.μ σ i) * I_mul_I
  have := (pos_iff.1 a).1
  simp only [Int.cast_eq_zero, mul_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg] at d
  rcases d with d | d | d <;> rw [d] at this ⊢ <;> norm_num at this ⊢ <;> simpa using this
end aux_sym_4373

theorem mem_of_matrix_linear_map_lem {κ : Type} [Fintype κ] {e f : Fin r → aux_sym_3583 n ℂ} (ρ : aux_sym_3583 n ℂ →ₗ[ℂ] Matrix κ κ ℂ)
    (lie : ∀ x y, ρ (ad L ℂ x *ᵥ y) = ρ x * ρ y - ρ y * ρ x)
    (m : ∀ i, (∀ k, e i k ∈ E ∧ f i k ∈ E) ∧ (∀ p q, ρ (e i) p q ∈ E) ∧ ∀ p q, ρ (f i) p q ∈ E)
    (z : ∀ x, (∀ i, ad L ℂ x *ᵥ e i = 0 ∧ ad L ℂ x *ᵥ f i = 0) → ρ x = 0)
    (top : ∀ x : G L, ∃ y ∈ aux_sym_251 (L := G L) e f, x - y ∈ aux_sym_7755 (L := G L) e f) (l p q) : ρ (Pi.single l 1) p q ∈ E := by
  let W : Submodule ℂ (aux_sym_3583 n ℂ) := ⟨⟨⟨{x | ∀ φ : ℂ →ₗ[E] ℂ, ρ (φ ∘ x) = (ρ x).map φ}, fun {x y} u v φ => by
    rw [map_add, Matrix.map_add _ φ.map_add, ← u, ← v, ← map_add]; exact congrArg ρ (funext fun k => φ.map_add _ _)⟩, fun φ => by
    rw [map_zero, Matrix.map_zero _ φ.map_zero, ← ρ.map_zero]; exact congrArg ρ (funext fun k => φ.map_zero)⟩, fun c x u φ => by
    rw [map_smul]; exact u (φ ∘ₗ LinearMap.mul E ℂ c)⟩
  have k : ∀ y : aux_sym_3583 n ℂ, (∀ k, y k ∈ E) → (∀ p q, ρ y p q ∈ E) → y ∈ W ∧ ∀ x ∈ W, ad L ℂ y *ᵥ x ∈ W := fun y b c => by
    have u : ∀ φ : ℂ →ₗ[E] ℂ, ∀ v ∈ E, φ v = φ 1 * v := fun φ v m => by
      simpa [mul_comm] using aux_eq_lem_13155 φ (κ := Unit) (fun _ => m) 1
    refine ⟨fun φ => ((congrArg ρ (funext fun k => u φ _ (b k))).trans (ρ.map_smul (φ 1) y)).trans
      (Matrix.ext fun p q => (u φ _ (c p q)).symm), fun x m φ => ?_⟩
    rw [aux_eq_lem_3564 φ b, lie, m, lie]
    ext p q
    simp only [Matrix.sub_apply, map_apply, map_sub, mul_apply, mul_comm (ρ x _ _), mul_comm (φ _), aux_eq_lem_13155 φ (c p),
      aux_eq_lem_13155 φ fun k => c k q]
  have aux_sym_5336 := fun i => k _ (fun l => ((m i).1 l).1) (m i).2.1
  have aux_sym_5555 := fun i => k _ (fun l => ((m i).1 l).2) (m i).2.2
  obtain ⟨φ, hφ⟩ := (Algebra.linearMap E ℂ).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 Subtype.val_injective)
  have := all (L := G L) top W (fun (x : aux_sym_3583 n ℂ) a φ => by
    have u : ∀ y : aux_sym_3583 n ℂ, (∀ k, y k ∈ E) → ad L ℂ x *ᵥ y = 0 → ad L ℂ (φ ∘ x) *ᵥ y = 0 := fun y b c => by
      rw [aux_eq_lem_10312, neg_eq_zero] at c ⊢
      rw [← aux_eq_lem_3564 φ b, c]; exact funext fun _ => φ.map_zero
    rw [z x a, Matrix.map_zero _ φ.map_zero]
    exact z _ fun i => ⟨u _ (fun l => ((m i).1 l).1) (a i).1, u _ (fun l => ((m i).1 l).2) (a i).2⟩)
    (fun i => ⟨(aux_sym_5336 i).1, (aux_sym_5555 i).1⟩) (fun i x a => ⟨(aux_sym_5336 i).2 x a, (aux_sym_5555 i).2 x a⟩) (Pi.single l 1 : aux_sym_3583 n ℂ) (Algebra.linearMap E ℂ ∘ₗ φ)
  have aux_sym_1323 : (Algebra.linearMap E ℂ ∘ₗ φ) ∘ (Pi.single l 1 : aux_sym_3583 n ℂ) = (Pi.single l 1 : aux_sym_3583 n ℂ) := funext fun j => by
    rw [Function.comp, Pi.single_apply]; split_ifs
    exacts [congrArg Subtype.val (LinearMap.congr_fun hφ 1), map_zero _]
  exact Set.mem_of_eq_of_mem (congrFun₂ ((congrArg ρ aux_sym_1323).symm.trans this) p q) (φ _).2

attribute [local instance 100] LieRing.ofAssociativeRing in
theorem rep (P : AuxNs2409 L J E A ⊤) (aux_sym_5952 : J ∈ aux_sym_8060 L) (cm : aux_sym_3590 E) (aux_sym_1303 : Ab A (Set.range P.μ)) :
    ∃ s : Finset (Fin r → ℤ), s.Nonempty ∧ Nonempty (aux_sym_96 L J E s) := by
  have : LieAlgebra.IsKilling ℂ (G L) := aux_lem_29580 L ℂ aux_sym_5952
  obtain ⟨ϖ, ⟨aux_sym_6643, w⟩, aux_sym_8248⟩ := aux_sym_1303
  have d := det_ne_zero_lem_42 P.aux_sym_1814.1
  have t := P.aux_sym_1814.1.two
  obtain ⟨s, a, aux_sym_8801, aux_sym_2926⟩ := aux_lem_23118 d w
  have r' := aux_lem_9844 t P.aux_sym_1814.1.neg aux_sym_8801 aux_sym_2926
  have top := aux_sym_4373.top P aux_sym_5952 cm
  obtain ⟨sf, aux_sym_1168⟩ : _ ∧ AuxNs297 (L := G L) A P.e P.f := aux_sym_4373.aux_sym_1168 P cm (RingEquiv.refl ℂ)
  have ne := fun i => (P.mem i).1
  obtain ⟨ρ, lie, val, z⟩ := aux_sym_1168.matrix_linear_map_eq_zero_of_det_lem d t ne r' aux_eq_lem_1928 top
  have o := (a 0).2 .z
  have ne' : ∀ i, aux_sym_9407 s i ≠ 0 := fun i => (P.aux_sym_1814.1.con {i | aux_sym_9407 s i ≠ 0} ((Function.ne_iff.1 aux_sym_6643).imp fun i b q => b (by
      simpa [q] using (congrFun₂ (complex_eq_lem_700 t aux_sym_8801 aux_sym_2926 i) ⟨0, o⟩ ⟨0, o⟩).symm)) fun i b j c q => b (by
      have := r'.he i j
      rw [q, zero_lie, zero_lie, ← Int.cast_smul_eq_zsmul ℂ] at this
      exact (smul_eq_zero.1 this.symm).resolve_left (Int.cast_ne_zero.2 c))).ge trivial
  have aux_sym_6829 : ∀ i p q, aux_sym_9407 s i p q ∈ E := fun i p q => by rw [aux_sym_9407, of_apply]; split_ifs; exacts [one_mem _, zero_mem _]
  refine ⟨s, ⟨0, o⟩, ⟨⟨ρ, _, lie, aux_sym_1558 (L := G L) top lie val z, mem_of_matrix_linear_map_lem ρ lie (fun i => ⟨(P.mem i).2.1, fun p q =>
    Set.mem_of_eq_of_mem (congrFun₂ (val i).1 p q) (aux_sym_6829 i p q), fun p q => 
    Set.mem_of_eq_of_mem (congrFun₂ (val i).2 p q) (aux_sym_6829 i q p)⟩) z top, fun p => ⟨prod_mem fun i _ => zpow_mem
    (inv_mem (neg_mem (aux_sym_4373.aux_sym_9789 P cm i))) _, ?_⟩, aux_sym_3752 (linearMapComplexDef_34 L) aux_sym_5353 aux_eq_lem_9080 (fun i => (P.mem i).2.2) top lie val z sf,
    fun x b => aux_eq_zero_lem_300 aux_sym_5952 (ext_of_mulVec_single fun l => (aux_sym_4373.gen P (LinearMap.ker (ad L ℂ x).mulVecLin) (fun x u y v => ?_)
      (fun σ i => ?_) _).trans (zero_mulVec _).symm), fun σ => ?_⟩⟩⟩
  · simp only [star_prod, star_zpow₀, star_inv₀, star_neg, show ∀ i, star (P.c i) = P.c i from fun i => (sf i).2.1]
  · rw [LinearMap.mem_ker, mulVecLin_apply] at u v ⊢
    rw [aux_sym_1028, aux_sym_211, u, v, aux_eq_zero_lem_1359, zero_mulVec, mulVec_zero, add_zero]
  · have : σ ∘ (ad L ℂ (σ.symm ∘ x) *ᵥ P.e i) = σ ∘ (0 : aux_sym_3583 n ℂ) := congrArg (fun w : aux_sym_3583 n ℂ => σ ∘ w)
      (aux_decl_255 (L := G L) top lie val aux_sym_1168 r' d t ne ne' (b σ.symm) i).1
    rwa [complex_eq_lem_65, aux_eq_lem_7625, aux_decl_149] at this
  obtain ⟨q, hq⟩ := aux_decl_431 (L := G L) (x := σ.symm ∘ aux_sym_135 J) lie val z aux_sym_1168 d (complex_eq_lem_700 t aux_sym_8801 aux_sym_2926) (γ := σ.symm I) (μ := P.μ σ) fun i =>
    ⟨(complex_eq_lem_194 (P.aux_sym_4448 σ i)).trans (congrArg (· • P.e i) (by rw [map_mul, map_intCast])),
      (complex_eq_lem_194 (aux_sym_4373.aux_sym_106 P cm σ i)).trans (congrArg (· • P.f i) (by rw [map_neg, map_mul, map_intCast]))⟩
  obtain ⟨j, hj⟩ := aux_eq_lem_9399 (ν := fun m : s => m.1 ⬝ᵥ P.μ σ) fun m m' =>
    (sub_dotProduct _ _ _).symm.trans_le (aux_sym_8248 _ ⟨σ, rfl⟩ _ _ ((a _).1 m.2) ((a _).1 m'.2))
  refine ⟨2 * q - 2 * j - 1, (-1) ^ j, fun m => 2 * j + 1 - 2 * (m.1 ⬝ᵥ P.μ σ : ℤ), zpow_ne_zero _ (by norm_num), fun m => ?_, ?_⟩
  · have u : 0 < ∏ i, ((-(σ (P.c i)).re)⁻¹ * (-1) ^ P.μ σ i) ^ m.1 i := Finset.prod_pos fun i _ => zpow_pos (aux_sym_4373.aux_sym_178 P aux_sym_5952 cm σ i) _
    have v : σ (∏ i, (-P.c i)⁻¹ ^ m.1 i) = (∏ i, (-(σ (P.c i)).re)⁻¹ ^ m.1 i : ℝ) := by
      push_cast
      simp only [map_prod, map_zpow₀, map_inv₀, map_neg, conj_eq_iff_re.1 ((aux_sym_4373.aux_sym_1168 P cm σ).1 _).2.1]
    simp only [mul_zpow, Finset.prod_mul_distrib, ← _root_.zpow_mul, sum_prod_eq_of_finset_lem, mul_comm (P.μ σ _)] at u
    rw [v, ofReal_re]
    rcases hj m with g | g <;> rw [show ∑ i, _ = _ from g] at u <;> simp only [g]
    · exact ⟨.inl (by ring), u.trans_eq (by ring)⟩
    · exact ⟨.inr (by push_cast; ring), u.trans_eq (by rw [zpow_add_one₀ (by norm_num)]; push_cast; ring)⟩
  · refine (congrArg (fun M : Matrix s s ℂ => (2 : ℂ) • M.map σ) hq).trans ?_
    refine (congrArg _ (diagonal_map (map_zero σ))).trans ((diagonal_smul _ _).symm.trans (congrArg diagonal (funext fun m => ?_)))
    simp only [Pi.smul_apply, smul_eq_mul, map_mul, map_sub, map_ratCast, map_intCast, RingEquiv.apply_symm_apply]
    push_cast; ring
end aux_sym_6671.LT.M
