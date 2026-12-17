import Proofs.MvPolynomial.MvpolyPolyMatrix244
import Proofs.LinearMap.LinearMapEqZero2
import Proofs.Matrix.MatrixFinrankSubmodule53
import Proofs.IntermediateField.IntermediateFieldPolyMatrix30
import Proofs.IntermediateField.IntermediateFieldPolyMatrix37
import Proofs.Matrix.MatrixDetTrace37
import Proofs.Matrix.MatrixDetTraceEq38

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_4504.M
open Matrix aux_sym_6671.L aux_sym_6671.Lie aux_sym_6671.LT aux_sym_6671.LT.A Complex
variable {D : AuxStruct54} {𝔱 : aux_sym_5898 D.n} {x : aux_sym_3583 D.n ℂ}

theorem aux_sym_10146 (y : aux_sym_3583 D.n ℂ) : B D.L (aux_sym_135 D.y₀) (B D.L (aux_sym_135 D.y₀) (B D.L (aux_sym_135 D.y₀) y)) = -B D.L (aux_sym_135 D.y₀) y := by
  simpa only [pow_three, ← mulVec_mulVec, neg_mulVec, complex_eq_lem_416] using congrArg (· *ᵥ y) (complex_eq_lem_155 D.mem)
theorem aux_lem_30252 (s : Top.auxDef_13952 D) {W : Submodule ℂ (aux_sym_3583 D.n ℂ)} (w : Lie.Sub D.L W) (g : ∀ σ, ∀ x ∈ W, S σ x ∈ W)
    (p : ∀ y, B D.L (aux_sym_135 D.y₀) y ∈ W) (x : aux_sym_3583 D.n ℂ) : x ∈ W := by
  obtain ⟨E, q, -⟩ := s
  obtain ⟨N, s, p', le⟩ : ∃ N : Submodule ℂ (aux_sym_3583 D.n ℂ), Lie.Sub D.L N ∧ (∀ y, B D.L (aux_sym_135 D.y₀) y ∈ N) ∧
      ∀ W, Lie.Sub D.L W → (∀ y, B D.L (aux_sym_135 D.y₀) y ∈ W) → N ≤ W :=
    ⟨sInf {W | Lie.Sub D.L W ∧ ∀ y, B D.L (aux_sym_135 D.y₀) y ∈ W}, fun x a y b => Submodule.mem_sInf.2 fun W h =>
      h.1 x (Submodule.mem_sInf.1 a W h) y (Submodule.mem_sInf.1 b W h), fun y => Submodule.mem_sInf.2 fun W h => h.2 y,
      fun W a b => sInf_le ⟨a, b⟩⟩
  have i : ∀ y ∈ N, ∀ x, B D.L y x ∈ N := fun y m x => by
    have k : B D.L (x + B D.L (aux_sym_135 D.y₀) (B D.L (aux_sym_135 D.y₀) x)) y ∈ N := (le _ (aux_sym_1508 s s _) (fun y => ⟨p' y,
      show B D.L _ (B D.L (aux_sym_135 D.y₀) y) ∈ N by
        rw [aux_sym_7980, aux_sym_144 _ (aux_sym_135 D.y₀), map_add (B D.L (aux_sym_135 D.y₀)) x, aux_sym_10146, add_neg_cancel, neg_zero, map_zero, LinearMap.zero_apply, zero_add]
        exact p' _⟩) m).2
    rw [map_add, LinearMap.add_apply] at k
    rw [aux_sym_144]
    exact neg_mem ((add_mem_cancel_right (s _ (p' _) y m)).1 k)
  have u : ⨆ j, q.U j ≤ (W.restrictScalars ℚ).comap (aux_sym_5937 D.n) := iSup_le fun j t m => by
    obtain ⟨-, aux_sym_4960, -, σ, a⟩ := q.aux_sym_7902 j
    obtain ⟨l, a⟩ := Function.ne_iff.1 a
    have all := (q.P j).aux_sym_1814.1.con {i | S σ ((q.P j).e i) ∈ N} ⟨l, (N.smul_mem_iff (mul_ne_zero I_ne_zero
      (Int.cast_ne_zero.2 a))).1 ((congrArg (· ∈ N) ((q.P j).aux_sym_4448 σ l)).mp (p' _))⟩ fun l a k z => by
        have e : B D.L (B D.L ((q.P j).e l) ((q.P j).f l)) ((q.P j).e k) = _ := ((q.P j).rel k l).1
        have := i _ (i _ a (S σ ((q.P j).f l))) (S σ ((q.P j).e k))
        rw [← aux_eq_lem_8101, ← aux_eq_lem_8101, e, map_zsmul, ← Int.cast_smul_eq_zsmul ℂ] at this
        exact (N.smul_mem_iff (Int.cast_ne_zero.2 fun e => z ((congrFun₂ aux_sym_4960 l k).symm.trans e))).1 this
    refine (q.P j).gen.2 ⟨w, fun τ l => ?_⟩ (Submodule.subset_span ⟨t, m, rfl⟩)
    have := g τ _ (g σ.symm _ (le W w p (all.ge trivial : l ∈ _)))
    rwa [aux_eq_lem_4070] at this
  refine Submodule.span_le.2 ?_ ((aux_sym_4674 (U := ⊤) (y := x)).2 fun _ => trivial)
  rintro _ ⟨t, -, rfl⟩
  exact u (q.sum.1.ge (trivial : t ∈ ⊤))
theorem linear_map_of_complex_lem (x : aux_sym_3583 D.n ℂ) : Lie.Sub D.L (LinearMap.ker (B D.L x)) := fun y a z b => show B D.L x (B D.L y z) = 0 by
  rw [aux_sym_7980, a, b, map_zero, map_zero, LinearMap.zero_apply, add_zero]
theorem aux_sym_6833 (s : Top.auxDef_13952 D) : E.AuxStruct65 D := fun a h => by
  have r : ad D.L ℝ (aux_sym_8218 a) * ad D.L ℝ D.y₀ = 0 := aux_lem_10768 fun u v => by
    have := aux_sym_10665.G.exp_lem_50 (ad D.L ℝ v) (u ᵥ* ad D.L ℝ (aux_sym_8218 a)) D.y₀ 0
    have := this.unique ((hasDerivAt_const _ (0 : ℝ)).congr_of_eventuallyEq (.of_forall fun s => by
      change _ ⬝ᵥ _ = (0 : ℝ)
      rw [← dotProduct_mulVec, aux_eq_lem_10312, ← aux_sym_8511, h _ (exp_mem_lem_9 (s • v) (mem_connectedComponentIn D.mem)), neg_zero,
        dotProduct_zero]))
    rw [zero_smul, NormedSpace.exp_zero, one_mulVec, ← dotProduct_mulVec] at this
    rw [← mulVec_mulVec, aux_eq_lem_10312 D.y₀, mulVec_neg, dotProduct_neg, this, neg_zero, zero_mulVec, dotProduct_zero]
  have := aux_eq_zero_lem_300 D.mem (ext_iff_mulVec.2 fun x => (aux_lem_30252 s (linear_map_of_complex_lem (aux_sym_5937 _ a)) (fun σ x m => ?_) (fun y => ?_) x).trans
    (zero_mulVec x).symm)
  · exact funext fun i => (algebraMap ℚ ℂ).injective ((congrFun this i).trans (map_zero _).symm)
  · change B D.L _ _ = 0
    rw [← show S σ (aux_sym_5937 _ a) = _ from aux_eq_lem_2510 σ a, ← aux_eq_lem_8101, m, map_zero]
  · change ad D.L ℂ _ *ᵥ ad D.L ℂ _ *ᵥ y = 0
    rw [aux_eq_lem_16066, complex_eq_lem_106, complex_eq_lem_106, mulVec_mulVec, ← show _ = (ad D.L ℝ (aux_sym_8218 a)).map ofReal * (ad D.L ℝ D.y₀).map ofReal from
      Matrix.map_mul (f := ofRealHom), r, Matrix.map_zero _ (map_zero _), zero_mulVec]

theorem eq_of_linear_map_lem_37 {n : ℕ} (φ : ℂ →ₗ[ℚ] ℚ) (A : aux_sym_5046 n ℚ) (y : aux_sym_3583 n ℂ) : φ ∘ (A.map (algebraMap ℚ ℂ) *ᵥ y) = A *ᵥ (φ ∘ y) :=
  funext fun i => by
    simp only [mulVec, dotProduct, Function.comp_apply, map_sum, map_apply, ← Algebra.smul_def, map_smul, smul_eq_mul]
theorem aux_lem_15541 {t : aux_sym_3583 D.n ℚ} (m : t ∈ 𝔱) : aux_sym_5937 _ t ∈ aux_sym_13 𝔱 := Submodule.subset_span ⟨t, m, (aux_eq_lem_16066 t).symm⟩
theorem aux_lem_4604 {W : Submodule ℂ (aux_sym_3583 D.n ℂ)} (h : ∀ t ∈ 𝔱, aux_sym_5937 _ t ∈ W) : aux_sym_13 𝔱 ≤ W :=
  Submodule.span_le.2 fun _ ⟨t, m, e⟩ => ((aux_eq_lem_16066 t).trans e : aux_sym_5937 _ t = _) ▸ h t m
theorem aux_sym_3800 {y : aux_sym_3583 D.n ℝ} (m : y ∈ aux_sym_4713 𝔱) : aux_sym_135 y ∈ aux_sym_13 𝔱 :=
  aux_lem_3956.2 fun φ => aux_lem_33201.1 m (φ.comp (ofRealAm.toLinearMap.restrictScalars ℚ))
theorem aux_lem_5686 : Submodule.span ℂ (aux_sym_135 '' (aux_sym_4713 𝔱 : Set (aux_sym_3583 D.n ℝ))) = aux_sym_13 𝔱 :=
  le_antisymm (Submodule.span_le.2 fun _ ⟨_, m, e⟩ => e ▸ aux_sym_3800 m) (Submodule.span_mono fun _ ⟨_, m, e⟩ => ⟨_, aux_sym_7515 m, e⟩)
theorem aux_mem_lem_2743 (σ : aux_sym_5908) (m : x ∈ aux_sym_13 𝔱) : S σ x ∈ aux_sym_13 𝔱 :=
  aux_lem_3956.2 fun φ => aux_lem_3956.1 m (φ.comp σ.toRingHom.toRatAlgHom.toLinearMap)
section
variable (b : AuxNs6498.aux_sym_6058 D D.y₀ 𝔱)
include b
theorem aux_eq_zero_lem_615 : ∀ x ∈ aux_sym_13 𝔱, ∀ y ∈ aux_sym_13 𝔱, B D.L x y = 0 := fun _ a y m => aux_lem_4604 (W := LinearMap.ker ((B D.L).flip y))
  (fun t k => aux_lem_4604 (W := LinearMap.ker (B D.L (aux_sym_5937 _ t))) (fun u l => (complex_eq_lem_688 t u).symm.trans (by
    rw [(b.2.1 t).1 k u l, map_zero])) m) a
theorem aux_mem_lem_2449 (h : ∀ t ∈ 𝔱, B D.L (aux_sym_5937 _ t) (B D.L (aux_sym_5937 _ t) x) = 0) : x ∈ aux_sym_13 𝔱 := aux_lem_3956.2 fun φ => (b.2.1 _).2 fun t m => by
  have := (aux_sym_3752 (x := x) (l := 0) D.mem (t := aux_sym_8218 t) (aux_injective_lem_170 ((aux_eq_lem_7569 _ _).trans
    ((aux_eq_zero_lem_615 b _ (aux_sym_3800 b.1.2.2) _ (aux_sym_3800 (aux_sym_7515 m))).trans (funext fun _ => ofReal_zero.symm))))).2 (aux_eq_lem_16066 t ▸ h t m :)
  rw [← aux_eq_lem_16066, aux_sym_10566] at this
  rw [aux_eq_lem_10312, ← eq_of_linear_map_lem_37, this]
  exact funext fun _ => neg_eq_zero.2 (map_zero φ)
theorem eq_zero_of_complex_lem_127 (s : Top.auxDef_13952 D) (w : ∀ h ∈ aux_sym_13 𝔱, ∃ c : ℂ, B D.L h x = c • x) (n : x ∉ aux_sym_13 𝔱) (z : aux_sym_3583 D.n ℂ) :
    B D.L x (B D.L x (B D.L x z)) = 0 := by
  by_cases h : ∀ y σ, B D.L (S σ x) (B D.L (aux_sym_135 D.y₀) y) = 0
  · have m : ∀ {y}, y ∈ ⨅ σ, LinearMap.ker (B D.L (S σ x)) ↔ ∀ σ, B D.L (S σ x) y = 0 := Submodule.mem_iInf _
    exact m.1 (aux_lem_30252 s (fun y u z v => m.2 fun σ => linear_map_of_complex_lem _ y (m.1 u σ) z (m.1 v σ)) (fun σ y u => m.2 fun τ => by
      rw [← aux_eq_lem_4214 σ (S τ x), ← aux_eq_lem_8101, aux_eq_lem_10052, m.1 u, map_zero]) (fun y => m.2 (h y)) _) (.refl ℂ)
  obtain ⟨y, σ, d⟩ : ∃ y σ, B D.L (S σ x) (B D.L (aux_sym_135 D.y₀) y) ≠ 0 := by simpa only [not_forall] using h
  refine by_contra fun k => aux_ne_zero_lem_852 (σ := σ) k ?_
  rw [aux_eq_lem_8101, aux_eq_lem_8101, aux_eq_lem_8101]
  let := aux_sym_8942 D.L ℂ; let := la D.L ℂ
  have := aux_lem_29580 D.L ℂ D.mem
  let H : LieSubalgebra ℂ (aux_sym_3583 D.n ℂ) := ⟨aux_sym_13 𝔱, fun {x y} u v => (congrArg (· ∈ aux_sym_13 𝔱) (aux_eq_zero_lem_615 b x u y v)).mpr (zero_mem _)⟩
  have := aux_sym_5874 (H := H) (aux_eq_zero_lem_615 b) fun y k => aux_mem_lem_2449 b fun t m => k _ (aux_lem_15541 m)
  refine aux_sym_8728 (H := H) (fun h m => ?_) (fun m => n (aux_eq_lem_4070 σ x ▸ aux_mem_lem_2743 σ.symm m)) (aux_sym_3800 b.1.2.2) aux_sym_10146 d _
  obtain ⟨c, e⟩ := w _ (aux_mem_lem_2743 σ.symm m)
  exact ⟨σ c, show B D.L h _ = _ by rw [← eq_of_complex_lem_864, ← e, aux_eq_lem_8101, aux_eq_lem_4214]⟩
theorem aux_decl_33 : ∃ (v : Fin D.n → aux_sym_3583 D.n ℂ) (c : Fin D.n → aux_sym_5046 D.n ℤ) (T : Set (Fin D.n)), IsUnit (of v)ᵀ ∧
    (∀ i j, IsAlgebraic ℚ (v i j)) ∧ (∀ i j, B D.L (v i) (v j) = ∑ k, (c i k j : ℂ) • v k) ∧
    (∀ i ∈ T, v i ∈ aux_sym_13 𝔱 ∧ (c i).IsDiag) ∧ ∀ j, j ∈ T ↔ ∀ i ∈ T, c i j j = 0 := by
  obtain ⟨K, aux_sym_5336, aux_sym_5555⟩ : ∃ K : IntermediateField ℚ ℂ, IsAlgClosed K ∧ ∀ a ∈ K, IsAlgebraic ℚ a :=
    ⟨_, (algebraicClosure.isAlgClosure ℚ ℂ).isAlgClosed, fun _ => mem_algebraicClosure_iff.1⟩
  let ι : aux_sym_3583 D.n K →ₗ[K] aux_sym_3583 D.n ℂ := (Algebra.linearMap K ℂ).compLeft _
  have aux_sym_7635 : ∀ x y, ι (ad D.L K x *ᵥ y) = B D.L (ι x) (ι y) := fun x y =>
    ((congrArg (· *ᵥ ι y) (alg_hom_eq_lem_13 (L := D.L) (R := ℂ) x)).trans (funext fun i => ((algebraMap K ℂ).map_mulVec _ y i).symm)).symm
  have aux_sym_4725 : ∀ x, ι x = 0 → x = 0 := fun x e => funext fun i => Subtype.ext (congrFun e i)
  have aux_sym_5959 : ∀ t : aux_sym_3583 D.n ℚ, ι (fun i => (t i : K)) = aux_sym_5937 _ t := fun t => funext fun i => map_ratCast (algebraMap K ℂ) (t i)
  let := aux_sym_8942 D.L K; let := la D.L K
  have := aux_lem_29580 D.L K D.mem
  let H : LieSubalgebra K (aux_sym_3583 D.n K) := ⟨((aux_sym_13 𝔱).restrictScalars K).comap ι, fun {x y} u v =>
    show ι (ad D.L K x *ᵥ y) ∈ aux_sym_13 𝔱 by rw [aux_sym_7635, aux_eq_zero_lem_615 b _ u _ v]; exact zero_mem _⟩
  obtain ⟨v, c, T, e, t1, t2⟩ := matrix_sum_iff_of_finrank_lem (H := H) (fun x u y v => aux_sym_4725 _ ((aux_sym_7635 x y).trans (aux_eq_zero_lem_615 b _ u _ v)))
    (fun y k => aux_mem_lem_2449 b fun t m => by
      rw [← aux_sym_5959, ← aux_sym_7635, ← aux_sym_7635, show ad D.L K _ *ᵥ ad D.L K _ *ᵥ y = 0 from k _ (show ι _ ∈ aux_sym_13 𝔱 from aux_sym_5959 t ▸ aux_lem_15541 m), map_zero])
    (Module.finrank_fin_fun K)
  refine ⟨fun i => ι (v i), c, T, (algebraMap K ℂ).mapMatrix.isUnit_map (a := (of v)ᵀ) (mulVec_surjective_iff_isUnit.1 fun y =>
    ⟨v.repr y, by rw [mulVec_transpose, vecMul_eq_sum]; exact v.sum_repr y⟩), fun i j => aux_sym_5555 _ (v i j).2, fun i j => ?_, t1, t2⟩
  rw [← aux_sym_7635, show ad D.L K (v i) *ᵥ v j = _ from e i j]
  simp only [map_sum, Int.cast_smul_eq_zsmul, map_zsmul]
end

section
variable {n : ℕ} {L L₀ : MatrixSumStruct n} {P : aux_sym_5046 n ℂ} (u : IsUnit P)
theorem aux_lem_1323 : Function.Injective (Int.castRingHom ℂ).mapMatrix (α := aux_sym_5046 n ℤ) := Matrix.map_injective Int.cast_injective
theorem aux_eq_lem_6785 (R : Type) [CommRing R] (i : Fin n) : ad L R (Pi.single i 1) = (Int.castRingHom R).mapMatrix (L.c i) :=
  (Fintype.linearCombination_apply_single R _ i 1).trans (one_smul _ _)
include u
theorem complex_eq_lem_236 {c : Fin n → aux_sym_5046 n ℤ} (h : ∀ i, P * (Int.castRingHom ℂ).mapMatrix (c i) = ad L ℂ (Pᵀ i) * P) :
    ∃ L₀ : MatrixSumStruct n, L₀.c = c ∧ ∀ x, P * ad L₀ ℂ x = ad L ℂ (P *ᵥ x) * P := by
  have l : ∀ x : aux_sym_3583 n ℂ, P * ∑ i, x i • (Int.castRingHom ℂ).mapMatrix (c i) = ad L ℂ (P *ᵥ x) * P := fun x => by
    rw [show P *ᵥ x = ∑ i, x i • Pᵀ i by rw [← vecMul_transpose, vecMul_eq_sum], sum_eq_of_finset_lem_161, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by rw [mul_smul_comm, h, aux_sym_8511, smul_mul_assoc]
  have k : ∀ i j, P *ᵥ (fun k => (c i k j : ℂ)) = ad L ℂ (Pᵀ i) *ᵥ Pᵀ j := fun i j => funext fun k => congrFun₂ (h i) k j
  refine ⟨⟨c, fun i j k' => Int.cast_injective (α := ℂ) ?_, fun i j => aux_lem_1323 (u.mul_left_cancel ?_)⟩, rfl, l⟩
  · have := mulVec_injective_iff_isUnit.2 u ((k i j).trans ((aux_eq_lem_10312 _ _).trans
      ((congrArg (-·) (k j i).symm).trans (mulVec_neg _ _).symm)))
    exact (congrFun this k').trans (Int.cast_neg _).symm
  · have := l fun k => c i k j
    simp only [Int.cast_smul_eq_zsmul] at this
    simp only [map_sum, map_zsmul, this, k, aux_eq_lem_5927, map_sub, map_mul, mul_sub, sub_mul, ← mul_assoc, h]
    simp only [mul_assoc, h]
theorem complex_eq_lem_457 (h : ∀ x, P * ad L₀ ℂ x = ad L ℂ (P *ᵥ x) * P) : aux_sym_9261 L₀ ℂ = Pᵀ * aux_sym_9261 L ℂ * P := aux_lem_10768 fun x y => by
  obtain ⟨Q, e⟩ := u.exists_right_inv
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec x Pᵀ, vecMul_transpose, trace_eq_lem_82, trace_eq_lem_82, ← mul_one (ad L ℂ _ * _), ← e,
    ← mul_assoc, mul_assoc _ _ P, ← h, ← mul_assoc, ← h, trace_mul_comm _ Q, ← mul_assoc, ← mul_assoc, mul_eq_one_comm.1 e, one_mul]
end

theorem aux_sym_8571 : auxDef_13442 := fun D 𝔱 s b => ⟨aux_sym_6833 s, by
  obtain ⟨v, c, T, u, al, e, t1, t2⟩ := aux_decl_33 b
  have p : ∀ x, (of v)ᵀ *ᵥ x = ∑ j, x j • v j := fun x => by rw [mulVec_transpose, vecMul_eq_sum]; rfl
  obtain ⟨L₀, rfl, l⟩ := complex_eq_lem_236 (L := D.L) u (c := c) fun i => Matrix.ext fun k j => congrFun ((p _).trans (e i j).symm) k
  have p1 : ∀ i, (of v)ᵀ *ᵥ Pi.single i 1 = v i := fun i => mulVec_single_one _ i
  replace al : ∀ i j, IsAlgebraic ℚ ((of v)ᵀ i j) := fun i j => al j i
  generalize (of v)ᵀ = P at u p l p1 al
  have aux_sym_1028 : ∀ x y, P *ᵥ ad L₀ ℂ x *ᵥ y = B D.L (P *ᵥ x) (P *ᵥ y) := fun x y => by rw [complex_eq_lem_416, mulVec_mulVec, mulVec_mulVec, l]
  have inj : ∀ x, P *ᵥ x = 0 → x = 0 := fun x z => mulVec_injective_iff_isUnit.2 u (z.trans (mulVec_zero P).symm)
  have ev : ∀ i ∈ T, ∀ j, B D.L (v i) (v j) = (L₀.c i j j : ℂ) • v j := fun i m j => (e i j).trans
    (Finset.sum_eq_single j (fun k _ d => by rw [(t1 i m).2 d, Int.cast_zero, zero_smul]) fun d => (d (Finset.mem_univ j)).elim)
  have sup : ∀ x, P *ᵥ x ∈ aux_sym_13 𝔱 → ∀ j ∉ T, x j = 0 := fun x m j n => by_contra fun d => n ((t2 j).2 fun i k => by
    have := congrFun (inj (fun j => x j * L₀.c i j j) (by
      rw [← aux_eq_zero_lem_615 b _ (t1 i k).1 _ m, p, p, map_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [map_smul, ev i k, mul_smul])) j
    exact Int.cast_eq_zero.1 ((mul_eq_zero.1 this).resolve_left d))
  obtain ⟨r, H, rfl, st⟩ := aux_sym_5566.aux_lem_20429 _ L₀ ⟨T, fun i m => (t1 i m).2, t2⟩ (fun z => by
    have d := ((isUnit_iff_isUnit_det P).1 u).ne_zero
    have := (algebraMap ℚ ℂ).map_det (aux_sym_9261 L₀ ℚ)
    rw [z, map_zero, show (algebraMap ℚ ℂ).mapMatrix (aux_sym_9261 L₀ ℚ) = aux_sym_9261 L₀ ℂ from Matrix.ext fun _ _ => map_intCast (algebraMap ℚ ℂ) _,
      complex_eq_lem_457 u l, det_mul, det_mul, det_transpose] at this
    exact mul_ne_zero (mul_ne_zero d (det_ne_zero_lem_7 D.mem)) d this.symm) fun j => (em (j ∈ T)).imp (fun m => (t1 j m).2) fun n =>
      aux_lem_1323 (ext_iff_mulVec.2 fun z => by
        rw [map_pow, map_zero, zero_mulVec, ← aux_eq_lem_6785, pow_three, ← mulVec_mulVec, ← mulVec_mulVec]
        refine inj _ ?_
        rw [aux_sym_1028, aux_sym_1028, aux_sym_1028, p1]
        refine eq_zero_of_complex_lem_127 b s (fun h m => ?_) (fun m => by simpa using sup (Pi.single j 1) (p1 j ▸ m) j n) _
        obtain ⟨x, rfl⟩ := mulVec_surjective_iff_isUnit.2 u h
        refine ⟨∑ i, x i * L₀.c i j j, ?_⟩
        rw [p, map_sum, LinearMap.sum_apply, Finset.sum_smul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_smul, LinearMap.smul_apply, mul_smul]
        exact (em (i ∈ T)).elim (fun k => by rw [ev i k]) fun k => by rw [sup x m i k, zero_smul, zero_smul])
  refine ⟨r, H, P, st, u, al, l, fun x m => ?_⟩
  rw [aux_lem_5686, p]
  refine sum_mem fun j _ => (eq_or_ne (H.wt j) 0).elim (fun z => Submodule.smul_mem _ _ (t1 j ((t2 j).2 fun i _ => ?_)).1)
    fun n => by rw [m j n, zero_smul]; exact zero_mem _
  have a := H.L.alt i j j
  obtain rfl | d := eq_or_ne j i
  · omega
  obtain ⟨t, e⟩ := Submodule.mem_span_singleton.1 (H.aux_sym_5874 j i z)
  have := congrFun e j
  rw [aux_eq_lem_6785, mulVec_single_one, Pi.smul_apply, Pi.single_eq_of_ne d, smul_zero] at this
  exact a.trans (neg_eq_zero.2 this.symm)⟩

end aux_sym_6671.aux_sym_4504.M
