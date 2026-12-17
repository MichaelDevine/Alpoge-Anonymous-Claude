import Proofs.IntermediateField.IntermediateFieldMatrixSubmodule15
import Proofs.Galois.GaloisNumberFieldValuation8
import Proofs.IntermediateField.IntermediateFieldMatrixSubmoduleEqZero2
import Proofs.Matrix.MatrixDetFinrankNonempty

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace aux_sym_6671.LT.A.K
open Matrix aux_sym_6671.L aux_sym_6671.Lie Complex Module
open aux_sym_6671.aux_sym_2639 (aux_sym_6650 wt aux_decl_371 aux_sym_9307 AuxNs3201 aux_sym_2728 AuxNs85 linearMapPrimeDef)
variable {n : ℕ} {L : MatrixSumStruct n} {J : aux_sym_3583 n ℝ}

section
variable {K K' : Type} [Field K] [Field K'] (τ : K ≃+* K') {U V : aux_sym_6650 n K} {a h x y : aux_sym_3583 n K}
def aux_sym_8053 : aux_sym_3583 n K →ₛₗ[τ.toRingHom] aux_sym_3583 n K' :=
  ⟨⟨fun x => τ ∘ x, fun _ _ => funext fun _ => map_add τ _ _⟩, fun _ _ => funext fun _ => map_mul τ _ _⟩
theorem aux_eq_lem_13583 (x : aux_sym_3583 n K) : aux_sym_8053 τ.symm (aux_sym_8053 τ x) = x := funext fun _ => τ.symm_apply_apply _
theorem aux_eq_lem_13731 (x : aux_sym_3583 n K') : aux_sym_8053 τ (aux_sym_8053 τ.symm x) = x := funext fun _ => τ.apply_symm_apply _
theorem aux_surjective_lem_34 : Function.Surjective (aux_sym_8053 (n := n) τ) := fun x => ⟨_, aux_eq_lem_13731 τ x⟩
theorem aux_iff_lem_1182 : aux_sym_8053 τ x = 0 ↔ x = 0 := ⟨fun e => by rw [← aux_eq_lem_13583 τ x, e, map_zero], fun e => by rw [e, map_zero]⟩
theorem aux_eq_lem_14537 (M : aux_sym_5046 n K) (x : aux_sym_3583 n K) : aux_sym_8053 τ (M *ᵥ x) = M.map τ *ᵥ aux_sym_8053 τ x := funext fun i =>
  show τ ((M *ᵥ x) i) = (M.map τ *ᵥ τ ∘ x) i by simp [mulVec, dotProduct]
theorem aux_eq_lem_532 (x : aux_sym_3583 n K) : ad L K' (aux_sym_8053 τ x) = (ad L K x).map τ := Matrix.ext fun i j =>
  show ad L K' (τ ∘ x) i j = _ by simp [ad, Matrix.sum_apply]
theorem aux_eq_lem_7436 (x y : aux_sym_3583 n K) : ad L K' (aux_sym_8053 τ x) *ᵥ aux_sym_8053 τ y = aux_sym_8053 τ (ad L K x *ᵥ y) := by rw [aux_eq_lem_14537, aux_eq_lem_532]
theorem aux_eq_lem_8822 (x y : aux_sym_3583 n K) : aux_sym_5781 L (aux_sym_8053 τ x) (aux_sym_8053 τ y) = τ (aux_sym_5781 L x y) :=
  show (τ ∘ x) ⬝ᵥ aux_sym_9261 L K' *ᵥ (τ ∘ y) = τ (x ⬝ᵥ aux_sym_9261 L K *ᵥ y) by simp [aux_sym_9261, mulVec, dotProduct]
theorem aux_mem_lem_1838 (m : x ∈ aux_decl_371 L h) : aux_sym_8053 τ x ∈ aux_decl_371 L (aux_sym_8053 τ h) := Submodule.mem_comap.1 (aux_lem_12049 _ (fun i _ v e => Submodule.mem_comap.2
  (aux_lem_1662.2 (aux_mem_lem_1143 (i := i) trivial (by rw [aux_eq_lem_7436, e, Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul, map_zsmul])))) (aux_lem_1662.1 m))
theorem aux_iff_lem_725 : aux_sym_8053 τ x ∈ aux_decl_371 L (aux_sym_8053 τ h) ↔ x ∈ aux_decl_371 L h := ⟨fun m => by simpa only [aux_eq_lem_13583] using aux_mem_lem_1838 τ.symm m, aux_mem_lem_1838 τ⟩
theorem AuxNs2139.map (e : AuxNs2139 L x y) : AuxNs2139 L (aux_sym_8053 τ x) (aux_sym_8053 τ y) := fun m ρ k => by
  obtain ⟨φ, f⟩ : ∃ φ : aux_sym_3583 n K →ₗ[K] aux_sym_5046 m K, ∀ v, φ v = τ.symm.toRingHom.mapMatrix (ρ (aux_sym_8053 τ v)) :=
    ⟨⟨⟨fun v => τ.symm.toRingHom.mapMatrix (ρ (aux_sym_8053 τ v)), fun u v => by simp only [map_add]⟩, fun c v => Matrix.ext fun i j =>
      show τ.symm (ρ (aux_sym_8053 τ (c • v)) i j) = c * τ.symm (ρ (aux_sym_8053 τ v) i j) by
        rw [map_smulₛₗ, map_smul]; exact (map_mul τ.symm _ _).trans (congrArg (· * _) (τ.symm_apply_apply c))⟩, fun _ => rfl⟩
  have := e m φ fun u v => by rw [f, f, f, aux_sym_1028, ← aux_eq_lem_7436, ← aux_sym_1028, k, map_sub, map_mul, map_mul]
  rw [f, f, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply, charpoly_map, charpoly_map] at this
  exact Polynomial.map_injective _ τ.symm.injective this
variable (L U V a) in
structure aux_sym_3755 (ε : aux_sym_5046 n K) : Prop where
  pr : ∀ x, ε *ᵥ x ∈ U ∧ (x ∈ U → ε *ᵥ x = x) ∧ ∀ y, ε *ᵥ ad L K x *ᵥ y = ad L K x *ᵥ ε *ᵥ y
  min : ∀ W : aux_sym_6650 n K, (∀ x y, y ∈ W → ad L K x *ᵥ y ∈ W) → ∀ w, w ∈ W → w ∈ U → w = 0 ∨ ∀ x, x ∈ U → x ∈ W
  le : (∀ x, x ∈ V → x ∈ U) ∧ (¬ ∀ x, x ∈ U → x ∈ V) ∧ a ∈ U ∧ ∀ x y, x ∈ V → y ∈ V → ad L K x *ᵥ y ∈ V
  nd : ∀ x, x ∈ V → (∀ y, y ∈ V → aux_sym_5781 L x y = 0) → x = 0
  aux_sym_1303 : ∀ x, (ad L K a *ᵥ ad L K a *ᵥ x = 0 → ad L K a *ᵥ x = 0) ∧
    ∀ y, x ∈ U → ad L K a *ᵥ x = 0 → ad L K a *ᵥ y = 0 → ad L K x *ᵥ y = 0
  aux_sym_4537 : ∀ x, x ∈ V → (∀ y, y ∈ V → ad L K a *ᵥ y = 0 → ad L K x *ᵥ y = 0) → ad L K a *ᵥ x = 0
  sp : ∀ W : aux_sym_6650 n K, (∀ s, s ∈ V → ad L K a *ᵥ s = 0 → (∀ v, v ∈ aux_decl_371 L s) → s ∈ W) → ∀ x, x ∈ V → ad L K a *ᵥ x = 0 → x ∈ W
theorem aux_sym_3755.map {ε : aux_sym_5046 n K} (p : aux_sym_3755 L U V a ε) : aux_sym_3755 L (U.comap (aux_sym_8053 τ.symm)) (V.comap (aux_sym_8053 τ.symm)) (aux_sym_8053 τ a) (ε.map τ) := by
  refine ⟨?_, fun W => ?_, ?_, ?_, ?_, ?_, fun W => ?_⟩ <;>
    simp only [(aux_surjective_lem_34 τ).forall, Submodule.mem_comap, aux_eq_lem_7436, ← aux_eq_lem_14537 τ ε, aux_eq_lem_13583, aux_iff_lem_1182, aux_eq_lem_8822, aux_iff_lem_725, map_eq_zero]
  exacts [fun x => ⟨(p.pr x).1, fun m => congrArg _ ((p.pr x).2.1 m), fun y => congrArg _ ((p.pr x).2.2 y)⟩,
    p.min (W.comap (aux_sym_8053 τ)), p.le, p.nd, p.aux_sym_1303, p.aux_sym_4537, p.sp (W.comap (aux_sym_8053 τ))]
theorem aux_sym_3755.aux_sym_1028 {ε : aux_sym_5046 n K} (p : aux_sym_3755 L U V a ε) (x y : aux_sym_3583 n K) : ad L K (ε *ᵥ x) *ᵥ y = ε *ᵥ ad L K x *ᵥ y := by
  rw [aux_eq_lem_10312, ← (p.pr y).2.2, aux_eq_lem_10312 x, mulVec_neg]
theorem aux_sym_3755.aux_sym_41 {ε : aux_sym_5046 n K} (p : aux_sym_3755 L U V a ε) (x y : aux_sym_3583 n K) : ε *ᵥ ad L K x *ᵥ y = ad L K (ε *ᵥ x) *ᵥ ε *ᵥ y := by
  rw [p.aux_sym_1028, (p.pr x).2.2, (p.pr x).2.2, (p.pr _).2.1 (p.pr y).1]
theorem aux_sym_3755.aux_decl_6 {ε : aux_sym_5046 n K} (p : aux_sym_3755 L U V a ε) : AuxNs176 L U := fun x y m => by rw [← (p.pr y).2.1 m, ← (p.pr x).2.2]; exact (p.pr _).1
variable (L U V a) in
def AuxStruct21 : Prop := ∃ x, x ∈ V ∧ ad L K a *ᵥ x = 0 ∧ (¬ ∀ v, v ∈ U → v ∈ aux_decl_371 L x) ∧ ∃ W : aux_sym_6650 n K, (∀ v, v ∈ W → v ∈ U ∧ v ∈ aux_decl_371 L x) ∧
  (∀ u v, u ∈ V → v ∈ W → ad L K u *ᵥ v ∈ W) ∧ ∃ z, z ∈ W ∧ ¬ z = 0 ∧ IsNilpotent (ad L K z)
theorem AuxStruct21.map (o : AuxStruct21 L (U.comap (aux_sym_8053 τ.symm)) (V.comap (aux_sym_8053 τ.symm)) (aux_sym_8053 τ a)) : AuxStruct21 L U V a := by
  simp only [AuxStruct21, (aux_surjective_lem_34 τ).forall, (aux_surjective_lem_34 τ).exists, Submodule.mem_comap, aux_eq_lem_7436, aux_eq_lem_13583, aux_iff_lem_1182, aux_iff_lem_725] at o
  obtain ⟨x, x1, aux_sym_9368, aux_sym_9616, W, aux_sym_3055, aux_sym_2416, z, aux_sym_7014, aux_sym_619, aux_sym_2634⟩ := o
  exact ⟨x, x1, aux_sym_9368, aux_sym_9616, W.comap (aux_sym_8053 τ), aux_sym_3055, aux_sym_2416, z, aux_sym_7014, aux_sym_619, (IsNilpotent.map_iff τ.mapMatrix.injective).1 (by rwa [aux_eq_lem_532] at aux_sym_2634)⟩
variable [CharZero K] [IsAlgClosed K] (aux_sym_5952 : J ∈ aux_sym_8060 L)
include aux_sym_5952
theorem aux_eq_zero_lem_877 (s : ∀ v ∈ V, ad L K x *ᵥ v ∈ V) (m : x ∈ V) (m' : y ∈ V) (d : ad L K x *ᵥ y ≠ 0) :
    ∃ z, z ∈ V ∧ ¬ z = 0 ∧ IsNilpotent (ad L K z) := by
  have aux_sym_638 : ∀ (w v : aux_sym_3583 n K) (μ : K), μ ≠ 0 → ad L K w *ᵥ v = μ • v → IsNilpotent (ad L K v) := fun w v μ m e =>
    aux_lem_9418 (h := μ⁻¹ • w) (aux_mem_lem_1143 (i := 1) one_pos (by rw [aux_sym_8511, smul_mulVec, e, inv_smul_smul₀ m, Int.cast_one, one_smul]))
  obtain ⟨_, ⟨u, u1, rfl⟩, u0, μ, e⟩ := aux_ne_zero_lem_544 (A := ad L K x) (W := V.map (ad L K x).mulVecLin)
    (by rintro _ ⟨u, g, rfl⟩; exact ⟨_, s u g, rfl⟩) ⟨y, m', rfl⟩ d
  rw [mulVecLin_apply] at u0 e
  by_cases k : IsNilpotent (ad L K x)
  · exact ⟨x, m, fun z => d (by rw [z, aux_eq_zero_lem_1359, zero_mulVec]), k⟩
  refine ⟨_, s u u1, u0, (eq_or_ne μ 0).elim (fun z => aux_lem_23781 aux_sym_5952 (N := K ∙ x) (fun v f => ?_) fun w f => ?_) fun z => aux_sym_638 x _ μ z e⟩
  · obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 f
    rw [mulVec_smul, aux_eq_zero_lem_1820 (e.trans (by rw [z, zero_smul])), smul_zero]; exact zero_mem _
  · obtain ⟨t, g⟩ := Submodule.mem_span_singleton.1 (f x (Submodule.mem_span_singleton_self x))
    obtain rfl : t = 0 := by_contra fun z => k (aux_sym_638 w x t z g.symm)
    rw [← neg_eq_zero, ← aux_eq_lem_8861, aux_eq_zero_lem_1820 (g.symm.trans (zero_smul K x)), zero_dotProduct]
theorem linear_map_iff_lem {ε : aux_sym_5046 n K} (e1 : ε * ε = ε) (e2 : ∀ a, ε * ad L K a = ad L K a * ε) (aux_sym_7858 : AuxNs3201 L (LinearMap.range ε.mulVecLin))
    (aux_sym_9440 : a ∈ LinearMap.range ε.mulVecLin) (H : AuxNs85 L (LinearMap.range ε.mulVecLin) U a h V) :
    ∃ c, aux_sym_3755 L (LinearMap.range ε.mulVecLin) V c ε ∧ ∀ x, x ∈ aux_sym_2728 L (LinearMap.range ε.mulVecLin) a ↔ x ∈ V ∧ ad L K c *ᵥ x = 0 := by
  classical
  have pr : ∀ x, ε *ᵥ x ∈ LinearMap.range ε.mulVecLin ∧ (x ∈ LinearMap.range ε.mulVecLin → ε *ᵥ x = x) ∧
      ∀ y, ε *ᵥ ad L K x *ᵥ y = ad L K x *ᵥ ε *ᵥ y := fun x => ⟨⟨x, rfl⟩, fun ⟨y, e⟩ => by
    rw [← e, mulVecLin_apply, mulVec_mulVec, e1], fun y => by rw [mulVec_mulVec, e2, mulVec_mulVec]⟩
  generalize LinearMap.range ε.mulVecLin = I at *
  obtain ⟨⟨-, -, v1, v2, s⟩, -, nd, sp, tor, it⟩ := H
  have i := aux_iff_lem_1809.1 aux_sym_7858.prop.2
  obtain ⟨_, ⟨b, aux_sym_8407, rfl⟩, aux_sym_4537⟩ := Set.exists_max_image ((fun b => (spectrum K (ad L K b)).ncard) '' (I ⊓ LinearMap.ker (aux_sym_8534 L a) : aux_sym_6650 n K))
    id ((Set.finite_le_nat (Fintype.card (Fin n))).subset (by
      rintro _ ⟨b, -, rfl⟩
      refine (Set.ncard_le_ncard (t := (ad L K b).charpoly.roots.toFinset) fun μ f => Multiset.mem_toFinset.2 ((Polynomial.mem_roots
        (charpoly_monic _).ne_zero).2 (mem_spectrum_iff_isRoot_charpoly.1 f))).trans ?_
      rw [Set.ncard_coe_finset, ← charpoly_natDegree_eq_dim (ad L K b)]
      exact (Multiset.toFinset_card_le _).trans (Polynomial.card_roots' _))) ⟨_, 0, zero_mem _, rfl⟩
  obtain ⟨c, c1, c2, aux_sym_10146⟩ := aux_mem_lem_1789 aux_sym_5952 b
  have aux_sym_741 : ad L K c *ᵥ a = 0 := aux_eq_zero_lem_175 aux_sym_5952 c1 (aux_eq_zero_lem_1820 aux_sym_8407.2)
  have aux_sym_2016 := aux_sym_2251 aux_sym_5952 i aux_sym_8407.1 c1
  obtain ⟨M, m1, aux_sym_1112⟩ := (aux_lem_7463 sp).aux_sym_9828
  have k : ∀ x ∈ I, ad L K a *ᵥ x = 0 → ad L K c *ᵥ x = 0 → x ∈ aux_sym_3296 L I c := fun x f g g' => by
    obtain ⟨t, t1, -, t2⟩ := aux_lem_26208 aux_sym_5952 i c2 (h_step_11544 := I ⊓ LinearMap.ker (aux_sym_8534 L a)) inf_le_left ⟨aux_sym_2016, aux_eq_zero_lem_1820 aux_sym_741⟩ (fun y f =>
      (aux_sym_4537 _ ⟨y, f, rfl⟩).trans_eq (congrArg Set.ncard (Set.ext fun μ => by
        simp only [mem_spectrum_iff_isRoot_charpoly, (aux_lem_22203 aux_sym_5952 (aux_eq_zero_lem_175 aux_sym_5952 c1 (aux_sym_6513 b)) aux_sym_10146).ad]))) (fun y f => ⟨i c y f.1,
      show ad L K a *ᵥ ad L K c *ᵥ y = 0 by
        rw [aux_sym_211, aux_eq_zero_lem_1820 aux_sym_741, show ad L K a *ᵥ y = 0 from f.2, aux_eq_zero_lem_1359, zero_mulVec, mulVec_zero, add_zero]⟩) x
      (Submodule.mem_sup_left ⟨f, g⟩) g'
    rwa [sub_eq_zero.1 (aux_eq_zero_lem_1495 aux_sym_5952 i _ (sub_mem f t1.1) fun y o => ?_)]
    rw [aux_eq_lem_6943, ← sub_add_cancel y (M *ᵥ ad L K a *ᵥ y), map_add, LinearMap.add_apply, t2 _ (Submodule.mem_sup_left
      ⟨sub_mem o (aux_sym_472 m1 (i a) _ (i a y o)), (aux_sym_1112 y).1⟩), (aux_sym_1112 y).2, aux_eq_lem_1869, mulVec_sub, g, aux_eq_zero_lem_1820 (aux_eq_zero_lem_175 aux_sym_5952 t1.2 aux_sym_741)]
    simp
  have ac : ∀ x, ad L K c *ᵥ x = 0 → ad L K a *ᵥ x = 0 := fun x => aux_eq_zero_lem_175 aux_sym_5952 (k a aux_sym_9440 (aux_sym_6513 a) aux_sym_741).2
  have q : ∀ x, x ∈ aux_sym_2728 L I a ↔ x ∈ V ∧ ad L K c *ᵥ x = 0 := fun x => ⟨fun f => ⟨((tor x).1 f).1, aux_eq_zero_lem_1820 (aux_eq_zero_lem_175 aux_sym_5952 f.2 (aux_eq_zero_lem_1820 aux_sym_741))⟩,
    fun f => (tor x).2 ⟨f.1, ac x f.2⟩⟩
  obtain ⟨N, -, aux_sym_6544⟩ := c2.aux_decl_130 0
  simp only [zero_smul, sub_zero] at aux_sym_6544
  exact ⟨c, ⟨pr, fun W f w g g' => (em _).imp_right fun z x o => (aux_sym_7858.le_of_le (y := W ⊓ I) ⟨fun e => z (e.le ⟨g, g'⟩),
    aux_iff_lem_1809.2 fun x y e => ⟨f x y e.1, i x y e.2⟩⟩ inf_le_right o).1, ⟨fun x f => (v1 f).1, fun f => v2 (le_antisymm
      (v1.trans inf_le_left) f), aux_sym_2016, fun x y f g => s x f y g⟩, nd, fun x => ⟨fun f => by rw [← aux_sym_6544, f, mulVec_zero],
    fun y f g => aux_eq_zero_lem_175 aux_sym_5952 (k x f (ac x g) g).2⟩, fun x f g => ((q x).1 ((tor x).2 ⟨f, aux_eq_zero_lem_1820 (g a
      ((tor a).1 ⟨aux_sym_9440, Algebra.self_mem_adjoin_singleton K _⟩).1 aux_sym_741)⟩)).2, fun W f x g g' => Submodule.span_le.2
    (fun t o => f t ((q t).1 o.1).1 ((q t).1 o.1).2 (Submodule.eq_top_iff'.1 o.2)) (it ((q x).2 ⟨g, g'⟩))⟩, q⟩
end

section
open LieAlgebra
variable (aux_sym_5952 : J ∈ aux_sym_8060 L) {U V : aux_sym_6650 n ℂ} {a : aux_sym_3583 n ℂ} {ε : aux_sym_5046 n ℂ} (p : aux_sym_3755 L U V a ε)
include aux_sym_5952 p
theorem aux_sym_5504 {w : aux_sym_3583 n ℂ} (ne : ε *ᵥ w ≠ 0) : ∃ (G : Type) (_ : LieRing G) (_ : LieAlgebra ℂ G) (_ : FiniteDimensional ℂ G)
    (_ : IsSimple ℂ G) (_ : IsKilling ℂ G) (j : G →ₗ[ℂ] aux_sym_3583 n ℂ) (π : aux_sym_3583 n ℂ →ₗ[ℂ] G), (∀ x, π (j x) = x) ∧ (∀ v, j (π v) = ε *ᵥ v) ∧
      (∀ x y, j ⁅x, y⁆ = aux_sym_6671.ad L ℂ (j x) *ᵥ j y) ∧ ∀ x y, killingForm ℂ G x y = aux_sym_5781 L (j x) (j y) := by
  letI := LT.aux_sym_8942 L ℂ
  letI := LT.la L ℂ
  have := aux_lem_29580 L ℂ aux_sym_5952
  let G : LieIdeal ℂ (aux_sym_3583 n ℂ) := ⟨U, fun {x y} => p.aux_decl_6 x y⟩
  let π : aux_sym_3583 n ℂ →ₗ[ℂ] G := ε.mulVecLin.codRestrict U fun x => (p.pr x).1
  have h_step_31248 : ∀ x : G, π x = x := fun x => Subtype.ext ((p.pr _).2.1 x.2)
  have h_step_20213 : ∀ x y, π (aux_sym_6671.ad L ℂ x *ᵥ y) = ⁅π x, π y⁆ := fun x y => Subtype.ext (p.aux_sym_41 x y)
  have aux_sym_5619 : ∀ x : G, (∀ y : G, ⁅x, y⁆ = 0) → x.1 = 0 := fun x f => aux_eq_zero_lem_487 aux_sym_5952 p.aux_decl_6 x.2 fun y g => congrArg Subtype.val (f ⟨y, g⟩)
  have : IsSimple ℂ G := ⟨fun N => or_iff_not_imp_left.2 fun z => by
    obtain ⟨w, aux_sym_3055, aux_sym_6643⟩ : ∃ w ∈ N, w ≠ 0 := by simpa [LieSubmodule.eq_bot_iff] using z
    refine eq_top_iff.2 fun x _ => h_step_31248 x ▸ (p.min (N.toSubmodule.comap π) (fun x y f => show π _ ∈ N by
      rw [h_step_20213]; exact N.lie_mem f) w (show π _ ∈ N by rwa [h_step_31248]) w.2).resolve_left (fun f => aux_sym_6643 (Subtype.ext f)) x x.2,
    fun f => ne (aux_sym_5619 (π _) (f.trivial _))⟩
  exact ⟨G, inferInstance, inferInstance, inferInstance, this, Top.U.complex_lem_168 G, U.subtype, π, h_step_31248, fun _ => rfl, fun _ _ => rfl,
    fun x y => (LinearMap.congr_fun₂ (G.killingForm_eq ℂ _) x y).trans (aux_lem_22468 L ℂ _ _)⟩
theorem aux_sym_1134 (σ : aux_sym_5908) {c : ℂ} (e : c ∈ spectrum ℂ (aux_sym_6671.ad L ℂ (ε *ᵥ S σ (-I • aux_sym_135 J)))) : c ^ 3 = c := by
  obtain ⟨v, v0, g⟩ := aux_iff_lem_723.1 e
  have t : ∀ v, B L (-I • aux_sym_135 J) (B L (-I • aux_sym_135 J) (B L (-I • aux_sym_135 J) v)) = B L (-I • aux_sym_135 J) v := fun v => by
    simp only [map_smul, LinearMap.smul_apply, smul_smul]
    rw [complex_eq_lem_416, complex_eq_lem_416, complex_eq_lem_416, mulVec_mulVec, mulVec_mulVec, ← pow_three' (aux_sym_6671.ad L ℂ _), complex_eq_lem_155 aux_sym_5952, neg_mulVec, neg_mul_neg, I_mul_I]; module
  have t := congrArg (fun w => ε *ᵥ S σ w) (t (S σ.symm v))
  simp only [aux_eq_lem_8101, aux_eq_lem_4214] at t
  rw [complex_eq_lem_416, complex_eq_lem_416, complex_eq_lem_416, p.aux_sym_41, p.aux_sym_41, ← p.aux_sym_1028, g, mulVec_smul, g, mulVec_smul, mulVec_smul, g, smul_smul, smul_smul] at t
  exact (pow_three' c).trans (smul_left_injective ℂ v0 t)
theorem of_matrix_complex_lem_25 (aux_sym_8942 : aux_sym_7671) (aux_sym_5355 : auxDef_229) {E r} {A : Matrix (Fin r) (Fin r) ℤ} (P : AuxNs2409 L J E A ⊤) (cm : aux_sym_3590 E)
    (aux_sym_2268 : ¬ Ab A (Set.range P.μ)) {σ₀ : aux_sym_5908} (u : P.μ σ₀ ≠ 0) (ne : ∀ i, ε *ᵥ P.e i ≠ 0)
    (e : ∀ σ, ∃ x, x ∈ V ∧ aux_sym_6671.ad L ℂ a *ᵥ x = 0 ∧ AuxNs2139 L (ε *ᵥ S σ (-I • aux_sym_135 J)) x) : AuxStruct21 L U V a := by
  obtain ⟨G, _, _, _, _, _, j, π, aux_sym_7167, aux_sym_4350, aux_sym_725, aux_sym_5151⟩ := aux_sym_5504 aux_sym_5952 p (ne ⟨0, P.aux_sym_1814.2⟩)
  have inj : Function.Injective j := Function.LeftInverse.injective aux_sym_7167
  have aux_sym_3336 : ∀ x, j x = 0 ↔ x = 0 := fun x => map_eq_zero_iff j inj
  have aux_sym_5440 : ∀ x, j x ∈ U := fun x => by rw [← aux_sym_7167 x, aux_sym_4350]; exact (p.pr _).1
  have aux_sym_6786 : ∀ v ∈ U, ∃ x, j x = v := fun v f => ⟨π v, (aux_sym_4350 v).trans ((p.pr v).2.1 f)⟩
  have h_step_20213 : ∀ x y, π (aux_sym_6671.ad L ℂ x *ᵥ y) = ⁅π x, π y⁆ := fun x y => inj (by rw [aux_sym_725, aux_sym_4350, aux_sym_4350, aux_sym_4350, p.aux_sym_41])
  obtain ⟨H, hH⟩ : ∃ H : LieSubalgebra ℂ G, ∀ x, x ∈ H ↔ aux_sym_6671.ad L ℂ a *ᵥ j x = 0 := ⟨⟨LinearMap.ker (aux_sym_8534 L a ∘ₗ j), fun {x y} f g =>
    show aux_sym_6671.ad L ℂ a *ᵥ j ⁅x, y⁆ = 0 by rw [aux_sym_725, (p.aux_sym_1303 (j x)).2 (j y) (aux_sym_5440 x) f g, mulVec_zero]⟩, fun _ => Iff.rfl⟩
  obtain ⟨W, hW⟩ : ∃ W : LieSubalgebra ℂ G, ∀ x, x ∈ W ↔ j x ∈ V := ⟨⟨V.comap j, fun {x y} f g =>
    show j ⁅x, y⁆ ∈ V by rw [aux_sym_725]; exact p.le.2.2.2 _ _ f g⟩, fun _ => Iff.rfl⟩
  have hi : ∀ x, x ∈ W ⊓ H ↔ j x ∈ V ∧ aux_sym_6671.ad L ℂ a *ᵥ j x = 0 := fun x => by rw [LieSubalgebra.mem_inf, hW, hH]
  obtain ⟨k, ⟨b⟩⟩ := aux_sym_3938 (H := H) (fun x f y g => (aux_sym_3336 _).1 ((aux_sym_725 x y).trans ((p.aux_sym_1303 _).2 _ (aux_sym_5440 x) ((hH x).1 f) ((hH y).1 g))))
    fun y f => by
      obtain ⟨c, rfl⟩ := aux_sym_6786 a p.le.2.2.1
      exact (hH y).2 ((p.aux_sym_1303 _).1 (by rw [← aux_sym_725, ← aux_sym_725, f c ((hH c).2 (aux_sym_6513 _)), map_zero]))
  have aux_sym_4494 : ∀ x v, v ∈ aux_sym_35 x ↔ j v ∈ aux_decl_371 L (j x) := fun x v => ⟨fun f => Submodule.mem_comap.1 (iSup_le (a := (aux_decl_371 L (j x)).comap j)
    (fun i w g => Submodule.mem_comap.2 (aux_lem_1662.2 (aux_mem_lem_1143 (i := i) trivial (by
      rw [← aux_sym_725, ← map_smul]; exact congrArg j (End.mem_eigenspace_iff.1 g))))) f), fun f => by
    rw [← aux_sym_7167 v]
    exact Submodule.mem_comap.1 (aux_lem_12049 _ (fun i _ w g => Submodule.mem_comap.2 (Submodule.mem_iSup_of_mem i
      (End.mem_eigenspace_iff.2 (by rw [ad_apply, ← aux_sym_7167 x, ← h_step_20213, g, map_smul])))) (aux_lem_1662.1 f))⟩
  have e' : ∀ σ, ∃ x ∈ W ⊓ H, AuxNs2139 L (ε *ᵥ S σ (-I • aux_sym_135 J)) (j x) := fun σ => by
    obtain ⟨x, x1, aux_sym_9368, aux_sym_9616⟩ := e σ
    obtain ⟨x, rfl⟩ := aux_sym_6786 x (p.le.1 x x1)
    exact ⟨x, (hi x).2 ⟨x1, aux_sym_9368⟩, aux_sym_9616⟩
  choose x x1 aux_sym_9616 using e'
  have sp : ∀ σ c, c ∈ spectrum ℂ (aux_sym_6671.ad L ℂ (j (x σ))) ↔ c ∈ spectrum ℂ (aux_sym_6671.ad L ℂ (ε *ᵥ S σ (-I • aux_sym_135 J))) := fun σ c => by
    simp only [mem_spectrum_iff_isRoot_charpoly, (aux_sym_9616 σ).ad]
  choose μ m1 aux_sym_1112 aux_sym_9946 using fun σ => aux_sym_118 b ⟨x σ, (x1 σ).2⟩ fun c y aux_sym_3129 f =>
    aux_sym_1134 aux_sym_5952 p σ ((sp σ c).1 (aux_iff_lem_723.2 ⟨j y, mt (aux_sym_3336 y).1 aux_sym_3129, by rw [← aux_sym_725, f, map_smul]⟩))
  have nd : ∀ σ, μ σ ∈ aux_decl_114 b W := fun σ => ⟨m1 σ, _, x1 σ, aux_sym_1112 σ⟩
  have red : aux_sym_22 H W := by
    refine ⟨fun y f g => (aux_sym_3336 y).1 (p.nd _ ((hW y).1 f) fun z o => ?_), fun y f g => (hH y).2 (p.aux_sym_4537 _ ((hW y).1 f) fun z o o' => ?_),
      fun y f => ?_⟩
    · obtain ⟨z, rfl⟩ := aux_sym_6786 z (p.le.1 z o)
      exact (aux_sym_5151 y z).symm.trans (g z ((hW z).2 o))
    · obtain ⟨z, rfl⟩ := aux_sym_6786 z (p.le.1 z o)
      rw [← aux_sym_725, g z ((hi z).2 ⟨o, o'⟩), map_zero]
    · rw [← aux_sym_7167 y]
      refine Submodule.mem_comap.1 (p.sp _ (fun z o o' g => ?_) _ ((hi y).1 f).1 ((hi y).1 f).2)
      obtain ⟨z, rfl⟩ := aux_sym_6786 z (p.le.1 z o)
      rw [Submodule.mem_comap, aux_sym_7167]
      exact Submodule.subset_span ⟨(hi z).2 ⟨o, o'⟩, Submodule.eq_top_iff'.2 fun v => (aux_sym_4494 z v).2 (g _)⟩
  obtain ⟨y, aux_sym_2778, h_step_28263, s, s1, s2, aux_sym_7098, aux_sym_9858⟩ := aux_sym_8942 G H k b W red (fun z => p.le.2.1 fun y f => by
      obtain ⟨y, rfl⟩ := aux_sym_6786 y f
      exact (hW y).1 (z.ge (LieSubalgebra.mem_top y))) ⟨_, nd σ₀.symm, fun z => u (funext fun i => by
      obtain ⟨v, v0, g⟩ := aux_iff_lem_723.1 ((sp σ₀.symm (P.μ σ₀ i)).2 (aux_iff_lem_723.2 ⟨_, ne i, by
        rw [← p.aux_sym_41, ← complex_eq_lem_416, (aux_sym_7843 P cm σ₀ i).1, mulVec_smul]⟩))
      rw [← aux_sym_7167 (x _), aux_sym_4350, p.aux_sym_1028, ← aux_sym_4350, h_step_20213, aux_sym_7167, aux_sym_9946 _ z, map_zero] at g
      exact Int.cast_eq_zero.1 ((smul_eq_zero.1 g.symm).resolve_right v0))⟩ fun ⟨ϖ, w, t⟩ => by
      obtain ⟨l, ρ, r1, r2, aux_sym_1252⟩ := linear_map_complex_eq_zero_lem b aux_sym_5355 w
      have aux_sym_8663 : ∀ u v, (ρ ∘ₗ π) (aux_sym_6671.ad L ℂ u *ᵥ v) = (ρ ∘ₗ π) u * (ρ ∘ₗ π) v - (ρ ∘ₗ π) v * (ρ ∘ₗ π) u := fun u v =>
        (congrArg ρ (h_step_20213 u v)).trans (r1 _ _)
      refine aux_sym_2268 (aux_lem_29567 P cm (ρ ∘ₗ π) (fun u v => (aux_sym_8663 u v).symm) (fun i z => ne i ((aux_sym_4350 _).symm.trans ((aux_sym_3336 _).2 (r2 _ z)))) u fun σ => ?_)
      have f := aux_sym_1252 _ (x1 σ).2 _ (aux_sym_1112 σ) (t _ (nd σ))
      have g := aux_sym_9616 σ l _ aux_sym_8663
      rw [← aux_sym_4350, LinearMap.comp_apply, LinearMap.comp_apply, aux_sym_7167, aux_sym_7167] at g
      simpa only [aux_sym_6157, mem_spectrum_iff_isRoot_charpoly, ← g, LinearMap.comp_apply] using f
  obtain ⟨z, w, d⟩ : ∃ z w : s, ⁅z, w⁆ ≠ 0 := by
    by_contra! c
    exact s1 ((LieSubalgebra.eq_bot_iff s).2 fun z f => congrArg Subtype.val ((IsKilling.ker_killingForm_eq_bot ℂ s).le
      (x := ⟨z, f⟩) (LinearMap.ext fun w => by
        rw [killingForm_apply_apply, show LieAlgebra.ad ℂ s _ = 0 from LinearMap.ext (c _)]; simp)))
  refine ⟨j y, ((hi y).1 aux_sym_2778).1, ((hi y).1 aux_sym_2778).2, fun f => h_step_28263 (Submodule.eq_top_iff'.2 fun v => (aux_sym_4494 y v).2 (f _ (aux_sym_5440 v))),
    s.toSubmodule.map j, ?_, ?_, aux_eq_zero_lem_877 aux_sym_5952 ?_ ⟨_, z.2, rfl⟩ ⟨_, w.2, rfl⟩ fun f => d (Subtype.ext ((aux_sym_3336 _).1 ((aux_sym_725 _ _).trans f)))⟩
  · rintro _ ⟨v, f, rfl⟩
    exact ⟨aux_sym_5440 v, (aux_sym_4494 y v).1 (aux_sym_9858 f)⟩
  · rintro u _ f ⟨v, g, rfl⟩
    obtain ⟨u, rfl⟩ := aux_sym_6786 u (p.le.1 u f)
    exact ⟨_, (s.mem_normalizer_iff _).1 (aux_sym_7098 ((hW u).2 f)) v g, aux_sym_725 u v⟩
  · rintro _ ⟨v, g, rfl⟩
    exact ⟨_, s.lie_mem z.2 g, aux_sym_725 _ v⟩
end

variable {D : AuxStruct54}
open scoped Matrix.Norms.Operator in
theorem of_complex_lem_146 {Z : aux_sym_3583 D.n ℂ} (e : ad D.L ℂ Z ^ 3 = 0) (v : aux_sym_3583 D.n ℂ) : AuxNs2139 D.L (D.e2 Z *ᵥ v) v := fun m ρ k => by
  have z : aux_sym_1028 D.L ℂ Z (aux_sym_1028 D.L ℂ Z (aux_sym_1028 D.L ℂ Z v)) = 0 := by
    rw [aux_sym_1028, aux_sym_1028, aux_sym_1028, mulVec_mulVec, mulVec_mulVec, ← pow_three', e, zero_mulVec]
  have := aux_sym_1089 (ρ Z) (φ := fun t : ℂ => ρ v + t • ρ (aux_sym_1028 D.L ℂ Z v) + ((2 : ℂ)⁻¹ * t ^ 2) • ρ (aux_sym_1028 D.L ℂ Z (aux_sym_1028 D.L ℂ Z v))) fun t =>
    ((((hasDerivAt_id' t).smul_const _).const_add _).fun_add (((hasDerivAt_pow 2 t).const_mul (2 : ℂ)⁻¹).smul_const _)).congr_deriv (by
      have a := k Z (aux_sym_1028 D.L ℂ Z (aux_sym_1028 D.L ℂ Z v))
      rw [z, map_zero] at a
      simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc]
      linear_combination (norm := module) k Z v + t • k Z (aux_sym_1028 D.L ℂ Z v) + ((2 : ℂ)⁻¹ * t ^ 2) • a)
  simp only [one_smul, one_pow, mul_one, zero_smul, zero_pow two_ne_zero, mul_zero, add_zero] at this
  rw [← this, charpoly_mul_comm, ← mul_assoc, mul_eq_one_comm.1 (aux_lem_1707 ℂ (ρ Z)), one_mul, AuxStruct54.e2, add_mulVec, add_mulVec, one_mulVec, smul_mulVec, sq,
    ← mulVec_mulVec, map_add, map_add, map_smul]; rfl
theorem aux_lem_26113 {x y : aux_sym_3583 D.n ℝ} (a : x ∈ D.X) (b : y ∈ D.X) : AuxNs2139 D.L (-I • aux_sym_135 y) (-I • aux_sym_135 x) := by
  obtain ⟨v, c, rfl⟩ := (aux_lem_2630 (aux_sym_10142 b)).1.le ((aux_eq_lem_12938 b).ge a)
  refine (aux_lem_15732 (y := -I • (aux_sym_135 y + I • aux_sym_6817 D.L y v)) (h := I • aux_sym_135 y) (aux_lem_21308 le_rfl (by
    rw [aux_sym_8511, smul_mulVec, mulVec_smul, aux_sym_6513, smul_zero, smul_zero])) ?_).symm.trans (aux_lem_15732 (aux_lem_21308 le_rfl (aux_sym_6513 _)) ?_)
  · rw [← smul_sub, add_sub_cancel_left]
    refine Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (aux_mem_lem_1143 (i := 1) one_pos ?_))
    rw [aux_sym_8511, smul_mulVec, show ad D.L ℂ (aux_sym_135 y) *ᵥ _ = _ from aux_eq_lem_15311 c.1, smul_smul]; simp
  · rw [← smul_sub, ← neg_sub]
    refine Submodule.smul_mem _ _ (neg_mem (aux_mem_lem_1143 (i := 1) one_pos ?_))
    rw [aux_sym_8511, smul_mulVec, show ad D.L ℂ (aux_sym_135 _) *ᵥ _ = _ from aux_lem_750 (aux_sym_10142 b) c, smul_smul]; simp

theorem aux_lem_24946 (l1 : aux_sym_9078.AuxNs382) (on : aux_sym_2281.auxDef_3747) (aux_sym_6069 : auxDef_10986) (aux_sym_5928 : auxDef_10081) (aux_sym_5355 : auxDef_229) (aux_sym_8942 : aux_sym_7671) : linearMapPrimeDef := by
  intro D l _ ε U a aux_sym_9440 h V y hy aux_sym_10448 aux_sym_6833 ⟨e1, e2, aux_sym_7858⟩ H ht
  obtain ⟨J, aux_sym_7167, E, r, A, cm, P, -⟩ := aux_sym_6069 D.n D.L D.y₀ D.mem ⟨Nat.pos_of_ne_zero fun z => aux_sym_10448.1
    (funext fun i => (Fin.cast z i).elim0), aux_sym_10448.2⟩
  have aux_sym_5952 := aux_sym_10142 aux_sym_7167
  obtain ⟨aux_sym_9461, aux_sym_2268⟩ := not_or.1 fun f => aux_sym_6833 (((aux_sym_5928 _ _ J aux_sym_5952 E r A P cm).1 f).imp fun g => Exists.imp fun m ⟨c⟩ =>
    Top.U.aux_nonempty_lem_68 l1 on c ((aux_eq_lem_12938 aux_sym_7167).ge (mem_connectedComponentIn D.mem)))
  obtain ⟨σ₀, u⟩ := Top.U.aux_ne_zero_lem_798 P aux_sym_5952 aux_sym_9461
  obtain ⟨c, p, q⟩ := linear_map_iff_lem aux_sym_5952 e1 e2 aux_sym_7858 aux_sym_9440 H
  obtain ⟨τ, i, ne⟩ : ∃ (τ : aux_sym_2639.auxDef_8242 l ≃+* ℂ) (i : Fin r), ε.map τ *ᵥ P.e i ≠ 0 := by
    obtain ⟨τ⟩ := aux_sym_6671.E.AuxNs4533.aux_lem_11617 (p := l)
    by_contra! z
    have p' := p.map τ.symm
    refine p'.le.2.1 fun x f => ?_
    rw [← (p'.pr x).2.1 f, show ε.map τ.symm *ᵥ x = 0 from gen P (W := LinearMap.ker (ε.map τ.symm).mulVecLin)
      (fun v _ w (g : ε.map τ.symm *ᵥ w = 0) => ((p'.pr v).2.2 w).trans (by rw [g, mulVec_zero])) (fun σ i =>
        (aux_iff_lem_1182 σ.symm).1 ((eq_of_matrix_complex_lem_243 σ.symm _ _).trans (by rw [aux_eq_lem_4070]; exact z (τ.symm.trans σ.symm) i))) (Top.U.aux_lem_7321 x)]
    exact zero_mem _
  have p' := p.map τ
  obtain ⟨x, x1, aux_sym_9368, aux_sym_9616, W, aux_sym_3055, aux_sym_2416, z, aux_sym_9490⟩ := (of_matrix_complex_lem_25 aux_sym_5952 p' aux_sym_8942 aux_sym_5355 P cm aux_sym_2268 u (Set.eq_univ_iff_forall.1 (P.aux_sym_1814.1.con
    {i | ε.map τ *ᵥ P.e i ≠ 0} ⟨i, ne⟩ fun i f j g z => smul_ne_zero (Int.cast_ne_zero (α := ℂ).2 g) f (by
      rw [← mulVec_smul, ← (aux_sym_9805 P).he, complex_eq_lem_416, complex_eq_lem_416, ← p'.aux_sym_1028, ← p'.aux_sym_1028, z, aux_eq_zero_lem_1359, zero_mulVec, aux_eq_zero_lem_1359, zero_mulVec]))) fun σ => by
    obtain ⟨s, Z, aux_sym_7014, aux_sym_619⟩ := ht (σ.trans τ.symm)
    obtain ⟨x, x1, aux_sym_9368⟩ := aux_sym_6153 _ D.L _ _ ⟨J, aux_sym_5952⟩ aux_sym_7858 U a aux_sym_9440 h V H _ aux_sym_619
    have k : ∀ t : List (aux_sym_5046 D.n ℂ), (∀ M ∈ t, ∀ v, AuxNs2139 D.L (M *ᵥ v) v) → AuxNs2139 D.L (t.prod *ᵥ (-I • aux_sym_135 y)) (-I • aux_sym_135 J) := fun t => by
      induction t with
      | nil => exact fun _ => by rw [List.prod_nil, one_mulVec]; exact aux_lem_26113 aux_sym_7167 hy
      | cons M t ih =>
        intro f
        rw [List.prod_cons, ← mulVec_mulVec]
        exact (f M List.mem_cons_self _).trans (ih fun N g => f N (List.mem_cons_of_mem _ g))
    have f := AuxNs2139.map τ aux_sym_9368
    rw [aux_eq_lem_14537, show ∀ v : aux_sym_3583 D.n ℂ, aux_sym_8053 τ (σ.trans τ.symm ∘ v) = aux_sym_8053 σ v from fun v => aux_eq_lem_13731 τ _] at f
    exact ⟨aux_sym_8053 τ x, Submodule.mem_comap.2 (by rw [aux_eq_lem_13583]; exact ((q x).1 x1).1), by rw [aux_eq_lem_7436, ((q x).1 x1).2, map_zero],
      AuxNs2139.trans (fun m ρ g => (((k _ (List.forall_mem_ofFn_iff.2 fun i => of_complex_lem_146 (aux_sym_7014 i))).map σ) m (ρ ∘ₗ (ε.map τ).mulVecLin)
        fun v w => (congrArg ρ (p'.aux_sym_41 v w)).trans (g _ _)).symm) f⟩).map τ
  exact ⟨x, (q x).2 ⟨x1, aux_sym_9368⟩, aux_sym_9616, W, aux_sym_3055, fun v f => aux_iff_lem_794.2 fun w => aux_sym_2416 v w f, z, aux_sym_9490⟩

end aux_sym_6671.LT.A.K
