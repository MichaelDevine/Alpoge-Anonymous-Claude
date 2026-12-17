import Proofs.IntermediateField.IntermediateFieldMatrixSubmoduleEqZero2

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.LT.A
open Matrix aux_sym_6671.L aux_sym_6671.Lie Complex
variable {n m r : ℕ} {L : MatrixSumStruct n} {L' : MatrixSumStruct m} {E E' : IntermediateField ℚ ℂ} {A : Matrix (Fin r) (Fin r) ℤ} {J : aux_sym_3583 m ℝ}
theorem eq_of_complex_lem_925 {e f : Fin r → aux_sym_3583 n ℂ} {c : Fin r → ℂ} (t : AuxNs2322 L E A e f c) (cm : aux_sym_3590 E) (aux_sym_1814 : aux_sym_7490 A ∧ 0 < r) (F : aux_decl_960 L E e f) {J : aux_sym_3583 n ℝ} {μ : aux_sym_5908 → Fin r → ℤ}
    (h : ∀ σ i, B L (aux_sym_135 J) (S σ (e i)) = (I * μ σ i) • S σ (e i))
    (g : ∀ W, Lie.Sub L W → (∀ σ, ∀ x ∈ aux_sym_5737 L e f, S σ x ∈ W) → ⊤ ≤ W) : ∃ P : AuxNs2409 L J E A ⊤, P.aux_sym_142 ∧ P.μ = μ ∧ P.e = e ∧ P.f = f := by
  have aux_sym_5862 : ∀ x, x ∈ aux_sym_13 (⊤ : aux_sym_5898 n) := fun x => aux_lem_3956.2 fun _ => trivial
  refine ⟨⟨e, f, c, μ, aux_sym_1814, fun i => ⟨t.e0 i, fun k => ⟨t.aux_sym_5495 i k, t.aux_sym_2417 i k⟩, t.aux_sym_3644 i⟩, fun i j =>
    ⟨(t.he i j).trans (Int.cast_smul_eq_zsmul ℂ _ _), t.aux_sym_2110 i j⟩, h, fun σ i j => ?_, ⟨⟨fun _ _ _ _ => aux_sym_5862 _, fun _ _ => aux_sym_5862 _⟩,
    fun W w => le_top.trans (g W w.1 fun σ x a => aux_mem_lem_1558 w.1 (fun i => ⟨w.2 σ i, by
      rw [t.AuxNs367]; exact W.smul_mem _ (w.2 _ i)⟩) a)⟩, fun W aux_sym_3055 aux_sym_2416 σ i j => (F σ).elim
    (fun p => aux_le_lem_4531 aux_sym_3055 aux_sym_2416 (aux_mem_lem_252 (t.mem_of_complex_lem_135 cm p (aux_mem_lem_1976 i)) (aux_mem_lem_1976 j))) fun p => Set.mem_of_eq_of_mem (p i j).1 W.zero_mem⟩, F, rfl, rfl, rfl⟩
  show B L (S σ (B L (e i) (f i))) (B L (e j) (f j)) = 0
  by_cases p : aux_sym_360 E σ (.refl ℂ)
  · rcases aux_sym_360.aux_sym_105 cm p.symm with k | k
    · rw [((t.aux_sym_5495 i).aux_sym_1028 (t.aux_sym_2417 i)).congr k]; exact t.aux_sym_260 i j
    · rw [((t.aux_sym_5495 i).aux_sym_1028 (t.aux_sym_2417 i)).conj k, show S aux_sym_4629 (S (.refl ℂ) (B L (e i) (f i))) = _ from t.aux_sym_76 i, map_neg, LinearMap.neg_apply, t.aux_sym_260, neg_zero]
  · exact t.aux_sym_1126 F p (aux_mem_lem_252 (aux_mem_lem_1976 i) (aux_mem_lem_1644 i)) (aux_mem_lem_252 (aux_mem_lem_1976 j) (aux_mem_lem_1644 j))
theorem matrix_complex_iff_of_submodule_lem {Λ : Submodule ℤ (aux_sym_3583 m ℂ)} (b : Module.Basis (Fin n) ℤ Λ) (s : ∀ x ∈ Λ, ∀ y ∈ Λ, B L' x y ∈ Λ) :
    ∃ (L : MatrixSumStruct n) (Θ : Matrix (Fin m) (Fin n) ℂ), (∀ i j, Θ i j = (b j).1 i) ∧ (Function.Injective fun x => Θ *ᵥ aux_sym_364 x) ∧
      (∀ v, v ∈ Λ ↔ ∃ x, Θ *ᵥ aux_sym_364 x = v) ∧ ∀ x y, Θ *ᵥ B L x y = B L' (Θ *ᵥ x) (Θ *ᵥ y) := by
  let Θ : Matrix (Fin m) (Fin n) ℂ := of fun i j => (b j).1 i
  have hΘ : ∀ x, Θ *ᵥ aux_sym_364 x = (b.equivFun.symm x).1 := fun x => funext fun i => by simp [Θ, aux_sym_364, mulVec, dotProduct, mul_comm]
  have inj : Function.Injective fun x => Θ *ᵥ aux_sym_364 x := fun x y e =>
    b.equivFun.symm.injective (Subtype.ext ((hΘ x).symm.trans (e.trans (hΘ y))))
  have la : ∀ v, v ∈ Λ ↔ ∃ x, Θ *ᵥ aux_sym_364 x = v := fun v => ⟨fun a => ⟨b.equivFun ⟨v, a⟩, by
    rw [hΘ, LinearEquiv.symm_apply_apply]⟩, fun ⟨z, e⟩ => by rw [← e, hΘ]; exact (b.equivFun.symm z).2⟩
  choose w hw using fun i j => (la _).1 (s _ (b i).2 _ (b j).2)
  obtain ⟨c, c1, c2⟩ : ∃ c : Fin n → aux_sym_5046 n ℤ, (∀ i k j, c i k j = w i j k) ∧ ∀ i, Θ * aux_sym_10798 (c i) = ad L' ℂ (b i).1 * Θ :=
    ⟨fun i => of fun k j => w i j k, fun _ _ _ => rfl, fun i => Matrix.ext fun p j => congrFun (hw i j) p⟩
  have aux_sym_10448 : ∀ x : aux_sym_3583 n ℂ, Θ * ∑ i, x i • aux_sym_10798 (c i) = ad L' ℂ (Θ *ᵥ x) * Θ := fun x => by
    rw [show Θ *ᵥ x = ∑ i, x i • (b i).1 from funext fun i => by simp [Θ, mulVec, dotProduct, mul_comm]]
    simp only [sum_eq_of_finset_lem_161, aux_sym_8511, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, c2]
  have can : ∀ M N : aux_sym_5046 n ℤ, Θ * aux_sym_10798 M = Θ * aux_sym_10798 N → M = N := fun M N e => Matrix.ext fun k j =>
    congrFun (inj (a₁ := fun k => M k j) (a₂ := fun k => N k j) (funext fun p => congrFun (congrFun e p) j)) k
  refine ⟨⟨c, fun i j k => ?_, fun i j => can _ _ ?_⟩, Θ, fun _ _ => rfl, inj, la, fun x y => ?_⟩
  · rw [c1, c1]
    exact congrFun (inj (show Θ *ᵥ aux_sym_364 (w i j) = Θ *ᵥ aux_sym_364 (-w j i) by
      rw [show aux_sym_364 (-w j i) = -aux_sym_364 (w j i) from funext fun _ => Int.cast_neg _, mulVec_neg, hw, hw, aux_sym_144])) k
  · rw [show aux_sym_10798 (∑ k, c i k j • c k) = ∑ k, aux_sym_364 (w i j) k • aux_sym_10798 (c k) from Matrix.ext fun p q => by
      simp only [aux_sym_10798, aux_sym_364, map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul, ← c1 i _ j], show aux_sym_10798 (c i * c j - c j * c i) = aux_sym_10798 (c i) * aux_sym_10798 (c j) - aux_sym_10798 (c j) * aux_sym_10798 (c i) from
      Matrix.ext fun p q => by simp [aux_sym_10798, mul_apply], aux_sym_10448, hw, complex_eq_lem_416, aux_eq_lem_5927, Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, c2, c2, Matrix.mul_assoc, Matrix.mul_assoc, c2, c2, Matrix.mul_assoc, Matrix.mul_assoc]
  · rw [complex_eq_lem_416, complex_eq_lem_416, mulVec_mulVec y, mulVec_mulVec y, ← aux_sym_10448]; rfl
def aux_sym_9917 (π : aux_sym_3583 m ℂ →ₗ[ℂ] aux_sym_3583 m ℂ) (θ : ℂ) (N : ℕ) : Set (aux_sym_3583 m ℂ) := {v | ∃ k ≤ N, ∃ j, v = θ ^ k • π (Pi.single j 1)}
theorem matrix_complex_eq_of_poly_lem {π : aux_sym_3583 m ℂ →ₗ[ℂ] aux_sym_3583 m ℂ} (p : ∀ x y, π (B L' x y) = B L' (π x) (π y)) {θ : ℂ} (i : IsIntegral ℤ θ) {N : ℕ}
    (l : (minpoly ℤ θ).natDegree ≤ N) (β : Module.Basis (Fin n) ℤ (Submodule.span ℤ (aux_sym_9917 π θ N))) :
    ∃ (L : MatrixSumStruct n) (Θ : Matrix (Fin m) (Fin n) ℂ) (φ : Matrix (Fin n) (Fin m) ℤ) (Ω : aux_sym_5046 n ℤ), (∀ i j, Θ i j = (β j).1 i) ∧
      (Function.Injective fun x => Θ *ᵥ aux_sym_364 x) ∧ (∀ x y, Θ *ᵥ B L x y = B L' (Θ *ᵥ x) (Θ *ᵥ y)) ∧ (∀ x, Θ *ᵥ aux_sym_10798 φ *ᵥ x = π x) ∧
      (∀ x, Θ *ᵥ aux_sym_10798 Ω *ᵥ x = θ • Θ *ᵥ x) ∧ ∀ N : AddSubgroup (aux_sym_3583 m ℂ), (∀ (k : ℕ) x, θ ^ k • π (aux_sym_364 x) ∈ N) →
        ∀ j, Θ *ᵥ Pi.single j 1 ∈ N := by
  have le : ∀ M : AddSubgroup (aux_sym_3583 m ℂ), (∀ (k : ℕ) x, θ ^ k • π (aux_sym_364 x) ∈ M) → ∀ v ∈ Submodule.span ℤ (aux_sym_9917 π θ N), v ∈ M := fun M a v u => by
    induction u using Submodule.span_induction with
    | mem x b => obtain ⟨k, -, j, rfl⟩ := b; exact aux_eq_lem_14325 j ▸ a _ _
    | zero => exact zero_mem _
    | add _ _ _ _ b c => exact add_mem b c
    | smul _ _ _ b => exact zsmul_mem b _
  have g : ∀ (k : ℕ) x, θ ^ k • π (aux_sym_364 x) ∈ Submodule.span ℤ (aux_sym_9917 π θ N) := fun k x => by
    rw [pi_eq_sum_univ' (aux_sym_364 x), map_sum, Finset.smul_sum]
    refine sum_mem fun j _ => ?_
    rw [map_smul, smul_comm, aux_sym_364, Int.cast_smul_eq_zsmul, ← Polynomial.aeval_X_pow (R := ℤ), ← minpoly.aeval_modByMonic_minpoly,
      Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le ((Polynomial.natDegree_modByMonic_le _ (minpoly.monic i)).trans l)), Finset.sum_smul]
    refine zsmul_mem (sum_mem fun t u => ?_) _
    rw [smul_assoc]
    exact zsmul_mem (Submodule.subset_span (s := aux_sym_9917 π θ N) ⟨t, Finset.mem_range_succ_iff.1 u, j, rfl⟩) _
  generalize Submodule.span ℤ (aux_sym_9917 π θ N) = Λ at β le g
  have cl : ∀ ψ : aux_sym_3583 m ℂ →ₗ[ℂ] aux_sym_3583 m ℂ, (∀ (k : ℕ) x, ψ (θ ^ k • π (aux_sym_364 x)) ∈ Λ) → ∀ v ∈ Λ, ψ v ∈ Λ := fun ψ a v u =>
    AddSubgroup.mem_comap.1 (le (Λ.toAddSubgroup.comap ψ.toAddMonoidHom) (fun k x => AddSubgroup.mem_comap.2 (a k x)) v u)
  have c1 := fun (k : ℕ) x => cl (B L' (θ ^ k • π (aux_sym_364 x))) fun l y => by
    rw [map_smul, map_smul, LinearMap.smul_apply, smul_smul, ← pow_add, ← p, ← aux_eq_lem_1060]; exact g _ _
  have c2 := cl (θ • .id) fun k x => by
    rw [LinearMap.smul_apply, LinearMap.id_apply, smul_smul, ← pow_succ']; exact g _ _
  obtain ⟨L, Θ, z, a, b, c⟩ := matrix_complex_iff_of_submodule_lem (L' := L') β fun x u y v => by
    simpa only [LinearMap.flip_apply] using cl ((B L').flip y) (fun k x => by rw [LinearMap.flip_apply]; exact c1 k x y v) x u
  have d := fun j => (b _).2 ⟨_, congrArg (Θ *ᵥ ·) (aux_eq_lem_14325 j)⟩
  obtain ⟨φ, hφ⟩ := aux_decl_68 π fun j => (b _).1 (by simpa only [pow_zero, one_smul, aux_eq_lem_14325] using g 0 (Pi.single j 1))
  obtain ⟨Ω, h_step_54887⟩ := aux_decl_68 (θ • Θ.mulVecLin) fun j => (b _).1 (by
    simpa only [LinearMap.smul_apply, LinearMap.id_apply, mulVecLin_apply] using c2 _ (d j))
  exact ⟨L, Θ, φ, Ω, z, a, c, hφ, h_step_54887, fun N e j => le N e _ (d j)⟩
open scoped Classical in
theorem matrix_submodule_eq_zero_of_poly_lem (a2 : aux_sym_9078.F.ringHomSubfieldComplexDef_3) (h : J ∈ aux_sym_8060 L') (P : AuxNs2409 L' J E' A ⊤) (cm : aux_sym_3590 E) (t : AuxNs2322 L' E A P.e P.f P.c) {π : aux_sym_3583 m ℂ →ₗ[ℂ] aux_sym_3583 m ℂ}
    (p1 : ∀ x, π x ∈ aux_sym_5737 L' P.e P.f) (p2 : ∀ w ∈ aux_sym_5737 L' P.e P.f, π w = w) (aux_sym_838 : ∀ x y, B L' (π x) (π y) = B L' x (π y))
    (aux_sym_2364 : ∀ x y, π (B L' x y) = B L' (π x) (π y)) (aux_sym_7726 : ∀ σ, aux_sym_360 E σ (.refl ℂ) → ∀ x, π (S σ x) = S σ (π x)) {θ : ℂ} (h_step_28617 : θ ∈ E)
    (aux_sym_517 : IsIntegral ℤ θ) (h_step_41897 : star θ = θ) (h_step_18029 : ∀ σ ρ : aux_sym_5908, σ θ = ρ θ → aux_sym_360 E σ ρ) {T : Finset aux_sym_5908} (T1 : ∀ ρ : aux_sym_5908, ∃ σ ∈ T, σ θ = ρ θ)
    (aux_sym_1183 : ∀ σ ∈ T, ∀ ρ ∈ T, σ θ = ρ θ → σ = ρ) {N : ℕ} (l : (minpoly ℤ θ).natDegree ≤ N)
    (β : Module.Basis (Fin n) ℤ (Submodule.span ℤ (aux_sym_9917 π θ N))) :
    ∃ (L : MatrixSumStruct n) (φ : Matrix (Fin n) (Fin m) ℤ) (Θ : Matrix (Fin m) (Fin n) ℂ) (ι : aux_sym_3583 m ℂ → aux_sym_3583 n ℂ), ((∀ i j, Θ i j = (β j).1 i) ∧
      (∀ v, (∀ σ, Θ *ᵥ S σ v = 0) → v = 0) ∧ (∀ σ x y, Θ *ᵥ S σ (B L x y) = B L' (Θ *ᵥ S σ x) (Θ *ᵥ S σ y)) ∧
      (∀ σ x, Θ *ᵥ S σ (aux_sym_10798 φ *ᵥ x) = π (S σ x)) ∧ ∀ (σ : aux_sym_5908) x, Θ *ᵥ S σ (ι x) = if σ θ = θ then π (S σ x) else 0) ∧
    AuxNs79 L L' φ ∧ aux_sym_833 φ *ᵥ J ∈ aux_sym_8060 L ∧ (⊤ ≤ Submodule.span ℚ {v | ∃ (ω : aux_sym_5046 n ℚ) (x : aux_sym_3583 m ℚ), (∀ z, ω * ad L ℚ z = ad L ℚ z * ω) ∧
      v = ω *ᵥ φ.map (Int.cast : ℤ → ℚ) *ᵥ x}) ∧
    ∃ P' : AuxNs2409 L (aux_sym_833 φ *ᵥ J) E A ⊤, P'.aux_sym_142 ∧ P'.μ = P.μ ∧ P'.e = ι ∘ P.e ∧ P'.f = ι ∘ P.f := by
  obtain ⟨L, Θ, φ, Ω, hβ, inj, hm, hφ, h_step_54887, ind⟩ := matrix_complex_eq_of_poly_lem aux_sym_2364 aux_sym_517 l β
  have ex : ∀ u v, (∀ σ, Θ *ᵥ S σ u = Θ *ᵥ S σ v) → u = v := fun u v a =>
    sub_eq_zero.1 (aux_decl_209 a2 inj _ fun σ => by rw [map_sub, mulVec_sub, a, sub_self])
  have aux_sym_8114 := aux_decl_209 a2 inj
  have h_step_27277 : ∀ v, π (Θ *ᵥ v) = Θ *ᵥ v := fun v => p2 _
    (aux_sym_6158 (ind (aux_sym_5737 L' P.e P.f).toAddSubgroup fun k x => Submodule.smul_mem _ _ (p1 _)) v)
  have fx : ∀ σ : aux_sym_5908, σ θ = θ → ∀ i j, σ (Θ i j) = Θ i j := fun σ a i j => by
    have := ind ((S σ).toAddMonoidHom.eqLocus (.id _)) (fun k x => show S σ _ = θ ^ k • π (aux_sym_364 x) by
      rw [eq_of_complex_lem_864, map_pow, a, ← aux_sym_7726 σ (h_step_18029 _ _ a), aux_eq_lem_9132]) j
    rw [mulVec_single_one] at this
    exact congrFun this i
  have fx' : ∀ σ : aux_sym_5908, σ θ = θ → ∀ v, S σ (Θ *ᵥ v) = Θ *ᵥ S σ v := fun σ a v =>
    (eq_of_matrix_complex_lem_243 σ v Θ).trans (congrArg (· *ᵥ _) (Matrix.ext (fx σ a)))
  have pl : ∀ σ ρ : aux_sym_5908, σ θ = ρ θ → ∀ i j, σ (Θ i j) = ρ (Θ i j) := fun σ ρ a i j =>
    ρ.symm_apply_eq.1 (fx (σ.trans ρ.symm) (ρ.symm_apply_eq.2 a) i j)
  have h_step_26823 : ∀ σ x, Θ *ᵥ S σ (aux_sym_10798 φ *ᵥ x) = π (S σ x) := fun σ x => by rw [eq_of_complex_lem_467, hφ]
  have aux_sym_8628 : ∀ σ x y, Θ *ᵥ S σ (B L x y) = B L' (Θ *ᵥ S σ x) (Θ *ᵥ S σ y) := fun σ x y => by rw [aux_eq_lem_8101, hm]
  have h_step_8056 : ∀ σ x y, Θ *ᵥ S σ (B L (aux_sym_10798 φ *ᵥ x) y) = B L' (S σ x) (Θ *ᵥ S σ y) := fun σ x y => by
    rw [aux_sym_8628, h_step_26823, ← h_step_27277, aux_sym_838]
  obtain ⟨ι, h_step_47526, ι2⟩ : ∃ ι : aux_sym_3583 m ℂ →ₗ[ℂ] aux_sym_3583 n ℂ, (∀ x, AuxStruct101 E x → AuxStruct101 E (ι x)) ∧
      ∀ (σ : aux_sym_5908) x, Θ *ᵥ S σ (ι x) = if σ θ = θ then π (S σ x) else 0 := by
    obtain ⟨Q, aux_sym_1323, aux_sym_1492⟩ := aux_decl_110 h_step_54887 h_step_28617 ((T.image fun τ => τ θ).erase θ) fun z a => by
      obtain ⟨τ, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_of_mem_erase a)
      exact (cm.2.2 τ θ h_step_28617).1
    refine ⟨Q ∘ₗ (aux_sym_10798 φ).mulVecLin, fun x a => aux_sym_1323 _ (a.aux_sym_10798 φ), fun σ x => (aux_sym_1492 σ (aux_sym_10798 φ *ᵥ x)).trans ?_⟩
    rw [h_step_26823]
    split_ifs with a
    · rw [Finset.prod_eq_one fun z b => by
        rw [a]; exact div_self (sub_ne_zero.2 (a.symm.trans_ne (σ.injective.ne (Finset.ne_of_mem_erase b).symm))), one_smul]
    · rw [Finset.prod_eq_zero (Finset.mem_erase.2 ⟨fun b => a (σ.symm_apply_eq.1 b).symm, Finset.mem_image.2 (T1 σ.symm)⟩)
        (by simp), zero_smul]
  have ιB : ∀ x y, ι (B L' x y) = B L (ι x) (ι y) := fun x y => ex _ _ fun σ => by
    rw [aux_sym_8628, ι2, ι2, ι2]
    split_ifs
    exacts [by rw [aux_eq_lem_8101, aux_sym_2364], by simp]
  have t' : AuxNs2322 L E A (ι ∘ P.e) (ι ∘ P.f) P.c := ⟨t.two, fun i z => t.e0 i (by
      have := ι2 (.refl ℂ) (P.e i)
      rw [show ι _ = 0 from z, map_zero, mulVec_zero, if_pos (RingEquiv.refl_apply _ θ)] at this
      exact (this.trans (p2 _ (aux_mem_lem_1976 i))).symm), fun i => h_step_47526 _ (t.aux_sym_5495 i), fun i => h_step_47526 _ (t.aux_sym_2417 i), fun i => ex _ _ fun σ => by
      simp only [Function.comp, ← map_smul, ← t.aux_sym_3644, aux_eq_lem_10052, ι2, RingEquiv.trans_apply, aux_lem_18036, h_step_41897],
    fun i j => by simp only [Function.comp, ← ιB, t.he, map_smul], fun i j d => by simp only [Function.comp, ← ιB, t.aux_sym_2110 i j d, map_zero]⟩
  have F : ∀ σ, ¬ aux_sym_360 E σ (.refl ℂ) → ∀ x y, B L (S σ (ι x)) (ι y) = 0 := fun σ p x y => aux_sym_8114 _ fun ρ => by
    rw [aux_sym_8628, aux_eq_lem_10052, ι2, ι2]
    split_ifs with a b
    exacts [(p (h_step_18029 _ _ (ρ.injective (a.trans b.symm)))).elim, map_zero _, by simp, by simp]
  have aux_sym_6951 : ∀ (σ : aux_sym_5908) v, Θ.map σ *ᵥ v = S σ (Θ *ᵥ S σ.symm v) := fun σ v => by rw [eq_of_matrix_complex_lem_243, aux_eq_lem_4214]
  refine ⟨L, φ, Θ, ι, ⟨hβ, aux_sym_8114, aux_sym_8628, h_step_26823, ι2⟩, ⟨?_, fun x => ext_iff_mulVec.2 fun y => inj ?_⟩, aux_sym_10658 T (Θ := fun σ => Θ.map σ) h
    (fun σ => pl (σ.trans aux_sym_4629) σ ((cm.2.2 σ θ h_step_28617).2.symm.trans (congrArg σ h_step_41897))) (fun σ x y => by rw [aux_sym_6951, aux_sym_6951, aux_sym_6951, aux_sym_8628, aux_eq_lem_8101])
    (fun σ y => by rw [aux_sym_6951, aux_sym_6951, aux_eq_lem_3172, h_step_8056, aux_eq_lem_8101, aux_eq_lem_4214 σ (aux_sym_135 J)]) (fun x a => aux_sym_8114 x fun ρ => ?_) fun x a => aux_sym_8114 x fun σ => eq_zero_of_complex_lem_170 h fun y => ?_,
    ?_, eq_of_complex_lem_925 t' cm P.aux_sym_1814 (fun σ => (em _).imp_right fun p i j => ⟨F σ p _ _, F σ p _ _⟩) (fun σ i => ex _ _ fun ρ => ?_)
      fun W s a v _ => ?_⟩
  · refine (LinearMap.finrank_range_of_inj ((injective_iff_map_eq_zero φ.mulVecLin).2 fun x (z : φ *ᵥ x = 0) => ?_)).trans
      (Module.finrank_fin_fun ℤ)
    have a : π (aux_sym_364 x) = 0 := by
      rw [← hφ, ← aux_sym_1428, z, show aux_sym_364 0 = (0 : aux_sym_3583 n ℂ) from funext fun _ => Int.cast_zero, mulVec_zero]
    have b := eq_zero_of_complex_lem_170 h fun y => (gen P (aux_sym_1508 (V := ⊤) (W := ⊥) (fun _ _ _ _ => trivial) aux_lem_33340
      (aux_sym_364 x)) (fun σ i => ⟨trivial, show B L' (aux_sym_364 x) (S σ (P.e i)) = 0 by
        rw [← aux_eq_lem_9132 σ x, ← aux_eq_lem_8101, ← p2 _ (aux_mem_lem_1976 i), ← aux_sym_838, a, map_zero, LinearMap.zero_apply, map_zero]⟩) (aux_lem_3956.2 fun _ => trivial : y ∈ aux_sym_13 ⊤)).2
    exact funext fun i => Int.cast_eq_zero.1 (congrFun b i)
  · simp only [← mulVec_mulVec, aux_eq_lem_1060, aux_sym_1428 φ, hm, hφ, aux_sym_2364]
  · obtain ⟨σ, b, c⟩ := T1 ρ.symm
    have := a σ b
    rw [show Θ.map σ = Θ.map ρ.symm from Matrix.ext (pl _ _ c), aux_sym_6951] at this
    exact by_contra fun d => aux_ne_zero_lem_852 d this
  · rw [aux_sym_144, ← aux_eq_lem_4214 σ y, ← h_step_8056, aux_sym_144, a, neg_zero, map_zero, mulVec_zero, neg_zero]
  · have c : ∀ z, Commute (Ω.map (Int.cast : ℤ → ℚ)) (ad L ℚ z) := fun z => ext_iff_mulVec.2 fun y => aux_lem_29068 (ex _ _ fun σ => by
      simp only [← mulVec_mulVec, aux_eq_lem_12169, aux_eq_lem_12289, eq_of_complex_lem_467, h_step_54887, aux_sym_8628, map_smul])
    rw [← (Pi.basisFun ℚ _).span_eq, Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    obtain ⟨y, aux_sym_2778, y2⟩ := ind (AddSubgroup.map (AddMonoidHom.mk' (fun y => Θ *ᵥ aux_decl_38 y) fun x y =>
      (congrArg _ (funext fun _ => Rat.cast_add _ _)).trans (mulVec_add _ _ _)) (Submodule.span ℚ _).toAddSubgroup) (fun k x =>
      ⟨_, Submodule.subset_span (s := {v | ∃ (ω : aux_sym_5046 n ℚ) (x : aux_sym_3583 m ℚ), (∀ z, ω * ad L ℚ z = ad L ℚ z * ω) ∧
        v = ω *ᵥ φ.map (Int.cast : ℤ → ℚ) *ᵥ x}) ⟨_, aux_sym_7755 x, fun z => (c z).pow_left k, rfl⟩, show Θ *ᵥ aux_decl_38 _ = _ by
        induction k with
        | zero => rw [pow_zero, pow_zero, one_mulVec, one_smul, aux_eq_lem_12289, hφ]; exact congrArg π (funext fun _ => Rat.cast_intCast _)
        | succ k ih => rw [pow_succ', ← mulVec_mulVec, aux_eq_lem_12289, h_step_54887, ih, pow_succ', mul_smul]⟩) j
    rwa [Pi.basisFun_apply, ← aux_lem_29068 (ex _ _ fun σ => by rw [aux_sym_1555, aux_sym_1555, aux_eq_lem_8533]; exact y2 : aux_decl_38 y = aux_decl_38 (Pi.single j 1))]
  · rw [aux_eq_lem_3172, h_step_8056, eq_of_complex_lem_864, mulVec_smul, aux_eq_lem_10052, Function.comp, ι2]
    split_ifs
    exacts [by rw [← aux_sym_838, ← aux_sym_2364, ← aux_eq_lem_10052, ← aux_eq_lem_8101, aux_sym_4448, eq_of_complex_lem_864, map_smul], by simp]
  · rw [ex v (∑ τ ∈ T, S τ (ι (Θ *ᵥ S τ.symm v))) fun ρ => ?_]
    · exact sum_mem fun τ _ => a τ _ (aux_le_lem_4531 (comap_of_linear_map_complex_lem ιB aux_lem_24185) (fun i => ⟨aux_mem_lem_1976 i, aux_mem_lem_1644 i⟩) (Set.mem_of_eq_of_mem (h_step_27277 _).symm (p1 _)))
    obtain ⟨σ, b, c⟩ := T1 ρ.symm
    have d : (σ.trans ρ) θ = θ := ρ.eq_symm_apply.1 c
    rw [map_sum, mulVec_sum, Finset.sum_eq_single_of_mem σ b fun τ u w => by
      rw [aux_eq_lem_10052, ι2, if_neg fun e => w (aux_sym_1183 τ u σ b (ρ.injective (e.trans d.symm)))], aux_eq_lem_10052, ι2, if_pos d, fx' _ d, h_step_27277, ← aux_eq_lem_10052, aux_eq_lem_4214]
theorem aux_sym_1104 (h : J ∈ aux_sym_8060 L') {e f : Fin r → aux_sym_3583 m ℂ} {π : aux_sym_3583 m ℂ →ₗ[ℂ] aux_sym_3583 m ℂ} (p1 : ∀ x, π x ∈ aux_sym_5737 L' e f) (p2 : ∀ w ∈ aux_sym_5737 L' e f, π w = w)
    (aux_sym_838 : ∀ x y, B L' (π x) (π y) = B L' x (π y)) : (∀ x y, B L' x (π y) = B L' (π x) y) ∧
      ∀ y, (∀ i, B L' (Sum.elim e f i) y = 0) ↔ π y = 0 := by
  have a : ∀ x y, B L' x (π y) = B L' (π x) y := fun x y => by rw [← aux_sym_838, aux_sym_144, aux_sym_838, ← aux_sym_144]
  refine ⟨a, fun y => ⟨fun k => eq_zero_of_complex_lem_170 h fun z => (a y z).symm.trans (aux_le_lem_4531 (aux_sym_1508 (V := ⊤) (W := ⊥) (fun _ _ _ _ => trivial) aux_lem_33340 y) (fun i =>
    ⟨⟨trivial, (aux_sym_144 _ _).trans (neg_eq_zero.2 (k (.inl i)))⟩, trivial, (aux_sym_144 _ _).trans (neg_eq_zero.2 (k (.inr i)))⟩) (p1 z)).2, fun k i => ?_⟩⟩
  rw [← p2 (Sum.elim e f i) (by cases i; exacts [aux_mem_lem_1976 _, aux_mem_lem_1644 _]), ← a, k, map_zero]
end aux_sym_6671.LT.A
