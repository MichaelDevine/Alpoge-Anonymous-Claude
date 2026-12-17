import Proofs.IntermediateField.IntermediateFieldMatrixTrace3
import Proofs.Matrix.MatrixSubmodule5

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.LT.A
open Matrix aux_sym_6671.L aux_sym_6671.Lie Complex
variable {n m r : ℕ} {L : MatrixSumStruct n} {L' : MatrixSumStruct m} {E E' : IntermediateField ℚ ℂ} {A : Matrix (Fin r) (Fin r) ℤ} {J : aux_sym_3583 m ℝ}

theorem eq_zero_of_complex_lem_170 (h : J ∈ aux_sym_8060 L') {x : aux_sym_3583 m ℂ} (z : ∀ y, B L' x y = 0) : x = 0 :=
  aux_eq_zero_lem_300 h (ext_iff_mulVec.2 fun y => (z y).trans (zero_mulVec y).symm)
theorem aux_sym_3763 (h : J ∈ aux_sym_8060 L') (P : AuxNs2409 L' J E' A ⊤) (t : AuxNs2322 L' E A P.e P.f P.c) (cm : aux_sym_3590 E) : ∃ π : aux_sym_3583 m ℂ →ₗ[ℂ] aux_sym_3583 m ℂ,
    (∀ x, π x ∈ aux_sym_5737 L' P.e P.f) ∧ (∀ w ∈ aux_sym_5737 L' P.e P.f, π w = w) ∧ (∀ x y, B L' (π x) (π y) = B L' x (π y)) ∧
      (∀ x y, π (B L' x y) = B L' (π x) (π y)) ∧ ∀ σ, aux_sym_360 E σ (.refl ℂ) → ∀ x, π (S σ x) = S σ (π x) := by
  have i : ∀ x, ∀ w ∈ aux_sym_5737 L' P.e P.f, B L' x w ∈ aux_sym_5737 L' P.e P.f := fun x w => aux_sym_407 P (aux_lem_3956.2 fun _ => trivial)
  choose u u1 aux_sym_8753 using fun j => aux_decl_456 h (fun _ => t.aux_mem_lem_1005) (i _) aux_lem_24185 (i (Pi.single j 1))
  obtain ⟨π, p1, p2⟩ : ∃ π : aux_sym_3583 m ℂ →ₗ[ℂ] aux_sym_3583 m ℂ, (∀ x, π x ∈ aux_sym_5737 L' P.e P.f) ∧ ∀ x, ∀ w ∈ aux_sym_5737 L' P.e P.f, B L' (π x) w = B L' x w :=
    ⟨Fintype.linearCombination ℂ u, fun x => show ∑ j, x j • u j ∈ _ from sum_mem fun j _ => Submodule.smul_mem _ _ (u1 j), fun x w a => LinearMap.congr_fun
      (f := (B L').flip w ∘ₗ Fintype.linearCombination ℂ u) (g := (B L').flip w) ((Pi.basisFun ℂ _).ext fun j => by
        have := aux_sym_8753 j w a
        rw [map_sub, LinearMap.sub_apply, sub_eq_zero] at this
        simpa using this.symm) x⟩
  have ch : ∀ x, ∀ v ∈ aux_sym_5737 L' P.e P.f, (∀ w ∈ aux_sym_5737 L' P.e P.f, B L' v w = B L' x w) → π x = v := fun x v a b =>
    sub_eq_zero.1 (eq_zero_of_complex_lem_170 h fun y => by
      rw [aux_sym_144, ← p2 y _ (sub_mem (p1 x) a), aux_sym_144, map_sub, LinearMap.sub_apply, p2 x _ (p1 y), b _ (p1 y), sub_self, neg_neg])
  refine ⟨π, p1, fun w a => ch w w a fun _ _ => rfl, fun x y => p2 x _ (p1 y), fun x y => ch _ _ (i _ _ (p1 y)) fun w a => ?_,
    fun σ p x => ch _ _ (t.mem_of_complex_lem_135 cm p (p1 x)) fun w a => ?_⟩
  · rw [eq_sub_of_add_eq (aux_sym_7980 x y w).symm, eq_sub_of_add_eq (aux_sym_7980 (π x) (π y) w).symm, p2 x w a, p2 y w a, p2 x _ (i y w a),
      p2 y _ (i x w a)]
  · rw [← aux_eq_lem_4214 σ w, ← aux_eq_lem_8101, ← aux_eq_lem_8101, p2 _ _ (t.mem_of_complex_lem_135 cm (fun u v w => σ.symm_apply_eq.2 (p u v w).symm) a)]

theorem aux_decl_110 {Θ : Matrix (Fin m) (Fin n) ℂ} {Ω : aux_sym_5046 n ℤ} {θ : ℂ} (h : ∀ x, Θ *ᵥ aux_sym_10798 Ω *ᵥ x = θ • Θ *ᵥ x) (h_step_28617 : θ ∈ E)
    (s : Finset ℂ) (a : ∀ z ∈ s, z ∈ E) : ∃ Q : aux_sym_3583 n ℂ →ₗ[ℂ] aux_sym_3583 n ℂ, (∀ v, AuxStruct101 E v → AuxStruct101 E (Q v)) ∧
      ∀ (σ : aux_sym_5908) v, Θ *ᵥ S σ (Q v) = (∏ z ∈ s, (θ - σ z) / (σ θ - σ z)) • Θ *ᵥ S σ v := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨.id, fun _ => id, by simp⟩
  | insert z s d ih =>
    obtain ⟨Q, aux_sym_1323, aux_sym_1492⟩ := ih fun y b => a y (Finset.mem_insert_of_mem b)
    have b := a z (Finset.mem_insert_self _ _)
    refine ⟨(θ - z)⁻¹ • ((aux_sym_10798 Ω).mulVecLin ∘ₗ Q + -z • Q), fun v c => (((aux_sym_1323 v c).aux_sym_10798 Ω).add ((aux_sym_1323 v c).smul (neg_mem b))).smul
      (inv_mem (sub_mem h_step_28617 b)), fun σ v => ?_⟩
    change Θ *ᵥ S σ ((θ - z)⁻¹ • (aux_sym_10798 Ω *ᵥ Q v + -z • Q v)) = _
    rw [eq_of_complex_lem_864, map_add, eq_of_complex_lem_864, eq_of_complex_lem_467, mulVec_smul, mulVec_add, mulVec_smul, h, aux_sym_1492, Finset.prod_insert d, map_inv₀, map_sub, map_neg,
      div_eq_mul_inv (θ - σ z)]
    module

theorem of_submodule_linear_map_lem_5 (π : aux_sym_3583 m ℂ →ₗ[ℂ] aux_sym_3583 m ℂ) {θ : ℂ} (i : IsIntegral ℤ θ) {Λ : Submodule ℤ (aux_sym_3583 m ℂ)}
    (le : ∀ N : AddSubgroup (aux_sym_3583 m ℂ), (∀ (k : ℕ) x, θ ^ k • π (aux_sym_364 x) ∈ N) → ∀ v ∈ Λ, v ∈ N) : Λ.FG := by
  obtain ⟨F, aux_sym_5369, aux_sym_4354⟩ : ∃ F : Fin m → Submodule ℤ (aux_sym_3583 m ℂ), (∀ j, (F j).FG) ∧ ∀ j, ∀ a ∈ Algebra.adjoin ℤ {θ},
      a • π (Pi.single j 1) ∈ F j := ⟨_, fun j => i.fg_adjoin_singleton.map
    ((LinearMap.toSpanSingleton ℂ _ (π (Pi.single j 1))).restrictScalars ℤ), fun j a u => ⟨a, u, rfl⟩⟩
  refine isNoetherian_submodule.1 (isNoetherian_of_fg_of_noetherian _ (Submodule.fg_iSup F aux_sym_5369)) Λ fun v u =>
    (le (iSup F).toAddSubgroup (fun k x => ?_) v u :)
  rw [pi_eq_sum_univ' (aux_sym_364 x), map_sum, Finset.smul_sum]
  refine sum_mem fun j _ => ?_
  rw [map_smul, smul_smul]
  exact Submodule.mem_iSup_of_mem j (aux_sym_4354 j _ (mul_mem (pow_mem (Algebra.self_mem_adjoin_singleton ℤ θ) k) (intCast_mem _ (x j))))
theorem aux_sym_7269 {π : aux_sym_3583 m ℂ →ₗ[ℂ] aux_sym_3583 m ℂ} (p : ∀ x y, π (B L' x y) = B L' (π x) (π y)) {θ : ℂ} (i : IsIntegral ℤ θ) :
    ∃ (n : ℕ) (L : MatrixSumStruct n) (Θ : Matrix (Fin m) (Fin n) ℂ) (φ : Matrix (Fin n) (Fin m) ℤ) (Ω : aux_sym_5046 n ℤ),
      (Function.Injective fun x => Θ *ᵥ aux_sym_364 x) ∧ (∀ x y, Θ *ᵥ B L x y = B L' (Θ *ᵥ x) (Θ *ᵥ y)) ∧ (∀ x, Θ *ᵥ aux_sym_10798 φ *ᵥ x = π x) ∧
      (∀ x, Θ *ᵥ aux_sym_10798 Ω *ᵥ x = θ • Θ *ᵥ x) ∧ ∀ N : AddSubgroup (aux_sym_3583 m ℂ), (∀ (k : ℕ) x, θ ^ k • π (aux_sym_364 x) ∈ N) →
        ∀ j, Θ *ᵥ Pi.single j 1 ∈ N := by
  obtain ⟨Λ, le, g⟩ : ∃ Λ : Submodule ℤ (aux_sym_3583 m ℂ), (∀ N : AddSubgroup (aux_sym_3583 m ℂ), (∀ (k : ℕ) x, θ ^ k • π (aux_sym_364 x) ∈ N) →
      ∀ v ∈ Λ, v ∈ N) ∧ ∀ (k : ℕ) x, θ ^ k • π (aux_sym_364 x) ∈ Λ := by
    refine ⟨.span ℤ (Set.range fun q : ℕ × aux_sym_3583 m ℤ => θ ^ q.1 • π (aux_sym_364 q.2)), fun N a v u => ?_,
      fun k x => Submodule.subset_span ⟨(k, x), rfl⟩⟩
    induction u using Submodule.span_induction with
    | mem x b => obtain ⟨q, rfl⟩ := b; exact a _ _
    | zero => exact zero_mem _
    | add _ _ _ _ b c => exact add_mem b c
    | smul _ _ _ b => exact zsmul_mem b _
  have cl : ∀ ψ : aux_sym_3583 m ℂ →ₗ[ℂ] aux_sym_3583 m ℂ, (∀ (k : ℕ) x, ψ (θ ^ k • π (aux_sym_364 x)) ∈ Λ) → ∀ v ∈ Λ, ψ v ∈ Λ := fun ψ a v u =>
    AddSubgroup.mem_comap.1 (le (Λ.toAddSubgroup.comap ψ.toAddMonoidHom) (fun k x => AddSubgroup.mem_comap.2 (a k x)) v u)
  have fg := of_submodule_linear_map_lem_5 π i le
  have c1 := fun (k : ℕ) x => cl (B L' (θ ^ k • π (aux_sym_364 x))) fun l y => by
    rw [map_smul, map_smul, LinearMap.smul_apply, smul_smul, ← pow_add, ← p, ← aux_eq_lem_1060]; exact g _ _
  have c2 := cl (θ • .id) fun k x => by
    rw [LinearMap.smul_apply, LinearMap.id_apply, smul_smul, ← pow_succ']; exact g _ _
  obtain ⟨n, L, Θ, a, b, c⟩ := aux_sym_5846 (L' := L') fg fun x u y v => by
    simpa only [LinearMap.flip_apply] using cl ((B L').flip y) (fun k x => by rw [LinearMap.flip_apply]; exact c1 k x y v) x u
  have d := fun j => (b _).2 ⟨_, congrArg (Θ *ᵥ ·) (aux_eq_lem_14325 j)⟩
  obtain ⟨φ, hφ⟩ := aux_decl_68 π fun j => (b _).1 (by simpa only [pow_zero, one_smul, aux_eq_lem_14325] using g 0 (Pi.single j 1))
  obtain ⟨Ω, h_step_54887⟩ := aux_decl_68 (θ • Θ.mulVecLin) fun j => (b _).1 (by
    simpa only [LinearMap.smul_apply, LinearMap.id_apply, mulVecLin_apply] using c2 _ (d j))
  exact ⟨n, L, Θ, φ, Ω, a, c, hφ, h_step_54887, fun N e j => le N e _ (d j)⟩

theorem aux_lem_10768 (a2 : aux_sym_9078.F.ringHomSubfieldComplexDef_3) : Top.matrixSubmoduleDef_14 := fun m L' J h E' r A P E _ cm le => by
  classical
  have t : AuxNs2322 L' E A P.e P.f P.c := { aux_sym_9805 P with aux_sym_5495 := fun i k => le ((aux_sym_9805 P).aux_sym_5495 i k), aux_sym_2417 := fun i k => le ((aux_sym_9805 P).aux_sym_2417 i k) }
  obtain ⟨π, p1, p2, aux_sym_838, aux_sym_2364, aux_sym_7726⟩ := aux_sym_3763 h P t cm
  obtain ⟨θ, h_step_28617, aux_sym_517, h_step_41897, h_step_18029, T, T1, aux_sym_1183⟩ := aux_sym_734 cm
  obtain ⟨n, L, Θ, φ, Ω, inj, hm, hφ, h_step_54887, ind⟩ := aux_sym_7269 aux_sym_2364 aux_sym_517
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
  refine ⟨n, L, φ, ⟨?_, fun x => ext_iff_mulVec.2 fun y => inj ?_⟩, aux_sym_10658 T (Θ := fun σ => Θ.map σ) h
    (fun σ => pl (σ.trans aux_sym_4629) σ ((cm.2.2 σ θ h_step_28617).2.symm.trans (congrArg σ h_step_41897))) (fun σ x y => by rw [aux_sym_6951, aux_sym_6951, aux_sym_6951, aux_sym_8628, aux_eq_lem_8101])
    (fun σ y => by rw [aux_sym_6951, aux_sym_6951, aux_eq_lem_3172, h_step_8056, aux_eq_lem_8101, aux_eq_lem_4214 σ (aux_sym_135 J)]) (fun x a => aux_sym_8114 x fun ρ => ?_) fun x a => aux_sym_8114 x fun σ => eq_zero_of_complex_lem_170 h fun y => ?_,
    ?_, t'.mk' cm P.aux_sym_1814 (fun σ => (em _).imp_right fun p i j => ⟨F σ p _ _, F σ p _ _⟩) (fun σ i => ex _ _ fun ρ => ?_)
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

end aux_sym_6671.LT.A
