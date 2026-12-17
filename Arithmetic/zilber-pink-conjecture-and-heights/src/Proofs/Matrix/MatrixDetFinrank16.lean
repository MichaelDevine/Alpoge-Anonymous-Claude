import Proofs.Matrix.MatrixComplexNorm34

set_option autoImplicit false
noncomputable section
namespace aux_sym_2281.AuxNs3645
open Matrix Complex AuxNs383 Finset aux_sym_2281.B aux_sym_2281.AuxNs2912
open aux_sym_9078 (aux_sym_3628 AuxNs196 aux_sym_5458 Lie aux_sym_6975 aux_sym_47 den auxDef_6068 aux_sym_108 aux_sym_5808 aux_sym_822 toR aux_sym_345 aux_sym_7570 aux_sym_5355 aux_sym_4713 aux_sym_19 aux_sym_2941 AuxNs382 AuxNs459 aux_sym_6390 aux_sym_1764 aux_sym_9137 aux_sym_5787 aux_sym_179)
open aux_sym_6671 (MatrixSumStruct ad aux_sym_9261 aux_sym_8060 aux_sym_94 aux_sym_3558 aux_sym_2504 AuxNs564 auxDef_4889 AuxNs326)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g n m : ℕ} {L : MatrixSumStruct n} {J₀ : Fin n → ℝ}

open aux_sym_9078 (toC aux_sym_6817 auxDef_3694 co auxDef_12087 aux_sym_2528 slice aux_sym_1179 aux_sym_9036)

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {x : E} {κ μ ν ι : Type}
def aux_sym_10665 (f : E → Matrix κ μ ℂ) (x : E) : Prop := ∀ i j, AnalyticAt ℂ (fun y => f y i j) x
theorem aux_sym_10665.const (A : Matrix κ μ ℂ) : aux_sym_10665 (fun _ => A) x := fun _ _ => analyticAt_const
theorem aux_sym_10665.add {f f' : E → Matrix κ μ ℂ} (h : aux_sym_10665 f x) (h' : aux_sym_10665 f' x) : aux_sym_10665 (fun y => f y + f' y) x :=
  fun i j => (h i j).add (h' i j)
theorem aux_sym_10665.aux_sym_60 {f f' : E → Matrix κ μ ℂ} (h : aux_sym_10665 f x) (h' : aux_sym_10665 f' x) : aux_sym_10665 (fun y => f y - f' y) x :=
  fun i j => (h i j).sub (h' i j)
theorem aux_sym_10665.smul {f : E → Matrix κ μ ℂ} (z : ℂ) (h : aux_sym_10665 f x) : aux_sym_10665 (fun y => z • f y) x :=
  fun i j => (analyticAt_const (v := z)).mul (h i j)
theorem aux_sym_10665.mul [Fintype μ] {f : E → Matrix κ μ ℂ} {f' : E → Matrix μ ν ℂ} (h : aux_sym_10665 f x) (h' : aux_sym_10665 f' x) :
    aux_sym_10665 (fun y => f y * f' y) x := fun i j => Finset.analyticAt_fun_sum _ fun k _ => (h i k).mul (h' k j)
theorem aux_sym_10665.aux_decl_6 [Fintype κ] [Fintype μ] (x : κ → μ → ℂ) : aux_sym_10665 (fun y : κ → μ → ℂ => of y) x := fun i j =>
  ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ => ℂ) j).comp
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ => μ → ℂ) i)).analyticAt x
theorem aux_sym_10665.aux_decl_151 [Fintype κ] [Fintype μ] {f : E → Matrix κ μ ℂ} (h : aux_sym_10665 f x) : AnalyticAt ℂ (fun y i j => f y i j) x :=
  AnalyticAt.pi fun i => AnalyticAt.pi fun j => h i j
theorem aux_sym_10665.aux_sym_378 [Fintype κ] [Fintype μ] (l : Matrix κ μ ℂ →ₗ[ℂ] Matrix ν ι ℂ) {f : E → Matrix κ μ ℂ} (h : aux_sym_10665 f x) :
    aux_sym_10665 (fun y => l (f y)) x := fun i j => ((LinearMap.toContinuousLinearMap ((entryLinearMap ℂ ℂ i j ∘ₗ l) ∘ₗ
      (Matrix.ofLinearEquiv ℂ).toLinearMap)).analyticAt _).comp h.aux_decl_151
variable [Fintype κ] [DecidableEq κ] {f : E → Matrix κ κ ℂ}
theorem aux_sym_10665.det (h : aux_sym_10665 f x) : AnalyticAt ℂ (fun y => (f y).det) x := by
  simp only [det_apply']
  exact Finset.analyticAt_fun_sum _ fun σ _ => analyticAt_const.mul (Finset.analyticAt_fun_prod _ fun i _ => h _ _)
theorem aux_sym_10665.aux_decl_130 (h : aux_sym_10665 f x) (d : (f x).det ≠ 0) : aux_sym_10665 (fun y => (f y)⁻¹) x := fun i j => by
  have e : ∀ A : Matrix κ κ ℂ, A.det⁻¹ * (A.updateRow j (Pi.single i 1)).det = A⁻¹ i j := fun A => by
    rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, adjugate_apply]; rfl
  refine ((h.det.inv d).mul (aux_sym_10665.det (f := fun u => (f u).updateRow j (Pi.single i 1)) fun a b => ?_)).congr
    (Filter.Eventually.of_forall fun u => e _)
  by_cases u : a = j
  · exact (analyticAt_const (v := (Pi.single i 1 : κ → ℂ) b)).congr
      (Filter.Eventually.of_forall fun _ => (updateRow_apply.trans (if_pos u)).symm)
  · exact (h a b).congr (Filter.Eventually.of_forall fun _ => (updateRow_apply.trans (if_neg u)).symm)
end

theorem aux_sym_2639 (h : J₀ ∈ aux_sym_8060 L) : aux_sym_8258 L J₀ * (aux_sym_8258 L J₀ * aux_sym_8258 L J₀) = -aux_sym_8258 L J₀ := by
  have := congrArg ofRealHom.mapMatrix h.1
  rw [pow_three, map_mul, map_mul, map_neg] at this
  rw [aux_sym_8258, ← complex_eq_lem_93]
  exact this

theorem aux_decl_210 (h : J₀ ∈ aux_sym_8060 L) : ∃ (B : Matrix (Fin n) (Fin (aux_sym_3558 L J₀)) ℂ) (C : Matrix (Fin (aux_sym_3558 L J₀)) (Fin n) ℂ),
    C * B = 1 ∧ ∀ v, aux_sym_8258 L J₀ *ᵥ v = I • v ↔ ∃ w, B *ᵥ w = v := by
  let F := LinearMap.ker ((aux_sym_8258 L J₀).mulVecLin - I • LinearMap.id)
  have hF : ∀ v, v ∈ F ↔ aux_sym_8258 L J₀ *ᵥ v = I • v := fun v => sub_eq_zero
  have re : ∀ (l : ℂ →ₗ[ℝ] ℝ) (v : Fin n → ℂ), (ad L ℝ J₀ *ᵥ fun i => l (v i)) = fun i => l ((aux_sym_8258 L J₀ *ᵥ v) i) :=
    fun l v => funext fun i => by
      rw [aux_sym_8258, ← complex_eq_lem_93]
      simp only [mulVec, dotProduct, map_sum, map_apply]
      exact sum_congr rfl fun k _ => (l.map_smul _ _).symm.trans (congrArg l real_smul)
  let ψ : F →ₗ[ℝ] (Fin n → ℝ) := (imLm.compLeft (Fin n)).comp (F.subtype.restrictScalars ℝ)
  have aux_sym_7635 : Function.Injective ψ := (injective_iff_map_eq_zero _).2 fun v e => Subtype.ext (funext fun i => by
    have a := congrFun (re imLm v.1) i
    rw [show (fun i => imLm (v.1 i)) = 0 from e, mulVec_zero, (hF _).1 v.2] at a
    exact Complex.ext (by simpa using a.symm) (congrFun e i))
  have aux_sym_4725 : ψ.range = (ad L ℝ J₀).mulVecLin.range := le_antisymm (by
    rintro _ ⟨v, rfl⟩
    refine ⟨fun i => (-reLm) (v.1 i), (re _ _).trans (funext fun i => ?_)⟩
    rw [(hF _).1 v.2]
    show _ = (v.1 i).im
    simp) (by
    rintro _ ⟨y, rfl⟩
    have aux_sym_1371 : ∀ y : Fin n → ℝ, (aux_sym_8258 L J₀ *ᵥ fun i => (y i : ℂ)) = fun i => ((ad L ℝ J₀ *ᵥ y) i : ℂ) := fun y =>
      funext fun i => by rw [aux_sym_8258, ← complex_eq_lem_93]; simp [mulVec, dotProduct]
    refine ⟨⟨aux_sym_8258 L J₀ *ᵥ aux_sym_8258 L J₀ *ᵥ (fun i => (y i : ℂ)) + I • aux_sym_8258 L J₀ *ᵥ fun i => (y i : ℂ), (hF _).2 ?_⟩, funext fun i => ?_⟩
    · rw [mulVec_add, mulVec_smul, smul_add, smul_smul, I_mul_I, neg_one_smul, add_comm, mulVec_mulVec, mulVec_mulVec,
        aux_sym_2639 h, neg_mulVec]
    · show ((aux_sym_8258 L J₀ *ᵥ aux_sym_8258 L J₀ *ᵥ (fun i => (y i : ℂ)) + I • aux_sym_8258 L J₀ *ᵥ fun i => (y i : ℂ)) i).im = _
      rw [aux_sym_1371, aux_sym_1371]
      simp)
  have d : Module.finrank ℂ F = aux_sym_3558 L J₀ := by
    rw [aux_sym_3558, Matrix.rank, ← aux_sym_4725, LinearMap.finrank_range_of_inj aux_sym_7635, finrank_real_of_complex]
    omega
  let b := (Module.finBasisOfFinrankEq ℂ F d).equivFun.symm
  obtain ⟨l, hl⟩ := (F.subtype ∘ₗ b.toLinearMap).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 (Subtype.val_injective.comp b.injective))
  refine ⟨LinearMap.toMatrix' (F.subtype ∘ₗ b.toLinearMap), LinearMap.toMatrix' l, by
    rw [← LinearMap.toMatrix'_comp, hl, LinearMap.toMatrix'_id], fun v => ?_⟩
  simp only [LinearMap.toMatrix'_mulVec, ← hF]
  exact ⟨fun u => ⟨b.symm ⟨v, u⟩, congrArg Subtype.val (b.apply_symm_apply _)⟩, fun ⟨w, e⟩ => e ▸ (b w).2⟩

theorem aux_eq_lem_4159 {k l : Type} [Fintype l] [DecidableEq l] {A B : Matrix k l ℂ} (h : ∀ v, A *ᵥ v = B *ᵥ v) : A = B :=
  Matrix.ext fun i j => by simpa using congrFun (h (Pi.single j 1)) i

theorem aux_sym_7649 (pt : auxDef_2992) (aux_sym_1139 : auxDef_3747) : auxDef_12162 := by
  intro g n m L J₀ c h
  obtain ⟨B, C, aux_sym_3044, hB⟩ := aux_decl_210 h
  have e0 : aux_sym_8258 L J₀ * B = I • B := aux_eq_lem_4159 fun v => by rw [← mulVec_mulVec, smul_mulVec]; exact (hB _).2 ⟨v, rfl⟩
  obtain ⟨l, hl⟩ := (aux_sym_3178 ℂ c).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 (aux_injective_lem_357 c))
  obtain ⟨ζ, hζ⟩ : ∃ ζ : aux_sym_3628 g →ₗ[ℂ] (Fin n → ℂ), ∀ s ∈ slice c.aux_sym_260 c.τ₀, aux_sym_3178 ℂ c (ζ s) = aux_sym_6817 c.τ₀ s ∧
      aux_sym_8258 L J₀ *ᵥ ζ s = -(I • ζ s) :=
    ⟨l ∘ₗ mulRightLinearMap _ ℂ (aux_sym_9036 (aux_sym_2528 c.τ₀)) ∘ₗ mulLeftLinearMap _ ℂ (aux_sym_1179 (aux_sym_2528 c.τ₀)), fun s hs => by
      obtain ⟨-, z, _, r, -, -, -, e⟩ := split c hs
      obtain rfl : l (aux_sym_6817 c.τ₀ s) = z := (congrArg l r.symm).trans (LinearMap.congr_fun hl z)
      exact ⟨r, e⟩⟩
  have aux_sym_549 : aux_sym_9261 L ℂ * aux_sym_8258 L J₀ = -((aux_sym_8258 L J₀)ᵀ * aux_sym_9261 L ℂ) := eq_neg_of_add_eq_zero_right (aux_eq_zero_lem_1453 _)
  obtain ⟨μ, hμ⟩ := ((mulRightLinearMap _ ℂ B ∘ₗ aux_sym_5248 L ℂ ∘ₗ ζ).domRestrict (slice c.aux_sym_260 c.τ₀)).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot'.2 fun s e => by
      obtain ⟨r, z⟩ := hζ s.1 s.2
      have a : ∀ v, ζ s.1 ⬝ᵥ aux_sym_9261 L ℂ *ᵥ aux_sym_8258 L J₀ *ᵥ v = I * ζ s.1 ⬝ᵥ aux_sym_9261 L ℂ *ᵥ v := fun v => by
        rw [mulVec_mulVec, aux_sym_549, neg_mulVec, ← mulVec_mulVec, dotProduct_neg, dotProduct_mulVec, vecMul_transpose, z,
          neg_dotProduct, neg_neg, smul_dotProduct, smul_eq_mul]
      have b : ∀ v, ζ s.1 ⬝ᵥ aux_sym_9261 L ℂ *ᵥ v = 0 := fun v => by
        obtain ⟨w, u⟩ := (hB (aux_sym_8258 L J₀ *ᵥ aux_sym_8258 L J₀ *ᵥ v + I • aux_sym_8258 L J₀ *ᵥ v)).1 (by
          rw [mulVec_add, mulVec_smul, smul_add, smul_smul, I_mul_I, neg_one_smul, add_comm, mulVec_mulVec, mulVec_mulVec,
            aux_sym_2639 h, neg_mulVec])
        have z0 : ad L ℂ (ζ s.1) *ᵥ B *ᵥ w = 0 := by rw [mulVec_mulVec, show ad L ℂ (ζ s.1) * B = 0 from e, zero_mulVec]
        have aux_sym_7014 := a (B *ᵥ w)
        rw [aux_eq_lem_10312, mulVec_neg, mulVec_mulVec, eq_neg_of_add_eq_zero_right (aux_eq_zero_lem_1453 (B *ᵥ w)), neg_mulVec, neg_neg,
          ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, aux_eq_lem_10312, z0, neg_zero, zero_dotProduct, u, mulVec_add,
          mulVec_smul, dotProduct_add, dotProduct_smul, a, a, smul_eq_mul] at aux_sym_7014
        linear_combination (-I / 2) * aux_sym_7014 - (I ^ 2 - 1) * (ζ s.1 ⬝ᵥ aux_sym_9261 L ℂ *ᵥ v) * I_sq
      have aux_sym_619 : ζ s.1 = 0 := eq_zero_of_vecMul_eq_zero (det_ne_zero_lem_7 h) (funext fun i => by
        have := b (Pi.single i 1)
        rwa [dotProduct_mulVec, dotProduct_single_one] at this)
      rw [aux_sym_619, map_zero] at r
      exact Subtype.ext (((aux_sym_9078.aux_lem_2932 g _ c.mem).2.1 0 (zero_mem _) (by simp [aux_sym_2941])).unique
        ⟨(split c s.2).1, by rw [auxDef_3694, ← r]; exact Matrix.ext fun _ _ => by simp⟩
        ⟨isSymm_zero, Matrix.ext fun _ _ => by simp [auxDef_3694, aux_sym_6817]⟩))
  obtain ⟨l1, aux_sym_1247, aux_sym_2187, -⟩ := aux_sym_9078.aux_lem_3374 g _ c.mem
  let U : aux_sym_2504 L J₀ → Matrix (Fin (aux_sym_3558 L J₀)) (Fin (aux_sym_3558 L J₀)) ℂ := fun F =>
    C * (-(2 : ℂ)⁻¹ • (aux_sym_8258 L J₀ * aux_sym_8258 L J₀ + I • aux_sym_8258 L J₀)) * of F
  let S : aux_sym_2504 L J₀ → aux_sym_3628 g := fun F => ((slice c.aux_sym_260 c.τ₀).subtype ∘ₗ μ) ((1 + aux_sym_8258 L J₀ * aux_sym_8258 L J₀) * of F * (U F)⁻¹)
  have aux_sym_3389 : aux_sym_2971 L (ζ (co c.τ₀ c.τ₀)) * B = B := by
    rw [aux_sym_2187, map_zero, aux_sym_2971, aux_eq_lem_15803, map_zero, mul_zero, smul_zero, add_zero, add_zero, Matrix.one_mul]
  have key : ∀ τ x, c.aux_sym_9773 τ x → AuxNs564 L J₀ x (aux_sym_2971 L (ζ (co c.τ₀ τ)) * B :) ∧
      Bᴴ * aux_sym_9261 L ℂ * (aux_sym_2971 L (ζ (co c.τ₀ τ)) * B) = Bᴴ * aux_sym_9261 L ℂ * B ∧ ∀ F, AuxNs564 L J₀ x F → S F = co c.τ₀ τ ∧
        (U F).det ≠ 0 ∧ of F = aux_sym_2971 L (ζ (co c.τ₀ τ)) * B * U F := fun τ x o => by
    obtain ⟨hs, hc⟩ := aux_sym_7565 o
    obtain ⟨r, z⟩ := hζ _ hs
    obtain ⟨aux_sym_7635, hc⟩ := hc _ r
    have mu : ((slice c.aux_sym_260 c.τ₀).subtype ∘ₗ μ) (ad L ℂ (ζ (co c.τ₀ τ)) * B) = co c.τ₀ τ :=
      congrArg Subtype.val (LinearMap.congr_fun hμ ⟨_, hs⟩)
    have cm : aux_sym_8258 L J₀ * ad L ℂ (ζ (co c.τ₀ τ)) = ad L ℂ (ζ (co c.τ₀ τ)) * aux_sym_8258 L J₀ - I • ad L ℂ (ζ (co c.τ₀ τ)) := by
      rw [sub_eq_add_neg, ← sub_eq_iff_eq_add', ← aux_eq_lem_5927, z, aux_eq_lem_15803, aux_eq_lem_15803, map_neg, map_smul]
    have ex : aux_sym_2971 L (ζ (co c.τ₀ τ)) * B = B + ad L ℂ (ζ (co c.τ₀ τ)) * B +
        (2 : ℂ)⁻¹ • (ad L ℂ (ζ (co c.τ₀ τ)) * (ad L ℂ (ζ (co c.τ₀ τ)) * B)) := by
      rw [aux_sym_2971, Matrix.add_mul, Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_assoc]
    have e1 : aux_sym_8258 L J₀ * (ad L ℂ (ζ (co c.τ₀ τ)) * B) = 0 := by
      rw [← Matrix.mul_assoc, cm, Matrix.sub_mul, Matrix.mul_assoc, e0, Matrix.mul_smul, Matrix.smul_mul, sub_self]
    generalize ad L ℂ (ζ (co c.τ₀ τ)) * B = B₁ at mu ex e1
    have e2 : aux_sym_8258 L J₀ * (ad L ℂ (ζ (co c.τ₀ τ)) * B₁) = -I • (ad L ℂ (ζ (co c.τ₀ τ)) * B₁) := by
      rw [← Matrix.mul_assoc, cm, Matrix.sub_mul, Matrix.mul_assoc, e1, Matrix.mul_zero, Matrix.smul_mul, zero_sub, neg_smul]
    generalize ad L ℂ (ζ (co c.τ₀ τ)) * B₁ = B₂ at ex e2
    generalize aux_sym_2971 L (-ζ (co c.τ₀ τ)) = X' at aux_sym_7635
    generalize aux_sym_2971 L (ζ (co c.τ₀ τ)) = X at aux_sym_7635 hc ex
    have p1 : (-(2 : ℂ)⁻¹ • (aux_sym_8258 L J₀ * aux_sym_8258 L J₀ + I • aux_sym_8258 L J₀)) * (X * B) = B := by
      simp only [ex, Matrix.smul_mul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc, Matrix.mul_smul, e0, e1, e2,
        Matrix.mul_zero]
      ext p q
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul]
      linear_combination (-B p q) * I_mul_I
    have p0 : (1 + aux_sym_8258 L J₀ * aux_sym_8258 L J₀) * (X * B) = B₁ := by
      simp only [ex, Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc, Matrix.mul_smul, e0, e1, e2, Matrix.mul_zero,
        Matrix.one_mul]
      ext p q
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul]
      linear_combination (B p q + 2⁻¹ * B₂ p q) * I_mul_I
    have aux_sym_6869 : Bᴴ * aux_sym_9261 L ℂ * aux_sym_8258 L J₀ = I • (Bᴴ * aux_sym_9261 L ℂ) := by
      rw [Matrix.mul_assoc, aux_sym_549, Matrix.mul_neg, ← Matrix.mul_assoc, show (aux_sym_8258 L J₀)ᵀ = (aux_sym_8258 L J₀)ᴴ by
        rw [aux_sym_8258, ← complex_eq_lem_93]; exact Matrix.ext fun _ _ => (conj_ofReal _).symm, ← conjTranspose_mul, e0, conjTranspose_smul,
        Matrix.smul_mul, ← neg_smul, star_def, conj_I, neg_neg]
    refine ⟨⟨(pt g n m L J₀ c h τ o.1).elim fun y u => aux_injective_lem_323 c (u.2.2.symm.trans o.2) ▸ u.1, ?_, ?_⟩, ?_, fun F f => ?_⟩
    · show (ad L ℝ x).map ofReal * (X * B) = I • (X * B)
      exact aux_eq_lem_4159 fun v => by
        rw [complex_eq_lem_93, smul_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]; exact (hc _).1 ((hB _).2 ⟨v, rfl⟩)
    · refine le_antisymm (rank_le_width (X * B)) (le_trans ?_ (rank_mul_le_right (C * X') (X * B)))
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc X', mul_eq_one_comm.1 aux_sym_7635, Matrix.one_mul, aux_sym_3044, rank_one, Fintype.card_fin]
    · refine Eq.trans (Eq.symm ?_) (congrArg (fun M => Bᴴ * aux_sym_9261 L ℂ * M) p1)
      beta_reduce
      generalize X * B = Z
      generalize Bᴴ * aux_sym_9261 L ℂ = K at aux_sym_6869
      rw [← Matrix.mul_assoc, Matrix.mul_smul, Matrix.mul_add, Matrix.mul_smul, ← Matrix.mul_assoc K, aux_sym_6869,
        Matrix.smul_mul I K, aux_sym_6869, ← two_smul ℂ, smul_smul, smul_smul, smul_smul,
        show -(2 : ℂ)⁻¹ * 2 * I * I = 1 by linear_combination -I_mul_I, one_smul]
    have aux_sym_4166 : ∀ v, X *ᵥ X' *ᵥ v = v := fun v => by rw [mulVec_mulVec, aux_sym_7635, one_mulVec]
    have f1 : of F = X * B * (C * X' * of F) := aux_eq_lem_4159 fun v => by
      obtain ⟨w, u⟩ := (hB _).1 ((hc (X' *ᵥ of F *ᵥ v)).2 (by
        rw [aux_sym_4166, mulVec_mulVec, aux_sym_8258, ← complex_eq_lem_93, f.2.1, smul_mulVec]))
      simp only [← mulVec_mulVec]
      rw [← u, mulVec_mulVec w C, aux_sym_3044, one_mulVec, u, aux_sym_4166]
    generalize C * X' * of F = u at f1
    have f2 : U F = u := by
      show C * _ * of F = u
      rw [f1, Matrix.mul_assoc, ← Matrix.mul_assoc _ (X * B), p1, ← Matrix.mul_assoc, aux_sym_3044, Matrix.one_mul]
    have aux_sym_2616 : u.det ≠ 0 := fun e => by
      obtain ⟨v, v1, v2⟩ := exists_mulVec_eq_zero_iff.2 e
      have := aux_lem_114 f.2.2 (u := vecMulVec v v) (v := 0) (by
        rw [f1, Matrix.mul_assoc, mul_vecMulVec, v2, zero_vecMulVec, Matrix.mul_zero, Matrix.mul_zero])
      exact v1 (funext fun i => mul_self_eq_zero.1 (congrFun (congrFun this i) i))
    refine ⟨Eq.trans ?_ mu, f2.symm ▸ aux_sym_2616, f2.symm ▸ f1⟩
    show ((slice c.aux_sym_260 c.τ₀).subtype ∘ₗ μ) (_ * of F * (U F)⁻¹) = _
    rw [f2, f1, ← Matrix.mul_assoc, p0, mul_nonsing_inv_cancel_right _ _ aux_sym_2616.isUnit]
  have aux_sym_8046 : ∀ F, aux_sym_10665 U F := fun F => (aux_sym_10665.const _).mul (aux_sym_10665.aux_decl_6 F)
  refine ⟨fun τ => (aux_sym_2971 L (ζ (co c.τ₀ τ)) * B :), fun F => auxDef_12087 c.τ₀ (S F), fun F => (U F).det, fun p q τ u => ?_,
    fun F ⟨x, f⟩ => ?_, fun F _ => (aux_sym_8046 F).det.analyticWithinAt, fun τ x o => ⟨(key τ x o).1, ?_, fun F f => ?_⟩⟩
  · have d : (of τ - aux_sym_2528 c.τ₀).det ≠ 0 := fun e => (aux_sym_1247 _ (l1 _ u.1).1).2.2 (by
      rw [co, add_sub_cancel, det_nonsing_inv, e, Ring.inverse_zero])
    have a := aux_sym_10665.aux_sym_378 (aux_sym_5248 L ℂ ∘ₗ ζ) (((((aux_sym_10665.aux_decl_6 τ).aux_sym_60 (aux_sym_10665.const _)).aux_decl_130 d)).aux_sym_60 (aux_sym_10665.const (c.τ₀ - aux_sym_2528 c.τ₀)⁻¹))
    exact (((((aux_sym_10665.const 1).add a).add ((a.mul a).smul (2 : ℂ)⁻¹)).mul (aux_sym_10665.const B)) p q).differentiableAt.differentiableWithinAt
  · obtain ⟨τ, o⟩ := aux_sym_1139 g n m L J₀ c h x f.1
    obtain ⟨e1, e2, -⟩ := (key τ x o).2.2 F f
    have a : aux_sym_10665 S F := aux_sym_10665.aux_sym_378 _ (((aux_sym_10665.const _).mul (aux_sym_10665.aux_decl_6 F)).mul ((aux_sym_8046 F).aux_decl_130 e2))
    exact ((aux_sym_10665.const (aux_sym_2528 c.τ₀)).add (((aux_sym_10665.const _).add a).aux_decl_130
      (by rw [e1]; exact (aux_sym_1247 _ (l1 _ o.1.1).1).2.2))).aux_decl_151.analyticWithinAt
  · show (aux_sym_2971 L _ * B)ᴴ * _ * (aux_sym_2971 L _ * B) = (aux_sym_2971 L _ * B)ᴴ * _ * (aux_sym_2971 L _ * B)
    rw [aux_sym_3389]
    exact (key τ x o).2.1
  · obtain ⟨e1, e2, aux_sym_7858⟩ := (key τ x o).2.2 F f
    exact ⟨(congrArg (auxDef_12087 c.τ₀) e1).trans (l1 _ o.1.1).2, _, e2, aux_sym_7858, rfl⟩

end aux_sym_2281.AuxNs3645
