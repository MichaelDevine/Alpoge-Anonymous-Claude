module

public import Proofs.Integration.IntegralMatrixDetLe3
public import Proofs.PowerSeries.PowerSeriesMatrixDet5
public import Proofs.Matrix.MatrixDetSubgroup5
public import Proofs.PowerSeries.PowerSeriesMatrixDetEq

@[expose] public section

namespace AuxNs3512.E
open AuxNs3019 hiding auxDef_10244 AuxNs5506 auxDef_3239 zmodComplexFinsetDef_3 zmodComplexLogDef zmodComplexLogDef_2 zmodFinsetSumDef complexExpDef_6 complexExpDef_4
  finsetSumDef_80 complexDef_141 auxDef_4210 auxDef_5660 zmodFinsetProdDef_2 zmodComplexSumDef_6 auxDef_5051 aux_sym_1679 AuxNs4997
open UpperHalfPlane Matrix Real Function.Periodic
open scoped MatrixGroups Manifold

variable {p : ℕ} [Fact p.Prime] {t : ℕ × ℕ} {N₀ m₀ : ℕ} {c : auxDef_10244 p}
  {F : AuxStruct7 p → matrixZmodDef_42 p → ℍ → ℂ} {ψ : AuxStruct7 p}

theorem aux_eq_lem_7452 (l : aux_sym_5109 p) (τ : ℍ) : zmodComplexDef_5 l τ = complexDef_595 l τ / ModularForm.discriminant τ := by
  cases l <;> simp [zmodComplexDef_5, complexDef_332, zmodDef_184, complexDef_595]

theorem aux_eq_lem_15289 (l : aux_sym_5109 p) : auxDef_4245 (zmodDef_184 l) = auxDef_9423 l := by
  cases l <;> simp [auxDef_4245, zmodDef_184, auxDef_9423]

theorem aux_ne_zero_lem_316 (l : aux_sym_5109 p) (τ : ℍ) : zmodComplexDef_5 l τ ≠ 0 :=
  aux_eq_lem_7452 l τ ▸ div_ne_zero (aux_ne_zero_lem_466 l τ) (ModularForm.discriminant_ne_zero τ)

theorem aux_lem_29718 (l : aux_sym_5109 p) : MDiff (zmodComplexDef_5 l) := by
  rw [funext (aux_eq_lem_7452 l), UpperHalfPlane.mdifferentiable_iff]
  exact (UpperHalfPlane.mdifferentiable_iff.1 (aux_lem_9217 l)).div
    (UpperHalfPlane.mdifferentiable_iff.1 CuspForm.discriminant.holo') fun _ _ => ModularForm.discriminant_ne_zero _

theorem ne_zero_of_zmod_option_lem_2 (n : Option (ZMod p) → ℕ) (τ : ℍ) : zmodComplexOptionDef n τ ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun l _ => pow_ne_zero _ (aux_ne_zero_lem_316 l τ)

theorem of_zmod_option_lem_4 (n : Option (ZMod p) → ℕ) : MDiff (zmodComplexOptionDef n) := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  exact DifferentiableOn.fun_finset_prod fun l _ => (UpperHalfPlane.mdifferentiable_iff.1 (aux_lem_29718 l)).pow _

theorem eq_of_zmod_option_lem_3 (n n' : Option (ZMod p) → ℕ) (τ : ℍ) : zmodComplexOptionDef (n + n') τ = zmodComplexOptionDef n τ * zmodComplexOptionDef n' τ := by
  simp [zmodComplexOptionDef, pow_add, Finset.prod_mul_distrib]

theorem eq_of_zmod_option_lem_2 (n n' : Option (ZMod p) → ℕ) : zmodOptionSumDef (n + n') = zmodOptionSumDef n + zmodOptionSumDef n' := by
  simp [zmodOptionSumDef, add_mul, Finset.sum_add_distrib]

theorem complex_prod_eq_lem_4 (n : aux_sym_5109 p → ℕ) (τ : ℍ) : (p : ℂ) ^ (12 * n none) * zmodComplexOptionDef n τ = ∏ l, complexDef_441 l τ ^ n l := by
  simp only [zmodComplexOptionDef, Fintype.prod_option, complexDef_441, aux_eq_lem_7452, ↓reduceIte, reduceCtorEq, pow_zero, one_mul,
    mul_div_assoc, mul_pow, pow_mul, mul_assoc, one_pow]

theorem det_ne_zero_lem_19 (g : SL(2, ℤ)) : (aux_sym_27 p g.1).det ≠ 0 := by simp [H.aux_sym_615]

theorem complex_eq_lem_127 (g : SL(2, ℤ)) {n n' : aux_sym_5109 p → ℕ} (h : ∀ l, n' (auxDef_6317 (aux_sym_27 p g.1) l) = n l) (τ : ℍ) :
    (p : ℂ) ^ (12 * n' none) * zmodComplexOptionDef n' (g • τ) = (p : ℂ) ^ (12 * n none) * zmodComplexOptionDef n τ := by
  rw [complex_prod_eq_lem_4, complex_prod_eq_lem_4, ← (bijective_of_det_lem (det_ne_zero_lem_19 g)).prod_comp]
  simp only [h, aux_eq_lem_12320]

theorem eq_zero_of_zmod_lem_32 (k : Fin 2) (u : Fin 2 → ZMod p) :
    aux_sym_10420 k none u = if k = 0 then !![0, u 0; 0, u 1] else !![u 1, -u 0; 0, 0] := by
  unfold aux_sym_10420
  split_ifs <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [zmodDef_184, adjugate_fin_two, vecMulVec_apply, one_apply]

theorem eq_zero_of_zmod_lem_39 (k : Fin 2) (κ : ZMod p) (u : Fin 2 → ZMod p) :
    aux_sym_10420 k (some κ) u = if k = 0 then !![u 0, u 0 * κ; u 1, u 1 * κ] else !![u 1 * κ, -(u 0 * κ); -u 1, u 0] := by
  unfold aux_sym_10420
  split_ifs <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [zmodDef_184, adjugate_fin_two, vecMulVec_apply]

theorem det_eq_zero_of_zmod_lem (k : Fin 2) (l : aux_sym_5109 p) (u : Fin 2 → ZMod p) : (aux_sym_10420 k l u).det = 0 := by
  cases l <;> simp only [eq_zero_of_zmod_lem_32, eq_zero_of_zmod_lem_39] <;> split_ifs <;> rw [det_fin_two_of] <;> ring

theorem ne_zero_of_zmod_lem_16 (k : Fin 2) (l : aux_sym_5109 p) {u : Fin 2 → ZMod p} (hu : u ≠ 0) : aux_sym_10420 k l u ≠ 0 := by
  intro h
  refine hu ?_
  have a := congrFun (congrFun h 0) 0
  have b := congrFun (congrFun h 0) 1
  have c := congrFun (congrFun h 1) 0
  have d := congrFun (congrFun h 1) 1
  ext i
  cases l <;> simp only [eq_zero_of_zmod_lem_32, eq_zero_of_zmod_lem_39] at a b c d <;> split_ifs at a b c d <;> fin_cases i <;> simp_all

theorem eq_of_zmod_lem_161 (k : Fin 2) (l : aux_sym_5109 p) (a : ZMod p) (u : Fin 2 → ZMod p) : aux_sym_10420 k l (a • u) = a • aux_sym_10420 k l u := by
  cases l <;> simp only [eq_zero_of_zmod_lem_32, eq_zero_of_zmod_lem_39] <;> split_ifs <;> simp [mul_assoc]

theorem matrix_eq_of_zmod_lem_8 (l : aux_sym_5109 p) (u : Fin 2 → ZMod p) : (aux_sym_10420 0 l u).adjugate = aux_sym_10420 1 l u := rfl
theorem matrix_eq_of_zmod_lem_6 (l : aux_sym_5109 p) (u : Fin 2 → ZMod p) : (aux_sym_10420 1 l u).adjugate = aux_sym_10420 0 l u := AuxStruct7.aux_eq_lem_11378 _

theorem aux_eq_lem_391 (i y : ℕ) (U : Sub p) {a : ZMod p} (ha : a ≠ 0) (X : matrixZmodDef_42 p) (m : ℝ) :
    wt i y U (a • X) m = wt i y U X m := by
  have h : AuxNs2332 U (a • X) ↔ AuxNs2332 U X :=
    ⟨H.of_zmod_lem_252 ha, fun h => H.of_zmod_lem_252 (inv_ne_zero ha) (by rwa [smul_smul, inv_mul_cancel₀ ha, one_smul])⟩
  classical
  exact congrArg₂ (· + ·) (if_congr (U.smul_mem_iff ha) rfl rfl) (if_congr h rfl rfl)

theorem eq_of_det_lem_41 (i y : ℕ) (U : Sub p) {g h : matrixZmodDef_42 p} (hg : g.det ≠ 0) (hh : h.det ≠ 0) (X : matrixZmodDef_42 p) (m : ℝ) :
    wt i y (aux_sym_192 g h U) (g * X * h) m = wt i y U X m := by
  classical
  exact congrArg₂ (· + ·) (if_congr (H.aux_iff_lem_1137 hg hh) rfl rfl) (if_congr (H.iff_of_det_lem_2 hg hh) rfl rfl)

theorem AuxNs5506.aux_sym_200 (H : AuxNs5506 t N₀ m₀ c F) (hψ : ψ.AuxStruct101 t) {X : matrixZmodDef_42 p} (hX : X.det = 0)
    {a : ZMod p} (ha : a ≠ 0) : c ψ 0 (a • X) = c ψ 0 X := by
  by_cases h0 : X = 0
  · rw [h0, smul_zero]
  have h := (H.2.2 ψ hψ).2.2.2.2.2.1
  exact Int.cast_injective (α := ℝ) 
    (by rw [h _ (by simp [hX]) (smul_ne_zero ha h0), h _ hX h0]; exact congrArg _ (aux_eq_lem_391 _ _ ψ ha X 0))

theorem AuxNs5506.aux_eq_lem_7964 (H : AuxNs5506 t N₀ m₀ c F) (hψ : ψ.AuxStruct101 t) (k : Fin 2) (l : aux_sym_5109 p) :
    (aux_sym_2745 k c ψ l : ℤ) = c ψ 0 (aux_sym_10420 k l ![1, 0]) := by
  refine Int.toNat_of_nonneg (Int.cast_nonneg_iff (R := ℝ).1 ?_)
  rw [(H.2.2 ψ hψ).2.2.2.2.2.1 _ (det_eq_zero_of_zmod_lem _ _ _) (ne_zero_of_zmod_lem_16 _ _ (by simp))]
  exact mul_nonneg (Nat.cast_nonneg _) (aux_le_lem_7761 _ _ _ _ _)

theorem AuxNs5506.aux_eq_lem_4638 (H : AuxNs5506 t N₀ m₀ c F) (hψ : ψ.AuxStruct101 t) (k : Fin 2) (l : aux_sym_5109 p) :
    (aux_sym_2745 k c ψ l : ℝ) = N₀ * wt t.1 t.2 ψ (aux_sym_10420 k l ![1, 0]) 0 := by
  rw [← (H.2.2 ψ hψ).2.2.2.2.2.1 _ (det_eq_zero_of_zmod_lem _ _ _) (ne_zero_of_zmod_lem_16 _ _ (by simp)), ← H.aux_eq_lem_7964 hψ, Int.cast_natCast]

theorem iff_of_det_lem (U : Sub p) {g h : matrixZmodDef_42 p} (hg : g.det ≠ 0) (hh : h.det ≠ 0) (X : matrixZmodDef_42 p) :
    AuxStruct7.aux_sym_9380 (aux_sym_192 g h U) (g * X * h) ↔ AuxStruct7.aux_sym_9380 U X := by
  have e : Module.finrank (ZMod p) (aux_sym_192 g h U) = Module.finrank (ZMod p) U :=
    (Submodule.equivMapOfInjective _ (LinearMap.injective_iff_surjective.2 fun A => ⟨_, H.eq_of_det_lem_44 hg hh A⟩)
      U).finrank_eq.symm
  simp only [AuxStruct7.aux_sym_9380, H.aux_iff_lem_1137 hg hh, H.iff_of_det_lem_2 hg hh, e]

theorem eq_of_det_lem_57 {k : Fin 2} {l l' : aux_sym_5109 p} {g h A : matrixZmodDef_42 p} (hg : g.det ≠ 0) (hh : h.det ≠ 0) (hA : A.det ≠ 0)
    (e : ∀ u, g * aux_sym_10420 k l u * h = aux_sym_10420 k l' (A *ᵥ u)) (ψ : AuxStruct7 p) : ext k (aux_sym_192 g h ψ) N₀ l' = ext k ψ N₀ l := by
  classical
  unfold ext
  refine if_congr ⟨fun ⟨u, a, b⟩ => ?_, fun ⟨u, a, b⟩ =>
    ⟨A *ᵥ u, fun z => a (eq_zero_of_mulVec_eq_zero hA z), e u ▸ (iff_of_det_lem ψ hg hh _).2 b⟩⟩ rfl rfl
  have r : A *ᵥ (A⁻¹ *ᵥ u) = u := by rw [mulVec_mulVec, mul_nonsing_inv _ hA.isUnit, one_mulVec]
  exact ⟨A⁻¹ *ᵥ u, fun z => a (by rw [← r, z, mulVec_zero]), (iff_of_det_lem ψ hg hh _).1 (by rwa [e, r])⟩

theorem AuxNs5506.eq_of_det_lem_19 (H : AuxNs5506 t N₀ m₀ c F) (hψ : ψ.AuxStruct101 t) {k : Fin 2} {l l' : aux_sym_5109 p} {g h A : matrixZmodDef_42 p}
    (hg : g.det ≠ 0) (hh : h.det ≠ 0) (hA : A.det ≠ 0) (h0 : A 1 0 = 0)
    (e : ∀ u, g * aux_sym_10420 k l u * h = aux_sym_10420 k l' (A *ᵥ u)) : aux_sym_2745 k c (aux_sym_192 g h ψ) l' = aux_sym_2745 k c ψ l := by
  have a : A 0 0 ≠ 0 := fun z => hA (by simp [det_fin_two, z, h0])
  have r : A *ᵥ ![1, 0] = A 0 0 • ![1, 0] := by
    ext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two, h0]
  refine Nat.cast_injective (R := ℝ) ?_
  rw [H.aux_eq_lem_4638 (ψ := aux_sym_192 g h ψ) (AuxNs3512.H.of_det_lem_22 hg hh hψ), H.aux_eq_lem_4638 hψ]
  exact congrArg _ ((aux_eq_lem_391 _ _ _ a _ 0).symm.trans (by rw [← eq_of_zmod_lem_161, ← r, ← e]; exact eq_of_det_lem_41 _ _ ψ hg hh _ 0))

theorem zmod_ne_zero_of_det_lem_2 {g : matrixZmodDef_42 p} (hg : g.det ≠ 0) (l : aux_sym_5109 p) : ∃ a : ZMod p, a ≠ 0 ∧
    ∀ u, g * aux_sym_10420 1 l u * 1 = aux_sym_10420 1 (auxDef_6317 g l) ((a • (1 : matrixZmodDef_42 p)) *ᵥ u) := by
  have k : ∀ l : aux_sym_5109 p, ∃ ε : ZMod p, ε * ε = 1 ∧ ∀ u, aux_sym_10420 1 l u = ε • vecMulVec (zmodDef_139 l) ![-u 1, u 0] := fun l => by
    cases l
    · exact ⟨-1, by simp, fun u => by
        ext i j; fin_cases i <;> fin_cases j <;> simp [eq_zero_of_zmod_lem_32, zmodDef_139, vecMulVec_apply]⟩
    · exact ⟨1, by simp, fun u => by
        ext i j; fin_cases i <;> fin_cases j <;> simp [eq_zero_of_zmod_lem_39, zmodDef_139, vecMulVec_apply, mul_comm]⟩
  obtain ⟨a, ha, e⟩ := zmod_ne_zero_of_det_lem hg l
  obtain ⟨ε, h1, e1⟩ := k l
  obtain ⟨ε', h2, e2⟩ := k (auxDef_6317 g l)
  refine ⟨ε * a * ε', mul_ne_zero (mul_ne_zero (left_ne_zero_of_mul_eq_one h1) ha) (left_ne_zero_of_mul_eq_one h2),
    fun u => ?_⟩
  rw [smul_mulVec, one_mulVec, eq_of_zmod_lem_161, e1, e2, mul_one, Matrix.mul_smul, mul_vecMulVec, e, smul_vecMulVec, smul_smul,
    smul_smul, mul_assoc _ ε', h2, mul_one]

theorem det_ne_zero_of_zmod_lem_2 {s : ZMod p} (hs : s ≠ 0) (k : Fin 2) (l : aux_sym_5109 p) : ∃ A : matrixZmodDef_42 p, A.det ≠ 0 ∧ A 1 0 = 0 ∧
    ∀ u, !![1, 0; 0, s⁻¹] * aux_sym_10420 k l u * !![1, 0; 0, s] = aux_sym_10420 k (l.map (· * s)) (A *ᵥ u) := by
  cases l
  · refine ⟨!![s, 0; 0, 1], by simpa using hs, rfl, fun u => ?_⟩
    simp only [Option.map, eq_zero_of_zmod_lem_32]
    split_ifs <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [vecHead, vecTail] <;> field_simp
  · refine ⟨!![1, 0; 0, s⁻¹], by simpa using hs, rfl, fun u => ?_⟩
    simp only [Option.map, eq_zero_of_zmod_lem_39]
    split_ifs <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [vecHead, vecTail] <;> field_simp

theorem aux_eq_lem_1455 {g : matrixZmodDef_42 p} (hg : g.det ≠ 0) : ext 0 (g * ψ) N₀ = ext 0 ψ N₀ :=
  funext fun l => eq_of_det_lem_57 hg (by simp) hg (fun u => (mul_one _).trans (mul_vecMulVec _ _ _)) ψ

theorem eq_of_det_lem_50 {g : matrixZmodDef_42 p} (hg : g.det ≠ 0) (ψ : AuxStruct7 p) (l : aux_sym_5109 p) :
    ext 1 (g * ψ) N₀ (auxDef_6317 g l) = ext 1 ψ N₀ l := by
  obtain ⟨a, ha, e⟩ := zmod_ne_zero_of_det_lem_2 hg l
  exact eq_of_det_lem_57 hg (by simp) (by simpa using ha) e ψ

theorem AuxNs5506.eq_of_det_lem_12 (H : AuxNs5506 t N₀ m₀ c F) (hψ : ψ.AuxStruct101 t) {g : matrixZmodDef_42 p} (hg : g.det ≠ 0) (l : aux_sym_5109 p) :
    aux_sym_2745 1 c (g * ψ) (auxDef_6317 g l) = aux_sym_2745 1 c ψ l := by
  obtain ⟨a, ha, e⟩ := zmod_ne_zero_of_det_lem_2 hg l
  exact H.eq_of_det_lem_19 hψ hg (by simp) (by simpa using ha) (by simp) e

theorem option_eq_of_zmod_lem_2 {s : ZMod p} (hs : s ≠ 0) (k l) :
    ext k (!![1, 0; 0, s⁻¹] * ψ * !![1, 0; 0, s]) N₀ (Option.map (· * s) l) = ext k ψ N₀ l := by
  obtain ⟨A, a, -, e⟩ := det_ne_zero_of_zmod_lem_2 hs k l
  rw [AuxStruct7.aux_eq_lem_7200]
  exact eq_of_det_lem_57 (by simpa using hs) (by simpa using hs) a e ψ

theorem AuxNs5506.option_eq_of_zmod_lem_3 (H : AuxNs5506 t N₀ m₀ c F) (hψ : ψ.AuxStruct101 t) {s : ZMod p} (hs : s ≠ 0) (k l) :
    aux_sym_2745 k c (!![1, 0; 0, s⁻¹] * ψ * !![1, 0; 0, s]) (Option.map (· * s) l) = aux_sym_2745 k c ψ l := by
  obtain ⟨A, a, b, e⟩ := det_ne_zero_of_zmod_lem_2 hs k l
  rw [AuxStruct7.aux_eq_lem_7200]
  exact H.eq_of_det_lem_19 hψ (by simpa using hs) (by simpa using hs) a b e

theorem option_bijective_of_zmod_lem {s : ZMod p} (hs : s ≠ 0) : Function.Bijective (Option.map (· * s) : aux_sym_5109 p → aux_sym_5109 p) :=
  (Equiv.mulRight₀ s hs).optionCongr.bijective

theorem eq_of_zmod_option_lem_5 {s : ZMod p} (hs : s ≠ 0) {n n' : Option (ZMod p) → ℕ} (h : ∀ l, n' (l.map (· * s)) = n l) :
    zmodOptionSumDef n' = zmodOptionSumDef n := by
  rw [zmodOptionSumDef, ← (option_bijective_of_zmod_lem hs).sum_comp]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [h]
  cases l <;> simp [aux_eq_lem_15289, auxDef_9423]

theorem matrix_iff_lem_3 (ψ : AuxStruct7 p) (X : matrixZmodDef_42 p) : AuxStruct7.aux_sym_9380 ψ.aux_decl_64 X.adjugate ↔ AuxStruct7.aux_sym_9380 ψ X :=
  or_congr (AuxStruct7.matrix_submodule_iff_lem ψ X) (and_congr (Eq.congr_left (AuxStruct7.finrank_submodule_eq_lem_11 ψ)) (AuxStruct7.aux_lem_16176 ψ X))

theorem aux_eq_lem_4032 : ext 0 ψ.aux_decl_64 N₀ = ext 1 ψ N₀ ∧ ext 1 ψ.aux_decl_64 N₀ = ext 0 ψ N₀ := by
  classical
  exact ⟨funext fun l => if_congr (exists_congr fun u => and_congr_right' (matrix_eq_of_zmod_lem_6 l u ▸ matrix_iff_lem_3 ψ _)) rfl rfl,
    funext fun l => if_congr (exists_congr fun u => and_congr_right' (matrix_iff_lem_3 ψ _)) rfl rfl⟩

theorem AuxNs5506.aux_eq_lem_14336 (H : AuxNs5506 t N₀ m₀ c F) (hψ : ψ.AuxStruct101 t) :
    aux_sym_2745 0 c ψ.aux_decl_64 = aux_sym_2745 1 c ψ ∧ aux_sym_2745 1 c ψ.aux_decl_64 = aux_sym_2745 0 c ψ ∧ aux_sym_2745 1 c ψ none = aux_sym_2745 0 c ψ none := by
  refine ⟨funext fun l => ?_, funext fun l => ?_, ?_⟩
  · rw [aux_sym_2745, ← matrix_eq_of_zmod_lem_6, (H.2.2 ψ hψ).2.2.2.2.2.2.2.2.1, aux_sym_2745]
  · rw [aux_sym_2745, ← matrix_eq_of_zmod_lem_8, (H.2.2 ψ hψ).2.2.2.2.2.2.2.2.1, aux_sym_2745]
  · rw [aux_sym_2745, aux_sym_2745, ← H.aux_sym_200 hψ (det_eq_zero_of_zmod_lem _ _ _) (neg_ne_zero.2 one_ne_zero)]
    simp [eq_zero_of_zmod_lem_32]

theorem AuxNs5506.zmod_complex_lem_15 (H : AuxNs5506 t N₀ m₀ c F) (hψ : ψ.AuxStruct101 t) (g : SL(2, ℤ)) (τ : ℍ) :
    (p : ℂ) ^ (12 * aux_sym_2745 0 c (g.1.map ((↑) : ℤ → ZMod p) * ψ) none) *
      complexDef_146 1 c (g.1.map ((↑) : ℤ → ZMod p) * ψ) N₀ (g • τ) =
    (p : ℂ) ^ (12 * aux_sym_2745 0 c ψ none) * complexDef_146 1 c ψ N₀ τ := by
  rw [← (H.aux_eq_lem_14336 hψ).2.2, ← (H.aux_eq_lem_14336 (hψ.left (det_ne_zero_lem_19 g))).2.2, complexDef_146, complexDef_146, ← mul_assoc, ← mul_assoc,
    ← pow_add, ← pow_add, ← mul_add, ← mul_add]
  exact complex_eq_lem_127 g (n := aux_sym_2745 1 c ψ + ext 1 ψ N₀) (n' := aux_sym_2745 1 c (aux_sym_27 p g.1 * ψ) + ext 1 (aux_sym_27 p g.1 * ψ) N₀) (fun l => by
    rw [Pi.add_apply, Pi.add_apply, H.eq_of_det_lem_12 hψ (det_ne_zero_lem_19 g), eq_of_det_lem_50 (det_ne_zero_lem_19 g)]) τ

theorem prod_eq_of_complex_lem_23 {T : ℂ} (hT : T ≠ 0) (n : aux_sym_5109 p → ℕ) :
    T ^ (-zmodOptionSumDef n) = ∏ l, (T ^ ((p : ℤ) - auxDef_9423 l)) ^ n l := by
  have k : ∀ s : Finset (aux_sym_5109 p), T ^ (-∑ l ∈ s, n l * ((auxDef_4245 (zmodDef_184 l) : ℤ) - p)) =
      ∏ l ∈ s, (T ^ ((p : ℤ) - auxDef_9423 l)) ^ n l := fun s => by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.prod_insert hi, neg_add, zpow_add₀ hT, ih, ← zpow_natCast, ← _root_.zpow_mul,
        aux_eq_lem_15289]
      congr 2
      ring
  exact k _

theorem prod_lem_17 (n : aux_sym_5109 p → ℕ) (τ : ℍ) : qParam p τ ^ (-zmodOptionSumDef n) * zmodComplexOptionDef n τ =
    ∏ l, (qParam p τ ^ ((p : ℤ) - auxDef_9423 l) * complexDef_595 l τ / ModularForm.discriminant τ) ^ n l := by
  rw [prod_eq_of_complex_lem_23 (qParam_ne_zero _), zmodComplexOptionDef, ← Finset.prod_mul_distrib]
  simp only [aux_eq_lem_7452, mul_div_assoc, mul_pow]

theorem power_series_complex_mem_of_finset_lem {ι : Type} (s : Finset ι) {V : ι → PowerSeries (aux_sym_540 p)} {T : ℂ} {v : ι → ℂ}
    (h : ∀ i, HasSum (fun j => ((PowerSeries.coeff j (V i) : aux_sym_540 p) : ℂ) * T ^ j) (v i)) :
    HasSum (fun j => ((PowerSeries.coeff j (∏ i ∈ s, V i) : aux_sym_540 p) : ℂ) * T ^ j) (∏ i ∈ s, v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasSum_single (f := fun j => ((PowerSeries.coeff j (1 : PowerSeries (aux_sym_540 p)) :
      aux_sym_540 p) : ℂ) * T ^ j) 0 fun j hj => by simp [PowerSeries.coeff_one, hj]
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    have a := (h i).summable.norm
    have b := ih.summable.norm
    have k := (summable_norm_sum_mul_antidiagonal_of_summable_norm a b).of_norm.hasSum
    rw [← tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm a b, (h i).tsum_eq, ih.tsum_eq] at k
    convert k using 2 with j
    rw [PowerSeries.coeff_mul, AddSubmonoidClass.coe_finset_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hx, MulMemClass.coe_mul]
    ring

theorem power_series_ring_hom_ne_zero_lem : ∃ V : (Option (ZMod p) → ℕ) → PowerSeries (aux_sym_540 p),
    (∀ n, IsUnit (PowerSeries.constantCoeff (V n)) ∧ ∀ τ : ℍ, HasSum (fun j =>
      ((PowerSeries.coeff j (V n) : aux_sym_540 p) : ℂ) * qParam p τ ^ j) (qParam p τ ^ (-zmodOptionSumDef n) * zmodComplexOptionDef n τ)) ∧
    ∀ (σ : aux_sym_540 p ≃+* aux_sym_540 p) (s : ZMod p), s ≠ 0 → σ (subringZmodPrimeDef p) = subringZmodPrimeDef p ^ s.val →
      ∀ n n', (∀ l, n' (l.map (· * s)) = n l) → PowerSeries.map σ.toRingHom (V n) = V n' := by
  obtain ⟨V, h1, h2⟩ := power_series_ring_hom_ne_zero_lem_3 (p := p)
  refine ⟨fun n => ∏ l, V l ^ n l, fun n => ⟨?_, fun τ => ?_⟩, fun σ s hs hσ n n' h => ?_⟩
  · rw [map_prod]
    exact IsUnit.prod_univ_iff.2 fun l => by rw [map_pow]; exact (h1 l).1.pow _
  · rw [prod_lem_17]
    exact power_series_complex_mem_of_finset_lem _ fun l => by
      simpa only [Finset.prod_const, Finset.card_range] using power_series_complex_mem_of_finset_lem (Finset.range (n l)) fun _ => (h1 l).2 τ
  · simp only
    rw [map_prod, ← (option_bijective_of_zmod_lem hs).prod_comp fun l => V l ^ n' l]
    simp only [map_pow, h2 σ s hs hσ, h, mul_comm s]

theorem AuxNs5506.complex_exp_lem_7 (H : AuxNs5506 t N₀ m₀ c F) (hψ : ψ.AuxStruct101 t) (τ : ℍ) :
    Complex.exp (24 * zmodComplexLogDef_2 0 c ψ τ) * qParam p τ ^ zmodOptionSumDef (aux_sym_2745 0 c ψ) =
      zmodComplexOptionDef (aux_sym_2745 0 c ψ) τ * (ModularForm.discriminant τ / qParam p τ ^ p) ^ c ψ 0 0 := by
  have hT : qParam p (τ : ℂ) ≠ 0 := qParam_ne_zero _
  have hΔ := ModularForm.discriminant_ne_zero τ
  have hE := div_ne_zero hΔ (pow_ne_zero p hT)
  rw [← eq_mul_inv_iff_mul_eq₀ (zpow_ne_zero _ hT), ← _root_.zpow_neg, mul_comm _ (_ ^ (-_)), ← mul_assoc,
    zmodComplexLogDef_2, zmod_complex_lem_7 _ (fun l => aux_sym_2745 0 c ψ l) (c ψ 0 0)
    (fun l => H.aux_eq_lem_7964 hψ 0 l ▸ (dvd_mul_left _ _).trans ((H.2.2 ψ hψ).2.2.1 _ _)) fun x => ?_,
    prod_lem_17, zpow_sub₀ hE, ← Nat.cast_sum, zpow_natCast, ← Finset.prod_pow_eq_pow_sum, mul_div_assoc',
    mul_div_right_comm, ← Finset.prod_div_distrib]
  · congr 1
    refine Finset.prod_congr rfl fun l _ => ?_
    rw [zpow_natCast, ← div_pow, zpow_sub₀ hT, zpow_natCast, zpow_natCast]
    congr 1
    field_simp
  · simp only [H.aux_eq_lem_7964 hψ, ↓reduceIte, zmodDef_243]
    push_cast
    generalize (x.1 : ZMod p) + 1 = a
    generalize x.2 = b
    by_cases ha : a = 0
    · by_cases hb : b = 0
      · rw [if_pos ⟨ha, hb⟩, ha, hb]
        congr 1
        ext i j
        fin_cases i <;> fin_cases j <;> rfl
      · rw [if_neg (fun h => hb h.2), ← H.aux_sym_200 hψ (det_eq_zero_of_zmod_lem _ _ _) hb]
        simp [ha, aux_sym_5978, eq_zero_of_zmod_lem_32]
    · rw [if_neg (fun h => ha h.1), ← H.aux_sym_200 hψ (det_eq_zero_of_zmod_lem _ _ _) ha]
      simp [ha, aux_sym_5978, eq_zero_of_zmod_lem_39, mul_div_cancel₀]

end AuxNs3512.E
