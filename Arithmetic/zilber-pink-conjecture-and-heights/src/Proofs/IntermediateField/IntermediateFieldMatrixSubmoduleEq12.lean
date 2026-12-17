import Proofs.IntermediateField.IntermediateFieldMatrixSubmoduleEq6
import Proofs.IntermediateField.IntermediateFieldMatrixSubmoduleIff3
import Proofs.Matrix.MatrixFinrankSubmoduleEq16

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.LT.A
open Matrix aux_sym_6671.L aux_sym_6671.Lie Complex
open aux_sym_6671.aux_sym_5183 (aux_sym_3135 aux_sym_9930 matrixDef_318 aux_sym_92 aux_decl_188 aux_sym_5955 AuxStruct23 aux_sym_1951 aux_sym_10453 aux_decl_474 AuxNs34 aux_sym_10369 aux_sym_7833 AuxNs4361)
open aux_sym_6671.W (aux_sym_816 aux_sym_1372 auxDef_2239)
open aux_sym_6671.aux_sym_10278 (aux_sym_9701)
variable {D : AuxStruct54} {J : aux_sym_3583 D.n ℝ} {E : IntermediateField ℚ ℂ} {ι : Type} [Fintype ι] [DecidableEq ι] {h : ι → ℂ} {ν : aux_sym_5908 → ι → ℤ}
  {𝔪 h_step_6904 : Submodule ℂ (aux_sym_9930 ι)} {ρ : aux_sym_3583 D.n ℂ →ₗ[ℂ] aux_sym_9930 ι} {σ τ : aux_sym_5908} {x y : aux_sym_3583 D.n ℂ} {X Y K K' : aux_sym_9930 ι} {U : Finset ι}
  {t : aux_sym_5046 D.n ℚ}

theorem aux_lem_11961 (x : aux_sym_3583 D.n ℂ) : aux_sym_5183.aux_sym_4629 ρ K K' x = K' * ρ x * K := (mul_assoc _ _ _).symm
omit [DecidableEq ι] in
theorem aux_lem_18471 (a : matrixDef_318 E X) (b : matrixDef_318 E Y) : matrixDef_318 E (X * Y) := fun p q => by
  rw [mul_apply]; exact sum_mem fun k _ => mul_mem (a p k) (b k q)
theorem aux_eq_lem_12271 (U : Finset ι) : aux_sym_5955 U = 1 - (aux_decl_188 U + aux_decl_188 U) := by
  rw [aux_sym_5955, aux_decl_188, ← diagonal_one, diagonal_add, diagonal_sub]
  exact congrArg diagonal (funext fun p => by split_ifs <;> norm_num)
theorem aux_iff_lem_1863 : aux_sym_5955 U * X = X * aux_sym_5955 U ↔ aux_decl_188 U * X = X * aux_decl_188 U := by
  rw [aux_eq_lem_12271]
  exact ⟨fun a => smul_right_injective _ (two_ne_zero (α := ℂ)) (by
    simp only [two_smul]; linear_combination (norm := noncomm_ring) -a), fun a => by linear_combination (norm := noncomm_ring) -a - a⟩
theorem aux_lem_30934 {n : ℕ} (w : aux_sym_3583 n ℂ) : ∃ a b : aux_sym_3583 n ℝ, w = aux_sym_135 a + I • aux_sym_135 b ∧
    ∀ M : aux_sym_5046 n ℝ, M.map ofReal *ᵥ w = w → M *ᵥ a = a ∧ M *ᵥ b = b :=
  ⟨fun i => (w i).re, fun i => (w i).im, funext fun i => by simp [aux_sym_135, mul_comm I], fun M e =>
    ⟨funext fun i => by simpa [mulVec, dotProduct] using congrArg re (congrFun e i),
      funext fun i => by simpa [mulVec, dotProduct] using congrArg im (congrFun e i)⟩⟩

variable (R : aux_sym_3135 D J E h ν 𝔪 ρ)
include R
theorem aux_lem_26334 (o : aux_decl_474 E h ν 𝔪 K K') : aux_sym_3135 D J E h ν 𝔪 (aux_sym_5183.aux_sym_4629 ρ K K') := by
  obtain ⟨i, aux_sym_5336, aux_sym_5555, u⟩ := o.inv
  have i' := mul_eq_one_comm.1 i
  have j : K'ᴴ * Kᴴ = 1 := by rw [← conjTranspose_mul, i, conjTranspose_one]
  refine ⟨R.mem, fun x y => ?_, fun k => ?_, fun x => ?_, fun x a => R.inj x fun σ => ?_, fun x => ?_, fun X a => ?_, fun σ x => ?_⟩
  · rw [aux_lem_11961, aux_lem_11961, aux_lem_11961, R.lie]
    linear_combination (norm := noncomm_ring) K' * ρ y * i * ρ x * K - K' * ρ x * i * ρ y * K
  · rw [aux_lem_11961]; exact aux_lem_18471 (aux_lem_18471 aux_sym_5555 (R.aux_sym_6188 k)) aux_sym_5336
  · rw [aux_lem_11961, aux_lem_11961, conjTranspose_mul, conjTranspose_mul]
    have := R.aux_sym_3752 x
    generalize diagonal h = H at *
    linear_combination (norm := noncomm_ring) Kᴴ * this * K - Kᴴ * (ρ x)ᴴ * K'ᴴ * u + Kᴴ * (ρ x)ᴴ * j * H * K -
      u * K' * ρ (star x) * K + Kᴴ * H * i * ρ (star x) * K
  · have := a σ
    rw [aux_lem_11961] at this
    linear_combination (norm := noncomm_ring) K * this * K' - i * ρ (σ ∘ x) * K * K' - ρ (σ ∘ x) * i
  · rw [aux_lem_11961]; exact (o.aux_sym_9307 _ (R.ran x)).2
  · obtain ⟨x, b, c⟩ := R.lift _ (o.aux_sym_9307 X a).1
    exact ⟨x, by rw [aux_lem_11961, b]; linear_combination (norm := noncomm_ring) i' * X * K' * K + X * i',
      fun σ => (c σ).imp_right fun z => by rw [aux_lem_11961, z, mul_zero, zero_mul]⟩
  · rw [aux_lem_11961, aux_lem_11961, R.aux_sym_4448, mul_smul_comm, smul_mul_assoc]
    have c := o.aux_sym_1126 σ
    generalize aux_sym_92 (ν σ) = G at *
    congr 1
    linear_combination (norm := noncomm_ring) -(K' * ρ x * c) + K' * c * K' * ρ x * K - i' * G * K' * ρ x * K + K' * G * i * ρ x * K
theorem aux_iff_lem_1858 : aux_sym_5183.aux_sym_8204 (ν σ) (ρ (S σ.symm x)) ↔ ρ (S σ.symm (-B D.L (aux_sym_135 J) (B D.L (aux_sym_135 J) x))) = ρ (S σ.symm x) := by
  rw [map_neg, map_neg, of_complex_lem_863 R, of_complex_lem_863 R, ← Matrix.ext_iff]
  have c : σ.symm I * σ.symm I = -1 := by rw [← map_mul, I_mul_I, map_neg, map_one]
  generalize ρ (S σ.symm x) = X, σ.symm I = z at *
  refine forall₂_congr fun p q => ?_
  simp only [aux_sym_92, Matrix.neg_apply, Matrix.smul_apply, Matrix.sub_apply, mul_diagonal, diagonal_mul, smul_eq_mul]
  refine ⟨fun a => (eq_or_ne (X p q) 0).elim (fun e => by simp [e]) fun e => ?_, fun a e => Int.cast_injective (α := ℂ)
    (mul_left_cancel₀ e ?_)⟩
  · have : ((ν σ q : ℂ) - ν σ p) ^ 2 = 1 := by exact_mod_cast a e
    linear_combination X p q * this - ((ν σ q : ℂ) - ν σ p) ^ 2 * X p q * c
  · push_cast; linear_combination a + ((ν σ q : ℂ) - ν σ p) ^ 2 * X p q * c
theorem aux_lem_20755 {v : aux_sym_3583 D.n ℝ} (a : aux_sym_6671.L.aux_sym_8204 D.L J v) (σ : aux_sym_5908) : aux_sym_5183.aux_sym_8204 (ν σ) (ρ (S σ.symm (aux_sym_135 v))) :=
  (aux_iff_lem_1858 R).2 (by rw [← aux_eq_lem_7569, ← aux_eq_lem_7569, aux_iff_lem_1984.1 a, aux_eq_lem_11338, neg_neg])
variable (a2 : aux_sym_9078.F.ringHomSubfieldComplexDef_3)
include a2
open Classical in
theorem submodule_complex_eq_lem_8 (σ : aux_sym_5908) : ∃ P ∈ Submodule.span ℝ (aux_sym_1372 '' auxDef_2239 D), ∀ τ v,
    ρ (S τ (aux_sym_135 (P *ᵥ v))) = if aux_sym_360 E (σ.trans τ) (.refl ℂ) then ρ (S τ (aux_sym_135 v)) else 0 := by
  have cm := R.mem.2.1
  obtain ⟨θ, h_step_28617, -, h_step_41897, h_step_18029, T, T1, -⟩ := aux_sym_734 cm
  obtain ⟨ω, aux_sym_7273, aux_sym_5193⟩ := aux_lem_9395 R a2 h_step_28617 h_step_41897
  have ind : ∀ s : Finset aux_sym_5908, ∃ P ∈ Submodule.span ℝ (aux_sym_1372 '' auxDef_2239 D), ∀ τ v,
      ρ (S τ (aux_sym_135 (P *ᵥ v))) = (∏ z ∈ s, (θ - τ (z θ)) / (τ (σ θ) - τ (z θ))) • ρ (S τ (aux_sym_135 v)) := fun s => by
    induction s using Finset.induction_on with
    | empty => exact ⟨1, Submodule.subset_span ⟨1, fun z => Commute.one_left _, aux_eq_lem_4667⟩, by simp⟩
    | insert z s d ih =>
      obtain ⟨P, p1, p2⟩ := ih
      refine ⟨((σ θ).re - (z θ).re)⁻¹ • (aux_sym_1372 ω * P + -(z θ).re • P), Submodule.smul_mem _ _ (add_mem ((Submodule.span_le
        (p := .comap (LinearMap.mulLeft ℝ (aux_sym_1372 ω)) (Submodule.span ℝ (aux_sym_1372 '' auxDef_2239 D)))).2 ?_ p1) (Submodule.smul_mem _ _ p1)), fun τ v => ?_⟩
      · rintro _ ⟨a, b, rfl⟩
        exact Submodule.subset_span ⟨ω * a, fun z => Commute.mul_left (aux_sym_7273 z) (b z), aux_eq_lem_15563 ω a⟩
      · rw [smul_mulVec, add_mulVec, smul_mulVec, ← mulVec_mulVec, complex_eq_lem_524, aux_eq_lem_9622, complex_eq_lem_524, show aux_sym_135 (aux_sym_1372 ω *ᵥ _) = _ from aux_eq_lem_7715 ω _]
        push_cast
        rw [complex_eq_lem_451 cm σ h_step_28617 h_step_41897, complex_eq_lem_451 cm z h_step_28617 h_step_41897, eq_of_complex_lem_864, map_add, eq_of_complex_lem_864, eq_of_complex_lem_255, map_smul, map_add, map_smul, aux_sym_5193, p2,
          Finset.prod_insert d, map_inv₀, map_sub, map_neg, div_eq_mul_inv (θ - τ (z θ))]
        module
  obtain ⟨P, p1, p2⟩ := ind (T.filter fun z => z θ ≠ σ θ)
  refine ⟨P, p1, fun τ v => (p2 τ v).trans ?_⟩
  split_ifs with a
  · have e : τ (σ θ) = θ := a θ h_step_28617 h_step_41897
    rw [Finset.prod_eq_one fun z b => by
      rw [e]; exact div_self (sub_ne_zero.2 (e.symm.trans_ne (τ.injective.ne (Finset.mem_filter.1 b).2.symm))), one_smul]
  · obtain ⟨z, b, c⟩ := T1 τ.symm
    rw [Finset.prod_eq_zero (Finset.mem_filter.2 ⟨b, fun e => a (h_step_18029 _ _ (τ.eq_symm_apply.1 (e.symm.trans c)))⟩) (by simp [c]), zero_smul]
variable (l : AuxNs34 E h ν 𝔪 h_step_6904 U)
include l
theorem submodule_ne_zero_lem (e : ∀ x, ρ (aux_sym_9701 t *ᵥ x) = aux_sym_5955 U * ρ x * aux_sym_5955 U) : ∃ P ∈ Submodule.span ℝ (aux_sym_1372 '' auxDef_2239 D), P ≠ 0 ∧ P * P = P ∧
    ∀ W : Submodule ℝ (aux_sym_3583 D.n ℝ), (∀ x ∈ W, P *ᵥ x = x ∧ x ⬝ᵥ aux_sym_9261 D.L ℝ *ᵥ x = 0 ∧
      ∀ v ∈ D.pp J, aux_sym_816 t v = v → ad D.L ℝ v *ᵥ x ∈ W) → W = ⊥ := by
  have aux_sym_5952 := aux_sym_10142 R.mem.1
  obtain ⟨σ, hσ⟩ := l.nd
  obtain ⟨P, p1, p2⟩ := submodule_complex_eq_lem_8 R a2 σ
  refine ⟨P, p1, fun z => (aux_sym_3787 R).elim fun v a => a ?_, ext_iff_mulVec.2 fun v => aux_injective_lem_170 (aux_eq_lem_12306 R fun τ => ?_), fun W w => ?_⟩
  · have := p2 σ.symm (aux_sym_8218 v)
    rw [if_pos (show aux_sym_360 E (σ.trans σ.symm) (.refl ℂ) from fun u _ _ => σ.symm_apply_apply u), z, zero_mulVec, show aux_sym_135 (aux_sym_8218 v) = aux_decl_38 v from rfl, aux_sym_1555,
      show aux_sym_135 0 = (0 : aux_sym_3583 D.n ℂ) from rfl, map_zero, map_zero] at this
    exact this.symm
  · rw [← mulVec_mulVec, p2, p2]
    split_ifs <;> rfl
  obtain ⟨V, v1, v2⟩ : ∃ V : Submodule ℂ (aux_sym_3583 D.n ℂ), (∀ x ∈ W, aux_sym_135 x ∈ V) ∧
      ∀ N : Submodule ℂ (aux_sym_3583 D.n ℂ), (∀ x ∈ W, aux_sym_135 x ∈ N) → ∀ x ∈ V, x ∈ N := ⟨.span ℂ (aux_sym_135 '' W), fun x a =>
    Submodule.subset_span ⟨x, a, rfl⟩, fun N a _ b => Submodule.span_le.2 (Set.image_subset_iff.2 a) b⟩
  have aux_sym_4565 : ∀ x ∈ V, S σ.symm x ∈ aux_sym_10258 E ρ := fun x a => Submodule.mem_comap.1 (v2 _ (fun x a => Submodule.mem_comap.2
    (complex_iff_lem_20.2 fun τ => (em _).imp_right fun p => by
      rw [aux_eq_lem_10052, ← (w x a).1, p2, if_neg fun q => p fun u b c => (congrArg τ (σ.symm_apply_apply u)).symm.trans (q u b c)])) x a)
  have st := hσ ((V.comap (S σ)).map ρ) (by rintro _ ⟨x, -, rfl⟩; exact R.ran x) fun X a b => by
    obtain ⟨u, u1, rfl⟩ := aux_eq_lem_16310 R (l.aux_sym_10448.2.1 a)
    obtain ⟨u, rfl⟩ : ∃ u', u = S σ.symm u' := ⟨_, (aux_eq_lem_4070 σ u).symm⟩
    have inj : ∀ y, S σ.symm y ∈ aux_sym_10258 E ρ → ρ (S σ.symm y) = ρ (S σ.symm u) → y = u := fun y c d => by
      rw [← aux_eq_lem_4214 σ y, aux_eq_lem_1414 R c u1 d, aux_eq_lem_4214]
    obtain ⟨c, d, f, g⟩ := aux_lem_30934 u
    have g1 := g (-(ad D.L ℝ J * ad D.L ℝ J)) (by
      rw [Matrix.map_neg _ ofReal_neg, show (ad D.L ℝ J * ad D.L ℝ J).map ofReal = _ from Matrix.map_mul (f := ofRealHom), neg_mulVec, ← mulVec_mulVec]
      erw [← complex_eq_lem_106]
      exact inj _ (by rw [map_neg, ← complex_eq_lem_416, ← complex_eq_lem_416, aux_eq_lem_8101, aux_eq_lem_8101]; exact neg_mem (mem_of_complex_lem_112 R _ (mem_of_complex_lem_112 R _ u1))) ((aux_iff_lem_1858 R).1 b))
    have g2 := g (aux_sym_1372 t) (inj (aux_sym_9701 t *ᵥ u) (complex_iff_lem_20.2 fun τ => (complex_iff_lem_20.1 u1 τ).imp_right fun z => by
      rw [eq_of_complex_lem_255, eq_of_complex_lem_255, e, z, mul_zero, zero_mul]) (by rw [eq_of_complex_lem_255, e, aux_iff_lem_1863.2 (l.aux_sym_10448.2.2 _ a), mul_assoc, l.aux_sym_8154.inv.1, mul_one]))
    simp only [neg_mulVec, ← mulVec_mulVec, neg_eq_iff_eq_neg, ← aux_iff_lem_1984, ← aux_iff_lem_1958 aux_sym_5952] at g1
    have k : ∀ v ∈ D.pp J, aux_sym_816 t v = v → ∀ x ∈ V, B D.L (aux_sym_135 v) x ∈ V := fun v i j x m => Submodule.mem_comap.1 (v2 _
      (fun x m => Submodule.mem_comap.2 (by rw [← aux_eq_lem_7569]; exact v1 _ ((w x m).2.2 v i j))) x m)
    rintro _ ⟨z, m, rfl⟩
    refine ⟨_, Submodule.mem_comap.2 ?_, eq_of_complex_lem_1024 R _ z⟩
    rw [aux_eq_lem_8101, aux_eq_lem_4214, f, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply]
    exact add_mem (k c g1.1 g2.1 _ m) (V.smul_mem _ (k d g1.2 g2.2 _ m))
  refine eq_bot_iff.2 fun x a => aux_injective_lem_170 (aux_sym_115 aux_sym_5952 (fun y b => Submodule.mem_comap.1 (v2 _ (fun x a => Submodule.mem_comap.2 (by
    rw [aux_eq_lem_7416]; exact v1 x a)) y b)) (fun y b => ?_) _ (v1 x a) fun y b => (toBilin'_apply' _ _ _).symm.trans
      (LinearMap.mem_ker.1 (v2 _ (fun y b => LinearMap.mem_ker.2 ?_) y b)))
  · obtain ⟨z, c, d⟩ := Submodule.smul_mem _ (σ.symm I) (neg_mem (st _ ⟨S σ.symm y, Submodule.mem_comap.2 (by rwa [aux_eq_lem_4214]), rfl⟩))
    have f := aux_sym_4565 _ c
    rw [aux_eq_lem_4070] at f
    rw [neg_sub, ← of_complex_lem_863 R] at d
    rw [← aux_eq_lem_4214 σ (B D.L _ y), ← aux_eq_lem_1414 R f (by rw [aux_eq_lem_8101]; exact mem_of_complex_lem_112 R _ (aux_sym_4565 y b)) d]
    exact c
  · have c := (w _ (add_mem a b)).2.1
    rw [mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, (w x a).2.1, (w y b).2.1, aux_eq_lem_3627 y] at c
    rw [toBilin'_apply', ← complex_eq_lem_756, show x ⬝ᵥ _ = 0 by linarith, ofReal_zero]
theorem aux_eq_lem_11627 : ∃ t, (∀ x, ρ (aux_sym_9701 t *ᵥ x) = aux_sym_5955 U * ρ x * aux_sym_5955 U) ∧ D.AuxNs199 D t ∧ t * t = 1 ∧ (∀ ω ∈ auxDef_2239 D, ω * t = t * ω) ∧
    aux_sym_816 t J = J := by
  have R' := aux_lem_26334 R l.aux_sym_8154
  obtain ⟨t, e⟩ := eq_of_linear_map_complex_lem_19 R a2 (LinearMap.mulLeft ℂ (aux_sym_5955 U) ∘ₗ LinearMap.mulRight ℂ (aux_sym_5955 U)) fun v =>
    ⟨R'.ran (aux_decl_38 v), aux_lem_13452 R' (aux_lem_20939 v), by have := aux_lem_25425 R' (aux_decl_38 v); rwa [aux_sym_1555] at this⟩
  replace e : ∀ x, ρ (aux_sym_9701 t *ᵥ x) = aux_sym_5183.aux_sym_4629 ρ (aux_sym_5955 U) (aux_sym_5955 U) x := e
  have e' := fun x => (e x).trans (aux_lem_11961 x)
  have hb : ∀ x y, aux_sym_9701 t *ᵥ B D.L x y = B D.L (aux_sym_9701 t *ᵥ x) (aux_sym_9701 t *ᵥ y) := fun x y => aux_eq_lem_12306 R fun σ => by
    simp only [eq_of_complex_lem_255, aux_eq_lem_8101, e, eq_of_complex_lem_1024 R, eq_of_complex_lem_1024 R']
  have tt : ∀ x, aux_sym_9701 t *ᵥ aux_sym_9701 t *ᵥ x = x := fun x => aux_eq_lem_12306 R fun σ => by
    rw [eq_of_complex_lem_255, eq_of_complex_lem_255, e', e']
    linear_combination (norm := noncomm_ring) l.aux_sym_8154.inv.1 * ρ (S σ x) * aux_sym_5955 U * aux_sym_5955 U + ρ (S σ x) * l.aux_sym_8154.inv.1
  have hj : ∀ x, aux_sym_9701 t *ᵥ B D.L (aux_sym_135 J) x = B D.L (aux_sym_135 J) (aux_sym_9701 t *ᵥ x) := fun x => aux_eq_lem_12306 R fun σ => by
    rw [← σ.symm_symm, eq_of_complex_lem_255, e, of_complex_lem_863 R', of_complex_lem_863 R, eq_of_complex_lem_255, e]
  have t1 : t * t = 1 := ext_iff_mulVec.2 fun v => aux_lem_29068 (by rw [← mulVec_mulVec, aux_eq_lem_8500, aux_eq_lem_8500, tt, one_mulVec])
  have aux_sym_2646 : aux_sym_816 t J = J := aux_injective_lem_170 (sub_eq_zero.1 (eq_zero_of_complex_lem_170 (aux_sym_10142 R.mem.1) fun y => by
    rw [← tt y, map_sub, LinearMap.sub_apply, aux_eq_lem_7715, ← hb, hj, sub_self]))
  have hq : Top.U.aux_sym_10518 D.L D.L t := fun x => ext_iff_mulVec.2 fun v => aux_lem_29068 (by simp only [← mulVec_mulVec, aux_eq_lem_12169, aux_eq_lem_8500 t, hb])
  refine ⟨t, e', ⟨(rank_of_isUnit t (IsUnit.of_mul_eq_one _ t1)).trans (Fintype.card_fin _), rfl, hq, fun y a => ?_⟩, t1,
    fun ω a => ?_, aux_sym_2646⟩
  · have := Top.U.aux_mem_lem_231 (L := D.L) (L' := D.L) (α := aux_sym_4062 t) (fun y => aux_sym_10576.aux_sym_8060 (hq.aux_decl_221 ℝ) ((aux_eq_lem_15563 t t).symm.trans
      ((congrArg aux_sym_4062 t1).trans aux_eq_lem_4667))) ((aux_eq_lem_12938 R.mem.1).ge a)
    rwa [show aux_sym_4062 t *ᵥ J = J from aux_sym_2646, aux_eq_lem_12938 R.mem.1] at this
  · obtain ⟨f, -, -, b⟩ := aux_eq_lem_13633 R a
    exact ext_iff_mulVec.2 fun v => aux_lem_29068 (aux_eq_lem_12306 R fun σ => by
      simp only [← mulVec_mulVec, aux_eq_lem_8500, eq_of_complex_lem_255, e', b, mul_smul_comm, smul_mul_assoc])
omit R l
theorem aux_sym_23 : AuxNs4361 := fun D J E ι _ _ h ν 𝔪 ρ R => ⟨fun _ _ => aux_lem_26334 R, fun h_step_6904 U K K' l o tr s1 s2 aux_sym_7098 => by
  have R' := aux_lem_26334 R o
  obtain ⟨t, a1, a2'⟩ := aux_eq_lem_11627 R a2 (l 0)
  obtain ⟨t', aux_sym_8407, aux_sym_6691⟩ := aux_eq_lem_11627 R' a2 (l 1)
  have a : aux_sym_7833 ρ (aux_sym_5955 (U 0)) t := fun x => by rw [a1, mul_assoc, (l 0).aux_sym_8154.inv.1, mul_one]
  have b : aux_sym_7833 (aux_sym_5183.aux_sym_4629 ρ K K') (aux_sym_5955 (U 1)) t' := fun x => by rw [aux_sym_8407, mul_assoc, (l 1).aux_sym_8154.inv.1, mul_one]
  refine ⟨![t, t'], ⟨⟨s1, s2, aux_sym_7098, R.mem.1⟩, Fin.forall_fin_two.2 ⟨a2', aux_sym_6691⟩, fun v c d => aux_injective_lem_170 (R.inj _ fun σ => ?_),
    Fin.forall_fin_two.2 ⟨submodule_ne_zero_lem R a2 (l 0) a1, submodule_ne_zero_lem R' a2 (l 1) aux_sym_8407⟩⟩, a, b⟩
  refine tr σ.symm (ρ (S σ (aux_sym_135 v))) (R.ran _) (aux_lem_20755 R ((aux_iff_lem_1958 (aux_sym_10142 R.mem.1)).1 c) σ.symm) ?_ ?_
  · rw [← a, ← eq_of_complex_lem_255, ← aux_eq_lem_7715, show aux_sym_816 t v = -v from d 0, aux_eq_lem_11338, map_neg, map_neg, neg_mul]
  · rw [← aux_lem_11961, ← b, ← eq_of_complex_lem_255, ← aux_eq_lem_7715, show aux_sym_816 t' v = -v from d 1, aux_eq_lem_11338, map_neg, map_neg, neg_mul]⟩

end aux_sym_6671.LT.A
