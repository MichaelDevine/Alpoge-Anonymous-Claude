import Proofs.Galois.GaloisIntermediateFieldNumberField56
import Proofs.IntermediateField.IntermediateFieldFinrankSubmoduleEqZero3
import Proofs.Matrix.MatrixSubmoduleLinearMap122

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace aux_sym_6671.aux_sym_3065.aux_sym_6157
open Matrix Finset NumberField
open E (AuxStruct297)
open aux_sym_2639 (aux_sym_6650 wt aux_decl_371)
open aux_sym_6929 (aux_sym_10453 aux_sym_360)
variable {n : ℕ} {L : MatrixSumStruct n} {e g ω : aux_sym_5046 n ℂ} {𝔰 : aux_sym_6650 n ℂ} {h x y : aux_sym_3583 n ℂ} {S : Finset ℤ} {π : ℤ → aux_sym_5046 n ℂ} {f f' : ℤ → ℂ}

theorem aux_sym_10238 (s : aux_sym_10453 L e) (a : e *ᵥ x = x) (b : e *ᵥ y = y) : e *ᵥ ad L ℂ x *ᵥ y = ad L ℂ x *ᵥ y := by
  rw [mulVec_mulVec, ← s.2.2.1 x a, ← mulVec_mulVec, b]
theorem aux_eq_lem_5215 (s : aux_sym_10453 L e) : ∃ (𝔤 : Type) (_ : LieRing 𝔤) (_ : LieAlgebra ℂ 𝔤) (_ : FiniteDimensional ℂ 𝔤) (_ : LieAlgebra.IsKilling ℂ 𝔤)
    (j : 𝔤 →ₗ[ℂ] aux_sym_3583 n ℂ) (p : aux_sym_3583 n ℂ →ₗ[ℂ] 𝔤), (∀ x, p (j x) = x) ∧ (∀ v, j (p v) = e *ᵥ v) ∧ ∀ x y, j ⁅x, y⁆ = ad L ℂ (j x) *ᵥ j y := by
  letI := LT.aux_sym_8942 L ℂ
  letI := LT.la L ℂ
  obtain ⟨H, hH⟩ : ∃ H : LieSubalgebra ℂ (aux_sym_3583 n ℂ), ∀ x, x ∈ H ↔ e *ᵥ x = x :=
    ⟨⟨LinearMap.eqLocus e.mulVecLin .id, fun a b => aux_sym_10238 s a b⟩, fun _ => Iff.rfl⟩
  have m : ∀ v, e *ᵥ v ∈ H := fun v => (hH _).2 (by rw [mulVec_mulVec, s.1])
  haveI : LieAlgebra.IsSimple ℂ H := ⟨fun I => (s.2.2.2.2 ((I : LieSubmodule ℂ H H).toSubmodule.map H.toSubmodule.subtype)
      (by rintro _ ⟨y, -, rfl⟩; exact ⟨y, (hH _).1 y.2⟩) (by rintro a _ ⟨y, b, rfl⟩; exact ⟨⁅(⟨_, m a⟩ : H), y⁆, I.lie_mem b, rfl⟩)).imp
      (fun c => eq_bot_iff.2 fun y b => Subtype.ext (c.le ⟨y, b, rfl⟩)) fun c => eq_top_iff.2 fun y _ =>
        let ⟨_, b, d⟩ := c.ge ⟨y, (hH _).1 y.2⟩; Subtype.ext d ▸ b,
    fun c => s.2.2.2.1.elim fun a n => n (ext_of_mulVec_single fun i => by
      rw [zero_mulVec, ← mulVec_mulVec]
      exact congrArg Subtype.val (c.trivial ⟨_, m a⟩ ⟨_, m _⟩))⟩
  exact ⟨H, inferInstance, inferInstance, inferInstance, inferInstance, H.toSubmodule.subtype, e.mulVecLin.codRestrict _ m,
    fun x => Subtype.ext ((hH _).1 x.2), fun _ => rfl, fun _ _ => rfl⟩
theorem complex_iff_lem_77 (s : aux_sym_10453 L e) : aux_sym_10419 L e g ↔ IsUnit g ∧ g * e = e * g ∧ ∀ x, e *ᵥ x = x → g * (ad L ℂ x * e) = ad L ℂ (g *ᵥ x) * e * g :=
  and_congr_right fun _ => and_congr_right fun c => ⟨fun a x m => by
    have := a x
    rwa [m, mul_assoc, mul_assoc, c, ← mul_assoc _ e] at this,
    fun a x => by rw [mul_assoc, a _ (by rw [mulVec_mulVec, s.1]), mul_assoc, mul_assoc, c]⟩
theorem aux_lem_30542 (c : g * e = e * g) (a : e *ᵥ x = x) : e *ᵥ g *ᵥ x = g *ᵥ x := by rw [mulVec_mulVec, ← c, ← mulVec_mulVec, a]
theorem aux_lem_31676 (s : aux_sym_10453 L e) (m : g ∈ AuxNs2478 L e) : aux_sym_10419 L e g := by
  induction m using Submonoid.closure_induction with
  | mem g a => exact a.1
  | one => exact ⟨isUnit_one, Commute.one_left e, fun x => by simp⟩
  | mul g g' _ _ a b =>
    rw [complex_iff_lem_77 s] at a b ⊢
    exact ⟨a.1.mul b.1, Commute.mul_left a.2.1 b.2.1, fun x m => by
      rw [mul_assoc, b.2.2 x m, ← mul_assoc, a.2.2 _ (aux_lem_30542 b.2.1 m), mulVec_mulVec, mul_assoc]⟩
theorem complex_eq_lem_285 (s : aux_sym_10453 L e) (c : aux_sym_10419 L e g) (a : e *ᵥ x = x) (b : e *ᵥ y = y) : g *ᵥ ad L ℂ x *ᵥ y = ad L ℂ (g *ᵥ x) *ᵥ g *ᵥ y := by
  simpa only [← mulVec_mulVec, a, b] using congrArg (· *ᵥ y) (c.2.2 x)

variable (L e h S π) in
structure aux_sym_9860 : Prop where
  mem : e *ᵥ h = h
  sum : ∑ k ∈ S, π k = e
  aux_sym_7358 : ∀ k ∈ S, ad L ℂ h * π k = (k : ℂ) • π k ∧ π k * e = π k ∧ e * π k = π k ∧ ∀ l ∈ S, k ≠ l → π k * π l = 0
variable (S π f) in
def auxDef_140 : aux_sym_5046 n ℂ := ∑ k ∈ S, f k • π k
theorem aux_sym_6162 (wf : AuxNs406) (d : (aux_sym_9261 L ℂ).det ≠ 0) (s : aux_sym_10453 L e) (c : aux_sym_7490 L e 𝔰) (w : ω ∈ aux_sym_3053 L e 𝔰) : ∃ (m : ℕ) (ζ : ℂ) (h : _) (S : _) (π : _),
    0 < m ∧ IsPrimitiveRoot ζ m ∧ aux_sym_9860 L e h S π ∧ ∀ b ∈ 𝔰, auxDef_140 S π (ζ ^ ·) *ᵥ b = ω *ᵥ b := by
  obtain ⟨𝔤, _, _, _, _, j, p, p1, p2, aux_sym_838⟩ := aux_eq_lem_5215 s
  have aux_sym_7117 : ∀ x, e *ᵥ j x = j x := fun x => by rw [← p2, p1]
  have inj : Function.Injective j := Function.LeftInverse.injective p1
  obtain ⟨ρ, hρ⟩ : ∃ ρ : aux_sym_5046 n ℂ → Module.End ℂ 𝔤, ∀ g, g * e = e * g → ∀ x, j (ρ g x) = g *ᵥ j x :=
    ⟨fun g => p ∘ₗ g.mulVecLin ∘ₗ j, fun g c x => (p2 _).trans (aux_lem_30542 c (aux_sym_7117 x))⟩
  have aux_sym_5652 : ∀ g, g * e = e * g → IsUnit g → IsUnit (ρ g) := fun g c u => (LinearMap.isUnit_iff_ker_eq_bot _).2 (LinearMap.ker_eq_bot.2
    fun x y a => inj (mulVec_injective_iff_isUnit.2 u ((hρ g c x).symm.trans ((congrArg j a).trans (hρ g c y)))))
  have aux_sym_3836 : ∀ g ∈ AuxNs2478 L e, ρ g ∈ aux_sym_8690 𝔤 := fun g m => by
    induction m using Submonoid.closure_induction with
    | mem g a =>
      refine aux_sym_2757 (fun x => LinearMap.ext fun y => inj ?_) (aux_sym_5652 g a.1.2.1 a.1.1) fun z b => a.2 z (Subgroup.closure_mono (fun μ t => ?_) b)
      · change j (ρ g ⁅x, y⁆) = j ⁅ρ g x, ρ g y⁆
        simp only [hρ g a.1.2.1, aux_sym_838, complex_eq_lem_285 s a.1 (aux_sym_7117 x) (aux_sym_7117 y)]
      · obtain ⟨x, x1, aux_sym_9368⟩ := Module.End.HasEigenvalue.exists_hasEigenvector t
        refine fun u => aux_sym_9368 (inj (mulVec_injective_iff_isUnit.2 u ?_))
        rw [map_zero, mulVec_zero, sub_mulVec, ← hρ g a.1.2.1, Module.End.mem_eigenspace_iff.1 x1, map_smul, Algebra.algebraMap_eq_smul_one,
          smul_mulVec, one_mulVec, sub_self]
    | one => exact Set.mem_of_eq_of_mem (LinearMap.ext fun x => inj ((hρ 1 (Commute.one_left e) x).trans (one_mulVec _))) (one_mem _)
    | mul g g' u v a b =>
      refine Set.mem_of_eq_of_mem (LinearMap.ext fun x => inj ?_) (mul_mem a b)
      rw [Module.End.mul_apply, hρ _ (aux_lem_31676 s u).2.1, hρ _ (aux_lem_31676 s v).2.1, hρ _ (aux_lem_31676 s (mul_mem u v)).2.1, mulVec_mulVec]
  have a := aux_lem_31676 s w.1
  obtain ⟨N, aux_sym_3759, hN⟩ : ∃ N, 0 < N ∧ ∀ b ∈ 𝔰, ω ^ N *ᵥ b = b := by
    obtain ⟨t, -, -, t1⟩ := ((wf n).choose_spec L e 𝔰 d s c).1
    choose F aux_sym_5369 aux_sym_4354 using fun i : ℕ => t1 (ω ^ i) ⟨pow_mem w.1 i, by
      induction i with
      | zero => simp
      | succ i k => rw [pow_succ, mulVecLin_mul, Submodule.map_comp, w.2, k]⟩
    obtain ⟨i, k, l, q⟩ := t.finite_toSet.exists_lt_map_eq_of_forall_mem aux_sym_5369
    refine ⟨k - i, Nat.sub_pos_of_lt l, fun b m => mulVec_injective_iff_isUnit.2 (a.1.pow i) ?_⟩
    rw [mulVec_mulVec, pow_mul_pow_sub _ l.le, aux_sym_4354 k b m, aux_sym_4354 i b m, q]
  obtain ⟨m, ζ, x, S, π, m0, z, t1, t2, aux_sym_9222⟩ := aux_sym_9405 (aux_sym_3836 ω w.1) (aux_sym_5652 ω a.2.1 a.1)
  obtain ⟨R, hR⟩ : ∃ R : Module.End ℂ 𝔤 →ₗ[ℂ] aux_sym_5046 n ℂ, ∀ A v, R A *ᵥ v = j (A (p v)) :=
    ⟨LinearMap.toMatrix'.toLinearMap ∘ₗ LinearMap.llcomp ℂ _ _ _ j ∘ₗ LinearMap.lcomp ℂ _ p, fun A v => LinearMap.toMatrix'_mulVec _ v⟩
  refine ⟨m, ζ, j x, S, fun k => R (π k), m0, z, ⟨aux_sym_7117 x, ext_of_mulVec_single fun i => by rw [← map_sum, t1, hR]; exact p2 _, fun k _ =>
    ⟨ext_of_mulVec_single fun i => ?_, ext_of_mulVec_single fun i => ?_, ext_of_mulVec_single fun i => ?_,
      fun l _ q => ext_of_mulVec_single fun i => ?_⟩⟩, fun b m => ?_⟩
  · rw [← map_smul, ← (t2 k).1, ← mulVec_mulVec, hR, hR, ← aux_sym_838]; rfl
  · rw [← mulVec_mulVec, hR, hR, ← p2, p1]
  · rw [← mulVec_mulVec, hR, aux_sym_7117]
  · rw [← mulVec_mulVec, hR, hR, p1, ← Module.End.mul_apply, (t2 k).2 l q, zero_mulVec]; exact map_zero j
  · have q : j (p b) = b := (p2 b).trans ((c.1 b).1 m).1
    have : ∀ i : ℕ, j ((ρ ω ^ i) (p b)) = ω ^ i *ᵥ b := fun i => by
      induction i with
      | zero => simpa using q
      | succ i k => rw [pow_succ', pow_succ', Module.End.mul_apply, hρ _ a.2.1, k, mulVec_mulVec]
    simp only [auxDef_140, ← map_smul, ← map_sum]
    rw [hR, aux_sym_9222 _ N aux_sym_3759 (inj (by rw [this, hN b m, q])), hρ _ a.2.1, q]

namespace aux_sym_9860
variable (t : aux_sym_9860 L e h S π)
include t
theorem aux_sym_9551 {k : ℤ} (m : k ∈ S) (x : aux_sym_3583 n ℂ) : e *ᵥ π k *ᵥ x = π k *ᵥ x ∧ ad L ℂ h *ᵥ π k *ᵥ x = (k : ℂ) • π k *ᵥ x := by
  rw [mulVec_mulVec, mulVec_mulVec, (t.aux_sym_7358 k m).1, (t.aux_sym_7358 k m).2.2.1, smul_mulVec]; exact ⟨rfl, rfl⟩
theorem aux_decl_389 {k : ℤ} (m : k ∈ S) (f : ℤ → ℂ) : π k * auxDef_140 S π f = f k • π k := by
  conv_rhs => rw [← (t.aux_sym_7358 k m).2.1, ← t.sum, mul_sum, smul_sum]
  rw [auxDef_140, mul_sum]
  refine sum_congr rfl fun l a => (mul_smul_comm _ _ _).trans ((eq_or_ne k l).elim (fun e => by rw [e]) fun d => ?_)
  rw [(t.aux_sym_7358 k m).2.2.2 l a d, smul_zero, smul_zero]
theorem mul (f f' : ℤ → ℂ) : auxDef_140 S π f * auxDef_140 S π f' = auxDef_140 S π (f * f') :=
  (sum_mul _ _ _).trans (sum_congr rfl fun k m => by rw [smul_mul_assoc, t.aux_decl_389 m, smul_smul]; rfl)
theorem aux_sym_2745 (c : ℂ) : auxDef_140 S π (fun _ => c) = c • e := by rw [← t.sum, smul_sum, auxDef_140]
theorem aux_sym_62 : auxDef_140 S π 1 = e := (t.aux_sym_2745 1).trans (one_smul _ _)
theorem aux_sym_5495 (f : ℤ → ℂ) : auxDef_140 S π f * e = auxDef_140 S π f ∧ e * auxDef_140 S π f = auxDef_140 S π f := by rw [← t.aux_sym_62, t.mul, t.mul, mul_one, one_mul]; exact ⟨rfl, rfl⟩
theorem AuxNs283 (f : ℤ → ℂ) {j : ℤ} (a : e *ᵥ x = x) (b : ad L ℂ h *ᵥ x = (j : ℂ) • x) : auxDef_140 S π f *ᵥ x = f j • x := by
  conv_rhs => rw [← a, ← t.sum, sum_mulVec, smul_sum]
  rw [auxDef_140, sum_mulVec]
  refine sum_congr rfl fun k m => (smul_mulVec _ _ _).trans ((eq_or_ne k j).elim (fun e => by rw [e]) fun d => ?_)
  have := congrArg (· *ᵥ x) (t.aux_decl_389 m Int.cast)
  rw [show auxDef_140 S π Int.cast = ad L ℂ h * e by rw [← t.sum, mul_sum]; exact sum_congr rfl fun l a => (t.aux_sym_7358 l a).1.symm] at this
  simp only [← mulVec_mulVec, a, b, mulVec_smul, smul_mulVec] at this
  rw [(smul_eq_zero.1 ((sub_smul _ _ _).trans (sub_eq_zero.2 this))).resolve_left (sub_ne_zero.2 (Int.cast_injective.ne d.symm)),
    smul_zero, smul_zero]
theorem aux_decl_176 (s : aux_sym_10453 L e) (f f' : ℤ → ℂ) (c c' : ℂ) (a : ∀ k, f k * f' k = 1) (b : c * c' = 1) :
    (auxDef_140 S π f + c • (1 - e)) * (auxDef_140 S π f' + c' • (1 - e)) = 1 := by
  rw [add_mul, mul_add, mul_add, mul_smul_comm, smul_mul_assoc, smul_mul_smul_comm, mul_sub, sub_mul, mul_sub, sub_mul _ e e, s.1, b, t.mul,
    show f * f' = 1 from funext a, t.aux_sym_62, (t.aux_sym_5495 _).1, (t.aux_sym_5495 _).2]
  simp
theorem aux_sym_9570 (s : aux_sym_10453 L e) {u : ℂ} (u0 : u ≠ 0) (u1 : ‖u‖ ≠ 1) : ∃ g ∈ AuxNs2478 L e, g * e = auxDef_140 S π (u ^ ·) := by
  have z : (1 - e) * e = 0 ∧ e * (1 - e) = 0 := by simp [mul_sub, sub_mul, s.1]
  have g1 : (auxDef_140 S π (u ^ ·) + (1 : ℂ) • (1 - e)) * e = auxDef_140 S π (u ^ ·) := by rw [one_smul, add_mul, z.1, add_zero, (t.aux_sym_5495 _).1]
  refine ⟨_, Submonoid.subset_closure ⟨⟨.of_mul_eq_one _ (t.aux_decl_176 s _ _ 1 1 (fun k => mul_inv_cancel₀ (zpow_ne_zero k u0)) (one_mul 1)),
    by rw [g1, one_smul, mul_add, z.2, add_zero, (t.aux_sym_5495 _).2], fun x => ext_of_mulVec_single fun i => ?_⟩, fun a b o => ?_⟩, g1⟩
  · rw [mul_assoc, mul_assoc, g1, mulVec_mulVec, g1, ← s.1, ← mul_assoc (ad _ _ _), s.1, s.2.2.1 _ (by rw [mulVec_mulVec, s.1]), mul_assoc,
      ← mul_assoc, g1, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, ← t.sum]
    conv_rhs => rw [auxDef_140]
    simp only [sum_mulVec, aux_sym_6671.L.sum_eq_of_finset_lem_161, mulVec_sum, smul_mulVec, aux_sym_6671.L.aux_sym_8511, mulVec_smul, smul_sum, smul_smul]
    refine sum_congr rfl fun k p => sum_congr rfl fun l q => (t.AuxNs283 _ (j := k + l) (aux_sym_10238 s (t.aux_sym_9551 (by assumption) _).1 (t.aux_sym_9551 (by assumption) _).1) ?_).trans ?_
    · rw [aux_sym_6671.L.aux_sym_211, (t.aux_sym_9551 p _).2, (t.aux_sym_9551 q _).2, aux_sym_6671.L.aux_sym_8511, smul_mulVec, mulVec_smul, ← add_smul]
      push_cast; congr 1; ring
    · congr 1; rw [zpow_add₀ u0]; try ring
  · obtain ⟨k, rfl⟩ := (Subgroup.closure_le (Subgroup.zpowers (Units.mk0 u u0))).2 (fun μ m => by_contra fun c => by
      have k : ∀ k : ℤ, μ.1 - u ^ k ≠ 0 := fun k e => c ⟨k, Units.ext ((Units.val_zpow_eq_zpow_val _ _).trans (sub_eq_zero.1 e).symm)⟩
      refine m (Set.mem_of_eq_of_mem (s := {A | IsUnit A}) ?_ (.of_mul_eq_one _ (t.aux_decl_176 s _ _ _ _ (fun j => mul_inv_cancel₀ (k j))
        (mul_inv_cancel₀ (k 0)))))
      simp only [auxDef_140, sub_smul, sum_sub_distrib, ← smul_sum, t.sum, Algebra.algebraMap_eq_smul_one, _root_.zpow_zero]
      module) b
    have := ((Units.coeHom ℂ).isOfFinOrder o).norm_eq_one
    rw [map_zpow, norm_zpow] at this
    rw [(zpow_eq_one_iff_right₀ (norm_nonneg u) u1).1 this]
    rfl
theorem aux_sym_5201 {ζ : ℂ} {m : ℕ} (m0 : 0 < m) (z : IsPrimitiveRoot ζ m) (c : ∀ b ∈ 𝔰, e *ᵥ b = b ∧ auxDef_140 S π (ζ ^ ·) *ᵥ b ∈ 𝔰) (f : ℤ → ℂ) :
    ∀ b ∈ 𝔰, auxDef_140 S π (fun k => f (k % m)) *ᵥ b ∈ 𝔰 := by
  have k : ∀ q : Polynomial ℂ, ∀ b ∈ 𝔰, auxDef_140 S π (fun k => q.eval (ζ ^ k)) *ᵥ b ∈ 𝔰 := fun q => by
    induction q using Polynomial.induction_on with
    | C a => exact fun b m => by simpa [t.aux_sym_2745, smul_mulVec, (c b m).1] using 𝔰.smul_mem a m
    | add p q u v => exact fun b m => by simpa only [auxDef_140, Polynomial.eval_add, add_smul, sum_add_distrib, add_mulVec] using add_mem (u b m) (v b m)
    | monomial i a u =>
      intro b m
      have := u _ (c b m).2
      rw [mulVec_mulVec, t.mul] at this
      simp only [pow_succ, ← mul_assoc, Polynomial.eval_mul_X]
      exact this
  have m1 : (0 : ℤ) < m := Int.natCast_pos.2 m0
  convert k (Lagrange.interpolate (range m) (ζ ^ ·) fun i => f i) with b _ j
  obtain ⟨i, hi⟩ := Int.eq_ofNat_of_zero_le (Int.emod_nonneg j m1.ne')
  have : ζ ^ j = ζ ^ i := by
    rw [← Int.emod_add_mul_ediv j m, zpow_add₀ (z.ne_zero m0.ne'), _root_.zpow_mul, _root_.zpow_natCast, z.pow_eq_one, _root_.one_zpow, mul_one, hi, _root_.zpow_natCast]
  rw [this, hi, Lagrange.eval_interpolate_at_node _ z.injOn_pow (mem_range.2 (Int.ofNat_lt.1 (hi ▸ Int.emod_lt_of_pos j m1)))]
theorem aux_sym_6591 (F : AuxStruct297) [FiniteDimensional ℚ F] (he : ∀ i j, e i j ∈ F) (hf : ∀ k, f k ∈ F) : ∃ (F' : AuxStruct297) (h' : _) (π' : _), FiniteDimensional ℚ F' ∧
    F ≤ F' ∧ aux_sym_9860 L e h' S π' ∧ (∀ k ∈ S, ∀ i j, π' k i j ∈ F') ∧
      ∀ x y, (∀ i, x i ∈ F ∧ y i ∈ F) → auxDef_140 S π f *ᵥ x = y → auxDef_140 S π' f *ᵥ x = y := by
  obtain ⟨F', ψ, A, a1, a2, a3, aux_sym_6438, aux_sym_6135⟩ := spec F ((Set.finite_range h).union (Set.finite_range fun p : S × _ × _ => π p.1 p.2.1 p.2.2))
  have hπ := fun k m i j => aux_sym_6438 _ (.inr ⟨(⟨k, m⟩, i, j), rfl⟩)
  have hh := fun i => (aux_sym_6438 _ (.inl ⟨i, rfl⟩)).1
  have mv : ∀ (M : aux_sym_5046 n ℂ) (v : aux_sym_3583 n ℂ), (∀ i j, M i j ∈ A) → (∀ i, v i ∈ A) → M.map ψ *ᵥ ψ ∘ v = ψ ∘ (M *ᵥ v) := fun M v p q =>
    funext fun i => ((map_sum ψ (fun j => M i j * v j) univ).trans (sum_congr rfl fun j _ => aux_sym_6135 _ (p i j) _ (q j))).symm
  have mm : ∀ M N : aux_sym_5046 n ℂ, (∀ i j, M i j ∈ A) → (∀ i j, N i j ∈ A) → M.map ψ * N.map ψ = (M * N).map ψ := fun M N p q =>
    Matrix.ext fun i j => congrFun (mv M (N · j) p (q · j)) i
  have aux_sym_10448 : ∀ c ∈ F, ∀ k ∈ S, c • (π k).map ψ = (c • π k).map ψ := fun c p k m =>
    Matrix.ext fun i j => ((aux_sym_6135 _ (a3 c p).1 _ (hπ k m i j).1).trans (by rw [(a3 c p).2]; rfl)).symm
  have aux_sym_2758 : e.map ψ = e := Matrix.ext fun i j => (a3 _ (he i j)).2
  have eA := fun i j => (a3 _ (he i j)).1
  have aux_sym_9766 : ad L ℂ (ψ ∘ h) = (ad L ℂ h).map ψ := Matrix.ext fun i j => by
    simp only [ad, Matrix.sum_apply, Matrix.smul_apply, map_apply, smul_eq_mul, map_sum, ← zsmul_eq_mul', map_zsmul, Function.comp_apply]
  refine ⟨F', ψ ∘ h, fun k => (π k).map ψ, a1, a2, ⟨by rw [← aux_sym_2758, mv _ _ eA hh, t.mem], by rw [← aux_sym_2758, ← t.sum]; exact (map_sum ψ.mapMatrix _ _).symm,
    fun k m => ⟨?_, by rw [← aux_sym_2758, mm _ _ (hπ k m · · |>.1) eA, (t.aux_sym_7358 k m).2.1], by rw [← aux_sym_2758, mm _ _ eA (hπ k m · · |>.1), (t.aux_sym_7358 k m).2.2.1],
      fun l a d => by rw [mm _ _ (hπ k m · · |>.1) (hπ l a · · |>.1), (t.aux_sym_7358 k m).2.2.2 l a d]; exact map_zero ψ.mapMatrix⟩⟩,
    fun k m i j => (hπ k m i j).2, fun x y p q => ?_⟩
  · rw [aux_sym_9766, mm _ _ (fun i j => ?_) (hπ k m · · |>.1), (t.aux_sym_7358 k m).1, aux_sym_10448 _ (intCast_mem F k) k m]
    rw [ad, Matrix.sum_apply]
    exact sum_mem fun a _ => mul_mem (hh a) (intCast_mem A _)
  · have := mv (auxDef_140 S π f) x (fun i j => by
      rw [auxDef_140, Matrix.sum_apply]
      exact sum_mem fun k m => mul_mem (a3 _ (hf k)).1 (hπ k m i j).1) fun i => (a3 _ (p i).1).1
    rwa [q, show ψ ∘ x = x from funext fun i => (a3 _ (p i).1).2, show ψ ∘ y = y from funext fun i => (a3 _ (p i).2).2,
      show (auxDef_140 S π f).map ψ = _ from (map_sum ψ.mapMatrix _ _).trans (sum_congr rfl fun k m => (aux_sym_10448 _ (hf k) k m).symm)] at this
end aux_sym_9860

theorem aux_sym_8248 (wf : AuxNs406) : AuxNs915 := fun n => ⟨0, fun L e 𝔰 d s c ω w => by
  obtain ⟨m, ζ, h, S, π, m0, z, t, k⟩ := aux_sym_6162 wf d s c w
  have q : ∀ k ∈ S, ∀ b, π k *ᵥ b ∈ wt L h k := fun k m b => Module.End.mem_eigenspace_iff.2 (t.aux_sym_9551 m b).2
  refine ⟨m, ζ, h, m0, z.pow_eq_one, t.mem, fun b => ?_, fun g a b p => ?_⟩
  · rw [← t.sum, sum_mulVec]
    exact sum_mem fun k m => Submodule.mem_iSup_of_mem k (q k m b)
  · rw [← k b p, auxDef_140, sum_mulVec]
    conv_lhs => rw [← ((c.1 b).1 p).1, ← t.sum, sum_mulVec, mulVec_sum]
    exact sum_congr rfl fun k m => (a k _ (q k m b) (t.aux_sym_9551 m b).1).trans (smul_mulVec _ _ _).symm⟩

theorem eq_of_complex_lem_808 {u : ℂ} (h : u ≠ 0) (a b : ℤ) : u ^ (a - b) = u ^ a * (u ^ b)⁻¹ := zpow_sub₀ h a b
theorem aux_lem_4750 (wf : AuxNs406) (ch : auxDef_1838) (aux_sym_3824 : numberFieldFinrankDef_77) (pd : auxDef_13979) : primeComplexDef_5 := fun n => ⟨0, fun L e 𝔰 d s c ω w K r _ aux_sym_6612 eK h_step_27540 => by
  obtain ⟨m, ζ, h, S, π, m0, z, t, k⟩ := aux_sym_6162 wf d s c w
  have sp := ((wf n).choose_spec L e 𝔰 d s c).2.2
  have aux_sym_4847 := fun b m => ((c.1 b).1 m).1
  haveI := IntermediateField.adjoin.finiteDimensional (K := ℚ) (IsIntegral.of_pow m0 (z.pow_eq_one ▸ isIntegral_one))
  have aux_sym_7014 := (le_sup_right : _ ≤ K ⊔ _) (IntermediateField.mem_adjoin_simple_self ℚ ζ)
  obtain ⟨F, h, π, _, le, t, aux_sym_5333, k'⟩ := t.aux_sym_6591 (f := (ζ ^ ·)) _ (fun i j => (le_sup_left : K ≤ _) (eK i j)) fun k => zpow_mem aux_sym_7014 k
  replace k : ∀ b ∈ 𝔰, auxDef_140 S π (ζ ^ ·) *ᵥ b = ω *ᵥ b := sp.trans (Submodule.span_le (p := LinearMap.eqLocus (mulVecLin _) ω.mulVecLin).2
    fun ν a => k' _ _ (fun i => ⟨(le_sup_left : K ≤ _) (h_step_27540 ν a i), (le_sup_left : K ≤ _) (h_step_27540 (ω *ᵥ ν) ⟨w.2.le ⟨ν, a.1, rfl⟩, by
      obtain ⟨⟨U, rfl⟩, -, q⟩ := (complex_iff_lem_77 s).1 (aux_lem_31676 s w.1)
      rw [← U.mul_inv_eq_iff_eq_mul.2 (q ν (aux_sym_4847 ν a.1)), spectrum.units_conjugate]
      exact a.2⟩ i)⟩) (k ν a.1))
  haveI : NumberField F := ⟨⟩
  obtain ⟨l, v, -, l1, -, aux_sym_1247, -⟩ := ch.choose_spec (aux_sym_2949 F) 1 (r * (discr F).natAbs) ∅ ⟨F, inferInstance, le_rfl⟩ (by simp)
    (Nat.mul_pos aux_sym_6612 (Int.natAbs_pos.2 (discr_ne_zero F))) fun q O σ a b => (aux_sym_3824 F).2 q O σ a fun x => b (x.mul_left r)
  haveI := Fact.mk v.hp.1
  obtain ⟨v, -, p⟩ := pd l v F
  obtain ⟨p1, p2⟩ := p (by simpa using aux_sym_1247) fun x => l1 ((Int.natCast_dvd.1 x).mul_left r)
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq (l : ℂ) m0
  obtain ⟨τ, h_step_31902, h_step_21510⟩ := p2 m u ζ (le aux_sym_7014) m0 hu z.pow_eq_one
  have u0 : u ≠ 0 := ne_zero_pow m0.ne' (hu ▸ Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero)
  obtain ⟨g, g1, g2⟩ := t.aux_sym_9570 s u0 fun a => (Fact.out : l.Prime).ne_one (by
    have := congrArg norm hu
    rw [norm_pow, a, one_pow, Complex.norm_natCast] at this
    exact_mod_cast this.symm)
  have ga := aux_lem_31676 s g1
  replace g2 : ∀ b ∈ 𝔰, g *ᵥ b = auxDef_140 S π (u ^ ·) *ᵥ b := fun b m => by rw [← g2, ← mulVec_mulVec, aux_sym_4847 b m]
  have pr := t.aux_sym_5201 m0 z fun b m => ⟨aux_sym_4847 b m, k b m ▸ w.2.le ⟨b, m, rfl⟩⟩
  have en : ∀ (f : ℤ → ℂ) ν i, (auxDef_140 S π f *ᵥ ν) i = ∑ k ∈ S, f k * (π k *ᵥ ν) i := fun f ν i => by
    simp only [auxDef_140, sum_mulVec, smul_mulVec, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have aux_sym_8653 : ∀ ν : aux_sym_3583 n ℂ, (∀ i, ν i ∈ K) → ∀ k ∈ S, ∀ i, (π k *ᵥ ν) i ∈ F := fun ν a k m i =>
    sum_mem (t := univ) fun j _ => mul_mem (aux_sym_5333 k m i j) ((le_sup_left.trans le) (a j))
  obtain ⟨B, hB⟩ : ∃ B, B = auxDef_140 S π fun k => (u ^ (k % m))⁻¹ := ⟨_, rfl⟩
  have aux_sym_10729 : ∀ b ∈ 𝔰, B *ᵥ b ∈ 𝔰 := hB ▸ pr fun k => (u ^ k)⁻¹
  obtain ⟨α, hα⟩ : ∃ α : aux_sym_3583 n ℂ →ₗ[ℂ] Module.End ℂ (aux_sym_3583 n ℂ), ∀ ν, α ν = toLinAlgEquiv' (ad L ℂ (B *ᵥ ν) * e) :=
    ⟨toLin'.toLinearMap ∘ₗ LinearMap.mulRight ℂ e ∘ₗ aux_sym_6671.L.aux_sym_5248 L ℂ ∘ₗ B.mulVecLin, fun _ => rfl⟩
  obtain ⟨ν, aux_sym_5277, h_step_53381⟩ := aux_decl_305 (𝔰.toAddSubmonoid ⊓ .pi .univ fun _ => K.toSubfield.toAddSubmonoid) α fun a p =>
    ⟨by rw [hα, minpoly.algEquiv_eq]; exact c.2 _ (aux_sym_10729 a p.1), fun b q => by
      have a1 : Commute _ e := s.2.2.1 _ (aux_sym_4847 _ (aux_sym_10729 a p.1))
      have aux_sym_8407 : Commute _ e := s.2.2.1 _ (aux_sym_4847 _ (aux_sym_10729 b q.1))
      have : Commute (ad L ℂ (B *ᵥ b)) (ad L ℂ (B *ᵥ a)) := sub_eq_zero.1 (by
        rw [← aux_sym_6671.L.aux_eq_lem_5927, ((c.1 _).1 (aux_sym_10729 a p.1)).2 _ (aux_sym_10729 b q.1), aux_sym_6671.L.aux_eq_zero_lem_1359])
      rw [hα, hα]
      exact ((this.mul_right aux_sym_8407).mul_left (a1.symm.mul_right (.refl e))).map _⟩
  simp only [hα, toLinAlgEquiv'_apply, ← mulVec_mulVec] at h_step_53381
  have : ∀ i, (g *ᵥ B *ᵥ ν) i ∈ F := fun i => by
    rw [g2 _ (aux_sym_10729 ν aux_sym_5277.1), mulVec_mulVec, hB, t.mul, en]
    refine sum_mem fun j a => mul_mem ?_ (aux_sym_8653 ν (aux_sym_5277.2 · trivial) j a i)
    rw [Pi.mul_apply, ← eq_of_complex_lem_808 u0, Int.emod_def, sub_sub_cancel, _root_.zpow_mul, _root_.zpow_natCast, hu]
    exact zpow_mem (natCast_mem F l) _
  choose a ha using fun i => p1 _ (this i)
  replace ha : v.κ ∘ a = g *ᵥ B *ᵥ ν := funext ha
  refine ⟨l, _, v, τ, a, 𝔰.map g.mulVecLin, fun x => l1 (x.mul_right _), fun x y => p1 x ((le_sup_left.trans le) y), h_step_31902,
    ⟨_, aux_sym_10729 ν aux_sym_5277.1, ha.symm⟩, fun b aux_sym_8407 aux_sym_6691 => ?_, g, g1, rfl, fun μ q => funext fun i => ?_⟩
  · obtain ⟨b, rfl⟩ := mulVec_surjective_iff_isUnit.2 ga.1 b
    have inj := mulVec_injective_iff_isUnit.2 ga.1
    replace aux_sym_8407 : e *ᵥ b = b := inj (by rw [mulVec_mulVec, ga.2.1, ← mulVec_mulVec, aux_sym_8407])
    rw [ha, ← complex_eq_lem_285 s ga (aux_sym_4847 _ (aux_sym_10729 ν aux_sym_5277.1)) aux_sym_8407, ← mulVec_zero g] at aux_sym_6691
    refine ⟨b, (c.1 b).2 ⟨aux_sym_8407, fun x y => ?_⟩, rfl⟩
    have := h_step_53381 b (by rw [aux_sym_8407, inj aux_sym_6691]) _ (Submodule.span_mono (fun μ q => by exact ⟨q.1, fun i _ => h_step_27540 μ q i⟩) (sp (pr (u ^ ·) x y)))
    rwa [aux_sym_8407, mulVec_mulVec, hB, t.mul, show _ * _ = (1 : ℤ → ℂ) from funext fun j => inv_mul_cancel₀ (zpow_ne_zero _ u0), t.aux_sym_62, aux_sym_4847 x y] at this
  · rw [Function.comp_apply, g2 μ q.1, g2 (ω *ᵥ μ) (w.2.le ⟨μ, q.1, rfl⟩), ← k μ q.1, mulVec_mulVec, t.mul, en, en, map_sum]
    refine sum_congr rfl fun j a => ?_
    obtain ⟨y, hy⟩ := p1 _ (aux_sym_8653 μ (h_step_27540 μ q) j a i)
    rw [map_mul, map_zpow₀, h_step_21510, ← hy, h_step_31902, _root_.mul_zpow, mul_comm (ζ ^ j)]
    rfl⟩
end aux_sym_6671.aux_sym_3065.aux_sym_6157
