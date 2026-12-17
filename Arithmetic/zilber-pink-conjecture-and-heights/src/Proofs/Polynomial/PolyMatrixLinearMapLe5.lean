import Proofs.Matrix.MatrixDetSubmoduleIff7
import Proofs.Matrix.MatrixSubgroupFinset
import Proofs.Matrix.MatrixDetTrace45
import Proofs.Matrix.MatrixDetSubmoduleEqZero4
import Proofs.Matrix.MatrixDetFinrank20

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_6529.Ab
open Matrix Complex aux_sym_6671.L aux_sym_6671.aux_sym_10278 aux_sym_6671.aux_sym_10665.P aux_sym_6671.aux_sym_6529.aux_sym_7990
open W (auxDef_2239 aux_sym_1372 aux_sym_816 auxDef_194 aux_sym_8415 matrixDef_334 aux_sym_2678 AuxNs5263 aux_sym_5458 aux_sym_4831 aux_sym_11009 AuxNs173 aux_sym_1830)
open aux_sym_10665 (aux_sym_364)
open aux_sym_9078 (aux_sym_3628 AuxNs196 AuxNs1460)
open NormedSpace (exp)

theorem aux_le_lem_928 (P : Polynomial ℕ) : ∃ c, ∀ t, P.eval t ≤ (t + 2) ^ c := by
  induction P using Polynomial.induction_on' with
  | add P Q a b =>
    obtain ⟨⟨c, a⟩, d, b⟩ := a, b
    refine ⟨c + d + 1, fun t => ?_⟩
    have := (a t).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_right c d))
    have := (b t).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_left d c))
    rw [Polynomial.eval_add, pow_succ]
    nlinarith [Nat.zero_le ((t + 2) ^ (c + d) * t)]
  | monomial n a => exact ⟨a + n, fun t => by
      rw [Polynomial.eval_monomial, pow_add]; exact Nat.mul_le_mul (aux_le_lem_10351 a t) (Nat.pow_le_pow_left (by omega) n)⟩
theorem aux_decl_53 {x y z t e c c' : ℕ} (a : x ≤ (t + 2) ^ e) (b : y ≤ (t + 2) ^ e) (d : z ≤ t) (l : (e + 2) * c ≤ c') :
    ((x : ℝ) + y + z + 2) ^ c ≤ ((t + 2 : ℕ) : ℝ) ^ c' := by
  have : 1 ≤ (t + 2) ^ e := Nat.one_le_pow _ _ (by omega)
  have : x + y + z + 2 ≤ (t + 2) ^ (e + 2) := by rw [pow_add]; nlinarith [Nat.zero_le ((t + 2) ^ e * t ^ 2), Nat.mul_le_mul_right t this]
  exact_mod_cast (Nat.pow_le_pow_left this c).trans ((pow_mul _ _ _).symm.trans_le (Nat.pow_le_pow_right (by omega) l))
theorem aux_lem_9112 {P Q : ℕ → Prop} (a : AuxNs1460 P) (b : AuxNs1460 Q) : AuxNs1460 fun M => P M ∧ Q M :=
  let ⟨_, p, a⟩ := a; let ⟨_, q, b⟩ := b
  ⟨_, mul_pos p q, fun M m d => ⟨a M m ((dvd_mul_right _ _).trans d), b M m ((dvd_mul_left _ _).trans d)⟩⟩
section
variable {κ κ' : Type} {β β' : ℝ} {x : κ → ℂ} {x' : κ' → ℂ}
theorem aux_lem_8397 (h : AuxNs173 β x) (k : ℕ) (l : k * β ≤ β') (n : x' ≠ 0) (e : ∀ i, ∃ j, x' i = x j ^ k) : AuxNs173 β' x' :=
  let ⟨s, s0, a⟩ := h.2
  ⟨n, s ^ k, pow_ne_zero _ s0, fun i => (e i).elim fun j q => by rw [q, ← mul_pow]; exact W.aux_sym_3091.mono (W.aux_sym_3091.pow (a j) k) l⟩
theorem of_complex_lem_642 (h : AuxNs173 β x) (l : β ≤ β') {x' : κ → ℂ} {c c' : ℂ} (c0 : c ≠ 0) (c1 : c' ≠ 0) (e : ∀ i, c * x i = c' * x' i) : AuxNs173 β' x' :=
  let ⟨s, s0, a⟩ := h.2
  ⟨fun z => h.1 (funext fun i => (mul_eq_zero.1 ((e i).trans (by simp [z]))).resolve_left c0), s / c * c',
    mul_ne_zero (div_ne_zero s0 c0) c1, fun i => by rw [mul_assoc, ← e, ← mul_assoc, div_mul_cancel₀ _ c0]; exact W.aux_sym_3091.mono (a i) l⟩
end
theorem aux_sym_3151 {a b : ℕ} (Λ : Matrix (Fin a) (Fin b) ℚ) (z : aux_sym_3583 a ℝ) (C : ℝ) (j : ℕ) :
    ∃ C' : ℝ, ∀ y, C * (1 + ‖aux_sym_816 Λ y + z‖) ^ j ≤ C' * (1 + ‖y‖) ^ j := by
  obtain ⟨A, p, e⟩ := (aux_sym_4062 Λ).mulVecLin.toContinuousLinearMap.bound
  refine ⟨|C| * (1 + A + ‖z‖) ^ j, fun y => ?_⟩
  have : ‖aux_sym_816 Λ y‖ ≤ A * ‖y‖ := e y
  rw [mul_assoc, ← mul_pow]
  exact mul_le_mul (le_abs_self C) (pow_le_pow_left₀ (by positivity) (by
    nlinarith [norm_nonneg y, norm_nonneg z, norm_add_le (aux_sym_816 Λ y) z, mul_nonneg (norm_nonneg y) (norm_nonneg z)]) j)
      (by positivity) (abs_nonneg C)
theorem aux_eq_lem_8227 {a : ℕ} (y : aux_sym_3583 a ℝ) : aux_sym_816 1 y = y := (congrArg (· *ᵥ y) aux_eq_lem_4667).trans (one_mulVec y)
open scoped Matrix.Norms.Operator in
theorem aux_sym_9322 {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (Λ : aux_sym_5046 n ℝ →ₗ[ℝ] V) {A : aux_sym_5046 n ℝ}
    (h : ∀ s : ℝ, Λ (exp (s • A)) = 0) : Λ A = 0 := by
  have := ((LinearMap.toContinuousLinearMap Λ).hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_exp_smul_const' A (0 : ℝ))).unique
    ((hasDerivAt_const (0 : ℝ) (0 : V)).congr_of_eventuallyEq (.of_forall h))
  rwa [zero_smul, NormedSpace.exp_zero, mul_one] at this

variable {D H : AuxStruct54} {l l' : aux_sym_5046 D.n ℚ} {y z : aux_sym_3583 D.n ℝ} {φ : Matrix (Fin D.n) (Fin H.n) ℚ} {γ : aux_sym_5527 D.n}
  {t : aux_sym_5046 D.n ℚ} {B B' : ℕ}
theorem aux_sym_773 : aux_sym_4831 D (aux_sym_1372 1) = D.X := Set.ext fun y => and_iff_left (aux_eq_lem_8227 y)
theorem aux_decl_416 (h : γ ∈ D.aux_sym_5807 3) : auxDef_4889 D.L D.y₀ γ := (((aux_lem_8125 D 3).1 γ).1 h).1
theorem aux_sym_2279 (h : γ ∈ D.aux_sym_5807 3) : D.AuxNs199 D (aux_sym_3395 γ) := (aux_lem_8125 D 3).2 γ (aux_decl_416 h)
theorem aux_sym_6759 (γ : aux_sym_5527 D.n) (y : aux_sym_3583 D.n ℝ) : aux_sym_816 (aux_sym_3395 γ) y = aux_sym_47 γ y := congrArg (· *ᵥ y) (Matrix.ext fun _ _ => Rat.cast_intCast _)
theorem aux_eq_lem_12538 (γ : aux_sym_5527 D.n) : aux_sym_3395 γ * aux_sym_3395 γ⁻¹ = 1 ∧ aux_sym_3395 γ⁻¹ * aux_sym_3395 γ = 1 := aux_eq_lem_10532 γ
theorem aux_eq_lem_8987 {a b c : ℕ} (α : Matrix (Fin a) (Fin b) ℚ) (β : Matrix (Fin b) (Fin c) ℚ) (y : aux_sym_3583 c ℝ) : aux_sym_816 (α * β) y = aux_sym_816 α (aux_sym_816 β y) :=
  (congrArg (· *ᵥ y) (aux_eq_lem_15563 α β)).trans (mulVec_mulVec y _ _).symm
theorem aux_mem_lem_43 (h : γ ∈ D.aux_sym_5807 3) (m : y ∈ aux_sym_4831 D (aux_sym_1372 l)) : aux_sym_47 γ y ∈ aux_sym_4831 D (aux_sym_1372 (aux_sym_3395 γ * l * aux_sym_3395 γ⁻¹)) := ⟨aux_sym_9938 (aux_decl_416 h) m.1, by
  change aux_sym_816 _ _ = _
  rw [← aux_sym_6759, ← aux_eq_lem_8987, mul_assoc, (aux_eq_lem_12538 γ).2, mul_one, aux_eq_lem_8987, show aux_sym_816 l y = y from m.2]⟩
theorem aux_lem_17380 (h : γ ∈ D.aux_sym_5807 3) (m : aux_sym_5458 D B y) : aux_sym_5458 D B (aux_sym_47 γ y) := by
  simpa only [one_pow, mul_one, aux_sym_6759] using aux_lem_21359 (aux_sym_2279 h) (aux_lem_11501 _) ((congrArg (matrixDef_334 1) (inv_eq_right_inv (aux_eq_lem_12538 γ).1)).mpr (aux_lem_11501 γ⁻¹.1)) m
theorem aux_lem_31219 (gp : auxDef_144) (aux_sym_9570 : auxDef_4023) (s : auxDef_194 D) (h : γ ∈ D.aux_sym_5807 3) (m : aux_sym_10258 D B t l) : aux_sym_10258 D B t (aux_sym_3395 γ * l * aux_sym_3395 γ⁻¹) := by
  obtain ⟨α, ⟨a1, a2, a3⟩, e⟩ := m
  choose A hA using (((aux_lem_8125 D 3).1 γ).1 h).2
  have := aux_sym_9570 D _ 1 s (aux_sym_2279 h) (Nat.coprime_one_left 3) (by
    convert (IsIntegral.of_finite ℤ (of A)).map (Int.castRingHom ℚ).mapMatrix.toIntAlgHom using 1
    ext i j
    have := congrArg (Int.cast : ℤ → ℚ) (hA i j)
    simp only [Matrix.sub_apply, Matrix.one_apply] at this
    push_cast at this
    simp [aux_sym_3395, Matrix.one_apply, this])
  exact ⟨aux_sym_3395 γ * α, ⟨aux_lem_28435 (aux_sym_2279 h) a1, (congrArg (· ∈ aux_sym_11009 D) (aux_eq_lem_15563 (aux_sym_3395 γ) α)).mpr (((gp D).2.2.1 _ this).2.2 _ a2),
     one_mul B ▸ aux_lem_296 (aux_lem_11501 _) a3⟩, by
    rw [mul_assoc, ← mul_assoc (aux_sym_3395 γ⁻¹), (aux_eq_lem_12538 γ).2, one_mul, mul_assoc, e, mul_assoc]⟩
theorem aux_lem_30871 (m : aux_sym_10258 D B t l) (h : B ≤ B') : aux_sym_10258 D B' t l := m.imp fun _ a => ⟨⟨a.1.1, a.1.2.1, aux_lem_9774 a.1.2.2 h⟩, a.2⟩
theorem aux_iff_lem_1079 {Γ k f} : aux_sym_4509 D Γ 1 k f ↔ f ∈ D.aux_sym_4913 ∧ ∀ γ ∈ Γ, ∀ y ∈ D.X, f (aux_sym_47 γ y) = D.aux_sym_9256 (aux_sym_364 D γ) y ^ k * f y := by
  simp only [aux_sym_4509, aux_sym_10278.AuxNs462, aux_sym_773, mul_one, one_mul, forall_const]; rfl
theorem aux_lem_30744 {g r τ q} (h : aux_sym_8690 (g := g) D l r τ B q) (a : B ≤ B') : aux_sym_8690 D l r τ B' q :=
  ⟨⟨h.inv.1, h.inv.2.1, aux_lem_9774 h.inv.2.2.1 a, fun k => (h.inv.2.2.2.1 k).imp fun _ b => ⟨b.1, b.2.1.trans a, b.2.2⟩,
    h.inv.2.2.2.2⟩, h.lie, h.aux_sym_5619.imp fun _ => Exists.imp fun _ b => ⟨b.1, fun A m => (b.2.1 A m).imp_left (le_trans' (Nat.cast_le.2 a)),
    b.2.2⟩, fun y m v e => (h.aux_sym_752 y m v e).imp_right fun b z => (b z).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 a) (aux_le_lem_9115 m.1 v))⟩
theorem aux_lem_22153 (h : aux_sym_8415 H D φ B B) (a : B ≤ B') : aux_sym_8415 H D φ B' B' :=
  ⟨aux_lem_9774 h.1 a, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1.trans (Nat.cast_le.2 a), h.2.2.2.2.2⟩
theorem aux_sym_8660 {f g : aux_sym_3583 D.n ℝ → ℂ} (a : D.aux_sym_8435 f) (b : D.aux_sym_8435 g) (k : ℕ) : D.aux_sym_8435 fun y => f y * g y ^ k :=
  let ⟨u, a, a'⟩ := a; let ⟨v, b, b'⟩ := b
  ⟨fun x => u x * v x ^ k, a.mul (b.pow k), fun y m => congrArg₂ (· * · ^ k) (a' y m) (b' y m)⟩
theorem aux_sym_5283 (s : auxDef_194 D) : MatrixStruct4 D 1 D 1 0 := ⟨⟨s, by simp, fun x => by simp [aux_eq_zero_lem_1359]⟩, by simp [aux_eq_lem_8227, aux_sym_773],
  ⟨fun ω m => ⟨ω, m, by simp⟩, fun ω m => ⟨ω, m, by simp⟩⟩, 1, one_pos, by simp⟩
theorem aux_lem_32772 (s : MatrixStruct4 D l H φ z) : ∃ ψ : Matrix (Fin H.n) (Fin D.n) ℚ, ∀ y, aux_sym_816 ψ (aux_sym_816 φ y + z) + -aux_sym_816 ψ z = y := by
  obtain ⟨q, q0, e⟩ := s.aux_sym_9261
  refine ⟨q⁻¹ • ((aux_sym_9261 H.L ℚ)⁻¹ * (φᵀ * aux_sym_9261 D.L ℚ)), fun y => ((congrArg (· + _) (mulVec_add _ _ _)).trans (add_neg_cancel_right _ _)).trans
    ((aux_eq_lem_8987 _ _ _).symm.trans ?_)⟩
  rw [Matrix.smul_mul, Matrix.mul_assoc, e, Matrix.mul_smul, inv_smul_smul₀ q0.ne', nonsing_inv_mul _ (det_ne_zero_lem_7 H.mem).isUnit, aux_eq_lem_8227]
theorem aux_sym_7269 (s : auxDef_194 D) (b : aux_sym_6058 D) (u : MatrixStruct4 D l H φ z) : aux_sym_6058 H := by
  obtain ⟨ω, m, n⟩ := b
  obtain ⟨ω', m', e⟩ := u.aux_sym_5619.1 ω m
  obtain ⟨ψ, i⟩ := aux_lem_32772 u
  refine ⟨ω', m', fun q k => (s.2 (LinearMap.ker (ω - q • 1).mulVecLin) fun x v h => ?_).elim (fun h => u.hom.1.1 ?_) fun h =>
    n q (sub_eq_zero.1 (ext_iff_mulVec.2 fun v => (h.ge trivial : v ∈ _).trans (zero_mulVec v).symm))⟩
  · rw [LinearMap.mem_ker, mulVecLin_apply] at h ⊢
    rw [mulVec_mulVec, (Commute.sub_left (m x) ((Commute.one_left _).smul_left q)).eq, ← mulVec_mulVec, h, mulVec_zero]
  · obtain rfl : φ = 0 := ext_iff_mulVec.2 fun v => (h.le (show (ω - q • 1) *ᵥ φ *ᵥ v = 0 by
      rw [mulVec_mulVec, Matrix.sub_mul, e, k]; simp) : φ *ᵥ v = 0).trans (zero_mulVec v).symm
    simpa [aux_sym_816] using (i _).symm
open scoped Matrix.Norms.Operator in
theorem aux_sym_8482 (a : D.AuxNs199 D l) (b : l * l = 1) (e : aux_sym_4831 D (aux_sym_1372 l) ⊆ aux_sym_4831 D (aux_sym_1372 l')) (m : y ∈ aux_sym_4831 D (aux_sym_1372 l)) :
    aux_sym_4062 l' * (ad D.L ℝ y * (1 + aux_sym_4062 l)) = ad D.L ℝ y * (1 + aux_sym_4062 l) ∧ aux_sym_4062 l * aux_sym_4062 l = 1 ∧ (aux_sym_4062 l)ᵀ * aux_sym_9261 D.L ℝ = aux_sym_9261 D.L ℝ * aux_sym_4062 l ∧
      Commute (aux_sym_4062 l) (ad D.L ℝ y) := by
  have q : aux_sym_4062 l * aux_sym_4062 l = 1 := (aux_eq_lem_15563 l l).symm.trans ((congrArg aux_sym_4062 b).trans aux_eq_lem_4667)
  have c : ∀ v, aux_sym_4062 l *ᵥ v = v → Commute (aux_sym_4062 l) (ad D.L ℝ v) := fun v h => (aux_eq_lem_6556 a.2.2 v).trans (by rw [h])
  refine ⟨ext_iff_mulVec.2 fun u => ?_, q, by rw [← mul_one (_ * _), ← q, ← mul_assoc, (aux_lem_153 a).aux_sym_9261], c y m.2⟩
  have k := c ((1 + aux_sym_4062 l) *ᵥ u) (by rw [mulVec_mulVec, mul_add, q, mul_one, add_comm])
  rw [← mulVec_mulVec, ← mulVec_mulVec, aux_eq_lem_10312 y, mulVec_neg, neg_inj, ← sub_eq_zero]
  generalize (1 + aux_sym_4062 l) *ᵥ u = v at k
  refine aux_sym_9322 (((aux_sym_4062 l').mulVecLin - LinearMap.id) ∘ₗ (mulVecBilin ℝ ℝ).flip y) fun s => sub_eq_zero.2 (e ⟨?_, ?_⟩).2
  · exact aux_sym_8511 (L := D.L) s v ▸ (exp_mem_lem_10 D (s • v)).2 y m.1
  · exact (mulVec_mulVec _ _ _).trans ((congrArg (· *ᵥ y) (k.smul_right s).exp_right.eq).trans
      ((mulVec_mulVec _ _ _).symm.trans (congrArg _ m.2)))
open scoped Matrix.Norms.Operator in
theorem aux_sym_1626 (s : auxDef_194 D) (a : D.AuxNs199 D l) (a' : D.AuxNs199 D l') (b : l * l = 1) (b' : l' * l' = 1) (e : aux_sym_4831 D (aux_sym_1372 l) ⊆ aux_sym_4831 D (aux_sym_1372 l'))
    (e' : aux_sym_4831 D (aux_sym_1372 l') ⊆ aux_sym_4831 D (aux_sym_1372 l)) (m : y ∈ aux_sym_4831 D (aux_sym_1372 l)) : l = l' := by
  obtain ⟨p, q, k, c⟩ := aux_sym_8482 a b e m
  obtain ⟨p', -, k', c'⟩ := aux_sym_8482 a' b' e' (e m)
  have u := (isUnit_iff_isUnit_det _).2 (det_ne_zero_lem_7 (R := ℝ) D.mem).isUnit
  have sk := fun x => eq_neg_of_add_eq_zero_left (aux_eq_zero_lem_1453 (L := D.L) (R := ℝ) x)
  have t : aux_sym_4062 l * (aux_sym_4062 l' * ad D.L ℝ y) = ad D.L ℝ y := by
    have h := congrArg (·ᵀ * aux_sym_9261 D.L ℝ) p
    simp only [transpose_mul, transpose_add, transpose_one, mul_assoc, k'] at h
    simp only [← mul_assoc _ (aux_sym_9261 D.L ℝ), sk, neg_mul, mul_neg, neg_inj, add_mul, one_mul, k] at h
    simp only [← mul_assoc, k] at h
    simp only [mul_assoc, ← mul_add] at h
    replace h := u.mul_left_cancel h
    simp only [mul_add, mul_one] at p'
    rw [c'.eq, show ad D.L ℝ y * aux_sym_4062 l' = aux_sym_4062 l * ad D.L ℝ y from smul_right_injective _ (two_ne_zero' ℝ) (by
      linear_combination (norm := module) h - p'), ← mul_assoc, q, one_mul]
  have f : ∀ x ∈ D.X, aux_sym_4062 l' *ᵥ x = aux_sym_4062 l *ᵥ x := fun x o => by
    obtain ⟨_, ⟨v, rfl⟩, rfl, -⟩ := ((A.aux_decl_187 D).2.2.2.2 y m.1).2.2.1 x o
    have : Commute (aux_sym_4062 l * aux_sym_4062 l') (ad D.L ℝ (ad D.L ℝ y *ᵥ v)) := (((aux_lem_153 a').mul (aux_lem_153 a)).h _).trans (by rw [mulVec_mulVec, mul_assoc, t])
    rw [← one_mulVec (aux_sym_4062 l' *ᵥ _), ← q, ← mulVec_mulVec, mulVec_mulVec _ (aux_sym_4062 l) (aux_sym_4062 l'), mulVec_mulVec y, mulVecLin_apply, this.exp_right.eq,
      ← mulVec_mulVec, ← mulVec_mulVec, show aux_sym_4062 l' *ᵥ y = y from (e m).2, show aux_sym_4062 l *ᵥ y = y from m.2]
  let U : aux_sym_5898 D.n :=
    { carrier := {w | ∀ x ∈ D.X, aux_sym_8218 w ⬝ᵥ aux_sym_9261 D.L ℝ *ᵥ x = 0}
      zero_mem' x _ := by simp [aux_sym_8218, dotProduct]
      add_mem' := fun {v w} g h x o => by
        rw [show aux_sym_8218 (v + w) = aux_sym_8218 v + aux_sym_8218 w from funext fun _ => Rat.cast_add _ _, add_dotProduct, g x o, h x o, add_zero]
      smul_mem' r w h x o := by rw [aux_eq_lem_3820, smul_dotProduct, h x o, smul_zero] }
  refine (s.2 U fun v w h x o => ?_).elim (fun h => ext_iff_mulVec.2 fun v => sub_eq_zero.1 (h.le fun x o => ?_)) fun h =>
    (s.1 (eq_zero_of_mulVec_eq_zero (det_ne_zero_lem_7 D.mem) (funext fun i => ?_))).elim
  · rw [← aux_eq_lem_7051, ← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, sk, neg_mulVec, dotProduct_neg, neg_eq_zero, ← mulVec_mulVec]
    exact aux_sym_9322 (dotProductBilin ℝ ℝ (aux_sym_8218 w) ∘ₗ (aux_sym_9261 D.L ℝ).mulVecLin ∘ₗ (mulVecBilin ℝ ℝ).flip x) fun r =>
      h _ (aux_sym_8511 (L := D.L) r (aux_sym_8218 v) ▸ (exp_mem_lem_10 D (r • aux_sym_8218 v)).2 x o)
  · rw [show aux_sym_8218 (l *ᵥ v - l' *ᵥ v) = aux_sym_8218 (l *ᵥ v) - aux_sym_8218 (l' *ᵥ v) from funext fun _ => Rat.cast_sub _ _, ← eq_of_matrix_lem_481, ← eq_of_matrix_lem_481, sub_dotProduct,
      ← vecMul_transpose, ← vecMul_transpose (aux_sym_4062 l'), ← dotProduct_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, k, k',
      ← mulVec_mulVec, ← mulVec_mulVec, f x o, sub_self]
  · simpa [aux_sym_8218, dotProduct, Pi.single_apply, apply_ite (Rat.cast : ℚ → ℝ)] using (h.ge trivial : Pi.single i 1 ∈ U) _ aux_sym_4150
theorem aux_lem_11961 (h : aux_sym_3395 γ * l = l * aux_sym_3395 γ) : aux_sym_3395 γ * l * aux_sym_3395 γ⁻¹ = l := by rw [h, mul_assoc, (aux_eq_lem_12538 γ).1, mul_one]
theorem aux_sym_1126 (s : auxDef_194 D) (a : D.AuxNs199 D l) (b : l * l = 1) (h : γ ∈ D.aux_sym_5807 3) (e : aux_sym_47 γ '' aux_sym_4831 D (aux_sym_1372 l) = aux_sym_4831 D (aux_sym_1372 l)) (m : y ∈ aux_sym_4831 D (aux_sym_1372 l)) :
    aux_sym_3395 γ * l = l * aux_sym_3395 γ := by
  have c : ∀ A, aux_sym_3395 γ⁻¹ * (aux_sym_3395 γ * A) = A := fun A => by rw [← mul_assoc, (aux_eq_lem_12538 γ).2, one_mul]
  have := aux_sym_1626 s a (aux_lem_28435 (aux_lem_28435 (aux_sym_2279 h) a) (aux_sym_2279 (inv_mem h))) b (by
    rw [mul_assoc, mul_assoc, mul_assoc, c, ← mul_assoc l, b, one_mul, (aux_eq_lem_12538 γ).1])
      (e.ge.trans (Set.image_subset_iff.2 fun x o => aux_mem_lem_43 h o)) (fun x o => e.le ⟨_, by
        simpa only [mul_assoc, c, inv_inv, (aux_eq_lem_12538 γ).2, mul_one] using aux_mem_lem_43 (inv_mem h) o, by
          rw [← aux_sym_10665.P.aux_sym_10662, mul_inv_cancel, aux_sym_10665.P.aux_sym_324]⟩) m
  rw [← mul_one (_ * l), ← (aux_eq_lem_12538 γ).2, ← mul_assoc, ← this]
theorem aux_sym_10111 {M N : ℕ} (d : M ∣ N) : D.aux_sym_5807 N ≤ D.aux_sym_5807 M :=
  Subgroup.closure_mono fun _ h => ⟨h.1, fun i j => (Int.natCast_dvd_natCast.2 d).trans (h.2 i j)⟩
theorem aux_sym_5190 {M : ℕ} (p : 0 < M) (d : 3 ∣ M) : AuxNs5727 D (D.aux_sym_5807 M) (M ^ D.n ^ 2) := by
  have : NeZero M := ⟨p.ne'⟩
  have e : D.aux_sym_5807 M = (GeneralLinearGroup.map (Int.castRingHom (ZMod M))).ker ⊓ D.aux_sym_5807 3 := Subgroup.ext fun γ => by
    have : aux_sym_2711 M γ.1 1 ↔ γ ∈ (GeneralLinearGroup.map (Int.castRingHom (ZMod M))).ker := by
      rw [MonoidHom.mem_ker, Units.ext_iff, ← Matrix.ext_iff]
      refine forall₂_congr fun i j => (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).symm.trans (eq_comm.trans (Eq.congr_right ?_))
      simp [one_apply]
    exact ⟨fun h => ⟨this.1 (((aux_lem_8125 D M).1 γ).1 h).2, aux_sym_10111 d h⟩, fun h => ((aux_lem_8125 D M).1 γ).2 ⟨aux_decl_416 h.2, this.2 h.1⟩⟩
  rw [AuxNs5727, e, Subgroup.inf_relIndex_right, Subgroup.relIndex_ker]
  refine ⟨inf_le_right, Nat.card_pos, (Nat.card_le_card_of_injective (β := Fin D.n → Fin D.n → ZMod M) (fun g => g.1.1)
    fun _ _ h => Subtype.ext (Units.ext h)).trans_eq ?_⟩
  simp [← pow_mul, sq]

end aux_sym_6671.aux_sym_6529.Ab
