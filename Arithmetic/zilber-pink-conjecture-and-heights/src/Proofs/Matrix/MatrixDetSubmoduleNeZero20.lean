import Proofs.Matrix.MatrixDetSubmoduleEq48
import Proofs.Matrix.MatrixDetFinrankIff2
import Proofs.Matrix.MatrixDetFinrankLt
import Proofs.Integration.IntegralMatrixDetMem
import Proofs.MvPolynomial.MvpolyMatrixSubmoduleLt

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace AuxNs1671.AuxNs30
open Matrix Complex aux_sym_6671 aux_sym_6671.L AuxNs1671.S Set Filter Topology
open aux_sym_2832 (aux_sym_2758 aux_sym_267)
variable {n : ℕ} {D : aux_sym_2482 n} {μ₀ μ μ' : aux_sym_3583 n ℂ} {a b : aux_sym_5046 n ℝ} {s : aux_sym_3583 n ℂ} {B B' B₀ : aux_sym_2504 D μ₀} {g : aux_sym_5046 (aux_sym_3558 D μ₀) ℂ}
  {k k' k₀ : ℕ} {χ χ' χ₀ : aux_sym_3583 n ℚ} {f f' E : aux_sym_2504 D μ₀ → ℂ} {Γ : Subgroup (aux_sym_5527 n)} {p p' : ℤ}

theorem aux_sym_1079 {ι : Type} {x x' z z' : ι → ℂ} {X X' Z Z' : ℕ → ℂ} (hx : ∀ j, HasSum (fun i => x i ^ (j + 1)) (X j))
    (hx' : ∀ j, HasSum (fun i => x' i ^ (j + 1)) (X' j)) (hz : ∀ j, HasSum (fun i => z i ^ (j + 1)) (Z j))
    (hz' : ∀ j, HasSum (fun i => z' i ^ (j + 1)) (Z' j)) {i i' : ι} (h : ∀ t t', ‖z' t' * x t‖ < ‖x' i' * z i‖) :
    ∃ j, X' j * Z j - Z' j * X j ≠ 0 := by_contra fun c => by
  refine norm_pos_iff.1 ((norm_nonneg _).trans_lt (h i i')) (aux_sym_3398 (z := fun t : ι × ι => x' t.1 * z t.2) (z' := fun t : ι × ι => z' t.1 * x t.2)
    (by simpa only [zero_add, pow_one] using (hx' 0).summable.norm.mul_norm (hz 0).summable.norm)
    (by simpa only [zero_add, pow_one] using (hz' 0).summable.norm.mul_norm (hx 0).summable.norm) (fun j => ?_) (i', i) fun t => h _ _)
  simp only [mul_pow]
  rw [← tsum_mul_tsum_of_summable_norm (hx' j).summable.norm (hz j).summable.norm, ← tsum_mul_tsum_of_summable_norm
    (hz' j).summable.norm (hx j).summable.norm, (hx j).tsum_eq, (hx' j).tsum_eq, (hz j).tsum_eq, (hz' j).tsum_eq]
  exact sub_eq_zero.1 (not_not.1 fun w => c ⟨j, w⟩)
theorem aux_decl_819 {x e : ℂ} {C t : ℝ} {P r : ℕ} (C0 : 0 ≤ C) (e0 : e ≠ 0) (u : ‖x‖ ≤ C * ‖e‖ ^ (-P : ℤ)) (v : ‖e‖ ≤ t) :
    ‖x * e ^ (P + r)‖ ≤ C * t ^ r := by
  rw [_root_.zpow_neg, zpow_natCast, ← div_eq_mul_inv, le_div_iff₀ (by positivity)] at u
  rw [norm_mul, norm_pow, pow_add, ← mul_assoc]
  gcongr
theorem aux_lem_22738 {ι : Type} {e e' x z' : ι → ℂ} {x' z : ℂ} {i i' : ι} {C C' : ℝ} {P : ℕ} (c : 0 ≤ C) (c' : 0 ≤ C') (n : ∀ t, e t ≠ 0)
    (n' : ∀ t, e' t ≠ 0) (m : ∀ t, ‖e t‖ ≤ ‖e i‖) (b : ∀ t, ‖x t‖ ≤ C * ‖e t‖ ^ (-P : ℤ)) (b' : ∀ t, ‖z' t‖ ≤ C' * ‖e' t‖ ^ (-P : ℤ))
    (h : ∀ t, ‖e' i'‖ / 2 ≤ ‖e' t‖ → z' t = 0) (x0 : x' ≠ 0) (z0 : z ≠ 0) : ∀ᶠ r in atTop, ∀ t t',
      ‖z' t' * e' t' ^ (P + r) * (x t * e t ^ (P + r))‖ < ‖x' * e' i' ^ (P + r) * (z * e i ^ (P + r))‖ := by
  have e₁ := n i
  have e₂ := n' i'
  refine (((tendsto_pow_atTop_nhds_zero_of_lt_one one_half_pos.le one_half_lt_one).const_mul (C' * C)).eventually_lt_const
    ((mul_zero _).trans_lt (show 0 < ‖x'‖ * ‖z‖ * (‖e' i'‖ * ‖e i‖) ^ P by positivity))).mono fun r u t t' => lt_of_le_of_lt
      (b := C' * (‖e' i'‖ / 2) ^ r * (C * ‖e i‖ ^ r)) ?_ ?_
  · rw [norm_mul]
    refine mul_le_mul ?_ (aux_decl_819 c (n t) (b t) (m t)) (norm_nonneg _) (by positivity)
    rcases le_total (‖e' i'‖ / 2) ‖e' t'‖ with w | w
    · rw [h _ w, zero_mul, norm_zero]; positivity
    · exact aux_decl_819 c' (n' t') (b' t') w
  · simp only [norm_mul, norm_pow]
    exact (le_of_eq (by ring)).trans_lt ((mul_lt_mul_of_pos_right u (show 0 < (‖e' i'‖ * ‖e i‖) ^ r by positivity)).trans_eq (by ring))
def AuxNs11 (B₀ B : aux_sym_2504 D μ₀) (a : aux_sym_5046 n ℝ) (s : aux_sym_3583 n ℂ) (g : aux_sym_5046 (aux_sym_3558 D μ₀) ℂ) : Prop :=
  auxDef_4889 D μ₀ a ∧ s ∈ G D ℂ 2 ∧ g.det ≠ 0 ∧ B = aux_sym_9945 (aux_sym_192 (aux_sym_344 D s) (aux_sym_192 (aux_sym_267 a) B₀)) g
def aux_sym_6412 (B₀ : aux_sym_2504 D μ₀) (k : ℕ) (χ : aux_sym_3583 n ℚ) (f : aux_sym_2504 D μ₀ → ℂ) : Prop :=
  aux_sym_4509 D μ₀ k χ f ∧ ∃ (C : ℝ) (N : ℕ), ∀ a, auxDef_4889 D μ₀ a → ‖f (aux_sym_192 (aux_sym_267 a) B₀)‖ ≤ C * aux_decl_53 a ^ N
def aux_sym_6166 (f : aux_sym_2504 D μ₀ → ℂ) : Prop := ∀ B ∈ auxDef_241 D μ₀, f B ≠ 0
structure AuxNs411 (B₀ : aux_sym_2504 D μ₀) (k₀ : ℕ) (χ₀ : aux_sym_3583 n ℚ) (E : aux_sym_2504 D μ₀ → ℂ) : Prop extends AuxStruct232 D μ₀ where
  fr : B₀ ∈ auxDef_241 D μ₀
  loc : ∃ (Ω : Set (aux_sym_3583 (aux_sym_3558 D μ₀) ℂ)) (fb : _ → aux_sym_2504 D μ₀) (w : aux_sym_2504 D μ₀ → _) (d : aux_sym_2504 D μ₀ → aux_sym_5046 _ ℂ), IsOpen Ω ∧ (∀ x, AnalyticAt ℂ fb x) ∧
    MapsTo fb Ω (auxDef_241 D μ₀) ∧ (∀ B ∈ auxDef_241 D μ₀, AnalyticAt ℂ w B ∧ AnalyticAt ℂ (fun B => (d B).det) B ∧ w B ∈ Ω ∧ (d B).det ≠ 0 ∧
      B = aux_sym_9945 (fb (w B)) (d B)) ∧ ∀ x ∈ Ω, ∃ R : ℝ, ∀ᶠ y in 𝓝 x, ∃ a s g, AuxNs11 B₀ (fb y) a s g ∧ ‖s‖ ≤ R ∧ ‖g.det⁻¹‖ ≤ R
  sec : aux_sym_4509 D μ₀ k₀ χ₀ E
  ne : aux_sym_6166 E
  dec : ∃ (C : ℝ) (N : ℕ), ∀ a, auxDef_4889 D μ₀ a → ∃ s ∈ G D ℝ 2, aux_decl_53 (a * aux_sym_344 D s) * ‖E (aux_sym_192 (aux_sym_267 a) B₀)‖ ^ (N + 1) ≤ C ∧
    aux_decl_53 (a * aux_sym_344 D s)⁻¹ * ‖E (aux_sym_192 (aux_sym_267 a) B₀)‖ ^ (N + 1) ≤ C
  sep : ∀ μ μ' B B', AuxNs564 D μ₀ μ B → AuxNs564 D μ₀ μ' B' → (∀ s ∈ G D ℂ 2, μ ≠ aux_sym_344 D s *ᵥ μ') → ∃ f, aux_sym_6412 B₀ 0 0 f ∧ f B ≠ f B'
  ind : ∀ χ, ∃ (m : ℕ) (f f' : _), aux_sym_6412 B₀ 0 (χ + m • χ₀) f ∧ aux_sym_6412 B₀ 0 (m • χ₀) f' ∧ aux_sym_6166 f ∧ aux_sym_6166 f'
def aux_sym_2064 (D : aux_sym_2482 n) (Γ : Subgroup (aux_sym_5527 n)) (𝒳 : Set (aux_sym_3583 n ℚ)) : Subgroup Γ where
  carrier := {γ | ∃ s ∈ G D ℝ 2, aux_sym_7426 ℝ γ.1 = aux_sym_344 D s ∧ ∀ χ ∈ 𝒳, aux_sym_2758 (aux_decl_221 ℂ χ ⬝ᵥ aux_sym_135 s) = 1}
  one_mem' := ⟨0, zero_mem _, aux_eq_lem_9070.trans aux_eq_lem_10280.symm, fun _ _ => by simp [aux_sym_2758, aux_sym_135, dotProduct]⟩
  mul_mem' := fun ⟨s, u, e, v⟩ ⟨s', u', e', v'⟩ => ⟨s + s', add_mem u u', (aux_eq_lem_4990 _ _).trans (by rw [e, e', aux_lem_7907 u u']), fun χ w => by
    rw [show aux_sym_135 (s + s') = aux_sym_135 s + aux_sym_135 s' from funext fun _ => ofReal_add _ _, dotProduct_add, aux_eq_lem_4171, v χ w, v' χ w, one_mul]⟩
  inv_mem' := fun {γ} ⟨s, u, e, v⟩ => ⟨-s, neg_mem u, left_inv_eq_right_inv (aux_eq_lem_10532 γ.1).2 (by rw [e, aux_eq_lem_8006 u]), fun χ w => by
    rw [show aux_sym_135 (-s) = -aux_sym_135 s from funext fun _ => ofReal_neg _, dotProduct_neg, aux_sym_2758, mul_neg, exp_neg, ← aux_sym_2758, v χ w, inv_one]⟩
theorem aux_eq_lem_2297 (m : ℤ) : aux_sym_2758 m = 1 := by rw [aux_sym_2758, mul_comm, exp_int_mul_two_pi_mul_I]
theorem continuous_lem_104 : Continuous (aux_decl_53 : aux_sym_5046 n ℝ → ℝ) := by unfold aux_decl_53; fun_prop
theorem continuous_lem_53 {R : Type} [RCLike R] : Continuous (aux_sym_344 D : aux_sym_3583 n R → _) := by unfold aux_sym_344 ad; fun_prop
theorem norm_le_of_continuous_lem_2 {X : Type} [NormedAddCommGroup X] [ProperSpace X] {φ : X → ℝ} (h : Continuous φ) (R : ℝ) :
    ∃ C, 0 < C ∧ ∀ x, ‖x‖ ≤ R → φ x ≤ C :=
  let ⟨C, u⟩ := (isCompact_closedBall (0 : X) R).exists_bound_of_continuousOn h.continuousOn
  ⟨|C| + 1, by positivity, fun x v => by linarith [le_abs_self C, (le_abs_self _).trans (u x (mem_closedBall_zero_iff.2 v))]⟩
theorem AuxStruct232.aux_sym_5846 (c : AuxStruct232 D μ₀) (A : AuxNs326 D μ₀ Γ) : ∃ M : ℕ, 0 < M ∧ ∀ z : aux_sym_3583 n ℤ, aux_sym_8218 (aux_sym_7755 z) ∈ G D ℝ 2 →
    ∃ γ ∈ Γ, aux_sym_7426 ℝ γ = aux_sym_344 D ((M : ℝ) • aux_sym_8218 (aux_sym_7755 z)) := by
  obtain ⟨T, t, h⟩ := A.2
  refine (aux_sym_6291 Γ t).imp fun M q => ⟨q.1, fun z u => ?_⟩
  have e : (Int.castRingHom ℝ).mapMatrix (ad D.L ℤ z) = ad D.L ℝ (aux_sym_8218 (aux_sym_7755 z)) := by
    ext; simp [ad, aux_sym_8218, aux_sym_7755, Matrix.sum_apply, -zsmul_eq_mul]
  have z0 : ad D.L ℤ z * ad D.L ℤ z = 0 := map_injective Int.cast_injective
    (show (Int.castRingHom ℝ).mapMatrix _ = (Int.castRingHom ℝ).mapMatrix _ by rw [map_mul, e, aux_eq_zero_lem_1307 u u, map_zero])
  let ν : aux_sym_5527 n := ⟨1 + ad D.L ℤ z, 1 - ad D.L ℤ z, by simp [mul_sub, add_mul, z0], by simp [sub_mul, mul_add, z0]⟩
  have r : ∀ j : ℕ, aux_sym_7426 ℝ (ν ^ j) = aux_sym_344 D ((j : ℝ) • aux_sym_8218 (aux_sym_7755 z)) := fun j => by
    induction j with
    | zero => rw [pow_zero, aux_eq_lem_9070, Nat.cast_zero, zero_smul, aux_eq_lem_10280]
    | succ j ih =>
      rw [pow_succ, aux_eq_lem_4990, ih, Nat.cast_succ, add_smul, one_smul, ← aux_lem_7907 (Submodule.smul_mem _ _ u) u]
      exact congrArg _ (show (Int.castRingHom ℝ).mapMatrix (1 + _) = _ by rw [map_add, map_one, e, aux_sym_344])
  exact ⟨_, q.2 ν fun j => h _ (show auxDef_4889 D μ₀ (aux_sym_7426 ℝ _) from r j ▸ c.aux_decl_416 (Submodule.smul_mem _ _ u)), r M⟩
theorem AuxStruct232.aux_sym_7843 (c : AuxStruct232 D μ₀) (A : AuxNs326 D μ₀ Γ) {𝒳 : Set (aux_sym_3583 n ℚ)} (h : 𝒳.Finite) : ∃ C : ℝ, ∀ s ∈ G D ℝ 2,
    ∃ γ ∈ aux_sym_2064 D Γ 𝒳, ∃ r ∈ G D ℝ 2, aux_sym_7426 ℝ γ.1 = aux_sym_344 D s * aux_sym_344 D r ∧ aux_decl_53 (aux_sym_344 D r) ≤ C := by
  have := h.fintype
  obtain ⟨M, M0, q⟩ := c.aux_sym_5846 A
  obtain ⟨F, aux_sym_849, ρ, e⟩ := aux_sym_9078.aux_sym_918.aux_lem_739 fun p : (Fin n ⊕ 𝒳) × Fin n => p.1.elim (fun i j => aux_sym_3199 D ℚ i j) (fun χ => χ.1 ᵥ* aux_sym_3199 D ℚ) p.2
  obtain ⟨C, -, w⟩ := norm_le_of_continuous_lem_2 (continuous_lem_104.comp ((continuous_lem_53 (D := D)).comp
    ((continuous_const (y := aux_sym_3199 D ℝ)).matrix_mulVec continuous_id))) (M * F)
  refine ⟨C, fun s u => ?_⟩
  have p : (0 : ℝ) < M * F := by positivity
  obtain ⟨t, t1⟩ : ∃ t : aux_sym_3583 n ℤ, ‖((M * F : ℝ) • aux_sym_8218 (aux_sym_7755 t)) - s‖ ≤ M * F := ⟨fun j => ⌊s j / (M * F)⌋, (pi_norm_le_iff_of_nonneg p.le).2 fun j => by
    have a1 := (le_div_iff₀ p).1 (Int.floor_le (s j / (M * F)))
    have a2 := (div_lt_iff₀ p).1 (Int.lt_floor_add_one (s j / (M * F)))
    simp only [Pi.sub_apply, Pi.smul_apply, aux_sym_8218, aux_sym_7755, Rat.cast_intCast, smul_eq_mul, Real.norm_eq_abs, abs_le]
    constructor <;> nlinarith⟩
  have e1 : aux_sym_7755 (fun i => ∑ j, ρ (.inl i, j) * t j) = (F : ℚ) • aux_sym_3199 D ℚ *ᵥ aux_sym_7755 t := funext fun i => by
    simp [aux_sym_7755, ← e, mulVec, dotProduct, Finset.mul_sum, mul_assoc]
  have e2 : aux_sym_8218 (aux_sym_7755 fun i => ∑ j, ρ (.inl i, j) * t j) = (F : ℝ) • aux_sym_3199 D ℝ *ᵥ aux_sym_8218 (aux_sym_7755 t) := by
    rw [e1, ← aux_eq_lem_5326 (R := ℝ)]; exact funext fun i => by simp [aux_sym_8218, show aux_sym_3042 ℝ (aux_sym_3199 D ℚ) *ᵥ aux_sym_8218 (aux_sym_7755 t) = _ from aux_sym_4256 _ _]
  have m := e2.symm ▸ (G D ℝ 2).smul_mem F (aux_sym_1112 (aux_sym_8218 (aux_sym_7755 t)))
  obtain ⟨γ, g1, g2⟩ := q _ m
  refine ⟨⟨γ, g1⟩, ⟨_, Submodule.smul_mem _ _ m, g2, fun χ v => Eq.trans (congrArg aux_sym_2758 ?_) (aux_eq_lem_2297 (M * ∑ j, ρ (.inr ⟨χ, v⟩, j) * t j))⟩,
    _, aux_sym_1112 _, by rw [g2, aux_lem_7907 u (aux_sym_1112 _), id, mulVec_sub, (aux_sym_8228 u).2.2, add_sub_cancel, e2, smul_smul, mulVec_smul], w _ t1⟩
  rw [(fun y => funext fun i => by simp [aux_sym_135, aux_sym_8218, aux_decl_221] : ∀ y, aux_sym_135 ((M : ℝ) • aux_sym_8218 y) = (M : ℂ) • aux_decl_221 ℂ y), dotProduct_smul, aux_sym_8557, e1,
    dotProduct_smul, dotProduct_mulVec, ← Rat.cast_intCast]
  simp [← e, dotProduct, aux_sym_7755, Finset.mul_sum, mul_assoc]

def aux_decl_176 {Λ : Subgroup Γ} (q : Γ ⧸ Λ) (B : aux_sym_2504 D μ₀) : aux_sym_2504 D μ₀ := aux_sym_192 (aux_sym_267 (aux_sym_7426 ℝ q.out.1)) B
def AuxNs262 (Λ : Subgroup Γ) (f : aux_sym_2504 D μ₀ → ℂ) : Prop := ∀ γ ∈ Λ, ∀ B ∈ auxDef_241 D μ₀, f (aux_sym_192 (aux_sym_267 (aux_sym_7426 ℝ γ.1)) B) = f B
def aux_sym_5701 (E : aux_sym_2504 D μ₀ → ℂ) (B : aux_sym_2504 D μ₀) (p : ℤ) (f : aux_sym_2504 D μ₀ → ℂ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ a, auxDef_4889 D μ₀ a → ‖f (aux_sym_192 (aux_sym_267 a) B)‖ ≤ C * ‖E (aux_sym_192 (aux_sym_267 a) B)‖ ^ p
def aux_sym_10453 (E : aux_sym_2504 D μ₀ → ℂ) (B : aux_sym_2504 D μ₀) (Λ : Subgroup Γ) (c : ℕ) : Prop := ∃ u : Γ ⧸ Λ → ℝ, Summable u ∧
  ∀ a, auxDef_4889 D μ₀ a → ∀ γ : Γ, (‖E (aux_sym_192 (aux_sym_267 a) B)‖ * ‖E (aux_sym_192 (aux_sym_267 (a * aux_sym_7426 ℝ γ.1)) B)‖) ^ c ≤ u γ
def aux_sym_10409 (E : aux_sym_2504 D μ₀ → ℂ) (B₀ : aux_sym_2504 D μ₀) (Λ : Subgroup Γ) (p : ℤ) (k : ℕ) (χ : aux_sym_3583 n ℚ) : Submodule ℂ (aux_sym_2504 D μ₀ → ℂ) :=
  Submodule.span ℂ {f | ∃ χ', aux_sym_4509 D μ₀ k χ' f ∧ aux_sym_9214 D χ' χ ∧ AuxNs262 Λ f ∧ aux_sym_5701 E B₀ p f}
variable {Λ : Subgroup Γ} {c : ℕ} {𝒳 : Set (aux_sym_3583 n ℚ)}
theorem aux_sym_4509.aux_decl_130 (h : aux_sym_4509 D μ₀ k χ f) (u : χ ∈ AddSubmonoid.closure 𝒳) : AuxNs262 (aux_sym_2064 D Γ 𝒳) f := fun γ ⟨s, v, e, w⟩ B m => by
  have : aux_sym_2758 (aux_decl_221 ℂ χ ⬝ᵥ aux_sym_135 s) = 1 := by
    clear h
    induction u using AddSubmonoid.closure_induction with
    | mem χ u => exact w χ u
    | zero => simp [aux_sym_2758, aux_decl_221, dotProduct]
    | add χ χ' _ _ u u' => rw [complex_eq_lem_79, add_dotProduct, aux_eq_lem_4171, u, u', one_mul]
  rw [e, aux_eq_lem_14031, h.index _ (complex_mem_lem_14 v) B m, this, one_mul]
theorem AuxNs262.aux_decl_176 (A : AuxNs326 D μ₀ Γ) (h : AuxNs262 Λ f) (m : B ∈ auxDef_241 D μ₀) (γ : Γ) : f (aux_decl_176 (γ : Γ ⧸ Λ) B) = f (aux_sym_192 (aux_sym_267 (aux_sym_7426 ℝ γ.1)) B) := by
  obtain ⟨l, e⟩ := QuotientGroup.mk_out_eq_mul Λ γ
  rw [AuxNs30.aux_decl_176, e, Subgroup.coe_mul, aux_eq_lem_4990, aux_eq_lem_698, ← aux_lem_29333, h _ l.2 _ (aux_mem_lem_1343 (A.1 _ γ.2) m)]
variable (K : AuxNs411 B₀ k₀ χ₀ E)
include K
theorem AuxNs411.aux_sym_62 : auxDef_4889 D μ₀ 1 := aux_eq_lem_10280 (D := D) (R := ℝ) ▸ K.aux_decl_416 (zero_mem _)
theorem AuxNs411.aux_sym_233 (h : B ∈ auxDef_241 D μ₀) : ∃ a s g, AuxNs11 B₀ B a s g := by
  obtain ⟨Ω, fb, w, d, -, -, -, l, l'⟩ := K.loc
  obtain ⟨-, -, u, v, e⟩ := l B h
  obtain ⟨R, r⟩ := l' _ u
  obtain ⟨a, s, g, ⟨p1, p2, aux_sym_838, aux_sym_2364⟩, -⟩ := r.self_of_nhds
  exact ⟨a, s, g * d B, p1, p2, by rw [det_mul]; exact mul_ne_zero aux_sym_838 v, e.trans (by rw [aux_sym_2364]; exact Matrix.mul_assoc _ g _)⟩
theorem AuxNs411.val (h : AuxNs11 B₀ B a s g) (q : aux_sym_4509 D μ₀ k χ f) (u : auxDef_4889 D μ₀ b) :
    ‖f (aux_sym_192 (aux_sym_267 b) B)‖ = ‖aux_sym_2758 (aux_decl_221 ℂ χ ⬝ᵥ s)‖ * ‖g.det⁻¹‖ ^ k * ‖f (aux_sym_192 (aux_sym_267 (a * b)) B₀)‖ := by
  obtain ⟨p1, p2, aux_sym_838, rfl⟩ := h
  obtain ⟨μ, m⟩ := aux_mem_lem_1343 (K.grp a b p1 u).1 K.fr
  have := q.wt _ ⟨_, K.of_complex_lem_632 p2 m⟩ g aux_sym_838
  rw [q.index s p2 _ ⟨μ, m⟩] at this
  rw [eq_of_complex_lem_928, aux_lem_29333, ← eq_of_complex_lem_772 u p2, ← aux_lem_29333, aux_lem_29333 (aux_sym_267 a), ← aux_eq_lem_698, ← norm_pow, ← norm_mul, ← norm_mul, mul_right_comm, ← this,
    mul_assoc, ← mul_pow, mul_inv_cancel₀ aux_sym_838, one_pow, mul_one]
theorem AuxNs411.aux_sym_2 (m : B ∈ auxDef_241 D μ₀) (u : auxDef_4889 D μ₀ a) : 0 < ‖E (aux_sym_192 (aux_sym_267 a) B)‖ := norm_pos_iff.2 (K.ne _ (aux_mem_lem_1343 u m))
theorem AuxNs411.aux_sym_79 (m : B ∈ auxDef_241 D μ₀) : ∃ a, auxDef_4889 D μ₀ a ∧ ∀ k χ, ∃ κ : ℝ, 0 < κ ∧ ∀ f, aux_sym_4509 D μ₀ k χ f → ∀ b, auxDef_4889 D μ₀ b →
    ‖f (aux_sym_192 (aux_sym_267 b) B)‖ = κ * ‖f (aux_sym_192 (aux_sym_267 (a * b)) B₀)‖ :=
  let ⟨a, _, _, h⟩ := K.aux_sym_233 m
  ⟨a, h.1, fun _ _ => ⟨_, mul_pos (norm_pos_iff.2 (aux_ne_zero_lem_412 _)) (pow_pos (norm_pos_iff.2 (inv_ne_zero h.2.2.1)) _), fun _ q _ => K.val h q⟩⟩
theorem AuxNs411.mono (h : aux_sym_5701 E B₀ p f) (u : p' ≤ p) : aux_sym_5701 E B₀ p' f := by
  obtain ⟨C, N, d⟩ := K.dec
  obtain ⟨C', C0, h⟩ := h
  obtain ⟨m, rfl⟩ := Int.le.dest u
  refine ⟨C' * max 1 C ^ m, by positivity, fun a v => (h a v).trans ?_⟩
  obtain ⟨s, -, q, -⟩ := d a v
  have e := K.aux_sym_2 K.fr v
  have : ‖E (aux_sym_192 (aux_sym_267 a) B₀)‖ ≤ max 1 C := (le_total _ 1).elim le_max_of_le_left fun w => le_max_of_le_right
    (((le_self_pow₀ w N.succ_ne_zero).trans (le_mul_of_one_le_left (by positivity) (aux_le_lem_4498 _))).trans q)
  rw [zpow_add₀ e.ne', zpow_natCast, mul_comm (_ ^ p'), mul_assoc]
  gcongr
theorem AuxNs411.aux_sym_2926 (h : aux_sym_6412 B₀ k χ f) : ∀ᶠ m : ℕ in atTop, aux_sym_5701 E B₀ (-m) f := by
  obtain ⟨C, N, d⟩ := K.dec
  obtain ⟨q, C', N', h⟩ := h
  refine (eventually_ge_atTop ((N + 1) * N')).mono fun m u => K.mono (p := -((N + 1) * N' : ℕ)) ⟨|C'| * |C| ^ N', by positivity,
    fun a v => ?_⟩ (by omega)
  obtain ⟨s, w, r, -⟩ := d a v
  have e := K.aux_sym_2 K.fr v
  have := h _ (K.grp _ _ v (K.aux_decl_416 w)).1
  rw [aux_eq_lem_698, ← aux_lem_29333, aux_eq_lem_14031, q.index _ (complex_mem_lem_14 w) _ (aux_mem_lem_1343 v K.fr), norm_mul, norm_exp_eq_of_complex_lem_2,
    show (aux_decl_221 ℂ χ ⬝ᵥ aux_sym_135 s).im = 0 by simp [dotProduct, aux_decl_221, aux_sym_135]] at this
  have z := aux_le_lem_4498 (a * aux_sym_344 D s)
  rw [_root_.zpow_neg, zpow_natCast, ← div_eq_mul_inv, le_div_iff₀ (by positivity), pow_mul]
  refine (mul_le_mul_of_nonneg_right ((le_of_eq (by simp)).trans (this.trans (mul_le_mul_of_nonneg_right (le_abs_self C')
    (by positivity)))) (by positivity)).trans ?_
  rw [mul_assoc, ← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (r.trans (le_abs_self C)) _) (abs_nonneg _)
theorem AuxNs411.aux_sym_10448 (A : AuxNs326 D μ₀ Γ) (h : 𝒳.Finite) : ∃ c, ∀ B ∈ auxDef_241 D μ₀, aux_sym_10453 E B (aux_sym_2064 D Γ 𝒳) c := by
  obtain ⟨C, N, d⟩ := K.dec
  obtain ⟨R, r⟩ := K.aux_sym_7843 A h
  obtain ⟨m, hm⟩ := AuxNs383.aux_sym_4958.aux_exists_lem_451 (fun (γ : Γ) (p : Fin n × Fin n) => γ.1.1 p.1 p.2)
    (fun _ _ e => Subtype.ext (Units.ext (Matrix.ext fun i j => congrFun e (i, j)))) (fun γ => aux_decl_53 (aux_sym_7426 ℝ γ.1)) 1 1
    (fun γ => aux_le_lem_4498 _) fun γ p => by simpa using aux_sym_7684 (aux_sym_7426 ℝ γ.1) p.1 p.2
  refine ⟨(N + 1) * m, fun B u => ?_⟩
  obtain ⟨a₁, a1, t⟩ := K.aux_sym_79 u
  obtain ⟨κ, h_step_15108, t⟩ := t k₀ χ₀
  refine ⟨_, (hm.hasSum.tsum_fiberwise (QuotientGroup.mk (s := aux_sym_2064 D Γ 𝒳))).summable.mul_left (((κ * κ) ^ (N + 1) * (C * C * R)) ^ m),
    fun a v γ => ?_⟩
  have v1 := (K.grp _ _ a1 v).1
  have v' := (K.grp _ _ v (A.1 _ γ.2)).1
  have v2 := (K.grp _ _ a1 v').1
  obtain ⟨s, w, -, q⟩ := d _ v1
  obtain ⟨s', w', q', -⟩ := d _ v2
  obtain ⟨l, l1, ρ, aux_sym_1247, aux_sym_2187, aux_sym_3490⟩ := r _ (add_mem (neg_mem w) w')
  have cm : aux_sym_344 D s * aux_sym_7426 ℝ γ.1 = aux_sym_7426 ℝ γ.1 * aux_sym_344 D s := by
    rw [aux_sym_344, mul_add, add_mul, (A.1 _ γ.2).2.1, (A.1 _ γ.2).2.2.1 s w, mul_one, one_mul]
  have e : aux_sym_7426 ℝ (γ * l).1 = (a₁ * a * aux_sym_344 D s)⁻¹ * (a₁ * (a * aux_sym_7426 ℝ γ.1) * aux_sym_344 D s') * aux_sym_344 D ρ := by
    rw [mul_assoc, ← nonsing_inv_mul_cancel_left (a₁ * a * aux_sym_344 D s) (aux_sym_7426 ℝ (γ * l).1) (K.grp _ _ v1 (K.aux_decl_416 w)).1.1.isUnit,
      Subgroup.coe_mul, aux_eq_lem_4990, aux_sym_2187, ← aux_lem_7907 (neg_mem w) w', mul_assoc (a₁ * a), ← mul_assoc (aux_sym_344 D s), cm]
    simp only [mul_assoc, ← mul_assoc (aux_sym_344 D s), aux_eq_lem_8006 w, one_mul]
  have z := fun a : aux_sym_5046 n ℝ => zero_le_one.trans (aux_le_lem_4498 a)
  have e1 := e ▸ (aux_sym_10792 _ _).trans (mul_le_mul (aux_sym_10792 _ _) aux_sym_3490 (z _) (mul_nonneg (z _) (z _)))
  have aux_sym_7579 := (z _).trans aux_sym_3490
  have C0 := le_trans (mul_nonneg (z _) (by positivity)) q
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ((hm.subtype _).le_tsum ⟨γ * l, QuotientGroup.mk_mul_of_mem γ l1⟩ fun _ _ =>
    pow_nonneg (inv_nonneg.2 (z _)) _) (by positivity))
  rw [pow_mul, Function.comp_apply, ← mul_pow, t E K.sec _ v, t E K.sec _ v', mul_mul_mul_comm, mul_pow, mul_assoc]
  refine pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left ?_ (by positivity)) m
  rw [← div_eq_mul_inv, le_div_iff₀ (one_pos.trans_le (aux_le_lem_4498 _)), mul_pow]
  exact (mul_le_mul_of_nonneg_left e1 (by positivity)).trans ((le_of_eq (by ring)).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul q q' (mul_nonneg (z _) (by positivity)) C0) aux_sym_7579))
theorem AuxNs411.sum_mem_lem_6 (A : AuxNs326 D μ₀ Γ) (S : aux_sym_10453 E B₀ Λ c) (q : aux_sym_4509 D μ₀ k χ f) (i : AuxNs262 Λ f) (h : aux_sym_5701 E B₀ (2 * c) f) :
    AuxNs2025 D μ₀ Γ k χ (fun B => ∑' q : Γ ⧸ Λ, f (aux_decl_176 q B)) ∧ ∀ B ∈ auxDef_241 D μ₀, Summable fun q : Γ ⧸ Λ => f (aux_decl_176 q B) := by
  obtain ⟨u, hu, S⟩ := S
  have o : ∀ q : Γ ⧸ Λ, auxDef_4889 D μ₀ (aux_sym_7426 ℝ q.out.1) := fun q => A.1 _ q.out.2
  replace S : ∀ a, auxDef_4889 D μ₀ a → ∀ q : Γ ⧸ Λ, (‖E (aux_sym_192 (aux_sym_267 a) B₀)‖ * ‖E (aux_sym_192 (aux_sym_267 (a * aux_sym_7426 ℝ q.out.1)) B₀)‖) ^ c ≤ u q :=
    fun a v q => by simpa only [QuotientGroup.out_eq'] using S a v q.out
  obtain ⟨C, C0, h1⟩ := K.mono h (p' := c) (by omega)
  have aux_sym_4182 : ∀ {B a s g} {κ r : ℝ}, AuxNs11 B₀ B a s g → ‖aux_sym_2758 (aux_decl_221 ℂ χ ⬝ᵥ s)‖ * ‖g.det⁻¹‖ ^ k ≤ κ → 0 < r → r ≤ ‖E (aux_sym_192 (aux_sym_267 a) B₀)‖ →
      ∀ q : Γ ⧸ Λ, ‖f (aux_decl_176 q B)‖ ≤ κ * (C * (u q / r ^ c)) := fun {B a s g κ r} P v aux_sym_6612 w t => by
    rw [aux_decl_176, K.val P q (o t)]
    refine mul_le_mul v ((h1 _ (K.grp _ _ P.1 (o t)).1).trans (mul_le_mul_of_nonneg_left ?_ C0)) (norm_nonneg _) (le_trans (by positivity) v)
    rw [zpow_natCast, le_div_iff₀' (by positivity), ← mul_pow]
    exact le_trans (by gcongr) (S a P.1 t)
  have aux_sym_6786 : ∀ κ r : ℝ, Summable fun q => κ * (C * (u q / r ^ c)) := fun κ r => ((hu.div_const _).mul_left _).mul_left _
  have wt : ∀ B ∈ auxDef_241 D μ₀, ∀ g : aux_sym_5046 _ ℂ, g.det ≠ 0 → (∑' t : Γ ⧸ Λ, f (aux_decl_176 t (aux_sym_9945 B g))) * g.det ^ k = ∑' t : Γ ⧸ Λ, f (aux_decl_176 t B) :=
    fun B m g d => tsum_mul_right.symm.trans (tsum_congr fun t => by rw [aux_decl_176, eq_of_complex_lem_928, q.wt _ (aux_mem_lem_1343 (o t) m) g d, aux_decl_176])
  have F : aux_sym_4509 D μ₀ k χ fun B => ∑' q : Γ ⧸ Λ, f (aux_decl_176 q B) := ⟨?_, wt, fun s v B m => (tsum_congr fun t => by
    rw [aux_decl_176, aux_lem_29333, ← eq_of_complex_lem_772 (o t) v, ← aux_lem_29333, q.index s v _ (aux_mem_lem_1343 (o t) m), aux_decl_176]).trans tsum_mul_left⟩
  · have aux_sym_1850 : ∀ δ : Γ, ∀ B ∈ auxDef_241 D μ₀, ∑' t : Γ ⧸ Λ, f (aux_decl_176 t (aux_sym_192 (aux_sym_267 (aux_sym_7426 ℝ δ.1)) B)) = ∑' t : Γ ⧸ Λ, f (aux_decl_176 t B) := fun δ B m =>
      (tsum_congr fun t => by
        rw [MulAction.toPerm_apply, ← MulAction.Quotient.mk_smul_out, i.aux_decl_176 A m, smul_eq_mul, Subgroup.coe_mul, aux_eq_lem_4990, aux_eq_lem_698, ← aux_lem_29333, aux_decl_176]
        ).trans ((MulAction.toPerm δ).tsum_eq fun t : Γ ⧸ Λ => f (aux_decl_176 t B))
    refine ⟨⟨F.holo, fun μ B m => wt B ⟨μ, m⟩, fun γ v μ B m => by rw [← aux_sym_1850 ⟨γ, v⟩ B ⟨μ, m⟩, complex_eq_lem_336]; rfl,
      fun s v μ B m => F.index s v B ⟨μ, m⟩, fun μ B m => ?_⟩, fun B m => ?_⟩
    · obtain ⟨a₁, a1, t⟩ := K.aux_sym_79 ⟨μ, m⟩
      obtain ⟨κ, h_step_15108, t⟩ := t k χ
      obtain ⟨C', C1, h2⟩ := h
      obtain ⟨Z, -, z⟩ := K.mono (f := E) (p := 1) (p' := 0) ⟨1, zero_le_one, fun _ _ => by simp⟩ zero_le_one
      refine ⟨κ * ∑' t, C' * (2 ^ c * u t), fun b v => (t _ F b v).trans_le (mul_le_mul_of_nonneg_left ?_ h_step_15108.le)⟩
      have v := (K.grp _ _ a1 v).1
      generalize a₁ * b = a at v
      have v' := fun γ : Γ => (K.grp _ _ v (A.1 _ γ.2)).1
      have aux_sym_1749 : BddAbove (range fun γ : Γ => ‖E (aux_sym_192 (aux_sym_267 (a * aux_sym_7426 ℝ γ.1)) B₀)‖) := ⟨Z, forall_mem_range.2 fun γ => by simpa using z _ (v' γ)⟩
      obtain ⟨δ, hδ⟩ := exists_lt_of_lt_ciSup (half_lt_self ((K.aux_sym_2 K.fr (v' 1)).trans_le (le_ciSup aux_sym_1749 1)))
      rw [← aux_sym_1850 δ _ (aux_mem_lem_1343 v K.fr)]
      refine tsum_of_norm_bounded ((hu.mul_left _).mul_left _).hasSum fun t => ?_
      have := le_ciSup aux_sym_1749 (δ * t.out)
      rw [Subgroup.coe_mul, aux_eq_lem_4990, ← mul_assoc] at this
      rw [aux_decl_176, aux_lem_29333 (aux_sym_267 a), ← aux_eq_lem_698, aux_lem_29333, ← aux_eq_lem_698]
      refine (h2 _ (K.grp _ _ (v' δ) (o t)).1).trans (mul_le_mul_of_nonneg_left (le_trans ?_
        (mul_le_mul_of_nonneg_left (S _ (v' δ) t) (by positivity))) C1)
      rw [_root_.zpow_mul, zpow_natCast, ← mul_pow, zpow_two, ← mul_assoc]
      exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)) c
    · obtain ⟨a, s, g, P⟩ := K.aux_sym_233 m
      exact (aux_sym_6786 _ _).of_norm_bounded (aux_sym_4182 P le_rfl (K.aux_sym_2 K.fr P.1) le_rfl)
  obtain ⟨Ω, fb, w, d, op, aux_sym_10778, mp, l, l'⟩ := K.loc
  have aux_sym_5420 : ∀ x ∈ Ω, AnalyticAt ℂ (fun y => ∑' t : Γ ⧸ Λ, f (aux_decl_176 t (fb y))) x := fun x m => by
    obtain ⟨R, r⟩ := l' x m
    have b : ∀ χ k, ∃ κ : ℝ, 0 < κ ∧ ∀ (s : aux_sym_3583 n ℂ) (δ : ℂ), ‖s‖ ≤ R → ‖δ‖ ≤ R → ‖aux_sym_2758 (aux_decl_221 ℂ χ ⬝ᵥ s)‖ * ‖δ‖ ^ k ≤ κ := fun χ k =>
      (norm_le_of_continuous_lem_2 (φ := fun p : aux_sym_3583 n ℂ × ℂ => ‖aux_sym_2758 (aux_decl_221 ℂ χ ⬝ᵥ p.1)‖ * ‖p.2‖ ^ k) (by unfold aux_sym_2758 dotProduct; fun_prop) R).imp fun κ v =>
        ⟨v.1, fun s δ a b => v.2 (s, δ) (max_le a b)⟩
    obtain ⟨κ, -, aux_sym_8407⟩ := b χ k
    obtain ⟨aux_sym_6518, h_step_15108, aux_sym_6691⟩ := b χ₀ k₀
    have e0 := norm_pos_iff.2 (K.ne _ (mp m))
    have ev := ((K.sec.holo.continuousOn.comp (fun y _ => (aux_sym_10778 y).continuousAt.continuousWithinAt) mp).continuousAt
      (op.mem_nhds m)).norm.eventually_const_lt (half_lt_self e0)
    refine aux_sym_2281.IntegralMatrixNs.complex_sum_lem_24 (fun t => ((q.holo.comp (fun y _ => ((analytic_of_complex_lem_5 _ _).comp (aux_sym_10778 y)).analyticWithinAt) fun y v =>
      aux_mem_lem_1343 (o t) (mp v)).differentiableOn.mono fun y v => v.1)) (inter_mem (op.mem_nhds m) (r.and ev)) (aux_sym_6786 κ (‖E (fb x)‖ / 2 / aux_sym_6518))
      fun t y ⟨_, ⟨a, s, g, P, p1, p2⟩, v⟩ => aux_sym_4182 P (aux_sym_8407 _ _ p1 p2) (by positivity) ?_ t
    have := K.val P K.sec K.aux_sym_62
    rw [aux_eq_lem_3313, aux_sym_1759, mul_one] at this
    exact (div_le_iff₀' h_step_15108).2 (v.le.trans (this.trans_le (mul_le_mul_of_nonneg_right (aux_sym_6691 _ _ p1 p2) (norm_nonneg _))))
  refine AnalyticOn.congr (f := fun B => (∑' t : Γ ⧸ Λ, f (aux_decl_176 t (fb (w B)))) / (d B).det ^ k) (fun B m => ?_) fun B m => ?_
  · obtain ⟨l1, aux_sym_1247, aux_sym_2187, aux_sym_3490, -⟩ := l B m
    exact (((aux_sym_5420 _ aux_sym_2187).comp l1).div (aux_sym_1247.pow k) (pow_ne_zero _ aux_sym_3490)).analyticWithinAt
  · obtain ⟨-, -, aux_sym_2187, aux_sym_3490, aux_sym_10256⟩ := l B m
    exact eq_div_of_mul_eq (pow_ne_zero _ aux_sym_3490) (by rw [← wt _ (mp aux_sym_2187) _ aux_sym_3490, ← aux_sym_10256])
theorem AuxNs411.aux_sym_5695 (A : AuxNs326 D μ₀ Γ) (S : aux_sym_10453 E B₀ Λ c) (h : f ∈ aux_sym_10409 E B₀ Λ (2 * c) k χ) :
    ∃ F ∈ AuxNs54 D μ₀ Γ k χ, ∀ B ∈ auxDef_241 D μ₀, HasSum (fun q : Γ ⧸ Λ => f (aux_decl_176 q B)) (F B) := by
  induction h using Submodule.span_induction with
  | mem f h =>
    obtain ⟨χ', q, a, i, b⟩ := h
    exact ⟨_, Submodule.subset_span ⟨χ', (K.sum_mem_lem_6 A S q i b).1, a⟩, fun B m => ((K.sum_mem_lem_6 A S q i b).2 B m).hasSum⟩
  | zero => exact ⟨0, zero_mem _, fun _ _ => hasSum_zero⟩
  | add f f' _ _ h h' =>
    obtain ⟨F, u, v⟩ := h
    obtain ⟨F', u', v'⟩ := h'
    exact ⟨_, add_mem u u', fun B m => (v B m).add (v' B m)⟩
  | smul z f _ h =>
    obtain ⟨F, u, v⟩ := h
    exact ⟨_, Submodule.smul_mem _ z u, fun B m => (v B m).mul_left z⟩
theorem AuxNs411.aux_sym_6825 (h : f ∈ aux_sym_10409 E B₀ Λ p k χ) (h' : f' ∈ aux_sym_10409 E B₀ Λ p' k' χ') : f * f' ∈ aux_sym_10409 E B₀ Λ (p + p') (k + k') (χ + χ') := by
  refine Submodule.span_mono ?_ ((Submodule.span_mul_span ℂ _ _).le (Submodule.mul_mem_mul h h'))
  rintro _ ⟨f, ⟨ψ, q, a, i, C, C0, b⟩, f', ⟨ψ', q', a', i', C', C1, b'⟩, rfl⟩
  refine ⟨_, q.mul q', fun x v => by rw [add_dotProduct, add_dotProduct, a x v, a' x v],
    fun γ v B m => congrArg₂ (· * ·) (i γ v B m) (i' γ v B m), C * C', by positivity, fun t v => ?_⟩
  rw [zpow_add₀ (K.aux_sym_2 K.fr v).ne', mul_mul_mul_comm]
  exact (norm_mul _ _).trans_le (mul_le_mul (b t v) (b' t v) (norm_nonneg _) (by positivity))
theorem AuxNs411.aux_lem_9216 (h : f ∈ aux_sym_10409 E B₀ Λ p k χ) (u : p' ≤ p) : f ∈ aux_sym_10409 E B₀ Λ p' k χ :=
  Submodule.span_mono (by rintro _ ⟨ψ, q, a, i, b⟩; exact ⟨ψ, q, a, i, K.mono b u⟩) h
theorem AuxNs411.aux_lem_255 : 1 ∈ aux_sym_10409 E B₀ Λ 0 0 0 :=
  Submodule.subset_span ⟨0, .c 1, fun _ _ => rfl, fun _ _ _ _ => rfl, 1, zero_le_one, fun _ _ => by simp⟩
theorem AuxNs411.aux_mem_lem_1621 (h : f ∈ aux_sym_10409 E B₀ Λ p k χ) (j : ℕ) : f ^ j ∈ aux_sym_10409 E B₀ Λ (j * p) (j * k) (j • χ) := by
  induction j with
  | zero => simpa using K.aux_lem_255
  | succ j ih => simpa only [pow_succ, Nat.cast_succ, add_mul, one_mul, succ_nsmul] using K.aux_sym_6825 ih h
theorem AuxNs411.eventually_filter_mem_lem_9 (h : aux_sym_6412 B₀ k χ f) (u : χ ∈ AddSubmonoid.closure 𝒳) (v : aux_sym_9214 D χ χ') :
    ∀ᶠ m : ℕ in atTop, f ∈ aux_sym_10409 E B₀ (aux_sym_2064 D Γ 𝒳) (-m) k χ' := (K.aux_sym_2926 h).mono fun _ w => Submodule.subset_span ⟨χ, h.1, v, h.1.aux_decl_130 u, w⟩
theorem AuxNs411.aux_sym_3303 (u : χ₀ ∈ 𝒳) (h : f ∈ aux_sym_10409 E B₀ (aux_sym_2064 D Γ 𝒳) p k χ) {m : ℕ} (v : 2 * c ≤ p + m) (j : ℕ) :
    (f * E ^ m) ^ (j + 1) ∈ aux_sym_10409 E B₀ (aux_sym_2064 D Γ 𝒳) (2 * c) ((j + 1) * (k + m * k₀)) ((j + 1) • (χ + m • χ₀)) :=
  K.aux_lem_9216 (K.aux_mem_lem_1621 (K.aux_sym_6825 h (K.aux_mem_lem_1621 (p := 1) (Submodule.subset_span ⟨χ₀, K.sec, fun _ _ => rfl, K.sec.aux_decl_130 (AddSubmonoid.subset_closure u),
    1, zero_le_one, fun _ _ => by simp⟩) m)) _) (by push_cast; nlinarith)
theorem AuxNs411.aux_decl_576 (h : f ∈ aux_sym_10409 E B₀ Λ p k χ) (m : B ∈ auxDef_241 D μ₀) : AuxNs262 Λ f ∧ aux_sym_5701 E B p f := by
  induction h using Submodule.span_induction with
  | mem f h =>
    obtain ⟨ψ, q, -, i, C, C0, b⟩ := h
    obtain ⟨a, a1, t⟩ := K.aux_sym_79 m
    obtain ⟨κ, h_step_15108, t1⟩ := t k ψ
    obtain ⟨κ', h_step_29649, t2⟩ := t k₀ χ₀
    refine ⟨i, κ * C / κ' ^ p, by positivity, fun z v => ?_⟩
    rw [t1 f q z v, t2 E K.sec z v, mul_zpow, ← mul_assoc, div_mul_cancel₀ _ (by positivity), mul_assoc]
    exact mul_le_mul_of_nonneg_left (b _ (K.grp _ _ a1 v).1) h_step_15108.le
  | zero => exact ⟨fun _ _ _ _ => rfl, 0, le_rfl, fun _ _ => by simp⟩
  | add f f' _ _ h h' =>
    obtain ⟨i, C, C0, b⟩ := h
    obtain ⟨i', C', C1, b'⟩ := h'
    exact ⟨fun γ v B m => congrArg₂ (· + ·) (i γ v B m) (i' γ v B m), C + C', by positivity, fun z v =>
      (norm_add_le _ _).trans ((add_le_add (b z v) (b' z v)).trans_eq (add_mul _ _ _).symm)⟩
  | smul z f _ h =>
    obtain ⟨i, C, C0, b⟩ := h
    exact ⟨fun γ v B m => congrArg (z * ·) (i γ v B m), ‖z‖ * C, by positivity, fun t v =>
      (norm_mul _ _).trans_le ((mul_le_mul_of_nonneg_left (b t v) (norm_nonneg _)).trans_eq (mul_assoc _ _ _).symm)⟩
variable (A : AuxNs326 D μ₀ Γ)
include A
omit K in
theorem complex_eq_lem_753 (y : AuxNs564 D μ₀ μ B) (q : Γ ⧸ Λ) : ∃ μ', AuxNs564 D μ₀ μ' (aux_decl_176 q B) ∧ μ = aux_sym_7426 ℂ q.out.1 *ᵥ μ' ∧ μ' = aux_sym_7426 ℂ q.out.1⁻¹ *ᵥ μ := by
  obtain ⟨μ', e, v⟩ := aux_lem_13783 (a := aux_sym_7426 ℝ q.out.1) (A.1 _ q.out.2) y
  rw [complex_eq_lem_336] at e
  exact ⟨μ', v, e, by rw [e, mulVec_mulVec, (aux_eq_lem_10532 _).2, one_mulVec]⟩
theorem AuxNs411.aux_decl_184 {W} (h : aux_sym_9078.F.aux_sym_223 (aux_sym_94 D μ₀) (aux_sym_4913 D μ₀) W) (e : aux_sym_2832.aux_decl_443 (Eqv D Γ) W = W) :
    aux_sym_9078.F.aux_sym_223 (aux_sym_94 D μ₀) (aux_sym_4531 D μ₀ Γ) W := by
  refine AuxNs383.aux_sym_5238.aux_sym_9434.2 ⟨(AuxNs383.aux_sym_5238.aux_sym_9434.1 h).1, fun μ u z => ?_⟩
  obtain ⟨F, ⟨k, σ, f, p, q⟩, aux_sym_6691, aux_sym_5404⟩ := (AuxNs383.aux_sym_5238.aux_sym_9434.1 h).2 μ u z
  obtain ⟨B, y⟩ := K.ex μ u
  replace aux_sym_6691 := mt (q μ B y).2 aux_sym_6691
  obtain ⟨χ₁, o⟩ := Finset.nonempty_of_sum_ne_zero aux_sym_6691
  obtain ⟨c, S⟩ := K.aux_sym_10448 A (σ.finite_toSet.insert χ₀)
  obtain ⟨μ₁, y₁⟩ := K.fr
  obtain ⟨m, g⟩ := ((σ.eventually_all).2 fun χ v => K.eventually_filter_mem_lem_9 (Γ := Γ) (𝒳 := insert χ₀ σ) ⟨aux_lem_11445 (p χ v).1, (p χ v).1.aux_sym_6938 μ₁ B₀ y₁⟩
    (AddSubmonoid.subset_closure (.inr v)) ((p χ v).2 χ₁ o)).exists
  have G := K.aux_sym_3303 (c := c) (m := 2 * c + m) (mem_insert _ _) (sum_mem g) (by omega)
  choose Φ a1 a2 using fun j => K.aux_sym_5695 A (S _ K.fr) (G j)
  obtain ⟨j, ne⟩ : ∃ j, Φ j B ≠ 0 := by_contra fun c => by
    have := aux_sym_3398 (z' := fun i : Empty => i.elim) (by simpa only [zero_add, pow_one] using (a2 0 B ⟨μ, y⟩).summable.norm) .of_finite
      (fun j => (a2 j B ⟨μ, y⟩).tsum_eq.trans ((not_not.1 fun v => c ⟨j, v⟩).trans tsum_empty.symm)) (1 : Γ) fun i => i.elim
    have i := (K.aux_decl_576 (G 0) K.fr).1.aux_decl_176 A ⟨μ, y⟩ 1
    rw [zero_add, pow_one, this, Subgroup.coe_one, aux_eq_lem_9070, aux_eq_lem_3313, aux_sym_1759, Pi.mul_apply, Finset.sum_apply] at i
    exact mul_ne_zero aux_sym_6691 (pow_ne_zero _ (K.ne B ⟨μ, y⟩)) i.symm
  obtain ⟨Ψ, c1, c2⟩ := K.aux_sym_4531 (a1 j)
  refine ⟨Ψ, c1, mt (c2 μ B y).1 ne, fun μ' u' => ?_⟩
  obtain ⟨B', y'⟩ := K.ex μ' ((AuxNs383.aux_sym_5238.aux_sym_9434.1 h).1 u')
  refine (c2 μ' B' y').2 ((a2 j B' ⟨μ', y'⟩).tsum_eq.symm.trans ((tsum_congr fun t => ?_).trans tsum_zero))
  obtain ⟨μ'', v, -, w⟩ := complex_eq_lem_753 A y' t
  rw [Pi.pow_apply, Pi.mul_apply, Finset.sum_apply, (q _ _ v).1 (aux_sym_5404 _ (e.le ⟨μ', u', _, inv_mem t.out.2, 0, zero_mem _, by
    rw [aux_eq_zero_lem_1359, add_zero, mul_one]; exact w⟩)), zero_mul, zero_pow j.succ_ne_zero]
theorem AuxNs411.aux_decl_178 : ∃ 𝒳 : Set (aux_sym_3583 n ℚ), 𝒳.Finite ∧ χ₀ ∈ 𝒳 ∧ ∀ μ μ' B B', AuxNs564 D μ₀ μ B → AuxNs564 D μ₀ μ' B' → ¬ Eqv D Γ μ' μ →
    ∃ p χ h R, h ∈ aux_sym_10409 E B₀ (aux_sym_2064 D Γ 𝒳) p 0 χ ∧ R ∈ aux_sym_10409 E B₀ (aux_sym_2064 D Γ 𝒳) p 0 χ ∧ h B ≠ 0 ∧ h B' = 0 ∧ aux_sym_6166 R := by
  obtain ⟨M, M0, aux_sym_5846⟩ := K.aux_sym_5846 A
  obtain ⟨l, hl⟩ := D.u.subtype.exists_leftInverse_of_injective D.u.ker_subtype
  obtain ⟨π, h_step_31248, h_step_20213⟩ : ∃ π : aux_sym_5046 n ℚ, (∀ x, π *ᵥ x ∈ D.u) ∧ ∀ x ∈ D.u, π *ᵥ x = x := ⟨LinearMap.toMatrix' (D.u.subtype ∘ₗ l), fun x => by
    rw [← toLin'_apply, toLin'_toMatrix']; exact (l x).2, fun x v => by
    rw [← toLin'_apply, toLin'_toMatrix']; exact congrArg Subtype.val (LinearMap.congr_fun hl ⟨x, v⟩)⟩
  refine ⟨insert χ₀ (range fun i j => ((M : ℚ)⁻¹ • (1 - π)) i j), (finite_range _).insert _, mem_insert _ _, fun μ μ' B B' y y' ne => ?_⟩
  by_cases e : ∀ s ∈ G D ℂ 2, μ ≠ aux_sym_344 D s *ᵥ μ'
  · obtain ⟨f, f1, f2⟩ := K.sep μ μ' B B' y y' e
    obtain ⟨m, g⟩ := (K.eventually_filter_mem_lem_9 (Γ := Γ) f1 (zero_mem _) fun _ _ => rfl).exists
    have o := K.aux_lem_9216 (K.aux_lem_255 (Λ := aux_sym_2064 D Γ (insert χ₀ (range fun i j => ((M : ℚ)⁻¹ • (1 - π)) i j)))) (p' := -m) (by omega)
    exact ⟨_, _, f - f B' • 1, 1, sub_mem g (Submodule.smul_mem _ _ o), o, by simpa [sub_eq_zero] using f2, by simp, fun _ _ => one_ne_zero⟩
  push Not at e
  obtain ⟨s, u, rfl⟩ := e
  obtain ⟨i, hi⟩ : ∃ i, aux_sym_2758 (aux_decl_221 ℂ (fun j => ((M : ℚ)⁻¹ • (1 - π)) i j) ⬝ᵥ s) ≠ 1 := by_contra fun c => by
    push Not at c
    choose z hz using fun i => exp_eq_one_iff.1 (c i)
    have u' : aux_sym_3042 ℂ π *ᵥ s ∈ aux_sym_2832.submoduleDef_84 ℂ (D.u : Set (aux_sym_3583 n ℚ)) := aux_sym_4674.2 fun φ => aux_eq_lem_13155 φ π s ▸ h_step_31248 _
    have e : aux_sym_135 ((M : ℝ) • aux_sym_8218 (aux_sym_7755 z)) + aux_sym_3042 ℂ π *ᵥ s = s := funext fun i => by
      have := mul_left_cancel₀ two_pi_I_ne_zero ((hz i).trans (mul_comm _ _))
      have aux_sym_1090 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 M0.ne'
      simp [aux_sym_135, aux_sym_8218, aux_sym_7755, ← this, aux_decl_221, dotProduct, mulVec, aux_sym_3042, one_apply, apply_ite (Rat.cast : ℚ → ℂ), mul_assoc, ← Finset.mul_sum,
        sub_mul, aux_sym_1090]
    have m : aux_sym_135 ((M : ℝ) • aux_sym_8218 (aux_sym_7755 z)) ∈ G D ℂ 2 := eq_sub_of_add_eq e ▸ sub_mem u (complex_mem_lem_27 u')
    obtain ⟨γ, g1, g2⟩ := aux_sym_5846 z (((G D ℝ 2).smul_mem_iff (Nat.cast_ne_zero.2 M0.ne')).1 (funext fun i => ofReal_injective (by
      have := congrFun (aux_iff_lem_718.1 m) i
      rw [← aux_eq_lem_2979 ofRealHom, show ofRealHom.mapMatrix _ *ᵥ _ = _ from (eq_of_matrix_lem_759 _ _).symm] at this
      exact this.trans (by simp [aux_sym_135]))))
    exact ne ⟨γ, g1, _, u', by rw [show γ.1.map _ = _ from (complex_eq_lem_336 γ).symm, g2, aux_eq_lem_14031, ← aux_sym_344, aux_lem_7907 m (complex_mem_lem_27 u'), e]⟩
  obtain ⟨m, f, f', f1, f2, n1, aux_sym_6544⟩ := K.ind fun j => ((M : ℚ)⁻¹ • (1 - π)) i j
  have c0 := AddSubmonoid.nsmul_mem _ (AddSubmonoid.subset_closure (mem_insert χ₀ (range fun i j => ((M : ℚ)⁻¹ • (1 - π)) i j))) m
  obtain ⟨p, g1, g2⟩ := ((K.eventually_filter_mem_lem_9 (Γ := Γ) (χ' := m • χ₀) f1 (add_mem (AddSubmonoid.subset_closure (.inr ⟨i, rfl⟩)) c0) fun x v => by
    rw [add_dotProduct, add_eq_right]
    show (((M : ℚ)⁻¹ • (1 - π)) *ᵥ x) i = 0
    rw [smul_mulVec, sub_mulVec, one_mulVec, h_step_20213 x v, sub_self, smul_zero]; rfl).and (K.eventually_filter_mem_lem_9 f2 c0 fun _ _ => rfl)).exists
  have z := of_det_complex_lem (aux_lem_6554 u) (det_ne_zero_lem_20 u) y'.1 y
  obtain ⟨g, d, rfl⟩ := K.two _ _ _ z y'
  have aux_sym_3055 := (f1.1.wt _ ⟨_, z⟩ g d).trans (f1.1.index s u B ⟨_, y⟩)
  have aux_sym_2416 := (f2.1.wt _ ⟨_, z⟩ g d).trans (f2.1.index s u B ⟨_, y⟩)
  rw [pow_zero, mul_one] at aux_sym_3055 aux_sym_2416
  refine ⟨_, _, f' _ • f - f _ • f', f', sub_mem (Submodule.smul_mem _ _ g1) (Submodule.smul_mem _ _ g2), g2, fun c => hi ?_,
    sub_eq_zero.2 (mul_comm _ _), aux_sym_6544⟩
  rw [aux_sym_3055, aux_sym_2416, complex_eq_lem_79, add_dotProduct, aux_eq_lem_4171] at c
  refine mul_right_cancel₀ (mul_ne_zero (aux_ne_zero_lem_412 (aux_decl_221 ℂ (m • χ₀) ⬝ᵥ s)) (mul_ne_zero (n1 B ⟨_, y⟩) (aux_sym_6544 B ⟨_, y⟩))) ?_
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at c
  linear_combination -c
theorem AuxNs411.top (m : B ∈ auxDef_241 D μ₀) (S : aux_sym_10453 E B Λ c) : (∀ r : ℝ, 0 < r → {q : Γ ⧸ Λ | r ≤ ‖E (aux_decl_176 q B)‖}.Finite) ∧
    ∃ q₀ : Γ ⧸ Λ, ∀ q : Γ ⧸ Λ, ‖E (aux_decl_176 q B)‖ ≤ ‖E (aux_decl_176 q₀ B)‖ := by
  obtain ⟨u, hu, S⟩ := S
  have e := K.aux_sym_2 m K.aux_sym_62
  have f : ∀ r : ℝ, 0 < r → {q : Γ ⧸ Λ | r ≤ ‖E (aux_decl_176 q B)‖}.Finite := fun r aux_sym_6612 =>
    (aux_le_lem_2559 hu (r := (‖E (aux_sym_192 (aux_sym_267 1) B)‖ * r) ^ c) (by positivity)).subset fun q v => by
      have := S 1 K.aux_sym_62 q.out
      rw [one_mul, QuotientGroup.out_eq'] at this
      exact le_trans (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left v e.le) c) this
  obtain ⟨q, aux_sym_1323, aux_sym_1492⟩ := exists_max_image _ (fun q : Γ ⧸ Λ => ‖E (aux_decl_176 q B)‖) (f ‖E (aux_decl_176 ((1 : Γ) : Γ ⧸ Λ) B)‖ (K.aux_sym_2 m (A.1 _ (Subtype.prop _))))
    ⟨(1 : Γ), le_refl ‖E (aux_decl_176 _ B)‖⟩
  exact ⟨f, q, fun t => (le_total _ _).elim (aux_sym_1492 t) fun v => v.trans aux_sym_1323⟩
omit K in
theorem aux_exists_lem_411 (y : AuxNs564 D μ₀ μ B) (y' : AuxNs564 D μ₀ μ' B') (ne : ¬ Eqv D Γ μ' μ) (q q' : Γ ⧸ Λ) :
    ∃ ν ν', AuxNs564 D μ₀ ν (aux_decl_176 q B) ∧ AuxNs564 D μ₀ ν' (aux_decl_176 q' B') ∧ ¬ Eqv D Γ ν' ν := by
  obtain ⟨ν, v, e, -⟩ := complex_eq_lem_753 A y q
  obtain ⟨ν', v', -, e'⟩ := complex_eq_lem_753 A y' q'
  refine ⟨ν, ν', v, v', fun ⟨γ, g, s, u, w⟩ => ne ⟨_, mul_mem (mul_mem q.out.2 g) (inv_mem q'.out.2), s, u, ?_⟩⟩
  have := eq_of_complex_lem_772 (a := aux_sym_7426 ℝ q'.out.1⁻¹) (A.1 _ (inv_mem q'.out.2)) (complex_mem_lem_27 u)
  rw [complex_eq_lem_336, aux_sym_344] at this
  show μ = (aux_sym_7426 ℂ (q.out.1 * γ * q'.out.1⁻¹) * _) *ᵥ μ'
  rw [aux_eq_lem_4990, aux_eq_lem_4990, mul_assoc, this, e, w, e']
  simp only [mulVec_mulVec, mul_assoc]
omit A in
theorem AuxNs411.aux_decl_100 {ι : Type} {T : Set ι} (t : T.Finite) {β : ι → aux_sym_2504 D μ₀} (h : ∀ i, ∃ p χ h R, h ∈ aux_sym_10409 E B₀ Λ p 0 χ ∧ R ∈ aux_sym_10409 E B₀ Λ p 0 χ ∧
    h B ≠ 0 ∧ h (β i) = 0 ∧ aux_sym_6166 R) : ∃ p χ h R, h ∈ aux_sym_10409 E B₀ Λ p 0 χ ∧ R ∈ aux_sym_10409 E B₀ Λ p 0 χ ∧ h B ≠ 0 ∧ (∀ i ∈ T, h (β i) = 0) ∧ aux_sym_6166 R := by
  induction T, t using Set.Finite.induction_on with
  | empty => exact ⟨0, 0, 1, 1, K.aux_lem_255, K.aux_lem_255, one_ne_zero, fun _ v => v.elim, fun _ _ => one_ne_zero⟩
  | @insert i T _ _ ih =>
    obtain ⟨p, χ, f, R, h1, r1, h2, h3, r2⟩ := ih
    obtain ⟨p', χ', f', R', h_step_48525, h_step_2610, h2', h_step_54981, h_step_5276⟩ := h i
    have a := And.intro (K.aux_sym_6825 h1 h_step_48525) (K.aux_sym_6825 r1 h_step_2610)
    rw [Nat.add_zero] at a
    exact ⟨_, _, _, _, a.1, a.2, mul_ne_zero h2 h2', forall_mem_insert.2 ⟨mul_eq_zero_of_right _ h_step_54981, fun q v =>
      mul_eq_zero_of_left (h3 q v) _⟩, fun B m => mul_ne_zero (r2 B m) (h_step_5276 B m)⟩
theorem AuxNs411.aux_ne_zero_lem_233 (y : AuxNs564 D μ₀ μ B) (y' : AuxNs564 D μ₀ μ' B') (ne : ¬ Eqv D Γ μ' μ) :
    ∃ k χ, ∃ F ∈ AuxNs54 D μ₀ Γ k χ, F B ≠ 0 ∧ F B' = 0 := by
  obtain ⟨𝒳, x1, aux_sym_9368, kl⟩ := K.aux_decl_178 A
  obtain ⟨c, S⟩ := K.aux_sym_10448 A x1
  obtain ⟨-, q₁, t₁⟩ := K.top A ⟨μ, y⟩ (S B ⟨μ, y⟩)
  have o : ∀ q : Γ ⧸ aux_sym_2064 D Γ 𝒳, auxDef_4889 D μ₀ (aux_sym_7426 ℝ q.out.1) := fun q => A.1 _ q.out.2
  have n : ∀ B ∈ auxDef_241 D μ₀, ∀ q : Γ ⧸ aux_sym_2064 D Γ 𝒳, E (aux_decl_176 q B) ≠ 0 := fun B m q => K.ne _ (aux_mem_lem_1343 (o q) m)
  obtain ⟨p, χ, h, R, h1, r1, h2, h3, r2⟩ := K.aux_decl_100 (β := fun q => aux_decl_176 q B') ((K.top A ⟨μ', y'⟩ (S B' ⟨μ', y'⟩)).1 _
    (half_pos (norm_pos_iff.2 (n _ ⟨_, y'⟩ q₁)))) fun q => let ⟨ν, ν', v, v', w⟩ := aux_exists_lem_411 A y y' ne q₁ q; kl ν ν' _ _ v v' w
  obtain ⟨P, hP⟩ : ∃ P : ℕ, -(P : ℤ) ≤ p := ⟨p.natAbs, by omega⟩
  obtain ⟨C₁, c₁, b₁⟩ := (K.aux_decl_576 (K.aux_lem_9216 r1 hP) ⟨μ, y⟩).2
  obtain ⟨C₂, c₂, b₂⟩ := (K.aux_decl_576 (K.aux_lem_9216 h1 hP) ⟨μ', y'⟩).2
  obtain ⟨r, aux_sym_1252, aux_sym_8663⟩ := ((aux_lem_22738 (x := fun t => R (aux_decl_176 t B)) (x' := R (aux_decl_176 q₁ B')) c₁ c₂ (n _ ⟨_, y⟩) (n _ ⟨_, y'⟩) t₁ (fun t => b₁ _ (o t))
    (fun t => b₂ _ (o t)) h3 (r2 _ (aux_mem_lem_1343 (o _) ⟨_, y'⟩)) h2).and (eventually_ge_atTop (2 * c))).exists
  choose Φ a1 a2 using fun j => K.aux_sym_5695 A (S _ K.fr) (K.aux_sym_3303 (m := P + r) aux_sym_9368 r1 (by omega) j)
  choose Ψ aux_sym_8407 aux_sym_6691 using fun j => K.aux_sym_5695 A (S _ K.fr) (K.aux_sym_3303 (m := P + r) aux_sym_9368 h1 (by omega) j)
  simp only [Pi.pow_apply, Pi.mul_apply] at a2 aux_sym_6691
  obtain ⟨j, w⟩ := aux_sym_1079 (fun j => a2 j B ⟨_, y⟩) (fun j => a2 j B' ⟨_, y'⟩) (fun j => aux_sym_6691 j B ⟨_, y⟩) (fun j => aux_sym_6691 j B' ⟨_, y'⟩) aux_sym_1252
  exact ⟨_, _, Φ j B' • Ψ j - Ψ j B' • Φ j, sub_mem (Submodule.smul_mem _ _ (aux_sym_8407 j)) (Submodule.smul_mem _ _ (a1 j)), w,
    sub_eq_zero.2 (mul_comm _ _)⟩
omit K A in
theorem aux_mem_lem_962 (h : f ∈ AuxNs54 D μ₀ Γ k χ) (h' : f' ∈ AuxNs54 D μ₀ Γ k' χ') : f * f' ∈ AuxNs54 D μ₀ Γ (k + k') (χ + χ') := by
  refine Submodule.span_mono ?_ ((Submodule.span_mul_span ℂ _ _).le (Submodule.mul_mem_mul h h'))
  rintro _ ⟨f, ⟨ψ, q, a⟩, f', ⟨ψ', q', a'⟩, rfl⟩
  have := (aux_lem_11445 (aux_lem_31840 q)).mul (aux_lem_11445 (aux_lem_31840 q'))
  refine ⟨_, ⟨this.holo, fun μ B m => this.wt B ⟨μ, m⟩, fun γ v μ B m => congrArg₂ (· * ·) (q.inv γ v μ B m) (q'.inv γ v μ B m),
    fun s v μ B m => this.index s v B ⟨μ, m⟩, fun μ B m => ?_⟩, fun x v => by rw [add_dotProduct, add_dotProduct, a x v, a' x v]⟩
  obtain ⟨C, b⟩ := q.bdd μ B m
  obtain ⟨C', b'⟩ := q'.bdd μ B m
  exact ⟨C * C', fun t v => (norm_mul _ _).trans_le (mul_le_mul (b t v) (b' t v) (norm_nonneg _) ((norm_nonneg _).trans (b t v)))⟩
theorem AuxNs411.aux_sym_4706 : (∀ W, aux_sym_9078.F.aux_sym_223 (aux_sym_94 D μ₀) (aux_sym_4531 D μ₀ Γ) W ↔ aux_sym_9078.F.aux_sym_223 (aux_sym_94 D μ₀) (aux_sym_4913 D μ₀) W ∧ aux_sym_2832.aux_decl_443 (Eqv D Γ) W = W) ∧
    ∀ μ ∈ aux_sym_94 D μ₀, ∀ T ⊆ aux_sym_94 D μ₀, T.Finite → μ ∉ aux_sym_2832.aux_decl_443 (Eqv D Γ) T → ∃ F ∈ aux_sym_4531 D μ₀ Γ, F μ ≠ 0 ∧ ∀ t ∈ T, F t = 0 := by
  refine ⟨fun W => ⟨fun h => ⟨h.imp fun T t => ⟨fun F y => ?_, t.2⟩, K.aux_decl_443 A h⟩, fun h => K.aux_decl_184 A h.1 h.2⟩, fun μ u T t1 t2 ne => ?_⟩
  · obtain ⟨k, σ, f, p, q⟩ := t.1 y
    exact ⟨k, σ, f, fun χ o => ⟨aux_lem_31840 (p χ o).1, (p χ o).2⟩, q⟩
  choose! β y using K.ex
  obtain ⟨k, χ, F, a1, a2, a3⟩ : ∃ k χ, ∃ F ∈ AuxNs54 D μ₀ Γ k χ, F (β μ) ≠ 0 ∧ ∀ t ∈ T, F (β t) = 0 := by
    refine t2.induction_on_subset _ ⟨0, 0, 1, Submodule.subset_span ⟨0, ⟨analyticOn_const, fun μ B m => (aux_sym_4509.c 1).wt B ⟨μ, m⟩,
      fun _ _ _ _ _ => rfl, fun s v μ B m => (aux_sym_4509.c 1).index s v B ⟨μ, m⟩, fun _ _ _ => ⟨1, fun _ _ => norm_one.le⟩⟩, fun _ _ => rfl⟩,
      one_ne_zero, fun _ v => v.elim⟩ ?_
    rintro t S v - - ⟨k, χ, F, a1, a2, a3⟩
    obtain ⟨k', χ', F', aux_sym_8407, aux_sym_6691, aux_sym_5404⟩ := K.aux_ne_zero_lem_233 A (y μ u) (y t (t1 v)) fun w => ne ⟨t, v, w⟩
    exact ⟨_, _, _, aux_mem_lem_962 a1 aux_sym_8407, mul_ne_zero a2 aux_sym_6691, forall_mem_insert.2 ⟨mul_eq_zero_of_right _ aux_sym_5404, fun q w => mul_eq_zero_of_left (a3 q w) _⟩⟩
  obtain ⟨Ψ, c1, c2⟩ := K.aux_sym_4531 a1
  exact ⟨Ψ, c1, mt (c2 μ _ (y μ u)).1 a2, fun t v => (c2 t _ (y t (t1 v))).2 (a3 t v)⟩
end AuxNs1671.AuxNs30
