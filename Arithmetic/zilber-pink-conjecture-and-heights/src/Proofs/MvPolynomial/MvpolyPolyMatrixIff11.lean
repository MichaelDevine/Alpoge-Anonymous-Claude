import Proofs.Matrix.MatrixDetSubmoduleIff7
import Proofs.Matrix.MatrixDetSubgroupEq5
import Proofs.MvPolynomial.MvpolyPolyFinrankLe2
import Proofs.MvPolynomial.MvpolyPolyRingHomEq51
import Proofs.Matrix.MatrixSubgroupFinset
import Proofs.IntermediateField.IntermediateFieldFinrankRingHom6
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_6529.AuxNs5161
open Matrix aux_sym_6671.L aux_sym_6671.aux_sym_10278 aux_sym_6671.aux_sym_10665.P aux_sym_6671.aux_sym_6529.aux_sym_7990 aux_sym_9078.aux_sym_3096 MvPolynomial
open W (auxDef_2239 aux_sym_1372 aux_sym_816 auxDef_194 aux_sym_8415 matrixDef_334 aux_sym_2678 AuxNs5263 aux_sym_5458 aux_sym_4831 aux_sym_2804 aux_sym_11009 aux_decl_190 Int AuxNs292 AuxNs173 aux_sym_1830)
open aux_sym_10665 (aux_sym_364 aux_decl_156 auxDef_10560)
variable {D : AuxStruct54} {Γ : Subgroup (aux_sym_5527 D.n)} {γ : aux_sym_5527 D.n} {l t : aux_sym_5046 D.n ℚ} {y : aux_sym_3583 D.n ℝ} {B k Y : ℕ} {f g : aux_sym_3583 D.n ℝ → ℂ}

theorem aux_iff_lem_1079 : aux_sym_4509 D Γ 1 k f ↔ f ∈ D.aux_sym_4913 ∧ ∀ γ ∈ Γ, ∀ y ∈ D.X, f (aux_sym_47 γ y) = D.aux_sym_9256 (aux_sym_364 D γ) y ^ k * f y := by
  simp only [aux_sym_4509, aux_sym_10278.AuxNs462, aux_iff_lem_845, mul_one, one_mul, forall_const]; rfl
theorem aux_decl_416 (h : γ ∈ D.aux_sym_5807 3) : auxDef_4889 D.L D.y₀ γ := (((aux_lem_8125 D 3).1 γ).1 h).1
theorem aux_sym_2279 (h : γ ∈ D.aux_sym_5807 3) : D.AuxNs199 D (aux_sym_3395 γ) := (aux_lem_8125 D 3).2 γ (aux_decl_416 h)
theorem aux_sym_6759 (γ : aux_sym_5527 D.n) (y : aux_sym_3583 D.n ℝ) : aux_sym_816 (aux_sym_3395 γ) y = aux_sym_47 γ y := congrArg (· *ᵥ y) (Matrix.ext fun _ _ => Rat.cast_intCast _)
theorem aux_eq_lem_7136 (γ δ : aux_sym_5527 D.n) : aux_sym_3395 (γ * δ) = aux_sym_3395 γ * aux_sym_3395 δ := aux_eq_lem_4990 γ δ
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
theorem aux_lem_30871 {B' : ℕ} (m : aux_sym_10258 D B t l) (h : B ≤ B') : aux_sym_10258 D B' t l := m.imp fun _ a => ⟨⟨a.1.1, a.1.2.1, aux_lem_9774 a.1.2.2 h⟩, a.2⟩
def auxDef_13518 : Prop := auxDef_3007 fun c D X _ t => ∀ Γ Y B, AuxNs5727 D Γ Y → ∃ s : Finset (aux_sym_5046 D.n ℚ), s.card ≤ (X + Y + B + 2) ^ c ∧
  ∀ i l, aux_sym_10258 D B (t i) l → (aux_sym_4831 D (aux_sym_1372 l)).Nonempty ∧ (∃ γ ∈ Γ, aux_sym_3395 γ * l * aux_sym_3395 γ⁻¹ ∈ s) ∧ ∀ γ ∈ Γ, aux_sym_10258 D B (t i) (aux_sym_3395 γ * l * aux_sym_3395 γ⁻¹)
theorem aux_sym_1032 (gp : auxDef_144) (aux_sym_9570 : auxDef_4023) (aux_sym_4293 : AuxNs539) (aux_sym_4473 : auxDef_5048) (aux_sym_3217 : submoduleDef_12) : auxDef_13518 := fun D₀ y₀ t₀ C n => by
  classical
  obtain ⟨c₁, _, -, h1⟩ := aux_sym_3217 D₀ y₀ t₀ C n
  obtain ⟨⟨c₂, h2⟩, c₃, h3⟩ := aux_sym_4473 n, aux_sym_4293 n
  obtain ⟨c, hc⟩ : aux_sym_5800 fun W => (W + (W ^ c₁ + (W + W ^ c₁) ^ c₂)) ^ c₃ := by pb
  refine ⟨c, (), trivial, fun D ι X t s hn b E Γ Y B L => ?_⟩
  obtain ⟨S, s1, s2⟩ := h3 D X hn s b.2.2.2.2.1 Γ Y ((X + B + 2) ^ c₁ + (X + (X + B + 2) ^ c₁ + 2) ^ c₂) L
  have p : (X + B + 2) ^ c₁ ≤ (X + Y + B + 2) ^ c₁ := Nat.pow_le_pow_left (by omega) _
  have p' := Nat.pow_le_pow_left (show X + (X + B + 2) ^ c₁ + 2 ≤ X + Y + B + 2 + (X + Y + B + 2) ^ c₁ by omega) c₂
  refine ⟨S.image (·.1), Finset.card_image_le.trans (s1.trans ((Nat.pow_le_pow_left (by omega) _).trans (hc _ (by omega)))),
    fun i l m => ?_⟩
  obtain ⟨-, aux_sym_5344, -, k⟩ := h1 D ι X t s hn b E
  obtain ⟨-, -, aux_sym_5336, -, k⟩ := k i
  obtain ⟨aux_sym_7635, -, aux_sym_4725⟩ := k B l m
  have x : ∃ x, x ∈ aux_sym_4831 D (aux_sym_1372 l) := m.elim fun α a => ⟨aux_sym_816 α (aux_sym_816 ι y₀), a.1.1.2.2.2 _ aux_sym_5344.1, by
    change aux_sym_816 _ _ = _
    rw [← aux_eq_lem_8987 l, a.2, aux_eq_lem_8987, aux_sym_5336]⟩
  obtain ⟨y₁, aux_sym_2778, y2, -⟩ := h2 D X hn s b.2.2.2.2.1 _ l _ aux_sym_7635 aux_sym_4725 x.choose_spec
  obtain ⟨γ, g, q, aux_sym_1323, aux_sym_1492, -⟩ := s2 l y₁ aux_sym_7635 (aux_lem_9774 aux_sym_4725 (by omega)) aux_sym_2778.2 (aux_lem_18024 y2 (by omega))
  exact ⟨x, ⟨γ, g, Finset.mem_image.2 ⟨q, aux_sym_1323, by rw [← aux_sym_1492, mul_assoc, (aux_eq_lem_12538 γ).1, mul_one]⟩⟩,
    fun γ g => aux_lem_31219 gp aux_sym_9570 s (L.1 g) m⟩
theorem aux_eq_lem_3502 (cn : auxDef_10560) (h : γ ∈ D.aux_sym_5807 3) (m : y ∈ D.X) (e : g (aux_sym_47 γ y) = D.aux_sym_9256 (aux_sym_364 D γ) y ^ k * f y) :
    aux_sym_2804 D k g (aux_sym_47 γ y) = aux_sym_2804 D k f y := by
  rw [aux_sym_2804, aux_sym_2804, e, ← (aux_sym_8275 cn (aux_decl_416 h) m).2.2, mul_pow, pow_right_comm, Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq (by positivity),
    norm_mul, norm_pow]
  ring
theorem aux_sym_4779 (aux_sym_10256 : F.aux_sym_3740) (D : AuxStruct54) : D.auxDef_5201 D.X := (Set.sep_eq_self_iff_mem_true.2 fun _ _ => aux_lem_29828 : D.aux_sym_179 ⊤ D.y₀ = D.X) ▸
  (aux_sym_10256 D ⊤ _ ⟨aux_sym_4150, fun _ _ _ _ => trivial, fun _ _ => aux_lem_29828⟩).2.2.2.2.2.2.2.1
theorem aux_eq_lem_9672 (s : auxDef_194 D) : ∃ e, aux_decl_190 D = e + 1 := Nat.exists_eq_succ_of_ne_zero fun z => s.1 (aux_eq_zero_lem_300 D.mem (by
  have := finrank_eq_lem_40 (D := D) (U := ⊤) ⟨aux_sym_4150, fun _ _ _ _ => trivial, fun _ _ => aux_lem_29828⟩
  rw [AuxStruct54.aux_sym_5355, (eq_top_iff.2 fun _ _ => aux_lem_29828 : aux_sym_4713 ⊤ = ⊤), top_inf_eq, show Module.finrank ℝ (D.pp D.y₀) / 2 = 0 from z] at this
  exact toLin'.map_eq_zero_iff.1 (LinearMap.range_eq_bot.1 (Submodule.finrank_eq_zero.1 this))))
theorem aux_le_lem_2449 : aux_decl_190 D ≤ D.n := (Nat.div_le_self _ _).trans (rank_le_width _)
theorem aeval_eq_of_mvpoly_lem_229 {κ A : Type} (s : A → κ → ℂ) (P : MvPolynomial κ ℂ) (y : A) : aeval (fun i y => s y i) P y = eval (s y) P :=
  comp_aeval_apply _ (Pi.evalAlgHom ℂ (fun _ => ℂ) y) P
theorem aux_sym_911 {κ A : Type} (S : Subalgebra ℂ (A → ℂ)) {s : A → κ → ℂ} (h : ∀ i, (s · i) ∈ S) (P : MvPolynomial κ ℂ) :
    (fun y => eval (s y) P) ∈ S := funext (aeval_eq_of_mvpoly_lem_229 s P) ▸ eval₂_mem (fun _ _ => S.algebraMap_mem _) h

variable (D Γ)
def aux_sym_81 : (aux_sym_3583 D.n ℝ → ℂ) →ₐ[ℂ] (D.X → ℂ) := Pi.algHom ℂ _ fun y => Pi.evalAlgHom ℂ (fun _ => ℂ) y.1
def aux_sym_3833 : Subalgebra ℂ (D.X → ℂ) := (aux_sym_10006 D).map (aux_sym_81 D)
def aux_sym_8258 (k : ℕ) : Submodule ℂ (aux_sym_3833 D) where
  carrier := {g | ∀ γ ∈ Γ, ∀ y y' : D.X, y'.1 = aux_sym_47 γ y → g.1 y' = D.aux_sym_9256 (aux_sym_364 D γ) y ^ k * g.1 y}
  add_mem' a b γ m y y' e := (congrArg₂ (· + ·) (a γ m y y' e) (b γ m y y' e)).trans (mul_add _ _ _).symm
  zero_mem' _ _ _ _ _ := (mul_zero _).symm
  smul_mem' c _ a γ m y y' e := (congrArg (c * ·) (a γ m y y' e)).trans (mul_left_comm _ _ _)
instance : AddCommGroup (aux_sym_8258 D Γ k) := (aux_sym_8258 D Γ k).addCommGroup
instance : Module.Free ℂ (aux_sym_8258 D Γ k) := Module.Free.of_divisionRing ℂ _
variable {D Γ}
def mk (h : aux_sym_4509 D Γ 1 k f) : aux_sym_3833 D := ⟨aux_sym_81 D f, f, (aux_iff_lem_1079.1 h).1, rfl⟩
theorem aux_mem_lem_710 (h : aux_sym_4509 D Γ 1 k f) : mk h ∈ aux_sym_8258 D Γ k := fun γ m y y' e => (congrArg f e).trans ((aux_iff_lem_1079.1 h).2 γ m y y.2)
theorem aux_eq_lem_439 (L : Γ ≤ D.aux_sym_5807 3) {g : aux_sym_3833 D} (h : g ∈ aux_sym_8258 D Γ k) : ∃ (f : _) (s : aux_sym_4509 D Γ 1 k f), g = mk s := by
  obtain ⟨_, f, m, rfl⟩ := g
  exact ⟨f, aux_iff_lem_1079.2 ⟨m, fun γ a y b => h γ a ⟨y, b⟩ ⟨_, aux_sym_9938 (aux_decl_416 (L a)) b⟩ rfl⟩, rfl⟩
theorem aux_mem_lem_790 {a b : ℕ} {x z : aux_sym_3833 D} (p : x ∈ aux_sym_8258 D Γ a) (q : z ∈ aux_sym_8258 D Γ b) : x * z ∈ aux_sym_8258 D Γ (a + b) := fun γ m y y' e =>
  (congrArg₂ (· * ·) (p γ m y y' e) (q γ m y y' e)).trans (by rw [pow_add]; exact mul_mul_mul_comm _ _ _ _)
theorem aux_sym_94 (i : D.auxDef_5201 D.X) : IsDomain (aux_sym_3833 D) := by
  haveI : Nonempty D.X := ⟨⟨_, aux_sym_4150⟩⟩
  haveI : NoZeroDivisors (aux_sym_3833 D) := ⟨by
    rintro ⟨_, f, a, rfl⟩ ⟨_, g, b, rfl⟩ h
    exact (i f g a.1 b.1 fun y m => congrFun (congrArg Subtype.val h) ⟨y, m⟩).imp
      (fun z => Subtype.ext (funext fun y => z y y.2)) fun z => Subtype.ext (funext fun y => z y y.2)⟩
  exact NoZeroDivisors.to_isDomain _
theorem finrank_complex_le_of_lin_indep_lem (L : Γ ≤ D.aux_sym_5807 3) {N : ℕ} (h : ∀ j (f : Fin j → aux_sym_3583 D.n ℝ → ℂ), (∀ i, aux_sym_4509 D Γ 1 k (f i)) →
    LinearIndependent ℂ (fun i (y : D.X) => f i y) → j ≤ N) : Module.Finite ℂ (aux_sym_8258 D Γ k) ∧ Module.finrank ℂ (aux_sym_8258 D Γ k) ≤ N := by
  have : Module.rank ℂ (aux_sym_8258 D Γ k) ≤ N := rank_le fun s i => by
    choose f p q using fun j => aux_eq_lem_439 L (s.equivFin.symm j).1.2
    refine h _ f p ?_
    convert (i.comp _ s.equivFin.symm.injective).map' ((aux_sym_3833 D).val.toLinearMap ∘ₗ (aux_sym_8258 D Γ k).subtype)
      (LinearMap.ker_eq_bot.2 (Subtype.val_injective.comp Subtype.val_injective)) using 1
    exact funext fun j => (congrArg Subtype.val (q j)).symm
  exact ⟨Module.rank_lt_aleph0_iff.1 (this.trans_lt (Cardinal.natCast_lt_aleph0)), Module.finrank_le_of_rank_le this⟩
theorem lin_indep_complex_eq_lem_4 (L : Γ ≤ D.aux_sym_5807 3) {r : ℕ} (b : Module.Basis (Fin r) ℂ (aux_sym_8258 D Γ k)) : ∃ z : aux_sym_3583 D.n ℝ → Fin r → ℂ,
    Span D D.X (aux_sym_4509 D Γ 1 k) z ∧ LinearIndependent ℂ (fun i (y : D.X) => z y i) ∧ ∀ i (y : D.X), z y i = (b i).1.1 y := by
  choose f p q using fun j => aux_eq_lem_439 L (b j).2
  have e : ∀ i (y : D.X), f i y = (b i).1.1 y := fun i y => (congrFun (congrArg Subtype.val (q i)) y).symm
  refine ⟨fun y i => f i y, ⟨p, fun g m => ⟨b.repr ⟨_, aux_mem_lem_710 m⟩, fun y a => ?_⟩⟩, ?_, e⟩
  · have := congrArg (fun x : aux_sym_8258 D Γ k => x.1.1 ⟨y, a⟩) (b.sum_repr ⟨_, aux_mem_lem_710 m⟩)
    simp only [AddSubmonoidClass.coe_finset_sum, Finset.sum_apply, SetLike.val_smul, Pi.smul_apply, ← e] at this
    exact this.symm
  · convert b.linearIndependent.map' ((aux_sym_3833 D).val.toLinearMap ∘ₗ (aux_sym_8258 D Γ k).subtype)
      (LinearMap.ker_eq_bot.2 (Subtype.val_injective.comp Subtype.val_injective)) using 1
    exact funext fun j => funext (e j)
def aux_sym_5536 (y : D.X) : aux_sym_3833 D →ₐ[ℂ] ℂ := (Pi.evalAlgHom ℂ (fun _ => ℂ) y).comp (aux_sym_3833 D).val
theorem aeval_eval_eq_of_complex_lem_2 {κ : Type} {s : aux_sym_3583 D.n ℝ → κ → ℂ} (h : ∀ i, aux_sym_4509 D Γ 1 k (s · i)) (y : D.X) :
    (aux_sym_5536 y).toRingHom.comp (aeval fun i => mk (h i)).toRingHom = eval (s y) :=
  RingHom.ext fun P => comp_aeval_apply _ (aux_sym_5536 y) P
theorem aux_sym_1573 {e w Δ : ℕ} {s : aux_sym_3583 D.n ℝ → Fin (e + 1) → ℂ} (L : Γ ≤ D.aux_sym_5807 3) (aux_sym_6643 : 0 < w) (h : ∀ i, aux_sym_4509 D Γ 1 w (s · i)) (aux_sym_7635 : AuxNs292 D.X s)
    (aux_sym_4725 : ∀ k f, aux_sym_4509 D Γ 1 (w * k) f → Int D.X Set.univ k f s) (d : ∀ k j (f : Fin j → aux_sym_3583 D.n ℝ → ℂ), (∀ i, aux_sym_4509 D Γ 1 k (f i)) →
      LinearIndependent ℂ (fun i (y : D.X) => f i y) → j ≤ Δ * (k + 1) ^ e) : AuxStruct77 (aux_sym_8258 D Γ) (fun i => mk (h i)) w Δ where
  one _ _ _ _ _ := by simp
  mul := aux_mem_lem_790
  mem := ⟨aux_sym_6643, fun i => aux_mem_lem_710 (h i)⟩
  ind j P p z := aux_sym_7635 j P p fun y m => (RingHom.congr_fun (aeval_eval_eq_of_complex_lem_2 h ⟨y, m⟩) P).symm.trans ((congrArg (aux_sym_5536 _) z).trans (map_zero _))
  dim k := finrank_complex_le_of_lin_indep_lem L (d k)
  int k g m := by
    obtain ⟨f, q, rfl⟩ := aux_eq_lem_439 L m
    obtain ⟨P, p1, p2, aux_sym_838⟩ := aux_sym_4725 k f q
    exact ⟨P, p1, fun m => (p2 m).1, Subtype.ext (funext fun y => (Polynomial.hom_eval₂ P _ (aux_sym_5536 y).toRingHom _).trans
      (by rw [aeval_eval_eq_of_complex_lem_2]; exact aux_sym_838 y y.2))⟩
end aux_sym_6671.aux_sym_6529.AuxNs5161
