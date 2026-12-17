import Proofs.Matrix.MatrixDetLinearMap25
import Proofs.Derivation.DerivationMvpolyMatrix93
import Proofs.Matrix.MatrixEq12
import Proofs.Matrix.MatrixSubgroupFinset

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace aux_sym_6671.aux_sym_67.G
open Matrix Complex Filter Topology aux_sym_6671.aux_sym_10665 aux_sym_6671.aux_sym_10665.P
open scoped Classical
open aux_sym_6671.aux_sym_298 (AuxStruct68)
open AuxNs6498 (aux_sym_10430 aux_sym_79 aux_decl_38 aux_sym_3395)
variable {D D' : AuxStruct54} {α : Matrix (Fin D'.n) (Fin D.n) ℚ} {β : Matrix (Fin D.n) (Fin D'.n) ℚ} {y : aux_sym_3583 D.n ℝ} {M N : ℕ}

structure aux_sym_10496 : Prop where
  (hc : Lie.aux_sym_8163) (ce : Lie.AuxNs2224) (cn : auxDef_10560) (aux_sym_1771 : aux_sym_298.auxDef_11976) (aux_sym_5355 : aux_sym_298.auxDef_229) (aux_sym_10256 : F.aux_sym_3740) (aux_sym_6849 : F.aux_sym_11004) (aux_sym_1033 : F.auxDef_6035) (aux_sym_9575 : F.AuxNs4347)
  (aux_sym_2410 : ∀ (D : AuxStruct54), ∀ γ ∈ D.aux_sym_5807 3, ∀ y ∈ D.X, aux_sym_47 γ y = y → γ = 1) (a2 : aux_sym_9078.F.ringHomSubfieldComplexDef_3) (wo : aux_sym_298.complexDef_385) (wz : aux_sym_2902.auxDef_628) (aux_sym_8253 : aux_sym_2902.complexDef_375)
  (sl : subalgebraComplexDef_3) (du : F.linIndepComplexCardDef) (aux_sym_9982 : AuxStruct23.auxDef_13616) (aux_sym_6886 : AuxStruct23.auxDef_11677) (pc : aux_sym_2902.aux_sym_5976) (hk : aux_sym_2902.aux_sym_7685)
def AuxNs5709 (D D' : AuxStruct54) (α : Matrix (Fin D'.n) (Fin D.n) ℚ) (β : Matrix (Fin D.n) (Fin D'.n) ℚ) : Prop :=
  D.Hom D' α ∧ D'.Hom D β ∧ β * α = 1 ∧ α * β = 1
theorem AuxNs5709.symm (h : AuxNs5709 D D' α β) : AuxNs5709 D' D β α := ⟨h.2.1, h.1, h.2.2.symm⟩
theorem AuxNs5709.aux_sym_369 (h : AuxNs5709 D D' α β) : D.AuxNs199 D' α := by
  have e := rank_mul_le_right β α
  have e' := rank_mul_le_left α β
  rw [h.2.2.1, rank_one, Fintype.card_fin] at e
  rw [h.2.2.2, rank_one, Fintype.card_fin] at e'
  exact ⟨α.rank_le_width.antisymm e, (e.trans α.rank_le_height).antisymm (e'.trans α.rank_le_width), h.1⟩
theorem AuxNs5709.aux_decl_212 (h : AuxNs5709 D D' α β) : ∃ d, aux_sym_10430 D D' d α :=
  let ⟨d, A, B, p, e, e'⟩ := aux_sym_2902.aux_lt_lem_165 α βᵀ
  ⟨d, p, h.1, β, h.2.1, h.2.2.1, h.2.2.2, fun i j => ⟨by rw [show d * α i j = A i j from (congrFun₂ e i j).symm, Rat.den_intCast],
    by rw [show d * β j i = B i j from (congrFun₂ e' i j).symm, Rat.den_intCast]⟩⟩
theorem AuxNs5709.aux_sym_6869 (h : AuxNs5709 D D' α β) (y) : aux_sym_79 β (aux_sym_79 α y) = y := by rw [← aux_lem_12298, h.2.2.1, aux_lem_7875]
theorem aux_lem_4254 {E : AuxStruct54} {β : Matrix (Fin E.n) (Fin D'.n) ℚ} (h : D.Hom D' α) (h' : D'.Hom E β) : D.Hom E (β * α) :=
  ⟨aux_sym_2902.AuxStruct26.aux_lem_4545 h.1 h'.1, fun y m => (aux_lem_12298 (y := y) β).symm.subst (motive := (· ∈ E.X)) (h'.2 _ (h.2 y m))⟩
theorem aux_lem_17789 (Y : aux_sym_10496) (h : D.AuxNs199 D' α) (c : D.aux_sym_3590 y) : D'.aux_sym_3590 (aux_sym_79 α y) := by
  obtain ⟨-, -, a, b, -⟩ := Y.aux_sym_6849 D D' α _ y h (L.aux_lem_4423 (Y.aux_sym_10256 D ⊤ y ⟨c.1, fun _ _ _ _ => trivial, fun _ _ => L.aux_lem_29828⟩).2.2.2.2.1)
  exact ((Y.aux_sym_1033 D').2.1 _ (h.2.2.2 y c.1)).2 ((congrArg (D'.aux_sym_5355 · _) b).trans (a.trans (((Y.aux_sym_1033 D).2.1 y c.1).1 c)))
variable (D) in
def aux_sym_4202 : Subgroup (aux_sym_5046 D.n ℚ)ˣ := ⟨⟨⟨{u | D.Hom D u.1 ∧ D.Hom D u.2}, fun a b => ⟨aux_lem_4254 b.1 a.1, aux_lem_4254 a.2 b.2⟩⟩, aux_lem_21038, aux_lem_21038⟩,
  And.symm⟩
theorem aux_lem_5810 (g : aux_sym_4202 D) : AuxNs5709 D D g.1.1 g⁻¹.1.1 := ⟨g.2.1, g.2.2, g.1.4, g.1.3⟩
instance : MulAction (aux_sym_4202 D) D.X where
  smul g y := ⟨aux_sym_79 g.1.1 y.1, g.2.1.2 _ y.2⟩
  one_smul _ := Subtype.ext aux_lem_7875
  mul_smul _ _ _ := Subtype.ext (aux_lem_12298 _)
theorem aux_eq_lem_7136 {n : ℕ} (γ δ : aux_sym_5527 n) : aux_sym_3395 (γ * δ).1 = aux_sym_3395 γ.1 * aux_sym_3395 δ.1 := L.aux_eq_lem_4990 γ δ
theorem aux_lem_10051 {γ : aux_sym_5527 D.n} (h : γ ∈ D.aux_sym_5807 M) : D.AuxNs199 D (aux_sym_3395 γ.1) := (L.aux_lem_8125 D M).2 γ (((L.aux_lem_8125 D M).1 γ).1 h).1
theorem aux_sym_4629 (h : α * β = 1) (γ δ : aux_sym_5527 D'.n) : β * (aux_sym_3395 γ.1 * α) * (β * (aux_sym_3395 δ.1 * α)) = β * (aux_sym_3395 (γ * δ).1 * α) := by
  rw [aux_eq_lem_7136, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc α, h, Matrix.one_mul]
theorem aux_lem_1182 (h : β * α = 1) : β * (aux_sym_3395 (1 : aux_sym_5527 D'.n).1 * α) = 1 := by rw [show aux_sym_3395 (1 : aux_sym_5527 D'.n).1 = 1 from L.aux_eq_lem_9070, Matrix.one_mul, h]
def AuxNs5709.lam (h : AuxNs5709 D D' α β) : D'.aux_sym_5807 1 →* aux_sym_4202 D := .mk' (fun γ => ⟨⟨β * (aux_sym_3395 γ.1.1 * α), β * (aux_sym_3395 γ.1⁻¹.1 * α), by
  rw [aux_sym_4629 h.2.2.2, mul_inv_cancel, aux_lem_1182 h.2.2.1], by rw [aux_sym_4629 h.2.2.2, inv_mul_cancel, aux_lem_1182 h.2.2.1]⟩, aux_lem_4254 (aux_lem_4254 h.1 (aux_lem_10051 γ.2).2.2)
    h.2.1, aux_lem_4254 (aux_lem_4254 h.1 (aux_lem_10051 γ⁻¹.2).2.2) h.2.1⟩) fun _ _ => Subtype.ext (Units.ext (aux_sym_4629 h.2.2.2 _ _).symm)
theorem AuxNs5709.aux_iff_lem_820 (h : AuxNs5709 D D' α β) {γ g} : h.lam γ = g ↔ α * g.1.1 = aux_sym_3395 γ.1.1 * α :=
  ⟨fun e => e ▸ (Matrix.mul_assoc _ _ _).symm.trans (by rw [h.2.2.2, Matrix.one_mul]), fun e => Subtype.ext (Units.ext
    ((congrArg (β * ·) e.symm).trans (by rw [← Matrix.mul_assoc, h.2.2.1, Matrix.one_mul])))⟩
theorem AuxNs5709.aux_eq_lem_1348 (h : AuxNs5709 D D' α β) (γ) (y : D.X) : aux_sym_79 α (h.lam γ • y).1 = aux_sym_47 γ.1 (aux_sym_79 α y.1) :=
  (aux_lem_12298 α).symm.trans ((congrArg (aux_sym_79 · y.1) (h.aux_iff_lem_820.1 rfl)).trans ((aux_lem_12298 _).trans (congrFun (aux_sym_122.aux_eq_lem_9447 γ.1) _)))
def AuxNs5709.AuxNs34 (h : AuxNs5709 D D' α β) (N : ℕ) : Subgroup (aux_sym_4202 D) := ((D'.aux_sym_5807 N).subgroupOf (D'.aux_sym_5807 1)).map h.lam
theorem AuxNs5709.aux_sym_208 (h : AuxNs5709 D D' α β) {g} : g ∈ h.AuxNs34 N ↔ ∃ γ ∈ D'.aux_sym_5807 N, α * g.1.1 = aux_sym_3395 γ.1 * α :=
  ⟨fun ⟨γ, a, b⟩ => ⟨γ, a, h.aux_iff_lem_820.1 b⟩, fun ⟨γ, a, b⟩ => ⟨⟨γ, aux_sym_2902.aux_sym_10111 (one_dvd N) a⟩, a, h.aux_iff_lem_820.2 b⟩⟩
theorem AuxNs5709.le (h : AuxNs5709 D D' α β) (d : M ∣ N) : h.AuxNs34 N ≤ h.AuxNs34 M := Subgroup.map_mono (Subgroup.comap_mono (aux_sym_2902.aux_sym_10111 d))
theorem aux_lem_1272 : AuxNs5709 D D 1 1 := aux_lem_5810 1
theorem AuxNs5709.aux_sym_56 {E : AuxStruct54} {α' β'} (h : AuxNs5709 D D' α β) (h' : AuxNs5709 D E α' β') (p : 0 < M) : ∃ N, 0 < N ∧ h.AuxNs34 N ≤ h'.AuxNs34 M := by
  obtain ⟨N, q, -, k⟩ := (aux_sym_2902.AuxStruct26.aux_lem_290 D' E (α' * β) (AuxNs5709.aux_sym_369 (β := α * β') ⟨aux_lem_4254 h.2.1 h'.1, aux_lem_4254 h'.2.1 h.1, by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc β', h'.2.2.1, Matrix.one_mul, h.2.2.2], by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc β, h.2.2.1, Matrix.one_mul, h'.2.2.2]⟩)).2 M p
  refine ⟨N, q, ?_⟩
  rintro _ ⟨γ, a, rfl⟩
  refine h'.aux_sym_208.2 ((k γ a).imp fun δ b => ⟨b.1, ?_⟩)
  have := congrArg (· * α) b.2
  simp only [Matrix.mul_assoc, h.2.2.1, Matrix.mul_one] at this
  exact this.symm

def aux_sym_6249 (f : D.X → ℂ) (y : aux_sym_3583 D.n ℝ) : ℂ := if h : y ∈ D.X then f ⟨y, h⟩ else 0
theorem eq_of_complex_lem_899 (f : D.X → ℂ) (h : y ∈ D.X) : aux_sym_6249 f y = f ⟨y, h⟩ := dif_pos h
variable (D) in
def aux_decl_241 : Subalgebra ℂ (D.X → ℂ) := (aux_sym_10006 D).map (Pi.algHom _ _ fun y : D.X => Pi.evalAlgHom ℂ (fun _ => ℂ) y.1)
def mk {f : aux_sym_3583 D.n ℝ → ℂ} (h : f ∈ D.aux_sym_4913) : aux_decl_241 D := ⟨fun y => f y, f, h, rfl⟩
theorem aux_mem_lem_1173 (F : aux_decl_241 D) : aux_sym_6249 F.1 ∈ D.aux_sym_4913 := F.2.elim fun _ h => aux_sym_9876 h.1 fun _ m => (eq_of_complex_lem_899 _ m).trans (congrFun h.2 _).symm
def ev (y : D.X) : aux_decl_241 D →ₐ[ℂ] ℂ := (Pi.evalAlgHom ℂ (fun _ => ℂ) y).comp (aux_decl_241 D).val
variable (c : AuxStruct68 D) (Y : aux_sym_10496)
theorem complex_deriv_lem_97 (F : aux_decl_241 D) (y : D.X) : DifferentiableAt ℂ (fun v => aux_sym_6249 F.1 (c.pt v)) (c.cd y) :=
  ((aux_sym_8271 c).1 (aux_mem_lem_1173 F).1).differentiableAt (c.op.1.mem_nhds (c.bij.2 _ y.2).1)
theorem complex_deriv_eq_lem_41 {f g : aux_sym_3583 D.n ℝ → ℂ} (e : ∀ x ∈ D.X, f x = g x) (y : D.X) :
    fderiv ℂ (fun v => f (c.pt v)) (c.cd y) = fderiv ℂ (fun v => g (c.pt v)) (c.cd y) :=
  EventuallyEq.fderiv_eq ((c.op.1.eventually_mem (c.bij.2 _ y.2).1).mono fun v m => e _ (c.bij.1 v m).1)
theorem aux_sym_196 {P : Polynomial ℂ} (m : P.Monic) {a b : ℂ} (h : (P.scaleRoots b).eval a = 0) :
    ‖a‖ ≤ (∑ i ∈ Finset.range P.natDegree, ‖P.coeff i‖ + 1) * ‖b‖ := by
  rcases eq_or_ne b 0 with rfl | n
  · rw [Polynomial.scaleRoots_zero, m.leadingCoeff, one_smul, Polynomial.eval_pow, Polynomial.eval_X] at h
    simp [eq_zero_of_pow_eq_zero h]
  obtain ⟨r, rfl⟩ := mul_left_surjective₀ n a
  have := Polynomial.IsRoot.norm_lt_cauchyBound m.ne_zero ((mul_eq_zero_iff_left (pow_ne_zero _ n)).1
    ((P.scaleRoots_eval_mul r b).symm.trans h))
  rw [Polynomial.cauchyBound, m.leadingCoeff, nnnorm_one, div_one] at this
  rw [norm_mul, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  simpa using NNReal.coe_le_coe.2 (this.le.trans (add_le_add (Finset.sup_le fun i k => Finset.single_le_sum
    (f := fun i => ‖P.coeff i‖₊) (fun _ _ => zero_le) k) le_rfl))
include Y
theorem aux_sym_94 : IsDomain (aux_decl_241 D) :=
  have : Nontrivial (aux_decl_241 D) := (ev ⟨_, aux_sym_4150⟩).toRingHom.domain_nontrivial
  have : NoZeroDivisors (aux_decl_241 D) := ⟨fun {F G} e => (aux_sym_7103.P.aux_sym_4779 Y.aux_sym_10256 _ (aux_mem_lem_1173 F) _ (aux_mem_lem_1173 G) fun x m => by
    rw [eq_of_complex_lem_899 _ m, eq_of_complex_lem_899 _ m]; exact congrFun (congrArg Subtype.val e) _).imp (fun z => Subtype.ext (funext fun y =>
      (eq_of_complex_lem_899 _ y.2).symm.trans (z _ y.2))) fun z => Subtype.ext (funext fun y => (eq_of_complex_lem_899 _ y.2).symm.trans (z _ y.2))⟩
  NoZeroDivisors.to_isDomain _
include c in
theorem aux_sym_2804 (aux_sym_4077 : complexEventuallyNhdsDef_7) : IsIntegrallyClosed (aux_decl_241 D) := by
  have := aux_sym_94 Y (D := D)
  refine (isIntegrallyClosed_iff (FractionRing (aux_decl_241 D))).2 fun {x} ⟨P, m, e⟩ => ?_
  obtain ⟨a, b, n, rfl⟩ := IsFractionRing.div_surjective (A := aux_decl_241 D) x
  have e := Polynomial.scaleRoots_aeval_eq_zero_of_aeval_div_eq_zero (IsFractionRing.injective _ _) e n
  rw [Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval, IsFractionRing.to_map_eq_zero_iff] at e
  have aux_sym_5420 := fun F : aux_decl_241 D => ((Y.aux_sym_5355 D c).choose_spec.2.2.2 _).1 (aux_mem_lem_1173 F).1
  obtain ⟨K, aux_sym_5336, aux_sym_5555, aux_sym_3657⟩ : ∃ K : aux_sym_3583 D.n ℝ → ℝ, (∀ v ∈ c.Ω, ContinuousAt (fun v => K (c.pt v)) v) ∧
      (∀ y ∈ D.X, ‖aux_sym_6249 a.1 y‖ ≤ K y * ‖aux_sym_6249 b.1 y‖) ∧ ∃ (C : ℝ) (k : ℕ), ∀ y ∈ D.X, K y ≤ C * (1 + ‖y‖) ^ k := by
    choose C k h using fun i => (aux_mem_lem_1173 (P.coeff i)).2
    refine ⟨fun y => ∑ i ∈ Finset.range P.natDegree, ‖aux_sym_6249 (P.coeff i).1 y‖ + 1, fun v u => (tendsto_finsetSum _ fun i _ =>
      (aux_sym_5420 _ v u).continuousAt.norm).add_const 1, fun y u => ?_, ∑ i ∈ Finset.range P.natDegree, |C i| + 1,
        ∑ i ∈ Finset.range P.natDegree, k i, fun y u => ?_⟩
    · have := aux_sym_196 (m.map (ev ⟨y, u⟩).toRingHom) (a := (ev ⟨y, u⟩).toRingHom a) (b := (ev ⟨y, u⟩).toRingHom b) (by
        rw [← Polynomial.map_scaleRoots _ _ _ (by simp [m.leadingCoeff]), Polynomial.eval_map_apply, e, map_zero])
      simp only [m.natDegree_map, Polynomial.coeff_map] at this
      simp only [eq_of_complex_lem_899 _ u]
      exact this
    rw [add_mul, Finset.sum_mul, one_mul]
    exact add_le_add (Finset.sum_le_sum fun i l => (h i y u).trans (mul_le_mul (le_abs_self _) (pow_le_pow_right₀ (aux_sym_95 y)
      (Finset.single_le_sum (fun _ _ => zero_le) l)) (by positivity) (abs_nonneg _))) (one_le_pow₀ (aux_sym_95 y))
  obtain ⟨z, hz⟩ := Function.ne_iff.1 (Subtype.coe_ne_coe.2 (nonZeroDivisors.ne_zero n))
  rw [← eq_of_complex_lem_899 b.1 z.2, ← (c.bij.2 _ z.2).2.1] at hz
  obtain ⟨h, h1, h2⟩ := aux_sym_4077 _ c.Ω _ _ c.op.1 c.op.2.1.isPreconnected (aux_sym_5420 a) (aux_sym_5420 b) ⟨_, (c.bij.2 _ z.2).1, hz⟩ fun v u => ⟨K (c.pt v) + 1,
    (((aux_sym_5336 v u).eventually_lt_const (lt_add_one _)).and (c.op.1.eventually_mem u)).mono fun w l => (aux_sym_5555 _ (c.bij.1 w l.2).1).trans
      (mul_le_mul_of_nonneg_right l.1.le (norm_nonneg _))⟩
  have l : ∀ v ∈ c.Ω, ‖h v‖ ≤ K (c.pt v) := fun v u => le_of_tendsto_of_tendsto_of_frequently (h1 v u).continuousAt.norm (aux_sym_5336 v u)
    (((not_eventually.1 fun z' => hz ((aux_sym_5420 b).eqOn_zero_of_preconnected_of_eventuallyEq_zero c.op.2.1.isPreconnected u z'
      (c.bij.2 _ z.2).1)).and_eventually (c.op.1.eventually_mem u)).mono fun w q => le_of_mul_le_mul_right (by
        rw [← norm_mul, mul_comm, ← h2 w q.2]; exact aux_sym_5555 _ (c.bij.1 w q.2).1) (norm_pos_iff.2 q.1))
  refine ⟨mk (f := fun y => h (c.cd y)) ⟨(aux_sym_8271 c).2 (h1.differentiableOn.congr fun v u => congrArg h (c.bij.1 v u).2), aux_sym_3657.imp fun C =>
    .imp fun k q y u => ((l _ (c.bij.2 y u).1).trans_eq (congrArg K (c.bij.2 y u).2.1)).trans (q y u)⟩, eq_div_of_mul_eq
      (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors n) ((map_mul _ _ _).symm.trans (congrArg _ (Subtype.ext (funext fun y => ?_))))⟩
  have := h2 _ (c.bij.2 _ y.2).1
  simp only [(c.bij.2 _ y.2).2.1, eq_of_complex_lem_899 _ y.2] at this
  exact (mul_comm _ _).trans this.symm
theorem complex_deriv_mem_lem (F : aux_decl_241 D) (w) : (fun y => fderiv ℂ (fun v => aux_sym_6249 F.1 (c.pt v)) (c.cd y) w) ∈ D.aux_sym_4913 :=
  let ⟨_, h1, h2, _⟩ := Y.aux_sym_5355 D c
  (h1 _).1 (h2 (fun v => aux_sym_6249 F.1 (c.pt v)) ((h1 _).2 (aux_sym_9876 (aux_mem_lem_1173 F) fun y h => by rw [(c.bij.2 y h).2.1])) w)
def aux_sym_3308 (p : Fin c.N) : Derivation ℂ (aux_decl_241 D) (aux_decl_241 D) := .mk' ⟨⟨fun F => mk (complex_deriv_mem_lem c Y F (Pi.single p 1)), fun F G => Subtype.ext
  (funext fun y => DFunLike.congr_fun ((complex_deriv_eq_lem_41 c (g := fun x => aux_sym_6249 F.1 x + aux_sym_6249 G.1 x) (fun x m => by simp only [eq_of_complex_lem_899 _ m]; rfl)
    y).trans (fderiv_fun_add (complex_deriv_lem_97 c F y) (complex_deriv_lem_97 c G y))) _)⟩, fun a F => Subtype.ext (funext fun y => DFunLike.congr_fun
      ((complex_deriv_eq_lem_41 c (g := fun x => a * aux_sym_6249 F.1 x) (fun x m => by simp only [eq_of_complex_lem_899 _ m]; rfl) y).trans (fderiv_const_mul (complex_deriv_lem_97 c F y) a)) _)⟩
  fun F G => Subtype.ext (funext fun y => (DFunLike.congr_fun ((complex_deriv_eq_lem_41 c (g := fun x => aux_sym_6249 F.1 x * aux_sym_6249 G.1 x) (fun x m => by
    simp only [eq_of_complex_lem_899 _ m]; rfl) y).trans (fderiv_fun_mul (complex_deriv_lem_97 c F y) (complex_deriv_lem_97 c G y))) _).trans (by
      rw [(c.bij.2 _ y.2).2.1, eq_of_complex_lem_899 _ y.2, eq_of_complex_lem_899 _ y.2]; rfl))
def aux_decl_11 (g : aux_sym_4202 D) : aux_decl_241 D →ₐ[ℂ] aux_decl_241 D := (Pi.algHom _ _ fun y => ev (g • y)).codRestrict _ fun F =>
  ⟨_, mem_of_complex_lem_159 c c Y.hc Y.ce g.2.1 (aux_mem_lem_1173 F), funext fun y => eq_of_complex_lem_899 _ (g • y).2⟩
def aux_sym_9735 (g : aux_sym_4202 D) : Matrix (Fin c.N) (Fin c.N) (aux_decl_241 D) := of fun p q => mk (aux_mem_lem_1875 c c Y.hc Y.ce Y.aux_sym_5355 g⁻¹.2.1 q p)
theorem det_eq_lem_29 (g : aux_sym_4202 D) (y : D.X) : ev (g • y) (aux_sym_9735 c Y g).det = D.aux_sym_9256 (aux_decl_38 g.1.1) y := by
  have := eq_of_matrix_lem_265 c c Y.hc Y.ce c g.2.1 g⁻¹.2.1 y.2
  rw [(aux_lem_5810 g).2.2.1, aux_eq_lem_9159 c y.2] at this
  rw [eq_inv_of_mul_eq_one_left (aux_eq_lem_10873 c Y.hc Y.ce (aux_lem_5810 g).aux_sym_369 y.2), aux_eq_lem_9646, AlgHom.map_det, ← det_transpose]
  exact eq_inv_of_mul_eq_one_left ((det_mul _ _).symm.trans ((congrArg det this.symm).trans det_one))
def aux_sym_10990 (aux_sym_4077 : complexEventuallyNhdsDef_7) : aux_sym_3344 where
  Y := D.X
  H := aux_decl_241 D
  dom := aux_sym_94 Y
  aux_sym_2804 := aux_sym_2804 c Y aux_sym_4077
  ev := ev
  cm := {y | D.aux_sym_3590 y.1}
  den F h := Subtype.ext (funext fun y => (eq_of_complex_lem_899 _ y.2).symm.trans (aux_sym_7103.P.den c Y.aux_sym_10256 Y.aux_sym_1033 (aux_mem_lem_1173 F) (one_mem _) aux_sym_4150 one_ne_zero
    (fun p q _ => (eq_of_complex_lem_899 _ q.1).trans (h ⟨p, q.1⟩ q)) _ y.2))
  n := c.N
  d := aux_sym_3308 c Y
  G := aux_sym_4202 D
  π := .mk' (fun g => .ofAlgHom (aux_decl_11 c Y g⁻¹) (aux_decl_11 c Y g) (AlgHom.ext fun F => Subtype.ext (funext fun y => congrArg F.1 (smul_inv_smul g y)))
    (AlgHom.ext fun F => Subtype.ext (funext fun y => congrArg F.1 (inv_smul_smul g y)))) fun g h => AlgEquiv.ext fun F =>
      Subtype.ext (funext fun y => congrArg F.1 ((congrArg (· • y) (_root_.mul_inv_rev g h)).trans (mul_smul _ _ y)))
  aux_sym_2015 g F y := congrArg F.1 (inv_smul_smul g y)
  fld_1493 g _ := aux_lem_17789 Y (aux_lem_5810 g).aux_sym_369
  j g := (aux_sym_9735 c Y g).det
  ch g := ⟨_, rfl, fun F p => Subtype.ext (funext fun y => by
    refine (DFunLike.congr_fun ((complex_deriv_eq_lem_41 c (g := fun x => aux_sym_6249 F.1 (aux_sym_79 g⁻¹.1.1 x)) (fun x m => (eq_of_complex_lem_899 _ m).trans
      (eq_of_complex_lem_899 _ (g⁻¹ • (⟨x, m⟩ : D.X)).2).symm) y).trans (aux_decl_49 c c Y.hc Y.ce g⁻¹.2.1 y.2 (complex_deriv_lem_97 c F (g⁻¹ • y)))) _).trans
        (.trans ?_ (map_sum (ev y) _ _).symm)
    rw [ContinuousLinearMap.comp_apply, pi_eq_sum_univ' (fderiv ℂ _ (c.cd y) _), map_sum]
    exact Finset.sum_congr rfl fun q _ => map_smul _ _ _)⟩
  Op := {A | ∃ M, 0 < M ∧ aux_lem_1272.AuxNs34 M ≤ A}
  up := fun A ⟨M, p, l⟩ => ⟨fun B k => ⟨M, p, l.trans k⟩, fun B ⟨N, q, k⟩ => ⟨M * N, mul_pos p q, le_inf ((aux_lem_1272.le
    (dvd_mul_right M N)).trans l) ((aux_lem_1272.le (dvd_mul_left N M)).trans k)⟩, fun g => (aux_lem_1272.aux_sym_56 (aux_lem_5810 g).symm p).imp fun N k =>
      ⟨k.1, fun h m => Subgroup.mem_map_equiv.2 (l (aux_lem_1272.aux_sym_208.2 (((aux_lem_5810 g).symm.aux_sym_208.1 (k.2 m)).imp fun γ e => ⟨e.1, (one_mul _).trans
        ((congrArg (· * g.1.1) e.2).trans ((mul_assoc _ _ _).trans (congrArg _ (aux_lem_5810 g).2.2.1)))⟩)))⟩⟩

end aux_sym_6671.aux_sym_67.G
