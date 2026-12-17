import Proofs.MvPolynomial.MvpolyMatrixDet222
import Proofs.Complex.ComplexLe4
import Proofs.General.AuxDefs62
import Proofs.Matrix.MatrixDetFinrankIff2
import Proofs.IntermediateField.IntermediateFieldMvpolyMatrix68
import Proofs.General.AuxLemmas1497
import Proofs.MvPolynomial.MvpolyMatrixRingHomIff4
import Proofs.Measure.MeasureIntegrableIntegralEq82

set_option autoImplicit false
noncomputable section
namespace AuxNs5875.AuxNs399.MvpolyMatrixNs25
open Matrix aux_sym_6671 AuxNs1671 AuxNs1671.AuxNs6218 MvPolynomial Filter Topology Set aux_sym_2832.aux_sym_220
open aux_sym_9078 (aux_sym_3628 aux_sym_5591)
open aux_sym_9078.F (aux_sym_4243)
open aux_sym_2832 (co aux_sym_10858 aux_sym_3063)
open aux_sym_3620 (AuxNs781 E AuxNs6792 Le)
open aux_sym_4729.B (AuxNs473)
open AuxNs893.A (aux_sym_2730)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

section
variable {A A' κ κ' : Type} [Fintype κ] [Fintype κ'] {Y S W : Set A} {W' : Set A'} {θ : A → κ → ℂ} {θ' : A' → κ' → ℂ} {δ ω k : ℕ}
  (L : (κ → ℂ) →ₗ[ℂ] (κ' → ℂ))
omit [Fintype κ'] in
theorem pull {P : MvPolynomial κ' ℂ} (h : AuxNs781 univ δ P) : ∃ P', AuxNs781 univ δ P' ∧ ∀ x, eval x P' = eval (L x) P := by
  classical
  obtain ⟨⟨k, a, b⟩, -⟩ := h
  refine ⟨eval₂Hom C (fun i => ∑ j, C (L (Pi.single j 1) i) * X j) P, ⟨⟨k, a, one_mul k ▸ b.eval₂ _ _ (isHomogeneous_C κ) fun _ =>
    .sum _ _ _ fun _ _ => isHomogeneous_C_mul_X _ _⟩, fun _ => trivial⟩, fun x => RingHom.congr_fun (f := (eval x).comp _)
      (ringHom_ext (fun _ => by simp) fun i => ?_) P⟩
  conv_rhs => rw [pi_eq_sum_univ' x]
  simp [mul_comm]
omit [Fintype κ] in
theorem aux_lem_14664 (s : W ⊆ Y) (h : ∀ p ∈ Y, p ∉ W → ∃ P, AuxNs781 univ δ P ∧ eval (θ p) P ≠ 0 ∧ ∀ q ∈ W, eval (θ q) P = 0) : AuxNs6792 Y θ univ δ W :=
  ⟨{P | AuxNs781 univ δ P ∧ ∀ q ∈ W, eval (θ q) P = 0}, fun _ => And.left, Subset.antisymm (fun p m => ⟨s m, fun _ u => u.2 p m⟩)
    fun p m => by_contra fun n => let ⟨P, a, b, c⟩ := h p m.1 n; b (m.2 P ⟨a, c⟩)⟩
theorem aux_sym_874 {P : MvPolynomial κ ℂ} (h : AuxNs781 univ δ P) {x y} (p : aux_sym_5591 x y) : eval y P = 0 ↔ eval x P = 0 :=
  let ⟨⟨k, _, a⟩, b⟩ := h; aux_lem_28813 (θ := id) (f := fun x => eval x P) ⟨k, P, a, b, rfl⟩ p
theorem card_lem_129 {𝒯} (fx : aux_sym_3620.aux_sym_4831) (aux_sym_1403 : aux_sym_9078.F.AuxNs400 Y θ 𝒯) (hS : aux_sym_9078.F.auxDef_14139 Y (aux_sym_4243 θ) S) (hω : Fintype.card κ + 2 ≤ ω)
    (hd : AuxNs893.AuxNs6861 θ (aux_sym_9078.F.dim Y (aux_sym_4243 θ) S) ω S) (l : W ⊆ S) (on : ∀ p ∈ S, ∃ z ∈ W, aux_sym_5591 (θ z) (θ p)) :
    AuxNs473 W θ ((ω ^ aux_sym_2730 (Fintype.card κ) + 1) ^ aux_sym_2730 (Fintype.card κ)) := fun U F P hF hP => by
  have sY := aux_sym_840 hS.1
  have n0 := (fx.fld_1254 _ _ _ (fx.fld_1818 _ _ _ _ _ aux_sym_1403).1).1
  have cl : ∀ Z, aux_sym_9078.F.aux_sym_223 S (aux_sym_4243 θ) Z ↔ aux_sym_9078.F.aux_sym_223 Y (aux_sym_4243 θ) Z ∧ Z ⊆ S := fun Z => ⟨fun h => ⟨aux_lem_6636 ((aux_sym_840 h).trans sY) fun p m n =>
    (em (p ∈ S)).elim (fun s => ne_zero_of_complex_lem_74 h s n) fun s => (ne_zero_of_complex_lem_74 hS.1 m s).imp fun _ z => ⟨z.1, fun q u => z.2.1 q (aux_sym_840 h u), z.2.2⟩,
      aux_sym_840 h⟩, fun h => aux_lem_6636 h.2 fun p m n => ne_zero_of_complex_lem_74 h.1 (sY m) n⟩
  have aux_sym_8367 : ∀ Z ⊆ S, aux_sym_9078.F.auxDef_14139 S (aux_sym_4243 θ) Z ↔ aux_sym_9078.F.auxDef_14139 Y (aux_sym_4243 θ) Z := fun Z s => ⟨fun h => ⟨((cl Z).1 h.1).1, h.2.1,
    fun A B a b u => (h.2.2 (A ∩ S) (B ∩ S) ((cl _).2 ⟨n0 _ _ a hS.1, inter_subset_right⟩) ((cl _).2 ⟨n0 _ _ b hS.1, inter_subset_right⟩)
      fun p m => (u m).imp (⟨·, s m⟩) (⟨·, s m⟩)).imp (·.trans inter_subset_left) (·.trans inter_subset_left)⟩,
    fun h => ⟨(cl Z).2 ⟨h.1, s⟩, h.2.1, fun A B a b => h.2.2 A B ((cl A).1 a).1 ((cl B).1 b).1⟩⟩
  have aux_sym_6263 : aux_sym_9078.F.AuxNs400 S θ 𝒯 := ⟨fun p m => aux_sym_1403.ne p (sY m), fun p m => aux_sym_1403.aux_sym_4076 p (sY m), fun x x0 c h => by
    obtain ⟨p, m, q⟩ := aux_sym_1403.image x x0 c fun k P a b => h k P a fun τ t => b τ (sY t)
    refine ⟨p, by_contra fun n => ?_, q⟩
    obtain ⟨_, ⟨k, P, a, e, rfl⟩, b, d⟩ := ne_zero_of_complex_lem_74 hS.1 m n
    exact d ((aux_sym_874 ⟨⟨k, le_rfl, a⟩, e⟩ q).1 (h k P a b))⟩
  rw [← show aux_sym_9078.F.dim S (aux_sym_4243 θ) S = aux_sym_9078.F.dim Y (aux_sym_4243 θ) S from congrArg sSup (Set.ext fun _ => exists_congr fun _ => and_congr_right fun _ =>
    forall_congr' fun _ => and_congr_left (aux_sym_8367 _))] at hd
  have n1 := fx.fld_1254 _ _ _ (fx.fld_1818 _ _ _ _ _ aux_sym_6263).1
  have aux_sym_5270 : ω ≤ ω ^ aux_sym_2730 (Fintype.card κ) := Nat.le_self_pow ((by positivity : 0 < _).trans_le (AuxNs893.A.aux_le_lem_9040 _)).ne' ω
  have aux_sym_1945 : AuxNs6792 S θ univ (ω ^ aux_sym_2730 (Fintype.card κ) + 1) {p ∈ S | θ p ∈ U} := aux_lem_14664 (sep_subset _ _) fun p m n => by
    obtain ⟨f, a, b⟩ := Submodule.exists_le_ker_of_notMem fun u => n ⟨m, u⟩
    obtain ⟨Q, c, d⟩ := pull (LinearMap.pi fun _ : Unit => f) ⟨⟨1, Nat.le_add_left _ _, isHomogeneous_X ℂ ()⟩, fun _ => trivial⟩
    exact ⟨Q, c, ((d _).trans (eval_X _)).trans_ne a, fun q u => ((d _).trans (eval_X _)).trans (b u.2)⟩
  have cc : aux_sym_9078.F.aux_sym_223 S (aux_sym_4243 θ) {p ∈ S | θ p ∈ U} := aux_lem_6636 (sep_subset _ _) fun p m n => by
    obtain ⟨𝒢, a, e⟩ := aux_sym_1945
    obtain ⟨Q, b, d⟩ : ∃ Q ∈ 𝒢, eval (θ p) Q ≠ 0 := by_contra fun z => n (e.ge ⟨m, fun Q b => by_contra fun d => z ⟨Q, b, d⟩⟩)
    obtain ⟨⟨k, -, u⟩, v⟩ := a Q b
    exact ⟨_, ⟨k, Q, u, v, rfl⟩, fun q t => (e.le t).2 Q b, d⟩
  have aux_sym_3081 := fun {p} m => aux_sym_124 aux_sym_6263.ne (p := p) m
  have i : ∀ {x Z}, aux_sym_9078.F.aux_sym_223 S (aux_sym_4243 θ) Z → x ∈ Z → {q ∈ S | aux_sym_5591 (θ x) (θ q)} ⊆ Z := fun c u q v => (aux_lem_14402 c (aux_sym_840 c u) v.1 v.2).2 u
  refine ((ncard_coe_finset P).symm.trans_le (ncard_le_ncard_of_injOn (fun x => {q ∈ S | aux_sym_5591 (θ x) (θ q)}) (fun x u => ?_)
    (fun x u y v e => (hP x u).2.2 y v (e.ge ⟨l (hP y v).1, aux_sym_10057 _⟩).2) (n1.2.1 _ cc).1)).trans
      (AuxNs893.A.aux_lem_32065 fx aux_sym_6263 (AuxNs893.A.card_lem_120 fx aux_sym_6263 ((aux_sym_8367 S subset_rfl).2 hS) hω hd) le_rfl (hω.trans (aux_sym_5270.trans (Nat.le_succ _))) aux_sym_1945).1
  have m := l (hP x u).1
  have m0 : x ∈ {q ∈ S | aux_sym_5591 (θ x) (θ q)} := ⟨m, aux_sym_10057 _⟩
  refine ⟨⟨⟨aux_sym_3081 m, ⟨x, m0⟩, fun A B a b t => (t m0).imp (i a) (i b)⟩, i cc ⟨m, (hP x u).2.1⟩⟩, fun Z z t => ?_⟩
  obtain ⟨_, ⟨y, v, rfl⟩, w⟩ := (n1.2.2.1 ((fun y => {q ∈ S | aux_sym_5591 (θ y) (θ q)}) '' (F ∩ W)) ((F.finite_toSet.inter_of_left _).image _)
    (forall_mem_image.2 fun y v => aux_sym_3081 (l v.2))).2 Z z.1 fun p b => by
      obtain ⟨q, c, d⟩ := on p (z.2 b).1
      obtain ⟨y, aux_sym_2778, y2, h_step_28263⟩ := hF q c ((aux_lem_14402 cc (l c) (z.2 b).1 d).1 (z.2 b)).2
      exact ⟨_, ⟨y, ⟨aux_sym_2778, y2⟩, rfl⟩, i (aux_sym_3081 (l y2)) ⟨l c, h_step_28263⟩ ⟨(z.2 b).1, d⟩⟩
  exact w.trans (i (aux_sym_3081 m) ((aux_lem_14402 (aux_sym_3081 m) (l v.2) m (w (t m0)).2).1 m0))
variable {L} (i : Function.Injective L) {φ : A' → A} (m : ∀ z ∈ W', φ z ∈ W ∧ θ' z = L (θ (φ z)))
include i
omit [Fintype κ] [Fintype κ'] in
theorem aux_iff_lem_120 {x y} : aux_sym_5591 (L x) (L y) ↔ aux_sym_5591 x y := exists_congr fun s => and_congr_right fun _ => by rw [← map_smul, i.eq_iff]
include m
theorem of_complex_lem_713 {u : A → ℂ} (h : aux_sym_5258 W θ k u) : aux_sym_5258 W' θ' k fun z => u (φ z) := by
  obtain ⟨π, e⟩ := L.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 i)
  obtain ⟨h, C, c⟩ := h
  refine ⟨fun x a y b s t => h _ (m x a).1 _ (m y b).1 s (i (by rw [map_smul, ← (m x a).2, ← (m y b).2, t])),
    |C| * ‖π.toContinuousLinearMap‖ ^ k, fun x a => (c _ (m x a).1).trans ?_⟩
  rw [mul_assoc, ← mul_pow, (m x a).2]
  exact mul_le_mul (le_abs_self C) (pow_le_pow_left₀ (norm_nonneg _) ((congrArg norm (LinearMap.congr_fun e _)).symm.trans_le
    (π.toContinuousLinearMap.le_opNorm _)) k) (by positivity) (abs_nonneg C)
omit [Fintype κ] [Fintype κ'] in
theorem aux_lem_10001 (on : ∀ x ∈ W, ∃ z ∈ W', φ z = x) (h : AuxNs473 W θ δ) : AuxNs473 W' θ' δ := fun U F P hF hP => by
  classical
  have p : ∀ x ∈ P, ∀ y ∈ P, aux_sym_5591 (θ (φ x)) (θ (φ y)) → x = y := fun x u y v t => (hP x u).2.2 y v (by
    rwa [(m x (hP x u).1).2, (m y (hP y v).1).2, aux_iff_lem_120 i])
  rw [← Finset.card_image_of_injOn (f := φ) fun x u y v e => p x u y v (e ▸ aux_sym_10057 _)]
  refine h (U.comap L) (F.image φ) _ (fun x u v => ?_) (Finset.forall_mem_image.2 fun x u => ⟨(m x (hP x u).1).1,
    Submodule.mem_comap.2 ((m x (hP x u).1).2 ▸ (hP x u).2.1), Finset.forall_mem_image.2 fun y v t => congrArg φ (p x u y v t)⟩)
  obtain ⟨z, w, rfl⟩ := on x u
  obtain ⟨y, aux_sym_2778, y2, h_step_28263⟩ := hF z w ((m z w).2.symm ▸ Submodule.mem_comap.1 v)
  exact ⟨_, Finset.mem_image_of_mem _ aux_sym_2778, (m y y2).1, by rwa [(m y y2).2, (m z w).2, aux_iff_lem_120 i] at h_step_28263⟩
end

def aux_sym_283 : AuxStruct54 := ⟨0, ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩, 0, Subsingleton.elim _ _,
  (Subsingleton.elim 1 _).subst (motive := PosDef) PosDef.one⟩
theorem aux_lem_21012 (aux_sym_10261 : auxDef_369) (aux_sym_7690 : auxDef_7238) (l1 : finrankDef_40) (aux_sym_10224 : complexDef_563) (sep : auxDef_13919) {g r M Δ k : ℕ} (lv : AuxNs893.AuxNs34 7 g M) {𝔥} {T : aux_sym_3628 (g + r)}
    (ad : aux_sym_2832.aux_sym_7570 𝔥 T) {u : aux_sym_3628 (g + r) → ℂ} (fb : AuxNs473 (aux_sym_2832.aux_sym_179 𝔥 T) (co M) Δ) (aux_sym_5270 : 0 < k)
    (aux_sym_5420 : ∀ (ι : Type) [Fintype ι] (Φ : (ι → ℂ) → aux_sym_3628 (g + r)) v, (∀ i j, AnalyticAt ℂ (fun v => Φ v i j) v) →
      (∀ᶠ v in 𝓝 v, Φ v ∈ aux_sym_2832.aux_sym_179 𝔥 T) → AnalyticAt ℂ (fun v => u (Φ v)) v) (hb : aux_sym_5258 (aux_sym_2832.aux_sym_179 𝔥 T) (co M) k u) {p} (m : p ∈ aux_sym_2832.aux_sym_179 𝔥 T)
    (u0 : u p ≠ 0) : ∃ P, AuxNs781 univ (Δ * k) P ∧ eval (co M p) P ≠ 0 ∧ ∀ z ∈ aux_sym_2832.aux_sym_179 𝔥 T, u z = 0 → eval (co M z) P = 0 := by
  obtain ⟨B, hB⟩ := aux_sym_7690 g aux_sym_283
  have : Subsingleton (aux_sym_3583 B.D.n ℝ) := by rw [hB]; exact inferInstanceAs (Subsingleton (Fin 0 → ℝ))
  have aux_sym_9946 := lv.aux_lem_104 three_pos (aux_sym_3620.aux_sym_8093 7 (by omega))
  obtain ⟨_, θ, _, bs⟩ := aux_sym_10261 B.D M lv.1 aux_sym_9946
  obtain ⟨⟨-, -, ⟨_, _, aux_sym_1573⟩, -⟩, ⟨_, aux_sym_1403⟩, -, al⟩ := aux_sym_10224 g M lv r B _ θ _ bs
  have aux_sym_3129 : B.D.y₀ ∈ B.D.X := mem_connectedComponentIn B.D.mem
  obtain ⟨j, aux_sym_3336⟩ := Function.ne_iff.1 (bs.model.ne _ aux_sym_3129)
  have aux_sym_6232 : ∀ z : B.P r, z.1 ∈ aux_sym_10858 g r → B.aux_decl_311 z ∈ B.E.X := fun z h => ((l1 g r B).1 ⊥ (fun S h => (Submodule.mem_bot ℚ).1 h ▸ isSymm_zero)
    z ⟨h, Subsingleton.elim B.D.y₀ z.2 ▸ aux_sym_3129⟩).1.2.1
  have aux_sym_10648 := (((l1 g r B).2 (𝔥, ⊤) (T, B.D.y₀)).1 ⟨ad, aux_sym_6232 _ ad.1, fun _ _ _ _ => trivial, L.aux_lem_29828⟩).1
  have w : ∀ z ∈ aux_sym_2832.aux_sym_179 𝔥 T, (z, B.D.y₀) ∈ aux_sym_179 (B := B) (𝔥, ⊤) (T, B.D.y₀) := fun z h => ⟨h, aux_sym_6232 _ h.1, L.aux_lem_29828⟩
  let L : (aux_sym_3063 g r M → ℂ) →ₗ[ℂ] _ := LinearMap.pi fun i : aux_sym_3063 g r M × _ => θ B.D.y₀ i.2 • LinearMap.proj (φ := fun _ => ℂ) i.1
  have i : Function.Injective L := fun x y e => funext fun c => mul_left_cancel₀ aux_sym_3336 (congrFun e (c, j))
  have e : ∀ z : B.P r, aux_sym_2838 (co M) θ z = L (co M z.1) := fun z => funext fun c =>
    (mul_comm _ _).trans (congrArg (θ · c.2 * _) (Subsingleton.elim _ _))
  have t : ∀ z ∈ aux_sym_179 (B := B) (𝔥, ⊤) (T, B.D.y₀), _ := fun z h => And.intro h.1 (e z)
  obtain ⟨P, a, b, c⟩ := sep g r M B _ θ _ _ _ _ _ _ Δ k (fun z => u z.1) lv.1 aux_sym_9946 aux_sym_1573 bs aux_sym_1403 aux_sym_10648 (al _ _ aux_sym_10648).1
    (aux_lem_10001 i t (fun z h => ⟨_, w z h, rfl⟩) fb) aux_sym_5270 (fun ι _ Φ v a b => aux_sym_5420 ι (fun v => (Φ v).1) v
      (fun i j => analyticAt_pi_iff.1 a (.inl (i, j))) (b.mono fun _ => And.left)) (of_complex_lem_713 i t hb) _ (w p m) u0
  obtain ⟨Q, q, d⟩ := pull L a
  exact ⟨Q, q, (d _).trans_ne (e (p, _) ▸ b), fun z h v => (d _).trans (e (z, _) ▸ c _ (w z h) v)⟩

theorem aux_lem_12753 {j Z n : ℕ} (h : n ≤ Z) : Le (j + 5) Z (aux_sym_2730 n) :=
  (Le.pow .aux_sym_373 ((Le.add (.aux_decl_256 h) .aux_sym_373).mul (Le.add (.aux_decl_256 h) .aux_sym_373))).mul (Le.pow (Le.add (.aux_decl_256 h) .aux_sym_373) .aux_sym_373)
theorem aux_lem_11739 (a : AuxStruct182) (x : AuxStruct44) (fx : aux_sym_3620.aux_sym_4831) (aux_sym_7690 : auxDef_7238) (l1 : finrankDef_40) (aux_sym_10224 : complexDef_563)
    (lm : ∀ g M, AuxNs893.AuxNs34 7 g M → aux_sym_2832.aux_sym_604.aux_sym_8736 g M ∧ aux_sym_2832.aux_sym_604.aux_sym_5425 g M) (dg : AuxNs893.auxDef_13382) (aux_sym_7649 : aux_sym_2281.auxDef_12162) : auxDef_6177 := by
  intro fst sec sr aux_sym_9054 sep hh F aux_sym_8744 n D μ₀ h₀ g r B 𝔲 e g' m c τ q M R aux_sym_3644 cs aux_sym_4565 q0 aux_sym_8297 bal lv Γ lb mp δ V ⟨𝒱, v1, v2⟩
  have aux_sym_2344 := lv.mono (show 7 ≤ 9 by norm_num) le_rfl
  replace lm := (lm _ M aux_sym_2344).1
  have aux_sym_3479 := lv.aux_sym_1786
  have aux_sym_533 := aux_sym_3644.2.1
  obtain ⟨N, hN⟩ : ∃ N, N = δ + R + M := ⟨_, rfl⟩
  have bN : aux_sym_3620.aux_sym_6058 N := lv.aux_decl_868.mono (by omega)
  have aux_sym_1305 : E 95 M ≤ E 95 N := aux_sym_3620.aux_le_lem_7464 95 (by omega)
  obtain ⟨a₁, a1, fs⟩ := fst g M r _ (lv.mono le_rfl le_self_add) ⟨aux_sym_1305, aux_sym_3620.aux_sym_8093 95 (by omega)⟩
  obtain ⟨a₂, a2, j, aux_sym_7167, 𝒥, sc, aux_sym_5903⟩ := sec n D μ₀ h₀ g r B 𝔲 e g' m c τ q M R aux_sym_3644 cs aux_sym_4565 q0 aux_sym_8297 bal lv
  obtain ⟨𝔥, ad, sz, hw⟩ := hh n D μ₀ h₀ g r B 𝔲 e g' m c τ q M R aux_sym_3644 cs aux_sym_4565 q0 aux_sym_8297 bal lv
  obtain ⟨𝒟, ε, aux_sym_8806, d⟩ := aux_sym_2832.aux_sym_604.aux_eq_lem_8080 a.l a.b (r := r + 0) lm (bN.E 95) ⟨aux_sym_1305, aux_sym_3620.aux_sym_8093 95 (by omega)⟩
  have aux_sym_8429 : AuxNs893.AuxNs6861 _ (aux_sym_9078.F.dim _ (aux_sym_9078.F.mvpolyComplexCoeffDef_14 𝒟.θ univ) _) _ _ := (dg _ M aux_sym_2344 _ _ 𝒟 _ aux_sym_8806 _).2 _
    ⟨𝔥, _, ad, LieSubalgebra.lieSpan_le.2 (by rintro _ ⟨S, h, rfl⟩; rw [(Submodule.mem_bot ℚ).1 h]; simp), rfl⟩ ⟨𝔥, _, ad, sz, rfl⟩
  have aux_sym_3549 := ((Fintype.card_congr ε).symm.trans (Fintype.card_fin _)).trans_le aux_sym_8806.2.1
  rw [aux_sym_2832.aux_sym_604.aux_eq_lem_2414 ε d, aux_sym_3620.aux_eq_lem_9873, aux_sym_3620.aux_eq_lem_9873] at aux_sym_8429
  rw [aux_sym_3620.aux_eq_lem_9873] at a1 fs aux_sym_3549
  have aux_sym_8407 : E 1 (R + M) ≤ E (1 + 95) N := aux_sym_3620.up (aux_sym_3620.aux_le_lem_7464 1 (by omega))
  have aux_sym_5404 : E 3 R ≤ E (1 + 95) N := aux_sym_3620.up (aux_sym_3620.aux_le_lem_7464 3 (by omega))
  have aux_sym_3055 : Fintype.card (aux_sym_3063 (g + g') (r + 0) M) + 2 ≤ E (126 + 1) N := aux_sym_3620.aux_sym_302 bN (Le.add (.aux_decl_256 (aux_sym_3620.up aux_sym_3549)) .aux_sym_373)
  replace aux_sym_8429 := AuxNs893.A.AuxNs6861.mono (aux_sym_2832.aux_sym_604.of_complex_lem_849 ε d aux_sym_8429) (aux_sym_3620.aux_sym_302 (k := 126) bN (Le.pow (Le.add (.aux_decl_256
    (aux_sym_3620.up (aux_sym_3620.aux_le_lem_7464 2 (show R ≤ N by omega)))) .aux_sym_373) (.aux_decl_256 (aux_sym_3620.up le_rfl))))
  obtain ⟨⟨_, aux_sym_1403⟩, -⟩ := a.b.aux_sym_4840 _ (r + 0) M _ _ lm.good
  have aux_sym_9404 := a.b.aux_sym_9596 _ (r + 0) M _ _ lm.good
  have aux_sym_8567 := (lm.aux_sym_6591 _ _ _ ad).1
  have h_step_35127 : aux_sym_2832.aux_sym_179 𝔥 (aux_sym_178 e τ μ₀) ⊆ aux_sym_9078.aux_sym_1032 (aux_sym_2832.aux_sym_5353 _ _ M) (aux_sym_2832.aux_sym_179 𝔥 (aux_sym_178 e τ μ₀)) := fun z h =>
    (aux_sym_9404.sep z h.1 z h.1 (aux_sym_10057 _)).imp fun _ u => ⟨u.1, z, h, u.2⟩
  have on : ∀ p ∈ aux_sym_9078.aux_sym_1032 (aux_sym_2832.aux_sym_5353 _ _ M) (aux_sym_2832.aux_sym_179 𝔥 (aux_sym_178 e τ μ₀)), ∃ z ∈ aux_sym_2832.aux_sym_179 𝔥 (aux_sym_178 e τ μ₀), aux_sym_5591 (co M z) (co M p) :=
    fun p ⟨γ, u, z, h, t⟩ => ⟨z, h, t ▸ ((aux_sym_9404.mem γ).1 u).2 z h.1⟩
  have fb := card_lem_129 fx aux_sym_1403 aux_sym_8567 aux_sym_3055 aux_sym_8429 h_step_35127 on
  obtain ⟨𝒢, g1, g2⟩ := AuxNs893.A.aux_sym_1960 fx aux_sym_1403 aux_sym_8567 aux_sym_3055 aux_sym_8429
  have h_step_24209 := fun j => aux_lem_12753 (j := j) (Nat.le_of_add_right_le aux_sym_3055)
  have aux_sym_1102 := fun j => Le.pow (Le.aux_decl_256 (le_refl (E (126 + 1) N))) (h_step_24209 j)
  have aux_sym_1718 : ∀ μ ∈ AuxNs1671.aux_sym_94 D μ₀, e.σ μ ∈ B.X r := fun μ u => ((e.pt μ _).1 ⟨u, rfl⟩).1
  obtain ⟨π₁, π₂, p1, p2⟩ := (a.b.hB1 g' 0).2 g r M
  let L := LinearMap.funLeft ℂ ℂ fun k => (π₁ k, (π₂ k).2)
  have i : Function.Injective L := LinearMap.funLeft_injective_of_surjective _ _ _ fun k =>
    let ⟨t, u, v⟩ := p2 k.1 (none, k.2) (.inr rfl); ⟨t, show (π₁ t, (π₂ t).2) = k by rw [u, v]⟩
  have eL : ∀ μ ∈ AuxNs1671.aux_sym_94 D μ₀, co M (aux_sym_178 e τ μ) = L (aux_sym_2838 (co M) (fun y => aux_sym_9078.aux_sym_9136 M (τ y)) (e.σ μ)) := fun μ u => funext fun k => by
    have s := aux_sym_5903 _ (aux_sym_1718 μ u).2
    refine (p1 _ (aux_sym_1718 μ u).1 _ ⟨s.1, s⟩ k).trans (congrArg (_ * ·) (Eq.trans ?_ (((a.b.hB1 g' 0).1 _ ⟨s.1, s⟩).2.2.2 M (π₂ k)).2))
    rcases π₂ k with ⟨_ | o, _⟩
    exacts [rfl, o.1.1.elim0]
  refine AuxNs893.A.aux_sym_3433 (aux_lem_14664 (δ := E (127 + 1) N) (fun _ => And.left) fun p aux_sym_861 aux_sym_1632 => ?_) (aux_le_lem_461 (m := 0) aux_sym_8744 bN hN.le)
  have aux_sym_8799 : ∀ μ ∈ V, aux_sym_178 e τ μ ∈ aux_sym_2832.aux_sym_179 𝔥 (aux_sym_178 e τ μ₀) := fun μ u => hw.ge ⟨μ, (v2.le u).1, rfl⟩
  have aux_sym_6762 : ∀ {w} {P : MvPolynomial (aux_sym_3063 (g + g') (r + 0) M) ℂ}, AuxNs781 univ w P → Le 99 (E 127 N) w → AuxNs781 univ (E (127 + 1) N) P :=
    fun u l => ⟨u.1.imp fun _ z => ⟨z.1.trans (aux_sym_3620.aux_sym_302 bN l), z.2⟩, u.2⟩
  by_cases pS : p ∈ aux_sym_9078.aux_sym_1032 (aux_sym_2832.aux_sym_5353 _ _ M) (aux_sym_2832.aux_sym_179 𝔥 (aux_sym_178 e τ μ₀)); swap
  · obtain ⟨P, u, v⟩ : ∃ P ∈ 𝒢, eval (co M p) P ≠ 0 := by_contra fun z => pS (g2.ge ⟨aux_sym_861, fun P u => by_contra fun v => z ⟨P, u, v⟩⟩)
    exact ⟨P, aux_sym_6762 (g1 P u) (aux_sym_1102 _), v, fun _ ⟨_, μ, s, t⟩ => (aux_sym_874 (g1 P u) t).2 ((g2.le (h_step_35127 (aux_sym_8799 μ s))).2 P u)⟩
  obtain ⟨_, h, t⟩ := on p pS
  obtain ⟨μ₁, u₁, rfl⟩ := hw.le h
  obtain ⟨f, f1, f2⟩ : ∃ f ∈ 𝒱, f μ₁ ≠ 0 := by_contra fun z => aux_sym_1632 ⟨aux_sym_861, μ₁, v2.ge ⟨u₁, fun f u => by_contra fun v => z ⟨f, u, v⟩⟩, t⟩
  have aux_sym_7098 := sr n D μ₀ h₀ g r B 𝔲 e R aux_sym_3644
  obtain ⟨k, u, aux_sym_5270, aux_sym_5336, aux_sym_5420, hb, u0, aux_sym_10895⟩ := aux_sym_9054 n D μ₀ h₀ g r B 𝔲 e M _ _ _ Γ _ _ _ _ 𝒥 (bN.E _) a1 (a2.trans aux_sym_8407) (aux_sym_7167.trans aux_sym_8407)
    ⟨aux_sym_7098.1.trans aux_sym_5404, aux_sym_7098.2.1.trans aux_sym_5404, fun _ _ _ => (aux_sym_7098.2.2.1 _ _ _).imp (·.trans aux_sym_5404) (·.trans aux_sym_5404), fun t v A z w i =>
      (aux_sym_7098.2.2.2 t v A z w i).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 aux_sym_5404) z)⟩ fs
    ⟨sc.aux_sym_5811, sc.law, sc.low, fun y v => (sc.aux_sym_554 y v).imp fun _ z => ⟨z.1.trans aux_sym_8407, z.2⟩⟩
    (fun γ v => ⟨lb.1.1 γ v, let ⟨β, b, δ, δ', b', t, z⟩ := lb.2 γ v; ⟨β, b, δ, ⟨δ', b', t⟩, z⟩⟩)
    (fun μ v μ' v' z => (mp.sep μ v μ' v').1 (by rwa [eL μ v, eL μ' v', aux_iff_lem_120 i])) δ f (v1 f1) μ₁ u₁ f2
  choose! ψ aux_sym_11010 aux_sym_7854 using fun z (h : z ∈ aux_sym_2832.aux_sym_179 𝔥 (aux_sym_178 e τ μ₀)) => hw.le h
  have tr : ∀ z ∈ aux_sym_2832.aux_sym_179 𝔥 (aux_sym_178 e τ μ₀), _ := fun z h => And.intro (mem_image_of_mem e.σ (aux_sym_11010 z h)) ((congrArg (co M) (aux_sym_7854 z h)).symm.trans
    (eL _ (aux_sym_11010 z h)))
  have aux_sym_2519 : ∀ μ ∈ AuxNs1671.aux_sym_94 D μ₀, u (e.σ (ψ (aux_sym_178 e τ μ))) = u (e.σ μ) := fun μ v =>
    have w := tr _ (hw.ge ⟨μ, v, rfl⟩)
    (hb.1 _ ⟨μ, v, rfl⟩ _ w.1 1 ((i (w.2.symm.trans (eL μ v))).trans (one_smul _ _).symm)).trans (by rw [one_pow, one_mul])
  obtain ⟨_, T, d₀, _, -, aux_sym_6784, -, hT⟩ := x.aux_sym_4794 B.D
  obtain ⟨aux_sym_5171, _, _, c1, -, -, c2⟩ := aux_sym_7649 _ _ _ _ _ c B.D.mem
  have eT := fun y v => (hT y v).2.2.2.2.2 _ (c2 _ _ (aux_sym_4565 y v)).1
  obtain ⟨P, aux_sym_918, aux_sym_3199, aux_sym_7320⟩ := aux_lem_21012 x.base aux_sym_7690 l1 aux_sym_10224 sep aux_sym_2344 ad fb aux_sym_5270 (fun ι _ Φ v aux_sym_1240 ev => by
    let sh := aux_sym_2832.aux_sym_6586 g r g' 0
    have e1 : ∀ z ∈ aux_sym_2832.aux_sym_179 𝔥 (aux_sym_178 e τ μ₀), ∀ s t, z (sh s) (sh t) = fromBlocks (e.σ (ψ z)).1 0 0 (τ (e.σ (ψ z)).2) s t := fun z h s t => by
      conv_lhs => rw [← aux_sym_7854 z h]
      exact congrArg₂ _ (sh.symm_apply_apply s) (sh.symm_apply_apply t)
    have e2 : ∀ z ∈ aux_sym_2832.aux_sym_179 𝔥 (aux_sym_178 e τ μ₀), (of fun s t => z (sh (.inr s)) (sh (.inr t))) = τ (e.σ (ψ z)).2 := fun z h =>
      Matrix.ext fun s t => e1 z h (.inr s) (.inr t)
    have aux_sym_7331 := fun z h => (aux_sym_1718 _ (aux_sym_11010 z h)).2
    have aux_sym_2081 : AnalyticAt ℂ (fun v => aux_sym_5171 (of fun s t => Φ v (sh (.inr s)) (sh (.inr t)))) v := by
      obtain ⟨O, aux_sym_9003, aux_sym_6212, aux_sym_2337⟩ := eventually_nhds_iff.1 (ev.and (AnalyticAt.pi fun s => AnalyticAt.pi fun t =>
        aux_sym_1240 (sh (.inr s)) (sh (.inr t))).eventually_analyticAt)
      exact AnalyticAt.pi fun s => AnalyticAt.pi fun t => aux_sym_2832.aux_sym_5475.Q.complex_lem_373 _ O aux_sym_6212 ((c1 s t).comp (fun w y =>
        (aux_sym_9003 w y).2.differentiableAt.differentiableWithinAt) fun w y => (e2 _ (aux_sym_9003 w y).1).symm.subst (motive := (· ∈ aux_sym_9078.aux_sym_108 c.aux_sym_260))
          (aux_sym_4565 _ (aux_sym_7331 _ (aux_sym_9003 w y).1)).1) v aux_sym_2337
    refine aux_sym_5420 ι (fun v => e.σ (ψ (Φ v))) v (analyticAt_pi_iff.2 (Sum.rec (fun s => (aux_sym_1240 (sh (.inl s.1)) (sh (.inl s.2))).congr
      (ev.mono fun w y => e1 _ y (.inl s.1) (.inl s.2))) (analyticAt_pi_iff.1 ((((aux_sym_6784 _).2 ?_).comp aux_sym_2081).congr
        (g := fun v => B.D.co B.D.y₀ (e.σ (ψ (Φ v))).2) (ev.mono fun w y =>
          (congrArg (fun z => T (aux_sym_5171 z)) (e2 _ y)).trans (eT _ (aux_sym_7331 _ y)).1))))) (ev.mono fun w y => (tr _ y).1)
    exact (eT _ (aux_sym_7331 _ ev.self_of_nhds)).2.elim fun _ z => ((congrArg (fun z => d₀ (aux_sym_5171 z)) (e2 _ ev.self_of_nhds)).trans z.2.2).trans_ne z.1)
    (of_complex_lem_713 i tr hb) h ((aux_sym_2519 _ u₁).trans_ne u0)
  have aux_sym_5555 : k ≤ E 127 N := aux_sym_5336.trans (aux_sym_3620.up ((aux_sym_3620.aux_le_lem_7464 1 (aux_sym_3620.aux_sym_302 (k := 1 + 95) bN (Le.add (.aux_decl_256 (aux_sym_3620.aux_sym_8093 _ (by omega)))
    (.aux_decl_256 le_rfl)))).trans_eq (aux_sym_3620.aux_eq_lem_9873 _ _ _)))
  exact ⟨P, aux_sym_6762 aux_sym_918 ((Le.pow (Le.add (aux_sym_1102 _) .aux_sym_373) (h_step_24209 _)).mul (.aux_decl_256 aux_sym_5555)), mt (aux_sym_874 aux_sym_918 t).1 aux_sym_3199, fun _ ⟨_, μ, s, t⟩ =>
    (aux_sym_874 aux_sym_918 t).2 (aux_sym_7320 _ (aux_sym_8799 μ s) ((aux_sym_2519 μ (v2.le s).1).trans (aux_sym_10895 μ (v2.le s).1 ((v2.le s).2 f f1))))⟩
end AuxNs5875.AuxNs399.MvpolyMatrixNs25
