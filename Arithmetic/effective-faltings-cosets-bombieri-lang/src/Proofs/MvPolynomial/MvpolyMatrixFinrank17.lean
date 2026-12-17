import Proofs.MvPolynomial.MvpolyMatrixSubmodule42
import Proofs.MvPolynomial.MvpolyPolyMatrix90
import Proofs.Galois.GaloisIntermediateFieldNumberFieldEq11
import Proofs.Matrix.MatrixLinearMapComplexNeZero2
import Proofs.MvPolynomial.MvpolyMatrixLinearMapEq14

section

open aux_sym_4781.AuxNs125 aux_sym_4781.AuxNs5192
namespace aux_sym_4781.AuxNs3047

open Filter Topology Asymptotics Metric MvPolynomial
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] {r : ℕ}

noncomputable def complexOptionSumDef_3 (d : ℕ) (β : Option (Fin r) → Fin (d + 1)) (τ : Fin r →
    ℂ) (y : Fin 2 → ℂ)
    (b : ℂ) : ℂ :=
  (∏ i, τ i ^ (β (some i)).1) * b ^ (r * d - ∑ i, (β (some i)).1) *
    (y 1 ^ (β none).1 * y 0 ^ (d - β none))

theorem eq_of_complex_option_lem (d : ℕ) (β : Option (Fin r) → Fin (d + 1)) (τ : Fin r → ℂ) (y : Fin 2 →
    ℂ)
    (b c : ℂ) : complexOptionSumDef_3 d β (b • τ) (c • y) b = b ^ (r * d) * c ^ d * complexOptionSumDef_3 d β τ y
      1 := by
  obtain ⟨k, hk⟩ : ∃ k, r * d = ∑ i, (β (some i)).1 + k := Nat.exists_eq_add_of_le (by
    simpa using Finset.sum_le_card_nsmul Finset.univ _ d fun i _ =>
      Nat.lt_succ_iff.1 (β (some i)).2)
  obtain ⟨l, hl⟩ : ∃ l, d = β none + l := Nat.exists_eq_add_of_le (by omega)
  simp only [complexOptionSumDef_3, Pi.smul_apply, smul_eq_mul, hk, Nat.add_sub_cancel_left,
    Nat.sub_eq_of_eq_add' hl, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [show c ^ d = c ^ (β none + l) from congrArg _ hl]
  ring

omit [FiniteDimensional ℂ E] in
theorem complex_deriv_mem_of_finset_lem_8 {V : Set E} {f : Fin r → E → ℂ} (s : Finset (Fin r))
    (h : ∀ i, DifferentiableOn ℂ (f i) V) : DifferentiableOn ℂ (fun z => ∏ i ∈ s, f i z) V := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simpa only [Finset.prod_insert hi] using (h i).fun_mul ih

omit [FiniteDimensional ℂ E] in
@[fun_prop]
theorem complex_deriv_of_option_lem_4 {V : Set E} {τ : E → Fin r → ℂ} {y : E → Fin 2 →
    ℂ} {b : E → ℂ} (d : ℕ)
    (β : Option (Fin r) → Fin (d + 1)) (hτ : DifferentiableOn ℂ τ V) (hy : DifferentiableOn ℂ y V)
    (hb : DifferentiableOn ℂ b V) :
      DifferentiableOn ℂ (fun z => complexOptionSumDef_3 d β (τ z) (y z) (b z)) V :=
  ((complex_deriv_mem_of_finset_lem_8 _ fun i => (differentiableOn_pi.1 hτ i).pow _).mul
    (hb.pow _)).mul (((differentiableOn_pi.1 hy 1).pow _).mul ((differentiableOn_pi.1 hy 0).pow _))

variable {A D : Set E} {Λ : Set E} {τ : E → Fin r → ℂ} {y : E → Fin 2 → ℂ}

structure AuxNs2479 (A D Λ : Set E) (τ : E → Fin r → ℂ) (y : E → Fin 2 → ℂ) : Prop where
  aux_sym_10587 : IsOpen A
  aux_sym_1588 : IsCompact D
  aux_sym_3552 : DifferentiableOn ℂ τ A
  aux_sym_8322 : Differentiable ℂ y
  aux_sym_5928 : ∀ z, ∃ l ∈ Λ, z - l ∈ D
  aux_sym_5201 : ∀ l ∈ Λ, ∃ c : E → ℂ, Continuous c ∧ ∀ z, (z + l ∈ A ↔ z ∈ A) ∧ τ (z + l) = τ z ∧
    y (z + l) = c z • y z
  loc : ∀ x, ∃ (V : Set E) (b : E → ℂ) (p : E → Fin r → ℂ), IsOpen V ∧ x ∈ V ∧
    DifferentiableOn ℂ b V ∧ DifferentiableOn ℂ p V ∧ (∀ z ∈ V, ∃ᶠ w in 𝓝 z, b w ≠ 0) ∧
    ∀ z ∈ V, b z ≠ 0 → z ∈ A ∧ p z = b z • τ z

noncomputable def complexOptionSumDef_2 (τ : E → Fin r → ℂ) (y : E → Fin 2 →
    ℂ) (d : ℕ) (c : (Option (Fin r) → Fin (d + 1)) → ℂ) (z : E) : ℂ :=
  ∑ β, c β * complexOptionSumDef_3 d β (τ z) (y z) 1

theorem AuxNs2479.nhds_compact_le_lem (h : AuxNs2479 A D Λ τ y) :
    ∃ K, IsCompact K ∧ K ⊆ A ∧ ∀ z ∈ A, ∃ N ∈ 𝓝 z, ∃ C : ℝ,
    ∀ d c, ∀ z ∈ N, ∃ w ∈ K,
      ‖complexOptionSumDef_2 τ y d c z‖ ≤ C ^ d * ‖complexOptionSumDef_2 τ y d c w‖ := by
  choose V b p aux_sym_9435 aux_sym_5670 aux_sym_8407 p1 aux_sym_6691 aux_sym_5404 using h.loc
  choose K N K1 aux_sym_10678 K2 aux_sym_5953 using fun x => complex_deriv_ne_zero_of_frequently_lem (aux_sym_9435 x) (aux_sym_5670 x) (aux_sym_8407 x)
    (aux_sym_6691 x x (aux_sym_5670 x))
  obtain ⟨T, -, hT⟩ := h.aux_sym_1588.elim_nhds_subcover (fun x => interior (N x) ∩ V x) fun x _ =>
    inter_mem (interior_mem_nhds.2 (aux_sym_10678 x)) ((aux_sym_9435 x).mem_nhds (aux_sym_5670 x))
  refine ⟨⋃ x ∈ T, K x, T.isCompact_biUnion fun x _ => K1 x, Set.iUnion₂_subset fun x _ w hw =>
    (aux_sym_5404 x w (K2 x w hw).1 (K2 x w hw).2).1, fun z hz => ?_⟩
  obtain ⟨l, l1, aux_sym_1247⟩ := h.aux_sym_5928 z
  obtain ⟨γ, h_step_37974, h_step_44019⟩ := h.aux_sym_5201 l l1
  obtain ⟨x, x1, aux_sym_9368⟩ := Set.mem_iUnion₂.1 (hT aux_sym_1247)
  obtain ⟨K', N', aux_sym_5336, n1, aux_sym_5555, aux_sym_3657⟩ :=
    complex_deriv_ne_zero_of_frequently_lem ((isOpen_interior.inter (aux_sym_9435 x)).inter h.aux_sym_10587)
    ⟨aux_sym_9368, (h_step_44019 _).1.1 (by simpa using hz)⟩ ((aux_sym_8407 x).mono fun _ h => h.1.2) (aux_sym_6691 x _ aux_sym_9368.2)
  obtain ⟨M, hM⟩ := (K1 x).exists_bound_of_continuousOn
    ((aux_sym_8407 x).continuousOn.mono fun w hw => (K2 x w hw).1)
  obtain ⟨M', hM'⟩ := aux_sym_5336.exists_bound_of_continuousOn (((aux_sym_8407 x).continuousOn.mono
    fun w hw => (aux_sym_5555 w hw).1.1.2).inv₀ fun w hw => (aux_sym_5555 w hw).2)
  have t : Tendsto (· - l) (𝓝 z) (𝓝 (z - l)) := (continuous_sub_right l).tendsto z
  refine ⟨_, t (inter_mem n1 (h_step_37974.norm.continuousAt.eventually (gt_mem_nhds (lt_add_one _)))),
    (‖γ (z - l)‖ + 1) * (M' * M) ^ r, fun d c z' hz' => ?_⟩
  have aux_sym_3552 := h.aux_sym_3552
  have dp := p1 x
  have aux_sym_8322 := h.aux_sym_8322
  have aux_sym_3338 := aux_sym_8407 x
  obtain ⟨w, aux_sym_3055, aux_sym_2416⟩ := aux_sym_3657 (complexOptionSumDef_2 τ y d c) (DifferentiableOn.mono (by
    unfold complexOptionSumDef_2
    fun_prop) Set.inter_subset_right) _ hz'.1
  obtain ⟨w', aux_sym_9490, aux_sym_4648⟩ := aux_sym_5953 x (fun z => ∑ β, c β * complexOptionSumDef_3 d β (p x z) (y z) (b x z)) (by
    fun_prop) w (interior_subset (aux_sym_5555 w aux_sym_3055).1.1.1)
  have e : ∀ w ∈ V x, b x w ≠ 0 → ∑ β, c β * complexOptionSumDef_3 d β (p x w) (y w) (b x w) =
      b x w ^ (r * d) * complexOptionSumDef_2 τ y d c w := fun w a a' => by
    rw [(aux_sym_5404 x w a a').2, complexOptionSumDef_2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun β _ => ?_
    have := eq_of_complex_option_lem d β (τ w) (y w) (b x w) 1
    rw [one_smul] at this
    rw [this]
    ring
  have e' : complexOptionSumDef_2 τ y d c z' = γ (z' - l) ^ d * complexOptionSumDef_2 τ y d c (z' - l) := by
    rw [complexOptionSumDef_2, complexOptionSumDef_2, Finset.mul_sum, ← sub_add_cancel z' l, (h_step_44019 _).2.1,
      (h_step_44019 _).2.2, add_sub_cancel_right]
    refine Finset.sum_congr rfl fun β _ => ?_
    have := eq_of_complex_option_lem d β (τ (z' - l)) (y (z' - l)) 1 (γ (z' - l))
    rw [one_smul] at this
    rw [this]
    ring
  refine ⟨w', Set.mem_biUnion x1 aux_sym_9490, ?_⟩
  rw [e w (aux_sym_5555 w aux_sym_3055).1.1.2 (aux_sym_5555 w aux_sym_3055).2, e w' (K2 x w' aux_sym_9490).1 (K2 x w' aux_sym_9490).2, norm_mul, norm_mul,
    norm_pow, norm_pow, ← le_inv_mul_iff₀ (pow_pos (norm_pos_iff.2 (aux_sym_5555 w aux_sym_3055).2) _), ← inv_pow,
    ← norm_inv] at aux_sym_4648
  have a1 := hM w' aux_sym_9490
  have a2 : ‖(b x w)⁻¹‖ ≤ M' := hM' w aux_sym_3055
  have a3 : ‖γ (z' - l)‖ ≤ ‖γ (z - l)‖ + 1 := le_of_lt hz'.2
  have aux_sym_6438 := (norm_nonneg _).trans a2
  rw [e', norm_mul, norm_pow, mul_pow, ← pow_mul, mul_pow, mul_assoc, mul_assoc]
  exact mul_le_mul (by gcongr) (aux_sym_2416.trans (aux_sym_4648.trans (by gcongr))) (norm_nonneg _) (by positivity)

theorem AuxNs2479.nhds_norm_eq_zero_lem (h : AuxNs2479 A D Λ τ y) :
    ∃ (S : Finset E) (L : ℕ), ↑S ⊆ A ∧ ∀ d c,
    (∀ a ∈ S, (fun w => complexOptionSumDef_2 τ y d c (a + w)) =O[𝓝 0] fun w => ‖w‖ ^ (L * d + 1)) →
      ∀ z ∈ A, complexOptionSumDef_2 τ y d c z = 0 := by
  have := FiniteDimensional.proper ℂ E
  obtain ⟨K, aux_sym_5336, aux_sym_5555, aux_sym_3657⟩ := h.nhds_compact_le_lem
  obtain ⟨δ, δ0, hδ⟩ := aux_sym_5336.exists_cthickening_subset_open h.aux_sym_10587 aux_sym_5555
  obtain ⟨S, a1, a2, a3⟩ := aux_sym_5336.finite_cover_balls (half_pos δ0)
  obtain ⟨L, hL⟩ : ∃ L : ℕ, ∀ d c, ∀ z ∈ cthickening δ K, ∃ w ∈ K,
      ‖complexOptionSumDef_2 τ y d c z‖ ≤ 2 ^ (L * d) * ‖complexOptionSumDef_2 τ y d c w‖ := by
    choose! N aux_sym_10678 C hC using aux_sym_3657
    obtain ⟨T, t1, t2⟩ := (aux_sym_5336.cthickening (r := δ)).elim_nhds_subcover N fun x hx => aux_sym_10678 x (hδ hx)
    obtain ⟨L, hL⟩ := pow_unbounded_of_one_lt (∑ x ∈ T, |C x|) (one_lt_two (α := ℝ))
    refine ⟨L, fun d c z hz => ?_⟩
    obtain ⟨x, x1, aux_sym_9368⟩ := Set.mem_iUnion₂.1 (t2 hz)
    refine (hC x (hδ (t1 x x1)) d c z aux_sym_9368).imp fun w hw => ⟨hw.1, hw.2.trans
      (mul_le_mul_of_nonneg_right ((le_abs_self _).trans ?_) (norm_nonneg _))⟩
    rw [abs_pow, pow_mul]
    exact pow_le_pow_left₀ (abs_nonneg _) ((Finset.single_le_sum (f := fun x => |C x|)
      (fun _ _ => abs_nonneg _) x1).trans hL.le) d
  refine ⟨a2.toFinset, L, by simpa using a1.trans aux_sym_5555, fun d c hH u hu => ?_⟩
  obtain ⟨N, n1, C, hC⟩ := aux_sym_3657 u hu
  obtain ⟨k, hk, e⟩ := hC d c u (mem_of_mem_nhds n1)
  have aux_sym_3724 : DifferentiableOn ℂ (complexOptionSumDef_2 τ y d c) A := by
    have aux_sym_3552 := h.aux_sym_3552
    have aux_sym_8322 := h.aux_sym_8322
    unfold complexOptionSumDef_2
    fun_prop
  replace hL := hL d c
  clear hC
  generalize complexOptionSumDef_2 τ y d c = g at *
  generalize L * d = n at *
  obtain ⟨z, aux_sym_7014, aux_sym_619⟩ := aux_sym_5336.exists_isMaxOn ⟨k, hk⟩ (aux_sym_3724.continuousOn.mono aux_sym_5555).norm
  obtain ⟨a, ha, hz⟩ := Set.mem_iUnion₂.1 (a3 aux_sym_7014)
  have sub : ball a δ ⊆ cthickening δ K :=
    ball_subset_closedBall.trans (closedBall_subset_cthickening (a1 ha) δ)
  have H' : g =O[𝓝 a] fun w => ‖w - a‖ ^ (n + 1) := by
    have := (hH a (a2.mem_toFinset.2 ha)).comp_tendsto
      (k := fun w => w - a) (l' := 𝓝 a) (tendsto_sub_nhds_zero_iff.2 tendsto_id)
    simpa [Function.comp_def] using this
  have aux_sym_6713 : g a = 0 := by
    obtain ⟨C, hC⟩ := H'.bound
    simpa using hC.self_of_nhds
  have S := Complex.dist_le_mul_div_pow_of_mapsTo_ball_of_isLittleO (f := g)
    (R₂ := 2 ^ n * ‖g z‖) (n := n) (aux_sym_3724.mono (sub.trans hδ))
    (fun w hw => by
      obtain ⟨k, hk, e⟩ := hL w (sub hw)
      rw [aux_sym_6713, mem_closedBall_zero_iff]
      exact e.trans (mul_le_mul_of_nonneg_left (aux_sym_619 hk) (by positivity)))
    (by
      simp only [aux_sym_6713, sub_zero]
      exact H'.trans_isLittleO ((isLittleO_pow_pow n.lt_succ_self).comp_tendsto
        (tendsto_norm_sub_self a)))
    (ball_subset_ball (half_le_self δ0.le) hz)
  have d' : dist z a / δ ≤ 1 / 2 := by
    rw [div_le_iff₀ δ0]
    linarith [mem_ball.1 hz]
  rw [aux_sym_6713, dist_zero_right] at S
  replace S := S.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) d' _)
    (by positivity))
  rw [pow_succ, mul_right_comm, ← mul_assoc, ← mul_pow] at S
  norm_num at S
  have : ‖g k‖ ≤ ‖g z‖ := aux_sym_619 hk
  rw [norm_le_zero_iff.1 (by linarith : ‖g k‖ ≤ 0), norm_zero, mul_zero] at e
  exact norm_le_zero_iff.1 e

theorem AuxNs2479.mvpoly_complex_ne_zero_of_finrank_lem_2 (h : AuxNs2479 A D Λ τ y)
    (h2 : Module.finrank ℂ E = r) :
    ∃ Q : MvPolynomial (Option (Fin r)) ℂ, Q ≠ 0 ∧ ∀ z ∈ A, y z 0 ≠ 0 →
      eval (fun o => o.elim (y z 1 / y z 0) (τ z)) Q = 0 := by
  classical
  obtain ⟨S, L, hS, hH⟩ := h.nhds_norm_eq_zero_lem
  obtain ⟨k, hk⟩ : ∃ k, S.card * (L + 1) ^ r = k := ⟨_, rfl⟩
  choose B hB using fun a : S => finrank_complex_eq_zero_of_analytic_lem (fun β x =>
    complexOptionSumDef_3 k β (τ x) (y x) 1) (a := a)
    (fun β => complex_of_deriv_lem_6 h.aux_sym_10587 (by
      have aux_sym_3552 := h.aux_sym_3552
      have aux_sym_8322 := h.aux_sym_8322
      fun_prop) _ (hS a.2)) (L * k + 1)
  let T : Matrix (S × (Fin (Module.finrank ℂ E) → Fin (L * k + 1))) (Option (Fin r) →
    Fin (k + 1)) ℂ :=
    fun x β => B x.1 x.2 β
  obtain ⟨c, c1, c0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (T.mulVecLin.ker_ne_bot_of_finrank_lt (by
      simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_coe,
        Fintype.card_fin, Fintype.card_fun, h2, Fintype.card_option]
      calc _ ≤ S.card * ((L + 1) * (k + 1)) ^ r := by
            gcongr
            nlinarith [Nat.zero_le L, Nat.zero_le k]
        _ = k * (k + 1) ^ r := by rw [mul_pow, ← mul_assoc, hk]
        _ < _ := by
            rw [pow_succ' _ r]
            exact Nat.mul_lt_mul_of_pos_right k.lt_succ_self (by positivity)))
  let e : (Option (Fin r) → Fin (k + 1)) → Option (Fin r) →₀ ℕ :=
    fun β => Finsupp.equivFunOnFinite.symm fun j => (β j).1
  have aux_sym_1143 : Function.Injective e := fun β β' z => funext fun j =>
    Fin.ext (congrFun (Finsupp.equivFunOnFinite.symm.injective z) j)
  refine ⟨∑ β, monomial (e β) (c β), fun z => c0 (funext fun β => ?_), fun u hu aux_sym_3129 => ?_⟩
  · simpa [coeff_sum, coeff_monomial, aux_sym_1143.eq_iff] using congrArg (fun q : MvPolynomial _ _ =>
      q.coeff (e β)) z
  have := hH k c (fun a ha => hB ⟨a, ha⟩ c fun α => (Finset.sum_congr rfl fun β _ =>
    mul_comm _ _).trans
    (congrFun (LinearMap.mem_ker.1 c1) (⟨a, ha⟩, α))) u hu
  refine mul_left_cancel₀ (pow_ne_zero k aux_sym_3129) ?_
  rw [mul_zero, ← this, complexOptionSumDef_2, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun β _ => ?_
  simp only [eval_monomial, Finsupp.prod_fintype, e, complexOptionSumDef_3, pow_zero, implies_true,
    Fintype.prod_option,
    Finsupp.equivFunOnFinite_symm_apply_apply, Option.elim, one_pow,
    div_pow, pow_sub₀ _ aux_sym_3129 (Nat.lt_succ_iff.1 (β none).2)]
  field_simp

end aux_sym_4781.AuxNs3047

end

section

open aux_sym_4781.AuxNs6036 aux_sym_4781.AuxNs92 aux_sym_4781.AuxNs5210
namespace aux_sym_4781.AuxNs3047

open CategoryTheory AlgebraicGeometry Matrix Filter Topology
variable {g : ℕ} {I : Type} [Fintype I] {Λ : AddSubgroup (Fin g → ℂ)}
  {R : Set (Fin g → ℂ) → ((Fin g → ℂ) → I → ℂ) → Prop} {Ω H N : Matrix (Fin g) (Fin g) ℂ}
  {s : Matrix (Fin g) (Fin g) ℤ} {M : intermediateFieldDef_80} {e : auxDef_6726 →+* ℂ} {B : AuxNs4790 M}
    {w : B.X ⟶ B.X}
  {j : auxDef_5114 (Fin g) →+ AuxNs5425 B (e.comp (algebraMap M auxDef_6726))} {σ : RingAut ℂ}

theorem aux_iff_lem_1042 {x : auxDef_5114 (Fin g)} :
    x ∈ auxDef_12532 g ↔ ∃ l, x = aux_sym_1429 l := by
  refine ⟨fun h => ?_, fun ⟨l, h⟩ => AddSubgroup.subset_closure ⟨l, h.symm⟩⟩
  induction h using AddSubgroup.closure_induction with
  | mem x h => exact h.imp fun _ => Eq.symm
  | zero => exact ⟨0, by ext <;> simp [aux_sym_1429]⟩
  | add x y _ _ a b =>
    obtain ⟨l, rfl⟩ := a
    obtain ⟨m, rfl⟩ := b
    exact ⟨l + m, by ext <;> simp [aux_sym_1429]⟩
  | neg x _ a =>
    obtain ⟨l, rfl⟩ := a
    exact ⟨-l, by ext <;> simp [aux_sym_1429]⟩

def auxDef_108 (g : ℕ) : auxDef_12653 (Fin g) →+ auxDef_5114 (Fin g) :=
  AddMonoidHom.mk' aux_sym_10426 fun a b => by ext <;> simp [aux_sym_10426]

theorem aux_iff_lem_647 {n : ℕ} {a : auxDef_12653 (Fin g)} :
    n • aux_sym_10426 a ∈ auxDef_12532 g ↔ n • a ∈ auxDef_6338 _ := by
  rw [aux_iff_lem_353, ← aux_iff_lem_1042]
  exact iff_of_eq (congrArg _ (map_nsmul (auxDef_108 g) n a).symm)

theorem aux_iff_lem_853 {a : auxDef_12653 (Fin g)} :
    aux_sym_10426 a ∈ auxDef_12532 g ↔ a ∈ auxDef_6338 _ := by
      simpa using aux_iff_lem_647 (n := 1)

theorem aux_eq_lem_4794 {n : ℕ} (hn : n ≠ 0) {x : auxDef_5114 (Fin g)}
    (h : n • x ∈ auxDef_12532 g) : ∃ a, aux_sym_10426 a = x := by
  obtain ⟨l, hl⟩ := aux_iff_lem_1042.1 h
  exact aux_eq_lem_14696 ⟨n, l, hn, by rw [Nat.cast_smul_eq_nsmul, hl]⟩

theorem linear_map_eq_lem_19 {U : auxDef_5114 (Fin g) →ₗ[ℝ] auxDef_5114
    (Fin g)} (h : ∀ l ∈ auxDef_12532 g, U l ∈ auxDef_12532 g) :
    ∃ U' : auxDef_12653 (Fin g) →ₗ[ℚ] auxDef_12653 (Fin g),
      (∀ a, aux_sym_10426 (U' a) = U (aux_sym_10426 a)) ∧ ∀ l ∈ auxDef_6338 _,
      U' l ∈ auxDef_6338 _ := by
  choose f hf using fun a : auxDef_12653 (Fin g) => show ∃ b, auxDef_108 g b = U (auxDef_108 g a) by
    obtain ⟨m, m0, hm⟩ := aux_ne_zero_lem_182 a
    exact aux_eq_lem_4794 m0 (map_nsmul U m _ ▸ h _
      (aux_iff_lem_647.2 hm))
  refine ⟨(AddMonoidHom.mk' f fun a b => aux_injective_lem_33 (show auxDef_108 g _ = auxDef_108 g _ by
    simp only [map_add, hf])).toRatLinearMap, hf, fun l hl => aux_iff_lem_853.1 ?_⟩
  exact (congrArg (· ∈ auxDef_12532 g) (hf l)).mpr (h _ (aux_iff_lem_853.2 hl))

theorem eq_of_linear_map_lem_50 (h : AuxNs628 Ω) {n : ℕ} (hn : n ≠ 0)
    {U : auxDef_12653 (Fin g) →ₗ[ℚ] auxDef_12653 (Fin g)}
    (hU : ∀ a, (2 * n ^ 2) • a ∈ auxDef_6338 _ → U a - a ∈ auxDef_6338 _)
      {a : auxDef_12653 (Fin g)} (ha : n • a ∈ auxDef_6338 _) :
    matrixComplexDef_110 Ω (aux_sym_10426 (U a)) = matrixComplexDef_110 Ω (aux_sym_10426 a) := by
  have n0 : ((2 * n : ℕ) : ℚ) ≠ 0 := by positivity
  obtain ⟨b, rfl⟩ : ∃ b, a = (2 * n) • b := ⟨((2 * n : ℕ) : ℚ)⁻¹ • a, by
    rw [← Nat.cast_smul_eq_nsmul ℚ, smul_inv_smul₀ n0]⟩
  have hμ := hU b (by rwa [smul_smul, show n * (2 * n) = 2 * n ^ 2 by ring] at ha)
  obtain ⟨s, t, e1, e2⟩ := aux_eq_lem_5918 ha hμ
  have := (aux_lem_9821 h one_ne_zero).aux_sym_5201 ((2 * n) • b) _ (nsmul_mem hμ (2 * n))
  rw [smul_sub, add_sub_cancel, ← smul_sub, ← map_nsmul] at this
  rw [this]
  generalize (2 * n) • b = a at e1
  generalize U b - b = l at e1 e2
  have : ((2 * n) • l).1 ⬝ᵥ ((2 * n) • l).2 + auxDef_2073 a ((2 * n) • l) = 2 *
    (2 * n ^ 2 * t + s) := by
    rw [← e1, ← e2]
    simp only [auxDef_2073, Prod.smul_fst, Prod.smul_snd, smul_dotProduct, dotProduct_smul]
    simp only [nsmul_eq_mul]
    push_cast
    ring
  rw [this, eq_of_complex_lem_233 (t := 0) (2 * n ^ 2 * t + s) (by push_cast; ring), aux_eq_lem_15405, one_mul]

end aux_sym_4781.AuxNs3047

end

section

section
open aux_sym_4781.AuxNs6036 aux_sym_4781.AuxNs92 aux_sym_4781.AuxNs5210
namespace aux_sym_4781.AuxNs3047

open CategoryTheory AlgebraicGeometry Matrix Filter Topology
variable {g : ℕ} {I : Type} [Fintype I] {Λ : AddSubgroup (Fin g → ℂ)}
  {R : Set (Fin g → ℂ) → ((Fin g → ℂ) → I → ℂ) → Prop} {Ω H N : Matrix (Fin g) (Fin g) ℂ}
  {s : Matrix (Fin g) (Fin g) ℤ} {M : intermediateFieldDef_80} {e : auxDef_6726 →+* ℂ} {B : AuxNs4790 M}
    {w : B.X ⟶ B.X}
  {j : auxDef_5114 (Fin g) →+ AuxNs5425 B (e.comp (algebraMap M auxDef_6726))} {σ : RingAut ℂ}
section
variable {τ : RingAut ℂ} {a a' a'' b b' : auxDef_5114 (Fin g)} {n : ℕ}

theorem aux_iff_lem_1952 : a ∈ auxDef_12532 g ↔ ∃ l, aux_sym_1429 l = a :=
  (SetLike.ext_iff.1 (AddMonoidHom.mk' aux_sym_1429 fun _ _ =>
    aux_eq_lem_5877 _ _).range.closure_eq a :)

noncomputable def prodDef_8 (g : ℕ) := (Pi.basisFun ℝ (Fin g)).prod (Pi.basisFun ℝ (Fin g))

theorem aux_mem_lem_921 (i) : prodDef_8 g i ∈ auxDef_12532 g := by
  rcases i with i | i
  · exact aux_iff_lem_1952.2 ⟨(Pi.single i 1, 0), by
      rw [aux_eq_lem_3349]; ext j <;> simp [prodDef_8]⟩
  · exact aux_iff_lem_1952.2 ⟨(0, Pi.single i 1), by
      rw [aux_eq_lem_9271]; ext j <;> simp [prodDef_8]⟩

theorem aux_le_lem_4136 {G : AddSubgroup (auxDef_5114 (Fin g))} (h : ∀ i,
    prodDef_8 g i ∈ G) : auxDef_12532 g ≤ G := fun a ha => by
  obtain ⟨l, rfl⟩ := aux_iff_lem_1952.1 ha
  rw [← (prodDef_8 g).sum_repr (aux_sym_1429 l)]
  refine sum_mem fun i _ => ?_
  rcases i with i | i
  · simpa [prodDef_8, aux_sym_1429, Int.cast_smul_eq_zsmul] using zsmul_mem (h (.inl i)) (l.1 i)
  · simpa [prodDef_8, aux_sym_1429, Int.cast_smul_eq_zsmul] using zsmul_mem (h (.inr i)) (l.2 i)

theorem aux_iff_lem_1867 (hσ : ∀ z ∈ M, σ (e z) = e z) :
    ringHomAlgHomComplexDef_24 j σ a a' ↔ AuxNs5425.ringHomDef_94 B _ (ring_hom_alg_hom_eq_lem_42 hσ) (j a) = j a' :=
  ⟨fun k => AuxNs5425.ext k, fun k => congrArg AuxNs5425.schemeRingHomDef k⟩

noncomputable def linearMapDef_125 (g : ℕ) : LinearMap.BilinForm ℝ (auxDef_5114 (Fin g)) :=
  LinearMap.mk₂ ℝ (fun a b => 16 * auxDef_850 a b) (fun _ _ _ => by
    rw [aux_eq_lem_10640, mul_add])
    (fun _ _ _ => by rw [aux_eq_lem_8181, mul_left_comm, smul_eq_mul])
    (fun _ _ _ => by rw [aux_eq_lem_11614, mul_add])
    fun _ _ _ => by rw [aux_eq_lem_14144, mul_left_comm, smul_eq_mul]

variable {A A' : LinearMap.BilinForm ℝ (auxDef_5114 (Fin g))}

theorem aux_eq_lem_6334 {m : ℕ} (m0 : m ≠ 0)
    (k : ∀ i i', A (m • prodDef_8 g i) (m • prodDef_8 g i') = A' (m • prodDef_8 g i)
      (m • prodDef_8 g i')) : A = A' :=
  LinearMap.ext_basis (prodDef_8 g) (prodDef_8 g) fun i i' => by
    have := k i i'
    simp only [map_nsmul, LinearMap.smul_apply] at this
    exact nsmul_right_injective m0 (nsmul_right_injective m0 this)

end

end aux_sym_4781.AuxNs3047

end

section
open aux_sym_4781.AuxNs6036 aux_sym_4781.AuxNs92 aux_sym_4781.AuxNs5210
namespace aux_sym_4781.AuxNs3047

open CategoryTheory AlgebraicGeometry Matrix Filter Topology
variable {g : ℕ} {I : Type} [Fintype I] {Λ : AddSubgroup (Fin g → ℂ)}
  {R : Set (Fin g → ℂ) → ((Fin g → ℂ) → I → ℂ) → Prop} {Ω H N : Matrix (Fin g) (Fin g) ℂ}
  {s : Matrix (Fin g) (Fin g) ℤ} {M : intermediateFieldDef_80} {e : auxDef_6726 →+* ℂ} {B : AuxNs4790 M}
    {w : B.X ⟶ B.X}
  {j : auxDef_5114 (Fin g) →+ AuxNs5425 B (e.comp (algebraMap M auxDef_6726))} {σ : RingAut ℂ}

theorem aux_eq_lem_12370 {a : auxDef_5114 (Fin g)} (h : a ∈ auxDef_12532 g) :
    ∃ l, aux_sym_1429 l = a := by
  induction h using AddSubgroup.closure_induction with
  | mem x hx => exact hx
  | zero => exact ⟨0, aux_eq_zero_lem_1519⟩
  | add x y _ _ a b =>
    obtain ⟨l, rfl⟩ := a
    obtain ⟨l', rfl⟩ := b
    exact ⟨_, aux_eq_lem_5877 l l'⟩
  | neg x _ a =>
    obtain ⟨l, rfl⟩ := a
    exact ⟨-l, by ext <;> simp [aux_sym_1429]⟩

theorem of_complex_lem_344 (A : auxDef_5114 (Fin g) ≃L[ℝ] (Fin g → ℂ)) :
    submoduleComplexDef_20 ((auxDef_12532 g).map A.toLinearEquiv.toLinearMap.toAddMonoidHom) := by
  refine ⟨discreteTopology_of_isOpen_singleton_zero ?_, by_contra fun c => ?_⟩
  · convert (Metric.isOpen_ball (x := 0) (ε := 1)).preimage
      (A.symm.continuous.comp continuous_subtype_val) using 1
    ext ⟨_, a, ha, rfl⟩
    obtain ⟨l, rfl⟩ := aux_eq_lem_12370 ha
    have k : ∀ z : ℤ, ‖(z : ℝ)‖ < 1 → (z : ℝ) = 0 := fun z hz => by
      rw [Real.norm_eq_abs, ← Int.cast_abs, ← Int.cast_one, Int.cast_lt] at hz
      exact_mod_cast Int.abs_lt_one_iff.1 hz
    simp only [Set.mem_singleton_iff, Subtype.ext_iff, Set.mem_preimage, Function.comp,
      mem_ball_zero_iff]
    change A _ = 0 ↔ ‖A.symm (A _)‖ < 1
    rw [A.symm_apply_apply, A.map_eq_zero_iff]
    exact ⟨fun e => by simp [e], fun e => Prod.ext
      (funext fun i =>
        k _ (((norm_le_pi_norm (aux_sym_1429 l).1 i).trans (norm_fst_le _)).trans_lt e))
      (funext fun i =>
        k _ (((norm_le_pi_norm (aux_sym_1429 l).2 i).trans (norm_snd_le _)).trans_lt e))⟩
  · obtain ⟨f, aux_sym_1305, hf⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 c)
    have := eq_zero_of_linear_map_lem_4 (N := f ∘ₗ A.toLinearEquiv.toLinearMap) fun l =>
      hf (Submodule.subset_span ⟨_, AddSubgroup.subset_closure ⟨l, rfl⟩, rfl⟩)
    exact aux_sym_1305 (LinearMap.ext fun z => by simpa using LinearMap.congr_fun this (A.symm z))

theorem complex_continuous_eq_lem_6 (h : AuxNs628 Ω) {l : auxDef_5114 (Fin g)}
    (hl : l ∈ auxDef_12532 g) : ∃ c : (Fin g → ℂ) → ℂ, Continuous c ∧
    ∀ z, matrixComplexDef_132 4 Ω (z + matrixComplexDef_131 Ω l) = c z • matrixComplexDef_132 4 Ω z := by
  obtain ⟨l, rfl⟩ := aux_eq_lem_12370 hl
  obtain ⟨P, hP⟩ := h.complex_eq_lem_496
  refine ⟨fun z =>
    (complexExpDef_7 (((4 : ℕ) : ℂ) ^ 2 * (complexDef_592 (P.symm z + aux_sym_1429 l).1 ⬝ᵥ P
      (P.symm z + aux_sym_1429 l))))⁻¹ *
    (complexExpDef_7 (((4 : ℕ) : ℂ) ^ 2 * auxDef_850 (P.symm z) (aux_sym_1429 l)) *
      complexExpDef_7 (((4 : ℕ) : ℂ) ^ 2 * (complexDef_592 (P.symm z).1 ⬝ᵥ P (P.symm z)))), ?_, fun z => ?_⟩
  · have := complex_deriv_lem_52.continuous
    refine Continuous.mul (Continuous.inv₀ ?_ fun _ => ne_zero_of_complex_lem_14 _) ?_ <;>
      simp only [auxDef_850, complexDef_592, dotProduct] <;> fun_prop
  · obtain ⟨a, rfl⟩ := P.surjective z
    have := h.aux_eq_lem_14488 (m := 4) (by decide) a l
    rw [h.aux_eq_lem_5758,
      h.aux_eq_lem_5758, ← hP, map_add] at this
    simp only [P.symm_apply_apply]
    rw [mul_smul, mul_smul, ← this, ← hP, map_add, inv_smul_smul₀ (ne_zero_of_complex_lem_14 _)]

theorem of_complex_lem_576 {T J : Type} [AddCommGroup T] {x : T → J →
    ℂ} (h : MvpolyEvalProdStruct 2 x) (σ : RingAut ℂ) :
    MvpolyEvalProdStruct 2 fun a i => σ (x a i) := by
  refine ⟨fun a e => h.ne a (funext fun i => by simpa using congrFun e i), fun i i' l => ?_⟩
  obtain ⟨P, h1, h2⟩ := h.law i i' l
  refine ⟨P.map σ, fun d hd => h1 fun c => hd (by rw [MvPolynomial.coeff_map, c, map_zero]),
    fun a b => ?_⟩
  rw [← map_prod, ← map_mul, ← map_mul, ← h2, ← MvPolynomial.eval₂_eq_eval_map]
  refine Eq.trans ?_ (MvPolynomial.eval₂_comp (σ : ℂ →+* ℂ) _ P).symm
  congr 1
  funext s
  cases s <;> rfl

end aux_sym_4781.AuxNs3047

end

end
