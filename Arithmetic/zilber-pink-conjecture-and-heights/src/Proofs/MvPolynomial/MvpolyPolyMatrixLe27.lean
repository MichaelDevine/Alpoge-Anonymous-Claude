import Proofs.MvPolynomial.MvpolyPolyMatrix228

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace aux_sym_6671.aux_sym_2639.aux_sym_8648
open MvPolynomial hiding funext
open Matrix Complex aux_sym_6671.Z.AuxNs34 aux_sym_6671.aux_sym_2962.K
open aux_sym_6671.aux_sym_2902 (aux_sym_10111 aux_sym_3653 aux_lem_1067)
open aux_sym_6671.aux_sym_10665 (auxDef_10560)
open aux_sym_6671.aux_sym_10665.P (aux_sym_10662 aux_sym_324)
open aux_sym_6671.aux_sym_298 (AuxStruct68)
open aux_sym_6671.aux_sym_2962 (aux_sym_120)
open aux_sym_6671.W (AuxNs79)
open aux_sym_6671.H (aux_sym_192)
open aux_sym_9078.F (aux_sym_4243)
variable {D : AuxStruct54} {Γ : Subgroup (aux_sym_5527 D.n)} {M N w r Δ s : ℕ} {x y : aux_sym_3583 D.n ℝ} {U : aux_sym_5898 D.n} {z : aux_sym_3583 D.n ℝ → Fin r → ℂ}

theorem aux_le_lem_9829 : D.aux_sym_5355 U x ≤ D.n :=
  (Nat.div_le_self _ _).trans ((Submodule.finrank_le _).trans_eq (Module.finrank_fin_fun ℝ))
theorem mvpoly_poly_ne_zero_lem_16 (dg : auxDef_13858) (ind : auxDef_3543) (aux_sym_10256 : F.aux_sym_3740) (E : AuxNs79 D 3 w z Δ) (L : AuxNs5727 D Γ M) (h : D.aux_sym_5787 U x) {δ₀ C₀ : ℕ}
    (b : ∀ k, aux_decl_267 (aux_sym_98 D Γ k) (D.aux_sym_179 U x) (δ₀ * (k + C₀) ^ D.aux_sym_5355 U x)) : ∃ δ C, δ ≤ (Δ + D.n) ^ (2 * D.n) * δ₀ ∧ aux_sym_4818 D Γ U x δ ∧
    (∀ k, aux_sym_1561 (aux_sym_98 D Γ (w * (k + C))) (D.aux_sym_179 U x) (δ * (k + D.aux_sym_5355 U x).choose (D.aux_sym_5355 U x))) ∧
    ∀ k j (g : Fin (δ * (k + 1) ^ D.aux_sym_5355 U x + 1) → aux_sym_3583 D.n ℝ → ℂ), ∀ h ∈ aux_sym_98 D Γ j, (∃ y ∈ D.aux_sym_179 U x, h y ≠ 0) →
      (∀ i, g i ∈ aux_sym_98 D Γ (j + w * k) ∧ ∃ P : Polynomial (MvPolynomial (Fin r) ℂ), P.Monic ∧ ∀ y ∈ D.aux_sym_179 U x, ∀ t : ℂ, h y ≠ 0 →
        P.eval₂ (eval (t • z y)) (t ^ k * g i y / h y) = 0) → ∃ a : _ → ℂ, a ≠ 0 ∧ ∀ y ∈ D.aux_sym_179 U x, ∑ i, a i * g i y = 0 := by
  obtain ⟨-, -, -, aux_sym_6643, wd⟩ := E.pos
  obtain ⟨δ, C, -, a, c⟩ := dg _ _ (aux_sym_98 D Γ) _ z w _ δ₀ C₀ (aux_sym_8744 D Γ) (aux_lem_25487 (aux_sym_10256 D U x h).2.2.2.2.2.2.2.1 ⟨x, aux_mem_lem_725 h.1⟩) aux_sym_6643
    (fun i => aux_subset_lem_152 L.2.2.2 (E.aux_sym_4243 i)) (fun k f a => (E.int M k f L.1 (aux_subset_lem_152 L.2.2.1 a)).imp fun P p =>
      ⟨p.1, fun m => (p.2.1 m).1, fun y m => p.2.2 y m.1⟩) (ind D 3 w r z Δ U x E h) b
  have k : ∀ t ≤ Δ + D.n, t ^ D.aux_sym_5355 U x ≤ (Δ + D.n) ^ D.n := fun t a =>
    (Nat.pow_le_pow_left a _).trans (Nat.pow_le_pow_right (by omega) aux_le_lem_9829)
  exact ⟨δ, C, a.trans (Nat.mul_le_mul_right _ ((Nat.mul_le_mul ((Nat.factorial_le_pow _).trans (k _ (aux_le_lem_9829.trans
    (Nat.le_add_left _ _)))) (k w (by omega))).trans_eq (by rw [two_mul, pow_add]))), c⟩

theorem aux_lem_15459 (ub : auxDef_13533) (dg : auxDef_13858) (ind : auxDef_3543) (aux_sym_10261 : auxDef_369) (al : auxDef_9491) (aux_sym_10256 : F.aux_sym_3740) (aux_sym_6762 : F.auxDef_1449) : auxDef_11254 := by
  intro D w r z Δ Γ M U x d s E L h dl aux_sym_5928
  classical
  obtain ⟨y₀, -, aux_sym_3129, gen⟩ := aux_sym_6762 D U x _ h isOpen_univ ⟨x, trivial, aux_mem_lem_725 h.1⟩
  obtain ⟨M0, aux_sym_7414, l1, aux_sym_1247⟩ := id L
  obtain ⟨Q, _, ρ, r1, r2, -⟩ := aux_sym_5990 M0 le_rfl (le_refl (D.aux_sym_5807 3))
  obtain ⟨P, hP⟩ : ∃ P : aux_sym_5527 D.n → Prop, ∀ γ, P γ ↔ ∃ g ∈ Γ, aux_sym_47 (g * γ) '' D.aux_sym_179 U x = D.aux_sym_179 U x := ⟨_, fun _ => Iff.rfl⟩
  have p1 : ∀ g ∈ Γ, ∀ γ, P (g * γ) → P γ := fun g a γ p =>
    let ⟨g', b, e⟩ := (hP _).1 p; (hP _).2 ⟨g' * g, mul_mem b a, by rwa [mul_assoc]⟩
  obtain ⟨Z, aux_sym_5944⟩ : ∃ Z : Set (aux_sym_3583 D.n ℝ), ∀ y, y ∈ Z ↔ ∃ γ ∈ D.aux_sym_5807 3, ¬ P γ ∧ y ∈ aux_sym_47 γ '' D.aux_sym_179 U x :=
    ⟨{y | ∃ γ ∈ D.aux_sym_5807 3, ¬ P γ ∧ y ∈ aux_sym_47 γ '' D.aux_sym_179 U x}, fun _ => Iff.rfl⟩
  have aux_sym_7014 : ∀ g ∈ Γ, ∀ y ∈ Z, aux_sym_47 g y ∈ Z := fun g a y m => by
    obtain ⟨γ, b, n, y', m', rfl⟩ := (aux_sym_5944 _).1 m
    exact (aux_sym_5944 _).2 ⟨g * γ, mul_mem (aux_sym_1247 a) b, mt (p1 g a γ) n, y', m', aux_sym_10662 _ _ _⟩
  have aux_sym_619 : ∀ Λ ≤ Γ, aux_sym_1032 Λ Z = Z := fun Λ l => Set.Subset.antisymm (by rintro _ ⟨g, a, y, m, rfl⟩; exact aux_sym_7014 g (l a) y m)
    fun _ => aux_mem_lem_2483
  have aux_sym_2634 : ∀ a ∈ D.aux_sym_5807 3, P a → aux_sym_47 a y₀ ∉ Z := fun a b p m => by
    obtain ⟨γ, c, n, y, m, e⟩ := (aux_sym_5944 _).1 m
    obtain ⟨g, u, v⟩ := (hP _).1 p
    refine n ((hP _).2 ⟨g, u, Eq.trans ?_ v⟩)
    rw [show g * a = g * γ * (γ⁻¹ * a) by group, aux_sym_6671.L.aux_sym_10662 (g * γ),
      gen (γ⁻¹ * a) (mul_mem (inv_mem c) b) (by rwa [aux_sym_10662, ← e, aux_sym_3653])]
  obtain ⟨C, hC⟩ := ub D Γ (D.aux_sym_5807 3) M _ Z y₀ (s.filter fun a => a ∈ D.aux_sym_5807 3 ∧ P a) L ⟨M0, aux_sym_7414, l1.trans aux_sym_1247, le_rfl⟩ aux_sym_1247
    (fun _ a => a.1) (aux_lem_25487 (aux_sym_10256 D U x h).2.2.2.2.2.2.2.1 ⟨_, aux_sym_3129⟩) aux_sym_3129 ⟨aux_iff_lem_658.2 ⟨fun y m => by
      obtain ⟨γ, b, -, y', m', rfl⟩ := (aux_sym_5944 _).1 m
      exact aux_sym_3705 b m'.1, fun y m n => by
      obtain ⟨j, f, a, b, c⟩ := aux_lem_117 (aux_sym_8744 D (D.aux_sym_5807 M)) (y := y) ((Set.toFinite {q | ¬ P (ρ q)}).image fun q =>
        aux_sym_1032 (D.aux_sym_5807 M) (aux_sym_47 (ρ q) '' D.aux_sym_179 U x)) (by
          rintro _ ⟨q, v, rfl⟩
          obtain ⟨U', a, b⟩ := aux_sym_8248 (r1 q) h
          beta_reduce
          rw [b]
          refine aux_ne_zero_lem_1138 aux_sym_10261 al M0 aux_sym_7414 a m ?_
          rintro ⟨g, u, y', m', rfl⟩
          exact n (aux_sym_7014 g (l1 u) y' ((aux_sym_5944 _).2 ⟨_, r1 q, v, b.ge m'⟩)))
      refine ⟨f, a.1, fun y m => b y ?_, c⟩
      obtain ⟨γ, u, n, y', m', rfl⟩ := (aux_sym_5944 _).1 m
      obtain ⟨q, v⟩ := r2 γ u
      exact ⟨_, ⟨q, fun p => n (p1 _ (inv_mem (l1 v)) γ (by rwa [show (γ * (ρ q)⁻¹)⁻¹ * γ = ρ q by group])), rfl⟩, _, v, _,
        ⟨y', m', rfl⟩, by rw [← aux_sym_10662, inv_mul_cancel_right]⟩⟩, aux_sym_619 _ l1⟩ (aux_sym_619 _ le_rfl)
    (fun a m => let ⟨u, v⟩ := (Finset.mem_filter.1 m).2; ⟨u, aux_sym_2634 a u v⟩)
    (fun m => aux_sym_2634 1 (one_mem _) ((hP _).2 ⟨1, one_mem _, by rw [one_mul, aux_sym_6671.L.aux_sym_324]⟩) (by rwa [aux_sym_324]))
    fun γ u => (em (P γ)).symm.imp (fun n y m => (aux_sym_5944 _).2 ⟨γ, u, n, m⟩) fun p => by
      obtain ⟨g, a, e⟩ := (hP _).1 p
      obtain ⟨t, t1, t2⟩ := aux_sym_5928 _ (mul_mem (aux_sym_1247 a) u) e
      exact ⟨t, Finset.mem_filter.2 ⟨t1, inv_mem_iff.1 ((mul_mem_cancel_left (mul_mem (aux_sym_1247 a) u)).1 (aux_sym_1247 t2)),
        (hP _).2 ⟨_, t2, by rwa [inv_mul_cancel_right]⟩⟩, (mul_mem_cancel_left a).1 (by rwa [← mul_assoc])⟩
  obtain ⟨δ, -, a, b, -⟩ := mvpoly_poly_ne_zero_lem_16 dg ind aux_sym_10256 E L h (δ₀ := s.card * d) (C₀ := C + 1) fun k => aux_lem_11280 (hC k _ (dl _))
    subset_rfl subset_rfl ((Nat.mul_le_mul_right _ (Finset.card_filter_le _ _)).trans_eq (mul_assoc _ _ _).symm)
  exact fun k => aux_lem_11280 (b k) subset_rfl subset_rfl (Nat.mul_le_mul_right _ (a.trans_eq (mul_assoc _ _ _).symm))

theorem aux_sym_4293 (aux_sym_3657 : aux_sym_9078.F.aux_sym_5953) (p2 : aux_sym_9078.F.aux_sym_3199) {A κ : Type} [Fintype κ] {X W : Set A} {θ : A → κ → ℂ} {𝒯} (h : aux_sym_9078.F.AuxNs400 X θ 𝒯)
    (s : aux_sym_9078.F.auxDef_14139 X (aux_sym_4243 θ) W) {𝒞 : Set (Set A)} (c : 𝒞.Countable) (cl : ∀ Y ∈ 𝒞, aux_sym_9078.F.aux_sym_223 X (aux_sym_4243 θ) Y) (le : W ⊆ ⋃₀ 𝒞) :
    ∃ Y ∈ 𝒞, W ⊆ Y := by
  choose! t ht using fun Y m => ((aux_sym_3657 A κ X θ).1 Y (cl Y m)).1
  obtain ⟨p, m, e⟩ := (p2 A κ X θ 𝒯 h).1 W _ s (c.biUnion fun Y _ => show (Subfield.closure (t Y : Set ℂ) : Set ℂ).Countable from
    Cardinal.mk_le_aleph0_iff.1 ((Subfield.cardinalMk_closure_le_max _).trans (max_le Cardinal.mk_le_aleph0 le_rfl)))
  obtain ⟨Y, a, b⟩ := le m
  refine ⟨Y, a, fun y n => by_contra fun u => ?_⟩
  obtain ⟨_, ⟨k, P, p1, p2, rfl⟩, v, v'⟩ := (aux_iff_lem_658.1 (ht Y a)).2 y (e n).1 u
  exact v' ((e n).2 _ ⟨k, P, p1, fun m => Set.mem_biUnion a (p2 m), rfl⟩ (v p b))

section
variable {δ δ' : Fin s → aux_sym_5046 D.n ℚ}
theorem aux_lem_10803 {v : aux_sym_3583 D.n ℚ} : v ∈ aux_decl_816 δ ↔ ∀ j, δ j *ᵥ v = v := by
  simp only [aux_decl_816, Submodule.mem_iInf, LinearMap.mem_ker, mulVecLin_apply, sub_mulVec, one_mulVec, sub_eq_zero]
theorem aux_iff_lem_936 : y ∈ aux_sym_4713 (aux_decl_816 δ) ↔ ∀ j, aux_sym_192 D (δ j) y = y :=
  ⟨fun h j => (L.aux_lem_31391 (W := LinearMap.eqLocus (aux_sym_4062 (δ j)).mulVecLin .id)).2 (fun v a => (L.eq_of_matrix_lem_481 _ v).trans
    (congrArg aux_sym_8218 (aux_lem_10803.1 a j))) h, fun h => L.aux_lem_33201.2 fun φ => aux_lem_10803.2 fun j =>
      (L.eq_of_matrix_linear_map_lem_13 φ _ y).symm.trans (congrArg (φ ∘ ·) (h j))⟩
theorem aux_lem_17178 (i : ∀ j, D.AuxNs199 D (δ j)) (m : x ∈ D.X) (h : ∀ j, aux_sym_192 D (δ j) x = x) : D.aux_sym_7570 (aux_decl_816 δ) x :=
  ⟨m, fun v a v' a' => aux_lem_10803.2 fun j => (L.aux_sym_10576.aux_sym_1028 (i j).2.2.1 v v').trans (by rw [aux_lem_10803.1 a j, aux_lem_10803.1 a' j]), aux_iff_lem_936.2 h⟩
theorem aux_iff_lem_1432 (h : ∀ j, aux_sym_192 D (δ j) x = x) : y ∈ D.aux_sym_179 (aux_decl_816 δ) x ↔ y ∈ D.X ∧ ∀ j, aux_sym_192 D (δ j) y = y :=
  and_congr_right fun _ => (Submodule.sub_mem_iff_left _ (aux_iff_lem_936.2 h)).trans aux_iff_lem_936
def aux_sym_4529 (δ : Fin s → aux_sym_5046 D.n ℚ) : Set (aux_sym_3583 D.n ℝ) := {y ∈ D.X | ∀ j, ∃ γ ∈ D.aux_sym_5807 3, aux_sym_192 D (δ j) y = aux_sym_47 γ y}
theorem aux_subset_lem_71 (h : ∀ j, ∃ β ∈ D.aux_sym_5807 3, δ' j = aux_sym_5088 β * δ j) : aux_sym_4529 δ ⊆ aux_sym_4529 δ' := fun y m => ⟨m.1, fun j =>
  let ⟨β, b, e⟩ := h j; let ⟨γ, c, e'⟩ := m.2 j; ⟨β * γ, mul_mem b c, by rw [e, aux_lem_29333, e', aux_eq_lem_7574, aux_sym_10662]⟩⟩
variable (i : ∀ j, D.AuxNs199 D (δ j)) (l : ∀ j, ∀ γ ∈ D.aux_sym_5807 M, ∃ β ∈ D.aux_sym_5807 3, δ j * aux_sym_5088 γ = aux_sym_5088 β * δ j)
include i l
theorem aux_eq_zero_lem_1871 (cn : auxDef_10560) (c : AuxStruct68 D) (E : AuxNs79 D 3 w z Δ) (aux_sym_7414 : 3 ∣ M) : ∃ T ⊆ aux_sym_98 D (D.aux_sym_5807 M) (w + w),
    {y ∈ D.X | ∀ f ∈ T, f y = 0} = aux_sym_4529 δ := by
  have f := fun j a b => mul (aux_sym_8744 D (D.aux_sym_5807 M)) (aux_subset_lem_152 (aux_sym_10111 aux_sym_7414) (E.aux_sym_4243 a)) (aux_lem_12434 cn c (i j) (l j) (E.aux_sym_4243 b)) rfl
  have n : ∀ y ∈ D.X, z y ≠ 0 := fun y m e => (E.aux_sym_722 y m).elim fun a h => h.1 (by rw [e, dotProduct_zero])
  refine ⟨Set.range fun p : Fin s × Fin r × Fin r => (fun y => z y p.2.1 * aux_sym_120 D (aux_sym_4062 (δ p.1)) w (z · p.2.2) y) -
    fun y => z y p.2.2 * aux_sym_120 D (aux_sym_4062 (δ p.1)) w (z · p.2.1) y, Set.range_subset_iff.2 fun p =>
      (aux_sym_60 (aux_sym_8744 D (D.aux_sym_5807 M)) _).sub_mem (f _ _ _) (f _ _ _), Set.ext fun y => and_congr_right fun m => ?_⟩
  simp only [Set.forall_mem_range, Prod.forall, Pi.sub_apply, sub_eq_zero, aux_sym_120, mul_div_assoc']
  refine forall_congr' fun j => ?_
  simp only [div_left_inj' (pow_ne_zero w (aux_sym_7843 cn (aux_lem_963 (i j)) m).1)]
  refine ⟨fun h => E.sep _ m _ (aux_sym_5080 (i j) m) ?_, fun ⟨γ, g, e⟩ a b => ?_⟩
  · obtain ⟨a, a0⟩ := Function.ne_iff.1 (n y m)
    have a1 : z (aux_sym_192 D (δ j) y) a ≠ 0 := fun e => n _ (aux_sym_5080 (i j) m) (funext fun b =>
      (mul_eq_zero.1 ((h a b).trans (mul_eq_zero_of_right _ e))).resolve_left a0)
    exact aux_sym_4935 a0 a1 fun b => (div_eq_div_iff a1 a0).2 ((mul_comm _ _).trans (h a b))
  · rw [show aux_sym_4062 (δ j) *ᵥ y = _ from e, show z (aux_sym_47 γ y) a = _ from (E.aux_sym_4243 a).2 γ g y m,
      show z (aux_sym_47 γ y) b = _ from (E.aux_sym_4243 b).2 γ g y m]
    ring
theorem subset_of_complex_lem_4 (al : auxDef_9491) (aux_sym_3657 : aux_sym_9078.F.aux_sym_5953) (p2 : aux_sym_9078.F.aux_sym_3199) (M0 : 0 < M) (aux_sym_7414 : 3 ∣ M) {κ : Type} [Fintype κ]
    {θ : aux_sym_3583 D.n ℝ → κ → ℂ} {𝒯} (b : D.Base M θ 𝒯) (m : x ∈ D.X) (h : ∀ j, aux_sym_192 D (δ j) x = x) :
    Maximal (fun W => aux_sym_9078.F.auxDef_14139 D.X (aux_sym_4243 θ) W ∧ W ⊆ aux_sym_4529 δ) (aux_sym_1032 (D.aux_sym_5807 M) (D.aux_sym_179 (aux_decl_816 δ) x)) := by
  have A := al D M _ θ 𝒯 M0 aux_sym_7414 b
  have aux_sym_5343 : ∀ j β γ y, δ j * aux_sym_5088 β = aux_sym_5088 γ * δ j → aux_sym_192 D (δ j) (aux_sym_47 β y) = aux_sym_47 γ (aux_sym_192 D (δ j) y) := fun j β γ y e => by
    rw [← aux_eq_lem_7574, ← aux_eq_lem_7574, ← aux_lem_29333, e, aux_lem_29333]
  refine ⟨⟨(A _ _ (L.aux_lem_4423 (aux_lem_17178 i m h))).1, ?_⟩, fun W ⟨aux_sym_8799, le⟩ ge => ?_⟩
  · rintro _ ⟨β, u, y, n, rfl⟩
    refine ⟨aux_sym_3705 u n.1, fun j => ?_⟩
    obtain ⟨γ, g, e⟩ := l j β u
    exact ⟨γ * β⁻¹, mul_mem g (inv_mem (aux_sym_10111 aux_sym_7414 u)), by rw [aux_sym_5343 j β γ y e, ((aux_iff_lem_1432 h).1 n).2, aux_sym_10662, aux_sym_3653]⟩
  haveI : Countable (aux_sym_5046 D.n ℤ) := inferInstanceAs (Countable (Fin D.n → Fin D.n → ℤ))
  haveI : Countable (aux_sym_5527 D.n) := Units.val_injective.countable
  obtain ⟨_, ⟨γ, ⟨g, -⟩, rfl⟩, sub⟩ := aux_sym_4293 aux_sym_3657 p2 b.model aux_sym_8799 ((Set.to_countable {γ : Fin s → aux_sym_5527 D.n | (∀ j, γ j ∈ D.aux_sym_5807 3) ∧
      ∃ y ∈ D.X, ∀ j, aux_sym_192 D (aux_sym_5088 (γ j) * δ j) y = y}).image fun γ => aux_sym_1032 (D.aux_sym_5807 M) {y ∈ D.X | ∀ j, aux_sym_192 D (aux_sym_5088 (γ j) * δ j) y = y}) (by
    rintro _ ⟨γ, ⟨g, y, n, e⟩, rfl⟩
    beta_reduce
    rw [← show D.aux_sym_179 (aux_decl_816 fun j => aux_sym_5088 (γ j) * δ j) y = _ from Set.ext fun _ => aux_iff_lem_1432 e]
    exact (A _ _ (L.aux_lem_4423 (aux_lem_17178 (fun j => aux_lem_28435 (aux_lem_10051 (g j)) (i j)) n e))).1.1) fun y n => by
    choose γ g e using (le n).2
    have : ∀ j, aux_sym_192 D (aux_sym_5088 (γ j)⁻¹ * δ j) y = y := fun j => by rw [aux_lem_29333, e, aux_eq_lem_7574, aux_sym_3653]
    exact ⟨_, ⟨fun j => (γ j)⁻¹, ⟨fun j => inv_mem (g j), y, (le n).1, this⟩, rfl⟩, aux_mem_lem_2483 ⟨(le n).1, this⟩⟩
  obtain ⟨β, u, x, n, rfl⟩ := sub (ge (aux_mem_lem_2483 (aux_mem_lem_725 m)))
  refine sub.trans ?_
  rintro _ ⟨β', u', y, n', rfl⟩
  refine ⟨β' * β⁻¹, mul_mem u' (inv_mem u), _, (aux_iff_lem_1432 h).2 ⟨aux_sym_3705 u n'.1, fun j => ?_⟩, by rw [aux_sym_10662, aux_sym_3653]⟩
  obtain ⟨ε, v, e⟩ := l j β u
  have k : ∀ y, aux_sym_192 D (aux_sym_5088 (γ j) * δ j) y = y → aux_sym_47 (β * γ j) (aux_sym_192 D (δ j) y) = aux_sym_47 β y := fun y a => by
    rw [aux_sym_10662, ← aux_eq_lem_7574 (γ j), ← aux_lem_29333, a]
  rw [aux_sym_5343 j β ε y e, aux_eq_lem_6913 v (mul_mem (aux_sym_10111 aux_sym_7414 u) (g j)) (aux_sym_5080 (i j) n.1)
    ((aux_sym_5343 j β ε x e).symm.trans ((h j).trans (k x (n.2 j)).symm)), k y (n'.2 j)]
end

theorem aux_sym_175 (ad : sumDef_188) {A κ ι : Type} [Fintype κ] {X Y : Set A} {θ : A → κ → ℂ} {𝒯 𝓕 k₀} (G : MvpolyComplexFinsetStruct X θ 𝒯 𝓕 k₀) (S : Finset ι)
    {W : ι → Set A} {d C : ι → ℕ} {e δ₀ : ℕ} (h : ∀ i ∈ S, aux_sym_9078.F.auxDef_14139 X (aux_sym_4243 θ) (W i) ∧ W i ⊆ Y ∧ (∀ j ∈ S, W i ⊆ W j → i = j) ∧
      ∀ k, aux_sym_1561 (𝓕 (w * (k + C i))) (W i) (d i * (k + e).choose e)) (u : aux_sym_235 𝓕 Y e δ₀) :
    ∑ i ∈ S, d i ≤ e.factorial * (2 * w + 1) ^ e * δ₀ := by
  obtain ⟨C₁, a⟩ := ad A κ X θ 𝒯 𝓕 k₀ G _ (fun t => W (S.equivFin.symm t)) (fun t => (h _ (Subtype.mem _)).1) fun t t' b =>
    S.equivFin.symm.injective (Subtype.ext ((h _ (Subtype.mem _)).2.2.1 _ (Subtype.mem _) b))
  obtain ⟨K, aux_sym_5336, aux_sym_5555⟩ : ∃ K, C₁ ≤ K ∧ ∀ i ∈ S, C i ≤ K := ⟨C₁ + S.sup C, Nat.le_add_right _ _, fun i m =>
    (Finset.le_sup m).trans (Nat.le_add_left _ _)⟩
  have b := aux_le_lem_4908 (a (w * (2 * K)) (fun t => d (S.equivFin.symm t) * (2 * K - C (S.equivFin.symm t) + e).choose e) fun t => by
    have := (h _ (S.equivFin.symm t).2).2.2.2 (2 * K - C (S.equivFin.symm t))
    rwa [Nat.sub_add_cancel ((aux_sym_5555 _ (Subtype.mem _)).trans (by omega))] at this)
    (aux_lem_11280 (u _) subset_rfl (Set.iUnion_subset fun t => (h _ (Subtype.mem _)).2.1) le_rfl)
  rw [S.equivFin.symm.sum_comp fun i : S => d i * (2 * K - C i + e).choose e,
    Finset.sum_coe_sort S fun i => d i * (2 * K - C i + e).choose e] at b
  refine Nat.le_of_mul_le_mul_right ?_ (pow_pos K.succ_pos e)
  calc _ ≤ e.factorial * ∑ i ∈ S, d i * (2 * K - C i + e).choose e := by
        rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_le_sum fun i m => ?_
        rw [mul_left_comm, ← Nat.ascFactorial_eq_factorial_mul_choose]
        exact Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left (by have := aux_sym_5555 i m; omega) _).trans (Nat.pow_succ_le_ascFactorial _ _))
    _ ≤ e.factorial * (δ₀ * ((2 * w + 1) * (K + 1)) ^ e) := Nat.mul_le_mul_left _ (b.trans (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_left (by nlinarith) _)))
    _ = _ := by rw [mul_pow, Nat.succ_eq_add_one]; ring

theorem aux_lem_30719 (cn : auxDef_10560) (ch : aux_sym_298.auxDef_11976) (aux_sym_490 : auxDef_8517) (ad : sumDef_188) (dg : auxDef_13858) (ind : auxDef_3543) (aux_sym_10261 : auxDef_369) (al : auxDef_9491) (aux_sym_10256 : F.aux_sym_3740)
    (aux_sym_3657 : aux_sym_9078.F.aux_sym_5953) (p2 : aux_sym_9078.F.aux_sym_3199) : complexSumDef_51 := by
  refine fun n s => ⟨n * n * s + n + (n.factorial + 2 * n + (1 + n ^ 2 + 3 * n ^ 2)), fun D w r z Δ N M m x δ nn E M0 aux_sym_3308 h inj => ?_⟩
  classical
  obtain ⟨c, -⟩ := ch D
  have aux_sym_7414 := (dvd_mul_right 3 _).trans aux_sym_3308
  obtain ⟨-, -, -, aux_sym_6643, wd⟩ := E.pos
  obtain ⟨_, θ, 𝒯, b⟩ := aux_sym_10261 D M M0 aux_sym_7414
  obtain ⟨K, G⟩ := exists_of_complex_lem_8 b
  have I := fun i j => aux_lem_32542 ((h i).2 j).2.1.2.1.isUnit ((h i).2 j).1.1 ((h i).2 j).1.2
  choose A A' a1 a2 using fun i j => ((h i).2 j).2.1.2.2
  replace a1 : ∀ i j, aux_sym_7081 _ (A i j) = N • δ i j := fun i j => (a1 i j).trans (Nat.cast_smul_eq_nsmul _ _ _)
  replace a2 : ∀ i j, N • (δ i j)⁻¹ ∈ aux_sym_10380 D.n := fun i j => ⟨_, (a2 i j).trans (Nat.cast_smul_eq_nsmul _ _ _)⟩
  have l : ∀ i j, ∀ γ ∈ D.aux_sym_5807 M, ∃ β ∈ D.aux_sym_5807 3, δ i j * aux_sym_5088 γ = aux_sym_5088 β * δ i j := fun i j γ g => by
    obtain ⟨S, s1, s2⟩ := aux_sym_4255 (I i j) ⟨_, a1 i j⟩ (a2 i j) aux_sym_3308 (aux_sym_8451 g)
    obtain ⟨β, aux_sym_8407, aux_sym_6691⟩ := aux_lem_24660 (aux_lem_28435 (aux_lem_28435 (I i j) (aux_lem_10051 g)) (aux_lem_29732 (I i j))) s1 s2
    exact ⟨β, aux_sym_8407, by rw [aux_sym_6691, nonsing_inv_mul_cancel_right _ _ (det_lem_54 (I i j))]⟩
  have am := fun i => aux_lem_17178 (I i) (h i).1 fun j => ((h i).2 j).2.2
  have aux_sym_4537 := fun i => subset_of_complex_lem_4 (I i) (l i) al aux_sym_3657 p2 M0 aux_sym_7414 b (h i).1 fun j => ((h i).2 j).2.2
  have aux_sym_3558 := fun i => (al D M _ θ 𝒯 M0 aux_sym_7414 b _ _ (L.aux_lem_4423 (am i))).2
  obtain ⟨t1, t2⟩ := al D M _ θ 𝒯 M0 aux_sym_7414 b ⊤ D.y₀ ⟨aux_sym_10665.P.aux_sym_4150, fun _ _ _ _ => trivial, fun _ _ => L.aux_lem_29828⟩
  rw [show aux_sym_1032 (D.aux_sym_5807 M) (D.aux_sym_179 ⊤ D.y₀) = D.X from Set.Subset.antisymm (by rintro _ ⟨γ, g, y, n, rfl⟩; exact aux_sym_3705 g n.1)
    fun y n => aux_mem_lem_2483 ⟨n, L.aux_lem_29828⟩] at t1 t2
  have de : D.aux_sym_5355 ⊤ D.y₀ = W.aux_decl_190 D := by rw [AuxStruct54.aux_sym_5355, inf_eq_right.2 fun _ _ => L.aux_lem_29828]; rfl
  have aux_sym_4609 : ∀ i e, aux_sym_235 (aux_sym_98 D (D.aux_sym_5807 M)) (⋃₀ {W | aux_sym_9078.F.dim D.X (aux_sym_4243 θ) W = e ∧ Maximal (fun W => aux_sym_9078.F.auxDef_14139 D.X (aux_sym_4243 θ) W ∧ W ⊆ aux_sym_4529 (δ i)) W})
      e (Δ * M ^ D.n ^ 2 * ((w + w) * w + 1) ^ D.aux_sym_5355 ⊤ D.y₀ ^ 2) := fun i e => by
    obtain ⟨T, u, v⟩ := aux_eq_zero_lem_1871 (I i) (l i) cn c E aux_sym_7414
    rw [← v, ← t2]
    refine aux_sym_490 _ _ _ θ 𝒯 _ K G _ T _ w _ e t1 (fun k f a => by_contra fun n => ?_) u (by omega) aux_sym_6643 fun y n => ?_
    · refine (E.dim M k _ f M0 a (Fintype.linearIndependent_iff.2 fun t e => congrFun (by_contra fun t0 => n ⟨t, t0, fun y m =>
        (Finset.sum_apply (⟨y, m⟩ : D.X) Finset.univ fun i => t i • fun y : D.X => f i y).symm.trans (congrFun e _)⟩))).not_gt ?_
      rw [t2, de]
      exact Nat.lt_succ_self _
    · obtain ⟨a, a0⟩ := Function.ne_iff.1 fun e : z y = 0 => (E.aux_sym_722 y n).elim fun a h => h.1 (by rw [e, dotProduct_zero])
      exact ⟨_, aux_subset_lem_152 (aux_sym_10111 aux_sym_7414) (E.aux_sym_4243 a), a0⟩
  choose d C _ d1 d2 _ using fun i => mvpoly_poly_ne_zero_lem_16 dg ind aux_sym_10256 E ⟨M0, aux_sym_7414, le_rfl, aux_sym_10111 aux_sym_7414⟩ (L.aux_lem_4423 (am i)) fun k =>
    aux_lem_11280 (aux_sym_4609 i _ k) subset_rfl (fun y n => ⟨_, ⟨aux_sym_3558 i, aux_sym_4537 i⟩, aux_mem_lem_2483 n⟩) le_rfl
  refine ⟨d, ?_, fun i => ⟨am i, d1 i⟩⟩
  haveI : NeZero M := ⟨M0.ne'⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = Δ + M + 2 := ⟨_, rfl⟩
  have p1 : ∀ t a e e', t ≤ Y ^ a → e ≤ e' → t ^ e ≤ Y ^ (a * e') := fun t a e e' u v =>
    (Nat.pow_le_pow_left u e).trans ((pow_mul _ _ _).ge.trans (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left _ v)))
  have p2 : ∀ t, t < Y ^ t := fun t => Nat.lt_pow_self (by omega)
  have aux_sym_838 : ∀ e e', e ≤ e' → M ^ e ≤ Y ^ e' := fun e e' v => (p1 M 1 e e' (by rw [pow_one]; omega) v).trans_eq (by rw [one_mul])
  rw [← hY, ← Finset.sum_fiberwise Finset.univ fun i => ((fun j a b => (A i j a b : ZMod M), ⟨D.aux_sym_5355 (aux_decl_816 (δ i)) (x i),
    Nat.lt_succ_of_le (aux_le_lem_9829.trans nn)⟩) : (Fin s → Fin D.n → Fin D.n → ZMod M) × Fin (n + 1)), pow_add]
  refine (Finset.sum_le_card_nsmul _ _ _ fun q _ => ?_).trans (Nat.mul_le_mul_right _ ?_)
  swap
  · simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ZMod.card, ← pow_mul, pow_add]
    exact Nat.mul_le_mul (aux_sym_838 _ _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul nn nn))) (p2 n)
  refine (Finset.eq_empty_or_nonempty _).elim (fun e => (congrArg (∑ i ∈ ·, d i) e).trans_le (Nat.zero_le _)) fun ⟨i₀, m₀⟩ => ?_
  obtain rfl := (Finset.mem_filter.1 m₀).2
  have aux_sym_10578 : ∀ i i', (fun j a b => (A i j a b : ZMod M)) = (fun j a b => (A i' j a b : ZMod M)) → aux_sym_4529 (δ i') ⊆ aux_sym_4529 (δ i) :=
    fun i i' e => aux_subset_lem_71 fun j => by
      obtain ⟨S, s1, s2⟩ := aux_lem_22820.1 (aux_sym_2902.aux_sym_9260 aux_sym_3308 (aux_lem_1067.2 (congrFun e j)))
      have c' : δ i j = δ i' j + (3 * N) • S := aux_eq_lem_12967 ((h i).2 j).2.1.1 (by
        rw [← a1, s2, a1, smul_add, smul_smul]; congr 2; ring)
      obtain ⟨β, aux_sym_8407, aux_sym_6691⟩ := aux_lem_24660 (M := 3) (aux_lem_28435 (I i j) (aux_lem_29732 (I i' j))) (mul_mem s1 (a2 i' j)) (by
        rw [c', add_mul, mul_nonsing_inv _ (det_lem_54 (I i' j)), smul_mul_assoc, mul_smul_comm, smul_smul])
      exact ⟨β, aux_sym_8407, by rw [aux_sym_6691, nonsing_inv_mul_cancel_right _ _ (det_lem_54 (I i' j))]⟩
  have k : ∀ i, _ → D.aux_sym_5355 (aux_decl_816 (δ i)) (x i) = D.aux_sym_5355 (aux_decl_816 (δ i₀)) (x i₀) ∧ aux_sym_4529 (δ i) = aux_sym_4529 (δ i₀) := fun i (u : _ = _ ∧ _) =>
    ⟨u.2, (aux_sym_10578 _ _ u.1.symm).antisymm (aux_sym_10578 _ _ u.1)⟩
  refine (aux_sym_175 (w := w) (C := C) ad G _ (fun i u => ?_) (aux_sym_4609 i₀ (D.aux_sym_5355 (aux_decl_816 (δ i₀)) (x i₀)))
    (W := fun i => aux_sym_1032 (D.aux_sym_5807 M) (D.aux_sym_179 (aux_decl_816 (δ i)) (x i)))).trans ?_
  · obtain ⟨e1, e2⟩ := k i ((Prod.ext_iff.1 (Finset.mem_filter.1 u).2).imp_right (congrArg Fin.val))
    refine ⟨(aux_sym_4537 i).1.1, Set.subset_sUnion_of_mem ⟨(aux_sym_3558 i).trans e1, e2 ▸ aux_sym_4537 i⟩, fun j v le => inj (le.antisymm ((aux_sym_4537 i).2
      ⟨(aux_sym_4537 j).1.1, (aux_sym_4537 j).1.2.trans ((k j ((Prod.ext_iff.1 (Finset.mem_filter.1 v).2).imp_right
        (congrArg Fin.val))).2.trans e2.symm).le⟩ le)), fun t => ?_⟩
    rw [← e1]
    exact (d2 i t).imp fun f a => ⟨a.1, fun t b => a.2 t fun y n => b y (aux_mem_lem_2483 n)⟩
  · have h_step_25286 : w + 2 ≤ Y := by omega
    have q := fun t => Nat.pow_le_pow_left h_step_25286 t
    rw [pow_add, pow_add, pow_add,  pow_add, pow_one]
    exact Nat.mul_le_mul (Nat.mul_le_mul ((Nat.factorial_le (aux_le_lem_9829.trans nn)).trans (p2 _).le)
      (p1 _ 2 _ _ (le_trans (by     nlinarith) (q 2)) (aux_le_lem_9829.trans nn))) (Nat.mul_le_mul (Nat.mul_le_mul (by omega)
        (aux_sym_838 _ _ (Nat.pow_le_pow_left nn 2))) (p1 _ 3 _ _ (le_trans (by nlinarith [Nat.zero_le (w ^ 3)]) (q 3))
          (Nat.pow_le_pow_left      (aux_le_lem_9829.trans nn) 2)))

end aux_sym_6671.aux_sym_2639.aux_sym_8648
