import Proofs.Matrix.MatrixLinearMapSubgroup2
import Proofs.MvPolynomial.MvpolyMatrixDet250
import Proofs.Matrix.MatrixSubgroupComplex13
import Proofs.MvPolynomial.MvpolyPolyMatrix216

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_2962.K
open Matrix Complex Filter Topology Polynomial Lagrange
open aux_sym_6671.L (aux_sym_7426 aux_eq_lem_4990)
open aux_sym_10665 (aux_sym_4497 auxDef_10560 aux_sym_364)
open aux_sym_10665.P (aux_sym_10006 aux_sym_9876 aux_sym_95 aux_sym_8275 aux_sym_10662 aux_sym_9938)
open aux_sym_298 (AuxStruct68)
open aux_sym_298.aux_sym_9507 (aux_lem_7335)
variable {D : AuxStruct54} {f : aux_sym_6710 D} {y : aux_sym_3583 D.n ℝ} {k M : ℕ} {γ : aux_sym_5527 D.n}

theorem aux_sym_43 {ι : Type} (s : Finset ι) (x : ι → ℂ) (t : ℂ) {n} (h : n ≤ s.card) :
    (∏ i ∈ s, (X - C (t * x i))).coeff n = t ^ (s.card - n) * (∏ i ∈ s, (X - C (x i))).coeff n := by
  have : ∀ x : ι → ℂ, (∏ i ∈ s, (X - C (x i))).coeff n = (-1) ^ (s.card - n) * (s.1.map x).esymm (s.card - n) := fun x => by
    have := Multiset.prod_X_sub_C_coeff (s.1.map x) (k := n) (h.trans_eq (Multiset.card_map _ _).symm)
    rwa [Multiset.map_map, Multiset.card_map] at this
  rw [this, this, mul_left_comm, ← smul_eq_mul (t ^ _), Multiset.pow_smul_esymm, Multiset.map_map]
  rfl

theorem aux_lem_11135 {d : ℕ} {a : Fin d → ℂ} {z : ℂ} (h : z ^ d + ∑ i, a i * z ^ (i : ℕ) = 0) (o : 1 ≤ ‖z‖) :
    ‖z‖ ≤ ∑ i, ‖a i‖ := by
  obtain _ | d := d
  · simp at h
  refine le_of_mul_le_mul_right ?_ (pow_pos (one_pos.trans_le o) d)
  rw [← pow_succ', ← norm_pow, eq_neg_of_add_eq_zero_left h, norm_neg, Finset.sum_mul]
  exact norm_sum_le_of_le _ fun i _ => (norm_mul _ _).trans_le (mul_le_mul_of_nonneg_left
    ((norm_pow _ _).trans_le (pow_le_pow_right₀ o i.is_le)) (norm_nonneg _))

theorem aux_lem_1535 {κ : Type} {θ : aux_sym_3583 D.n ℝ → κ → ℂ} (h : ∀ i, D.AuxStruct153 M k (θ · i)) {P : MvPolynomial κ ℂ} {m}
    (p : P.IsHomogeneous m) : D.AuxStruct153 M (k * m) fun y => MvPolynomial.eval (θ y) P :=
  ⟨aux_sym_9876 (MvPolynomial.eval₂_mem (f := algebraMap ℂ _) (s := aux_sym_10006 D) (p := P) (fun _ _ => algebraMap_mem _ _)
    fun i => (h i).1) fun y _ => (aux_sym_10665.AuxNs317.aeval_eval_eq_of_mvpoly_lem_33 (fun i y => θ y i) P y).symm, fun γ a y hy =>
    (congrArg (MvPolynomial.eval · P) (funext fun i => ((h i).2 γ a y hy).trans (mul_comm _ _))).trans
      ((aux_sym_10665.AuxNs317.aeval_eq_of_mvpoly_lem_2 _ _ p).trans (by rw [mul_comm, pow_mul]; rfl))⟩

theorem sc' {ι : Type} (s : Finset ι) (x : ι → ℂ) (t : ℂ) (n) :
    (nodal s fun i => t * x i).coeff n = t ^ (s.card - n) * (nodal s x).coeff n := (le_or_gt n s.card).elim (aux_sym_43 s x t)
  fun h => by rw [coeff_eq_zero_of_natDegree_lt (natDegree_nodal.trans_lt h),
    coeff_eq_zero_of_natDegree_lt (natDegree_nodal.trans_lt h), mul_zero]

theorem aux_sym_9907 {ι : Type} [Fintype ι] [DecidableEq ι] (u v : ι → ℂ) (i : ι) {a b} (p : u i = a) (q : v i = b) :
    a * (nodal Finset.univ v).derivative.eval b = (∑ β, C (u β) * nodal (Finset.univ.erase β) v).eval b := by
  rw [← p, ← q, eval_finsetSum, Finset.sum_eq_single i (fun β _ n => by
    rw [eval_mul, eval_nodal_at_node (Finset.mem_erase.2 ⟨n.symm, Finset.mem_univ _⟩), mul_zero]) (by simp),
    eval_mul, eval_C, eval_nodal_derivative_eval_node_eq (Finset.mem_univ _)]

theorem aux_decl_327 {G T : Type} [Group G] (Λ : Subgroup G) (φ : G → T) (aux_sym_4494 : (φ '' Λ).Finite)
    (h : ∀ a b, ∀ c ∈ Λ, φ a = φ b → φ (a * c) = φ (b * c)) : ∃ Γ ≤ Λ, ∃ 𝒪 : Finset G, 1 ∈ 𝒪 ∧ (∀ β ∈ 𝒪, β ∈ Λ) ∧
      (∀ γ ∈ Λ, ∃ β ∈ 𝒪, γ * β⁻¹ ∈ Γ) ∧ (∀ a ∈ 𝒪, ∀ b ∈ 𝒪, a * b⁻¹ ∈ Γ → a = b) ∧ ∀ γ ∈ Γ, φ γ = φ 1 := by
  choose! g g1 g2 aux_sym_8244 using show ∀ t ∈ φ '' Λ, ∃ β ∈ Λ, φ β = t ∧ (t = φ 1 → β = 1) from fun t ⟨a, b, c⟩ =>
    (em (t = φ 1)).elim (fun e => ⟨1, one_mem _, e.symm, fun _ => rfl⟩) fun n => ⟨a, b, c, (n · |>.elim)⟩
  obtain ⟨𝒪, o⟩ := (aux_sym_4494.image g).exists_finset_coe
  refine ⟨⟨⟨⟨{γ | γ ∈ Λ ∧ φ γ = φ 1}, fun a b => ⟨mul_mem a.1 b.1, (h _ _ _ b.1 a.2).trans (by rw [one_mul, b.2])⟩⟩,
    one_mem _, rfl⟩, fun a => ⟨inv_mem a.1, by simpa using (h _ _ _ (inv_mem a.1) a.2).symm⟩⟩, fun _ a => a.1, 𝒪,
    o.ge ⟨_, ⟨1, one_mem _, rfl⟩, aux_sym_8244 _ ⟨1, one_mem _, rfl⟩ rfl⟩, fun β b => (o.le b).elim fun t a => a.2 ▸ g1 t a.1,
    fun γ a => ⟨_, o.ge ⟨_, ⟨γ, a, rfl⟩, rfl⟩, mul_mem a (inv_mem (g1 _ ⟨γ, a, rfl⟩)), (h _ _ _ (inv_mem (g1 _ ⟨γ, a, rfl⟩))
      (g2 _ ⟨γ, a, rfl⟩).symm).trans (by rw [mul_inv_cancel])⟩, fun a p b q e => ?_, fun _ a => a.2⟩
  obtain ⟨t, p', rfl⟩ := o.le p
  obtain ⟨t', q', rfl⟩ := o.le q
  have := h _ _ _ (g1 _ q') e.2
  rw [inv_mul_cancel_right, one_mul, g2 _ p', g2 _ q'] at this
  rw [this]

theorem aux_eq_lem_10476 {κ : Type} {P : MvPolynomial κ ℂ} {m} (p : P.IsHomogeneous m) (s : ℂ) (v) :
    MvPolynomial.eval (s • v) P = s ^ m * MvPolynomial.eval v P := ((congrArg (MvPolynomial.eval · P)
  (funext fun _ => mul_comm _ _)).trans (aux_sym_10665.AuxNs317.aeval_eq_of_mvpoly_lem_2 v s p)).trans (mul_comm _ _)

def ev (x : aux_sym_3583 D.n ℝ) : aux_sym_10006 D →+* ℂ := (Pi.evalRingHom _ x).comp (aux_sym_10006 D).val.toRingHom

theorem lift {r} {θ : aux_sym_3583 D.n ℝ → Fin r → ℂ} (b : AuxStruct50 3 k θ) (p : (aux_sym_10006 D)[X]) (e : ℕ → ℕ) (h : ∀ n, ∀ γ ∈ D.aux_sym_5807 3, ∀ y ∈ D.X,
    (p.map (ev (aux_sym_47 γ y))).coeff n = (D.aux_sym_9256 (aux_sym_364 D γ) y ^ k) ^ e n * (p.map (ev y)).coeff n) :
    ∃ P : (MvPolynomial (Fin r) ℂ)[X], ∀ s, ∀ x ∈ D.X, ∀ n,
      (P.map (MvPolynomial.eval (s • θ x))).coeff n = s ^ e n * (p.map (ev x)).coeff n := by
  simp only [coeff_map, ← pow_mul] at h ⊢
  choose P p1 p2 using fun n => b.2.2.2.2 (e n) (p.coeff n).1 ⟨(p.coeff n).2, h n⟩
  refine ⟨∑ n ∈ p.support, monomial n (P n), fun s x hx n => ?_⟩
  simp only [finsetSum_coeff, coeff_monomial, Finset.sum_ite_eq']
  split_ifs with a
  · exact (aux_eq_lem_10476 (p1 n) s _).trans (congrArg _ (p2 n x hx).symm)
  · rw [notMem_support_iff.1 a, map_zero, map_zero, mul_zero]

variable (D) in
def aux_sym_81 : aux_sym_10006 D →+* (D.X → ℂ) := (RingHom.pi fun y => Pi.evalRingHom _ y.1).comp (aux_sym_10006 D).val.toRingHom

theorem aux_sym_94 (aux_sym_10256 : F.aux_sym_3740) : IsDomain (aux_sym_81 D).range := by
  have : Nonempty D.X := ⟨⟨_, aux_sym_10665.P.aux_sym_4150⟩⟩
  have : NoZeroDivisors (aux_sym_81 D).range := ⟨by
    rintro ⟨_, u, rfl⟩ ⟨_, v, rfl⟩ z
    exact ((aux_sym_10256 D _ _ aux_sym_10665.AuxNs317.aux_sym_9307).2.2.2.2.2.2.2.1 u.1 v.1 u.2.1 v.2.1 fun y m => congrFun (Subtype.ext_iff.1 z) ⟨y, m.1⟩).imp
      (fun z => Subtype.ext (funext fun x => z x.1 ⟨x.2, L.aux_lem_29828⟩)) fun z =>
        Subtype.ext (funext fun x => z x.1 ⟨x.2, L.aux_lem_29828⟩)⟩
  exact NoZeroDivisors.to_isDomain _

variable (hc : Lie.aux_sym_8163) (ce : Lie.AuxNs2224) (cn : auxDef_10560) (c : AuxStruct68 D)
include hc ce cn c
theorem aux_lem_6940 (lv : F.aux_sym_3085) (aux_sym_9982 : AuxStruct23.auxDef_13616) (h : aux_sym_9784 D k f) {g} (a : D.AuxNs199 D g) : aux_sym_9784 D k (aux_sym_120 D (aux_sym_4062 g) k f) := by
  obtain ⟨d, d0, H⟩ := conj cn lv a
  obtain ⟨Δ, a1, a2, a3⟩ := aux_lem_184 (Γ := D.aux_sym_5807 (3 * d)) (Λ := D.aux_sym_5807 3) fun z => ((aux_sym_9982 D).1 _ (mul_pos three_pos d0)
    ).2.index_ne_zero (Subgroup.relIndex_eq_zero_of_le_right ((aux_sym_9982 D).1 3 three_pos).1 z)
  refine ⟨aux_mem_lem_2018 cn hc ce c (aux_lem_963 a) h.1, (h.2.image2 (fun φ δ (y : D.X) =>
    aux_sym_120 D (aux_sym_4062 g * aux_sym_7426 ℝ δ) k (Function.extend Subtype.val φ 0) y) a1).subset ?_⟩
  rintro _ ⟨γ, b, rfl⟩
  obtain ⟨δ, aux_sym_8407, aux_sym_6691⟩ := a3 γ b
  obtain ⟨β, aux_sym_5404, e⟩ := H 3 _ aux_sym_6691
  have q := aux_sym_10665.G.aux_sym_4497.mul (aux_lem_963 a) (aux_lem_27576 cn (a2 aux_sym_8407))
  refine ⟨_, ⟨β, aux_sym_5404, rfl⟩, δ, aux_sym_8407, funext fun y => ?_⟩
  beta_reduce
  rw [aux_eq_lem_1690 γ, aux_eq_lem_12420 cn _ (aux_lem_27576 cn b) y.2, ← inv_mul_cancel_right γ δ, aux_eq_lem_4990, ← mul_assoc, ← e, mul_assoc,
    ← aux_eq_lem_12420 cn _ q y.2, ← aux_eq_lem_1690]
  exact congrArg (· / _) (Subtype.val_injective.extend_apply _ _ ⟨_, q.2 _ y.2⟩)

theorem aux_mem_lem_2245 (a : γ ∈ D.aux_sym_5807 M) (m : f ∈ D.aux_sym_4913) : aux_sym_10665.aux_sym_120 D γ k f ∈ D.aux_sym_4913 :=
  aux_eq_lem_1690 γ ▸ aux_mem_lem_2018 cn hc ce c (aux_lem_27576 cn a) m

theorem sum_eq_zero_lem_44 (h : aux_sym_9784 D k f) : ∃ (d : ℕ) (a : Fin d → aux_sym_6710 D), (∀ i : Fin d, D.AuxStruct153 3 (k * (d - i)) (a i)) ∧
    ∀ y ∈ D.X, f y ^ d + ∑ i, a i y * f y ^ (i : ℕ) = 0 := by
  obtain ⟨s, hs⟩ := h.2.exists_finset_coe
  choose a ha using (lifts_iff_coeff_lifts (f := aux_sym_81 D) (∏ φ ∈ s, (X - C φ))).1 (prod_mem fun φ a => by
    obtain ⟨β, b, rfl⟩ := hs.le a
    exact (mem_lifts _).2 ⟨X - C ⟨_, aux_mem_lem_2245 hc ce cn c b h.1⟩, by rw [Polynomial.map_sub, map_X, map_C]; rfl⟩)
  have ev : ∀ n y (hy : y ∈ D.X), (a n).1 y = (∏ φ ∈ s, (X - C (φ ⟨y, hy⟩))).coeff n := fun n y hy =>
    (congrFun (ha n) ⟨y, hy⟩).trans ((coeff_map (Pi.evalRingHom (fun _ : D.X => ℂ) ⟨y, hy⟩) n).symm.trans
      (by simp [Polynomial.map_prod]))
  refine ⟨s.card, fun i => (a i).1, fun i => ⟨(a i).2, fun γ b y hy => ?_⟩, fun y hy => ?_⟩
  · let u := fun (φ : D.X → ℂ) (x : D.X) => φ ⟨_, aux_sym_9938 (aux_lem_7335 b) x.2⟩ / D.aux_sym_9256 (aux_sym_364 D γ) x ^ k
    have e : ∀ β, u (fun x => aux_sym_10665.aux_sym_120 D β k f x) = fun x => aux_sym_10665.aux_sym_120 D (β * γ) k f x.1 := fun β =>
      funext fun x => aux_eq_lem_1253 cn β b x.2
    have bi := (h.2.surjOn_iff_bijOn_of_mapsTo (f := u) fun _ ⟨β, a, p⟩ => p ▸ ⟨_, mul_mem a b, (e β).symm⟩).1
      fun _ ⟨β, a, p⟩ => ⟨_, ⟨_, mul_mem a (inv_mem b), rfl⟩, (e _).trans (by rw [inv_mul_cancel_right]; exact p)⟩
    rw [← hs] at bi
    beta_reduce
    rw [ev _ _ hy, ev _ _ (aux_sym_9938 (aux_lem_7335 b) hy), pow_mul, ← aux_sym_43 _ _ _ i.2.le]
    exact congrArg (coeff · _) (Finset.prod_nbij u bi.1 bi.2.1 bi.2.2 fun φ _ => congrArg (X - C ·)
      (mul_div_cancel₀ _ (pow_ne_zero k (aux_sym_8275 cn (aux_lem_7335 b) hy).1)).symm)
  · have := congrArg (eval (f y)) (monic_prod_X_sub_C (fun φ => φ ⟨y, hy⟩) s).as_sum
    rw [eval_prod, Finset.prod_eq_zero (hs.ge ⟨1, one_mem _, rfl⟩) (by
      beta_reduce
      rw [eval_sub, eval_X, eval_C, aux_eq_lem_1690, L.aux_eq_lem_9070, aux_lem_31686 cn hy, sub_self]), natDegree_finsetProd_X_sub_C_eq_card,
      Finset.sum_range] at this
    simpa only [eval_add, eval_pow, eval_X, eval_finsetSum, eval_mul, eval_C, ← ev] using this.symm

theorem aux_lem_13426 (aux_sym_10256 : F.aux_sym_3740) (h : D.aux_sym_8435 f) {p : (aux_sym_10006 D)[X]} (aux_sym_1403 : p.Monic)
    (e : ∀ γ ∈ D.aux_sym_5807 3, ∀ y ∈ D.X, (p.map (ev y)).eval (aux_sym_10665.aux_sym_120 D γ k f y) = 0) : aux_sym_9784 D k f := by
  choose B n b using fun i : Fin p.natDegree => (p.coeff i).2.2
  have m : f ∈ D.aux_sym_4913 := ⟨h, 1 + ∑ i, |B i|, ∑ i, n i, fun y hy => by
    have o := one_le_pow₀ (n := ∑ i, n i) (aux_sym_95 y)
    have e := e 1 (one_mem _) y hy
    rw [aux_eq_lem_1690, L.aux_eq_lem_9070, aux_lem_31686 cn hy, eval_map, eval₂_eq_sum_range, Finset.sum_range_succ_comm, aux_sym_1403.coeff_natDegree,
      map_one, one_mul, Finset.sum_range] at e
    rw [add_mul, one_mul, Finset.sum_mul]
    exact (le_total _ 1).elim (fun l => (l.trans o).trans (le_add_of_nonneg_right (by positivity))) fun l =>
      le_add_of_nonneg_of_le (by positivity) ((aux_lem_11135 e l).trans (Finset.sum_le_sum fun i _ => (b i y hy).trans
        (mul_le_mul (le_abs_self _) (pow_le_pow_right₀ (aux_sym_95 y) (Finset.single_le_sum (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ i))) (by positivity) (abs_nonneg _))))⟩
  have := aux_sym_94 (D := D) aux_sym_10256
  refine ⟨m, (((p.map (aux_sym_81 D).rangeRestrict).roots.finite_toSet).image Subtype.val).subset ?_⟩
  rintro _ ⟨γ, g, rfl⟩
  refine ⟨(aux_sym_81 D).rangeRestrict ⟨_, aux_mem_lem_2245 hc ce cn c g m⟩, (mem_roots (aux_sym_1403.map _).ne_zero).2
    ((eval_map_apply _ _).trans (Subtype.ext (funext fun y => ?_))), rfl⟩
  exact (eval_map_apply (ev y.1) _).symm.trans (e γ g y y.2)

omit hc ce c in
theorem aux_eq_lem_14531 {Γ : Subgroup (aux_sym_5527 D.n)} (l : ∀ γ ∈ Γ, ∀ x ∈ D.X, aux_sym_10665.aux_sym_120 D γ k f x = f x) {β} (b : β ∈ D.aux_sym_5807 3)
    (h : γ * β⁻¹ ∈ Γ) (hy : y ∈ D.X) : aux_sym_10665.aux_sym_120 D γ k f y = aux_sym_10665.aux_sym_120 D β k f y := by
  rw [← inv_mul_cancel_right γ β, ← aux_eq_lem_1253 cn _ b hy]
  exact congrArg (· / _) (l _ h _ (aux_sym_9938 (aux_lem_7335 b) hy))

omit hc ce c in
theorem aux_decl_321 (lv : F.aux_sym_3085) (aux_sym_6886 : AuxStruct23.auxDef_11677) {r} {θ : aux_sym_3583 D.n ℝ → Fin r → ℂ} (b : AuxStruct50 3 k θ) {Γ} (le : Γ ≤ D.aux_sym_5807 3)
    {𝒪 : Finset (aux_sym_5527 D.n)} (o : ∀ β ∈ 𝒪, β ∈ D.aux_sym_5807 3) (u : ∀ a ∈ 𝒪, ∀ b ∈ 𝒪, a * b⁻¹ ∈ Γ → a = b) (hy : y ∈ D.X) :
    ∃ j f, f ∈ D.aux_sym_4913 ∧ (∀ γ ∈ Γ, ∀ x ∈ D.X, aux_sym_10665.aux_sym_120 D γ (k * j) f x = f x) ∧ Set.InjOn (aux_sym_10665.aux_sym_120 D · (k * j) f y) 𝒪 := by
  obtain ⟨⟨_, aux_sym_10261, -⟩, aux_sym_5270, aux_sym_4243, -⟩ := b
  obtain ⟨p1, -, p2⟩ := aux_sym_6886 D Γ fun γ a => ((lv D 1).1 γ).2 ⟨aux_lem_7335 (le a), fun _ _ => one_dvd _⟩
  have m := fun β : 𝒪 => aux_sym_9938 (aux_lem_7335 (o β β.2)) hy
  choose g g1 g2 aux_sym_8244 using fun β : 𝒪 => p2 _ (m β) ((fun δ : 𝒪 => aux_sym_47 δ.1 y) '' {β}ᶜ) (Set.image_subset_iff.2 fun δ _ => m δ)
    (Set.toFinite _) (by
      rintro ⟨a, b, _, ⟨δ, d, rfl⟩, e⟩
      have := Subtype.ext_iff.1 (aux_sym_10665.P.aux_decl_202 lv dvd_rfl hy ⟨_, mul_mem (inv_mem (o β β.2)) (mul_mem (le b) (o δ δ.2))⟩ (by
        rw [aux_sym_10662, aux_sym_10662, ← e, ← aux_sym_10662, inv_mul_cancel, aux_sym_10665.P.aux_sym_324]))
      exact d (Subtype.ext (u _ β.2 _ δ.2 (by rwa [inv_mul_eq_one.1 this, mul_inv_cancel_right])).symm))
  have aux_sym_6713 := fun β => p1 (g1 β)
  choose w _ l _ using g1
  choose i hi using fun β => Function.ne_iff.1 (aux_sym_10261.model.ne _ (m β))
  obtain ⟨n, hn⟩ := exists_injective_nat 𝒪
  obtain ⟨W, hW⟩ := (Set.finite_range w).bddAbove
  choose G a1 a2 a3 aux_sym_6438 using show ∀ β : 𝒪, ∃ G ∈ aux_sym_10006 D, AuxStruct23.aux_sym_4778 D Γ (k * W) G ∧ G (aux_sym_47 β.1 y) ≠ 0 ∧
      ∀ δ : 𝒪, δ ≠ β → G (aux_sym_47 δ.1 y) = 0 from fun β => by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (hW ⟨β, rfl⟩)
    refine ⟨g β ^ k * (θ · (i β)) ^ d, mul_mem (pow_mem (S := aux_sym_10006 D) (aux_sym_6713 β) k) (pow_mem (S := aux_sym_10006 D) (aux_sym_4243 _).1 d),
      fun γ a x hx => ?_, mul_ne_zero (pow_ne_zero k (g2 β)) (pow_ne_zero d (hi β)), fun δ e =>
        mul_eq_zero_of_left (pow_eq_zero_iff aux_sym_5270.ne' |>.2 (aux_sym_8244 β _ ⟨δ, e, rfl⟩)) _⟩
    simp only [Pi.mul_apply, Pi.pow_apply]
    rw [l β γ a x hx, show θ (aux_sym_47 γ x) (i β) = D.aux_sym_9256 (aux_sym_364 D γ) x ^ k * θ x (i β) from (aux_sym_4243 _).2 γ (le a) x hx]
    ring
  have J := fun {γ x} (a : γ ∈ D.aux_sym_5807 3) (hx : x ∈ D.X) => pow_ne_zero (k * W) (aux_sym_8275 cn (aux_lem_7335 a) hx).1
  let f := ∑ β : 𝒪, (n β * D.aux_sym_9256 (aux_sym_364 D β.1) y ^ (k * W) / G β (aux_sym_47 β.1 y)) • G β
  have v : ∀ δ : 𝒪, aux_sym_10665.aux_sym_120 D δ (k * W) f y = n δ := fun δ => by
    unfold f
    rw [aux_sym_10665.aux_sym_120, div_eq_iff (J (o δ δ.2) hy), Finset.sum_apply, Finset.sum_eq_single δ (fun β _ d => by
      rw [Pi.smul_apply, aux_sym_6438 β δ d.symm, smul_zero]) (by simp)]
    exact div_mul_cancel₀ _ (a3 δ)
  refine ⟨W, f, sum_mem (S := aux_sym_10006 D) fun β _ => (aux_sym_10006 D).smul_mem (a1 β) _, fun γ a x hx => ?_, fun a p b q e =>
    Subtype.ext_iff.1 (hn (Nat.cast_injective (R := ℂ) ((v ⟨a, p⟩).symm.trans (e.trans (v ⟨b, q⟩)))))⟩
  unfold f
  rw [aux_sym_10665.aux_sym_120, div_eq_iff (J (le a) hx), Finset.sum_apply, Finset.sum_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun β _ => by rw [Pi.smul_apply, Pi.smul_apply, a2 β γ a x hx, smul_mul_assoc, mul_comm (G β x)]

omit c in
theorem aux_sym_5442 (lv : F.aux_sym_3085) (aux_sym_10256 : F.aux_sym_3740) (aux_sym_1771 : aux_sym_298.auxDef_11976) (aux_sym_9982 : AuxStruct23.auxDef_13616) (aux_sym_6886 : AuxStruct23.auxDef_11677) : mvpolyPolyComplexDef_8 := by
  classical
  intro D _ k r θ b
  obtain ⟨c, -⟩ := aux_sym_1771 D
  have aux_sym_4243 := b.2.2.1
  refine ⟨fun j f => ⟨fun h g a => aux_lem_6940 hc ce cn c lv aux_sym_9982 h a.1, fun P aux_sym_1403 h e => aux_lem_13426 hc ce cn c aux_sym_10256 h
    (aux_sym_1403.map (MvPolynomial.aeval fun i => (⟨_, (aux_sym_4243 i).1⟩ : aux_sym_10006 D)).toRingHom) fun γ a y hy => ?_⟩, fun ι _ j f h y hy => ?_⟩
  · have := e (D.aux_sym_9256 (aux_sym_364 D γ) y ^ k)⁻¹ _ (aux_sym_9938 (aux_lem_7335 a) hy)
    rw [show _ • θ (aux_sym_47 γ y) = θ y from funext fun i => (congrArg _ ((aux_sym_4243 i).2 γ a y hy)).trans
      (inv_mul_cancel_left₀ (pow_ne_zero k (aux_sym_8275 cn (aux_lem_7335 a) hy).1) _), inv_pow, ← pow_mul, ← div_eq_inv_mul] at this
    rw [Polynomial.map_map, ← this]
    exact congrArg (fun φ => eval _ (P.map φ)) (MvPolynomial.ringHom_ext (fun _ => by simp [ev]) fun _ => by simp [ev])
  obtain ⟨Γ, le, 𝒪, aux_sym_9003, aux_sym_6212, aux_sym_2337, aux_sym_4882, aux_sym_2799⟩ := aux_decl_327 (D.aux_sym_5807 3) (fun γ i (x : D.X) => aux_sym_10665.aux_sym_120 D γ (k * j i) (f i) x)
    ((Set.Finite.pi' fun i => (h i).2).subset (Set.image_subset_iff.2 fun γ a i => ⟨γ, a, rfl⟩)) fun a b g p e =>
      funext₂ fun i x => (aux_eq_lem_1253 cn a p x.2).symm.trans ((congrArg (· / _) (congrFun₂ e i ⟨_, aux_sym_9938 (aux_lem_7335 p) x.2⟩)).trans
        (aux_eq_lem_1253 cn b p x.2))
  have s1 : ∀ {w f x}, x ∈ D.X → aux_sym_10665.aux_sym_120 D 1 w f x = f x := fun hx => by rw [aux_eq_lem_1690, L.aux_eq_lem_9070, aux_lem_31686 cn hx]
  replace aux_sym_2799 := fun i γ a x hx => (congrFun₂ (aux_sym_2799 γ a) i ⟨x, hx⟩).trans (s1 hx)
  obtain ⟨j₁, f₁, m, l, inj⟩ := aux_decl_321 cn lv aux_sym_6886 b le aux_sym_6212 aux_sym_4882 hy
  have mv : ∀ γ ∈ D.aux_sym_5807 3, ∃ τ : Equiv.Perm 𝒪, ∀ {j f}, (∀ γ ∈ Γ, ∀ x ∈ D.X, aux_sym_10665.aux_sym_120 D γ (k * j) f x = f x) → ∀ y ∈ D.X, ∀ β : 𝒪,
      aux_sym_10665.aux_sym_120 D β (k * j) f (aux_sym_47 γ y) = (D.aux_sym_9256 (aux_sym_364 D γ) y ^ k) ^ j * aux_sym_10665.aux_sym_120 D (τ β) (k * j) f y := fun γ a => by
    choose τ t1 t2 using fun β : 𝒪 => aux_sym_2337 _ (mul_mem (aux_sym_6212 β β.2) a)
    refine ⟨.ofBijective (fun β => ⟨τ β, t1 β⟩) (Finite.injective_iff_bijective.1 fun β δ e => Subtype.ext (aux_sym_4882 _ β.2 _ δ.2 (by
      simpa [show τ β = τ δ from Subtype.ext_iff.1 e, mul_assoc] using mul_mem (t2 β) (inv_mem (t2 δ))))),
      fun l y hy β => ?_⟩
    rw [← pow_mul, mul_comm (_ ^ _)]
    exact (div_eq_iff (pow_ne_zero _ (aux_sym_8275 cn (aux_lem_7335 a) hy).1)).1 ((aux_eq_lem_1253 cn _ a hy).trans (aux_eq_lem_14531 cn l (aux_sym_6212 _ (t1 β)) (t2 β) hy))
  let F := fun β : 𝒪 => (⟨_, aux_mem_lem_2245 (k := k * j₁) hc ce cn c (aux_sym_6212 β β.2) m⟩ : aux_sym_10006 D)
  have mp : ∀ s x, (nodal s F).map (ev x) = nodal s fun β : 𝒪 => aux_sym_10665.aux_sym_120 D β (k * j₁) f₁ x := fun s x => by
    simp only [nodal, Polynomial.map_prod, Polynomial.map_sub, map_X, map_C]; rfl
  obtain ⟨P, hP⟩ := lift b (nodal Finset.univ F) (fun n => j₁ * ((Finset.univ : Finset 𝒪).card - n)) fun n γ a y hy => by
    obtain ⟨τ, t⟩ := mv γ a
    rw [mp, mp, funext (t l y hy), sc', ← pow_mul _ j₁]
    exact congrArg (_ * coeff · n) (Equiv.prod_comp τ fun β : 𝒪 => X - C (aux_sym_10665.aux_sym_120 D β (k * j₁) f₁ y))
  choose Q hQ using fun i => lift b (∑ β : 𝒪, C ⟨_, aux_mem_lem_2245 (k := k * j i) hc ce cn c (aux_sym_6212 β β.2) (h i).1⟩ *
    nodal (Finset.univ.erase β) F) (fun n => j i + j₁ * ((Finset.univ : Finset 𝒪).card - 1 - n)) fun n γ a y hy => by
    obtain ⟨τ, t⟩ := mv γ a
    simp only [Polynomial.map_sum, Polynomial.map_mul, map_C, mp, finsetSum_coeff, coeff_C_mul, Finset.mul_sum]
    refine Fintype.sum_equiv τ _ _ fun β => ?_
    rw [funext (t l y hy), sc', show ev (aux_sym_47 γ y) _ = _ from t (aux_sym_2799 i) y hy β, Finset.card_erase_of_mem (Finset.mem_univ β),
      pow_add, pow_mul _ j₁, mul_mul_mul_comm]
    exact congrArg (fun p => _ * (_ * coeff p n)) (Finset.prod_equiv τ (by simp) fun _ _ => rfl)
  choose d a a1 a2 using fun i => sum_eq_zero_lem_44 hc ce cn c (h i)
  choose R r1 r2 using fun i n => b.2.2.2.2 _ _ (mul_assoc k (j i) _ ▸ a1 i n)
  refine ⟨j₁, f₁, 𝒪, P, Q, fun i => X ^ d i + ∑ n, C (R i n) * X ^ (n : ℕ), ⟨m, (𝒪.finite_toSet.image _).subset
    (Set.image_subset_iff.2 fun γ a => (aux_sym_2337 γ a).imp fun β p => ⟨p.1, funext fun x => (aux_eq_lem_14531 cn l (aux_sym_6212 β p.1) p.2 x.2).symm⟩)⟩,
    aux_sym_9003, aux_sym_6212, inj, fun γ a => (aux_sym_2337 γ a).imp fun β p => ⟨p.1, fun x hx => ⟨aux_eq_lem_14531 cn l (aux_sym_6212 β p.1) p.2 hx, fun i =>
      aux_eq_lem_14531 cn (aux_sym_2799 i) (aux_sym_6212 β p.1) p.2 hx⟩⟩, fun i => monic_X_pow_add (degree_sum_fin_lt _), fun s x hx => ?_⟩
  have e : P.map (MvPolynomial.eval (s • θ x)) = nodal Finset.univ fun β : 𝒪 => s ^ j₁ * aux_sym_10665.aux_sym_120 D β (k * j₁) f₁ x :=
    Polynomial.ext fun n => by rw [hP s x hx, mp, sc', pow_mul]
  refine ⟨e.trans (Finset.prod_coe_sort 𝒪 fun β => X - C (s ^ j₁ * aux_sym_10665.aux_sym_120 D β (k * j₁) f₁ x)), fun i => ⟨?_, ?_⟩⟩
  · simp only [Polynomial.map_add, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_pow, map_C, map_X, eval_add,
      eval_pow, eval_X, eval_finsetSum, eval_mul, eval_C, aux_eq_lem_10476 (r1 i _), ← r2 i _ x hx]
    refine .trans ?_ (mul_eq_zero_of_right ((s ^ j i) ^ d i) (a2 i x hx))
    rw [mul_add, Finset.mul_sum, mul_pow]
    refine congrArg _ (Finset.sum_congr rfl fun n _ => ?_)
    rw [mul_pow, mul_mul_mul_comm, pow_mul, pow_sub_mul_pow _ n.2.le]
  · rw [← derivative_map, e, show (Q i).map _ = ∑ β : 𝒪, C (s ^ j i * aux_sym_10665.aux_sym_120 D β (k * j i) (f i) x) * nodal
      (Finset.univ.erase β) fun β : 𝒪 => s ^ j₁ * aux_sym_10665.aux_sym_120 D β (k * j₁) f₁ x from Polynomial.ext fun n => by
        simp only [hQ i s x hx, Polynomial.map_sum, Polynomial.map_mul, map_C, mp, finsetSum_coeff, coeff_C_mul,
          Finset.mul_sum, sc', Finset.card_erase_of_mem (Finset.mem_univ _), pow_add, pow_mul]
        exact Finset.sum_congr rfl fun _ _ => mul_mul_mul_comm _ _ _ _]
    exact aux_sym_9907 (fun β : 𝒪 => s ^ j i * aux_sym_10665.aux_sym_120 D β (k * j i) (f i) x) _ ⟨1, aux_sym_9003⟩ (congrArg _ (s1 hx)) (congrArg _ (s1 hx))

end aux_sym_6671.aux_sym_2962.K
