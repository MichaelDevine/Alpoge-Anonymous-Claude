import Proofs.MvPolynomial.MvpolyMatrixDet207
import Proofs.IntermediateField.IntermediateFieldMvpolyIdealDefs
import Proofs.MvPolynomial.MvpolyMatrixSubmoduleEq26
import Proofs.Matrix.MatrixDetFinrank16

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.G
open Matrix MvPolynomial Filter Topology Set aux_sym_6671.aux_sym_298 aux_sym_6671.aux_sym_122
open aux_sym_9078.F (aux_sym_4243 aux_sym_138 aux_sym_3151 aux_decl_106)
open aux_sym_2281.AuxNs3645 (aux_sym_10665)

theorem hom {κ : Type} {P : MvPolynomial κ ℂ} {k : ℕ} (h : P.IsHomogeneous k) (s : ℂ) (x : κ → ℂ) :
    eval (s • x) P = s ^ k * eval x P := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d u => ?_
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    ← h.degree_eq_sum_deg_support u]
  ring
theorem aux_eq_lem_8349 {A κ : Type} (θ : A → κ → ℂ) (c₀ : κ) (y : A) : aux_sym_138 θ c₀ y = (θ y c₀)⁻¹ • θ y :=
  funext fun _ => div_eq_inv_mul _ _
theorem eq_of_complex_option_lem_9 {n m : ℕ} (H : aux_sym_5046 n ℂ) (l : Option (Fin m) × Option (Fin m) → aux_sym_5046 n ℂ) (η : Fin m → ℂ) :
    aux_sym_10135 (fun a => H * l a) η = H * aux_sym_10135 l η := by simp only [aux_sym_10135, Finset.mul_sum, mul_smul_comm]

abbrev aux_sym_4990 (κ : Type) (n m : ℕ) := (Option κ ⊕ (Option (Fin m) × Option (Fin m)) × Fin n × Fin n) ⊕ Fin m ⊕ Fin n × Fin n
def aux_sym_3395 {κ R : Type} [CommRing R] {n m : ℕ} (z : aux_sym_4990 κ n m → R) : aux_sym_5046 n R :=
  ∑ a : Option (Fin m) × Option (Fin m), ((a.1.elim 1 fun i => z (.inr (.inl i))) * a.2.elim 1 fun i => z (.inr (.inl i))) •
    of fun p q => z (.inl (.inr (a, p, q)))
def aux_sym_1357 {κ : Type} {n : ℕ} (m : ℕ) (I : Ideal (MvPolynomial κ ℂ)) (π : aux_sym_5046 n ℂ) : Set (aux_sym_4990 κ n m → ℂ) :=
  {z | z ∘ Sum.inl ∘ Sum.inl ∘ some ∈ zeroLocus ℂ I ∧ (1 - π) * aux_sym_3395 z = 0 ∧ aux_sym_3395 z * (of fun p q => z (.inr (.inr (p, q)))) = π}
theorem mvpoly_complex_iff_of_ideal_lem {κ : Type} {n : ℕ} (m : ℕ) (I : Ideal (MvPolynomial κ ℂ)) (π : aux_sym_5046 n ℂ) :
    ∃ 𝓔 : Set (MvPolynomial (aux_sym_4990 κ n m) ℂ), ∀ z, (∀ f ∈ 𝓔, eval z f = 0) ↔ z ∈ aux_sym_1357 m I π := by
  refine ⟨rename (Sum.inl ∘ Sum.inl ∘ some) '' I ∪ ((range fun p : Fin n × Fin n => ((1 - π).map C * aux_sym_3395 X : aux_sym_5046 n (MvPolynomial (aux_sym_4990 κ n m) ℂ)) p.1 p.2) ∪
    range fun p : Fin n × Fin n => (aux_sym_3395 X * (of fun p q => X (.inr (.inr (p, q)))) - π.map C : aux_sym_5046 n (MvPolynomial (aux_sym_4990 κ n m) ℂ)) p.1 p.2), fun z => ?_⟩
  have e : ∀ p q, eval z (aux_sym_3395 X p q) = aux_sym_3395 z p q := fun p q => by
    simp only [aux_sym_3395, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, map_sum, map_mul, of_apply, eval_X]
    exact Finset.sum_congr rfl fun ⟨a, a'⟩ _ => by cases a <;> cases a' <;> simp
  simp only [mem_union, or_imp, forall_and, forall_mem_image, forall_mem_range, Prod.forall, eval_rename, Matrix.sub_apply π,
    Matrix.mul_apply, Matrix.sub_apply (aux_sym_3395 X * _), map_sub, map_sum, map_mul, e, map_apply, eval_C, of_apply, eval_X, sub_eq_zero]
  exact and_congr Iff.rfl (and_congr Matrix.ext_iff Matrix.ext_iff)

theorem aux_sym_1783 {σ τ : Type} (x : σ → ℂ) (y : τ → ℂ) (f : MvPolynomial σ ℂ) : eval (Sum.elim x y) (rename Sum.inl f) = eval x f :=
  eval_rename _ _ _
theorem of_complex_lem_270 {σ τ : Type} (x : σ → ℂ) (y : τ → ℂ) (f : MvPolynomial τ ℂ) : eval (Sum.elim x y) (rename Sum.inr f) = eval y f :=
  eval_rename _ _ _
def aux_sym_4184 {κ ν : Type} {n : ℕ} (x : κ → ℂ) (H : aux_sym_5046 n ℂ) (l : ν → aux_sym_5046 n ℂ) : κ ⊕ ν × Fin n × Fin n → ℂ :=
  Sum.elim x fun p => (H * l p.1) p.2.1 p.2.2
theorem complex_iff_of_mvpoly_ideal_lem {κ : Type} {n m : ℕ} {I : Ideal (MvPolynomial κ ℂ)} {π H : aux_sym_5046 n ℂ} {x : Option κ → ℂ} {l}
    {r : Fin m ⊕ Fin n × Fin n → ℂ} : Sum.elim (aux_sym_4184 x H l) r ∈ aux_sym_1357 m I π ↔ x ∘ some ∈ zeroLocus ℂ I ∧
      (1 - π) * (H * aux_sym_10135 l fun i => r (.inl i)) = 0 ∧ (H * aux_sym_10135 l fun i => r (.inl i)) * (of fun p q => r (.inr (p, q))) = π := by
  rw [← eq_of_complex_option_lem_9]; rfl
theorem aux_sym_4537 {n : ℕ} {H π p : aux_sym_5046 n ℂ} (d : H.det ≠ 0) (aux_sym_9368 : π * H * p = H * p) (aux_sym_9616 : p * H⁻¹ * π = H⁻¹ * π) (Q u : aux_sym_5046 n ℂ) :
    ((1 - π) * (H * Q) = 0 ∧ H * Q * u = π → (1 - p) * Q = 0 ∧ ∃ u, Q * u = p) ∧
      ((1 - p) * Q = 0 ∧ Q * u * p = p → (1 - π) * (H * Q) = 0 ∧ H * Q * (u * H⁻¹ * π) = π) := by
  have cn := fun A : aux_sym_5046 n ℂ => nonsing_inv_mul_cancel_left H A d.isUnit
  simp only [sub_mul, one_mul, sub_eq_zero]
  refine ⟨fun ⟨aux_sym_619, aux_sym_2634⟩ => ⟨?_, u * (H * p), (cn _).symm.trans ?_⟩, fun ⟨aux_sym_1323, aux_sym_1492⟩ => ⟨?_, ?_⟩⟩
  · have e : Q = H⁻¹ * π * (H * Q) := by rw [mul_assoc, ← aux_sym_619, cn]
    calc Q = H⁻¹ * π * (H * Q) := e
      _ = p * (H⁻¹ * π * (H * Q)) := by rw [← mul_assoc p, ← mul_assoc p, aux_sym_9616]
      _ = p * Q := by rw [← e]
  · rw [show H * (Q * (u * (H * p))) = H * Q * u * H * p by simp only [mul_assoc], aux_sym_2634, aux_sym_9368, cn]
  · calc H * Q = H * p * Q := by rw [mul_assoc, ← aux_sym_1323]
      _ = π * H * p * Q := by rw [aux_sym_9368]
      _ = π * (H * Q) := by rw [mul_assoc, ← aux_sym_1323, mul_assoc]
  · calc H * Q * (u * H⁻¹ * π) = H * Q * (u * (p * H⁻¹ * π)) := by rw [aux_sym_9616, mul_assoc u]
      _ = H * (Q * u * p * H⁻¹ * π) := by simp only [mul_assoc]
      _ = π := by rw [aux_sym_1492, aux_sym_9616, mul_nonsing_inv_cancel_left _ _ d.isUnit]

theorem complex_exists_of_mvpoly_det_lem {ι κ μ : Type} (ν : Type) [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν] {n : ℕ} {Ω : Set (ι → ℂ)}
    {x : (ι → ℂ) → κ → ℂ} {H : (ι → ℂ) → aux_sym_5046 n ℂ} {aux_sym_10491 : μ → (ι → ℂ) → ι → ℂ} {a : μ → κ → MvPolynomial κ ℂ}
    {B : μ → aux_sym_5046 n (MvPolynomial κ ℂ)} (op : IsOpen Ω)
    (on : ∀ z, (∀ f, (∀ v ∈ Ω, eval (x v) f = 0) → eval z f = 0) → ∃ v ∈ Ω, x v = z)
    (g : ∀ v ∈ Ω, (∀ o, AnalyticAt ℂ (fun v => x v o) v) ∧ (H v).det ≠ 0 ∧ (∀ p q, AnalyticAt ℂ (fun v => H v p q) v) ∧
      (∀ z, ∃ r : μ → ℂ, z = ∑ k, r k • aux_sym_10491 k v) ∧ ∀ k, AnalyticAt ℂ (aux_sym_10491 k) v ∧
        (∀ o, fderiv ℂ (fun v => x v o) v (aux_sym_10491 k v) = eval (x v) (a k o)) ∧
        ∀ p q, fderiv ℂ (fun v => H v p q) v (aux_sym_10491 k v) = ((B k).map (eval (x v)) * H v) p q) :
    ∃ a', AuxNs3740 Ω (fun (l : ν → aux_sym_5046 n ℂ) v => aux_sym_4184 (x v) (H v) l) aux_sym_10491 a' := by
  have aux_sym_5420 : ∀ l : ν → aux_sym_5046 n ℂ, ∀ v ∈ Ω, ∀ i, AnalyticAt ℂ (fun v => aux_sym_4184 (x v) (H v) l i) v := fun l v u => by
    rintro (o | p)
    exacts [(g v u).1 o, aux_sym_10665.mul (g v u).2.2.1 (aux_sym_10665.const _) _ _]
  refine ⟨fun k => Sum.elim (fun o => rename Sum.inl (a k o)) fun p => ∑ r, rename Sum.inl (B k p.2.1 r) * X (.inr (p.1, r, p.2.2)),
    op, ⟨fun l v u => analyticAt_pi_iff.2 (aux_sym_5420 l v u), fun k v u => ((g v u).2.2.2.2 k).1⟩, fun v u => (g v u).2.2.2.1,
    fun l k v u => ?_, fun z u => ?_⟩
  · obtain ⟨-, -, x1, -, aux_sym_9368⟩ := g v u
    rw [fderiv_pi fun i => (aux_sym_5420 l v u i).differentiableAt]
    funext i
    rcases i with o | p
    · exact ((aux_sym_9368 k).2.1 o).trans (aux_sym_1783 _ _ _).symm
    · refine (DFunLike.congr_fun (HasFDerivAt.fun_sum (u := Finset.univ) fun r _ =>
        (x1 p.2.1 r).differentiableAt.hasFDerivAt.mul_const (l p.1 r p.2.2)).fderiv (aux_sym_10491 k v)).trans ?_
      simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, (aux_sym_9368 k).2.2, Sum.elim_inr,
        map_sum, map_mul, aux_sym_4184, aux_sym_1783, eval_X, mul_comm (l p.1 _ _)]
      exact congrFun (congrFun (Matrix.mul_assoc ((B k).map (eval (x v))) (H v) (l p.1)) p.2.1) p.2.2
  · obtain ⟨v, aux_sym_2778, h_step_28263⟩ := on (z ∘ Sum.inl) fun f y => (eval_rename Sum.inl z f).symm.trans (u (rename Sum.inl f)
      fun l v m => (aux_sym_1783 _ _ _).trans (y v m))
    refine ⟨fun a => (H v)⁻¹ * of fun p q => z (.inr (a, p, q)), v, aux_sym_2778, funext ?_⟩
    rintro (o | p)
    exacts [congrFun h_step_28263 o, congrFun (congrFun (mul_nonsing_inv_cancel_left _ _ (g v aux_sym_2778).2.1.isUnit) _) _]

set_option maxHeartbeats 800000 in
theorem aux_sym_3431 (aux_sym_5336 : aux_sym_9078.F.AuxNs249) (aux_sym_5555 : aux_sym_9078.F.AuxNs452) (aux_sym_6806 : aux_sym_9078.F.aux_sym_8323) (n1 : aux_sym_9078.F.aux_sym_10678) (t1 : aux_sym_9078.aux_sym_2976) : auxDef_11621 := by
  intro aux_sym_11031 aux_sym_6753 aux_sym_7426 sec aux_sym_3953 aux_sym_866 rel aux_sym_8219 as alg lv aux_sym_6849 D M κ _ θ 𝒯 m0 aux_sym_9946 bs V hV
  classical
  obtain ⟨c, -⟩ := aux_sym_6753 D
  obtain ⟨hN, aux_sym_6806⟩ := aux_sym_6806 _ _ _ _ _ bs.model
  obtain ⟨aux_sym_7635, aux_sym_4725, aux_sym_5959, aux_sym_6145, aux_sym_8537⟩ := n1 _ _ _ hN
  obtain ⟨s0, aux_sym_5928⟩ := aux_sym_8219 D M κ θ 𝒯 m0 aux_sym_9946 bs
  replace alg := alg D M κ θ 𝒯 m0 aux_sym_9946 bs
  choose 𝓡 mU r1 r2 using rel D M κ θ 𝒯 m0 aux_sym_9946 bs
  have aux_sym_10903 : ∀ {Z}, aux_sym_9078.F.aux_sym_223 D.X (aux_sym_4243 θ) Z → Z ⊆ D.X := fun ⟨_, _, e⟩ _ u => (e.subset u).1
  have aux_sym_8275 : ∀ {k} {P : MvPolynomial κ ℂ}, P.IsHomogeneous k → aux_sym_9078.F.aux_sym_223 D.X (aux_sym_4243 θ) {y ∈ D.X | eval (θ y) P = 0} :=
    fun {k P} h => ⟨{fun y => eval (θ y) P}, singleton_subset_iff.2 ⟨k, P, h, fun _ => trivial, rfl⟩, by simp⟩
  have aux_sym_3724 : ∀ {W S}, IsLeast {S | aux_sym_10315 D M S ∧ W ⊆ S} S → aux_sym_9078.F.aux_sym_3781 D.X (aux_sym_4243 θ) (aux_sym_10315 D M) W =
      (aux_sym_9078.F.dim D.X (aux_sym_4243 θ) S : ℤ) - aux_sym_9078.F.dim D.X (aux_sym_4243 θ) W := fun {W S} h => congrArg (fun k : ℕ => (k : ℤ) - aux_sym_9078.F.dim D.X (aux_sym_4243 θ) W)
    (IsLeast.csInf_eq ⟨⟨S, h.1.1, h.1.2, rfl⟩, by rintro _ ⟨T, u, v, rfl⟩; exact aux_sym_6145 _ _ (h.2 ⟨u, v⟩)⟩)
  have dl : ∀ {W S}, aux_sym_10315 D M S → W ⊆ S → aux_sym_9078.F.aux_sym_3781 D.X (aux_sym_4243 θ) (aux_sym_10315 D M) W ≤
      (aux_sym_9078.F.dim D.X (aux_sym_4243 θ) S : ℤ) - aux_sym_9078.F.dim D.X (aux_sym_4243 θ) W := fun {W S} u v =>
    sub_le_sub_right (Int.ofNat_le.2 (Nat.sInf_le (by exact ⟨S, u, v, rfl⟩))) _
  have h_step_6922 : ∀ {W S}, aux_sym_9078.F.auxDef_14139 D.X (aux_sym_4243 θ) W → aux_sym_9078.F.auxDef_14139 D.X (aux_sym_4243 θ) S → W ⊆ S →
      aux_sym_9078.F.dim D.X (aux_sym_4243 θ) S ≤ aux_sym_9078.F.dim D.X (aux_sym_4243 θ) W → W = S := fun {W S} u v x y =>
    by_contra fun n => ((aux_sym_8537 W u).2 S v (x.ssubset_of_ne n)).not_ge y
  have : Countable (aux_sym_5898 D.n) := Function.Surjective.countable (f := fun s : Finset (aux_sym_3583 D.n ℚ) => Submodule.span ℚ (s : Set (aux_sym_3583 D.n ℚ)))
    fun U => IsNoetherian.noetherian U
  obtain ⟨en, aux_sym_9403⟩ := exists_surjective_nat (aux_sym_5898 D.n)
  by_contra con
  choose W hW using fun n => not_forall.1 fun u => con ⟨en '' Iic n, (finite_Iic n).image en, u⟩
  have op := fun n => (Classical.not_imp.1 (hW n)).1
  choose S hS using fun n => s0.2 _ (op n).1
  suffices ∃ U, ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), ∃ y, D.aux_sym_5787 U y ∧ S n = aux_sym_1032 (D.aux_sym_5807 M) (D.aux_sym_179 U y) by
    obtain ⟨U, h⟩ := this
    obtain ⟨k, rfl⟩ := aux_sym_9403 U
    obtain ⟨n, ⟨y, u, v⟩, x⟩ := (h.and ((eventually_ge_atTop k).filter_mono Nat.hyperfilter_le_atTop)).exists
    exact hW n fun _ => ⟨_, ⟨k, x, rfl⟩, y, u, v ▸ hS n⟩
  generalize hyperfilter ℕ = 𝒰
  clear hW con
  obtain ⟨w, hw⟩ := eventually_filter_eq_lem_25 𝒰 (fun n => aux_sym_9078.F.dim D.X (aux_sym_4243 θ) (W n)) (finite_Iic _) fun n => aux_sym_6145 _ _ (op n).2.1
  obtain ⟨m, hm⟩ := eventually_filter_eq_lem_25 𝒰 (fun n => aux_sym_9078.F.dim D.X (aux_sym_4243 θ) (S n)) (finite_Iic _) fun n => aux_sym_6145 _ _ (aux_sym_10903 (s0.1 _ (hS n).1.1).1)
  rcases w with _ | w
  · refine ⟨⊥, hw.mono fun n u => ?_⟩
    obtain ⟨y, hy⟩ := (op n).1.2.1
    have o := aux_lem_18342 (aux_sym_10903 (op n).1.1 hy)
    have e := h_step_6922 (alg ⊥ y o).1 (op n).1 (by
      rintro _ ⟨γ, g1, x, x1, rfl⟩
      obtain rfl : x = y := sub_eq_zero.1 (aux_lem_7492 LinearMap.id ⊥ (fun a v => by
        rw [(Submodule.mem_bot ℚ).1 v]; exact funext fun _ => Rat.cast_zero) x1.2)
      have aux_sym_4537 := aux_sym_7798 (((lv D M).1 γ).1 g1).1 x1.1
      obtain ⟨r, -, e⟩ := (bs.sep x x1.1 _ aux_sym_4537).2 ⟨γ, g1, rfl⟩
      obtain ⟨T, t1, t2⟩ := (op n).1.1
      refine t2.superset ⟨aux_sym_4537, fun f v => ?_⟩
      have z := (t2.subset hy).2 f v
      obtain ⟨k, P, p1, -, rfl⟩ := t1 v
      exact (congrArg (eval · P) e).trans ((hom p1 _ _).trans (mul_eq_zero_of_right _ z))) (u.le.trans (Nat.zero_le _))
    exact ⟨y, o, ((hS n).2 ⟨⟨⊥, y, o, rfl⟩, e.superset⟩).antisymm (e.subset.trans (hS n).1.2)⟩
  obtain ⟨Z₁, aux_sym_7014, aux_sym_619⟩ := hN.wf {Z | aux_sym_9078.F.aux_sym_223 D.X (aux_sym_4243 θ) Z ∧ ∀ᶠ n in (𝒰 : Filter ℕ), W n ⊆ Z}
    ⟨V, hV.1, .of_forall fun n => (op n).2.1⟩ fun _ u => u.1
  obtain ⟨y₁, hy₁⟩ : Z₁.Nonempty := aux_sym_7014.2.exists.elim fun n u => (op n).1.2.1.mono u
  obtain ⟨c₀, k, h, H, aux_sym_10491, a, B, g1, g2, aux_sym_8244, aux_sym_10718, aux_sym_1654⟩ := aux_sym_7426 D M κ θ 𝒯 m0 aux_sym_9946 bs c y₁ (aux_sym_10903 aux_sym_7014.1 hy₁)
  have hh : ∀ᶠ n in (𝒰 : Filter ℕ), ¬ W n ⊆ {y ∈ D.X | eval (θ y) h = 0} := Ultrafilter.eventually_not.2 fun u =>
    g2 (aux_sym_619 ⟨aux_sym_7635 _ _ aux_sym_7014.1 (aux_sym_8275 g1), (aux_sym_7014.2.and u).mono fun _ v => subset_inter v.1 v.2⟩ inter_subset_left hy₁).2.2
  have h0 : ∀ y ∈ D.X, eval (θ y) h ≠ 0 → θ y c₀ ≠ 0 := fun y u v => by
    have := aux_sym_1654 _ (c.bij.2 y u).1
    rw [(c.bij.2 y u).2.1] at this
    exact (this v).1
  have aux_sym_10587 : ∀ {Z}, aux_sym_9078.F.aux_sym_223 D.X (aux_sym_4243 θ) Z → ∀ v ∈ c.Ω, c.pt v ∉ Z → ∀ᶠ v' in 𝓝 v, v' ∈ c.Ω ∧ c.pt v' ∉ Z :=
    fun ⟨T, t1, t2⟩ v u x => by
      obtain ⟨f, f1, f2⟩ : ∃ f ∈ T, f (c.pt v) ≠ 0 := by_contra fun n => x (t2.superset ⟨(c.bij.1 v u).1, fun f y =>
        by_contra fun z => n ⟨f, y, z⟩⟩)
      obtain ⟨k, P, -, -, rfl⟩ := t1 f1
      exact Eventually.and (c.op.1.mem_nhds u) (((complex_aeval_of_mvpoly_lem_2 (γ := fun v => θ (c.pt v)) (fun i => aux_sym_8244 i v u) P).continuousAt.eventually_ne
        f2).mono fun v' y z => y ((t2.subset z).2 _ f1))
  let φ := fun (l : Option (Fin m) × Option (Fin m) → aux_sym_5046 D.n ℂ) (v : Fin c.N → ℂ) => aux_sym_4184 (auxDef_12943 θ c₀ h (c.pt v)) (H v) l
  obtain ⟨a', F⟩ : ∃ a', AuxNs3740 {v ∈ c.Ω | eval (θ (c.pt v)) h ≠ 0} φ aux_sym_10491 a' := complex_exists_of_mvpoly_det_lem _ (a := a) (B := B)
    (isOpen_iff_mem_nhds.2 fun v u => (aux_sym_10587 (aux_sym_8275 g1) v u.1 fun x => u.2 x.2).mono fun v' x =>
      ⟨x.1, fun y => x.2 ⟨(c.bij.1 _ x.1).1, y⟩⟩) (fun z u => by
      obtain ⟨y, aux_sym_2778, y2, h_step_28263⟩ := aux_sym_10718 z fun f x => u f fun v m => x _ (c.bij.1 v m.1).1 m.2
      rw [← (c.bij.2 y aux_sym_2778).2.1] at y2 h_step_28263
      exact ⟨_, ⟨(c.bij.2 y aux_sym_2778).1, y2⟩, h_step_28263⟩) fun v u => by
    obtain ⟨x0, x1, aux_sym_9368, -, -, aux_sym_9616⟩ := aux_sym_1654 v u.1 u.2
    have r := fun i => (aux_sym_8244 i v u.1).div (aux_sym_8244 c₀ v u.1) x0
    refine ⟨?_, x1, aux_sym_9368, aux_sym_9616⟩
    rintro (_ | i)
    · exact (complex_aeval_of_mvpoly_lem_2 (γ := fun v => aux_sym_138 θ c₀ (c.pt v)) r h).inv (show eval _ h ≠ 0 by
        rw [aux_eq_lem_8349, hom g1]; exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero x0)) u.2)
    · exact r i
  replace F := F.ext (ρ := Fin m ⊕ Fin D.n × Fin D.n)
  have aux_sym_1489 : ∃ y ∈ V, θ y c₀ ≠ 0 := hh.exists.elim fun n u => (not_subset.1 u).elim fun y v =>
    ⟨y, (op n).2.1 v.1, h0 y (aux_sym_10903 (op n).1.1 v.1) fun x => v.2 ⟨aux_sym_10903 (op n).1.1 v.1, x⟩⟩
  replace aux_sym_5555 := (aux_sym_5555 _ _ _ _ _ bs.model).2 c₀
  have aux_sym_6617 : ∀ y ∈ D.X, θ y c₀ ≠ 0 → aux_sym_138 θ c₀ y ∈ zeroLocus ℂ (aux_sym_3151 θ c₀ V) → y ∈ V := fun y u v x =>
    (aux_sym_5555.1 V hV aux_sym_1489).2.1.subset ⟨u, fun Q q k e => (mul_eq_zero.1 ((hom e _ _).symm.trans ((congrArg (eval · Q)
      (aux_eq_lem_8349 θ c₀ y).symm).trans (x Q q)))).resolve_left (pow_ne_zero _ (inv_ne_zero v))⟩
  have zc : ∀ l (v : Fin c.N ⊕ Fin m ⊕ Fin D.n × Fin D.n → ℂ), v ∘ Sum.inl ∈ c.Ω → eval (θ (c.pt (v ∘ Sum.inl))) h ≠ 0 →
      Sum.elim (φ l (v ∘ Sum.inl)) (v ∘ Sum.inr) ∈ aux_sym_1357 m (aux_sym_3151 θ c₀ V) (D.aux_sym_68 D.y₀) →
      c.pt (v ∘ Sum.inl) ∈ V ∧ AuxNs3155 D (c.pt (v ∘ Sum.inl)) (aux_sym_10135 l fun i => v (.inr (.inl i))) := fun l v u x z => by
    obtain ⟨x0, x1, -, aux_sym_9368, aux_sym_9616, -⟩ := aux_sym_1654 _ u x
    exact (complex_iff_of_mvpoly_ideal_lem.1 z).imp (aux_sym_6617 _ (c.bij.1 _ u).1 x0) (aux_sym_4537 x1 aux_sym_9368 aux_sym_9616 _ _).1
  have G : ∀ n, aux_sym_9078.F.dim D.X (aux_sym_4243 θ) (W n) = w + 1 ∧ aux_sym_9078.F.dim D.X (aux_sym_4243 θ) (S n) = m ∧
      ¬ W n ⊆ {y ∈ D.X | eval (θ y) h = 0} → ∃ (l : Option (Fin m) × Option (Fin m) → aux_sym_5046 D.n ℂ) (j : Fin (w + 1) → κ)
      (s : (Fin (w + 1) → ℂ) → Fin c.N ⊕ Fin m ⊕ Fin D.n × Fin D.n → ℂ) (W' : Set (aux_sym_3583 D.n ℝ)), aux_sym_9078.F.aux_sym_223 D.X (aux_sym_4243 θ) W' ∧
      {y ∈ D.X | eval (θ y) h = 0} ⊆ W' ∧ (∀ y ∈ V, y ∉ W' → ∀ z, AuxNs3155 D y (aux_sym_10135 l z) → y ∈ W n) ∧ AnalyticAt ℂ s 0 ∧
      ∀ᶠ τ in 𝓝 0, (s τ ∘ Sum.inl ∈ c.Ω ∧ c.pt (s τ ∘ Sum.inl) ∉ W') ∧
        Sum.elim (φ l (s τ ∘ Sum.inl)) (s τ ∘ Sum.inr) ∈ aux_sym_1357 m (aux_sym_3151 θ c₀ V) (D.aux_sym_68 D.y₀) ∧
        ∀ i, aux_sym_138 θ c₀ (c.pt (s τ ∘ Sum.inl)) (j i) = aux_sym_138 θ c₀ (c.pt (s 0 ∘ Sum.inl)) (j i) + τ i := fun n ⟨e1, e2, aux_sym_7858⟩ => by
    obtain ⟨⟨U, y, o, aux_sym_5370⟩, sub⟩ := (hS n).1
    obtain ⟨f1, f2⟩ := aux_sym_4725 _ (aux_sym_7635 _ _ hV.1 (s0.1 _ (hS n).1.1).1)
    obtain ⟨aux_sym_2616, aux_sym_9157⟩ := aux_sym_5959 _ ((f1.diff (t := {W n})).insert {y ∈ D.X | eval (θ y) h = 0}) (by
      rintro _ (rfl | u); exacts [aux_sym_8275 g1, u.1.1.1.1])
    have aux_sym_6682 := subset_sUnion_of_mem (mem_insert {y ∈ D.X | eval (θ y) h = 0}
      ({Y | Maximal (fun Y => aux_sym_9078.F.auxDef_14139 D.X (aux_sym_4243 θ) Y ∧ Y ⊆ V ∩ S n) Y} \ {W n}))
    have sc := sec D M κ θ 𝒯 m0 aux_sym_9946 bs c (W n) _ c₀ U y (op n).1 aux_sym_2616 (fun u => by
      obtain ⟨Y, rfl | ⟨aux_sym_2778, y2⟩, v⟩ := aux_sym_9157 _ (op n).1 u
      · exact aux_sym_7858 v
      have x := v.ssubset_of_ne (Ne.symm y2)
      have x1 := ((op n).2.2 Y aux_sym_2778.1.1 x (aux_sym_2778.1.2.trans inter_subset_left)).trans_le (dl (hS n).1.1 (aux_sym_2778.1.2.trans inter_subset_right))
      have aux_sym_9368 := (aux_sym_8537 _ (op n).1).2 Y aux_sym_2778.1.1 x
      rw [aux_sym_3724 (hS n)] at x1
      omega) (fun x u v => h0 x u fun z => v (aux_sym_6682 ⟨u, z⟩)) o (aux_sym_5370 ▸ sub)
    rw [e1] at sc
    obtain ⟨γ, h_step_37974, j, s, a1, a2, a3, aux_sym_6438⟩ := sc
    obtain ⟨o', aux_sym_755, aux_sym_6595, -⟩ := aux_sym_6849 D D _ U y ((lv D M).2 γ (((lv D M).1 γ).1 h_step_37974).1) o
    have ch := aux_sym_3953 D c _ _ o'
    rw [aux_sym_6595, ← (alg U y o).2, ← aux_sym_5370, e2, ← aux_sym_755, aux_eq_lem_9447] at ch
    obtain ⟨l, η, R, c1, c2⟩ := ch
    have aux_sym_6135 := a1.continuousAt.eventually (aux_sym_10587 aux_sym_2616 _ a2 a3)
    have nz := fun v (u : v ∈ c.Ω) => mt fun z : eval (θ (c.pt v)) h = 0 => @aux_sym_6682 (c.pt v) ⟨(c.bij.1 v u).1, z⟩
    refine ⟨l, j, fun τ => Sum.elim (s τ) (Sum.elim (η (s τ)) fun p => (R (s τ) * (H (s τ))⁻¹ * D.aux_sym_68 D.y₀) p.1 p.2), _, aux_sym_2616, aux_sym_6682,
      fun x u v z q => ?_, analyticAt_pi_iff.2 ?_, (aux_sym_6135.and aux_sym_6438).mono fun τ u => ⟨u.1, ?_, u.2.2⟩⟩
    · obtain ⟨x', aux_sym_1323, rfl⟩ := c1 x (aux_sym_10903 hV.1 u) z q
      obtain ⟨Y, aux_sym_2778, y2⟩ := f2.subset ⟨u, aux_sym_5370.superset ⟨γ, h_step_37974, x', aux_sym_1323, rfl⟩⟩
      exact by_contra fun nn => v ⟨Y, Or.inr ⟨aux_sym_2778, fun e => nn (e.subset y2)⟩, y2⟩
    · have x := aux_sym_1654 _ a2 (nz _ a2 a3)
      rintro (i | i | p)
      exacts [analyticAt_pi_iff.1 a1 i, analyticAt_pi_iff.1 ((c2 _ a2).1.comp a1) i,
        (((aux_sym_10665.mul (c2 _ a2).2.1 (aux_sym_10665.aux_decl_130 x.2.2.1 x.2.1)).mul (aux_sym_10665.const _)) p.1 p.2).comp a1]
    obtain ⟨x0, x1, -, aux_sym_9368, aux_sym_9616, -⟩ := aux_sym_1654 _ u.1.1 (nz _ u.1.1 u.1.2)
    exact complex_iff_of_mvpoly_ideal_lem.2 ⟨fun f v => v _ ⟨_, ⟨(op n).2.1 u.2.1.1, x0⟩, rfl⟩, (aux_sym_4537 x1 aux_sym_9368 aux_sym_9616 _ _).2 ((c2 _ u.1.1).2.2 u.2.1.2)⟩
  have : Nonempty κ := ⟨c₀⟩
  choose! l j s W' aux_sym_10825 G2 aux_sym_8878 aux_sym_2249 aux_sym_6404 using G
  obtain ⟨j₀, hj⟩ := eventually_filter_eq_lem_25 𝒰 j finite_univ fun _ => trivial
  obtain ⟨A, hA⟩ := aux_lem_16031 (aux_sym_3151 θ c₀ V : Set (MvPolynomial κ ℂ))
  have P := hw.and (hm.and hh)
  obtain ⟨l₀, β, t₀, aux_sym_3389, aux_sym_8407, aux_sym_6691, aux_sym_5404, b, aux_sym_9087, aux_sym_7089⟩ := mvpoly_ideal_eq_zero_of_analytic_lem aux_sym_11031 F (Sum.inl ∘ Sum.inl ∘ some) j₀ 𝒰 l s (mvpoly_complex_iff_of_ideal_lem m (aux_sym_3151 θ c₀ V) (D.aux_sym_68 D.y₀))
    ((countable_iUnion fun U => (𝓡 U).countable_toSet).union (A.countable_toSet.image (rename Sum.inr)))
    ((P.and hj).mono fun n u => ⟨aux_sym_2249 n u.1, ⟨(aux_sym_6404 n u.1).self_of_nhds.1.1, fun z => (aux_sym_6404 n u.1).self_of_nhds.1.2
      (G2 n u.1 ⟨(c.bij.1 _ (aux_sym_6404 n u.1).self_of_nhds.1.1).1, z⟩)⟩, (aux_sym_6404 n u.1).mono fun τ v => ⟨v.2.1, u.2 ▸ v.2.2⟩⟩)
  have hβ : aux_sym_9078.aux_sym_8435 β := differentiableOn_pi.1 aux_sym_8407.differentiableOn
  have aux_sym_8474 : D.AuxNs4853 fun t => c.pt (β t ∘ Sum.inl) := ⟨fun i => (DifferentiableOn.fun_sum (u := Finset.univ) fun r _ =>
    (hβ (.inl r)).const_mul (c.B i r)).congr fun t u =>
      (congrFun (c.bij.2 _ (c.bij.1 _ (aux_sym_5404 t u).1.1).1).2.2 i).symm.trans (by rw [(c.bij.1 _ (aux_sym_5404 t u).1.1).2]; rfl),
    fun t u => (c.bij.1 _ (aux_sym_5404 t u).1.1).1, t₀, aux_sym_3389, fun e => aux_sym_6691 (congrArg (aux_sym_138 θ c₀) e)⟩
  have aux_sym_517 := fun t u => (aux_sym_1654 _ (aux_sym_5404 t u).1.1 (aux_sym_5404 t u).1.2).1
  obtain ⟨U, o, u1, aux_sym_8753⟩ := as D M κ θ 𝒯 m0 aux_sym_9946 bs _ c₀ aux_sym_8474 aux_sym_517
  have aux_sym_9366 : ∀ p : Fin D.n × Fin D.n, ∃ f : MvPolynomial (Fin m) ℂ, ∀ z, eval z f = aux_sym_10135 l₀ z p.1 p.2 := fun p =>
    ⟨∑ a : Option (Fin m) × Option (Fin m), a.1.elim 1 X * a.2.elim 1 X * C (l₀ a p.1 p.2), fun z => by
      simp only [aux_sym_10135, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, map_sum, map_mul, eval_C]
      exact Finset.sum_congr rfl fun ⟨a, a'⟩ _ => by cases a <;> cases a' <;> simp⟩
  have hq : aux_sym_9078.aux_sym_8435 (aux_sym_9078.aux_sym_6188 fun t => aux_sym_10135 l₀ fun i => β t (.inr (.inl i))) := fun p => (aux_sym_9366 p).elim fun f e =>
    DifferentiableOn.congr (fun t u => (complex_aeval_of_mvpoly_lem_2 (γ := fun t i => β t (.inr (.inl i)))
      (fun i => analyticAt_pi_iff.1 (aux_sym_8407 t u) _) f).differentiableAt.differentiableWithinAt) fun t _ => (e _).symm
  have aux_sym_527 := aux_sym_8753 _ b (aux_sym_866 D _ _ _ aux_sym_8474 hq (fun t u => (zc l₀ _ (aux_sym_5404 t u).1.1 (aux_sym_5404 t u).1.2 (aux_sym_5404 t u).2).2)
    ((t1 _ _ _ (fun t i => β t (.inr (.inl i))) _ (fun i => hβ _) hq (card_lem_15 _)).2 fun p => (aux_sym_9366 p).elim fun f e =>
      ⟨Polynomial.X - Polynomial.C f, ⟨0, Metric.mem_ball_self one_pos, ((Polynomial.monic_X_sub_C f).map _).ne_zero⟩,
        fun t _ => by simp [e, aux_sym_9078.aux_sym_6188]⟩)) aux_sym_9087
  rw [Fintype.card_fin, r1 U _ o] at aux_sym_527
  have z0 := Metric.mem_ball_self (x := (0 : ℂ)) one_pos
  have aux_sym_1252 : ∀ p ∈ D.X, ∀ q ∈ D.X, θ p c₀ ≠ 0 → θ q c₀ ≠ 0 → ((∀ f ∈ 𝓡 U, eval (Sum.elim (aux_sym_138 θ c₀ p) (aux_sym_138 θ c₀ q)) f = 0) ↔
      ∃ y, D.aux_sym_5787 U y ∧ p ∈ aux_sym_1032 (D.aux_sym_5807 M) {y} ∧ q ∈ aux_sym_1032 (D.aux_sym_5807 M) (D.aux_sym_179 U y)) :=
    fun p u q v x y => by rw [aux_eq_lem_8349, aux_eq_lem_8349]; exact r2 U p u q v _ _ (inv_ne_zero x) (inv_ne_zero y)
  refine ⟨U, (P.and aux_sym_7089).mono fun n u => ?_⟩
  obtain ⟨τ, ⟨Y, aux_sym_2778, y2, h_step_28263⟩, v⟩ := (u.2.and_eventually (aux_sym_6404 n u.1)).exists
  have aux_sym_861 := (c.bij.1 _ v.1.1).1
  have h_step_31830 : ∀ q ∈ Y, q ∈ zeroLocus ℂ (aux_sym_3151 θ c₀ V) := fun q x => (hA q).1 fun f y => (of_complex_lem_270 _ q f).symm.trans
    ((y2 q x).1 _ (Or.inr ⟨f, y, rfl⟩) ((of_complex_lem_270 _ _ f).trans ((hA _).2 (aux_sym_5404 t₀ aux_sym_3389).2.1 f y)))
  have aux_sym_5737 : ∃ y ∈ W n, θ y c₀ ≠ 0 := (not_subset.1 u.1.2.2).imp fun y v =>
    ⟨v.1, h0 y (aux_sym_10903 (op n).1.1 v.1) fun x => v.2 ⟨aux_sym_10903 (op n).1.1 v.1, x⟩⟩
  have h_step_27514 : vanishingIdeal ℂ Y ≤ aux_sym_3151 θ c₀ (W n) := by_contra fun nn => by
    obtain ⟨g, aux_sym_6713, aux_sym_7426⟩ := mvpoly_complex_ne_zero_of_ideal_lem_3 aux_sym_5336 (aux_sym_5555.1 _ (op n).1 aux_sym_5737).1 (left_lt_sup.2 nn) ((aux_sym_6806 _ c₀ (op n).1 aux_sym_5737).symm.trans u.1.1).le j₀
    refine aux_sym_6713 (h_step_28263 _ ((continuous_pi fun i => continuous_apply (Sum.inl i)).continuousAt.eventually
      (aux_sym_10587 (aux_sym_10825 n u.1) _ v.1.1 v.1.2)) g fun x aux_sym_9003 aux_sym_6212 aux_sym_2337 => (eval_rename j₀ (aux_sym_138 θ c₀ (c.pt (x ∘ Sum.inl))) g).symm.trans ?_)
    have nz : eval (θ (c.pt (x ∘ Sum.inl))) h ≠ 0 := fun z => aux_sym_9003.2 (G2 n u.1 ⟨(c.bij.1 _ aux_sym_9003.1).1, z⟩)
    have z := zc _ x aux_sym_9003.1 nz aux_sym_6212
    exact (show aux_sym_3151 θ c₀ (W n) ⊔ vanishingIdeal ℂ Y ≤ RingHom.ker (eval (aux_sym_138 θ c₀ (c.pt (x ∘ Sum.inl)))) from sup_le
      (fun f y => y _ ⟨_, ⟨aux_sym_8878 n u.1 _ z.1 aux_sym_9003.2 _ z.2, (aux_sym_1654 _ aux_sym_9003.1 nz).1⟩, rfl⟩) fun f y => y _ aux_sym_2337) aux_sym_7426
  generalize hp : c.pt (s n τ ∘ Sum.inl) = p at aux_sym_861
  let 𝒞 := ⋃ y ∈ {y | D.aux_sym_5787 U y ∧ p ∈ aux_sym_1032 (D.aux_sym_5807 M) {y}},
    {Y | Maximal (fun Y => aux_sym_9078.F.auxDef_14139 D.X (aux_sym_4243 θ) Y ∧ Y ⊆ V ∩ aux_sym_1032 (D.aux_sym_5807 M) (D.aux_sym_179 U y)) Y}
  have : Countable (aux_sym_5046 D.n ℤ) := inferInstanceAs (Countable (Fin D.n → Fin D.n → ℤ))
  have : Countable (aux_sym_5527 D.n) := Units.val_injective.countable
  have aux_sym_6769 : 𝒞.Countable := Countable.biUnion ((countable_range fun γ : aux_sym_5527 D.n => aux_sym_47 γ p).mono fun y ⟨_, γ, _, _, e, e'⟩ =>
    mem_range.2 ⟨γ⁻¹, by rw [e', e]; exact (aux_sym_10662 _ _ _).symm.trans (by rw [inv_mul_cancel, aux_sym_324])⟩)
    fun y x => (aux_sym_4725 _ (aux_sym_7635 _ _ hV.1 (alg U y x.1).1.1)).1.countable
  have aux_sym_3836 : ∀ E, aux_sym_9078.F.auxDef_14139 D.X (aux_sym_4243 θ) E → (∃ y ∈ E, θ y c₀ ≠ 0) → ∀ 𝒟 ⊆ 𝒞, (∀ y ∈ E, θ y c₀ ≠ 0 → y ∈ ⋃₀ 𝒟) →
      ∃ C ∈ 𝒟, E ⊆ C := fun E e1 ⟨y, e2, aux_sym_7858⟩ 𝒟 aux_sym_755 aux_sym_6595 => by
    obtain ⟨C, rfl | x, x'⟩ := aux_sym_5928 E _ e1 ((aux_sym_6769.mono aux_sym_755).insert {y ∈ D.X | eval (θ y) (X c₀) = 0}) (by
      rintro _ (rfl | x)
      exacts [aux_sym_8275 (isHomogeneous_X ℂ c₀), (mem_iUnion₂.1 (aux_sym_755 x)).elim fun _ z => z.2.1.1.1]) fun y x => by
        rw [sUnion_insert]
        exact or_iff_not_imp_left.2 fun z => aux_sym_6595 y x fun z' => z ⟨aux_sym_10903 e1.1 x, (eval_X _).trans z'⟩
    exacts [absurd ((eval_X _).symm.trans (x' e2).2) aux_sym_7858, ⟨C, x, x'⟩]
  obtain ⟨C, ⟨c1, c2⟩, aux_sym_10146⟩ := aux_sym_3836 _ (op n).1 aux_sym_5737 {C ∈ 𝒞 | b + w ≤ aux_sym_9078.F.dim D.X (aux_sym_4243 θ) C} (sep_subset _ _) fun x x1 aux_sym_9368 => by
    have aux_sym_3582 := aux_sym_10903 (op n).1.1 x1
    obtain ⟨Q, aux_sym_1323, aux_sym_1492, aux_sym_4257, aux_sym_9620⟩ := (y2 (aux_sym_138 θ c₀ x) (aux_sym_2778.subset fun f y => h_step_27514 y _ ⟨x, ⟨x1, aux_sym_9368⟩, rfl⟩)).2
    obtain ⟨e1, e2⟩ := (aux_sym_5555.2 Q ((show aux_sym_3151 θ c₀ D.X ≤ aux_sym_3151 θ c₀ V from vanishingIdeal_anti_mono (image_mono fun _ z =>
      ⟨aux_sym_10903 hV.1 z.1, z.2⟩)).trans (le_trans (b := vanishingIdeal ℂ (zeroLocus ℂ Q)) (fun f y z z' => h_step_31830 z (aux_sym_9620 z') f y) (IsPrime.vanishingIdeal_zeroLocus (K := ℂ) Q).le))).2 aux_sym_1323
      ((bs.model.aux_sym_4076 x aux_sym_3582).imp fun T t => ⟨t.1, fun y => t.2 (by
        simpa [aux_sym_138, Finset.prod_eq_zero_iff, aux_sym_9368] using aux_sym_4257 _ y)⟩)
    have h_step_15380 : x ∈ aux_decl_106 D.X θ Q := ⟨aux_sym_3582, fun f y k e => (mul_eq_zero.1 ((hom e _ _).symm.trans ((congrArg (eval · f)
      (aux_eq_lem_8349 θ c₀ x).symm).trans (aux_sym_4257 f y)))).resolve_left (pow_ne_zero _ (inv_ne_zero aux_sym_9368))⟩
    obtain ⟨C, c1, c2⟩ := aux_sym_3836 _ e1 ⟨x, h_step_15380, aux_sym_9368⟩ 𝒞 subset_rfl fun q aux_sym_7014 aux_sym_619 => by
      have aux_sym_1612 := aux_sym_9620 (a := aux_sym_138 θ c₀ q) fun f y => e2.ge y _ ⟨q, ⟨aux_sym_7014, aux_sym_619⟩, rfl⟩
      obtain ⟨y, aux_sym_9003, aux_sym_6212, aux_sym_2337⟩ := (aux_sym_1252 p aux_sym_861 q aux_sym_7014.1 (hp ▸ h0 _ (hp ▸ aux_sym_861) fun z => v.1.2 (G2 n u.1 ⟨hp ▸ aux_sym_861, z⟩)) aux_sym_619).1 fun f y =>
        hp ▸ (y2 _ aux_sym_1612).1 f (Or.inl (mem_iUnion.2 ⟨U, y⟩)) ((aux_sym_1252 _ (aux_sym_8474.2.1 0 z0) _ (aux_sym_8474.2.1 t₀ aux_sym_3389) (aux_sym_517 0 z0) (aux_sym_517 t₀ aux_sym_3389)).2
          ⟨_, o, subset_of_subgroup_lem_4 _ _ rfl, subset_of_subgroup_lem_4 _ _ (u1 t₀ aux_sym_3389)⟩ f y)
      obtain ⟨C, c1, c2⟩ := (aux_sym_4725 _ (aux_sym_7635 _ _ hV.1 (alg U y aux_sym_9003).1.1)).2.subset ⟨aux_sym_6617 q aux_sym_7014.1 aux_sym_619 (h_step_31830 _ aux_sym_1612), aux_sym_2337⟩
      exact ⟨C, mem_iUnion₂.2 ⟨y, ⟨aux_sym_9003, aux_sym_6212⟩, c1⟩, c2⟩
    exact ⟨C, ⟨c1, (aux_sym_1492.trans ((aux_sym_6806 _ c₀ e1 ⟨x, h_step_15380, aux_sym_9368⟩).trans (congrArg _ e2)).ge).trans (aux_sym_6145 _ _ c2)⟩, c2 h_step_15380⟩
  obtain ⟨y, ⟨aux_sym_9003, -⟩, aux_sym_10046⟩ := mem_iUnion₂.1 c1
  have d1 := dl ⟨U, y, aux_sym_9003, rfl⟩ (aux_sym_10046.1.2.trans inter_subset_right)
  have d2 := ((alg U y aux_sym_9003).2.trans (r1 U y aux_sym_9003))
  have d3 := u.1.1
  have aux_sym_5663 := u.1.2.1
  obtain rfl : W n = C := by_contra fun nn => by
    have := (op n).2.2 C aux_sym_10046.1.1 (aux_sym_10146.ssubset_of_ne nn) (aux_sym_10046.1.2.trans inter_subset_left)
    rw [aux_sym_3724 (hS n)] at this
    omega
  exact ⟨y, aux_sym_9003, h_step_6922 (s0.1 _ (hS n).1.1) (alg U y aux_sym_9003).1 ((hS n).2 ⟨⟨U, y, aux_sym_9003, rfl⟩, aux_sym_10046.1.2.trans inter_subset_right⟩) (by omega)⟩

end aux_sym_6671.G
