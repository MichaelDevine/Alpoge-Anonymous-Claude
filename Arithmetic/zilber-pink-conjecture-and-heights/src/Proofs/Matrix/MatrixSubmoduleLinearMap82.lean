import Proofs.Polynomial.PolyMatrixSubmoduleEq9
import Proofs.Polynomial.PolyMatrixSubmoduleEqZero4

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_10278.M
open Matrix Filter Topology aux_sym_6671.L aux_sym_6671.E aux_sym_6671.E.AuxNs4262
variable {r : ℕ} [Fact r.Prime] {D : AuxStruct54} {Z : aux_sym_3583 D.n ℚ_[r]}

theorem of_submonoid_lem {𝔸 : Type} [NormedRing 𝔸] [NormedAlgebra ℚ_[r] 𝔸] {G : Submonoid 𝔸} {X Y : 𝔸} (b : aux_sym_5701 G) (h : aux_sym_6854 r G X) (h' : aux_sym_6854 r G Y) :
    aux_sym_6854 r G (X * Y - Y * X) := by
  choose k aux_sym_5336 a a1 a2 using fun i : ℕ => ((eventually_ge_atTop i).and (h (1 / (i + 1)) Nat.one_div_pos_of_nat)).exists
  choose g g1 g2 aux_sym_8244 using fun i => (b _ (a1 i)).2
  have ta : Tendsto a atTop (𝓝 X) := tendsto_iff_norm_sub_tendsto_zero.2
    (squeeze_zero (fun _ => norm_nonneg _) (fun i => (a2 i).le) tendsto_one_div_add_atTop_nhds_zero_nat)
  have tg : Tendsto g atTop (𝓝 1) := tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (g := fun i => ‖(r : ℚ_[r]) ^ k i • a i‖)
    (fun _ => norm_nonneg _) (fun i => by
      rw [← g2 i, add_mul, one_mul, sub_add_cancel_left, norm_neg]; exact aux_sym_10648 (b _ (g1 i)).1 _)
    (by simpa using (((aux_sym_10808 (l := r)).comp (tendsto_atTop_mono aux_sym_5336 tendsto_id)).smul ta).norm))
  refine aux_sym_6854.aux_decl_184.mem_of_tendsto (mul_one (X * Y - Y * X) ▸ ((ta.mul_const Y).sub (ta.const_mul Y)).mul tg) (.of_forall fun i => ?_)
  have := (AuxNs4262.aux_decl_380 r G).smul_mem ((r : ℚ_[r]) ^ k i)⁻¹ ((AuxNs4262.aux_decl_380 r G).sub_mem (h'.conj b (a1 i) (g1 i) (g2 i)) h')
  rwa [show (1 + (r : ℚ_[r]) ^ k i • a i) * Y * g i - Y = (r : ℚ_[r]) ^ k i • ((a i * Y - Y * a i) * g i) by
    rw [← smul_mul_assoc, smul_sub, ← smul_mul_assoc, ← mul_smul_comm]
    linear_combination (norm := noncomm_ring) Y * g2 i, inv_smul_smul₀ (pow_ne_zero _ aux_sym_7933)] at this
theorem continuous_eq_lem_9 (h : IsNilpotent (ad D.L ℚ_[r] Z)) : ∃ a : ℚ_[r] → aux_sym_5046 D.n ℚ_[r], Continuous a ∧ a 0 = ad D.L _ Z ∧
    ∀ t, aux_sym_10624 D (t • Z) = 1 + t • a t := by
  obtain ⟨N, e⟩ := h
  refine ⟨fun t => ∑ m ∈ Finset.range (N + 1), t ^ m • ((m + 1).factorial : ℚ)⁻¹ • ad D.L _ Z ^ (m + 1), by fun_prop,
    by simp [Finset.sum_range_succ'], fun t => ?_⟩
  rw [aux_sym_10624, aux_sym_8511, IsNilpotent.exp_eq_sum (k := N + 2) (by rw [smul_pow, pow_add _ N, pow_add _ N, e, zero_mul, smul_zero]),
    Finset.sum_range_succ', add_comm, Finset.smul_sum]
  exact congrArg₂ _ (by simp) (Finset.sum_congr rfl fun m _ => by rw [smul_pow, smul_comm, smul_smul t, pow_succ' t])
theorem aux_eq_lem_14952 (h : IsNilpotent (ad D.L ℚ_[r] Z)) : aux_sym_10624 D Z * aux_sym_10624 D (-Z) = 1 := by rw [aux_sym_10624, aux_sym_10624, aux_eq_lem_14178]; exact h.exp_mul_exp_neg_self
theorem aux_lem_19652 (h : IsNilpotent (ad D.L ℚ_[r] Z)) (t : ℚ_[r]) : IsNilpotent (ad D.L _ (t • Z)) := aux_sym_8511 t Z ▸ h.smul t
def aux_sym_8594 (h : IsNilpotent (ad D.L ℚ_[r] Z)) (t : ℚ_[r]) : GL (Fin D.n) ℚ_[r] :=
  ⟨aux_sym_10624 D (t • Z), aux_sym_10624 D (-(t • Z)), aux_eq_lem_14952 (aux_lem_19652 h t), mul_eq_one_comm.1 (aux_eq_lem_14952 (aux_lem_19652 h t))⟩
theorem continuous_eq_lem_7 (h : IsNilpotent (ad D.L ℚ_[r] Z)) : Continuous (aux_sym_8594 h) ∧ aux_sym_8594 h 0 = 1 := by
  obtain ⟨a, c, -, e⟩ := continuous_eq_lem_9 h
  have : Continuous fun t : ℚ_[r] => aux_sym_10624 D (t • Z) := by simp only [e]; fun_prop
  exact ⟨Units.continuous_iff.2 ⟨this, (this.comp continuous_neg).congr fun t => congrArg (aux_sym_10624 D) (neg_smul t Z)⟩,
    Units.ext ((e 0).trans (by simp))⟩

theorem aux_sym_10587 : auxDef_13882 := by
  intro D r _ S N hN aux_sym_10007
  let G : Submonoid (aux_sym_5046 D.n ℚ_[r]) :=
    { carrier := {g | aux_sym_10576 D.L g ∧ (g ∈ S ∧ ‖g‖ ≤ 1) ∧ ∃ g', (g' ∈ S ∧ ‖g'‖ ≤ 1) ∧ g * g' = 1}
      one_mem' := ⟨fun x => by simp, ⟨one_mem _, aux_decl_242⟩, 1, ⟨one_mem _, aux_decl_242⟩, mul_one 1⟩
      mul_mem' := fun {g k} ⟨a, b, g', c, d⟩ ⟨a', b', k', c', d'⟩ => ⟨a.mul a', ⟨mul_mem b.1 b'.1, (aux_sym_1545 b.2 _).trans b'.2⟩, k' * g',
        ⟨mul_mem c'.1 c.1, (aux_sym_1545 c'.2 _).trans c.2⟩, by rw [mul_assoc, ← mul_assoc k, d', one_mul, d]⟩ }
  have aux_sym_2926 : aux_sym_5701 G := fun g ⟨a, b, g', c, d⟩ => ⟨b.2, g', ⟨a.aux_decl_130 d, c, g, b, mul_eq_one_comm.1 d⟩, d, mul_eq_one_comm.1 d⟩
  have al := aux_sym_10007 ((AuxNs4262.aux_decl_380 r G).comap (aux_sym_5248 D.L ℚ_[r])) (fun x a y b => show aux_sym_6854 r G (ad D.L _ (ad D.L _ x *ᵥ y)) from
    aux_eq_lem_5927 x y ▸ of_submonoid_lem aux_sym_2926 a b) fun Z m ε e => by
      obtain ⟨n, s⟩ := hN Z m
      obtain ⟨a, c, a0, aux_sym_10896⟩ := continuous_eq_lem_9 n
      have k : ∀ᶠ t : ℚ_[r] in 𝓝 0, aux_sym_10624 D (t • Z) ∈ S ∧ ‖aux_sym_10624 D (t • Z)‖ ≤ 1 := by
        filter_upwards [((continuous_id.smul c).norm.tendsto 0).eventually_lt_const (u := 1) (by simp)] with t h
        exact ⟨s t, (aux_lem_8628 (by simpa [aux_sym_10896] using h)).choose_spec.2.1⟩
      filter_upwards [aux_sym_10808.eventually k, (neg_zero (G := ℚ_[r]) ▸ aux_sym_10808.neg).eventually k, aux_decl_442 (l := r) ‖ad D.L ℚ_[r] Z‖ (pow_pos (aux_sym_6612 (l := r)) 2),
        aux_sym_10808.eventually (Metric.tendsto_nhds.1 (c.tendsto 0) ε e)] with j aux_sym_5336 aux_sym_5555 aux_sym_3657 aux_sym_9236
      have hm := exp_lem_17 (L := D.L) (y := (r : ℚ_[r]) ^ j • Z) (by rw [aux_sym_8511, norm_smul, norm_pow]; exact aux_sym_3657.le)
      have := norm_exp_eq_lem_8 (aux_lem_19652 n (r ^ j)) (mul_one 1)
      rw [one_mul, mul_one, one_mul, mul_one] at this
      rw [this] at hm
      rw [neg_smul] at aux_sym_5555
      exact ⟨_, aux_sym_10896 _ ▸ show aux_sym_10624 D _ ∈ G from ⟨hm, aux_sym_5336, _, aux_sym_5555, aux_eq_lem_14952 (aux_lem_19652 n _)⟩, by rwa [a0, dist_eq_norm] at aux_sym_9236⟩
  obtain ⟨ε, e0, h⟩ := AuxNs4262.aux_sym_10587 (l := r) aux_sym_2926 {g | aux_sym_10576 D.L g} (fun g m x aux_sym_4537 => m.1.mul aux_sym_4537) fun X t a h1 h2 h3 => by
    obtain ⟨y, rfl⟩ := PadicMatrixNs.aux_sym_1508 D.mem X t a h1 h2 h3
    exact al.ge (x := y) trivial
  refine ⟨ε, e0, fun g aux_sym_4870 d => Metric.mem_closure_iff.2 fun ε' e' => ?_⟩
  obtain ⟨k, m, d'⟩ := h g aux_sym_4870.2 ((aux_sym_580 e0).2 d).le ε' e'
  exact ⟨k, m.2.1.1, by rwa [dist_comm, dist_eq_norm]⟩

theorem aux_lem_2907 {K : Type} [Field K] [CharZero K] {h Z : aux_sym_3583 D.n K} {m : ℤ} (m0 : m ≠ 0) (w : Z ∈ aux_sym_7418 (ad D.L _ h) m) :
    IsNilpotent (ad D.L K Z) := by
  have e := aux_eq_lem_5927 (L := D.L) h Z
  rw [aux_iff_lem_1556.1 w, aux_sym_8511] at e
  generalize ad D.L _ h = H, ad D.L _ Z = B at e
  by_contra n
  refine Set.infinite_of_injective_forall_mem (f := fun j : ℕ => (j * m : K)) (fun i j e =>
    Nat.cast_injective (mul_right_cancel₀ (Int.cast_ne_zero.2 m0) e)) (fun j => Module.End.hasEigenvalue_of_hasEigenvector
      (x := B ^ j) ⟨Module.End.mem_eigenspace_iff.2 ?_, fun z => n ⟨j, z⟩⟩)
    (Module.End.finite_hasEigenvalue (LinearMap.mulLeft K H - LinearMap.mulRight K H))
  change H * B ^ j - B ^ j * H = _
  induction j with
  | zero => simp
  | succ j ih =>
    rw [show H * B ^ (j + 1) - B ^ (j + 1) * H = (H * B ^ j - B ^ j * H) * B + B ^ j * (H * B - B * H) by rw [pow_succ]; noncomm_ring,
      ih, ← e, smul_mul_assoc, mul_smul_comm, ← pow_succ, ← add_smul, Nat.cast_succ, add_one_mul]
theorem eq_of_submodule_i_sup_lem {h : aux_sym_3583 D.n ℚ_[r]} (t : ⨆ k, aux_sym_7418 (ad D.L _ h) k = ⊤) (w : Z ∈ aux_sym_7418 (ad D.L _ h) 2)
    (al : ∀ W : Submodule ℚ_[r] (aux_sym_3583 D.n ℚ_[r]), Z ∈ W → (∀ b, ∀ w ∈ W, ad D.L _ b *ᵥ w ∈ W) → W = ⊤) (W) (s : Lie.Sub D.L W)
    (n : ∀ Y ∈ {Y | ∃ m ≠ 0, Y ∈ aux_sym_7418 (ad D.L _ h) m}, Y ∈ W) : W = ⊤ := by
  obtain ⟨U, hU⟩ : ∃ U : Submodule ℚ_[r] (aux_sym_3583 D.n ℚ_[r]), ∀ x, x ∈ U ↔ ∀ W, Lie.Sub D.L W ∧
    (∀ Y ∈ {Y | ∃ m ≠ 0, Y ∈ aux_sym_7418 (ad D.L _ h) m}, Y ∈ W) → x ∈ W := ⟨sInf _, fun _ => Submodule.mem_sInf⟩
  have u1 : Lie.Sub D.L U := fun x a y b => (hU _).2 fun W c => c.1 x ((hU x).1 a W c) y ((hU y).1 b W c)
  have aux_sym_8753 : ∀ Y m, m ≠ 0 → Y ∈ aux_sym_7418 (ad D.L _ h) m → Y ∈ U := fun Y m a b => (hU Y).2 fun W c => c.2 Y ⟨m, a, b⟩
  suffices H : ⊤ ≤ (PadicMatrixNs.aux_sym_3340 (U : Set _) U).comap (aux_sym_5248 D.L ℚ_[r]) from
    eq_top_iff.2 fun x _ => (hU x).1 ((al U (aux_sym_8753 Z 2 two_ne_zero w) fun b => H (x := b) trivial).ge trivial) W ⟨s, n⟩
  refine t.ge.trans (iSup_le fun m b aux_sym_9404 y my => show ad D.L _ b *ᵥ y ∈ U from ?_)
  obtain rfl | m0 := eq_or_ne m 0
  · refine ((hU y).1 my (U ⊓ U.comap (ad D.L _ b).mulVecLin) ⟨fun x a y c => ⟨u1 x a.1 y c.1, ?_⟩, fun Y ⟨m, a, c⟩ =>
      ⟨aux_sym_8753 Y m a c, aux_sym_8753 _ m a (aux_iff_lem_1556.2 ?_)⟩⟩).2
    · show ad D.L _ b *ᵥ ad D.L _ x *ᵥ y ∈ U
      rw [aux_sym_211]
      exact U.add_mem (u1 _ a.2 y c.1) (u1 x a.1 _ c.2)
    · rw [mulVecLin_apply, aux_sym_211, aux_iff_lem_1556.1 aux_sym_9404, aux_iff_lem_1556.1 c]; simp [aux_eq_zero_lem_1359, mulVec_smul]
  · exact u1 b (aux_sym_8753 b m m0 aux_sym_9404) y my

end aux_sym_6671.aux_sym_10278.M
