import Proofs.MvPolynomial.MvpolyMatrixComplex96
import Proofs.MvPolynomial.MvpolyMatrixRingHomIff5
import Proofs.MvPolynomial.MvpolyPolyMatrixLe30

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.aux_sym_6445.AuxNs674
open aux_sym_6671 aux_sym_6671.L Matrix aux_sym_6671.aux_sym_7188.K aux_sym_6671.aux_sym_6529.AuxNs5161 Filter Topology
open aux_sym_9078 (aux_sym_5591)
open W (aux_sym_816 aux_sym_1372 AuxNs79)
section
variable {κ κ' : Type} {a a' a'' : κ → ℂ} {b b' c c' : κ' → ℂ}
theorem aux_sym_6886 : aux_sym_5591 a a' → aux_sym_5591 a' a := fun ⟨s, h, e⟩ => ⟨s⁻¹, inv_ne_zero h, by rw [e, inv_smul_smul₀ h]⟩
theorem aux_sym_283 : aux_sym_5591 a a' → aux_sym_5591 a' a'' → aux_sym_5591 a a'' := fun ⟨s, h, e⟩ ⟨t, h', e'⟩ => ⟨t * s, mul_ne_zero h' h, by rw [e', e, smul_smul]⟩
theorem aux_sym_2030 (h : aux_sym_5591 a a') (n : a ≠ 0) : a' ≠ 0 := let ⟨_, h, e⟩ := h; e ▸ smul_ne_zero h n
theorem aux_sym_4935 (n : a ≠ 0) (n' : a' ≠ 0) (h : ∀ i j, a i * a' j = a j * a' i) : aux_sym_5591 a a' := by
  obtain ⟨i, hi : a i ≠ 0⟩ := Function.ne_iff.1 n
  have e : a' = (a' i / a i) • a := funext fun j => by
    rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hi]; linear_combination h i j
  exact ⟨_, fun z => n' (by rw [e, z, zero_smul]), e⟩
theorem aux_lem_5976 (n : aux_sym_178 a b c ≠ 0) (h : aux_sym_5591 (aux_sym_178 a b c) (aux_sym_178 a' b' c')) : aux_sym_5591 a a' ∧ aux_sym_5591 b b' ∧ aux_sym_5591 c c' := by
  obtain ⟨⟨i, j, k⟩, u : a i * (b j * c k) ≠ 0⟩ := Function.ne_iff.1 n
  obtain ⟨t, t0, e⟩ := h
  replace e : ∀ i j k, a' i * (b' j * c' k) = t * (a i * (b j * c k)) := fun i j k => congrFun e (i, j, k)
  have v := (e i j k).trans_ne (mul_ne_zero t0 u)
  simp only [mul_ne_zero_iff] at u v
  obtain ⟨⟨u1, aux_sym_8753, aux_sym_10939⟩, v1, v2, v3⟩ := And.intro u v
  refine ⟨⟨t * (b j * c k) / (b' j * c' k), by positivity, funext fun l => ?_⟩, ⟨t * (a i * c k) / (a' i * c' k), by positivity,
    funext fun l => ?_⟩, t * (a i * b j) / (a' i * b' j), by positivity, funext fun l => ?_⟩ <;>
    rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff (by positivity)]
  exacts [by linear_combination e l j k, by linear_combination e i l k, by linear_combination e i j l]
variable [Fintype κ] [Fintype κ']
theorem aux_sym_225 {t C : ℝ} (ht : 0 ≤ t) (hC : 0 ≤ C) (h : ∀ i, ‖a i‖ * t ≤ C) : ‖a‖ * t ≤ C := by
  have e : ∀ x : ℝ, x * t = ‖t‖ * x := fun x => by rw [Real.norm_of_nonneg ht, mul_comm]
  rw [e, ← norm_smul]
  exact (pi_norm_le_iff_of_nonneg hC).2 fun i => (norm_smul t (a i)).trans_le (e _ ▸ h i)
theorem norm_le_lem_231 : ‖a‖ * (‖b‖ * ‖c‖) ≤ ‖aux_sym_178 a b c‖ := by
  refine aux_sym_225 (by positivity) (norm_nonneg _) fun i => ?_
  rw [mul_left_comm]
  refine aux_sym_225 (by positivity) (norm_nonneg _) fun j => ?_
  rw [← mul_assoc, mul_comm]
  refine aux_sym_225 (by positivity) (norm_nonneg _) fun k => le_of_eq_of_le ?_ (norm_le_pi_norm (aux_sym_178 a b c) (i, j, k))
  simp only [aux_sym_178, norm_mul]; ring
theorem aux_eq_lem_609 [DecidableEq κ'] (i : κ') : aux_sym_178 a (Pi.single i 1) (Pi.single i 1) ⬝ᵥ aux_sym_178 a' b c = (a ⬝ᵥ a') * (b i * c i) := by
  rw [dotProduct, dotProduct, Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ => (Finset.sum_eq_single (i, i) (fun p _ h => ?_) (by simp)).trans (by simp [aux_sym_178, mul_assoc])
  obtain h | h := not_and_or.1 (mt Prod.ext_iff.2 h) <;> simp [aux_sym_178, Pi.single_eq_of_ne h]
end
variable {D : AuxStruct54} {x y : aux_sym_3583 D.n ℝ} {α : aux_sym_5046 D.n ℚ} {M M' w w' r Δ : ℕ} {z : aux_sym_3583 D.n ℝ → Fin r → ℂ}
theorem aux_lem_31485 (E : AuxNs79 D M w z Δ) (p : 0 < M') (d : M ∣ M') : aux_sym_4818 D M' w z :=
  ⟨fun i => aux_lem_14267 (E.aux_sym_4243 i) d, fun k f h => aux_sym_6529.aux_sym_6270.aux_le_lem_1097 (E.int M' k f p h)⟩
theorem of_complex_lem_511 {κ κ' : Type} [Fintype κ] [Fintype κ'] {a : aux_sym_3583 D.n ℝ → κ → ℂ} {b c : aux_sym_3583 D.n ℝ → κ' → ℂ} (p : 0 < w) (ha : aux_sym_4818 D M w a)
    (hb : aux_sym_4818 D M w' b) (hc : aux_sym_4818 D M w' c) : aux_sym_4818 D M (w + (w' + w')) fun x => aux_sym_178 (a x) (b x) (c x) := by
  refine ⟨fun i => aux_lem_6664 (ha.1 _) (aux_lem_6664 (hb.1 _) (hc.1 _)), fun k f h => ?_⟩
  obtain ⟨⟨C₁, h1⟩, ⟨C₂, h2⟩, C₃, h3⟩ := And.intro (ha.2 _ _ (aux_sym_7250 h w)) (And.intro (hb.2 _ _ (aux_sym_7250 h w')) (hc.2 _ _ (aux_sym_7250 h w')))
  refine ⟨|C₁| * (|C₂| * |C₃|) + 1, fun y hy => le_of_pow_le_pow_left₀ (n := w + (w' + w')) (by omega) (by positivity) ?_⟩
  have u : ∀ {s C t : ℝ}, s ≤ C * t → 0 ≤ t → s ≤ |C| * t := fun h t => h.trans (mul_le_mul_of_nonneg_right (le_abs_self _) t)
  have aux_sym_5336 := u (h1 y hy) (by positivity)
  have aux_sym_5555 := u (h2 y hy) (by positivity)
  have aux_sym_3657 := u (h3 y hy) (by positivity)
  rw [norm_pow] at aux_sym_5336 aux_sym_5555 aux_sym_3657
  rw [mul_pow, ← pow_mul, mul_comm k, pow_add ‖f y‖, pow_add ‖f y‖]
  generalize (w + (w' + w')) * k = n at aux_sym_5336 aux_sym_5555 aux_sym_3657
  calc _ ≤ |C₁| * ‖a y‖ ^ n * (|C₂| * ‖b y‖ ^ n * (|C₃| * ‖c y‖ ^ n)) := by gcongr
    _ = |C₁| * (|C₂| * |C₃|) * (‖a y‖ * (‖b y‖ * ‖c y‖)) ^ n := by ring
    _ ≤ _ := mul_le_mul ((le_add_of_nonneg_right zero_le_one).trans (le_self_pow₀ (le_add_of_nonneg_left (by positivity)) (by omega)))
      (pow_le_pow_left₀ (by positivity) norm_le_lem_231 n) (by positivity) (by positivity)
theorem aux_lem_7977 {V : Type} [AddCommGroup V] [Module ℂ V] {T : Module.End ℂ V} {p : ℂ → Prop} (h : ¬p 1) {u : V} (e : T u = u)
    (m : u ∈ ⨆ l, ⨆ _ : p l, T.eigenspace l) : u = 0 := by
  have l : (⨆ l, ⨆ _ : p l, T.eigenspace l) ≤ ⨆ l, ⨆ _ : l ≠ 1, T.eigenspace l := biSup_mono fun l a b => h (b ▸ a)
  exact Submodule.disjoint_def.1 (T.eigenspaces_iSupIndep 1) u (Module.End.mem_eigenspace_iff.2 (e.trans (one_smul _ _).symm)) (l m)
theorem aux_lem_8891 {v : aux_sym_3583 D.n ℝ} (hy : y ∈ D.X) (vp : v ∈ D.pp y) : D.pm y *ᵥ aux_sym_135 v = (2 : ℂ)⁻¹ • (Complex.I • aux_sym_135 (ad D.L ℝ y *ᵥ v) + aux_sym_135 v) := by
  have e : aux_sym_135 (-v) = -aux_sym_135 v := funext fun _ => Complex.ofReal_neg _
  rw [AuxStruct54.pm, AuxStruct54.aux_sym_905, complex_eq_lem_106, smul_mulVec, sub_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, ← eq_of_matrix_lem_759, ← eq_of_matrix_lem_759, aux_eq_lem_12914 hy vp, e, sub_neg_eq_add]
theorem aux_sym_4550 (gp : aux_sym_10278.auxDef_144) (N : aux_sym_7106 D y α) (hy : y ∈ D.X) (hx : x ∈ D.X) (e : aux_sym_816 α x = x) : x = y := by
  obtain ⟨g1, g2, aux_sym_8244, O, π, -, p1, le⟩ := N
  obtain ⟨v, vp, ex, h⟩ := ((gp D).2.2.2.2 y hy).2.2.1 x hx
  replace h : aux_sym_4062 α *ᵥ v = v := h (aux_sym_4062 α) ((gp D).2.2.1 (aux_sym_4062 α) g2).1 e aux_sym_8244
  have h2 : aux_sym_4062 α *ᵥ ad D.L ℝ y *ᵥ v = ad D.L ℝ y *ᵥ v := by
    rw [mulVec_mulVec, aux_eq_lem_6556 g1.1.2.2, show aux_sym_4062 α *ᵥ y = y from aux_sym_8244, ← mulVec_mulVec, h]
  have m := le (LinearMap.mem_range_self _ (aux_sym_135 v))
  rw [mulVecLin_apply, aux_lem_8891 hy vp] at m
  generalize ad D.L ℝ y *ᵥ v = u at h2 m
  have k : ∀ a, aux_sym_4062 α *ᵥ a = a → (aux_sym_2962.aux_decl_38 D α).mulVecLin (aux_sym_135 a) = aux_sym_135 a := fun a h => (eq_of_matrix_lem_759 (aux_sym_4062 α) a).symm.trans (congrArg aux_sym_135 h)
  have z := aux_lem_7977 (fun a => p1.ne (a.symm.trans (map_one _))) (by rw [map_smul, map_add, map_smul, k u h2, k v h]) m
  have v0 : v = 0 := funext fun i => by
    have : Complex.I * (u i : ℂ) + (v i : ℂ) = 0 := congrFun ((smul_eq_zero.1 z).resolve_left (by norm_num)) i
    simpa using congrArg Complex.re this
  rw [ex, v0, aux_eq_zero_lem_1359, NormedSpace.exp_zero, one_mulVec]

theorem aux_sym_2715 : auxDef_5727 := fun aux_sym_1028 gp aux_sym_8914 aux_sym_10565 D M w r z z' Δ M₁ w₁ r₁ z₁ Δ₁ α y hy E E₁ N aux_sym_3308 dl aux_sym_874 => by
  classical
  obtain ⟨-, M0, d3, aux_sym_6643, -⟩ := E₁.pos
  have aux_sym_4711 := of_complex_lem_511 aux_sym_6643 (aux_lem_31485 E₁ M0 dvd_rfl) (aux_lem_31485 E M0 aux_sym_3308) dl
  obtain ⟨nz, -, aux_sym_5930⟩ := aux_sym_8914 D M₁ _ _ _ M0 d3 (by omega) aux_sym_4711
  obtain ⟨β, hβ⟩ := (aux_sym_1028 D).1
  obtain ⟨cd, c⟩ := aux_sym_7188.K.ex aux_sym_1028 hβ
  have aux_sym_2187 : ∀ {M}, 3 ∣ M → D.aux_sym_5807 M ≤ D.aux_sym_5807 3 := fun d =>
    Subgroup.closure_mono fun _ h => ⟨h.1, fun i j => (Int.natCast_dvd_natCast.2 d).trans (h.2 i j)⟩
  refine ⟨aux_sym_4711, fun p₁ p aux_sym_1323 q => ?_⟩
  obtain ⟨a, a0, aux_sym_9439⟩ := E₁.aux_sym_722 y hy
  obtain ⟨i, hi : p i ≠ 0⟩ := Function.ne_iff.1 (aux_sym_2030 q (aux_sym_1398 E hy))
  have n0 : 0 < ‖(a ⬝ᵥ p₁) * (p i * p i)‖ := norm_pos_iff.2 (mul_ne_zero (by
    obtain ⟨s, s0, rfl⟩ := aux_sym_1323
    rw [dotProduct_smul]; exact mul_ne_zero s0 a0) (mul_ne_zero hi hi))
  obtain ⟨ε, ε0, hε⟩ := exists_pos_mul_lt n0 ‖aux_sym_178 p₁ p p‖
  obtain ⟨K, aux_sym_5336, aux_sym_5555, aux_sym_3657⟩ := aux_sym_9439 ε ε0
  have U : ∀ᶠ x in 𝓝 y, x ∈ D.X → ∀ γ ∈ D.aux_sym_5807 3, aux_sym_816 α x = aux_sym_47 γ x → γ = 1 := ((continuous_id.prodMk
    (continuous_const.matrix_mulVec continuous_id : Continuous (aux_sym_816 α))).tendsto' y (y, y) (Prod.ext rfl N.2.2.1)).eventually (aux_sym_10565 D y hy)
  have V := aux_sym_5555.eventually_forall_of_forall_eventually (x₀ := (p₁, p)) (P := fun q x => x ∈ D.X → aux_sym_5591 (z₁ x) q.1 → ∃ γ ∈ D.aux_sym_5807 M₁,
      aux_sym_47 γ x ∈ D.X → ∀ γ' ∈ D.aux_sym_5807 3, aux_sym_816 α (aux_sym_47 γ x) = aux_sym_47 γ' (aux_sym_47 γ x) → γ' = 1) fun x hx => by
    by_cases h : aux_sym_5591 (z₁ x) p₁
    · obtain ⟨γ, g, e⟩ := E₁.sep x (aux_sym_5336 hx) y hy (aux_sym_283 h (aux_sym_6886 aux_sym_1323))
      exact (((continuous_const.matrix_mulVec continuous_snd : Continuous fun t : _ × _ => aux_sym_47 γ t.2).tendsto' ((p₁, p), x) y e.symm).eventually U).mono
        fun t u _ _ => ⟨γ, g, u⟩
    · obtain ⟨j, l, ne⟩ : ∃ j l, z₁ x j * p₁ l - z₁ x l * p₁ j ≠ 0 := by_contra fun n =>
        h (aux_sym_4935 (aux_sym_1398 E₁ (aux_sym_5336 hx)) (aux_sym_2030 aux_sym_1323 (aux_sym_1398 E₁ hy)) fun j l => by_contra fun m => n ⟨j, l, sub_ne_zero.2 m⟩)
      have aux_sym_1771 : ∀ j l, ContinuousWithinAt (fun t : ((Fin r₁ → ℂ) × (Fin r → ℂ)) × aux_sym_3583 D.n ℝ => z₁ t.2 j * t.1.1 l) {t | t.2 ∈ D.X} ((p₁, p), x) :=
        fun j l => ContinuousWithinAt.mul (f := fun t : _ × _ => z₁ t.2 j) (g := fun t : ((Fin r₁ → ℂ) × _) × _ => t.1.1 l)
          (ContinuousWithinAt.comp (g := fun x => z₁ x j) (f := Prod.snd) (x := ((p₁, p), x)) (c.aux_decl_22 (E₁.aux_sym_4243 j).1.1 x (aux_sym_5336 hx))
            continuousWithinAt_snd fun _ => id) (Continuous.continuousWithinAt (by fun_prop))
      refine (eventually_nhdsWithin_iff.1 (((aux_sym_1771 j l).sub (aux_sym_1771 l j)).tendsto.eventually_ne ne)).mono fun t u m ⟨s, _, e⟩ => (u m ?_).elim
      change z₁ t.2 j * t.1.1 l - z₁ t.2 l * t.1.1 j = 0
      rw [show t.1.1 = s • z₁ t.2 from e, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]; ring
  have W : ∀ᶠ t : (Fin r₁ → ℂ) × (Fin r → ℂ) in 𝓝 (p₁, p), ‖aux_sym_178 t.1 t.2 t.2‖ * ε < ‖(a ⬝ᵥ t.1) * (t.2 i * t.2 i)‖ :=
    (isOpen_lt (f := fun t : (Fin r₁ → ℂ) × (Fin r → ℂ) => ‖aux_sym_178 t.1 t.2 t.2‖ * ε) (g := fun t => ‖(a ⬝ᵥ t.1) * (t.2 i * t.2 i)‖)
      (by unfold aux_sym_178; fun_prop) (by fun_prop)).mem_nhds hε
  filter_upwards [V, W] with t v u aux_sym_3459
  obtain ⟨x, hx, pa⟩ := aux_sym_5930 (aux_sym_178 a (Pi.single i 1) (Pi.single i 1)) _ ε K aux_sym_5336 aux_sym_5555 (fun x hx => by
    rw [aux_eq_lem_609, norm_mul, norm_mul]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left norm_le_lem_231 ε0.le)
    rw [← mul_assoc ε]
    gcongr
    exacts [aux_sym_3657 x hx, norm_le_pi_norm _ i, norm_le_pi_norm _ i]) aux_sym_3459 (by rwa [aux_eq_lem_609, mul_comm ε])
  obtain ⟨γ, g, v⟩ := v x hx (aux_sym_5336 hx) (aux_lem_5976 (nz x (aux_sym_5336 hx)) pa).1
  have m := aux_sym_10665.P.aux_sym_9938 (aux_decl_416 (aux_sym_2187 d3 g)) (aux_sym_5336 hx)
  have e : aux_sym_178 _ _ _ = D.aux_sym_9256 (γ.1.map Int.cast) x ^ _ • aux_sym_178 _ _ _ := funext fun o => (aux_sym_4711.1 o).2 γ g x (aux_sym_5336 hx)
  obtain ⟨aux_sym_8407, aux_sym_6691, aux_sym_5404⟩ := aux_lem_5976 (nz _ m) (aux_sym_283 (aux_sym_6886 ⟨_, fun h => nz _ m (by rw [e, h, zero_smul]), e⟩) pa)
  obtain ⟨γ', g', e'⟩ := E.sep _ m _ (N.1.1.2.2.2 _ m) (aux_sym_283 aux_sym_6691 (aux_sym_6886 (aux_sym_283 (aux_sym_874 _ m) aux_sym_5404)))
  have := aux_sym_4550 gp N hy m (by rw [show aux_sym_816 α _ = _ from e', v m γ' (aux_sym_2187 E.pos.2.2.1 g') e']; exact (congrArg (· *ᵥ _) aux_eq_lem_9070).trans (one_mulVec _))
  exact this ▸ ⟨aux_sym_8407, aux_sym_6691⟩

end aux_sym_4729.aux_sym_6445.AuxNs674
