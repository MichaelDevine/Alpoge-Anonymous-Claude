module

public import Proofs.Measure.MeasureZmodPrime5

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256
open aux_sym_10020 AuxNs355

section Central
variable {K : Type} [Field K] {G : Type} [Group G] {M : aux_sym_3844.{0} K} {a : AuxStruct247 G M}

theorem AuxStruct247.aux_eq_lem_1536 (a : AuxStruct247 G M) (g : G) (x y : M.F) : aux_sym_6129 (a.aux_sym_4638 g x) (a.aux_sym_4638 g y) = aux_sym_6129 x y := aux_eq_lem_5471 _ _ x y

theorem AuxStruct247.aux_eq_lem_13965 {u : M.F} (hu : ∀ g, a.aux_sym_4638 g u = u) (g : G) (x : M.F) : aux_sym_6129 (a.aux_sym_4638 g x) u = aux_sym_6129 x u := by
  rw [← a.aux_eq_lem_1536 g x u, hu]

theorem AuxNs37.aux_lem_18324 (hc : AuxNs37 a) {u : M.F} (hu : ∀ g, a.aux_sym_4638 g u = u) :
    ∃ (N : aux_sym_3844.{0} K) (φ : M.toAuxStruct26.Hom N.toAuxStruct26)
      (h : ∀ ι [Fintype ι] (A : M.Sub ι), aux_sym_3844.aux_sym_6360 (M := N) (φ.app ι A) = aux_sym_3844.aux_sym_6360 A) (n n' : N.F),
      aux_sym_6440.aux_sym_9799 n n' ∧ aux_sym_2804 n = aux_sym_2804 u ∧ (∀ x, aux_sym_6440.AuxNs5301 n n' (aux_sym_3844.aux_decl_926 φ (h Unit) x)) ∧
        ∀ x, aux_sym_6129 (aux_sym_3844.aux_decl_926 φ (h Unit) x) n = -aux_sym_6129 x u := by
  obtain ⟨N, φ, h, u', aux_sym_2786, aux_sym_10934⟩ := hc u hu
  refine ⟨N, φ, h, u', _, (aux_sym_7494 _ _).trans aux_sym_2786, ?_, fun x t => (add_comm _ _).trans (aux_sym_10934 x t), fun x => ?_⟩
  · rw [(dist_eq_lem_16 aux_sym_2786).1, aux_eq_lem_7493]
  · have := (aux_sym_2786.aux_sym_6701 _).1 (aux_sym_10934 x)
    rw [aux_eq_lem_5471] at this
    linarith

theorem AuxNs37.aux_le_lem_1395 (hc : AuxNs37 a) {u : M.F} (hu : ∀ g, a.aux_sym_4638 g u = u) (x y : M.F) :
    aux_sym_6129 (x ⊞₂ y) u ≤ aux_sym_6129 x u + aux_sym_6129 y u := by
  obtain ⟨N, φ, h, n, n', -, -, -, e⟩ := hc.aux_lem_18324 hu
  have := aux_lem_27896 n (aux_sym_3844.aux_decl_926 φ (h Unit) x) (aux_sym_3844.aux_decl_926 φ (h Unit) y)
  simp only [← aux_sym_1736, aux_sym_876 n, e] at this
  linarith

theorem AuxNs37.aux_le_lem_9254 (hc : AuxNs37 a) {u : M.F} (hu : ∀ g, a.aux_sym_4638 g u = u) {t : ℝ} (ht : 0 ≤ t) :
    AuxNs2133 {x | aux_sym_6129 x u ≤ t} := by
  refine ⟨isClosed_le (continuous_lem_125.comp (continuous_id.prodMk continuous_const)) continuous_const,
    fun x hx y hy s hs => ?_, 0, by simpa using ht⟩
  have := hc.aux_le_lem_1395 hu ((1 - s).toNNReal • x) (s.toNNReal • y)
  rw [← aux_eq_lem_15348 x y hs, aux_sym_1725, aux_sym_1725, Real.coe_toNNReal _ hs.1,
    Real.coe_toNNReal _ (sub_nonneg.2 hs.2)] at this
  have h₁ := mul_le_mul_of_nonneg_left (show aux_sym_6129 x u ≤ t from hx) (sub_nonneg.2 hs.2)
  have h₂ := mul_le_mul_of_nonneg_left (show aux_sym_6129 y u ≤ t from hy) hs.1
  change aux_sym_6129 (aux_sym_3431 x y s) u ≤ t
  linarith
end Central

section AuxNs5070
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M : aux_sym_3844.{0} K} {a : AuxStruct247 (AuxNs6406 p) M}

theorem aux_eq_lem_7335 (i j : ℕ) : (primeDef_163 p i j).1 (e p i) = e p j := by
  rw [primeDef_163, aux_eq_lem_8944, Equiv.swap_apply_left]

theorem aux_eq_lem_10579 (i j : ℕ) : aux_decl_593 (primeDef_163 p i j) (finsuppDef_53 p i) = finsuppDef_53 p j := by
  rw [primeDef_163, aux_eq_lem_11173, Equiv.swap_apply_left]

theorem AuxNs112.aux_eq_lem_7911 (X : AuxNs112 a) (n : ℕ) : a.aux_sym_4638 (primeDef_163 p 0 n) (X.f 0) = X.f n := by
  rw [X.fld_196 _ _ (aux_ne_zero_lem_5 0), aux_eq_lem_7335]

theorem AuxNs112.aux_eq_lem_9467 (X : AuxNs112 a) (n : ℕ) : a.aux_sym_4638 (primeDef_163 p 0 n) (X.h 0) = X.h n := by
  rw [X.fld_2958 _ _ (aux_lem_23404 0)]
  exact congrArg X.H (aux_eq_lem_10579 0 n)

theorem AuxNs6406.aux_eq_lem_13774 {v : auxDef_270 p} (aux_sym_6589 : v ≠ 0) : ∃ g : AuxNs6406 p, g.1 (e p 0) = v := by
  obtain ⟨φ, hφ, h⟩ := aux_lem_29244 (fun _ : Fin 1 => v) (linearIndependent_unique_iff.2 aux_sym_6589)
  obtain ⟨g, hg⟩ := AuxNs6406.aux_lem_30523 _ φ hφ h
  exact ⟨g, (hg 0).1⟩

theorem AuxNs112.aux_ne_zero_lem_326 (X : AuxNs112 a) {u : M.F} (hu : ∀ g, a.aux_sym_4638 g u = u) :
    (∀ v ≠ 0, aux_sym_6129 (X.F v) u ≤ 0) ∧ aux_sym_6129 (X.h 0) u ≤ 0 := by
  have norm := fun n => X.aux_eq_lem_14674 (Function.Embedding.refl ℕ) n
  refine ⟨fun v aux_sym_6589 => ?_, aux_le_lem_6727 (x := X.h) (ξ := u) (fun n => (norm n).2.le) fun n => ?_⟩
  · obtain ⟨g, rfl⟩ := AuxNs6406.aux_eq_lem_13774 aux_sym_6589
    rw [← X.fld_196 g _ (aux_ne_zero_lem_5 0), AuxStruct247.aux_eq_lem_13965 hu]
    refine aux_le_lem_6727 (x := X.f) (ξ := u) (fun n => (norm n).1.le) fun n => ?_
    rw [← X.aux_eq_lem_7911 n, AuxStruct247.aux_eq_lem_13965 hu]
  · rw [← X.aux_eq_lem_9467 n, AuxStruct247.aux_eq_lem_13965 hu]

variable {w : M.F} (hw : ∀ g, a.aux_sym_4638 (aux_sym_1669 p auxDef_5722 g) w = w)
include hw

theorem aux_eq_lem_1149 {g : AuxNs6406 p} {n : ℕ} (h : g.1 (e p 0) = e p n) (h' : aux_decl_593 g (finsuppDef_53 p 0) = finsuppDef_53 p n) :
    a.aux_sym_4638 g w = a.aux_sym_4638 (primeDef_163 p 0 n) w := by
  obtain ⟨g', e⟩ := aux_eq_lem_11691 ((primeDef_163 p 0 n)⁻¹ * g)
    ((primeDef_163 p 0 n).1.symm_apply_eq.2 (h.trans (aux_eq_lem_7335 0 n).symm)) (LinearMap.ext fun v => by
      have h₁ := LinearMap.congr_fun h' ((primeDef_163 p 0 n).1 v)
      have h₂ := LinearMap.congr_fun (aux_eq_lem_10579 0 n) ((primeDef_163 p 0 n).1 v)
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply] at h₁ h₂
      exact h₁.trans h₂.symm)
  rw [← mul_inv_cancel_left (primeDef_163 p 0 n) g, AuxStruct247.aux_eq_lem_7609, ← e, hw]

theorem aux_eq_lem_11124 {g : AuxNs6406 p} {m n : ℕ} (h : g.1 (e p m) = e p n) (h' : aux_decl_593 g (finsuppDef_53 p m) = finsuppDef_53 p n) :
    a.aux_sym_4638 g (a.aux_sym_4638 (primeDef_163 p 0 m) w) = a.aux_sym_4638 (primeDef_163 p 0 n) w := by
  rw [← AuxStruct247.aux_eq_lem_7609]
  exact aux_eq_lem_1149 hw ((congrArg g.1 (aux_eq_lem_7335 0 m)).trans h)
    ((congrArg (aux_decl_593 g) (aux_eq_lem_10579 0 m)).trans h')

theorem aux_lem_11200 : AuxNs881 fun n => a.aux_sym_4638 (primeDef_163 p 0 n) w := fun i j =>
  ⟨a.aux_sym_4638 (primeDef_163 p i j), aux_lem_22905 _ _, aux_sym_10195 _ _, fun n =>
    aux_eq_lem_11124 hw (aux_eq_lem_8944 _ _ n) (aux_eq_lem_11173 _ _ n)⟩

theorem aux_eq_lem_1646 (g : AuxNs6406 p) :
    a.aux_sym_4638 g (aux_decl_19 fun n => a.aux_sym_4638 (primeDef_163 p 0 n) w) = aux_decl_19 fun n => a.aux_sym_4638 (primeDef_163 p 0 n) w := by
  refine (aux_lem_11200 hw).eq_of_eventually_filter_lem (aux_lem_22905 _ _) ?_
  filter_upwards [g.2, AuxNs6406.eventually_filter_eq_lem_18 g] with n h h' using aux_eq_lem_11124 hw h h'

theorem aux_le_lem_10370 {z : M.F} (hz : ∀ g, a.aux_sym_4638 (aux_sym_1669 p auxDef_5722 g) z = z) :
    aux_sym_6129 z (a.aux_sym_4638 (primeDef_163 p 0 1) w) ≤ aux_sym_6129 z (aux_decl_19 fun n => a.aux_sym_4638 (primeDef_163 p 0 n) w) := by
  rw [aux_sym_876 z (aux_decl_19 _)]
  refine (aux_lem_11200 hw).le_of_eventually_filter_lem_16 ((eventually_ge_atTop 1).mono fun n hn => le_of_eq ?_)
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have e : aux_sym_1669 p auxDef_5722 (primeDef_163 p 0 n) = primeDef_163 p 1 (n + 1) := aux_eq_lem_8898 auxDef_5722 0 n
  rw [← a.aux_eq_lem_1536 (primeDef_163 p 1 (n + 1)), aux_eq_lem_11124 hw (aux_eq_lem_7335 1 _) (aux_eq_lem_10579 1 _), ← e, hz, aux_sym_876]
end AuxNs5070

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M : aux_sym_3844.{0} K} {a : AuxStruct247 (AuxNs6406 p) M} {X : AuxNs112 a} {ε : ℝ} (Φ : AuxNs473 X ε)

theorem AuxNs473.aux_le_lem_6330 (hc : AuxNs37 a) (hΦ : Φ.AuxNs99 ε) {u : M.F} (hu : ∀ g, a.aux_sym_4638 g u = u) :
    aux_sym_6129 Φ.aux_sym_3452 u ≤ ε * aux_sym_2804 u := by
  obtain ⟨hF, hH⟩ := X.aux_ne_zero_lem_326 hu
  have h₀ : aux_sym_6129 Φ.H₀ u ≤ ε * aux_sym_2804 u := by
    obtain ⟨N, φ, h, n, n', aux_sym_2786, norm, aux_sym_10934, e⟩ := hc.aux_lem_18324 hu
    have pos := hΦ N φ h n n' aux_sym_2786 aux_sym_10934
    simp only [e, norm] at pos
    have : 0 ≤ ∑ s, -aux_sym_6129 (X.F (zmodDef_275 s)) u := Finset.sum_nonneg fun s _ => neg_nonneg.2 (hF _ (ne_zero_of_zmod_lem_21 s))
    linarith
  have hb : aux_sym_6129 Φ.b u ≤ ε * aux_sym_2804 u := by
    refine Φ.aux_sym_8974.mem_of_eventually_filter_lem (hc.aux_le_lem_9254 hu (mul_nonneg ((abs_nonneg _).trans Φ.norm) (aux_sym_6881 u)))
      (.of_forall fun n => ?_)
    have e : a.aux_sym_4638 (aux_sym_1669 p auxDef_5722 (primeDef_163 p 0 n)) Φ.H₀ = Φ.H (e p n) := by
      rw [Φ.fld_2958 _ _ (aux_ne_zero_lem_5 0), aux_eq_lem_7335]
    rwa [Set.mem_ofPred_eq, ← e, AuxStruct247.aux_eq_lem_13965 hu]
  have := hc.aux_le_lem_1395 hu Φ.b ((((p : ℝ≥0) + 1) / 2) • X.h 0)
  rw [aux_sym_1725] at this
  have h₁ := mul_nonpos_of_nonneg_of_nonpos (NNReal.coe_nonneg (((p : ℝ≥0) + 1) / 2)) hH
  exact this.trans (by linarith)

theorem AuxNs473.aux_eq_lem_15124 {ε' : ℝ} (Ψ : AuxNs473 X.aux_decl_343 ε') (g : AuxNs6406 p) : a.aux_sym_4638 (aux_sym_1669 p auxDef_5722 g) Ψ.aux_sym_3452 = Ψ.aux_sym_3452 := by
  have := Ψ.aux_eq_lem_13446 (aux_sym_358 p g)
  rwa [AuxStruct247.aux_eq_lem_15653, aux_eq_lem_12387, aux_eq_lem_14519] at this

end aux_sym_4249.aux_sym_1256
