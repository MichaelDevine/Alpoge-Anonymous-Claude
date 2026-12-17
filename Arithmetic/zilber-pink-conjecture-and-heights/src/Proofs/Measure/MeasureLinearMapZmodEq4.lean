module

public import Proofs.Measure.MeasureZmodPrime63

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256
open aux_sym_10020 AuxNs355

section Central
variable {K : Type} [Field K] {G : Type} [Group G] {M : aux_sym_3844.{0} K} {a : AuxStruct247 G M}

theorem AuxStruct247.aux_eq_lem_1536 (a : AuxStruct247 G M) (g : G) (x y : M.F) : aux_sym_6129 (a.aux_sym_4638 g x) (a.aux_sym_4638 g y) = aux_sym_6129 x y :=
  aux_eq_lem_5471 _ _ x y

theorem AuxStruct247.aux_eq_lem_13965 {u : M.F} (hu : ∀ g, a.aux_sym_4638 g u = u) (g : G) (x : M.F) :
    aux_sym_6129 (a.aux_sym_4638 g x) u = aux_sym_6129 x u := by
  rw [← a.aux_eq_lem_1536 g x u, hu]

theorem AuxNs37.aux_lem_18324 (hc : AuxNs37 a) {u : M.F} (hu : ∀ g, a.aux_sym_4638 g u = u) :
    ∃ (N : aux_sym_3844.{0} K) (φ : M.toAuxStruct26.Hom N.toAuxStruct26)
      (h : ∀ ι [Fintype ι] (A : M.Sub ι), aux_sym_3844.aux_sym_6360 (M := N) (φ.app ι A) = aux_sym_3844.aux_sym_6360 A) (n n' : N.F),
      aux_sym_6440.aux_sym_9799 n n' ∧ aux_sym_2804 n = aux_sym_2804 u ∧ (∀ x, aux_sym_6440.AuxNs5301 n n' (aux_sym_3844.aux_decl_926 φ (h Unit) x)) ∧
        ∀ x, aux_sym_6129 (aux_sym_3844.aux_decl_926 φ (h Unit) x) n = -aux_sym_6129 x u := by
  obtain ⟨N, φ, h, v, aux_sym_6589, hk⟩ := hc u hu
  refine ⟨N, φ, h, v, aux_sym_3844.aux_decl_926 φ (h Unit) u, aux_sym_6589.symm, ?_, fun x => (hk x).symm, fun x => ?_⟩
  · rw [(dist_eq_lem_16 aux_sym_6589).1, aux_eq_lem_7493]
  · linarith [(aux_sym_6589.aux_sym_6701 _).1 (hk x), aux_eq_lem_5471 φ (h Unit) x u]

theorem AuxNs37.aux_le_lem_1395 (hc : AuxNs37 a) {u : M.F} (hu : ∀ g, a.aux_sym_4638 g u = u) (x y : M.F) :
    aux_sym_6129 (x ⊞₂ y) u ≤ aux_sym_6129 x u + aux_sym_6129 y u := by
  obtain ⟨N, φ, h, n, n', hn, -, hk, hip⟩ := hc.aux_lem_18324 hu
  have hs := hn.aux_eq_lem_12972 (hk x) (hk y)
  simp only [← aux_sym_1736, aux_sym_876 n, hip] at hs
  linarith

theorem AuxNs37.aux_le_lem_9254 (hc : AuxNs37 a) {u : M.F} (hu : ∀ g, a.aux_sym_4638 g u = u) {t : ℝ}
    (ht : 0 ≤ t) : AuxNs2133 {x | aux_sym_6129 x u ≤ t} := by
  refine ⟨isClosed_le (by unfold aux_sym_6129 aux_sym_2804; fun_prop) continuous_const, fun x hx y hy s hs => ?_,
    ⟨0, by simpa using ht⟩⟩
  simp only [Set.mem_ofPred_eq] at hx hy ⊢
  rw [aux_eq_lem_15348 x y hs]
  refine (hc.aux_le_lem_1395 hu _ _).trans ?_
  rw [aux_sym_1725, aux_sym_1725, Real.coe_toNNReal _ (by linarith [hs.2]),
    Real.coe_toNNReal _ hs.1]
  nlinarith [mul_le_mul_of_nonneg_left hx (sub_nonneg.2 hs.2), mul_le_mul_of_nonneg_left hy hs.1]

end Central

section AuxNs5070
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M : aux_sym_3844.{0} K} {a : AuxStruct247 (AuxNs6406 p) M}

theorem aux_eq_lem_7335 (i j : ℕ) : (primeDef_163 p i j).1 (e p i) = e p j := by
  simp [primeDef_163]

theorem aux_eq_lem_10579 (i j : ℕ) : aux_decl_593 (primeDef_163 p i j) (finsuppDef_53 p i) = finsuppDef_53 p j := by
  simp [primeDef_163]

theorem AuxNs112.aux_eq_lem_7911 (X : AuxNs112 a) (n : ℕ) : a.aux_sym_4638 (primeDef_163 p 0 n) (X.f 0) = X.f n := by
  rw [X.fld_196 _ _ (aux_ne_zero_lem_5 0), aux_eq_lem_7335]

theorem AuxNs112.aux_eq_lem_9467 (X : AuxNs112 a) (n : ℕ) : a.aux_sym_4638 (primeDef_163 p 0 n) (X.h 0) = X.h n :=
  (X.fld_2958 _ _ (aux_lem_23404 0)).trans (congrArg X.H (aux_eq_lem_10579 0 n))

theorem AuxNs6406.aux_eq_lem_13774 {v : auxDef_270 p} (aux_sym_6589 : v ≠ 0) : ∃ g : AuxNs6406 p, g.1 (e p 0) = v := by
  obtain ⟨φ, hφ, hd⟩ := aux_lem_29244 (fun _ : Fin 1 => v) (linearIndependent_unique_iff.2 aux_sym_6589)
  obtain ⟨g, hg⟩ := AuxNs6406.aux_lem_30523 (fun _ : Fin 1 => v) φ hφ hd
  exact ⟨g, by simpa using (hg 0).1⟩

theorem AuxNs112.aux_ne_zero_lem_326 (X : AuxNs112 a) {u : M.F} (hu : ∀ g, a.aux_sym_4638 g u = u) :
    (∀ v ≠ 0, aux_sym_6129 (X.F v) u ≤ 0) ∧ aux_sym_6129 (X.h 0) u ≤ 0 := by
  have hF : ∀ v ≠ 0, aux_sym_6129 (X.F v) u = aux_sym_6129 (X.f 0) u := fun v aux_sym_6589 => by
    obtain ⟨g, rfl⟩ := AuxNs6406.aux_eq_lem_13774 aux_sym_6589
    rw [← X.fld_196 g _ (aux_ne_zero_lem_5 0), AuxStruct247.aux_eq_lem_13965 hu]
  have hf := aux_le_lem_6727 (fun n => (X.aux_eq_lem_14674 (Function.Embedding.refl ℕ) n).1.le)
    fun i => (hF _ (aux_ne_zero_lem_5 _)).ge
  refine ⟨fun v aux_sym_6589 => (hF v aux_sym_6589).trans_le hf, aux_le_lem_6727 (ξ := u)
    (fun n => (X.aux_eq_lem_14674 (Function.Embedding.refl ℕ) n).2.le) fun i => ?_⟩
  change _ ≤ aux_sym_6129 (X.h i) u
  rw [← X.aux_eq_lem_9467 i, AuxStruct247.aux_eq_lem_13965 hu]

variable {w : M.F} (hw : ∀ g, a.aux_sym_4638 (aux_sym_1669 p auxDef_5722 g) w = w)
include hw

theorem aux_eq_lem_1149 {g : AuxNs6406 p} {n : ℕ} (h : g.1 (e p 0) = e p n)
    (h' : aux_decl_593 g (finsuppDef_53 p 0) = finsuppDef_53 p n) : a.aux_sym_4638 g w = a.aux_sym_4638 (primeDef_163 p 0 n) w := by
  have fix : ∀ k : AuxNs6406 p, k.1 (e p 0) = e p 0 → aux_decl_593 k (finsuppDef_53 p 0) = finsuppDef_53 p 0 →
      a.aux_sym_4638 k w = w := fun k h₁ h₂ => (aux_eq_lem_11691 k h₁ h₂).elim fun k' hk => hk ▸ hw k'
  have hs := fix (primeDef_163 p 0 n * primeDef_163 p 0 n) (by simp [primeDef_163, LinearEquiv.mul_apply])
    (by change aux_decl_593 (primeDef_163 p 0 n) (aux_decl_593 (primeDef_163 p 0 n) (finsuppDef_53 p 0)) = _; simp [primeDef_163])
  have hg := fix (primeDef_163 p 0 n * g) (by simp [primeDef_163, LinearEquiv.mul_apply, h])
    (by change aux_decl_593 (primeDef_163 p 0 n) (aux_decl_593 g (finsuppDef_53 p 0)) = _; rw [h']; simp [primeDef_163])
  rw [AuxStruct247.aux_eq_lem_7609] at hs hg
  exact (aux_lem_22905 _ _).injective (hg.trans hs.symm)

theorem aux_eq_lem_11124 {g : AuxNs6406 p} {m n : ℕ} (h : g.1 (e p m) = e p n)
    (h' : aux_decl_593 g (finsuppDef_53 p m) = finsuppDef_53 p n) :
    a.aux_sym_4638 g (a.aux_sym_4638 (primeDef_163 p 0 m) w) = a.aux_sym_4638 (primeDef_163 p 0 n) w := by
  rw [← AuxStruct247.aux_eq_lem_7609]
  exact aux_eq_lem_1149 hw (by simp [primeDef_163, LinearEquiv.mul_apply, h])
    (by change aux_decl_593 g (aux_decl_593 (primeDef_163 p 0 m) (finsuppDef_53 p 0)) = _; simp [primeDef_163, h'])

theorem aux_lem_11200 : AuxNs881 fun n => a.aux_sym_4638 (primeDef_163 p 0 n) w := fun i j =>
  ⟨a.aux_sym_4638 (primeDef_163 p i j), aux_lem_22905 _ _, aux_sym_10195 _ _,
    fun _ => aux_eq_lem_11124 hw (by simp [primeDef_163]) (by simp [primeDef_163])⟩

theorem aux_eq_lem_1646 (g : AuxNs6406 p) :
    a.aux_sym_4638 g (aux_decl_19 fun n => a.aux_sym_4638 (primeDef_163 p 0 n) w) = aux_decl_19 fun n => a.aux_sym_4638 (primeDef_163 p 0 n) w := by
  refine (aux_lem_11200 hw).eq_of_eventually_filter_lem (aux_lem_22905 _ _) ?_
  filter_upwards [g.2, AuxNs6406.eventually_filter_eq_lem_18 g] with n h₁ h₂
  exact aux_eq_lem_11124 hw h₁ h₂

theorem aux_le_lem_10370 {z : M.F} (hz : ∀ g, a.aux_sym_4638 (aux_sym_1669 p auxDef_5722 g) z = z) :
    aux_sym_6129 z (a.aux_sym_4638 (primeDef_163 p 0 1) w) ≤ aux_sym_6129 z (aux_decl_19 fun n => a.aux_sym_4638 (primeDef_163 p 0 n) w) := by
  rw [aux_sym_876, aux_sym_876 z]
  refine (aux_lem_11200 hw).le_of_eventually_filter_lem_16 (eventually_atTop.2 ⟨1, fun n hn => le_of_eq ?_⟩)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hk : a.aux_sym_4638 (aux_sym_1669 p auxDef_5722 (primeDef_163 p 0 k)) (a.aux_sym_4638 (primeDef_163 p 0 1) w) =
      a.aux_sym_4638 (primeDef_163 p 0 (k + 1)) w :=
    aux_eq_lem_11124 hw (by rw [aux_eq_lem_8898]; simp [primeDef_163]) (by rw [aux_eq_lem_8898]; simp [primeDef_163])
  change _ = aux_sym_6129 (a.aux_sym_4638 (primeDef_163 p 0 (k + 1)) w) z
  rw [← hk, ← AuxStruct247.aux_eq_lem_1536 a (aux_sym_1669 p auxDef_5722 (primeDef_163 p 0 k)) (a.aux_sym_4638 (primeDef_163 p 0 1) w) z, hz]

end AuxNs5070

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable {M : aux_sym_3844.{0} K} {a : AuxStruct247 (AuxNs6406 p) M} {X : AuxNs112 a} {ε : ℝ} (Φ : AuxNs473 X ε)

theorem AuxNs473.aux_le_lem_6330 (hc : AuxNs37 a) (hΦ : Φ.AuxNs99 ε) {u : M.F}
    (hu : ∀ g, a.aux_sym_4638 g u = u) : aux_sym_6129 Φ.aux_sym_3452 u ≤ ε * aux_sym_2804 u := by
  obtain ⟨N, φ, h, n, n', hn, h_step_13830, hk, hip⟩ := hc.aux_lem_18324 hu
  have hX := X.aux_ne_zero_lem_326 hu
  have st := hΦ N φ h n n' hn hk
  simp only [hip, h_step_13830, Finset.sum_neg_distrib] at st
  have hsum : ∑ s, aux_sym_6129 (X.F (zmodDef_275 s)) u ≤ 0 :=
    Finset.sum_nonpos fun s _ => hX.1 _ (ne_zero_of_zmod_lem_21 s)
  have hm : ∀ m, aux_sym_6129 (Φ.H (e p m)) u ≤ ε * aux_sym_2804 u := fun m => by
    rw [← aux_eq_lem_7335 0 m, ← Φ.fld_2958 _ _ (aux_ne_zero_lem_5 0), AuxStruct247.aux_eq_lem_13965 hu]
    linarith
  have hε : 0 ≤ ε := (abs_nonneg _).trans Φ.norm
  have hb : aux_sym_6129 Φ.b u ≤ ε * aux_sym_2804 u :=
    Φ.aux_sym_8974.mem_of_eventually_filter_lem (hc.aux_le_lem_9254 hu (mul_nonneg hε (aux_sym_6881 u))) (Eventually.of_forall hm)
  refine (hc.aux_le_lem_1395 hu _ _).trans ?_
  rw [aux_sym_1725]
  linarith [mul_nonpos_of_nonneg_of_nonpos (NNReal.coe_nonneg (((p : ℝ≥0) + 1) / 2)) hX.2]

theorem AuxNs473.aux_eq_lem_15124 {ε' : ℝ} (Ψ : AuxNs473 X.aux_decl_343 ε') (g : AuxNs6406 p) :
    a.aux_sym_4638 (aux_sym_1669 p auxDef_5722 g) Ψ.aux_sym_3452 = Ψ.aux_sym_3452 := by
  have hΨ := Ψ.aux_eq_lem_13446 (aux_sym_358 p g)
  rwa [AuxStruct247.aux_eq_lem_15653, aux_eq_lem_12387, aux_eq_lem_14519] at hΨ

end aux_sym_4249.aux_sym_1256
