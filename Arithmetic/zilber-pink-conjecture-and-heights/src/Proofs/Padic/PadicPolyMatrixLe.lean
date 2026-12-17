import Proofs.Polynomial.PolyMatrixSubmodule23
import Proofs.NumberField.NumberFieldMatrixDet60

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_6929.aux_sym_4990
open Matrix Polynomial
open L (aux_sym_10576)
open E (AuxStruct297)
open aux_sym_10278 (aux_sym_9701)

theorem aux_sym_8326 {n l : ℕ} [Fact l.Prime] {x : Fin n → ℚ_[l]} {z : ℚ_[l]} {t : ℝ} {m : ℕ} (ht : t * l ^ m < l)
    (H : ∀ s, 0 ≤ s → (∀ i, ‖x i‖ ≤ s) → ‖z‖ ≤ t * s) {s : ℝ} (s0 : 0 ≤ s) (h : ∀ i, ‖x i‖ ≤ s) : ‖z‖ ≤ ((l : ℝ) ^ m)⁻¹ * s := by
  have aux_sym_7933 : (0 : ℝ) < l := Nat.cast_pos.2 (Fact.out : l.Prime).pos
  by_cases e : x = 0
  · exact ((H 0 le_rfl fun i => by simp [e]).trans_eq (mul_zero t)).trans (by positivity)
  obtain ⟨i, hi⟩ := Function.ne_iff.1 e
  obtain ⟨j, -, hj⟩ := Finset.exists_max_image Finset.univ (‖x ·‖) ⟨i, Finset.mem_univ i⟩
  have p : 0 < ‖x j‖ := (norm_pos_iff.2 hi).trans_le (hj i (Finset.mem_univ i))
  have := (Padic.norm_le_pow_iff_norm_lt_pow_add_one (z / x j) (-m)).2 (by
    rw [norm_div, zpow_add_one₀ aux_sym_7933.ne', _root_.zpow_neg, zpow_natCast, ← div_eq_inv_mul]
    exact ((div_le_iff₀ p).2 (H _ p.le fun i => hj i (Finset.mem_univ i))).trans_lt ((lt_div_iff₀ (by positivity)).2 ht))
  rw [norm_div, div_le_iff₀ p, _root_.zpow_neg, zpow_natCast] at this
  exact this.trans (mul_le_mul_of_nonneg_left (h j) (by positivity))

section
variable {n : ℕ} (L : MatrixSumStruct n) {K : Type} [Field K] (v : Val K)
def aux_sym_9700 (h : aux_sym_3583 n K) (r : ℝ) (g : aux_sym_5046 n K) : Prop :=
  ∀ i, ∀ x ∈ lo L h i, ∀ s, 0 ≤ s → AuxNs34 v s x → ∃ y ∈ lo L h i, AuxNs34 v s y ∧ AuxNs34 v (|r| * s) (g *ᵥ x - y)
variable {L v} {g : GL (Fin n) K} {h : aux_sym_3583 n K} {r : ℝ}
theorem aux_iff_lem_138 : g ∈ aux_sym_7328 L v h r ↔ (aux_sym_8736 v 1 g.1 ∧ aux_sym_9700 L v h r g.1) ∧ aux_sym_8736 v 1 g⁻¹.1 ∧ aux_sym_9700 L v h r g⁻¹.1 := Submonoid.mem_units_iff _ _
theorem aux_iff_lem_700 : g ∈ aux_sym_10459 L v r ↔ g ∈ G L K ∧ (aux_sym_8736 v 1 g.1 ∧ aux_sym_8736 v |r| (g.1 - 1)) ∧ aux_sym_8736 v 1 g⁻¹.1 ∧ aux_sym_8736 v |r| (g⁻¹.1 - 1) :=
  Subgroup.mem_inf.trans (and_congr_right' (Submonoid.mem_units_iff _ _))
theorem aux_lem_18774 {a : Type} {x y : a → K} (p : AuxNs34 v r x) (q : AuxNs34 v r y) : AuxNs34 v r (x - y) := by
  rw [sub_eq_add_neg]; exact AuxNs34.add p fun i => by simpa using q i
end

variable {D D₁ : AuxStruct54} {F : AuxStruct297} {ε : aux_sym_5046 D.n ℂ} {q : ℕ} (b : aux_sym_7990 D D₁ F ε q)
section
variable {K : Type} [Field K] {v : Val K}
theorem aux_lem_17352 {r : ℝ} (aux_sym_6612 : 0 ≤ r) {A : aux_sym_5046 D.n K} (h : aux_sym_8736 v r A) : aux_sym_8736 v r (b.ext K A) := fun i j => by
  rw [aux_sym_7990.ext, Matrix.sum_apply]
  refine aux_le_lem_93 _ aux_sym_6612 fun k _ => ?_
  simpa only [one_mul, mul_one] using ((show aux_sym_8736 v 1 (aux_sym_7081 K (b.O k * b.ι)) from fun _ _ => aux_le_lem_6295 v _).mul h one_pos.le aux_sym_6612).mul
    (show aux_sym_8736 v 1 (aux_sym_7081 K (b.X k)) from fun _ _ => aux_le_lem_6295 v _) (by positivity) one_pos.le i j
theorem aux_eq_lem_3216 (A : aux_sym_5046 D.n K) : b.ext K A - 1 = b.ext K (A - 1) := by
  have := congrArg (Int.castRingHom K).mapMatrix b.one.1
  rw [map_one, map_sum] at this
  rw [← this, aux_sym_7990.ext, aux_sym_7990.ext, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, RingHom.mapMatrix_apply, aux_decl_370]; rfl
end

variable {l : ℕ} [Fact l.Prime] {v : aux_sym_360 l}
theorem of_complex_lem_200 (hε : ε ∈ aux_sym_5619 D.L ℂ) {k : aux_sym_5046 D.n ℚ_[l]} {k₁ : aux_sym_5046 D₁.n ℚ_[l]}
    (e : ∀ σ : aux_sym_5908, b.J'.map σ * k₁.map v.κ = k.map v.κ * b.J'.map σ) (aux_sym_7635 : aux_sym_8736 (aux_sym_10744 l) 1 k₁) {h : aux_sym_3583 D₁.n ℚ_[l]} {h₀ : aux_sym_3583 D.n ℂ}
    (hc : ∀ σ : aux_sym_5908, b.J'.map σ *ᵥ (v.κ ∘ h) = 0 ∨ ∃ ρ, v.AuxNs399 ρ ∧ b.J'.map σ *ᵥ (v.κ ∘ h) = ρ ∘ h₀) {r B : ℝ} {c m : ℕ}
    (f : aux_sym_9700 D.L v.toVal h₀ r (k.map v.κ)) (z : aux_sym_9732 D₁.L c h) (aux_sym_9577 : 0 ≤ B)
    (g : ∀ S : Set ℤ, ∃ π ∈ Algebra.adjoin ℚ {ad D₁.L ℂ (v.κ ∘ h)}, aux_sym_8736 v.toVal B π ∧ ∀ i, ∀ y ∈ wt D₁.L (v.κ ∘ h) i,
      (i ∈ S → π *ᵥ y = y) ∧ (i ∉ S → π *ᵥ y = 0))
    (N : B * (l ^ q.factorization l * (|r| * l ^ q.factorization l)) * l ^ m < l) : aux_sym_9700 D₁.L (aux_sym_10744 l) h ((l : ℝ) ^ m)⁻¹ k₁ := by
  intro i x aux_sym_4537 s s0 lx
  obtain ⟨π, p1, p2, aux_sym_838⟩ := g {j | ¬ j ≤ i}
  rw [Algebra.adjoin_singleton_eq_range_aeval] at p1
  obtain ⟨p, p1⟩ := p1
  obtain ⟨π, rfl⟩ : ∃ π' : aux_sym_5046 D₁.n ℚ_[l], π'.map v.κ = π := ⟨_, by rw [aeval_eq_of_poly_lem_10, aux_decl_282]; exact p1⟩
  have l1 : (1 : ℝ) ≤ l ^ m := one_le_pow₀ (Nat.one_le_cast.2 (Fact.out : l.Prime).pos)
  have A : AuxNs34 (aux_sym_10744 l) (((l : ℝ) ^ m)⁻¹ * s) (π *ᵥ k₁ *ᵥ x) := fun j => aux_sym_8326 N (fun s s0 lx => by
    have : ∀ σ : aux_sym_5908, ∃ y ∈ lo D.L (b.J'.map σ *ᵥ (v.κ ∘ h)) i, AuxNs34 v.toVal (|r| * (l ^ q.factorization l * s))
        (k.map v.κ *ᵥ b.J'.map σ *ᵥ (v.κ ∘ x) - y) := fun σ => by
      have a1 := mem_of_matrix_lem_24 (hom b hε σ _) (aux_lem_13674 v.κ aux_sym_4537)
      have a2 := (of_matrix_ring_hom_lem_6 v b.aux_sym_10091.2.1 b.rat.2.2.2.1 σ).aux_sym_317 (aux_iff_lem_280.2 lx) (by positivity) s0
      generalize b.J'.map σ *ᵥ (v.κ ∘ x) = u at a1 a2
      rcases hc σ with c0 | ⟨ρ, d, c0⟩ <;> rw [c0] at a1 ⊢
      · refine ⟨_, mem_of_matrix_lem_24 (A := k.map v.κ) (by simp [aux_sym_6671.L.aux_eq_zero_lem_1359]) a1, fun j => ?_⟩
        rw [sub_self, Pi.zero_apply, map_zero]; positivity
      · obtain ⟨y, aux_sym_2778, -, y2⟩ := f i (ρ.symm ∘ u) (by simpa only [show ρ.symm ∘ ρ ∘ h₀ = h₀ from eq_of_complex_lem_505 ρ.symm h₀] using aux_lem_13674 ρ.symm a1) _
          (by positivity) ((iff_of_complex_lem_92 (aux_lem_8485 d)).2 a2)
        exact ⟨_, aux_lem_13674 ρ aux_sym_2778, by simpa only [aux_decl_976, aux_sym_192, aux_lem_31347 d, eq_of_complex_lem_505] using (iff_of_complex_lem_92 d).2 y2⟩
    choose y aux_sym_2778 y2 using this
    have E : v.κ ∘ (π *ᵥ k₁ *ᵥ x) = π.map v.κ *ᵥ ∑ σ ∈ b.s, b.J.map σ *ᵥ (k.map v.κ *ᵥ b.J'.map σ *ᵥ (v.κ ∘ x) - y σ) := by
      rw [aux_sym_192, aux_sym_192, aux_sym_1898 b (k₁.map v.κ *ᵥ _), mulVec_sum, mulVec_sum]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [mulVec_sub, mulVec_sub, of_i_sup_lem (π.map v.κ *ᵥ · = 0) (mulVec_zero _) (fun x y p q => by rw [mulVec_add, p, q, add_zero])
        (fun j a y m => (aux_sym_838 j y m).2 (not_not.2 a)) (mem_of_matrix_lem_24 (hom' b hε σ _) (aux_sym_2778 σ)), sub_zero, mulVec_mulVec _ (b.J'.map σ), e,
        ← mulVec_mulVec]
    have := p2.aux_sym_317 (x := ∑ σ ∈ b.s, b.J.map σ *ᵥ (k.map v.κ *ᵥ b.J'.map σ *ᵥ (v.κ ∘ x) - y σ)) (fun j => by
      rw [Finset.sum_apply]
      exact aux_le_lem_93 _ (by positivity) fun σ _ => (of_matrix_ring_hom_lem_6 v b.aux_sym_10091.2.1 b.rat.2.2.1 σ).aux_sym_317 (y2 σ) (by positivity) (by positivity) j)
      aux_sym_9577 (by positivity : (0 : ℝ) ≤ l ^ q.factorization l * (|r| * (l ^ q.factorization l * s)))
    rw [← E] at this
    exact (aux_iff_lem_280.1 this j).trans_eq (by ring)) s0 lx
  refine ⟨k₁ *ᵥ x - π *ᵥ k₁ *ᵥ x, aux_lem_27012 z (fun y => y - π *ᵥ y ∈ lo D₁.L h i) (by simp) (fun x y p q => by
      simpa only [mulVec_add, add_sub_add_comm] using add_mem p q) (fun j _ y m => ?_) _,
    aux_lem_18774 (one_mul s ▸ aux_sym_7635.aux_sym_317 lx one_pos.le s0) fun j => (A j).trans (mul_le_of_le_one_left s0 (inv_le_one_of_one_le₀ l1)), ?_⟩
  · have := aux_sym_838 j _ ((aux_lem_3856 v.κ).2 m)
    rw [← aux_sym_192, ← aux_decl_40 v.κ] at this
    by_cases a : j ≤ i
    · rw [aux_sym_3596 _ (this.2 (not_not.2 a)), sub_zero]; exact aux_mem_lem_1498 a m
    · rw [aux_sym_3596 _ (this.1 a), sub_self]; exact zero_mem _
  · rwa [sub_sub_cancel, abs_of_nonneg (by positivity)]

theorem aux_sym_2053 (hE : auxDef_10730) : auxDef_12615 := by
  intro c c₁
  obtain ⟨N, hN⟩ := aux_lem_7604 c₁
  refine ⟨N + 2, fun C C' hC => ⟨0, fun D D' i q s τ q₁ κ l m k hk p0 k₁ g₁ e₁ => ?_⟩⟩
  obtain ⟨-, -, aux_sym_2418, -, -, num, aux_sym_3262⟩ := κ.on l m
  rw [aux_sym_2418]
  generalize κ.d l m = d at aux_sym_3262
  have hε := s.aux_sym_5284.1.fa.2.2.1
  obtain ⟨Φ, hΦ⟩ := (hE _ _ _ _ _ κ.b hε).1 ℚ_[l] (τ.v l).κ
  have t : aux_sym_9729 κ.b (τ.v l) d.e₁ := ⟨aux_sym_3262.on.1, fun σ n => (aux_sym_3262.off σ n).1⟩
  have l1 : (1 : ℝ) ≤ l.1 := Nat.one_le_cast.2 l.2.pos
  have aux_sym_6612 := (τ.pl l m).2.2.2.1
  have ok : AuxNs149 κ.D₁.L (τ.v l).toVal c₁ (l.1 ^ q₁.factorization l) := ⟨d.ok.1.1, by
    rw [← aux_eq_lem_5615 (τ.v l).κ, ← RingHom.mapMatrix_apply, ← RingHom.map_det, ← map_natCast (τ.v l).κ, ← map_mul, (τ.v l).nm]
    exact d.ok.1.2⟩
  have e1 {y} (h : d.e *ᵥ y = y) : d.e₁ *ᵥ y = y := by rw [← h, mulVec_mulVec, d.cut.2.2.1]
  have H (k) (hk : k ∈ aux_sym_10459 D.L (aux_sym_10744 l) (l.1 ^ (C * q₁.factorization l))⁻¹) (p0 : aux_sym_3824 (τ.v l) k ∈ AuxNs49 τ l) (k₁) (e : k₁ = (Φ ⟨k, hk.1⟩).1.1) :
      (aux_sym_8736 (aux_sym_10744 l) 1 k₁ ∧ aux_sym_8736 (aux_sym_10744 l) |((l.1 : ℝ) ^ (C * q₁.factorization l))⁻¹| (k₁ - 1)) ∧
      ∀ h ∈ [d.h, d.h'], aux_sym_9700 κ.D₁.L (aux_sym_10744 l) h ((l.1 : ℝ) ^ (τ.a l + C * q₁.factorization l))⁻¹ k₁ := by
    obtain ⟨a1, -, a2⟩ := hΦ ⟨k, hk.1⟩
    rw [← e] at a1 a2
    have aux_sym_7635 : aux_sym_8736 (aux_sym_10744 l) 1 k₁ := a1 ▸ aux_lem_17352 κ.b one_pos.le (aux_iff_lem_700.1 hk).2.1.1
    refine ⟨⟨aux_sym_7635, by rw [a1, aux_eq_lem_3216]; exact aux_lem_17352 κ.b (abs_nonneg _) (aux_iff_lem_700.1 hk).2.1.2⟩, fun h aux_sym_442 => ?_⟩
    have z : aux_sym_9732 κ.D₁.L c₁ h := by
      rcases List.mem_pair.1 aux_sym_442 with rfl | rfl
      exacts [d.ty.1.aux_sym_1289.1, d.ty.2]
    refine of_complex_lem_200 κ.b hε a2 aux_sym_7635 (h₀ := τ.h) (fun σ => ?_) (aux_iff_lem_138.1 p0.2).1.2 z (by positivity) (hN _ _ _ _ _ ok _ ((aux_iff_lem_1896 _).2 z)
      (aux_iff_lem_280.2 (d.aux_sym_2926.1 h (by rcases List.mem_pair.1 aux_sym_442 with rfl | rfl <;> simp)))) (lt_of_le_of_lt ?_ num)
    · rcases List.mem_pair.1 aux_sym_442 with rfl | rfl
      · exact (t.cases (e1 d.ty.1.mem.1) σ).imp_right fun ⟨ρ, a, _, b⟩ => ⟨ρ, a, aux_sym_3262.on.2.2.1 ▸ b⟩
      · by_cases n : aux_sym_7508 (τ.v l) i.F σ
        · exact .inl (by rw [← t.on n, ← mulVec_mulVec, ← aux_sym_192, d.cut.2.2.2.2, aux_decl_40, mulVec_zero])
        · exact (aux_sym_3262.off σ n).2.2.imp_right fun ⟨ρ, a, _, b⟩ => ⟨ρ, a, b⟩
    · generalize q₁.factorization l = β
      rw [abs_of_pos aux_sym_6612, show ((l.1 : ℝ) ^ β) ^ N * (l.1 ^ β * (τ.r l * l.1 ^ β)) * l.1 ^ (τ.a l + C * β) =
        τ.r l * l.1 ^ (τ.a l + (C + (N + 2)) * β) by ring]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ l1 (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _)) aux_sym_6612.le
  obtain ⟨a1, -, a2⟩ := hΦ ⟨k, hk.1⟩
  have aux_sym_6527 : k₁ = (Φ ⟨k, hk.1⟩).1 := Units.ext (e₁.trans a1.symm)
  obtain ⟨u1, aux_sym_8753⟩ := H k hk p0 k₁.1 (by rw [aux_sym_6527])
  obtain ⟨aux_sym_3055, aux_sym_2416⟩ := H k⁻¹ (inv_mem hk) (map_inv (aux_sym_3824 (τ.v l)) k ▸ inv_mem p0) k₁⁻¹.1
    (by rw [aux_sym_6527]; exact congrArg (·.1.1) (map_inv Φ ⟨k, hk.1⟩).symm)
  rw [← aux_sym_6527] at a2
  obtain ⟨⟨⟨aux_sym_1208, aux_sym_9551⟩, pt⟩, -⟩ := p0
  replace aux_sym_9551 := fun σ : aux_sym_5908 => aux_iff_lem_396.1 aux_sym_9551 _ ⟨σ, rfl⟩
  replace pt := fun a m => aux_iff_lem_665.1 (Subgroup.mem_iInf.1 (Subgroup.mem_iInf.1 pt a) m)
  have a3 : κ.b.J' * k₁.1.map (τ.v l).κ = (aux_sym_3824 (τ.v l) k).1 * κ.b.J' := a2 (.refl ℂ)
  have c1 := (aux_iff_lem_718.1 g₁).2 _ d.cut.1
  refine ⟨⟨⟨⟨aux_iff_lem_700.2 ⟨g₁, u1, aux_sym_3055⟩, aux_iff_lem_396.2 ?_⟩, aux_iff_lem_665.2 ?_⟩, aux_iff_lem_138.2 ⟨⟨u1.1, aux_sym_8753 _ (by simp)⟩, aux_sym_3055.1, aux_sym_2416 _ (by simp)⟩⟩,
    aux_iff_lem_138.2 ⟨⟨u1.1, aux_sym_8753 _ (by simp)⟩, aux_sym_3055.1, aux_sym_2416 _ (by simp)⟩⟩
  · rintro _ (rfl | rfl)
    · have := t.eq_of_matrix_lem_587 (A := d.e * k₁.1) (B := k₁.1 * d.e) (by
        rw [aux_decl_370, aux_decl_370, ← Matrix.mul_assoc, ← Matrix.mul_assoc, aux_sym_3262.on.2.1, a3, Matrix.mul_assoc, Matrix.mul_assoc, aux_sym_3262.on.2.1, a3,
          ← Matrix.mul_assoc, ← Matrix.mul_assoc]
        exact congrArg (· * κ.b.J') (aux_sym_9551 (.refl ℂ)))
      rwa [← mul_assoc, ← mul_assoc, c1, mul_assoc k₁.1, d.cut.2.2.1] at this
    · refine aux_sym_5879 (τ.v l).κ (eq_of_matrix_complex_lem_149 κ.b fun σ => ?_)
      have := aux_iff_lem_1168.1 ((s.aux_sym_5284.1.ww.2.2.2.2.2.2.2 _ (aux_sym_5801 (σ.symm : ℂ →+* ℂ) aux_sym_1208)).1 (aux_iff_lem_1168.2 (aux_sym_5879 σ (by
        rw [aux_decl_370, aux_decl_370]; exact (aux_lem_16800 σ (aux_sym_3824 (τ.v l) k).1).symm ▸ aux_sym_9551 σ))) fun a m => aux_iff_lem_665.2 (aux_sym_3596 σ (by
        rw [aux_sym_192]; exact (aux_lem_16800 σ (aux_sym_3824 (τ.v l) k).1).symm ▸ pt _ (aux_lem_7480 σ m))))
      replace this : s.w.1.map σ * k.1.map (τ.v l).κ = k.1.map (τ.v l).κ * s.w.1.map σ := by
        rw [← aux_lem_16800 σ (k.1.map _), ← aux_decl_370, ← aux_decl_370]; exact congrArg (Matrix.map · σ) this
      rw [aux_decl_370, aux_decl_370, aux_eq_lem_2129, ← Matrix.mul_assoc, ← Matrix.mul_assoc, up κ.b κ.aux_sym_1254.2.1, a2, Matrix.mul_assoc, Matrix.mul_assoc,
        up κ.b κ.aux_sym_1254.2.1, a2, ← Matrix.mul_assoc, ← Matrix.mul_assoc, this]
  · have e2 : d.e₁ *ᵥ (d.x - d.e *ᵥ d.x) = d.x - d.e *ᵥ d.x := by rw [mulVec_sub, mulVec_mulVec, d.cut.2.2.1, d.cut.2.2.2.1]
    have aux_sym_7858 : κ.b.J' *ᵥ ((τ.v l).κ ∘ (d.x - d.e *ᵥ d.x)) = τ.x - i.e *ᵥ τ.x := by
      rw [aux_decl_976, aux_sym_192, mulVec_sub, mulVec_mulVec, aux_sym_3262.on.2.1, ← mulVec_mulVec, aux_sym_3262.on.2.2.2]
    have := t.aux_eq_lem_5137 (x := k₁.1 *ᵥ (d.x - d.e *ᵥ d.x)) (y := d.x - d.e *ᵥ d.x) (by
      rw [aux_sym_192, mulVec_mulVec, a3, ← mulVec_mulVec, aux_sym_7858]
      rcases τ.aux_sym_5862.mem.2.2.2.2 with h | h
      · exact pt _ (h ▸ s.aux_sym_5284.1.mu.2.2.2.2.1)
      · rw [h, sub_self, mulVec_zero])
    rwa [mulVec_mulVec, c1, ← mulVec_mulVec, e2] at this
end aux_sym_6671.aux_sym_6929.aux_sym_4990
