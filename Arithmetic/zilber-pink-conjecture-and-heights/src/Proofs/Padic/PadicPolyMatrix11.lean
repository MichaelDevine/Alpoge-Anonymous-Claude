import Proofs.Padic.PadicPolyMatrixEq4

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_4504.aux_sym_8015
open Matrix AuxStruct54
open L (aux_sym_10576)
open aux_sym_7836 (AuxNs34 aux_sym_3395 aux_sym_10647)
open aux_sym_4729.AuxNs6639 (aux_decl_370)
section
variable {n p : ℕ}
theorem aux_lem_9693 {q : auxDef_9580 p} {N M : ℕ} {a : aux_sym_5046 n (aux_sym_1633 p)} (d : N ∣ M) (h : aux_sym_2031 q 1 ((N : aux_sym_1633 p) • a)) : aux_sym_2031 q 1 ((M : aux_sym_1633 p) • a) := fun i j =>
  ((norm_mul (M : ℚ_[q.1.1]) _).trans_le (mul_le_mul_of_nonneg_right (aux_sym_7175 q d) (norm_nonneg _))).trans
    ((norm_mul (N : ℚ_[q.1.1]) _).symm.trans_le (h i j))
theorem aux_sym_868 {G : Type} [Group G] {w η t : G} (h : Commute (w⁻¹ * η * w) t) : Commute η (w * t * w⁻¹) := by
  have := h.map (MulAut.conj w)
  rwa [show MulAut.conj w (w⁻¹ * η * w) = η by rw [MulAut.conj_apply]; group] at this
theorem subgroup_mem_of_finset_lem {ι : Type} (t : ι → U n p) (Z : U n p → Prop) (s : Finset ι)
    (h : ∀ i ∈ s, (∃ M, ∀ k : ℕ, aux_sym_574 M (t i ^ k)) ∧ Z (t i) ∧ ∀ η, Z η → Commute η (t i)) :
    ∃ (T : Subgroup (U n p)) (N : ℕ), (∀ i ∈ s, t i ∈ T) ∧ ∀ a ∈ T, aux_sym_574 N a ∧ ∀ η, Z η → Commute η a := by
  induction s using Finset.cons_induction with
  | empty => exact ⟨⊥, 1, by simp, by
      rintro _ rfl
      exact ⟨aux_sym_5111.2 fun _ => ⟨aux_lem_23791, aux_lem_23791⟩, fun _ _ => .one_right _⟩⟩
  | cons i s m ih =>
    obtain ⟨T, N, a, b⟩ := ih fun j k => h j (Finset.mem_cons_of_mem k)
    obtain ⟨⟨M, c⟩, z, d⟩ := h i (Finset.mem_cons_self _ _)
    refine ⟨⟨⟨⟨{x | ∃ a ∈ T, ∃ k : ℤ, x = a * t i ^ k}, ?_⟩, 1, one_mem _, 0, by simp⟩, ?_⟩, N * M,
      (Finset.forall_mem_cons _ _).2 ⟨⟨1, one_mem _, 1, by simp⟩, fun j k => ⟨_, a j k, 0, by simp⟩⟩, ?_⟩
    · rintro _ _ ⟨x, u, k, rfl⟩ ⟨y, v, l, rfl⟩
      exact ⟨_, mul_mem u v, k + l, by rw [_root_.zpow_add, (((b y v).2 _ z).zpow_left k).mul_mul_mul_comm]⟩
    · rintro _ ⟨x, u, k, rfl⟩
      exact ⟨_, inv_mem u, -k, by rw [← (((b x u).2 _ z).zpow_left k).eq, _root_.mul_inv_rev, _root_.zpow_neg]⟩
    · rintro _ ⟨x, u, k, rfl⟩
      refine ⟨(b x u).1.mul ?_, fun η e => ((b x u).2 η e).mul_right ((d η e).zpow_right k)⟩
      obtain ⟨k, rfl | rfl⟩ := k.eq_nat_or_neg
      exacts [(c k).aux_decl_157 (_root_.zpow_natCast _ _).symm, (c k).aux_decl_130.aux_decl_157 (by rw [_root_.zpow_neg, _root_.zpow_natCast])]
end
variable {D : AuxStruct54} {C : D.AuxNs171} {p : ℕ}
theorem aux_lem_12350 {x : (aux_sym_5046 D.n ℚ)ˣ} {d : ℕ} (h : D.Hom D x.1) (d0 : 0 < d) (a : ∃ A, aux_sym_3395 A = (d : ℚ) • x.1) (b : ∃ A, aux_sym_3395 A = (d : ℚ) • x⁻¹.1) :
    AuxNs6498.aux_sym_10430 D D d x.1 := K.aux_iff_lem_2089.2 ⟨d0, coe_units_inv x ▸ x.mul_inv, h, B.aux_lem_16098 h ((isUnit_iff_isUnit_det _).1 x.isUnit).ne_zero, a,
  coe_units_inv x ▸ b⟩

theorem aux_lem_12209 : aux_sym_4729.AuxNs6639.AuxNs539 := fun D C p hp e h3 c1 c2 aux_sym_10146 aux_sym_10046 aux_sym_4544 grp red rat aux_sym_6291 aux_sym_922 P γ θ g N N₁ N₂ T ⟨⟨b, bs⟩, aux_sym_5344, hg⟩ aux_sym_1876 hT ι s t ht l =>
    by_contra fun no => by
  classical
  replace no : ∀ i ∈ s, ∀ j ∈ s, aux_sym_574 1 (g⁻¹ * ((t i)⁻¹ * t j) * g) → i = j := fun i a j b c => by_contra fun d => no ⟨i, a, j, b, d, c⟩
  obtain ⟨gp, ga, -⟩ := grp
  obtain ⟨g1, gi⟩ := gp _ (.inl (.inr rfl))
  have r2 := fun P Q => (red.2.1 P Q).2
  have h_step_45792 := of_prime_lem_153 hp.out hg.2.1 (aux_lem_16321 bs.2.2.2.1) hg.2.2.1
  have h_step_15460 : aux_sym_4529 e γ θ γ := ⟨aux_mem_lem_2506 bs.2.2.2.1, .refl _, aux_sym_5344.2.2⟩
  let S : Submonoid (U D.n p) :=
    { carrier := {η | aux_sym_4529 e γ θ η ∧ aux_sym_22 P (P.aux_decl_212 η.1) ∧ ∃ t ∈ T, aux_sym_574 1 (g⁻¹ * (t * η) * g)}
      mul_mem' := fun ⟨a, b, t, c, d⟩ ⟨a', b', t', c', d'⟩ => ⟨⟨(gi _ a.1).2.2 _ a'.1, a.2.1.mul_left a'.2.1, a.2.2.mul_left a'.2.2⟩,
        (r2 _ _ b').2.1 _ (.inl (aux_eq_lem_12382 (P := P) _ _ ▸ (r2 _ _ b).2.2 _ (ga a'.1))), _, T.mul_mem c c',
        (d.mul d').aux_decl_157 (aux_eq_lem_2395 ((hT _ c').2 _ (.inr a)) _ _ _)⟩
      one_mem' := ⟨⟨g1, .one_left _, .one_left _⟩, (aux_eq_lem_9541 (P := P)).symm ▸ (r2 _ _ aux_sym_5344.2.1).2.1 _ (.inl (r2 _ _ aux_sym_5344.2.1).1), 1, T.one_mem,
        (h_step_45792.pow 0).aux_decl_157 (by group)⟩ }
  have hS := aux_sym_922 P b γ (S.map (Units.coeHom _)) (N₂ * (N₁ * 1 * N₁)) bs (by
    rintro _ ⟨η, ⟨a, b, t, c, d⟩, rfl⟩
    exact ⟨a.1, b, congrArg Units.val a.2.1, ((hT t c).1.aux_decl_130.mul ((hg.2.1.mul d).mul hg.2.1.aux_decl_130)).aux_decl_157 (y := η) (by group)⟩)
  rw [Submonoid.coe_map, Units.coeHom_injective.encard_image, ← Nat.cast_pow] at hS
  have := aux_sym_6671.aux_sym_8015.aux_lem_150 s (fun i j => ∃ η ∈ S, aux_sym_574 1 (g⁻¹ * ((t i)⁻¹ * η * t j) * g)) (B := (3 * N * p) ^ aux_sym_10046) (fun s' aux_sym_9323 l => ?_) fun j _ =>
    ⟨(aux_lem_11228 _ (fun i m => m.2) fun i a i' b η c d => no i a.1 i' b.1 ((c.mul d.aux_decl_130).aux_decl_157 (by group))).trans hS,
      (aux_lem_11228 _ (fun i m => m.2) fun i a i' b η c d => no i a.1 i' b.1 ((c.aux_decl_130.mul d).aux_decl_157 (by group))).trans hS⟩
  · have x1 : p ≤ N * p := Nat.le_mul_of_pos_left _ hg.2.2.2.1
    have aux_sym_9368 : 3 * N * p ≤ N * p * (N * p) := by rw [mul_assoc]; exact Nat.mul_le_mul_right _ (by omega)
    have aux_sym_9616 : 2 * p ^ aux_sym_4544 + 1 ≤ N * p * (N * p) ^ aux_sym_4544 := (show _ ≤ 3 * p ^ aux_sym_4544 by have := pow_pos hp.out.pos aux_sym_4544; omega).trans
      (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left x1 _))
    exact l.not_ge (this.trans ((Nat.mul_le_mul (Nat.pow_le_pow_left aux_sym_9368 _) aux_sym_9616).trans_eq (by generalize N * p = X; ring)))
  have aux_sym_6521 := fun i (m : i ∈ s') => (ht i (aux_sym_9323 m)).1
  have key : ∀ i x M, Commute x (t i) → aux_sym_574 M (g⁻¹ * x * g) → AuxNs3969 M ((t i * g).1⁻¹ * x.1 * (t i * g).1) :=
    fun i x M c d => coe_units_inv (t i * g) ▸ d.aux_decl_157 (y := (t i * g)⁻¹ * x * (t i * g)) (by
      conv_lhs => rw [← c.symm.inv_mul_cancel]
      group) rfl
  obtain ⟨i, aux_sym_3, j, aux_sym_4182, ne, κ, h_step_42506, h⟩ := aux_sym_6291 _ _ γ θ ι _ (fun _ => P) (fun i => (t i * g).1) ⟨three_pos, dvd_rfl, K.aux_sym_10146 h3⟩
    l aux_sym_5344.1 fun i m => ⟨(rat P b γ bs).1, aux_sym_5344.2.1, K.aux_mem_lem_2510 (ht i (aux_sym_9323 m)).2 aux_sym_1876, key i γ 1 ((hT _ (aux_sym_6521 i m)).2 _ (.inr h_step_15460)) h_step_45792,
      key i θ N ((hT _ (aux_sym_6521 i m)).2 _ (.inl rfl)) hg.2.2.2⟩
  obtain ⟨⟨κ, rfl⟩, -⟩ := (gp _ (.inr ⟨_, rfl⟩)).2 κ h_step_42506
  simp only [← coe_units_inv, ← Units.val_mul, Units.val_inj] at h
  have d : aux_sym_574 1 (g⁻¹ * ((t i)⁻¹ * (t i * g * κ * (t j * g)⁻¹) * t j) * g) := (aux_lem_16321 h_step_42506).aux_decl_157 (by group)
  have z : aux_sym_4529 e γ θ _ := ⟨h.1, h.2.1, h.2.2.1⟩
  exact ⟨i, aux_sym_3, j, aux_sym_4182, ne, _, ⟨z, (r2 _ _ h.2.2.2).1, _, T.mul_mem (T.inv_mem (aux_sym_6521 i aux_sym_3)) (aux_sym_6521 j aux_sym_4182),
    d.aux_decl_157 (by rw [mul_assoc (t i)⁻¹, ((hT _ (aux_sym_6521 j aux_sym_4182)).2 _ (.inr z)).eq, mul_assoc (t i)⁻¹])⟩, d⟩

section
variable [hp : Fact p.Prime] (aux_sym_1539 : E.auxDef_6171) (aux_sym_6833 : E.AuxStruct65 D) (h3 : 3 < p)
include aux_sym_1539 aux_sym_6833 h3
theorem aux_sym_7063 {x : (aux_sym_5046 D.n ℚ)ˣ} {F N₁ : ℕ} (hx : D.Hom D x.1) (sp : (minpoly ℚ x.1).Separable) (aux_sym_849 : 0 < F) (n0 : 0 < N₁)
    {𝒪 : Submonoid (aux_sym_5046 D.n ℚ)} (b : ∀ o ∈ 𝒪, ∃ A, aux_sym_3395 A = (N₁ : ℚ) • o) (o : (F : ℚ) • x.1 ∈ 𝒪 ∧ (F : ℚ) • x⁻¹.1 ∈ 𝒪) :
    ∃ t : U D.n p, t.1 ∈ aux_sym_2902 D p ∧ (∀ q : auxDef_9580 p, ¬ q.1.1 ∣ F → ev q t = ev q (aux_sym_7971 p (x ^ aux_decl_370 D.n))) ∧
      (∀ η, Commute η (aux_sym_7971 p x) → Commute η t) ∧ ∃ M, ∀ k : ℕ, aux_sym_574 M (t ^ k) := by
  classical
  choose τ t1 t2 j aux_sym_9222 using fun q : auxDef_9580 p => aux_sym_4729.AuxNs6639.aux_lem_8800 _ D.L q.1.1 (ev q (aux_sym_7971 p x)) (L.det_ne_zero_lem_7 D.mem) (aux_lem_29620 _ (aux_lem_29620 _ hx.1))
    ⟨_, sp.map (f := algebraMap ℚ _), by
      rw [Polynomial.aeval_map_algebraMap]
      exact (Polynomial.aeval_algHom_apply (Algebra.ofId ℚ ℚ_[q.1.1]).mapMatrix x.1 _).trans (by rw [minpoly.aeval, map_zero])⟩
  have ind : ∀ S : Finset (auxDef_9580 p), ∃ σ : U D.n p, σ.1 ∈ aux_sym_2902 D p ∧ ∀ q, ev q σ = if q ∈ S then τ q else 1 := fun S => by
    induction S using Finset.cons_induction with
    | empty => exact ⟨1, K.aux_mem_lem_1902 K.aux_lem_10156, by simp⟩
    | cons q S m ih =>
      obtain ⟨σ, a, c⟩ := ih
      obtain ⟨ρ, r1, r2⟩ := B.aux_mem_lem_954 h3 aux_sym_1539 aux_sym_6833 (t1 q)
      obtain ⟨ρ, rfl⟩ := (B.aux_lem_20668 h3 r1).1
      refine ⟨σ * ρ, K.aux_mem_lem_2510 a r1, fun q' => ?_⟩
      rw [map_mul, c]
      obtain rfl | ne := eq_or_ne q' q
      · rw [if_neg m, if_pos (Finset.mem_cons_self _ _), one_mul]; exact Units.ext r2.1
      · rw [show ev q' ρ = 1 from Units.ext (r2.2 q' ne), mul_one]; simp [ne]
  obtain ⟨S, hS⟩ : ∃ S : Finset (auxDef_9580 p), ∀ q, q ∈ S ↔ q.1.1 ∣ F := ⟨F.divisors.preimage (·.1.1) fun _ _ _ _ e => Subtype.ext (Subtype.ext e),
    fun q => Finset.mem_preimage.trans (Nat.mem_divisors.trans (and_iff_left aux_sym_849.ne'))⟩
  obtain ⟨σ, a, c⟩ := ind S
  have e1 : ∀ q : auxDef_9580 p, ¬ q.1.1 ∣ F → ev q (aux_sym_7971 p x ^ aux_decl_370 D.n * σ) = ev q (aux_sym_7971 p (x ^ aux_decl_370 D.n)) := fun q m => by
    rw [map_mul, c, if_neg (mt (hS q).1 m), mul_one, map_pow (aux_sym_7971 p)]
  refine ⟨aux_sym_7971 p x ^ aux_decl_370 D.n * σ, K.aux_mem_lem_2510 (B.aux_mem_lem_2534 (K.aux_mem_lem_2260 (aux_lem_12350 hx (mul_pos n0 aux_sym_849) (by rw [Nat.cast_mul, mul_smul]; exact b _ o.1)
    (by rw [Nat.cast_mul, mul_smul]; exact b _ o.2))) _) a, e1, fun η k => (k.pow_right _).mul_right (Units.ext (aux_eq_lem_4159 fun q =>
      congrArg Units.val (show ev q _ = ev q _ from ?_))), N₁ * ∏ q ∈ S, q.1.1 ^ j q, fun k => aux_decl_359.2 ⟨mul_pos n0 (Finset.prod_pos fun q _ =>
        pow_pos q.1.2.pos _), fun q => ?_⟩⟩
  · rw [map_mul, map_mul, c]
    split_ifs
    exacts [t2 q _ (k.map (ev q)), Commute.one_right _]
  by_cases m : q.1.1 ∣ F
  · have e2 : ev q ((aux_sym_7971 p x ^ aux_decl_370 D.n * σ) ^ k) = (ev q (aux_sym_7971 p x) ^ aux_decl_370 D.n * τ q) ^ k := by
      rw [map_pow, map_mul, c, if_pos ((hS q).2 m), map_pow]
    have : ∀ y : U D.n p, (∀ u v, ‖(ev q y).1 u v‖ ≤ q.1.1 ^ j q) → aux_sym_2031 q 1 (((N₁ * ∏ q ∈ S, q.1.1 ^ j q : ℕ) : aux_sym_1633 p) • y.1) := fun y r =>
      aux_lem_9693 ((Finset.dvd_prod_of_mem (fun q : auxDef_9580 p => q.1.1 ^ j q) ((hS q).2 m)).mul_left _) fun u v =>
        ((norm_mul ((q.1.1 ^ j q : ℕ) : ℚ_[q.1.1]) _).trans_le (mul_le_mul_of_nonneg_left (r u v) (norm_nonneg _))).trans_eq (by
          rw [Nat.cast_pow, norm_pow, Padic.norm_p, ← mul_pow, inv_mul_cancel₀ (Nat.cast_ne_zero.2 q.1.2.ne_zero), one_pow])
    exact ⟨this _ fun u v => e2 ▸ (aux_sym_9222 q k u v).1, this _ fun u v => by rw [map_inv, e2]; exact (aux_sym_9222 q k u v).2⟩
  have : ∀ (y : (aux_sym_5046 D.n ℚ)ˣ) t, (F : ℚ) • y.1 ∈ 𝒪 → ev q (aux_sym_7971 p (y ^ (aux_decl_370 D.n * k))) = ev q t →
      aux_sym_2031 q 1 (((N₁ * ∏ q ∈ S, q.1.1 ^ j q : ℕ) : aux_sym_1633 p) • t.1) := fun y t r e => aux_lem_9693 (dvd_mul_right _ _) (aux_lem_33449 e
    (aux_lem_16006 (F := F ^ (aux_decl_370 D.n * k)) (fun d => m (q.1.2.dvd_of_dvd_pow d)) (b _ (by
      rw [Nat.cast_pow, Units.val_pow_eq_pow_val, ← smul_pow]; exact pow_mem r _))))
  have e2 : ev q (aux_sym_7971 p (x ^ (aux_decl_370 D.n * k))) = ev q ((aux_sym_7971 p x ^ aux_decl_370 D.n * σ) ^ k) := by rw [map_pow _ _ k, e1 q m, pow_mul, map_pow _ _ k, map_pow _ _ k]
  exact ⟨this x _ o.1 e2, this x⁻¹ _ o.2 (by rw [inv_pow, map_inv, map_inv, map_inv, e2])⟩

variable {e : aux_sym_6649 D C p} {P : aux_sym_3628 e} {γ θ g w : U D.n p} {c N N₁ : ℕ} (h : aux_sym_4729.AuxNs6639.aux_sym_10149 e c) (hw : w.1 ∈ aux_sym_2902 D p) (aux_sym_1254 : aux_sym_574 1 w)
include h hw aux_sym_1254
theorem ne_of_submonoid_finset_lem (d : AuxStruct249 e P γ θ g N N₁) (aux_sym_1876 : g.1 ∈ aux_sym_2902 D p) (𝒪 : Submonoid (aux_sym_5046 D.n ℚ)) (b : ∀ o ∈ 𝒪, ∃ A, aux_sym_3395 A = (N₁ : ℚ) • o) {ι : Type}
    (s : Finset ι) (x : ι → (aux_sym_5046 D.n ℚ)ˣ) (F : ι → ℕ) (hx : ∀ i ∈ s, (D.Hom D (x i).1 ∧ (minpoly ℚ (x i).1).Separable ∧ 0 < F i ∧
      ∀ j ∈ s, Commute (aux_sym_7971 p (x j)) (aux_sym_7971 p (x i))) ∧ (∀ η, η = θ ∨ aux_sym_4529 e γ θ η → Commute (w⁻¹ * η * w) (aux_sym_7971 p (x i))) ∧
      (F i : ℚ) • (x i).1 ∈ 𝒪 ∧ (F i : ℚ) • (x i)⁻¹.1 ∈ 𝒪) (l : (N * p) ^ c < s.card) : ∃ i ∈ s, ∃ j ∈ s, i ≠ j ∧
      ∀ q : auxDef_9580 p, ¬ q.1.1 ∣ F i * F j → aux_sym_2031 q 1 (g⁻¹ * (w * aux_sym_7971 p ((x i ^ aux_decl_370 D.n)⁻¹ * x j ^ aux_decl_370 D.n) * w⁻¹) * g).1 ∧
        aux_sym_2031 q 1 (g⁻¹ * (w * aux_sym_7971 p ((x j ^ aux_decl_370 D.n)⁻¹ * x i ^ aux_decl_370 D.n) * w⁻¹) * g).1 := by
  choose! t t1 t2 aux_sym_9222 M aux_sym_8421 using fun i m => aux_sym_7063 aux_sym_1539 aux_sym_6833 h3 (hx i m).1.1 (hx i m).1.2.1 (hx i m).1.2.2.1 d.hg.2.1.1 b (hx i m).2.2
  obtain ⟨T, N₂, T1, aux_sym_1183⟩ := subgroup_mem_of_finset_lem (fun i => w * t i * w⁻¹) (fun η => (η = θ ∨ aux_sym_4529 e γ θ η) ∨ ∃ j ∈ s, η = w * t j * w⁻¹) s fun i m =>
    ⟨⟨M i, fun k => ((aux_sym_1254.mul (aux_sym_8421 i m k)).mul aux_sym_1254.aux_decl_130).aux_decl_157 conj_pow.symm⟩, .inr ⟨i, m, rfl⟩, fun η a => aux_sym_868 (aux_sym_9222 i m _ (a.elim
      ((hx i m).2.1 η) fun ⟨j, m', a⟩ => by
        rw [a, show w⁻¹ * (w * t j * w⁻¹) * w = t j by group]
        exact (aux_sym_9222 j m' _ ((hx j m').1.2.2.2 i m)).symm))⟩
  obtain ⟨i, aux_sym_3, j, aux_sym_4182, ne, r⟩ := h P γ θ g N N₁ N₂ T d aux_sym_1876 (fun t m => ⟨(aux_sym_1183 t m).1, fun η a => (aux_sym_1183 t m).2 η (.inl a)⟩) ι s _
    (fun i m => ⟨T1 i m, K.aux_mem_lem_2510 (K.aux_mem_lem_2510 hw (t1 i m)) (coe_units_inv w ▸ (K.aux_eq_lem_11680 h3 hw).2)⟩) l
  refine ⟨i, aux_sym_3, j, aux_sym_4182, ne, fun q a => ?_⟩
  have a1 := t2 i aux_sym_3 q fun b => a (b.mul_right _)
  have a2 := t2 j aux_sym_4182 q fun b => a (b.mul_left _)
  have : ∀ i j, ev q (t i) = ev q (aux_sym_7971 p (x i ^ aux_decl_370 D.n)) → ev q (t j) = ev q (aux_sym_7971 p (x j ^ aux_decl_370 D.n)) →
      aux_sym_574 1 (g⁻¹ * (w * ((t i)⁻¹ * t j) * w⁻¹) * g) → aux_sym_2031 q 1 (g⁻¹ * (w * aux_sym_7971 p ((x i ^ aux_decl_370 D.n)⁻¹ * x j ^ aux_decl_370 D.n) * w⁻¹) * g).1 :=
    fun i j a b r u v => aux_eq_lem_16118 (show ev q (g⁻¹ * (w * ((t i)⁻¹ * t j) * w⁻¹) * g) =
      ev q (g⁻¹ * (w * aux_sym_7971 p ((x i ^ aux_decl_370 D.n)⁻¹ * x j ^ aux_decl_370 D.n) * w⁻¹) * g) by simp only [map_mul, map_inv, a, b]) u v ▸ (aux_sym_5111.1 r q).1 u v
  exact ⟨this i j a1 a2 (r.aux_decl_157 (by group)), this j i a2 a1 (r.aux_decl_130.aux_decl_157 (by group))⟩
theorem coprime_le_lem {b u} {W : ℕ → aux_sym_5527 D.n} (bs : AuxStruct50 P b γ.1) (aux_sym_5344 : θ.1 ∈ aux_sym_2902 D p ∧ aux_sym_22 P (P.aux_decl_212 θ.1) ∧ Commute γ θ) (h_step_53478 : aux_sym_574 N θ) (aux_sym_6587 : AuxNs6770 u γ.1)
    (lw : ∀ M, AuxNs34 p M → normDef_41 M (aux_sym_4055 p (aux_sym_3395 (W M).1)) w.1) (Q : aux_sym_5046 D.n ℚ → Prop) (hQ : ∀ s : (aux_sym_5046 D.n ℚ)ˣ, D.Hom D s.1 → Q s.1 →
      ((minpoly ℚ s.1).Separable ∧ ∀ s' : (aux_sym_5046 D.n ℚ)ˣ, D.Hom D s'.1 → Q s'.1 → Commute (aux_sym_7971 p s') (aux_sym_7971 p s)) ∧ ∀ η, η = θ ∨ aux_sym_4529 e γ θ η → Commute (w⁻¹ * η * w) (aux_sym_7971 p s)) {g : aux_sym_5046 D.n ℚ} (lv : AuxNs34 p N₁) (hg : D.Hom D g)
    (cg : aux_sym_4055 p g * θ.1 = θ.1 * aux_sym_4055 p g) (dg : aux_sym_10647 N₁ g) (aux_sym_10248 : ∃ A, aux_sym_3395 (u (N₁ ^ 2)) * g = g * aux_sym_3395 A) :
    Set.encard {Λ : Set (aux_sym_5046 D.n ℚ) | ∃ (s : aux_sym_5046 D.n ℚ) (d : ℕ), D.Hom D s ∧ Q s ∧ d.Coprime N₁ ∧ aux_sym_10647 d s ∧
      Λ = {B | ∃ (d' : ℕ) (A : aux_sym_5046 D.n ℤ), d'.Coprime N₁ ∧ (d' : ℚ) • B = s ^ aux_decl_370 D.n * aux_sym_3395 (W (N₁ ^ 2))⁻¹.1 * g * aux_sym_3395 A}} ≤ ((N * p) ^ c : ℕ) := by
  obtain ⟨g, rfl⟩ := aux_sym_10647.aux_sym_303 dg
  obtain ⟨A, aux_sym_10248⟩ := aux_sym_10248
  have aux_sym_1247 : AuxNs34 p (N₁ ^ 2) := ⟨pow_pos lv.1 2, dvd_pow lv.2.1 two_ne_zero, lv.2.2.pow_left 2⟩
  have aux_sym_3888 := aux_lem_11155 (p := p) dg
  replace lw := aux_sym_2605.1 (lw _ aux_sym_1247)
  generalize W (N₁ ^ 2) = W at lw
  let V := aux_sym_255 (Int.castRingHom ℚ) W
  have sub : ∀ x y : (aux_sym_5046 D.n ℚ)ˣ, (∀ q : auxDef_9580 p, q.1.1 ∣ N₁ → aux_sym_2031 q 1 ((aux_sym_7971 p g)⁻¹ * (w * aux_sym_7971 p (x⁻¹ * y) * w⁻¹) * aux_sym_7971 p g).1) → ∀ B,
      (∃ (d' : ℕ) (A : aux_sym_5046 D.n ℤ), d'.Coprime N₁ ∧ (d' : ℚ) • B = y.1 * V⁻¹.1 * g * aux_sym_3395 A) →
      ∃ (d' : ℕ) (A : aux_sym_5046 D.n ℤ), d'.Coprime N₁ ∧ (d' : ℚ) • B = x.1 * V⁻¹.1 * g * aux_sym_3395 A := fun x y k B ⟨d, A, a, b⟩ => by
    obtain ⟨d', A', -, a', b'⟩ := aux_lem_29426 {q : auxDef_9580 p | q.1.1 ∣ N₁} one_pos (α := (g⁻¹ * V * x⁻¹ * (y * V⁻¹ * g)).1) fun q m => by
      have := ((aux_lem_1182 (x := aux_sym_7971 p V * w⁻¹) aux_sym_3888 (aux_sym_2605.2 fun q => ?_) q).aux_lem_3202 (k q m)).aux_lem_3202 (aux_lem_1182 (x := w * aux_sym_7971 p V⁻¹) aux_sym_3888 (aux_sym_2605.2 fun q => ?_) q)
      · rw [← Units.val_mul, ← Units.val_mul, show _ * _ = aux_sym_7971 p (g⁻¹ * V * x⁻¹ * (y * V⁻¹ * g)) by simp only [map_mul, map_inv]; group] at this
        rwa [Nat.cast_one, norm_one]
      · have := (lw q).mul (aux_sym_5111.1 aux_sym_1254 q).2 (norm_nonneg _) one_pos.le
        rwa [mul_one, sub_mul, w.mul_inv] at this
      · have := (lw q).symm.mul (aux_lem_23385 W⁻¹.1) (norm_nonneg _) one_pos.le
        rwa [mul_one, sub_mul, ← aux_eq_lem_7517, ← aux_eq_lem_7136, W.mul_inv, K.aux_sym_1308, aux_eq_lem_7028] at this
    refine ⟨d' * d, A' * A, (Nat.coprime_of_dvd fun l hl c c' => a' ⟨⟨l, hl⟩, fun e => ?_⟩ c' c).mul_left a, ?_⟩
    · exact hp.out.coprime_iff_not_dvd.1 lv.2.2.symm (e ▸ c')
    rw [Nat.cast_one, one_smul] at b'
    rw [Nat.cast_mul, mul_smul, b, aux_eq_lem_7136, ← b', smul_mul_assoc, mul_smul_comm, ← mul_assoc]
    simp only [← Units.val_mul]
    congr 3
    group
  refine aux_sym_6671.aux_sym_8015.aux_decl_160 fun s hs => not_lt.1 fun l => ?_
  have : ∀ Λ ∈ s, ∃ (x : (aux_sym_5046 D.n ℚ)ˣ) (d : ℕ), D.Hom D x.1 ∧ Q x.1 ∧ d.Coprime N₁ ∧ aux_sym_10647 d x.1 ∧
      Λ = {B | ∃ (d' : ℕ) (A : aux_sym_5046 D.n ℤ), d'.Coprime N₁ ∧ (d' : ℚ) • B = (x ^ aux_decl_370 D.n).1 * V⁻¹.1 * g * aux_sym_3395 A} := fun Λ m => by
    obtain ⟨x, d, k⟩ := hs m
    obtain ⟨x, rfl⟩ := aux_sym_10647.aux_sym_303 k.2.2.2.1
    exact ⟨x, d, k⟩
  choose! x F x1 aux_sym_9368 aux_sym_9616 aux_sym_647 aux_sym_3929 using this
  obtain ⟨i, aux_sym_3, j, aux_sym_4182, ne, r⟩ := ne_of_submonoid_finset_lem aux_sym_1539 aux_sym_6833 h3 h hw aux_sym_1254 (g := aux_sym_7971 p g) ⟨⟨b, bs⟩, aux_sym_5344, aux_lem_29620 _ hg.1, aux_sym_3888, fun q => of_norm_lem_36 aux_sym_3888
    (aux_sym_2605.1 (aux_sym_6587 _ aux_sym_1247.1 aux_sym_1247.2.2) q).symm (aux_lem_16691 ((mul_assoc _ _ _).trans ((congrArg (_ * ·) ((aux_eq_lem_7517 _ _).symm.trans
      ((congrArg _ aux_sym_10248).trans (aux_eq_lem_7517 _ _)))).trans ((aux_sym_7971 p g).inv_mul_cancel_left _))) (aux_lem_23385 A)), h_step_53478.aux_decl_157 (by rw [mul_assoc, ← show aux_sym_7971 p g * θ = θ * aux_sym_7971 p g from Units.ext cg, inv_mul_cancel_left])⟩
    (K.aux_mem_lem_2260 (aux_lem_12350 hg dg.1 (dg.2.2.imp fun _ a => a.elim fun _ => And.left) (coe_units_inv g ▸ dg.2.2.elim fun _ a => a.imp fun _ => And.right))) (MonoidHom.mrange (Int.castRingHom ℚ).mapMatrix) (by rintro _ ⟨A, rfl⟩; exact ⟨_, aux_sym_7850 N₁ A⟩) s x F (fun i m =>
      let ⟨aux_sym_1305, _, A, B, a, b⟩ := aux_sym_647 i m; let k := hQ _ (x1 i m) (aux_sym_9368 i m)
      ⟨⟨x1 i m, k.1.1, aux_sym_1305, fun j m' => k.1.2 _ (x1 j m') (aux_sym_9368 j m')⟩, k.2, ⟨A, a⟩, B, coe_units_inv (x i) ▸ b⟩) l
  replace r := fun (q : auxDef_9580 p) (m : q.1.1 ∣ N₁) => r q fun k => q.1.2.not_dvd_one (((aux_sym_9616 i aux_sym_3).mul_left (aux_sym_9616 j aux_sym_4182)).gcd_eq_one ▸ Nat.dvd_gcd k m)
  exact ne ((aux_sym_3929 i aux_sym_3).trans ((Set.ext fun B => ⟨sub _ _ (fun q m => (r q m).2) B, sub _ _ (fun q m => (r q m).1) B⟩).trans (aux_sym_3929 j aux_sym_4182).symm))

end
theorem aux_lem_4535 (aux_sym_1539 : E.auxDef_6171) (aut : AuxNs5964.detNormAevalDef) (aux_sym_4751 : auxDef_10135) (aux_sym_5612 : AuxNs1939) : aux_sym_4729.AuxNs6639.auxDef_4563 := fun D C p hp e h3 aux_sym_10046 c1 c2 aux_sym_10146 aux_sym_6833 aux_sym_4293 grp red aux_sym_2337 aux_sym_9570
    P b γ u t θ N W w 𝔱 V x bs mk aux_sym_6587 cN aux_sym_5344 aux_sym_6810 lw ⟨wK, ⟨x₀, aux_sym_4537⟩, tg⟩ hx tV hw c' hc => by
  have ga := grp.2.1
  obtain ⟨r1, r2, -⟩ := red
  replace aux_sym_9570 := aux_sym_9570.2
  obtain ⟨w, rfl⟩ := isUnit_nonsing_inv_iff.1 (aux_sym_9570 _ wK.1).1.1
  have h_step_35934 := (aux_sym_9570 _ bs.2.2.2.1.1).1
  obtain ⟨γ, rfl⟩ := h_step_35934.1
  obtain ⟨θ, rfl⟩ := aux_sym_10647.aux_sym_303 (aux_lem_25016 aux_sym_5344.1)
  simp only [aux_sym_9778, ← coe_units_inv, inv_inv] at wK tg
  have aux_sym_1254 : aux_sym_574 1 w := (aux_lem_16321 wK).aux_decl_130
  have aux_sym_7481 : aux_sym_10576 D.L w.1 := aux_sym_10576.aux_decl_130 (aux_sym_9570 _ wK.1).1.2 w.inv_mul
  have h_step_16219 : Commute γ (aux_sym_7971 p θ) := Units.ext (aux_eq_lem_14660 aux_sym_5344.2.1 h_step_35934 (eq_of_prime_lem_4 hp.out h3 aux_sym_6587 (aux_sym_4751 D C _ _ _ mk t aux_sym_6810)))
  have aux_sym_4323 : Commute w (aux_sym_7971 p θ) := Units.ext (aux_eq_lem_14660 aux_sym_5344.2.1 ⟨w.isUnit, aux_sym_7481⟩ (by
    have := eq_zero_of_prime_lem_19 hp.out h3 (Φ := 1) (z := aux_sym_7755 t) (a := w.1 - 1) fun M l => ⟨aux_sym_3395 (W M).1 - 1, aux_sym_2605.2 fun q => by
      rw [aux_eq_lem_6723, aux_eq_lem_7028, sub_sub_sub_cancel_right]; exact aux_sym_2605.1 (lw M l.1 l.2.2) q, by
      rw [one_mul, sub_mulVec, one_mulVec, sub_eq_zero]; exact (aux_sym_122.aux_eq_lem_11509 _ _).symm.trans (congrArg aux_sym_7755 (hw M l).1)⟩
    rwa [aux_eq_lem_7028, one_mul, sub_mulVec, one_mulVec, sub_eq_zero] at this))
  have h_step_33603 := K.aux_mem_lem_2260 (p := p) aux_sym_5344.1
  have fx : ∀ η, aux_sym_4529 e γ (aux_sym_7971 p θ) η → ∀ z ∈ 𝔱, (w⁻¹ * η * w).1 *ᵥ aux_sym_10311 p z = aux_sym_10311 p z := fun η a z m =>
    (mulVec_mulVec _ _ _).symm.trans ((tg _ a.1).1.1 ⟨congrArg Units.val a.2.1, congrArg Units.val a.2.2⟩ z m)
  have aux_sym_3521 : w.1 ∈ aux_sym_2902 D p := by simpa only [← coe_units_inv, inv_inv] using (K.aux_eq_lem_11680 h3 wK.1).2
  have dt := fun s : (aux_sym_5046 D.n ℚ)ˣ => ((isUnit_iff_isUnit_det _).1 s.isUnit).ne_zero
  refine And.symm ⟨⟨hx, fun z m => by_contra fun k => ?_, hw, trivial⟩, mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _),
    fun N₁ g lv hg gt dg aux_sym_10248 => (coprime_le_lem aux_sym_1539 aux_sym_6833 h3 (θ := aux_sym_7971 p θ) aux_sym_4293 aux_sym_3521 aux_sym_1254 bs ⟨h_step_33603, ?_, h_step_16219⟩
    (aux_lem_11155 (aux_lem_25016 aux_sym_5344.1)) aux_sym_6587 (fun M l => lw M l.1 l.2.2) _ (fun s a b => ⟨⟨(aut D x₀ aux_sym_4537.1.1 _ a.1 (dt s) (aux_lem_19745 aux_sym_4537.1.2.2 b)).2.1,
      fun s' a' b' => let ⟨_, m, k⟩ := aux_sym_5612 D 𝔱 x₀ s aux_sym_4537 ⟨a, dt s, b⟩
        Units.ext (aux_eq_lem_14660 k ⟨(aux_sym_7971 p s').isUnit, aux_lem_29620 (aux_sym_7115 p) a'.1⟩ ((aux_eq_lem_14197 _ _).trans (congrArg _ (b' _ m))))⟩, fun η c => ?_⟩) lv hg (aux_eq_lem_14660 aux_sym_5344.2.1
      ⟨(aux_sym_10647.aux_sym_303 dg).map (aux_sym_7115 p).mapMatrix, aux_lem_29620 (aux_sym_7115 p) hg.1⟩ (by rw [aux_eq_lem_14197, gt])) dg aux_sym_10248).trans
    (Nat.cast_le.2 (Nat.pow_le_pow_right (mul_pos aux_sym_5344.1.1 hp.out.pos) hc))⟩
  · obtain ⟨φ, a, b⟩ := V.exists_dual_map_eq_bot_of_notMem k inferInstance
    have := (Submodule.span_le (p := LinearMap.ker (aux_sym_4055 p (LinearMap.toMatrix' (φ.smulRight z)) * w⁻¹.1).mulVecLin)).2 (by
      rintro _ ⟨v, mv, rfl⟩
      refine eq_zero_of_prime_lem_19 hp.out h3 fun M l => ⟨aux_sym_3395 (W M)⁻¹.1, aux_sym_2605.2 fun q => K.aux_lem_10189 (aux_sym_2605.1 (lw M l.1 l.2.2) q) (norm_nonneg _)
        (aux_sym_7971 p (aux_sym_255 (Int.castRingHom ℚ) (W M))).inv_mul w.mul_inv (aux_lem_23385 _) (aux_sym_5111.1 aux_sym_1254 q).2, ?_⟩
      have i : ∀ v, aux_sym_3395 (W M)⁻¹.1 *ᵥ aux_sym_3395 (W M).1 *ᵥ v = v := fun v => by
        rw [mulVec_mulVec, ← aux_eq_lem_7136, Units.inv_mul, K.aux_sym_1308, one_mulVec]
      obtain ⟨v', e⟩ := LinearMap.injective_iff_surjective.1 (show Function.Injective ((aux_sym_3395 (W M).1).mulVecLin.restrict (hw M l).2) from
        fun _ _ e => Subtype.ext ((i _).symm.trans ((congrArg (_ *ᵥ ·.1) e).trans (i _)))) ⟨v, mv⟩
      rw [← mulVec_mulVec, ← show aux_sym_3395 (W M).1 *ᵥ v'.1 = v from congrArg Subtype.val e, i, LinearMap.toMatrix'_mulVec,
        LinearMap.smulRight_apply, show φ v' = 0 from b.le ⟨_, v'.2, rfl⟩, zero_smul]) (tV z m)
    rw [LinearMap.mem_ker, mulVecLin_apply, mulVec_mulVec, Units.inv_mul_cancel_right, aux_eq_lem_14197, LinearMap.toMatrix'_mulVec] at this
    exact smul_ne_zero a (fun e : z = 0 => k (e ▸ V.zero_mem)) (aux_injective_lem_263 (this.trans (funext fun _ => funext fun _ => Rat.cast_zero.symm)))
  · obtain ⟨a1, ⟨_, -, -, -, -, _, _, ⟨-, ok, -⟩, -⟩, -⟩ := bs
    exact (((r2 _ _).2 (r1 P ok).1).2.1 ⟨P.y, P.a * aux_sym_4055 p θ, P.E * AuxNs6498.aux_decl_38 θ⁻¹.1⟩ (.inr ⟨N, cN, θ, aux_sym_5344.1, (aux_eq_lem_3507 aux_sym_5344 aux_sym_6810).symm,
      by rw [a1, one_mul, mul_one], by rw [Matrix.mul_assoc, ← aux_eq_lem_12289, θ.inv_mul, aux_eq_lem_8533, Matrix.mul_one]⟩)).aux_sym_288 _
  obtain ⟨t₀, m, k⟩ := aux_sym_5612 D 𝔱 x₀ s aux_sym_4537 ⟨a, ((isUnit_iff_isUnit_det _).1 s.isUnit).ne_zero, b⟩
  refine Units.ext (aux_eq_lem_14660 k ⟨Units.isUnit _, ((aux_sym_7481.aux_decl_130 w.mul_inv).mul (aux_sym_9570 _ (c.elim (· ▸ h_step_33603) (ga ·.1))).1.2).mul aux_sym_7481⟩
    (c.elim (fun c => ?_) (fx _ · _ m)))
  have := fx (aux_sym_7971 p θ ^ aux_sym_10146) ⟨(aux_sym_9570 _ h_step_33603).2, h_step_16219.symm.pow_left _, .pow_self _ _⟩ _ m
  rw [(aux_sym_4323.pow_right _).inv_mul_cancel, ← map_pow] at this
  rw [c, aux_sym_4323.inv_mul_cancel]
  exact (aux_eq_lem_14197 _ _).trans (congrArg _ ((pow_one θ.1 ▸ (aux_sym_5344.2.2 1 one_pos).2 _).2 (((aux_sym_5344.2.2 _ aux_sym_2337).2 _).1 (aux_injective_lem_263 ((aux_eq_lem_14197 _ _).symm.trans this)))))

end aux_sym_6671.aux_sym_4504.aux_sym_8015
