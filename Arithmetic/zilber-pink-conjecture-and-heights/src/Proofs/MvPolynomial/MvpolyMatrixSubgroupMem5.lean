import Proofs.Finset.SubgroupFinsetCard2
import Proofs.IntermediateField.IntermediateFieldMvpolyMatrixLe9
import Proofs.IntermediateField.IntermediateFieldMvpolyMatrix66
import Proofs.Matrix.MatrixDetSubgroupNeZero3
import Proofs.IntermediateField.IntermediateFieldMvpolyMatrix58

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.B.aux_sym_6119.aux_sym_3604
open Set Pointwise
theorem aux_sym_283 {G A : Type} [Group G] [MulAction G A] {Λ : Subgroup G} {T B : Finset G} {j δ : ℕ} {C C' S S' : Set A → Prop}
    {K K' : ℕ → Set A → Prop} {V Z : Set A} (q : aux_sym_3604 Λ T j C C' S S' K K') (k : K δ V) {p : A} (l : p ∈ V)
    (h : ∀ t, t ∈ B ↔ t ∈ T ∧ p ∈ t • V) (z : Z = aux_sym_6407 Λ (⋂₀ ((· • V) '' (B : Set G)))) :
    K' (j * δ) Z ∧ p ∈ Z ∧ ∀ Y, aux_sym_5898 C Y → p ∈ Y → Y ⊆ Z → Y ⊆ V := by
  subst z
  have a : ∀ γ ∈ Λ, p ∈ γ • V → γ • V ∈ (· • V) '' (B : Set G) := fun γ g l => (q.fin γ g).elim fun t m =>
    ⟨t, (h t).2 ⟨m.1, m.2 V (q.c.aux_sym_5653 k) ▸ l⟩, (m.2 V (q.c.aux_sym_5653 k)).symm⟩
  have o := a 1 (one_mem _) (by rwa [one_smul])
  have c := q.aux_sym_1352 (B := B) k (fun t u => ((h t).1 u).1) (o.imp fun _ => And.left)
  refine ⟨(q.aux_sym_5702 c).2, aux_subset_lem_210 (by rintro _ ⟨t, m, rfl⟩; exact ((h t).1 m).2), fun Y s b d => ?_⟩
  obtain ⟨μ, m', e'⟩ := q.aux_sym_10991 s (q.c.aux_sym_5653 c) d
  refine e'.trans ((q.aux_sym_6944 (q.t μ m') (q.c.aux_sym_5653 c) (subset_smul_set_iff.2 (subset_sInter ?_))).trans
    ((sInter_subset_of_mem o).trans_eq (one_smul _ _)))
  rintro _ ⟨u, z, rfl⟩
  rw [← subset_smul_set_iff, ← mul_smul]
  exact sInter_subset_of_mem (a _ (mul_mem (q.t μ m') (q.t u ((h u).1 z).1))
    (((e'.trans (smul_set_mono (sInter_subset_of_mem ⟨u, z, rfl⟩))).trans_eq (mul_smul _ _ _).symm) b))
end aux_sym_4729.B.aux_sym_6119.aux_sym_3604

namespace aux_sym_4729.F
open aux_sym_6671 aux_sym_6671.AuxStruct23 Matrix MvPolynomial aux_sym_4729.B.aux_sym_6119 Pointwise
open aux_sym_3620 (AuxNs6792 AuxNs781)
def complexDef_158 : Prop := auxDef_13075 fun D M κ' _ θ' => ∀ (κ : Type) [Fintype κ] (θ : _ → κ → ℂ) 𝒯 k 𝔉 c, D.Base 3 θ 𝒯 → (∀ i, D.AuxStruct153 M k (θ' · i)) →
  complexDistFinsetDef_2 D θ 𝔉 c → complexDistFinsetDef_2 D θ' 𝔉 fun δ e => 2 ^ M ^ D.n ^ 2 * c ((M ^ D.n ^ 2) ^ 2 * (k * (δ + Fintype.card κ'))) e
variable (lv : aux_sym_6671.F.aux_sym_3085) {D : AuxStruct54} {M δ : ℕ} {κ : Type} [Fintype κ] {θ : aux_sym_3583 D.n ℝ → κ → ℂ} {𝒯 : Finset (Finset κ)} {V : Set (aux_sym_3583 D.n ℝ)}
include lv
theorem index (M0 : 0 < M) : AuxNs73 D.L D.y₀ (D.aux_sym_5807 M) (M ^ D.n ^ 2) := by
  classical
  have : NeZero M := ⟨M0.ne'⟩
  choose! t t1 t2 using fun (a : Fin D.n → Fin D.n → ZMod M) (h : ∃ γ, γ ∈ D.aux_sym_5807 1 ∧ ∀ i j, (γ.1 i j : ZMod M) = a i j) => h
  refine ⟨fun _ u => aux_decl_416 lv u, Finset.univ.image t, Finset.card_image_le.trans (by simp [sq, pow_mul]), fun γ u => ?_⟩
  obtain ⟨a, e⟩ : ∃ a : Fin D.n → Fin D.n → ZMod M, ∀ i j, (γ.1 i j : ZMod M) = a i j := ⟨_, fun _ _ => rfl⟩
  refine ⟨t a, Finset.mem_image_of_mem t (Finset.mem_univ _), ((lv D M).1 _).2
    ⟨aux_decl_416 lv (mul_mem (inv_mem (t1 a ⟨γ, aux_mem_lem_1826 lv u, e⟩)) (aux_mem_lem_1826 lv u)), fun i j => ?_⟩⟩
  rw [show ((t a)⁻¹ * γ).1 - 1 = (t a)⁻¹.1 * (γ.1 - (t a).1) by rw [mul_sub, Units.inv_mul]; rfl, mul_apply]
  exact Finset.dvd_sum fun l _ => Dvd.dvd.mul_left ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1
    ((t2 a ⟨γ, aux_mem_lem_1826 lv u, e⟩ l j).trans (e l j).symm)) _
variable (fr : auxDef_9268) (ho : complexContinuousNormDef_2)
include fr ho
theorem aux_sym_10442 (aux_sym_6886 : auxDef_11677) (B : D.Base M θ 𝒯) (h : AuxNs200 D.L D.y₀ (D.aux_sym_5807 M) δ V) : AuxNs6792 D.X θ Set.univ δ V := by
  have le : D.aux_sym_5807 M ≤ D.aux_sym_5807 1 := fun _ u => aux_mem_lem_1826 lv (aux_decl_416 lv u)
  obtain ⟨d, d0, aux_sym_3501, up, -⟩ := aux_sym_6412.aux_sym_7086 lv fr ho le
  obtain ⟨k, aux_sym_5270, aux_sym_4002⟩ := B.full
  obtain ⟨T, t, rfl⟩ := h
  have : ∀ f ∈ T, ∃ P, AuxNs781 Set.univ δ P ∧ ∀ y F, AuxNs564 D.L D.y₀ y F → (f F = 0 ↔ eval (θ y) P = 0) := fun f u => by
    obtain ⟨j, l, a⟩ := t f u
    obtain ⟨φ, b, e⟩ := up f j a
    obtain ⟨P, p, c⟩ := (aux_sym_4002 j (φ ^ k)).1 ⟨(aux_sym_5355 D).pow_mem ((aux_sym_6886 D _ le).1 ⟨j, b⟩) k, aux_lem_18473 b.2.1 k⟩
    refine ⟨P, ⟨⟨j, l, p⟩, fun _ => trivial⟩, fun y F w => ?_⟩
    rw [← c y w.1, Pi.pow_apply, pow_eq_zero_iff aux_sym_5270.ne', ← e y F w, mul_eq_zero, or_iff_left (pow_ne_zero _ (d0 y F w))]
  choose! P p1 p2 using this
  refine ⟨P '' T, Set.forall_mem_image.2 p1, Set.ext fun y => and_congr_right fun u => ?_⟩
  rw [Set.forall_mem_image]
  exact ⟨fun h f v => (aux_sym_3501 y u).elim fun F w => (p2 f v y F w).1 (h f v F w), fun h f v F w => (p2 f v y F w).2 (h v)⟩
theorem aux_decl_16 (ch : auxDef_11976) (nu : AuxNs1720) (M0 : 0 < M) (B : D.Base M θ 𝒯) {k : ℕ} (w : ∀ i, D.AuxStruct153 M k (θ · i))
    (h : AuxNs6792 D.X θ Set.univ δ V) : AuxNs200 D.L D.y₀ (D.aux_sym_5807 M) (k * (δ + Fintype.card κ)) V := by
  obtain ⟨d, d0, aux_sym_3501, -, aux_sym_9054⟩ := aux_sym_6412.aux_sym_7086 lv fr ho (Γ := D.aux_sym_5807 M) fun _ u => aux_mem_lem_1826 lv (aux_decl_416 lv u)
  obtain ⟨𝒢, g, rfl⟩ := h
  have : ∀ p : 𝒢 × 𝒯, ∃ f, (∃ j ≤ k * (δ + Fintype.card κ), AuxNs2025 D.L D.y₀ (D.aux_sym_5807 M) j f) ∧ ∀ y F, AuxNs564 D.L D.y₀ y F →
      (f F = 0 ↔ (∏ i ∈ p.2.1, θ y i) * eval (θ y) p.1.1 = 0) := fun ⟨⟨P, u⟩, T, v⟩ => by
    obtain ⟨⟨j, l, p⟩, -⟩ := g P u
    have la : aux_sym_4778 D (D.aux_sym_5807 M) (k * (j + T.card)) fun y => (∏ i ∈ T, θ y i) * eval (θ y) P := fun γ a y b => by
      have : θ (aux_sym_47 γ y) = D.aux_sym_9256 (aux_sym_10665.aux_sym_364 D γ) y ^ k • θ y := funext fun i => (w i).2 γ a y b
      simp only [this, aux_sym_2832.aux_lem_5346 p, Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const]; ring
    obtain ⟨f, a, b⟩ := aux_sym_9054 _ _ ((aux_sym_5355 D).mul_mem (prod_lem_85 fun i _ => B.aux_sym_5811 i) (mvpoly_eval_mem_of_complex_lem_3 B.aux_sym_5811 P)).1 la
      (aux_sym_6412.aux_sym_554 lv ch nu M0 B v (mvpoly_eval_mem_of_complex_lem_3 B.aux_sym_5811 P).2 la fun _ => rfl)
    exact ⟨f, ⟨_, Nat.mul_le_mul_left k (Nat.add_le_add l T.card_le_univ), a⟩, fun y F x => by
      rw [b y F x, div_eq_zero_iff, or_iff_left (pow_ne_zero _ (d0 y F x))]; rfl⟩
  choose f f1 f2 using this
  refine ⟨Set.range f, Set.forall_mem_range.2 f1, Set.ext fun y => and_congr_right fun u => ?_⟩
  rw [Set.forall_mem_range]
  obtain ⟨T, t, n⟩ := B.model.aux_sym_4076 y u
  obtain ⟨F, x⟩ := aux_sym_3501 y u
  exact ⟨fun h p F x => (f2 p y F x).2 (mul_eq_zero_of_right _ (h _ p.1.2)),
    fun h P v => (mul_eq_zero.1 ((f2 (⟨P, v⟩, ⟨T, t⟩) y F x).1 (h _ F x))).resolve_left n⟩
theorem aux_sym_806 (aux_sym_5555 : aux_sym_9078.F.AuxNs452) (aux_sym_10622 : auxDef_4396) (ch : auxDef_11976) (nu : AuxNs1720) (aux_sym_6886 : auxDef_11677) (aux_sym_4243 : auxDef_12162) (aux_sym_1793 : aux_sym_4729.B.aux_sym_7322) (aux_sym_10648 : aux_sym_4729.B.subgroupDef_37) : complexDef_158 := by
  intro D M κ' _ θ' h_step_53088 M0 aux_sym_7414 B' κ _ θ 𝒯 k 𝔉 c B w h δ e V e0 v X S u aux_sym_8729 hS lt
  classical
  have le : D.aux_sym_5807 M ≤ D.aux_sym_5807 1 := fun _ u => aux_mem_lem_1826 lv (aux_decl_416 lv u)
  obtain ⟨T, t, q⟩ := aux_sym_626 lv aux_sym_4243 aux_sym_1793 aux_sym_10648 (index lv M0) (index lv three_pos) (fun γ g => ((lv D 3).1 γ).2 ⟨aux_decl_416 lv g, fun i j =>
    (Int.natCast_dvd_natCast.2 aux_sym_7414).trans ((((lv D M).1 γ).1 g).2 i j)⟩) (aux_sym_2804 lv)
  rw [show aux_sym_223 D.L D.y₀ (D.aux_sym_5807 M) = aux_sym_9078.F.aux_sym_223 D.X (aux_sym_9078.F.aux_sym_4243 θ') from funext fun W => propext
    ((aux_sym_4243 D _ le W).trans (((aux_sym_6886 D _ le).2.1 W).trans (aux_sym_10622 D M _ _ _ M0 aux_sym_7414 B' W).symm))] at q
  let := aux_sym_9440 D.n
  have aux_sym_4640 := aux_decl_16 lv fr ho ch nu M0 B' w v
  obtain ⟨A, -, a⟩ := Finset.exists_lt_card_fiber_of_nsmul_lt_card_of_maps_to (s := S) (t := T.powerset)
    (f := fun p => T.filter (p ∈ · • V)) (b := c ((M ^ D.n ^ 2) ^ 2 * (k * (δ + Fintype.card κ'))) e * X ^ (1 / (e : ℝ)))
    (fun _ _ => Finset.mem_powerset.2 (Finset.filter_subset _ _)) (lt_of_le_of_lt (by
      rw [Finset.card_powerset, nsmul_eq_mul, Nat.cast_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Nat.pow_le_pow_right two_pos t)) (by positivity)) lt)
  have pt := fun p (m : p ∈ S.filter fun p => T.filter (p ∈ · • V) = A) => q.aux_sym_283 (B := A) aux_sym_4640 (hS p (Finset.mem_filter.1 m).1).1
    (fun t => (Finset.mem_filter.1 m).2 ▸ Finset.mem_filter) rfl
  obtain ⟨p₀, m₀⟩ := Finset.card_pos.1 (Nat.cast_pos.1 (lt_of_le_of_lt (by positivity) a))
  obtain ⟨p, m, p', m', y, z, aux_sym_2778, y2, rfl, h_step_28263, aux_sym_9215, h_step_20990⟩ := h _ e _ e0 (aux_sym_10442 lv fr ho aux_sym_6886 B (pt p₀ m₀).1) X _ u aux_sym_8729
    (fun p m => ⟨(pt p m).2.1, (hS p (Finset.mem_filter.1 m).1).2⟩) a
  obtain ⟨W, aux_sym_3055, aux_sym_2416, aux_sym_9490⟩ := aux_sym_6671.aux_sym_8411.M.aux_decl_443 aux_sym_5555 B' aux_sym_2778
  exact ⟨_, (Finset.mem_filter.1 m).1, p', (Finset.mem_filter.1 m').1, y, z, aux_sym_2778, y2, rfl, h_step_28263, aux_sym_9215, fun s o =>
    ⟨(pt _ m).2.2 W aux_sym_3055 (aux_sym_2416 0 (Metric.mem_ball_self one_pos)) (aux_sym_9490 _ (q.aux_sym_135 (q.c'.aux_sym_5653 (pt _ m).1)) fun s o => (h_step_20990 s o).1) (aux_sym_2416 s o), (h_step_20990 s o).2⟩⟩

end aux_sym_4729.F
