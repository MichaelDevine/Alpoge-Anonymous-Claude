import Proofs.NumberField.NumberFieldMatrixSubmoduleEq12
import Proofs.NumberField.NumberFieldPolyMatrix37

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.E7
open Matrix aux_sym_6671.L aux_sym_6671.aux_sym_2639 aux_sym_6671.E aux_sym_6671.E.AuxNs2752 aux_sym_6671.Top.U Module aux_sym_6671.aux_sym_2902 IsUltrametricDist
open aux_sym_6671.E.AuxNs4262 hiding aux_eq_lem_10227 aux_eq_lem_2050
open scoped aux_sym_6671.E.AuxNs4262
open W (aux_sym_8415 aux_sym_816 auxDef_194)
open aux_sym_7836 (aux_sym_10647)
variable {l : ℕ} [Fact l.Prime] {n m : ℕ} {L : MatrixSumStruct n} {𝔥 : aux_sym_6650 n ℚ_[l]} {g g' ε : aux_sym_5046 n ℚ_[l]} {r : ℝ}
abbrev auxDef_144 (n l : ℕ) [Fact l.Prime] := GL (Fin n) ℚ_[l]
theorem aux_sym_8261 (h : ‖g‖ ≤ r) (a : aux_sym_3583 n ℚ_[l]) : ‖g *ᵥ a‖ ≤ r * ‖a‖ :=
  have aux_sym_6612 := (norm_nonneg g).trans h
  (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => show ‖∑ k, g i k * a k‖ ≤ _ from
    norm_sum_le_of_forall_le_of_nonneg (by positivity) fun k _ =>
    (norm_mul _ _).trans_le (mul_le_mul ((aux_sym_10707 aux_sym_6612).1 h i k) (norm_le_pi_norm a k) (norm_nonneg _) aux_sym_6612)
theorem aux_sym_7793 : (l : ℝ) ^ (-m : ℤ) = ‖(l : ℚ_[l])‖ ^ m := by rw [Padic.norm_p, _root_.zpow_neg, zpow_natCast, inv_pow]
theorem norm_le_lem_312 : ‖(l : ℚ_[l])‖ ^ m ≤ 1 := pow_le_one₀ aux_sym_6612.le aux_decl_167.le
theorem aux_sym_9805 {E : Type} [SeminormedAddCommGroup E] [IsUltrametricDist E] {a b c : E} (h : ‖a - b‖ ≤ r) (h' : ‖b - c‖ ≤ r) : ‖a - c‖ ≤ r :=
  sub_add_sub_cancel a b c ▸ (norm_add_le_max _ _).trans (max_le h h')
theorem aux_lem_17999 (h : ∀ a ∈ 𝔥, g *ᵥ a ∈ 𝔥) : AuxNs51 𝔥 m g := fun a u _ => ⟨_, h a u, by rw [sub_self, norm_zero]; positivity⟩
theorem of_norm_lem_24 (h : AuxNs51 𝔥 m g) (d : ‖g' - g‖ ≤ ‖(l : ℚ_[l])‖ ^ m) : AuxNs51 𝔥 m g' := fun a u v => (h a u v).imp fun _ q => ⟨q.1, aux_sym_9805 (by
  rw [← sub_mulVec, aux_sym_7793]; exact (aux_sym_8261 d a).trans (mul_le_of_le_one_right (by positivity) v)) q.2⟩
theorem aux_lem_30822 (b : ‖g‖ ≤ 1) (b' : ‖g'‖ ≤ 1) (h : AuxNs51 𝔥 m g) (h' : AuxNs51 𝔥 m g') : AuxNs51 𝔥 m (g * g') := fun a u v => by
  obtain ⟨c, c1, c2⟩ := h' a u v
  have aux_sym_10146 : ‖c - 0‖ ≤ 1 := aux_sym_9805 (b := g' *ᵥ a) ((norm_sub_rev _ _).trans_le (c2.trans (aux_sym_7793.trans_le norm_le_lem_312)))
    (by rw [sub_zero]; exact (aux_sym_8261 b' a).trans (by rwa [one_mul]))
  obtain ⟨d, d1, d2⟩ := h c c1 (by rwa [sub_zero] at aux_sym_10146)
  refine ⟨d, d1, aux_sym_9805 ?_ d2⟩
  rw [← mulVec_mulVec, ← mulVec_sub]
  exact (aux_sym_8261 b _).trans (by rwa [one_mul])
theorem norm_le_lem_73 (a : ‖g‖ ≤ 1) (b : ‖g'‖ ≤ 1) : ‖g * g'‖ ≤ 1 := (aux_sym_1545 a _).trans b
variable (L l) in
def aux_sym_2706 : Subgroup (auxDef_144 n l) where
  carrier := {g | aux_sym_10576 L g.1 ∧ ‖g.1‖ ≤ 1 ∧ ‖g⁻¹.1‖ ≤ 1}
  mul_mem' a b := ⟨a.1.mul b.1, norm_le_lem_73 a.2.1 b.2.1, norm_le_lem_73 b.2.2 a.2.2⟩
  one_mem' := ⟨(submonoidDef_6 L).one_mem.2, aux_decl_242, aux_decl_242⟩
  inv_mem' {g} a := ⟨a.1.aux_decl_130 g.mul_inv, a.2.2, a.2.1⟩
theorem aux_lem_20947 {u : auxDef_144 n l} (k : u ∈ aux_sym_2706 l L) (h : AuxNs51 𝔥 m u.1) : AuxNs51 𝔥 m u⁻¹.1 := by
  obtain ⟨j, aux_sym_3336, d⟩ := aux_sym_9569 (G := (aux_sym_2706 l L).toSubmonoid.map (Units.coeHom _)) (fun _ ⟨v, w, e⟩ => e ▸ ⟨w.2.1, _, ⟨_, (aux_sym_2706 l L).inv_mem w, rfl⟩,
    v.mul_inv, v.inv_mul⟩) ⟨u, k, rfl⟩ (pow_pos (aux_sym_6612 (l := l)) m)
  have p : ∀ i, AuxNs51 𝔥 m (u ^ i).1 := fun i => by
    induction i with
    | zero => exact aux_lem_17999 fun a v => by rwa [pow_zero, Units.val_one, one_mulVec]
    | succ i ih => exact pow_succ u i ▸ aux_lem_30822 (pow_mem k i).2.1 k.2.1 ih h
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_lt aux_sym_3336
  refine of_norm_lem_24 (p i) ?_
  rw [norm_sub_rev, show (u ^ i).1 - u⁻¹.1 = (u.1 ^ (0 + i + 1) - 1) * u⁻¹.1 by
    rw [sub_mul, one_mul, pow_succ, mul_assoc, u.mul_inv, mul_one, zero_add, Units.val_pow_eq_pow_val]]
  exact (aux_sym_10648 k.2.2 _).trans d.le
variable (L 𝔥 m) in
def AuxStruct26 : Subgroup (auxDef_144 n l) where
  carrier := {g | g ∈ aux_sym_2706 l L ∧ AuxNs51 𝔥 m g.1}
  mul_mem' a b := ⟨mul_mem a.1 b.1, aux_lem_30822 a.1.2.1 b.1.2.1 a.2 b.2⟩
  one_mem' := ⟨one_mem _, aux_lem_17999 fun a v => by rwa [Units.val_one, one_mulVec]⟩
  inv_mem' a := ⟨inv_mem a.1, aux_lem_20947 a.1 a.2⟩
theorem mem_of_norm_lem_9 {a b : auxDef_144 n l} (p : a ∈ aux_sym_2706 l L) (q : b ∈ aux_sym_2706 l L) (d : ‖b.1 - a.1‖ ≤ ‖(l : ℚ_[l])‖ ^ m) : a⁻¹ * b ∈ AuxStruct26 m L 𝔥 :=
  ⟨mul_mem (inv_mem p) q, of_norm_lem_24 (AuxStruct26 m L 𝔥).one_mem.2 (by
    rw [← inv_mul_cancel a, Units.val_mul, Units.val_mul, ← mul_sub]; exact (aux_sym_1545 p.2.2 _).trans d)⟩
theorem aux_iff_lem_1953 {u : auxDef_144 n l} : u ∈ aux_sym_2706 l L ↔ aux_sym_5717 L u.1 := by
  rw [aux_sym_5717, ← coe_units_inv, PadicMatrixNs4.aux_sym_424 one_pos.le, PadicMatrixNs4.aux_sym_424 one_pos.le]
  exact and_congr_left' ⟨fun h => ⟨u.isUnit, h⟩, And.right⟩
theorem aux_eq_lem_7210 (h : aux_sym_5717 L g) : ∃ u ∈ aux_sym_2706 l L, u.1 = g := ⟨h.1.1.unit, aux_iff_lem_1953.2 h, rfl⟩
variable (L l) in
def aux_sym_3383 : Subgroup (auxDef_144 n l) where
  carrier := {g | aux_sym_10576 L g.1 ∧ g.1 ∈ aux_decl_292 L ℚ_[l]}
  mul_mem' a b := ⟨a.1.mul b.1, mul_mem a.2 b.2⟩
  one_mem' := ⟨(submonoidDef_6 L).one_mem.2, one_mem _⟩
  inv_mem' {g} a := ⟨a.1.aux_decl_130 g.mul_inv, aux_mem_lem_1039 a.2 g.mul_inv⟩
def aux_sym_6966 (c : ε ∈ aux_decl_138 L ℚ_[l]) (i : ε * ε = ε) : aux_sym_3383 l L →* auxDef_144 n l :=
  MonoidHom.toHomUnits ⟨⟨fun g => aux_sym_2 ε g.1.1, aux_eq_lem_9902⟩, fun a _ => aux_eq_lem_1333 i (aux_iff_lem_389.1 a.2.2 ε c)⟩
section
variable {c : ε ∈ aux_decl_138 L ℚ_[l]} {i : ε * ε = ε} {u : aux_sym_3383 l L}
theorem mem_of_norm_lem_8 (b : ‖ε‖ ≤ 1) (p : ‖ε * u.1.1‖ ≤ 1) (q : ‖ε * u.1⁻¹.1‖ ≤ 1) : aux_sym_6966 c i u ∈ aux_sym_2706 l L :=
  have e : ‖1 - ε‖ ≤ 1 := aux_sym_9805 (b := 0) (by rw [sub_zero]; exact aux_decl_242) (by rwa [zero_sub, norm_neg])
  ⟨aux_lem_4978 c i u.2.1, (norm_add_le_max _ _).trans (max_le p e), (norm_add_le_max _ _).trans (max_le q e)⟩
theorem aux_iff_lem_1573 (h : ∀ a ∈ 𝔥, ε *ᵥ a = a) : AuxNs51 𝔥 m (aux_sym_6966 c i u).1 ↔ AuxNs51 𝔥 m u.1.1 := forall₂_congr fun a v => by
  rw [show (aux_sym_6966 c i u).1 *ᵥ a = u.1.1 *ᵥ a by
    rw [← h a v, mulVec_mulVec, mulVec_mulVec, aux_iff_lem_389.1 u.2.2 ε c]
    exact congrArg (· *ᵥ a) (aux_eq_lem_11598 i (aux_iff_lem_389.1 u.2.2 ε c))]
end
omit [Fact l.Prime] in
theorem aux_lem_16410 {N N' : ℕ} {α β : aux_sym_5046 n ℚ} (a : aux_sym_10647 N α) (b : aux_sym_10647 N' β) : aux_sym_10647 (N * N') (α * β) := by
  obtain ⟨a1, a2, A, A', a3, aux_sym_6438⟩ := a
  obtain ⟨aux_sym_8407, aux_sym_6691, B, B', aux_sym_5404, aux_sym_9087⟩ := b
  refine ⟨Nat.mul_pos a1 aux_sym_8407, det_mul α β ▸ mul_ne_zero a2 aux_sym_6691, A * B, B' * A', (map_mul (aux_sym_364 ℚ) _ _).trans ?_, (map_mul (aux_sym_364 ℚ) _ _).trans ?_⟩
  · rw [show aux_sym_364 ℚ A = _ from a3, show aux_sym_364 ℚ B = _ from aux_sym_5404, smul_mul_smul_comm, Nat.cast_mul]
  · rw [show aux_sym_364 ℚ B' = _ from aux_sym_9087, show aux_sym_364 ℚ A' = _ from aux_sym_6438, smul_mul_smul_comm, Nat.cast_mul, mul_comm, Matrix.mul_inv_rev]
omit [Fact l.Prime] in
theorem aux_lem_28295 (γ : aux_sym_5527 n) : aux_sym_10647 1 (aux_sym_6929.aux_sym_9587 γ).1 := ⟨one_pos, ((isUnit_iff_isUnit_det _).1 (aux_sym_6929.aux_sym_9587 γ).isUnit).ne_zero, γ.1, γ⁻¹.1,
  by rw [Nat.cast_one, one_smul]; rfl, by rw [Nat.cast_one, one_smul, ← coe_units_inv]; rfl⟩
omit [Fact l.Prime] in
theorem aux_lem_184 {A B : Type} [Inhabited A] {S : Set A} {s : Finset B} {R : A → B → Prop} (h : ∀ a ∈ S, ∃ t ∈ s, R a t) :
    ∃ s' : Finset A, s'.card ≤ s.card ∧ ∀ a ∈ S, ∃ a' ∈ s', a' ∈ S ∧ ∃ t, R a t ∧ R a' t := by
  classical
  choose! f q using fun t (u : ∃ a, a ∈ S ∧ R a t) => u
  exact ⟨s.image f, Finset.card_image_le, fun a u => let ⟨t, v, w⟩ := h a u
    ⟨f t, Finset.mem_image_of_mem f v, (q t ⟨a, u, w⟩).1, t, w, (q t ⟨a, u, w⟩).2⟩⟩

variable {D : AuxStruct54} {𝔥 : aux_sym_6650 D.n ℚ_[l]} {γ : aux_sym_5527 D.n} {ε T : aux_sym_5046 D.n ℚ_[l]}
abbrev primeDef_95 (l : ℕ) [Fact l.Prime] : aux_sym_5527 n →* auxDef_144 n l := (aux_sym_6929.aux_sym_8265 l).comp aux_sym_6929.aux_sym_9587
theorem aux_eq_lem_16539 (γ : aux_sym_5527 n) : (primeDef_95 l γ).1 = aux_sym_10578 l γ.1 := aux_eq_lem_2241 _
variable (m 𝔥) in
def aux_decl_973 : Subgroup (aux_sym_5527 D.n) := D.aux_sym_5807 3 ⊓ (AuxStruct26 m D.L 𝔥).comap (primeDef_95 l)
theorem aux_mem_lem_938 {M : ℕ} (h : γ ∈ D.aux_sym_5807 M) : primeDef_95 l γ ∈ aux_sym_2706 l D.L :=
  ⟨aux_eq_lem_16539 (l := l) γ ▸ aux_eq_lem_13218 (((aux_lem_8125 D M).1 γ).1 h).1, aux_eq_lem_16539 (l := l) γ ▸ nz _, by rw [← map_inv, aux_eq_lem_16539]; exact nz _⟩
theorem aux_mem_lem_1471 (h : γ ∈ D.aux_sym_5807 3) (c : aux_sym_2711 (l ^ m) γ.1 1) : γ ∈ aux_decl_973 m 𝔥 := ⟨h, aux_mem_lem_938 h, of_norm_lem_24 (AuxStruct26 m D.L 𝔥).one_mem.2 (by
  rw [aux_eq_lem_16539, Units.val_one, ← aux_eq_lem_7853]; exact (aux_sym_10707 (by positivity)).2 (norm_iff_lem_24.1 c))⟩
theorem aux_lem_28802 {j : ℕ} (h : m ≤ j) : AuxNs5727 D (aux_decl_973 m 𝔥) (15 * l ^ j) := ⟨Nat.mul_pos (by decide) (aux_sym_17 j), Dvd.dvd.mul_right (by decide) _,
  fun γ u => aux_mem_lem_1471 (AuxNs4262.aux_sym_10111 (Dvd.dvd.mul_right (by decide) _) u) (aux_sym_9260 ((pow_dvd_pow l h).mul_left 15) (((aux_lem_8125 D _).1 γ).1 u).2),
  inf_le_left⟩
variable (l) in
theorem aux_sym_204 (aux_sym_2926 : aux_sym_2962.MatrixSubmoduleNs20.aux_sym_10117) (aux_sym_6833 : AuxStruct65 D) : ∃ r > 0, ∀ (𝔥 : aux_sym_6650 D.n ℚ_[l]) (m : ℕ) (s : Finset (aux_sym_5046 D.n ℚ_[l])),
    (∀ g ∈ s, aux_sym_5717 D.L g ∧ aux_sym_7106 r g 1 ∧ ∀ g' ∈ s, AuxNs51 𝔥 m (g⁻¹ * g') → g = g') → s.card ≤ (aux_decl_973 m 𝔥).relIndex (D.aux_sym_5807 3) := by
  obtain ⟨r, aux_sym_2837, H⟩ := PadicMatrixNs.aux_sym_10587 D l (D.aux_sym_5807 3) le_rfl (submodule_eq_lem_59 aux_sym_2926 aux_sym_6833 three_pos dvd_rfl)
  refine ⟨r, aux_sym_2837, fun 𝔥 m s h => ?_⟩
  have p := pow_pos (aux_sym_6612 (l := l)) m
  choose f f1 f2 using fun g : s => H g (h g g.2).1.1 (h g g.2).2.1 _ p
  choose u u1 aux_sym_8753 using fun g : s => aux_eq_lem_7210 (h g g.2).1
  haveI : NeZero (l ^ m) := ⟨(aux_sym_17 m).ne'⟩
  haveI : ((aux_decl_973 m 𝔥).subgroupOf (D.aux_sym_5807 3)).FiniteIndex := Subgroup.finiteIndex_of_le
    (H := ((GeneralLinearGroup.map (Int.castRingHom (ZMod (l ^ m)))).comp (D.aux_sym_5807 3).subtype).ker) fun γ q =>
      aux_mem_lem_1471 γ.2 (aux_lem_1067.2 ((congrArg Units.val q).trans (Matrix.map_one _ (map_zero _) (map_one _)).symm))
  have q : ∀ g, (u g)⁻¹ * primeDef_95 l (f g) ∈ AuxStruct26 m D.L 𝔥 := fun g => mem_of_norm_lem_9 (u1 g) (aux_mem_lem_938 (f1 g)) (aux_sym_8753 g ▸ ((aux_sym_580 p).2 (f2 g)).le)
  rw [← Nat.card_eq_finsetCard]
  refine Nat.card_le_card_of_injective (fun g => (QuotientGroup.mk ⟨f g, f1 g⟩ : D.aux_sym_5807 3 ⧸ (aux_decl_973 m 𝔥).subgroupOf _)) fun g g' e =>
    Subtype.ext ((h g g.2).2.2 g' g'.2 ?_)
  have := mul_mem (mul_mem (q g) (show primeDef_95 l ((f g)⁻¹ * f g') ∈ _ from (QuotientGroup.eq.1 e).2)) (inv_mem (q g'))
  rw [map_mul, map_inv, show (u g)⁻¹ * primeDef_95 l (f g) * ((primeDef_95 l (f g))⁻¹ * primeDef_95 l (f g')) * ((u g')⁻¹ * primeDef_95 l (f g'))⁻¹ = (u g)⁻¹ * u g' by
    group] at this
  rw [← aux_sym_8753, ← aux_sym_8753, ← coe_units_inv]
  exact this.2
omit [Fact l.Prime] in
theorem aux_lem_15541 {g : aux_sym_6929.aux_sym_5566 D.n} (a : D.Hom D g.1) (b : g.1 ∈ aux_decl_292 D.L ℚ) : g ∈ aux_sym_6929.Q D :=
  ⟨⟨⟨a.1, aux_sym_10576.aux_decl_130 a.1 g.mul_inv⟩, fun X c => (aux_iff_lem_1560.1 b X c).symm, fun X c => (aux_iff_lem_1560.1 (aux_mem_lem_1039 b g.mul_inv) X c).symm⟩,
    Subgroup.subset_closure a⟩
omit [Fact l.Prime] in
theorem aux_mem_lem_1136 (ul : primeCoprimeDef_9) (h : γ ∈ D.aux_sym_5807 3) : aux_sym_7836.aux_sym_3395 γ.1 ∈ aux_decl_292 D.L ℚ :=
  aux_iff_lem_1560.2 (ul D 2 3 Nat.prime_two le_rfl (by decide) _ (aux_mem_lem_1615 two_pos h))
theorem aux_mem_lem_289 {g : aux_sym_6929.aux_sym_5566 D.n} (h : g ∈ aux_sym_6929.Q D) : aux_sym_6929.aux_sym_8265 l g ∈ aux_sym_3383 l D.L :=
  have a : aux_sym_10576 D.L g.1 := h.1.1.1
  have b : g.1 ∈ aux_decl_292 D.L ℚ := aux_iff_lem_1560.2 fun X c => (h.1.2.1 X c).symm
  show aux_sym_10576 D.L (aux_sym_3042 ℚ_[l] g.1) ∧ aux_sym_3042 ℚ_[l] g.1 ∈ aux_decl_292 D.L ℚ_[l] from ⟨of_ring_hom_lem_115 (Rat.castHom ℚ_[l]) a, aux_mem_lem_1862 b⟩
omit [Fact l.Prime] in
theorem aux_lem_29909 {Γ Ξ h_step_14826 d} (h : auxDef_150 D Γ h_step_14826 d) (e : Ξ ⊆ h_step_14826) : auxDef_150 D Γ Ξ d :=
  let ⟨k, U, x, d, p, q, H⟩ := h
  ⟨k, U, x, d, p, q, fun y u => H y (e u)⟩
variable (T 𝔥 m) in
def aux_sym_687 (c : ε ∈ aux_decl_138 D.L ℚ_[l]) (i : ε * ε = ε) (N : ℕ) : Set (aux_sym_6929.aux_sym_5566 D.n) := {δ | δ ∈ aux_sym_6929.Q D ∧ δ ≠ 1 ∧ aux_sym_10647 N δ.1 ∧
  ∃ κ : aux_sym_3383 l D.L, (aux_sym_6929.aux_sym_8265 l δ * κ.1).1 = κ.1.1 * T ∧ aux_sym_6966 c i κ ∈ AuxStruct26 m D.L 𝔥}
set_option maxHeartbeats 800000 in
theorem finset_card_eq_of_complex_lem (aux_sym_1303 : aux_sym_6929.complexFinsetCardDef_5) (ul : primeCoprimeDef_9) {w r Δ : ℕ} {z : _ → Fin r → ℂ} (em : W.AuxNs79 D 3 w z Δ) (N : ℕ) (c : ε ∈ aux_decl_138 D.L ℚ_[l])
    (i : ε * ε = ε) (b : ‖ε‖ ≤ 1) (h : ∀ a ∈ 𝔥, ε *ᵥ a = a) (t : T * ε = ε * T) : ∃ C, ∀ (m : ℕ) (s : Finset (aux_sym_5046 D.n ℚ_[l])) Ξ,
    (∀ g, aux_sym_5717 D.L g → g * T = T * g → ∃ g' ∈ s, aux_sym_5717 D.L g' ∧ AuxNs51 𝔥 m (g'⁻¹ * g)) →
    (∀ y ∈ Ξ, y ∈ D.X ∧ ∃ δ ∈ aux_sym_687 m 𝔥 T c i N, aux_sym_816 δ.1 y = y) → auxDef_150 D (aux_decl_973 m 𝔥) Ξ (s.card * C) := by
  obtain ⟨c₀, aux_sym_1303⟩ := aux_sym_1303 D.n
  refine ⟨(Δ + N + 2) ^ c₀, fun m s Ξ hs h_step_53136 => ?_⟩
  have lq : ∀ g ∈ (D.aux_sym_5807 3).map aux_sym_6929.aux_sym_9587, g ∈ aux_sym_6929.Q D ∧ aux_sym_10647 1 g.1 ∧ aux_sym_6929.aux_sym_8265 l g ∈ aux_sym_2706 l D.L := by
    rintro _ ⟨γ, u, rfl⟩
    exact ⟨aux_lem_15541 (aux_mem_lem_1615 two_pos u).1 (aux_mem_lem_1136 ul u), aux_lem_28295 γ, aux_mem_lem_938 u⟩
  have aux_sym_6527 : ∀ u : aux_sym_3383 l D.L, u.1 ∈ aux_sym_2706 l D.L → aux_sym_6966 c i u ∈ aux_sym_2706 l D.L := fun u k => mem_of_norm_lem_8 b (norm_le_lem_73 b k.2.1) (norm_le_lem_73 b k.2.2)
  refine aux_lem_29909 (aux_sym_1303 D w r z Δ N _ s.card (aux_decl_973 m 𝔥)
    (fun δ => {g | δ.2 = δ.1 ∧ g ∈ (D.aux_sym_5807 3).map aux_sym_6929.aux_sym_9587 ∧ g⁻¹ * δ.1 * g ∈ aux_sym_687 m 𝔥 T c i N}) le_rfl em (aux_lem_28802 le_rfl) fun δ => ⟨?_, ?_⟩)
    fun y u => ?_
  rotate_right
  · obtain ⟨v, δ, a, e⟩ := h_step_53136 y u
    exact ⟨(δ, δ), 1, ⟨rfl, one_mem _, by simpa using a⟩, y, v, e, e, ((congrArg (· *ᵥ y) aux_eq_lem_4667).trans (one_mulVec y)).symm⟩
  · rintro g ⟨e, u, a⟩
    have e' : δ.1 = g * (g⁻¹ * δ.1 * g) * g⁻¹ := by group
    have o : δ.1 ∈ aux_sym_6929.Q D ∧ aux_sym_10647 N δ.1.1 := e' ▸ ⟨mul_mem (mul_mem (lq g u).1 a.1) (inv_mem (lq g u).1), by
      simpa only [one_mul, mul_one, Units.val_mul] using aux_lem_16410 (aux_lem_16410 (lq g u).2.1 a.2.2.1) (lq _ (inv_mem u)).2.1⟩
    refine ⟨(lq g u).1, fun z => a.2.1 (by simp [z]), by simpa [e] using o, fun γ v => ⟨by rw [e], mul_mem v u, ?_⟩⟩
    rwa [show (γ * g)⁻¹ * (γ * δ.1 * γ⁻¹) * (γ * g) = g⁻¹ * δ.1 * g by group]
  · have e : ∀ g, g ∈ (D.aux_sym_5807 3).map aux_sym_6929.aux_sym_9587 → g⁻¹ * δ.1 * g ∈ aux_sym_687 m 𝔥 T c i N → ∃ κ g' : aux_sym_3383 l D.L, g'.1 = aux_sym_6929.aux_sym_8265 l g ∧
        aux_sym_6966 c i κ ∈ AuxStruct26 m D.L 𝔥 ∧ (aux_sym_6929.aux_sym_8265 l δ.1).1 * (g' * κ).1.1 = (g' * κ).1.1 * T := fun g u ⟨_, _, _, κ, a, a'⟩ =>
      ⟨κ, ⟨_, aux_mem_lem_289 (lq g u).1⟩, rfl, a', show _ * (aux_sym_6929.aux_sym_8265 l g * κ.1).1 = (aux_sym_6929.aux_sym_8265 l g * κ.1).1 * T by
        rw [Units.val_mul _ κ.1, mul_assoc, ← a, ← Units.val_mul, ← Units.val_mul, ← Units.val_mul, map_mul, map_mul, map_inv]
        exact congrArg _ (by group)⟩
    by_cases z : ∃ g, g ∈ (D.aux_sym_5807 3).map aux_sym_6929.aux_sym_9587 ∧ g⁻¹ * δ.1 * g ∈ aux_sym_687 m 𝔥 T c i N
    swap
    · exact ⟨∅, Nat.zero_le _, fun g u => (z ⟨g, u.2⟩).elim⟩
    obtain ⟨g₀, u₀, a₀⟩ := z
    obtain ⟨aux_sym_6518, g₁, e₀, p₀, q₀⟩ := e g₀ u₀ a₀
    have k₀ : aux_sym_6966 c i (g₁ * aux_sym_6518) ∈ aux_sym_2706 l D.L := map_mul (aux_sym_6966 c i) _ _ ▸ mul_mem (aux_sym_6527 _ (e₀ ▸ (lq _ u₀).2.2)) p₀.1
    generalize g₁ * aux_sym_6518 = v at q₀ k₀
    obtain ⟨s', s1, s2⟩ := aux_lem_184 (s := s) (S := {g | g ∈ (D.aux_sym_5807 3).map aux_sym_6929.aux_sym_9587 ∧ g⁻¹ * δ.1 * g ∈ aux_sym_687 m 𝔥 T c i N}) (R := fun g t =>
      ∃ (g' : aux_sym_3383 l D.L) (u : auxDef_144 D.n l), g'.1 = aux_sym_6929.aux_sym_8265 l g ∧ u.1 = t ∧ u⁻¹ * ((aux_sym_6966 c i v)⁻¹ * aux_sym_6966 c i g') ∈ AuxStruct26 m D.L 𝔥) fun g u => by
        obtain ⟨κ, g', e1, p, q⟩ := e g u.1 u.2
        have k : aux_sym_6966 c i (v⁻¹ * (g' * κ)) ∈ aux_sym_2706 l D.L := by
          rw [map_mul, map_mul, map_inv]
          exact mul_mem (inv_mem k₀) (mul_mem (aux_sym_6527 _ (e1 ▸ (lq _ u.1).2.2)) p.1)
        have cm : Commute (v.1⁻¹.1 * (g' * κ).1.1) T := by
          rw [commute_iff_eq, mul_assoc, ← q, ← mul_assoc, ← mul_assoc, (Units.inv_mul_eq_iff_eq_mul _).2 (((Units.eq_mul_inv_iff_mul_eq _).2
            q₀).trans (mul_assoc _ _ _))]
        obtain ⟨t', t1, t2, aux_sym_9222⟩ := hs _ (aux_iff_lem_1953.1 k) (((Commute.symm t).mul_left cm).add_left ((Commute.one_left T).sub_left (Commute.symm t)))
        obtain ⟨u', u1, rfl⟩ := aux_eq_lem_7210 t2
        have := mul_mem (show u'⁻¹ * _ ∈ AuxStruct26 m D.L 𝔥 from ⟨mul_mem (inv_mem u1) k, by rwa [← coe_units_inv] at aux_sym_9222⟩) (inv_mem p)
        rw [map_mul, map_mul, map_inv, mul_assoc, mul_assoc, mul_inv_cancel_right] at this
        exact ⟨_, t1, g', u', e1, rfl, this⟩
    refine ⟨s', s1, fun g u => ?_⟩
    obtain ⟨a, a1, a2, _, ⟨g', u', e1, rfl, p⟩, g'', u'', e2, aux_sym_7858, p'⟩ := s2 g u.2
    obtain ⟨γ, w, aux_sym_755⟩ := mul_mem (inv_mem a2.1) u.2.1
    have := mul_mem (inv_mem p') p
    rw [Units.ext aux_sym_7858, show (u'⁻¹ * ((aux_sym_6966 c i v)⁻¹ * aux_sym_6966 c i g''))⁻¹ * (u'⁻¹ * ((aux_sym_6966 c i v)⁻¹ * aux_sym_6966 c i g')) = (aux_sym_6966 c i g'')⁻¹ * aux_sym_6966 c i g' by
      group, ← map_inv, ← map_mul] at this
    refine ⟨a, a1, γ, ⟨w, aux_mem_lem_938 w, ?_⟩, aux_sym_755⟩
    rw [MonoidHom.comp_apply, aux_sym_755, map_mul, map_inv, ← e1, ← e2]
    have r := (aux_iff_lem_1573 h).1 this.2
    rwa [Subgroup.coe_mul, Subgroup.coe_inv] at r
end aux_sym_6671.E7
