import Proofs.IntermediateField.IntermediateFieldMvpolySubgroup2
import Proofs.MvPolynomial.MvpolyAlgHomComplex10

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.AuxNs6415.AuxNs2719
open aux_sym_6671 MvPolynomial AuxNs6211 AuxNs6332.AuxNs5707
open AuxNs6332 (aux_sym_10149 AuxNs283 AuxNs262)
open AuxStruct23 (aux_sym_4778)
variable {D : AuxStruct54} {M k r : ℕ} {θ : aux_sym_3583 D.n ℝ → Fin r → ℂ} {𝒯 : Finset (Finset (Fin r))}
theorem aux_decl_299 (wt : AuxStruct23.aux_sym_7418 D M θ k) (i) : aux_sym_4778 D (D.aux_sym_5807 M) k (θ · i) := fun γ g y v => by
  have := ((wt.2 1 (θ · i)).2 ⟨X i, isHomogeneous_X _ _, fun _ _ => by simp⟩).2 γ g y v
  rw [Nat.mul_one] at this
  exact this
theorem aux_sym_2926 (lv : aux_sym_6671.F.aux_sym_3085) (ch : AuxStruct23.auxDef_11976) (nu : AuxStruct23.AuxNs1720) (M0 : 0 < M) (bs : D.Base M θ 𝒯) (wt : AuxStruct23.aux_sym_7418 D M θ k) {p} (v : {p} ∈ 𝒯) {n : ℕ}
    {f : _ → ℂ} {E : ℝ} (h : ∀ y ∈ D.X, ‖f y‖ ≤ ‖θ y p‖ * (E * ‖θ y‖ ^ n)) : aux_sym_10665.aux_sym_5701 D (k * (n + 1)) f := by
  have : ∀ i, aux_sym_10665.aux_sym_5701 D (k * (n + 1)) fun y => θ y p * θ y i ^ n := fun i => AuxStruct23.aux_sym_6412.aux_sym_554 lv ch nu M0 bs v (AuxStruct23.mvpoly_eval_mem_of_complex_lem_3 bs.aux_sym_5811 (X i ^ n)).2
    (fun γ g y v => by have := fun i => aux_decl_299 wt i γ g y v; simp only [this]; ring) fun y => by simp
  choose c hc using fun i => AuxStruct23.aux_iff_lem_1129.1 (this i)
  refine AuxStruct23.aux_iff_lem_1129.2 ⟨|E| * ∑ i, |c i|, fun y v => ?_⟩
  have : Nonempty (Fin r) := ⟨p⟩
  obtain ⟨i, e⟩ := Finite.exists_max fun i => ‖θ y i‖
  refine (mul_le_mul_of_nonneg_right ((h y v).trans (mul_le_mul_of_nonneg_left (mul_le_mul (le_abs_self E) (pow_le_pow_left₀ (norm_nonneg _)
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 e) _) (by positivity) (abs_nonneg E)) (norm_nonneg _))) (by positivity)).trans
    (le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left ((hc i y v).trans ((le_abs_self _).trans
      (Finset.single_le_sum (f := fun i => |c i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)))) (abs_nonneg E)))
  rw [norm_mul, norm_pow]
  ring
theorem aux_sym_62 {B ι μ : Type} [Finite ι] {Y : Set B} {ξ : B → ι → ℂ} {Θ : B → μ → ℂ} {N : ℕ} (h : ∀ x ∈ Y, Θ x ≠ 0 ∧ ξ x ≠ 0 ∧ ∃ χ : B → ℂ, χ x ≠ 0 ∧
    ∀ i, ∃ (e : ℕ) (P Q : MvPolynomial μ ℂ), P.IsHomogeneous (e + N) ∧ Q.IsHomogeneous e ∧ eval (Θ x) Q ≠ 0 ∧
      ∀ y ∈ Y, χ y * ξ y i * eval (Θ y) Q = eval (Θ y) P) : AuxNs262 Y ξ Θ := fun x u => by
  classical
  have := Fintype.ofFinite ι
  obtain ⟨a, b, χ, o, h⟩ := h x u
  obtain ⟨t, b⟩ := Function.ne_iff.1 b
  choose e P Q s1 s2 aux_sym_7098 aux_sym_9858 using h
  have q : ∀ y ∈ Y, ∀ i, eval (Θ y) (P i * ∏ j ∈ Finset.univ.erase i, Q j) = χ y * ξ y i * ∏ j, eval (Θ y) (Q j) := fun y w i => by
    rw [map_mul, map_prod, ← aux_sym_9858 i y w, mul_assoc, Finset.mul_prod_erase _ (fun j => eval (Θ y) (Q j)) (Finset.mem_univ i)]
  refine ⟨a, t, ∑ j, e j + N, fun i => P i * ∏ j ∈ Finset.univ.erase i, Q j, fun i => ?_,
    (q x u t).trans_ne (mul_ne_zero (mul_ne_zero o b) (Finset.prod_ne_zero_iff.2 fun j _ => aux_sym_7098 j)),
    fun y w => ⟨fun i => ?_, fun z => right_ne_zero_of_mul (left_ne_zero_of_mul ((q y w t).symm.trans_ne z))⟩⟩
  · rw [← Finset.add_sum_erase _ e (Finset.mem_univ i), add_right_comm]
    exact (s1 i).mul (IsHomogeneous.prod _ _ _ fun j _ => s2 j)
  · rw [q y w, q y w]; ring
theorem aux_sym_2825 (lv : aux_sym_6671.F.aux_sym_3085) (fr : AuxStruct23.auxDef_9268) (ho : AuxStruct23.complexContinuousNormDef_2) (ch : AuxStruct23.auxDef_11976) (nu : AuxStruct23.AuxNs1720) (aux_sym_6886 : AuxStruct23.auxDef_11677) : complexNormCardDef := by
  rintro D M k n θ 𝒯 M0 - b wt on Γ lm j m η r θ' s R ζ aux_sym_3336 aux_sym_3308 B aux_sym_10836 ⟨-, h_step_18541, full⟩ ⟨E, hE⟩ aux_sym_5355
  have le : Γ ≤ D.aux_sym_5807 1 := fun _ u => AuxStruct23.aux_mem_lem_1826 lv (AuxStruct23.aux_decl_416 lv (lm u))
  obtain ⟨d, d0, aux_sym_3501, up, aux_sym_9054⟩ := AuxStruct23.aux_sym_6412.aux_sym_7086 lv fr ho le
  obtain ⟨k', aux_sym_5336, h_step_2713, f1, f2⟩ := aux_sym_5355.form
  obtain ⟨c, hj⟩ := (Nat.dvd_factorial aux_sym_5336 h_step_2713).trans aux_sym_3308
  obtain ⟨l, hl⟩ := Nat.exists_eq_add_one.2 (Nat.mul_pos wt.1 (Nat.pos_of_mul_pos_left (hj ▸ aux_sym_3336 : 0 < k' * c)))
  have e1 : k * j = k' * (l + 1) := by rw [hj, ← hl]; ring
  have lR : l ≤ R := by have := Nat.le_mul_of_pos_left (l + 1) aux_sym_5336; omega
  choose φ p1 p2 using fun i => up _ _ (f1 i)
  obtain ⟨Θ, rfl⟩ : ∃ Θ : aux_sym_3583 D.n ℝ → Fin r → ℂ, φ = fun i y => Θ y i := ⟨fun y i => φ i y, rfl⟩
  have h_step_14431 : ∀ i, (Θ · i) ∈ AuxStruct23.aux_sym_5355 D := fun i => (aux_sym_6886 D _ le).1 ⟨_, p1 i⟩
  have aux_sym_2616 : ∀ y F, AuxNs564 D.L D.y₀ y F → Θ y = d F ^ k' • (θ' · F) := fun y F h => funext fun i => (p2 i y F h).symm.trans (mul_comm _ _)
  have aux_sym_6643 := fun y F h => pow_ne_zero k' (d0 y F h)
  have cn : ∀ W ⊆ D.X, aux_decl_194 D.L D.y₀ θ' W = aux_sym_10149 W Θ := fun W hW => Set.ext fun x =>
    ⟨fun ⟨y, a, F, h, s, s0, e⟩ => ⟨y, a, _, div_ne_zero s0 (aux_sym_6643 y F h), by rw [aux_sym_2616 y F h, smul_smul, div_mul_cancel₀ _ (aux_sym_6643 y F h)]; exact e⟩,
      fun ⟨y, a, t, t0, e⟩ => (aux_sym_3501 y (hW a)).elim fun F h => ⟨y, a, F, h, _, mul_ne_zero t0 (aux_sym_6643 y F h), by rw [e, aux_sym_2616 y F h, smul_smul]; rfl⟩⟩
  have mem : ∀ y ∈ D.X, Θ y ∈ aux_decl_194 D.L D.y₀ θ' D.X := fun y u => cn _ le_rfl ▸ ⟨y, u, 1, one_ne_zero, (one_smul _ _).symm⟩
  choose α a2 using fun m : Fin r × Fin r => full (fun y => Θ y m.1 * Θ y m.2 ^ l) (mul_mem (h_step_14431 m.1) (pow_mem (h_step_14431 m.2) l) :) fun γ g y v => by
    have := fun i => (p1 i).2.1 γ g y v
    simp only [this, e1]; ring
  obtain ⟨a, a1, a3⟩ : ∃ a : Fin r × Fin r → MvPolynomial (Fin m) ℂ, (∀ m, (a m).IsHomogeneous 1) ∧
      ∀ y ∈ D.X, ∀ m, AuxNs283 a (η y) m = Θ y m.1 * Θ y m.2 ^ l := ⟨fun m => ∑ i, C (α m i) * X i,
    fun m => IsHomogeneous.sum _ _ _ fun i _ => isHomogeneous_C_mul_X _ _, fun y u m => Eq.trans (by simp [AuxNs283, dotProduct]) (a2 m y u).symm⟩
  have aux_sym_5344 : ∀ i, (θ · i) ∈ AuxStruct23.aux_sym_5355 D := b.aux_sym_5811
  have aux_sym_1850 : ∀ (ι : Type) [Finite ι] (ξ : aux_sym_3583 D.n ℝ → ι → ℂ) (w : ℕ) (E : ℝ), w < 3 * j → (∀ i, (ξ · i) ∈ AuxStruct23.aux_sym_5811 D ∧ aux_sym_4778 D Γ (k * w) (ξ · i)) →
      (∀ y ∈ D.X, (∀ i, ‖ξ y i‖ ≤ E * ‖θ y‖ ^ w) ∧ ∀ p, {p} ∈ 𝒯 → ξ y = 0 → θ y p = 0) → AuxNs262 D.X ξ Θ := fun ι _ ξ w E lt h h' =>
    aux_sym_62 (N := 3 * (l + 1)) fun x u => by
      obtain ⟨T, v, o⟩ := b.model.aux_sym_4076 x u
      obtain ⟨t, rfl⟩ := Finset.card_eq_one.1 (on T v)
      rw [Finset.prod_singleton] at o
      obtain ⟨z, hz⟩ := Nat.exists_eq_add_of_lt lt
      refine ⟨fun z => aux_sym_5355.ne (z ▸ mem x u), mt ((h' x u).2 t v) o, fun y => θ y t ^ (z + 1), pow_ne_zero _ o, fun i => ?_⟩
      obtain ⟨f, aux_sym_1323, aux_sym_1492⟩ := aux_sym_9054 (fun y => θ y t ^ (z + 1) * ξ y i) (k * (w + z + 1)) (mul_mem (pow_mem (aux_sym_5344 t).1 _) (h i).1 : _ ∈ AuxStruct23.aux_sym_5811 D)
        (fun γ g y v => by have := aux_decl_299 wt t γ (lm g) y v; have := (h i).2 γ g y v; simp only [*]; ring) (aux_sym_2926 lv ch nu M0 b wt v (E := E) fun y v => by
          rw [norm_mul, norm_pow, pow_succ', mul_assoc, pow_add, ← mul_assoc E, mul_comm (E * _)]
          exact mul_le_mul_of_nonneg_left (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm _ t) _) ((h' y v).1 i) (norm_nonneg _)
            (by positivity)) (norm_nonneg _))
      rw [show k * (w + z + 1) = k' * (3 * (l + 1)) by rw [← hz, mul_left_comm, e1, mul_left_comm]] at aux_sym_1323 aux_sym_1492
      obtain ⟨e, P, Q, s1, s2, aux_sym_7098, aux_sym_9858⟩ := f2 _ f aux_sym_1323 _ (mem x u)
      refine ⟨e, P, Q, s1, s2, aux_sym_7098, fun y w => (aux_sym_3501 y w).elim fun F h => ?_⟩
      have := d0 y F h
      rw [aux_sym_2616 y F h, aux_sym_2832.aux_lem_5346 s1, aux_sym_2832.aux_lem_5346 s2, ← aux_sym_9858 y F h, aux_sym_1492 y F h, pow_add _ e, pow_mul _ k']
      field_simp
  have aux_sym_7635 := aux_sym_1850 _ η j E (by omega) (fun i => ⟨(h_step_18541 i).1.1, (h_step_18541 i).2⟩) fun y u => ⟨fun i => (norm_le_pi_norm _ i).trans (hE y u), fun p _ z => by
    obtain ⟨c, h⟩ := full (fun y => θ y p ^ j) (pow_mem (aux_sym_5344 p) j :) fun γ g y v => by
      have := aux_decl_299 wt p γ (lm g) y v
      simp only [this]; ring
    exact pow_eq_zero_iff aux_sym_3336.ne' |>.1 ((h y u).trans (z ▸ dotProduct_zero c))⟩
  refine ⟨Θ, l, a, lR, ⟨fun y u => cn _ (Set.singleton_subset_iff.2 u), ⟨one_pos, a1⟩,
    fun y u => ⟨1, one_ne_zero, (funext (a3 y u)).trans (one_smul _ _).symm⟩, aux_sym_7635⟩, of_complex_lem_450 aux_sym_7635 a3, ?_, aux_sym_1850 _ _ 2 1 (by omega) ?_ fun y u => ⟨?_, fun p v z =>
      mul_self_eq_zero.1 ((congrArg (· * θ y p) (pow_one _).symm).trans (congrFun z (⟨p, v⟩, .inl p)))⟩⟩
  rotate_left
  · rintro ⟨p, i | ⟨_, ⟨⟩⟩⟩
    refine ⟨(mul_mem (pow_mem (aux_sym_5344 p).1 1) (aux_sym_5344 i).1 : _ ∈ AuxStruct23.aux_sym_5811 D), fun γ g y v => ?_⟩
    have := fun i => aux_decl_299 wt i γ (lm g) y v
    simp only [aux_sym_529, Sum.elim_inl, this]; ring
  · rintro ⟨p, i | ⟨_, ⟨⟩⟩⟩
    show ‖θ y p ^ 1 * θ y i‖ ≤ _
    rw [norm_mul, pow_one, one_mul, sq]
    gcongr <;> exact norm_le_pi_norm _ _
  obtain ⟨P₀, z0, aux_sym_7014, aux_sym_619⟩ := aux_sym_5355.alg
  obtain ⟨𝓔, 𝓧, aux_sym_2634, aux_sym_6603⟩ := aux_sym_5355.eqn
  replace aux_sym_10836 : s ≤ R := by omega
  have ev : ∀ (v : Option (Fin r) → ℂ) P, eval v (map (algebraMap ℤ ℂ) P) = aeval v P := fun _ _ => eval_map _ _ _
  have := K.P.aux_lem_13039 (aux_sym_7769 (l := l) (AuxNs4961.aux_sym_7269 (j := 2) B) (AuxNs4961.aux_sym_151 (aux_sym_5355.card.trans aux_sym_10836)) (AuxNs4961.aux_sym_151 lR)
    (of_mvpoly_aeval_lem_12 B z0 ⟨aux_sym_7014.1.trans aux_sym_10836, fun m => (aux_sym_7014.2 m).trans (Nat.cast_le.2 aux_sym_10836)⟩ aux_sym_619) fun P h =>
    ⟨AuxNs4961.aux_sym_151 ((aux_sym_2634 P h).1.trans aux_sym_10836), fun m => ((aux_sym_2634 P h).2 m).trans (Nat.cast_le.2 (AuxNs4961.aux_sym_151 aux_sym_10836))⟩) (AuxNs4961.aux_eq_lem_6854.trans_le (AuxNs4961.aux_le_lem_8047 (k := 9) (by omega)))
  simp only [ev, Subtype.forall, Subtype.exists, exists_prop] at this
  convert this using 2 with u
  constructor
  · rintro ⟨y, w, s, s0, rfl⟩
    exact ⟨fun o => o.elim ζ (Θ y), s, rfl, aux_sym_6603.le (mem y w), s0, fun m => congrArg (s * ·) (a3 y w m)⟩
  · rintro ⟨v, s, rfl, h, s0, e⟩
    rw [show v = fun o => o.elim (v none) fun i => v (some i) from funext fun o => by cases o <;> rfl] at h
    obtain ⟨y, w, t, t0, q⟩ := (cn _ le_rfl).le (aux_sym_6603.ge h)
    refine ⟨y, w, s * t ^ (l + 1), mul_ne_zero s0 (pow_ne_zero _ t0), funext fun m => ?_⟩
    rw [e, congrFun q m.1, congrFun q m.2, Pi.smul_apply _ (AuxNs283 a _), a3 y w]
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
end aux_sym_4729.AuxNs6415.AuxNs2719
