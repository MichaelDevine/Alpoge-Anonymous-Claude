import Proofs.Scheme.SchemeIntermediateFieldMvpoly5
import Proofs.Matrix.MatrixDetSubgroupNeZero3
import Proofs.IntermediateField.IntermediateFieldMvpolyPolyLe30
import Proofs.MvPolynomial.MvpolyIdealComplexLe2
import Proofs.General.AuxLeLemmas198
import Proofs.IntermediateField.IntermediateFieldMvpolyMatrixEq19

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace aux_sym_4729.AuxNs6332.AuxNs5707
open aux_sym_6671 MvPolynomial K U.AuxStruct4

theorem aux_lem_26145 : complexDef_276 := fun n L J _ J' m M R r θ ζ a => by
  have h := aux_eq_lem_2490 L m
  have h2 := aux_eq_lem_1704 L m
  obtain ⟨θ', p, q⟩ : ∃ θ', mvpolySubgroupComplexDef_9 L (aux_sym_94 L J') (aux_sym_3558 L J') (aux_sym_5807 L J') θ' M R ζ ∧
      complexDef_326 L (aux_sym_94 L J') (aux_sym_3558 L J') θ' = complexDef_326 L (aux_sym_94 L J) (aux_sym_3558 L J) θ := by
    rw [h, h2, aux_eq_lem_1778 h]
    exact ⟨θ, (iff_of_complex_lem_59 L).1 a, rfl⟩
  refine ⟨θ', (iff_of_complex_lem_59 L).2 p, fun c k b => ?_⟩
  unfold AuxNs203 AuxNs1384 mvpolyComplexCoeffDef_13 at b ⊢
  rwa [show aux_decl_194 L J' θ' = aux_decl_194 L J θ from q, h, aux_eq_lem_1778 h, aux_eq_lem_12987 h h2, aux_eq_lem_7677 h h2, aux_eq_lem_8114 h h2,
    aux_eq_lem_11447 h, aux_eq_lem_14548 h] at b

theorem aux_lem_1535 {D : AuxStruct54} {M w j : ℕ} {κ : Type} [Fintype κ] {θ : aux_sym_3583 D.n ℝ → κ → ℂ} (h : ∀ i, D.AuxStruct153 M w (θ · i)) {P : MvPolynomial κ ℂ}
    (p : P.IsHomogeneous j) : D.AuxStruct153 M (w * j) fun y => eval (θ y) P := ⟨AuxStruct23.mvpoly_eval_mem_of_complex_lem_3 (fun i => (h i).1) P, fun γ g y u => by
  have e : θ (aux_sym_47 γ y) = D.aux_sym_9256 (γ.1.map (Int.cast : ℤ → ℂ)) y ^ w • θ y := funext fun i => (h i).2 γ g y u
  simp only [e, aux_sym_2832.aux_lem_5346 p, pow_mul]⟩
theorem of_complex_lem_450 {B κ μ : Type} {Y : Set B} {θ : B → κ → ℂ} {Θ : B → μ → ℂ} {p : B → μ × μ → ℂ} {l : ℕ} (h : AuxNs262 Y θ Θ)
    (e : ∀ y ∈ Y, ∀ m, p y m = Θ y m.1 * Θ y m.2 ^ l) : AuxNs262 Y θ p := fun x u => by
  obtain ⟨o, t, d, P, a, b, c⟩ := h x u
  obtain ⟨j, o⟩ := Function.ne_iff.1 o
  have k : ∀ y ∈ Y, ∀ i, eval (p y) (rename (·, j) (P i)) = (Θ y j ^ l) ^ d * eval (Θ y) (P i) := fun y v i => by
    rw [eval_rename, ← aux_sym_2832.aux_lem_5346 (a i)]
    exact congrArg (eval · _) (funext fun s => (e y v _).trans (mul_comm _ _))
  refine ⟨Function.ne_iff.2 ⟨(j, j), (e x u _).trans_ne (mul_ne_zero o (pow_ne_zero _ o))⟩, t, d, fun i => rename (·, j) (P i),
    fun i => (a i).rename_isHomogeneous, (k x u t).trans_ne (mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ o)) b), fun y v =>
      ⟨fun i => ?_, fun n => (c y v).2 (right_ne_zero_of_mul ((k y v t).symm.trans_ne n))⟩⟩
  rw [k y v, k y v, mul_left_comm, (c y v).1 i, mul_left_comm]
variable {R r l : ℕ} {ζ : ℂ}
theorem alg_hom_complex_of_mvpoly_lem_4 {σ : Type} {P : MvPolynomial σ ℤ} (B : aux_sym_6058 R) (h : aux_sym_1601 R P) : AuxNs30 R (map (algebraMap ℤ ℂ) P) :=
  ⟨(Finset.sup_mono (support_map_subset _ _)).trans h.1, fun m => coeff_map (algebraMap ℤ ℂ) P m ▸ AuxNs924.aux_lem_17504 (h.2 m) (le_trans (by omega) B)⟩
theorem of_mvpoly_aeval_lem_12 (B : aux_sym_6058 R) {P : MvPolynomial Unit ℤ} (o : P ≠ 0) (h : aux_sym_1601 R P) (e : aeval (fun _ => ζ) P = 0) : aux_sym_1701 (A 2 R) ζ := by
  have := aux_sym_360.aux_sym_1783 (s := aux_sym_4813 B) (alg_hom_complex_of_mvpoly_lem_4 B h) (Unit × ℂ) (fun a _ => a.2) _
  refine AuxNs366.aux_sym_8548.1 Unit ℂ _ (AuxNs4961.aux_sym_7269 (j := 1) B) (aux_le_lem_3231 B _) (aux_le_lem_3231 B _) () ζ (·.elim)
    (aux_lem_9572 (K.P.mono this.h (aux_le_lem_1210 B _ (by decide))) ((eval_map _ _ _).trans e) (not_forall.1 fun k => o ?_)) ()
  exact map_injective (algebraMap ℤ ℂ) Int.cast_injective ((MvPolynomial.funext fun x => (k (x ())).trans (map_zero _).symm).trans (map_zero _).symm)
theorem aux_sym_7769 (B : aux_sym_6058 R) (c : r ≤ R) (c' : l ≤ R) (z : aux_sym_1701 R ζ) {𝓔 𝓧 : Set (MvPolynomial (Option (Fin r)) ℤ)} (h : ∀ P ∈ 𝓔 ∪ 𝓧, aux_sym_1601 R P) :
    aux_sym_7604 (A 1 R) fun u : Fin r × Fin r → ℂ => ∃ (v : Option (Fin r) → ℂ) (s : ℂ), v none = ζ ∧
      ((∀ P : 𝓔, eval v (map (algebraMap ℤ ℂ) P.1) = 0) ∧ ∃ P : 𝓧, eval v (map (algebraMap ℤ ℂ) P.1) ≠ 0) ∧
        s ≠ 0 ∧ ∀ m, u m = s * (v (some m.1) * v (some m.2) ^ l) := by
  have : aux_sym_2733 (aux_sym_4813 B) r 0 := ⟨c⟩
  have : aux_sym_2733 (aux_sym_4813 B) l 0 := ⟨c'⟩
  have : K.aux_sym_8737 ℂ (aux_sym_4813 B) ζ 1 := .aux_decl_157 z
  have := fun P : 𝓔 => aux_sym_360.aux_sym_1783 (s := aux_sym_4813 B) (alg_hom_complex_of_mvpoly_lem_4 B (h P.1 (.inl P.2)))
  have := fun P : 𝓧 => aux_sym_360.aux_sym_1783 (s := aux_sym_4813 B) (alg_hom_complex_of_mvpoly_lem_4 B (h P.1 (.inr P.2)))
  exact aux_lem_3209 B

theorem aux_decl_130 (lv : aux_sym_6671.F.aux_sym_3085) (fr : AuxStruct23.auxDef_9268) (ho : AuxStruct23.complexContinuousNormDef_2) (ch : AuxStruct23.auxDef_11976) (nu : AuxStruct23.AuxNs1720) (aux_sym_6886 : AuxStruct23.auxDef_11677) : auxDef_10987 := by
  rintro D M k₀ n θ r θ' R ζ M0 - ⟨⟨𝒯, b, one⟩, aux_sym_5270, aux_sym_4243, -, full⟩ B h_step_2713 aux_sym_5355
  classical
  have le : D.aux_sym_5807 M ≤ D.aux_sym_5807 1 := fun _ u => AuxStruct23.aux_mem_lem_1826 lv (AuxStruct23.aux_decl_416 lv u)
  obtain ⟨d, d0, aux_sym_3501, up, aux_sym_9054⟩ := AuxStruct23.aux_sym_6412.aux_sym_7086 lv fr ho le
  obtain ⟨k, aux_sym_5336, h_step_12933, f1, f2⟩ := aux_sym_5355.form
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_one.2 aux_sym_5270
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one.2 aux_sym_5336
  choose φ p1 p2 using fun i => up _ _ (f1 i)
  obtain ⟨Θ, rfl⟩ : ∃ Θ : aux_sym_3583 D.n ℝ → Fin r → ℂ, φ = fun i y => Θ y i := ⟨fun y i => φ i y, rfl⟩
  have h_step_14431 : ∀ i, D.AuxStruct153 M (k + 1) (Θ · i) := fun i => ⟨(aux_sym_6886 D _ le).1 ⟨_, p1 i⟩, (p1 i).2.1⟩
  have aux_sym_2616 : ∀ y F, AuxNs564 D.L D.y₀ y F → Θ y = d F ^ (k + 1) • (θ' · F) := fun y F h => funext fun i => (p2 i y F h).symm.trans (mul_comm _ _)
  have aux_sym_6643 := fun y F h => pow_ne_zero (k + 1) (d0 y F h)
  have cn : ∀ W ⊆ D.X, aux_decl_194 D.L D.y₀ θ' W = aux_sym_10149 W Θ := fun W hW => Set.ext fun x =>
    ⟨fun ⟨y, a, F, h, s, s0, e⟩ => ⟨y, a, _, div_ne_zero s0 (aux_sym_6643 y F h), by rw [aux_sym_2616 y F h, smul_smul, div_mul_cancel₀ _ (aux_sym_6643 y F h)]; exact e⟩,
      fun ⟨y, a, t, t0, e⟩ => (aux_sym_3501 y (hW a)).elim fun F h => ⟨y, a, F, h, _, mul_ne_zero t0 (aux_sym_6643 y F h), by rw [e, aux_sym_2616 y F h, smul_smul]; rfl⟩⟩
  have mem : ∀ y ∈ D.X, Θ y ∈ aux_decl_194 D.L D.y₀ θ' D.X := fun y u => cn _ le_rfl ▸ ⟨y, u, 1, one_ne_zero, (one_smul _ _).symm⟩
  choose a a1 a2 using fun m : Fin r × Fin r => full (k + 1) _ (mul_comm (k + 1) (l + 1) ▸
    aux_lem_1535 h_step_14431 (add_comm 1 l ▸ (isHomogeneous_X ℂ m.1).mul (isHomogeneous_X_pow m.2 l)))
  have a3 : ∀ y ∈ D.X, ∀ m, AuxNs283 a (θ y) m = Θ y m.1 * Θ y m.2 ^ l := fun y u m => (a2 m y u).symm.trans (by simp)
  have aux_sym_1850 : AuxNs262 D.X θ Θ := fun x u => by
    obtain ⟨T, v, o⟩ := b.model.aux_sym_4076 x u
    obtain ⟨t, rfl⟩ := Finset.card_eq_one.1 (one T v)
    rw [Finset.prod_singleton] at o
    have : ∀ i, ∃ (e : ℕ) (P Q : MvPolynomial (Fin r) ℂ), P.IsHomogeneous (e + 2 * (l + 1)) ∧ Q.IsHomogeneous e ∧ eval (Θ x) Q ≠ 0 ∧
        ∀ y ∈ D.X, θ y t * (θ y i * θ y t ^ (2 * k)) * eval (Θ y) Q = eval (Θ y) P := fun i => by
      have g := aux_lem_1535 aux_sym_4243 ((isHomogeneous_X ℂ t).mul ((isHomogeneous_X ℂ i).mul (isHomogeneous_X_pow t (2 * k))))
      rw [show (l + 1) * (1 + (1 + 2 * k)) = (k + 1) * (2 * (l + 1)) by ring] at g
      obtain ⟨f, aux_sym_1323, aux_sym_1492⟩ := aux_sym_9054 _ _ g.1.1 g.2 (AuxStruct23.aux_sym_6412.aux_sym_554 lv ch nu M0 b v (AuxStruct23.mvpoly_eval_mem_of_complex_lem_3 b.aux_sym_5811 (X i * X t ^ (2 * k))).2 g.2 fun y => by simp)
      obtain ⟨e, P, Q, s1, s2, aux_sym_7098, aux_sym_9858⟩ := f2 _ f aux_sym_1323 _ (mem x u)
      refine ⟨e, P, Q, s1, s2, aux_sym_7098, fun y w => (aux_sym_3501 y w).elim fun F h => ?_⟩
      have := d0 y F h
      rw [aux_sym_2616 y F h, aux_sym_2832.aux_lem_5346 s1, aux_sym_2832.aux_lem_5346 s2, ← aux_sym_9858 y F h, aux_sym_1492 y F h, pow_add _ e, pow_mul _ (k + 1)]
      simp only [map_mul, map_pow, eval_X]
      field_simp
    choose e P Q s1 s2 aux_sym_7098 aux_sym_9858 using this
    have q : ∀ y ∈ D.X, ∀ i, eval (Θ y) (P i * ∏ j ∈ Finset.univ.erase i, Q j) =
        θ y t * (θ y i * θ y t ^ (2 * k)) * ∏ j, eval (Θ y) (Q j) := fun y w i => by
      rw [map_mul, map_prod, ← aux_sym_9858 i y w, mul_assoc, Finset.mul_prod_erase _ (fun j => eval (Θ y) (Q j)) (Finset.mem_univ i)]
    refine ⟨fun z => aux_sym_5355.ne (z ▸ mem x u), t, ∑ j, e j + 2 * (l + 1), fun i => P i * ∏ j ∈ Finset.univ.erase i, Q j, fun i => ?_,
      (q x u t).trans_ne (mul_ne_zero (mul_ne_zero o (mul_ne_zero o (pow_ne_zero _ o))) (Finset.prod_ne_zero_iff.2 fun j _ => aux_sym_7098 j)),
      fun y w => ⟨fun i => ?_, fun z => left_ne_zero_of_mul (left_ne_zero_of_mul ((q y w t).symm.trans_ne z))⟩⟩
    · rw [← Finset.add_sum_erase _ e (Finset.mem_univ i), add_right_comm]
      exact (s1 i).mul (IsHomogeneous.prod _ _ _ fun j _ => s2 j)
    · rw [q y w, q y w]; ring
  refine ⟨Θ, k + 1, a, h_step_12933, ⟨fun y u => cn _ (Set.singleton_subset_iff.2 u), ⟨aux_sym_5336, a1⟩,
    fun y u => ⟨1, one_ne_zero, (funext (a3 y u)).trans (one_smul _ _).symm⟩, aux_sym_1850⟩, of_complex_lem_450 aux_sym_1850 a3, ?_⟩
  obtain ⟨P₀, z0, aux_sym_7014, aux_sym_619⟩ := aux_sym_5355.alg
  obtain ⟨𝓔, 𝓧, aux_sym_2634, aux_sym_6603⟩ := aux_sym_5355.eqn
  have ev : ∀ (v : Option (Fin r) → ℂ) P, eval v (map (algebraMap ℤ ℂ) P) = aeval v P := fun _ _ => eval_map _ _ _
  have := K.P.aux_lem_13039 (aux_sym_7769 (l := l) (AuxNs4961.aux_sym_7269 (j := 2) B) (AuxNs4961.aux_sym_151 aux_sym_5355.card) (AuxNs4961.aux_sym_151 (by omega)) (of_mvpoly_aeval_lem_12 B z0 aux_sym_7014 aux_sym_619) fun P h =>
    ⟨AuxNs4961.aux_sym_151 (aux_sym_2634 P h).1, fun m => ((aux_sym_2634 P h).2 m).trans (Nat.cast_le.2 (AuxNs4961.aux_sym_151 le_rfl))⟩) (AuxNs4961.aux_eq_lem_6854.trans_le (AuxNs4961.aux_le_lem_8047 (k := 9) (by omega)))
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

end aux_sym_4729.AuxNs6332.AuxNs5707
