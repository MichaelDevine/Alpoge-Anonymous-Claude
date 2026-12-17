import Proofs.WittVector.WittMvpolyMatrix97
import Proofs.WittVector.WittMvpolySubmodule99

noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs781.aux_sym_9507
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial aux_sym_5167.aux_sym_349 aux_sym_5167.aux_sym_10058
open aux_sym_5167.AuxNs477 (wittSubmoduleIInfDef auxDef_10147 auxDef_7454 auxDef_11499 auxDef_2895 auxDef_79 aux_decl_644 auxDef_12073 auxDef_4798
  wittSubmoduleComapDef mvpolySumDef)
open aux_sym_5167.AuxNs477.aux_sym_9507 (AuxNs3318 AuxNs4905 AuxNs2962 AuxNs3940 aux_sym_8158 auxDef_2477
  primeSumDef_3 aux_decl_96
  aux_lem_22027 aux_lem_25417)
open aux_sym_4249.AuxNs4096.CoprimeLogNs (ex aux_lem_6415)

namespace AuxNs3484
open AuxNs5319 AuxNs1224

section Free
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m : ℕ}

variable (p K r m) in
def auxDef_8495 (u : aux_sym_384 (auxDef_994 r m)) : Subring (WittVector p (AuxStruct4 K (auxDef_994 r m))) :=
  (WittVector.map (supported K {v : aux_sym_384 (auxDef_994 r m) | v ≠ u}).val.toRingHom).range

theorem coeff_iff_of_witt_lem_5 {u : aux_sym_384 (auxDef_994 r m)} {x : WittVector p (AuxStruct4 K (auxDef_994 r m))} :
    x ∈ auxDef_8495 p K r m u ↔ ∀ j, x.coeff j ∈ supported K {v : aux_sym_384 (auxDef_994 r m) | v ≠ u} := by
  constructor
  · rintro ⟨x', rfl⟩ j
    rw [WittVector.map_coeff]
    exact (x'.coeff j).2
  · intro h
    refine ⟨WittVector.mk p fun j => ⟨x.coeff j, h j⟩, ?_⟩
    ext j
    simp [WittVector.map_coeff]

theorem coeff_of_witt_lem_15 {u : aux_sym_384 (auxDef_994 r m)} {x : WittVector p (AuxStruct4 K (auxDef_994 r m))}
    (hx : x ∈ auxDef_8495 p K r m u) (j : ℕ) : u ∉ (x.coeff j).vars := fun h => by
  have := mem_supported.1 (coeff_iff_of_witt_lem_5.1 hx j) (Finset.mem_coe.2 h)
  exact this rfl

theorem aux_sym_5573 (u : aux_sym_384 (auxDef_994 r m)) (c : WittVector p K) :
    WittVector.map (C : K →+* AuxStruct4 K (auxDef_994 r m)) c ∈ auxDef_8495 p K r m u :=
  coeff_iff_of_witt_lem_5.2 fun j => by
    rw [WittVector.map_coeff]
    exact Subalgebra.algebraMap_mem _ _

theorem aux_sym_6632 {u : aux_sym_384 (auxDef_994 r m)} {l : AuxNs4792 r} (hl : l ≠ u.1.1) :
    aux_sym_3790 p (auxDef_994 r m) K l ∈ auxDef_8495 p K r m u :=
  coeff_iff_of_witt_lem_5.2 fun j => by
    simp only [aux_sym_3790, WittVector.coeff_mk]
    split_ifs with h
    · exact (X_mem_supported (R := K)).2 fun he => hl (by rw [← he])
    · exact zero_mem _

theorem witt_mem_lem_3 {u : aux_sym_384 (auxDef_994 r m)} {c : AuxStruct4 K (auxDef_994 r m)}
    (hc : c ∈ supported K {v : aux_sym_384 (auxDef_994 r m) | v ≠ u}) :
        WittVector.teichmuller p c ∈ auxDef_8495 p K r m u :=
  ⟨WittVector.teichmuller p ⟨c, hc⟩, by rw [WittVector.map_teichmuller]; rfl⟩

theorem witt_coeff_le_lem_2 [CharP K p] (hInv : AuxNs3318) (y : WittVector p (AuxStruct4 K (auxDef_994 r m))) :
    ∃ w : WittVector p (AuxStruct4 K (auxDef_994 r m)),
      WittVector.truncate (m + 1) (y * w) =
        WittVector.truncate (m + 1) (WittVector.teichmuller p (y.coeff 0 ^ (m + 1))) ∧
      (∀ lam : ℝ, 0 ≤ lam → AuxNs2886 p K r m 1 lam y → AuxNs2886 p K r m 1 (m * lam) w) ∧
      ∀ u, y ∈ auxDef_8495 p K r m u → w ∈ auxDef_8495 p K r m u := by
  classical
  obtain ⟨w, h1, h2, h3⟩ := hInv p K (auxDef_994 r m) m y
  refine ⟨WittVector.mk p fun j => if j ≤ m then w.coeff j else 0, ?_, ?_, ?_⟩
  · have ht : WittVector.truncate (m + 1)
        (WittVector.mk p fun j => if j ≤ m then w.coeff j else 0) =
        WittVector.truncate (m + 1) w := by
      ext i
      simp [WittVector.coeff_truncate, Nat.lt_succ_iff.mp i.2]
    rw [map_mul, ht, ← map_mul, h1]
  · intro lam aux_sym_6910 hy j hj
    simp only [WittVector.coeff_mk, hj, ↓reduceIte]
    exact h2 1 lam aux_sym_6910 (fun _ => zero_le_one) hy j hj
  · intro u hy
    refine coeff_iff_of_witt_lem_5.2 fun j => ?_
    simp only [WittVector.coeff_mk]
    split_ifs with hj
    · refine mem_supported.2 fun v aux_sym_6589 => ?_
      intro he
      exact h3 u (fun i _ => coeff_of_witt_lem_15 hy i) j hj (he ▸ aux_sym_6589)
    · exact zero_mem _

end Free

section Algebra
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m : ℕ}

theorem aux_mem_lem_746 (c : K) : (C c : AuxStruct4 K (auxDef_994 r m)) ∈ submoduleDef_45 p (auxDef_994 r m) K 1 0 := by
  classical
  refine aux_sym_6919.2 fun a ha => ?_
  rw [mem_support_iff, coeff_C] at ha
  split_ifs at ha with h
  · rw [← h]
    exact (map_zero (Finsupp.weight fun v : aux_sym_384 (auxDef_994 r m) =>
        (1 : AuxNs4792 r → ℝ) v.1.1 * aux_sym_3308 p v)).le
  · exact absurd rfl ha

theorem witt_prod_lem_2 {q : ℕ} (K' : ℕ) (g₀ : WittVector p K) (θ : Fin q → WittVector p K)
    (s₀ n₀ M : WittVector p K) :
    auxDef_7047 p K r m (wittMvpolyProdDef_2 p K r K' g₀ θ s₀ n₀ M) 1 =
      WittVector.map C n₀ * wittMvpolyRingHomDef_2 p K r m (C g₀ * ∏ u, (X 1 - C (θ u) * X 0)) -
        (∏ j, aux_sym_3790 p (auxDef_994 r m) K (AuxNs4792.aux_decl_365 j) ^ ex r j) * aux_sym_3790 p
            (auxDef_994 r m) K AuxNs4792.aux_sym_5108 := by
  rw [witt_prod_lem]
  simp [auxDef_7047, wittMvpolyProdDef_2, mvpolyDef_215, eval₂_prod]

omit [Fact p.Prime] in
theorem prod_eq_lem_105 (G : ℕ) :
    aux_sym_2528 p (auxDef_994 r m) K (mvpolyProdDef_8 K r) ^ G = ∏ j,
            auxDef_8307 p K r m (AuxNs4792.aux_decl_365 j) ^ ((ex r j - 1) * G) := by
  rw [mvpolyProdDef_8, map_prod, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [map_pow, ← pow_mul]
  rfl

theorem of_witt_lem_22 [CharP K p] {q : ℕ} (K' : ℕ) (g₀ : WittVector p K) (θ : Fin q → WittVector p K)
    (s₀ n₀ M : WittVector p K) :
    aux_sym_2528 p (auxDef_994 r m) K (map (aux_decl_96 p K m) (wittMvpolyProdDef_2 p K r K' g₀ θ s₀ n₀ M 4)) =
      auxDef_8307 p K r m AuxNs4792.aux_sym_1180 * auxDef_8307 p K r m AuxNs4792.aux_sym_1845 +
        auxDef_8307 p K r m AuxNs4792.aux_sym_2686 * auxDef_8307 p K r m AuxNs4792.aux_decl_84 - C (aux_decl_96 p K m M) := by
  simp [wittMvpolyProdDef_2, mvpolyDef_215, auxDef_8307, MvPolynomial.algebraMap_eq]

theorem aeval_mem_of_mvpoly_lem_51 {h : MvPolynomial (Fin 2) K} {n : ℕ} (hh : h.IsHomogeneous n) :
    aux_sym_2528 p (auxDef_994 r m) K (aeval ![X AuxNs4792.aux_sym_1845, X AuxNs4792.aux_decl_84] h) ∈ submoduleDef_45 p
            (auxDef_994 r m) K 1 n := by
  rw [h.as_sum, map_sum, map_sum]
  refine Submodule.sum_mem _ fun d hd => ?_
  have hw : d 0 + d 1 = n := by
    have := hh (mem_support_iff.1 hd)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] using this
  rw [aeval_monomial, map_mul, Finsupp.prod_fintype _ _ (fun i => pow_zero _), Fin.prod_univ_two,
    AlgHom.commutes, ← Algebra.smul_def]
  refine Submodule.smul_mem _ _ ?_
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, map_mul, map_pow]
  refine aux_sym_6652 (aux_sym_3570 (aux_mem_lem_1507 (aux_mem_lem_1052 1 AuxNs4792.aux_sym_1845) (d 0))
    (aux_mem_lem_1507 (aux_mem_lem_1052 1 AuxNs4792.aux_decl_84) (d 1))) ?_
  rw [← hw]
  simp

theorem prod_eq_of_finset_lem_22 {n : ℕ} (y : Fin n → AuxNs4792 r) (N : Fin n → ℕ) (S : Finset (Fin n))
    {γ : ℝ} :
    ∀ {Q R : AuxStruct4 K (auxDef_994 r m)}, Q ∈ submoduleDef_45 p (auxDef_994 r m) K 1 γ →
      Q = (∏ j ∈ S, auxDef_8307 p K r m (y j) ^ N j) * R → R ∈ submoduleDef_45 p (auxDef_994 r m) K 1 γ := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro Q R hQ h
    rw [Finset.prod_empty, one_mul] at h
    rwa [← h]
  | insert a S ha ih =>
    intro Q R hQ h
    rw [Finset.prod_insert ha, mul_assoc] at h
    have h' := aux_lem_16363 p K r m (y a) (N a) Q _ 1 γ h hQ
    refine ih (aux_sym_6652 h' ?_) rfl
    simp only [Pi.one_apply, mul_one]
    linarith [(Nat.cast_nonneg (N a) : (0 : ℝ) ≤ N a)]

end Algebra

theorem aux_le_lem_9000 {s l m e : ℕ} (he : 2 ≤ e) (hl : 5 * s + 2 ≤ l) :
    (((e - 1) * auxDef_11499 s l m : ℕ) : ℝ) ≤
      ((8 * (m + 1) ^ 2 : ℕ) : ℝ) * (((e : ℝ) - 1) * l - s * e) - (e + m + 1) := by
  obtain ⟨e, rfl⟩ : ∃ e', e = e' + 2 := ⟨e - 2, by omega⟩
  unfold auxDef_11499 aux_sym_4230
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 2 * s + 1 ≤ l), show e + 2 - 1 =
      e + 1 by omega]
  push_cast
  have hs : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have he0 : (0 : ℝ) ≤ e := Nat.cast_nonneg e
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  nlinarith [mul_nonneg (mul_nonneg hs he0) (sq_nonneg ((m : ℝ) + 1)),
      mul_nonneg he0 (sq_nonneg (m : ℝ)),
    mul_nonneg he0 hm, sq_nonneg (m : ℝ)]

theorem aux_le_lem_5599 {q r s l m κ : ℕ} (hq : 1 ≤ q) (hr : 2 ≤ r) :
    2 * auxDef_10147 q s l m + (8 * q + 2 * r ^ 4 + 2 * r ^ 2 + 2) * auxDef_12073 s l m ≤
        auxDef_2477 q r s l m κ := by
  unfold auxDef_2477
  rw [Nat.le_div_iff_mul_le (by norm_num)]
  unfold aux_decl_644
  have h_step_17156 : 16 ≤ r ^ 4 := by
    have := Nat.pow_le_pow_left hr 4
    simpa using this
  have aux_sym_4352 : r ^ 2 ≤ r ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hq4 : q * 16 ≤ q * r ^ 4 := Nat.mul_le_mul_left q h_step_17156
  have h_step_45546 : r ^ 4 ≤ q * r ^ 4 := Nat.le_mul_of_pos_left _ hq
  have hA : 32 ≤ 100 * q * r ^ 4 := by nlinarith
  have hB : 16 * (8 * q + 2 * r ^ 4 + 2 * r ^ 2 + 2) ≤ 100 * q * r ^ 4 := by nlinarith
  have hle : auxDef_12073 s l m + auxDef_10147 q s l m ≤
      auxDef_2895 q m + auxDef_12073 s l m + auxDef_10147 q s l m + auxDef_4798 1 q s l m κ (1 + 1) := by omega
  calc (2 * auxDef_10147 q s l m + (8 * q + 2 * r ^ 4 + 2 * r ^ 2 + 2) * auxDef_12073 s l m) * 16
      = 32 * auxDef_10147 q s l m + 16 * (8 * q + 2 * r ^ 4 + 2 * r ^ 2 + 2) * auxDef_12073 s l m := by ring
    _ ≤ 100 * q * r ^ 4 * auxDef_10147 q s l m + 100 * q * r ^ 4 * auxDef_12073 s l m :=
        Nat.add_le_add (Nat.mul_le_mul_right _ hA) (Nat.mul_le_mul_right _ hB)
    _ = 100 * q * r ^ 4 * (auxDef_12073 s l m + auxDef_10147 q s l m) := by ring
    _ ≤ 100 * q * r ^ 4 * (auxDef_2895 q m + auxDef_12073 s l m + auxDef_10147 q s l m + auxDef_4798 1 q s l m κ
        (1 + 1)) :=
        Nat.mul_le_mul_left _ hle
    _ = 100 * 1 * q * r ^ 4 * (auxDef_2895 q m + auxDef_12073 s l m + auxDef_10147 q s l m + auxDef_4798 1 q s l m κ
        (1 + 1)) := by
        ring

def aux_sym_6090 (q r m : ℕ) : ℝ := (m + 1) * q + q + ((r : ℝ) ^ 2 + 1) * r ^ 2 + 1 + m * q

end AuxNs3484

open AuxNs3484 AuxNs1224 AuxNs5319 in
theorem aux_lem_5694 : AuxNs3484 := by
  intro hInv hW hRoot h_step_16022 h_step_33728 h_step_50015 q s l m κ r k hq hr hl hk p _ K _ _ g₀ θ s₀ n₀ M hg₀ hθ hs₀
      hn₀ hM P N₀
    hP hhom
  classical
  by_cases hP0 : P = 0
  · simp [hP0]
  have hω : ∀ l : AuxNs4792 r, (0 : ℝ) ≤ (1 : AuxNs4792 r → ℝ) l := fun _ => zero_le_one
  have hU : ∀ l : AuxNs4792 r, AuxNs2886 p K r m 1 1 (aux_sym_3790 p (auxDef_994 r m) K l) :=
      fun l => AuxNs2886.aux_sym_3790 hW hω l
  have hPdeg : P ∈ submoduleDef_45 p _ K 1 ((auxDef_79 s l m : ℕ) : ℝ) := by
    have h := (Submodule.mem_inf.1 hP).1
    have he : (2 * (((8 * (m + 1) ^ 2 : ℕ) : ℝ) * ((l : ℝ) + s))) = ((auxDef_79 s l m : ℕ) : ℝ) := by
      unfold auxDef_79 aux_sym_4230
      push_cast
      ring
    rwa [he] at h
  have hframe : ∀ v (e : ℕ), 1 ≤ e → e ≤ r ^ 2 →
      P ∈ wittSubmoduleComapDef p K m (θ v) e (((8 * (m + 1) ^ 2 : ℕ) : ℝ) * (((e : ℝ) - 1) * l - s * e)) := by
    intro v e h1 h2
    have h := (Submodule.mem_inf.1 hP).2
    simp only [Submodule.mem_iInf] at h
    exact h v e h1 h2
  have hN : N₀ ≤ p ^ m * auxDef_79 s l m := (aux_ne_zero_lem_600 hhom).2 _ hP0 hPdeg
  have h_step_45100 := aux_le_lem_5355 hq hr hk
  have h_step_41247 : (auxDef_79 s l m : ℝ) ≤ k := by exact_mod_cast h_step_45100
  have hD1 : 1 ≤ auxDef_79 s l m := by
    unfold auxDef_79 aux_sym_4230
    exact Nat.mul_pos (Nat.mul_pos (by norm_num) (by positivity)) (by omega)
  have aux_sym_6640 : 1 ≤ k := hD1.trans h_step_45100
  have aux_sym_2439 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hD0 : (0 : ℝ) ≤ auxDef_79 s l m := Nat.cast_nonneg _
  have hS0 : (0 : ℝ) ≤ ((r : ℝ) ^ 2 + 1) * r ^ 2 := by positivity
  have h_step_24673 : 0 ≤ aux_sym_6090 q r m := by unfold aux_sym_6090; positivity
  obtain ⟨c', hc'⟩ : ∃ c' : WittVector p K, c' * n₀ = 1 := ⟨↑hn₀.unit⁻¹, IsUnit.val_inv_mul hn₀⟩
  obtain ⟨aux_sym_8204, hPp⟩ : ∃ aux_sym_8204 : WittVector p (AuxStruct4 K (auxDef_994 r m)),
      aux_sym_8204 = ∏ j, aux_sym_3790 p (auxDef_994 r m) K (AuxNs4792.aux_decl_365 j) ^ ex r j := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y : WittVector p (AuxStruct4 K (auxDef_994 r m)),
      Y = WittVector.map C c' * aux_sym_8204 * aux_sym_3790 p (auxDef_994 r m) K AuxNs4792.aux_sym_5108 := ⟨_, rfl⟩
  have hsplit : wittMvpolyRingHomDef_2 p K r m (C g₀ * ∏ u, (X 1 - C (θ u) * X 0)) =
      WittVector.map C c' * auxDef_7047 p K r m
          (wittMvpolyProdDef_2 p K r (auxDef_2895 q m) g₀ θ s₀ n₀ M) 1 + Y := by
    have h1 : WittVector.map (C : K →+* AuxStruct4 K (auxDef_994 r m)) c' * WittVector.map C n₀ = 1 := by
      rw [← map_mul, hc', map_one]
    rw [witt_prod_lem_2, hY, hPp]
    linear_combination (-wittMvpolyRingHomDef_2 p K r m (C g₀ * ∏ u, (X 1 - C (θ u) * X 0))) * h1
  have aux_sym_8385 : ∀ t : WittVector p K, AuxNs2886 p K r m 1 1
      (aux_sym_3790 p (auxDef_994 r m) K AuxNs4792.aux_decl_84 - WittVector.map C t * aux_sym_3790 p
          (auxDef_994 r m) K AuxNs4792.aux_sym_1845) := fun t => by
    have h := (hU AuxNs4792.aux_decl_84).aux_sym_60 hW hω zero_le_one (by norm_num)
      ((AuxNs2886.const hW hω t).mul hW hω le_rfl zero_le_one (hU AuxNs4792.aux_sym_1845))
    exact h.mono (by norm_num)
  have hy : ∀ v, AuxNs2886 p K r m 1 q (wittFinsetProdDef p K r m g₀ θ v) := fun v => by
    have h := (AuxNs2886.const (r := r) (m := m) hW hω g₀).mul hW hω le_rfl
      (mul_nonneg (Nat.cast_nonneg _) zero_le_one)
      (AuxNs2886.aux_decl_100 hW hω zero_le_one (Finset.univ.erase v)
          (fun w => aux_sym_3790 p (auxDef_994 r m) K AuxNs4792.aux_decl_84 -
        WittVector.map C (θ w) * aux_sym_3790 p (auxDef_994 r m) K AuxNs4792.aux_sym_1845) fun w _ => aux_sym_8385 (θ w))
    unfold wittFinsetProdDef
    refine h.mono ?_
    rw [zero_add, mul_one, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ,
        Fintype.card_fin]
    exact_mod_cast Nat.sub_le q 1
  have h_step_44254 : AuxNs2886 p K r m 1 q (wittMvpolyRingHomDef_2 p K r m (C g₀ * ∏ u, (X 1 - C (θ u) * X 0))) := by
    rw [witt_prod_lem]
    refine ((AuxNs2886.const hW hω g₀).mul hW hω le_rfl (mul_nonneg (Nat.cast_nonneg _) zero_le_one)
      (AuxNs2886.aux_decl_100 hW hω zero_le_one Finset.univ (fun u => aux_sym_3790 p (auxDef_994 r m) K AuxNs4792.aux_decl_84 -
        WittVector.map C (θ u) * aux_sym_3790 p (auxDef_994 r m) K AuxNs4792.aux_sym_1845) fun u _ =>
            aux_sym_8385 (θ u))).mono (le_of_eq ?_)
    simp
  have h_step_15382 : AuxNs2886 p K r m 1 (((r : ℝ) ^ 2 + 1) * r ^ 2) aux_sym_8204 := by
    rw [hPp]
    have h := AuxNs2886.aux_decl_100 (p := p) (K := K) (r := r) (m := m) hW hω
        (by positivity : (0 : ℝ) ≤ (r : ℝ) ^ 2)
      Finset.univ (fun j => aux_sym_3790 p (auxDef_994 r m) K (AuxNs4792.aux_decl_365 j) ^ ex r j) fun j _ =>
        ((hU _).pow hW hω zero_le_one (ex r j)).mono (by
          rw [mul_one]
          exact_mod_cast (aux_lem_6415 (by omega) j).2)
    refine h.mono (le_of_eq ?_)
    simp
  have h_step_43800 : AuxNs2886 p K r m 1 (((r : ℝ) ^ 2 + 1) * r ^ 2 + 1) Y := by
    rw [hY]
    refine (((AuxNs2886.const hW hω c').mul hW hω le_rfl hS0 h_step_15382).mul hW hω
        (by positivity) zero_le_one
      (hU AuxNs4792.aux_sym_5108)).mono (le_of_eq ?_)
    ring
  have hrel : AuxNs2886 p K r m 1 (q + ((r : ℝ) ^ 2 + 1) * r ^ 2 + 1)
      (auxDef_7047 p K r m (wittMvpolyProdDef_2 p K r (auxDef_2895 q m) g₀ θ s₀ n₀ M) 1) := by
    rw [witt_prod_lem_2, ← hPp]
    refine (((AuxNs2886.const hW hω n₀).mul hW hω le_rfl aux_sym_2439 h_step_44254).aux_sym_60 hW hω (by positivity)
        (by positivity)
      (h_step_15382.mul hW hω hS0 zero_le_one (hU AuxNs4792.aux_sym_5108))).mono ?_
    exact max_le (by linarith) (by linarith)
  choose w hw1 aux_sym_5848 h_step_26305 using fun v => witt_coeff_le_lem_2 (r := r) (m := m) hInv
      (wittFinsetProdDef p K r m g₀ θ v)
  have h_step_20886 : ∀ v j, wittFinsetProdDef p K r m g₀ θ v ∈ auxDef_8495 p K r m
      (AuxNs4758.aux_sym_1010 r m (AuxNs4792.aux_decl_365 j)) :=
    fun v j => Subring.mul_mem _ (aux_sym_5573 _ g₀)
        (Subring.prod_mem _ fun u _ => Subring.sub_mem _
      (aux_sym_6632 (by intro h; cases h))
          (Subring.mul_mem _ (aux_sym_5573 _ _) (aux_sym_6632 (by intro h; cases h))))
  have aux_sym_5102 : ∀ v, ∃ R, R ∈ submoduleDef_45 p (auxDef_994 r m) K 1
      ((((m : ℝ) + 1) * q + aux_sym_6090 q r m) * auxDef_79 s l m) ∧
      (wittFinsetProdDef p K r m g₀ θ v).coeff 0 ^ (p ^ m * ((m + 1) * auxDef_79 s l m)) * ev K _
          (auxDef_6697 p K r m) P -
          aux_sym_2528 p (auxDef_994 r m) K (mvpolyProdDef_8 K r) ^ auxDef_11499 s l m * R ∈
        submoduleDef_98 p K r m k (wittMvpolyProdDef_2 p K r (auxDef_2895 q m) g₀ θ s₀ n₀ M) *
          submoduleDef_45 p (auxDef_994 r m) K 1 ((aux_sym_6090 q r m + m * q + (m + 1) * q) * auxDef_79 s l m) := by
    intro v
    have h_step_41741 : (0 : ℝ) ≤ ((m : ℝ) + 1) * q := by positivity
    have hc : (wittFinsetProdDef p K r m g₀ θ v).coeff 0 ^ (m + 1) ∈
        submoduleDef_45 p (auxDef_994 r m) K 1 (((m : ℝ) + 1) * q / p ^ m) := by
      have := aux_mem_lem_1507 (hy v).aux_lem_572 (m + 1)
      rw [mul_div_assoc]
      push_cast at this
      exact this
    have hL := ((AuxNs2886.aux_sym_8355 hW hω h_step_41741 hc).mul hW hω h_step_41741 zero_le_one (hU AuxNs4792.aux_sym_1845)).mono
      (show ((m : ℝ) + 1) * q + 1 ≤ aux_sym_6090 q r m by unfold aux_sym_6090; nlinarith)
    have hwc : AuxNs2886 p K r m 1 (m * q) (w v) := aux_sym_5848 v q aux_sym_2439 (hy v)
    have h_step_35996 := h_step_43800.mul hW hω (by positivity) (by positivity) hwc
    have hX2 := (((AuxNs2886.const hW hω (θ v)).mul hW hω le_rfl h_step_24673 hL).add hW hω (by linarith)
        (by positivity)
      h_step_35996).mono (max_le (by linarith) (by unfold aux_sym_6090; nlinarith))
    have aux_sym_2947 := (((AuxNs2886.const hW hω c').mul hW hω le_rfl (by positivity) hrel).mul hW hω
        (by positivity)
      (by positivity) hwc).mono (show 0 + (q + ((r : ℝ) ^ 2 + 1) * r ^ 2 + 1) + m * q ≤
          aux_sym_6090 q r m by
        unfold aux_sym_6090; nlinarith)
    have h1 := hRoot p K r m k q g₀ θ v (wittMvpolyProdDef_2 p K r (auxDef_2895 q m) g₀ θ s₀ n₀ M) 1 c' Y
        (w v) P N₀
      (auxDef_79 s l m) (aux_sym_6090 q r m) (m * q) (hw1 v) hsplit hhom hN h_step_41247 h_step_24673
          (by positivity) hL hX2 hwc
    have hcF : ∀ j, (wittFinsetProdDef p K r m g₀ θ v).coeff 0 ^ (m + 1) ∈
        supported K {x : aux_sym_384 (auxDef_994 r m) | x ≠ AuxNs4758.aux_sym_1010 r m (AuxNs4792.aux_decl_365 j)} := fun j =>
      Subalgebra.pow_mem _ (coeff_iff_of_witt_lem_5.1 (h_step_20886 v j) 0) _
    have h_step_51169 : ∀ j, WittVector.teichmuller p ((wittFinsetProdDef p K r m g₀ θ v).coeff 0 ^ (m + 1)) *
        aux_sym_3790 p (auxDef_994 r m) K AuxNs4792.aux_sym_1845 ∈ auxDef_8495 p K r m
                (AuxNs4758.aux_sym_1010 r m (AuxNs4792.aux_decl_365 j)) := fun j =>
      Subring.mul_mem _ (witt_mem_lem_3 (hcF j)) (aux_sym_6632 (by intro h; cases h))
    generalize WittVector.teichmuller p ((wittFinsetProdDef p K r m g₀ θ v).coeff 0 ^ (m + 1)) *
      aux_sym_3790 p (auxDef_994 r m) K AuxNs4792.aux_sym_1845 = L at h1 hL hX2 h_step_51169
    generalize WittVector.map C c' * auxDef_7047 p K r m
        (wittMvpolyProdDef_2 p K r (auxDef_2895 q m) g₀ θ s₀ n₀ M) 1 *
      w v = E at h1 aux_sym_2947
    have aux_sym_8976 := aux_lem_22027 p K (auxDef_994 r m) m 1 P
        ![L, WittVector.map C (θ v) * L + Y * w v] ![0, E]
      (aux_sym_6090 q r m) (auxDef_79 s l m) h_step_24673 hω (fun i j hj => by
        fin_cases i
        · exact ⟨hL j hj, by simp⟩
        · exact ⟨hX2 j hj, aux_sym_2947 j hj⟩) hPdeg
    have aux_sym_2075 : ∀ j, ∃ R, primeSumDef_3 p K m P ![L, WittVector.map C (θ v) * L + Y * w v] ![0, E] =
        auxDef_8307 p K r m (AuxNs4792.aux_decl_365 j) ^ ((ex r j - 1) * auxDef_11499 s l m) * R := by
      intro j
      by_cases he : ex r j ≤ 1
      · exact ⟨_, by rw [Nat.sub_eq_zero_of_le he, zero_mul, pow_zero, one_mul]⟩
      replace he : 2 ≤ ex r j := by omega
      have h_step_42887 : Y * w v = aux_sym_3790 p (auxDef_994 r m) K (AuxNs4792.aux_decl_365 j) ^ ex r j *
          (WittVector.map C c' * (∏ j' ∈ Finset.univ.erase j,
              aux_sym_3790 p (auxDef_994 r m) K (AuxNs4792.aux_decl_365 j') ^ ex r j') *
            aux_sym_3790 p (auxDef_994 r m) K AuxNs4792.aux_sym_5108 * w v) := by
        rw [hY, hPp, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
        ring
      rw [h_step_42887]
      have h_step_41299 : WittVector.map C c' * (∏ j' ∈ Finset.univ.erase j,
          aux_sym_3790 p (auxDef_994 r m) K (AuxNs4792.aux_decl_365 j') ^ ex r j') *
          aux_sym_3790 p (auxDef_994 r m) K AuxNs4792.aux_sym_5108 * w v ∈ auxDef_8495 p K r m
                  (AuxNs4758.aux_sym_1010 r m (AuxNs4792.aux_decl_365 j)) :=
        Subring.mul_mem _ (Subring.mul_mem _ (Subring.mul_mem _ (aux_sym_5573 _ c')
        (Subring.prod_mem _ fun j' hj' => Subring.pow_mem _ (aux_sym_6632 (by
          intro h
          exact Finset.ne_of_mem_erase hj' (Sum.inr_injective h))) _))
        (aux_sym_6632 (by intro h; cases h))) (h_step_26305 v _ (h_step_20886 v j))
      exact h_step_16022 p K r m (θ v) (ex r j) _ P (AuxNs4792.aux_decl_365 j) _ _ _ _
        (hframe v (ex r j) (aux_lem_6415 (by omega) j).1 (aux_lem_6415 (by omega) j).2) (aux_le_lem_9000 he hl)
        fun i _ => ⟨coeff_of_witt_lem_15 (h_step_51169 j) i, coeff_of_witt_lem_15 h_step_41299 i⟩
    generalize primeSumDef_3 p K m P ![L, WittVector.map C (θ v) * L + Y * w v] ![0, E] = Q at h1 aux_sym_8976 aux_sym_2075
    obtain ⟨R', hR'⟩ := h_step_33728 p K r m (r ^ 2 + 1) (fun j => AuxNs4792.aux_decl_365 j)
        (fun j => (ex r j - 1) * auxDef_11499 s l m)
      Q (fun a b h => Sum.inr_injective h) aux_sym_2075
    have h_step_27039 := prod_eq_of_finset_lem_22 _ _ Finset.univ aux_sym_8976 hR'
    refine ⟨((wittFinsetProdDef p K r m g₀ θ v).coeff 0 ^ (m + 1)) ^ (p ^ m * auxDef_79 s l m - N₀) * R',
      aux_sym_6652 (aux_sym_3570 (aux_mem_lem_1507 hc _) h_step_27039) ?_, ?_⟩
    · have hp0 : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
      have hE : ((p ^ m * auxDef_79 s l m - N₀ : ℕ) : ℝ) ≤ (p : ℝ) ^ m * auxDef_79 s l m := by
        exact_mod_cast Nat.sub_le _ _
      have h2 : ((p ^ m * auxDef_79 s l m - N₀ : ℕ) : ℝ) * (((m : ℝ) + 1) * q / p ^ m) ≤
          ((m : ℝ) + 1) * q * auxDef_79 s l m :=
        calc _ ≤ ((p : ℝ) ^ m * auxDef_79 s l m) * (((m : ℝ) + 1) * q / p ^ m) :=
              mul_le_mul_of_nonneg_right hE (by positivity)
          _ = ((m : ℝ) + 1) * q * auxDef_79 s l m := by field_simp
      nlinarith
    · rw [show aux_sym_2528 p (auxDef_994 r m) K (mvpolyProdDef_8 K r) ^ auxDef_11499 s l m *
          (((wittFinsetProdDef p K r m g₀ θ v).coeff 0 ^ (m + 1)) ^ (p ^ m * auxDef_79 s l m - N₀) * R') =
          ((wittFinsetProdDef p K r m g₀ θ v).coeff 0 ^ (m + 1)) ^ (p ^ m * auxDef_79 s l m - N₀) * Q by
        rw [hR', prod_eq_lem_105]
        ring]
      exact h1
  choose R h_step_51560 h_step_26250 using aux_sym_5102
  have hg' : aux_decl_96 p K m g₀ ≠ 0 := (hg₀.map (aux_decl_96 p K m)).ne_zero
  have h_step_23956 : Function.Injective fun v => aux_decl_96 p K m (θ v) :=
      fun a b h => hθ (iterateFrobenius_inj K p m h)
  have h_step_7022 : 2 * (auxDef_10147 q s l m : ℝ) + 2 * (aux_sym_6090 q r m + (m + 1) * q) * auxDef_79 s l m ≤
      auxDef_2477 q r s l m κ := by
    have h : ((2 * auxDef_10147 q s l m + (8 * q + 2 * r ^ 4 + 2 * r ^ 2 + 2) * auxDef_12073 s l m : ℕ) : ℝ) ≤
        auxDef_2477 q r s l m κ := by exact_mod_cast aux_le_lem_5599 (s := s) (l := l) (m := m) (κ := κ) hq hr
    have hC : (auxDef_12073 s l m : ℝ) = (m + 1) * auxDef_79 s l m := by
      unfold auxDef_12073
      push_cast
      ring
    push_cast at h
    rw [hC] at h
    unfold aux_sym_6090
    have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    nlinarith [mul_nonneg (mul_nonneg aux_sym_2439 (by positivity : (0 : ℝ) ≤ (m : ℝ) + 1)) hD0,
      mul_nonneg (mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * (r : ℝ) ^ 4 + 2 * r ^ 2 + 2) hm0) hD0]
  have h_step_25591 : 1 ≤ aux_sym_6090 q r m := by
    unfold aux_sym_6090
    nlinarith [mul_nonneg hm0 aux_sym_2439]
  have hK0 : (0 : ℝ) ≤ auxDef_10147 q s l m := Nat.cast_nonneg _
  set Z := (Submodule.span K {aux_sym_2528 p (auxDef_994 r m) K (mvpolyProdDef_8 K r) ^ auxDef_11499 s l m} ⊔
    submoduleDef_98 p K r m k (wittMvpolyProdDef_2 p K r (auxDef_2895 q m) g₀ θ s₀ n₀ M)) *
      submoduleDef_45 p (auxDef_994 r m) K 1 (auxDef_2477 q r s l m κ : ℝ) with aux_sym_5944
  have h_step_5212 : ∀ {x : AuxStruct4 K (auxDef_994 r m)} {γ : ℝ}, γ ≤ auxDef_2477 q r s l m κ →
      x ∈ submoduleDef_98 p K r m k (wittMvpolyProdDef_2 p K r (auxDef_2895 q m) g₀ θ s₀ n₀ M) * submoduleDef_45 p
          (auxDef_994 r m) K 1 γ →
        x ∈ Z := fun hγ hx =>
    SetLike.le_def.1 (mul_le_mul' le_sup_right fun y hy => aux_sym_6652 hy hγ) hx
  have h_step_31577 : ∀ {x : AuxStruct4 K (auxDef_994 r m)} {γ : ℝ}, γ ≤ auxDef_2477 q r s l m κ →
      x ∈ submoduleDef_45 p (auxDef_994 r m) K 1 γ →
      aux_sym_2528 p (auxDef_994 r m) K (mvpolyProdDef_8 K r) ^ auxDef_11499 s l m * x ∈ Z := fun hγ hx =>
    Submodule.mul_mem_mul (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _))
        (aux_sym_6652 hx hγ)
  have h_step_50056 : ev K _ (auxDef_6697 p K r m) P ∈ submoduleDef_45 p (auxDef_994 r m) K 1 (auxDef_79 s l m) := by
    have h := aux_lem_25417 p K (auxDef_994 r m) m 1 2 (auxDef_6697 p K r m) 1
        (auxDef_79 s l m) P zero_le_one hω
      (fun i j hj => by
        fin_cases i
        · simpa [auxDef_6697] using hU AuxNs4792.aux_sym_1845 j hj
        · simpa [auxDef_6697] using hU AuxNs4792.aux_decl_84 j hj) hPdeg
    rwa [one_mul] at h
  have hmono : ∀ i ≤ auxDef_10147 q s l m, (auxDef_8307 p K r m AuxNs4792.aux_sym_1180 ^ i *
      auxDef_8307 p K r m AuxNs4792.aux_sym_2686 ^ (auxDef_10147 q s l m - i)) *
        (auxDef_8307 p K r m AuxNs4792.aux_sym_1845 ^ i * auxDef_8307 p K r m AuxNs4792.aux_decl_84 ^ (auxDef_10147 q s l m - i)) *
          ev K _ (auxDef_6697 p K r m) P ∈ Z := by
    intro i hi
    obtain ⟨hh, h_step_28323, hsum⟩ := h_step_50015 K q (auxDef_12073 s l m) (auxDef_10147 q s l m) (aux_decl_96 p K m g₀)
      (fun v => aux_decl_96 p K m (θ v)) hq hg' h_step_23956 (aux_le_lem_9021 hl)
          (X 0 ^ i * X 1 ^ (auxDef_10147 q s l m - i)) (by
        have := (isHomogeneous_X_pow (R := K) (0 : Fin 2) i).mul
            (isHomogeneous_X_pow (1 : Fin 2) (auxDef_10147 q s l m - i))
        rwa [Nat.add_sub_cancel' hi] at this)
    have h_step_36098 : auxDef_8307 p K r m AuxNs4792.aux_sym_1845 ^ i * auxDef_8307 p K r m AuxNs4792.aux_decl_84 ^ (auxDef_10147 q s l m - i) =
        ∑ v, aux_sym_2528 p (auxDef_994 r m) K (aeval ![X AuxNs4792.aux_sym_1845, X AuxNs4792.aux_decl_84] (hh v)) *
          (wittFinsetProdDef p K r m g₀ θ v).coeff 0 ^ (p ^ m * ((m + 1) * auxDef_79 s l m)) := by
      have h := congrArg (fun f => aux_sym_2528 p (auxDef_994 r m) K
          (aeval ![X AuxNs4792.aux_sym_1845, X AuxNs4792.aux_decl_84] f)) hsum
      simp only [map_pow, map_sum, map_mul, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
          coeff_aeval_of_witt_lem] at h
      rw [auxDef_8307, auxDef_8307, h]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [← pow_mul, auxDef_12073]
    have hμ : auxDef_8307 p K r m AuxNs4792.aux_sym_1180 ^ i * auxDef_8307 p K r m
        AuxNs4792.aux_sym_2686 ^ (auxDef_10147 q s l m - i) ∈
        submoduleDef_45 p (auxDef_994 r m) K 1 (auxDef_10147 q s l m) := by
      refine aux_sym_6652 (aux_sym_3570 (aux_mem_lem_1507 (aux_mem_lem_1052 1 AuxNs4792.aux_sym_1180) i)
        (aux_mem_lem_1507 (aux_mem_lem_1052 1 AuxNs4792.aux_sym_2686) _)) (le_of_eq ?_)
      simp [Nat.cast_sub hi]
    rw [h_step_36098, Finset.mul_sum, Finset.sum_mul]
    refine Z.sum_mem fun v _ => ?_
    have h_step_29782 := aeval_mem_of_mvpoly_lem_51 (p := p) (r := r) (m := m) (h_step_28323 v)
    have h_step_48131 : aux_sym_2528 p (auxDef_994 r m) K (aeval ![X AuxNs4792.aux_sym_1845, X AuxNs4792.aux_decl_84] (hh v)) ∈
        submoduleDef_45 p (auxDef_994 r m) K 1 (auxDef_10147 q s l m) :=
      aux_sym_6652 h_step_29782 (by exact_mod_cast Nat.sub_le _ _)
    rw [show (auxDef_8307 p K r m AuxNs4792.aux_sym_1180 ^ i * auxDef_8307 p K r m
        AuxNs4792.aux_sym_2686 ^ (auxDef_10147 q s l m - i)) *
        (aux_sym_2528 p (auxDef_994 r m) K (aeval ![X AuxNs4792.aux_sym_1845, X AuxNs4792.aux_decl_84] (hh v)) *
          (wittFinsetProdDef p K r m g₀ θ v).coeff 0 ^ (p ^ m * ((m + 1) * auxDef_79 s l m))) *
            ev K _ (auxDef_6697 p K r m) P =
        aux_sym_2528 p (auxDef_994 r m) K (mvpolyProdDef_8 K r) ^ auxDef_11499 s l m *
          ((auxDef_8307 p K r m AuxNs4792.aux_sym_1180 ^ i * auxDef_8307 p K r m
              AuxNs4792.aux_sym_2686 ^ (auxDef_10147 q s l m - i)) *
            aux_sym_2528 p (auxDef_994 r m) K (aeval ![X AuxNs4792.aux_sym_1845, X AuxNs4792.aux_decl_84] (hh v)) * R v) +
        (aux_sym_2528 p (auxDef_994 r m) K (aeval ![X AuxNs4792.aux_sym_1845, X AuxNs4792.aux_decl_84] (hh v)) *
          (auxDef_8307 p K r m AuxNs4792.aux_sym_1180 ^ i * auxDef_8307 p K r m
              AuxNs4792.aux_sym_2686 ^ (auxDef_10147 q s l m - i))) *
          ((wittFinsetProdDef p K r m g₀ θ v).coeff 0 ^ (p ^ m * ((m + 1) * auxDef_79 s l m)) *
              ev K _ (auxDef_6697 p K r m) P -
            aux_sym_2528 p (auxDef_994 r m) K (mvpolyProdDef_8 K r) ^ auxDef_11499 s l m * R v) by ring]
    refine Z.add_mem (h_step_31577 ?_ (aux_sym_3570 (aux_sym_3570 hμ h_step_48131) (h_step_51560 v)))
        (h_step_5212 ?_ (mem_of_submodule_lem_123 (h_step_26250 v) (aux_sym_3570 h_step_48131 hμ)))
    · nlinarith [mul_nonneg (add_nonneg h_step_24673 (by positivity : (0 : ℝ) ≤ ((m : ℝ) + 1) * q)) hD0]
    · nlinarith [mul_nonneg (add_nonneg h_step_24673 (by positivity : (0 : ℝ) ≤ ((m : ℝ) + 1) * q)) hD0,
        mul_nonneg (by unfold aux_sym_6090; nlinarith : (0 : ℝ) ≤
                         aux_sym_6090 q r m + q - m * q + (m + 1) * q) hD0]
  obtain ⟨aux_sym_1288, h_step_47151⟩ : ∃ aux_sym_1288 : AuxStruct4 K (auxDef_994 r m), aux_sym_1288 =
      auxDef_8307 p K r m AuxNs4792.aux_sym_1180 * auxDef_8307 p K r m AuxNs4792.aux_sym_1845 +
      auxDef_8307 p K r m AuxNs4792.aux_sym_2686 * auxDef_8307 p K r m AuxNs4792.aux_decl_84 := ⟨_, rfl⟩
  have hLK : aux_sym_1288 ^ auxDef_10147 q s l m * ev K _ (auxDef_6697 p K r m) P ∈ Z := by
    rw [h_step_47151, add_pow, Finset.sum_mul]
    refine Z.sum_mem fun i hi => ?_
    have hi' : i ≤ auxDef_10147 q s l m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    rw [show (auxDef_8307 p K r m AuxNs4792.aux_sym_1180 * auxDef_8307 p K r m AuxNs4792.aux_sym_1845) ^ i *
        (auxDef_8307 p K r m AuxNs4792.aux_sym_2686 * auxDef_8307 p K r m AuxNs4792.aux_decl_84) ^ (auxDef_10147 q s l m - i) *
          ((auxDef_10147 q s l m).choose i : AuxStruct4 K (auxDef_994 r m)) * ev K _ (auxDef_6697 p K r m) P =
        (auxDef_10147 q s l m).choose i • ((auxDef_8307 p K r m AuxNs4792.aux_sym_1180 ^ i *
          auxDef_8307 p K r m AuxNs4792.aux_sym_2686 ^ (auxDef_10147 q s l m - i)) *
            (auxDef_8307 p K r m AuxNs4792.aux_sym_1845 ^ i * auxDef_8307 p K r m AuxNs4792.aux_decl_84 ^ (auxDef_10147 q s l m - i)) *
              ev K _ (auxDef_6697 p K r m) P) by rw [nsmul_eq_mul]; ring]
    exact nsmul_mem (hmono i hi') _
  have h4 : aux_sym_1288 - C (aux_decl_96 p K m M) ∈ submoduleDef_98 p K r m k
      (wittMvpolyProdDef_2 p K r (auxDef_2895 q m) g₀ θ s₀ n₀ M) := by
    rw [h_step_47151, ← of_witt_lem_22]
    exact aux_lem_3763 p K r m k _ 4 aux_sym_6640
  have h_step_27159 : aux_sym_1288 ∈ submoduleDef_45 p (auxDef_994 r m) K 1 2 := by
    rw [h_step_47151]
    refine add_mem (aux_sym_6652 (aux_sym_3570 (aux_mem_lem_1052 1 _) (aux_mem_lem_1052 1 _)) ?_)
      (aux_sym_6652 (aux_sym_3570 (aux_mem_lem_1052 1 _) (aux_mem_lem_1052 1 _)) ?_) <;> norm_num
  have h_step_54523 : (∑ i ∈ Finset.range (auxDef_10147 q s l m),
      aux_sym_1288 ^ i * C (aux_decl_96 p K m M) ^ (auxDef_10147 q s l m - 1 - i)) ∈
      submoduleDef_45 p (auxDef_994 r m) K 1 (2 * auxDef_10147 q s l m) := by
    refine Submodule.sum_mem _ fun i hi =>
        aux_sym_6652 (aux_sym_3570 (aux_mem_lem_1507 h_step_27159 i) (aux_mem_lem_1507 (aux_mem_lem_746 _) _)) ?_
    have : (i : ℝ) ≤ auxDef_10147 q s l m := by exact_mod_cast (Finset.mem_range.1 hi).le
    rw [mul_zero, add_zero]
    linarith
  have h_step_2179 : C (aux_decl_96 p K m M) ^ auxDef_10147 q s l m * ev K _ (auxDef_6697 p K r m) P ∈ Z := by
    rw [show C (aux_decl_96 p K m M) ^ auxDef_10147 q s l m * ev K _ (auxDef_6697 p K r m) P =
        aux_sym_1288 ^ auxDef_10147 q s l m * ev K _ (auxDef_6697 p K r m) P - (aux_sym_1288 - C (aux_decl_96 p K m M)) *
          ((∑ i ∈ Finset.range (auxDef_10147 q s l m),
              aux_sym_1288 ^ i * C (aux_decl_96 p K m M) ^ (auxDef_10147 q s l m - 1 - i)) *
            ev K _ (auxDef_6697 p K r m) P) by
      linear_combination (ev K _ (auxDef_6697 p K r m) P) *
          (geom_sum₂_mul aux_sym_1288 (C (aux_decl_96 p K m M)) (auxDef_10147 q s l m))]
    refine Z.sub_mem hLK (h_step_5212 ?_ (Submodule.mul_mem_mul h4 (aux_sym_3570 h_step_54523 h_step_50056)))
    nlinarith [mul_le_mul_of_nonneg_right
        (show (1 : ℝ) ≤ 2 * (aux_sym_6090 q r m + (m + 1) * q) by nlinarith) hD0]
  have h_step_14942 : aux_decl_96 p K m M ^ auxDef_10147 q s l m ≠ 0 := pow_ne_zero _ (hM.map (aux_decl_96 p K m)).ne_zero
  rw [show ev K _ (auxDef_6697 p K r m) P = (aux_decl_96 p K m M ^ auxDef_10147 q s l m)⁻¹ •
      (C (aux_decl_96 p K m M) ^ auxDef_10147 q s l m * ev K _ (auxDef_6697 p K r m) P) by
    rw [← C_pow, C_mul', inv_smul_smul₀ h_step_14942]]
  exact Z.smul_mem _ h_step_2179

end aux_sym_5167.aux_sym_10058.AuxNs781.aux_sym_9507
