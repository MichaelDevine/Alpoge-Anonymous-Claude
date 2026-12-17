module

public import Proofs.Matrix.MatrixDetSubmodule20

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs304
open aux_sym_10020 aux_sym_10033
variable {K : Type} [Field K] {M : aux_sym_3844.{0} K} {I : Type} [Fintype I]

theorem aux_iff_lem_381 {J : Type} [Fintype J] {A : J → M.Sub Unit} {s : J → M.W} :
    s ∈ (aux_sym_3244 A).1 ↔ ∀ j, s j ∈ aux_sym_241 (A j) := aux_iff_lem_857 A s
theorem aux_iff_lem_976 {n : ℕ} (j : Fin n) {S : M.Sub (Fin n)} {y : M.W} :
    y ∈ aux_sym_241 (S.map (aux_sym_271 K n j)) ↔ ∃ s ∈ S.1, s j = y := by
  have e : ∀ s : Fin n → M.W, aux_sym_47 M.W (aux_sym_271 K n j) s = fun _ => s j := fun s =>
    aux_sym_4249.eq_of_matrix_lem_220 (fun _ => j) (aux_sym_271 K n j) (fun _ => ite_eq_left rfl)
      (fun _ _ h => ite_eq_right fun e => h (Fin.ext e)) s
  simp only [aux_iff_lem_2040, AuxStruct26.Sub.aux_sym_206, e]
  exact exists_congr fun s => and_congr_right fun _ => ⟨fun h => congrFun h (), fun h => funext fun _ => h⟩

theorem of_matrix_lem_143 (X : AuxNs4727 M) {u : M.toAuxStruct26.subalgebraDef_25} (hu : u * u = u) (hX : ∀ e, (X.b e).AuxNs99 u.1)
    (γ : Matrix (Fin 2) (Fin 2) K) (q : ℕ) : (X.aux_sym_3864 γ q).AuxNs99 u.1 := by
  refine (AuxStruct26.Sub.aux_iff_lem_975 hu _).1 (le_antisymm (iSup_le fun e => ?_) (sup_le inf_le_left inf_le_left))
  have st : (((X.b e).aux_sym_254 (matrixDef_277 γ e)).map (trunc K q e)).AuxNs99 u.1 := by
    rintro _ ⟨s, hs, rfl⟩
    exact ⟨_, AuxStruct26.Sub.iff_of_matrix_lem.2 (AuxStruct26.eq_of_matrix_lem_516 u.1 _ s ▸ hX e _ hs), AuxStruct26.eq_of_matrix_lem_516 u.1 _ s⟩
  have le : ((X.b e).aux_sym_254 (matrixDef_277 γ e)).map (trunc K q e) ≤ X.aux_sym_3864 γ q :=
    le_iSup (fun e => ((X.b e).aux_sym_254 (matrixDef_277 γ e)).map (trunc K q e)) e
  exact ((AuxStruct26.Sub.aux_iff_lem_975 hu _).2 st).le.trans (sup_le_sup (inf_le_inf_right _ le) (inf_le_inf_right _ le))

theorem mem_of_matrix_det_lem_10 (X : AuxNs4727 M) {γ : Matrix (Fin 2) (Fin 2) K} (hγ : γ.det ≠ 0) {r ρ n m : ℕ} (hρ : ρ < r)
    (hm : r * m + ρ < n + r) {s : Fin n → M.W} (hs : s ∈ (AuxStruct302.pull r (X.aux_sym_3864 γ) n).1) (aux_sym_9982 : Fin m → Fin n)
    (hix : ∀ b, (aux_sym_9982 b : ℕ) = r * b + ρ) : (fun b => s (aux_sym_9982 b)) ∈ (X.aux_sym_3864 γ m).1 := by
  have hr : 0 < r := by omega
  have hL : m ≤ (n + r - 1 - ρ) / r := (Nat.le_div_iff_mul_le hr).2 (by rw [mul_comm]; omega)
  have lt : ∀ b : Fin ((n + r - 1 - ρ) / r), r * b + ρ < n := fun b => by
    have := (Nat.le_div_iff_mul_le hr).1 (Nat.succ_le_of_lt b.2)
    rw [Nat.succ_mul, mul_comm] at this
    omega
  have h₁ := AuxStruct26.Sub.iff_of_matrix_lem.1 ((iInf_le (fun ρ : Fin r => (X.aux_sym_3864 γ _).aux_sym_254 (aux_sym_357 K r ρ n)) ⟨ρ, hρ⟩ :) hs)
  rw [aux_sym_4249.eq_of_matrix_lem_220 (fun b => (⟨_, lt b⟩ : Fin n)) (aux_sym_357 K r ρ n) (fun _ => ite_eq_left rfl)
    fun _ _ h => ite_eq_right fun e => h (Fin.ext e)] at h₁
  rw [← X.aux_eq_lem_2829 hγ hL]
  refine ⟨_, h₁, ?_⟩
  rw [aux_sym_4249.eq_of_matrix_lem_220 (Fin.castLE hL) (trunc K _ _) (fun _ => ite_eq_left rfl)
    fun _ _ h => ite_eq_right fun e => h (Fin.ext e.symm)]
  exact funext fun b => congrArg s (Fin.ext (hix b).symm)

theorem aux_iff_lem_239 {r a u x w : ℤ} (hu : 0 ≤ u) (hu' : u ≤ r) (hw : 0 ≤ w) (hw' : w < r) :
    r * a + u ≤ r * x + w ↔ a < x ∨ a = x ∧ u ≤ w := by
  rcases lt_trichotomy a x with h | rfl | h
  · exact iff_of_true (by nlinarith) (.inl h)
  · simp
  · exact iff_of_false (by nlinarith) (by omega)

namespace AuxStruct177
variable {F : AuxStruct177 M I} {x : I → ℤ}
theorem aux_sym_96.aux_iff_lem_1234 {c : aux_sym_10033.AuxNs66 M} {f : I → ℤ} (hc : F.aux_sym_96 c f) (X : AuxNs4727 M) (γ : Matrix (Fin 2) (Fin 2) K)
    (j : Fin (2 * c.R + 1)) {y : M.W} : y ∈ aux_sym_241 (X.aux_decl_164 γ c.z c.R j ⊓ c.z'.step (j - c.R)) ↔
      ∃ s ∈ (X.aux_sym_3864 γ (2 * c.R + 1)).1, (∀ i : Fin (2 * c.R + 1),
        s i ∈ aux_sym_241 (F.E {k | (c.R : ℤ) - (i : ℕ) + (if (i : ℕ) < j then 1 else 0) ≤ f k})) ∧
        F.p {k | f k = c.R - (j : ℕ)} (s j) = y := by
  have e₁ : ∀ i : Fin (2 * c.R + 1), c.z.step (c.R - i + if (i : ℕ) < j then 1 else 0) =
      F.E {k | (c.R : ℤ) - (i : ℕ) + (if (i : ℕ) < j then 1 else 0) ≤ f k} := fun i => by
    rw [← hc.aux_sym_302]; congr 1; split_ifs <;> simp
  have e₂ : c.z.step (c.R - j + 1) = F.E {k | (c.R : ℤ) - (j : ℕ) + 1 ≤ f k} := by rw [← hc.aux_sym_302]; simp
  have e₃ : c.z'.step (j - c.R) = F.E {k | f k ≤ (c.R : ℤ) - (j : ℕ)} := by rw [← hc.aux_sym_10834]; simp
  simp only [AuxNs4727.aux_decl_164, e₁, e₂, e₃, aux_iff_lem_830, aux_iff_lem_143, aux_iff_lem_976]
  constructor
  · rintro ⟨⟨_, ⟨s, ⟨hs, hs'⟩, rfl⟩, v, aux_sym_6589, e⟩, hy⟩
    have hj := aux_iff_lem_381.1 hs' j
    rw [ite_eq_right (lt_irrefl _)] at hj
    refine ⟨s, hs, aux_iff_lem_381.1 hs', ?_⟩
    rw [← F.aux_iff_lem_468.1 hy, ← e, map_add, aux_eq_zero_lem_915 aux_sym_6589 (B := {k | f k ≤ c.R - (j : ℕ)}) (by tiles), add_zero]
    exact aux_eq_lem_11623 hj (by tiles)
  · rintro ⟨s, hs, hs', rfl⟩
    have hj := hs' j
    rw [ite_eq_right (lt_irrefl _)] at hj
    refine ⟨⟨s j, ⟨s, ⟨hs, aux_iff_lem_381.2 hs'⟩, rfl⟩, -F.p (Set.univ ∩ {k | f k = c.R - (j : ℕ)}ᶜ) (s j),
      Submodule.neg_mem _ (aux_mem_lem_596 hj (by tiles)), ?_⟩, aux_mem_lem_596 hj (by tiles)⟩
    have := F.aux_eq_lem_7469 Set.univ {k | f k = c.R - (j : ℕ)} (s j)
    rw [Set.univ_inter, aux_eq_lem_8544] at this
    exact add_neg_eq_iff_eq_add.2 this.symm

variable (F x) in
def auxDef_5009 (R : ℕ) (J : M.Sub (Fin (2 * R + 1))) : M.Sub Unit :=
  (((J ⊓ aux_sym_3244 fun i : Fin (2 * R + 1) => F.E {k | (R : ℤ) - (i : ℕ) ≤ x k}) ⊔
    aux_sym_3244 fun i : Fin (2 * R + 1) => F.E {k | (R : ℤ) - (i : ℕ) < x k}) ⊓
    aux_sym_3244 fun i : Fin (2 * R + 1) => F.E {k | x k ≤ (R : ℤ) - (i : ℕ)}).map fun _ _ => 1
theorem sum_iff_lem_13 {R : ℕ} {J : M.Sub (Fin (2 * R + 1))} {y : M.W} : y ∈ aux_sym_241 (F.auxDef_5009 x R J) ↔
    ∃ s ∈ J.1, (∀ i : Fin (2 * R + 1), s i ∈ aux_sym_241 (F.E {k | (R : ℤ) - (i : ℕ) ≤ x k})) ∧
      ∑ i : Fin (2 * R + 1), F.p {k | x k = R - (i : ℕ)} (s i) = y := by
  constructor
  · rintro ⟨t, ⟨ht, ht'⟩, e⟩
    obtain ⟨s, ⟨hs, hs'⟩, v, aux_sym_6589, rfl⟩ := AuxStruct26.Sub.aux_iff_lem_4.1 ht
    refine ⟨s, hs, aux_iff_lem_381.1 hs', Eq.trans (Finset.sum_congr rfl fun i _ => ?_) (congrFun e ())⟩
    rw [one_smul, ← F.aux_iff_lem_468.1 (aux_iff_lem_381.1 ht' i), Pi.add_apply, map_add,
      aux_eq_zero_lem_915 (aux_iff_lem_381.1 aux_sym_6589 i) (B := {k | x k ≤ R - (i : ℕ)}) (by tiles), add_zero]
    exact aux_eq_lem_11623 (aux_iff_lem_381.1 hs' i) (by tiles)
  · rintro ⟨s, hs, hs', rfl⟩
    refine ⟨fun i => F.p {k | x k = R - (i : ℕ)} (s i), ⟨AuxStruct26.Sub.aux_iff_lem_4.2 ⟨s, ⟨hs, aux_iff_lem_381.2 hs'⟩,
      fun i => -F.p (Set.univ ∩ {k | x k = R - (i : ℕ)}ᶜ) (s i), aux_iff_lem_381.2 fun i =>
        Submodule.neg_mem _ (aux_mem_lem_596 (hs' i) (by tiles)), funext fun i => ?_⟩,
      aux_iff_lem_381.2 fun i => aux_mem_lem_596 (hs' i) (by tiles)⟩, funext fun _ => ?_⟩
    swap
    · exact (aux_sym_9294 _ _ _).trans (Finset.sum_congr rfl fun _ _ => one_smul _ _)
    have := F.aux_eq_lem_7469 Set.univ {k | x k = R - (i : ℕ)} (s i)
    rw [Set.univ_inter, aux_eq_lem_8544] at this
    exact add_neg_eq_iff_eq_add.2 this.symm
theorem aux_lem_22199 {R : ℕ} {J : M.Sub (Fin (2 * R + 1))} {h : I → ℤ} (aux_sym_5952 : ∀ m, J.AuxNs99 (F.p {k | h k = m})) :
    F.aux_sym_5188 h (F.auxDef_5009 x R J) := by
  intro m _ hw
  obtain ⟨s, hs, hs', rfl⟩ := sum_iff_lem_13.1 hw
  refine sum_iff_lem_13.2 ⟨_, aux_sym_5952 m s hs, fun i => aux_mem_lem_596 (hs' i) fun _ hk _ => hk, ?_⟩
  simp only [map_sum, aux_eq_lem_9013, Set.inter_comm]

theorem le_of_matrix_det_lem_15 {R : ℕ} (hx : ∀ k, |x k| ≤ R) (X : AuxNs4727 M) {γ : Matrix (Fin 2) (Fin 2) K} (hγ : γ.det ≠ 0) :
    val (F.auxDef_5009 x R (X.aux_sym_3864 γ _)) ≤ X.aux_sym_332 := by
  obtain ⟨c, rfl, hc⟩ := F.aux_lem_93 hx
  rw [← AuxNs4727.aux_eq_lem_5322 hγ X c, ← F.aux_eq_lem_15811 (-x)]
  refine AuxStruct315.aux_sym_5520 (aux_sym_963 fun n _ hz hz' => ?_)
  obtain ⟨s, hs, hs', rfl⟩ := sum_iff_lem_13.1 hz
  have comp : ∀ i : Fin (2 * c.R + 1), F.p {k | x k = c.R - (i : ℕ)}
      (∑ i : Fin (2 * c.R + 1), F.p {k | x k = c.R - (i : ℕ)} (s i)) = F.p {k | x k = c.R - (i : ℕ)} (s i) := by
    intro i
    rw [map_sum, Finset.sum_eq_single i (fun l _ hl => aux_eq_zero_lem_915 (F.aux_sym_8811 _ _) ?_) (by simp), aux_eq_lem_9013, Set.inter_self]
    have := Fin.val_ne_of_ne hl
    tiles
  by_cases hn : |n| ≤ c.R
  · have hn' := abs_le.1 hn
    let j : Fin (2 * c.R + 1) := ⟨(n + c.R).toNat, by omega⟩
    have hj : ((j : ℕ) : ℤ) = n + c.R := Int.toNat_of_nonneg (by omega)
    refine aux_lem_11169 (le_iSup _ j) ((hc.aux_iff_lem_1234 X γ j).2 ⟨s, hs, fun i => ?_, ?_⟩)
    · split_ifs with hi
      · exact aux_mem_lem_480 (hs' i) ((comp i).symm.trans (aux_eq_zero_lem_915 hz' (by tiles))) (by tiles)
      · simpa using hs' i
    · exact (comp j).symm.trans (aux_eq_lem_11623 hz' (by tiles))
  · rw [aux_eq_zero_lem_915 hz' (B := {k | (-x) k = n}) fun k _ hk => hn (by rw [← show -x k = n from hk, abs_neg]; exact hx k)]
    exact Submodule.zero_mem _

theorem aux_lem_19983 {R : ℕ} (hx : ∀ k, |x k| ≤ R) (X : AuxNs4727 M) (Λ : AuxNs1460 K) (s₀ : OnePoint K) {w : I → ℤ}
    (hw : ∀ k, 0 ≤ w k ∧ w k < Λ.q) {c : aux_sym_10033.AuxNs66 M} (hc : F.aux_sym_96 c fun k => Λ.q * x k + w k) :
    (X.pull Λ).auxDef_6872 (aux_sym_439 s₀) c = F.aux_sym_8744 (-x) (F.aux_sym_8744 w (F.auxDef_5009 x R (X.aux_sym_3864 (aux_sym_439 (Λ.up 1 s₀)) _))) := by
  have det : ∀ s : OnePoint K, (aux_sym_439 s).det ≠ 0 := fun s => by rw [det_eq_lem_43]; exact one_ne_zero
  obtain ⟨r, hr⟩ : ∃ r, Λ.q = r + 1 := Nat.exists_eq_succ_of_ne_zero Λ.q_pos.ne'
  obtain ⟨d, hR, hd⟩ := F.aux_lem_93 (f := fun k => Λ.q * x k + w k) (R := Λ.q * R + r) fun k => by
    have h₁ := abs_le.1 (hx k)
    have h₂ := hw k
    rw [hr] at h₂ ⊢
    push_cast at h₂ ⊢
    exact abs_le.2 ⟨by nlinarith, by nlinarith⟩
  rw [AuxNs4727.aux_eq_lem_9110 (det s₀) _ d (det s₀) (one_smul K _).symm c 0 (by simpa using (hd.eq hc).1)
    (by simpa using (hd.eq hc).2)]
  refine AuxStruct315.aux_eq_lem_1841 (iSup_le fun j => aux_le_lem_9455 fun y hy => ?_) ?_
  swap
  · rw [aux_eq_lem_15811, aux_eq_lem_15811, aux_sym_3844.aux_eq_lem_4150 ((X.pull Λ).auxDef_6872 _ _), AuxNs4727.aux_eq_lem_5322 (det s₀), (X.aux_lem_3952 Λ).1]
    exact le_of_matrix_det_lem_15 hx X (det _)
  obtain ⟨s, hs, hs', rfl⟩ := (hd.aux_iff_lem_1234 _ _ j).1 hy
  obtain ⟨b₀, ρ, hρ, hj⟩ : ∃ b₀ ρ : ℕ, ρ < Λ.q ∧ (j : ℕ) = Λ.q * b₀ + ρ :=
    ⟨j / Λ.q, j % Λ.q, Nat.mod_lt _ Λ.q_pos, (Nat.div_add_mod _ _).symm⟩
  obtain ⟨u, hu⟩ : ∃ u : ℤ, u = r - ρ := ⟨_, rfl⟩
  have aux_sym_5807 : ∀ b : ℕ, (d.R : ℤ) - (Λ.q * b + ρ : ℕ) = Λ.q * (R - b) + u := fun b => by rw [hR, hu]; push_cast; ring
  have lex : ∀ (a v : ℤ) k, u ≤ v → v ≤ u + 1 → (Λ.q * a + v ≤ Λ.q * x k + w k ↔ a < x k ∨ a = x k ∧ v ≤ w k) :=
    fun a v k h h' => aux_iff_lem_239 (by omega) (by omega) (hw k).1 (hw k).2
  have top : {k | Λ.q * x k + w k = d.R - (j : ℕ)} = {k | x k = R - b₀ ∧ w k = u} := Set.ext fun k => by
    have h₁ := lex (R - b₀) u k le_rfl (by omega)
    have h₂ := lex (R - b₀) (u + 1) k (by omega) le_rfl
    simp only [Set.mem_ofPred_eq, hj, aux_sym_5807]
    omega
  rw [top]
  by_cases hb : b₀ < 2 * R + 1
  swap
  · rw [aux_eq_zero_lem_915 (F.aux_iff_lem_468.2 (F.aux_eq_lem_8544 _)) (B := {k | x k = R - b₀ ∧ w k = u}) fun k _ hk => by
      have := abs_le.1 (hx k)
      have := hk.1
      omega]
    exact Submodule.zero_mem _
  have lt : ∀ b : Fin (2 * R + 1), Λ.q * b + ρ < 2 * d.R + 1 := fun b => by
    have := Nat.mul_le_mul_left Λ.q (Nat.le_of_lt_succ b.2)
    rw [hR]; nlinarith
  let aux_sym_9982 : Fin (2 * R + 1) → Fin (2 * d.R + 1) := fun b => ⟨_, lt b⟩
  have hf : ∀ b : Fin (2 * R + 1), s (aux_sym_9982 b) ∈ aux_sym_241 (F.E {k | (R : ℤ) - (b : ℕ) < x k ∨
      (R : ℤ) - (b : ℕ) = x k ∧ u + (if (b : ℕ) < b₀ then 1 else 0) ≤ w k}) := fun b => by
    refine aux_lem_11169 (aux_le_lem_7464 fun k hk => (lex _ _ k (by split_ifs <;> omega) (by split_ifs <;> omega)).1 ?_) (hs' (aux_sym_9982 b))
    have e : (aux_sym_9982 b : ℕ) < j ↔ (b : ℕ) < b₀ := by
      rw [hj, add_lt_add_iff_right]; exact Nat.mul_lt_mul_left Λ.q_pos
    simpa only [Set.mem_ofPred_eq, e, aux_sym_9982, aux_sym_5807, add_assoc] using hk
  rw [AuxNs4727.aux_eq_lem_2784] at hs
  have aux_sym_5952 := mem_of_matrix_det_lem_10 X (det _) hρ (m := 2 * R + 1) (by rw [hR]; nlinarith) hs aux_sym_9982 fun _ => rfl
  have h₁ := aux_lem_12392 (f := w) (n := u)
    ((sum_iff_lem_13 (x := x)).2 ⟨_, aux_sym_5952, fun b => aux_lem_11169 (aux_le_lem_7464 (by intro; tiles)) (hf b), rfl⟩)
    (Submodule.sum_mem _ fun b _ => aux_mem_lem_596 (hf b) (by split_ifs <;> tiles))
  have h₂ := aux_lem_12392 (f := -x) (n := -(R - b₀)) h₁ (by
    rw [map_sum]
    exact Submodule.sum_mem _ fun b _ => by rw [aux_eq_lem_9013]; exact aux_mem_lem_596 (hf b) (by split_ifs <;> tiles))
  rw [map_sum, map_sum, Finset.sum_eq_single ⟨b₀, hb⟩ (fun b _ hb' => ?_) (by simp), aux_eq_lem_9013, aux_eq_lem_9013] at h₂
  · rw [show j = aux_sym_9982 ⟨b₀, hb⟩ from Fin.ext hj]
    rwa [aux_eq_lem_11623 (F.aux_iff_lem_468.2 (F.aux_eq_lem_8544 _)) (B := _ ∩ _ ∩ _) (B' := {k | x k = R - b₀ ∧ w k = u})] at h₂
    tiles
  · have : (b : ℕ) ≠ b₀ := fun e => hb' (Fin.ext e)
    rw [aux_eq_lem_9013, aux_eq_lem_9013]
    exact aux_eq_zero_lem_915 (hf b) (by tiles)
end AuxStruct177
end aux_sym_4249.aux_sym_1256.AuxNs304
