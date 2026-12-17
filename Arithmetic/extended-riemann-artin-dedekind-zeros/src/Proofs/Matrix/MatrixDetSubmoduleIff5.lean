module
public import Proofs.Matrix.MatrixDetSubmodule33
@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs304
open aux_sym_10020 aux_sym_10033
variable {K : Type} [Field K] {M : aux_sym_3844.{0} K} {I : Type} [Fintype I]
theorem aux_iff_lem_381 {J : Type} [Fintype J] {A : J → M.Sub Unit} {s : J → M.W} :
    s ∈ (aux_sym_3244 A).1 ↔ ∀ j, s j ∈ aux_sym_241 (A j) :=
  aux_iff_lem_857 A s
theorem aux_iff_lem_976 {n : ℕ} (j : Fin n) {S : M.Sub (Fin n)} {y : M.W} :
    y ∈ aux_sym_241 (S.map (aux_sym_271 K n j)) ↔ ∃ s ∈ S.1, s j = y := by
  refine exists_congr fun s => and_congr_right fun _ => ?_
  refine ⟨fun h => (by simpa [aux_sym_9294, aux_sym_271, Fin.val_inj] using congrFun h ()), fun h => ?_⟩
  funext u
  simpa [aux_sym_9294, aux_sym_271, Fin.val_inj] using h
theorem of_matrix_lem_143 (X : AuxNs4727 M) {u : M.toAuxStruct26.subalgebraDef_25} (hu : u * u = u) (hX : ∀ e, (X.b e).AuxNs99 u.1)
    (γ : Matrix (Fin 2) (Fin 2) K) (q : ℕ) : (X.aux_sym_3864 γ q).AuxNs99 u.1 := by
  have := hu
  have h : X.aux_sym_3864 γ q ≤ AuxStruct26.Sub.linearMapComapDef_2 u (X.aux_sym_3864 γ q) := by
    refine iSup_le fun e => (AuxStruct26.Sub.aux_lem_23800 u).le_iff_le.1 ?_
    rw [AuxStruct26.Sub.eq_of_matrix_lem_313]
    refine le_trans (AuxStruct26.Sub.aux_iff_lem_16.2 fun y hy => ?_)
      (le_iSup (fun e => ((X.b e).aux_sym_254 (matrixDef_277 γ e)).map (trunc K q e)) e)
    obtain ⟨z, hz, rfl⟩ := AuxStruct26.Sub.aux_sym_206.1 hy
    obtain ⟨w, hw, rfl⟩ := AuxStruct26.Sub.aux_iff_lem_152.1 hz
    refine AuxStruct26.Sub.aux_sym_206.2 ⟨fun i => u.1 (w i), ?_, rfl⟩
    show aux_sym_47 M.W _ (fun i => u.1 (w i)) ∈ (X.b e).1
    rw [AuxStruct26.eq_of_matrix_lem_516]
    exact hX e _ hw
  exact fun x hx => h hx
theorem mem_of_matrix_det_lem_10 (X : AuxNs4727 M) {γ : Matrix (Fin 2) (Fin 2) K} (hγ : γ.det ≠ 0) {r ρ n m : ℕ} (hρ : ρ
    < r)
    (hm : r * m + ρ < n + r) {s : Fin n → M.W} (hs : s ∈ (AuxStruct302.pull r (X.aux_sym_3864 γ) n).1) (aux_sym_9982 : Fin m →
        Fin n)
    (hix : ∀ b, (aux_sym_9982 b : ℕ) = r * b + ρ) : (fun b => s (aux_sym_9982 b)) ∈ (X.aux_sym_3864 γ m).1 := by
  have hm' : m ≤ (n + r - 1 - ρ) / r := (Nat.le_div_iff_mul_le (by omega)).2
    (by rw [mul_comm]; omega)
  have hs' := (iInf_le (fun ρ' : Fin r => (X.aux_sym_3864 γ _).aux_sym_254 (aux_sym_357 K r ρ' n)) ⟨ρ, hρ⟩) hs
  rw [← X.aux_eq_lem_2829 hγ hm']
  refine ⟨_, hs', funext fun b => ?_⟩
  have hb : (b : ℕ) < (n + r - 1 - ρ) / r := lt_of_lt_of_le b.2 hm'
  rw [aux_sym_9294, Finset.sum_eq_single ⟨b, hb⟩ (fun j _ hj => by
      rw [show trunc K m _ b j = 0 from ite_eq_right fun h => hj (Fin.ext h.symm), zero_smul]) (by
          simp),
    show trunc K m _ b ⟨b, hb⟩ = 1 from ite_eq_left rfl, one_smul, aux_sym_9294,
    Finset.sum_eq_single (aux_sym_9982 b) (fun i _ hi => by
      rw [show aux_sym_357 K r ρ n ⟨b, hb⟩ i = 0 from ite_eq_right fun h => hi (Fin.ext (h.trans (hix
          b).symm)), zero_smul])
      (by simp),
    show aux_sym_357 K r ρ n ⟨b, hb⟩ (aux_sym_9982 b) = 1 from ite_eq_left (hix b), one_smul]
theorem aux_iff_lem_239 {r a u x w : ℤ} (hu : 0 ≤ u) (hu' : u ≤ r) (hw : 0 ≤ w) (hw' : w < r) :
    r * a + u ≤ r * x + w ↔ a < x ∨ a = x ∧ u ≤ w := by
  constructor
  · intro h
    rcases lt_trichotomy a x with hax | rfl | hax
    · exact Or.inl hax
    · exact Or.inr ⟨rfl, by linarith⟩
    · nlinarith [mul_le_mul_of_nonneg_left (show x + 1 ≤ a by omega) (show 0 ≤ r by omega)]
  · rintro (hax | ⟨rfl, h⟩)
    · nlinarith [mul_le_mul_of_nonneg_left (show a + 1 ≤ x by omega) (show 0 ≤ r by omega)]
    · linarith
namespace AuxStruct177
variable {F : AuxStruct177 M I} {x : I → ℤ}
theorem aux_sym_96.aux_iff_lem_1234 {c : aux_sym_10033.AuxNs66 M} {f : I → ℤ} (hc : F.aux_sym_96 c f) (X : AuxNs4727 M) (γ : Matrix (Fin 2)
    (Fin 2) K)
    (j : Fin (2 * c.R + 1)) {y : M.W} : y ∈ aux_sym_241 (X.aux_decl_164 γ c.z c.R j ⊓ c.z'.step (j - c.R)) ↔
      ∃ s ∈ (X.aux_sym_3864 γ (2 * c.R + 1)).1, (∀ i : Fin (2 * c.R + 1),
        s i ∈ aux_sym_241 (F.E {k | (c.R : ℤ) - (i : ℕ) + (if (i : ℕ) < j then 1 else 0) ≤ f k})) ∧
        F.p {k | f k = c.R - (j : ℕ)} (s j) = y := by
  have hA : ∀ i : Fin (2 * c.R + 1), c.z.step ((c.R : ℝ) - (i : ℕ) + if (i : ℕ) < (j : ℕ) then 1
      else 0) =
      F.E {k | (c.R : ℤ) - (i : ℕ) + (if (i : ℕ) < j then 1 else 0) ≤ f k} := fun i => by
    rw [← hc.aux_sym_302]; congr 1; split_ifs <;> push_cast <;> ring
  have hB : c.z.step ((c.R : ℝ) - (j : ℕ) + 1) = F.E {k | (c.R : ℤ) - (j : ℕ) + 1 ≤ f k} := by
    rw [← hc.aux_sym_302]; congr 1; push_cast; ring
  have hC : c.z'.step ((j : ℕ) - (c.R : ℝ)) = F.E {k | f k ≤ (c.R : ℤ) - (j : ℕ)} := by
    rw [← hc.aux_sym_10834]; congr 1; push_cast; ring
  simp only [AuxNs4727.aux_decl_164, hA, hB, hC, aux_iff_lem_830, aux_iff_lem_143]
  constructor
  · rintro ⟨⟨u, hu, v, aux_sym_6589, rfl⟩, hy⟩
    obtain ⟨s, ⟨h_step_19081, h_step_33768⟩, rfl⟩ := (aux_iff_lem_976 j).1 hu
    have hs := aux_iff_lem_381.1 h_step_33768
    have hsj := hs j
    simp only [lt_self_iff_false, ite_false, add_zero] at hsj
    have h1 : s j + v ∈ aux_sym_241 (F.E ({k | (c.R : ℤ) - (j : ℕ) ≤ f k} ∩ {k | f k ≤ (c.R : ℤ) - (j : ℕ)}))
        := by
      rw [F.aux_eq_lem_12482]
      exact ⟨Submodule.add_mem _ hsj (aux_lem_11169 (F.aux_le_lem_7464 (by intro k hk; tiles)) aux_sym_6589), hy⟩
    refine ⟨s, h_step_19081, hs, ?_⟩
    rw [← F.aux_eq_lem_16113 h1 (B := {k | f k = c.R - (j : ℕ)}) (by tiles), map_add, F.aux_eq_zero_lem_915 aux_sym_6589 (by
        tiles),
      add_zero]
  · rintro ⟨s, h_step_19081, hs, rfl⟩
    have hsj := hs j
    simp only [lt_self_iff_false, ite_false, add_zero] at hsj
    refine ⟨⟨s j, (aux_iff_lem_976 j).2 ⟨s, ⟨h_step_19081, aux_iff_lem_381.2 hs⟩, rfl⟩, _, ?_, add_sub_cancel _
        _⟩,
      aux_lem_11169 (F.aux_le_lem_7464 (by intro k hk; tiles)) (F.aux_sym_8811 _ _)⟩
    refine F.aux_mem_lem_480 (Submodule.sub_mem _ (aux_lem_11169 (F.aux_le_lem_7464 (by intro k hk; tiles))
        (F.aux_sym_8811 _ _)) hsj)
      (B := {k | f k = c.R - (j : ℕ)}) ?_ (by tiles)
    simp only [map_sub, F.aux_eq_lem_9013, Set.inter_self, sub_self]
variable (F x) in
def auxDef_5009 (R : ℕ) (J : M.Sub (Fin (2 * R + 1))) : M.Sub Unit :=
  (((J ⊓ aux_sym_3244 fun i : Fin (2 * R + 1) => F.E {k | (R : ℤ) - (i : ℕ) ≤ x k}) ⊔
    aux_sym_3244 fun i : Fin (2 * R + 1) => F.E {k | (R : ℤ) - (i : ℕ) < x k}) ⊓
    aux_sym_3244 fun i : Fin (2 * R + 1) => F.E {k | x k ≤ (R : ℤ) - (i : ℕ)}).map fun _ _ => 1
theorem sum_iff_lem_13 {R : ℕ} {J : M.Sub (Fin (2 * R + 1))} {y : M.W} : y ∈ aux_sym_241 (F.auxDef_5009 x R J) ↔
    ∃ s ∈ J.1, (∀ i : Fin (2 * R + 1), s i ∈ aux_sym_241 (F.E {k | (R : ℤ) - (i : ℕ) ≤ x k})) ∧
      ∑ i : Fin (2 * R + 1), F.p {k | x k = R - (i : ℕ)} (s i) = y := by
  have aux_sym_5112 : ∀ (t : Fin (2 * R + 1) → M.W) u,
      aux_sym_47 M.W (fun _ _ => (1 : K) : Matrix Unit (Fin (2 * R + 1)) K) t u = ∑ i, t i :=
    fun t u => (aux_sym_9294 _ t u).trans (by simp)
  constructor
  · intro hw
    obtain ⟨t, ⟨ht, aux_sym_393⟩, e⟩ := AuxStruct26.Sub.aux_sym_206.1 hw
    obtain ⟨a, ⟨haJ, h_step_11217⟩, b, hb, rfl⟩ := AuxStruct26.Sub.aux_iff_lem_4.1 ht
    have ha := aux_iff_lem_381.1 h_step_11217
    have hb' := aux_iff_lem_381.1 hb
    have h3 := aux_iff_lem_381.1 aux_sym_393
    refine ⟨a, haJ, ha, (Finset.sum_congr rfl fun i _ => ?_).trans ((aux_sym_5112 _ ()).symm.trans (congrFun
        e ()))⟩
    have aux_sym_6026 : F.p {k | x k = R - (i : ℕ)} (b i) = 0 := F.aux_eq_zero_lem_915 (hb' i) (by tiles)
    have h1 : (a + b) i ∈ aux_sym_241 (F.E ({k | (R : ℤ) - (i : ℕ) ≤ x k} ∩ {k | x k ≤ (R : ℤ) - (i : ℕ)}))
        := by
      rw [F.aux_eq_lem_12482]
      exact ⟨Submodule.add_mem _ (ha i) (aux_lem_11169 (F.aux_le_lem_7464 (by intro k hk; tiles)) (hb' i)), h3 i⟩
    rw [← F.aux_eq_lem_16113 h1 (B := {k | x k = R - (i : ℕ)}) (by tiles), Pi.add_apply, map_add, aux_sym_6026,
        add_zero]
  · rintro ⟨s, h_step_19081, hs, rfl⟩
    have hq : ∀ i : Fin (2 * R + 1), F.p {k | x k = R - (i : ℕ)} (s i) ∈ aux_sym_241 (F.E {k | (R : ℤ) - (i :
        ℕ) ≤ x k}) :=
      fun i => aux_lem_11169 (F.aux_le_lem_7464 (by intro k hk; tiles)) (F.aux_sym_8811 _ _)
    refine AuxStruct26.Sub.aux_sym_206.2 ⟨fun i => F.p {k | x k = R - (i : ℕ)} (s i), ⟨AuxStruct26.Sub.aux_iff_lem_4.2 ⟨s, ⟨h_step_19081,
      aux_iff_lem_381.2 hs⟩, _, aux_iff_lem_381.2 fun i => ?_, add_sub_cancel s _⟩, aux_iff_lem_381.2 fun i =>
        aux_lem_11169 (F.aux_le_lem_7464 (by intro k hk; tiles)) (F.aux_sym_8811 _ _)⟩, funext fun u => aux_sym_5112 _ u⟩
    refine F.aux_mem_lem_480 (Submodule.sub_mem _ (hq i) (hs i)) (B := {k | x k = R - (i : ℕ)})
        ?_ (by tiles)
    simp only [map_sub, F.aux_eq_lem_9013, Set.inter_self, sub_self]
theorem aux_lem_22199 {R : ℕ} {J : M.Sub (Fin (2 * R + 1))} {h : I → ℤ} (aux_sym_5952 : ∀ m, J.AuxNs99 (F.p {k | h
    k = m})) :
    F.aux_sym_5188 h (F.auxDef_5009 x R J) := by
  intro m w hw
  obtain ⟨s, h_step_19081, hs, rfl⟩ := sum_iff_lem_13.1 hw
  refine sum_iff_lem_13.2 ⟨fun i => F.p {k | h k = m} (s i), aux_sym_5952 m s h_step_19081, fun i => F.aux_mem_lem_596 (hs i) (by
      tiles), ?_⟩
  simp only [map_sum, F.aux_eq_lem_9013, Set.inter_comm]
theorem le_of_matrix_det_lem_15 {R : ℕ} (hx : ∀ k, |x k| ≤ R) (X : AuxNs4727 M) {γ : Matrix (Fin 2) (Fin 2) K} (hγ :
    γ.det ≠ 0) :
    val (F.auxDef_5009 x R (X.aux_sym_3864 γ _)) ≤ X.aux_sym_332 := by
  obtain ⟨c, hR, hc⟩ := F.aux_lem_93 hx
  subst hR
  rw [← F.aux_eq_lem_15811 (-x)]
  refine (AuxStruct315.aux_sym_5520 (F.aux_sym_963 fun n z hz hz' => ?_)).trans (AuxNs4727.aux_eq_lem_5322 hγ X c).le
  obtain ⟨s, h_step_19081, hs, rfl⟩ := sum_iff_lem_13.1 hz
  by_cases hn : -(c.R : ℤ) ≤ n ∧ n ≤ c.R
  swap
  · rw [Set.eq_empty_of_forall_notMem (s := {k | (-x) k = n}) fun k hk => hn ?_, F.aux_eq_zero_lem_1987]
    · exact Submodule.zero_mem _
    · have := abs_le.1 (hx k); simp only [Set.mem_ofPred_eq, Pi.neg_apply] at hk; omega
  set j : Fin (2 * c.R + 1) := ⟨(c.R + n).toNat, by omega⟩ with h_step_49728
  have hj : ((j : ℕ) : ℤ) = c.R + n := by simp only [h_step_49728]; omega
  have comp : ∀ (i : Fin (2 * c.R + 1)) (A : Set I), (∀ k ∈ A, x k = c.R - (i : ℕ)) →
      F.p A (∑ i' : Fin (2 * c.R + 1), F.p {k | x k = c.R - (i' : ℕ)} (s i')) = F.p A (s i) := by
    intro i A hA
    rw [map_sum, Finset.sum_eq_single i (fun i' _ hi' => F.aux_eq_zero_lem_915 (F.aux_sym_8811 _ _) fun k hk hk' =>
        hi' (Fin.ext (by have := hA k hk'; simp only [Set.mem_ofPred_eq] at hk; omega))) (by simp),
            F.aux_eq_lem_9013]
    exact F.aux_eq_lem_11623 (F.aux_iff_lem_468.2 (F.aux_eq_lem_8544 _)) fun k _ => ⟨fun h => h.1, fun h => ⟨h, hA k h⟩⟩
  rw [comp j _ fun k hk => by simp only [Set.mem_ofPred_eq, Pi.neg_apply] at hk; omega]
  rw [F.aux_eq_lem_11623 (F.aux_iff_lem_468.2 (F.aux_eq_lem_8544 (s j))) (B' := {k | x k = c.R - (j : ℕ)}) fun k _ => by
    simp only [Set.mem_ofPred_eq, Pi.neg_apply]; omega]
  refine aux_lem_11169 (le_iSup (fun j : Fin (2 * c.R + 1) => X.aux_decl_164 γ c.z c.R j ⊓ c.z'.step (j - c.R)) j)
    ((hc.aux_iff_lem_1234 X γ j).2 ⟨s, h_step_19081, fun i => ?_, rfl⟩)
  split_ifs with hij
  · have h0 : F.p {k | x k = c.R - (i : ℕ)}
        (∑ i' : Fin (2 * c.R + 1), F.p {k | x k = c.R - (i' : ℕ)} (s i')) = 0 :=
      F.aux_eq_zero_lem_915 hz' fun k hk hk' => by
        simp only [Set.mem_ofPred_eq, Pi.neg_apply] at hk hk'; omega
    rw [comp i {k | x k = c.R - (i : ℕ)} fun k hk => hk] at h0
    exact F.aux_mem_lem_480 (hs i) h0 (by tiles)
  · simpa using hs i
theorem aux_lem_19983 {R : ℕ} (hx : ∀ k, |x k| ≤ R) (X : AuxNs4727 M) (Λ : AuxNs1460 K) (s₀ : OnePoint K)
    {w : I → ℤ} (hw : ∀ k, 0 ≤ w k ∧ w k < Λ.q) {c : aux_sym_10033.AuxNs66 M}
    (hc : F.aux_sym_96 c fun k => Λ.q * x k + w k) :
    (X.pull Λ).auxDef_6872 (aux_sym_439 s₀) c =
      F.aux_sym_8744 (-x) (F.aux_sym_8744 w (F.auxDef_5009 x R (X.aux_sym_3864 (aux_sym_439 (Λ.up 1 s₀)) _))) := by
  have hq := Λ.q_pos
  have aux_sym_6395 : ∀ t : OnePoint K, (aux_sym_439 t).det ≠ 0 := fun t => by
    rw [det_eq_lem_43]; exact one_ne_zero
  have hy : ∀ k, |Λ.q * x k + w k| ≤ ((Λ.q * R + (Λ.q - 1) : ℕ) : ℤ) := fun k => by
    have h1 := abs_le.1 (hx k)
    have h2 := hw k
    have h3 : (Λ.q : ℤ) * -R ≤ Λ.q * x k := mul_le_mul_of_nonneg_left h1.1 (by positivity)
    have h4 : (Λ.q : ℤ) * x k ≤ Λ.q * R := mul_le_mul_of_nonneg_left h1.2 (by positivity)
    rw [abs_le]; push_cast [Nat.cast_sub (show 1 ≤ Λ.q from hq)]; constructor <;> nlinarith
  obtain ⟨c', hR', hc'⟩ := F.aux_lem_93 hy
  obtain ⟨hz, hz'⟩ := hc.eq hc'
  rw [← AuxNs4727.aux_eq_lem_9110 (aux_sym_6395 s₀) (X.pull Λ) c (aux_sym_6395 s₀) (a := 1) (by simp) c' 0 (by rw [hz,
      Int.cast_zero, aux_sym_6440.aux_eq_lem_6083])
    (by rw [hz', Int.cast_zero, neg_zero, aux_sym_6440.aux_eq_lem_6083])]
  refine AuxStruct315.aux_eq_lem_1841 ?_ ?_
  swap
  · rw [F.aux_eq_lem_15811, F.aux_eq_lem_15811]
    refine (le_of_matrix_det_lem_15 hx X (aux_sym_6395 _)).trans (le_of_eq ?_)
    rw [← (AuxNs4727.aux_lem_3952 X Λ).1]
    exact (AuxNs4727.aux_eq_lem_5322 (aux_sym_6395 s₀) (X.pull Λ) c').symm
  refine iSup_le fun j => aux_le_lem_9455 fun v aux_sym_6589 => ?_
  obtain ⟨s, h_step_19081, hs, rfl⟩ := (hc'.aux_iff_lem_1234 (X.pull Λ) (aux_sym_439 s₀) j).1 aux_sym_6589
  rw [AuxNs4727.aux_eq_lem_2784] at h_step_19081
  have h_step_51452 : ((c'.R : ℕ) : ℤ) = Λ.q * R + Λ.q - 1 := by
    rw [hR']; push_cast [Nat.cast_sub (show 1 ≤ Λ.q from hq)]; ring
  obtain ⟨aux_sym_3389, ρ', h_step_39170, hj⟩ : ∃ aux_sym_3389 ρ', ρ' < Λ.q ∧ (j : ℕ) = Λ.q * aux_sym_3389 + ρ' :=
    ⟨_, _, Nat.mod_lt _ hq, (Nat.div_add_mod _ _).symm⟩
  have aux_sym_5190 : ∀ k, (Λ.q : ℤ) * x k + w k = (c'.R : ℤ) - (j : ℕ) ↔
      x k = R - aux_sym_3389 ∧ w k = Λ.q - 1 - ρ' := by
    intro k
    have e : (c'.R : ℤ) - (j : ℕ) = Λ.q * ((R : ℤ) - aux_sym_3389) + (Λ.q - 1 - ρ') := by
      rw [h_step_51452, hj]; push_cast; ring
    rw [e]
    have h1 := aux_iff_lem_239 (r := Λ.q) (a := (R : ℤ) - aux_sym_3389) (u := Λ.q - 1 - ρ') (x := x k) (w := w k)
      (by omega) (by omega) (hw k).1 (hw k).2
    have h2 := aux_iff_lem_239 (r := Λ.q) (a := x k) (u := w k) (x := (R : ℤ) - aux_sym_3389) (w := Λ.q - 1 - ρ')
      (hw k).1 (hw k).2.le (by omega) (by omega)
    constructor
    · intro h; have := h1.1 h.symm.le; have := h2.1 h.le; omega
    · rintro ⟨h, h'⟩; rw [h, h']
  by_cases hb : aux_sym_3389 < 2 * R + 1
  swap
  · rw [F.aux_eq_zero_lem_915 (F.aux_iff_lem_468.2 (F.aux_eq_lem_8544 (s j))) fun k _ hk => ?_]
    · exact Submodule.zero_mem _
    · have := (aux_sym_5190 k).1 hk; have := abs_le.1 (hx k); omega
  let aux_sym_9982 : Fin (2 * R + 1) → Fin (2 * c'.R + 1) := fun b => ⟨Λ.q * b + ρ', by
    have hb' : ((b : ℕ) : ℤ) ≤ 2 * R := by omega
    have h1 : ((Λ.q * b + ρ' : ℕ) : ℤ) < 2 * (c'.R : ℤ) + 1 := by
      have h0 : (0 : ℤ) ≤ Λ.q := by positivity
      push_cast; rw [h_step_51452]; nlinarith [mul_le_mul_of_nonneg_left hb' h0]
    exact_mod_cast h1⟩
  have hix : ∀ b, ((aux_sym_9982 b : Fin _) : ℕ) = Λ.q * b + ρ' := fun b => rfl
  have hlt : ∀ b : Fin (2 * R + 1), (aux_sym_9982 b : ℕ) < (j : ℕ) ↔ (b : ℕ) < aux_sym_3389 := fun b => by
    rw [hix, hj]; constructor <;> intro h <;> nlinarith
  have ht := mem_of_matrix_det_lem_10 X (aux_sym_6395 _) h_step_39170 (m := 2 * R + 1) (by
    have h1 : ((Λ.q * (2 * R + 1) + ρ' : ℕ) : ℤ) < (2 * c'.R + 1 : ℕ) + Λ.q := by
      push_cast; rw [h_step_51452]; nlinarith
    exact_mod_cast h1) h_step_19081 aux_sym_9982 hix
  have aux_sym_2084 : ∀ (b : Fin (2 * R + 1)) k, k ∈ {k | (c'.R : ℤ) - ((aux_sym_9982 b : ℕ) : ℤ) +
      (if (aux_sym_9982 b : ℕ) < (j : ℕ) then 1 else 0) ≤ Λ.q * x k + w k} →
      (R : ℤ) - (b : ℕ) ≤ x k ∧
        (x k = R - (b : ℕ) → (Λ.q - 1 - ρ' : ℤ) + (if (b : ℕ) < aux_sym_3389 then 1 else 0) ≤ w k) := by
    intro b k hk
    simp only [Set.mem_ofPred_eq, hlt] at hk
    have e : (c'.R : ℤ) - ((aux_sym_9982 b : ℕ) : ℤ) = Λ.q * ((R : ℤ) - (b : ℕ)) + (Λ.q - 1 - ρ') := by
      rw [h_step_51452, hix]; push_cast; ring
    rw [e, add_assoc] at hk
    have hwk := hw k
    split_ifs at hk ⊢
    · have := (aux_iff_lem_239 (r := Λ.q) (a := (R : ℤ) - (b : ℕ)) (u := Λ.q - 1 - ρ' + 1)
        (x := x k) (w := w k) (by omega) (by omega) hwk.1 hwk.2).1 hk
      omega
    · have := (aux_iff_lem_239 (r := Λ.q) (a := (R : ℤ) - (b : ℕ)) (u := Λ.q - 1 - ρ' + 0)
        (x := x k) (w := w k) (by omega) (by omega) hwk.1 hwk.2).1 hk
      omega
  set u := ∑ b : Fin (2 * R + 1), F.p {k | x k = R - (b : ℕ)} (s (aux_sym_9982 b)) with h_step_24134
  have hu : u ∈ aux_sym_241 (F.auxDef_5009 x R (X.aux_sym_3864 (aux_sym_439 (Λ.up 1 s₀)) (2 * R + 1))) :=
    sum_iff_lem_13.2 ⟨fun b => s (aux_sym_9982 b), ht, fun b => aux_lem_11169 (F.aux_le_lem_7464 fun k hk => (aux_sym_2084 b k hk).1)
      (hs (aux_sym_9982 b)), rfl⟩
  have hu1 : u ∈ aux_sym_241 (F.E {k | (Λ.q - 1 - ρ' : ℤ) ≤ w k}) :=
    Submodule.sum_mem _ fun b _ => F.aux_mem_lem_596 (hs (aux_sym_9982 b)) fun k hk hk' => by
      have := (aux_sym_2084 b k hk).2 hk'
      simp only [Set.mem_ofPred_eq]
      split_ifs at this <;> omega
  have hu2 : F.p {k | w k = Λ.q - 1 - ρ'} u ∈ aux_sym_241 (F.E {k | -((R : ℤ) - aux_sym_3389) ≤ (-x) k}) := by
    rw [h_step_24134, map_sum]
    refine Submodule.sum_mem _ fun b _ => ?_
    rw [F.aux_eq_lem_9013]
    refine F.aux_mem_lem_596 (hs (aux_sym_9982 b)) fun k hk hk' => ?_
    obtain ⟨h1, h2⟩ := hk'
    have := (aux_sym_2084 b k hk).2 h2
    simp only [Set.mem_ofPred_eq, Pi.neg_apply] at h1 h2 ⊢
    split_ifs at this <;> omega
  have hfin := aux_lem_12392 (f := -x) (n := -((R : ℤ) - aux_sym_3389)) 
    (aux_lem_12392 (f := w) (n := Λ.q - 1 - ρ') hu hu1) hu2
  convert hfin using 1
  rw [h_step_24134, map_sum, map_sum, Finset.sum_eq_single ⟨aux_sym_3389, hb⟩ (fun b _ hb' => ?_) (by simp)]
  · rw [F.aux_eq_lem_9013, F.aux_eq_lem_9013, show aux_sym_9982 ⟨aux_sym_3389, hb⟩ = j from Fin.ext (by rw [hix]; exact hj.symm)]
    refine F.aux_eq_lem_11623 (F.aux_iff_lem_468.2 (F.aux_eq_lem_8544 _)) fun k _ => ?_
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Pi.neg_apply]
    rw [aux_sym_5190 k]
    constructor <;> intro h <;> omega
  · rw [F.aux_eq_lem_9013, F.aux_eq_lem_9013, F.aux_eq_zero_lem_915 (F.aux_iff_lem_468.2 (F.aux_eq_lem_8544 _)) fun k _ hk => ?_]
    obtain ⟨⟨h1, -⟩, h3⟩ := hk
    simp only [Set.mem_ofPred_eq, Pi.neg_apply] at h1 h3
    exact hb' (Fin.ext (by simp only; omega))
end AuxStruct177
end aux_sym_4249.aux_sym_1256.AuxNs304
