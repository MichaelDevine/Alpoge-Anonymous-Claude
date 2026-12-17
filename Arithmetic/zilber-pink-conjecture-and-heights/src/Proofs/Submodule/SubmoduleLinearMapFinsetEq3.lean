import Proofs.Submodule.SubmoduleLinearMapTendstoEqZero

set_option autoImplicit false

noncomputable section
namespace aux_sym_6671.N.A
open Module Submodule
variable {G : Type} [LieRing G] [LieAlgebra ℝ G]
variable [FiniteDimensional ℝ G] {κ : G →ₗ[ℝ] G →ₗ[ℝ] ℝ} {θ : G →ₗ[ℝ] G} {y : G} {p : ∀ r, (Fin r → G) → Prop} {r : ℕ}
  {e : Fin r → G} {W : ℤ → Submodule ℝ G}

omit [FiniteDimensional ℝ G] in
theorem AuxStruct67.aux_eq_lem_13326 (C : AuxStruct67 κ θ) (i : Fin r) : θ (aux_sym_260 e (θ ∘ e) i) = -aux_sym_260 e (θ ∘ e) i := by
  rw [aux_sym_260, map_smul, C.lie, Function.comp_apply, C.sq, ← lie_skew, smul_neg]

theorem Or.aux_sym_53 (C : AuxStruct67 κ θ) (O : Or θ y e) (wt : ∀ (m : Fin r → ℝ) (x : G), x ≠ 0 →
    (∀ i, ⁅aux_sym_260 e (θ ∘ e) i, x⁆ = m i • x) → ∑ i, |m i| ≤ 2 ∧ ∀ i, ∃ k : ℤ, m i = k) : aux_sym_2504 e (θ ∘ e) :=
  ⟨O.aux_sym_2758, fun i j => (C.lie _ _).symm.trans (by rw [O.aux_sym_2758, map_zero]), O.aux_sym_2110, O.he,
    fun i => C.aux_eq_lem_9289 (C.aux_eq_lem_13326 i) (O.he i), fun i => C.aux_sym_5505 (C.aux_eq_lem_13326 i), wt⟩

omit [FiniteDimensional ℝ G] in
theorem Or.eq_of_finset_lem_243 (O : Or θ y e) (s : Finset (Fin r)) (j : Fin r) :
    ⁅aux_sym_2504.aux_sym_179 e (θ ∘ e) s, e j⁆ = (if j ∈ s then (2 : ℝ) else 0) • e j := by
  simpa using aux_sym_2504.aux_sym_5802 (fun i => O.aux_lem_193 i j) s

theorem Or.aux_sym_9805 (P : AuxNs5672 κ θ y p) (O : Or θ y e) (F : aux_sym_2504 e (θ ∘ e)) (s : Finset (Fin r)) :
    AuxNs2322 θ y (∑ i ∈ s, e i) (aux_sym_2504.aux_sym_179 e (θ ∘ e) s) := by
  have n : θ (aux_sym_2504.aux_sym_179 e (θ ∘ e) s) = -aux_sym_2504.aux_sym_179 e (θ ∘ e) s := by simp [aux_sym_2504.aux_sym_179, P.aux_eq_lem_13326]
  refine ⟨by simpa [-map_sum, aux_sym_2504.aux_sym_179] using (O.aux_sym_243 s 1 1).symm, ?_, ?_, fun c x h k => F.aux_sym_7269 h k⟩
  · rw [lie_sum, Finset.smul_sum]
    exact Finset.sum_congr rfl fun j h => by rw [O.eq_of_finset_lem_243, if_pos h]
  · have : y - (∑ i ∈ s, e i + θ (∑ i ∈ s, e i)) = y - ∑ j, (e j + θ (e j)) + ∑ j ∈ sᶜ, (e j + θ (e j)) := by
      rw [← Finset.sum_add_sum_compl s, map_sum, Finset.sum_add_distrib (s := s)]
      abel
    rw [this, lie_add, aux_sym_2504.aux_sym_5802 (m := 0) (by simpa [-lie_sub] using O.aux_sym_284 P), lie_sum, Finset.sum_eq_zero (s := sᶜ)
      fun j h => by rw [lie_add, P.aux_eq_lem_9289 n (O.eq_of_finset_lem_243 s j), O.eq_of_finset_lem_243, if_neg (Finset.mem_compl.1 h)]; simp]
    simp

theorem AuxNs2322.aux_sym_8728 {E w : G} (P : AuxNs5672 κ θ y p) (T : AuxNs2322 θ y E w) {a b c : G} (ha : a ∈ ev w 2) (hb : b ∈ ev w 2)
    (hc : c ∈ ev w 2) (x : G) : ⁅a, ⁅b, ⁅c, x⁆⁆⁆ = 0 :=
  aux_lem_7927 (S := ⊤) (P := LinearMap.ker (ad a * ad b * ad c)) (P.aux_sym_5505 (T.aux_sym_191 P)) (fun _ _ => trivial) (fun m x _ n h =>
    T.aux_sym_7269 _ _ (lt_abs.2 (.inl (by linarith [(abs_le.1 (le_of_not_gt fun k => n (T.aux_sym_7269 m x k h))).1])))
      (aux_eq_lem_4061 (aux_lem_16614.1 ha) (aux_eq_lem_4061 (aux_lem_16614.1 hb) (aux_eq_lem_4061 (aux_lem_16614.1 hc) h)))) mem_top

theorem aux_sym_2504.aux_sym_9019 {f : Fin r → G} (F : aux_sym_2504 e f) (s : Finset (Fin r)) {P : Submodule ℝ G}
    (h : ∀ (c : ℝ) (x : G), c * (c ^ 2 - 4) * (c ^ 2 - 1) = 0 → ⁅aux_sym_2504.aux_sym_179 e f s, x⁆ = c • x → x ∈ P) : ⊤ ≤ P :=
  F.aux_sym_294 (fun _ _ _ => trivial) fun m x _ n b => h _ x (by
    rcases aux_sym_16 (F.wt m x n b).1 (F.wt m x n b).2 with z | ⟨a, b, σ, τ, s1, s2, -, aux_sym_9858, -⟩
    · simp [z]
    · rw [aux_sym_9858]
      rcases s1 with rfl | rfl <;> rcases s2 with rfl | rfl | rfl <;> split_ifs <;> norm_num) (aux_sym_2504.aux_sym_5802 b s)

theorem aux_lem_9835 (C : AuxStruct67 κ θ) (F : aux_sym_6424 W) (D : Dual κ W) {H : G} {ψ : ℤ → ℝ} (h : ∀ b, ∀ x ∈ aux_sym_8744 W θ b, ⁅H, x⁆ = ψ b • x)
    (b : ℤ) : AuxNs3073 H (W b) := by
  obtain ⟨H', a1, a2, -⟩ := aux_eq_lem_5215 C F D
  refine fun _ m => aux_lem_7927 (P := (W b).comap (ad H)) (F.aux_sym_5505 a2) (F.aux_sym_5353 (F.aux_sym_6643 a2 (lie_self _)) b) (fun c x m n k => ?_) m
  obtain ⟨c, rfl, -⟩ := F.aux_sym_377 a2 n k
  exact (congrArg (· ∈ W b) (h c x (aux_lem_4982 C F a2 a1 k))).mpr (smul_mem _ _ m)

theorem aux_sym_5282 (P : AuxNs5672 κ θ y p) (F : aux_sym_6424 W) (D : Dual κ W) (v : G) : ∃ s ∈ W 0, ⁅y, v - s⁆ = 0 := by
  have : ⊤ ≤ W 0 ⊔ LinearMap.ker (ad y) := (aux_sym_6579 P.toAuxStruct67 F D).ge.trans (iSup_le fun b x h => by
    rcases le_total 0 b with k | k
    · exact mem_sup_left (F.anti k h.1)
    · exact mem_sup.2 ⟨-θ x, neg_mem (F.anti (neg_nonneg.2 k) h.2), x + θ x,
        P.aux_sym_5619 _ (by rw [map_add, P.sq, add_comm]), by abel⟩)
  obtain ⟨s, a, t, b, rfl⟩ := mem_sup.1 (this (mem_top (x := v)))
  exact ⟨s, a, by rwa [add_sub_cancel_left]⟩

theorem rel (C : AuxStruct67 κ θ) {S : Submodule ℝ G} (st : ∀ x ∈ S, θ x ∈ S) : ∃ q : G →ₗ[ℝ] G, (∀ x, q x = 0 ↔ x ∈ S) ∧
    ∀ θ, AuxStruct67 κ θ → (∀ x ∈ S, θ x ∈ S) → ∀ x, q (θ x) = θ (q x) ∧ aux_sym_6353 κ θ (q x) (q x) ≤ aux_sym_6353 κ θ x x := by
  let T := ⨅ u ∈ S, LinearMap.ker (κ u)
  have aux_sym_4469 : ∀ x, x ∈ T ↔ ∀ u ∈ S, κ u x = 0 := by simp [T]
  have h : IsCompl T S := ⟨disjoint_def.2 fun x a b => C.aux_eq_zero_lem_1274 (by rw [AuxStruct67.aux_sym_1750, ← C.iso, (aux_sym_4469 x).1 a _ (st x b), neg_zero]),
    codisjoint_iff_le_sup.2 fun x _ => by
      obtain ⟨r, a, b⟩ := C.proj S x
      refine mem_sup.2 ⟨x - r, (aux_sym_4469 _).2 fun u m => ?_, r, a, by abel⟩
      have := b _ (st u m)
      rwa [AuxStruct67.aux_sym_1750, C.iso, C.sq, neg_eq_zero] at this⟩
  obtain ⟨q, aux_sym_1323, aux_sym_1492⟩ : ∃ q : G →ₗ[ℝ] G, (∀ x ∈ T, q x = x) ∧ ∀ x ∈ S, q x = 0 :=
    ⟨LinearMap.ofIsCompl h T.subtype 0, fun x a => LinearMap.ofIsCompl_apply_left h ⟨x, a⟩,
      fun x a => LinearMap.ofIsCompl_apply_right h ⟨x, a⟩⟩
  refine ⟨q, fun x => ⟨fun z => ?_, aux_sym_1492 x⟩, fun θ C st x => ?_⟩ <;>
    obtain ⟨t, a, s, b, rfl⟩ := mem_sup.1 (h.sup_eq_top.ge (mem_top (x := x)))
  · rw [map_add, aux_sym_1323 t a, aux_sym_1492 s b, add_zero] at z
    rwa [z, zero_add]
  · have a' := (aux_sym_4469 (θ t)).2 fun u m => by rw [← C.iso]; exact (aux_sym_4469 t).1 a _ (st u m)
    have o : aux_sym_6353 κ θ s t = 0 := neg_eq_zero.2 ((aux_sym_4469 _).1 a' s b)
    simp [aux_sym_1323 t a, aux_sym_1492 s b, aux_sym_1323 _ a', aux_sym_1492 _ (st s b), C.aux_eq_lem_11920 t s, o, C.aux_sym_4426]

theorem aux_lem_3755 (C : AuxStruct67 κ θ) (F : aux_sym_6424 W) (D : Dual κ W) (fix : θ y = y) {q : G →ₗ[ℝ] G} (aux_sym_1323 : ∀ x, q (θ x) = θ (q x))
    (aux_sym_1492 : ∀ b, ∀ x ∈ W b, q x ∈ W b) (aux_sym_4257 : q y ∈ W 0) {ι : Type} {s : Finset ι} {b : ι → ℤ} {v : ι → G}
    (aux_sym_6589 : ∀ i, v i ∈ aux_sym_8744 W θ (b i)) (e : y = ∑ i ∈ s, v i) {i : ι} (m : i ∈ s) (n : b i ≠ 0)
    (u : ∀ j ∈ s, j ≠ i → b j ≠ b i) : q (v i) = 0 := by
  have g : ∀ i, q (v i) ∈ aux_sym_8744 W θ (b i) := fun i => ⟨aux_sym_1492 _ _ (aux_sym_6589 i).1, mem_comap.2 (aux_sym_1323 _ ▸ aux_sym_1492 _ _ (aux_sym_6589 i).2)⟩
  have k := aux_eq_zero_lem_138 C F D (g i) (c := 0) ⟨aux_sym_4257, mem_comap.2 (by rwa [← aux_sym_1323, fix])⟩ n.symm
  rw [e, map_sum, map_sum, Finset.sum_eq_single_of_mem i m fun j a c => aux_eq_zero_lem_138 C F D (g i) (g j) (u j a c)] at k
  exact C.aux_eq_zero_lem_1274 k

end aux_sym_6671.N.A
