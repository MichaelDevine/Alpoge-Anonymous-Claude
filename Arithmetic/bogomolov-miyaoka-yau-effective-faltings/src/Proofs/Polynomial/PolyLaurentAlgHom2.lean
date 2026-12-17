import Proofs.Submodule.SubmoduleAlgHomSubringEq

namespace aux_sym_5167.AuxNs99.AuxNs4949
open aux_sym_6463.V Polynomial WithZero
open scoped Classical LaurentSeries

namespace PolyLaurentNs
variable {K L : Type} [Field K] [Field L] [Algebra K L]

theorem of_alg_hom_lem_177 {A : Type} [CommRing A] [Algebra K A] (J : L →ₐ[K] A) {n : ℕ} {u : L} {c : Fin n → K}
    {q : Fin n → Fin n → Fin n → K} {w : Fin n → L} (h : AuxNs3886 u c q w) : AuxNs3886 (J u) c q fun i => J (w i) :=
  fun i => by simpa only [map_add, map_mul, map_sum, map_smul, AlgHom.commutes] using congrArg J (h i)

theorem aux_mem_lem_32 {u : L} {G : Finset L} (c : L → K[X]) :
    ∑ g ∈ G, aeval u (c g) * g ∈ gen (⊤ : Subring K) ((insert u G : Finset L) : Set L) := by
  refine Subring.sum_mem _ fun g hg => Subring.mul_mem _ ?_ (aux_sym_6336 (by simp [hg]))
  rw [aeval_eq_sum_range]
  refine Subring.sum_mem _ fun i _ => ?_
  rw [Algebra.smul_def]
  exact Subring.mul_mem _ (alg_hom_mem_of_subring_lem trivial) (Subring.pow_mem _ (aux_sym_6336 (by simp)) _)

theorem aux_lem_6967 [IsAlgClosed K] [aux_sym_6047 K L] {x : aux_sym_360 K L} {u z : L} (hu : x.aux_sym_61 u = 1) (hz : x.1 z ≤ 1) :
    ∃ (n : ℕ) (w : Fin n → L) (q : Fin n → Fin n → Fin n → K), z ∈ Set.range w ∧ (∀ i, x.1 (w i) ≤ 1) ∧
      AuxNs3886 u (fun i => x.ev (w i)) q w := by
  have u0 : u ≠ 0 := fun e => by simp [e, aux_sym_360.aux_sym_61] at hu
  have aux_sym_6921 : x.1 u = exp (-1) := by rw [x.aux_eq_lem_12141 u0, hu]
  have u1 : x.1 u ≤ 1 := ((x.aux_lem_281 u0).1 (by omega)).le
  obtain ⟨G, hG⟩ := poly_finset_le_lem_5 (aux_lem_5289 x hu) (aux_lem_27349 x hu)
  obtain ⟨g1, g2⟩ := hG x u1
  refine (SubmoduleAlgHomNs2.aux_sym_2690 (x := x) (R := ⊤) (O := x.1.integer) u0
    (fun y hy => ⟨hy, trivial⟩) (fun y hy => ?_) (insert u G) (aux_lem_7105.2 ⟨fun a _ => alg_hom_le_lem_19 x a, fun y hy => ?_⟩)
    (fun y hy => ?_) {z} (fun y hy => by rw [Finset.mem_singleton.1 hy]; exact hz)).imp
      fun n ⟨w, q, a, b, _, c⟩ => ⟨w, q, a (by simp), b, c⟩
  · have e : x.1 (aux_sym_2999 x y) < 1 := x.aux_lem_12156 hy
    change x.1 (aux_sym_2999 x y / u) ≤ 1
    rcases eq_or_ne (aux_sym_2999 x y) 0 with e0 | e0
    · simp [e0]
    · have := (x.aux_lem_281 e0).2 e
      rw [map_div₀, aux_sym_6921, x.aux_eq_lem_12141 e0, ← exp_sub, ← exp_zero, exp_le_exp]
      omega
  · rcases Finset.mem_insert.1 hy with rfl | hy
    exacts [u1, g1 y hy]
  · obtain ⟨c, c', a, b⟩ := g2 y hy
    refine ⟨_, aux_mem_lem_32 c', fun e => by simp [e] at a, ?_, ?_⟩
    · change x.1 _ ≤ 1
      rw [map_inv₀, a, inv_one]
    · rw [mul_comm, b]; exact aux_mem_lem_32 c

end PolyLaurentNs

theorem aux_lem_21794 (h : AuxStruct201) : AuxNs4949.auxDef_10291 := by
  intro K L _ _ _ _ _ _ x u J aux_sym_5952 z
  obtain ⟨e1, e2⟩ := h.fld_1796 K L x u
  have hu := e1.2 ⟨J, aux_sym_5952⟩
  have e := e2 J aux_sym_5952
  have hz : x.1 (z * u ^ log (x.1 z)) ≤ exp 0 := ((e _).1 0).2 fun l hl => by
    rw [← sub_add_cancel l (log (x.1 z)), (e z).2.2]
    exact ((e z).1 (log (x.1 z))).1 (le_exp_of_log_le le_rfl) _ (by omega)
  obtain ⟨n, w, q, ⟨i, hi⟩, b, c⟩ := PolyLaurentNs.aux_lem_6967 hu hz
  have c' := PolyLaurentNs.of_alg_hom_lem_177 J c
  rw [aux_sym_5952.1] at c'
  obtain ⟨s, s1, s2⟩ : ∃ s : Finset K, (∀ i, x.ev (w i) ∈ s) ∧ ∀ i a a', q i a a' ∈ s :=
    ⟨Finset.univ.image (fun i => x.ev (w i)) ∪ Finset.univ.image fun p : Fin n × Fin n × Fin n => q p.1 p.2.1 p.2.2,
      fun i => Finset.mem_union_left _ (Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩),
      fun i a a' => Finset.mem_union_right _ (Finset.mem_image.2 ⟨(i, a, a'), Finset.mem_univ _, rfl⟩)⟩
  have m := (h.fld_1208 K n 1 1 _ q _ one_pos c' fun i l hl => ((e (w i)).1 0).1 (b i) l (by omega)).1
    (Subfield.closure (s : Set K)).toSubring (by simp)
    (fun i => by rw [Nat.cast_one, one_mul]; exact Subfield.subset_closure (s1 i))
    (fun i a a' => by rw [Nat.cast_one, one_mul]; exact Subfield.subset_closure (s2 i a a')) i
  refine ⟨s, fun l => ?_⟩
  rw [← (e z).2.2 (log (x.1 z)), ← hi]
  rcases eq_or_ne (l + log (x.1 z)) 0 with aux_sym_7933 | aux_sym_7933
  · have := (e (w i)).2.1 0 (b i)
    rw [neg_zero, zpow_zero, mul_one] at this
    rw [aux_sym_7933, this]
    exact Subfield.subset_closure (s1 i)
  · exact m _ aux_sym_7933

end aux_sym_5167.AuxNs99.AuxNs4949
