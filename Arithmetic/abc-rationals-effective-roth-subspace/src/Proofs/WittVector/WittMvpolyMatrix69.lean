import Proofs.MvPolynomial.MvpolySubmoduleFinsetLe4
import Proofs.WittVector.WittMvpolyRingHom31
import Proofs.Prime.PrimeMod15

open scoped BigOperators
noncomputable section

namespace aux_sym_4781.aux_sym_9190.AuxNs836
open aux_sym_5167 aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial

set_option maxHeartbeats 4000000 in
private theorem aux_lem_27041 {G : ℕ → ℕ}
    (hc : ∀ d N n k a a' κ E : ℕ, d * (E + E * N + κ * a') ≤ G (d + N + n + k + a + a' + κ + E))
    (aux_sym_8921 : ∀ d N n k a a' κ E s aux_sym_825 : ℕ,
      aux_sym_825 ≤ (d + a' + (d * (E + E * N) + κ + 1) + s + 2) ^ 4 →
      1 + d * (E + k) + (2 * E * (N + 1) + a + k + E + d * (E + k + 1)) +
        d * (k + (E * N + κ * a' + k) + E) + aux_sym_825 ≤ G (d + N + n + k + a + a' + κ + E + s)) :
    AuxNs508.mvpolyMatrixDetDef_20 G := by
  intro d N n k a a' κ E hn
  refine ⟨d * (E + E * N + κ * a'), hc d N n k a a' κ E, fun Γ k' hk' => ?_⟩
  obtain ⟨aux_sym_825, h_step_19852, hD⟩ :=
    aux_sym_9190.AuxNs896.aux_lem_32607 d a' (d * (E + E * N) + κ + 1) (fun i => Γ i)
  rw [Fin.sum_univ_eq_sum_range (fun j => Γ j) d] at h_step_19852
  have hk₀ := (aux_sym_8921 d N n k a a' κ E _ aux_sym_825 h_step_19852).trans hk'
  clear hk'
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  intro p _ K α β σ μ _ _ _ _ _ _ den num e u mon τ γ' t s γ hden h_step_16576 hsurj hτ aux_sym_4595 h_step_12634 h_step_29846 hγ
    x hx
  obtain ⟨-, -, -, h_step_50015, -⟩ := aux_lem_17406 p K (m + 1)
  have aux_sym_6640 : 1 ≤ k' := by omega
  have h_step_3248 : k ≤ k' := by omega
  have h_step_19852 : (aux_sym_825 : ℝ) ≤ k' := by exact_mod_cast (show aux_sym_825 ≤ k' by omega)
  have hA1 : (d : ℝ) * (E + k) ≤ k' := by exact_mod_cast (show d * (E + k) ≤ k' by omega)
  have hA2 : (2 * E * (N + 1) + a + k + E + d * (E + k + 1) : ℝ) ≤ k' := by
    exact_mod_cast (show 2 * E * (N + 1) + a + k + E + d * (E + k + 1) ≤ k' by omega)
  have aux_sym_5044 : (d * (k + (E * N + κ * a' + k) + E) + aux_sym_825 : ℝ) ≤ k' := by
    exact_mod_cast (show d * (k + (E * N + κ * a' + k) + E) + aux_sym_825 ≤ k' by omega)
  have h_step_4308 : (0 : ℝ) ≤ E := Nat.cast_nonneg E
  have aux_sym_6804 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have aux_sym_6142 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have aux_sym_6653 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have h_step_18868 : (0 : ℝ) ≤ κ := Nat.cast_nonneg κ
  have h_step_51665 : (0 : ℝ) ≤ a' := Nat.cast_nonneg a'
  have h_step_31128 : ∀ l, 0 ≤ τ l := fun l => (hτ l).1
  have aux_sym_9449 : 0 ≤ t := (h_step_31128 (.inr (.inl 0))).trans (hτ _).2
  have hs₀ : (0 : ℝ) ≤ d * (k + (E * N + κ * a' + k) + E) := by positivity
  unfold aux_sym_5681.aux_sym_309.AuxNs2862 at h_step_12634
  choose 𝒳 h_step_867 h_step_2697 hloc form h_step_45088 h_step_42643 h_step_29 using h_step_12634
  set τ' := fun q : aux_sym_5681.aux_sym_309.auxDef_3118 α β μ × Fin d => τ q.1 with hτ'
  set U : ℕ → Unit → AuxStruct4 K (fun _ : aux_sym_5681.aux_sym_309.auxDef_3118 α β μ × Fin d => m + 1) := fun j _ =>
    (∏ i, aux_sym_2528 p (fun _ : aux_sym_5681.aux_sym_309.auxDef_3118 α β μ × Fin d => m + 1) K
        (X (.inr (.inl (if j = 0 then 2 else 3)), i))) ^
      (if j = 0 then 1 else Γ (j - 1)) with hU
  set aux_sym_7106 := aux_sym_8787 p K (m + 1) k' (AuxNs508.AuxNs4381.mvpolyDef_226 p K (m + 1) den num e u a E
      mon) with aux_sym_3331
  set Z := fun j => null p K (m + 1) k' (AuxNs508.AuxNs4381.mvpolyDef_226 p K
      (m + 1) den num e u a E mon) τ' γ U j with aux_sym_5944
  have hx' : ∀ Q ∈ Z (d + 1), ev K
      (fun _ : aux_sym_5681.aux_sym_309.auxDef_3118 α β μ × Fin d => m + 1) x Q = 0 := hx
  set aux_sym_10304 := fun i : Fin d => aux_sym_2528 p (fun _ : aux_sym_5681.aux_sym_309.auxDef_3118 α β μ × Fin d => m + 1) K
      (X (.inr (.inl 1), i)) with h_step_4260
  set aux_sym_924 := fun i : Fin d => aux_sym_2528 p (fun _ : aux_sym_5681.aux_sym_309.auxDef_3118 α β μ × Fin d => m + 1) K
      (X (.inr (.inl 0), i)) with h_step_2853
  set aux_sym_6835 := fun i : Fin d => aux_sym_2528 p (fun _ : aux_sym_5681.aux_sym_309.auxDef_3118 α β μ × Fin d => m + 1) K
      (X (.inr (.inl 2), i)) with h_step_35108
  set aux_sym_1473 := fun i : Fin d => aux_sym_2528 p (fun _ : aux_sym_5681.aux_sym_309.auxDef_3118 α β μ × Fin d => m + 1) K
      (X (.inr (.inl 3), i)) with h_step_39649
  set ub := fun i : Fin d => aux_sym_2528 p (fun _ : aux_sym_5681.aux_sym_309.auxDef_3118 α β μ × Fin d => m + 1) K
      (X (.inl (.inl u), i)) with aux_sym_1520
  set aux_sym_4528 := fun i : Fin d => aux_sym_2528 p (fun _ : aux_sym_5681.aux_sym_309.auxDef_3118 α β μ × Fin d => m + 1) K
    (rename (fun l => AuxNs508.AuxNs4381.auxDef_8594 (μ := μ) i (Sum.inl l))
        (map (aux_sym_5681.aux_sym_309.wittRingHomDef_8 K m) (den i))) with h_step_24854
  set aux_sym_5258 := fun i : Fin d => aux_sym_2528 p (fun _ : aux_sym_5681.aux_sym_309.auxDef_3118 α β μ × Fin d => m + 1) K
    (rename (fun s => AuxNs508.AuxNs4381.auxDef_8594 (μ := μ) i (Sum.inl (e s)))
        (form i)) with h_step_9517
  set P := fun i : Fin d => aux_sym_8528.aux_decl_258 p K (m + 1)
      (AuxNs508.AuxNs4381.auxDef_8594 (μ := μ) (α := α) (β := β) i) with hP
  set V := fun i : Fin d => (𝒳 i).map (P i).toLinearMap with hV
  have h_step_23455 : U 0 () = ∏ i, aux_sym_6835 i := by simp only [hU, h_step_35108, ↓reduceIte, pow_one]
  have hUs : ∀ j, U (j + 1) () = (∏ i, aux_sym_1473 i) ^ Γ j := fun j => by
    simp only [hU, h_step_39649, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
  have hX1 : ∀ (l : aux_sym_5681.aux_sym_309.auxDef_3118 α β μ) (i : Fin d),
      aux_sym_2528 p (fun _ : aux_sym_5681.aux_sym_309.auxDef_3118 α β μ × Fin d => m + 1) K
              (X (l, i)) ∈ submoduleDef_45 p _ K 1 1 :=
    fun l i => aux_sym_5681.aux_sym_309.aux_mem_lem_2213 m 1 (l, i) zero_le_one
  have h_step_2296 : ∀ (l : aux_sym_5681.aux_sym_309.auxDef_3118 α β μ) (i : Fin d),
      aux_sym_2528 p (fun _ : aux_sym_5681.aux_sym_309.auxDef_3118 α β μ × Fin d => m + 1) K (X (l, i)) ∈ submoduleDef_45 p _ K τ'
              (τ l) :=
    fun l i => aux_sym_5681.aux_sym_309.aux_mem_lem_2213 m τ' (l, i) (h_step_31128 l)
  have h_step_47211 : ∀ i, aux_sym_4528 i ∈ submoduleDef_45 p
      (fun _ : aux_sym_5681.aux_sym_309.auxDef_3118 α β μ × Fin d => m + 1) K 1 N := fun i => by
    refine aux_sym_8528.aux_le_lem_3956 ?_ (aux_sym_5681.aux_sym_309.mvpoly_mem_lem_6 m
      (rename (fun l => AuxNs508.AuxNs4381.auxDef_8594 (μ := μ) i (Sum.inl l))
          (map (aux_sym_5681.aux_sym_309.wittRingHomDef_8 K m) (den i))) 1 1 zero_le_one
      fun _ _ => le_rfl)
    have h1 := (totalDegree_rename_le
        (fun l => AuxNs508.AuxNs4381.auxDef_8594 (μ := μ) (β := β) i (Sum.inl l)) _).trans
      ((aux_sym_5681.aux_sym_309.mvpoly_le_of_ring_hom_lem_4 (aux_sym_5681.aux_sym_309.wittRingHomDef_8 K m) (den i)).trans (hden i))
    rw [one_mul]
    exact_mod_cast h1
  have h_step_39240 : ∀ i, aux_sym_4528 i ∈ submoduleDef_45 p
      (fun _ : aux_sym_5681.aux_sym_309.auxDef_3118 α β μ × Fin d => m + 1) K τ' (t * N) :=
      fun i => by
    refine aux_sym_8528.aux_le_lem_3956 ?_ (aux_sym_5681.aux_sym_309.mvpoly_mem_lem_6 m
      (rename (fun l => AuxNs508.AuxNs4381.auxDef_8594 (μ := μ) i (Sum.inl l))
          (map (aux_sym_5681.aux_sym_309.wittRingHomDef_8 K m) (den i))) τ' t aux_sym_9449 fun l
          _ => (hτ l.1).2)
    have h1 := (totalDegree_rename_le
        (fun l => AuxNs508.AuxNs4381.auxDef_8594 (μ := μ) (β := β) i (Sum.inl l)) _).trans
      ((aux_sym_5681.aux_sym_309.mvpoly_le_of_ring_hom_lem_4 (aux_sym_5681.aux_sym_309.wittRingHomDef_8 K m) (den i)).trans (hden i))
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast h1) aux_sym_9449
  have h_step_55696 : ∀ i, aux_sym_5258 i ∈ submoduleDef_45 p
      (fun _ : aux_sym_5681.aux_sym_309.auxDef_3118 α β μ × Fin d => m + 1) K 1 κ := fun i => by
    refine aux_sym_8528.aux_le_lem_3956 ?_ (aux_sym_5681.aux_sym_309.mvpoly_mem_lem_6 m
      (rename (fun s => AuxNs508.AuxNs4381.auxDef_8594 (μ := μ) i (Sum.inl (e s))) (form i)) 1
          1 zero_le_one
      fun _ _ => le_rfl)
    have h1 := (totalDegree_rename_le
        (fun s => AuxNs508.AuxNs4381.auxDef_8594 (μ := μ) (β := β) i (Sum.inl (e s))) _).trans
      (h_step_42643 i).totalDegree_le
    rw [one_mul]
    exact_mod_cast h1
  have h_step_55686 : ∀ i, aux_sym_5258 i ∈ submoduleDef_45 p
      (fun _ : aux_sym_5681.aux_sym_309.auxDef_3118 α β μ × Fin d => m + 1) K τ' (t * κ) :=
      fun i => by
    refine aux_sym_8528.aux_le_lem_3956 ?_ (aux_sym_5681.aux_sym_309.mvpoly_mem_lem_6 m
      (rename (fun s => AuxNs508.AuxNs4381.auxDef_8594 (μ := μ) i (Sum.inl (e s))) (form i))
          τ' t aux_sym_9449 fun l _ => (hτ l.1).2)
    have h1 := (totalDegree_rename_le
        (fun s => AuxNs508.AuxNs4381.auxDef_8594 (μ := μ) (β := β) i (Sum.inl (e s))) _).trans
      (h_step_42643 i).totalDegree_le
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast h1) aux_sym_9449
  have hR1 : ∀ i, aux_sym_10304 i - aux_sym_924 i * aux_sym_4528 i ∈ aux_sym_7106 :=
      fun i => AuxNs508.AuxNs4381.aux_mem_lem_2323 den num e u a E mon m k' aux_sym_6640 i
  have h_step_2433 : ∀ i, aux_sym_6835 i - ub i ^ a * aux_sym_10304 i ^ E ∈ aux_sym_7106 :=
    fun i => AuxNs508.AuxNs4381.aux_mem_lem_2162 den num e u a E mon m k' aux_sym_6640 i
  have hPdeg : ∀ i (ω : aux_sym_5681.aux_sym_309.auxDef_3118 α β μ × Fin d → ℝ) (c : ℝ) A,
      A ∈ submoduleDef_45 p (fun _ : α ⊕ β => m + 1) K (ω ∘ AuxNs508.AuxNs4381.auxDef_8594 (μ := μ) i) c →
        P i A ∈ submoduleDef_45 p (fun _ : aux_sym_5681.aux_sym_309.auxDef_3118 α β μ × Fin d => m + 1) K ω c :=
    fun i => (h_step_50015 (AuxNs508.AuxNs4381.auxDef_8594 i)
        (AuxNs508.AuxNs4381.aux_injective_lem_198 i)).1
  have h_step_8491 : ∀ i,
      (aux_sym_8787 p K (m + 1) k (aux_sym_8528.auxDef_402 p K (m + 1) (den i) (num i))).map (P
          i).toLinearMap ≤ aux_sym_7106 :=
    fun i => (Submodule.map_mono (aux_sym_8528.le_of_prime_lem_54 h_step_3248 _)).trans
      (AuxNs508.AuxNs4381.aux_le_lem_4079 den num e u a E mon (m + 1) k' h_step_50015 i)
  have h_step_12561 : ∀ i (M : Submodule K (AuxStruct4 K fun _ : α ⊕ β => m + 1)) (c : ℝ) A,
      A ∈ M * submoduleDef_45 p (fun _ : α ⊕ β => m + 1) K 1 c →
        P i A ∈
          M.map (P i).toLinearMap * submoduleDef_45 p
              (fun _ : aux_sym_5681.aux_sym_309.auxDef_3118 α β μ × Fin d => m + 1) K 1 c := by
    intro i M c A hA
    have h1 := Submodule.mem_map_of_mem (f := (P i).toLinearMap) hA
    rw [Submodule.map_mul] at h1
    exact mul_le_mul' le_rfl
        (Submodule.map_le_iff_le_comap.2 fun B hB => Submodule.mem_comap.2 (hPdeg i 1 c B hB)) h1
  have h_step_19336 : ∀ i, P i (aux_sym_8528.coeffDef_10 p K (m + 1) (β := β) (den i)) = aux_sym_4528 i :=
      fun i => by
    rw [aux_sym_5681.aux_sym_309.of_witt_mvpoly_lem_10]
    exact AuxNs508.AuxNs4381.of_mvpoly_lem_74 (m + 1) h_step_50015 i Sum.inl _
  have h_step_32599 : ∀ i, P i (aux_sym_8528.coeffDef_7 p K (m + 1) (β := β) u) = ub i := fun i => by
    rw [aux_sym_5681.aux_sym_309.aux_lem_9284, ← rename_X (R := K) (Sum.inl : α → α ⊕ β) u]
    exact (AuxNs508.AuxNs4381.of_mvpoly_lem_74 (m + 1) h_step_50015 i Sum.inl (X u)).trans
        (by rw [rename_X]; try rfl)
  have h_step_35345 : ∀ i, P i (aux_sym_2528 p _ K (rename (fun s => Sum.inl (e s)) (form i))) = aux_sym_5258 i :=
    fun i => AuxNs508.AuxNs4381.of_mvpoly_lem_74 (m + 1) h_step_50015 i _ _
  have h_step_43665 : ∀ i, V i ≤ submoduleDef_45 p (fun _ : aux_sym_5681.aux_sym_309.auxDef_3118 α β μ × Fin d => m + 1) K 1 k :=
    fun i => Submodule.map_le_iff_le_comap.2 fun Q hQ => Submodule.mem_comap.2
        (hPdeg i 1 k Q (h_step_867 i hQ))
  have h_step_39362 : ∀ i, V i ≤ submoduleDef_45 p (fun _ : aux_sym_5681.aux_sym_309.auxDef_3118 α β μ × Fin d => m + 1) K τ' γ' :=
    fun i => Submodule.map_le_iff_le_comap.2 fun Q hQ => Submodule.mem_comap.2
        (hPdeg i τ' γ' Q (h_step_2697 i hQ))
  have h_step_32169 : ∀ q : Fin d → AuxStruct4 K
      (fun _ : aux_sym_5681.aux_sym_309.auxDef_3118 α β μ × Fin d => m + 1), (∀ i, q i ∈ V i) →
      ∏ i, aux_sym_10304 i ^ E * q i ∈ Z 1 := by
    intro q hq
    have h_step_51432 : ∀ i, q i ∈ submoduleDef_45 p (fun _ : aux_sym_5681.aux_sym_309.auxDef_3118 α β μ × Fin d => m + 1) K 1 k :=
      fun i => h_step_43665 i (hq i)
    have hrep : ∀ i, ∃ B, B ∈ submoduleDef_45 p
        (fun _ : aux_sym_5681.aux_sym_309.auxDef_3118 α β μ × Fin d => m + 1) K 1 k ∧
        aux_sym_10304 i ^ E * q i - aux_sym_6835 i * B ∈ aux_sym_7106 * submoduleDef_45 p
            (fun _ : aux_sym_5681.aux_sym_309.auxDef_3118 α β μ × Fin d => m + 1) K 1
          (2 * E * (N + 1) + a + k + E) := by
      intro i
      obtain ⟨Q, hQ, hQq⟩ := Submodule.mem_map.1 (hq i)
      have h_step_39112 : P i Q = q i := hQq
      obtain ⟨B, hB, h_step_36155⟩ := hloc i Q hQ
      have h_step_55255 : P i B ∈ submoduleDef_45 p
          (fun _ : aux_sym_5681.aux_sym_309.auxDef_3118 α β μ × Fin d => m + 1) K 1 k := hPdeg i 1 k B hB
      refine ⟨P i B, h_step_55255, ?_⟩
      have hrel : aux_sym_4528 i ^ E * (q i - ub i ^ a * P i B) ∈ aux_sym_7106 * submoduleDef_45 p
          (fun _ : aux_sym_5681.aux_sym_309.auxDef_3118 α β μ × Fin d => m + 1) K 1 k := by
        have h1 := h_step_12561 i _ k _ h_step_36155
        simp only [map_mul, map_pow, map_sub] at h1
        rw [h_step_19336, h_step_32599, h_step_39112] at h1
        exact mul_le_mul' (h_step_8491 i) le_rfl h1
      have hx1 : aux_sym_10304 i ∈ submoduleDef_45 p
          (fun _ : aux_sym_5681.aux_sym_309.auxDef_3118 α β μ × Fin d => m + 1) K 1 (N + 1) :=
        aux_sym_8528.aux_le_lem_3956 (by linarith) (hX1 _ i)
      have hy1 : aux_sym_924 i * aux_sym_4528 i ∈ submoduleDef_45 p
          (fun _ : aux_sym_5681.aux_sym_309.auxDef_3118 α β μ × Fin d => m + 1) K 1 (N + 1) :=
        aux_sym_8528.aux_le_lem_3956 (by linarith) (aux_sym_3570 (hX1 _ i) (h_step_47211 i))
      have aux_sym_5406 := aux_sym_5681.aux_sym_309.aux_mem_lem_1730 (M := aux_sym_7106) (by positivity) hx1 hy1 (hR1 i) E
      have hdiff : q i - ub i ^ a * P i B ∈ submoduleDef_45 p
          (fun _ : aux_sym_5681.aux_sym_309.auxDef_3118 α β μ × Fin d => m + 1) K 1
          (a + k) := by
        refine sub_mem (aux_sym_8528.aux_le_lem_3956 (by linarith) (h_step_51432 i)) ?_
        exact aux_sym_8528.aux_le_lem_3956 (le_of_eq (by ring)) (aux_sym_3570 (aux_mem_lem_1507 (hX1 _ i) a) h_step_55255)
      have e1 : aux_sym_10304 i ^ E * q i - aux_sym_6835 i * P i B =
          (aux_sym_10304 i ^ E - (aux_sym_924 i * aux_sym_4528 i) ^ E) * (q i - ub i ^ a * P i B) +
            (aux_sym_4528 i ^ E * (q i - ub i ^ a * P i B)) * aux_sym_924 i ^ E -
              (aux_sym_6835 i - ub i ^ a * aux_sym_10304 i ^ E) * P i B := by ring
      have h_step_29946 : (0 : ℝ) ≤ 2 * E * (N + 1) := by positivity
      rw [e1]
      refine sub_mem (add_mem ?_ ?_) ?_
      · exact aux_sym_8528.mem_of_submodule_lem_81 le_rfl
          (by linarith) (aux_sym_8528.mem_of_submodule_lem_10 aux_sym_5406 hdiff)
      · exact aux_sym_8528.mem_of_submodule_lem_81 le_rfl
          (by linarith) (aux_sym_8528.mem_of_submodule_lem_10 hrel (aux_mem_lem_1507 (hX1 _ i) E))
      · exact aux_sym_8528.mem_of_submodule_lem_81 le_rfl
          (by linarith) (aux_sym_8528.mem_of_submodule_lem_10
              (aux_sym_8528.mem_of_submodule_lem_17 le_rfl (h_step_2433 i)) h_step_55255)
    choose B hB h_step_49671 using hrep
    have hc0 : (0 : ℝ) ≤ E + k + 1 := by positivity
    have hdiff := aux_sym_5681.aux_sym_309.prod_mem_lem_6 (M := aux_sym_7106) Finset.univ (fun i => aux_sym_10304 i ^ E * q i)
        (fun i => aux_sym_6835 i * B i) hc0
      (fun i _ => aux_sym_8528.aux_le_lem_3956 (by linarith)
          (aux_sym_3570 (aux_mem_lem_1507 (hX1 _ i) E) (h_step_51432 i)))
      (fun i _ => aux_sym_8528.aux_le_lem_3956 (by linarith) (aux_sym_3570 (hX1 _ i) (hB i)))
          (fun i _ => h_step_49671 i)
    rw [Finset.card_univ, Fintype.card_fin] at hdiff
    have h_step_16032 : ∏ i, aux_sym_6835 i * B i ∈
        Submodule.span K {∏ i, aux_sym_6835 i} * submoduleDef_45 p
            (fun _ : aux_sym_5681.aux_sym_309.auxDef_3118 α β μ × Fin d => m + 1) K 1
            (d * k) := by
      rw [Finset.prod_mul_distrib]
      refine Submodule.mul_mem_mul (Submodule.mem_span_singleton_self _) ?_
      have h1 := aux_sym_5681.aux_sym_309.prod_mem_lem_31 Finset.univ B (fun _ => (k : ℝ)) fun i _ => hB i
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
      exact h1
    refine aux_sym_8528.mem_of_submodule_prime_lem_3 (j := 0) ?_ ?_ ?_
    · have h1 := aux_sym_5681.aux_sym_309.prod_mem_lem_31 Finset.univ (fun i => aux_sym_10304 i ^ E * q i)
          (fun _ => (E + k : ℝ))
        fun i _ =>
        aux_sym_8528.aux_le_lem_3956 (le_of_eq (by ring)) (aux_sym_3570 (aux_mem_lem_1507 (hX1 _ i) E) (h_step_51432 i))
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
      exact aux_sym_8528.aux_le_lem_3956 hA1 h1
    · have h1 := aux_sym_5681.aux_sym_309.prod_mem_lem_31 Finset.univ (fun i => aux_sym_10304 i ^ E * q i)
        (fun _ => (γ' + E * τ (.inr (.inl 1)) : ℝ)) fun i _ =>
          aux_sym_8528.aux_le_lem_3956 (le_of_eq
              (by ring)) (aux_sym_3570 (aux_mem_lem_1507 (h_step_2296 _ i) E) (h_step_39362 i (hq i)))
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
      exact aux_sym_8528.aux_le_lem_3956 h_step_29846 h1
    · intro f
      cases f
      rw [h_step_23455]
      have e2 : ∏ i, aux_sym_10304 i ^ E * q i =
          ∏ i, aux_sym_6835 i * B i + (∏ i, aux_sym_10304 i ^ E * q i - ∏ i, aux_sym_6835 i * B i) := by ring
      rw [e2]
      refine add_mem (aux_sym_8528.mem_of_submodule_lem_81 (le_sup_left.trans le_sup_left) ?_ h_step_16032)
        (aux_sym_8528.mem_of_submodule_lem_81 (le_sup_right.trans le_sup_left) ?_ hdiff)
      · have : (d : ℝ) * k ≤ d * (E + k) := mul_le_mul_of_nonneg_left (by linarith) aux_sym_6653
        linarith
      · linarith
  have h_step_49952 : ∀ i, aux_sym_4528 i ^ E * aux_sym_5258 i ^ a' ∈
      (V i ⊔ aux_sym_7106) * submoduleDef_45 p
          (fun _ : aux_sym_5681.aux_sym_309.auxDef_3118 α β μ × Fin d => m + 1) K 1 k := fun i => by
    have h1 := h_step_12561 i _ k _ (h_step_29 i)
    simp only [map_mul, map_pow] at h1
    rw [h_step_19336, h_step_35345, Submodule.map_sup] at h1
    exact mul_le_mul' (sup_le_sup le_rfl (h_step_8491 i)) le_rfl h1
  have h_step_43826 : ∏ i, aux_sym_10304 i ^ E * (aux_sym_4528 i ^ E * aux_sym_5258 i ^ a') ∈
      (Z 1 ⊔ aux_sym_7106) * submoduleDef_45 p (fun _ : aux_sym_5681.aux_sym_309.auxDef_3118 α β μ × Fin d => m + 1) K 1
          (d * (k + (E * N + κ * a' + k) + E)) := by
    have hc₁ : (0 : ℝ) ≤ E * N + κ * a' + k := by positivity
    have h1 := aux_sym_5681.aux_sym_309.card_prod_mem_of_submodule_lem_2 V aux_sym_7106 (Z 1) (fun i => aux_sym_10304 i ^ E)
        (fun i => aux_sym_4528 i ^ E * aux_sym_5258 i ^ a')
      (c := (k : ℝ)) (c₁ := (E * N + κ * a' + k : ℝ)) (c₂ := (E : ℝ)) aux_sym_6142 hc₁ h_step_4308
      (fun i => (h_step_43665 i).trans (aux_sym_8528.aux_le_lem_3956 (by
        have := mul_nonneg h_step_4308 aux_sym_6804
        have := mul_nonneg h_step_18868 h_step_51665
        linarith)))
      (fun i => aux_sym_8528.aux_le_lem_3956 (le_of_eq (by ring)) (aux_mem_lem_1507 (hX1 _ i) E))
      h_step_32169 h_step_49952
      (fun i => aux_sym_8528.aux_le_lem_3956 (by linarith)
          (aux_sym_3570 (aux_mem_lem_1507 (h_step_47211 i) E) (aux_mem_lem_1507 (h_step_55696 i) a')))
    rw [Fintype.card_fin] at h1
    exact h1
  set g := ∏ i, aux_sym_10304 i ^ E * aux_sym_4528 i ^ E with hg
  set α' := fun (i : Fin d) (j : μ) => (form i).coeff (mon j) with hα'
  set ℓ := fun (b : Fin d → μ) (i : Fin d) => ∑ j, α' i j •
    aux_sym_2528 p (fun _ : aux_sym_5681.aux_sym_309.auxDef_3118 α β μ × Fin d => m + 1) K
            (X (.inr (.inr (.inr (b i, j, true))), i))
            with hℓ
  set tt := fun (b : Fin d → μ) (i : Fin d) =>
    aux_sym_2528 p (fun _ : aux_sym_5681.aux_sym_309.auxDef_3118 α β μ × Fin d => m + 1) K
            (X (.inr (.inr (.inl (b i))), i)) with h_step_36891
  set aux_sym_4028 := fun (b : Fin d → μ) (i : Fin d) => ∑ j, α' i j •
    aux_sym_2528 p (fun _ : aux_sym_5681.aux_sym_309.auxDef_3118 α β μ × Fin d => m + 1) K
            (X (.inr (.inr (.inr (b i, j, false))), i))
            with h_step_51869
  set F' := fun (b : Fin d → μ) (j : ℕ) => g * ∏ i : Fin d,
    if (i : ℕ) < j then ℓ b i ^ (a' + Γ i) * ∏ i' ∈ Finset.univ.erase i, aux_sym_1473 i' ^ Γ i else aux_sym_5258 i ^ a'
        with hF'
  have h_step_38924 : ∀ i, aux_sym_5258 i = ∑ j, α' i j • aux_sym_2528 p
      (fun _ : aux_sym_5681.aux_sym_309.auxDef_3118 α β μ × Fin d => m + 1) K
      (rename (fun s => AuxNs508.AuxNs4381.auxDef_8594 (μ := μ) i (Sum.inl (e s)))
          (monomial (mon j) (1 : K))) :=
      fun i => by
    have h1 := congrArg
        (fun F => aux_sym_2528 p (fun _ : aux_sym_5681.aux_sym_309.auxDef_3118 α β μ × Fin d => m + 1) K
      (rename (fun s => AuxNs508.AuxNs4381.auxDef_8594 (μ := μ) i (Sum.inl (e s))) F))
          (AuxNs508.AuxNs4381.coeff_sum_eq_of_mvpoly_lem_37 mon h_step_16576 hsurj (h_step_42643 i))
    simp only [map_sum, map_smul] at h1
    exact h1
  have h_step_16283 : ∀ b i, ℓ b i - (tt b i * aux_sym_5258 i + aux_sym_1473 i * aux_sym_4028 b i) ∈ aux_sym_7106 := fun b i => by
    rw [h_step_38924 i]
    simp only [hℓ, h_step_51869]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Submodule.sum_mem _ fun j _ => ?_
    rw [mul_smul_comm, mul_smul_comm, ← smul_add, ← smul_sub]
    exact Submodule.smul_mem _ _ (AuxNs508.AuxNs4381.aux_mem_lem_823 den num e u a E mon m
        k' aux_sym_6640 i (b i) j)
  have h_step_36264 : ((d * (E + E * N) + κ + 1 : ℕ) : ℝ) = d * (E + E * N) + κ + 1 := by push_cast; ring
  have h_step_37246 : (0 : ℝ) ≤ d * (E + E * N) := by positivity
  have h_step_2017 : (1 : ℝ) ≤ ((d * (E + E * N) + κ + 1 : ℕ) : ℝ) := by rw [h_step_36264]; linarith
  have h_step_234 : g ∈ submoduleDef_45 p (fun _ : aux_sym_5681.aux_sym_309.auxDef_3118 α β μ × Fin d => m + 1) K 1
      ((d * (E + E * N) + κ + 1 : ℕ) : ℝ) := by
    have h1 := aux_sym_5681.aux_sym_309.prod_mem_lem_31 Finset.univ (fun i => aux_sym_10304 i ^ E * aux_sym_4528 i ^ E)
        (fun _ => (E + E * N : ℝ))
        fun i _ =>
      aux_sym_8528.aux_le_lem_3956 (le_of_eq
          (by ring)) (aux_sym_3570 (aux_mem_lem_1507 (hX1 _ i) E) (aux_mem_lem_1507 (h_step_47211 i) E))
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    exact aux_sym_8528.aux_le_lem_3956 (by rw [h_step_36264]; linarith) h1
  have h_step_39682 : ∀ (b : Fin d → μ) (i : Fin d) (flag : Bool), ∑ j, α' i j •
      aux_sym_2528 p (fun _ : aux_sym_5681.aux_sym_309.auxDef_3118 α β μ × Fin d => m + 1) K
              (X (.inr (.inr (.inr (b i, j, flag))), i)) ∈
        submoduleDef_45 p (fun _ : aux_sym_5681.aux_sym_309.auxDef_3118 α β μ × Fin d => m + 1) K 1
                ((d * (E + E * N) + κ + 1 : ℕ) : ℝ) :=
    fun b i flag => Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _
        (aux_sym_8528.aux_le_lem_3956 h_step_2017 (hX1 _ i))
  have h_step_8254 : ∀ (b : Fin d → μ) (j : Fin d), F' b (j + 1) ∈ submoduleDef_45 p _ K 1 aux_sym_825 ∧
      F' b (j + 1) ∈ (Submodule.span K {(∏ i, aux_sym_1473 i) ^ Γ j} ⊔ aux_sym_7106 ⊔ Submodule.span K {F' b j}) *
        submoduleDef_45 p (fun _ : aux_sym_5681.aux_sym_309.auxDef_3118 α β μ × Fin d => m + 1) K 1 aux_sym_825 :=
    fun b => hD p K (aux_sym_5681.aux_sym_309.auxDef_3118 α β μ × Fin d) (m + 1) aux_sym_7106 g aux_sym_5258 (ℓ b) (tt b) aux_sym_1473
        (aux_sym_4028 b) h_step_234 fun i =>
      ⟨aux_sym_8528.aux_le_lem_3956 (by rw [h_step_36264]; linarith) (h_step_55696 i), h_step_39682 b i true,
        aux_sym_8528.aux_le_lem_3956 h_step_2017 (hX1 _ i), aux_sym_8528.aux_le_lem_3956 h_step_2017 (hX1 _ i),
            h_step_39682 b i false, h_step_16283 b i⟩
  have h_step_41797 : g ∈ submoduleDef_45 p (fun _ : aux_sym_5681.aux_sym_309.auxDef_3118 α β μ × Fin d => m + 1) K τ'
      (d * (E * t + E * (t * N))) := by
    have h1 := aux_sym_5681.aux_sym_309.prod_mem_lem_31 Finset.univ (fun i => aux_sym_10304 i ^ E * aux_sym_4528 i ^ E)
      (fun _ => (E * t + E * (t * N) : ℝ)) fun i _ =>
        aux_sym_3570 (aux_sym_8528.aux_le_lem_3956 (mul_le_mul_of_nonneg_left (hτ _).2 h_step_4308) (aux_mem_lem_1507
            (h_step_2296 _ i) E))
          (aux_mem_lem_1507 (h_step_39240 i) E)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    exact h1
  have h_step_23036 : ∀ (b : Fin d → μ) (j : ℕ), j < d →
      F' b (j + 1) ∈ submoduleDef_45 p
          (fun _ : aux_sym_5681.aux_sym_309.auxDef_3118 α β μ × Fin d => m + 1) K τ' (γ (j + 1)) := by
    intro b j h_step_4516
    have aux_sym_1538 : 1 ≤ d := by omega
    set Af : ℕ → ℝ := fun i => ((a' + Γ i : ℕ) : ℝ) * s + ((d - 1 : ℕ) : ℝ) *
        ((Γ i : ℝ) * τ (.inr (.inl 3)))
      with h_step_275
    set aux_sym_2428 : ℝ := (a' : ℝ) * (t * κ) with h_step_10688
    have aux_sym_9176 : 0 ≤ aux_sym_2428 := by positivity
    have hfac : ∀ i : Fin d,
        (if (i : ℕ) < j + 1 then ℓ b i ^ (a' + Γ i) * ∏ i' ∈ Finset.univ.erase i, aux_sym_1473 i' ^ Γ i
        else aux_sym_5258 i ^ a') ∈ submoduleDef_45 p (fun _ : aux_sym_5681.aux_sym_309.auxDef_3118 α β μ × Fin d => m + 1) K τ'
          (if (i : ℕ) < j + 1 then Af i else aux_sym_2428) := by
      intro i
      by_cases hi : (i : ℕ) < j + 1
      · rw [ite_eq_left hi, ite_eq_left hi]
        have h_step_7469 : ℓ b i ∈ submoduleDef_45 p
            (fun _ : aux_sym_5681.aux_sym_309.auxDef_3118 α β μ × Fin d => m + 1) K τ' s :=
          Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _
              (aux_sym_8528.aux_le_lem_3956 (aux_sym_4595 (b i) j) (h_step_2296 _ i))
        have h1 := aux_sym_5681.aux_sym_309.prod_mem_lem_31 (Finset.univ.erase i) (fun i' => aux_sym_1473 i' ^ Γ i)
          (fun _ => (Γ i : ℝ) * τ (.inr (.inl 3))) fun i' _ => aux_mem_lem_1507 (h_step_2296 _ i') (Γ i)
        rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
            Fintype.card_fin,
          nsmul_eq_mul] at h1
        exact aux_sym_3570 (aux_mem_lem_1507 h_step_7469 (a' + Γ i)) h1
      · rw [ite_eq_right hi, ite_eq_right hi]
        exact aux_mem_lem_1507 (h_step_55686 i) a'
    have aux_sym_8200 := aux_sym_5681.aux_sym_309.prod_mem_lem_31 Finset.univ _
        (fun i : Fin d => if (i : ℕ) < j + 1 then Af i else aux_sym_2428)
      fun i _ => hfac i
    have hsum : ∑ i : Fin d, (if (i : ℕ) < j + 1 then Af i else aux_sym_2428) ≤
        ∑ i ∈ Finset.range (j + 1), Af i + d * aux_sym_2428 := by
      have h1 : ∑ i : Fin d, (if (i : ℕ) < j + 1 then Af i else aux_sym_2428) ≤
          ∑ i : Fin d, ((if (i : ℕ) < j + 1 then Af i else 0) + aux_sym_2428) :=
        Finset.sum_le_sum fun i _ => by split_ifs <;> linarith
      have h2 : ∑ i : Fin d, (if (i : ℕ) < j + 1 then Af i else 0) =
          ∑ i ∈ Finset.range (j + 1), Af i := by
        rw [Fin.sum_univ_eq_sum_range (fun i => if i < j + 1 then Af i else 0) d,
          ← Finset.sum_filter]
        congr 1
        ext i
        simp only [Finset.mem_filter, Finset.mem_range]
        exact ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩
      rw [Finset.sum_add_distrib, h2, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul] at h1
      exact h1
    have h_step_25880 : ∑ i ∈ Finset.range (j + 1), Af i = ∑ i ∈ Finset.range (j + 1),
        (((a' : ℝ) + (Γ i : ℝ)) * s + (Γ i : ℝ) * ((d : ℝ) - 1) * τ (.inr (.inl 3))) :=
      Finset.sum_congr rfl fun i _ => by
        simp only [h_step_275]
        push_cast [Nat.cast_sub aux_sym_1538]
        ring
    have h_step_30391 := hγ j h_step_4516
    push_cast at h_step_30391
    have h_step_21744 : (d : ℝ) * aux_sym_2428 = d * a' * t * κ := by rw [h_step_10688]; ring
    refine aux_sym_8528.aux_le_lem_3956 ?_ (aux_sym_3570 h_step_41797 aux_sym_8200)
    linarith [hsum, h_step_25880, h_step_30391, h_step_21744]
  have aux_sym_10209 : ∀ (b : Fin d → μ) (j : ℕ), j ≤ d →
      F' b j ∈ (Z (j + 1) ⊔ aux_sym_7106) * submoduleDef_45 p
          (fun _ : aux_sym_5681.aux_sym_309.auxDef_3118 α β μ × Fin d => m + 1) K 1
        (d * (k + (E * N + κ * a' + k) + E)) ∧ (1 ≤ j → F' b j ∈ Z (j + 1)) := by
    intro b j
    induction j with
    | zero =>
      intro _
      refine ⟨?_, fun h => absurd h (by norm_num)⟩
      have e0 : F' b 0 = ∏ i, aux_sym_10304 i ^ E * (aux_sym_4528 i ^ E * aux_sym_5258 i ^ a') := by
        simp only [hF', hg, Nat.not_lt_zero, ↓reduceIte]
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun i _ => by ring
      rw [e0]
      exact h_step_43826
    | succ j ih =>
      intro hj
      have h_step_4516 : j < d := hj
      have ih1 := (ih h_step_4516.le).1
      obtain ⟨aux_sym_8921, h_step_26873⟩ := h_step_8254 b ⟨j, h_step_4516⟩
      have hle : (Submodule.span K {(∏ i, aux_sym_1473 i) ^ Γ j} ⊔ aux_sym_7106 ⊔ Submodule.span K {F' b j}) *
            submoduleDef_45 p (fun _ : aux_sym_5681.aux_sym_309.auxDef_3118 α β μ × Fin d => m + 1) K 1 aux_sym_825 ≤
          (Submodule.span K {(∏ i, aux_sym_1473 i) ^ Γ j} ⊔ aux_sym_7106 ⊔ Z (j + 1)) *
            submoduleDef_45 p (fun _ : aux_sym_5681.aux_sym_309.auxDef_3118 α β μ × Fin d => m + 1) K 1 k' := by
        rw [Submodule.sup_mul, Submodule.sup_mul]
        refine sup_le (sup_le ?_ ?_) ?_
        · exact mul_le_mul' (le_sup_left.trans le_sup_left) (aux_sym_8528.aux_le_lem_3956 h_step_19852)
        · exact mul_le_mul' (le_sup_right.trans le_sup_left) (aux_sym_8528.aux_le_lem_3956 h_step_19852)
        · exact (aux_sym_5681.aux_sym_309.submodule_le_lem_18 ih1).trans
            (mul_le_mul' (sup_le le_sup_right (le_sup_right.trans le_sup_left))
                (aux_sym_8528.aux_le_lem_3956 aux_sym_5044))
      have hmem : F' b (j + 1) ∈ Z (j + 1 + 1) := by
        refine aux_sym_8528.mem_of_submodule_prime_lem_3 (j := j + 1) (aux_sym_8528.aux_le_lem_3956 h_step_19852 aux_sym_8921)
            (h_step_23036 b j h_step_4516) ?_
        intro f
        cases f
        rw [hUs j]
        exact hle h_step_26873
      exact ⟨aux_sym_8528.mem_of_submodule_lem_17 hs₀ (Submodule.mem_sup_left hmem), fun _ => hmem⟩
  have h_step_36918 : ∀ l, ev K (fun _ : aux_sym_5681.aux_sym_309.auxDef_3118 α β μ × Fin d => m + 1) x
      (aux_sym_2528 p (fun _ : aux_sym_5681.aux_sym_309.auxDef_3118 α β μ × Fin d => m + 1) K (X l)) =
          (x l).coeff 0 ^ p ^ m :=
      fun l => by
    rw [AuxNs508.AuxNs4381.of_mvpoly_lem_300, eval_X]
  have hp0 : p ^ m ≠ 0 := pow_ne_zero m (Fact.out : p.Prime).ne_zero
  rcases Nat.eq_zero_or_pos d with aux_sym_6653 | aux_sym_1538
  · subst aux_sym_6653
    exfalso
    have h1 := hx' 1 (aux_sym_8528.mem_of_submodule_prime_lem_3 (j := 0) (aux_sym_8528.aux_mem_lem_1488
        (Nat.cast_nonneg _))
      (aux_sym_8528.aux_mem_lem_1488 (by simpa using h_step_29846)) fun f => by
        cases f
        rw [h_step_23455, Finset.univ_eq_empty, Finset.prod_empty]
        have h2 : (1 : AuxStruct4 K _) ∈ (Submodule.span K {1} ⊔ ⊥ ⊔ aux_sym_7106) * submoduleDef_45 p _ K 1 (k' : ℝ) :=
          aux_sym_8528.submodule_mem_lem_30 ⊥ aux_sym_7106 (aux_sym_8528.aux_mem_lem_1488 (Nat.cast_nonneg _))
        rw [sup_bot_eq] at h2
        exact aux_sym_8528.mem_of_submodule_lem_81 le_sup_left le_rfl h2)
    rw [map_one] at h1
    exact one_ne_zero h1
  by_contra hcon
  push Not at hcon
  have hnz : ∀ i, (x (.inr (.inl 1), i)).coeff 0 ≠ 0 ∧
      (eval (fun l => x (.inl (.inl l), i)) (den i)).coeff 0 ≠ 0 ∧
      (x (.inr (.inl 3), i)).coeff 0 ≠ 0 ∧
      (Matrix.of fun b j => (x (.inr (.inr (.inr (b, j, true))), i)).coeff 0).det ≠ 0 := by
    intro i
    have h := hcon i
    have aux_sym_6395 : (Matrix.of fun b j => (x (.inr (.inr (.inr (b, j, true))), i)).coeff 0).det =
        (Matrix.of fun b j => x (.inr (.inr (.inr (b, j, true))), i)).det.coeff 0 :=
      (RingHom.map_det (WittVector.constantCoeff (p := p) (R := K))
        (Matrix.of fun b j => x (.inr (.inr (.inr (b, j, true))), i))).symm
    rw [WittVector.mul_coeff_zero, WittVector.mul_coeff_zero, WittVector.mul_coeff_zero, ← aux_sym_6395]
      at h
    simp only [ne_eq, mul_eq_zero, not_or] at h
    exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩
  have hα0 : ∀ i, (fun j => α' i j) ≠ 0 := by
    intro i h0
    apply h_step_45088 i
    rw [AuxNs508.AuxNs4381.coeff_sum_eq_of_mvpoly_lem_37 mon h_step_16576 hsurj (h_step_42643 i)]
    exact Finset.sum_eq_zero fun j _ => by
      rw [show (form i).coeff (mon j) = 0 from congrFun h0 j, zero_smul]
  have aux_sym_10077 : ∀ i, ∃ b,
      ∑ j, α' i j * (x (.inr (.inr (.inr (b, j, true))), i)).coeff 0 ^ p ^ m ≠ 0 := by
    intro i
    by_contra aux_sym_3246
    push Not at aux_sym_3246
    have h_step_1412 :
      (Matrix.of fun b j => (x (.inr (.inr (.inr (b, j, true))), i)).coeff 0 ^ p ^ m).det = 0 := by
      refine Matrix.exists_mulVec_eq_zero_iff.1 ⟨fun j => α' i j, hα0 i, funext fun b => ?_⟩
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply]
      rw [← aux_sym_3246 b]
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    have h_step_34589 := RingHom.map_det (iterateFrobenius K p m)
      (Matrix.of fun b j => (x (.inr (.inr (.inr (b, j, true))), i)).coeff 0)
    have h1 :
      (Matrix.of fun b j => (x (.inr (.inr (.inr (b, j, true))), i)).coeff 0).det ^ p ^ m = 0 := by
      rw [← iterateFrobenius_def, h_step_34589]
      exact h_step_1412
    exact (hnz i).2.2.2 ((pow_eq_zero_iff hp0).1 h1)
  choose b hb using aux_sym_10077
  have aux_sym_398 := hx' _ ((aux_sym_10209 b d le_rfl).2 aux_sym_1538)
  have aux_sym_8653 : F' b d = g * ∏ i : Fin d,
      (ℓ b i ^ (a' + Γ i) * ∏ i' ∈ Finset.univ.erase i, aux_sym_1473 i' ^ Γ i) := by
    simp only [hF']
    exact congrArg (g * ·) (Finset.prod_congr rfl fun i _ => ite_eq_left i.isLt)
  rw [aux_sym_8653, hg, map_mul, map_prod, map_prod] at aux_sym_398
  refine mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => ?_)
      (Finset.prod_ne_zero_iff.2 fun i _ => ?_) aux_sym_398
  · rw [map_mul, map_pow, map_pow]
    refine mul_ne_zero (pow_ne_zero _ ?_) (pow_ne_zero _ ?_)
    · simp only [h_step_4260]
      rw [h_step_36918]
      exact pow_ne_zero _ (hnz i).1
    · simp only [h_step_24854]
      rw [AuxNs508.AuxNs4381.of_mvpoly_lem_300, eval_rename]
      have h2 := pow_ne_zero (p ^ m) (hnz i).2.1
      rw [AuxNs508.AuxNs4381.coeff_eval_eq_of_witt_lem_3] at h2
      exact h2
  · rw [map_mul, map_pow, map_prod]
    refine mul_ne_zero (pow_ne_zero _ ?_) (Finset.prod_ne_zero_iff.2 fun i' _ => ?_)
    · simp only [hℓ]
      rw [map_sum]
      simp only [map_smul, smul_eq_mul, h_step_36918]
      exact hb i
    · rw [map_pow]
      refine pow_ne_zero _ ?_
      simp only [h_step_39649]
      rw [h_step_36918]
      exact pow_ne_zero _ (hnz i').2.2.1

end aux_sym_4781.aux_sym_9190.AuxNs836
namespace aux_sym_4781.aux_sym_9190.AuxNs896
open aux_sym_5167 aux_sym_9190.AuxNs836

theorem AuxNs4522.aux_lem_12881 : AuxNs3273 AuxNs508.mvpolyMatrixDetDef_20 := fun _ _ _ h =>
  aux_lem_27041 (aux_le_lem_7564 h) (aux_le_lem_600 h)

end aux_sym_4781.aux_sym_9190.AuxNs896
