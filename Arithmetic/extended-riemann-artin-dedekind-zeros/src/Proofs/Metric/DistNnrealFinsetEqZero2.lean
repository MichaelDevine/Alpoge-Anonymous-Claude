module

public import Proofs.General.NnrealEqZero2
public import Proofs.Metric.DistLogNnrealLe13
public import Proofs.Measure.MeasureFilterDist28
public import Proofs.Metric.DistNnrealFinsetMem
public import Proofs.Measure.MeasureFilterDistEq13
public import Proofs.Finset.NnrealFinsetList2

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace aux_sym_9833
open aux_sym_4249 aux_sym_10020 aux_sym_4249.aux_sym_1256

variable (w : AuxNs1686)

theorem dist_finset_lem (hI : distDef_18 w.A) {Γ h_step_1941 : Type} [Fintype Γ] [Fintype h_step_1941] (Θ : Nat.Primes → Type)
    [∀ P, Fintype (Θ P)] [∀ P, Nonempty (Θ P)] (Ps : Finset Nat.Primes)
    (aux_sym_7616 : (aux_sym_1797 → Γ) → w.A.M.F) (h_step_51467 : Eqv aux_sym_7616) (h_step_34274 : ∀ X, AuxNs2909 X → (aux_sym_7616 X).aux_sym_181 = 0)
    {R D ε' ζ : ℝ}
    (hy₀ : ∀ X, AuxNs2909 X → ∃ y₀, IsRat w.d y₀ R D ∧ dist y₀ (aux_sym_7616 X) ≤ ε') (hζ : ∀ X, AuxNs2909 X → aux_sym_2804 (aux_sym_7616 X) ≤ ζ)
    (t : Nat.Primes → (aux_sym_1797 → Γ × h_step_1941) → w.A.M.F) (ht : ∀ P, AuxStruct273 (t P))
    (htp : ∀ P E, AuxNs2909 E → AuxNs6591 w.A (t P E))
    (r : (P : Nat.Primes) → (aux_sym_1797 → Θ P) → w.A.M.F) (hr : ∀ P, Eqv (r P))
    (hr0 : ∀ P G, AuxNs2909 G → (r P G).aux_sym_181 = 0) (γ ϱ : Nat.Primes → ℝ)
    (hγ : ∀ P ∈ Ps, ∀ (X : aux_sym_1797 → Γ) (Rx : aux_sym_1797 → h_step_1941) (G : aux_sym_1797 → Θ P), AuxNs2909 (aux_sym_352 (aux_sym_352 X Rx) G) →
      γ P ≤ (w.A.pl P).b (aux_sym_7616 X) ((w.A.pl P).aux_sym_344 (t P (aux_sym_352 X Rx) ⊞₂ r P G)))
    (h_step_2350 : ∀ P ∈ Ps, ∀ (X : aux_sym_1797 → Γ) (Rx : aux_sym_1797 → h_step_1941) (G : aux_sym_1797 → Θ P), AuxNs2909 (aux_sym_352 (aux_sym_352 X Rx) G) →
      aux_sym_2804 (t P (aux_sym_352 X Rx) ⊞₂ r P G) ≤ ϱ P ∧ aux_sym_2804 (r P G) ≤ ϱ P)
    {N : ℕ} (hN : 1 ≤ N) (aux_sym_2741 : Fin N → aux_sym_1797 → Γ) (h_step_16142 : Fin N → aux_sym_1797 → h_step_1941)
    (hU : AuxNs2909 fun ω i => (aux_sym_2741 i ω, h_step_16142 i ω))
    (I : Fin N → Finset aux_sym_247) (hIn : ∀ i, DependsOn (aux_sym_352 (aux_sym_2741 i) (h_step_16142 i)) (I i : Set aux_sym_247))
    (hId : Pairwise fun i j => Disjoint (I i) (I j)) (ν : aux_sym_279.AuxNs3 w.A)
    (h_step_47822 : ∀ P ∈ Ps, ν.n P = (w.A.pl P).aux_sym_344 (aux_sym_4518 Finset.univ fun i => t P (aux_sym_352 (aux_sym_2741 i) (h_step_16142 i)))) :
    ∃ (y : Fin N → w.A.M.F) (x : Nat.Primes → w.A.M.F), (∀ P ∈ Ps, 0 ≤ ϱ P) ∧
      (∀ i, IsRat w.d (y i) R D) ∧
      dist (aux_sym_4518 Finset.univ y) (aux_sym_4518 Finset.univ fun i => aux_sym_7616 (aux_sym_2741 i)) ≤ √N * ε' ∧
      aux_sym_2804 (aux_sym_4518 Finset.univ fun i => aux_sym_7616 (aux_sym_2741 i)) ≤ √N * ζ ∧ (∀ P, (x P).aux_sym_181 = 0) ∧
      (∀ P ∈ Ps, ∀ i, γ P - ε' * ϱ P ≤ (w.A.pl P).b (y i) ((w.A.pl P).aux_sym_344 (x P))) ∧
      (∀ P ∈ Ps, aux_sym_2804 (x P) ≤ 3 * N * ϱ P) ∧
      (∀ P ∈ Ps, dist ((w.A.pl P).aux_sym_344 (x P)) (ν.n P) ≤ ϱ P) := by
  obtain ⟨h_step_54534, h_step_21675⟩ := (aux_iff_lem_1763 (E := fun i => aux_sym_352 (aux_sym_2741 i) (h_step_16142 i))).mp hU
  obtain ⟨y, hyR, h_step_33282, hyb, hyo⟩ := dist_finset_eq_zero_lem w aux_sym_7616 h_step_51467 h_step_34274 hy₀ hN aux_sym_2741 h_step_16142 hU I hIn hId
  classical
  choose G J h_step_27322 h_step_38913 h_step_23615 using fun P => aux_lem_31689 (Θ P) (Finset.univ.biUnion I)
  have h_step_48072 : ∀ P, DependsOn (G P) (J P : Set aux_sym_247) := fun P => aux_sym_1069.aux_sym_10659 (h_step_23615 P)
  have h_step_45446 : DependsOn (fun ω i => (aux_sym_2741 i ω, h_step_16142 i ω)) ((Finset.univ.biUnion I : Finset aux_sym_247) : Set aux_sym_247) :=
    fun ω ω' h => funext fun i => hIn i fun n hn =>
      h n (Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_coe.mp hn⟩))
  have h_step_28050 : ∀ P, Indep (G P) fun ω i => (aux_sym_2741 i ω, h_step_16142 i ω) := fun P =>
    of_finset_lem_76 (h_step_48072 P) h_step_45446 (h_step_27322 P).symm
  have aux_sym_7114 : ∀ P i, AuxNs2909 (aux_sym_352 (aux_sym_352 (aux_sym_2741 i) (h_step_16142 i)) (G P)) := fun P i =>
    aux_sym_3104.mpr ⟨h_step_54534 i, h_step_38913 P, ((h_step_28050 P).symm.mono (fun ω ω' h => by
      have := congrFun h i; exact this) (fun ω ω' h => h))⟩
  have h_step_41078 : ∀ P ∈ Ps, 0 ≤ ϱ P := by
    intro P hP
    have i0 : Fin N := ⟨0, hN⟩
    exact le_trans (aux_sym_6881 _) (h_step_2350 P hP (aux_sym_2741 i0) (h_step_16142 i0) (G P) (aux_sym_7114 P i0)).2
  have hZT : ∀ α, auxDef_10189 (aux_sym_352 (aux_sym_2741 α) (h_step_16142 α)) (fun ω i => (aux_sym_2741 i ω, h_step_16142 i ω)) := fun α ω ω' h => congrFun h α
  have h_step_41943 : ∀ P, Indep (fun ω α => aux_sym_352 (aux_sym_2741 α) (h_step_16142 α) ω) (G P) := fun P => (h_step_28050 P).symm
  let K : Fin N → Set w.A.M.F := fun α => {u | aux_sym_34 (aux_sym_352 (aux_sym_2741 α) (h_step_16142 α)) u ∧ u.aux_sym_181 = 0}
  have hK : ∀ α, AuxNs5943 (K α) := fun α =>
    ⟨⟨(aux_lem_5172 _).1.zero, aux_sym_6440.aux_sym_8397⟩, fun c u hu => ⟨(aux_lem_5172 _).1.smul c u hu.1, by
      rw [aux_sym_6440.aux_sym_1080, hu.2, mul_zero]⟩, fun u hu v aux_sym_6589 => ⟨(aux_lem_5172 _).1.box u hu.1 v aux_sym_6589.1, by
      rw [aux_sym_6440.aux_eq_lem_2289, hu.2, aux_sym_6589.2, add_zero]⟩⟩
  have hKN : ∀ α, ∀ u ∈ K α, AuxNs3846 u ∧ aux_sym_34 (aux_sym_352 (aux_sym_2741 α) (h_step_16142 α)) u := fun α u hu => ⟨aux_lem_17726 hu.2, hu.1⟩
  have h0K : ∀ α, (0 : w.A.M.F) ∈ K α := fun α => (hK α).zero
  have aux_sym_9582 : ∀ P α, t P (aux_sym_352 (aux_sym_2741 α) (h_step_16142 α)) ∈ K α := fun P α =>
    ⟨(ht P).eqv.aux_sym_35 (h_step_54534 α), ((ht P).aux_sym_3123 _ (h_step_54534 α)).aux_sym_181⟩
  have h_step_44602 : ∀ α, aux_sym_7616 (aux_sym_2741 α) ∈ K α := fun α =>
    ⟨(h_step_51467.aux_sym_35 (aux_sym_3104.mp (h_step_54534 α)).1).mono (fun ω ω' h => congrArg Prod.fst h), h_step_34274 _ (aux_sym_3104.mp (h_step_54534 α)).1⟩
  have h_step_12530 : aux_sym_4518 (Finset.univ : Finset (Fin N)) (fun _ => (0 : w.A.M.F)) = 0 := AuxNs2796.eq_zero_of_finset_lem_6 fun _ _ => rfl
  have h_step_43169 : ∀ P, aux_sym_34 (G P) (r P (G P)) := fun P => (hr P).aux_sym_35 (h_step_38913 P)
  have h_step_19245 : ∀ P, (r P (G P)).aux_sym_181 = 0 := fun P => hr0 P (G P) (h_step_38913 P)
  have h_step_46827 : ∀ P, aux_sym_34 (G P) (0 : w.A.M.F) := fun P => (aux_lem_5172 _).1.zero
  have i0 : Fin N := ⟨0, hN⟩
  have aux_sym_4691 : 0 ≤ ζ := le_trans (aux_sym_6881 _) (hζ _ (aux_sym_3104.mp (h_step_54534 i0)).1)
  have hb : aux_sym_2804 (aux_sym_4518 Finset.univ fun i => aux_sym_7616 (aux_sym_2741 i)) ≤ √N * ζ := by
    have aux_sym_3199 : Nat.Primes := ⟨2, Nat.prime_two⟩
    have h := (dist_finset_eq_lem_9 h_step_21675 (h_step_41943 aux_sym_3199) hK hKN (x := fun i => aux_sym_7616 (aux_sym_2741 i)) (x' := fun _ => 0) h_step_44602 h0K (h_step_46827 aux_sym_3199)
      (h_step_46827 aux_sym_3199)).2.1
    simp only [h_step_12530, aux_sym_4274, dist_self] at h
    have hs : ∑ i, dist (aux_sym_7616 (aux_sym_2741 i)) 0 ^ 2 ≤ N * ζ ^ 2 := by
      have := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin N))) fun i _ =>
        pow_le_pow_left₀ (aux_sym_6881 _) (hζ _ (aux_sym_3104.mp (h_step_54534 i)).1) 2
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
      exact this
    have hsq : aux_sym_2804 (aux_sym_4518 Finset.univ fun i => aux_sym_7616 (aux_sym_2741 i)) ^ 2 ≤ (√N * ζ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg N)]
      show dist _ 0 ^ 2 ≤ _
      nlinarith
    exact abs_le_of_sq_le_sq' hsq (by positivity) |>.2
  refine ⟨y, fun P => (aux_sym_4518 Finset.univ fun i => t P (aux_sym_352 (aux_sym_2741 i) (h_step_16142 i))) ⊞₂ r P (G P), h_step_41078, hyR, hyb, hb,
    ?_, ?_, ?_, ?_⟩
  · intro P
    have := (dist_finset_eq_lem_9 h_step_21675 (h_step_41943 P) hK hKN (x := fun i => t P (aux_sym_352 (aux_sym_2741 i) (h_step_16142 i))) (x' := fun _ => 0)
      (aux_sym_9582 P) h0K (h_step_43169 P) (h_step_46827 P)).1
    rw [aux_sym_6440.aux_eq_lem_2289, this.aux_sym_181, h_step_19245, add_zero]
  · intro P hP i
    have h_step_20179 : (y i).aux_sym_181 = 0 := (hyR i).mean
    have h_step_10143 : (aux_sym_7616 (aux_sym_2741 i)).aux_sym_181 = 0 := h_step_34274 _ (aux_sym_3104.mp (h_step_54534 i)).1
    have h_step_44898 : (t P (aux_sym_352 (aux_sym_2741 i) (h_step_16142 i)) ⊞₂ r P (G P)).aux_sym_181 = 0 := by
      rw [aux_sym_6440.aux_eq_lem_2289, (aux_sym_9582 P i).2, h_step_19245, add_zero]
    have hlip := dist_le_lem_61 (w.A.pl P) h_step_20179 h_step_10143 (((w.A.pl P).dist_nnreal_eq_zero_lem
      (t P (aux_sym_352 (aux_sym_2741 i) (h_step_16142 i)) ⊞₂ r P (G P)) 0).2.1)
    rw [(w.A.pl P).dist_eq_lem_21, aux_eq_lem_12444 h_step_44898] at hlip
    have hn := (h_step_2350 P hP (aux_sym_2741 i) (h_step_16142 i) (G P) (aux_sym_7114 P i)).1
    have hε : 0 ≤ ε' := le_trans dist_nonneg (h_step_33282 i)
    have hm : dist (y i) (aux_sym_7616 (aux_sym_2741 i)) * aux_sym_2804 (t P (aux_sym_352 (aux_sym_2741 i) (h_step_16142 i)) ⊞₂ r P (G P)) ≤ ε' * ϱ P :=
      mul_le_mul (h_step_33282 i) hn (aux_sym_6881 _) hε
    have hg := hγ P hP (aux_sym_2741 i) (h_step_16142 i) (G P) (aux_sym_7114 P i)
    have h1 : γ P - ε' * ϱ P ≤ (w.A.pl P).b (y i) ((w.A.pl P).aux_sym_344 (t P (aux_sym_352 (aux_sym_2741 i) (h_step_16142 i)) ⊞₂ r P (G P))) := by
      have := (abs_le.mp hlip).1
      linarith
    refine h1.trans ?_
    have huf : ∀ j, aux_sym_34 (aux_sym_9859 (I j)) (t P (aux_sym_352 (aux_sym_2741 j) (h_step_16142 j))) := fun j =>
      (aux_sym_9582 P j).1.mono (AuxNs811.aux_lem_31701 (hIn j))
    have hρ : aux_sym_34 (aux_sym_9859 (J P)) (r P (G P)) := (h_step_43169 P).mono (AuxNs811.aux_lem_31701 (h_step_48072 P))
    have hJI : ∀ j, Disjoint (J P) (I j) := fun j =>
      ((h_step_27322 P).symm).mono_right (Finset.subset_biUnion_of_mem I (Finset.mem_univ j))
    exact list_le_of_finset_lem hI P h_step_20179 (fun j => t P (aux_sym_352 (aux_sym_2741 j) (h_step_16142 j))) I (fun j => htp P _ (h_step_54534 j)) huf
      (fun j => (aux_sym_9582 P j).2) i (fun j hj => hyo i j (Ne.symm hj) _ (aux_sym_9582 P j).1) (J P) (r P (G P)) hρ (h_step_19245 P)
      Finset.univ.toList (Finset.mem_toList.mpr (Finset.mem_univ i)) (Finset.nodup_toList _)
      (fun j _ => hJI j) ((Finset.nodup_toList _).pairwise_of_forall_ne fun a _ b _ hab => hId hab)
  · intro P hP
    have hsum := (dist_finset_eq_lem_9 h_step_21675 (h_step_41943 P) hK hKN (x := fun i => t P (aux_sym_352 (aux_sym_2741 i) (h_step_16142 i))) (x' := fun _ => 0)
      (aux_sym_9582 P) h0K (h_step_43169 P) (h_step_46827 P)).2.1
    simp only [h_step_12530, aux_sym_4274] at hsum
    have aux_sym_3753 : ∀ i, dist (t P (aux_sym_352 (aux_sym_2741 i) (h_step_16142 i))) 0 ^ 2 ≤ ϱ P ^ 2 := by
      intro i
      have hi : Indep (aux_sym_352 (aux_sym_2741 i) (h_step_16142 i)) (G P) := (h_step_28050 P).symm.mono (hZT i) (fun ω ω' h => h)
      have h_step_25897 : AuxNs3846 (0 : w.A.M.F) := aux_lem_17726 aux_sym_6440.aux_sym_8397
      have h2 := (dist_eq_lem_155 (x := t P (aux_sym_352 (aux_sym_2741 i) (h_step_16142 i))) (x' := 0)
        (y := r P (G P)) (y' := 0) hi (hKN i _ (aux_sym_9582 P i)).1 h_step_25897 (by rw [aux_sym_4274]; exact (hKN i _ (aux_sym_9582 P i)).1)
        (aux_sym_9582 P i).1 (aux_lem_5172 _).1.zero (h_step_43169 P) (h_step_46827 P)).1
      simp only [aux_sym_4274] at h2
      have hn := (h_step_2350 P hP (aux_sym_2741 i) (h_step_16142 i) (G P) (aux_sym_7114 P i)).1
      have hn2 : dist (t P (aux_sym_352 (aux_sym_2741 i) (h_step_16142 i)) ⊞₂ r P (G P)) 0 ^ 2 ≤ ϱ P ^ 2 :=
        pow_le_pow_left₀ (aux_sym_6881 _) hn 2
      nlinarith [sq_nonneg (dist (r P (G P)) 0)]
    have aux_sym_4352 : dist (r P (G P)) 0 ^ 2 ≤ ϱ P ^ 2 :=
      pow_le_pow_left₀ (aux_sym_6881 _) (h_step_2350 P hP (aux_sym_2741 i0) (h_step_16142 i0) (G P) (aux_sym_7114 P i0)).2 2
    have hs : ∑ i, dist (t P (aux_sym_352 (aux_sym_2741 i) (h_step_16142 i))) 0 ^ 2 ≤ N * ϱ P ^ 2 := by
      have := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin N))) fun i _ => aux_sym_3753 i
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
      exact this
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have hsq : aux_sym_2804 ((aux_sym_4518 Finset.univ fun i => t P (aux_sym_352 (aux_sym_2741 i) (h_step_16142 i))) ⊞₂ r P (G P)) ^ 2 ≤ (3 * N * ϱ P) ^ 2 := by
      show dist _ 0 ^ 2 ≤ _
      have e : dist ((aux_sym_4518 Finset.univ fun i => t P (aux_sym_352 (aux_sym_2741 i) (h_step_16142 i))) ⊞₂ r P (G P)) 0 ^ 2 =
          ∑ i, dist (t P (aux_sym_352 (aux_sym_2741 i) (h_step_16142 i))) 0 ^ 2 + dist (r P (G P)) 0 ^ 2 := hsum
      have hq : 0 ≤ ϱ P ^ 2 := sq_nonneg _
      have hN2 : (N : ℝ) ≤ N ^ 2 := by nlinarith
      have a1 : (N : ℝ) * ϱ P ^ 2 ≤ N ^ 2 * ϱ P ^ 2 := mul_le_mul_of_nonneg_right hN2 hq
      have a2 : ϱ P ^ 2 ≤ N ^ 2 * ϱ P ^ 2 := by nlinarith
      have a3 : (3 * N * ϱ P) ^ 2 = 9 * (N ^ 2 * ϱ P ^ 2) := by ring
      rw [e, a3]
      nlinarith
    exact abs_le_of_sq_le_sq' hsq (by have := h_step_41078 P hP; positivity) |>.2
  · intro P hP
    have h_step_37502 := (dist_finset_eq_lem_9 h_step_21675 (h_step_41943 P) hK hKN (x := fun i => t P (aux_sym_352 (aux_sym_2741 i) (h_step_16142 i))) (x' := fun _ => 0)
      (aux_sym_9582 P) h0K (h_step_43169 P) (h_step_46827 P)).1
    have h_step_41530 : aux_sym_34 (fun ω i => (aux_sym_2741 i ω, h_step_16142 i ω)) (aux_sym_4518 Finset.univ fun i => t P (aux_sym_352 (aux_sym_2741 i) (h_step_16142 i))) :=
      (aux_lem_5172 _).1.aux_sym_4518 fun i _ => (aux_sym_9582 P i).1.mono (hZT i)
    have hc := (dist_eq_lem_62 (h_step_41943 P) h_step_37502 h_step_41530 (h_step_43169 P) (h_step_46827 P)).1
    rw [aux_sym_4274] at hc
    rw [h_step_47822 P hP]
    refine le_trans ((w.A.pl P).dist_nnreal_eq_zero_lem _ _).1 ?_
    rw [aux_eq_lem_12444 (by rw [aux_sym_6440.aux_eq_lem_2289, h_step_37502.aux_sym_181, h_step_19245, add_zero]), aux_eq_lem_12444 h_step_37502.aux_sym_181, hc]
    exact (h_step_2350 P hP (aux_sym_2741 i0) (h_step_16142 i0) (G P) (aux_sym_7114 P i0)).2

end aux_sym_9833
