import Proofs.Metric.ZmodPrimeDist21
import Proofs.Measure.MeasureZmodPrime45
import Proofs.Topology.ZmodFilterDist3

section

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.E.AuxNs6906
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.aux_sym_1256.AuxNs5947 aux_sym_10020

namespace AuxNs4637

theorem of_finset_lem_336 {q l : ℕ} {J : Finset aux_sym_247} (h : aux_sym_225 q l ∈ J) : auxDef_10189 (aux_sym_271 q l) (aux_sym_9859 J) :=
  AuxNs811.aux_lem_31701 ((finset_lem_55 q l).mono (by simpa using h))

theorem of_finset_lem_58 {g : auxDef_4947} {J : Finset aux_sym_247} (h : Renaming g.1 J) :
    auxDef_10189 (aux_decl_574 g (aux_sym_9859 J)) (aux_sym_9859 J) :=
  fun ω ω' e => by
    have key := (AuxNs811.iff_of_finset_lem_51.1 h.aux_decl_130).2 ω ω' fun n hn => congrFun e ⟨n, hn⟩
    exact funext fun n => key n.1 n.2

theorem aux_lt_lem_1347 {n : ℕ} {q : ℕ → ℕ} {J : ℝ} (aux_sym_5952 : 1 < J)
    (hq : ∀ i < n, (q (i + 1) : ℝ) * J ^ 45 ≤ q i)
    (aux_sym_5010 : ∀ i, 2 ≤ q i) {a b : ℕ} (hab : a < b) (hb : b ≤ n) : q b < q a := by
  induction b with
  | zero => omega
  | succ b ih =>
    have step : q (b + 1) < q b := by
      have h1 := hq b (by omega)
      have pos : (0 : ℝ) < q (b + 1) := by
        exact_mod_cast (by linarith [aux_sym_5010 (b + 1)] : 0 < q (b + 1))
      have aux_sym_7269 : (1 : ℝ) < J ^ 45 := one_lt_pow₀ aux_sym_5952 (by norm_num)
      exact_mod_cast (show (q (b + 1) : ℝ) < q b by nlinarith)
    rcases Nat.lt_succ_iff_lt_or_eq.1 hab with h | h
    · exact step.trans (ih h (by omega))
    · exact h ▸ step

theorem aux_lem_5379 {p : ℕ} [Fact p.Prime] [NeZero p] {W : zmodPrimeDef_17 p} {n : ℕ} {q : ℕ → ℕ}
    [∀ i, NeZero (q i)] (c : AuxNs423 n q) {I : Finset aux_sym_247} {u : W.M.F} {e m J : ℝ} (aux_sym_5952 : 1 < J)
    (hq : ∀ i < n, (q (i + 1) : ℝ) * J ^ 45 ≤ q i) (aux_sym_5010 : ∀ i, 2 ≤ q i) (hI : ∀ i < n, c.name i ∈ I)
    (he : ∀ k : Fin n, dist ((c.box k).g p • u) u ≤ e) (hm : m * J ^ 5 ≤ q n) :
    ∀ r ≤ n, ∃ γ : auxDef_4947, Renaming γ.1 (insert (c.name n) I) ∧ dist (γ • u) u ≤ r * e ∧
      (∀ k < n - r, aux_decl_574 γ (c.X k) = c.X k) ∧
      ∀ {Γ : Type} (T : aux_sym_1797 → Γ) (S : Γ → ℤ) (τ : auxDef_4947), Indep T (aux_sym_9859 (insert (c.name n) I)) →
        (∀ ω, |(((p : ℤ) ^ r * S (T ω) : ℤ) : ℝ)| ≤ m) → aux_decl_574 τ (aux_sym_9859 I) = aux_sym_9859 I →
        aux_decl_574 τ (c.X n) = aux_sym_76 (c.X n) (S ∘ T) →
        aux_sym_297 (fun ω => aux_decl_574 τ (aux_decl_574 γ (c.X (n - r))) ω ≠ aux_sym_76 (aux_decl_574 γ (c.X (n - r)))
                 (fun ω => (p : ℤ) ^ r * S (T ω)) ω)
          ≤ r * J⁻¹ ^ 5 := by
  intro r
  induction r with
  | zero =>
    intro _
    refine ⟨1, Renaming.aux_sym_62 _, by simp, fun k _ => rfl, fun T S τ _ _ _ h_step_8245 => ?_⟩
    refine (AuxNs1721.aux_le_lem_3747 fun ω h => ?_).trans
        (le_of_eq (by simp [aux_sym_297]) : aux_sym_297 (fun _ => False) ≤ _)
    apply h
    rw [Nat.sub_zero, AuxNs811.aux_eq_lem_11966, h_step_8245]
    simp [aux_sym_76]
  | succ r ih =>
    intro hr
    obtain ⟨γ, h_step_44239, h_step_38020, h_step_49089, h_step_13534⟩ := ih (by omega)
    set k := n - (r + 1) with hk
    have aux_sym_11025 : k < n := by omega
    have aux_sym_6640 : n - r = k + 1 := by omega
    let i : Fin n := ⟨k, aux_sym_11025⟩
    let B := c.box i
    have aux_sym_7812 : B.aux_sym_7812 = c.idx k := (c.aux_sym_1207 i).1
    have aux_sym_4378 : B.aux_sym_4378 = c.idx (k + 1) := (c.aux_sym_1207 i).2
    have aux_sym_3776 : aux_decl_574 (B.g p) (c.X k) = aux_sym_76 (c.X k) fun ω => (p : ℤ) * aux_sym_1850 (c.X (k + 1)) ω := by
      have := B.aux_sym_3776 p
      rw [aux_sym_7812, aux_sym_4378] at this
      simpa using this
    have sub : ({aux_sym_225 (q k) B.aux_sym_7812, aux_sym_225 (q (k + 1)) B.aux_sym_4378} : Finset aux_sym_247) ⊆ insert (c.name n) I := by
      rw [aux_sym_7812, aux_sym_4378]
      intro a ha
      rcases Finset.mem_insert.1 ha with rfl | ha
      · exact Finset.mem_insert_of_mem (hI k aux_sym_11025)
      · rw [Finset.mem_singleton.1 ha]
        rcases Nat.lt_or_ge (k + 1) n with h | h
        · exact Finset.mem_insert_of_mem (hI (k + 1) h)
        · have : k + 1 = n := by omega
          rw [this]
          exact Finset.mem_insert_self _ _
    refine ⟨γ * B.g p, h_step_44239.mul ((B.aux_sym_9758 p).mono sub), ?_, fun k' hk' => ?_, ?_⟩
    · rw [mul_smul]
      have h1 : dist (γ • B.g p • u) (γ • u) = dist (B.g p • u) u := _root_.dist_smul γ _ _
      have h2 := he i
      calc dist (γ • B.g p • u) u ≤ dist (γ • B.g p • u) (γ • u) + dist (γ • u) u :=
            dist_triangle _ _ _
        _ ≤ e + r * e := by linarith
        _ = ((r + 1 : ℕ) : ℝ) * e := by push_cast; ring
    · rw [AuxNs811.aux_eq_lem_8772]
      have aux_sym_8036 : c.name k' ∉ ({aux_sym_225 (q k) B.aux_sym_7812, aux_sym_225 (q (k + 1)) B.aux_sym_4378} : Finset aux_sym_247) := by
        rw [aux_sym_7812, aux_sym_4378]
        have a1 := AuxNs4637.aux_lt_lem_1347 aux_sym_5952 hq aux_sym_5010 (show k' < k by omega) (by omega)
        have a2 := AuxNs4637.aux_lt_lem_1347 aux_sym_5952 hq aux_sym_5010 (show k' < k + 1 by omega) (by omega)
        have aux_sym_8407 := aux_sym_5010 k
        have aux_sym_6691 := aux_sym_5010 (k + 1)
        intro hmem
        rcases Finset.mem_insert.1 hmem with h | h
        · have := congrArg Prod.fst h
          simp only [AuxNs423.name, aux_sym_225] at this
          omega
        · have := congrArg Prod.fst (Finset.mem_singleton.1 h)
          simp only [AuxNs423.name, aux_sym_225] at this
          omega
      rw [Renaming.eq_of_finset_lem_117 (B.aux_sym_9758 p) (Finset.disjoint_singleton_right.2 aux_sym_8036) (finset_lem_55 _ _)]
      exact h_step_49089 k' (by omega)
    · intro Γ T S τ hT hS h_step_29174 h_step_8245
      set Y := aux_decl_574 γ (c.X (k + 1)) with hY
      have h_step_13760 : aux_decl_574 γ (c.X k) = c.X k := h_step_49089 k (by omega)
      have h_step_26672 : aux_decl_574 τ (c.X k) = c.X k := aux_eq_lem_16666 h_step_29174 (AuxNs4637.of_finset_lem_336 (hI k aux_sym_11025))
      have form : aux_decl_574 (γ * B.g p) (c.X k) = fun ω =>
          c.X k ω + (((p : ℤ) * aux_sym_1850 Y ω : ℤ) : ZMod (q k)) := by
        rw [AuxNs811.aux_eq_lem_8772, aux_sym_3776]
        funext ω
        have := congrFun h_step_13760 ω
        simp only [aux_decl_574, Function.comp_apply, aux_sym_76] at this ⊢
        rw [this]
        rfl
      have hS' : ∀ ω, |(((p : ℤ) ^ r * S (T ω) : ℤ) : ℝ)| ≤ m := fun ω => by
        refine le_trans ?_ (hS ω)
        have p1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
        push_cast
        rw [pow_succ, abs_mul, abs_mul, abs_mul,
            abs_of_nonneg (by positivity : (0 : ℝ) ≤ (p : ℝ) ^ r),
          abs_of_nonneg (by positivity : (0 : ℝ) ≤ (p : ℝ))]
        have := mul_le_mul_of_nonneg_left p1
          (mul_nonneg (by positivity : (0 : ℝ) ≤ (p : ℝ) ^ r) (abs_nonneg ((S (T ω) : ℝ))))
        linarith
      have h_step_22943 := h_step_13534 T S τ hT hS' h_step_29174 h_step_8245
      rw [aux_sym_6640] at h_step_22943
      have h_step_7392 : AuxNs2909 Y := (AuxNs325.aux_lem_11655 (aux_sym_5010 (k + 1)) _).aux_decl_574 γ
      have h_step_49201 : auxDef_10189 Y (aux_sym_9859 (insert (c.name n) I)) := by
        have aux_sym_7472 : c.name (k + 1) ∈ insert (c.name n) I := by
          rcases Nat.lt_or_ge (k + 1) n with h | h
          · exact Finset.mem_insert_of_mem (hI (k + 1) h)
          · have : k + 1 = n := by omega
            rw [this]
            exact Finset.mem_insert_self _ _
        exact AuxNs1721.aux_lem_5839 (AuxNs6234.aux_lem_9686 (AuxNs4637.of_finset_lem_336 aux_sym_7472) γ)
          (AuxNs4637.of_finset_lem_58 h_step_44239)
      have h_step_9357 : Indep Y fun ω => (p : ℤ) ^ r * S (T ω) :=
        Indep.mono hT.symm h_step_49201 (aux_sym_1069.aux_lem_24822 T fun g => (p : ℤ) ^ r * S g)
      have h_step_43872 := aux_le_lem_4354 h_step_7392 h_step_9357 hS'
      have h_step_15313 : (q n : ℝ) ≤ q (k + 1) := by
        rcases Nat.lt_or_ge (k + 1) n with h | h
        · exact_mod_cast (AuxNs4637.aux_lt_lem_1347 aux_sym_5952 hq aux_sym_5010 h le_rfl).le
        · have : k + 1 = n := by omega
          rw [this]
      have aux_sym_3213 : (0 : ℝ) < q (k + 1) := by
        exact_mod_cast (by linarith [aux_sym_5010 (k + 1)] : 0 < q (k + 1))
      have h_step_32249 : (0 : ℝ) < J := by linarith
      have wrap : m / q (k + 1) ≤ J⁻¹ ^ 5 := by
        rw [div_le_iff₀ aux_sym_3213, inv_pow, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
        linarith
      refine (AuxNs1721.aux_le_lem_3747 fun ω h => ?_).trans
          ((AuxNs1721.aux_le_lem_3054 h_step_22943 (h_step_43872.trans wrap)).trans
        (le_of_eq (by push_cast; ring)))
      by_contra hc
      simp only [not_or, ne_eq, not_not] at hc
      apply h
      rw [form]
      have e1 := hc.1
      have e2 := hc.2
      have lhs : aux_decl_574 τ (fun ω => c.X k ω + (((p : ℤ) * aux_sym_1850 Y ω : ℤ) : ZMod (q k))) ω =
          c.X k ω + (((p : ℤ) * aux_sym_1850 (aux_decl_574 τ Y) ω : ℤ) : ZMod (q k)) := by
        have := congrFun h_step_26672 ω
        simp only [aux_decl_574, Function.comp_apply] at this ⊢
        rw [this]
        rfl
      rw [lhs]
      have aux_sym_7858 : aux_sym_1850 (aux_decl_574 τ Y) ω = aux_sym_1850 Y ω + (p : ℤ) ^ r * S (T ω) := by
        rw [← e2]
        simp only [aux_sym_1850]
        rw [show aux_decl_574 τ Y ω = aux_sym_76 Y (fun ω => (p : ℤ) ^ r * S (T ω)) ω from e1]
      simp only [aux_sym_76, aux_sym_7858]
      push_cast
      ring

theorem of_zmod_dist_lem_10 {p : ℕ} [Fact p.Prime] [NeZero p] {W : zmodPrimeDef_17 p} {n : ℕ} {q : ℕ → ℕ}
    [∀ i, NeZero (q i)] (c : AuxNs423 n q) {I : Finset aux_sym_247} {u : W.M.F} {e m J : ℝ} (aux_sym_5952 : 1 < J)
    (hq : ∀ i < n, (q (i + 1) : ℝ) * J ^ 45 ≤ q i) (aux_sym_5010 : ∀ i, 2 ≤ q i) (hI : ∀ i < n, c.name i ∈ I)
    (hnI : c.name n ∉ I) (hu : aux_sym_34 (aux_sym_9859 I) u) (he : ∀ k : Fin n, dist ((c.box k).g p • u) u ≤ e)
    (hm : m * J ^ 5 ≤ q n) (h_step_15334 : (n : ℝ) ≤ J) (i : Fin n) (x : _ → ZMod (q i))
    (hx : x ∘ aux_sym_9859 (insert (c.name n) I) = c.X i) {a : ℝ≥0} (ha : (a : ℝ) ≤ 2) :
    AuxStruct325 (aux_sym_9859 (insert (c.name n) I)) x (a • u) (n - i) m J (4 * n * e) := by
  intro Γ T S hT hS
  set Z := aux_sym_9859 (insert (c.name n) I) with aux_sym_5944
  have aux_sym_7472 : n - (n - (i : ℕ)) = (i : ℕ) := by omega
  obtain ⟨γ, h_step_44239, h_step_38020, -, h_step_13534⟩ := aux_lem_5379 c aux_sym_5952 hq aux_sym_5010 hI he hm (n - i) (by omega)
  rw [aux_sym_7472] at h_step_13534
  set S' : Γ → ℤ := fun g => S g / (p : ℤ) ^ (n - (i : ℕ))
  have aux_sym_2075 : ∀ ω, (p : ℤ) ^ (n - (i : ℕ)) * S' (T ω) = S (T ω) :=
      fun ω => Int.mul_ediv_cancel' (hS ω).2
  have h_step_15956 : AuxNs2909 Z := of_finset_lem_335 _
  have h_step_27704 : Indep (aux_decl_574 γ Z) T := Indep.mono hT.symm (of_finset_lem_58 h_step_44239)
      (aux_sym_1069.aux_lem_22342 T)
  obtain ⟨γ₁, h_step_28662, h_step_10756⟩ := aux_sym_1069.aux_lem_2523 (h_step_15956.1.aux_sym_352 hT.1)
      ((h_step_15956.aux_decl_574 γ).1.aux_sym_352 hT.1)
    (aux_sym_1069.aux_lem_3397 hT.symm h_step_27704
        (aux_sym_1069.aux_lem_22646 h_step_15956 (h_step_15956.aux_decl_574 γ)) fun _ => rfl)
  have h_step_33300 : Indep (c.X n) (aux_sym_9859 I) :=
    of_finset_lem_76 (finset_lem_55 _ _) (aux_sym_1069.of_finset_lem_354 I)
        (Finset.disjoint_singleton_left.2 hnI)
  have h_step_23877 : Indep (aux_sym_352 (c.X n) (aux_sym_9859 I)) T :=
    Indep.mono hT.symm (AuxNs1721.aux_lem_27302 (of_finset_lem_336 (Finset.mem_insert_self _ _))
      (DistNnrealNs3.aux_lem_31701 (Finset.subset_insert _ _))) (aux_sym_1069.aux_lem_22342 T)
  have h_step_40632 : Indep (c.X n) (aux_sym_352 T (aux_sym_9859 I)) :=
    Indep.mono (aux_lem_14674 h_step_33300 h_step_23877) (aux_sym_1069.aux_lem_22342 _)
      fun ω ω' e => Prod.ext (congrArg Prod.snd e) (congrArg Prod.fst e)
  obtain ⟨τ, h_step_8245, h_step_30769⟩ := aux_eq_lem_12612 (f := fun ω => ((S' (T ω) : ℤ) : ZMod (q n)))
    (AuxNs325.aux_lem_11655 (aux_sym_5010 n) _) h_step_40632
    (AuxNs1721.aux_lem_5839 (aux_sym_1069.aux_lem_24822 T fun g => ((S' g : ℤ) : ZMod (q n)))
      (aux_sym_1069.aux_sym_10186 T (aux_sym_9859 I)))
  have h_step_53543 : aux_decl_574 τ T = T := funext fun ω => congrArg Prod.fst (congrFun h_step_30769 ω)
  have h_step_29174 : aux_decl_574 τ (aux_sym_9859 I) = aux_sym_9859 I := funext fun ω => congrArg Prod.snd (congrFun h_step_30769 ω)
  have h_step_7495 : aux_decl_574 γ₁⁻¹ T = T := by
    calc aux_decl_574 γ₁⁻¹ T = aux_decl_574 γ₁⁻¹ (aux_decl_574 γ₁ T) := by rw [h_step_10756]
      _ = T := aux_eq_lem_908 γ₁ T
  have h1 : aux_decl_574 γ₁ (c.X i) = aux_decl_574 γ (c.X i) := by
    rw [← hx]
    show x ∘ aux_decl_574 γ₁ Z = x ∘ aux_decl_574 γ Z
    rw [h_step_28662]
  have aux_sym_3607 : AuxNs2909 (c.X i) := AuxNs325.aux_lem_11655 (aux_sym_5010 i) _
  have h_step_35628 : (0 : ℝ) < J := by linarith
  refine ⟨γ₁⁻¹ * τ * γ₁, ⟨?_, ?_⟩, ?_⟩
  · rw [AuxNs811.aux_eq_lem_8772, AuxNs811.aux_eq_lem_8772, h_step_10756, h_step_53543, h_step_7495]
  · have h_step_37178 : aux_sym_76 (c.X i) (S ∘ T) = aux_decl_574 γ₁⁻¹ (aux_sym_76 (aux_decl_574 γ₁ (c.X i)) (S ∘ T)) := by
      calc aux_sym_76 (c.X i) (S ∘ T) = aux_sym_76 (aux_decl_574 γ₁⁻¹ (aux_decl_574 γ₁ (c.X i))) (S ∘ aux_decl_574 γ₁⁻¹ T) := by
            rw [aux_eq_lem_908, h_step_7495]
        _ = aux_decl_574 γ₁⁻¹ (aux_sym_76 (aux_decl_574 γ₁ (c.X i)) (S ∘ T)) := rfl
    have aux_sym_2049 : Loc fun ω => aux_decl_574 τ (aux_decl_574 γ₁ (c.X i)) ω ≠ aux_sym_76 (aux_decl_574 γ₁ (c.X i)) (S ∘ T) ω :=
      AuxNs325.aux_sym_9630 ((aux_sym_3607.aux_decl_574 γ₁).aux_decl_574 τ).1 ((aux_sym_3607.aux_decl_574 γ₁).1.aux_sym_352 hT.1)
        fun a b => a ≠ b.1 + ((S b.2 : ℤ) : ZMod (q i))
    rw [hx, AuxNs811.aux_eq_lem_8772, AuxNs811.aux_eq_lem_8772, h_step_37178]
    rw [show (fun ω => aux_decl_574 γ₁⁻¹ (aux_decl_574 τ (aux_decl_574 γ₁ (c.X i))) ω ≠ aux_decl_574 γ₁⁻¹
        (aux_sym_76 (aux_decl_574 γ₁ (c.X i)) (S ∘ T)) ω) =
      aux_decl_574 γ₁⁻¹ (fun ω => aux_decl_574 τ (aux_decl_574 γ₁ (c.X i)) ω ≠ aux_sym_76 (aux_decl_574 γ₁ (c.X i)) (S ∘ T) ω) from rfl,
      aux_eq_lem_7317 γ₁⁻¹ aux_sym_2049, h1]
    have hS' : ∀ ω, |(((p : ℤ) ^ (n - (i : ℕ)) * S' (T ω) : ℤ) : ℝ)| ≤ m := fun ω => by
      rw [aux_sym_2075]; exact (hS ω).1
    have key := h_step_13534 T S' τ hT hS' h_step_29174 h_step_8245
    rw [show (fun ω => (p : ℤ) ^ (n - (i : ℕ)) * S' (T ω)) = S ∘ T from funext aux_sym_2075] at key
    refine key.trans ?_
    have hc : ((n - (i : ℕ) : ℕ) : ℝ) ≤ J := (Nat.cast_le.2 (Nat.sub_le _ _)).trans h_step_15334
    calc ((n - (i : ℕ) : ℕ) : ℝ) * J⁻¹ ^ 5 ≤ J * J⁻¹ ^ 5 :=
          mul_le_mul_of_nonneg_right hc (by positivity)
      _ = J⁻¹ ^ 4 := by field_simp
      _ ≤ J⁻¹ ^ 3 := pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ aux_sym_5952.le)
          (by norm_num)
  · have h_step_51599 : aux_sym_34 Z u := hu.mono (DistNnrealNs3.aux_lem_31701 (Finset.subset_insert _ _))
    have h_step_41678 : γ₁ • u = γ • u := by
      have := h_step_51599 (γ⁻¹ * γ₁) (by rw [AuxNs811.aux_eq_lem_8772, h_step_28662, aux_eq_lem_908])
      rwa [mul_smul, inv_smul_eq_iff] at this
    have h_step_11749 : τ • u = u := hu τ h_step_29174
    have e0 : 0 ≤ e := dist_nonneg.trans (he ⟨0, by omega⟩)
    have hd : dist ((γ₁⁻¹ * τ * γ₁) • u) u ≤ 2 * (n * e) := by
      have conj : dist ((γ₁⁻¹ * τ * γ₁) • u) u = dist (τ • γ₁ • u) (γ₁ • u) := by
        rw [mul_smul, mul_smul, ← _root_.dist_smul γ₁, smul_inv_smul]
      rw [conj, h_step_41678]
      have t1 : dist (τ • γ • u) (τ • u) = dist (γ • u) u := _root_.dist_smul τ _ _
      have t2 := dist_triangle (τ • γ • u) (τ • u) (γ • u)
      rw [t1, h_step_11749, dist_comm u] at t2
      have hr : ((n - (i : ℕ) : ℕ) : ℝ) * e ≤ n * e :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Nat.sub_le _ _)) e0
      linarith
    rw [smul_comm _ a u, aux_sym_10020.dist_eq_of_nnreal_lem]
    have a0 : (0 : ℝ) ≤ a := a.2
    have aux_sym_4572 : 0 ≤ (n : ℝ) * e := by positivity
    calc (a : ℝ) * dist ((γ₁⁻¹ * τ * γ₁) • u) u ≤ a * (2 * (n * e)) :=
          mul_le_mul_of_nonneg_left hd a0
      _ ≤ 2 * (2 * (n * e)) := mul_le_mul_of_nonneg_right ha (by positivity)
      _ = 4 * n * e := by ring

theorem nnreal_le_lem_28 {p : ℕ} {η : ℝ} {l : ℝ≥0} (h : aux_sym_1256.aux_sym_5591 p η l) :
    0 < aux_sym_2232 η l ∧ ((l / aux_sym_2232 η l : ℝ≥0) : ℝ) ≤ 2 := by
  have aux_sym_1247 : (2 : ℝ) ≤ l := h.aux_sym_1247
  have aux_sym_4805 : (l : ℝ) / 2 ≤ lo η l := by
    rw [lo]
    nlinarith [h.aux_sym_2271, h.aux_sym_5940]
  have aux_sym_10720 : 0 < lo η l := by linarith
  have coe : ((aux_sym_2232 η l : ℝ≥0) : ℝ) = lo η l := Real.coe_toNNReal _ aux_sym_10720.le
  refine ⟨by rw [← NNReal.coe_pos, coe]; exact aux_sym_10720, ?_⟩
  rw [NNReal.coe_div, coe, div_le_iff₀ aux_sym_10720]
  linarith

theorem aux_lem_16412 {p : ℕ} [Fact p.Prime] [NeZero p] {W : zmodPrimeDef_17 p} [W.IsDense] {n : ℕ} {l : ℝ≥0}
    {η δ : ℝ}
    {D : AuxNs413 W} (L : AuxNs896 D η l) {q : ℕ → ℕ} [∀ i, NeZero (q i)] (c : AuxNs423 n q)
    {I : Finset aux_sym_247}
    {u : W.M.F} (aux_sym_5649 : aux_sym_1256.aux_sym_5591 p η l) (hI : ∀ i < n, c.name i ∈ I) (hu : aux_sym_34 (aux_sym_9859 I) u)
    (hA : AuxNs4698 L c I δ u) (h_step_40281 : primeFinsetDef_18) (i : Fin n) (x : _ → ZMod (q i))
    (hx : x ∘ aux_sym_9859 (insert (c.name n) I) = c.X i) :
    aux_sym_9554 (aux_sym_9859 (insert (c.name n) I)) x ((l / aux_sym_2232 η l) • u) (fun E => l • L.G (n - i) E) (2 * δ) := by
  set Z := aux_sym_9859 (insert (c.name n) I) with aux_sym_5944
  have h_step_51599 : aux_sym_34 Z u := hu.mono (DistNnrealNs3.aux_lem_31701 (Finset.subset_insert _ _))
  obtain ⟨E', h_step_42058, h_step_43620⟩ := aux_lem_9289 (Fin n → ZMod (p ^ n)) (of_finset_lem_335 (insert (c.name n) I)).1
  let xs : (aux_sym_1797 → Fin n → ZMod (p ^ n)) → Fin n → W.M.F :=
    fun E k => aux_sym_2232 η l • (L.G (n - k)).up n fun ω => E ω k
  have comp : ∀ {E : aux_sym_1797 → Fin n → ZMod (p ^ n)}, AuxNs2909 E → ∀ k, AuxNs2909 fun ω => E ω k :=
    fun {E} hE k => ((aux_iff_lem_1763 (E := fun k ω => E ω k)).1 hE).1 k
  have hxs : ∀ {E : aux_sym_1797 → Fin n → ZMod (p ^ n)}, AuxNs2909 E → ∀ k, AuxNs3846 (xs E k) ∧
      aux_sym_34 (fun ω => E ω k) (xs E k) :=
    fun {E} hE k => ⟨((L.good _).aux_sym_2841.aux_sym_3123 _
        (AuxNs4037.aux_lem_6633 (Nat.sub_le _ _) (comp hE k))).smul _,
      of_nnreal_lem_478 (((L.good (n - k)).aux_sym_2841.eqv.aux_sym_35
          (AuxNs4037.aux_lem_6633 (Nat.sub_le _ _) (comp hE k))).mono
        (aux_sym_1069.aux_lem_24822 (fun ω => E ω k) (aux_sym_27 p (n - k)))) _⟩
  have h_step_30483 : aux_decl_921 Z u = u := AuxNs355.aux_eq_lem_16652 ((aux_lem_5172 Z).1.aux_sym_571 (aux_lem_5172 Z).2) h_step_51599
  have proj : ∀ {E : aux_sym_1797 → Fin n → ZMod (p ^ n)}, AuxNs2909 E → Indep E Z →
      aux_decl_921 (aux_sym_352 (fun ω => E ω i) Z) (aux_sym_1233 L n E ⊞₂ u) = xs E i ⊞₂ u := by
    intro E hE h_step_26938
    have aux_sym_10370 := ((aux_iff_lem_1763 (E := fun k ω => E ω k)).1 hE).2
    have peel : aux_sym_1233 L n E = xs E i ⊞₂ aux_sym_4518 (Finset.univ.erase i) (xs E) :=
      h_step_40281 aux_sym_10370 (hxs hE) (Finset.mem_univ i)
    obtain ⟨𝒦, h_step_11735, hmem, hN⟩ := aux_mem_lem_1470 aux_sym_10370 (hxs hE)
    have aux_sym_3123 : AuxNs3846 (aux_sym_4518 (Finset.univ.erase i) (xs E)) :=
      hN _ (AuxNs5943.aux_sym_4518 ⟨h_step_11735.zero, h_step_11735.smul, h_step_11735.box⟩ fun k _ => hmem k)
    have aux_sym_3414 : aux_sym_34 (fun ω (β : {β // β ≠ i}) => E ω β) (aux_sym_4518 (Finset.univ.erase i) (xs E)) :=
      AuxNs5943.aux_sym_4518 (aux_lem_5172 _).1 fun k hk =>
        (hxs hE k).2.mono fun ω ω' e => congrFun e ⟨k, (Finset.mem_erase.1 hk).1⟩
    have h_step_42065 := AuxNs1266.aux_lem_14674 (E := fun k ω => E ω k) hE i
    have h_step_7825 : Indep (aux_sym_352 (fun ω => E ω i) fun ω (β : {β // β ≠ i}) => E ω β) Z :=
      Indep.mono h_step_26938 (fun ω ω' e => by
        show (E ω i, fun β : {β // β ≠ i} => E ω β) = (E ω' i, fun β : {β // β ≠ i} => E ω' β)
        rw [e]) (aux_sym_1069.aux_lem_22342 Z)
    rw [peel, aux_eq_lem_10843 h_step_42065 h_step_7825 (aux_sym_1069.aux_lem_22342 Z) (hxs hE i).1
        (hxs hE i).2 aux_sym_3123 aux_sym_3414 h_step_51599,
      h_step_30483]
  have h_step_49173 : auxDef_10189 (fun ω (k : Fin n) => aux_sym_4713 (p ^ n) (aux_sym_1850 (c.X k)) ω) Z :=
      fun ω ω' e => funext fun k => by
    have hk : c.X k ω = c.X k ω' := of_finset_lem_336 (Finset.mem_insert_of_mem (hI k k.2)) ω ω' e
    simp only [aux_sym_4713, aux_sym_1850]
    rw [hk]
  obtain ⟨hF₀, h_step_20708⟩ := AuxNs1721.shift h_step_42058 h_step_43620 h_step_49173
  have hF : AuxNs2909 fun ω (k : Fin n) => E' ω k + aux_sym_4713 (p ^ n) (aux_sym_1850 (c.X k)) ω := hF₀
  have h_step_39879 : Indep (fun ω (k : Fin n) => E' ω k + aux_sym_4713 (p ^ n) (aux_sym_1850 (c.X k)) ω) Z := h_step_20708
  have h_step_33693 : auxDef_10189 (fun ω => aux_sym_4713 (p ^ n) (aux_sym_1850 (c.X i)) ω) Z := fun ω ω' e => congrFun (h_step_49173 ω ω' e) i
  have congr : ∀ w : W.M.F, aux_decl_921 (aux_sym_352 (fun ω => E' ω i + aux_sym_4713 (p ^ n) (aux_sym_1850 (c.X i)) ω) Z) w =
      aux_decl_921 (aux_sym_352 (fun ω => E' ω i) Z) w := fun w => aux_eq_lem_9214
    (fun ω ω' e => by
      have e1 := congrArg Prod.fst e
      have e2 := congrArg Prod.snd e
      simp only at e1 e2
      have aux_sym_7858 := h_step_33693 ω ω' e2
      simp only at aux_sym_7858
      exact Prod.ext (show E' ω i + aux_sym_4713 (p ^ n) (aux_sym_1850 (c.X i)) ω =
          E' ω' i + aux_sym_4713 (p ^ n) (aux_sym_1850 (c.X i)) ω' by
        rw [e1, aux_sym_7858]) e2)
    (fun ω ω' e => by
      have e1 := congrArg Prod.fst e
      have e2 := congrArg Prod.snd e
      simp only at e1 e2
      have aux_sym_7858 := h_step_33693 ω ω' e2
      simp only at aux_sym_7858
      rw [aux_sym_7858] at e1
      exact Prod.ext (add_right_cancel e1) e2) w
  have above := hA E' h_step_42058 (Indep.mono h_step_43620 (aux_sym_1069.aux_lem_22342 _)
      (DistNnrealNs3.aux_lem_31701 (Finset.subset_insert _ _)))
  have key : dist (xs (fun ω k => E' ω k + aux_sym_4713 (p ^ n) (aux_sym_1850 (c.X k)) ω) i ⊞₂ u)
      (xs E' i ⊞₂ u) ≤ δ := by
    rw [← proj hF h_step_39879, ← proj h_step_42058 h_step_43620, congr]
    exact (dist_le_lem_83 _ _ _).trans above
  set E₀ : aux_sym_1797 → ZMod (p ^ (n - i)) := aux_sym_27 p (n - i) ∘ fun ω => E' ω i with h_step_35869
  have h_step_13108 : (aux_sym_27 p (n - i) ∘ fun ω => E' ω i + aux_sym_4713 (p ^ n) (aux_sym_1850 (c.X i)) ω) =
      fun ω => E₀ ω + (((x (Z ω)).val : ℕ) : ZMod (p ^ (n - i))) := by
    funext ω
    have h_step_16433 : x (Z ω) = c.X i ω := congrFun hx ω
    simp only [Function.comp_apply, h_step_35869, h_step_16433, aux_sym_4713, aux_sym_1850, Int.cast_natCast]
    rw [aux_sym_3771 (Nat.sub_le _ _), AuxNs4037.zmod_eq_lem_31 (Nat.sub_le _ _)]
  obtain ⟨h_step_48, aux_sym_1514⟩ := nnreal_le_lem_28 aux_sym_5649
  have h_step_7058 : AuxNs2909 E₀ := AuxNs4037.aux_lem_6633 (Nat.sub_le _ _) (comp h_step_42058 i)
  have h_step_19804 : Indep E₀ Z :=
    Indep.mono h_step_43620 (fun ω ω' e => by simp only [h_step_35869, Function.comp_apply, e])
        (aux_sym_1069.aux_lem_22342 Z)
  refine of_dist_lem_10 (of_nnreal_lem_157 (L.good _).aux_sym_2841.eqv l) (of_nnreal_lem_478 h_step_51599 _) h_step_7058 h_step_19804 ?_
  have scale : ∀ y : W.M.F, l • y ⊞₂ (l / aux_sym_2232 η l) • u = (l / aux_sym_2232 η l) • (aux_sym_2232 η l • y ⊞₂ u) :=
      fun y => by
    rw [aux_sym_7451, smul_smul, div_mul_cancel₀ _ h_step_48.ne']
  have d0 : 0 ≤ δ := dist_nonneg.trans key
  rw [scale, scale, aux_sym_10020.dist_eq_of_nnreal_lem]
  have aux_sym_4918 : dist (aux_sym_2232 η l • L.G (n - i)
      (fun ω => E₀ ω + (((x (Z ω)).val : ℕ) : ZMod (p ^ (n - i)))) ⊞₂ u)
      (aux_sym_2232 η l • L.G (n - i) E₀ ⊞₂ u) ≤ δ := by
    rw [← h_step_13108]
    exact key
  calc ((l / aux_sym_2232 η l : ℝ≥0) : ℝ) * _ ≤ ((l / aux_sym_2232 η l : ℝ≥0) : ℝ) * δ :=
        mul_le_mul_of_nonneg_left aux_sym_4918 (by positivity)
    _ ≤ 2 * δ := mul_le_mul_of_nonneg_right aux_sym_1514 d0

end AuxNs4637

theorem aux_lem_15704 (h_step_40281 : primeFinsetDef_18) : AuxNs4637 := by
  intro p _ _ W _ n l θ R t J m η δ e D L q _ c I u hnum aux_sym_5649 hq aux_sym_5010 hI hnI hu hA he hm h_step_15334 i x hx
  have aux_sym_5952 : 1 < J := by nlinarith [hnum.aux_sym_6188.2.1, hnum.aux_sym_6188.2.2]
  exact ⟨AuxNs4637.of_zmod_dist_lem_10 c aux_sym_5952 hq aux_sym_5010 hI hnI hu he hm h_step_15334 i x hx
      (AuxNs4637.nnreal_le_lem_28 aux_sym_5649).2,
    AuxNs4637.aux_lem_16412 L c aux_sym_5649 hI hu hA h_step_40281 i x hx⟩

end aux_sym_5167.E.AuxNs6906

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.E.AuxNs6906
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.aux_sym_1256.AuxNs5947 aux_sym_4249.aux_sym_1256.AuxNs423 aux_sym_10020
open aux_sym_5167.aux_sym_2357 (AuxNs34 aux_decl_268)

namespace AuxNs6589

theorem aux_le_lem_4032 {p : ℕ} [Fact p.Prime] [NeZero p] {s : Sc} {n j : ℕ} (hj : j ≤ n)
    {E : aux_sym_1797 → ZMod (p ^ n)}
    {V : aux_sym_1797 → ℤ} (h : aux_sym_7357 s E V) :
    AuxNs2909 (aux_sym_27 p j ∘ E) ∧ aux_sym_297 (fun ω => (aux_sym_27 p j ∘ E) ω ≠ aux_sym_4713 (p ^ j) V ω) ≤ s.J⁻¹ ^ 4 := by
  refine ⟨h.1.comp (zmod_lem_146 hj), (AuxNs325.aux_le_lem_3747 fun ω aux_sym_8036 heq => aux_sym_8036 ?_).trans h.2⟩
  simp only [Function.comp_apply, aux_sym_27, aux_sym_4713] at heq ⊢
  rw [heq, ZMod.natCast_val, ZMod.cast_intCast (pow_dvd_pow p hj)]

end AuxNs6589

theorem aux_lem_22964 (h_step_19843 : auxDef_11911) (h_step_31005 : logDef_124)
    (h_step_22599 : auxDef_7960) (h_step_29540 : AuxNs1405) : AuxNs6589 := by
  intro K A d C n a s _ _ _ 𝒮 Δ k j Q _ Z x v R B ς e δ b Y hA hs aux_sym_6640 _ hj hQ aux_sym_6589 hR hB hsrc hY hper
  have ok := hs.ok
  have hL : aux_sym_5167.aux_sym_2357.AuxNs6177 s := aux_sym_5167.aux_sym_2357.eventually_iff_lem_15.1 aux_sym_5167.aux_sym_2357.eventually_lem_20 s ok
  obtain ⟨C₁, rfl, aux_sym_903⟩ := aux_sym_5167.aux_sym_2357.zmod_eventually_le_lem (C₀ := 10) hA le_rfl 2
      (aux_sym_5167.aux_sym_2357.aux_sym_326 (by intro _ _; omega))
  obtain ⟨C₂, rfl, h_step_23906⟩ := aux_sym_5167.aux_sym_2357.eventually_dist_le_lem_13 (n := n) (C₀ := 10) hA le_rfl 3
    (aux_sym_5167.aux_sym_2357.aux_sym_326 (by intro _ _; omega))
  have hcop := aux_sym_5167.aux_sym_2357.eventually_iff_lem_15.1
    (aux_sym_5167.aux_sym_2357.aux_sym_1175 (n := n) (C₀ := 10) hA le_rfl 3 (aux_sym_5167.aux_sym_2357.aux_sym_326 (by intro _ _; omega))) s ok
  rw [aux_sym_5167.aux_sym_2357.eventually_iff_lem_15] at aux_sym_903 h_step_23906
  have h_step_4236 : ∀ p, Eqv ((Y p).up n) := fun p g E hE => (hY p).1 g _ (hE.comp (zmod_lem_146 hj))
  have hJ2 : s.J ≤ s.J ^ 2 := le_self_pow₀ (hL.aux_sym_95.trans hL.J) two_ne_zero
  have h_step_17263 : s.lam ^ 138 ≤ s.J := (hL.aux_sym_32 (by have := K.fld_299; omega)).trans ok.2.2.1
  have h3 : R + s.lam * aux_decl_268 s ^ 2 + 2 ≤ s.lam ^ 3 := by
    linarith [hL.aux_le_lem_10110, hL.aux_lem_5955 (show 2 < 3 by omega), hL.aux_le_lem_73 2]
  have hti : s.aux_sym_1530 3 ≤ s.aux_sym_1530 1 := hL.aux_le_lem_7423 (by omega)
  have h_step_30316 := hL.aux_le_lem_8966 3
  have key : ∀ V, AuxNs2627 s n 10 V → (∀ ω, |(V ω : ℝ)| ≤ s.aux_decl_53 n 10 k) →
      ∃ u, IsRat d u (R + s.lam * aux_decl_268 s ^ 2 + 2) (B + s.lam ^ 138) ∧
        aux_sym_5167.aux_sym_2357.AuxNs1031 𝒮 (ς + 2 * s.aux_sym_1530 1) (e + δ + 4) u (fun p => (Y p).up n) V := by
    intro V h_step_34073 hV
    rcases isEmpty_or_nonempty (aux_sym_4191 10 s.J) with hP | ⟨⟨p₀⟩⟩
    · exact ⟨v, aux_sym_6589.mono (by nlinarith [mul_nonneg hL.aux_sym_9855.le (sq_nonneg (aux_decl_268 s))])
          (by linarith [hL.aux_le_lem_73 138]),
        AuxNs6603.mono hper (by linarith [hL.aux_lt_lem_822 1]) fun p => isEmptyElim p⟩
    have aux_sym_5944 := (hsrc p₀).loc
    obtain ⟨g, -, hind⟩ := h_step_22599 (T := fun _ : aux_sym_1797 => ()) (AuxNs325.aux_lem_29309 aux_sym_5944).symm h_step_34073.1
    set V' := aux_decl_574 g V
    have h_step_3235 : Indep V' Z := AuxNs325.aux_lem_28188 hind fun _ _ e => congrArg Prod.fst e
    have h_step_48484 : Loc V' := h_step_34073.1.aux_decl_574 g
    have hW : AuxNs2909 (aux_sym_76 (x ∘ Z) V') := of_zmod_lem_130 (hsrc p₀).aux_sym_4795
        (AuxNs325.aux_lem_28188 h_step_3235.symm fun _ _ e => congrArg x e)
    have h_step_41736 : aux_sym_5167.aux_sym_2357.aux_sym_270 s Q := by
      have h_step_19554 := (h_step_31005 hs).2.2.2.2.2.2.2
      have h_step_17208 : (0 : ℝ) < Q := by exact_mod_cast NeZero.pos Q
      have aux_sym_5417 : Real.log Q ≤ Real.log (size n s 0) := Real.log_le_log h_step_17208 (by exact_mod_cast hQ)
      have h_step_17229 : 0 ≤ Real.log Q := Real.log_nonneg (by exact_mod_cast NeZero.one_le)
      have hn : (1 : ℝ) ≤ n := by exact_mod_cast hs.order
      unfold aux_sym_5167.aux_sym_2357.aux_sym_270
      nlinarith
    obtain ⟨v₁, hv₁, -, aux_sym_3282⟩ := aux_sym_903 s ok _ v R B hW h_step_41736 aux_sym_6589 (by linarith [hL.aux_le_lem_73 2]) hB
    rw [show 3 * 2 + 11 = 17 from rfl] at hv₁
    obtain ⟨w, hw, -, aux_sym_1497⟩ := h_step_23906 s ok 𝒮 V' v₁ _ _
        (fun p => b p ⊞₂ s.aux_sym_9989 • aux_sym_9505 (𝒮 p).W (aux_sym_76 (x ∘ Z) V')) h_step_48484 hv₁
      (by linarith) (by linarith [hL.aux_sym_32 (show 17 ≤ 138 by omega)])
    rw [show 30 * 3 + 47 = 137 from rfl] at hw
    have lift : aux_sym_5167.aux_sym_2357.AuxNs1031 𝒮 (ς + 2 * s.aux_sym_1530 1) (e + δ + 4) w (fun p => (Y p).up n) V' := by
      refine AuxNs6603.mono ((hper.aux_decl_400 aux_sym_3282).aux_decl_400 aux_sym_1497) (by linarith) ?_
      rintro p ⟨⟨⟨hpe, hpd⟩, hp₁⟩, hp₂⟩ E hE
      obtain ⟨h_step_50981, h_step_36968⟩ := AuxNs6589.aux_le_lem_4032 hj hE
      have aux_sym_3679 := h_step_29540 ((h_step_19843 hs) p).1 hj (hsrc p) (hY p) hpd V' h_step_3235
        (fun ω => by have := hV (g.1.symm ω); simp only [V', aux_decl_574, Function.comp_apply];
                       linarith) _ h_step_50981 h_step_36968
      have h_step_3314 : (𝒮 p).aux_decl_62 (b p ⊞₂ s.aux_sym_9989 • aux_sym_9505 (𝒮 p).W (aux_sym_76 (x ∘ Z) V')) =
          (𝒮 p).aux_decl_62 (b p) ⊞₂ s.aux_sym_9989 • aux_sym_9505 (A.res p.1) (aux_sym_76 (x ∘ Z) V') := by
        rw [AuxNs2966.aux_eq_lem_1073, AuxNs2966.eq_of_nnreal_lem_250, AuxNs2966.aux_eq_lem_12468 _ hW.1]
      rw [h_step_3314] at hp₂
      have hb := dist_lem_19 (A.auxDef_6224 p.1 v) (s.aux_sym_9989 • aux_sym_9505 (A.res p.1) (aux_sym_76 (x ∘ Z) V')) ((𝒮 p).aux_decl_62 (b p))
        (s.aux_sym_9989 • aux_sym_9505 (A.res p.1) (aux_sym_76 (x ∘ Z) V'))
      rw [dist_self] at hb
      rw [← (𝒮 p).dist_eq_lem_118] at aux_sym_3679
      have := dist_triangle (A.auxDef_6224 p.1 w) ((𝒮 p).aux_decl_62 (nnrealDef_212 Z x (b p) s.aux_sym_9989 V'))
          ((𝒮 p).aux_decl_62 ((Y p).up n E))
      have := dist_triangle (A.auxDef_6224 p.1 v₁) (A.auxDef_6224 p.1 v ⊞₂ s.aux_sym_9989 • aux_sym_9505 (A.res p.1) (aux_sym_76 (x ∘ Z) V'))
        ((𝒮 p).aux_decl_62 (b p) ⊞₂ s.aux_sym_9989 • aux_sym_9505 (A.res p.1) (aux_sym_76 (x ∘ Z) V'))
      change dist _ ((𝒮 p).aux_decl_62 (nnrealDef_212 Z x (b p) s.aux_sym_9989 V')) ≤ _ at hp₂
      change dist _ ((𝒮 p).aux_decl_62 ((Y p) (aux_sym_27 p.1 j ∘ E))) ≤ _ at aux_sym_3679
      change dist _ ((𝒮 p).aux_decl_62 ((Y p) (aux_sym_27 p.1 j ∘ E))) ≤ _
      linarith
    refine ⟨g⁻¹ • w, (hw.g hA g⁻¹).mono (by linarith) ?_, ?_⟩
    · linarith [hL.aux_le_lem_7807 (show 17 < 138 by omega) (show 137 < 138 by omega)]
    · have back : aux_decl_574 g⁻¹ V' = V := funext fun ω => congrArg V (g.1.symm_apply_apply ω)
      simpa only [back] using lift.g h_step_4236 h_step_48484 g⁻¹
  refine ⟨?_, key⟩
  have : NeZero (s.aux_decl_53 n 10 k) := ⟨by have := s.aux_le_lem_3922 n 10 k; omega⟩
  have h_step_34073 := (aux_sym_5167.aux_sym_2357.eventually_iff_lem_15.1 (aux_sym_5167.aux_sym_2357.eventually_le_lem_2 (C₀ := 10) n le_rfl)) s
      ok k 0 aux_sym_6640
  obtain ⟨u, hu, lift⟩ := key _ h_step_34073 fun ω => by
    have := ZMod.val_lt (aux_sym_271 (s.aux_decl_53 n 10 k) 0 ω)
    rw [aux_sym_1850, abs_of_nonneg (by positivity)]
    exact_mod_cast this.le
  choose E₀ h_step_35869 using aux_sym_5167.aux_sym_2357.eventually_iff_lem_15.1 aux_sym_5167.aux_sym_2357.zmod_eventually_exists_lem s ok h_step_34073
  have aux_sym_1175 := hcop 𝒮 u _ _ (fun p => (Y p).up n (E₀ p)) hu h3 (by linarith)
  refine (lift.aux_decl_400 aux_sym_1175).mono (by linarith) fun p hp E hE => ?_
  obtain ⟨h_step_50981, -⟩ := AuxNs6589.aux_le_lem_4032 hj (h_step_35869 p)
  obtain ⟨g, rfl⟩ := conj' h_step_50981.1 hE.1 fun c => (h_step_50981.2 c).trans (hE.2 c).symm
  rw [← (hY p).1 g _ h_step_50981, (aux_eq_lem_6955 g _).1]
  have := hp.1 _ (h_step_35869 p)
  have := hp.2
  linarith

end aux_sym_5167.E.AuxNs6906

end

end
