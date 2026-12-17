import Proofs.Measure.MeasurableMeasureZmod5
import Proofs.Topology.ZmodPrimeTendstoLe
import Proofs.Measure.MeasureZmodPrimeLe30

section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace aux_sym_5167.E.AuxNs5582
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_4249.AuxNs1028.AuxNs5013 aux_sym_10020

abbrev aux_sym_36 (t : ℝ) : ℝ := t⁻¹ ^ 2
theorem aux_lem_23256 {t : ℝ} (h : 3 ≤ t) : 0 < aux_sym_36 t ∧ aux_sym_36 t < 1 / 4 := by
  refine ⟨by positivity, ?_⟩
  rw [aux_sym_36, inv_pow, inv_lt_comm₀ (by positivity) (by norm_num)]
  nlinarith
abbrev aux_sym_7722 (b : ℕ) (t : ℝ) : ℕ := ⌈t ^ b⌉₊
theorem aux_le_lem_9632 {b : ℕ} {t : ℝ} : t ^ b ≤ aux_sym_7722 b t := Nat.le_ceil _
abbrev finsetDef_294 (A : aux_sym_279) (n : ℕ) (J t : ℝ) (Λ : Finset ℝ) : Type 1 :=
  ∀ p : Nat.Primes, J ^ 10 ≤ (p : ℕ) → (p : ℕ) ≤ 2 * J ^ 10 →
      aux_sym_1256.AuxNs1114 (p := p) (A.res p) n (aux_sym_36 t) Λ

variable {A : aux_sym_279} (d : AuxNs273 A) {n : ℕ} {J t : ℝ} {Λ : Finset ℝ} (𝒥 : finsetDef_294 A n J t Λ)

open Classical in
def AuxNs1031 (C : ℕ) (l : Λ) (j : Fin n) (z : ℝ) (L : aux_sym_1797 → ℤ) (y : A.M.F) (aux_sym_8494 : Finset ℕ) : Prop :=
  A.AuxNs1526 y ∧ y.aux_sym_181 = 0 ∧ y.step (t + 2) = ⊥ ∧ y.step (-(t + 2)) = ⊤ ∧
    d.D y ≤ (1 + 3 / √t) * (j + 1) * aux_sym_1256.lo (aux_sym_36 t) l * aux_sym_1256.aux_sym_197 (aux_sym_36 t) * z + t ^ C ∧
    (aux_sym_8494.card : ℝ) ≤ t⁻¹ ^ 5 * aux_sym_5528 J ∧
    ∀ (p : Nat.Primes) h h', p.1 ∉ aux_sym_8494 → ∀ (E : aux_sym_1797 → ZMod ((p : ℕ) ^ n)) (I : Finset aux_sym_247), AuxNs2909 E →
      aux_sym_384.aux_sym_7508 (Setoid.ker E) I → aux_sym_384.aux_sym_7508 (Setoid.ker L) I → aux_sym_1256.finsetDef_295 I (fun ω => E ω ≠ L ω) ≤
          J⁻¹ ^ 4 →
      dist (A.auxDef_6224 p y) ((𝒥 p h h').comb (fun _ : Unit => E) fun q => if q.2 =
          (l, j) then 1 else 0) ≤
        2 * t⁻¹ ^ 5

abbrev aux_sym_10288 (t : ℝ) (Λ : Finset ℝ) : ℝ := ∑ l ∈ Λ, aux_sym_1256.lo (aux_sym_36 t) l ^ 2 * aux_sym_1256.aux_sym_197 (aux_sym_36 t)
abbrev aux_sym_4666 (t : ℝ) (Λ : Finset ℝ) : ℝ := ∑ l ∈ Λ, aux_sym_1256.lo (aux_sym_36 t) l * aux_sym_1256.aux_sym_197 (aux_sym_36 t)

structure AuxNs4072 (b C : ℕ) (J t : ℝ) (Λ : Finset ℝ)
    (ζ : ∀ P : Nat.Primes, AuxNs5297 (p := P) (A.res P) n) : Prop where
  aux_sym_9646 : 3 ≤ t
  mem : ∀ l ∈ Λ, 0 < l ∧ aux_sym_1256.aux_sym_231 (aux_sym_36 t) l ≤ t ^ b
  card : (Λ.card : ℝ) ≤ 2 * t ^ 2
  aux_sym_5969 : ∃ 𝒥 : finsetDef_294 A n J t Λ, (∀ P h h', (𝒥 P h h').zmodDistNnrealDef_4 ∧ @ζ P =
      @aux_sym_2084 _ _ _ _ _ _ _ (𝒥 P h h')) ∧
    ∀ (l : Λ) (j : Fin n) (z : ℝ) (L : aux_sym_1797 → ℤ), C * t ≤ z → z ≤ 2 * J → aux_sym_1256.AuxNs131 J z L →
      ∃ y aux_sym_8494, AuxNs1031 d 𝒥 C l j z L y aux_sym_8494

structure ZmodDistLogStruct (c : ℝ) (b C : ℕ) (J t κ : ℝ) (ζ : ∀ P : Nat.Primes, AuxNs5297 (p := P) (A.res P) n)
    (j : Fin n) (z : ℝ)
    (L : aux_sym_1797 → ℤ) (y : A.M.F) (aux_sym_8494 : Finset ℕ) (err : Nat.Primes → ℝ) : Prop where
  mean : |y.aux_sym_181| ≤ 4 * t ^ 2
  aux_sym_4207 : ∀ P, 0 ≤ err P
  height : ∀ T : Finset Nat.Primes, d.D y + ∑ P ∈ T, err P * Real.log P ≤
    (1 + 3 / √t) * (j + 1) * κ * z +
      2 * t ^ 2 * (t ^ b * t ^ C + 2 * c * (t ^ (b + 5)) ^ 2)
  card_fld_2 : (aux_sym_8494.card : ℝ) ≤ 2 * t⁻¹ ^ 3 * aux_sym_5528 J
  red : ∀ P : Nat.Primes, J ^ 10 ≤ (P : ℕ) → (P : ℕ) ≤ 2 * J ^ 10 → P.1 ∉ aux_sym_8494 →
    ∀ E : Unit → aux_sym_1797 → ZMod ((P : ℕ) ^ n), (AuxNs2909 fun ω α => E α ω) →
    (aux_sym_297 fun ω => ∃ α, E α ω ≠ (L ω : ZMod _)) ≤ J⁻¹ ^ 4 →
             dist (A.auxDef_6224 P y) (ζ P E (Pi.single ((), j) 1)) ≤
      2 * t ^ 2 * (2 + t ^ b * (2 * t⁻¹ ^ 5) + √(8 * t ^ (b + 5) * err P))

variable {d 𝒥} {C : ℕ} {l : Λ} {j : Fin n} {z : ℝ} {L : aux_sym_1797 → ℤ} {y : A.M.F} {aux_sym_8494 : Finset ℕ}

theorem AuxNs1031.aux_sym_7862 (h : AuxNs1031 d 𝒥 C l j z L y aux_sym_8494) : y.AuxNs381 (t + 2) :=
  ⟨fun _ ha => top_le_iff.1 (h.2.2.2.1.ge.trans (y.anti ha)),
    fun _ ha => le_bot_iff.1 ((y.anti ha.le).trans h.2.2.1.le)⟩

open Classical in
theorem AuxNs1031.aux_sym_27 (h : AuxNs1031 d 𝒥 C l j z L y aux_sym_8494) (hL : Loc L) {P : Nat.Primes} (h₁ h₂)
    (hP : P.1 ∉ aux_sym_8494)
    {E : Unit → aux_sym_1797 → ZMod ((P : ℕ) ^ n)} (hE : AuxNs2909 fun ω α => E α ω)
    (hat : (aux_sym_297 fun ω => ∃ α, E α ω ≠ (L ω : ZMod _)) ≤ J⁻¹ ^ 4) :
    dist (A.auxDef_6224 P y) ((𝒥 P h₁ h₂).comb E fun q => if q.2 = (l, j) then 1 else 0) ≤
        2 * t⁻¹ ^ 5 := by
  have h_step_42058 : AuxNs2909 (E ()) := (aux_sym_1256.aux_iff_lem_1763.1 hE).1 ()
  obtain ⟨I, hI⟩ := h_step_42058.1.aux_sym_352 hL
  have aux_sym_6275 : DependsOn (E ()) (I : Set aux_sym_247) := fun _ _ e => congrArg Prod.fst (hI e)
  have aux_sym_5214 : DependsOn L (I : Set aux_sym_247) := fun _ _ e => congrArg Prod.snd (hI e)
  have dep : DependsOn (fun ω => E () ω ≠ L ω) (I : Set aux_sym_247) := fun _ _ e => by
    simp only [aux_sym_6275 e, aux_sym_5214 e]
  refine h.2.2.2.2.2.2 P h₁ h₂ hP (E ()) I h_step_42058 (aux_sym_1256.iff_of_finset_lem_54.1 aux_sym_6275)
      (aux_sym_1256.iff_of_finset_lem_54.1 aux_sym_5214) ?_
  rw [← aux_sym_1256.eq_of_finset_lem_196 dep]
  exact (AuxNs594.aux_le_lem_3747 fun ω hω => ⟨(), hω⟩).trans hat

theorem AuxNs4072.aux_exists_lem_80 {c : ℝ} (hA : d.aux_decl_646 c) {b : ℕ} {ζ} (h : AuxNs4072 d b C J t Λ ζ)
    (j : Fin n)
    (hz : C * t ≤ z) (hz' : z ≤ 2 * J) (size : aux_sym_1256.AuxNs131 J z L) : ∃ y aux_sym_8494 err,
      (A.AuxNs1526 y ∧ aux_sym_10033.AuxNs2652 y ⌊t ^ (b + 5)⌋₊) ∧
          ZmodDistLogStruct d c b C J t (aux_sym_10288 t Λ) ζ j z L y aux_sym_8494 err := by
  classical
  obtain ⟨ht, mem, card, 𝒥, hζ, h⟩ := h
  obtain ⟨hη, aux_sym_600⟩ := aux_lem_23256 ht
  have hΛ : ∀ l ∈ Λ, 0 ≤ aux_sym_1256.lo (aux_sym_36 t) l ∧ aux_sym_1256.lo (aux_sym_36 t) l ≤ t ^ b := fun l hl =>
    ⟨mul_nonneg (mem l hl).1.le (by linarith),
      le_trans (mul_le_mul_of_nonneg_left (by linarith) (mem l hl).1.le) (mem l hl).2⟩
  have hL := size.aux_decl_367
  choose y₀ h_step_47588 lift using fun l => h l j z L hz hz' size
  choose y₁ fin aux_sym_5829 ht₁ aux_sym_3679 using fun l : Λ =>
    dist_le_of_nnreal_lem_53 d (lift l).1 (lift l).aux_sym_7862 (aux_sym_1256.lo (aux_sym_36 t) l).toNNReal
  have coe : ∀ l : Λ, ((aux_sym_1256.lo (aux_sym_36 t) l).toNNReal : ℝ) = aux_sym_1256.lo (aux_sym_36 t) l :=
      fun l => Real.coe_toNNReal _ (hΛ l l.2).1
  simp only [coe] at aux_sym_5829 ht₁
  have t₀ : 0 < t := by linarith
  have h_step_49928 : ((Finset.univ : Finset Λ).card : ℝ) ≤ 2 * t ^ 2 := by simpa using card
  have aux_sym_10853 : ∀ {f : Λ → ℝ} {m : ℝ}, 0 ≤ m → (∀ l, f l ≤ m) → ∑ l, f l ≤ 2 * t ^ 2 * m :=
      fun hm hf =>
    (Finset.sum_le_card_nsmul _ _ _ fun l _ => hf l).trans
      ((nsmul_eq_mul _ _).trans_le (mul_le_mul_of_nonneg_right h_step_49928 hm))
  have range := aux_le_lem_46 ht b h_step_49928
  have floor : (⌊t ^ (b + 5)⌋₊ : ℝ) ≤ t ^ (b + 5) := Nat.floor_le (by positivity)
  obtain ⟨y, err, aux_sym_1053, sum⟩ := card_exists_of_finset_lem d y₁ hA (r := ⌈t ^ b * (t + 2)⌉₊ + 1)
    (Nat.le_floor (by exact_mod_cast one_le_pow₀ (by linarith : 1 ≤ t))) fin
    (fun l => (aux_sym_5829 l).aux_sym_224 (by gcongr; exact (hΛ l l.2).2)) Finset.univ range
  refine ⟨y, Finset.univ.biUnion h_step_47588, err, ⟨sum.fin, aux_sym_1053.aux_sym_224 range⟩, ?_, sum.aux_sym_4207,
      fun T => ?_, ?_,
    fun P h₁ h₂ hP E hE hat => ?_⟩
  ·
    have one : ∀ l, |(y₁ l).aux_sym_181| ≤ 2 := fun l => by
      have := (aux_sym_6440.dist_le_lem_339 (AuxNs2793.aux_sym_1852 A) _ _).trans (aux_sym_3679 l)
      rwa [aux_sym_6440.aux_sym_1080, (lift l).2.1, mul_zero, sub_zero] at this
    rw [sum.mean]
    linarith [Finset.abs_sum_le_sum_abs (fun l => (y₁ l).aux_sym_181) Finset.univ, aux_sym_10853 zero_le_two one]
  ·
    have one : ∀ l : Λ, d.D (y₁ l) - (1 + 3 / √t) * (j + 1) *
        (aux_sym_1256.lo (aux_sym_36 t) l ^ 2 * aux_sym_1256.aux_sym_197 (aux_sym_36 t)) * z ≤
        t ^ b * t ^ C := fun l => by
      linarith [ht₁ l, mul_le_mul_of_nonneg_left (lift l).2.2.2.2.1 (hΛ l l.2).1,
        mul_le_mul_of_nonneg_right (hΛ l l.2).2 (pow_pos t₀ C).le]
    have all := aux_sym_10853 (by positivity) one
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
      Finset.sum_coe_sort Λ fun l => aux_sym_1256.lo (aux_sym_36 t) l ^ 2 * aux_sym_1256.aux_sym_197 (aux_sym_36 t)] at all
    have aux_sym_2476 : (Finset.univ : Finset Λ).card * (2 * c * (⌊t ^ (b + 5)⌋₊ : ℝ) ^ 2) ≤
        2 * t ^ 2 * (2 * c * (t ^ (b + 5)) ^ 2) := by
      have := hA.nonneg
      gcongr
    linarith [sum.height T]
  ·
    have union : ((Finset.univ.biUnion h_step_47588).card : ℝ) ≤ ∑ l, ((h_step_47588 l).card : ℝ) := by
      exact_mod_cast Finset.card_biUnion_le
    refine union.trans ((aux_sym_10853 (by positivity) fun l => (lift l).2.2.2.2.2.1).trans_eq ?_)
    change 2 * t ^ 2 * (t⁻¹ ^ 5 * _) = 2 * t⁻¹ ^ 3 * _
    field_simp
  ·
    have zero : (𝒥 P h₁ h₂).comb E 0 = 0 := by simpa using (𝒥 P h₁ h₂).aux_sym_9718 E 0 0 hE
    have main := sum.red P ((𝒥 P h₁ h₂).comb E)
      (fun l => (aux_sym_1256.lo (aux_sym_36 t) l).toNNReal • fun q => if q.2 =
          (l, j) then (1 : ℝ≥0) else 0) zero
      fun u v => (𝒥 P h₁ h₂).aux_sym_10549 E u v hE
    have one : ∀ l : Λ, dist (A.auxDef_6224 P (y₁ l)) ((𝒥 P h₁ h₂).comb E
        ((aux_sym_1256.lo (aux_sym_36 t) l).toNNReal • fun q => if q.2 = (l, j) then (1 : ℝ≥0) else 0)) ≤
        2 + t ^ b * (2 * t⁻¹ ^ 5) := fun l => by
      have round := ((aux_sym_279.aux_lem_20003 P).dist_le_mul _ _).trans ((one_mul _).trans_le (aux_sym_3679 l))
      have red := (lift l).aux_sym_27 hL h₁ h₂ (fun hb =>
          hP (Finset.mem_biUnion.2 ⟨l, Finset.mem_univ l, hb⟩)) hE hat
      rw [(𝒥 P h₁ h₂).aux_sym_9718 E _ _ hE]
      rw [aux_sym_279.eq_of_nnreal_lem_449] at round
      refine (dist_triangle _ _ _).trans (add_le_add round ?_)
      rw [aux_sym_10020.dist_eq_of_nnreal_lem, coe]
      exact mul_le_mul (hΛ l l.2).2 red dist_nonneg (by positivity)
    have aux_sym_3781 : (Finset.univ : Finset Λ).card * √(8 * (⌊t ^ (b + 5)⌋₊ : ℝ) * err P) ≤
        2 * t ^ 2 * √(8 * t ^ (b + 5) * err P) := by
      have := sum.aux_sym_4207 P
      gcongr
    rw [(hζ P h₁ h₂).2, aux_sym_2084, nnreal_sum_eq_lem_2]
    linarith [aux_sym_10853 (by positivity) one]

open aux_sym_4249.AuxNs4096 aux_sym_4249.AuxNs4096.AuxNs3623 in
theorem aux_le_lem_4128 {b : ℕ} {θ : ℝ} (h0 : 1 / 2 ≤ θ) (h1 : θ < 1) (hb : 3 ≤ b) (ht : 3 ≤ t)
    (small : 3 * aux_sym_36 t < 1 - θ) (range : t ^ b ≤ J) (aux_sym_5952 : 2 ≤ J)
    (aux_sym_5969 : aux_sym_5167.aux_sym_2357.AuxNs2910 d (fun p _ _ _ 𝒥 => AuxNs1004 (p := p) 𝒥) n 10 2 b C J t) :
    ∃ ζ ζ' : ∀ P : Nat.Primes, AuxNs5297 (p := P) (A.res P) n,
        AuxNs4072 d b C J t (aux_sym_8493 θ (aux_sym_36 t) (t ^ b)) ζ ∧
      ∀ P : Nat.Primes, J ^ 10 ≤ (P : ℕ) → (P : ℕ) ≤ 2 * J ^ 10 →
        AuxNs5031 (aux_sym_36 t) (aux_sym_8493 θ (aux_sym_36 t) (t ^ b)) (aux_sym_7722 b t) (ζ' P) (ζ P) := by
  classical
  obtain ⟨hη, aux_sym_600⟩ := aux_lem_23256 ht
  have hL : 0 < t ^ b := by positivity
  have mem := aux_le_lem_2175 h0 h1 hη aux_sym_600 hL
  have pos : ∀ l ∈ aux_sym_8493 θ (aux_sym_36 t) (t ^ b), 0 < l :=
      fun l hl => (half_pos hL).trans_le (mem l hl).1
  obtain ⟨𝒥, hKN, lifts⟩ := aux_sym_5969 (aux_sym_8493 θ (aux_sym_36 t) (t ^ b)) (fun l hl => ⟨(mem l hl).1,
    le_trans (le_mul_of_one_le_right (pos l hl).le (by linarith)) (mem l hl).2⟩)
        (aux_le_lem_2636 h0 hη aux_sym_600 hL)
  have low : 27 ≤ t ^ b :=
    le_trans (by norm_num) ((pow_le_pow_left₀ (by norm_num) ht 3).trans
        (pow_le_pow_right₀ (by linarith) hb))
  have high : 2 * t ^ b ≤ J ^ 10 := by
    nlinarith [pow_le_pow_right₀ (by linarith : 1 ≤ J) (by norm_num : 2 ≤ 10)]
  choose ζ' aux_sym_5309 using fun (P : Nat.Primes) (h : J ^ 10 ≤ (P : ℕ) ∧ (P : ℕ) ≤ 2 * J ^ 10) =>
    exists_of_prime_nnreal_lem (hKN P h.1 h.2).2 hη.le (aux_nonempty_lem_72 h0 h1 hη aux_sym_600 hL small)
      (aux_mem_lem_2692 h0 h1 hη aux_sym_600 low (high.trans h.1)) (card_le_lem_118 h0 h1 hη aux_sym_600)
          (lam := (aux_sym_7722 b t))
      fun l hl => (mem l hl).2.trans aux_le_lem_9632
  refine ⟨fun P => if h : J ^ 10 ≤ (P : ℕ) ∧ (P : ℕ) ≤
      2 * J ^ 10 then aux_sym_2084 (𝒥 P h.1 h.2) else fun _ _ => 0,
    fun P => if h : J ^ 10 ≤ (P : ℕ) ∧ (P : ℕ) ≤ 2 * J ^ 10 then ζ' P h else fun _ _ => 0,
    ⟨ht, fun l hl => ⟨pos l hl, (mem l hl).2⟩, (card_le_lem_288 h0 h1 hη aux_sym_600).trans_eq ?_, 𝒥,
      fun P h h' => ⟨(hKN P h h').1, ?_⟩, lifts⟩, fun P h h' => ?_⟩
  · rw [aux_sym_36, inv_pow, div_inv_eq_mul]
  · funext σ _
    exact dite_eq_left ⟨h, h'⟩
  · refine (aux_sym_5309 P ⟨h, h'⟩).congr ?_ ?_ <;> funext σ _ <;> exact dite_eq_left ⟨h, h'⟩

end aux_sym_5167.E.AuxNs5582
