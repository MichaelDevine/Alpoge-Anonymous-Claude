module

public import Proofs.Convex.ConvexMeasureIntegralDefs
import Proofs.Finset.FinsetIff3
import Proofs.Finset.ExpLogFinset10
import Proofs.Finset.FinsetSumProdLe5
import Proofs.Measure.MeasureIntegrableIntegralEq61

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace aux_sym_4249.AuxNs65

abbrev aux_decl_75 (I : Finset auxDef_9505) : Type := (n : I) → Fin (AuxClass.size (n : auxDef_9505))

def aux_sym_8238 (I : Finset auxDef_9505) (j : ℕ) : Type :=
  {ω : Fin (2 ^ j) → aux_decl_75 I // ∀ a, #{i | ω i = a} * Fintype.card (aux_decl_75 I) = 2 ^ j}

instance (I : Finset auxDef_9505) (j : ℕ) : Fintype (aux_sym_8238 I j) := inferInstanceAs (Fintype {_ω // _})
instance (I : Finset auxDef_9505) (j : ℕ) : DecidableEq (aux_sym_8238 I j) :=
  inferInstanceAs (DecidableEq {_ω // _})

abbrev AuxNs1832 (I : Finset auxDef_9505) (j : ℕ) : Type := Fin (2 ^ j) → Finset (aux_decl_75 I)

variable {I J : Finset auxDef_9505} {j : ℕ}

open Classical in
def aux_sym_205 (Y : aux_sym_384 auxDef_9505) (a : aux_decl_75 I) : Finset (aux_decl_75 I) :=
  univ.filter fun b => Y (aux_sym_383 I a) (aux_sym_383 I b)

def aux_sym_8238.aux_sym_5829 (Y : aux_sym_384 auxDef_9505) (ω : aux_sym_8238 I j) : AuxNs1832 I j := fun i => aux_sym_205 Y (ω.1 i)

def aux_sym_9555 (Y : aux_sym_384 auxDef_9505) (I : Finset auxDef_9505) (j : ℕ) : ℝ :=
  Real.log #(univ.image (aux_sym_8238.aux_sym_5829 Y : aux_sym_8238 I j → AuxNs1832 I j))

def aux_sym_2064 (I : Finset auxDef_9505) (j : ℕ) : ℝ := Real.log (Fintype.card (aux_sym_8238 I j))

def aux_sym_197 (j : ℕ) : ℝ := √(2 / 2 ^ j)

def integralFinsetDef_2 (x : aux_sym_1917 auxDef_9505) (I : Finset auxDef_9505) (j : ℕ) : ℝ :=
  aux_sym_197 j / 2 * ∫ t in Set.Ioi (0 : ℝ), aux_sym_9555 (x t) I j

def AuxNs6574 (x : aux_sym_1917 auxDef_9505) (E : Finset ℝ) : Prop :=
  (∀ e ∈ E, 0 < e) ∧ ∀ s t, 0 < s → s ≤ t → (∀ e ∈ E, e < s ∨ t ≤ e) → x s = x t

theorem aux_sym_8238.aux_lem_590 (g : Equiv.Perm (Fin (2 ^ j))) (ω : aux_sym_8238 I j) (a : aux_decl_75 I) :
    #{i | ω.1 (g⁻¹ i) = a} * Fintype.card (aux_decl_75 I) = 2 ^ j :=
  AuxNs4541.AuxNs1110.aux_lem_22176 ω.2 g⁻¹ a

instance : MulAction (Equiv.Perm (Fin (2 ^ j))) (aux_sym_8238 I j) where
  smul g ω := ⟨fun i => ω.1 (g⁻¹ i), ω.aux_lem_590 g⟩
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

theorem aux_sym_8238.aux_eq_lem_7601 (g : Equiv.Perm (Fin (2 ^ j))) (ω : aux_sym_8238 I j) (i) :
    (g • ω).1 i = ω.1 (g⁻¹ i) := rfl

theorem aux_sym_8238.aux_eq_lem_13712 (Y : aux_sym_384 auxDef_9505) (g : Equiv.Perm (Fin (2 ^ j))) (ω : aux_sym_8238 I j) :
    (g • ω).aux_sym_5829 Y = fun i => ω.aux_sym_5829 Y (g⁻¹ i) := rfl

theorem aux_sym_8238.aux_lem_20832 (h : I ⊆ J) (ω : aux_sym_8238 J j) (a : aux_decl_75 I) :
    #{i | (fun n : I => ω.1 i ⟨n, h n.2⟩) = a} * Fintype.card (aux_decl_75 I) = 2 ^ j :=
  AuxNs4541.AuxNs1110.map (A := aux_decl_75 J) (B := aux_decl_75 I) (r := fun b (n : I) => b ⟨n, h n.2⟩)
    ω.2 (AuxNs4541.card_of_finset_lem_12 (X := fun n : auxDef_9505 => Fin (AuxClass.size n)) h) a

def aux_sym_8238.aux_sym_81 (h : I ⊆ J) (ω : aux_sym_8238 J j) : aux_sym_8238 I j :=
  ⟨fun i n => ω.1 i ⟨n, h n.2⟩, ω.aux_lem_20832 h⟩

private theorem card_eq_lem_55 (h : #I ≤ j) :
    Fintype.card (Fin (2 ^ j)) = 2 ^ (j - #I) * Fintype.card (aux_decl_75 I) := by
  have : ∀ n : I, Fintype.card (Fin (AuxClass.size (n : auxDef_9505))) = 2 := fun _ => Fintype.card_fin 2
  rw [Fintype.card_fin, Fintype.card_pi, Finset.prod_congr rfl fun n _ => this n, prod_const,
    card_univ, Fintype.card_coe, ← pow_add, Nat.sub_add_cancel h]

private theorem aux_eq_lem_107 (a : aux_decl_75 I) (n : I) : aux_sym_383 I a n = a n := by
  simp [aux_sym_383]

private theorem aux_injective_lem_8 : Function.Injective (aux_sym_383 I : aux_decl_75 I → auxDef_77 auxDef_9505) :=
  fun a b h => funext fun n => by simpa [aux_eq_lem_107] using congrFun h n

private theorem aux_iff_lem_71 {Y : aux_sym_384 auxDef_9505} {a b : aux_decl_75 I} :
    aux_sym_205 Y a = aux_sym_205 Y b ↔ Y (aux_sym_383 I a) (aux_sym_383 I b) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have hb : b ∈ aux_sym_205 Y b := by simp [aux_sym_205]
    rw [← h] at hb
    simpa [aux_sym_205] using hb
  · ext c
    simp only [aux_sym_205, mem_filter, mem_univ, true_and]
    exact ⟨Y.trans' (Y.symm' h), Y.trans' h⟩

private theorem aux_sym_8238.aux_iff_lem_904 {Y : aux_sym_384 auxDef_9505} {ω ω' : aux_sym_8238 I j} :
    ω.aux_sym_5829 Y = ω'.aux_sym_5829 Y ↔ ∀ i, Y (aux_sym_383 I (ω.1 i)) (aux_sym_383 I (ω'.1 i)) := by
  simp only [aux_sym_8238.aux_sym_5829, funext_iff, aux_iff_lem_71]

theorem aux_sym_8238.aux_nonempty_lem (h : #I ≤ j) : Nonempty (aux_sym_8238 I j) := by
  obtain ⟨ω, hω⟩ := AuxNs4541.card_exists_lem (card_eq_lem_55 h)
  exact ⟨⟨ω, fun a => (hω a).trans (Fintype.card_fin _)⟩⟩

instance : MulAction.IsPretransitive (Equiv.Perm (Fin (2 ^ j))) (aux_sym_8238 I j) where
  exists_smul_eq ω ω' := by
    obtain ⟨σ, hσ⟩ := AuxNs4541.AuxNs1110.aux_lem_25296 ω.2 ω'.2
    exact ⟨σ⁻¹, Subtype.ext (funext hσ)⟩

theorem aux_exists_lem_337 {x : aux_sym_1917 auxDef_9505} (hx : x.AuxNs392) : ∃ E, AuxNs6574 x E := by
  obtain ⟨I, hI⟩ := hx
  classical
  refine ⟨(hI.finite.toFinset.image fun Y => sSup {u | x u = Y}).filter (0 < ·),
    fun e he => (mem_filter.1 he).2, fun s t hs hst hE => by_contra fun aux_sym_8036 => ?_⟩
  obtain ⟨ε, hε, hc⟩ := hI.left t
  have aux_sym_1520 : ∀ u, x u = x s → u ≤ t - ε := fun u hu => by
    by_contra hlt
    rcases le_or_gt u t with hut | htu
    · exact aux_sym_8036 (hu.symm.trans (hc u ⟨by linarith, hut⟩))
    · exact aux_sym_8036 (le_antisymm (hI.mono hst) ((hI.mono htu.le).trans hu.le))
  have h1 : s ≤ sSup {u | x u = x s} := le_csSup ⟨t - ε, aux_sym_1520⟩ rfl
  have h2 : sSup {u | x u = x s} ≤ t - ε := csSup_le ⟨s, rfl⟩ aux_sym_1520
  rcases hE _ (mem_filter.2 ⟨mem_image.2 ⟨x s, by simp, rfl⟩, hs.trans_le h1⟩) with h | h <;>
    linarith

theorem AuxNs6574.mono {x : aux_sym_1917 auxDef_9505} {E E' : Finset ℝ} (h : AuxNs6574 x E) (hE : E ⊆ E')
    (h' : ∀ e ∈ E', 0 < e) : AuxNs6574 x E' :=
  ⟨h', fun s t hs hst h_step_42058 => h.2 s t hs hst fun e he => h_step_42058 e (hE he)⟩

theorem aux_sym_8238.aux_injective_lem_363 : Function.Injective (aux_sym_8238.aux_sym_5829 ⊥ : aux_sym_8238 I j → AuxNs1832 I j) :=
  fun _ _ h => Subtype.ext (funext fun i => aux_injective_lem_8 (aux_sym_8238.aux_iff_lem_904.1 h i))

theorem aux_sym_8238.aux_eq_lem_10574 {Y Y' : aux_sym_384 auxDef_9505} (h : Y ≤ Y') {ω ω' : aux_sym_8238 I j}
    (e : ω.aux_sym_5829 Y = ω'.aux_sym_5829 Y) : ω.aux_sym_5829 Y' = ω'.aux_sym_5829 Y' :=
  aux_sym_8238.aux_iff_lem_904.2 fun i => h (aux_sym_8238.aux_iff_lem_904.1 e i)

theorem aux_sym_8238.aux_iff_lem_678 (h : I ⊆ J) {Y : aux_sym_384 auxDef_9505} (hY : Y.aux_sym_7508 I) (ω ω' : aux_sym_8238 J j) :
    ω.aux_sym_5829 Y = ω'.aux_sym_5829 Y ↔ (ω.aux_sym_81 h).aux_sym_5829 Y = (ω'.aux_sym_81 h).aux_sym_5829 Y := by
  have k : ∀ b : aux_decl_75 J, Y (aux_sym_383 J b) (aux_sym_383 I fun n : I => b ⟨n, h n.2⟩) :=
    fun b => hY (AuxNs2836.aux_iff_lem_2007.2 fun n hn => by simp [aux_sym_383, hn, h hn])
  simp only [aux_sym_8238.aux_iff_lem_904]
  exact forall_congr' fun i => ⟨fun e => Y.trans' (Y.symm' (k _)) (Y.trans' e (k _)),
    fun e => Y.trans' (k _) (Y.trans' e (Y.symm' (k _)))⟩

theorem aux_eq_zero_lem_1922 : aux_sym_9555 ⊤ I j = 0 := by
  have : #(univ.image (aux_sym_8238.aux_sym_5829 ⊤ : aux_sym_8238 I j → AuxNs1832 I j)) ≤ 1 := card_le_one.2 (by
    simp only [mem_image, mem_univ, true_and]
    rintro _ ⟨ω, rfl⟩ _ ⟨ω', rfl⟩
    exact aux_sym_8238.aux_iff_lem_904.2 fun _ => trivial)
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 this with h | h <;> simp [aux_sym_9555, h]

theorem le_of_finset_lem_125 (I : Finset auxDef_9505) : ∃ C : ℝ, ∀ (Y : aux_sym_384 auxDef_9505) (j : ℕ), #I ≤ j →
    |aux_sym_9555 Y I j - 2 ^ j * aux_sym_6188 I Y| ≤ C * (j + 1) := by
  refine ⟨Fintype.card (aux_decl_75 I), fun Y j h => ?_⟩
  have key := AuxNs4541.log_card_le_lem_129 (by positivity) (card_eq_lem_55 h) (aux_sym_205 Y)
  have e2 : ∀ a : aux_decl_75 I, ({b | aux_sym_205 Y b = aux_sym_205 Y a} : Finset _) = aux_sym_205 Y a := fun a => by
    ext b; rw [mem_filter, aux_iff_lem_71]; simp [aux_sym_205, Y.comm']
  simp only [e2, Fintype.card_fin] at key
  have e1 : univ.image (aux_sym_8238.aux_sym_5829 Y : aux_sym_8238 I j → AuxNs1832 I j) =
      (AuxNs4541.aux_sym_4681 _ _ (2 ^ j)).image (aux_sym_205 Y ∘ ·) := by
    ext L
    simp only [mem_image, mem_univ, true_and, AuxNs4541.aux_iff_lem_875]
    exact ⟨fun ⟨ω, h⟩ => ⟨ω.1, ω.2, h⟩, fun ⟨ω, hω, h⟩ => ⟨⟨ω, hω⟩, h⟩⟩
  have hl : Real.log ((2 ^ (j - #I) : ℕ) : ℝ) ≤ j := by
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
    have := Real.log_two_lt_d9
    have : ((j - #I : ℕ) : ℝ) ≤ j := by exact_mod_cast Nat.sub_le j #I
    calc ((j - #I : ℕ) : ℝ) * Real.log 2 ≤ (j - #I : ℕ) * 1 :=
          mul_le_mul_of_nonneg_left (by norm_num at *; linarith) (Nat.cast_nonneg _)
      _ ≤ j := by linarith
  have aux_sym_7858 : aux_sym_6188 I Y = univ.expect fun a => -Real.log ((aux_sym_205 Y a).dens : ℝ) := rfl
  rw [aux_sym_9555, e1, aux_sym_7858]
  rw [Nat.cast_pow, Nat.cast_ofNat] at key
  exact key.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))

theorem sum_of_finset_lem_2 {x : aux_sym_1917 auxDef_9505} (hx : x.AuxNs392) {n : ℕ} (e : Fin (n + 1) → ℝ)
    (he : StrictMono e) (h0 : e 0 = 0)
    (hE : AuxNs6574 x (univ.image fun α : Fin n => e α.succ)) (I : Finset auxDef_9505) (j : ℕ) :
    integralFinsetDef_2 x I j =
      aux_sym_197 j / 2 * ∑ α : Fin n, (e α.succ - e α.castSucc) * aux_sym_9555 (x (e α.succ)) I j := by
  obtain ⟨I', hI⟩ := hx
  have hb : ∀ s t, 0 < s → s ≤ t → (∀ β : Fin n, e β.succ < s ∨ t ≤ e β.succ) → x s = x t :=
    fun s t hs hst h => hE.2 s t hs hst fun _ hu => by
      obtain ⟨β, -, rfl⟩ := mem_image.1 hu
      exact h β
  unfold integralFinsetDef_2
  rw [← h0, (AuxNs4541.integrable_integral_eq_lem e he.monotone _ (fun α t ht => ?_)
    fun t ht => ?_).2]
  · have := he.monotone (Fin.zero_le α.castSucc)
    rw [hb t _ (by linarith [ht.1]) ht.2 fun β => ?_]
    rcases lt_or_ge β α with hβ | hβ
    · exact Or.inl ((he.monotone (Fin.succ_le_castSucc_iff.2 hβ)).trans_lt ht.1)
    · exact Or.inr (he.monotone (Fin.succ_le_succ_iff.2 hβ))
  · obtain ⟨t0, aux_sym_9449⟩ := hI.high
    have := he.monotone (Fin.zero_le (Fin.last n))
    rw [hb t (max t t0) (by linarith) (le_max_left _ _)
      fun β => Or.inl ((he.monotone (Fin.le_last _)).trans_lt ht),
      top_unique (aux_sym_9449.ge.trans (hI.mono (le_max_right _ _))), aux_eq_zero_lem_1922]

theorem aux_lem_30523 (hj : #I ≤ j) {q : ℕ} (Y : Fin (q + 1) → aux_sym_384 auxDef_9505) (hY : Monotone Y)
    (h0 : Y 0 ≤ aux_sym_3124 I) (hq : Y (Fin.last q) = ⊤) :
    ∃ (n : Fin q → ℕ) (e : aux_sym_8238 I j ≃ ∀ i, Fin (n i)),
      (∀ i, Real.log (n i) = aux_sym_9555 (Y i.castSucc) I j - aux_sym_9555 (Y i.succ) I j) ∧
      ∀ m ω ω', ω.aux_sym_5829 (Y m) = ω'.aux_sym_5829 (Y m) ↔ ∀ i : Fin q, m ≤ i.castSucc → e ω i = e ω' i := by
  have := aux_sym_8238.aux_nonempty_lem hj
  obtain ⟨n, e, hn, he⟩ := AuxNs4541.aux_lem_30523 (X := aux_sym_8238 I j)
    (G := Equiv.Perm (Fin (2 ^ j))) (fun m => aux_sym_8238.aux_sym_5829 (Y m))
    (fun m g ω ω' => by
      show (g • ω).aux_sym_5829 (Y m) = (g • ω').aux_sym_5829 (Y m) ↔ ω.aux_sym_5829 (Y m) = ω'.aux_sym_5829 (Y m)
      rw [aux_sym_8238.aux_iff_lem_904, aux_sym_8238.aux_iff_lem_904]
      exact ⟨fun h i => by simpa [aux_sym_8238.aux_eq_lem_7601] using h (g i), fun h i => h _⟩)
    (fun _ _ _ => aux_sym_8238.aux_eq_lem_10574 (hY Fin.castSucc_lt_succ.le))
    (fun ω ω' h => Subtype.ext (funext fun i => funext fun a => by
      simpa [aux_eq_lem_107] using AuxNs2836.aux_iff_lem_2007.1 (h0 (aux_sym_8238.aux_iff_lem_904.1 h i)) a a.2))
    (fun ω ω' => by rw [hq]; exact aux_sym_8238.aux_iff_lem_904.2 fun _ => trivial)
  refine ⟨n, e, fun i => ?_, he⟩
  have pos : ∀ m, 0 < #(univ.image (aux_sym_8238.aux_sym_5829 (Y m) : aux_sym_8238 I j → AuxNs1832 I j)) :=
    fun _ => (univ_nonempty.image _).card_pos
  have h := hn i
  have hni : n i ≠ 0 := fun h' => (pos i.castSucc).ne' (by rw [h, h', zero_mul])
  rw [aux_sym_9555, aux_sym_9555, h, Nat.cast_mul, Real.log_mul (by exact_mod_cast hni)
    (by exact_mod_cast (pos _).ne'), add_sub_cancel_right]

private theorem aux_eq_lem_2800 {g : Equiv.Perm (auxDef_77 auxDef_9505)} (hg : Renaming g I) :
    ∃ τ : Equiv.Perm (aux_decl_75 I), ∀ a, aux_sym_383 I (τ a) = g (aux_sym_383 I a) := by
  have key : ∀ a : aux_decl_75 I, aux_sym_383 I (fun n : I => g (aux_sym_383 I a) n) = g (aux_sym_383 I a) :=
    fun a => funext fun n => by
      by_cases hn : n ∈ I
      · simp [aux_sym_383, hn]
      · simp [aux_sym_383, hn, AuxNs2836.aux_sym_8342.1 (hg.1 (aux_sym_383 I a)) n hn]
  have inj : Function.Injective fun a : aux_decl_75 I => fun n : I => g (aux_sym_383 I a) n :=
    fun a b h => aux_injective_lem_8 (g.injective (by
      rw [← key a, ← key b]; exact congrArg (aux_sym_383 I) h))
  exact ⟨Equiv.ofBijective _ (Finite.injective_iff_bijective.1 inj), key⟩

theorem aux_lem_1187 {g : Equiv.Perm (auxDef_77 auxDef_9505)} (hg : Renaming g I) (j : ℕ) :
    ∃ e : aux_sym_8238 I j ≃ aux_sym_8238 I j, ∀ (Y : aux_sym_384 auxDef_9505) ω ω',
      (e ω).aux_sym_5829 (Y.move g) = (e ω').aux_sym_5829 (Y.move g) ↔ ω.aux_sym_5829 Y = ω'.aux_sym_5829 Y := by
  obtain ⟨τ, hτ⟩ := aux_eq_lem_2800 hg
  let f (τ : Equiv.Perm (aux_decl_75 I)) (ω : aux_sym_8238 I j) : aux_sym_8238 I j :=
    ⟨fun i => τ (ω.1 i), AuxNs4541.AuxNs1110.aux_lem_29923 ω.2 τ⟩
  let e : aux_sym_8238 I j ≃ aux_sym_8238 I j := ⟨f τ, f τ.symm,
    fun ω => Subtype.ext (funext fun _ => τ.symm_apply_apply _),
    fun ω => Subtype.ext (funext fun _ => τ.apply_symm_apply _)⟩
  have he : ∀ ω i, (e ω).1 i = τ (ω.1 i) := fun _ _ => rfl
  exact ⟨e, fun Y ω ω' => by
    simp only [aux_sym_8238.aux_iff_lem_904, he, hτ, AuxNs2836.aux_iff_lem_1832, Equiv.symm_apply_apply]⟩

theorem aux_lem_29551 {g : Equiv.Perm (auxDef_77 auxDef_9505)} (hg : Renaming g I) (h : I ⊆ J) :
    Renaming g J :=
  AuxNs2836.aux_lem_29551 hg h

end aux_sym_4249.AuxNs65
